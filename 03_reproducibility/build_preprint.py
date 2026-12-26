"""Run from the repository with Python 3.10+, Tectonic and cached fonts."""
import sys, re, hashlib, subprocess, tempfile, shutil, json
from pathlib import Path
root=Path(__file__).resolve().parents[1]
here=root/'03_reproducibility'
audit=root/'02_validation/v1.0'
dirs={'support':'01_manuscript','ledger':'06_proof_ledger'}
def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def inline(t):
    slots=[]
    def hide(m):
        slots.append(m[0])
        return '@@%d@@'%(len(slots)-1)
    t=re.sub(r'\$[^$]*\$|<https?://[^>]+>|[§]?«[^»]+»',hide,t)
    t=re.sub(r'\*\*(.*?)\*\*',r'\\textbf{\1}',t)
    t=re.sub(r'\*([^*]+)\*',r'\\emph{\1}',t)
    for i,s in enumerate(slots):
        if s.startswith('<'):s=r'\url{'+s[1:-1]+'}'
        if s.startswith('«'):
            value=s[1:-1]
            if len(value)<44 and ' ' not in value:s=r'\mbox{\texttt{'+value.replace('_',r'\_')+'}}'
            elif ' ' in value:s=r'\texttt{'+value.replace('_',r'\_')+'}'
            else:s=r'{\urlstyle{tt}\nolinkurl{'+value+'}}'
        t=t.replace('@@%d@@'%i,s)
    return t
def source(md):
    title,by,date,doi,*parts=md.read_text(encoding='utf-8-sig').strip().split('\n\n')
    title=title[2:]
    es=md.stem.endswith('-es')
    head=(here/'preamble.tex').read_text(encoding='utf-8-sig')
    if es:head=head.replace('[english,','[spanish,').replace('[english]{babel}','[spanish,es-noquoting,es-noshorthands,es-nodecimaldot,es-tabla]{babel}')
    head+=r'''
\hypersetup{pdflang=LANG,colorlinks=true,urlcolor=blue,linkcolor=blue,pdftitle={TITLE},pdfauthor={Juan Pablo Traverso Gianini}}
\title{TITLE}
\author{Juan Pablo Traverso Gianini\\\small AFFIL\\\small\href{mailto:jtraverso@gmail.com}{jtraverso@gmail.com}\quad\url{https://orcid.org/0009-0003-6068-4096}}
\date{\normalsize DATE\\[3pt]\small\url{https://doi.org/10.5281/zenodo.25645822}\\\small\url{https://github.com/jtraverso/split-clique-rounding}}
\begin{document}\raggedbottom\maketitle
'''.replace('LANG','es-CL' if es else 'en-US').replace('TITLE',title).replace('AFFIL',by.splitlines()[1].strip()).replace('DATE',date).replace('REPO','Repositorio' if es else 'Repository')
    out=[head]
    for p in parts:
        p=re.sub(r'\x60([^\x60]+)\x60',r'«\1»',p)
        if p.startswith(('### A.','## 1.')) and out[-1].startswith(r'\subsection{Ap'):out.append(r'\vspace{-4pt}')
        if p.startswith('## 3. ') and md.stem.startswith('ledger'):out.append(r'\clearpage')
        if p.startswith(('### A.3.', '## Appendix A.', '## Apéndice A.', '## Referencias', '## References')) and md.stem.startswith('support'):out.append(r'\clearpage')
        if p.startswith('## 6. Proof of'):out.append(r'\newpage')
        if p.startswith(('## Use of artificial','## Uso de inteligencia')):out.append(r'\begingroup\small')
        if p.startswith(('## References','## Referencias')):out.insert(-1,r'\endgroup')
        if p.startswith('### A.1.'):out.append(r'\raggedright')
        if p.startswith('### '):out.append(r'\subsubsection{'+inline(p[4:])+'}')
        elif p.startswith(('**Keywords.', '**Palabras clave.', '**Clasificación MSC', '**2020 Mathematics')):out.append(r'{\small '+inline(p)+r'\par}')
        elif p.startswith('## '):out.append(r'\subsection{'+inline(p[3:])+'}')
        elif p.startswith('$$'):out.append('\\['+p[2:-2]+'\\]')
        elif p.startswith('«') and md.stem.startswith('ledger'):
            codes=re.findall('«([^»]+)»',p)
            out.append(r'{\raggedright '+r' · '.join(r'\mbox{\texttt{'+s.replace('_',r'\_')+'}}' for s in codes)+r'\par}')
        elif p.startswith('|'):
            rows=[' & '.join(inline(x.strip().replace(',',r'\,') if es else x.strip()) for x in r.strip('|').split('|'))+r' \\' for r in p.splitlines() if not re.match(r'^\|:?-',r)]
            out+=[r'\begin{table}[htb]\centering\small\begin{tabular}{rrrrr}\toprule',rows[0],r'\midrule',*rows[1:],r'\bottomrule\end{tabular}']
        elif p.startswith(('*Table 1.','*Tabla 1.')):out.append(r'\caption{'+inline(p[10:-1])+r'}\end{table}')
        else:
            keep=p.startswith(('To determine which','The number of vertices in','A natural way','Para determinar','El número de vértices','Una forma natural','**Theorem','**Teorema','**Lema','**Lemma','**Proposi','**Corol'))
            out.append((r'\Needspace{7\baselineskip}' if keep else '')+inline(p))
    return '\n\n'.join(out)+'\n\\end{document}\n'
def build(md):
    tex=md.with_suffix('.tex')
    tex.write_bytes(source(md).encode())
    with tempfile.TemporaryDirectory() as td:
        t=Path(td)/tex.name
        shutil.copyfile(tex,t)
        notes=[]
        for i in range(2):
            res=subprocess.run(['tectonic','--keep-logs','--only-cached',t.name],cwd=td,capture_output=True)
            notes.append((res.stdout+res.stderr).decode('utf8','replace'))
            if res.returncode:raise RuntimeError(notes[-1][-1250:])
        log=t.with_suffix('.log').read_text(encoding='utf8',errors='replace')
        pdf=t.with_suffix('.pdf')
        assert digest(t)==digest(tex) and pdf.exists() and pdf.name in notes[-1]
        for line in log.splitlines():
            if re.search(r'Overfull|Missing character|undefined|Warning:|Output written',line):print(line)
        if md.stem.startswith('support-'):
            import pymupdf as fitz
            arc=root/'05_formalization/split-clique-rounding-lean-v1.0.zip'
            with fitz.open(pdf) as doc:
                doc.embfile_add(arc.name,arc.read_bytes(),filename=arc.name,desc='Lean 4 source freeze, preprint 1.0')
                doc.save(md.with_suffix('.pdf'))
            with fitz.open(md.with_suffix('.pdf')) as doc,fitz.open(pdf) as clean:
                assert doc.embfile_get(arc.name)==arc.read_bytes() and len(clean)==len(doc)
                assert all(x.get_pixmap().samples==y.get_pixmap().samples for x,y in zip(clean,doc))
        else:
            shutil.copyfile(pdf,md.with_suffix('.pdf'))
        (audit/(md.stem+'.log')).write_bytes(('\n'.join(notes)+'\n'+log).encode())
        result={p.suffix:digest(p) for p in [md,tex,md.with_suffix('.pdf')]}
        result['compilations']=2
        (audit/(md.stem+'.build.json')).write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
        print(md.name,'OK',flush=True)
if __name__=='__main__':
    for base,folder in dirs.items():
        for lang in ('en','es'):
            f=root/folder/(base+'-'+lang+'.md')
            if len(sys.argv)==1 or base in sys.argv or f.stem in sys.argv:build(f)
