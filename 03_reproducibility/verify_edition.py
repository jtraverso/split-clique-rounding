"""Check the frozen edition. Use python -B verify_edition.py from any directory."""
import hashlib, json, re, sys, subprocess, zipfile
from pathlib import Path
import pymupdf as pdf
from build_preprint import source, dirs, digest, root as r, audit as a

if not __debug__:
    raise RuntimeError("Run without -O")
def read(p):
    return p.read_text(encoding="utf-8-sig")
def obj(p):
    return json.loads(read(p))
def h(data):
    return hashlib.sha256(data).hexdigest()
formal=r/'05_formalization'
freeze=obj(formal/'FREEZE.json')
archive=formal/freeze['archive']
log=read(a/'lean-build.log')
assert digest(archive)==freeze['sha256'] and digest(a/'lean-build.log')==freeze['build_sha256']
driver=log.split('\nAudit 0 ')[1].strip()
assert driver==read(a/'lean-axioms.txt').strip()
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None and len(z.namelist())==len(freeze['members'])
    for name,sha in freeze['members'].items():
        data=z.read(name)
        assert sha==h(data) and (formal/'lean'/name).read_bytes()==data
        if name=='Consequences.lean':
            assert not re.search(rb'\b(?:sorry|admit|native_decide|axiom)\b',data)
        elif name.endswith('.lean'):
            assert sha+' '+name in log and '\n'+name[:-5]+' 0 ' in log
            assert not re.search(rb'\b(?:sorry|admit|native_decide|axiom)\b',data)
    names=re.findall(r'^#print axioms (\S+)',z.read('Audit.lean').decode('utf-8-sig'),re.M)
    assert len(names)==len(set(names))==147
    for n in names:
        assert "'"+n+"' depends on axioms:" in driver or "'"+n+"' does not depend on any axioms" in driver
    ax={i.strip() for group in re.findall(r'depends on axioms:\s*\[(.*?)\]',driver,re.S) for i in group.split(',')}
    assert ax=={'propext','Classical.choice','Quot.sound'}
    assert {'WeakPNT','Transition.jump','Transition.transition'}<=set(names)
    assert len(freeze['imports'])==35
    assert {q['name']:q['rev'] for q in obj(formal/'lean/lake-manifest.json')['packages']}==freeze['dependencies']
    assert 'defaultTargets = ["Transition", "Audit", "Consequences"]' in read(formal/'lean/lakefile.toml')
    ext=read(a/'lean-consequences.txt')
    assert digest(a/'lean-consequences.txt')==freeze['supplement_log_sha256']
    extra=re.findall(r'^#print axioms (\S+)',z.read('Consequences.lean').decode('utf-8-sig'),re.M)
    assert extra==freeze['main'][2:] and len(extra)==4 and 'error' not in ext
    for n in extra:
        assert "'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in ext
    names+=extra
    lake=read(a/'lake-build.log')
    assert digest(a/'lake-build.log')==freeze['lake_build_sha256']
    assert f"Build completed successfully ({freeze['lake_jobs']} jobs)." in lake
    reports=re.findall(r"^info: (?:Audit|Consequences)\.lean:\d+:\d+: '(\S+)' depends on axioms: \[([^\]]+)\]",lake,re.M)
    assert sorted(name for name,_ in reports)==sorted(names)
    assert all(set(map(str.strip,group.split(',')))<=ax for _,group in reports)
    print('PASS Lake default build and',len(reports),'axiom reports')
    assert len(set(names))==freeze['queries']==151
    assert "Consequences" in z.read('replay.py').decode()

print('PASS Lean source, transcript, 35 modules and 151 queries')
def math(t):
    t=re.sub(r'\\text\{[^{}]*\}',r'\\text{}',t)
    return re.findall(r'\$\$.*?\$\$|\$[^\$]+\$',t,re.S)
doi='10.5281/zenodo.25645822'
assert obj(a/'doi-reservation.json')['doi']==doi
assert not obj(a/'doi-reservation.json')['submitted']
assert obj(r/'.zenodo.json')['title']==read(r/'01_manuscript/support-en.md').splitlines()[0][2:]
counts,qa={},{}
for base,folder in dirs.items():
    en,es=[read(r/folder/f'{base}-{lang}.md') for lang in ('en','es')]
    assert math(en)==math(es), (base,len(math(en)),len(math(es)),next(((x,y) for x,y in zip(math(en),math(es)) if x!=y),None))
    code=lambda s:re.findall(r'\x60([^\x60]+)\x60',s)
    assert code(en)==code(es)
    if base=='support':
        assert en.split('## References')[1].split('## Appendix')[0].strip()==es.split('## Referencias')[1].split('## Apéndice')[0].strip()
        for text in (en,es):
            assert freeze['sha256'] in text
            assert re.findall(r'^### A\.([1-4])\.',text,re.M)==list('1234')
            assert all(name in text for name in freeze['main'])
            assert 'PALOMAR-2026-11-22-000012' in text
        assert '**Corollary 6.1.**' in en and '**Corolario 6.1.**' in es
        refs=re.findall(r'<(https?://[^>]+)>',en.split('## References')[1].split('## Appendix')[0])
        checks=obj(a/'LINKS.json')['bibliography']
        assert len(refs)==11 and refs==[x[0] for x in checks] and all(x[1]==200 for x in checks)
        if '--live' in sys.argv:
            from urllib.request import urlopen,Request
            for url,status,target,mime in checks:
                with urlopen(Request(url,headers={'User-Agent':'Mozilla/5.0 (compatible; scholarly citation check)'}),timeout=35) as response:
                    assert response.status==200 and response.info().get_content_type()==mime
                    if mime=='application/pdf':assert response.read(5)==b'%PDF-'
                    print('PASS',url)
        assert re.findall(r'^\| \d+ .*',en,re.M)==re.findall(r'^\| \d+ .*',es,re.M)
        assert re.findall(r'\\tag\{(\d)\}',en)==list('123456')
        assert re.findall(r'^\*\*(?:Theorem|Proposition|Lemma) (\d\.\d)',en,re.M)==re.findall(r'^\*\*(?:Teorema|Proposición|Lema) (\d\.\d)',es,re.M)==['1.1','2.1','4.1','5.1']
    elif base=='ledger':
        assert set(code(en))<=set(names),set(code(en))-set(names)
    counts[base]=dict(math_spans=len(math(en)),display_math=en.count('$$')//2,code_spans=len(code(en)),sections=en.count('## '))
    assert en.count('## ')==es.count('## ')
    for lang in ('en','es'):
        name=base+'-'+lang
        md=r/folder/(name+'.md')
        assert doi in read(md)
        assert source(md)==read(md.with_suffix('.tex')),name
        art=obj(a/(name+'.build.json'))
        for ext in ('.md','.tex','.pdf'):assert digest(md.with_suffix(ext))==art[ext],name
        txt=read(a/(name+'.log'))
        assert txt.count('Writing '+chr(96)+name+'.pdf')>=2
        assert not re.search('Overfull|Missing character|undefined references|LaTeX Error',txt)
        with pdf.open(md.with_suffix('.pdf')) as doc:
            assert doc.embfile_count()==int(base!='ledger')
            if base!='ledger':assert doc.embfile_get(archive.name)==archive.read_bytes()
            urls={i['uri'] for p in doc for i in p.get_links() if 'uri' in i}
            assert {'https://doi.org/'+doi,'https://github.com/jtraverso/split-clique-rounding','https://orcid.org/0009-0003-6068-4096','mailto:jtraverso@gmail.com'}<=urls
            assert set(re.findall(r'<(https?://[^>]+)>',read(md)))<=urls
            printed=''.join(''.join(p.get_text().split()) for p in doc)
            for url in urls:
                assert url.removeprefix('mailto:') in printed,(name,url)
            assert not [item for page in doc for item in page.get_links() if item.get('file')]
            assert all(url.startswith(('https://','mailto:')) for url in urls)
            ids={x[0] for p in doc for x in p.get_fonts()}
            assert all(doc.extract_font(fid)[-1] for fid in ids)
            assert all(len(p.get_text())>300 and '\ufffd' not in p.get_text() for p in doc)
            if base=='support':assert {'lake exe cache get','lake build'}<=set(doc[-1].get_text().splitlines())
            qa[name]=dict(pages=len(doc),fonts_embedded=len(ids),distinct_targets=len(urls),zip_copies=doc.embfile_count(),pdf_sha256=art['.pdf'],compilations=art['compilations'])
print('PASS sources, PDFs, links, embedded ZIPs, language parity',counts)
if __name__=='__main__':
    assert counts==obj(a/'BILINGUAL_QA.json')['documents']
    assert qa==obj(a/'PDF_QA.json')['documents']
    res=subprocess.check_output([sys.executable,'-B',str(Path(__file__).with_name('verify_examples.py'))],encoding='utf8')
    assert res.strip()==read(a/'examples.log').strip()
    for p in r.rglob('*.md'):
        if {'.git','.lake'}.intersection(p.parts):continue
        for t in re.findall(r'\]\(([^)]+)\)',read(p)):
            if not t.startswith(('http:','https:','mailto:','#')):
                assert (p.parent/t.split('#')[0]).exists(),(p,t)
    if '--certo' in sys.argv:
        for spec,line in zip(('margin','cubic'),read(a/'certo.log').splitlines(),strict=True):
            out=subprocess.check_output(['certo','verify',spec+'.cert.json','--spec',spec+'.py','--oneline'],cwd=r/'03_reproducibility/certo',encoding='utf8')
            assert out.strip()==line and line.startswith('valid')
        print('PASS Certo polynomial certificates')
    assert (r/'LICENSE').read_bytes()==(formal/'LICENSE-base').read_bytes()
    manifest=r/'04_integrity/SHA256SUMS'
    paths=set()
    for line in read(manifest).splitlines():
        sha,name=line.split('  ',1)
        assert digest(r/name)==sha,name
        paths.add(name)
    assert paths=={p.relative_to(r).as_posix() for p in r.rglob('*') if p.is_file() and p!=manifest and not {'.git','.lake'}.intersection(p.parts) and '__pycache__' not in p.parts}
    print('PASS finite cases, local links and',len(paths),'checksums')
