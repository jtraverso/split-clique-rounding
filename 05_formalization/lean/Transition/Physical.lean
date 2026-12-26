import Transition.Net
import Transition.Limits
open Note Filter
open scoped Classical Topology
noncomputable section
namespace Transition

def remain (n : ℕ) := n - (classes (parameter n) * (parameter n-1) + classes (parameter n))
abbrev Vert (n : ℕ) := Y (classes (parameter n)) (parameter n-1) (remain n)
def witnessGraph (n : ℕ) : SimpleGraph (Vert n) :=
  if h : 4 ≤ parameter n then
    net (s:=classes (parameter n)) (by have := (paramEq h).2.2.2.1; nlinarith)
      (q:=parameter n-1) (by omega) (remain n)
  else ⊥
def edges (n : ℕ) : ℝ := GapExtremal.E2 (witnessGraph n)
def cp (n : ℕ) : ℝ := (witnessGraph n).cliquePartitionNumber
def frac (n : ℕ) := (witnessGraph n).fracCliquePartitionNumber
def pk (n k : ℕ) : ℝ := price (witnessGraph n) k

theorem data : ∀ᶠ n in atTop,
    Fintype.card (Vert n) = n ∧ Note.Split (witnessGraph n) ∧ (witnessGraph n).Connected ∧
    (n:ℝ) = C n - 1 + classes (parameter n) + remain n ∧
    edges n = C n * (C n - 1)/2 + remain n ∧ cp n = C n + remain n ∧
    frac n = (classes (parameter n):ℝ) + (↑(parameter n-1:ℕ):ℝ)^2 + remain n ∧
    ∀ k ≥ 3, pk n k = cost (parameter n) k + remain n := by
  filter_upwards [goodPar,parSpec] with n hn h
  have hp := hn.1
  obtain ⟨hs,v,_,l,_⟩ := paramEq hp
  have sp : 2 ≤ classes (parameter n) := by nlinarith
  have fits := (Nat.pow_le_pow_left h.2 4).trans (root_spec n).1
  have fit : classes (parameter n)*(parameter n-1)+classes (parameter n) ≤ n := by
    apply le_trans _ fits
    rw [show classes (parameter n)*(parameter n-1) = parameter n^4-1 by omega]
    apply le_trans (Nat.add_le_add_right (Nat.sub_le _ _) _)
    unfold classes;nlinarith [Nat.zero_le (parameter n^3),Nat.zero_le (parameter n^2)]
  have eq := Nat.add_sub_of_le fit
  have g := graphData (by omega : 2 ≤ parameter n-1) hs sp (remain n)
  obtain ⟨size,e,i,f,t⟩ := g
  have x : (↑(classes (parameter n)*(parameter n-1):ℕ):ℝ) + 1 = C n := by
    unfold C;exact_mod_cast v
  unfold edges cp frac pk witnessGraph
  rw [dite_eq_left hp]
  refine ⟨size.trans eq,(splitConnected _ _ _).1,(splitConnected _ _ _).2,?_,?_,?_,f,?_⟩
  · rw [← x];simp only [add_sub_cancel_right]
    exact_mod_cast eq.symm
  · rw [e,← Nat.cast_mul,← x];unfold B;ring
  · rw [i,v,Nat.cast_add,Nat.cast_pow];rfl
  intro k hk
  rw [t k hk,Nat.cast_add];rfl

theorem leaves : Tendsto (fun n => (remain n:ℝ)/C n) atTop (𝓝 0) := by
  have h := ((scale.sub (tendsto_const_nhds (x:=(1:ℝ)))).add invC).sub classSmall
  norm_num at h
  apply h.congr'
  filter_upwards [data,cPos] with n h p
  change (n:ℝ)/C n - 1 + (C n)⁻¹ - (classes (parameter n):ℝ)/C n = _
  rw [h.2.2.2.1]
  field_simp
  ring

lemma leafSq : Tendsto (fun n => (remain n:ℝ)/(C n)^2) atTop (𝓝 0) := by
  simpa only [mul_zero,sq,div_eq_mul_inv,mul_inv_rev,← mul_assoc] using leaves.mul invC

lemma edgeLimit : Tendsto (fun n => edges n / C n^2) atTop (𝓝 (1/2:ℝ)) := by
  have h := (((tendsto_const_nhds (x:=(1:ℝ))).sub invC).div_const 2).add leafSq
  norm_num at h
  apply h.congr'
  filter_upwards [data,cPos] with n h p
  rw [h.2.2.2.2.1]
  field_simp

lemma cpLimit : Tendsto (fun n => cp n / C n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).add leaves
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [data,cPos] with n h p
  rw [h.2.2.2.2.2.1,add_div,div_self p.ne']

lemma gapLimit : Tendsto (fun n => (cp n - frac n) / C n) atTop (𝓝 1) := by
  have h := cpLimit.sub ((classSmall.add fracSmall).add leaves)
  norm_num at h
  apply h.congr'
  filter_upwards [data] with n h
  rw [h.2.2.2.2.2.2.1,sub_div,add_div,add_div]
end Transition
