import Transition.Identity
import Transition.Rigidity
import Transition.Physical
import Transition.Profile

open Filter Note
open scoped Topology Classical
noncomputable section
namespace Transition

lemma rescale {a b c : ℕ → ℝ} {u v : ℝ}
    (ha : Tendsto (fun n => a n / c n) atTop (𝓝 u))
    (hb : Tendsto (fun n => b n / c n) atTop (𝓝 v))
    (hc : ∀ᶠ n in atTop, 0 < c n) (hv : v ≠ 0) :
    Tendsto (fun n => a n / b n) atTop (𝓝 (u/v)) := by
  apply (ha.div hb hv).congr'
  filter_upwards [hc] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

lemma scale' : Tendsto (fun n : ℕ => (n:ℝ)/C n) atTop (𝓝 1) := scale

lemma squareScale : Tendsto (fun n : ℕ => (n:ℝ)^2/C n^2) atTop (𝓝 1) := by
  simpa [div_pow] using scale'.pow 2

lemma c2Pos : ∀ᶠ n in atTop, 0 < C n^2 :=
  cPos.mono fun _ h => pow_pos h _

lemma normPrice (t : ℕ → ℕ) {a : ℝ}
    (h : Tendsto (fun n => cost (parameter n) (R n+t n) / C n^2) atTop (𝓝 a)) :
    Tendsto (fun n => pk n (R n+t n) / C n^2) atTop (𝓝 a) := by
  have z := h.add leafSq
  rw [add_zero] at z
  apply z.congr'
  filter_upwards [goodPar,data] with n hp hd
  have k : 3 ≤ R n+t n := by unfold R;have := hp.1;nlinarith
  rw [hd.2.2.2.2.2.2.2 _ k,add_div]

theorem jump : Tendsto (fun n => (pk n (R n+1)-pk n (R n))/(n:ℝ)^2)
    atTop (𝓝 (1/4:ℝ)) := by
  have h := (normPrice (fun _ => 1) midCost).sub (normPrice (fun _ => 0) lowCost)
  simp only [sub_zero,Nat.add_zero,← sub_div] at h
  simpa only [div_one] using rescale h squareScale c2Pos one_ne_zero

theorem transition :
    (∀ᶠ n in atTop, Fintype.card (Vert n) = n ∧ Note.Split (witnessGraph n) ∧
      (witnessGraph n).Connected) ∧
    Tendsto (fun n => (R n:ℝ)^2/(n:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => edges n/(n:ℝ)^2) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun n => cp n/(n:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => (cp n-frac n)/(n:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => pk n (R n)/edges n) atTop (𝓝 0) ∧
    Tendsto (fun n => pk n (R n+1)/edges n) atTop (𝓝 (1/2:ℝ)) ∧
    ∀ t : ℕ → ℕ, Tendsto t atTop atTop →
      Tendsto (fun n => pk n (R n+t n)/edges n) atTop (𝓝 1) := by
  refine ⟨data.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩),?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [R,C,← pow_mul] using scale'.inv₀ one_ne_zero
  · simpa only [div_one] using rescale edgeLimit squareScale c2Pos one_ne_zero
  · simpa only [div_one] using rescale cpLimit scale' cPos one_ne_zero
  · simpa only [div_one] using rescale gapLimit scale' cPos one_ne_zero
  · simpa only [zero_div,Nat.add_zero] using rescale (normPrice (fun _ => 0) lowCost)
      edgeLimit c2Pos (by norm_num)
  · have h := rescale (normPrice (fun _ => 1) midCost) edgeLimit c2Pos (by norm_num)
    rw [show (1:ℝ)/4/(1/2)=1/2 by norm_num] at h
    exact h
  intro t ht
  have h := rescale (normPrice t (highCost ht)) edgeLimit c2Pos (by norm_num)
  rw [div_self (by norm_num : (1:ℝ)/2 ≠ 0)] at h
  exact h

end Transition
