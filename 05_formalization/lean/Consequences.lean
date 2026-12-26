import Transition
open Filter Note Finset
open scoped Topology Classical
noncomputable section
namespace Transition

private lemma algebra {r t s b x w : ℝ} (hr : 0 < r) (ht : 0 < t)
    (h1 : 1 ≤ t) (tr : t ≤ r) (rs : r+t ≤ s) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (a : ((r+t)^2 - (r^2-1))*b+(r+t)*x ≤ (r^2-1)*(r+t-1))
    (c : w ≤ b*SplitSupport.save (r+t)+(s+(r+t)-1)/2*x) :
    w ≤ r^2*(r^2/(4*t)+3*s) := by
  have h : 2*t*r*b+(r+t)*x ≤ r^2*(r+t) := by
    nlinarith only [a, mul_nonneg (show 0 ≤ t^2+1 by positivity) hb,
      show 0 ≤ r^2+r+t-1 by nlinarith]
  have bx : 2*t*b ≤ r*(r+t) := by
    apply le_of_mul_le_mul_left _ hr
    nlinarith only [h,mul_nonneg (add_pos hr ht).le hx]
  have xx : x ≤ r^2 := by
    apply le_of_mul_le_mul_left _ (add_pos hr ht)
    nlinarith only [h,show 0 ≤ 2*t*r*b by positivity]
  have xw : (s+(r+t)-1)/2*x ≤ s*r^2 :=
    mul_le_mul (by linarith) xx hx (by linarith)
  have bw : b*SplitSupport.save (r+t) ≤ r^4/(4*t)+2*r^3 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity : 0 < 4*t)]
    have k3 : (r+t)^3 ≤ r^3+7*t*r^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ t*(4*r+t) by positivity) (sub_nonneg.mpr tr)]
    unfold SplitSupport.save
    nlinarith only [mul_le_mul_of_nonneg_right bx (sq_nonneg (r+t)),
      mul_le_mul_of_nonneg_left k3 hr.le, show 0 ≤ t*b*(r+t) by positivity,mul_nonneg hb ht.le, show 0 ≤ t*r^3 by positivity]
  have ss := mul_le_mul_of_nonneg_right (show r ≤ s by linarith) (sq_nonneg r)
  rw [mul_add,← mul_div_assoc,← pow_add]
  linarith only [c,bw,xw,ss]

theorem fixedFinite {p t : ℕ} (hp : 4 ≤ p) (ht : 1 ≤ t) (tp : t ≤ p) :
    base p ≤ cost p (p^2+t) + (p:ℝ)^4*((p:ℝ)^4/(4*t)+3*classes p) := by
  obtain ⟨hs,eq,_,_,_⟩ := paramEq hp
  have ks : p^2+t ≤ classes p := by unfold classes;nlinarith [Nat.zero_le (p^3)]
  have hq : 2 ≤ p-1 := by omega
  have hk : 3 ≤ p^2+t := by nlinarith
  obtain ⟨D,d,e⟩ := (packingIdentity hq hs hk ks).1
  obtain ⟨sub,sz⟩ := propD d
  obtain ⟨a,c⟩ := SplitSupport.mixedSavings _ _ sub d.2 _ _ (by exact_mod_cast hk) sz
  have v : ((core (classes p) (p-1)).card:ℝ) = ((p:ℝ)^2)^2-1 := by
    rw [coreCard]
    have z : (↑(classes p*(p-1):ℕ):ℝ)+1 = (p:ℝ)^4 := by exact_mod_cast eq
    linarith
  have xx : 0 ≤ SplitSupport.excess D (↑(p^2+t:ℕ):ℝ) :=
    sum_nonneg fun Q m => sub_nonneg.mpr (sz Q m).1
  rw [v] at a
  push_cast at a c xx
  have f := algebra (r:=(p:ℝ)^2) (t:=t) (s:=classes p) (by positivity)
    (by positivity) (by exact_mod_cast ht) (by exact_mod_cast (show t ≤ p^2 by nlinarith)) (by exact_mod_cast ks)
    (Nat.cast_nonneg _) xx a c
  have g : ∑ Q ∈ D, SplitSupport.save Q.card = base p - cost p (p^2+t) := by
    rw [show base p - cost p (p^2+t) = ∑ Q ∈ D, save Q from e]
    apply sum_congr rfl
    intro Q _
    unfold SplitSupport.save Note.save B
    rfl
  rw [g,← pow_mul] at f
  linarith


theorem fixedOffset (t : ℕ) (ht : 1 ≤ t) :
    ∀ y : ℝ, y < 1-1/(2*t:ℝ) → ∀ᶠ n in atTop, y < pk n (R n+t)/edges n := by
  intro y hy
  have small := classSmall.const_mul 3
  have l := leading.sub (small.const_add (1/(4*t:ℝ)))
  have z := l.div edgeLimit (by norm_num)
  have t0 : 0 < (t:ℝ) := by positivity
  rw [show ((1:ℝ)/2-(1/(4*t:ℝ)+3*0))/(1/2)=1-1/(2*t:ℝ) by field_simp;ring] at z
  filter_upwards [z.eventually (Ioi_mem_nhds hy), goodPar, data,
    parTop.eventually (eventually_ge_atTop t),cPos,edgeLimit.eventually (Ioi_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
    with n e h hd htp pos ed
  change 0 < edges n / C n^2 at ed
  change y < (base (parameter n)/C n^2-(1/(4*t:ℝ)+3*((classes (parameter n):ℝ)/C n))) /
    (edges n/C n^2) at e
  have k : 3 ≤ R n+t := by unfold R;have := h.1;nlinarith
  rw [hd.2.2.2.2.2.2.2 _ k]
  apply lt_of_lt_of_le e
  rw [← div_div_div_cancel_right₀ (show C n^2 ≠ 0 by positivity)
    (cost (parameter n) (R n+t) + (remain n:ℝ)) (edges n)]
  apply div_le_div_of_nonneg_right _ ed.le
  have f := fixedFinite h.1 ht htp
  change base (parameter n) ≤ cost (parameter n) (R n+t) +
    C n*(C n/(4*t:ℝ)+3*classes (parameter n)) at f
  have eq : 1/(4*t:ℝ)+3*((classes (parameter n):ℝ)/C n) =
    C n*(C n/(4*t:ℝ)+3*classes (parameter n))/C n^2 := by field_simp
  rw [eq,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) (remain n)]) (sq_nonneg _)

theorem floorRoot :
    Tendsto (fun n => pk n (Nat.sqrt n)/edges n) atTop (𝓝 1) := by
  have step : ∀ᶠ n in atTop, R n + (2*parameter n+1) ≤ Nat.sqrt n := by
    filter_upwards [parSpec] with n h
    apply Nat.le_sqrt.mpr
    rw [← pow_two]
    rw [show R n + (2*parameter n+1) = (parameter n+1)^2 by unfold R;ring,← pow_mul]
    exact (Nat.pow_le_pow_left h.2 4).trans (root_spec n).1
  have ht : Tendsto (fun n => Nat.sqrt n - R n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [step,parTop.eventually (eventually_ge_atTop b)] with n h k
    omega
  apply (transition.2.2.2.2.2.2.2 _ ht).congr'
  filter_upwards [step] with n h
  rw [Nat.add_sub_of_le (show R n ≤ Nat.sqrt n by omega)]

theorem supportLimit :
    Tendsto (fun n => (Note.sop (witnessGraph n) : ℝ)/edges n) atTop (𝓝 1) := by
  apply (transition.2.2.2.2.2.2.2 _ (show Tendsto (fun n : ℕ => n+1) atTop atTop from tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)).congr'
  filter_upwards [data] with n h
  have e : price (witnessGraph n) (R n+(n+1)) = Note.sop (witnessGraph n) := by
    have he (Q : Finset (Vert n)) :
        allow (witnessGraph n) (R n+(n+1)) Q ↔ Q.card = 2 ∨ optimal (witnessGraph n) Q := by
      have le := Q.card_le_univ
      rw [h.1] at le
      simp [allow,show ¬ R n+(n+1) ≤ Q.card by omega]
    simp only [price,legal,he,Note.sop,Note.restricted]
  change (price (witnessGraph n) (R n+(n+1)) : ℝ)/edges n = _
  rw [e]
end Transition

#check Transition.fixedFinite
#print axioms Transition.fixedFinite
#check Transition.fixedOffset
#print axioms Transition.fixedOffset
#check Transition.floorRoot
#print axioms Transition.floorRoot
#check Transition.supportLimit
#print axioms Transition.supportLimit
