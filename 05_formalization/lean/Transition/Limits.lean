import Transition.Design
import Transition.Orders
open Filter Note
open scoped Topology
noncomputable section
namespace Transition

def C (n : ℕ) : ℝ := (parameter n : ℝ)^4
lemma cPos : ∀ᶠ n in atTop, 0 < C n := by
  filter_upwards [parTop.eventually (eventually_ge_atTop 4)] with n hn
  unfold C;positivity

lemma poly (f : ℕ → ℝ) (P : ℝ → ℝ) (c : ℝ)
    (cont : Continuous P) (v : P 0 = c)
    (eq : ∀ p : ℕ, 4 ≤ p → P (p:ℝ)⁻¹ = f p) :
    Tendsto (fun n => f (parameter n)) atTop (𝓝 c) := by
  rw [← v]
  apply (cont.continuousAt.tendsto.comp invTop).congr'
  filter_upwards [parTop.eventually (eventually_ge_atTop 4)] with n hn
  exact eq _ hn

lemma invC : Tendsto (fun n => (C n)⁻¹) atTop (𝓝 0) := by
  simpa [C] using invTop.pow 4

lemma classSmall : Tendsto (fun n => (classes (parameter n):ℝ)/C n) atTop (𝓝 0) := by
  apply poly (fun p => (classes p:ℝ)/(p:ℝ)^4) (fun x => x*(1+x^2)*(1+x)) 0 (by fun_prop) (by norm_num)
  intro p hp;unfold classes;push_cast;field_simp

lemma fracSmall : Tendsto (fun n => ((↑(parameter n-1:ℕ):ℝ)^2)/C n) atTop (𝓝 0) := by
  apply poly (fun p => ((↑(p-1:ℕ):ℝ)^2)/(p:ℝ)^4) (fun x => x^2*(1-x)^2) 0 (by fun_prop) (by norm_num)
  intro p hp;rw [Nat.cast_sub (by omega : 1 ≤ p)];push_cast;field_simp

lemma leading : Tendsto (fun n => base (parameter n)/C n^2) atTop (𝓝 (1/2:ℝ)) := by
  apply poly (fun p => base p/((p:ℝ)^4)^2)
    (fun x => (1-x^4)/2 - x*(1+x^2)*(1+x)*(x^2*(1-x)/2-x^4)) _ (by fun_prop) (by norm_num)
  intro p hp
  have t := (paramEq hp).2.1
  have a : (↑(classes p*(p-1):ℕ):ℝ)+1 = (p:ℝ)^4 := by exact_mod_cast t
  unfold base
  rw [start_eq,← Nat.cast_mul,show (↑(classes p*(p-1):ℕ):ℝ) = (p:ℝ)^4-1 by linarith,
    Nat.sub_add_cancel (by omega : 1 ≤ p)]
  unfold B;rw [show (↑(classes p*(p-1):ℕ):ℝ) = (p:ℝ)^4-1 by linarith];unfold classes;push_cast;field_simp;ring

def linSave (p : ℕ) := ((p:ℝ)^4-1)*(B (p^2)-1)
def quadSave (p : ℕ) := (((p:ℝ)^2-1)^2/2)*(B (p^2+1)-1)
def capSave (p : ℕ) := ((p:ℝ)^2*((p:ℝ)^2-1)/2)*(B (p^2+1)-1)
lemma linLimit : Tendsto (fun n => linSave (parameter n)/C n^2) atTop (𝓝 (1/2:ℝ)) := by
  apply poly (fun p => linSave p/((p:ℝ)^4)^2)
    (fun x => (1-x^4)*((1-x^2)/2-x^4)) _ (by fun_prop) (by norm_num)
  intro p hp;unfold linSave B;push_cast;field_simp
lemma quadLimit : Tendsto (fun n => quadSave (parameter n)/C n^2) atTop (𝓝 (1/4:ℝ)) := by
  apply poly (fun p => quadSave p/((p:ℝ)^4)^2)
    (fun x => (1-x^2)^2/2*((1+x^2)/2-x^4)) _ (by fun_prop) (by norm_num)
  intro p hp;unfold quadSave B;push_cast;field_simp;ring
lemma capLimit : Tendsto (fun n => capSave (parameter n)/C n^2) atTop (𝓝 (1/4:ℝ)) := by
  apply poly (fun p => capSave p/((p:ℝ)^4)^2)
    (fun x => (1-x^2)/2*((1+x^2)/2-x^4)) _ (by fun_prop) (by norm_num)
  intro p hp;unfold capSave B;push_cast;field_simp;ring

def R (n : ℕ) := parameter n ^ 2
lemma goodPar : ∀ᶠ n in atTop, 4 ≤ parameter n ∧ IsPrimePow (parameter n) :=
  (parTop.eventually (eventually_ge_atTop 4)).and (parSpec.mono fun _ h => h.1)

theorem lowCost : Tendsto (fun n => cost (parameter n) (R n) / C n^2) atTop (𝓝 0) := by
  have u := leading.sub linLimit
  rw [sub_self] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) u
  · filter_upwards with n;unfold cost;positivity
  filter_upwards [goodPar] with n h
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr (attainable h.1 h.2).1) (sq_nonneg _)

end Transition
