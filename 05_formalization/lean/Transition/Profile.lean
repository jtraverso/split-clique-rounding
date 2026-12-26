import Transition.Bounds
import Transition.Limits
open Filter Note
open scoped Topology
noncomputable section
namespace Transition
theorem midCost : Tendsto (fun n => cost (parameter n) (R n+1) / C n^2) atTop (𝓝 (1/4:ℝ)) := by
  have a := leading.sub capLimit
  have b := leading.sub quadLimit
  rw [show (1:ℝ)/2-1/4=1/4 by norm_num] at a b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
  · filter_upwards [goodPar] with n h
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (lower h.1)) (sq_nonneg _)
  filter_upwards [goodPar] with n h
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr (attainable h.1 h.2).2) (sq_nonneg _)

theorem highCost {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => cost (parameter n) (R n+t n) / C n^2) atTop (𝓝 (1/2:ℝ)) := by
  have h : Tendsto (fun n => min (t n) (parameter n)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop b),parTop.eventually (eventually_ge_atTop b)]
      with n a c using le_min a c
  have z : Tendsto (fun n => (↑(min (t n) (parameter n)):ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp h).inv_tendsto_atTop
  have g := leading.sub (z.add (classSmall.const_mul 4))
  rw [mul_zero,add_zero,sub_zero] at g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' g leading
  · filter_upwards [goodPar,ht.eventually (eventually_ge_atTop 1),cPos] with n hn h1 pos
    have b := tails hn.1 h1
    change base (parameter n) ≤ cost (parameter n) (R n+t n) +
      C n*(C n/(↑(min (t n) (parameter n)):ℝ)+4*classes (parameter n)) at b
    have e : (↑(min (t n) (parameter n)):ℝ)⁻¹ + 4*((classes (parameter n):ℝ)/C n) =
        C n*(C n/(↑(min (t n) (parameter n)):ℝ)+4*classes (parameter n))/C n^2 := by
      rw [div_eq_mul_inv (C n)];field_simp
    rw [e,← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr b) (sq_nonneg _)
  filter_upwards [goodPar] with n hn
  exact div_le_div_of_nonneg_right (bounded hn.1 (by unfold R;have := hn.1;nlinarith)) (sq_nonneg _)

end Transition
