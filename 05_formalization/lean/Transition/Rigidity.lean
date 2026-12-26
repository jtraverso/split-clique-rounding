import Transition.Mixed
open Finset
noncomputable section
namespace SplitSupport
variable {α : Type*} [DecidableEq α] (V : Finset α) (B : Finset (Finset α))
def excess (k : ℝ) := ∑ A ∈ B, ((A.card:ℝ) - k)

theorem mixedSavings (sub : ∀ A ∈ B, A ⊆ V)
    (lin : ∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card ≤ 1)
    (k s : ℝ) (hk : 3 ≤ k)
    (sizes : ∀ A ∈ B, k ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ s) :
    (k^2 - V.card)*B.card + k*excess B k ≤ (V.card:ℝ)*(k-1) ∧
    ∑ A ∈ B, save A.card ≤ B.card * save k + (s+k-1)/2 * excess B k := by
  constructor
  · let b : ℝ := B.card
    let D : ℝ := ∑ A ∈ B, (A.card:ℝ)
    have eq : excess B k = D - b*k := by simp [excess,D,b,sum_sub_distrib]
    by_cases h : B.Nonempty
    · have hb : 1 ≤ b := by unfold b;exact_mod_cast card_pos.mpr h
      have lo : b*k ≤ D := by
        rw [← sub_nonneg,← eq]
        exact sum_nonneg (fun A a => sub_nonneg.mpr (sizes A a).1)
      have pos : 0 < D := by nlinarith
      have t : D^2 ≤ (V.card:ℝ)*(D+b*(b-1)) := incidence V B sub lin
      rw [eq]
      change (k^2 - V.card)*b + k*(D-b*k) ≤ _
      apply le_of_mul_le_mul_left _ pos
      have hp := mul_le_mul_of_nonneg_right lo (mul_nonneg (Nat.cast_nonneg (α:=ℝ) V.card) (sub_nonneg.mpr hb))
      nlinarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ k by linarith),hp]
    rw [not_nonempty_iff_eq_empty.mp h]
    simpa [excess] using mul_nonneg (Nat.cast_nonneg (α:=ℝ) V.card) (show 0 ≤ k-1 by linarith)
  rw [excess,← nsmul_eq_mul,← sum_const,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro A h
  obtain ⟨a,c⟩ := sizes A h
  unfold save
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)]

theorem rigidSizes (sub : ∀ A ∈ B, A ⊆ V)
    (lin : ∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card ≤ 1)
    (R s : ℝ) (hr : 2 ≤ R) (hv : (V.card:ℝ) = R^2-1)
    (sizes : ∀ A ∈ B, R+1 ≤ (A.card:ℝ) ∧ (A.card:ℝ) ≤ s)
    (strict : s+R < save (R+1))
    (hit : ∑ A ∈ B, save A.card = R*(R-1)/2 * save (R+1)) :
    (B.card:ℝ) = R*(R-1)/2 ∧ ∀ A ∈ B, (A.card:ℝ) = R+1 := by
  obtain ⟨a,b⟩ := mixedSavings V B sub lin _ _ (by linarith) sizes
  rw [hv] at a
  rw [hit] at b
  have z : 0 ≤ excess B (R+1) := sum_nonneg (fun A h => sub_nonneg.mpr (sizes A h).1)
  have t : 2*(B.card:ℝ)+excess B (R+1) ≤ R*(R-1) := by
    apply le_of_mul_le_mul_left _ (show 0 < R+1 by linarith)
    nlinarith only [a]
  have pos : 0 ≤ save (R+1) := by unfold save;nlinarith
  have eq : (B.card:ℝ) = R*(R-1)/2 := by
    by_contra ne
    have l : 0 < R*(R-1)/2 - B.card := by rcases lt_or_gt_of_ne ne with h|h <;> linarith
    have pp : 0 < s+R := by
      by_cases h : B.Nonempty
      · obtain ⟨A,hA⟩ := h
        linarith [(sizes A hA).1,(sizes A hA).2]
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hit
      unfold save at hit
      nlinarith [show 0 < R*(R-1)/2*((R+1)*(R+1-1)/2-1) by
        apply mul_pos <;> nlinarith]
    nlinarith only [b,mul_pos l (sub_pos.mpr strict),mul_le_mul_of_nonneg_right t pp.le]
  refine ⟨eq,?_⟩
  have ex : excess B (R+1) = 0 := by linarith
  exact fun A h => sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (s:=B) (fun C u => show 0 ≤ (C.card:ℝ)-(R+1) from sub_nonneg.mpr (sizes C u).1)).mp ex A h)

def deg (x : α) : ℝ := ∑ A ∈ B, if x ∈ A then (1:ℝ) else 0
theorem rigidIncidence (sub : ∀ A ∈ B, A ⊆ V)
    (lin : ∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card ≤ 1)
    (R : ℝ) (hv : (V.card:ℝ) = R^2-1) (b : (B.card:ℝ) = R*(R-1)/2)
    (sz : ∀ A ∈ B, (A.card:ℝ) = R+1) :
    (∀ x ∈ V, deg B x = R/2) ∧ ∀ A ∈ B, ∀ C ∈ B, A ≠ C → (A ∩ C).card = 1 := by
  let f := fun (A : Finset α) x => if x ∈ A then (1:ℝ) else 0
  have sumf (A) (u : A ⊆ V) : ∑ x ∈ V, f A x = (A.card:ℝ) := by
    simp [f, inter_eq_right.mpr u]
  have mass : ∑ x ∈ V, deg B x = (B.card:ℝ)*(R+1) := by
    unfold deg
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun A h => (sumf A (sub A h)).trans (sz A h)
  let g := fun (A C : Finset α) => (if A = C then R else 0) + 1 - (↑(A ∩ C).card:ℝ)
  have pos : ∀ A ∈ B, ∀ C ∈ B, 0 ≤ g A C := by
    intro A a C c
    by_cases n : A = C
    · subst C;simp [g,sz A a]
    simp only [g,ite_eq_right n,zero_add,sub_nonneg]
    exact_mod_cast lin A a C c n
  have row (A) (a : A ∈ B) : ∑ C ∈ B, g A C = R+B.card - ∑ x ∈ V, f A x * deg B x := by
    have i (C : Finset α) : ∑ x ∈ V, f A x*f C x = (↑(A ∩ C).card:ℝ) := by
      rw [← sumf _ (Subset.trans inter_subset_left (sub A a))]
      apply sum_congr rfl;intro x _;by_cases hx : x ∈ A <;> simp [f,hx]
    change _ = R+B.card - ∑ x ∈ V, f A x * ∑ C ∈ B, f C x
    simp_rw [mul_sum]
    rw [sum_comm (s:=V)]
    simp [g,sum_sub_distrib,sum_add_distrib,a,i]
  have eq : (∑ A ∈ B, ∑ C ∈ B, g A C) + (∑ x ∈ V, (deg B x - R/2)^2) = 0 := by
    have rw1 : (∑ A ∈ B, ∑ x ∈ V, f A x * deg B x) = ∑ x ∈ V, deg B x ^ 2 := by
      rw [sum_comm];simp_rw [← sum_mul,sq];rfl
    rw [sum_congr rfl row,sum_sub_distrib,rw1]
    simp_rw [sub_sq]
    simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,mass,sum_const,
      nsmul_eq_mul,b,hv]
    ring
  have v0 := sum_nonneg (s:=V) (fun x _ => sq_nonneg (deg B x-R/2))
  have q0 := fun A a => sum_nonneg (s:=B) (pos A a)
  have w0 := sum_nonneg (s:=B) q0
  constructor
  · intro x h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (s:=V) (fun y _ => sq_nonneg (deg B y-R/2))).mp (by linarith) x h))
  intro A a C c ne
  have d := (sum_eq_zero_iff_of_nonneg q0).mp (by linarith) A a
  have u := (sum_eq_zero_iff_of_nonneg (pos A a)).mp d C c
  simp only [g,ite_eq_right ne,zero_add,sub_eq_zero] at u
  exact_mod_cast u.symm
end SplitSupport
