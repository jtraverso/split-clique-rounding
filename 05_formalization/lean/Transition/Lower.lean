import Transition.Blocks
open Finset Note
open scoped Classical
noncomputable section
namespace Transition

variable {s q k : ℕ} {D : Finset (Finset (V s q))}
lemma propD (d : packing k D) :
    (∀ Q ∈ D, Q ⊆ core s q) ∧ (∀ Q ∈ D, k ≤ (Q.card : ℝ) ∧ (Q.card : ℝ) ≤ s) := by
  constructor
  · intro Q m x hx
    obtain ⟨f,h⟩ := (d.1 Q m).2
    obtain ⟨i,_,rfl⟩ := mem_image.mp (h hx)
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  intro Q m
  obtain ⟨l,f,h⟩ := d.1 Q m
  have u := card_le_card h
  rw [tcard] at u
  exact_mod_cast And.intro l u

lemma essential (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (hk : q+2 ≤ k) (ks : k ≤ s)
    (hv : (s:ℝ)*q ≤ (k:ℝ)*(k-2:ℝ))
    (sl : (s:ℝ)+k-1 ≤ B k-1) :
    start s q ≤ (price (G s q) k : ℝ) + ((k:ℝ)-1)*(k-2:ℝ)/2*(B k-1) := by
  obtain ⟨D,d,z⟩ := extract hq hs hk ks
  obtain ⟨c,u⟩ := propD d
  have v : ((core s q).card:ℝ) ≤ (k:ℝ)*(k-2:ℝ) := by rw [coreCard,Nat.cast_mul];exact hv
  exact z.trans (add_le_add_right (SplitSupport.critical _ _ c d.2 k s
    (by exact_mod_cast (show 3 ≤ k by omega)) v u sl) _)

lemma tailBound (d : packing k D) (R t : ℝ) (hr : 0 < R) (ht : 0 < t)
    (hv : (s:ℝ)*q ≤ R^2) (hk : R+t = k) (ks : k ≤ s) :
    ∑ Q ∈ D, save Q ≤ R^2 * (R^2/t+4*s) := by
  obtain ⟨sub,sz⟩ := propD d
  let b : ℝ := D.card
  let A : ℝ := ∑ Q ∈ D, (Q.card:ℝ)
  have hk0 : 0 < (k:ℝ) := by linarith
  have ks' : (k:ℝ) ≤ s := by exact_mod_cast ks
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hA : b*k ≤ A := by
    have hu := sum_le_sum (s:=D) (f:=fun _ => (k:ℝ)) (g:=fun Q => (Q.card:ℝ))
      (fun Q m => (sz Q m).1)
    simpa [b,A] using hu
  have key : A ≤ R^2+b*R := by
    by_cases h : D.Nonempty
    · have hb1 : 1 ≤ b := by unfold b;exact_mod_cast card_pos.mpr h
      have ha : 0 < A := by nlinarith
      have z := SplitSupport.incidence _ _ sub d.2
      rw [coreCard,Nat.cast_mul] at z
      have zz : A^2 ≤ R^2*(A+b*(b-1)) :=
        z.trans (mul_le_mul_of_nonneg_right hv (by change 0 ≤ A+b*(b-1);nlinarith))
      apply le_of_mul_le_mul_left _ ha
      have u : b*R ≤ A := by nlinarith
      nlinarith only [zz,mul_le_mul_of_nonneg_right u (mul_nonneg hb hr.le),mul_nonneg (sq_nonneg R) hb]
    simp [A,b,not_nonempty_iff_eq_empty.mp h,sq_nonneg]
  have tb : b*t ≤ R^2 := by nlinarith
  have bp : b ≤ R^2/t := (le_div_iff₀ ht).mpr tb
  calc
    _ ≤ ∑ Q ∈ D, ((k:ℝ)^2 + (s:ℝ)*(Q.card-k:ℝ)) := by
      apply sum_le_sum
      intro Q m
      obtain ⟨hl,hu⟩ := sz Q m
      unfold save B
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 2*(s:ℝ)-Q.card-k by linarith)]
    _ = b*(k:ℝ)^2+s*(A-b*k) := by
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
      simp [A,b]
    _ ≤ _ := by
      have h1 : A-b*k ≤ R^2 := by nlinarith
      have h2 : 2*R+t ≤ 3*s := by linarith
      rw [← hk] at h1 ⊢
      nlinarith only [mul_le_mul_of_nonneg_right bp (sq_nonneg R),
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg s),
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hb ht.le),
        mul_le_mul_of_nonneg_right tb (Nat.cast_nonneg s)]
end Transition
