import Transition.Words
import Transition.Blocks
import Mathlib.FieldTheory.Finite.GaloisField
open Finset Note
open scoped Classical
noncomputable section
namespace Transition
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {s q k : ℕ}
lemma design (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (hk : 3 ≤ k)
    (d : F) (A : Finset (F × F)) (len : ∀ w ∈ A, (word d w).card = k)
    (m : ℕ) (hm : Fintype.card F - 1 = m*q) (sm : (Fintype.card F + 1)*m = s) :
    (price (G s q) k : ℝ) + A.card * (B k - 1) ≤ start s q := by
  let e : {y : F // y ≠ 0} ≃ Fin m × Fin q :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl (fun x : F => x = 0),Fintype.card_subtype_eq]
      simpa using hm)
  let a : Option F × Fin m ≃ Fin s := Fintype.equivOfCardEq (by simpa using sm)
  let row := fun x : Pt F => a (x.1,(e x.2).1)
  let col := fun x : Pt F => (e x.2).2
  let f := fun x : Pt F => c (row x) (col x)
  have first {x y : Pt F} (h : row x = row y) : x.1 = y.1 :=
    (Prod.mk.inj (a.injective h)).1
  have inj : Function.Injective f := by
    intro x y h
    have h' : row x = row y ∧ col x = col y := Prod.mk.inj (Sum.inl.inj h)
    exact Prod.ext (first h'.1) (e.injective (Prod.ext (Prod.mk.inj (a.injective h'.1)).2 h'.2))
  let C := fun w => (word d w).image f
  have size (w) (hw : w ∈ A) : (C w).card = k :=
    (card_image_of_injective _ inj).trans (len w hw)
  have recov {w u} {x y : V s q} (ne : x ≠ y) (xm : x ∈ C w) (ym : y ∈ C w)
      (xn : x ∈ C u) (yn : y ∈ C u) : w = u := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp xm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ym
    have ii : i ∈ word d u := by
      obtain ⟨z,hz,e⟩ := mem_image.mp xn
      exact inj e ▸ hz
    have jj : j ∈ word d u := by
      obtain ⟨z,hz,e⟩ := mem_image.mp yn
      exact inj e ▸ hz
    exact recover (fun eq => ne (congrArg f (oneCol hi hj eq)))
      ((mem_word.mp hi).trans (mem_word.mp ii).symm) ((mem_word.mp hj).trans (mem_word.mp jj).symm)
  have pk : packing k (A.image C) := by
    constructor
    · intro Q h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      refine ⟨(size w hw).ge,?_⟩
      have ext (i : Fin s) : ∃ z : Fin q, ∀ x ∈ word d w, row x = i → z = col x := by
        by_cases h : ∃ x ∈ word d w, row x = i
        · obtain ⟨x,hx,rfl⟩ := h
          exact ⟨col x,fun y hy t => congrArg col (oneCol hx hy (first t.symm))⟩
        exact ⟨⟨0,by omega⟩,fun y hy t => (h ⟨y,hy,t⟩).elim⟩
      choose g hg using ext
      refine ⟨g,?_⟩
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact (tc _ _ _).mpr (hg _ x hx rfl)
    intro Q h R b ne
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    obtain ⟨u,_,rfl⟩ := mem_image.mp b
    rw [card_le_one];intro x hx y hy;by_contra z
    exact ne (congrArg C (recov z (mem_inter.mp hx).1 (mem_inter.mp hy).1
      (mem_inter.mp hx).2 (mem_inter.mp hy).2))
  have ci : Set.InjOn C A := by
    intro w hw u _ eq
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (C w).card by rw [size w hw];omega)
    exact recov ne hx hy (eq ▸ hx) (eq ▸ hy)
  obtain ⟨P,hP,tot⟩ := feasible hq hs hk pk
  rw [sum_image ci] at tot
  have id : ∑ w ∈ A, save (C w) = A.card * (B k-1) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun w hw => by rw [save,size w hw])
  rw [id] at tot
  exact (add_le_add_left (show (price (G s q) k : ℝ) ≤ P.card by exact_mod_cast upper hP) _).trans_eq tot

def classes (p : ℕ) := (p^2+1)*(p+1)
lemma paramEq {p : ℕ} (hp : 4 ≤ p) :
    2*(p-1)^2 ≤ classes p ∧
    classes p * (p-1) + 1 = p^4 ∧
    p^2-1 = (p+1)*(p-1) ∧ p^2+1 ≤ classes p ∧
    3 * classes p + 1 ≤ p^4 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  unfold classes
  rw [show 4+a-1 = 3+a by omega]
  refine ⟨?_,by ring,?_,?_,?_⟩
  · nlinarith [Nat.zero_le (a^3)]
  · have : (4+a)^2 = (4+a+1)*(3+a)+1 := by ring
    omega
  · nlinarith [Nat.zero_le (a^3)]
  nlinarith [Nat.zero_le (a^4),Nat.zero_le (a^3)]

def cost (p k : ℕ) : ℝ := price (G (classes p) (p-1)) k
def base (p : ℕ) := start (classes p) (p-1)
lemma both {p : ℕ} (hp : 4 ≤ p) (hF : Fintype.card F = p^2) (e : ℕ)
    (he : e = 1 ∨ (∀ x : F, x+x = 0)) :
    cost p (p^2) + ((p:ℝ)^4-1)*(B (p^2)-1) ≤ base p ∧
    cost p (p^2+1) + (((p:ℝ)^2-1)*((p:ℝ)^2-e)/2)*(B (p^2+1)-1) ≤ base p := by
  obtain ⟨hs,_,hm,_,_⟩ := paramEq hp
  have h : 3 ≤ p^2 := by nlinarith
  have m : Fintype.card F - 1 = (p+1)*(p-1) := by rw [hF];exact hm
  have s : (Fintype.card F+1)*(p+1) = classes p := by rw [hF];rfl
  constructor
  · have t := design (by omega : 2 ≤ p-1) hs h (0:F) (univ.erase (0,0))
      (fun w hw => (linearSize w (mem_erase.mp hw).1).trans hF) _ m s
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_prod,hF,
      Nat.cast_sub (by nlinarith : 1 ≤ p^2*p^2)] at t
    push_cast at t
    unfold cost base
    convert t using 2; ring
  have t := design (by omega : 2 ≤ p-1) hs (by omega : 3 ≤ p^2+1) (1:F) (good F)
    (fun w hw => by rw [quadSize hw,hF]) _ m s
  have b := goodCount e he
  rw [hF] at b
  have l : ((p:ℝ)^2-1)*((p:ℝ)^2-e)/2 ≤ (good F).card := by
    have g : ((p^2-1:ℕ):ℝ)*((p^2-e:ℕ):ℝ) ≤ 2*(good F).card := by exact_mod_cast b
    rw [Nat.cast_sub (by omega : 1 ≤ p^2)] at g
    push_cast at g
    by_cases z : e ≤ p^2
    · rw [Nat.cast_sub z] at g;push_cast at g; linarith
    have z' : (p:ℝ)^2 ≤ e := by exact_mod_cast (lt_of_not_ge z).le
    have p' : (4:ℝ) ≤ p := by exact_mod_cast hp
    exact le_trans (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by nlinarith) (by linarith)) (by norm_num)) (by positivity)
  exact (add_le_add_right (mul_le_mul_of_nonneg_right l (posB (by omega : 2 ≤ p^2+1))) _).trans t

theorem attainable {p : ℕ} (hp : 4 ≤ p) (pp : IsPrimePow p) :
    cost p (p^2) + ((p:ℝ)^4-1)*(B (p^2)-1) ≤ base p ∧
    cost p (p^2+1) + (((p:ℝ)^2-1)^2/2)*(B (p^2+1)-1) ≤ base p := by
  obtain ⟨b,j,hb,hj,rfl⟩ := (isPrimePow_nat_iff p).mp pp
  let _ : Fact b.Prime := ⟨hb⟩
  let _ : Fintype (GaloisField b (j*2)) := Fintype.ofFinite _
  have h : Fintype.card (GaloisField b (j*2)) = (b^j)^2 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card b (n:=j*2) (by omega),pow_mul]
  have t := both hp h 1 (.inl rfl)
  rw [Nat.cast_one,← sq ((↑(b^j : ℕ) : ℝ)^2-1)] at t
  exact t
end Transition
