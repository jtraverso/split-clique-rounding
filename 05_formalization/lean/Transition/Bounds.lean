import Transition.Design
import Transition.Lower
open Note Finset
open scoped Classical
noncomputable section
namespace Transition

theorem lower {p : ℕ} (hp : 4 ≤ p) :
    base p ≤ cost p (p^2+1) + ((p:ℝ)^2*((p:ℝ)^2-1)/2)*(B (p^2+1)-1) := by
  obtain ⟨hs,eq,_,ks,small⟩ := paramEq hp
  have v : (classes p:ℝ)*(↑(p-1:ℕ):ℝ)+1 = (p:ℝ)^4 := by exact_mod_cast eq
  have w : 3*(classes p:ℝ)+1 ≤ (p:ℝ)^4 := by exact_mod_cast small
  have u : (4:ℝ) ≤ p := by exact_mod_cast hp
  have sq : 16 ≤ (p:ℝ)^2 := by nlinarith
  have t := essential (by omega : 2 ≤ p-1) hs (by nlinarith : p-1+2 ≤ p^2+1) ks
    (by push_cast;linarith) (by unfold B;push_cast;nlinarith [sq_nonneg ((p:ℝ)^2-8)])
  unfold base cost
  convert t using 2
  push_cast;ring

theorem exactEven {p : ℕ} (hp : 4 ≤ p) {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (h : Fintype.card F = p^2) (ch : ∀ x : F, x+x = 0) :
    cost p (p^2+1) + ((p:ℝ)^2*((p:ℝ)^2-1)/2)*(B (p^2+1)-1) = base p := by
  have a := (both hp h 0 (.inr ch)).2
  rw [Nat.cast_zero,sub_zero,mul_comm ((p:ℝ)^2-1)] at a
  exact le_antisymm a (lower hp)

theorem exactFour {a : ℕ} (ha : 2 ≤ a) :
    let p := 2^a
    cost p (p^2+1) + ((p:ℝ)^2*((p:ℝ)^2-1)/2)*(B (p^2+1)-1) = base p := by
  let _ : Fintype (GaloisField 2 (a*2)) := Fintype.ofFinite _
  have h : Fintype.card (GaloisField 2 (a*2)) = (2^a)^2 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 (n:=a*2) (by omega),pow_mul]
  apply exactEven (show 2^2 ≤ 2^a from Nat.pow_le_pow_right (by decide) ha) h
  intro x
  rw [← two_mul,show (2 : GaloisField 2 (a*2)) = 0 by
    simpa using (CharP.cast_eq_zero (GaloisField 2 (a*2)) 2),zero_mul]

lemma bounded {p k : ℕ} (hp : 4 ≤ p) (hk : 3 ≤ k) : cost p k ≤ base p := by
  obtain ⟨P,pP,eq⟩ := feasible (by omega : 2 ≤ p-1) (paramEq hp).1 hk (D:=∅) (by simp [packing])
  rw [sum_empty,add_zero] at eq
  unfold cost base;rw [← eq];exact_mod_cast upper pP

lemma tails {p t : ℕ} (hp : 4 ≤ p) (ht : 1 ≤ t) :
    base p ≤ cost p (p^2+t) + (p:ℝ)^4 * ((p:ℝ)^4/(↑(min t p):ℝ)+4*classes p) := by
  obtain ⟨hs,eq,_,_,_⟩ := paramEq hp
  let k := p^2 + min t p
  have kl : p-1+2 ≤ k := by
    have : p+2 ≤ p^2 := by nlinarith
    unfold k;omega
  have ks : k ≤ classes p := by
    unfold k classes;nlinarith [min_le_right t p,Nat.zero_le (p^3)]
  obtain ⟨D,d,z⟩ := extract (by omega : 2 ≤ p-1) hs kl ks
  have v : (classes p:ℝ)*(↑(p-1:ℕ):ℝ)+1 = (p:ℝ)^4 := by exact_mod_cast eq
  have b := tailBound d ((p:ℝ)^2) (↑(min t p):ℝ) (by positivity)
    (by exact_mod_cast (show 0 < min t p by omega)) (by linarith)
    (by unfold k;push_cast;rfl) ks
  rw [← pow_mul] at b
  obtain ⟨P,pP,_⟩ := feasible (by omega : 2 ≤ p-1) hs (k:=p^2+t) (by nlinarith) (D:=∅) (by simp [packing])
  obtain ⟨A,hA,e⟩ : ∃ A, legal (G (classes p) (p-1)) (p^2+t) A ∧
      A.card = price (G (classes p) (p-1)) (p^2+t) :=
    Nat.sInf_mem (show {n | ∃ D, legal (G (classes p) (p-1)) (p^2+t) D ∧ D.card = n}.Nonempty from
      ⟨_,P,pP,rfl⟩)
  have h : legal (G (classes p) (p-1)) k A := by
    refine ⟨hA.1,fun Q m => ?_⟩
    exact (hA.2 Q m).imp_right (Or.imp_right (fun ⟨l,u⟩ => ⟨le_trans (by unfold k;omega) l,u⟩))
  exact z.trans (add_le_add (by unfold cost;rw [← e];exact_mod_cast upper h) b)
end Transition
