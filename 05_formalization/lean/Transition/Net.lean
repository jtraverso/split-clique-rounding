import Transition.Blocks
open Finset Note Note.Pad
open scoped Classical
noncomputable section
namespace Transition
variable {s q : ℕ}
abbrev Y (s q r : ℕ) := V s q ⊕ Fin r
def center (hs : 2 ≤ s) (hq : 2 ≤ q) : V s q := c ⟨0,by omega⟩ ⟨0,by omega⟩
def net (hs : 2 ≤ s) (hq : 2 ≤ q) (r : ℕ) := pad (G s q) (center hs hq) r

theorem splitConnected (hs : 2 ≤ s) (hq : 2 ≤ q) (r : ℕ) : Split (net hs hq r) ∧ (net hs hq r).Connected := by
  let k (x : U s q) : Y s q r := Sum.inl (.inl x)
  let K := Set.range k
  have a : (net hs hq r).IsClique K := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne;exact (show x ≠ y from fun e => ne (congrArg k e))
  refine ⟨⟨K,a,?_⟩,?_⟩
  · rintro ((x|x)|x) u ((y|y)|y) v <;> simp [K,k,net,pad,G,rel,adj,center,c] at *
  let z : Y s q r := Sum.inl (center hs hq)
  have all (x : U s q) : (net hs hq r).Reachable (k x) z := by
    by_cases e : k x = z
    · rw [e]
    exact (a ⟨x,rfl⟩ ⟨_,rfl⟩ e).reachable
  have reach (v : Y s q r) : (net hs hq r).Reachable v z := by
    rcases v with (x|i)|l
    · exact all x
    · let x : U s q := (i,⟨0,by omega⟩)
      exact (show (net hs hq r).Adj (.inl (.inr i)) (k x) from rfl).reachable.trans (all x)
    exact (show (net hs hq r).Adj (.inr l) z from rfl).reachable
  let inst : Nonempty (Y s q r) := ⟨z⟩
  exact ⟨fun u v => (reach u).trans (reach v).symm⟩


theorem graphData (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (sp : 2 ≤ s) (r : ℕ) :
    Fintype.card (Y s q r) = s*q+s+r ∧
    (GapExtremal.E2 (net sp hq r):ℝ) = B (s*q)+(s:ℝ)*q+r ∧
    (net sp hq r).cliquePartitionNumber = s*q+1+r ∧
    (net sp hq r).fracCliquePartitionNumber = (s:ℝ)+(q:ℝ)^2+r ∧
    ∀ k ≥ 3, price (net sp hq r) k = price (G s q) k+r := by
  have e : (net sp hq r).fracCliquePartitionNumber =
      (G s q).fracCliquePartitionNumber + r :=
    padFrac (primal hq hs) ((total hq).trans (fractional hq hs).symm)
  refine ⟨by simp [Y,V],?_,by rw [net,padCP,integral hq sp],by rw [e,fractional hq hs],?_⟩
  · have p := bigPart hq sp
    have id := GapExtremal.sum_choose_of_partition (net sp hq r)
      ((parts (o:=center sp hq) (r:=r)).mpr p)
    rw [plus,sum_union (dis _),sum_image oi.injOn,sum_image li.injOn] at id
    simp only [co,lc,Nat.choose_self,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
      GapExtremal.sum_choose_of_partition _ p] at id
    rw [← id,Nat.cast_add,edgeCount hq sp]
  intro k hk
  obtain ⟨P,p,_⟩ := feasible hq hs hk (D:=∅) (by simp [packing])
  exact pricePad _ e hk p
end Transition
