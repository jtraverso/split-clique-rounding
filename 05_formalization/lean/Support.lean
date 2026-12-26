import Support.Pad
import Support.Cost
import Mathlib.Data.Nat.Find
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
open Finset
noncomputable section
namespace Note
variable {s q : ℕ}

open Pad
open scoped Classical
def N (a : ℕ) := 2*a^2*(a+1)
lemma step {k n : ℕ} (hk : 2 ≤ k) (hn : N k ≤ n) :
    ∃ q r : ℕ, k ≤ q ∧ n = N q + r ∧ r ≤ 12*q^2 := by
  have lower (a : ℕ) : a ≤ N a := by unfold N;nlinarith [Nat.zero_le (a^3)]
  let P := fun a => N a ≤ n
  let q := Nat.findGreatest P n
  have t : k ≤ q := Nat.le_findGreatest ((lower _).trans hn) (show P k from hn)
  have u : N q ≤ n := Nat.findGreatest_spec ((lower _).trans hn) (show P k from hn)
  have v : n < N (q+1) := by
    by_contra! l
    exact Nat.findGreatest_is_greatest (P:=P) (n:=n) (Nat.lt_succ_self q) ((lower _).trans l) l
  refine ⟨q,n-N q,t,by omega,?_⟩
  have e : N (q+1) ≤ N q + 12*q^2 := by unfold N;nlinarith [show 2 ≤ q by omega]
  omega

def E (q r : ℕ) := B (2*q^2*q) + ((2*q^2:ℕ):ℝ)*q+r
def J (q r : ℕ) := target (2*q^2) q + r
def D (q : ℕ) := ((2*q^2*q+1:ℕ):ℝ) - (((2*q^2:ℕ):ℝ)+(q:ℝ)^2)
lemma rates (hq : 2 ≤ q) {r : ℕ} (hr : r ≤ 12*q^2) :
    0 < E q r ∧ 0 ≤ E q r - J q r ∧ (q:ℝ)*(E q r-J q r) ≤ 2*E q r ∧
    0 ≤ ((N q:ℝ)+r)-D q ∧ (q:ℝ)*(((N q:ℝ)+r)-D q) ≤ 9*((N q:ℝ)+r) := by
  have a : (2:ℝ) ≤ q := by exact_mod_cast hq
  have b : (r:ℝ) ≤ 12*(q:ℝ)^2 := by exact_mod_cast hr
  have t : 0 ≤ (r:ℝ) := by positivity
  have p : 0 < (q:ℝ) := by linarith
  have l (i : ℕ) : 2*(q:ℝ)^i ≤ (q:ℝ)^(i+1) := by rw [pow_succ,mul_comm];exact mul_le_mul_of_nonneg_left a (by positivity)
  unfold E J D target B N
  push_cast
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    (have l1 := l 1; have l2 := l 2; have l3 := l 3; have l4 := l 4; have l5 := l 5
     norm_num at l1 l2 l3 l4 l5
     linarith only [l1,l2,l3,l4,l5,a,t,p,mul_le_mul_of_nonneg_left b p.le,mul_nonneg p.le t])

abbrev W (q r : ℕ) := V (2*q^2) q ⊕ Fin r
def root (hq : 2 ≤ q) : V (2*q^2) q := c ⟨0,by nlinarith⟩ ⟨0,by omega⟩
def graph (hq : 2 ≤ q) (r : ℕ) := pad (G (2*q^2) q) (root hq) r

def Split {X : Type} (g : SimpleGraph X) :=
  ∃ K : Set X, g.IsClique K ∧ ∀ u, u ∉ K → ∀ v, v ∉ K → ¬g.Adj u v

theorem splitConnected (hq : 2 ≤ q) (r : ℕ) : Split (graph hq r) ∧ (graph hq r).Connected := by
  let k (x : U (2*q^2) q) : W q r := Sum.inl (.inl x)
  let K := Set.range k
  have a : (graph hq r).IsClique K := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ne;exact (show x ≠ y from fun e => ne (congrArg k e))
  refine ⟨⟨K,a,?_⟩,?_⟩
  · rintro ((x|x)|x) u ((y|y)|y) v <;> simp [K,k,graph,pad,G,rel,adj,root,c] at *
  let z : W q r := Sum.inl (root hq)
  have all (x : U (2*q^2) q) : (graph hq r).Reachable (k x) z := by
    by_cases e : k x = z
    · rw [e]
    exact (a ⟨x,rfl⟩ ⟨_,rfl⟩ e).reachable
  have reach (v : W q r) : (graph hq r).Reachable v z := by
    rcases v with (x|i)|l
    · exact all x
    · let x : U (2*q^2) q := (i,⟨0,by omega⟩)
      exact (show (graph hq r).Adj (.inl (.inr i)) (k x) from rfl).reachable.trans (all x)
    exact (show (graph hq r).Adj (.inr l) z from rfl).reachable
  let inst : Nonempty (W q r) := ⟨z⟩
  exact ⟨fun u v => (reach u).trans (reach v).symm⟩

theorem formulas (hq : 2 ≤ q) (r : ℕ) :
    Fintype.card (W q r) = N q+r ∧
    ((GapExtremal.E2 (graph hq r)):ℝ) = E q r ∧
    (sop (graph hq r):ℝ) = J q r ∧
    ((graph hq r).cliquePartitionNumber:ℝ) - (graph hq r).fracCliquePartitionNumber = D q := by
  have sp : 2 ≤ 2*q^2 := by nlinarith
  have e : (graph hq r).fracCliquePartitionNumber =
      (G (2*q^2) q).fracCliquePartitionNumber + r :=
    padFrac (primal hq le_rfl) ((total hq).trans (fractional hq le_rfl).symm)
  refine ⟨by simp [W,V,N];ring,?_,?_,?_⟩
  · let P := big (2*q^2) q
    have p : (G (2*q^2) q).IsCliquePartition P := bigPart hq sp
    have id := GapExtremal.sum_choose_of_partition (graph hq r)
      ((parts (o:=root hq) (r:=r)).mpr p)
    rw [plus,sum_union (dis _),sum_image oi.injOn,sum_image li.injOn] at id
    simp only [co,lc,Nat.choose_self,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
      GapExtremal.sum_choose_of_partition _ p] at id
    rw [← id,Nat.cast_add,edgeCount hq sp];rfl
  · obtain ⟨P,p,b⟩ := witness hq (le_refl (2*q^2))
    have m (D) (d : restricted (G (2*q^2) q) D) : P.card ≤ D.card := by
      exact_mod_cast b.trans (lowRestricted hq le_rfl d)
    rw [graph,padSop e p m,Nat.cast_add,le_antisymm b (lowRestricted hq le_rfl p)];rfl
  rw [e,graph,padCP,integral hq sp,fractional hq le_rfl,Nat.cast_add];unfold D;ring

theorem allOrders {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (q r : ℕ) (hq : 2 ≤ q),
      Fintype.card (W q r) = n ∧ Split (graph hq r) ∧ (graph hq r).Connected ∧
      |(sop (graph hq r):ℝ) / (GapExtremal.E2 (graph hq r):ℝ) - 1| < ε ∧
      |(((graph hq r).cliquePartitionNumber:ℝ) - (graph hq r).fracCliquePartitionNumber) / n - 1| < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (9/ε)
  refine ⟨N (k+2),fun n hn => ?_⟩
  obtain ⟨q,r,le,rfl,hr⟩ := step (show 2 ≤ k+2 by omega) hn
  have hq : 2 ≤ q := by omega
  obtain ⟨a,b,c,d⟩ := formulas hq r
  obtain ⟨ep,x,y,z,t⟩ := rates hq hr
  have u : 9 < (q:ℝ)*ε := (div_lt_iff₀ he).mp (hk.trans_le (by exact_mod_cast (show k ≤ q by omega)))
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have aux (A B : ℝ) (p : 0 < B) (d : 0 ≤ B-A) (v : (q:ℝ)*(B-A) ≤ 9*B) : |A/B-1| < ε := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one p).mpr (by linarith))),neg_sub]
    rw [sub_lt_comm, lt_div_iff₀ p]
    apply lt_of_mul_lt_mul_left _ qp.le
    linarith [mul_lt_mul_of_pos_right u p]
  refine ⟨q,r,hq,a,(splitConnected hq r).1,(splitConnected hq r).2,?_⟩
  rw [b,c,d,Nat.cast_add]
  exact ⟨aux _ _ ep x (by linarith),aux _ _ (by unfold N;positivity) z t⟩

