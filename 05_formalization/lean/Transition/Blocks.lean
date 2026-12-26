import Support
import Transition.Mixed
open Finset Note
open scoped Classical
noncomputable section
namespace Transition
variable {X : Type} [Fintype X] [DecidableEq X]
def allow (g : SimpleGraph X) (k : ℕ) (Q : Finset X) :=
  Q.card = 2 ∨ optimal g Q ∨ (k ≤ Q.card ∧ ∃ D, optimal g D ∧ Q ⊆ D)
def legal (g : SimpleGraph X) (k : ℕ) (P : Finset (Finset X)) :=
  g.IsCliquePartition P ∧ ∀ Q ∈ P, allow g k Q
def price (g : SimpleGraph X) (k : ℕ) := sInf {n | ∃ P, legal g k P ∧ P.card = n}
lemma upper {g : SimpleGraph X} {k P} (p : legal g k P) : price g k ≤ P.card :=
  Nat.sInf_le (show P.card ∈ {n | ∃ D, legal g k D ∧ D.card = n} from ⟨P,p,rfl⟩)

open Note.Pad
lemma pricePad {g : SimpleGraph X} (o : X) {r : ℕ}
    (e : (pad g o r).fracCliquePartitionNumber = g.fracCliquePartitionNumber + r)
    {k : ℕ} (hk : 3 ≤ k) {P} (p : legal g k P) :
    price (pad g o r) k = price g k + r := by
  have liftP (A) : legal (pad g o r) k (plus r o A) ↔ legal g k A := by
    unfold legal
    rw [parts]
    apply and_congr_right
    intro _
    have sub (B D : Finset X) : old r B ⊆ old r D ↔ B ⊆ D := by
      constructor
      · intro h x a
        have := h (show Sum.inl x ∈ old r B by simp [old,a])
        simpa [old] using this
      intro u; exact image_mono _ u
    constructor
    · intro h B m
      have t := h (old r B) (mem_union_left _ (mem_image.mpr ⟨B,m,rfl⟩))
      unfold allow at *
      rw [co,oldOpt e] at t
      rcases t with a|a|⟨a,D,d,u⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      right; right; refine ⟨a,?_⟩
      by_cases ex : ∃ C, D = old r C
      · obtain ⟨C,rfl⟩ := ex
        exact ⟨C,(oldOpt e C).mp d,(sub _ _).mp u⟩
      have l : k ≤ D.card := a.trans (by rw [← co (r:=r) B]; exact card_le_card u)
      obtain ⟨z,zp,_,hz⟩ := d
      obtain ⟨ez,_⟩ := pull zp
      have z0 : ¬∃ i, D = leaf o i := by
        rintro ⟨i,rfl⟩;rw [lc] at l;omega
      rw [ez,other _ ex z0] at hz
      exact (lt_irrefl _ hz).elim
    intro h Q m
    rcases mem_union.mp m with a|a
    · obtain ⟨B,mb,rfl⟩ := mem_image.mp a
      unfold allow;rw [co,oldOpt e]
      exact (h B mb).imp_right (Or.imp_right (fun ⟨l,D,d,u⟩ => ⟨l,old r D,(oldOpt e D).mpr d,(sub _ _).mpr u⟩))
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact Or.inl (lc _)
  obtain ⟨A,a,t⟩ : ∃ A, legal g k A ∧ A.card = price g k :=
    Nat.sInf_mem (show {n | ∃ D, legal g k D ∧ D.card = n}.Nonempty from ⟨_,P,p,rfl⟩)
  have l : IsLeast {n | ∃ D, legal (pad g o r) k D ∧ D.card = n} (price g k+r) := by
    refine ⟨⟨_,(liftP A).mpr a,by rw [size,t]⟩,?_⟩
    rintro _ ⟨D,d,rfl⟩;obtain ⟨B,rfl⟩ := exhaust d.1
    rw [size];exact Nat.add_le_add_right (upper ((liftP B).mp d)) _
  exact l.csInf_eq

variable {s q k : ℕ}
def start (s q : ℕ) : ℝ := s + (q:ℝ)^2 * B s
lemma start_eq (s q : ℕ) : start s q = B (s*q)+(s:ℝ)*q-s*(B (q+1)-1) := by
  unfold start B;push_cast;ring

def packing (k : ℕ) (A : Finset (Finset (V s q))) :=
  (∀ Q ∈ A, k ≤ Q.card ∧ ∃ f, Q ⊆ T f) ∧
  (∀ Q ∈ A, ∀ R ∈ A, Q ≠ R → (Q ∩ R).card ≤ 1)

lemma feasible (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (hk : 3 ≤ k)
    {D : Finset (Finset (V s q))} (d : packing k D) :
    ∃ P, legal (G s q) k P ∧ (P.card : ℝ) + ∑ Q ∈ D, save Q = start s q := by
  let L := univ.image (H q : Fin s → _)
  have l (Q) (m : Q ∈ L) : ∃ i, Q = H q i := by simpa [L,eq_comm] using m
  have mixed {Q} (a : Q ∈ D) (i : Fin s) {x y : V s q}
      (u : x ∈ Q) (v : y ∈ Q) (g : x ∈ H q i) (j : y ∈ H q i) : x = y := by
    obtain ⟨f,h⟩ := (d.1 Q a).2
    have b := h u;have c := h v
    rcases x with ⟨x,w⟩|x <;> rcases y with ⟨y,z⟩|y <;>
      simp [H,T,Note.c,Note.h] at b c g j ⊢; grind
  have dis : Disjoint L D := by
    rw [disjoint_left];intro Q m a
    obtain ⟨i,rfl⟩ := l Q m
    obtain ⟨f,hf⟩ := (d.1 _ a).2
    exact th f i (hf (by simp))
  have cl : ∀ Q ∈ L ∪ D, 2 ≤ Q.card ∧ (G s q).IsClique (Q : Set _) := by
    intro Q m
    rcases mem_union.mp m with a|a
    · obtain ⟨i,rfl⟩ := l Q a;exact ⟨by rw [hc];omega,Hcl _⟩
    obtain ⟨b,f,h⟩ := d.1 Q a
    exact ⟨by omega,(Tcl f).subset (fun _ m => h m)⟩
  obtain ⟨P,p,sub,rest⟩ := complete cl (by
    intro Q m R n x a y b ne u v
    rcases mem_union.mp m with c|c <;> rcases mem_union.mp n with e|e
    · obtain ⟨i,rfl⟩ := l Q c;obtain ⟨j,rfl⟩ := l R e
      rcases x with ⟨x,w⟩|x <;> simp [H,Note.c,Note.h] at a u ⊢ <;> grind
    · obtain ⟨i,rfl⟩ := l Q c; exact (ne (mixed e i u v a b)).elim
    · obtain ⟨i,rfl⟩ := l R e; exact (ne (mixed c i a b u v)).elim
    by_contra z
    exact ne (card_le_one.mp (d.2 Q c R e z) _ (mem_inter.mpr ⟨a,u⟩) _ (mem_inter.mpr ⟨b,v⟩)))
  refine ⟨P,⟨p,?_⟩,?_⟩
  · intro Q m
    by_cases z : Q ∈ L ∪ D
    · rcases mem_union.mp z with a|a
      · exact Or.inr (Or.inl ((support_iff hq hs _).mpr (Or.inl (l Q a))))
      obtain ⟨b,f,h⟩ := d.1 Q a
      exact Or.inr (Or.inr ⟨b,T f,(support_iff hq hs _).mpr (Or.inr ⟨f,rfl⟩),h⟩)
    exact Or.inl (rest Q m z)
  have g := count p
  have t : ∑ Q ∈ L ∪ D, save Q = ∑ Q ∈ P, save Q := by
    apply sum_subset sub; intro Q m a;rw [save,rest Q m a];norm_num [B]
  rw [← t,sum_union dis,Hsum,edgeCount hq (by nlinarith)] at g
  rw [start_eq];linarith

lemma extract (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (hk : q+2 ≤ k) (ks : k ≤ s) :
    ∃ D : Finset (Finset (V s q)), packing k D ∧
      start s q ≤ (price (G s q) k : ℝ) + ∑ Q ∈ D, save Q := by
  obtain ⟨A,a,_⟩ := feasible hq hs (k:=k) (by omega) (D:=∅) (by simp [packing])
  obtain ⟨P,p,e⟩ : ∃ P, legal (G s q) k P ∧ P.card = price (G s q) k :=
    Nat.sInf_mem (show {n | ∃ D, legal (G s q) k D ∧ D.card = n}.Nonempty from ⟨_,A,a,rfl⟩)
  let D := P.filter fun Q => k ≤ Q.card
  let L := univ.image (H q : Fin s → _)
  have pack : packing k D := by
    constructor
    · intro Q m
      obtain ⟨u,v⟩ := mem_filter.mp m
      refine ⟨v,?_⟩
      obtain ⟨R,r,h⟩ : ∃ R, optimal (G s q) R ∧ Q ⊆ R := by
        rcases p.2 Q u with b|b|b
        · omega
        · exact ⟨Q,b,Subset.rfl⟩
        exact b.2
      rcases (support_iff hq hs _).mp r with ⟨i,rfl⟩|⟨f,rfl⟩
      · have t := card_le_card h;rw [hc] at t;omega
      exact ⟨f,h⟩
    intro Q m R n z
    rw [card_le_one]
    intro x u y v;by_contra ne
    exact z (uniquePair p.1 (mem_filter.mp m).1 (mem_filter.mp n).1 ne
      (mem_inter.mp u).1 (mem_inter.mp v).1 (mem_inter.mp u).2 (mem_inter.mp v).2)
  refine ⟨D,pack,?_⟩
  have dis : Disjoint L D := by
    rw [disjoint_left];intro Q m b
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    have h := (mem_filter.mp b).2;rw [hc] at h;omega
  have t : ∑ Q ∈ P, save Q ≤ ∑ Q ∈ L ∪ D, save Q := by
    have z : ∑ Q ∈ L ∪ D, save Q = ∑ Q ∈ P ∪ (L ∪ D), save Q := by
      apply sum_subset subset_union_right
      intro Q m b
      have u := (mem_union.mp m).resolve_right b
      have w : ¬ k ≤ Q.card := fun i => b (mem_union_right _ (mem_filter.mpr ⟨u,i⟩))
      rcases p.2 Q u with h|h|h
      · rw [save,h];norm_num [B]
      · rcases (support_iff hq hs _).mp h with ⟨i,rfl⟩|⟨f,rfl⟩
        · exact (b (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))).elim
        rw [tcard] at w;omega
      exact (w h.1).elim
    rw [z];apply sum_le_sum_of_subset_of_nonneg subset_union_left
    intro Q m b;apply posB
    rcases mem_union.mp ((mem_union.mp m).resolve_left b) with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h;rw [hc];omega
    exact p.1.two_le Q (mem_filter.mp h).1
  rw [sum_union dis,Hsum] at t
  have g := count p.1
  rw [edgeCount hq (by omega),e] at g
  rw [start_eq];linarith
end Transition
