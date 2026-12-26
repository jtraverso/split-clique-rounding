import Support.Face
import Support.Fill
import Support.Rank
import GapExtremal.Count
import Mathlib.Data.Nat.Choose.Cast
open Finset
noncomputable section
namespace Note
variable {s q : ℕ}

open scoped Classical

def B (n : ℕ) : ℝ := (n:ℝ)*(n-1:ℝ)/2
def save (Q : Finset (V s q)) := B Q.card - 1
lemma posB {k : ℕ} (hk : 2 ≤ k) : 0 ≤ B k - 1 := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold B; nlinarith

theorem integral (hq : 2 ≤ q) (hs : 2 ≤ s) :
    (G s q).cliquePartitionNumber = s*q+1 :=
  SimpleGraph.cliquePartitionNumber_eq_of (fun _ p => rankBound hq hs p)
    ⟨_,bigPart hq hs,bigCard.le⟩

lemma count {P} (p : (G s q).IsCliquePartition P) :
    (P.card : ℝ) + ∑ Q ∈ P, save Q = GapExtremal.E2 (G s q) := by
  simp only [save,B,← Nat.cast_choose_two,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    ← Nat.cast_sum,GapExtremal.sum_choose_of_partition (G s q) p]
  ring

theorem edgeCount (hq : 2 ≤ q) (hs : 2 ≤ s) :
    (GapExtremal.E2 (G s q) : ℝ) = B (s*q)+(s:ℝ)*q := by
  rw [← count (bigPart hq hs),bigCard,sum_eq_single_of_mem (core s q) (by simp [big])]
  · rw [save,coreCard];push_cast;ring
  intro Q m ne
  obtain ⟨u,_,rfl⟩ := mem_image.mp ((mem_insert.mp m).resolve_left ne)
  rw [save,card_pair (by simp [h])];norm_num [B]

def target (s q : ℕ) := (s:ℝ) + q + ((q:ℝ)^2-q)*B s

lemma identity : B (s*q)+(s:ℝ)*q =
    target s q + ((s:ℝ)*(B (q+1)-1) + q*(B s-1)) := by
  unfold target B;push_cast;ring

lemma Hsum : ∑ Q ∈ univ.image (H q : Fin s → _), save Q = (s:ℝ)*(B (q+1)-1) := by
  rw [sum_image]
  · simp [save,hc];ring
  intro i _ j _ e
  have a : h i ∈ H q j := by rw [← e]; simp
  simpa using a

theorem lowRestricted (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) {P} (p : restricted (G s q) P) :
    target s q ≤ P.card := by
  have sp : 2 ≤ s := by nlinarith
  let D := P.filter fun Q => ∃ f, Q = T f
  let L := univ.image (H q : Fin s → _)
  have d : D.card ≤ q := code hs hq p.1 D (filter_subset _ _) fun _ m => (mem_filter.mp m).2
  have dis : Disjoint L D := by
    rw [disjoint_left]; intro Q m a
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨f,e⟩ := (mem_filter.mp a).2
    exact th f i (by rw [← e];simp)
  have z : ∑ Q ∈ P, save Q ≤ ∑ Q ∈ L ∪ D, save Q := by
    have aux : ∑ Q ∈ P ∪ (L ∪ D), save Q = ∑ Q ∈ L ∪ D, save Q := by
      symm; apply sum_subset subset_union_right
      intro Q m a
      have t := (mem_union.mp m).resolve_right a
      rcases p.2 Q t with e|e
      · simp [save,e,B];norm_num
      rcases (support_iff hq hs Q).mp e with ⟨i,rfl⟩|e
      · exact (a (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))).elim
      exact (a (mem_union_right _ (mem_filter.mpr ⟨t,e⟩))).elim
    rw [← aux]; apply sum_le_sum_of_subset_of_nonneg subset_union_left
    intro Q m bad; apply posB
    rcases mem_union.mp ((mem_union.mp m).resolve_left bad) with a|b
    · obtain ⟨i,_,rfl⟩ := mem_image.mp a; rw [hc];omega
    exact p.1.two_le Q (mem_filter.mp b).1
  have t : ∑ Q ∈ D, save Q = (D.card:ℝ)*(B s-1) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl;intro Q m
    obtain ⟨f,rfl⟩ := (mem_filter.mp m).2; rw [save,tcard]
  rw [sum_union dis,t,Hsum] at z
  have e := count p.1
  rw [edgeCount hq sp,identity] at e
  linarith [mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ q by exact_mod_cast d) (posB sp)]

theorem witness (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) :
    ∃ P, restricted (G s q) P ∧ (P.card : ℝ) ≤ target s q := by
  have sp : 2 ≤ s := by nlinarith
  obtain ⟨P,p,sub,l⟩ := aPack hq sp
  refine ⟨P,⟨p,?_⟩,?_⟩
  · intro Q m
    by_cases a : Q ∈ A s q
    · right; rw [support_iff hq hs];rcases (aForm Q).mp a with e|⟨i,e⟩
      · exact Or.inl e
      exact Or.inr ⟨_,e⟩
    exact Or.inl (l Q m a)
  let F := fun a : Fin q => T (fun _ : Fin s => a)
  have e : ∑ Q ∈ P, save Q = ∑ Q ∈ A s q, save Q := by
    symm;apply sum_subset sub
    intro Q m a;rw [save,l Q m a];norm_num [B]
  have dis : Disjoint (univ.image (H q : Fin s → _)) (univ.image F) := by
    rw [disjoint_left];intro Q m a
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨b,_,z⟩ := mem_image.mp a
    exact th (fun _ : Fin s => b) i (by change h i ∈ F b;rw [z];simp)
  have t : ∑ Q ∈ univ.image F, save Q = (q:ℝ)*(B s-1) := by
    rw [sum_image]
    · simp [F,save,tcard];ring
    intro a _ b _ eq
    let i : Fin s := ⟨0,by omega⟩
    have j : c i a ∈ F b := by rw [← eq];simp [F]
    simpa [F,eq_comm] using j
  have g := count p
  rw [edgeCount hq sp,identity,e,A,sum_union dis,Hsum,t] at g
  linarith

theorem restrictedValue (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) :
    (sop (G s q) : ℝ) = target s q := by
  obtain ⟨P,p,e⟩ := witness hq hs
  have l : IsLeast {k | ∃ D, restricted (G s q) D ∧ D.card = k} P.card := by
    refine ⟨⟨P,p,rfl⟩,?_⟩;rintro _ ⟨D,d,rfl⟩
    exact_mod_cast e.trans (lowRestricted hq hs d)
  rw [sop,l.csInf_eq];exact le_antisymm e (lowRestricted hq hs p)

