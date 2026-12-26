import Transition.Blocks
open Note Finset
open scoped Classical
noncomputable section
namespace Transition
variable {s q k : ℕ}

lemma coreCross (Q : Finset (V s q)) (hn : ∀ i, h i ∉ Q) :
    cross Q / 2 ≤ B Q.card := by
  have total : ∑ i, n Q i = (Q.card:ℝ) := by
    have a : ∑ x : V s q, I Q x = (Q.card:ℝ) := by simp [I]
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at a
    have z : ∑ i : Fin s, I Q (Sum.inr i) = 0 := by
      apply sum_eq_zero; intro i _
      change I Q (h i) = 0; simp [I,hn]
    rw [z,add_zero] at a
    exact a
  have u (i : Fin s) : ∑ j ∈ univ.erase i, n Q i*n Q j ≤ n Q i*(Q.card-1:ℝ) := by
    rw [← mul_sum,sum_erase_eq_sub (mem_univ _),total]
    by_cases l : n Q i = 0
    · simp [l]
    apply mul_le_mul_of_nonneg_left _ (low Q i)
    apply sub_le_sub_left
    rw [occ] at l ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp l)
  have g := sum_le_sum (s:=univ) (fun i _ => u i)
  rw [← sum_mul,total] at g
  exact div_le_div_of_nonneg_right g (by norm_num)

theorem packingIdentity (hq : 2 ≤ q) (hs : 2*q^2 ≤ s) (hk : 3 ≤ k) (ks : k ≤ s) :
    IsGreatest {w : ℝ | ∃ D : Finset (Finset (V s q)), packing k D ∧
      w = ∑ Q ∈ D, save Q} (start s q - price (G s q) k) := by
  have up : ∀ w ∈ {w : ℝ | ∃ D : Finset (Finset (V s q)), packing k D ∧
      w = ∑ Q ∈ D, save Q}, w ≤ start s q - price (G s q) k := by
    rintro _ ⟨D,d,rfl⟩
    obtain ⟨P,p,eq⟩ := feasible hq hs hk d
    have u : (price (G s q) k : ℝ) ≤ P.card := by exact_mod_cast upper p
    linarith
  obtain ⟨A,a,_⟩ := feasible hq hs hk (D:=∅) (by simp [packing])
  obtain ⟨P,p,e⟩ : ∃ P, legal (G s q) k P ∧ P.card = price (G s q) k :=
    Nat.sInf_mem (show {n | ∃ D, legal (G s q) k D ∧ D.card = n}.Nonempty from ⟨_,A,a,rfl⟩)
  let t := fun Q : Finset (V s q) => k ≤ Q.card ∧ ∃ f, Q ⊆ T f
  let D := P.filter t
  have pack : packing k D := by
    refine ⟨fun _ m => (mem_filter.mp m).2,?_⟩
    intro Q m R l ne; rw [card_le_one]
    intro x u y v;by_contra z
    exact ne (uniquePair p.1 (mem_filter.mp m).1 (mem_filter.mp l).1 z
      (mem_inter.mp u).1 (mem_inter.mp v).1 (mem_inter.mp u).2 (mem_inter.mp v).2)
  refine ⟨⟨D,pack,le_antisymm ?_ (up _ ⟨D,pack,rfl⟩)⟩,fun _ m => up _ m⟩
  have qp : 0 < (q:ℝ) := by positivity
  have row (Q) (m : Q ∈ P) :
      cross Q / 2 + legs Q / q ≤ 1 + if t Q then save Q else 0 := by
    have g : 0 ≤ if t Q then save Q else 0 := by
      split
      · exact posB (p.1.two_le _ m)
      exact le_rfl
    by_cases a : ∃ i, h i ∈ Q
    · obtain ⟨i,u⟩ := a
      obtain ⟨z,_,l,_⟩ := hostStats (p.1.isClique Q m) u
      rw [z,l,zero_div,zero_add]
      exact ((div_le_one qp).mpr (high Q i)).trans (le_add_of_nonneg_right g)
    push Not at a
    have z : legs Q = 0 := by simp [legs,I,a]
    rw [z,zero_div,add_zero]
    by_cases tv : t Q
    · rw [ite_eq_left tv,save];linarith [coreCross Q a]
    rw [ite_eq_right tv,add_zero]
    have ok : Q.card = 2 ∨ ∃ i, Q ⊆ H q i := by
      rcases p.2 _ m with l|l|⟨u,C,c,d⟩
      · exact Or.inl l
      · rcases (support_iff hq hs Q).mp l with ⟨i,rfl⟩|⟨f,rfl⟩
        · exact Or.inr ⟨i,Subset.rfl⟩
        exact (tv ⟨by rw [tcard];omega, f,Subset.rfl⟩).elim
      rcases (support_iff hq hs C).mp c with ⟨i,rfl⟩|⟨f,rfl⟩
      · exact Or.inr ⟨i,d⟩
      exact (tv ⟨u,f,d⟩).elim
    rcases ok with l|⟨i,sub⟩
    · have tt := coreCross Q a;norm_num [l,B] at tt;exact tt
    have u : cross Q = 0 := by
      have single (j) (ne : j ≠ i) : n Q j = 0 := by
        unfold n;apply sum_eq_zero;intro x _
        have no : c j x ∉ Q := fun m => ne ((mc i j x).mp (sub m)).symm
        simp [I,no]
      apply sum_eq_zero;intro j _
      apply sum_eq_zero;intro l h
      by_cases eq : j = i
      · subst j;rw [single l (mem_erase.mp h).1,mul_zero]
      rw [single j eq,zero_mul]
    rw [u];norm_num
  have z := sum_le_sum row
  have pair := moments p.1.isFracCliquePartition
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter] at pair
  rw [sum_add_distrib,← sum_div,← sum_div,sum_add_distrib,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one,e,pair.1,pair.2.2] at z
  rw [mul_div_cancel_right₀ _ qp.ne'] at z
  unfold start B D
  linarith
end Transition
