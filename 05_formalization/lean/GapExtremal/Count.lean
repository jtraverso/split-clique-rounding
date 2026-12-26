/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license.
Authors: Juan Pablo Traverso Gianini
-/
module

public import GapExtremal.Defs
public import Mathlib.Tactic

/-!
# Packings and completion by loose edges (ledger L1.1)

For any graph `G`, with `E2 G` the number of edges (as 2-cliques):

* `card_eq_of_partition`: a clique partition `P` has `|P| = E2 - ∑_{Q ∈ P} (C(|Q|,2) - 1)`;
* `cpStar_le_completion`: a fractional clique packing `z` (loads `≤ 1`) gives
  `cp* ≤ E2 - ∑ z_k (C(|C_k|,2) - 1)`.

Adapted from the B16 tournament development (`Framework.lean`: `completion`, `completion_isFrac`,
`completion_sum`), generalised from `graph m` to an arbitrary `SimpleGraph`.
-/

@[expose] public section

namespace GapExtremal

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- Number of edges, counted as two-element cliques. -/
noncomputable def E2 : ℕ := ((G.cliqueSets).filter (fun Q => Q.card = 2)).card

theorem isClq_pair {u v : V} (h : G.Adj u v) : IsClq G {u, v} := by
  refine ⟨by rw [card_pair h.ne], ?_⟩
  intro a ha b hb hab
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact h
  · exact h.symm
  · exact absurd rfl hab

theorem mem_cliques {Q : Finset V} : Q ∈ G.cliqueSets ↔ IsClq G Q :=
  mem_cliqueSets_iff_isClq

/-- A two-element subset of a clique is a 2-clique. -/
theorem isClq_of_sub {Q e : Finset V} (hQ : IsClq G Q) (he : e ⊆ Q) (h2 : e.card = 2) :
    IsClq G e := ⟨h2.ge, fun u hu v hv huv => hQ.2 u (he hu) v (he hv) huv⟩

theorem pair_of_card_two {e : Finset V} (h2 : e.card = 2) : ∃ u v, u ≠ v ∧ e = {u, v} := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
  exact ⟨u, v, huv, rfl⟩

/-- In a clique partition, `∑ C(|Q|,2) = E2`. -/
theorem sum_choose_of_partition {P : Finset (Finset V)} (hP : G.IsCliquePartition P) :
    ∑ Q ∈ P, Q.card.choose 2 = E2 G := by
  classical
  have hcount : ∀ Q ∈ P, Q.card.choose 2 = (Q.powersetCard 2).card := fun Q _ =>
    (Finset.card_powersetCard 2 Q).symm
  rw [Finset.sum_congr rfl hcount, ← Finset.card_sigma]
  unfold E2
  refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
  · rintro ⟨Q, e⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx
    rw [Finset.mem_filter, mem_cliques]
    exact ⟨isClq_of_sub G (isClq_iff.mpr ⟨hP.two_le Q hx.1, hP.isClique Q hx.1⟩) hx.2.1 hx.2.2, hx.2.2⟩
  · rintro ⟨Q, e⟩ hx ⟨Q', e'⟩ hx' (h : e = e')
    subst h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx hx'
    obtain ⟨u, v, huv, rfl⟩ := pair_of_card_two hx.2.2
    have hadj : G.Adj u v := hP.isClique Q hx.1 (hx.2.1 (by simp)) (hx.2.1 (by simp)) huv
    obtain ⟨R, -, hR⟩ := hP.existsUnique u v hadj
    have h1 := hR Q ⟨hx.1, hx.2.1 (by simp), hx.2.1 (by simp)⟩
    have h2 := hR Q' ⟨hx'.1, hx'.2.1 (by simp), hx'.2.1 (by simp)⟩
    rw [h1, h2]
  · intro e he
    rw [Finset.mem_filter, mem_cliques] at he
    obtain ⟨u, v, huv, rfl⟩ := pair_of_card_two he.2
    have hadj : G.Adj u v := he.1.2 u (by simp) v (by simp) huv
    obtain ⟨Q, ⟨hQ, hu, hv⟩, -⟩ := hP.existsUnique u v hadj
    refine ⟨⟨Q, {u, v}⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_powersetCard]
    refine ⟨hQ, ?_, he.2⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

/-- **Integer side of L1.1.** -/
theorem card_eq_of_partition {P : Finset (Finset V)} (hP : G.IsCliquePartition P) :
    (P.card : ℤ) = E2 G - ∑ Q ∈ P, (((Q.card.choose 2 : ℕ) : ℤ) - 1) := by
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_choose_of_partition G hP]
  simp
