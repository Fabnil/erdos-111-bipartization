module

public import Erdos111.Profiles

/-!
# Uniform growth of increments

Keep one finite maximizer of each order. Removing their union leaves a graph
of uncountable chromatic number. Its entire profile bounds the increments of
the original profile from below, uniformly in the starting order.
-/

@[expose] public section

open SimpleGraph Set Function Filter Cardinal

namespace Erdos111.Profile

variable {V W : Type}

local notation "b" => Erdos111.bipartiteDistance

theorem infinite_of_no_coloring {G : SimpleGraph V} (hc : IsEmpty (G.Coloring ℕ)) :
    Infinite V := by
  apply not_finite_iff_infinite.mp
  intro h
  obtain ⟨i, hi⟩ := Countable.exists_injective_nat V
  exact hc.false (Coloring.mk i (fun ha e => ha.ne (hi e)))

theorem monotone_profile [Infinite V] (G : SimpleGraph V) :
    Monotone G.maxSubgraphEdgeDistToBipartite := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨i, hi, he⟩ := attained G n
  obtain ⟨v, hv⟩ := (finite_range i).exists_notMem
  have hj := Fin.cons_injective_iff.mpr ⟨hv, hi⟩
  rw [← he]
  apply le_trans _ (show b (G.comap (Fin.cons v i)) ≤ _ by
    simpa only [Nat.card_fin] using cost_le_profile G _ hj)
  apply cost_le Fin.succ (Fin.succ_injective n)
  intro x y ha
  simpa only [comap_adj, Fin.cons_succ] using ha

theorem finite_prefixes [Infinite V] (G : SimpleGraph V) :
    FinitePrefixes G.maxSubgraphEdgeDistToBipartite := by
  intro N
  choose j hj he using attained G
  let u : (Σ m : Fin (N + 1), Fin m.val) → V := fun a => j a.1.val a.2
  let S := range u
  let : Finite S := (finite_range u).to_subtype
  let e := Finite.equivFin S
  let z : Fin (Nat.card S) → V := Subtype.val ∘ e.symm
  have hz : Injective z := Subtype.val_injective.comp e.symm.injective
  have hw (m : ℕ) (hm : m ≤ N) :
      ∃ t : Fin m → S, Injective t ∧ (∀ i, (t i).val = j m i) := by
    let t : Fin m → S := fun i => ⟨j m i, ⟨⟨⟨m, by omega⟩, i⟩, rfl⟩⟩
    exact ⟨t, fun _ _ h => hj m (congrArg Subtype.val h), fun _ => rfl⟩
  refine ⟨Nat.card S, ?_, ?_, G.comap z, ?_⟩
  · obtain ⟨t, ht, _⟩ := hw N le_rfl
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective t ht
  · apply le_trans (Nat.card_le_card_of_surjective (rangeFactorization u)
      rangeFactorization_surjective)
    rw [Nat.card_sigma]
    simp only [Nat.card_fin]
    exact (Fin.sum_univ_eq_sum_range (fun i => i) (N + 1)).le
  · intro m hm
    obtain ⟨t, ht, hval⟩ := hw m hm
    apply le_antisymm
    · apply profile_le
      intro i hi
      rw [SimpleGraph.comap_comap]
      simpa only [Nat.card_fin] using cost_le_profile G _ (hz.comp hi)
    · have h := cost_le_profile (G.comap z) _ (e.injective.comp ht)
      have hz' : z ∘ (e ∘ t) = j m := by
        ext i
        exact (congrArg Subtype.val (e.symm_apply_apply (t i))).trans (hval i)
      rw [Nat.card_fin, SimpleGraph.comap_comap, hz', he] at h
      exact h

/-- The worst increment over all starting orders. -/
noncomputable def increment (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf (range (fun m => f (m + n) - f m))

def UniformGrowth (f : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => (increment f n : ℝ) / n) atTop atTop

theorem add_increment_le {f : ℕ → ℕ} (hf : Monotone f) (m n : ℕ) :
    f m + increment f n ≤ f (m + n) := by
  have h : increment f n ≤ f (m + n) - f m := Nat.sInf_le ⟨m, rfl⟩
  exact (Nat.add_le_add_left h _).trans_eq (Nat.add_sub_of_le (hf (Nat.le_add_right m n)))

theorem disjoint_bound (G : SimpleGraph V) {m n : ℕ} (u : Fin m → V) (v : Fin n → V)
    (hu : Injective u) (hv : Injective v) (hd : ∀ i j, u i ≠ v j) :
    b (G.comap u) + b (G.comap v) ≤ G.maxSubgraphEdgeDistToBipartite (m + n) := by
  have h := cost_le_profile G _ (hu.sumElim hv hd)
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin] at h
  rw [← cost_sum]
  apply le_trans _ h
  apply cost_le id injective_id
  intro x y ha
  cases x <;> cases y <;> simp at ha ⊢ <;> exact ha

/-- One complement works for all pairs of orders, including the initial order zero. -/
theorem lower_model (G : SimpleGraph V) (hc : IsEmpty (G.Coloring ℕ)) :
    ∃ S : Set V, S.Countable ∧ IsEmpty ((G.induce Sᶜ).Coloring ℕ) ∧
      ∀ m n, G.maxSubgraphEdgeDistToBipartite m +
        (G.induce Sᶜ).maxSubgraphEdgeDistToBipartite n ≤
          G.maxSubgraphEdgeDistToBipartite (m + n) := by
  have : Infinite V := infinite_of_no_coloring hc
  choose u hu he using attained G
  let S := ⋃ m, range (u m)
  have hS : S.Countable := countable_iUnion (fun m => countable_range (u m))
  have hk : IsEmpty ((G.induce Sᶜ).Coloring ℕ) := by
    refine ⟨fun c => ?_⟩
    obtain ⟨d⟩ := Plasma.nonempty_coloring_of_countable_compl (G := G) hS ⟨c⟩
    exact hc.false d
  have : Infinite (↥(Sᶜ : Set V)) := infinite_of_no_coloring hk
  refine ⟨S, hS, hk, ?_⟩
  intro m n
  obtain ⟨v, hv, hv'⟩ := attained (G.induce Sᶜ) n
  rw [← he m, ← hv']
  apply disjoint_bound G (u m) (Subtype.val ∘ v) (hu m) (Subtype.val_injective.comp hv)
  intro i j h
  exact (v j).property (mem_iUnion.mpr ⟨m, i, h⟩)

theorem uniform_growth (G : SimpleGraph V) (hc : IsEmpty (G.Coloring ℕ)) :
    UniformGrowth G.maxSubgraphEdgeDistToBipartite := by
  obtain ⟨S, _, hk, h⟩ := lower_model G hc
  apply tendsto_atTop_mono _ (tendsto_of_uncountable _ hk)
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  unfold increment
  obtain ⟨m, hm⟩ := Nat.sInf_mem (range_nonempty (fun m =>
    G.maxSubgraphEdgeDistToBipartite (m + n) - G.maxSubgraphEdgeDistToBipartite m))
  rw [← hm]
  exact Nat.le_sub_of_add_le (by rw [add_comm]; exact h m n)

end Erdos111.Profile
