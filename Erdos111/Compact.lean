module

public import Erdos111.Profiles
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# From finite prefixes to a countably infinite graph

At stage `r` mark an optimal tuple at each order through `r + 1`. Tuples of
different orders need not be disjoint. Quotienting their countably many
names by equality along an ultrafilter keeps these overlaps. Every finite
tuple of classes has the same equalities and adjacency relations as its
representatives in some arbitrarily late stages.
-/

@[expose] public section

open SimpleGraph Filter Function

namespace Erdos111.Profile

private abbrev Mark := Σ n : ℕ, Fin n

/-- The positive stage size allows us to assign unused names arbitrarily. -/
private structure Stage (f : ℕ → ℕ) (r : ℕ) where
  size : ℕ
  graph : SimpleGraph (Fin size)
  vertex : Mark → Fin size
  profile (n : ℕ) : n ≤ r + 1 → graph.maxSubgraphEdgeDistToBipartite n = f n
  optimal (n : ℕ) : n ≤ r + 1 →
    Injective (fun i : Fin n => vertex ⟨n, i⟩) ∧
      bipartiteDistance (graph.comap (fun i : Fin n => vertex ⟨n, i⟩)) = f n

private theorem stage_exists (f : ℕ → ℕ) (hf : FinitePrefixes f) (r : ℕ) :
    Nonempty (Stage f r) := by
  obtain ⟨k, hk, _, G, hG⟩ := hf (r + 1)
  have pick (n : ℕ) : ∃ i : Fin n → Fin k, n ≤ r + 1 →
      Injective i ∧ bipartiteDistance (G.comap i) = f n := by
    by_cases hn : n ≤ r + 1
    · obtain ⟨i, hi, he⟩ := attain G n (Fin.castLE (hn.trans hk))
        (Fin.castLE_injective _)
      exact ⟨i, fun _ => ⟨hi, he.trans (hG n hn)⟩⟩
    · exact ⟨fun _ => ⟨0, (Nat.succ_pos r).trans_le hk⟩, fun h => (hn h).elim⟩
  choose i hi using pick
  exact ⟨⟨k, G, fun x => i x.1 x.2, hG, hi⟩⟩

/-- Every yes/no test eventually agrees with its ultrafilter truth value. -/
private theorem stabilize (U : Ultrafilter ℕ) (p : ℕ → Prop) :
    ∀ᶠ r in U, ((∀ᶠ s in U, p s) ↔ p r) := by
  by_cases h : ∀ᶠ s in U, p s
  · exact h.mono fun _ hp => iff_of_true h hp
  · exact (Ultrafilter.eventually_not.mpr h).mono fun _ hp => iff_of_false h hp

private def identifies {f : ℕ → ℕ} (M : ∀ r, Stage f r) (U : Ultrafilter ℕ) : Setoid Mark where
  r x y := ∀ᶠ r in U, (M r).vertex x = (M r).vertex y
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ e => e.symm,
    fun h k => (h.and k).mono fun _ e => e.1.trans e.2⟩

/-- A countable graph realizing the full profile of any coherent family of
finite prefix tests. The tests need not supply compatible embeddings. -/
theorem countable_model (f : ℕ → ℕ) (hf : FinitePrefixes f) :
    ∃ (V : Type) (_ : Countable V) (_ : Infinite V) (G : SimpleGraph V),
      ∀ n, G.maxSubgraphEdgeDistToBipartite n = f n := by
  classical
  let M := fun r => (stage_exists f hf r).some
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have late (n : ℕ) : ∀ᶠ r in U, n ≤ r + 1 :=
    ((eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)).mono
      fun _ h => Nat.le_succ_of_le h
  let R := identifies M U
  let V := Quotient R
  let q : Mark → V := Quotient.mk R
  have eq_iff (x y : Mark) :
      q x = q y ↔ ∀ᶠ r in U, (M r).vertex x = (M r).vertex y := Quotient.eq
  let p (r : ℕ) (x : V) := (M r).vertex x.out
  let G : SimpleGraph V := {
    Adj x y := ∀ᶠ r in U, (M r).graph.Adj (p r x) (p r y)
    symm := ⟨fun _ _ h => h.mono fun _ e => e.symm⟩
    loopless := ⟨fun _ h => by
      obtain ⟨r, hr⟩ := h.exists
      exact (M r).graph.irrefl hr⟩ }
  have snapshot (n : ℕ) (i : Fin n → V) (hi : Injective i) :
      ∀ᶠ r in U, Injective (p r ∘ i) ∧ G.comap i = (M r).graph.comap (p r ∘ i) := by
    have distinct (x y : Fin n) : ∀ᶠ r in U, p r (i x) = p r (i y) → x = y := by
      by_cases h : x = y
      · exact Eventually.of_forall fun _ _ => h
      have hne : ¬ ∀ᶠ r in U, p r (i x) = p r (i y) := by
        intro he
        have e := (eq_iff (i x).out (i y).out).mpr he
        exact h (hi ((Quotient.out_eq (i x)).symm.trans (e.trans (Quotient.out_eq (i y)))))
      exact (Ultrafilter.eventually_not.mpr hne).mono fun _ hne he => (hne he).elim
    have edges (x y : Fin n) :
        ∀ᶠ r in U, G.Adj (i x) (i y) ↔ (M r).graph.Adj (p r (i x)) (p r (i y)) :=
      stabilize U (fun r => (M r).graph.Adj (p r (i x)) (p r (i y)))
    have h₁ := eventually_all.mpr fun x => eventually_all.mpr (distinct x)
    have h₂ := eventually_all.mpr fun x => eventually_all.mpr (edges x)
    exact (h₁.and h₂).mono fun _ h => ⟨fun {x y} => h.1 x y,
      SimpleGraph.ext (funext fun x => funext fun y => propext (h.2 x y))⟩
  let j (n : ℕ) (x : Fin n) := q ⟨n, x⟩
  have hj (n : ℕ) : Injective (j n) := by
    intro x y h
    obtain ⟨r, hr, he⟩ := ((late n).and ((eq_iff ⟨n, x⟩ ⟨n, y⟩).mp h)).exists
    exact ((M r).optimal n hr).1 he
  have inf : Infinite V := by
    refine ⟨fun h => ?_⟩
    have bound := Nat.card_le_card_of_injective _ (hj (Nat.card V + 1))
    rw [Nat.card_fin] at bound
    exact Nat.not_succ_le_self _ bound
  refine ⟨V, inferInstance, inf, G, fun n => le_antisymm (profile_le G n (f n) ?_) ?_⟩
  · intro i hi
    obtain ⟨r, hr, hinj, he⟩ := ((late n).and (snapshot n i hi)).exists
    rw [he, ← (M r).profile n hr]
    simpa only [Nat.card_fin] using cost_le_profile (M r).graph _ hinj
  · have same (x : Fin n) : ∀ᶠ r in U, p r (j n x) = (M r).vertex ⟨n, x⟩ :=
      (eq_iff (j n x).out ⟨n, x⟩).mp (Quotient.out_eq (j n x))
    obtain ⟨r, hr, ⟨_, he⟩, hv⟩ :=
      ((late n).and ((snapshot n (j n) (hj n)).and (eventually_all.mpr same))).exists
    have hp : p r ∘ j n = fun i : Fin n => (M r).vertex ⟨n, i⟩ := funext hv
    have hle := cost_le_profile G (j n) (hj n)
    rw [Nat.card_fin, he, hp, ((M r).optimal n hr).2] at hle
    exact hle

end Erdos111.Profile
