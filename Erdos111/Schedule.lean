module

public import Erdos111.Diagonal

/-!
# Realizing two prefixes in any prescribed interleaving

The maps `u` and `v` assign the two sequences disjoint slots on a single
time axis. A slot used by a sequence is filled by a sufficiently large
entry keeping the prefix live. A free slot only needs to preserve strict
increase of the combined word.
-/

@[expose] public section

namespace Erdos111.Diagonal

variable (S : Set Word) (N : ℕ)

/-- The value at the current slot prolongs every live prefix assigned to it. -/
def Keeps (u : ℕ → ℕ) (n : ℕ) (w : Word) (a : Letter) : Prop :=
  ∀ i, u i = n → i < N → Live S (N - i) i (w ∘ u) →
    ∃ z : Word, Agree i (w ∘ u) z ∧ a = z i ∧ Live S (N - (i + 1)) (i + 1) z

theorem keeps_congr {u : ℕ → ℕ} (hu : StrictMono u) {n : ℕ} {w w' : Word} {a : Letter}
    (he : Agree n w w') (h : Keeps S N u n w a) : Keeps S N u n w' a := by
  intro i hi hl hlive
  have e : Agree i (w ∘ u) (w' ∘ u) := fun j hj => he _ ((hu hj).trans_eq hi)
  obtain ⟨z, hz, ha, hb⟩ := h i hi hl (live_congr e.symm hlive)
  exact ⟨z, e.symm.trans hz, ha, hb⟩

theorem keeps_possible {u : ℕ → ℕ} (hu : StrictMono u) (n : ℕ) (w : Word) (b : Letter) :
    ∃ a : Letter, b < a ∧ Keeps S N u n w a := by
  by_cases h : ∃ i, u i = n ∧ i < N ∧ Live S (N - i) i (w ∘ u)
  · obtain ⟨i, hi, hl, hh⟩ := h
    rw [show N - i = N - (i + 1) + 1 by omega] at hh
    obtain ⟨z, he, hz, hrest⟩ := hh b
    refine ⟨z i, hz, fun j hj _ _ => ?_⟩
    have : j = i := hu.injective (hj.trans hi.symm)
    subst j
    exact ⟨z, he, rfl, hrest⟩
  · obtain ⟨a, ha⟩ := strict_bound (fun _ => b)
    exact ⟨a, ha 0, fun i he hl hh => (h ⟨i, he, hl, hh⟩).elim⟩

theorem realizes_prefix {x : Word} (hlive : Live S N 0 x)
    (u : ℕ → ℕ) (w : Word) (h : ∀ n, Keeps S N u n w (w n)) :
    ∃ z ∈ S, Agree N (w ∘ u) z := by
  have forward : ∀ i ≤ N, Live S (N - i) i (w ∘ u) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact live_congr (fun _ h => (Nat.not_lt_zero _ h).elim) hlive
    | succ i ih =>
      intro hi
      obtain ⟨z, he, ha, hb⟩ := h (u i) i rfl hi (ih (by omega))
      refine live_congr (x := z) ?_ hb
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact (he j hlt).symm
      · exact ha.symm
  have hfin := forward N le_rfl
  rw [Nat.sub_self] at hfin
  exact hfin

/-- Any two disjoint increasing schedules are realized by two words from `S`. -/
theorem interleave {x : Word} (hlive : Live S N 0 x)
    (u v : ℕ → ℕ) (hu : StrictMono u) (hv : StrictMono v)
    (disjoint : ∀ i j, u i ≠ v j) :
    ∃ (w : Word), StrictMono w ∧
      (∃ x ∈ S, Agree N (w ∘ u) x) ∧ (∃ y ∈ S, Agree N (w ∘ v) y) := by
  let R (n : ℕ) (w : Word) (a : Letter) : Prop :=
    (∀ j < n, w j < a) ∧ Keeps S N u n w a ∧ Keeps S N v n w a
  have poss : ∀ n w, ∃ a, R n w a := by
    intro n w
    obtain ⟨b, hb⟩ := strict_bound w
    by_cases h : ∃ i, u i = n
    · obtain ⟨i, rfl⟩ := h
      obtain ⟨a, ha, hk⟩ := keeps_possible S N hu (u i) w b
      exact ⟨a, (fun j _ => (hb j).trans ha), hk,
        fun j hj => (disjoint i j hj.symm).elim⟩
    · obtain ⟨a, ha, hk⟩ := keeps_possible S N hv n w b
      exact ⟨a, (fun j _ => (hb j).trans ha), (fun j hj => (h ⟨j, hj⟩).elim), hk⟩
  have stable : ∀ n x y a, Agree n x y → R n x a → R n y a := by
    intro n x y a he hx
    exact ⟨fun j hj => (he j hj).symm.trans_lt (hx.1 j hj),
      keeps_congr S N hu he hx.2.1, keeps_congr S N hv he hx.2.2⟩
  obtain ⟨w, hw⟩ := sequence_of_prefix_rule R poss stable
  exact ⟨w, fun i j hij => (hw j).1 i hij,
    realizes_prefix S N hlive u w (fun n => (hw n).2.1),
    realizes_prefix S N hlive v w (fun n => (hw n).2.2)⟩

end Erdos111.Diagonal
