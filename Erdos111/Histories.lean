module

public import Definitions
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Sparse edges from histories of colourings

Start with a well-order on the set of blocks. At each point, attach a history
of previous natural-number colours. For each colour, keep only one earlier
witness whenever one is available, together with the restriction of the history
to that witness. Recursion along the well-order gives both the obstruction to
a countable colouring and the upper bound of aleph one.
-/

@[expose] public section

open Cardinal SimpleGraph

namespace Erdos111

variable {W V : Type} [LinearOrder W] [WellFoundedLT W]

/-- Greedy colouring when the lower neighbours of each vertex occur in a sequence. -/
private theorem greedy_colour (level : V → W) (p : V → ℕ → V) (R : V → V → Prop)
    (hR : ∀ ⦃x y⦄, R x y → level y < level x ∧ ∃ m, p x m = y)
    (C : Type) [Uncountable C] : Nonempty ((fromRel R).Coloring C) := by
  classical
  have omitted (f : ℕ → C) : ∃ c : C, ∀ m, c ≠ f m := by
    by_contra! h
    have hsurj : Function.Surjective f := fun c ↦ by
      obtain ⟨m, hm⟩ := h c
      exact ⟨m, hm.symm⟩
    exact not_countable hsurj.countable
  choose fresh hfresh using omitted
  have wf : WellFounded (fun x y ↦ level x < level y) := InvImage.wf level wellFounded_lt
  let step (x : V) (g : ∀ y, level y < level x → C) : C :=
    fresh fun m ↦ if h : level (p x m) < level x then g (p x m) h
                  else Classical.arbitrary C
  let f := wf.fix (C := fun _ ↦ C) step
  have different {x y : V} (hxy : R x y) : f x ≠ f y := by
    obtain ⟨hlt, m, rfl⟩ := hR hxy
    have heq : f x = step x (fun y _ ↦ f y) := wf.fix_eq step x
    rw [heq]
    unfold step
    exact (hfresh _ m).trans_eq (dite_eq_left hlt)
  exact ⟨Coloring.mk f fun {x y} hxy ↦
    ((fromRel_adj R x y).mp hxy).2.elim different (fun h ↦ (different h).symm)⟩

private theorem cardinal_eq (level : V → W) (p : V → ℕ → V) (R : V → V → Prop)
    (hR : ∀ ⦃x y⦄, R x y → level y < level x ∧ ∃ m, p x m = y)
    (hc : ∀ c : V → ℕ, ∃ x y, R x y ∧ c x = c y) :
    (fromRel R).chromaticCardinal = ℵ_ 1 := by
  let C : Type := (ℵ_ 1 : Cardinal.{0}).out
  have hC : #C = ℵ_ 1 := mk_out _
  have : Uncountable C := aleph0_lt_mk_iff.mp (hC.symm ▸ aleph0_lt_aleph_one)
  have hne : (ℵ_ 1 : Cardinal.{0}) ∈
      {κ : Cardinal.{0} | ∃ (B : Type) (_ : #B = κ), Nonempty ((fromRel R).Coloring B)} :=
    ⟨C, hC, greedy_colour level p R hR C⟩
  unfold chromaticCardinal
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) hne) (le_csInf ⟨_, hne⟩ ?_)
  rintro _ ⟨B, rfl, ⟨c⟩⟩
  apply aleph_one_le_iff.mpr
  by_contra! h
  have : Countable B := mk_le_aleph0_iff.mp h
  obtain ⟨i, hi⟩ := Countable.exists_injective_nat B
  obtain ⟨x, y, e, he⟩ := hc (i ∘ c)
  have hne' : x ≠ y := fun hxy ↦ (ne_of_lt (hR e).1) (congrArg level hxy.symm)
  exact c.valid ((fromRel_adj R x y).mpr ⟨hne', Or.inl e⟩) (hi he)

/-- Pad a partial history with zero away from the strict initial segment. -/
private def past (x : W) (g : W → ℕ) : W × (W → ℕ) := (x, fun y ↦ if y < x then g y else 0)

omit [WellFoundedLT W] in
private theorem past_past {x z : W} (h : z < x) (g : W → ℕ) :
    past z (past x g).2 = past z g := by
  simp only [past, Prod.mk.injEq, true_and]
  funext y
  by_cases hy : y < z
  · simp [hy, hy.trans h]
  · simp [hy]

private theorem history_branch (c : W × (W → ℕ) → ℕ) :
    ∃ g : W → ℕ, ∀ x, g x = c (past x g) := by
  let step (x : W) (f : ∀ y, y < x → ℕ) := c (x, fun y ↦ if h : y < x then f y h else 0)
  let g := wellFounded_lt.fix (C := fun _ ↦ ℕ) step
  refine ⟨g, fun x ↦ ?_⟩
  have heq : g x = step x (fun y _ ↦ g y) := wellFounded_lt.fix_eq step x
  rw [heq]
  simp [step, past]

/-- A monochromatic interleaving principle suffices for a sparse graph with
chromatic cardinal aleph one. -/
theorem histories_sparse {W α : Type} [LinearOrder α] (F : ℕ → ℕ) (s : W → ℕ → ℕ → α)
    (hc : ∀ c : W → ℕ, ∃ x y : W, x ≠ y ∧ c x = c y ∧
      ∀ j ≤ c x, Specker (F j) (s x j) (s y j)) :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∃ (t : V → ℕ → ℕ → α) (p : V → ℕ → V) (q : V → V → Prop),
      WellFounded q ∧ ∀ ⦃x y⦄, G.Adj x y → ∃ m : ℕ, ((p x m = y ∧ q y x) ∨ (p y m = x ∧ q x y)) ∧
        ∀ j ≤ m, Specker (F j) (t x j) (t y j) ∨ Specker (F j) (t y j) (t x j) := by
  classical
  obtain ⟨ord, wf⟩ := exists_wellFoundedLT W
  let V := W × (W → ℕ)
  let link (x y : W) (m : ℕ) := ∀ j ≤ m,
    Specker (F j) (s x j) (s y j) ∨ Specker (F j) (s y j) (s x j)
  let ok (v : V) (m : ℕ) (y : W) := y < v.1 ∧ v.2 y = m ∧ link v.1 y m
  have pick (v : V) (m : ℕ) : ∃ z, (∃ y, ok v m y) → ok v m z := by
    by_cases h : ∃ y, ok v m y
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    · exact ⟨v.1, fun hy ↦ (h hy).elim⟩
  choose q hq using pick
  let p (v : V) (m : ℕ) := past (q v m) v.2
  let R (v u : V) := ∃ m, p v m = u ∧ u.1 < v.1 ∧ link v.1 u.1 m
  have hR : ∀ ⦃v u⦄, R v u → u.1 < v.1 ∧ ∃ m, p v m = u := by
    rintro v u ⟨m, e, hlt, _⟩
    exact ⟨hlt, m, e⟩
  have hbad (c : V → ℕ) : ∃ v u, R v u ∧ c v = c u := by
    obtain ⟨g, hg⟩ := history_branch c
    have bad {x y : W} (hlt : y < x) (he : g x = g y) (hl : link x y (g x)) :
        ∃ v u, R v u ∧ c v = c u := by
      have h : ok (past x g) (g x) y := ⟨hlt, by simp [past, hlt, he], hl⟩
      let z := q (past x g) (g x)
      obtain ⟨hz, hm, hzlink⟩ := hq (past x g) (g x) ⟨y, h⟩
      have hz' : z < x := hz
      have hm' : g z = g x := by
        change (if z < x then g z else 0) = g x at hm
        rwa [ite_eq_left hz'] at hm
      exact ⟨past x g, past z g, ⟨g x, past_past hz' g, hz', hzlink⟩,
        (hg x).symm.trans (hm'.symm.trans (hg z))⟩
    obtain ⟨x, y, hne, he, hy⟩ := hc g
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact bad hlt he.symm fun j hj ↦ Or.inr (hy j (he.symm ▸ hj))
    · exact bad hlt he fun j hj ↦ Or.inl (hy j hj)
  refine ⟨V, fromRel R, cardinal_eq Prod.fst p R hR hbad, fun v ↦ s v.1, p,
    fun x y ↦ x.1 < y.1, InvImage.wf Prod.fst wellFounded_lt, ?_⟩
  intro x y hxy
  rcases ((fromRel_adj R x y).mp hxy).2 with ⟨m, e, lt, hl⟩ | ⟨m, e, lt, hl⟩
  · exact ⟨m, Or.inl ⟨e, lt⟩, hl⟩
  · exact ⟨m, Or.inr ⟨e, lt⟩, fun j hj ↦ (hl j hj).symm⟩

end Erdos111
