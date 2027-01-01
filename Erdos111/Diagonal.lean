module

public import Definitions
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# A diagonal lemma for countable sequences

Every countable coloring of sequences of countable ordinals admits a color whose
prefixes, of a prescribed finite length depending on that color, are unbounded
in every successive coordinate. This is a direct replacement here for the
club-guessing step of Lambie-Hanson's construction.
-/

@[expose] public section

open Ordinal Cardinal

namespace Erdos111.Diagonal

/-- The first uncountable ordinal represented by a type in universe zero. -/
abbrev Letter := (Ordinal.omega.{0} 1).ToType

abbrev Word := ℕ → Letter

theorem strict_bound (a : ℕ → Letter) : ∃ b : Letter, ∀ i, a i < b := by
  let f : ℕ → Ordinal.{0} := fun i => (ToType.mk.symm (a i)).val
  have hb : (⨆ i, f i) + 1 < ω₁ :=
    (isSuccLimit_omega 1).add_one_lt
      (iSup_lt_omega_one (f := f) (fun i => (ToType.mk.symm (a i)).property))
  refine ⟨ToType.mk ⟨_, hb⟩, fun i => ?_⟩
  rw [← ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
  change f i < (⨆ n, f n) + 1
  exact lt_of_le_of_lt (le_ciSup Ordinal.bddAbove_of_small i) (lt_add_one _)

theorem letter_nonempty : Nonempty Letter :=
  nonempty_toType_iff.mpr (ne_of_gt (lt_trans (by simp) omega0_lt_omega_one))

/-- Agreement of prefixes of length `n`. -/
def Agree (n : ℕ) (x y : Word) : Prop := ∀ i < n, x i = y i

theorem Agree.symm {n : ℕ} {x y : Word} (h : Agree n x y) : Agree n y x :=
  fun i hi => (h i hi).symm

theorem Agree.trans {n : ℕ} {x y z : Word} (h : Agree n x y) (g : Agree n y z) :
    Agree n x z := fun i hi => (h i hi).trans (g i hi)

theorem Agree.mono {n m : ℕ} {x y : Word} (h : Agree n x y) (hm : m ≤ n) : Agree m x y :=
  fun i hi => h i (hi.trans_le hm)

/-- Assemble an infinite sequence by a rule whose constraints depend on the past. -/
theorem sequence_of_prefix_rule (R : ℕ → Word → Letter → Prop)
    (possible : ∀ i x, ∃ a, R i x a)
    (stable : ∀ i x y a, Agree i x y → R i x a → R i y a) :
    ∃ x : Word, ∀ i, R i x (x i) := by
  classical
  let b := Classical.choice letter_nonempty
  let extend (i : ℕ) (f : ∀ j, j < i → Letter) : Word :=
    fun j => if h : j < i then f j h else b
  let step (i : ℕ) (f : ∀ j, j < i → Letter) : Letter :=
    Classical.choose (possible i (extend i f))
  let w : WellFounded (fun i j : ℕ => i < j) := Nat.lt_wfRel.wf
  let x : Word := w.fix step
  refine ⟨x, fun i => ?_⟩
  have hx : x i = step i (fun j _ => x j) := WellFounded.fix_eq _ _ _
  rw [hx]
  refine stable i (extend i fun j _ => x j) x _ ?_ (Classical.choose_spec (possible i _))
  intro j hj
  simp [extend, hj]

/-- There are `d` more unbounded choices ending in a prefix of an element of `S`. -/
def Live (S : Set Word) : ℕ → ℕ → Word → Prop
  | 0, i, x => ∃ z ∈ S, Agree i x z
  | d + 1, i, x => ∀ b : Letter, ∃ z : Word,
      Agree i x z ∧ b < z i ∧ Live S d (i + 1) z

theorem live_congr {S : Set Word} {d i : ℕ} {x y : Word} (h : Agree i x y) :
    Live S d i x → Live S d i y := by
  cases d with
  | zero =>
    rintro ⟨z, hz, he⟩
    exact ⟨z, hz, h.symm.trans he⟩
  | succ d =>
    intro hx b
    obtain ⟨z, he, hb, hz⟩ := hx b
    exact ⟨z, h.symm.trans he, hb, hz⟩

/-- Any color class with non-live root can be avoided using a sufficiently large
next entry whenever the current prefix is still non-live. -/
theorem dead_bound (S : Set Word) (d i : ℕ) (x : Word) :
    ∃ b : Letter, ∀ z : Word, Agree i x z → b < z i →
      Live S d (i + 1) z → Live S (d + 1) i x := by
  by_cases h : Live S (d + 1) i x
  · exact ⟨Classical.choice letter_nonempty, fun _ _ _ _ => h⟩
  simp only [Live, not_forall, not_exists, not_and] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun z he hz hu => (hb z he hz hu).elim⟩

/-- The length `N m` is allowed to depend on the color `m`. -/
theorem live_color (c : Word → ℕ) (N : ℕ → ℕ) :
    ∃ m x, Live {z | c z = m} (N m) 0 x := by
  let S : ℕ → Set Word := fun m => {z | c z = m}
  let R (i : ℕ) (x : Word) (a : Letter) : Prop :=
    ∀ m, ∀ z : Word, Agree i x z → a = z i →
      Live (S m) (N m - (i + 1)) (i + 1) z →
      Live (S m) (N m - (i + 1) + 1) i x
  have poss : ∀ i x, ∃ a, R i x a := by
    intro i x
    choose b hb using fun m => dead_bound (S m) (N m - (i + 1)) i x
    obtain ⟨a, ha⟩ := strict_bound b
    refine ⟨a, fun m z he heq => hb m z he ?_⟩
    exact (ha m).trans_eq heq
  have stable : ∀ i x y a, Agree i x y → R i x a → R i y a := by
    intro i x y a he hx m z he' ha hl
    exact live_congr he (hx m z (he.trans he') ha hl)
  obtain ⟨x, hx⟩ := sequence_of_prefix_rule R poss stable
  let m := c x
  have back : ∀ d i, i + d = N m → Live (S m) d i x := by
    intro d
    induction d with
    | zero =>
      intro i _
      exact ⟨x, rfl, fun _ _ => rfl⟩
    | succ d ih =>
      intro i hi
      have eq : N m - (i + 1) = d := by omega
      have hr := hx i m x (fun _ _ => rfl) rfl
      rw [eq] at hr
      exact hr (ih (i + 1) (by omega))
  exact ⟨m, x, back _ _ (Nat.zero_add _)⟩

end Erdos111.Diagonal
