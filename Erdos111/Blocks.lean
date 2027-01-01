module

public import Erdos111.Schedule

/-!
# Simultaneous block types

For a nondecreasing profile `F`, schedule the first sequence in the even slots,
the second in the odd slots delayed by `F j` in block `j`. This forces the strict
inequalities of the Specker relation simultaneously for all relevant blocks.
-/

@[expose] public section

namespace Erdos111.Diagonal

variable (F : ℕ → ℕ)

/-- Starting positions of adjacent blocks with widths `width (F j)`. -/
def start : ℕ → ℕ
  | 0 => 0
  | j + 1 => start j + width (F j)

theorem start_strict : StrictMono (start F) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [start]
  unfold width
  omega

theorem in_block {i j : ℕ} (h : i < width (F j)) :
    start F j + i < start F (j + 1) := by rw [start]; omega

/-- The index of the block containing coordinate `i`. -/
def block (i : ℕ) : ℕ := Nat.findGreatest (fun j => start F j ≤ i) i

theorem block_mono : Monotone (block F) := by
  intro i k hik
  exact Nat.findGreatest_mono (fun _ h => h.trans hik) hik

theorem block_eq {i j : ℕ} (h : i < width (F j)) : block F (start F j + i) = j := by
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨(start_strict F).id_le j |>.trans (Nat.le_add_right _ _), fun _ => Nat.le_add_right _ _, ?_⟩
  intro k hjk _
  exact not_le.mpr ((in_block F h).trans_le ((start_strict F).monotone hjk))

/-- Read a block. Only its first `width (F j)` entries are used. -/
def readBlock (x : Word) (j i : ℕ) : Letter := x (start F j + i)

def evenSlot (i : ℕ) : ℕ := 2 * i

def delayedSlot (i : ℕ) : ℕ := 2 * (i + F (block F i)) + 1

theorem even_strict : StrictMono evenSlot := by
  intro i k hik
  unfold evenSlot
  omega

theorem delayed_strict (hF : Monotone F) : StrictMono (delayedSlot F) := by
  intro i k hik
  have h := hF (block_mono F hik.le)
  unfold delayedSlot
  omega

theorem slots_disjoint (i k : ℕ) : evenSlot i ≠ delayedSlot F k := by
  unfold evenSlot delayedSlot
  omega

theorem block_relation {m j : ℕ} (hj : j ≤ m) {w x y : Word} (hw : StrictMono w)
    (hx : Agree (start F (m + 1)) (w ∘ evenSlot) x)
    (hy : Agree (start F (m + 1)) (w ∘ delayedSlot F) y) :
    Specker (F j) (readBlock F x j) (readBlock F y j) := by
  have hi {i : ℕ} (h : i < width (F j)) : start F j + i < start F (m + 1) :=
    (in_block F h).trans_le ((start_strict F).monotone (Nat.succ_le_succ hj))
  have ex (i : ℕ) (h : i < width (F j)) :
      readBlock F x j i = w (2 * (start F j + i)) := (hx _ (hi h)).symm
  have ey (i : ℕ) (h : i < width (F j)) :
      readBlock F y j i = w (2 * (start F j + i + F j) + 1) := by
    rw [readBlock, ← hy _ (hi h), Function.comp_apply, delayedSlot, block_eq F h]
  refine ⟨?_, ?_, ?_⟩
  · intro i k hik hk
    rw [ex i (hik.trans hk), ex k hk]
    exact hw (by omega)
  · intro i k hik hk
    rw [ey i (hik.trans hk), ey k hk]
    exact hw (by omega)
  · intro i h
    rw [ex (i + F j) (by omega), ey i (by omega), ex _ h]
    exact ⟨hw (by omega), hw (by omega)⟩

/-- Every countable coloring has a monochromatic pair conforming to all the
requested blocks through its own color. -/
theorem monochromatic (hF : Monotone F) (c : Word → ℕ) :
    ∃ x y : Word, x ≠ y ∧ c x = c y ∧
      ∀ j ≤ c x, Specker (F j) (readBlock F x j) (readBlock F y j) := by
  obtain ⟨m, u, hu⟩ := live_color c (fun m => start F (m + 1))
  obtain ⟨w, hw, ⟨x, hcx, hx⟩, ⟨y, hcy, hy⟩⟩ :=
    interleave _ _ hu evenSlot (delayedSlot F) even_strict (delayed_strict F hF)
      (slots_disjoint F)
  change c x = m at hcx
  change c y = m at hcy
  refine ⟨x, y, ?_, hcx.trans hcy.symm, fun j hj => block_relation F (hj.trans_eq hcx) hw hx hy⟩
  have hpos : 0 < start F (m + 1) := (start_strict F) (Nat.succ_pos m)
  intro hxy
  apply slots_disjoint F 0 0
  apply hw.injective
  exact (hx 0 hpos).trans ((congrFun hxy 0).trans (hy 0 hpos).symm)

end Erdos111.Diagonal
