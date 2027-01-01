module

public import Definitions
import Mathlib.Tactic.Linarith

/-!
# Bipartiteness on a small family of Specker blocks

We follow the interleaving idea of the Specker graph construction used by
C. Lambie-Hanson (arXiv:1902.08177, Section 2). Here we compare the parities
of two short walks to a common root directly. At each edge the index of the
root's middle entry moves by either r or r+1 positions in a prescribed direction.
-/

@[expose] public section

open SimpleGraph

namespace Erdos111

variable {V α : Type} [LinearOrder α] {G : SimpleGraph V} {r : ℕ} {t : V → ℕ → α}

private def mid (r : ℕ) := (r + 1) * (r + 1)

/-- The entry at the root lies in a band of width the length of the walk.
The left endpoint is determined by the length and the number of forward steps. -/
private theorem walk_band
    (h : ∀ ⦃x y⦄, G.Adj x y → Specker r (t x) (t y) ∨ Specker r (t y) (t x))
    {x z : V} (p : G.Walk x z) (hp : p.length ≤ r) :
    ∃ a i : ℕ, a ≤ p.length ∧
      i + p.length * (r + 1) = mid r + a * (2 * r + 1) ∧
      t x i ≤ t z (mid r) ∧ t z (mid r) ≤ t x (i + p.length) := by
  induction p with
  | nil => exact ⟨0, mid r, by simp⟩
  | @cons x y z e p ih =>
    rw [Walk.length_cons] at hp ⊢
    obtain ⟨a, i, ha, hi, hlo, hhi⟩ := ih (by omega)
    have left : r + 1 ≤ i := by
      unfold mid at hi
      nlinarith [Nat.mul_le_mul_right (r + 1) hp, Nat.zero_le (a * (2 * r + 1))]
    have right : i + p.length + r + 1 < width r := by
      unfold mid at hi
      unfold width
      nlinarith [Nat.mul_le_mul_right (2 * r + 1) ha, Nat.mul_le_mul_right (r + 1) hp]
    rcases h e with hxy | hyx
    · refine ⟨a + 1, i + r, by omega, by nlinarith, ?_, ?_⟩
      · exact ((hxy.2.2 i (by omega)).1.le).trans hlo
      · rw [show i + r + (p.length + 1) = i + p.length + r + 1 by omega]
        exact hhi.trans (hxy.2.2 (i + p.length) right).2.le
    · refine ⟨a, i - (r + 1), by omega, ?_, ?_, ?_⟩
      · rw [Nat.add_mul, one_mul, add_comm (p.length * (r+1)), ← add_assoc,
            Nat.sub_add_cancel left]
        exact hi
      · have hx := (hyx.2.2 (i - (r + 1)) (by omega)).2
        rw [show i - (r + 1) + r + 1 = i by omega] at hx
        exact hx.le.trans hlo
      · have hx := (hyx.2.2 (i - (r + 1) + (p.length + 1)) (by omega)).1
        rw [show i - (r + 1) + (p.length + 1) + r = i + p.length by omega] at hx
        exact hhi.trans hx.le

/-- At fixed endpoints, different band centres are separated by at least r+1/2. -/
private theorem band_parity {a b i j l m r : ℕ}
    (hil : i + l * (r + 1) = mid r + a * (2 * r + 1))
    (hjm : j + m * (r + 1) = mid r + b * (2 * r + 1))
    (hl : l ≤ r) (hm : m ≤ r) (hij : i ≤ j + m) (hji : j ≤ i + l) :
    l % 2 = m % 2 := by
  have h : 2 * a + m = 2 * b + l := by
    rcases lt_trichotomy (2 * a + m) (2 * b + l) with hab | hab | hab
    · have hmul := Nat.mul_le_mul_right (2 * r + 1) (Nat.succ_le_of_lt hab)
      nlinarith
    · exact hab
    · have hmul := Nat.mul_le_mul_right (2 * r + 1) (Nat.succ_le_of_lt hab)
      nlinarith
  omega

private theorem short_walk_parity
    (h : ∀ ⦃x y⦄, G.Adj x y → Specker r (t x) (t y) ∨ Specker r (t y) (t x))
    {x z : V} (hx : ∀ i j : ℕ, i < j → j < width r → t x i < t x j)
    (p q : G.Walk x z) (hp : p.length ≤ r) (hq : q.length ≤ r) :
    p.length % 2 = q.length % 2 := by
  obtain ⟨a, i, ha, hi, hlo, hhi⟩ := walk_band h p hp
  obtain ⟨b, j, hb, hj, hlo', hhi'⟩ := walk_band h q hq
  apply band_parity hi hj hp hq
  · by_contra! h'
    apply (not_lt_of_ge (hlo.trans hhi')) (hx _ _ h' ?_)
    unfold mid at hi
    unfold width
    nlinarith [Nat.mul_le_mul_right (2 * r + 1) ha, Nat.mul_le_mul_right r hp]
  · by_contra! h'
    apply (not_lt_of_ge (hlo'.trans hhi)) (hx _ _ h' ?_)
    unfold mid at hj
    unfold width
    nlinarith [Nat.mul_le_mul_right (2 * r + 1) hb, Nat.mul_le_mul_right r hq]

/-- An interleaving representation gives a bipartition on at most r vertices. -/
theorem specker_bipartite (G : SimpleGraph V) [Finite V] (r : ℕ) (hn : Nat.card V ≤ r)
    (t : V → ℕ → α)
    (h : ∀ ⦃x y⦄, G.Adj x y → Specker r (t x) (t y) ∨ Specker r (t y) (t x)) :
    G.IsBipartite := by
  refine colorable_iff_forall_connectedComponent.mpr fun c ↦ ?_
  obtain ⟨v, hv⟩ := c.nonempty_supp
  have exists_path (u : c) : ∃ p : G.Walk u.val v, p.length < r := by
    have hr : G.Reachable u.val v :=
      ((c.connected_toSimpleGraph u ⟨v, hv⟩).some.map c.toSimpleGraph_hom).reachable
    obtain ⟨p, hp⟩ := hr.exists_isPath
    exact ⟨p, hp.length_lt_natCard.trans_le hn⟩
  choose f hf using exists_path
  refine ⟨fun u ↦ .ofNat 2 (f u).length, fun {a b} hab he ↦ ?_⟩
  have e : G.Adj a.val b.val := hab
  have hx : ∀ i j : ℕ, i < j → j < width r → t a.val i < t a.val j :=
    (h e).elim (fun H ↦ H.1) (fun H ↦ H.2.1)
  have eq := short_walk_parity h hx (f a) (.cons e (f b)) (hf a).le (by
    rw [Walk.length_cons]
    exact hf b)
  rw [Walk.length_cons] at eq
  have eq' : (f a).length % 2 = (f b).length % 2 := by simpa using congr(($he : ℕ))
  omega

end Erdos111
