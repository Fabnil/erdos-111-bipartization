module

public import Erdos111.Characterization
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# A finite induced subgraph of chromatic number four

The compactness step is the de Bruijn–Erdős argument for three colors.
It gives a finite obstruction to three-colorability. Inserting vertices
one by one then gives a first obstruction, which needs just four colors.
-/

@[expose] public section

open SimpleGraph Filter

namespace Erdos111

variable {V : Type}

/-- If every finite induced subgraph admitted a three-coloring, an ultrafilter
on finite vertex sets would select a consistent color at each vertex. -/
private theorem exists_finite_not_three (G : SimpleGraph V) (hc : IsEmpty (G.Coloring ℕ)) :
    ∃ S : Set V, S.Finite ∧ ¬ (G.induce S).Colorable 3 := by
  classical
  by_contra! h
  let c (s : Finset V) : (G.induce (s : Set V)).Coloring (Fin 3) :=
    (h s s.finite_toSet).some
  let U := Ultrafilter.of (atTop : Filter (Finset V))
  have stable (x : V) : ∃ i : Fin 3, ∀ᶠ s : Finset V in U, ∃ hx : x ∈ s, c s ⟨x, hx⟩ = i := by
    apply Ultrafilter.eventually_exists_iff.mp
    have hx : ∀ᶠ s : Finset V in U, x ∈ s :=
      (eventually_finset_mem_atTop x).filter_mono (Ultrafilter.of_le _)
    exact hx.mono fun s hs => ⟨_, hs, rfl⟩
  choose d hd using stable
  refine hc.false (SimpleGraph.Coloring.mk (fun x => (d x).val) ?_)
  intro x y hxy heq
  obtain ⟨s, ⟨hx, ex⟩, ⟨hy, ey⟩⟩ := ((hd x).and (hd y)).exists
  exact (c s).valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy
    (ex.trans ((Fin.ext heq).trans ey.symm))

/-- A new vertex can always be assigned a fresh fourth color. -/
private theorem four_of_insert (G : SimpleGraph V) (S : Set V) (a : V)
    (h : (G.induce S).Colorable 3) : (G.induce (insert a S)).Colorable 4 := by
  classical
  obtain ⟨c⟩ := h
  let f (x : ↥(insert a S)) : Fin 4 :=
    if hx : x.val ∈ S then (c ⟨x.val, hx⟩).castSucc else Fin.last 3
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro x y hxy
  dsimp only [f]
  split <;> split
  · exact (Fin.castSucc_injective 3).ne (c.valid hxy)
  · exact Fin.castSucc_ne_last _
  · exact (Fin.castSucc_ne_last _).symm
  · rename_i hx hy
    exact (hxy.ne (Subtype.ext (((Set.mem_insert_iff.mp x.property).resolve_right hx).trans
      ((Set.mem_insert_iff.mp y.property).resolve_right hy).symm))).elim

/-- Every graph with no countable coloring has a finite induced subgraph
of chromatic number exactly four. -/
theorem exists_induced_four_of_uncountable (G : SimpleGraph V) (hc : IsEmpty (G.Coloring ℕ)) :
    ∃ S : Set V, S.Finite ∧ ¬ (G.induce S).Colorable 3 ∧ (G.induce S).Colorable 4 := by
  obtain ⟨S, hS, h3⟩ := exists_finite_not_three G hc
  induction S, hS using Set.Finite.induction_on with
  | empty => exact (h3 (Colorable.of_isEmpty 3)).elim
  | @insert a T _ hT ih =>
    by_cases ht : (G.induce T).Colorable 3
    · exact ⟨_, hT.insert a, h3, four_of_insert G T a ht⟩
    · exact ih ht

end Erdos111
