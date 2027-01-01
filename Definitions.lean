/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Basic

/-!
The following definitions are reproduced from Formal Conjectures, commit
374e25f372e307c1ba4b994f8cceec6167619b39, Apache 2.0.

* FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean
  (copyright 2025 The Formal Conjectures Authors)
* FormalConjecturesForMathlib/Combinatorics/SimpleGraph/EdgeDistToBipartite.lean

The intermediate lemmas in the second file are not needed.
-/
@[expose] public section

namespace SimpleGraph
noncomputable def chromaticCardinal.{u} {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

universe u
variable {V : Type u}
def edgeDistancesToBipartite {G : SimpleGraph V} (A : G.Subgraph) : Set ℕ :=
  { (E.ncard) | (E : Set (Sym2 V)) (_ : E ⊆ A.edgeSet) (_ : IsBipartite (A.deleteEdges E).coe)}

noncomputable def minEdgeDistToBipartite {G : SimpleGraph V} (A : G.Subgraph) : ℕ :=
  sInf <| edgeDistancesToBipartite A

def subgraphEdgeDistsToBipartite (G : SimpleGraph V) (n : ℕ) : Set ℕ :=
  { (minEdgeDistToBipartite A) |
    (A : Subgraph G) (_ : A.verts.ncard = n) (_ : A.verts.Finite) }

noncomputable def maxSubgraphEdgeDistToBipartite
    (G : SimpleGraph V) (n : ℕ) : ℕ := sSup <| subgraphEdgeDistsToBipartite G n

end SimpleGraph

namespace Erdos111

/-- Number of entries in a block used to exclude odd cycles through length `r`. -/
def width (r : ℕ) : ℕ := 2 * (r + 1) * (r + 1) + 3

/-- A finite interleaving condition on two sequences. -/
def Specker {α : Type} [LinearOrder α] (r : ℕ) (x y : ℕ → α) : Prop :=
  (∀ i j : ℕ, i < j → j < width r → x i < x j) ∧
  (∀ i j : ℕ, i < j → j < width r → y i < y j) ∧
  ∀ i : ℕ, i + r + 1 < width r → x (i + r) < y i ∧ y i < x (i + r + 1)

end Erdos111
