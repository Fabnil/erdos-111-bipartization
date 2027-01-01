# Edge deletion in uncountably chromatic graphs

For a finite graph $H$, let $b(H)$ be the minimum number of edges whose deletion makes $H$ bipartite. Write $h_G(n)$ for the maximum of $b(H)$ over all $n$-vertex subgraphs $H$ of $G$.

**Deletion budgets** ([`Erdos111.exact_budget`](Erdos111/Characterization.lean#L102-L113)). Let $f:\mathbb N\to\mathbb N$. There is a graph $G$ of uncountable chromatic number with $h_G(n)\le f(n)$ for every $n$ if and only if $f(n)/n\to\infty$. We can take $\chi(G)=\aleph_1$.

For example, $f(n)=n\lceil\log_2\log_2(n+4)\rceil$ works. If we lower $f(n)$ to $n$ just at powers of two, the ratio returns to $1$ infinitely often. No graph of uncountable chromatic number can meet that bound.

[Mathematical proof](PROOF.md) · [Lean statements and axiom checks](Check.lean) · [Build instructions](#reproduction) · [Third-party code](THIRD_PARTY.md)

**Exact profiles** ([theorem and proof](SUPPLEMENT.md#exact-profiles) · [Lean](Erdos111/Exact.lean#L120-L139)). Which functions occur as $h_G$ itself? For equality at every order we need two conditions, and together they suffice.

1. For each $N$, some finite graph $H$ with $N\le |V(H)|\le N(N+1)/2$ satisfies $h_H(r)=f(r)$ for all $0\le r\le N$.
2. The smallest increase over $n$ steps, $d(n)=\min_{m\ge0}(f(m+n)-f(m))$, satisfies $d(n)/n\to\infty$.

The difference matters even when $f$ is the profile of a countable graph. Our [example](SUPPLEMENT.md?plain=1#L38-L54) has $f(n)/n\to\infty$ and arbitrarily long constant intervals. It works as a budget, but no graph of uncountable chromatic number has that exact profile.

The [supplement](SUPPLEMENT.md#four-colors) also answers Erdős's 1985 question about four-chromatic subgraphs.

## What the Lean proof adds to Plasma AI's result

[Erdős Problem 111](https://www.erdosproblems.com/111) asks about the growth of $h_G(n)$ and in particular whether $h_G(n)/n$ tends to infinity. [Plasma AI proved this limit in Lean](https://github.com/plasma-ai/erdos-111/blob/830596615137e4e33c1d0ff592e97d1ec65730ef/Erdos111/FinalAssembly.lean#L32-L41) for every graph with no countable proper coloring. Since $h_G(n)\le f(n)$ forces $f(n)/n$ to diverge as well, their theorem proves necessity.

[Plasma AI's Lean development](https://github.com/plasma-ai/erdos-111/blob/830596615137e4e33c1d0ff592e97d1ec65730ef/README.md#L42) stops at divergence. Their [separate mathematical note](https://erdosproblems.ai/wiki/research/leads/linear_bipartization_countable_coloring) also gives an upper bound for arbitrarily slow growth. We formalize the construction in [Upper.lean](Erdos111/Upper.lean#L28-L47). For any $g:\mathbb N\to\mathbb N$ tending to infinity, it produces one graph satisfying $h_G(n)\le(n-1)g(n)$ for all $n>0$.

To prove sufficiency, take $g(0)=0$ and $g(n)=\lfloor f(n)/n\rfloor$ for $n>0$. Then $g(n)\to\infty$, and [`realize_budget`](Erdos111/Characterization.lean#L85-L98) gives

$$h_G(n)\le (n-1)g(n)\le n g(n)\le f(n).$$

The empty graph needs no deletions. This argument works even if $f$ decreases infinitely often.

## The construction

Choose a threshold $F(k)$ for each $k$ before building the graph. In [`slow_profile`](Erdos111/Upper.lean#L28-L37), each vertex has at most one earlier neighbor at each edge level. On $n>0$ vertices the first vertex has none. Deleting the first $k$ levels therefore costs at most $k(n-1)$ edges.

The [parity argument](PROOF.md#3-small-subgraphs-of-the-remaining-levels) shows that what remains is bipartite whenever $n\le F(k)$. Choose $F(k)$ so that $g(n)>k$ for $n\ge F(k)$. Then $n<F(g(n))$, since the reverse inequality would give $g(n)>g(n)$. Setting $k=g(n)$ gives the bound for every order on the same graph.

## Erdős's questions

In [1979, p. 154](https://combinatorica.hu/~p_erdos/1979-17.pdf#page=2), Erdős attributes the problem to Hajnal, Szemerédi and himself. Both questions there assume $\chi(G)=\aleph_1$. In [1981, §VII, archive p. 16](https://combinatorica.hu/~p_erdos/1981-16.pdf#page=16), the lower bound applies to every $G$ with $\chi(G)\ge\aleph_1$. For each $C>0$, must some $n$-vertex subgraph require more than $Cn$ deletions? For the upper bound, given $\varepsilon>0$, Erdős asks for a graph with $\chi(G)=\aleph_1$ in which fewer than $n^{1+\varepsilon}$ deletions suffice for every subgraph of every positive order $n$.

* [`tendsto_of_uncountable`](Erdos111/Characterization.lean#L50-L63) gives $h_G(n)>Cn$ for every sufficiently large $n$, as conjectured in [1987, Problem 7, p. 225](https://combinatorica.hu/~p_erdos/1987-28.pdf#page=3).
* [`strict_edge_deletion`](Erdos111/Upper.lean#L83-L94) gives the strict inequality with an explicit finite set of edges. [`one_add_eps`](Solution.lean#L18-L27) gives one graph with $h_G(n)=O_\varepsilon(n^{1+\varepsilon})$ simultaneously for all $\varepsilon>0$.

In [Definition 3.1 of their 1982 paper](https://combinatorica.hu/~p_erdos/1982-11.pdf#page=5), Erdős, Hajnal and Szemerédi take all edges on the chosen vertices. We allow arbitrary finite subgraphs. [Comparison.lean](Erdos111/Comparison.lean#L148) proves that the two maxima agree at every positive order. The positivity assumption matters because Lean's `Set.ncard` also assigns zero to infinite sets.

[Check.lean](Check.lean#L86-L104) spells out the allowed edge sets. The main theorems use vertex types in `Type`. The project proves all five [Formal Conjectures statements](https://github.com/google-deepmind/formal-conjectures/blob/374e25f372e307c1ba4b994f8cceec6167619b39/FormalConjectures/ErdosProblems/111.lean#L89-L158) and imports no unfinished proof from that project.

## Reproduction

The [submitted revision](https://github.com/Fabnil/erdos-111-bipartization/tree/f7a60ff494d0d333a27e399fd7922d8c1c6f2598) uses [Lean 4.37.1](lean-toolchain) and [Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`](lake-manifest.json). In a fresh clone, run

```sh
git checkout --detach f7a60ff494d0d333a27e399fd7922d8c1c6f2598
lake exe cache get
lake --wfail build Erdos111.Upper
lake --wfail build Solution
lake --wfail build
lake env lean Check.lean
```

`Erdos111.Upper` builds without Plasma AI's library. [Characterization.lean](Erdos111/Characterization.lean#L1-L54) imports both developments and proves that their definitions agree. Each of the 21 declarations in [Check.lean](Check.lean) uses exactly `[propext, Classical.choice, Quot.sound]`.

<details>
<summary>Reproduce the export of all 21 proofs</summary>

Run these commands in a POSIX shell after the build above. They use the names in `Check.lean` and include the standard axioms and primitives.

```sh
lake env leanexport Solution -- $(awk '$1 == "#print" && $2 == "axioms" {print $3}' Check.lean) \
  Classical.choice Quot.sound propext Quot Quot.mk Quot.lift Quot.ind \
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble \
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat \
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam \
  > full.ndjson
shasum -a 256 full.ndjson
```

On 1 January 2027 the export was 220,954,306 bytes. Its SHA-256 was `605816d3854a77ff21455f9149099579e34276ea4891df43282ebaa2c1717873`.

On Linux with Bubblewrap, run `lake check --from-export full.ndjson --paranoid`. The local macOS run on our own export used `lake check --from-export full.ndjson --paranoid --inadvisably-no-sandbox`. All six kernels accepted the export.

</details>

## Scope and attribution

Fabnil directed the research. OpenAI Codex agents developed the exact profile argument, wrote the exposition and Lean code, and ported [Plasma AI's lower bound](THIRD_PARTY.md). [PR 6056](https://github.com/TheJustinSunPrize/awards/pull/6056) asks the prize committee to assess two contributions separately.

* **Mathematics.** The [exact profile theorem](https://github.com/Fabnil/erdos-111-bipartization/blob/17838404ad44b3d50f09838ac77036dca7426eb2/SUPPLEMENT.md#exact-profiles) answers the question about the behavior of $h_G$ in [Erdős Problem 111](https://www.erdosproblems.com/111). [Plasma AI](https://github.com/plasma-ai/erdos-111/blob/830596615137e4e33c1d0ff592e97d1ec65730ef/README.md#L42) proved divergence, and their separate note describes how slowly it can occur. We determine exactly which functions arise as $h_G$. We found no such classification in the sources below.
* **Lean.** The [original submission](https://github.com/Fabnil/erdos-111-bipartization/tree/f7a60ff494d0d333a27e399fd7922d8c1c6f2598) formalizes the arbitrary-growth construction, compares the two subgraph conventions and proves the budget criterion. The exact profile theorem came later on 1 January 2027. We claim no priority for the five individual Formal Conjectures statements.

### Earlier work

* The construction uses [Chris Lambie-Hanson's Claim 4.1](https://arxiv.org/pdf/1902.08177#page=7). [Plasma AI, Proposition B](https://github.com/plasma-ai/erdos/blob/bdb2d5d5baaee57fc2dfe588810e501d6063c745/wiki/research/leads/linear_bipartization_countable_coloring/_index.md#L364-L426) and the [November 2026 account](https://github.com/1337isnot1337/solved-conjectures/blob/87d56457b1fc9538d931961c241fb0ba936aac2b/research/erdos-almost-bipartite-graphs/PRIOR-RESOLUTION.md) explain the edge-deletion argument.
* [Tanner Clary](https://github.com/tanclary/erdos-111-palomar) and [C. J. Clingerman](https://github.com/chris01-dev/erdos-111-conjecture) formalized exponent-dependent bounds. [Louis (Prove2Me)](https://github.com/prove2me/formalpedia/blob/9486ba4ce0ddd840ee9b40d13080bb2d2ff1913e/envs/0df444a/Solutions/hex_fe/hex_c2/Sol_Prove2MeCardinalBipartization_small_finite_bipartization.lean#L762-L801) proves a power bound with arbitrarily large chromatic number. [Lean4Human PR 3](https://github.com/lean4human/L4H-20261215-202734-94D0-ErdosNearLinearBipartizationEdgeDeletion/pull/3) contains an earlier strict bound. [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/blob/7e7ea91992f5ec53f76370b4aaa5e8f0a10501bb/proofs/Erdos111.erdos_111.lean#L3237-L3245) covers divergence for induced subgraphs.
* Víctor Uceda Uceda derived the [uniform exponent bound](https://github.com/VictorUceda/erdos-111-uniform-variant/blob/b24f0d18d8425bd063b27ad0e995100ddd648134/lean/Erdos111Uniform.lean#L819-L822) in Lean from the [logarithmic estimate](https://github.com/VictorUceda/erdos-111-uniform-variant/blob/b24f0d18d8425bd063b27ad0e995100ddd648134/lean/Erdos111Uniform.lean#L718-L723) $h_G(n)\le n\lfloor\log_2 n\rfloor$ for $n>0$. His [Theorem 2](https://github.com/VictorUceda/erdos-111-uniform-variant/blob/b24f0d18d8425bd063b27ad0e995100ddd648134/README.md#L46-L55) gives the argument for arbitrary growth in prose.

[Apache 2.0 license](LICENSE) · [Third-party notices](THIRD_PARTY.md)

## Comparison with PR 5042

[PR 5042](https://github.com/TheJustinSunPrize/awards/pull/5042) proves [a linear lower bound](https://github.com/aznikline/jsp-000122-lean/blob/4f678259ddd54440c0f41a69dc8169fbc7dceef2/Jsp000122.lean#L508-L516) for some positive rational constant at arbitrarily large orders. Plasma AI's limit gives more than $Cn$ for every fixed $C>0$ at every sufficiently large order. With $C=1$ this implies the statement in PR 5042. The check below imports only the port of Plasma AI's proof.

<details>
<summary>Lean check using the edge-deletion convention of PR 5042</summary>

After the build above, pass this example to `lake env lean --stdin`. It unfolds [`UncountableChromatic`](https://github.com/aznikline/jsp-000122-lean/blob/4f678259ddd54440c0f41a69dc8169fbc7dceef2/Jsp000122.lean#L32-L33) and allows vertex types in any universe. The example is separate from the 21 declarations at the submitted revision.

```lean
import Erdos111.Plasma.FinalAssembly

open Filter SimpleGraph Set Erdos111.Plasma

/-- Every fixed linear budget fails at all sufficiently large orders.
The deletion set may include edges anywhere in the host graph. -/
theorem linear_budget_fails {V : Type*} (G : SimpleGraph V)
    (hc : IsEmpty (G.Coloring ℕ)) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ W : Finset V, W.card = n ∧
      ∀ E : Finset (Sym2 V), (E.card : ℝ) ≤ C * n →
        ¬ ((G.deleteEdges ↑E).induce ↑W).IsBipartite := by
  classical
  filter_upwards [(tendsto_of_not_countably_colorable_proved G hc).eventually
    (eventually_gt_atTop (max C 0)), eventually_gt_atTop (0 : ℕ)] with n hlarge hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := (lt_div_iff₀ hp).mp hlarge
  by_contra! bad
  have hu : Erdos111.Plasma.h G n ≤ ⌊max C 0 * (n : ℝ)⌋₊ := by
    apply csSup_le'
    rintro _ ⟨A, hf, hnA, rfl⟩
    obtain ⟨E, he, hb⟩ := bad hf.toFinset (by rw [← ncard_coe_finset, hf.coe_toFinset, hnA])
    rw [hf.coe_toFinset] at hb
    let D := (E : Set (Sym2 V)) ∩ A.edgeSet
    have sub : (A.deleteEdges D).coe ≤ (G.deleteEdges ↑E).induce A.verts := by
      intro x y hxy
      rw [Subgraph.coe_adj, Subgraph.deleteEdges_adj] at hxy
      change (G.deleteEdges ↑E).Adj (x : V) (y : V)
      rw [deleteEdges_adj]
      exact ⟨A.adj_sub hxy.1, fun hE => hxy.2 ⟨hE, Subgraph.mem_edgeSet.mpr hxy.1⟩⟩
    have hcost : bipartizationNumber A ≤ D.ncard :=
      Nat.sInf_le ⟨D, inter_subset_right, rfl, Colorable.mono_left sub hb⟩
    apply hcost.trans
    apply (ncard_le_ncard inter_subset_left E.finite_toSet).trans
    rw [ncard_coe_finset]
    exact Nat.le_floor (he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le))
  exact hl.not_ge ((Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity)))

#print axioms linear_budget_fails

/-- Restate the conclusion of aznikline's jsp_000122 (PR 5042) with
UncountableChromatic unfolded. The preceding theorem lets us take ε = 1. -/
theorem linear_subsequence {V : Type*} (G : SimpleGraph V) (hc : IsEmpty (G.Coloring ℕ)) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ N : ℕ, ∃ W : Finset V, N ≤ W.card ∧
      ∀ E : Finset (Sym2 V), (↑E : Set (Sym2 V)) ⊆ G.edgeSet →
        (E.card : ℚ) < ε * W.card →
        ¬ ((G.deleteEdges ↑E).induce ↑W).IsBipartite := by
  refine ⟨1, one_pos, fun N => ?_⟩
  obtain ⟨n, hn, W, hw, bad⟩ :=
    ((eventually_ge_atTop N).and (linear_budget_fails G hc 1)).exists
  refine ⟨W, hw.symm ▸ hn, fun E _ he => bad E ?_⟩
  rw [one_mul, hw] at he
  rw [one_mul]
  exact_mod_cast he.le

#print axioms linear_subsequence
```

</details>
