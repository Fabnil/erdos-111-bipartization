# Edge deletion in uncountably chromatic graphs

For a graph $G$, let $h_G(n)$ be the smallest number of edges that suffice to make every $n$-vertex subgraph bipartite. The subgraph can be arbitrary, and the deleted edges must belong to it.

**Exact deletion threshold for Erdős #111.** Given any $f:\mathbb N\to\mathbb N$, there exists a graph $G$ of uncountable chromatic number satisfying $h_G(n)\le f(n)$ for every $n$ if and only if $f(n)/n\to\infty$. The witness can have $\chi(G)=\aleph_1$.

[**Statement and proof**](Erdos111/Characterization.lean) · [**Mathematical argument**](PROOF.md) · [**Type and axiom checks**](Check.lean) · [**Sources**](THIRD_PARTY.md)

## What the Lean proof adds to Plasma AI's result

[Erdős Problem 111](https://www.erdosproblems.com/111) asks how $h_G(n)$ behaves and, specifically, whether $h_G(n)/n$ tends to infinity when $\chi(G)=\aleph_1$.

**Must the ratio diverge?** Yes. [Plasma AI's Lean proof](https://github.com/plasma-ai/erdos-111/blob/830596615137e4e33c1d0ff592e97d1ec65730ef/Erdos111/FinalAssembly.lean#L32-L41) settles this for every graph with no countable proper coloring. In particular, every fixed budget $Cn$ eventually fails for each such graph. We use their proof for the necessary direction.

**How slowly can it diverge?** [Plasma AI's README](https://github.com/plasma-ai/erdos-111/blob/830596615137e4e33c1d0ff592e97d1ec65730ef/README.md#L42) specifies that their Lean development stops at divergence. Our [`arbitrarily_slow`](Erdos111/Upper.lean#L40-L47) proves in Lean that for **every** $g:\mathbb N\to\mathbb N$ tending to infinity, there is **one** graph of chromatic number $\aleph_1$ with $h_G(n)\le (n-1)g(n)$ at every positive order. Thus the ratio must diverge, yet it can stay below any prescribed divergent rate from some point on.

**Which budgets work?** [`exact_budget`](Erdos111/Characterization.lean#L102-L113) gives a complete answer to the upper-bound question. If $f(n)/n$ fails to tend to infinity, Plasma AI's result rules out every possible witness. Otherwise set $g(0)=0$ and $g(n)=\lfloor f(n)/n\rfloor$ for $n>0$. The construction gives

$$h_G(n)\le (n-1)g(n)\le n g(n)\le f(n).$$

The empty subgraph needs no deletions. The criterion decides feasibility for every budget, including ones with occasional dips. A witness may use fewer than $f(n)$ deletions.

For example, $f(n)=n\lceil\log_2\log_2(n+4)\rceil$ works. Changing the budget to $n$ at every power of two makes it impossible, regardless of how large it is elsewhere.

The upper estimate already appeared in the mathematical literature, including [Plasma AI's separate research note, Proposition B and its consequences](https://erdosproblems.ai/wiki/research/leads/linear_bipartization_countable_coloring). Our contribution is the Lean construction for arbitrary growth, the proof that the two graph conventions agree, and the two directions of the exact criterion in one checked development.

## How the construction works

The graph is built from histories of colorings of sequences of countable ordinals. Each vertex has at most one earlier neighbor at each level. Deleting the first $k$ levels costs at most $k(n-1)$ edges on $n$ vertices because a least vertex has no earlier neighbor. The remaining levels enforce bipartiteness up to a size threshold $F(k)$ that we can prescribe in advance. [`slow_profile`](Erdos111/Upper.lean#L28-L37) proves

$$
\forall F:\mathbb N\to\mathbb N\;\exists G\quad
\chi(G)=\aleph_1,\qquad
n\le F(k)\ \Longrightarrow\ h_G(n)\le k(n-1)
\quad\text{for all } k,n.
$$

Here subtraction on natural numbers is truncated at zero. Given $g(n)\to\infty$, choose $F(k)$ so that $g(n)>k$ whenever $n\ge F(k)$. Then $n\le F(g(n))$, so taking $k=g(n)$ proves the desired estimate on the same graph for all $n$.

## Statements

All declarations below are in `Erdos111`. The vertex type is in Lean's lowest type universe.

| Declaration | Content |
| --- | --- |
| [`exact_budget`](Erdos111/Characterization.lean) | Necessary and sufficient condition with explicit finite deletion sets |
| `exact_budget_aleph_one`, `exact_budget_induced` | Same threshold at chromatic number $\aleph_1$ and for induced subgraphs of positive order |
| [`erdos_111`](Erdos111/Characterization.lean) | The divergence theorem using Plasma AI's proof and the comparison of definitions |
| [`erdos_111.variants.lower_bound`, `upper_bound_existence`, `erdos_conjecture`](Solution.lean) | The linear lower bound and both exponent-dependent upper bounds |
| [`slow_profile`](Erdos111/Upper.lean) | The estimate for every sequence of thresholds $F$ |
| [`arbitrarily_slow`](Erdos111/Upper.lean) | The estimate for every $g$ tending to infinity |
| [`hG_eq_maxSubgraphEdgeDistToBipartite`](Erdos111/Comparison.lean) | Equality of the two distance conventions at each positive order |
| [`arbitrarily_slow_induced`](Erdos111/Upper.lean) | The estimate for induced subgraphs in the convention of the main problem |
| [`strict_power_bound`](Erdos111/Upper.lean) and [`strict_edge_deletion`](Erdos111/Upper.lean) | For each fixed $\varepsilon>0$, one graph has $h_G(n)<n^{1+\varepsilon}$ for every positive $n$. The second declaration provides the finite edge sets explicitly. |
| [`erdos_111.variants.one_add_eps`](Solution.lean) | A single graph has $h_G(n)=O_\varepsilon(n^{1+\varepsilon})$ simultaneously for every $\varepsilon>0$ |

The project proves all five [Formal Conjectures declarations](https://github.com/google-deepmind/formal-conjectures/blob/374e25f372e307c1ba4b994f8cceec6167619b39/FormalConjectures/ErdosProblems/111.lean#L89-L158). The definitions in [Definitions.lean](Definitions.lean) and [Comparison.lean](Erdos111/Comparison.lean) come from the same revision. No proof template or unproved statement from Formal Conjectures is imported.

[Proof](PROOF.md) gives the mathematical argument and maps the steps to the source files.

## Reproduction

Lean 4.37.1 is selected by [lean-toolchain](lean-toolchain). Mathlib is pinned to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, with transitive dependencies pinned in [lake-manifest.json](lake-manifest.json). From a fresh checkout, run

```sh
lake exe cache get
lake --wfail build Solution
lake --wfail build
lake env lean Check.lean
```

[Check.lean](Check.lean) verifies the types and prints axiom dependencies. Each of the 21 declarations audited there has the same dependencies, `[propext, Classical.choice, Quot.sound]`.

## Scope and attribution

* [Erdős, 1981, Section VII, page 16 of the archive copy](https://combinatorica.hu/~p_erdos/1981-16.pdf#page=16) states the strict power bound with the graph chosen after the exponent. [Erdős, Hajnal and Szemerédi, 1982, pages 121–122](https://combinatorica.hu/~p_erdos/1982-11.pdf#page=5) give the finite-order profile and earlier bounds. See also [Erdős Problem 111](https://www.erdosproblems.com/111).
* The layer structure comes from [Chris Lambie-Hanson, Section 4, Claim 4.1, pages 6–8](https://arxiv.org/pdf/1902.08177#page=6). [Plasma AI, Proposition B](https://erdosproblems.ai/wiki/research/leads/linear_bipartization_countable_coloring) and the [November 2026 note on the construction](https://github.com/1337isnot1337/solved-conjectures/blob/87d56457b1fc9538d931961c241fb0ba936aac2b/research/erdos-almost-bipartite-graphs/PRIOR-RESOLUTION.md) explicitly record the deduction for edge deletion.
* [Tanner Clary](https://github.com/tanclary/erdos-111-palomar) and [C. J. Clingerman](https://github.com/chris01-dev/erdos-111-conjecture) gave Lean proofs for the exponent-dependent asymptotic statement. [Lean4Human PR 3](https://github.com/lean4human/L4H-20261215-202734-94D0-ErdosNearLinearBipartizationEdgeDeletion/pull/3) contains an earlier strict bound.
* [Víctor Uceda Uceda](https://github.com/VictorUceda/erdos-111-uniform-variant/blob/b24f0d18d8425bd063b27ad0e995100ddd648134/lean/Erdos111Uniform.lean#L718-L723) proves a logarithmic bound in Lean that suffices for [the uniform exponent variant](https://github.com/VictorUceda/erdos-111-uniform-variant/blob/b24f0d18d8425bd063b27ad0e995100ddd648134/lean/Erdos111Uniform.lean#L819-L822). His [Theorem 2 and scope statement](https://github.com/VictorUceda/erdos-111-uniform-variant/blob/b24f0d18d8425bd063b27ad0e995100ddd648134/README.md#L46-L55) give the arbitrary-growth bound in prose. An earlier [Lean proof for the induced-subgraph formulation of the divergence theorem](https://github.com/lefttosolve2/open-math-agents/blob/7e7ea91992f5ec53f76370b4aaa5e8f0a10501bb/proofs/Erdos111.erdos_111.lean#L3237-L3245) also exists.
* Fabnil directed the project. OpenAI Codex agents developed the upper construction, the comparison proofs, the threshold characterization, the port and the write-up. The lower bound uses [Plasma AI's existing library](THIRD_PARTY.md), with explicit equivalences to the definitions used here. This submission concerns the Lean contribution to the full threshold. There is no claim to priority for the five individual Formal Conjectures statements or to external peer review.
* [Apache 2.0 license](LICENSE). See [third-party notices](THIRD_PARTY.md).
