# Which functions occur as exact deletion costs?

For a finite graph $H$, let $b(H)$ be the fewest edges one has to delete to make $H$ bipartite. Write $h_G(n)$ for the maximum of $b(H)$ over the $n$-vertex subgraphs of $G$, with $h_G(0)=0$. For each fixed vertex set, its induced subgraph attains the largest cost. Adding edges cannot decrease $b$.

The [budget theorem](PROOF.md#5-which-budgets-are-possible) decides when $h_G\le f$ is possible. What if we require **equality at every order**? The distinction matters even among profiles of infinite graphs for which $f(n)/n\to\infty$.

## Exact profiles

**Theorem.** Let $f:\mathbb N\to\mathbb N$. There is a graph $G$ of uncountable chromatic number with $h_G=f$ if and only if both conditions below hold.

1. For each $N$ there is a finite graph on between $N$ and $N(N+1)/2$ vertices whose profile agrees with $f$ at every order from $0$ through $N$. Extending a maximizing set by one vertex shows that this condition forces $f$ to be nondecreasing, so the minimum below exists.
2. The least increment over *all* starting orders grows superlinearly. In formulas,

$$d(n)=\min_{m\ge 0}\bigl(f(m+n)-f(m)\bigr),\qquad \frac{d(n)}{n}\longrightarrow\infty.$$

One can take $\chi(G)=\aleph_1$. For a given $N$ the search in condition 1 is finite. The graph can depend on $N$.

**Necessity.** For every $m$ choose a set $S_m$ of $m$ vertices attaining $h_G(m)$. The maximum exists since the costs are integers between $0$ and $\binom m2$. The graph induced on $\bigcup_{m\le N} S_m$ passes the first test.

Now delete the countable set $\bigcup_{m\ge0}S_m$ from $G$. The remaining graph $K$ still has uncountable chromatic number. Otherwise one could extend a countable coloring by giving each deleted vertex a fresh color. For any $m,n$, combine $S_m$ with a set of $n$ vertices attaining $h_K(n)$. A bipartizing deletion must pay for the edges inside each part, so

$$f(m+n)\ \ge\ f(m)+h_K(n).$$

The same $K$ works for every $m$. Hence $d(n)\ge h_K(n)$, and [Plasma AI's divergence theorem](https://github.com/plasma-ai/erdos-111/blob/830596615137e4e33c1d0ff592e97d1ec65730ef/Erdos111/FinalAssembly.lean#L32-L36) gives the second condition.

**Sufficiency.** First realize $f$ on a countably infinite graph $H$. In a graph passing the test for $N$, label the vertices of a maximizing set for each $m\le N$ by $(m,1),\ldots,(m,m)$. A vertex can have several labels. Pass to a subsequence along which equality and adjacency stabilize for each pair of labels. This is possible by diagonal selection since there are countably many pairs and finitely many outcomes per pair.

Identify labels that eventually coincide and use eventual adjacency for the edges of $H$. Any finite tuple of distinct vertices appears with the same adjacencies at every sufficiently late stage, so its cost is bounded by $f$ at that order. The labels of each fixed order still give a maximizing tuple. Thus $h_H=f$.

By the budget theorem there is a graph $K$ with $\chi(K)=\aleph_1$ and $h_K\le d$. Take $G$ to be the disjoint union of $H$ and $K$. A subgraph using $m$ vertices of $H$ and $n$ of $K$ costs at most

$$f(m)+d(n)\le f(m+n).$$

The subgraph $H$ attains equality at every order, and adding it leaves the chromatic number of $K$ unchanged. This proves the theorem.

[Lean proof](Erdos111/Exact.lean#L120-L139) · [Uniform lower bound](Erdos111/Growth.lean#L104) · [Countable realization](Erdos111/Compact.lean). The Lean proof uses an ultrafilter to stabilize the countably many tests.

<details>
<summary>Why the ordinary limit alone is insufficient (a separate example on paper)</summary>

We construct a countably infinite graph $X$ with $h_X(n)/n\to\infty$ whose profile has arbitrarily long constant intervals. Thus every finite test holds but $d(n)=0$ for every $n$.

For positive $k$ and nonnegative $r$, take a smallest nonempty finite graph $L$ with $b(L)\ge k|V(L)|$ in which all subgraphs on at most $r$ vertices are bipartite. To see existence, use [the threshold construction](Erdos111/Upper.lean#L28-L37) with $F(0)=r$, then apply divergence to obtain a finite witness. By minimality, omitting $t$ vertices of $L$ lowers its cost by at least $kt$. Every part of size $s$ costs at most $(k+1)s$, even the whole block, since one can isolate a vertex at a cost of at most $s-1$ edges and apply minimality to the rest.

Take a disjoint union of finite runs of identical blocks. Put $M_0=P_0=0$. At step $j\ge1$ we have $P_{j-1}$ vertices and have already chosen a block $B_j$ with parameters $(2(j+1), M_{j-1}+j-1)$. Start with $B_1$ of parameters $(4,0)$.

* Choose $F_j$ with parameters $(j,2(P_{j-1}+j))$. Append copies of $B_j$ until the total order $M_j$ is at least $2\max(P_{j-1},|V(F_j)|)$.
* Choose $B_{j+1}$ with parameters $(2(j+2),M_j+j)$. Append copies of $F_j$ until the total order $P_j$ is at least $2\max(M_j,|V(B_{j+1})|)$.

For $M_j\le n\le P_j$, whole copies of $F_j$ can fill between $n/2$ and $n$ vertices. Each copy has size at most $n/2$ and their total size is at least $P_j/2$. Pad with arbitrary vertices. The same argument with $B_{j+1}$ works up to $M_{j+1}$, so $h_X(n)\ge jn/2$ throughout these two intervals.

Now select $M_j+q$ vertices with $0\le q\le j$, of which $u$ come after the first $M_j$ vertices. All blocks after the run of $F_j$ contribute zero by their size thresholds. If $u\le 2(P_{j-1}+j)$, the $F_j$ blocks also contribute zero. Otherwise more than $u/2$ vertices are missing from the run of $B_j$. The resulting loss exceeds $(j+1)u$, which covers the entire possible contribution of $F_j$. Hence the cost never exceeds that of the first $M_j$ vertices. Taking all of them and padding attains this bound throughout the interval.

</details>

## Four colors

On [page 210 of his 1985 paper](https://combinatorica.hu/~p_erdos/1985-26.pdf#page=10), Erdős asks whether a finite subgraph requiring more than $Cn$ deletions can itself have chromatic number four.

**Theorem.** For every graph $G$ with $\chi(G)\ge\aleph_1$ and every $C>0$, each sufficiently large $n$ admits an $n$-vertex subgraph $A$ of $G$ with $\chi(A)=4$ and $b(A)>Cn$. The same holds with $\chi(A)=3$.

**Proof.** A maximum cut of a finite graph $L$ leaves exactly $b(L)$ edges inside the two parts. Give each vertex an independent random bit. Some assignment separates at least half these internal edges. Split both parts by this bit and keep the edges between distinct classes. This gives a four-colorable subgraph after removing at most $b(L)/2$ edges. Its cost is at least $b(L)/2$, since deleting edges lowers the cost by at most the number deleted.

Reserve a fixed finite induced subgraph $B$ of $G$ with chromatic number exactly four. Such a graph exists by compactness of three-colorability, followed by taking a minimal finite obstruction and coloring the last vertex with a fourth color. Removing $B$ leaves a graph of uncountable chromatic number.

For $m=n-|V(B)|$ large, divergence gives an $m$-vertex subgraph $L$ of the remainder with $b(L)>4Cm$. Apply the cut construction and adjoin $B$ without any edges between the two parts. For $n\ge 2|V(B)|$ the result has chromatic number exactly four and costs more than $2Cm\ge Cn$.

For three colors start with $n$ vertices and cost greater than $4Cn$. After assigning bits as above, choose the side with more internal edges separated by the bits, breaking ties arbitrarily. Split only that side. At least a quarter of the internal edges are retained, so the cost exceeds $Cn$. Positive cost rules out two colors.

These are ordinary subgraphs. In a complete graph, an induced subgraph of chromatic number four has just four vertices.

[Lean proof](Erdos111/Four.lean#L105) · [Finite cut estimates](Erdos111/Cuts.lean#L174) · [Four-chromatic obstruction](Erdos111/FourCore.lean)

## Scope and verification

Fabnil directed this work with OpenAI Codex. These results were developed after the [submitted budget proof](https://github.com/Fabnil/erdos-111-bipartization/tree/f7a60ff494d0d333a27e399fd7922d8c1c6f2598). Both arguments use [Plasma AI's lower bound](THIRD_PARTY.md). The exact profile theorem also uses the upper construction in that submission.

At the revision containing this note, run the following commands in the repository root.

```sh
lake exe cache get
lake --wfail build Erdos111.Exact Erdos111.Four Erdos111.Order
lake --wfail build Solution
lake --wfail build
lake env lean Check.lean
lake env lean SupplementCheck.lean
```

[SupplementCheck.lean](SupplementCheck.lean) expands both profile conditions and checks the historical statements with explicit deletion sets. It also checks the quantifiers in [the 1981 problem](Erdos111/Original.lean#L64-L76) and the dependence on the exponent. Each of the 20 additional declarations reports `[propext, Classical.choice, Quot.sound]`.
