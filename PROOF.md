# Bipartization with arbitrarily slow growth above linear

Fix $F:\mathbb N\to\mathbb N$. We construct a graph $G$ of chromatic number $\aleph_1$ in which every $n$-vertex subgraph becomes bipartite after deleting at most $k(n-1)$ edges whenever $1\le n\le F(k)$. The empty graph needs no deletions. Replace $F(k)$ by the maximum of its values through $k$ so that $F$ is nondecreasing. This only strengthens the requirements.

The construction uses the layers of [Lambie-Hanson, Claim 4.1](https://arxiv.org/pdf/1902.08177#page=7). For the existence of the required pairs of sequences we give a direct argument with countable ordinals.

## 1. A pair of words of the same color

Write $W=(\omega_1)^\mathbb N$. Partition the coordinates into successive blocks numbered $j=0,1,\ldots$. Block $j$ has width $2(r+1)^2+3$ where $r=F(j)$. In a single block write $x\to_r y$ if both lists are strictly increasing and

$$x_{i+r}<y_i<x_{i+r+1}$$

whenever the last index is in the block. Indices here are local to the block.

**Claim.** For every $c:W\to\mathbb N$ there are distinct words $x,y$ of a common color $m$ with $x\to_{F(j)}y$ on each block $j\le m$.

Let $N_m$ be the total width through block $m$. For a fixed $m$, call a prefix of length $N_m$ live if it extends to a word of color $m$. At smaller lengths a prefix is live if an unbounded set of countable ordinals can be appended to keep it live.

Some $m$ has a live empty prefix. Otherwise construct one word coordinate by coordinate. For each $m$ whose prefix is already dead and has length below $N_m$, the choices making it live form a bounded set. The countably many bounds have a common strict upper bound below $\omega_1$. Append this ordinal. For the resulting word's own color $m$, the prefix of length $N_m$ must be both dead and live, a contradiction.

Fix that $m$. Place the entry at global index $i$ of the first word in slot $2i$, and the corresponding entry of the second in slot $2(i+F(j))+1$ when $i$ lies in block $j$. Both schedules are increasing and their ranges disjoint. Fill slots in increasing order with strictly increasing countable ordinals. A slot assigned to one of the two prefixes must keep that prefix live. Its live choices are unbounded, so this is always possible. The slot order gives the required inequalities. Extend the two live prefixes to words of color $m$. Their first entries differ.

This proves the claim. See [Diagonal.lean](Erdos111/Diagonal.lean), [Schedule.lean](Erdos111/Schedule.lean) and [Blocks.lean](Erdos111/Blocks.lean).

## 2. A sparse graph of chromatic number exactly $\aleph_1$

Well-order $W$. Say $x$ and $y$ are compatible through $m$ when on each block through $m$ the relation above holds in one of the two directions. A vertex consists of a word $x$ and a natural-valued function $\tau$ on words. Only its values strictly below $x$ matter. A restricted history is extended by zero outside its domain.

For each $m$, if possible choose one $y<x$ with $\tau(y)=m$ compatible with $x$ through $m$. Join $(x,\tau)$ by an edge of level $m$ to the vertex consisting of $y$ and the restriction of $\tau$ to words below $y$. There are no other edges.

There is a coloring with $\aleph_1$ colors by recursion along the well-order. A vertex has at most countably many neighbors at earlier words and none at its own word.

Conversely, suppose $C$ is a proper natural-valued coloring of the graph. Define $c(x)$ recursively to be $C$ evaluated at $x$ with the history of all earlier values of $c$. The claim gives two compatible words of the same color $m$. At the later word the earlier one is an eligible choice at level $m$. Whichever eligible word was selected has color $m$ in the history. Restriction gives exactly the history used when coloring that word. This produces a monochromatic edge, a contradiction. See [Histories.lean](Erdos111/Histories.lean).

## 3. Small subgraphs of the remaining levels

Take a subgraph on $n\le r=F(k)$ vertices and delete every edge of level below $k$. When $n>0$, a vertex with least word has no earlier neighbor there. For each of the other $n-1$ vertices, each deleted level accounts for at most one earlier neighbor. The number deleted is therefore at most $k(n-1)$.

Every remaining edge admits one of the two orientations of $\to_r$ on block $k$. To see that the remaining graph is bipartite, choose a root in each component. We show that all walks from a vertex $v$ to its root $z$ of length at most $r$ have the same parity.

Put $M=(r+1)^2$. For such a walk of length $\ell$, let $a$ be the number of steps in the forward orientation. The middle entry $z_M$ of the root block lies between entries $v_i$ and $v_{i+\ell}$ with

$$ i=M+a(2r+1)-\ell(r+1). $$

This follows by induction backwards along the walk. A forward step adds $r$ to the left index, a reverse step subtracts $r+1$, and each step increases interval width by one. With $\ell\le r$, all needed comparisons stay within the block. In a nontrivial component each vertex block is increasing because of an incident edge.

Two such intervals for the same endpoints must overlap. Their centers differ by an integral multiple of $r+\tfrac12$, since the center is $M+(2a-\ell)(r+\tfrac12)$. The sum of their radii is at most $r$, so the centers agree. Hence the two lengths have the same parity. Color each vertex by parity of a simple path to the root. Its length is less than $r$ and adjoining one edge gives a walk of length at most $r$, proving that adjacent colors differ. Isolated vertices are unrestricted.

See [Specker.lean](Erdos111/Specker.lean) and [Bounds.lean](Erdos111/Bounds.lean).

## 4. Consequences

Given any $g:\mathbb N\to\mathbb N$ tending to infinity, choose $F(k)$ so that $g(n)>k$ for $n\ge F(k)$. Then $n\le F(g(n))$ and the threshold estimate gives $h_G(n)\le(n-1)g(n)$.

For a fixed $\varepsilon>0$, take $g(n)=\lfloor n^\varepsilon\rfloor$. For positive $n$ this yields $(n-1)g(n)<n^{1+\varepsilon}$. The deleted edge set can be chosen from the given subgraph. For the uniform variant take $F(k)=2^k$ once and for all. At positive order $n$, take $k=1+\lfloor\log_2 n\rfloor$. For each $\varepsilon>0$ Bernoulli's inequality gives

$$1+\lfloor\log_2 n\rfloor(2^\varepsilon-1)\le n^\varepsilon,$$

which proves the required simultaneous asymptotic bounds.

Finally, the worst case among finite subgraphs on a fixed nonempty vertex set is the induced graph. Restrict any bipartite spanning subgraph to see monotonicity, and identify deleted edges on the subtype with their images in the ambient vertex type. In Lean the induced definition uses `Set.ncard`, which is zero for infinite sets. This is why the equality theorem assumes positive order. The arbitrary-subgraph definition requires finiteness explicitly and works at zero as well.

See [Comparison.lean](Erdos111/Comparison.lean), [Asymptotics.lean](Erdos111/Asymptotics.lean), [Upper.lean](Erdos111/Upper.lean) and [Solution.lean](Solution.lean).

## 5. Which budgets are possible?

Fix $f:\mathbb N\to\mathbb N$. A graph of uncountable chromatic number with $h_G(n)\le f(n)$ for every $n$ exists **if and only if** $f(n)/n\to\infty$.

**Necessity.** We use the [theorem of Plasma AI, sections 1–6](https://github.com/plasma-ai/erdos-111/blob/830596615137e4e33c1d0ff592e97d1ec65730ef/blueprint/proof.md). It gives $h_G(n)/n\to\infty$ whenever $G$ has no proper coloring by natural numbers. The main ingredient is that a fixed linear deletion bound implies countable colorability. For each $K>0$, deleting countably many vertices preserves uncountable chromatic number. Thus one can keep finding pairwise disjoint finite witnesses costing more than $2K$ times their order through all countable stages. Infinitely many have the same order $v>0$. Packing $\lfloor n/v\rfloor$ such witnesses and adding isolated vertices to the subgraph gives cost greater than $Kn$ for $n\ge 2v$. The assumed budget dominates this cost. The full lower-bound proof is included in [Plasma](Erdos111/Plasma/FinalAssembly.lean).

**Sufficiency.** For $n>0$ put $g(n)=\lfloor f(n)/n\rfloor$, and put $g(0)=0$. Then $g(n)\to\infty$. Apply §4 once. For every positive $n$ the resulting graph satisfies
$$h_G(n)\le(n-1)g(n)\le n g(n)\le f(n).$$
The empty graph needs no deletions. The graph obtained has chromatic number exactly $\aleph_1$.

In [Characterization.lean](Erdos111/Characterization.lean), `plasma_cost`, `plasma_max` and `plasma_chromatic` equate the definitions across the two developments. The lemma `allowsBudget_iff` converts a bound into actual finite edge sets and conversely. For a finite subgraph, deleting every edge is feasible. The possible deletion sizes therefore have a minimum. The costs of graphs on $n$ vertices are bounded by $n^2$, so the natural-number supremum is a valid upper bound. The proof of `exact_budget` then uses the two implications above.
