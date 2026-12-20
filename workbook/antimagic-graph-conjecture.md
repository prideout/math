# Attack Plan: The Antimagic Graph Conjecture

- [Context and current status](#context-and-current-status)
- [Where the polynomial method hits its ceiling](#where-the-polynomial-method-hits-its-ceiling)
- [Open questions](#open-questions)
- [A proof plan for Question A](#a-proof-plan-for-question-a)
- [Next milestones](#next-milestones)
- [References](#references)

## Context and current status

This workbook entry collects the open questions, incomplete proof attempts, and
next steps accompanying
[Note 0001: The Antimagic Graph Conjecture](../notes/0001/antimagic-graph-conjecture.md)
(with Lean proofs in [`lean/Antimagic.lean`](../lean/Antimagic.lean) and
computational scripts in
[`scripts/0001/check_coefficients.py`](../scripts/0001/check_coefficients.py)).

Recall the algebraic setup. For a finite simple graph $`G = (V, E)`$ with
$`n = |V|`$ vertices and $`m = |E|`$ edges, fix orderings of $`E`$ and $`V`$,
write $`s(v) = \sum_{e \ni v} x_e`$, and form the polynomial

```math
P_G(x) = \prod_{e < f} (x_e - x_f)
         \prod_{u < v} \bigl(s(u) - s(v)\bigr).
```

When $`T`$ is a tree on $`n \ge 3`$ vertices ($`m = n - 1`$ edges), $`P_T(x)`$
has degree $`\binom{m}{2} + \binom{m + 1}{2} = m^2`$, and $`c(T)`$ denotes the
coefficient (up to sign) of the single balanced monomial
$`\prod_{e \in E(T)} x_e^m`$ in $`P_T(x)`$.

What is already proved and machine-checked in Note 0001:

- **Theorem 1:** For every connected graph with $`n \ge 3`$ vertices and $`m`$
  edges, lists of $`m + k`$ real numbers suffice (for all real vertex offsets)
  whenever $`km \ge n(n - 1)`$. In particular, $`k = n`$ always works.
- **Lemma 2:** Any connected graph with a spanning tree $`T`$ satisfying
  $`c(T) \neq 0`$ admits valid list labelings from lists of size $`m + 1`$ for
  all offsets.
- **Theorem 3:** For stars $`K_{1, m}`$, $`|c(K_{1, m})| = m!`$ when $`m`$ is
  even and $`0`$ when $`m`$ is odd, settling $`k = 1`$ for all odd-order graphs
  with a universal vertex.
- **Lemma 4:** If a tree $`T`$ has an edge-reversing automorphism, then
  $`c(T) = 0`$.

Meanwhile, preprints from December 2026 handle large order ($`n \ge 10795`$,
Gao–Shan [1]) and minimum degree $`\delta(G) \ge 7`$ (Deng–Yu [2]), leaving
small sparse graphs—especially trees—as the core unresolved regime.

## Where the polynomial method hits its ceiling

The Combinatorial Nullstellensatz [3] separates connected graphs into two very
different regimes:

- **Slightly dense graphs ($`m \ge n + 1`$):** Here the Nullstellensatz *can*
  in principle prove the full Antimagic Graph Conjecture ($`k = 0`$, even with
  arbitrary lists of size $`m`$ and arbitrary offsets). On a connected graph
  with $`m = n + 1`$ edges,
  $`\deg P_G = \binom{n + 1}{2} + \binom{n}{2} = n^2`$, while $`m`$ labels allow exponents up to $`m - 1 = n`$, giving a total degree
  budget of $`m(m - 1) = n(n + 1)`$—leaving $`n`$ units of slack.
- **Trees ($`m = n - 1`$) and unicyclic graphs ($`m = n`$):** On a tree,
  $`\deg P_T = m^2`$, whereas lists of size $`m`$ only allow total degree
  $`m(m - 1)`$—short by $`m`$. This obstruction is real, not merely a weakness
  of the method: with arbitrary vertex offsets, $`k = 0`$ is false for stars
  $`K_{1, m}`$. Consequently, the Nullstellensatz hits a hard ceiling at
  $`k = 1`$ (odd $`n`$) and $`k = 2`$ (even $`n`$) on trees. Reaching $`k = 0`$
  on trees algebraically requires abandoning arbitrary offsets and exploiting
  the specific integer label set $`\{1, \dots, m\}`$ directly (Question C
  below).

## Open questions

The three questions below aim to push past Theorem 1 on sparse graphs, where
neither large-order bounds [1] nor minimum-degree bounds [2] apply.

**Question A.** *Is $`c(T) \neq 0`$ for every tree $`T`$ with an odd number
$`n \ge 3`$ of vertices?*

By Lemma 2, a positive answer would prove Wong and Zhu's [4] one-extra-label
conjecture ($`m + 1`$ labels, all lists and offsets) for every connected graph
of odd order. Computation via
[`check_coefficients.py`](../scripts/0001/check_coefficients.py) confirms that
$`c(T) \neq 0`$ for all $`297`$ trees on $`3, 5, 7, 9`$, or $`11`$ vertices
(and among all trees with $`n \le 11`$, $`c(T) = 0`$ occurs only for the
edge-symmetric trees of Lemma 4 and the odd-edge stars of Theorem 3).

For even $`n \ge 4`$, allowing two extra labels ($`m + 2`$) permits any
degree-$`m^2`$ monomial of $`P_T(x)`$ whose exponents are all at most
$`m + 1`$. Finding one for every even-order tree would prove Wong and Zhu's
two-extra-label conjecture for all connected graphs;
[`check_coefficients.py`](../scripts/0001/check_coefficients.py) finds such a
monomial for every tree on $`4, 6`$, or $`8`$ vertices.

**Question B.** *Let $`G`$ be a connected graph with $`n \ge 4`$ vertices and
$`m = n + 1`$ edges. Does $`P_G(x)`$ always have a monomial with nonzero
coefficient in which every exponent is at most $`m - 1`$?*

A positive answer would prove the full Antimagic Graph Conjecture—even with
arbitrary lists of size $`m`$ and arbitrary offsets—for every connected graph
with at least $`n + 1`$ edges, since every such graph contains a connected
spanning subgraph with $`n + 1`$ edges to which the proof of Lemma 2 applies.
Computation confirms the answer is yes for all $`92`$ such graphs with
$`n \le 7`$.

**Question C.** *For a tree $`T`$ with $`m`$ edges, define (up to sign)*

```math
a(T) = \sum_{\ell} \mathrm{sgn}(\ell)
       \prod_{u < v} \bigl(s_\ell(u) - s_\ell(v)\bigr),
```

*summed over all bijections $`\ell : E(T) \to \{1, \dots, m\}`$. Is
$`a(T) \neq 0`$ for every tree $`T`$ with no edge-reversing automorphism?*

Whenever $`a(T) \neq 0`$, at least one summand is nonzero and its bijection
$`\ell`$ is an antimagic labeling of $`T`$. The proof of Lemma 4 shows that
$`a(T) = 0`$ whenever $`T`$ has an edge-reversing automorphism (composing
$`\ell`$ with $`\sigma_E`$ multiplies the summand by
$`\mathrm{sgn}(\sigma_E)\,\mathrm{sgn}(\sigma_V) = -1`$). Computation verifies
$`a(T) \neq 0`$ for all other trees with at most $`11`$ vertices. Note that
even a complete answer to Question C would still leave symmetric even-order
trees (like $`P_4`$) to be handled separately.

## A proof plan for Question A

Three natural strategies suggest themselves for proving $`c(T) \neq 0`$ on
odd-order trees:

1. **Rewrite $`c(T)`$ as a signed sum of binomial products.** Expand both
   products in $`P_T(x)`$ as Vandermonde determinants:
   $`\displaystyle \prod_{e < f} (x_e - x_f) = \pm \sum_{\lambda_0} \mathrm{sgn}(\lambda_0) \prod_e x_e^{\lambda_0(e)}`$
   and
   $`\displaystyle \prod_{u < v} (s_T(u) - s_T(v)) = \pm \sum_{\tau} \mathrm{sgn}(\tau) \prod_v s_T(v)^{\tau(v)}`$,
   over bijections $`\lambda_0 : E \to \{0, \dots, m - 1\}`$ and
   $`\tau : V \to \{0, \dots, m\}`$. To reach $`\prod_e x_e^m`$, the second
   factor must contribute $`x_e^{\lambda(e)}`$ where
   $`\lambda(e) = m - \lambda_0(e) \in \{1, \dots, m\}`$ is a bijection
   $`\lambda : E \to \{1, \dots, m\}`$. Expanding each $`s_T(v)^{\tau(v)}`$
   splits each $`\lambda(e)`$ ($`e = uv`$) into nonnegative integers
   $`a_{u, e} + a_{v, e} = \lambda(e)`$ summing to $`\tau(v)`$ at every vertex
   $`v`$. Because $`T`$ is a tree, peeling from the leaves shows that at most
   one such split exists for a given pair $`(\tau, \lambda)`$, contributing
   $`\prod_v \tau(v)! / \prod_{e = uv} (a_{u, e}!\, a_{v, e}!)`$. Since
   $`\prod_{v \in V} \tau(v)! = 0!\,1!\cdots m! = \prod_{e \in E} \lambda(e)!`$,
   the factorials collapse into binomial coefficients:
   $`\displaystyle c(T) = \pm \sum_{\tau, \lambda} \mathrm{sgn}(\tau)\,\mathrm{sgn}(\lambda) \prod_{e \in E} \binom{\lambda(e)}{k_e}`$,
   summed over pairs $`(\tau, \lambda)`$ admitting a valid split, where $`k_e`$
   is either part of $`\lambda(e)`$.
2. **Sign-reversing involution.** Search for an involution on valid pairs
   $`(\tau, \lambda)`$ that flips $`\mathrm{sgn}(\tau)\,\mathrm{sgn}(\lambda)`$
   while preserving $`\prod_e \binom{\lambda(e)}{k_e}`$, leaving only fixed
   points of a common sign—with total weight $`m!`$ on even-edge stars and none
   on the symmetric trees of Lemma 4.
3. **Induction by leaf moves.** Every tree can be transformed into a star by
   repeatedly detaching a leaf and reattaching it to an adjacent vertex.
   Understanding how $`c(T)`$ transforms under a single leaf move would yield
   an inductive proof, though signs must be tracked carefully: on $`5`$-vertex
   trees, $`|c(T)|`$ takes the irregular values $`24, 8, 196`$.

**A dead end to avoid:** for prime $`n`$, one might hope that $`n \nmid c(T)`$
for every $`n`$-vertex tree. This holds for $`n \le 7`$, but fails for $`30`$
of the $`235`$ trees on $`11`$ vertices.

## Next milestones

Concrete intermediate goals ranked by tractability:

1. **Extend Theorem 3 via interpolation on roots of unity.** Compute $`c(T)`$
   analytically for structured odd-order tree families—starting with double
   stars, brooms, and spiders—using Alon's multivariate coefficient formula
   over roots of unity or structured grids.
2. **Test Question A and Question C further computationally.** Push
   [`check_coefficients.py`](../scripts/0001/check_coefficients.py) to
   $`n = 13`$ for $`c(T)`$ (especially checking prime divisibility and sign patterns under
   single leaf moves) and to $`n = 8, 9`$ for Question B.
3. **Sharpen the permanent-theorem expansion step toward Question B.** In
   Theorem 1, the factor of $`2`$ in Wu and Yang's permanent theorem [5] is the
   sole obstruction preventing the same method from closing Question B; examine
   whether a non-uniform exponent cap or tree-plus-two-edges structure avoids
   the worst-case subfamilies.

## References

1. Yuping Gao and Songling Shan, "Proof of the antimagic labeling conjecture
   for graphs and digraphs of large order," preprint (2026),
   [arXiv:2612.27761](https://arxiv.org/abs/2612.27761).
2. Kecai Deng and Xiaowei Yu, "Weighted antimagic labelings of graphs of
   minimum degree at least seven," preprint (2026),
   [arXiv:2612.08507](https://arxiv.org/abs/2612.08507).
3. Noga Alon, "Combinatorial Nullstellensatz," *Combinatorics, Probability and
   Computing* **8** (1999), 7–29.
4. Tsai-Lien Wong and Xuding Zhu, "Antimagic labelling of vertex weighted
   graphs," *Journal of Graph Theory* **70**(3) (2012), 348–359.
5. Hehui Wu and Ningyuan Yang, "Proof of the weighted permanent conjecture,"
   preprint (2026), [arXiv:2612.29378](https://arxiv.org/abs/2612.29378).
