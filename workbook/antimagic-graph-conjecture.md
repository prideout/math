# Attack Plan: The Antimagic Graph Conjecture

- [Context and current status](#context-and-current-status)
- [Theorem 4: Exact closed form for subdivided stars](#theorem-4-exact-closed-form-for-subdivided-stars)
- [Generalization to double stars](#generalization-to-double-stars)
- [Fresh ideas from recent Lean formalizations](#fresh-ideas-from-recent-lean-formalizations)
- [Where the polynomial method hits its ceiling](#where-the-polynomial-method-hits-its-ceiling)
- [Open questions](#open-questions)
- [A proof plan for Question A](#a-proof-plan-for-question-a)
- [Next milestones](#next-milestones)
- [References](#references)

## Context and current status

This workbook entry collects the open questions, fresh research directions, new
results, and next steps accompanying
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

What is proved and machine-checked in [`lean/Antimagic.lean`](../lean/Antimagic.lean):

- **Theorem 1 (`exists_list_antimagic`):** For every connected graph with
  $`n \ge 3`$ vertices and $`m`$ edges, lists of $`m + k`$ real numbers suffice
  (for all real vertex offsets) whenever $`km \ge n(n - 1)`$. In particular,
  $`k = n`$ always works.
- **Lemma 2 (`exists_list_antimagic_of_treeCoeff`):** Any connected graph with
  a spanning tree $`T`$ satisfying $`c(T) \neq 0`$ admits valid list labelings
  from lists of size $`m + 1`$ for all real vertex offsets.
- **Theorem 3 (`natAbs_treeCoeff_starGraph`,
  `exists_list_antimagic_universal`):**
  For stars $`K_{1, m}`$, $`|c(K_{1, m})| = m!`$ when $`m`$ is even and $`0`$
  when $`m`$ is odd, settling $`k = 1`$ for all odd-order graphs with a
  universal vertex.
- **Lemma 4 (`treeCoeff_eq_zero_of_edge_reversing_aut`):** If a tree $`T`$ has
  an edge-reversing automorphism, then $`c(T) = 0`$.
- **Theorem 4 (`natAbs_treeCoeff_subdividedStarGraph`,
  `exists_list_antimagic_of_deg_ge_sub_two`):** For subdivided stars
  $`S(1, n - 3)`$ ($`n \ge 3`$), $`|c(S(1, n - 3))| = (n - 3)!\, |s_n|`$ has an
  exact closed form that is nonzero for **every** $`n \ge 5`$ (both even and
  odd $`n`$), as well as $`n = 3`$. Consequently, **every connected graph on
  $`n \ge 5`$ vertices with a vertex of degree at least $`n - 2`$—other than an
  even-order star $`K_{1, n - 1}`$—admits valid list-antimagic labelings from
  lists of size $`m + 1`$ for all real vertex offsets.**

Meanwhile, preprints from December 2026 handle large order ($`n \ge 10795`$,
Gao–Shan [1]) and minimum degree $`\delta(G) \ge 7`$ (Deng–Yu [2]), leaving
small sparse graphs—especially trees and sparse low-degree graphs—as the core
unresolved regime.

## Theorem 4: Exact closed form for subdivided stars

A major surprise of extending Theorem 3 beyond stars is that the $`k = 1`$
one-extra-label bound is **not** restricted to odd-order graphs. Let
$`S(1, n - 3)`$ ($`n \ge 3`$, $`m = n - 1`$) be the **subdivided star**
obtained from $`K_{1, n - 2}`$ by subdividing a single edge once (equivalently,
the double star with $`1`$ leaf on hub $`0`$ and $`n - 3`$ leaves on hub $`1`$).

**Theorem 4** (machine-checked in
[`lean/Antimagic.lean`](../lean/Antimagic.lean),
`natAbs_treeCoeff_subdividedStarGraph` and
`treeCoeff_subdividedStarGraph_ne_zero`). *For every $`n \ge 3`$,*

```math
|c(S(1, n - 3))| = (n - 3)!\, |s_n|,
```

*where*

```math
s_n = \begin{cases}
\displaystyle \frac{3^n - 1}{4} - \frac{n(2^n - 1)}{3}
  & \text{if } n \text{ is even}, \\ 
\displaystyle -\frac{3^n + 1}{4} + \frac{(n + 3)\, 2^n + n}{3} - (n^2 - n + 2)
  & \text{if } n \text{ is odd}.
\end{cases}
```

*In particular, $`c(S(1, n - 3)) = 0`$ if and only if $`n = 4`$ (where
$`S(1, 1) \cong P_4`$ has an edge-reversing automorphism), and
$`c(S(1, n - 3)) \neq 0`$ for every $`n \ge 5`$ (both even and odd) as well as
$`n = 3`$.*

**Corollary (`exists_list_antimagic_of_deg_ge_sub_two`).** *Let $`G`$ be a
connected graph on $`n \ge 5`$ vertices (even or odd) with a vertex $`r`$ of
degree at least $`n - 2`$. Unless $`G`$ is an even-order star $`K_{1, n - 1}`$,
lists of $`m + 1`$ real numbers suffice for all real vertex offsets. In
particular, every complete graph $`K_n`$ ($`n \ge 5`$), every wheel $`W_n`$,
and every connected graph with $`\Delta(G) = n - 2`$ satisfies Wong and Zhu's
one-extra-label bound regardless of the parity of $`n`$.*

This improves Theorem 1 on $`K_n`$ ($`n \ge 5`$, even $`n`$) from $`k = 2`$ down
to $`k = 1`$, and shows that even-order stars $`K_{1, n - 1}`$ are the **only**
obstruction among connected graphs with $`\Delta(G) \ge n - 2`$ ($`n \ge 5`$).

### How the roots-of-unity collapse works

Applying Alon's multivariate coefficient formula [3] on the grid $`\Omega^m`$,
where $`\Omega`$ is the set of $`n`$-th roots of unity ($`n = m + 1`$), every
non-injective assignment vanishes because of $`\prod_{e < f}(x_e - x_f)`$. For
an injection $`f : E \hookrightarrow \Omega`$ omitting a unique root
$`y \in \Omega`$, write $`z = f(e_{\text{bridge}}) = y u`$ and
$`x = f(e_{\text{leaf on } 0}) = y v`$. Then:

1. **Vandermonde cancellation and homogeneity.** The $`m - 1`$ leaf sums
   $`x, w_1, \dots, w_{m - 2}`$ coincide with the $`m - 1`$ non-bridge edge
   values, so $`\prod_{e < f}(x_e - x_f)^2`$ cancels completely against Alon's
   Lagrange denominator. Every factor scales cleanly by $`y`$, with net power
   $`y^1 \cdot y^{m - 1} \cdot y^{m - 1} \cdot y^2 \cdot y^{-m} = y^n = 1`$.
   Each triple $`(y, u, v)`$ has exactly $`(m - 2)!`$ fibers, and summing over
   $`y \in \Omega`$ multiplies by $`n`$, reducing $`c(S(1, m - 2))`$ to
   $`\pm (m - 2)!\, S_n`$ where, with $`Q_n(t) = \sum_{k = 0}^{n - 1} t^k`$,
   $`\displaystyle S_n = \frac{1}{n} \sum_{u \in \Omega \setminus \{1\}} \sum_{v \in \Omega \setminus \{1, u\}} (u + 2v + 1)\, u(u - 1)\, \frac{Q_n(u + v)}{v}\, \frac{\sum_{j = 0}^{n - 1} (-1 - v)^{n - 1 - j} u^j}{-2 - v}`$.
   Crucially, rewriting the second product over
   $`(\Omega \setminus \{y\}) \setminus \{z\} = (\Omega \setminus \{z\}) \setminus \{y\}`$
   eliminates any removable singularity at $`u + v + 1 = 0`$; the only
   denominators are $`v`$ and $`-2 - v`$, neither of which vanishes on
   $`|v| = 1`$.
2. **Exact collapse of the inner $`u`$-sum.** Using
   $`u + 2v + 1 = -(-1 - v - u) + v`$ splits the inner summand into two parts
   whose sums over **all** $`u \in \Omega`$ evaluate in closed form by root
   orthogonality $`\sum_{u \in \Omega} u^k = n\, \mathbf{1}_{n \mid k}`$:
   - First part:
     $`\displaystyle \frac{1}{n} \sum_{u \in \Omega} u(u - 1)\, Q_n(u + v) = (n - 1)\, v`$
     (only $`u^n`$ survives, and its two constant terms cancel).
   - Second part (`sum_roots_B`): for any polynomial $`R(u)`$ of degree at most
     $`n`$ with $`[u^n] R = 1`$, root orthogonality gives
     $`\displaystyle \frac{1}{n} \sum_{u \in \Omega} u R(u) \sum_{j = 0}^{n - 1} s^{n - 1 - j} u^j = R(s) - (s^n - 1)`$.
     Taking $`R(u) = (u - 1)\, Q_n(u + v)`$ and $`s = -1 - v`$ (so
     $`s + v = -1`$!) collapses the entire second part to
     $`Q_n(-1) - Q_n(-1 - v)`$.
   Combining both parts gives
   $`\displaystyle \frac{1}{n} \sum_{u \in \Omega} F(u, v) = Q_n(-1) - n\, Q_n(-1 - v)`$.
   Since $`F(1, v) = 0`$, only the single diagonal term $`F(v, v)`$ needs to be
   subtracted!
3. **Three-pole partial-fraction evaluation of the diagonal $`u = v`$.** On
   $`v \in \Omega`$, $`(2v)^n - 1 = 2^n - 1`$ is constant, so
   $`\displaystyle F(v, v) = (2^n - 1)\, \frac{(3v + 1)(v - 1)}{(2v - 1)(-1 - 2v)(-2 - v)}\, \bigl((-1 - v)^n - 1\bigr)`$.
   Its partial-fraction decomposition has poles at
   $`\alpha \in \{1/2, -1/2, -2\}`$:
   $`\displaystyle R(v) = -\frac{1/8}{v - 1/2} - \frac{1/8}{v + 1/2} + \frac{1}{v + 2}`$.
   Applying the general root-sum identity
   $`\displaystyle \frac{1}{n} \sum_{v \in \Omega} \frac{(-1 - v)^n - 1}{v - \alpha} = \frac{(-1 - \alpha)^n - \alpha^n}{\alpha(1 - \alpha^n)} - \frac{(-1)^n}{\alpha}`$
   yields miraculous cancellations at all three poles ($`2^n - 1`$ cancels
   $`1 - (1/2)^n`$, $`(-1 - (-1/2))^n - (-1/2)^n = 0`$, and
   $`(-1 - (-2))^n - (-2)^n = 1 - (-2)^n`$), leaving
   $`\displaystyle \frac{1}{n} \sum_{v \in \Omega \setminus \{1\}} F(v, v) = \frac{1 - (-3)^n}{4} - \frac{(2^n - 1)(1 - (-1)^n)}{2}`$.
4. **Dominance of $`3^n`$.** Subtracting the diagonal from the main sum yields
   $`s_n`$. For $`n \ge 7`$, the elementary induction
   $`3 \cdot 3^n > 4(n + 3)\, 2^n`$ forces $`s_n > 0`$ (even $`n`$) and
   $`s_n < 0`$ (odd $`n`$), while $`s_3 = 2`$, $`s_5 = 4`$, and $`s_6 = 56`$ are
   checked directly.

## Generalization to double stars

Let $`S(a, b)`$ be the double star with $`a`$ leaves on one hub and $`b`$
leaves on the other ($`m = a + b + 1`$ edges, $`n = a + b + 2`$ vertices). The
exact same roots-of-unity mechanism applies for **every** $`(a, b)`$:

- The $`a! b!`$ permutations within each leaf group leave the evaluation
  invariant, so $`a!\, b! \mid c(S(a, b))`$ always holds.
- For any fixed $`a`$-subset $`A \subset \Omega \setminus \{1\}`$ with sum
  $`\sigma = \sum_{x \in A} x`$, the hub sums are $`s_0 = z + \sigma`$ and
  $`s_1 = -1 - \sigma`$, so the **exact same inner $`z`$-sum identity** holds:
  the full sum over $`z \in \Omega`$ collapses to
  $`Q_n(-1) - n\, Q_n(-1 - \sigma)`$, leaving only the $`a`$ diagonal
  subtractions $`z \in A`$!

Exact normalized values $`v_a(n) = |c(S(a, n - 2 - a))| / (a!\, (n - 2 - a)!)`$
computed via roots of unity:

| $`n`$ | $`S(1, n - 3)`$ | $`S(2, n - 4)`$ | $`S(3, n - 5)`$ |
| ---: | ---: | ---: | ---: |
| 4 | 0 | — | — |
| 5 | 4 | — | — |
| 6 | 56 | 0 | — |
| 7 | 162 | 1308 | — |
| 8 | 960 | 17472 | 0 |
| 9 | 2944 | 219456 | 590920 |
| 10 | 11352 | 2194896 | 22793496 |
| 11 | 34838 | 20544952 | 580421128 |
| 12 | 116480 | 180907584 | 12338140672 |
| 13 | 355044 | 1549414476 | 235435975620 |

Every asymmetric double star $`S(a, b)`$ ($`a \neq b`$) in this range has
$`c(S(a, b)) \neq 0`$—including **even** $`n`$! Proving $`c(S(a, b)) \neq 0`$
for all $`a \neq b`$ would immediately give $`k = 1`$ for every connected graph
containing any asymmetric spanning double star (in particular, any graph with
an edge whose endpoints cover all vertices and have unequal neighborhoods).

## Fresh ideas from recent Lean formalizations

Reviewing Cinna Davis's `1337isnot1337/solved-conjectures` repository (whose
Saxton–Yu proof is vendored in [`lean/Saxton/`](../lean/Saxton/)) and OpenAI's
October 2026 `openai/math` repository [6] suggests four concrete new angles:

1. **Unused slack and non-uniform caps in `lean/Saxton/`.**
   In [`lean/Saxton/Core.lean`](../lean/Saxton/Core.lean), the expansion
   hypothesis of Davis's logarithmic-period theorem is
   $`\mathrm{budget}(a, S) + |S| \le |\mathrm{hits}(c, D, S)| + 1`$ for every
   nonempty $`S \subseteq R`$. Two capabilities of `Saxton.Log.selection` are
   not yet exploited in Theorem 1:
   - The $`+1`$ on the right-hand side immediately sharpens the expansion check
     to $`2|S| \le c\, |\mathrm{hits}(S)| + 1`$ (slightly improving Theorem 1's
     threshold from $`km \ge n(n - 1)`$ to $`km \ge n(n - 1) - 1`$).
   - **Non-uniform variable caps $`c_e`$** (cloning each edge $`e`$ by $`c_e`$
     rather than a single uniform $`c`$) and **non-uniform form weights $`a_i`$**
     are natively supported. On sparse graphs with heterogeneous degrees (e.g.,
     a spanning tree plus two edges), assigning larger caps to high-impact
     bridge edges and smaller caps to leaf edges may yield tighter local
     expansion without increasing $`\max_e c_e`$.
2. **Logarithmic periods tailored to the graphic + braid arrangement.**
   Davis proves `Survives` (`lean/Saxton/Period.lean`, `AllWalls.lean`) by
   contradiction: assuming all target monomial coefficients vanish, she
   constructs a closed meromorphic differential form `seed` on the hyperplane
   arrangement of column vectors with nonzero torus period (`seed_period = 1`),
   then lifts pole orders flat-by-flat until the form collapses into exact plus
   selected products, forcing $`0 = 1`$. The factor of $`2`$ in
   $`2|S| \le |\mathrm{hits}(S)| + 1`$ is sharp for **generic** linear forms,
   which is why black-box permanent theorems cannot close Question B
   ($`m = n + 1, k = 0`$) or Question A ($`m = n - 1, k = 1`$). However, the
   linear forms of $`P_G(x)`$ are **not** generic: every edge variable $`x_e`$
   enters only two vertex sums, and the arrangement is the union of the braid
   arrangement $`\{x_e = x_f\}`$ and the graphic incidence arrangement
   $`\{s(u) = s(v)\}`$. Building a `seed` form and wall-lifting induction
   directly on the flats of this graphic+braid arrangement—where every wall
   corresponds to a vertex partition or edge contraction—could bypass the
   generic factor-of-2 barrier on Question B.
3. **Sparsity-aware permanent inequalities (`openai/math` families 108, 379,
   `FourRowPermanent.lean`).**
   Recent Lean-verified permanent lower bounds and tensor-geometry inequalities
   in `openai/math` [6] exploit low-rank or bounded-support structure in the
   coefficient matrix. In $`P_G(x)`$, the vertex-sum difference matrix has rows
   with entries in $`\{-1, 0, 1\}`$ and columns whose nonzero entries form a
   signed incidence cut; testing whether specialized permanent / mixed-volume
   bounds beat the generic Saxton–Yu factor of $`2`$ on $`m = n + 1`$ graphs is
   a high-leverage direction.
4. **Spanning-backbone decompositions (`openai/math` family 157 and
   decomposition manuscripts) and prime-characteristic checks.**
   List-coloring and graph-decomposition results in `openai/math` [6] combine a
   structured spanning skeleton with greedy/algebraic completion of the
   remaining edges—the exact pattern of Lemma 2 + Theorem 4. Extending Theorem 4
   from $`S(1, n - 3)`$ to a **small library of spanning trees** with proved
   $`c(T) \neq 0`$ (e.g., all asymmetric double stars $`S(a, b)`$, brooms, and
   caterpillars of diameter $`3`$ or $`4`$) progressively covers wider graph
   classes with $`k = 1`$. Separately, Davis's prime-characteristic Alon–Tarsi
   work motivates checking $`c(T) \bmod p`$ for small primes $`p`$ (note that
   $`p = 2`$ fails since $`c(T)`$ is often even—e.g. $`c(S(1, 2)) = \pm 8`$—and
   $`p = n`$ fails at $`n = 11`$, but $`p = 3`$ or $`2`$-adic valuation patterns
   in $`c(T) / \mathrm{Aut}(T)`$ remain largely unexplored).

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
  $`k = 1`$ (for all odd-order trees and—as Theorem 4 now shows—many even-order
  trees as well) and $`k = 2`$ (for even-order stars and edge-symmetric trees).
  Reaching $`k = 0`$ on trees algebraically requires abandoning arbitrary
  offsets and exploiting the specific integer label set $`\{1, \dots, m\}`$
  directly (Question C below).

## Open questions

The three questions below aim to push past Theorems 1, 3, and 4 on sparse
graphs, where neither large-order bounds [1] nor minimum-degree bounds [2]
apply.

**Question A.** *Is $`c(T) \neq 0`$ for every tree $`T`$ with an odd number
$`n \ge 3`$ of vertices—and more generally, for every tree $`T`$ ($`n \ge 3`$)
that is neither an odd-edge star $`K_{1, 2r + 1}`$ nor a tree with an
edge-reversing automorphism?*

By Lemma 2, a positive answer on odd-order trees would prove Wong and Zhu's [4]
one-extra-label conjecture ($`m + 1`$ labels, all lists and offsets) for every
connected graph of odd order; a positive answer to the sharpened even-order
version would prove $`k = 1`$ for every connected graph containing **any**
asymmetric non-star spanning tree! Computation via
[`check_coefficients.py`](../scripts/0001/check_coefficients.py) confirms that
$`c(T) \neq 0`$ for all $`297`$ trees on $`3, 5, 7, 9`$, or $`11`$ vertices,
and among **all** trees with $`n \le 11`$ (even and odd), $`c(T) = 0`$ occurs
**only** for the edge-symmetric trees of Lemma 4 and the odd-edge stars of
Theorem 3. Theorem 4 confirms this sharpened phenomenon for the entire infinite
family $`S(1, n - 3)`$ ($`n \ge 5`$, even and odd).

For even-order trees with $`c(T) = 0`$, allowing two extra labels ($`m + 2`$)
permits any degree-$`m^2`$ monomial of $`P_T(x)`$ whose exponents are all at
most $`m + 1`$. Finding one for every even-order tree would prove Wong and
Zhu's two-extra-label conjecture for all connected graphs;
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

Four concrete strategies now stand out for proving $`c(T) \neq 0`$ on broader
families and eventually all non-obstruction trees:

1. **Roots-of-unity collapse on bounded-diameter trees (proved for
   $`S(1, n - 3)`$).** Our proof of Theorem 4 shows that Alon's interpolation
   on $`\Omega^m`$ collapses the inner bridge variable $`z`$ completely via
   root orthogonality and evaluates the diagonal via partial fractions. Push
   this exact technique to $`S(2, n - 4)`$, general asymmetric double stars
   $`S(a, b)`$, and subdivided stars $`S(1, 1, n - 4)`$ (spiders with $`2`$
   subdivided legs).
2. **Rewrite $`c(T)`$ as a signed sum of binomial products.** Expand both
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
3. **Sign-reversing involution.** Search for an involution on valid pairs
   $`(\tau, \lambda)`$ that flips $`\mathrm{sgn}(\tau)\,\mathrm{sgn}(\lambda)`$
   while preserving $`\prod_e \binom{\lambda(e)}{k_e}`$, leaving only fixed
   points of a common sign—with total weight $`m!`$ on even-edge stars and none
   on the symmetric trees of Lemma 4.
4. **Induction by leaf moves.** Every tree can be transformed into a star by
   repeatedly detaching a leaf and reattaching it to an adjacent vertex.
   Understanding how $`c(T)`$ transforms under a single leaf move would yield
   an inductive proof, though signs and magnitudes shift sharply: on
   $`5`$-vertex trees, $`|c(T)|`$ takes the values $`24`$ ($`K_{1, 4}`$), $`8`$
   ($`S(1, 2)`$), and $`196`$ ($`P_5`$).

**A dead end to avoid:** for prime $`n`$, one might hope that $`n \nmid c(T)`$
for every $`n`$-vertex tree. This holds for $`n \le 7`$, but fails for $`30`$
of the $`235`$ trees on $`11`$ vertices.

## Next milestones

Concrete intermediate goals ranked by tractability:

1. **Extend Theorem 4 to $`S(2, n - 4)`$ and general asymmetric double stars
   $`S(a, b)`$** *(in progress: $`S(1, n - 3)`$ is now proved and formalized in
   Lean 4!)*. Use the inner $`z`$-sum collapse
   $`Q_n(-1) - n\, Q_n(-1 - \sigma)`$ to derive a closed form or asymptotic
   leading term for $`S(2, n - 4)`$ (two-variable partial fractions over
   $`\Omega^2`$) and then fixed-$`a`$ double stars $`S(a, n - 2 - a)`$.
2. **Prototype a graphic+braid logarithmic period for Question B.** Test
   Cinna Davis's wall-lifting scheme (`lean/Saxton/AllWalls.lean`) directly on
   the hyperplane arrangement of $`P_G(x)`$ for $`n = 4, 5`$, $`m = n + 1`$,
   and check whether non-uniform edge caps in `Saxton.Log.selection` already
   sharpen Theorem 1 on sparse graphs.
3. **Push computational verification further.** Extend
   [`check_coefficients.py`](../scripts/0001/check_coefficients.py) to
   $`n = 13`$ for $`c(T)`$ (checking whether any non-obstruction tree vanishes
   and testing $`p`$-adic patterns in $`c(T) / |\mathrm{Aut}(T)|`$) and to
   $`n = 8`$ for Question B.
4. **Explore Question C via root-of-unity / grid interpolation on $`P_n`$ and
   $`S(1, n - 3)`$.** Since $`a(T)`$ sums over bijections into
   $`\{1, \dots, m\}`$ rather than $`\Omega`$, evaluate $`a(S(1, n - 3))`$
   directly to test whether a clean closed form exists for $`k = 0`$ on trees.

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
6. OpenAI, `openai/math`: AI-generated mathematics manuscripts and Lean 4
   formalizations (2026),
   [github.com/openai/math](https://github.com/openai/math).
7. Cinna Davis, "A logarithmic period for the Saxton–Yu permanent conjecture,"
   Lean 4 formalization in `1337isnot1337/solved-conjectures` (2026),
   [github.com/1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures).
