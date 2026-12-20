# Attack Plan: The Slice-Ribbon Conjecture

- [Problem setup and core obstacle](#problem-setup-and-core-obstacle)
- [Angle 1: Double branched covers and Donaldson's theorem](#angle-1-double-branched-covers-and-donaldsons-theorem)
- [Angle 2: Homotopy-ribbon and Floer-theoretic ribbon obstructions](#angle-2-homotopy-ribbon-and-floer-theoretic-ribbon-obstructions)
- [Angle 3: Counterexamples via shared 0-surgery and homotopy 4-spheres](#angle-3-counterexamples-via-shared-0-surgery-and-homotopy-4-spheres)
- [Angle 4: Counterexamples via fibered knots and iterated cables](#angle-4-counterexamples-via-fibered-knots-and-iterated-cables)
- [Angle 5: Splitting the conjecture through homotopy-ribbonness](#angle-5-splitting-the-conjecture-through-homotopy-ribbonness)
- [Angle 6: Computational and certificate-driven search](#angle-6-computational-and-certificate-driven-search)
- [Summary of angles](#summary-of-angles)
- [References](#references)

## Problem setup and core obstacle

This workbook entry outlines a multi-angle plan for attacking Fox's
**Slice-Ribbon Conjecture** [1] (introduced in
[Note 0004](../notes/0004/slice-ribbon-conjecture.md)):

```math
K \subset S^3 \text{ is smoothly slice} \iff K \text{ is ribbon}.
```

A knot $`K`$ is *smoothly slice* if it bounds a smoothly embedded disk
$`D \subset B^4`$, and *ribbon* if $`D`$ can be chosen so that the radial
function on $`B^4`$ restricts to a Morse function on $`D`$ with no local maxima
(index-$`2`$ critical points) in the interior. Equivalently, $`K`$ bounds a
smooth disk $`D \subset B^4`$ whose exterior $`B^4 \setminus \nu(D)`$ has a
handle decomposition with only $`0`$-, $`1`$-, and $`2`$-handles (no
$`3`$-handles).

Because there is no consensus on whether the conjecture is true or false, a
serious attack must work both sides simultaneously: proving
$`\text{slice} \implies \text{ribbon}`$ on structured families, while hunting
for a smoothly slice knot that can be obstructed from being ribbon.

The fundamental obstacle is an **asymmetry of invariants**:

- Nearly all modern concordance invariants—Fox–Milnor [2], Tristram–Levine
  signatures, Casson–Gordon invariants, Heegaard Floer
  $`\tau, \nu, \varepsilon, \Upsilon`$, Rasmussen's $`s`$-invariant, and involutive Heegaard Floer homology—obstruct
  *sliceness* itself. They vanish identically on every smoothly slice knot, so
  they cannot distinguish a hypothetical non-ribbon slice knot from a ribbon
  knot.
- Conversely, proving that a given slice disk can be isotoped to remove all
  local maxima runs directly into the hardest problems of four-dimensional
  handle calculus: trading $`3`$-handles, the Andrews–Curtis conjecture, and
  exotic smooth structures on $`S^4`$.

Each angle below targets a different way around this asymmetry.

## Angle 1: Double branched covers and Donaldson's theorem

**Goal:** Prove $`\text{slice} \implies \text{ribbon}`$ for structured
topological families (extending Lisca's paradigm [3]), or isolate minimal
anomalies where lattice embeddings do not match ribbon moves.

**Mechanism.** If $`K`$ bounds a smooth slice disk $`D \subset B^4`$, then the
double cover of $`B^4`$ branched along $`D`$ is a smooth rational homology
$`4`$-ball $`W`$ with boundary $`\Sigma_2(K)`$, the double branched cover of
$`S^3`$ along $`K`$. If $`\Sigma_2(K)`$ also bounds a smooth negative-definite
$`4`$-manifold $`X`$ (typically a plumbing along a tree), then gluing $`X`$ to
$`-W`$ yields a closed smooth negative-definite $`4`$-manifold. By Donaldson's
diagonalization theorem, the intersection lattice $`(H_2(X; \mathbb{Z}), Q_X)`$
must embed isometrically into the standard diagonal lattice
$`(\mathbb{Z}^r, -I)`$.

Lisca (2007) [3] classified all embeddings of linear plumbing lattices for
lens spaces, thereby identifying every smoothly slice $`2`$-bridge knot and
verifying directly that each one is ribbon. Subsequent work has applied the
same template to Montesinos knots, $`3`$-braid closures, pretzel knots, and
quasi-alternating families.

**Concrete steps:**

1. **Extend lattice-embedding classifications** to larger families whose double
   branched covers are Seifert fibered spaces or graph manifolds—for example,
   $`4`$-tangle Montesinos knots, alternating knots with a bounded number of
   twist regions, and small arborescent trees.
2. **Pair lattice embeddings with band moves.** For every plumbing lattice
   embedding into $`(\mathbb{Z}^r, -I)`$, check whether the complementary
   rational ball is realized by an explicit ribbon band move on $`K`$. Any
   embedding that survives Donaldson's obstruction (and higher-order
   $`d`$-invariant / linking-form checks) yet admits no matching band move
   becomes a concrete candidate for a non-ribbon slice knot.
3. **Use prime-power branched covers.** When $`\Sigma_2(K)`$ gives no
   obstruction (e.g., for determinant-$`1`$ knots where $`\Sigma_2(K)`$ is a
   homology sphere), pass to $`p^k`$-fold branched covers $`\Sigma_{p^k}(K)`$
   or twisted $`\mathrm{HF}^+`$ / $`d`$-invariants.

**Limitation:** Donaldson's theorem only sees $`\Sigma_2(K)`$ (and hence only
obstructs sliceness, not ribbonness directly). Its power for Slice-Ribbon comes
from *rigidity*: on restricted families, the surviving slice candidates are
rare enough to check for ribbonness by hand or search.

## Angle 2: Homotopy-ribbon and Floer-theoretic ribbon obstructions

**Goal:** Develop and sharpen obstructions that vanish on *ribbon* knots (or
homotopy-ribbon knots) without automatically vanishing on all smoothly slice
knots.

**Mechanism.** Every ribbon knot $`K`$ is ribbon concordant to the unknot
$`U`$. Ribbon concordance imposes far tighter algebraic control than general
smooth concordance:

- **Fundamental group surjectivity.** If $`D \subset B^4`$ is a ribbon disk for
  $`K`$, the inclusion induces a surjection
  $`\pi_1(S^3 \setminus K) \twoheadrightarrow \pi_1(B^4 \setminus D)`$ (the
  definition of *homotopy-ribbon*). Gordon conjectured that ribbon concordance
  is a partial order; Agol (2022) [11] proved this using representation
  varieties into finite groups.
- **Floer and Khovanov injectivity.** Zemke (2019) [12] proved that a ribbon
  concordance $`K_0 \le_r K_1`$ induces an injection on knot Floer homology
  $`\widehat{\mathrm{HFK}}(K_0) \hookrightarrow \widehat{\mathrm{HFK}}(K_1)`$
  (with analogous results in Khovanov homology and instanton Floer homology).
  While $`\widehat{\mathrm{HFK}}(U) \cong \mathbb{F}`$ injects into every knot,
  comparing a candidate $`K`$ against *intermediate* knots via ribbon
  concordance—or tracking the induced maps on $`\mathrm{HFK}^-`$ and the
  $`\mathrm{SL}_2(\mathbb{C})`$ character variety—yields genuine constraints
  on ribbon disks.
- **Twisted Alexander polynomials and representation extensions.** For any
  ribbon disk $`D`$, a representation $`\rho : \pi_1(S^3 \setminus K) \to G`$
  that extends over $`\pi_1(B^4 \setminus D)`$ constrains twisted Alexander
  polynomials via a twisted Fox–Milnor factorization, and for ribbon knots the
  surjectivity of $`\pi_1`$ forces the image of $`\rho`$ on the disk exterior
  to coincide with its image on the knot exterior (rather than enlarging inside
  a larger group $`G`$).

**Concrete steps:**

1. **Test $`\pi_1`$-surjectivity obstructions** (representation-variety
   dimension bounds, $`A`$-polynomials, and metabelian or
   $`\mathrm{SL}_2(\mathbb{C})`$ twisted Alexander polynomials) on candidate slice knots built from Angles 3
   and 4.
2. **Study ribbon-concordance rigidity of cables and satellites.** Determine
   when a satellite operator $`P(K)`$ can be ribbon only if $`P(U)`$ or $`K`$
   satisfies strict Floer-theoretic or genus bounds (combining Zemke's
   injectivity with Miller–Zemke's genus/Alexander-degree constraints).

## Angle 3: Counterexamples via shared 0-surgery and homotopy 4-spheres

**Goal:** Construct a **disproof** of the Slice-Ribbon Conjecture by exhibiting
a knot $`K_2`$ that is *proved* smoothly slice (without building a ribbon disk)
and *obstructed* from being ribbon.

**Mechanism.** Suppose two knots $`K_1`$ and $`K_2`$ have orientation-preserving
homeomorphic $`0`$-surgeries: $`S^3_0(K_1) \cong S^3_0(K_2)`$. If $`K_1`$ is
ribbon (hence slice in $`B^4`$), we can glue the exterior of $`K_1`$'s slice
disk to the $`0`$-trace $`X_0(K_2)`$ along $`S^3_0(K_1) \cong S^3_0(K_2)`$ to
build a smooth homotopy $`4`$-sphere $`\Sigma`$ in which $`K_2`$ bounds a
smooth slice disk. If $`\Sigma`$ is shown to be diffeomorphic to the standard
$`S^4`$ (via Kirby calculus), then $`K_2`$ is **guaranteed to be smoothly slice
in $`B^4`$**—even though the gluing destroys the radial Morse structure and
gives no reason for $`K_2`$ to be ribbon!

This is currently one of the most active counterexample routes in
$`4`$-manifold topology:

- **Gompf, Scharlemann, and Thompson (2010)** [4] linked fibered potential
  counterexamples to the Generalized Property R Conjecture and Andrews–Curtis
  moves.
- **Abe and Tagami (2016)** [6] systematically built pairs of knots with the
  same $`0`$-surgery (via dualizable patterns and annulus twists) where one
  member is ribbon and the other is fibered or non-obviously ribbon.
- **Dunfield and Gong (2025)** [9] conducted large-scale searches producing
  slice knots via ribbon concordances and homotopy $`4`$-spheres, and
  **Oliveira-Smith (2026)** [10] proved via handle calculus that a
  Dunfield–Gong homotopy $`4`$-sphere is standard—making the resulting knot
  genuinely smoothly slice in $`B^4`$!

**Concrete steps:**

1. **Generate $`0`$-surgery twins $`(K_1, K_2)`$** using dualizable patterns,
   annulus twists, and RBG-link constructions, choosing $`K_1`$ to be ribbon
   with small fusion number and $`K_2`$ to be **fibered** (so Angle 4's
   monodromy obstructions apply to $`K_2`$).
2. **Certify standardness of $`\Sigma`$.** Apply automated and human-guided
   Kirby-calculus simplification (handle slides and $`1/2`$-handle
   cancellations, following Oliveira-Smith [10]) to prove
   $`\Sigma \cong S^4`$, certifying that $`K_2`$ is genuinely smoothly slice.
3. **Obstruct $`K_2`$ from being homotopy-ribbon.** If $`K_2`$ is fibered, test
   the Casson–Gordon handlebody-extension criterion on its monodromy (Angle 4).
   A single twin pair passing steps 2 and 3 refutes the conjecture.

## Angle 4: Counterexamples via fibered knots and iterated cables

**Goal:** Use the extreme rigidity of **fibered** ribbon knots to either refute
the conjecture or uncover new smooth slice obstructions.

**Mechanism.** By a theorem of Casson and Gordon (1983) [13], a fibered knot
$`K`$ with closed monodromy
$`\widehat{\varphi} : \widehat{\Sigma} \to \widehat{\Sigma}`$ is **homotopy-ribbon** if and only if $`\widehat{\varphi}`$ extends to a
homeomorphism of a handlebody $`H`$ bounding $`\widehat{\Sigma}`$. This is a
purely $`3`$-dimensional / mapping-class-group criterion that directly
obstructs *homotopy-ribbonness* without touching $`4`$-dimensional slice disks!

Using this rigidity, Miyazaki (1994) [14] proved that for any fibered knot
$`K`$ (and in particular the figure-eight knot $`4_1`$, which is negative
amphichiral and therefore has order $`2`$ in concordance), the $`(2, 1)`$-cable
$`C_{2, 1}(4_1)`$ is **not ribbon**—and in fact not homotopy-ribbon. For three
decades, $`C_{2, 1}(4_1)`$ was the premier candidate counterexample to
Slice-Ribbon (see also Baker's conjecture on concordances of fibered knots [5]).

Two recent breakthroughs reshaped this front:

- **Dai, Kang, Mallick, Park, and Stoffregen (2024)** [7] proved that
  $`C_{2, 1}(4_1)`$ is **not smoothly slice**, using involutive Heegaard Floer
  homology on its double branched cover—closing the flagship counterexample
  candidate.
- **Hom and Park (2025)** [8] analyzed **iterated cables of fibered knots**,
  extending Miyazaki's ribbon obstructions and mapping out which iterated
  cables remain open for smooth sliceness.

**Concrete steps:**

1. **Probe Hom–Park iterated cables** $`C_{p_k, q_k}(\cdots C_{p_1, q_1}(K))`$
   (where $`K`$ is amphichiral or already slice, e.g., $`K = 4_1`$, $`6_3`$, or
   a slice fibered knot) that are proved non-ribbon by Miyazaki / Hom–Park.
2. **Test involutive and $`\mathrm{Pin}(2)`$-equivariant Floer invariants.**
   Compute the involutive Heegaard Floer local equivalence class of
   $`\Sigma_2`$ (and higher branched covers) for these iterated cables. Either:
   - the involutive invariants obstruct sliceness (ruling out the family and
     strengthening evidence for Slice-Ribbon), or
   - a candidate survives every known smooth slice obstruction and becomes a
     top target for constructing an explicit slice disk (e.g., via Angle 3).
3. **Explore Baker's fibered concordance conjecture [5].** Baker showed that
   if every two fibered knots with the same $`0`$-surgery or tight monodromy
   constraints behave rigidly, Slice-Ribbon holds for large fibered classes;
   conversely, finding a non-ribbon fibered slice knot $`K`$ with $`K \# -J`$
   ribbon would refute Baker's conjecture and Slice-Ribbon at once.

## Angle 5: Splitting the conjecture through homotopy-ribbonness

**Goal:** Decompose the conjecture into two sharper, structurally distinct
questions along the chain

```math
\text{ribbon} \implies \text{homotopy-ribbon}
  \implies \text{smoothly slice} \implies \text{topologically slice}.
```

We already know that the last implication is strict (for instance, the Conway
knot and the untwisted Whitehead double of the trefoil are topologically slice
but not smoothly slice). Splitting Slice-Ribbon at the middle node separates
two different worlds:

1. **Sub-conjecture 5A**
   ($`\text{smoothly slice} \stackrel{?}{\implies} \text{homotopy-ribbon}`$).
   Does every smoothly slice knot bound *some* smooth slice disk
   $`D \subset B^4`$ with
   $`\pi_1(S^3 \setminus K) \twoheadrightarrow \pi_1(B^4 \setminus D)`$? Note
   that Casson–Gordon's handlebody criterion (Angle 4) obstructs
   *homotopy-ribbon* directly—so any counterexample from Angle 4 would actually
   refute 5A.
2. **Sub-conjecture 5B**
   ($`\text{homotopy-ribbon} \stackrel{?}{\implies} \text{ribbon}`$). If $`K`$ bounds a smooth slice disk whose exterior has $`\pi_1`$-surjection
   from $`S^3 \setminus K`$, can the $`3`$-handles (local maxima) always be
   eliminated? Here $`\pi_1`$-based obstructions vanish, and the problem
   becomes purely one of $`4`$-dimensional handle calculus (closely tied to
   Andrews–Curtis and exotic $`4`$-balls).

**Concrete value of the split:** Every obstruction tool should be tagged by
whether it attacks 5A (e.g., Casson–Gordon monodromy, twisted Alexander
polynomials) or 5B (e.g., ribbon number, fusion number, handle-cancellation
barriers). A proof of 5A for a family reduces Slice-Ribbon on that family to a
pure handle-theoretic question; conversely, a counterexample to 5A is much
easier to obstruct algebraically than a counterexample to 5B.

## Angle 6: Computational and certificate-driven search

**Goal:** Build a systematic software pipeline that separates low-complexity
knots into *certified ribbon*, *certified non-slice*, and a small *high-value
watchlist* of unresolved candidates.

**Pipeline:**

1. **Algebraic and Floer pre-filtering.** Over knot censuses (e.g., hyperbolic
   knots up to $`19`$ crossings in `SnapPy`, $`0`$-surgery twins from Angle 3,
   and Hom–Park cables from Angle 4), filter out non-slice knots via:
   - Fox–Milnor factorization of $`\Delta_K(t)`$ and square determinant;
   - Tristram–Levine signatures and Casson–Gordon / metabelian obstructions;
   - Knot Floer invariants $`\tau, \nu, \varepsilon`$ (via
     `knot_floer_homology`) and Rasmussen's $`s`$-invariant;
   - Donaldson lattice-embedding tests on $`\Sigma_2(K)`$ (Angle 1).
2. **Automated ribbon-disk discovery.** On surviving knots, run stochastic /
   beam-search / RL-guided band-move searches (in the style of Dunfield–Gong
   [9]) looking for $`1`$-, $`2`$-, or $`3`$-band splits into unlinks
   (verified with `SnapPy` / `Regina` unlink recognition). Every success yields
   an explicit, machine-checkable ribbon certificate (the sequence of band
   attachments and isotopies).
3. **Deep triage on the residual watchlist.** Any knot that is *known* to be
   smoothly slice (via Angle 3) or passes every slice obstruction yet resists
   deep ribbon searches goes straight to:
   - **Monodromy / handlebody extension checks** (if fibered, using `Flipper`
     or train-track algorithms for Angle 4);
   - **Involutive Heegaard Floer** calculations (to detect subtle non-slice
     knots like $`C_{2,1}(4_1)`$);
   - **Kirby-calculus simplification** of the associated homotopy $`4`$-sphere
     (Angle 3).

## Summary of angles

| Angle | Direction | Target class | Primary tools | Main bottleneck |
| :---- | :-------- | :----------- | :------------ | :-------------- |
| 1. Branched covers | Prove | Alternating, Montesinos, arborescent | Donaldson's theorem, lattice embeddings | Needs negative-definite plumbing; doesn't obstruct ribbonness alone |
| 2. Ribbon obstructions | Both | General / satellite knots | Ribbon concordance, $`\widehat{\mathrm{HFK}}`$, $`\mathrm{SL}_2(\mathbb{C})`$ | Most obstructions are weak for $`U \le_r K`$ |
| 3. Shared $`0`$-surgery | Disprove | $`0`$-surgery twins of ribbon knots | Dualizable patterns, Kirby calculus | Certifying $`\Sigma \cong S^4`$ and obstructing ribbonness simultaneously |
| 4. Fibered & cables | Disprove / test | Iterated cables of fibered knots | Casson–Gordon monodromy, involutive HF | Involutive HF keeps killing candidates (e.g., $`C_{2,1}(4_1)`$) |
| 5. Homotopy-ribbon split | Structural | General knots | $`\pi_1`$-surjectivity, handle calculus | 5B hits Andrews–Curtis / $`3`$-handle barriers |
| 6. Computational search | Both | Census knots, twins, cables | `SnapPy`, `Regina`, band-move search | Finding high-fusion-number ribbon disks vs. true non-ribbonness |

## References

1. Ralph H. Fox, "Some problems in knot theory," in *Topology of 3-Manifolds and
   Related Topics (Proc. The Univ. of Georgia Institute, 1961)*, Prentice-Hall,
   Englewood Cliffs, 1962, 168–176.
2. Ralph H. Fox and John W. Milnor, "Singularities of 2-spheres in 4-space and
   cobordism of knots," *Osaka Journal of Mathematics* **3**(2) (1966), 257–267.
3. Paolo Lisca, "Lens spaces, rational balls and the ribbon conjecture,"
   *Geometry & Topology* **11**(1) (2007), 429–472.
4. Robert E. Gompf, Martin Scharlemann, and Abigail Thompson, "Fibered knots and
   potential counterexamples to the Property 2R and Slice-Ribbon Conjectures,"
   *Geometry & Topology* **14**(4) (2010), 2305–2347.
5. Kenneth L. Baker, "A note on the concordance of fibered knots," *Journal of
   Topology* **9**(1) (2016), 1–4.
6. Tetsuya Abe and Keiji Tagami, "Fibered knots with the same 0-surgery and the
   slice-ribbon conjecture," *Mathematical Research Letters* **23**(2) (2016),
   303–323.
7. Irving Dai, Sungkyung Kang, Abhishek Mallick, JungHwan Park, and Matthew
   Stoffregen, "The (2,1)-cable of the figure-eight knot is not smoothly slice,"
   *Inventiones Mathematicae* **238**(2) (2024), 371–390.
8. Jennifer Hom and JungHwan Park, "Ribbon knots and iterated cables of fibered
   knots," preprint (2025),
   [arXiv:2507.20455](https://arxiv.org/abs/2507.20455).
9. Nathan M. Dunfield and Sherry Gong, "Ribbon concordances and slice
   obstructions: experiments and examples," preprint (2025),
   [arXiv:2512.21825](https://arxiv.org/abs/2512.21825).
10. Trevor Oliveira-Smith, "A Dunfield–Gong 4-sphere is standard," preprint
    (2026), [arXiv:2603.23717](https://arxiv.org/abs/2603.23717).
11. Ian Agol, "Ribbon concordance of knots is a partial ordering,"
    *Communications of the American Mathematical Society* **2** (2022), 374–379.
12. Ian Zemke, "Knot Floer homology obstructs ribbon concordance," *Annals of
    Mathematics* **190**(3) (2019), 931–947.
13. Andrew J. Casson and Cameron McA. Gordon, "A loop theorem for duality spaces
    and fibred ribbon knots," *Inventiones Mathematicae* **72**(1) (1983),
    119–127.
14. Katura Miyazaki, "Nonsimple, ribbon fibered knots," *Transactions of the
    American Mathematical Society* **341**(1) (1994), 1–44.
