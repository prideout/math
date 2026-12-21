# Two weights on twin-free hypergraphs

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [Selecting the tests](#selecting-the-tests)
- [Finding repeated columns](#finding-repeated-columns)
- [Reserving labels for later](#reserving-labels-for-later)
- [Passing the first-stage tests](#passing-the-first-stage-tests)
- [The later stages](#the-later-stages)
- [Two-element lists](#two-element-lists)
- [References](#references)

## Introduction

**Theorem 1** (proposed proof of [Conjecture 12][kkp] of Kalkowski,
Karoński and Pfender [1]). For all sufficiently large $`r`$, every
finite twin-free $`r`$-uniform hypergraph admits a weighting

```math
x:E\to\{1,2\},\qquad s(v)=\sum_{f\ni v}x_f,
```

such that in each edge $`e`$ at least two vertices have different sums.

An $`r`$-uniform hypergraph has $`r`$ distinct vertices in every edge.
Two vertices are twins if they belong to exactly the same edges. The
weighting above is called a *weak weighting*. An edge on which all sums
agree is called *monochromatic*.

For example, take the rows and columns of an $`r\times r`$ array as
edges and the cells as vertices. A cell gets the sum of its row label
and its column label. Using both labels among the rows and both among
the columns suffices. The difficulty in general is that distinct rows
of the incidence matrix may agree almost everywhere. In particular the
number of labels needed to compute a sum can be arbitrarily large
even when only two labels affect a given difference of sums.

The proof gives no practical threshold for $`r`$. It allows arbitrary
vertex degrees and edge intersections. There are also two
[list versions](#two-element-lists), one with unrestricted degrees and
one with unrestricted lists.

## Proof sketch

Let $`I_v`$ be the set of edges at $`v`$ and $`d_v=|I_v|`$. Think of
$`I_v`$ as a binary row indexed by the edges. Put

```math
a(u,v)=|I_u\cap I_v|,\qquad b(u,v)=|I_u\triangle I_v|.
```

The first number measures how much the two vertices share. The second
counts the labels that can affect their difference of sums.

1. If two vertices share a significant fraction of their edges and
   $`b(u,v)`$ is large, require their sums to differ. Each vertex
   participates in few such pairs. The affine forms lemma will let us
   forbid a whole interval of differences around zero for each pair.
2. In any edge left over we can find either many vertices sharing very
   few labels in pairs, or a large group of rows close in Hamming
   distance. In the first case we have many independent labels to use.
   In the second, testing just that group may settle many edges at once.
3. We assign labels in stages. The first handles all the close groups
   and all tests of moderately large degree. Later stages alternate
   between pairs and edges of increasing sizes. At each stage we leave
   so few labels undecided that every test passed so far stays passed.

The size of a **pair** here is $`b(u,v)`$. The size of an **edge** for
scheduling purposes is $`t=\min_{v\in e}d_v`$. These two numbers can be
very different even for a pair inside the edge.

## Selecting the tests

Fix $`M=20000`$ and $`K=\lceil400\log_2 r\rceil`$. All constants below
are absolute and may depend on the fixed number $`M`$. All asymptotic
estimates are uniform in the hypergraph.

We only have to consider edges with $`d_v\le2t`$ at every vertex.
Otherwise the intervals $`[d_v,2d_v]`$ have empty common intersection.
Call two vertices of positive degree *close* if

```math
a(u,v)\ge\frac{\max(d_u,d_v)}{100M}.
```

Each vertex has at most $`100Mr`$ close neighbors, since
$`\sum_{u\ne v}a(u,v)=(r-1)d_v`$. Make a **pair test** for each close
pair with $`b(u,v)\ge r^{75}`$. We will make their sums different. Each
label affects at most $`100Mr^2`$ such tests. Set aside all edges
containing a tested pair.

In each remaining edge look for $`M+1`$ vertices no two of which are
close. A set with no close pair is *separated*. If $`t\ge r^{75}`$ and there is
a separated set, use it to test the edge. Each selected vertex has at
least $`t-2Mt/(100M)`$ labels private to it among these vertices.
Schedule this test for later if $`t\ge r^{100}`$, and otherwise put it
in class D of the first stage.

In all other cases there is a subset of at least $`r/M`$ vertices
with pairwise distances $`b(u,v)\le4r^{75}`$. If $`t<r^{75}`$, use
the whole edge. Otherwise a maximal separated set of at most $`M`$
vertices covers the edge by their closed neighborhoods in the graph
of close pairs. In the largest of these neighborhoods every vertex
is at distance less than $`r^{75}`$ from its center, by the pair tests.

For a test on a subset $`U`$ we want the sums there not all equal.
Its support $`W(U)`$ consists of the labels on edges meeting a nonempty
proper part of $`U`$. Choose $`v_0\in U`$ and subtract its row from
the other rows. The resulting matrix has exactly $`W(U)`$ as its
nonzero columns. If $`U`$ has diameter $`D`$ in the distance $`b`$,
then $`|W(U)|\le |U|D`$. In fact $`|W(U)|\le kD`$ where $`k`$ is
the real rank of the differences, by taking a basis of rows. Each
nonzero column must be nonzero on a row in that basis.

## Finding repeated columns

We use the following observation twice. Given a set of rows and an
integer $`L\ge1`$, at least one of the following holds.

- We can choose $`M+1`$ rows whose difference matrix has $`M`$
  independent column vectors, each occurring at least $`L`$ times.
- A positive fraction of the rows, depending only on $`M`$, lie in a
  set of diameter $`O(L)`$.

Start with $`v_0`$. Suppose we have $`j`$ more rows and $`j`$
independent difference columns each occurring at least
$`2^{M-j}L`$ times with the same full binary pattern on these rows.
This holds vacuously at $`j=0`$. On adding a row $`w`$ choose a
majority extension of each pattern. These extensions retain the
required multiplicity for the next step.

If no row lets us reach $`j+1`$, consider the last coordinate of each
extended difference column. On the chosen $`j`$ patterns it is a unique
linear function of the old coordinates. It must agree with that same
function on every extended binary pattern occurring at least
$`2^{M-j-1}L`$ times, since otherwise we could extend our independent
set. Thus $`I_w-I_{v_0}`$ is given by this function except in
$`O(L)`$ positions, there being at most $`2^{j+2}`$ patterns. There
are at most $`2^j`$ functions since only the majority bits vary. Group
the remaining rows by function. The largest group has the required
diameter and size when the initial number of rows exceeds $`2M`$.
For smaller sets a singleton suffices. This proves the observation.

Apply it to the subset of diameter at most $`4r^{75}`$, first with
$`L=r^{20}`$. Success in finding independent columns gives class C.
Otherwise repeat on the smaller group with
$`L=\lceil r^{1/20}\rceil`$. Success now gives class B. In either
success case test just the $`M+1`$ chosen rows.

In the remaining case we have at least $`c r`$ rows of diameter
$`O(r^{1/20})`$ for an absolute $`c>0`$. Rank at least $`K`$ gives
another kind of class B test. For lower rank, discard the smaller
side of any nonconstant column splitting off fewer than $`cr/(2K)`$
rows. Each deletion lowers the rank. All subsequent row differences
vanish on that column, while some previous difference did not.
More than $`cr/2`$ rows remain. This gives class A.

Here are the first-stage tests. A block means labels with the same
difference column. Blocks in a test have independent column vectors.
Round nonintegral lower bounds on block sizes up to the next integer.

| Class | Upper bound on $`\lvert W\rvert`$ | Available in the test |
| :--- | :--- | :--- |
| A | $`r^{1/10}`$ | Rank below $`K`$, both sides large |
| B | $`r^{22}`$ | Rank at least $`K`$ or $`M`$ blocks of size $`r^{1/20}`$ |
| C | $`r^{77}`$ | $`M`$ blocks of size $`r^{20}`$ |
| D | $`r^{101}`$ | $`M`$ blocks of size at least $`r^{75}/2`$ |

The support bounds absorb fixed constants for large $`r`$. In A use
$`O(Kr^{1/20})`$. In B there are at most $`r`$ rows of diameter
$`O(r^{20})`$. In C the diameter is at most $`4r^{75}`$. In D take
the labels private to each of the $`M`$ vertices other than $`v_0`$.
The corresponding difference columns are the standard basis vectors.

**Discard redundant tests.** Process these four classes in order.
Whenever we keep a test on $`U`$, discard every still unprocessed
first-stage test whose original edge contains $`U`$. A successful
test on $`U`$ covers all these edges.

Consider only the tests kept. Within a class, if $`v`$ first occurs
in the test on $`U`$, every later original edge in this class whose
test uses $`v`$ belongs to
$`W(U)`$. It contains $`v`$ and misses some member of $`U`$. Thus
$`v`$ occurs in at most $`1+|W(U)|`$ tests of that class.
For a label $`f`$, count incidences with the $`r`$ vertices of $`f`$.
Each A test using $`f`$ accounts for at least $`cr/(2K)`$ incidences.
Consequently each label occurs in at most

```math
r^{1/5}\text{ A tests},\qquad
r^{24}\text{ A or B tests},\qquad
r^{103}\text{ first-stage tests in all}.
```

## Reserving labels for later

Write $`U_i,W_i`$ for the rows and support of the retained test $`i`$.
First choose a set $`R`$ of labels to leave undecided. Put
$`p=r^{-70}`$. We need the following properties.

- At most one member of $`R`$ belongs to any A or B support.
- For every first-stage support, every $`I_v`$, every intersection
  $`I_u\cap I_v`$ and every $`I_u\triangle I_v`$ for a tested pair,
  the set $`X`$ in question satisfies

```math
\tfrac12 p|X|-O(r^2)\le |R\cap X|\le 2p|X|+O(r^2). \tag{1}
```

Include each label independently with probability $`p`$. Forbid
including both labels of any pair in one A or B support. Each label
is in at most $`r^{46}`$ such pairs. Partition each $`X`$ into chunks
of $`r^{72}`$ labels with at most one smaller remainder. Require
between $`r^2/2`$ and $`2r^2`$ selections in a full chunk, and at most
$`2r^2`$ in a remainder. These conditions give (1).

Here are the details of the local lemma application. A forbidden pair
has probability $`r^{-140}`$. A chunk failure has probability at most
$`2\exp(-r^2/12)`$ by the binomial Chernoff bound, using domination by
a full chunk for an upper tail. Give these events respective local
lemma parameters $`2r^{-140}`$ and $`\exp(-r^2/24)`$. Each label
belongs to at most $`r^{104}`$ chunks by the preceding counts. Thus
at any event the sum of the parameters of events sharing a label is
at most

```math
r^{72}\bigl(2r^{46-140}+r^{104}\exp(-r^2/24)\bigr)=o(1).
```

The product of one minus each neighboring parameter is at least
one half. This proves existence by the asymmetric Lovász local
lemma [2], using shared labels for the dependency graph.

## Passing the first-stage tests

Choose labels outside $`R`$ independently and fairly. Let $`B_i`$ be
the event that test $`i`$ can still fail for **some** assignment of the
labels in $`R`$. In A and B there are at most two possibilities to
check. In C and D, temporarily put all undecided labels equal to one.
Failure requires every difference from the reference sum to have
absolute value at most $`r^8`$ in C and $`r^{32}`$ in D. Indeed (1)
bounds the number of undecided labels in the support by these quantities.

For A put $`q_i=8/|U_i|`$, and otherwise put $`q_i=r^{-300}`$.
The incidence bounds give

```math
\rho=\max_f\sum_{i:\, f\in W_i}q_i=O(r^{-4/5}).
```

Write $`\Pr_S`$ for probability conditional on avoiding the events
indexed by $`S`$. We prove by induction on $`|S|`$ that avoiding any
set $`S`$ of first-stage events has positive probability and that
$`\Pr_S(B_i)\le q_i`$ for $`i\notin S`$. Positivity follows by
adjoining one event to a smaller conditioning set.

We will repeatedly omit events from $`S`$. If we omit at least one,
the induction hypothesis bounds the probability, under the reduced
conditioning, that some omitted event occurs by the sum of their
$`q_i`$. Thus if that sum is at most one half, reinstating them costs
at most a factor of two in an upper bound on probability.

**Classes A and B.** In the rank cases reserve a basis of columns in
A or $`K`$ independent columns in B, losing at most one label to $`R`$.
Omit events in $`S`$ using any of these reserved labels. The cost in
the sum above is at most $`K\rho=o(1)`$. Given all other labels outside
$`R`$, a tie fixes all the reserved labels once the possible one in
$`R`$ is specified. This is a linear system of full column rank.
For rank $`k`$ in A the bound before reinstatement is
$`4\cdot2^{-k}\le4/|U_i|`$, since the rows are distinct on the pivot
columns. Indeed, agreement on a basis of columns would imply agreement
on every column, contradicting the absence of twins. In B
the bound is at most $`4\cdot2^{-K}`$.

In the block case of B, reserve $`\lfloor r^{1/20}/2\rfloor`$ labels
outside $`R`$ in each block. The omitted sum is at most
$`M r^{1/20}\rho=o(1)`$.
Each block sum has maximum atom $`O(r^{-1/40})`$ by the central
binomial coefficient bound. A fixed vector of differences determines
all $`M`$ block sums when the other labels are given. The tie probability
is at most $`2(O(r^{-1/40}))^M=o(r^{-300})`$ before reinstatement.
This proves the required bounds.

**Classes C and D.** Reserve respectively $`h=r^{18}`$ or $`h=r^{68}`$
labels per block outside $`R`$. For each label $`f`$ define

```math
N(f)=\{f\}\cup\bigcup_{j\text{ in A}:\, f\in W_j}W_j.
```

Choose the reserved labels with pairwise disjoint $`N(f)`$. Indeed
$`|N(f)|\le1+r^{3/10}`$, and the relation is symmetric. So each
choice excludes at most $`(1+r^{3/10})^2`$ labels. Even $`Mh`$
choices exclude fewer than half a block for large $`r`$, and (1)
leaves enough labels outside $`R`$.

Omit from $`S`$ those events outside A that use a reserved label.
The omitted sum is at most $`Mh r^{103-300}=o(1)`$. Write $`S'`$ for
what remains. Given the unreserved labels outside $`R`$, conditioning
on avoidance of $`S'`$ leaves the reserved labels independent, each
fair or forced. Indeed every remaining constraint involves at most
one reserved label.

If at least $`h/2`$ reserved labels in each block are fair, the probability
of a specified vector of differences is at most $`(O(h^{-1/2}))^M`$.
Writing $`J=r^8`$ or $`r^{32}`$ for the respective tolerance, the
contribution to $`\Pr_{S'}(B_i)`$ is at most

```math
\bigl(O((2J+1)/\sqrt h)\bigr)^M=o(r^{-300}).
```

Otherwise at least $`h/2`$ reserved labels in some block are forced.
We bound the probability of this case under $`\Pr_{S'}`$, averaging
over the unreserved labels. For a forced label
$`f`$, some A event $`B_j`$ in $`S'`$ would occur upon flipping $`f`$.
Call this a witness. For any $`l=600`$ specified labels in the block
and specified witnesses, the probability under $`S'`$ that all the
corresponding flipped events occur is at most

```math
2\prod_j q_j.
```

To see this, take the pivot labels outside $`R`$ of all the witnesses.
Their supports lie in disjoint $`N(f)`$, so the pivot sets are disjoint
and each witness uses only its own pivots among them. Omit constraints
from $`S'`$ using these pivots, at cost in the sum at most
$`lK\rho=o(1)`$. Whenever anything is omitted, the resulting conditioning
set is strictly smaller than $`S`$. The pivots are now fair and
independent even given all other labels outside $`R`$. Flipping a
specified bit preserves the A bound for each witness. Reinstatement
gives the displayed estimate.

Summing over witnesses bounds the probability that any specified
$`l`$ labels are all forced by $`2\rho^l`$. If $`h/2`$ are forced,
a uniformly random $`l`$-subset of the $`h`$ labels consists entirely
of forced labels with probability at least $`3^{-l}`$ for large $`h`$. Thus this
case costs at most $`2M(3\rho)^l=o(r^{-300})`$. Restoring the omitted
events of $`S`$ completes the induction.

Avoiding all the events fixes the labels outside $`R`$ and settles the
first-stage tests regardless of every later choice.

## The later stages

The following schedule lists, for each stage, the tests to settle and
the density parameter of the labels still undecided at its **start**.
Begin with the first row, then repeat the last two rows with
$`T=r^{100},r^{200},r^{400},\ldots`$, squaring $`T`$ each time.

| Tests | Range | Density |
| :--- | :--- | :--- |
| Pairs | $`r^{75}\le b<r^{170}`$ | $`r^{-70}`$ |
| Separated sets | $`T\le t<T^2`$ | $`T^{-9/10}`$ |
| Pairs | $`T^{17/10}\le b<T^{34/10}`$ | $`T^{-8/5}`$ |

These ranges cover all outstanding tests. Only finitely many stages
are needed. We can stop after the last test and assign any remaining
labels arbitrarily.

Use (1) at every stage for all $`I_v`$, all pairwise intersections
and all tested symmetric differences. Given the set of undecided
labels with parameter $`p`$, select a subset for parameter $`p'`$ by
rounding the fraction $`p'/p`$. Every relevant set is to receive
this fraction of its remaining labels with additive error $`O(r^2)`$.

Here is the Beck–Fiala rounding argument [3]. Each label is in at
most $`D=r+(100M+1)r^2`$ relevant sets. Start all remaining coordinates
at $`p'/p`$. Keep the sum on each set with more than $`D`$ fractional
coordinates fixed. There are fewer such sets than fractional
coordinates, by counting incidences. Move in a nonzero null direction
until another coordinate hits zero or one. Once a set ceases to be
constrained, its sum can change by at most $`D`$. This gives the
rounding. Since $`p'/p<1/2`$, the additive errors accumulated in (1)
are bounded by a geometric series and stay $`O(r^2)`$ throughout.

At each stage we work on the difference between the current and next
sets of undecided labels. Give all labels held for later stages the
temporary value one.

### Pairs

For each pair in the current range, $`pb\ge r^5`$ and
$`p'/p\le r^{-20}`$. Hence by (1) at least $`pb/3`$ current labels
affect its difference of sums, and only $`a=O(p'b+r^2)`$ later labels
do. Take $`a`$ to be their actual number. Forbid every integer from
$`-a`$ to $`a`$ as a value of the current difference. This suffices
since a later change alters the difference by at most one per label.

We use the following consequence of Wu and Yang [4] and Alon [5].
For a family of affine forms on variables with two-element real
lists, we can make every form nonzero if every subfamily of $`k`$
forms involves at least $`2k`$ variables with nonzero coefficients.
Indeed [4, Theorem 1.2] gives a squarefree monomial with nonzero
coefficient in the product of the linear parts. It survives in the
top degree of the product of the affine forms, so the Combinatorial
Nullstellensatz applies.

For each forbidden value we have one affine form to make nonzero.
Spread a charge of two from each form equally over its current labels.
Each label receives from this pair at most

```math
\frac{2(2a+1)}{pb/3}
=O\left(\frac{p'}p+\frac{r^2}{pb}\right)=O(r^{-3}).
```

A label affects only $`O(r^2)`$ pairs. Its total charge is less than
one. This proves the support condition for every subfamily in the
stated result. Thus all the pair tests in the stage
can be settled simultaneously.

### Separated sets

Here $`p=T^{-9/10}`$ and $`p'=T^{-8/5}`$.
For a test of size $`t`$, each selected vertex still has at least
$`pt/3`$ private current labels. To check this, start with at least
$`pt/2-O(r^2)`$ undecided labels. For each of the $`M`$ other vertices
subtract at most

```math
2p\cdot\frac{2t}{100M}+O(r^2)
```

shared labels. This estimate follows from (1) applied to the
intersection. Subtract another
$`4p't+O(r^2)`$ for labels held for later stages. This leaves the
claimed number since $`pt\ge T^{1/10}`$.

Choose the current labels independently and fairly. Put
$`J=O(p't+r^2)`$ equal to an upper bound on future changes to any
difference in this test. If a tie is still possible then all $`M`$
differences from the reference sum must belong to $`[-J,J]`$.
Condition on all current labels except the private ones of the $`M`$
other vertices. Their sums are independent, so the probability is
at most

```math
\left(O\left(\frac{p't+r^2}{\sqrt{pt}}\right)\right)^M
\le \left(O(T^{-3/20}+r^2T^{-1/20})\right)^M
\le T^{-M/100}.
```

Indeed $`t\le T^2`$ and $`r^2\le T^{1/50}`$. A test uses at most
$`2(M+1)T^2`$ labels, and a label occurs in at most $`2rT^2`$ tests
in this stage. For the latter count, a vertex of its edge used in such
a test has degree at most $`2T^2`$ and belongs to the original edge
of the test. The dependency degree is therefore at most $`T^5`$.
The symmetric local lemma [2] settles the entire stage.

Every edge has now passed a test or was already safe by degrees.
Each test was secured against every later assignment. This proves
Theorem 1. $`\square`$

## Two-element lists

The argument gives two ways to let the lists vary from one edge to
another. In each result we still assume twin-free $`r`$-uniform
hypergraphs and sufficiently large $`r`$.

We will use one elementary estimate. For $`h`$ independent fair choices
from pairs of distinct real numbers, any particular sum has probability
$`O(h^{-1/2})`$. Indeed the sets of positions taking the larger value
form an antichain for a fixed sum. A random maximal chain meets it at
most once, giving the bound $`2^{-h}\binom{h}{\lfloor h/2\rfloor}`$.
If every gap is at least $`\delta>0`$, the same reasoning works for any
interval of length less than $`\delta`$. An interval of length $`J`$
therefore costs $`O((1+J/\delta)/\sqrt h)`$.

### Arbitrary lists at polynomial degrees

**Theorem 2.** For each fixed $`D>0`$, if every vertex has degree at
most $`r^D`$, then arbitrary two-element real lists suffice. The sums
may even include arbitrary prescribed vertex offsets.

*Proof.* Use just classes A and B, without setting any labels aside.
On each entire edge apply the repeated column argument once, with

```math
L=\lceil r^{1/20}\rceil,\qquad
M=\lceil100(D+10)\rceil,\qquad K=\lceil(D+10)\log_2 r\rceil.
```

Use class B for repeated columns or rank at least $`K`$ on the remaining
large group. In lower rank prune as for A. Discard redundant tests
as before. The A bounds are unchanged. Each label occurs in at most
$`r^{D+1}`$ tests in all, by counting edges through its vertices.

Use $`q_i=r^{-D-5}`$ for B. The omitted sum is still $`o(1)`$ since
$`\rho=O(r^{-4/5})`$. Independent columns still determine the values
of the reserved labels in a tie. Independent blocks still determine
their sums, and the estimate above gives at most
$`(O(r^{-1/40}))^M=o(q_i)`$ for a tie. Offsets only change the target
values. The same induction therefore settles all tests. $`\square`$

### Bounded lists at arbitrary degrees

**Theorem 3.** Fix $`C>1`$ and $`\delta>0`$. If all two-element lists
lie in $`[1,C]`$ and have gaps at least $`\delta`$, then a weak
weighting exists, with no restriction on degrees.

*Proof.* In Theorem 1 replace the degree comparison $`d_v\le2t`$ by
$`d_v\le Ct`$, and use $`100CM`$ in the definition of close pairs.
All the counting and rounding estimates hold with constants depending
on $`C`$. For instance, when $`t<r^{75}`$ the diameter bound becomes
$`2Cr^{75}`$. Each later change of a label can alter a difference by
at most $`C`$. Use the lower list entries as temporary labels.

The probability estimates still hold. For the block cases, condition on
everything except the fair labels in the blocks. The vector of differences
is a translate of an invertible $`M\times M`$ matrix times the vector
of block sums. The inverse has bounded entries since there are only
finitely many such matrices with entries in $`\{0,1,-1\}`$. Thus a
box of side $`O(J)`$ for the differences restricts each block sum to
an interval of length $`O(J)`$. Apply the interval bound above to the
independent sums. In the rank cases and the witness argument each
specified flip just exchanges two equiprobable choices.

It remains to settle a stage of pair tests. Here the continuous version
of the argument is useful. Write the current label at $`f`$ as its
midpoint plus half its gap times $`z_f`$. We will first take
$`z_f\in[-1,1]`$ and then round to the endpoints. For pair $`i`$ let

```math
u_i\cdot z-c_i
```

be its difference of sums, including the fixed and temporary labels.
Write $`b_i`$ for its size, and $`a_i`$ for its number of later labels.
At least $`pb_i/3`$ entries of $`u_i`$ have magnitude at least
$`\delta/2`$. Set

```math
w_i=C(a_i+2r+1),\qquad \lambda_i=\frac{w_i}{\|u_i\|^2}.
```

As in the charge estimate, $`\lambda_i=O(r^{-3})`$. By Bang's sign
argument [6], choose $`\epsilon_i=\pm1`$ to maximize

```math
\|z\|^2-2\sum_i\epsilon_i\lambda_i c_i,\qquad
z=\sum_i\epsilon_i\lambda_i u_i.
```

Each coordinate of $`z`$ is $`O(r^{-1})`$ since only $`O(r^2)`$
vectors use it. Comparing with a flip of sign $`i`$ gives

```math
\epsilon_i(u_i\cdot z-c_i)\ge \lambda_i\|u_i\|^2=w_i.
```

Now round $`z`$ by the same floating variable argument used in the
schedule. Preserve each vertex sum with more than $`r`$ fractional
coordinates, using the actual half gaps as coefficients. Each coordinate
occurs at only $`r`$ vertices. When we stop preserving a sum it can
change by at most $`Cr`$. Thus rounding and all later changes together
move the difference for pair $`i`$ by at most $`2Cr+Ca_i<w_i`$.
This proves the theorem. $`\square`$

## References

1. Maciej Kalkowski, Michał Karoński and Florian Pfender, "[The 1-2-3
   conjecture for hypergraphs][kkp]," *Journal of Graph Theory* **85**
   (2017), 706–715. Numbering follows the arXiv version.
2. Yufei Zhao, [*Probabilistic Methods in Combinatorics*][lll],
   Theorems 6.1.7 and 6.1.9.
3. József Beck and Tibor Fiala, "[“Integer-making” theorems][bf],"
   *Discrete Applied Mathematics* **3** (1981), 1–8.
4. Hehui Wu and Ningyuan Yang, "[Proof of the weighted permanent
   conjecture][wy]," Theorem 1.2 (2026).
5. Noga Alon, "[Combinatorial Nullstellensatz][alon]," *Combinatorics,
   Probability and Computing* **8** (1999), 7–29.
6. Keith Ball, "[The plank problem for symmetric bodies][ball],"
   Lemma 3 (Bang).

[kkp]: https://arxiv.org/pdf/1308.0611#page=11
[lll]: https://yufeizhao.com/pm/6.pdf#page=3
[bf]: https://doi.org/10.1016/0166-218X(81)90022-6
[wy]: https://arxiv.org/pdf/2612.29378v1#page=1
[alon]: https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=2
[ball]: https://arxiv.org/pdf/math/9201218#page=4
