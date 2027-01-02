# When the new parent can receive zero

- [A criterion for continuing the path][criterion]
- [Read the ranks backwards](#read-the-ranks-backwards)
- [Why the factor is three](#why-the-factor-is-three)
- [Replacing one edge](#replacing-one-edge)
- [Choosing the smaller path](#choosing-the-smaller-path)
- [The exceptional smaller path](#the-exceptional-smaller-path)
- [Short lists](#short-lists)
- [Consequences for trees](#consequences-for-trees)
- [Discovery and checks](#discovery-and-checks)

## A criterion for continuing the path

Fix a graceful labeling of a tree $`K`$ with $`m`$ edges. Its vertices
use $`[0,m]`$ and the absolute edge differences use $`[1,m]`$, each
once. At a vertex $`z`$ attach a path of $`p`$ edges to $`r`$, then
$`t\ge1`$ leaves at $`r`$. We want an extreme label at $`r`$.
We can then complement to get 0 there and [continue along a
caterpillar][cat] with no restrictions on the rest of its length
or leaf counts.

Use the [alternating construction][broom]. Keep the old labels
consecutive, start the path above them and alternate between the
two sides of their interval, putting the leaves opposite $`r`$.
Before translation let $`d`$ be the label of $`z`$. We can try either
orientation of the core. The [extension theorem][broom] decides when
we can do this **without** specifying the label at $`r`$.

Write

```math
p=2u+1+e,\qquad e\in\{0,1\},\qquad D=u+et-d.
```

Thus $`e=1`$ means an even path. For $`u=0`$ the answer is simply
$`0\le d\le et`$ by the extension theorem.

**Theorem.** For $`u\ge1`$ an alternating extension with $`r`$ at
an extreme exists if and only if

```math
2u-1\le 3^t(2D-1)
```

and the following additional conditions hold.

- For odd paths exclude $`(p,d)=(7,1)`$.
- For even paths require $`d\le2u-2`$, exclude $`(p,d)=(8,3)`$ and,
  only for $`t=1`$, exclude $`p=4d`$.

In particular $`D\ge1`$. As in the extension theorem, alternation
is automatic for a consecutive core when $`p+t\le m+1`$.

For example, for $`p=29`$ we have $`u=14`$. The largest possible
$`d`$ is 9 with one leaf, 12 with two and 13 with three. For $`d=13`$
the two sides of the bound are 27 and $`3^t`$. With three leaves
we can already continue along an arbitrarily long path with leaves.

The proof compares the shortest sums on a path with the smallest
available ranks. For the reverse direction one leaf allows us to
replace a single edge by a path, nearly tripling $`u`$. Lists for
this step are proved [separately][lists].

## Read the ranks backwards

There are $`u+1`$ new vertices on the side of $`r`$. Call them
$`X_0,\ldots,X_u`$ in order **from the outside in**. On the other
side there are $`N+1`$ places $`Y_0,\ldots,Y_N`$, also from the
outside in, where $`N=u+t+e-1`$. We require $`r=X_0`$.

Write down the path **from** $`r`$ back to the first new vertex,
leaving out $`z`$. Let $`W`$ be the $`t`$ ranks of the leaves on
the $`Y`$ side. The exact requirements on this list are

```math
\begin{array}{ll}
\text{start} & X_0, \\[2pt]
\text{end} & X_D\ (e=0),\qquad Y_D\ (e=1), \\[2pt]
X\text{ ranks} & [0,u], \\[2pt]
Y\text{ ranks} & [0,N]\setminus W, \\[2pt]
\text{consecutive sums} & [0,u+N]\setminus W .
\end{array}
```

Use every indicated rank and sum once. Indeed the bridge to $`z`$
has length $`m+1`$ and forces rank $`d`$ from the inside. Its rank
from the outside is $`D`$. All other new lengths are $`m+p+t`$
minus the two outside ranks added together. Each leaf accounts for
its own rank as a sum.

If 0 lies in $`W`$, remove that leaf and lower every $`Y`$ rank by
one. This lowers $`t`$ by one and keeps $`d`$ fixed. Conversely we
can always increase $`t`$ in this way. For necessity we can remove
all such initial leaves since this can only decrease the right
side of the bound when $`D\ge1`$. The end $`X_0`$ is unavailable
and an end $`Y_0`$ is impossible, since sum 0 would join the two
ends of a list of more than two vertices. Thus $`D\ge1`$ at every
stage.

## Why the factor is three

List $`W`$ in increasing order as $`w_1,\ldots,w_t`$. After the
initial removals put

```math
b_i=w_i-i+1,\qquad
1\le b_1\le\cdots\le b_t\le u+e.
```

There are $`b_i`$ path ranks on the $`Y`$ side strictly below $`w_i`$.
For $`h`$ smallest members of either interval with $`W`$ removed,
their sum is

```math
A(h)=\binom h2+\sum_i(h-b_i)_+,\qquad x_+=\max(x,0).
```

Indeed each hole raises by one precisely those entries beyond its
first $`b_i`$.

### A strict inequality

Take $`D\le j<u`$. The $`2j+e`$ smallest path sums total
$`A(2j+e)`$. Count every vertex once for each incident path edge.
The cheapest $`2j+e`$ incidences on the $`X`$ side use all ranks
through $`j`$, with 0 and, for $`e=0`$, also $`D`$ counted once.
On the $`Y`$ side they use the first $`j+e`$ available ranks, with
$`D`$ counted once for $`e=1`$. Thus

```math
A(2j+e)>j(j+1)+2A(j+e)-D.
```

Equality would use **all** incidences at just these vertices on
both sides. The selected edges would form a nonempty union of
components strictly smaller than the connected path.

At $`j=u`$ equality holds, even if $`D>u`$, by counting every edge.
Substitution gives

```math
u=D+\sum_i(b_i-e),\qquad \sum_i b_i=d.
```

For $`D\le j<u`$ we obtain

```math
j<D+\sum_i \min\bigl(b_i-e,\ (2j+e-b_i)_+\bigr).
```

### Iterating

Put $`J_0=D`$ and $`J_i=J_{i-1}+b_i-e`$. Then $`J_t=u`$.
For $`j=J_{i-1}<u`$, the first $`i-1`$ terms on the right, together
with $`D`$, give at most $`j`$. Thus some later term is positive.
As the $`b_i`$ are nondecreasing,

```math
b_i\le 2j+e-1,\qquad J_i\le 3J_{i-1}-1.
```

This last inequality also holds if $`J_{i-1}=u`$. In other words
$`2J_i-1\le3(2J_{i-1}-1)`$, proving the bound.

For even paths the [two ends argument][ends] and [eight-edge
exception][many] give the additional restriction and exception.
For one leaf use the [even][even] and [odd][odd] path lemmas.
Their bounds are exactly $`u\le3D-1`$ with the indicated exceptions.
For $`p=7,d=1`$ the identity $`\sum b_i=d`$ after initial removals
leaves just one leaf, so adding more cannot help.

## Replacing one edge

For sufficiency we induct on $`t`$, using the one-leaf case above.
Write

```math
B_i(D)=\frac{3^i(2D-1)+1}{2},
\qquad B_{i+1}(D)=3B_i(D)-1 .
```

We aim to pass from a list with parameter $`v`$ and $`t-1`$ leaves
to one with parameter $`u`$ and $`t`$ leaves, keeping $`D`$ and
$`e`$ fixed. The old maximum $`Y`$ rank is $`N_0=v+t+e-2`$.
Put

```math
n=u-v,\qquad s=n-v,\qquad c=3v-1-u .
```

We use $`s,c\ge0`$. In the old list break the edge of sum

```math
h=N_0+v-c=N_0+1+s.
```

It exists since no old leaf can have rank above $`N_0`$. Write
the edge as $`X_{v-j}Y_{N_0-i}`$, so $`i+j=c`$.

Make $`h`$ the rank of the new leaf. For the new vertices on the
path we need $`X`$ ranks $`v+1`$ through $`v+n`$ and $`Y`$ ranks
$`N_0+1`$ through $`N_0+n+1`$ except $`h`$. Use the following
[auxiliary list][lists] before shifting ranks.

**List $`R(s,a,b)`$.** From $`Y_b`$ to $`X_a`$, use $`Y`$ ranks
$`[0,n]\setminus\{s\}`$, $`X`$ ranks $`[0,n-1]`$ and sums
$`[1,2n-1]`$. Choose either

```math
(a,b)=(i,j+1)\qquad\text{or}\qquad(a,b)=(i+1,j).
```

Thus $`n=2s+a+b`$. Increase all $`X`$ ranks by $`v+1`$, all $`Y`$
ranks by $`N_0+1`$. Insert the list along the broken edge, going
from its $`X`$ end to its $`Y`$ end. Read it backwards if necessary.

The two joins supply $`N_0+v+1`$ and $`N_0+v+2`$ since the increments
$`b-j,a-i`$ are 0 and 1 in some order. Internal sums run from
$`N_0+v+3`$ through $`N_0+v+2n+1=u+N`$. The missing old sum $`h`$
is precisely the new leaf rank, so the construction works.

## Choosing the smaller path

Suppose $`t\ge2`$. If $`t-1`$ already works for the same $`u,e,d`$,
increase the leaf count as above. Otherwise take the following
direct cases first.

- For even paths with $`u+1=2d`$ use [two leaves][double]. Here
  $`d=1`$ was already excluded by the bound $`d\le2u-2`$.
- For even paths with $`t\ge u-1`$ use [the many-leaf
  construction][many].
- Suppose $`e=1`$, $`D=1`$, $`t<u-1`$ and $`u<3t`$. Use the
  [coincident ends construction][middle] with $`k=u-1`$,
  $`d=k+t`$ and $`w=k-t`$. For clarity, in the **inside** ranks
  used there the path is $`H_d,U(u,u-t),H_{d+1},L_u`$. Indeed
  $`3(u-t)<2u`$ and $`u-t\ge2`$, so the interior list exists.
  It omits high $`t`$ and sum $`u+t`$. The first edge supplies
  $`2u-1`$ and the last two outputs after subtracting $`u`$ are
  $`d,d+1`$. This realizes the extreme at $`r`$ as before.

For $`u\le8`$ the [short lists](#short-lists) finish the remaining
cases. Hence assume $`u\ge9`$. Choose

```math
v=\left\lceil\frac{u+1}{3}\right\rceil,\qquad
d_0=v+e(t-1)-D.
```

We have $`v\ge4`$ and $`c\in\{0,1,2\}`$. Since $`u\le B_t(D)`$,
we have $`v\le B_{t-1}(D)`$. We verify the other conditions for
the smaller list.

**Odd paths.** We must have $`u>B_{t-1}(D)`$ since otherwise we
could have used one fewer leaf. Hence $`u\ge3D`$, so $`v>D`$.

**Even paths.** If $`D=1`$ then $`u\ge3t`$ by the direct cases,
so $`v\ge t+1`$. Otherwise the failure with one fewer leaf means

```math
u>B_{t-1}(D-1)\ge 3D-4,
\qquad
u>B_{t-1}(1).
```

Indeed the exceptional one-leaf length was handled separately.
Thus $`v\ge D`$ and $`v\ge B_{t-2}(1)+1\ge t`$.

In all cases $`d_0\ge0`$, and for even paths $`d_0\le2v-2`$.
Since $`v\ge4`$, the only possible exception in the smaller list is
$`e=1,t=2,v+1=2d_0`$. In all other cases apply induction and
[replace one edge](#replacing-one-edge). The [ordinary cases][ordinary]
of the auxiliary lists apply for every $`i+j=c`$ because
$`s=v-1-c\ge3-c`$.

## The exceptional smaller path

Here $`e=1,t=2`$ and our initial choice would give $`v=2D-1`$.
Instead increase $`v`$ to $`2D`$. Then $`D\ge3`$, $`d_0=D+1`$,
$`v\le3D-1`$ and $`c=3,4,5`$. We now have a one-leaf solution.
We need to know the ends of the edge we break in it.

In inside ranks this is the [even path lemma][even] with parameters
$`2D+1,D+1`$. Delete its last entry, the leaf. The edge we break is
the one with inside sum $`c`$. Write $`(i,j)`$ for its high and low
ranks respectively. Use the following choices.

| $`D`$ | $`c=3`$ | $`c=4`$ | $`c=5`$ |
| --- | --- | --- | --- |
| 3 | $`(1,2)`$ | $`(4,0)`$ | $`(2,3)`$ |
| 4 | $`(1,2)`$ | $`(2,2)`$ | $`(5,0)`$ |
| at least 5 | $`(1,2)`$ | $`(2,2)`$ | $`(2,3)`$ |

For the first two rows the inside lists, including the leaf, are

```text
D   inside ranks
3   4 0 0 1 1 2 5 3 2 4 6 5 7 6 3
4   5 0 0 1 1 2 2 5 3 3 6 4 7 6 8 7 9 8 4
```

For $`D\ge5`$ the [assembly][assembly] starts
$`H_{D+1},L_0,H_0,L_1,H_1,L_2,H_2,L_3`$. Indeed the run of
reversed pairs has $`\lfloor(D+1)/2\rfloor\ge3`$ pairs and is
followed by the next low rank. None of the special lists in the
assembly has these parameters. This proves the table. The
[remaining auxiliary lists][special] now apply, with
$`s=2D-1-c`$. This completes the inductive step.

## Short lists

For $`1\le u\le8`$, substitute $`d=u+et-D`$ into the stated
conditions and take the **first** allowed $`t`$ for each $`d`$.
After the one-leaf and direct cases the following rows remain.
This is a short finite calculation. For odd paths $`t=3`$ already
permits every positive $`D`$ except the excluded case. For even
paths it suffices to consider $`2\le t<u-1`$.

Each row is in the outside ranks, starting at $`X_0`$. Check that
the unused $`Y`$ ranks are exactly the unused sums.

```text
u e d t   path
3 0 2 2   0 0 3 4 2 3 1
4 0 3 2   0 0 2 2 4 5 3 4 1
4 1 4 2   0 0 2 3 4 6 3 5 1 2
5 0 4 2   0 0 2 3 3 5 4 6 5 2 1
5 1 5 2   0 0 2 4 3 6 4 7 5 3 1 2
6 0 4 2   0 0 1 4 4 6 3 1 5 7 6 5 2
6 0 5 3   0 0 3 4 2 6 4 7 5 8 6 3 1
6 1 5 2   0 0 2 4 3 6 4 7 5 8 6 2 1 3
6 1 6 2   0 0 1 1 5 8 6 6 2 5 4 7 3 2
6 1 7 3   0 0 2 7 6 9 5 3 3 8 4 6 1 2
7 0 5 2   0 0 1 5 3 6 5 7 6 8 7 3 4 1 2
7 0 6 3   0 0 3 7 5 8 6 9 7 4 4 5 2 3 1
7 1 6 2   0 0 2 5 4 4 7 9 6 8 5 7 3 2 1 3
7 1 7 2   0 0 1 1 7 9 6 8 5 7 4 6 3 4 2 2
7 1 8 3   0 0 2 3 4 5 7 10 6 9 5 8 3 7 1 2
8 0 6 2   0 0 1 3 3 4 4 6 5 7 6 8 7 9 8 1 2
8 0 7 3   0 0 3 5 4 6 5 8 6 9 7 10 8 4 2 3 1
8 1 7 2   0 0 2 4 8 10 7 9 6 8 5 6 4 5 3 2 1 3
8 1 8 2   0 0 1 1 4 8 8 10 7 4 5 9 6 7 3 5 2 2
8 1 9 3   0 0 2 3 8 11 7 10 6 9 5 8 4 6 3 5 1 2
```

This proves sufficiency and the theorem. $`\square`$

## Consequences for trees

In the [caterpillar reduction][runs] take a bare run of $`p`$ edges
up to the next vertex with $`t`$ available leaves. If the tree were
a smallest counterexample, **neither orientation of any graceful
order** of the smaller tree could pass this test. Otherwise we can
put 0 at the end of the run and continue. The same applies to every
suffix of the run.

For odd $`p=2u+1\ge3`$ with at least $`\lceil\log_3(2u-1)\rceil`$
leaves, it suffices to have $`d<u`$, with the sole exception
$`(p,d)=(7,1)`$. Thus logarithmically many leaves already suffice
for the entire possible range, independently of the size of $`K`$.
When the run ends at the last group of leaves, use the less
restrictive [extension theorem][broom].

## Discovery and checks

The small examples suggested a factor of three. As an independent
fit, [PySR][pysr] recovered the recurrence for the largest
$`q=\lfloor p/2\rfloor`$ at fixed $`D`$, given the preceding
boundary and the parity bit $`e`$. The rounded formula
$`q_{\mathrm{next}}=3q-1-2e`$ predicted both held-out three-leaf values
at $`D=1`$, namely 14 and 15. The substitution $`u=q-e`$ removes
the parity term. Neither the fit nor these observations enter the
proof. In particular the exceptional cases require separate arguments.

The [optional symbolic fit][fit] uses the small observed boundaries
as data. Run it with the following command. PySR installs Julia
dependencies on first use.

```sh
uv run --no-project --with pysr==2.7.3 \
  scripts/labeling-conjectures/fit_terminal_zero.py
```

[The script][check] reads the short lists here and in the
[auxiliary construction][lists]. It checks both sets of ranks, the
sums and the full graceful labelings, including successive
applications of the edge replacement at equality.

```sh
uv run scripts/labeling-conjectures/check_terminal_zero.py
```

[criterion]: #a-criterion-for-continuing-the-path
[cat]: graceful-caterpillars.md#putting-the-leaves-back
[runs]: graceful-caterpillars.md#any-intervening-run-without-side-branches
[broom]: graceful-brooms.md#the-extension-theorem
[ends]: graceful-brooms.md#the-two-ends-of-the-rank-interval
[many]: graceful-brooms.md#many-leaves
[middle]: graceful-brooms.md#many-leaves
[even]: graceful-even-paths.md#the-last-low-rank
[assembly]: graceful-even-paths.md#assembling-the-path
[double]: graceful-even-paths.md#the-exceptional-length-with-two-leaves
[odd]: graceful-odd-paths.md#a-path-with-two-prescribed-starting-ranks
[lists]: graceful-terminal-lists.md#the-list-to-insert
[ordinary]: graceful-terminal-lists.md#the-three-largest-sums
[special]: graceful-terminal-lists.md#three-more-sums
[check]: ../scripts/labeling-conjectures/check_terminal_zero.py
[fit]: ../scripts/labeling-conjectures/fit_terminal_zero.py
[pysr]: https://github.com/astroautomata/PySR
