# Inserting a star and its siblings

- [The short branch](#the-short-branch)
- [A construction from a cut](#a-construction-from-a-cut)
- [A single missed edge](#a-single-missed-edge)
- [All block sizes](#all-block-sizes)
- [Why only two positions remain](#why-only-two-positions-remain)
- [When there are no siblings](#when-there-are-no-siblings)
- [Checks and sources](#checks-and-sources)

## The short branch

The [leaf reduction][reduction] for the Graceful Tree Conjecture
leaves a difficult case when the proposed parent $`r`$ of the deleted
leaves is next to a branch vertex $`z`$. Take out $`r`$ as well, along
with any other leaf neighbors of $`z`$. We want to put back

- $`q\ge1`$ neighbors of $`z`$, one of them $`r`$, and
- $`t\ge1`$ leaves at $`r`$.

The other $`q-1`$ neighbors of $`z`$ will be called the siblings.
Start from a gracefully labeled tree $`K`$ with $`m`$ edges, containing
$`z`$. Its labels are $`[0,m]`$, and the edge lengths are $`[1,m]`$,
each used once. Intervals denote integers.

Here we put all $`B=q+t`$ vertices into a **single gap** of $`K`$.
They need not be ordered by parent. This lets us use some gaps where
we cannot even insert a single leaf at $`z`$. In particular,

1. A cut missing just one edge of length $`k-1`$ can suffice with
   **one sibling**, for arbitrarily large $`k`$.
2. For $`B>kq`$ we give an exact test involving at most two positions
   for $`r`$, apart from the ordinary working gaps. The bound is sharp.
3. For every $`B`$ there is a test by following forced choices and
   pairing the remaining places by reflection.

Here $`k`$ is the distance of $`z`$ from a single place inserted at the
gap. We may reflect so the gap lies to the right of $`z`$. Write the
new labels relative to $`z`$. They are

```math
U=[k,k+B-1].
```

Old labels to the right increase by $`B`$. Let $`D`$ be the set of old
lengths whose edges **miss** the gap. The ordinary [gap lemma][gap]
uses $`D=[1,k-1]`$. For most of this discussion we only require
$`D\subseteq[1,k-1]`$. Write

```math
C=[1,k-1]\setminus D,\qquad s=|D|,\qquad l=|C|.
```

## A construction from a cut

Suppose $`D\subseteq[1,k-1]`$. Choose $`j=0`$, or choose
$`1\le j\le k-1`$ with $`j-C=C`$. Here $`j-C`$ denotes the set of
$`j-c`$ for $`c\in C`$. If $`C`$ is nonempty, the positive choice
can only be $`\min C+\max C`$.

**Construction.** Put $`q_0=k+s-j`$. We can put back $`q_0`$ neighbors
of $`z`$ and **any** $`t\ge l`$ leaves at $`r`$. In fact we obtain an
ordinary working gap at $`r`$ after putting back just $`l`$ of its
leaves. The same conclusion holds for $`q=q_0+2a`$ with $`a\ge0`$.
For $`q=q_0+2a+1`$ we can still put back any $`t\ge l`$ with
$`t-l`$ even.

First take $`q=q_0`$, $`t=l`$. Thus $`B=2k-1-j\ge k`$. The old
edges of lengths in $`C`$ cross, so they now use the lengths $`B+C`$.
All lengths at least $`k`$ also increase by $`B`$. The lengths left
for the new edges are exactly

```math
(U\setminus(B+C))\ \cup\ C.
```

Use $`R=B+j=2k-1`$ for $`r`$, measured from $`z`$. Give the labels
$`B+C`$ to its children. Their distances to $`r`$ give $`C`$,
whether $`j=0`$ or $`j-C=C`$. All remaining labels, including $`R`$,
are neighbors of $`z`$ and supply their own lengths.

Now increase $`t`$ by any $`b\ge0`$. Insert the $`b`$ new leaves at
the **beginning** of this block, raising all its old labels by $`b`$.
Relative to the new $`R=2k-1+b`$, the children at $`[k,k+b-1]`$
give lengths $`[k,k+b-1]`$ in reverse. Everything else works as before
with $`B`$ increased by $`b`$. This is a gap of threshold $`k`$ at
$`r`$.

For general $`q=q_0+u`$ and $`t=l+b`$, again take $`R=B+j`$, with
children at $`B+C`$. The interval

```math
[k,R-k]=[k,k+b+u-1]
```

is disjoint from those children and is closed under $`x\mapsto R-x`$.
Choose $`b`$ of its labels in a set closed under this reflection. On
them the lengths at $`r`$ are just the labels in reverse. Such a set
exists if $`u`$ or $`b`$ is even, by taking pairs and the midpoint if
needed. For even $`u=2a`$ take the central $`b`$ places. This inserts
the extra children in a single gap after $`a`$ places of the block.
$`\square`$

For $`C`$ empty, $`j`$ can be chosen anywhere in $`[0,k-1]`$. Taking
$`j=k-1`$ recovers $`q_0=k`$ in the [ordinary gap construction][one].
If $`k=1`$ and $`q>1`$, extra siblings can always use the highest
remaining labels.

## A single missed edge

Take $`k\ge3`$ and $`D=\{k-1\}`$. Now $`C=[1,k-2]`$, so
$`j=k-1`$ works. We need just $`q_0=2`$. Place one sibling at label
$`k`$, the parent $`r`$ at $`2k-1`$ and its first $`k-2`$ children
at $`[k+1,2k-2]`$. Any further children go just before the sibling.

For example start with a star centered at 0 on $`[0,2k-2]`$. Replace
the edge $`(0,k-1)`$ by $`(k-1,2k-2)`$, preserving its length.
Take $`z=k`$ and the gap before 1, reflecting for the construction.
Only the changed edge misses the gap. Even one new leaf at $`z`$
in this gap would repeat the shifted length 1 at length 2 when
$`k=3`$. In general the shifted length $`k-2`$ repeats $`k-1`$.
Restoring the star and its sibling together works for every
$`t\ge k-2`$.

This does not require a classification of the smaller tree. It only
uses the one edge that misses the chosen cut.

## All block sizes

Here is an exact test. The two-parent [reflection argument][two]
explains the final choices. The point of separating out the forced
labels is to see what happens when $`t`$ grows.

**Step 1.** Require $`D\subseteq[1,k-1]`$. Among $`[1,k-1]`$, the
crossing lengths $`C`$ must be a union of entire residue classes
modulo $`B`$, excluding residue 0. Use only the part of each class
in that interval. This last condition is automatic when $`B\ge k`$.

Indeed a longest missed length $`d\ge k`$ would leave $`B+d`$ unfilled.
No new length can reach it. Within each residue class missed lengths
must precede crossing lengths. Otherwise a crossing $`d`$ followed by
a missed $`d+B`$ gives a collision. If the first crossing of its class
has length $`c<k`$, it leaves $`c`$ unfilled. The only possible source
is a pair of new labels, so $`c<B`$. This proves the condition.

Put $`L=C\cap[1,B-1]`$ and for each $`c\in L`$ let $`w_c`$ be the
unique member of $`U`$ congruent to $`c`$ modulo $`B`$. Put
$`W=\{w_c:c\in L\}`$. After Step 1 the old lengths are distinct and
the new edges must give precisely

```math
(U\setminus W)\ \cup\ L.
```

To see this, first let all lengths below $`k`$ stay put and all higher
lengths move by $`B`$. This would leave $`U`$. Moving the extra
crossing lengths in one class replaces the vacancy $`w_c`$ by $`c`$.

**Step 2.** Try a label $`R\in U\setminus W`$ for $`r`$. Write $`X`$
for the places given to the children of $`r`$. The other places,
including $`R`$, give their own lengths at $`z`$. We need

```math
W\subseteq X,\qquad |X|=t,\qquad
F:X\longrightarrow L\cup(X\setminus W),\quad F(x)=|R-x|
```

to be a bijection. Starting at each $`w\in W`$, follow $`F`$ until
reaching a value below $`k`$. Reject a repeated place, a visit to
$`R`$, or terminal values other than $`L`$ used once each. Every
visited place in $`U`$ must be a child. Indeed an output in $`U`$ is
a length that can no longer be used at $`z`$. Call the number of
forced children $`f`$.

**Step 3.** The remaining children must form cycles of $`F`$. Above
$`R`$ the map strictly decreases and below $`R`$ it stays below
$`R`$. Thus cycles are just reflected pairs and possibly the midpoint
in $`[k,R-k]`$. No forced chain uses a place on a cycle, since it
terminates below $`k`$. Put $`v=\max(0,R-2k+1)`$. Accept precisely
when

```math
0\le t-f\le v,\qquad
t-f\text{ is even or }v\text{ is odd}.
```

This finishes the test. In particular if $`k>B`$ the set $`X`$ is
forced to be $`W`$ since every child length is less than $`k`$.

## Why only two positions remain

**Theorem.** Suppose $`C\ne\varnothing`$ and $`B>kq`$. Then the
[construction from a cut](#a-construction-from-a-cut) gives all
possibilities for the position of $`r`$ and the attainable counts.
In particular $`R=B+j`$, where $`j=0`$ or $`j=\min C+\max C`$.
For a choice satisfying $`j=0`$ or $`j-C=C`$, $`0\le j<k`$, we need

```math
q\ge q_0=k+s-j,\qquad
q-q_0\text{ even or }t-l\text{ even}.
```

As always reject $`D\not\subseteq[1,k-1]`$. For $`C=\varnothing`$
the exact condition is simply $`q\ge k`$, by the [ordinary gap
criterion][one].

*Proof.* Here $`B>k`$, $`W=B+C`$, $`L=C`$ and $`t>l`$.
If $`R=B+j`$, all the forced chains have one step, giving the values
$`|j-c|`$ for $`c\in C`$. These must permute $`C`$. For $`j>0`$
the maximum cannot be obtained as $`c-j`$, so it is $`j-\min C`$.
Then $`j>\max C`$ and $`j-C=C`$. Step 3 with $`f=l`$ now gives
exactly the stated conditions.

It remains to exclude $`R<B`$. First,

```math
R-k+1\le B/2.
```

Otherwise for every $`c\in C`$ the first step gives
$`y=B+c-R\le R-k`$. If $`y\ge k`$ the chain has entered a cycle.
If all $`y<k`$, the terminals cannot permute $`C`$ since each
$`y>c`$.

Now sum the drops $`x-F(x)`$ over all children. Only the starts
$`B+C`$ and ends $`C`$ survive cancellation. Hence

```math
Bl=tR-2\sum_{\substack{x\in X \\ x<R}}(R-x).
```

Because $`l\le k-1`$ and $`k\ge2`$, this gives

```math
\begin{aligned}
tR &\le B(k-1)+(R-k)(R-k+1) \\[2pt]
   &\le B(k-1)+(R-k)B/2 \\[2pt]
   &\le BR(k-1)/k.
\end{aligned}
```

Consequently $`q=B-t\ge B/k`$, a contradiction. $`\square`$

**Equality can occur.** Take $`k\ge2`$, $`q\ge2`$ and $`B=kq`$.
Use a cut that all old edges cross with $`z`$ at distance $`k`$
from the new place, for instance the gap before 1 in a star centered
at 0 with leaf $`z=k`$. Take $`R=k`$ after reflection. Give the
multiples of $`k`$ in $`U`$ to neighbors of $`z`$ and the other
labels to children of $`r`$. Subtracting $`k`$ from those child
labels gives the nonmultiples in $`[1,B-1]`$. This realizes
$`R<B`$ right at the bound.

## When there are no siblings

There is a simpler statement for $`q=1`$, even for short blocks.
More generally, attach **any** tree $`A`$ on $`B`$ vertices by an edge
from $`z`$ to a specified $`r\in A`$, putting all of $`A`$ in the gap.
Orient the gap to the right as before.

**Criterion.** We need $`D=\{B,2B,\ldots,uB\}`$ for some integer
$`u\ge0`$ and a graceful labeling of $`A`$ on $`[0,B-1]`$ with

```math
r=(u+1)B-k.
```

Indeed the $`B-1`$ internal edges must use $`[1,B-1]`$. Thus all
old lengths in that range cross. Each old length followed by a
length $`B`$ greater forces it to cross as well if the first crosses.
Only an initial segment of the multiples of $`B`$ can miss. This
leaves length $`(u+1)B`$ for the bridge, giving the formula. The
same calculation proves sufficiency.

For the star with center $`r`$ and $`B=t+1`$, its center must be an
endpoint, so $`k=uB+1`$ or $`k=(u+1)B`$. This includes the adjacent
two-place test in [1, §3]. It needs only the gap crossed by the
length-one edge, which is unique when $`m>0`$. If $`B>m`$, this
requires all edges to cross. Then $`k=1`$ or $`k=B`$, the latter
possible only for $`B\le m+1`$.

The one-block assumption matters. Even if no such gap exists, the
leaves may go in a different gap from their parent, or the old order
may change. The [path constructions][path] and [two-star
family][stars] give other ways to proceed.

## Checks and sources

[The script][script] compares the test with direct assignments and
checks the one-missed-edge construction, the equality example and
the two possible positions for large blocks.

```sh
uv run scripts/labeling-conjectures/check_star_gap.py
```

1. Akram Younso (project director), “Graceful trees from prescribed
   path extensions,” Hexagon 2612.01478v1 (2026).
   [Two-edge arms and consecutive insertions][arms]

[reduction]: graceful-gaps.md#a-reduction-to-leaves
[gap]: graceful-gaps.md#which-gaps-work
[one]: graceful-gaps.md#stars-on-the-far-side-of-the-gap
[two]: graceful-leaf-extensions.md#two-parents
[path]: graceful-gap-paths.md#restoring-the-leaves-together
[stars]: graceful-gaps.md#two-stars-and-a-path
[script]: ../scripts/labeling-conjectures/check_star_gap.py
[arms]: https://hexagonmath.org/pdf/2612.01478v1#page=4
