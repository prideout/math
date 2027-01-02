# Extreme labels on a path and the two-star exceptions

- [Which vertices can receive zero](#which-vertices-can-receive-zero)
- [Extending from label one](#extending-from-label-one)
- [Three runs of ranks](#three-runs-of-ranks)
- [Finishing inside a cut](#finishing-inside-a-cut)
- [The short exceptions](#the-short-exceptions)
- [Consequences for insertion](#consequences-for-insertion)
- [Checks and sources](#checks-and-sources)

## Which vertices can receive zero

Join the centers $`A,B`$ of two stars with $`a,b\ge1`$ leaves to a
new vertex $`c`$. Attach the path $`c=v_0,\ldots,v_h`$, $`h\ge0`$,
and call the result $`H(a,b,h)`$. A graceful labeling of a tree with
$`m`$ edges uses the integers $`[0,m]`$ on vertices and the absolute
differences $`[1,m]`$ on edges, each once. It can be complemented
by sending each label $`x`$ to $`m-x`$. A tree is *0-rotatable* if
each vertex can receive 0 in some graceful labeling.

**Theorem.** In $`H(a,b,h)`$ **every vertex outside the orbit of
$`v_h`$** under tree automorphisms can receive 0. At $`v_h`$ the
answer is exactly the answer for $`c`$ in $`H(a,b,0)`$.

In particular, for $`a\ge b`$ and $`m_0=a+b+2`$, the whole tree is
0-rotatable if and only if there are integers

```math
2\le r\le m_0/2,\qquad 0\le x\le\min(r-1,b),\qquad
a=(b+2-x)(r-1)-x
```

with $`r,x`$ not both odd. This is Van Bussel's [junction
criterion][vb] for the bare tree [1, Theorem 2.54]. For instance
$`H(2,1,h)`$ fails for every $`h`$, but only the tip or an equivalent
vertex can fail. The orbit proviso matters at $`h=2`$ when a star
has one leaf. The two-edge arms can then be interchanged.

At the tip, the equivalence follows by deleting the last leaf
labeled 0, whose neighbor must have the maximum, and complementing.
Conversely increasing the maximum by one gives a new leaf at a
vertex labeled 0. Repeat along the path.

Here are the other cases already available.

- Both [star centers][centers] can receive 0. The [leaf
  constructions][leaves] put 0 at a star center after deleting
  one of its leaves, except when that leaf can exchange with the
  tip at $`h=2`$. Restore it at the maximum and complement.
- For $`h\ge1`$ the [junction][join] can receive 0. For $`h\ge2`$
  the same holds at $`v_1`$.
- The [penultimate vertex][pen] can receive 0 for every $`h\ge1`$.

It remains to treat $`v_j`$ for $`2\le j\le h-2`$. The following
argument uses that $`v_1`$ can receive **1** in a particular labeling
of the short tree $`H(a,b,1)`$. We give it first for a general tree.

## Extending from label one

Suppose $`K`$ has a graceful labeling on $`[0,m]`$, and vertex $`z`$
has label 1. Attach a path $`z=x_0,x_1,\ldots,x_p`$. Fix
$`1\le t<p`$ and write $`R=p-t`$.

**Path theorem.** We can put 0 at $`x_t`$ under either condition.

1. $`R\ge2`$ and $`p\le3t-5`$, or $`R=1`$ and $`p\ge9`$.
2. For some $`g\ge2`$ all edges of $`K`$ cross the gap before $`g`$,
   and $`p\ge3n/2+g-1`$, with $`n`$ specified below.

For $`t=1,2`$ take $`n=4`$, for $`t=3,4,5`$ take $`n=6`$, and for
$`t\ge6`$ take the even member of $`\{t+2,t+3\}`$.

Thus under the crossing hypothesis, **every internal position**
works if $`p\ge2g+11`$. If the first condition fails then
$`3t\le p+4`$ and $`n\le t+3`$, so $`3n/2+g-1\le p/2+g+11/2`$.
Only the side of the cut containing label 1 enters this bound.

We use the [alternating construction][alt]. To add $`N`$ vertices,
translate the old labels up by $`l=\lfloor N/2\rfloor`$. Use high
and low labels in alternation, starting high, with ranks

```math
H_i=m+l+1+i,\quad 0\le i<N-l,\qquad
L_j=l-1-j,\quad 0\le j<l.
```

Start at $`H_1`$. The bridge has length $`m+1`$. Ask that the sums
of consecutive ranks be exactly $`[0,N-2]`$, giving the rest of the
lengths. **Either maximum rank** is enough at the chosen position,
since it gives an extreme label.

## Three runs of ranks

For each $`s\ge1`$ there are lists of lengths $`N=3s`$ and $`3s+1`$
with the two maximum ranks at positions $`s,s+1`$, counting from 1.
Write

```math
F_i=\lfloor3i/2\rfloor,\qquad C_i=\lceil3i/2\rceil.
```

In both cases start with $`F_i+1`$ for $`i=0,\ldots,s-1`$.
Complete the list as follows, alternating continuously across joins.

- For $`3s`$ use $`C_i`$ from $`s-1`$ down to 0, then $`F_i`$ from
  0 through $`s-1`$.
- For $`3s+1`$ use $`F_i`$ from $`s`$ down to 0, then $`C_i`$ from
  0 through $`s-1`$.

For example at $`N=12`$ this gives

```math
1,2,4,5,\quad 5,3,2,0,\quad 0,1,3,4.
```

Here is a check of the rank sets. In the first run the high ranks
are 1 modulo 3, the low ranks 2 modulo 3. For $`3s`$ the middle run
gives high ranks 2 and low ranks 0 modulo 3, and the last gives
high ranks 0 and low ranks 1. For $`3s+1`$ the latter two residue
assignments are interchanged. Within a run each class starts or
ends at its least nonnegative member and varies in steps of three.
The two ranks at the first join are precisely the maxima on their
respective sides, by substitution for even and odd $`s`$. No other
rank exceeds these. Thus all ranks occur once.

The first run gives sums $`3i`$ for $`1\le i<s`$. Consecutive
$`F`$ entries of indices $`i-1,i`$ sum to $`3i-2`$, consecutive
$`C`$ entries to $`3i-1`$. The two joins give $`N-2`$ and 0.
This proves the construction.

### Choosing the length

We can first attach $`p-N`$ vertices if this number is 0 or at least
3 other than 5. Indeed the [ordinary endpoint theorem][alt] gives
an alternating list starting at high rank 1 for each such positive
length. Its last label is again 1 or one below the maximum. Complement
if needed, and apply the three runs to the remaining $`N`$ vertices.

The desired position lies $`R`$ steps before the end. If $`R=2r`$,
try $`N=3r,3r+1`$. If $`R=2r+1`$, try $`N=3r+1,3r+3`$, dropping
$`N=1`$. In each case the chosen position will be one of the two
at the first join.

For $`R\ge2`$ the first choice leaves $`t-r`$ initial vertices.
When $`p\le3t-5`$ we have $`R\le2t-5`$ and hence $`t-r\ge3`$.
If it equals 5 use the second choice, leaving 4 or 3. For $`R=1`$
take $`N=3`$, leaving at least six initial vertices if $`p\ge9`$.
This proves the first condition.

## Finishing inside a cut

Suppose every old edge crosses the gap before $`g`$. Attach $`n`$
vertices using the following alternating lists, with the two
maximum ranks at the indicated positions.

```text
t       n   positions   ranks
1,2     4     1,2       1 1 0 0
3       6     2,3       1 2 2 0 0 1
4,5     6     4,5       1 0 0 2 2 1
```

For $`t\ge6`$ put $`k=(n-4)/2\ge2`$. Begin with an ordinary list
of length $`2k`$ starting high at 1. It ends low at $`k-2`$.
Append the first row increased by $`k`$. The join has sum $`2k-1`$
and the appended sums are $`[2k,2k+2]`$. The maximum ranks occur
at $`n-3,n-2`$, one of which is $`t`$.

In all cases $`x_n`$ has label 1. Every edge crosses the gap before
$`g+n/2`$. The old edges do by hypothesis. The new ones do since
the bridge starts at old label $`1<g`$ and the path alternates on
the two sides.

Now insert the remaining $`p-n`$ vertices together in this gap.
Their number is at least $`g+n/2-1`$, the distance of $`x_n`$ to
a single inserted place. By [extending at a cut][cut] we can use
a graceful path on that interval starting at the place of distance
$`p-n`$ from $`x_n`$. This uses exactly the missing lengths and
preserves both extreme labels. The path theorem follows. $`\square`$

## The short exceptions

Return to $`H(a,b,h)`$. Start with $`K=H(a,b,1)`$ labeled

```math
A=0,\qquad v_1=1,\qquad B=2,\qquad c=b+3.
```

Give $`B`$ leaves $`[3,b+2]`$ and $`A`$ leaves $`[b+4,a+b+3]`$.
This is graceful and every edge crosses the gap before 3. Thus use
$`g=3`$, $`p=h-1`$ and $`t=j-1`$ for $`2\le j\le h-2`$.

For $`t\ge5`$ the two conditions cover all $`p`$ with $`R\ge2`$.
Indeed it suffices to compare $`3n/2+2`$ with $`3t-4`$, the least
length that the first condition can miss. The former is no larger
for $`t=5,6`$ by substitution and for $`t\ge7`$ by $`n\le t+3`$.

For the other positions the following table uses the two choices of
$`N`$ in [the length calculation](#choosing-the-length), even outside
the first sufficient range. We require $`p\ge t+2`$ here.

```text
t   covered by the cut    shorter p with a choice of N    p left
1   p >=  8               3,4                             5,6,7
2   p >=  8               4,6,7                           5
3   p >= 11               6,7,9,10                        5,8
4   p >= 11               6,7,9,10                        8
```

Here is a direct treatment of all seven remaining pairs $`(h,j)`$.
The path column starts at $`c`$. Use the [short path rule][pair]
at gap $`g`$. Initial leaves at $`A,B`$ are listed separately.
A dash means no such leaf.

```text
h j   A B   leaves    g    path
6 2   2 8    6  3     5    1 9 0 10 4 7 5
6 3   5 1    -  -     4    6 3 7 0 8 2 4
6 4   3 7    -  -     5    2 5 1 8 0 6 4
7 2   3 5    -  -     5    2 9 0 8 4 6 1 7
8 2   2 6    -  -     5    5 7 0 10 1 9 3 8 4
9 4   7 3    -  -     6    2 9 1 10 0 11 5 8 4 6
9 5   7 1    -  -     5    9 4 8 2 11 0 10 3 6 5
```

In each row the crossing lengths start at the distance from $`A`$ to
one new label. The distance from $`B`$ differs by one and the two
parents are on opposite sides. Thus reflected pairs allow arbitrary
star sizes after a possible exchange. The interior insertion leaves
$`v_j=0`$ in place. This proves the theorem. $`\square`$

## Consequences for insertion

One may attach **any caterpillar at an end of its spine to any
vertex** of $`H(a,b,h)`$. The resulting tree is graceful and still
admits insertion at the far end of the spine. Outside the tip orbit
we have proved that we can start at 0. Inside that orbit the
[caterpillar theorem][cat] applies directly.

In particular if we strip a caterpillar from one end of a [smallest
nongraceful tree][strip], the remaining tree cannot be any member of
this family, regardless of where it was attached. This exclusion
uses the full family, including trees of arbitrarily large diameter.

## Checks and sources

[The script][check] verifies both general constructions, the overlap
calculation and the exceptional rows. For the other ingredients see
the [check of the junction][jc] and the [check of the penultimate
vertex][pc].

```sh
uv run scripts/labeling-conjectures/check_rotations.py
```

1. Matthew C. Superdock, “The graceful tree conjecture: a class of
   graceful diameter-6 trees,” senior thesis, Princeton University
   (2013), pp. 22–23. [Van Bussel's criterion and conjecture][source]

[vb]: labeling-conjectures.md#zero-at-a-chosen-vertex
[centers]: graceful-gaps.md#internal-vertices
[leaves]: graceful-gaps.md#the-other-leaves
[join]: graceful-junction.md#the-junction-and-its-neighbor
[pen]: graceful-caterpillars.md#the-vertex-before-the-tip
[cat]: graceful-caterpillars.md#stripping-a-caterpillar
[alt]: graceful-gap-paths.md#alternating-paths
[cut]: graceful-junction.md#three-small-pairs-of-stars
[pair]: graceful-junction.md#short-paths
[strip]: graceful-caterpillars.md#what-remains-of-a-diameter
[check]: ../scripts/labeling-conjectures/check_rotations.py
[jc]: ../scripts/labeling-conjectures/check_junction.py
[pc]: ../scripts/labeling-conjectures/check_caterpillars.py
[source]: https://arxiv.org/pdf/1403.1564#page=28
