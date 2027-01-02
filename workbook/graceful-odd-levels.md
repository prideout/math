# Odd branching above the last two levels

- [The result](#the-result)
- [Three odd blocks](#three-odd-blocks)
- [A parity polynomial](#a-parity-polynomial)
- [Two kinds of swaps](#two-kinds-of-swaps)
- [Consecutive rounds](#consecutive-rounds)
- [Checks and source](#checks-and-source)

## The result

Let $`T`$ be a rooted tree, all of whose leaves are at depth
$`h\ge1`$. Write $`c(v)`$ for the number of children of $`v`$.
A graceful labeling on $`M`$ edges uses $`0,\ldots,M`$ for the
vertices and gives the absolute differences $`1,\ldots,M`$ on
the edges, once each.

**Theorem.** Suppose $`c(v)`$ is odd at every depth strictly
less than $`h-1`$. Then $`T`$ has a graceful labeling with 0
at the root. At depth $`h-1`$ all positive counts are allowed.

For a central root, [1, Theorem 4(c)] proves this when the
number of even counts at depth $`h-1`$ is not 3 modulo four.
We remove that restriction. For height three the unrestricted
statement already follows from [1, Theorem 4(a)].

For example, take the child counts in breadth-first order

```text
3
3 1 1
1 1 1 3 1
2 2 2 1 1 1 1
```

Three counts in the last row are even. The three subtrees at
the root account for consecutive parts of sizes 3, 3 and 1 in
that row. We can change the order of the parts without changing
any earlier parity requirement.

## Three odd blocks

Use the [interval rule][rule] down to the last level of parents.
At a level where all counts are odd, give the children of each
parent **consecutive** positions in their parents' order. Indeed
for a single count $`2r+1`$, high and low lists consisting of
$`r+1,r`$ copies of 0 give all child positions and width one.
Concatenate by translating each next parent by the width so far.
The level sizes stay odd and the rule applies again.

Consequently every subtree above depth $`h-1`$ contributes an
interval of **odd** size there. We can choose the order of the
children at every vertex, moving all their descendants with them.

Let $`p`$ be the total number of leaves modulo two. Mark the
parents with odd counts. By the [last level theorem][last] we
need even sum of the colors of the marked positions, where

```math
g_p(i)=\left\lfloor\frac{i+p}{2}\right\rfloor\bmod2.
```

If no parent is marked this holds. If all are marked, then
$`p=1`$ and the sum on the odd prefix starting at 0 is even.

Otherwise choose a deepest vertex whose descendants at depth
$`h-1`$ have both kinds of mark. Each child contributes a
uniform block. Choose a marked block $`A`$, an unmarked block
$`B`$ and a third block $`C`$, which exists by odd branching.
Try four consecutive orders

```math
ABC,\qquad BAC,\qquad CAB,\qquad CBA.
```

If the interval starts at $`s`$, the first swap changes the sum
in $`\mathbb F_2`$ by

```math
D(s)=\sum_{i=0}^{|A|-1}\big(g_p(s+i)+g_p(s+|B|+i)\big).
```

The second swap changes it by $`D(s+|C|)`$. For odd $`b`$,
$`g_p(j)+g_p(j+b)`$ alternates with $`j`$, since
$`g_p(j+1)+g_p(j)=j+p`$ modulo two. Thus $`D`$ alternates,
as $`|A|`$ is odd. Since $`|C|`$ is odd, one swap changes the
sum. One of the four orders works. $`\square`$

In the example, ordering the blocks as the singleton, the three
even counts, the three odd counts gives marked positions
$`0,4,5,6`$ with color sum one modulo two. Swapping the two
triples gives $`0,1,2,3`$ with sum zero.

The root therefore admits [insertion][gap] and attachment of a
[caterpillar][cat] by an end of its spine.

## A parity polynomial

Here is a version for several levels of odd branching **between**
levels that can also have even counts. Suppose a previous step
has already specified which slots go to each sibling family.
Within a family we can still permute the children freely. From
those slots use odd branching and consecutive blocks down to
the next level where the counts need testing. This can be the
starting level itself.

The test at the bottom of this part is the same color sum. At
an intermediate level we assume the next size is odd, use
$`p=1`$ and allow [both ends][ends]. At the last level of
parents use the actual $`p`$. The contribution of any one
starting subtree that has both kinds of mark can be changed by
the three-block argument. Assume then that each contributes a
uniform odd block.

Give a block of size $`2r+1`$ type $`(a,d)`$ where $`a`$ is 1
for marked, 0 otherwise, and $`d=r\bmod2`$. List the types in
starting slot order as $`(a_i,d_i)`$. The bit we need to set
to zero is

```math
Q=\sum_i a_i\big(g_p(i)+(1+p+i)d_i\big)
   +\sum_{j<i}d_j a_i
\qquad\text{in }\mathbb F_2.
```

Indeed the start of block $`i`$ is
$`s_i=i+2\sum_{j<i}d_j`$ modulo four. Each four consecutive
colors have even sum. A block with $`d_i=0`$ has color sum
$`g_p(s_i)`$ and one with $`d_i=1`$ has sum $`g_p(s_i-1)`$.
Their difference is $`1+p+i`$ modulo two. Expanding gives $`Q`$.

## Two kinds of swaps

Write $`[u,v]`$ for the two by two determinant of types over
$`\mathbb F_2`$. Consider two **consecutive occurrences** of
one family, at slots $`i<j`$. There may be other families in
between. For types $`u=(a,d),v=(b,e)`$ at these two positions
the change of $`Q`$ on exchange is

```math
(a+b)(g_p(i)+g_p(j))+(ad+be)(i+j)
+[u,v]+\sum_{i<k<j}[u+v,(a_k,d_k)].
```

This follows by subtracting the two polynomials. All terms
involving a position outside the closed interval cancel.

**Three types.** If a family contains three distinct types it can
always change the bit. Hold all other families fixed. For one
pair of consecutive occurrences, sum the displayed change over
the three pairs drawn from types $`u,v,w`$. Only the determinants
of the endpoints survive, giving

```math
[u,v]+[v,w]+[w,u]=[u+v,u+w]=1.
```

The last two vectors are nonzero and distinct in dimension two.
One exchange therefore works after putting the chosen pair at
the two positions.

**Two types.** Suppose each family has at most two types. For
each family with two, call the sum of its types its direction.
If two such families have different directions, with occurrences
in alternating order, the bit can always be changed. In fact one
can choose consecutive occurrences of the first family with a
position of the second inside and another outside. Put unlike
types at each pair. Exchanging the second pair changes the effect
of exchanging the first by the determinant of their directions,
which is one.

**Exact test.** If neither rule applies, fix any starting order.
For each pair of consecutive occurrences of a family with two
types, place its two types there and test their exchange. Keep
the order in all other families fixed. If no exchange changes
the bit, it is constant over all the allowed permutations.

Indeed the interior sum then cannot change. A family wholly
inside contributes the sum over all its members. A family with
members inside and outside has only one type or the same direction
as the exchanging family, so either type contributes the same
determinant. Finally, transpositions of consecutive occurrences
generate all permutations within each family. This proves the
test, including its negative conclusion.

## Consecutive rounds

For a complete tree with odd sizes of the nonleaf levels,
divide the construction into rounds. Start at the children
of the root. Stop each round at the first level with an even
count or at the last level of parents, whichever comes first.
Choose the order for this round by the preceding rules and make
the transition to the next level. Its sibling slots start the
next round.

For example, a sufficient hypothesis for the whole tree is
that at the end of each round the marks are constant, or that
some starting subtree has both marks, or that some starting
family has three types. The first round always succeeds. The
rules also allow the crossing test and the individual exchanges.
The test is exact **within a round**, given its starting slots
and the consecutive placements. Choosing among different successful
orders may matter for later rounds.

## Checks and source

```sh
uv run scripts/labeling-conjectures/check_odd_levels.py
```

The [constructor][code] uses the polynomial and the swaps. It
compares the test to direct permutations on short lists and
checks the labels and lengths on examples of several heights.

1. Matt Superdock, [New graceful diameter-6 trees by transfers,
   Theorem 4][super], arXiv:1402.6570 (2014).

[rule]: graceful-levels.md#labels-across-levels
[last]: graceful-slot-terminal.md
[ends]: graceful-levels.md#a-choice-of-two-ends
[gap]: graceful-gaps.md#which-gaps-work
[cat]: graceful-caterpillars.md#stripping-a-caterpillar
[code]: ../scripts/labeling-conjectures/check_odd_levels.py
[super]: https://arxiv.org/pdf/1402.6570#page=5
