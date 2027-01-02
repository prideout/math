# All second gaps after serving consecutive parents

- [The cut criterion](#the-cut-criterion)
- [Two lower bounds](#two-lower-bounds)
- [A permutation with small differences](#a-permutation-with-small-differences)
- [Placing the crossing edges](#placing-the-crossing-edges)
- [The shorter lengths](#the-shorter-lengths)
- [How far inward can we go](#how-far-inward-can-we-go)
- [Checks](#checks)

## The cut criterion

Start with the [distinct-parent construction][one]. The old gap
before label $`g`$ has crossing lengths $`[k,m]`$ in a graceful
order on $`[0,m]`$. We want to insert $`n=p+q>0`$ new leaves,
one at each of the following old parents, assuming they exist.

- On the left use $`g-k-d`$ for all $`d\in I_p`$.
- On the right use $`g+k-1+d`$ for all $`d\in I_q`$.

Here $`I_l=[0,l-1]`$. In particular when all old edges cross
($`k=1`$), we take the $`p,q`$ parents **nearest the cut**.
For a new place $`i\in I_n`$ the length minus $`k`$ is $`i+d`$
on the left and $`n-1-i+d`$ on the right. These numbers must
permute $`I_n`$. For the first insertion to work we need exactly

```math
D=p-q,\qquad w=\frac{n-D^2}{4}\in\mathbb Z_{\ge0}.
```

Assume this from now on. Can we keep a gap for **another insertion**
at a specified vertex? We give all possibilities within the new block,
including its endpoints. We may choose the first assignment afresh
for each option.

**Theorem.** Take $`0\le a\le q`$ and $`0\le b\le p`$. We want
$`a`$ right requests before the new cut and $`b`$ left requests after
it. Put

```math
h=p-b+a,\qquad c=n-a-b.
```

Then the cut is after $`h`$ places and its required threshold is
$`k+c`$. The new order can have exactly the lengths at least $`k+c`$
crossing this cut if and only if

```math
w\ \ge\ \max\left\{
ab,\quad \binom{b+1}{2}-Db-ab,\quad \binom{a+1}{2}+Da-ab
\right\},
```

with the additional condition $`w=0`$ if $`a=b=0`$.

The possible parents for the second insertion are those at distances
$`k+c`$ from the gap, one on each side when present. In particular
an **old right** parent must have offset $`h+c-n=p-2b`$, and an
**old left** parent must have offset $`c-h=q-2a`$. Either parent
can take any number of new leaves. These are separate options.
For example $`p=q=4`$ gives the following complete list.

| $`a`$ | $`b`$ | $`h`$ | $`c`$ | Left offset | Right offset |
|---|---|---|---|---|---|
| 0 | 1 | 3 | 7 | 4 | 2 |
| 1 | 0 | 5 | 7 | 2 | 4 |
| 1 | 1 | 4 | 6 | 2 | 2 |
| 1 | 2 | 3 | 5 | 2 | 0 |
| 2 | 1 | 5 | 5 | 0 | 2 |

For given old parents the offsets in this table refer throughout
to the **first** gap. If the resulting parent label is inside the
new block, use the actual distance instead.

## Two lower bounds

The $`a+b`$ crossing requests must supply the longest $`a+b`$ new
lengths. All old edges that crossed the original cut now have
length at least $`k+n`$. Those that missed it still have length
less than $`k`$. This proves the threshold assertion by the
[gap lemma][gap].

Write $`t=n-1-j`$ for a crossing edge with length number $`j`$.
Thus the crossing edges take $`t\in I_{a+b}`$ once each.
For a left crossing edge at $`i=h+\alpha`$ with offset $`d`$
write $`u=q-d`$. For a right one at $`i=h-1-\beta`$ write
$`v=p-d`$. The length rules give

```math
u=1+a-b+t+\alpha,\qquad v=1+b-a+t+\beta.
```

The $`b`$ values of $`\alpha`$ must be distinct and nonnegative,
and likewise the $`a`$ values of $`\beta`$. Define their excesses

```math
X=\sum\alpha-\binom b2,\qquad Y=\sum\beta-\binom a2.
```

Recall that $`w`$ counts pairs of places with a right request
before a left one. Each crossing right precedes each crossing left.
Within the prefix and suffix, the additional numbers of pairs are
exactly the excesses, so

```math
w=ab+X+Y.
```

This proves the first bound and the condition at $`a=b=0`$.
Every $`u`$ belongs to $`[1-D,q]`$, and every $`v`$ to
$`[1+D,p]`$. On the other hand the largest possible sum of the
$`b`$ indices $`t`$ for the left crossings is
$`ab+\binom b2`$. Substituting in the formulas above gives

```math
M_b:=\binom{b+1}2-Db\le\sum u\le 2ab+X\le w+ab.
```

Similarly $`M_a:=\binom{a+1}2+Da\le w+ab`$. These are the
other two bounds.

## A permutation with small differences

For $`s>0`$ let $`f_s`$ be the following permutation of $`I_s`$.

- For odd $`s`$, take $`f_s(i)=2i\bmod s`$.
- For even $`s`$, take $`f_s(i)=(2(i+1)\bmod(s+1))-1`$.

Write $`F_s(i)=f_s(i)-i`$. Splitting at the wrap shows that
the differences run from $`-\lfloor s/2\rfloor`$ to
$`\lfloor s/2\rfloor`$, skipping zero for even $`s`$.
The maximum occurs where the output of $`f_s`$ is $`s-1`$.
We will use this to move one place farther from the cut without
causing a collision. The same doubling permutation appears in the
[paired star construction][paired].

## Placing the crossing edges

For $`a=b=0`$, $`w=0`$ gives two consecutive blocks by the
[first theorem][one]. Otherwise reflect if necessary to arrange
$`b>0`$ and $`M_a\le ab`$. This is possible. If both counts are
positive and both bounds $`M_a,M_b`$ exceed $`ab`$, dividing by
$`a,b`$ respectively and adding gives $`a+b<2`$. If the remaining
row sizes $`p-b,q-a`$ are equal, then $`D=b-a`$ and both bounds
are at most $`ab`$. In this case choose $`b\ge a`$.

Give the right crossings $`t=i`$ for $`i\in I_a`$, and the left
crossings $`t=a+i`$ for $`i\in I_b`$. We will keep $`Y=0`$ and
put all the required excess $`w-ab`$ into $`X`$.

**Right crossings.** Use $`\beta_i=f_a(a-1-i)`$. Then

```math
v_i=b+F_a(a-1-i).
```

When $`a>0`$, the minimum is at least $`1+D`$ by $`M_a\le ab`$,
and the maximum is at most $`2ab`$. This fits in $`[1+D,p]`$
because

```math
p=2w+D(D+1)/2,\qquad q=2w+D(D-1)/2.
```

**Left crossings.** Start with one of the following assignments.

| Condition | $`\alpha_i`$ | $`u_i`$ |
|---|---|---|
| $`M_b\le2ab`$ | $`f_b(b-1-i)`$ | $`2a+F_b(b-1-i)`$ |
| $`M_b>2ab`$ | $`b-2a-D+F_b(i)`$ | $`1-D+f_b(i)`$ |

In the first row $`2a\ge(b+1)/2-D`$, so every $`u_i\ge1-D`$.
In the second row the reverse strict inequality ensures
$`\alpha_i\ge0`$. In each row the places and the offsets are distinct.
The excess $`X_0`$ of these starting places is respectively 0 and
$`M_b-2ab`$. The hypothesis is exactly what we need to make

```math
s=w-ab-X_0\ge0.
```

Increase the largest $`\alpha_i`$ and its accompanying $`u_i`$ by
$`s`$. That $`u_i`$ was also largest, so distinctness is preserved.
We now have $`X=w-ab`$.

We check the upper bound $`u_i\le q`$. In the first row with
$`a>0`$ the maximum is

```math
2a+\lfloor b/2\rfloor+s\le2ab+s\le2w\le q.
```

When $`a=0`$ in this row we have $`b\le2D-1`$. Thus the maximum
is at most $`D-1+w\le q`$ by the formula for $`q`$. In the second
row $`D\le b/2`$, giving $`b-D\le M_b`$. The maximum is at most
$`M_b+s=w+ab\le q`$.

This checks every parent offset. The places also fit, since
$`u\le q`$ in the formula for $`u`$ gives $`h+\alpha\le n-1`$.
Likewise $`v\le p`$ gives $`h-1-\beta\ge0`$.

## The shorter lengths

The other left requests get the remaining slots before the cut, and
the other right requests those after it, reflected in $`n-1`$.
The excess calculation gives the correct total sum for all lengths.
After removing the crossing lengths, the remaining four columns
therefore have total $`\binom c2`$. If $`p-b\ne q-a`$, the
[four-column theorem][wu] finishes the construction.

Suppose $`p-b=q-a=l`$. We may assume $`l>0`$. Now $`h=q`$,
$`c=2l`$, and we used the first row of the table with $`b\ge a`$.
For the left row to miss the top sum $`2l-1`$, its surviving
offset set must be the complement in $`I_{2l}`$ of the reflection
of its surviving slot set. This follows by cardinality, since all
entries belong to $`I_{2l}`$ by the excess bound in [the proof][wu].
The slots are below $`q`$, so **every** offset below
$`2l-q=q-2a`$ must have survived.

But a removed left offset is $`q-\max u_i`$, with
$`\max u_i=2a+\lfloor b/2\rfloor+s`$. This contradicts the
requirement unless $`b=1`$ and $`s=0`$. For $`a=0`$ this
would give $`p=1,q=0`$, with $`l=0`$. For $`a=1`$ we have
$`p=q=2`$, and the remaining left offset 1 pairs with slot 0
to supply the top sum. This proves sufficiency. $`\square`$

## How far inward can we go

Take $`p=q=r`$, with $`r`$ positive and even. An old right vertex
of offset $`r-2b`$ works for the next insertion exactly when
$`0\le b\le r`$ and

```math
\min_{a\in I_{b+1}}\max\left(ab,\binom{b+1}{2}-ab\right)
\le r/2.
```

For $`b>0`$, taking $`a>b`$ cannot improve on $`a=b`$.
For $`b=0`$ use $`a=1`$ to realize the offset $`r`$.
For $`b>0`$ the minimum is attained at an integer nearest to
$`(b+1)/4`$. It is between $`b(b+1)/4`$ and $`b(b+3)/4`$.
Thus the greatest possible $`b`$ is $`\sqrt{2r}+O(1)`$, assuming
the corresponding vertex exists.

For example with $`r=20`$, we can take $`b=5,a=1`$ and restore
arbitrarily many leaves at the old right parent of offset 10,
even though it has already received one. No $`b\ge6`$ works.
These restrictions apply only to insertion in the chosen block.

## Checks

[The script][check] implements the construction and enumerates all
cuts of direct assignments in small cases. The last step uses the
[four-column theorem][wu] of [Yusong Wu][source].

```sh
uv run scripts/labeling-conjectures/check_four_columns.py
```

[one]: graceful-distinct-parents.md#an-exact-test-in-one-gap
[gap]: graceful-gaps.md#which-gaps-work
[paired]: graceful-gaps.md#stars-on-the-far-side-of-the-gap
[wu]: graceful-distinct-parents.md#the-four-column-theorem
[source]: https://aixiv.online/html/2612.04430v1
[check]: ../scripts/labeling-conjectures/check_four_columns.py
