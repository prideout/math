# Unknot detection through eight braid generator powers

- [The result](#the-result)
- [Six words suffice](#six-words-suffice)
- [The polynomial equations](#the-polynomial-equations)
- [Covering the solutions](#covering-the-solutions)
- [Recognizing whole families](#recognizing-whole-families)
- [The calculation](#the-calculation)
- [References](#references)

## The result

**Theorem (computer-assisted).** Suppose a knot $`K`$ is the closure of
a braid

```math
\sigma_{i_1}^{a_1}\cdots\sigma_{i_s}^{a_s},\qquad
s\le8,\qquad a_j\in\mathbb Z.
```

If $`V_K(t)=1`$ then $`K`$ is the unknot. Here $`\sigma_i`$ is a positive
crossing of strands $`i,i+1`$. There is no bound on the exponents or
the number of strands.

For example, the following family on four strands consists entirely
of unknots, for arbitrary integers $`x,y,z`$.

```math
\sigma_1\sigma_2\sigma_1^x\sigma_2^y
\sigma_3\sigma_2^{-z}\sigma_3^z\sigma_2^{-x-y}.
```

The calculation finds this family by solving the Jones equation
first. It then explains the unknottedness by finding annuli between
pairs of twist circles. In the even case, number the slots from one.
Combine slots 3 and 4, then 4 and 8, then 6 and 7. This leaves
$`\sigma_1\sigma_2\sigma_3`$.

The general [finite test for twist regions](jones-twist-regions.md)
allows arbitrary templates. Here we use the braid structure to cut
down the list and prove triviality directly for whole families.

## Six words suffice

Use induction on the number of powers. Drop zero powers and combine
adjacent powers of the same generator, allowing cyclic permutation
and commutation of distant generators. A missing generator would
give at least two components. We can assume at least four strands by
[three-braid detection](jones-unknot-conjecture.md#approximating-the-unknot).

If $`\sigma_j`$ occurs in just one slot, rotate it to the beginning.
The remaining powers separate into two commuting words on strands
$`1,\ldots,j`$ and $`j+1,\ldots,n`$. The single exponent must be odd,
and the two words must each close to a knot, as seen on permutations.
The closure is the connected sum of these knots with the closure of
the single power on two strands. Indeed each word with its other
strands closed is a local knot on one of the two strands. The Jones
polynomial multiplies under connected sum. If the product is one,
each factor is a Laurent unit, hence one by $`V(1)=1`$ and $`V'(1)=0`$.
Induction applies.

Every generator now needs at least two slots, so $`n\le5`$. Write just
the indices of the slots. On four strands combine the commuting
outer powers in each cyclic gap between occurrences of `2`. Each gap
now contains `1`, `3` or `13`. Use cyclic permutation and the symmetry
interchanging `1` and `3`.

- Two gaps must both be `13`, giving `132132`.
- Three gaps need either four or five outer slots. With four there
  is one double gap and the two singletons are different. With five
  there are two double gaps. This gives `1321232` and `13213212`.
- Four gaps must be singletons, two of each kind. Their two cyclic
  orders give `12123232` and `12321232`.

On five strands each index occurs twice. Project the cyclic word onto
a neighboring pair $`j,j+1`$. If the letters do not alternate, cut so
both copies of $`j`$ precede both copies of $`j+1`$. Commute the indices
at most $`j`$ to the front. The two subbraids share just strand $`j+1`$
and their closure is a connected sum, again covered by induction.

Otherwise cut before a `1`. The projection to `1` and `2` is `1212`.
Move any initial letters of index at least three before the first `2`
around the cut to the end, commuting past `1`. The projection to `2`
and `3` is now `2323`. Do the same for `4` before the first `3`.
All neighboring projections now agree with `12341234`, so commutations
give that word. To see this, move the next required letter to the
front each time. Any obstruction would show up in a neighboring
projection.

## The polynomial equations

For a four-braid the [writhe bound][four] and mirroring reduce the
writhe $`w=\sum_i a_i`$ to $`1,3`$. For the five-braid we leave
$`w=2b`$ **unbounded** and split into the two parities of $`b`$.
In both cases eliminate $`a_s=w-\sum_{i<s}a_i`$.

Write $`t=x^2`$, $`q=-t`$ and $`d=x+x^{-1}`$. In the
[bracket convention](jones-unknot-conjecture.md#the-two-traces), $`E_i`$
joins the two strands at both ends, with loop value $`d`$. Thus
$`E_i^2=dE_i`$ and

```math
d(I-xE_i)^a=dI-E_i+q^a E_i.
```

The normalized Jones polynomial of a knot is $`x^w/d`$ times the
closure evaluation of the product of the unscaled powers. In fact
changing the bracket loop value from $`-d`$ to $`d`$ introduces one
minus sign per joining and the overall sign $`(-1)^{n-1}`$ cancelling
$`(-1)^w`$.

For a subset $`R`$ of slots let $`c(R)`$ be the number of circles
after using the joinings in $`R`$ and straight strands elsewhere,
including any circles formed before closure. Set

```math
p=\min_R(s-|R|+c(R)),\qquad h=s+1-p.
```

Expanding the product and removing $`d^p`$ gives the equation

```math
\sum_{S\subseteq\{1,\ldots,s\}} q^{\sum_{i\in S}a_i}
\sum_{R\supseteq S}(-1)^{|R|-|S|}
d^{s-|R|+c(R)-p}
=x^{-w}d^h. \qquad (1)
```

The exponents of $`d`$ on the left are even, since each change of
pairing changes the number of circles by one. Use
$`d^{2k}=(-q)^{-k}(1-q)^{2k}`$ and
$`x^{-w}d^h=(-q)^{-(w+h)/2}(1-q)^h`$. This explains the parity split
when $`b`$ is free. On four strands the script also removes a common
factor $`q^2-q+1`$ by exact division with remainder check.

## Covering the solutions

Let $`v`$ denote the independent integers, including $`b`$ on five
strands. Write (1) with all terms on the left as

```math
\sum_j c_j q^{e_j(v)}=0,\qquad e_j(v)=u_j\cdot v+k_j.
```

The following steps accelerate the finite partition into equal
exponents. They use integer arithmetic throughout.

1. **Residues.** Start with the parities giving a knot and, when
   applicable, the prescribed parity of $`b`$. Lift residues from
   modulus $`m`$ to $`2m`$ up to $`M=16`$ on four strands or $`M=32`$
   on five. For a lift $`v+m\epsilon`$ evaluate at an integer $`B`$
   modulo $`B^m+1`$. Negative powers are well defined. Each term at
   $`v`$ just gains the sign $`(-1)^{u_j\cdot\epsilon}`$, so a Walsh
   transform tests all lifts at once. A nonzero value rules out the
   entire class. The script uses a power of two $`B>2\sum_j|c_j|`$.
2. **Linear constraints.** In each surviving class group the terms
   by exponent modulo $`M`$. Every group must vanish separately, so
   both $`\sum c_j=0`$ and $`\sum c_j e_j(v)=0`$ are necessary within it.
   The second equation is a first derivative at one. The script adds
   the signed coefficients of these equations as digits in a base
   greater than twice the sum of their absolute values.
3. **Branching.** Substitute the linear constraints, multiplying all
   exponents by a common denominator, and combine identical terms
   within each group. In a nonempty group pick a term and branch by
   equating its exponent to each exponent with opposite coefficient
   sign. Each branch drops the dimension. Discard contradictions,
   equations forcing a zero power, and equations incompatible with
   the residue class. For example $`u\cdot v+k=0`$ requires that the
   left side at the representative be divisible by $`M\gcd(u)`$.
4. **Success.** Once all groups vanish identically, keep the entire
   affine space. Extra coincidences between groups do no harm.
   Remove duplicates and spaces contained in larger ones. The pivot
   coefficients in the resulting primitive echelon rows are all one,
   as checked by the script. The free variables therefore range over
   all integers. The script rechecks (1) by substitution and verifies
   the permutation and writhe conditions on every parity class.

This gives a cover of all solutions with nonzero powers. Some spaces
also contain points with a zero power. There is no bound on $`v`$ in
this procedure.

## Recognizing whole families

Fix one parity class of the free variables, writing them as
$`p+2z`$. Each exponent is now a fixed integer plus twice an integral
linear form $`L_i(z)`$. Put a crossing circle $`C_i`$ at each variable
slot, around the two parallel strands just before its fixed power.
These circles form an unlink. Each links the base knot twice, so
the augmented link is nonsplit with incompressible boundary.

**Annulus test.** If the preferred longitudes of two different circles
are conjugate in the augmented link group, the two variable twist
counts can be replaced by $`0,L_i+L_j`$ without changing the knot.

Indeed the conjugacy gives a nontrivial intersection of two peripheral
subgroups after a change of base paths. By [[1, Proposition 3.6]][ref],
both tori belong to the same Seifert piece of the JSJ decomposition,
and the intersection is generated by a regular fibre. There are at
least three boundary tori, excluding the exceptional manifolds in that
proposition. The longitudes are primitive, so each is the fibre slope.
An arc in the base between those boundaries avoiding exceptional points
lifts to an embedded annulus.

A full twist is filling along $`\mu_i+L_i\lambda_i`$ up to a common
choice of sign for all counts. Twisting along the annulus acts by
opposite Dehn twists on the two oriented boundary tori. Reversing
the orientation of a slope does not change its Dehn twist. Thus we
can transfer the entire count from one end to the other, adding the
counts. The other boundaries are fixed. Meridional filling deletes
the unused circle. This proves the test.

### Group calculations

Use Wirtinger meridians. At a positive crossing replace $`(x,y)`$ by
$`(xyx^{-1},x)`$, and at a negative one use $`(y,y^{-1}xy)`$.
At a crossing circle introduce a meridian $`t`$ and outgoing
meridians $`u,v`$ with

```math
u=txt^{-1},\qquad v=tyt^{-1},\qquad uv=xy.
```

Indeed the overpassing part of the circle conjugates both strands.
The return under them says that $`t`$ commutes with $`xy`$, the
boundary of the twice-punctured disk, which represents the preferred
longitude. Identify the bottom meridians with the top ones.

To prove conjugacies, freely and cyclically reduce words. Replace a
subword longer than half a cyclic relator by the inverse of its
complement, allowing either orientation. Whenever a generator occurs
just once in a relator, solve for it and substitute everywhere.
These operations preserve the group and the conjugacy classes being
compared. If two longitude words become cyclically identical, apply
the annulus test and start over with fewer circles.

In each case this removes every variable. The same operations on the
remaining knot group reduce it to a single generator. Thus the knot
is trivial, since the boundary torus of a nontrivial knot exterior
injects on fundamental groups by the loop theorem. No decision about
nonconjugacy or nontriviality is made from a failed simplification.

## The calculation

Run `uv run scripts/0005/check_braid_powers.py`. The
[driver][script] builds (1) and the group presentations.
The [linear solver][linear] and [group simplifier][groups] use only
the Python standard library. A word can be specified as an argument
to check just its two rows. A row lists the residue count, the numbers
of retained spaces of dimensions zero through three and the number
of parity classes certified. In the last two rows the case is
$`w/2\bmod 2`$ instead of $`w`$.

| Word | Case | Residues | Points | Lines | Planes | Dim. 3 | Checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `132132` | 1 | 3232 | 0 | 72 | 0 | 0 | 144 |
| `132132` | 3 | 900 | 0 | 8 | 0 | 0 | 16 |
| `1321232` | 1 | 34309 | 0 | 32 | 48 | 0 | 256 |
| `1321232` | 3 | 11775 | 0 | 0 | 16 | 0 | 64 |
| `13213212` | 1 | 255772 | 14 | 230 | 128 | 0 | 986 |
| `13213212` | 3 | 76016 | 0 | 70 | 24 | 0 | 236 |
| `12123232` | 1 | 548944 | 0 | 0 | 64 | 48 | 640 |
| `12123232` | 3 | 188400 | 0 | 0 | 0 | 16 | 128 |
| `12321232` | 1 | 350636 | 0 | 480 | 8 | 0 | 992 |
| `12321232` | 3 | 121692 | 0 | 88 | 8 | 0 | 208 |
| `12341234` | 0 | 251728 | 0 | 552 | 0 | 0 | 1104 |
| `12341234` | 1 | 251848 | 0 | 552 | 0 | 0 | 1104 |

This certifies all 5,878 classes and completes the induction.
$`\square`$

## References

1. Filippo Cerocchi, “On the peripheral subgroups of irreducible
   3-manifold groups and acylindrical splittings,”
   [arXiv:1705.06124v2, Proposition 3.6][cerocchi].

[ref]: #references
[four]: ../notes/0009/four-braid-reduction.md
[script]: ../scripts/0005/check_braid_powers.py
[linear]: ../scripts/0005/twist_lattices.py
[groups]: ../scripts/0005/twist_groups.py
[cerocchi]: https://arxiv.org/pdf/1705.06124v2#page=14
