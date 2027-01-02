# The four-residue test for simultaneous placements

- [The theorem](#the-theorem)
- [One pending request](#one-pending-request)
- [How to choose a move](#how-to-choose-a-move)
- [The three placement problems](#the-three-placement-problems)
- [Passing to a single missing child](#passing-to-a-single-missing-child)
- [Three insertion identities](#three-insertion-identities)
- [The finite calculation](#the-finite-calculation)
- [Scope](#scope)

## The theorem

Use the [simultaneous placement rule][slots] with **positive**
counts $`c_0,\ldots,c_{n-1}`$ prescribed in order.

**Theorem.** A repeatable assignment exists if and only if the
numbers of even counts in the four residue classes of positions
modulo four all have the same parity.

Recall the rule. Write $`\sum c_j=n+2R`$. We want two lists
$`H,L`$ of lengths $`n+R,R`$, giving the parent at each high and
low row. The child indices

```math
2y-H_y,\qquad 2t+1+L_t
```

must give $`[0,n+2R-1]`$ exactly once. Each parent index $`j`$
must occur $`c_j`$ times across the two lists. The row indices
start at zero. Necessity follows by [summing and counting
parities][par]. In particular the test forces $`R`$ to be an
integer. We prove sufficiency.

For example take 21 positions with counts 2 at $`0,10,14,20`$
and 1 elsewhere. There are two even counts in each of classes
0 and 2. The two pairs in the same class have overlapping
intervals. A direct concatenation of [two-position solutions][two]
would not suffice. We may also increase **any** of the counts
by any even number. An assignment can then change throughout.

Our proof is constructive. One unfilled request carries the
parity information across any distance. A short list of cases
permits the next move. We give the [finite table][table] and an
[independent checker and construction][script]. No check up to a
particular tree size is used for the theorem.

## One pending request

Begin with one request at every position, called the baseline.
Make a sorted list of **extra** requests, with $`c_j-1`$ copies
of $`j`$. It may have repetitions. Write $`\oplus`$ for bitwise
exclusive or of residues represented by two bits. The test says
exactly that this list has even length and the exclusive or of
all its residues is zero. Indeed the two bits count residues 1
and 3 together, and residues 2 and 3 together. The test is
unchanged by translating all positions.

A cursor marks the first baseline position still to be supplied.
By [concatenation][slots] a piece of width $`\#H-\#L`$ advances
the cursor by its width. Its parent indices are relative to the
cursor on entry. They can be outside its own width. A single
baseline position uses $`H=(0)`$ with $`L`$ empty. We can serve
a pair of extra requests immediately before the cursor using
$`H=L=(-1)`$, or at the cursor using $`H=L=(0)`$. Neither piece
moves the cursor.

If there are no extras, supply the remaining baseline. Otherwise
advance through the first extra position, supplying just the
baseline. If already one past that position, do nothing. Serve
all pairs of extras there. If there is no extra left at this
position, start again.

This leaves a single extra request immediately before the cursor.
Translate it to 0, so the cursor is at 1. Call this the **pending
request**. We will construct a piece of width $`d`$ that consumes
several extra requests and either clears them or replaces them
by a single pending request at $`d`$. This can be the same
position again when $`d=0`$. The number of extras always drops.

## How to choose a move

Use a short word $`E`$ of positions already read from the list,
initially `0`. During a move the other possible words are

```text
012  014  022  025  033  056  066  077
02225  02233  02566  06669  06677
```

Each digit is one position. At every new word take out as many
pairs as possible at its last digit $`m`$. Record how many such
pairs must be included in the piece. This generalizes the
initial removal at 0. The digits at indices 2 and, if present,
4 are the possible positions of the recorded pairs.

Write $`s`$ for the exclusive or of the residues in $`E`$.
Read the next position $`b`$.

- If $`b\equiv s\pmod4`$, **close** the move. Take $`c=d=b`$.
- Otherwise read one further position $`c`$, possibly equal to
  $`b`$. If appending $`b,c`$ to $`E`$ gives a word in the table
  above, use that longer word and repeat the rule. This is
  possible only when $`b,c`$ are single digits.
- In all other cases take $`d`$ to be the largest integer at most
  $`c`$ with residue $`s\oplus(b\bmod4)\oplus(c\bmod4)`$.
  Here $`c-3\le d<c`$.

A position to read always exists. The word has odd size. If just
one request follows it after removing the pairs, that request
must close it. The resulting $`d`$ is nonnegative, as also follows
from the finite check below.

**The move to be proved.** Use one piece for the baseline
positions $`1,\ldots,d`$, plus $`E`$, the recorded pairs and the
following signed multiset, with $`[i]`$ denoting one copy of $`i`$.

```math
[b]+[c]-[d].
```

In a close this adds just $`b`$. Otherwise leave one request at
$`d`$. A subtraction can cancel an extra request instead of a
baseline position. The cursor advances to $`d+1`$ and no unread
position lies before $`d`$. The exclusive or and even length
conditions persist by the definition of $`d`$. This proves the
induction once we can supply the piece.

For the example at the start, the first move uses $`E=0`$,
$`b=10,c=14`$, and retains $`d=12`$. The extra at 14 is supplied
in advance. What remains is the pair at 12 and 20, which closes
in the next move.

## The three placement problems

Use $`g=c-b\ge0`$ as the second parameter. For a close use
a dash in place of $`g`$. All intervals in multisets below are
half open. The coordinates in row lists always start at zero.

**P. One extra parent.** For $`E=0`$ take the baseline up to but
excluding some $`q\ge1`$. Set $`w=d+1-q`$. Relative to this cut
the two required multisets, of parents and children, are

```math
[0,w)+[-q]+[b-q]+[c-q]-[d-q],\qquad [0,w+2).
```

Use one low row and $`w+1`$ high rows. A low parent $`j`$ takes
child $`j+1`$. A high parent $`j`$ at row $`y`$ takes $`2y-j`$,
as usual. We can insist on $`q\ge2`$ when $`b\ge8`$ and
$`q\ge6`$ when $`b\ge12`$.

**Short cases.** For a longer word with $`b<m+6`$ use $`q=1`$,
$`w=d`$ and take the full piece at once. In the parent multiset
above replace $`[-q]`$ by the entries $`i-1`$ for $`i`$ in $`E`$.
Use $`r=(|E|+1)/2`$ low rows, $`w+r`$ high rows and children
$`[0,w+2r)`$. The recorded pairs are handled by insertions.

**Longer gaps.** Suppose now $`E`$ has at least three digits and
$`b\ge m+6`$. For `022` or `066` take singles up to position
$`m`$ and serve all pairs there, including the two copies in
the word. Use P, since $`q\ge m`$ by the bounds just given.
The other words will use a variation of P.

**Z. One extra child.** Use parameters $`B,C,D`$ in place of
$`b,c,d`$, related to one another just as for $`E=0`$. We will
have $`B\ge8`$. Choose $`q\ge3`$, set $`w=D+1-q`$ and take

```math
[0,w)+[B-q]+[C-q]-[D-q],\qquad [0,w)+[-q-1].
```

Use one low row and $`w`$ high rows. The high rule is unchanged.
The low parent $`j`$ now takes child $`j-1`$. The following
calculation explains the change.

## Passing to a single missing child

The table `CAPS` in [the checker][script] gives 12 initial
pieces. There is one for each longer word other than `022` and
`066`, with two choices for `056` according as there is no
recorded pair or at least one. Write $`2r+1`$ for the total
number of requests in the word including its recorded pairs.

Each initial piece begins at the cursor 1. It supplies the
baseline at positions $`1,\ldots,m-1`$ and the $`2r+1`$ requests.
With $`m+r`$ high rows and $`r`$ low rows it uses the child slots

```math
[0,m+2r+1)\setminus\{A+2r\},
\qquad A\equiv s\pmod4,\qquad m-A\in\{2,3\}.
```

For example, with `012` and no recorded pairs, $`m=2`$,
$`r=1`$ and $`A=-1`$. The rows $`H=(0,-1,0), L=(1)`$ take
children $`0,3,4,2`$, leaving 1 open. Adding pairs by the
identity below moves the open position by two per pair.

Set $`B=b-A,C=c-A,D=d-A`$. Then $`B\ge8`$. These three parameters
obey the rule for $`E=0`$ because translating the four residues
$`A,b,c,d`$ preserves the test. Take the $`q`$ of Z and set
$`M=A+q\ge m`$. Supply any intervening baseline positions from
$`m`$ to $`M-1`$ with the next high rows in order. Each takes
the next child after the interval just used, leaving the hole
unfilled.

Subtract $`M-1`$ from the remaining parent indices relative to
the cursor 1, $`M+2r+1`$ from child slots and $`M+r`$ from high
row indices. This keeps the high rule unchanged. The hole becomes
$`-q-1`$, and the next low row, at index $`r`$, now takes
$`j-1`$ for parent $`j`$. The two multisets are exactly those
of Z. Undoing the shifts finishes the piece.

## Three insertion identities

We explain how the finite rows prove the moves for unbounded
parameters. All checks use the same multiset identity. Write
$`\tau_p`$ for translation by $`p`$. For signed multisets
$`U,I`$ check

```math
U+I=[0,p)+\tau_p U.
```

**Extra pairs.** Insert a parent $`j`$ after $`a`$ high and
$`t`$ low entries, once in each list. For the children take
$`p=2`$, let $`U`$ consist of the two prefixes' child slots
and take

```math
I=[2a-j]+[2t+1+j].
```

Both suffixes' children increase by two. The identity therefore
enlarges the whole child interval by two and, in an initial piece
with a hole, moves that hole by two. It applies repeatedly at
the same cuts since the original prefixes stay fixed.

**Increasing the gaps.** We insert four high rows after some
$`a`$ high rows. The old high suffix increases all parent and
child indices by 4. Their sum increases by 8 as required.

For the following two rules let $`F`$ be the pair of signed
multisets correcting the two ordinary intervals in the
[placement problems](#the-three-placement-problems), **excluding**
the three terms involving $`b,c,d`$ or $`B,C,D`$, and subtracting
the low entries on both sides. For example, in P with low
parent $`j`$ they are $`[-q]-[j]`$ and $`-[j+1]`$. Let $`P_a`$
denote the two high prefixes as multisets of parents and children.
Check the identity on both sides, with $`p=4`$ and $`I`$ given
by the four inserted rows. In particular if their parent list
is $`J`$, their children are $`2(a+i)-J_i`$ for $`0\le i<4`$.

1. **Increase $`g`$ by four.** This increases $`c,d`$ by four
   while keeping $`b,q`$ fixed. Add $`[b-q]`$ on the parent side
   of $`F`$ to get $`F'`$, using $`B`$ for Z. Check the identity
   with $`U=P_a-F'`$.
2. **Increase $`b`$ or $`B`$ by eight.** Use this only for P
   and Z. Increase $`q`$ by four and keep $`g`$ fixed. Require
   the negative entry $`-q`$ or $`-q-1`$ in the high prefix.
   Decrease it by four and increase its partner by four. Their
   row stays fixed. Add that partner, before the change, on
   its own side of $`F`$ to get $`F'`$. Check the identity with
   $`U=P_a-F'`$.

In both cases the part of the desired high multiset outside
$`F'`$ translates by four and gains $`[0,4)`$. Any changes to
$`F'`$ occur also in $`P_a`$. Subtracting the translated suffix
gives exactly the identity above. On repetition at the same
cut $`P_a-F'`$ is unchanged, proving that each rule works for
all repetitions.

The cuts for pairs are nondecreasing in both lists. The cut for
the first gap parameter $`b`$, if present, precedes or coincides
with that for $`g`$. So do all high cuts for pairs in a short
case. Apply the insertions from latest to earliest, starting
with $`g`$ when applicable. Earlier prefixes stay fixed.

## The finite calculation

[The table][table] gives the type P, Z or the word itself,
then $`b,g,q,H,L`$, then the two gap insertions in the order
$`b,g`$, then any cuts for pairs. A dash in the $`g`$ position
means a close. A gap insertion `a:J` gives the cut and its list
of four parents. A triple `j,a,t` gives the local parent and
cuts for a pair. For instance

```text
P 18 4 9 -9,2,3,0,4,5,9,7,8,6,10,9,13 1 1:2,3,0,5 7:6,9,8,7
```

uses the low parent 1. On increasing $`b`$ by eight, the high
parent $`-9`$ changes to $`-13`$ and the inserted parents
$`2,3,0,5`$ take child slots $`0,1,6,3`$.

These are all cases to check.

| Type | First parameter | Number of rows |
|---|---|---|
| P | $`1\le b\le23`$ | 141 |
| Z | $`8\le B\le23`$ | 100 |
| Short | $`m\le b\le m+5`$ | 459 |

Use only the closing row when required by the residues. Otherwise
use $`g=0,\ldots,7`$, except that $`g=0`$ is omitted in a short
case starting with $`b=m`$ since pairs there were removed.
Omit the cases that extend the word. In P these are the eight
three-digit words. In short cases they give the five longer
words. For Z always use the single-request rule.

Require an insertion for $`g`$ at values 4 through 7 and one for
the first parameter in P and Z at 16 through 23. The respective
four and eight consecutive values start all the progressions.
The recorded pairs have a cut for each required parent. In
the second initial piece for `056` the first pair is already
included.

Here is the verification procedure used by [the checker][script].

```text
Check equality of the table keys with the three ranges and rules.
For each key check the bounds on q and the list lengths.
Compute both child lists from the displayed row rules.
Check both multisets against the placement problem.
Check the required cuts, their order and the signed identities.
For each initial piece check the parent counts and the child hole.
Check its cuts for all recorded pairs.
```

All 700 rows and 12 initial pieces pass. This proves the
necessary moves and hence sufficiency. $`\square`$

```sh
uv run scripts/labeling-conjectures/check_slot_residues.py
```

## Scope

This is a condition on the permanent of the [slot matrix][slots].
It characterizes the coefficients for positive counts, with the
high and low parity rule imposed. The two-position proof uses much
smaller tables and gives a separate way to see that simultaneous
placements can go beyond grid walks. A missing parent, that is a
zero count, can prevent a placement even when the four parities
agree. The first high row for example forces an entry at 0.

The [level construction][levels] uses the residues of the children
obtained at one step to arrange the parent counts for the next.
It also gives a [case allowing a zero][zero] and a choice of
two ends for continuing a placement. With no level left to
follow, the [terminal test][last] needs only one parity, even
when the number of extras is odd.

[zero]: graceful-levels.md#a-choice-of-two-ends
[last]: graceful-slot-terminal.md
[levels]: graceful-levels.md
[slots]: graceful-slot-polynomials.md#the-two-sets-of-rows
[par]: graceful-slot-polynomials.md#parity-and-the-permanent
[two]: graceful-slot-polynomials.md#the-two-even-positions
[script]: ../scripts/labeling-conjectures/check_slot_residues.py
[table]: ../scripts/labeling-conjectures/slot_rows.txt
