# Doubling

- [Overview](#overview)
- [Graceful labelings by doubling](#graceful-labelings-by-doubling)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

A construction of graceful labelings by doubling the labels of a smaller core,
and the corresponding reduction of the slide problem. Some components
contain no doubled tree.

## Graceful labelings by doubling

The source's earlier project studied the existence of graceful labelings for
trees of maximum degree three. One reusable construction uses a graceful
core and places the remaining vertices as leaves. Double the labels of the
core. If it has $`\lceil n/2\rceil`$ vertices, its labels now occupy all the
even positions in $`[0,n-1]`$ and its edge lengths are all the even lengths.

If $`w_i`$ leaves are to be attached at the core label $`2i`$, make $`w_i`$
slots at that position. Assign the odd labels to the slots bijectively so
that the absolute differences are precisely the odd lengths. This exact
matching formulation retains the multiplicities $`w_i`$ and allows the
same matching to be used for every graceful core with the prescribed slots.
The source obtains a recursion for complete binary trees, yielding
graceful labelings with every internal vertex even. It uses a fixed pattern
of defects around the middle and a finite set of matching certificates
[[4, T20 and T24–T32]][ref].

With only [two parents](../graceful-leaf-extensions.md#two-parents) one
can find every feasible split in linear time. For general sets of missing
labels the [prescribed matching
problem](../graceful-leaf-extensions.md#one-interval-of-missing-labels)
can already be NP-complete on stars. That construction uses an interval
of missing labels and does not settle the case of the odd labels here.

The slide problem has a halving reduction using the same construction. In a
doubled tree on $`[0,N]`$, every edge of even length joins even labels, and
every odd label is a leaf. If the slide graph on the even labels, rescaled
by two, is connected, all doubled trees are in one slide component. The
source moves between the matchings by temporarily sliding one even edge onto
two odd labels, exchanging their odd lengths and restoring the even edge.
A strategy that never increases the number of even lengths on odd labels
has dead ends already at 10 vertices. [[5, Propositions 12.39–12.40]][ref]

Even unrestricted slides cannot reach a doubled tree in the
[component on 53 vertices](counterexample.md#other-obstructions).
Its edge of length 2 is always $`\{49,51\}`$.

Doubling can fail for a full unrooted binary tree, in which each nonleaf has
degree three. A 22-vertex example is obtained from a path on three
vertices by subdividing each path edge once, adding a leaf at each subdivision
vertex, and attaching a cherry for each unused incidence at an original path
vertex. Here a cherry consists of a new neighbor and its two leaf children.
The source independently rechecked the obstruction to doubling this tree.
It also records an infinite family extending the example [[7]][ref].
For another positive result on the earlier problem, the source has a separate
Lean formalization for subcubic lobsters, using a finite certificate for the
spine language [[8]][ref].

[ref]: references.md
