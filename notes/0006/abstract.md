Ringel conjectured in 1963 that for every tree $`T`$ with $`n`$ edges, the edge
set of the complete graph $`K_{2n+1}`$ can be partitioned into $`2n+1`$ copies
of $`T`$. We give a proof for all sufficiently large $`n`$, a theorem of
Montgomery, Pokrovskiy, and Sudakov, following the strategy of their paper. If
the vertices of $`K_{2n+1}`$ are the integers modulo $`2n+1`$, and each edge is
colored by the cyclic distance between its ends, then it is enough to find a
rainbow copy of $`T`$, since its translates form the required partition. Trees
that become small when the leaves at vertices with many leaves are deleted are
embedded deterministically. Every other large tree has linearly many leaves with
distinct parents, or linearly many disjoint long paths whose vertices have
degree $`2`$. We remove these, embed the remaining forest at random, and restore
almost all of the removed parts with nearly perfect matchings in hypergraphs. An
absorbing structure then completes the embedding, so that every color is used
exactly once. The statement of the theorem and the reduction to rainbow copies
are formalized in Lean 4.
