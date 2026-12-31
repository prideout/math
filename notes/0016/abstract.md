A gracefully labeled tree of order $`N + 1`$ is a spanning tree on the vertex
set $`\{0, 1, \ldots, N\}`$ that uses each edge length
$`|i - j| \in \{1, \ldots, N\}`$ exactly once. A slide replaces one edge by
another of the same length so that the resulting graph remains a tree; the slide
graph $`\mathcal{S}_N`$ records all gracefully labeled trees on
$`\{0, \ldots, N\}`$ across all isomorphism types, with adjacencies given by
single slides. Kotzig's graceful sliding conjecture asserts that
$`\mathcal{S}_N`$ is connected for every $`N \ge 1`$. We introduce the
conjecture and its prerequisites—graceful labelings, arc-diagram
representations, edge position vectors, and the cut criterion characterizing
legal slides—and illustrate them on small examples, including the complete slide
graph on four vertices. We also present the Consecutive Spokes Theorem, which
asserts that any gracefully labeled tree containing a fixed constant number of
consecutive spokes at one end of the interval—independent of $`N`$ and with no
degree restrictions on their outer endpoints—can be transformed into the star by
a finite sequence of slides, provided the initial spokes are allowed to move
temporarily along the way. We outline its proof, which is formalized in Lean 4.
