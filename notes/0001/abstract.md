An antimagic labeling of a finite simple graph with $`m`$ edges is a bijection
from its edges to $`\{1, \dots, m\}`$ such that the sums of the labels at the
vertices are pairwise distinct. Hartsfield and Ringel conjectured in 1990 that
every connected graph other than $`K_2`$ has such a labeling. We survey what is
known about this conjecture, including a recent preprint on graphs of large
order. We then prove a relaxation for every connected graph with $`n \ge 3`$
vertices: if $`km \ge n(n - 1)`$, then one can choose distinct labels from
arbitrary lists of $`m + k`$ real numbers such that the vertex sums are
distinct, even after adding a given number to each of them. In particular,
$`k = n`$ always suffices. The proof combines the Combinatorial Nullstellensatz
with a recent theorem of Wu and Yang on products of linear forms, and is
verified in Lean 4. For trees and $`k = 1`$, the method depends on a single
coefficient. We compute it for stars, show that it vanishes if an automorphism
reverses an edge, and report computations for all trees with at most $`11`$
vertices. Whether one or two extra labels always suffice remains open, and we
suggest a plan.
