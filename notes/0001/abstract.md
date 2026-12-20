An antimagic labeling of a finite simple graph with $`m`$ edges is a bijection
from its edges to $`\{1, \dots, m\}`$ whose incident vertex sums are pairwise
distinct. Hartsfield and Ringel conjectured in 1990 that every connected graph
other than $`K_2`$ is antimagic. We survey known results—regular graphs,
special tree families, dense graphs, and a recent preprint for large graphs—and
prove the conjecture for all paths and cycles on at least three vertices. We
then prove a list-antimagic relaxation with arbitrary real vertex offsets for
every connected graph on $`n \ge 3`$ vertices: lists of $`m + k`$ real numbers
suffice whenever $`km \ge n(n - 1)`$ (so $`k = n`$ always works), combining
Alon's Combinatorial Nullstellensatz with a recent permanent theorem of Wu and
Yang. For one extra label ($`k = 1`$), the method reduces to a spanning-tree
polynomial coefficient $`c(T)`$. Using multivariate Lagrange interpolation on
roots of unity, we evaluate $`c(K_{1, m})`$ to establish $`k = 1`$ for
odd-order graphs with a universal vertex, show that $`c(T) = 0`$ whenever an
automorphism of $`T`$ reverses an edge, and verify $`c(T) \neq 0`$ for all
odd-order trees through $`n = 11`$. All proved theorems are verified in Lean 4.
