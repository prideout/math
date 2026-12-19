# The 1-2-3 Theorem

- [Introduction](#introduction)
- [References](#references)

## Introduction

Let $`G = (V, E)`$ be a finite simple graph with no connected component
isomorphic to $`K_2`$. The **1-2-3 Theorem** states that there is an edge
labeling $`\ell : E \to \{1, 2, 3\}`$ such that $`s_\ell(u) \neq s_\ell(v)`$ for
every edge $`uv \in E`$, where $`s_\ell(v) = \sum_{e \ni v} \ell(e)`$ is the sum
of the labels of the edges incident to $`v`$. Less formally: the labels
$`1, 2, 3`$ are enough to give every two adjacent vertices different sums. The
graph $`K_2`$ is excluded because its two vertices always have the same sum. The
statement was conjectured by Karoński, Łuczak, and Thomason (2004) and proved by
Keusch (2024).

## References

1. Michał Karoński, Tomasz Łuczak, and Andrew Thomason, "Edge weights and vertex
   colours," *Journal of Combinatorial Theory, Series B* **91**(1) (2004),
   151–157.
2. Ralph Keusch, "A solution to the 1-2-3 conjecture," *Journal of Combinatorial
   Theory, Series B* **166** (2024), 183–202.
3. Ben Seamone, "The 1-2-3 Conjecture and related problems: a survey," preprint
   (2012), [arXiv:1211.5122](https://arxiv.org/abs/1211.5122).
4. Daniel W. Cranston, Sogol Jahanbekam, and Douglas B. West, "The
   1,2,3-Conjecture and 1,2-Conjecture for sparse graphs," *Discussiones
   Mathematicae Graph Theory* **34**(4) (2014), 769–799.
5. Kecai Deng, "Regular graphs are universally 3-edge-weightable," preprint
   (2026), [arXiv:2602.06659](https://arxiv.org/abs/2602.06659).
