---
abstract: >-
  The 1-2-3 Theorem states that the edges of every finite simple graph with no
  connected component isomorphic to $K_2$ can be labeled with the numbers
  $1, 2, 3$ so that any two adjacent vertices have different sums of incident
  labels. It was conjectured by Karoński, Łuczak, and Thomason in 2004 and
  proved by Keusch in 2024. We state the theorem as a two-step adversarial game,
  illustrate its conditions with small examples, survey the progression to
  Keusch's proof, and note two related variants: total labelings from $\{1, 2\}$
  and list edge-weighting.
---

# The 1-2-3 Theorem

- [Introduction](#introduction)
- [History and related problems](#history-and-related-problems)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

Let $`G = (V, E)`$ be a finite simple graph with no connected component
isomorphic to $`K_2`$. For an edge labeling $`\ell : E \to \{1, 2, 3\}`$, write
$`s_\ell(v) = \sum_{e \ni v} \ell(e)`$ for the sum of the labels of the edges
incident to $`v`$.

**1-2-3 Theorem** (conjectured in [[1]][ref]; proved in [[2]][ref]). There is
an edge labeling $`\ell : E \to \{1, 2, 3\}`$ such that
$`s_\ell(u) \neq s_\ell(v)`$ for every edge $`uv \in E`$.

This can be viewed as a two-step game:

1. An adversary hands us *any* finite simple graph $`G`$ with no isolated edge
   (no connected component isomorphic to $`K_2`$)—as large, dense, or symmetric
   as they like.
2. After seeing $`G`$, we label each edge with $`1`$, $`2`$, or $`3`$ so that
   every two adjacent vertices end up with different sums of incident labels
   (non-adjacent vertices may tie).

The 1-2-3 Theorem says we can always win, no matter which valid graph the
adversary chooses. What makes this subtle is that we only control the edges:
unlike ordinary vertex coloring, changing a single edge label shifts the sums
at *both* of its endpoints at once.

Four small graphs illustrate the conditions in the theorem (Figure 1):

- **$`K_2`$ (why isolated edges are excluded).** Both endpoints are incident
  only to that single edge, so any label $`x \in \{1, 2, 3\}`$ gives both
  vertices the same sum $`x`$. (By contrast, an isolated vertex has no
  neighbors and imposes no constraint.)
- **$`K_3`$ (why two labels are not enough).** Each vertex sum equals the total
  of all three edge labels minus the opposite edge's label, so adjacent
  vertices have distinct sums only when all three edges receive distinct
  labels. Thus $`\{1, 2\}`$ fails, while labels $`1, 2, 3`$ give sums
  $`3, 4, 5`$.
- **$`C_4`$ (non-adjacent vertices may tie).** Labeling the edges $`1, 1, 2, 2`$
  in cyclic order gives vertex sums $`3, 2, 3, 4`$; the two vertices with sum
  $`3`$ are not adjacent.
- **$`K_4`$ (all sums distinct).** Even when every pair of vertices is
  adjacent, $`\{1, 2, 3\}`$ still yields four distinct sums: labeling the three
  edges at one vertex $`1`$ and the opposite triangle $`1, 2, 3`$ gives sums
  $`3, 4, 5, 6`$.

![K2 alongside valid 1-2-3 labelings of K3, C4, and K4](figure1.svg)

*Figure 1. Any label $`x`$ fails on $`K_2`$; valid $`\{1, 2, 3\}`$-labelings of
$`K_3`$, $`C_4`$, and $`K_4`$.*

## History and related problems

The 1-2-3 Conjecture was posed in [[1]][ref], showing that $`\{1, 2, 3\}`$
works for every $`3`$-colorable graph and asking whether even a fixed finite
set $`\{1, \dots, k\}`$ suffices for all graphs without $`K_2`$ components.
Over the next several years, successive breakthroughs established constant
bounds of $`k = 30`$, $`16`$, $`13`$, and finally $`5`$ (see the survey
[[3]][ref]). That bound of $`5`$ stood for over a decade until the full theorem
with $`k = 3`$ was proved in [[2]][ref].

Two closely related variants modify the rules of the game:

- **Total labelings (the 1-2 Conjecture [[3]][ref], [[4]][ref]).** If we may
  label both vertices and edges from $`\{1, 2\}`$, adding each vertex's own
  label to the sum of its incident edge labels, then two labels are conjectured
  to suffice for *every* finite simple graph, including $`K_2`$.
- **List edge-weighting [[3]][ref], [[5]][ref].** A harder game gives the
  adversary more power: besides choosing the graph $`G`$, the adversary assigns
  each edge $`e`$ its own list of three distinct real numbers, and we must
  choose each edge's label from its given list.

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

[ref]: #references

## Lean formalization

**Status:** Not formalized. There is no Lean formalization for this note yet.
