# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cycle-system existence for the graph drawn in Figure 7 of Corry et al.

## Original statement

    Let $G$ be the simple graph drawn in Figure 7, with center $0$ and outer vertices $1,2,3,4,5,6$ in clockwise order from the leftmost vertex. Distinct vertices are adjacent except for the pairs $\{1,4\}$, $\{2,5\}$, and $\{3,6\}$. Thus $G$ is $K_{1,2,2,2}$, the cone over the octahedral graph. There exists a set $\mathcal C$ of $12$ cycles of the graphic matroid of $G$ such that for every nonempty subfamily $\mathcal S\subseteq\mathcal C$, the edges occurring in exactly one member of $\mathcal S$ contain a circuit of that matroid.

## Source or original work

    Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson, and Lixing Yi. Cycle Systems, Coparking Functions, and h-Vectors of Matroids. arXiv:2509.11460v1, 14 September 2025. DOI 10.48550/arXiv.2509.11460. Appendix, “Seven-vertex graphs,” Figure 7 and its caption, printed and PDF p. 25. The target uses the simple graph in the drawing. Definitions 3.1 and 3.3 and the cone construction in §3.1(3) appear on pp. 7–9. The drawing gives 18 edges, corank 12 and 459 circuits. The preceding paragraph reports corank 10 and 223 circuits for a census example, which would have 16 edges. The seven-vertex census on pp. 25–26 is a separate scope.

## Definitions and assumptions

    A circuit is the edge set of a simple cycle in $G$. A cycle of the graphic matroid is a union of circuits. The unique union of a subfamily $\mathcal S$ is $\{e: \text{exactly one } A\in\mathcal S \text{ contains } e\}$. Since $G$ is connected and has $18$ edges and $7$ vertices, the graphic matroid has corank $18-7+1=12$.
