# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Same-parity theta graphs have identical Laplacian spectra

## Original statement

    The graph $\Theta_{a,b,c}$ consists of three paths of edge lengths $a,b,c$ with the same two terminals and disjoint interiors. Its edges are exactly the edges of those paths. For a graph $G$ with adjacency matrix $A$ and diagonal degree matrix $D$, write $L=D-A$ for its Laplacian and $Q=D+A$ for its signless Laplacian. Multiplicity means algebraic multiplicity, the order of a real root of $\det(zI-X)$ for the matrix $X$, extended by zero at real numbers outside the spectrum. Write $\operatorname{mm}_X(G)$ for the largest algebraic eigenvalue multiplicity of the matrix $X$ on $G$. The metric dimension $\dim G$ is the minimum size of a set of vertices whose shortest-path distances distinguish every pair of vertices. For integer lengths $2\le a\le b\le c$ that are all even or all odd, $G=\Theta_{a,b,c}$ is bipartite, meaning its vertices can be colored in two colors with different colors at the ends of every edge. There is such a coloring for which the diagonal matrix $S$, taking $+1$ on one color and $-1$ on the other, satisfies $SLS=Q$. In particular $L$ and $Q$ have the same characteristic polynomial and the same multiplicity at every real value. Hence $\operatorname{mm}_L(G)=\dim G$ if and only if $\operatorname{mm}_Q(G)=\dim G$.

## Source or original work

    The cited manuscript, version 3.

## Definitions and assumptions

    $2\le a\le b\le c$ and $a,b,c$ all have the same parity. Sorting gives a choice of path labels.
