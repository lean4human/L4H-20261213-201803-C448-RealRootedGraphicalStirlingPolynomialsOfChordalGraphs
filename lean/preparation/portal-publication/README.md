# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Real-Rootedness of First-Kind Graphical Stirling Polynomials for Chordal Graphs

## Original statement

    Does the first-kind graphical cycle polynomial
    $$
    C(G,x)=\sum_{k=1}^{n}s(G,k)x^k
    $$
    have only real roots for every such graph $G$? Equivalently, for every $z\in\mathbb{C}$, does $C(G,z)=0$ imply $\operatorname{Im}(z)=0$?

## Source or original work

    Daniel Yaqubi and Madjid Mirzavaziri, On the Graphical r-Stirling Numbers of the First Kind for Specific Graph Families, arXiv preprint version one, Conjecture 6.2, page 24.

## Definitions and assumptions

    Let $G$ be a simple graph with labelled vertex set $[n]=\{1,\ldots,n\}$, where $n\ge 1$. Assume that $G$ is chordal. Thus every simple cycle of length at least four has an edge joining two nonconsecutive vertices of that cycle.
    
    For $1\le k\le n$, let $s(G,k)$ count the permutations $p$ of $[n]$ with exactly $k$ cycles, including fixed points, such that $v$ is adjacent to $p(v)$ whenever $p(v)\ne v$. An adjacent pair gives one two-cycle. For a longer cycle, cyclic rotations give the same order and opposite orientations count separately.
