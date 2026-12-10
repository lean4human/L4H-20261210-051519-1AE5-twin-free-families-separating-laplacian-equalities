# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Alfuraidan–Khan–Sauras-Altuzarra Problem 30 on Laplacian equalities in twin-free graphs

## Original statement

    Does there exist a sequence $(G_i)_{i\in\mathbb{N}}$ of pairwise nonisomorphic finite, simple, connected, twin-free graphs such that for every $i$ exactly one of $\operatorname{mm}_L(G_i)=\dim(G_i)$ and $\operatorname{mm}_Q(G_i)=\dim(G_i)$ holds?

## Source or original work

    Monther R. Alfuraidan, Suliman Khan and Lorenzo Sauras-Altuzarra, Metric dimension and maximum eigenvalue multiplicity of graph Laplacians, arXiv:2610.26875v1, 6 October 2026. §9, Problem 30, p. 27.

## Definitions and assumptions

    Write $A(G)$ for the adjacency matrix and $D(G)$ for the diagonal degree matrix. The Laplacian is $L(G)=D(G)-A(G)$ and the signless Laplacian is $Q(G)=D(G)+A(G)$. For $X\in\{L,Q\}$, let $\operatorname{mm}_X(G)$ be the maximum dimension of a real eigenspace of $X(G)$.
    
    The metric dimension $\dim(G)$ is the minimum size of a vertex set $S$ for which the vectors $(d_G(v,s))_{s\in S}$ are distinct for distinct vertices $v$, with $d_G$ the shortest-path distance. Writing $N(u)$ for the open neighborhood of $u$, twin-freeness requires $N(u)\setminus\{v\}\ne N(v)\setminus\{u\}$ for each pair of distinct vertices $u,v$.
