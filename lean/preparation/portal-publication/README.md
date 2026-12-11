# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Benfield–Lippard conjecture on the largest stable exception for power-of-two exponents

## Original statement

    For each integer exponent $m\ge 2$, let $B^m$ be the finite set of stable positive exception offsets defined below. Write $a_m=\max B^m$ and $b_m=|B^m|$. Benfield and Lippard conjecture that for every integer $k\ge 1$,
    $$
    a_{2^k}=2b_{2^k}-1.
    $$

## Source or original work

    Brennan Benfield and Oliver Lippard, Integers that are not the sum of positive powers, 2025 revision. Conjecture Ten dot One, Section Ten, subsection One, printed page ten.

## Definitions and assumptions

    For a positive integer $j$, define the set of positive offsets at length $j$ by
    $$
    E_{j,m}=\left\{s\in\mathbb Z_{>0}\ \middle|\ \nexists (x_1,\ldots,x_j)\in(\mathbb Z_{>0})^j,\quad j+s=\sum_{i=1}^{j}x_i^m\right\}.
    $$
    The bases may repeat. The set $B^m$ is the full eventual value of $E_{j,m}$. For each exponent $m\ge 2$, there is a positive integer $J_m$ such that $E_{j,m}=B^m$ for every $j\ge J_m$. The offset $1$ lies in $B^m$, since a sum of exactly $j$ positive $m$-th powers either equals $j$ or is at least $j+2^m-1$.
