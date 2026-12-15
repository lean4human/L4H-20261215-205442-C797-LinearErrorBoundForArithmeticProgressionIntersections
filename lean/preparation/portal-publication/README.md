# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Szabó’s linear error question for arithmetic progression intersections in Erdős Problem 272

## Original statement

    For a positive integer $n$, let $N_1(n)$ be the maximum size of a family of distinct subsets of $\{1,\ldots,n\}$ in which the intersection of any two distinct members is a nonempty arithmetic progression. Is it true that $N_1(n)\le n^2/2+O(n)$ as $n\to\infty$? Equivalently, do there exist a real constant $C\ge 0$ and a positive integer $n_0$ such that
    $$
    N_1(n)\le \frac{n^2}{2}+Cn
    $$
    for every integer $n\ge n_0$?

## Source or original work

    Tibor Szabó, Intersection properties of subsets of integers, European Journal of Combinatorics 20 (1999), pp. 429–444. Author PDF, Section 6, p. 22.

## Definitions and assumptions

    The ground set is $\{1,\ldots,n\}$, where $n$ is a positive integer. The members are arbitrary subsets of this ground set. For distinct members $A$ and $B$, their intersection has the form $\{a+jd:0\le j<\ell\}$ for integers $a,d,\ell$ with $d\ge 1$ and $\ell\ge 1$. In particular, a singleton counts as an arithmetic progression.
