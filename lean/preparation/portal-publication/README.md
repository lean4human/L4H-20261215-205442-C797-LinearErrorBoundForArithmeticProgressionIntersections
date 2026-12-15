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

## Source attribution

Authors: Tibor Szabó

Location: Intersection properties of subsets of integers, author PDF, Section 6, p. 22, question on the linear upper error term.

Szabó posed the linear upper-bound question and recorded a construction giving the matching quadratic lower bound up to a linear term. Jensen Kohlmeyer and Liam Kruer answered the question in Theorem 1.1 of their 2026 manuscript and supplied a complete Lean proof of the equivalent two-sided bound.

Previous manuscript commit: `bd0148b08b0a35037641769cf28a4678055116cc`

## 中文题名

Erdős 第 272 题中 Szabó 的等差数列交集线性余项问题

## 中文题面

对正整数 $n$，令 $N_1(n)$ 为由 $\{1,\ldots,n\}$ 的不同子集组成的集族的最大基数，其中任意两个不同成员的交集都是非空等差数列。当 $n\to\infty$ 时，是否有 $N_1(n)\le n^2/2+O(n)$？等价地，是否存在实常数 $C\ge 0$ 和正整数 $n_0$，使得对每个整数 $n\ge n_0$ 都有
$$
N_1(n)\le \frac{n^2}{2}+Cn\ ?
$$

## 中文假设

底集为 $\{1,\ldots,n\}$，其中 $n$ 是正整数。集族的成员可以是底集的任意子集。不同成员 $A$ 与 $B$ 的交集具有形式 $\{a+jd:0\le j<\ell\}$，其中 $a,d,\ell$ 是整数，满足 $d\ge 1$ 且 $\ell\ge 1$。单点集也算等差数列。

## 中文来源说明

Tibor Szabó，《整数子集的交集性质》，European Journal of Combinatorics 第 20 卷（1999），第 429–444 页。作者公开稿第 6 节，第 22 页。
