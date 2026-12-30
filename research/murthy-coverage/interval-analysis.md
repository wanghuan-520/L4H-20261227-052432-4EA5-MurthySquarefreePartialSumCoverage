# Gaps in the range of Murthy's squarefree sequence

Let $a(n)$ denote the frozen zero-based sequence and $s_n$ its prefix sum. For every sufficiently large integer $X$, the interval
$$
[X,X+3X^{2/5-2/90935}]
$$
contains a term of the sequence. Its index can be taken strictly less than $2X$. Thus any block of consecutive omissions starting at $X$ has length $O(X^{2/5-2/90935})$. [Frozen target](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/blob/913ada566199b98feea7abdb2051357df86400d2/lean/targets/proposition/Target.lean) · [Original sequence](https://oeis.org/A084693/internal?rev=13)

## A finite-stage transfer

For each integer $B\ge0$, some $n\le B$ has $a(n)>B$. There are $B+1$ distinct positive choices at those indices and only $B$ positive integers at most $B$. At such a stage every positive $k\le B$ for which $s_n+k$ is squarefree occurred at a strictly earlier index. Otherwise $k$ would be admissible and contradict the leastness of $a(n)$. The attached Lean file verifies both steps and their translated interval consequence against the frozen target. It assumes only that for each $n\le B$ there is a squarefree integer in $[s_n+X,s_n+X+H]$, where $1\le X$ and $X+H\le B$.

## Short intervals

Use the published upper bound $s_n\le 2n(n+1)$. For $B=2X$, the starting point $Y=s_n+X$ of each required translated interval satisfies $X\le Y\le 8X^2+5X\le13X^2$. Put $\beta=1/5-1/90935$. Pandey's counting theorem with $\varepsilon=1/90935$ gives at least one squarefree integer in $[Y,Y+Y^\beta]$ for all sufficiently large $Y$. Its relative error tends to zero, so it is eventually smaller than the positive main-term coefficient $6/\pi^2$. The paper counts the integers in this closed interval. The cited Lean declaration was checked by inspection at its pinned revision. [Earlier Lean growth bound](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/issues/2#issuecomment-8189811018) · [Pandey, Theorem 1.1](https://arxiv.org/html/2608.06682v1#S1.Thmtheorem1) · [Pinned Lean counting declaration](https://github.com/mayankpandey9973/squarefree-explicit-formalized/blob/f0c7baf2d046503f49c8f220690ba1c91e42fe82/squarefree_lean/Squarefree/ExplicitBounds.lean#L765-L770)

Since $13^\beta<2$, take $H=\lceil 2X^{2\beta}\rceil$. Then $Y^\beta\le H\le3X^{2\beta}\le X$ for sufficiently large $X$. The finite transfer produces a term in $[X,X+H]$ at index $j<2X$. The analytic deduction uses Pandey's theorem as a cited input. The Lean replay in this package verifies the finite-stage transfer.
