# A lower-density bound for Murthy’s squarefree sequence

Let $a(j)$ be the least unused positive integer with $s_j+a(j)$ squarefree, where $s_j$ is the sum of earlier terms. Let $C(B)$ count integers in $[1,B]$ that occur anywhere. Write $c_j$ for the product over primes of $(1-j/p^2)$ and $\delta=c_1=6/\pi^2$.

## Public inputs and notation

Use the earlier bound $a(j)\le j/\delta+O(j^{2/3})$, the interval squarefree estimate, and its fixed-modulus version. In the latter version, for $s$ between fixed positive multiples of $B^2$, for a fixed product $Q$ of distinct prime squares and a fixed reduced-in-the-squarefree-sense residue $b$, meaning $p^2\nmid b$ for every $p$ dividing $Q$, the number of squarefree $m\in(s,s+B]$ with $m\equiv b\pmod Q$ is
$$
\frac{\delta}{\prod_{p\mid Q}(p^2-1)}B+O_Q(B^{2/3}).
$$
It follows directly from the Möbius identity by truncating at $D\asymp B^{2/3}$. For $d\le D$ and $(d,Q)=1$, the congruences in $m$ select one residue modulo $Qd^2$. Larger $d$, with $m=vd^2$, allow $v=O(B^{2/3})$, and each $v$ gives $O(1)$ choices of $d$ by the length of the interval for $\sqrt{m/v}$. If $(d,Q)>1$ and $b$ avoids zero modulo each $p^2\mid Q$, there is no solution. The implied error is uniform over the finitely many choices of $b$ at a fixed modulus. [Earlier growth and residue-count proof](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/issues/2#issuecomment-8199069479)

In the index window $B\le j<10B$, call a stage large when $a(j)>B$. Injectivity gives at least $8B$ large stages and at least $7B-1$ adjacent pairs of large stages. Their distinct increments belong to $(B,10B/\delta+O(B^{2/3})]$. The public proof uses this fact to obtain two adjacent large sums $u,v$ with squarefree difference, and hence $u\not\equiv v\pmod{p^2}$ for all primes $p$. For a large-stage sum $w$, write $G_w=\{k\in[1,B]:w+k\text{ squarefree}\}$. All elements of $G_w$ have been used by that stage. [Earlier construction of the sets $E_q$](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/issues/2#issuecomment-8199289143)

## All prime layers

The following bound strengthens the previous lower bound of approximately 0.934545
$$
\liminf_{B\to\infty}\frac{C(B)}B\ge
\frac52\delta-2c_2+\frac12c_3>0.9372,
\qquad c_3=\prod_p(1-3/p^2).
$$

Use one common prime cutoff $P$ and let $\mathcal P$ be the set of primes at most $P$. For each pair $q<r$ in $\mathcal P$, a large sum $w_{q,r}$ differs in its pair of residues modulo $q^2,r^2$ from each of the pairs for $u,v$. Otherwise all adjacent large increments lie in at most three classes modulo $q^2r^2$. Their number would be at most $3(10/\delta-1)B/(q^2r^2)+O_P(B^{2/3})<7B-1$ for all sufficiently large $B$, since $q^2r^2\ge36$. Assign the two prime squares to distinct old sums so that $w_{q,r}$ differs from its assigned old sum in each coordinate. Each old sum has a coordinate differing from $w_{q,r}$. If the only differing coordinate were the same for both, the old sums would agree at the other prime square, contrary to their squarefree difference.

For the new offset set indexed by $(q,r)$, require all of the following conditions.

- The offset $k$ blocks the assigned old sum modulo $q^2$ and the other assigned old sum modulo $r^2$.
- For every prime $p<q$, the offset avoids both old blocking classes $-u,-v\pmod{p^2}$.
- For each earlier $r'\in\mathcal P$ with $q<r'<r$, the offset avoids the blocking class modulo $(r')^2$ that was imposed on the set indexed by $(q,r')$.
- The sum $w_{q,r}+k$ is squarefree and $1\le k\le B$.

The offsets are attained by greediness at the large stage $w_{q,r}$. They block both old sums, so avoid $G_u\cup G_v$. The sets for different $q$ are disjoint because $q$ is the smallest prime at which $k$ blocks either old sum. At the same $q$, differing sets are disjoint by the exclusions for earlier $r'$. The layer $q=2$ recovers the public odd-prime construction.

Put $t_p=1/(p^2-1)$. At $q,r$ the two prescribed classes are compatible with squarefreeness at $w_{q,r}$. Each prime $p<q$ retains at least $p^2-3$ of the $p^2-1$ locally squarefree classes, and each excluded class for $q<r'<r$ loses at most one locally squarefree class. The residue count therefore bounds this set below by
$$
\delta B\,t_qt_r
\prod_{p<q}(1-2t_p)
\prod_{q<p<r}(1-t_p)-O_P(B^{2/3}),
$$
where the products here are over primes in $\mathcal P$. The same truncation bounds the old intersection $G_u\cap G_v$ above by $B\prod_{p\in\mathcal P}(1-2/p^2)+O_P(1)$, since the two old blocks are distinct at every prime square. The finite collection can vary with $B$, with uniform error for fixed $P$.

Write $A_P=\prod_{p\in\mathcal P}(1-2t_p)$ and $B_P=\prod_{p\in\mathcal P}(1-t_p)$. First summing over $r>q$ telescopes to $1-\prod_{p>q}(1-t_p)$. Next, $\sum_qt_q\prod_{p<q}(1-2t_p)=(1-A_P)/2$, whereas
$$
\sum_qt_q\prod_{p<q}(1-2t_p)\prod_{p>q}(1-t_p)=B_P-A_P.
$$
The latter is obtained by changing the factors of $B_P$ to those of $A_P$ from left to right. Thus the finite additional density is $\delta((1+A_P)/2-B_P)$. Pass first to $\liminf_{B\to\infty}$ and then to $P\to\infty$. These convergent products satisfy $A_P\to c_3/\delta$ and $B_P\to c_2/\delta$. Adding the limiting old union lower bound $2\delta-c_2$ proves the stronger formula.

For an exact strict lower bound, let $P_{i,L}=\prod_{p\le L}(1-i/p^2)$. Then $c_2\le P_{2,L}$ and $c_3\ge P_{3,L}(1-3/L)$. The latter follows from the finite-product inequality $\prod(1-u_i)\ge1-\sum u_i$ and $\sum_{n>L}n^{-2}\le1/L$. Using $\pi<355/113$, the script verifies at $L=5000$ that
$$
15\left(\frac{113}{355}\right)^2 - 2P_{2,L}
+\tfrac12(1-3/L)P_{3,L}>\frac{2343}{2500}=0.9372.
$$

Run the exact certificate with `python3 density_certificate.py`. The classification of residue sets and the passage to lower density are written arguments.
