# Murthy's squarefree partial-sum sequence

The range has lower asymptotic density strictly greater than **0.9372**. The proof adds disjoint families of previously used offsets to the pair of stages from the earlier density argument. The resulting bound is expressed in the Euler products for single, double and triple sets of prohibited residues. The accompanying Python certificate checks the strict decimal inequality in exact rational arithmetic. [Density proof](density-extension.md) · [Numerical certificate](density_certificate.py) · [Previous bound and argument](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/issues/2#issuecomment-8199289143)

A separate consequence of the greedy rule and the theorem on squarefree numbers in short intervals gives a bound on consecutive omissions. Every sufficiently large integer starting point $X$ has a term within distance $3X^{2/5-2/90935}$ to its right, at a sequence index below $2X$. The attached Lean module verifies the finite greedy transfer. The number-theoretic application uses the cited theorem in the written argument. [Gap proof](interval-analysis.md) · [Lean module](MurthyIntervals.lean)

The conjecture asks whether every positive integer occurs. These estimates leave it open. For replay, obtain the frozen target below as **Target.lean** and check SHA-256 **6e4900a412507d99296705c61f40e82394fa9db68f02daf532a9858b30120802**. Place the compiled Mathlib dependencies from revision 56a005855ea17e0b0958f73ec801ae140b0a1679 on LEAN_PATH and use Lean 4.35.0.

~~~sh
python3 density_certificate.py
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --trust=0 -DwarningAsError=true -o Target.olean Target.lean
lean --trust=0 -DwarningAsError=true -o MurthyIntervals.olean MurthyIntervals.lean
leanchecker MurthyIntervals
~~~

Amarnath Murthy proposed the original question. The larger-stage argument and growth bounds used here are credited at their points of use. The additional offset families, translated-interval argument and checks in this supplement were developed with Codex (GPT-6). The original contributions in this directory are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Frozen Lean target](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/blob/913ada566199b98feea7abdb2051357df86400d2/lean/targets/proposition/Target.lean) · [Fixed OEIS edition](https://oeis.org/A084693/internal?rev=13)
