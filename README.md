# The power of PPT in Bose-symmetric extensions

Julius A. Zeiss · [Read the paper (PDF)](the-power-of-ppt-in-bose-symmetric-extensions.pdf)

The paper studies how far a quantum state with a Bose-symmetric extension can be, in trace norm, from the set of separable states. The accompanying Lean 4 code formalizes convergence bounds with and without positive partial transpose (PPT) constraints.

For fixed bipartite dimensions admitting PPT entanglement, the worst-case distance is of order $1/(a^2 b^2)$, where $a$ and $b$ are the two copy counts. One balanced partial transpose suffices for the upper bound. The matching lower bound holds even when the extension must be PPT across every cut. For multipartite full separability, the upper bound depends on the two smallest copy counts.

## Build and verify

Install [elan](https://github.com/leanprover/elan), clone this repository, and run these commands from its root. The `lean-toolchain` file selects Lean 4.28.0, and the Lake manifest pins Mathlib and its dependencies.

```sh
lake exe cache get
lake build
lake env lean Verification.lean
```

The final command checks the declarations listed in the coverage manifest against their Lean types and audits the dependencies of every project declaration, including private helpers. A successful run prints `AXIOM AUDIT PASSED`. The audit rejects `sorryAx` and permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Proofs and assumptions

| Result | Lean declaration |
| --- | --- |
| Bipartite PPT upper and lower bounds | `PPTBose.thm_main_upper`, `PPTBose.thm_main_lower` |
| Sharp one-sided rate | `PPTBose.cor_one_sided_of_nop` |
| Reduction from one PPT cut to all cuts at smaller copy counts | `PPTBose.prop_reduction` |
| Lower bound for PPT across the Alice–Bob bipartition alone | `PPTBose.prop_bipartition` |
| Multipartite symmetric and PPT bounds | `PPTBose.thm_multipartite_sym_upper`, `PPTBose.thm_multipartite_sym_lower`, `PPTBose.thm_multipartite_ppt_upper`, `PPTBose.thm_multipartite_ppt_lower` |

Nine literature results enter as explicit hypotheses. The bipartite upper bound uses the one-sided estimate of Navascués, Owari and Plenio and the cubic sum-of-squares lemma of Zhao and Gan. The lower bound uses Fawzi’s two non-sum-of-squares results. Conjecture 7 on two-sided permutation-invariant extensions is recorded as an open proposition. The [literature declarations](PPTBose/Literature.lean) and [coverage manifest](manuscript_coverage.json) give the precise assumptions for each result.

The [main results](PPTBose/MainResults.lean) use the definitions of [bipartite states and extensions](PPTBose/States.lean) and [multipartite extensions](PPTBose/Multipartite.lean). The [upper-bound lemmas](PPTBose/AppendixUpper.lean) develop the moment-functional argument. The [lower-bound lemmas](PPTBose/AppendixLower.lean) develop the sum-of-squares and approximation arguments.
