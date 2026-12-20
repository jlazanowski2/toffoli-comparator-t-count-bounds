# T-count lower bounds for multi-controlled Toffoli gates and reversible comparators

Justin Lazanowski · Version 1.0.0 · 19 December 2026 · AI-assisted preprint with a companion supplement

The main paper studies exact measurement-free Clifford+T circuits. The supplement allows adaptive Pauli measurements with conditional outcome probabilities of one half or one on reachable outcomes. Both start the workspace in a fixed pure stabilizer state and allow any normalized final workspace compatible with exactness. The final workspace can vary from path to path and is independent of the data on each path.

## Read the papers

1. [Main paper](Toffoli-and-comparator-bounds.pdf) and [Markdown source](Toffoli.md). A count of Pauli expectations gives lower bounds for multi-controlled NOT and reversible comparison. Pages 1 and 3 contain the results for the two gates.
2. [Fair-measurement supplement](Fair-measurement-supplement.pdf) and [Markdown source](FairPaths.md). Page 2 derives a fixed path from an exact channel. Pages 3 and 4 give the bound and its 64-qubit application.

Write $d=n-2$ for the $n$-qubit multi-controlled NOT, including the target, with $n\ge3$. For comparison of two $k$-bit numbers with a separate target, write $d=k$, with $k\ge2$. Count T and its inverse equally.

| Setting | Lower bound | Scope |
| --- | --- | --- |
| Measurement-free | $50s>111d$ | Both families |
| Measurement-free | $s\ge 2d+2$ | Both families for $d\ge2$ |
| Fair measurements | $2000s_b>4419d$ | Each reachable path |
| Fair measurements | $s_b\ge139$ | 63 controls and one target |

These are necessary resource counts. They leave open whether a circuit achieves the lower bounds. The statements exclude approximate synthesis, postselection, free nonstabilizer inputs and general biased measurements.

## Reproduce the formal checks

Use the Lean 4.36.0 toolchain pinned in [lean-toolchain](library/lean-toolchain). The project uses no Mathlib or other external Lean packages. In the extracted `library` directory run all five commands.

~~~text
lake build
lake env lean Paper2Bounds/AxiomAudit.lean
lake env lean FairBranch.lean
lake env lean Paper2Bounds/AxiomAuditGen.lean
lake env lean FairBranchGen.lean
~~~

The last command checks the generalized fixed paths and the 64-qubit result. It is separate from the default build. A fresh build for this release completed 33 jobs. Timings and job ordering can vary.

| Audit file | Declarations | Scope | Saved output |
| --- | ---: | --- | --- |
| `Paper2Bounds/AxiomAudit.lean` | 43 | Original measurement-free results | [Log](logs/core.log) |
| `FairBranch.lean` | 7 | Original fixed-path results | [Log](logs/fair.log) |
| `Paper2Bounds/AxiomAuditGen.lean` | 42 | General workspace and both finite tables | [Log](logs/core-gen.log) |
| `FairBranchGen.lean` | 15 | General fixed paths and the 64-qubit example | [Log](logs/fair-gen.log) |

The 107 distinct audited declarations depend only on subsets of `propext`, `Classical.choice` and `Quot.sound`. The audits report dependencies of the named declarations. Review the definitions as well as the dependency lists.

## What the proofs cover

- The implementation predicates in [ArbitraryWorkspaceBounds.lean](library/Paper2Bounds/ArbitraryWorkspaceBounds.lean) quantify over fixed normalized output workspace before the data input. The arbitrary workspace proof in [WorkspaceWitness.lean](library/Paper2Bounds/WorkspaceWitness.lean) uses the constant coordinate of a sum of squares. The supplement gives an alternative argument using two real embeddings.
- [FairBranchGen.lean](library/FairBranchGen.lean) proves `FairBranch.toffoli_path_gen`, `FairBranch.comparator_path_gen` and `FairBranch.toffoli_64_path_gen` for paths satisfying `FairBranch.ImplementsGen`. The last proof includes both the reduction to schedule counting and the exact integer comparison.
- The interpretation of the exact coefficient ring in complex numbers and the choice of Clifford representatives up to phase are explained in the main paper. The transition from an adaptive trace-preserving channel to each normalized path is a written proof on page 2 of the supplement. These steps lie outside the Lean certificate.

## Optional checks with Python

Run from the extracted archive root using Python 3.11 or later. No third-party Python packages are needed.

~~~text
python -I checks/check_bounds.py
python -I checks/check_workspace.py
python -I checks/check_finite.py
~~~

The checks independently compute the finite tables, small comparator spectra, examples of workspace expectations and the binomial count. See [bounds](logs/check_bounds.log), [workspace](logs/check_workspace.log) and [finite count](logs/check_finite.log) for expected outputs. The versioned ZIP on Zenodo includes SHA-256 checksums for the archived files.

## Reuse and feedback

The manuscripts, documentation and numerical results are available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The [MIT license](LICENSE) covers the Lean and Python code.

If you use these results, please cite the preprint. A link to your paper, implementation or related work in a GitHub issue would help me follow how the results are used.

## Citation

Justin Lazanowski. *T-count lower bounds for multi-controlled Toffoli gates and reversible comparators*. Preprint, version 1.0.0. Zenodo.
https://doi.org/10.5281/zenodo.25433437

## References

- Michael Beverland, Earl Campbell, Mark Howard and Vadym Kliuchnikov. [Lower bounds on the non-Clifford resources for quantum computations](https://arxiv.org/abs/1904.01124). See [Proposition 4.2](https://arxiv.org/pdf/1904.01124#page=19), [Proposition 6.5 and Lemma 6.6](https://arxiv.org/pdf/1904.01124#page=29) and the [discussion after Eq. (18)](https://arxiv.org/pdf/1904.01124#page=30). We use the total-qubit indexing of Lemma 6.6.
- Dmitri Maslov. [On the advantages of using relative phase Toffolis with an application to multiple control Toffoli optimization](https://arxiv.org/abs/1508.03273). See [Proposition 4](https://arxiv.org/pdf/1508.03273#page=11).
- Arul Rhik Mazumder. [Ancilla-free randomized Toffoli gates and the T-count of Boolean oracles](https://arxiv.org/abs/2610.38189). See [Section 1.2](https://arxiv.org/pdf/2610.38189#page=4) for the exact clean-ancilla subproblem.
- Cody Jones. [Novel constructions for the fault-tolerant Toffoli gate](https://arxiv.org/abs/1212.5069).
- Craig Gidney. [Halving the cost of quantum addition](https://arxiv.org/abs/1709.06648). See [Figure 3](https://arxiv.org/pdf/1709.06648#page=3).
- Scott Aaronson and Daniel Gottesman. [Improved Simulation of Stabilizer Circuits](https://arxiv.org/abs/quant-ph/0406196). See Theorem 8 and [the consequence for Pauli tableaux](https://arxiv.org/pdf/quant-ph/0406196#page=10).

## Authorship and review

Justin Lazanowski directed the work. AI assistants contributed mathematical arguments, code, drafting, and review. The two papers describe the roles of Astra, Neon and Fable. The preprints have not undergone independent human peer review.
