# A Lean Proof of the Central Limit Theorem for the Height Function of Uniform Alternating Sign Matrices

**Alexey Bufetov and Evgeny Obukhov**

We prove a central limit theorem for the height function of a uniformly random alternating sign matrix. For any finite family of continuous test functions, the integrals of the centered height function against those functions converge jointly to a centered Gaussian vector, with convergence of second moments. A Dirichlet variational formula on the liquid region determines the limiting covariance. Equivalently, this is a theorem on global height fluctuations for the six-vertex model at the ice point with domain-wall boundary conditions.

## Lean proof

[Download or cite the archived Lean proof (Zenodo, version 1.0.0)](https://doi.org/10.5281/zenodo.25250888), published on 15 December 2026. The main formal theorem is `ASM.Paper.central_limit_theorem` in `ASMCLT/ComparatorSolution.lean`. The archive contains verification instructions in `ComparatorChallenges/README.md`.

This repository currently contains the announcement. The full article is in preparation.

## Related work

[The limit shape of uniform alternating sign matrices](https://arxiv.org/abs/2612.02173) establishes the law of large numbers for the same model. Its [Lean formalization](https://github.com/evgobmm/asm-limit-shape) is available separately.
