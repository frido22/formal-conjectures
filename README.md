# An irreducible four-dimensional example for unitary-orbit amplification

There are two normal complex 4 × 4 matrices, each with four distinct eigenvalues, whose unitary-orbit distance is exactly 1 after every positive number of copies. At one copy, the only common reducing subspaces at an optimum are the zero subspace and the whole space. At $k$ copies, every matrix commuting with both optimally aligned matrices has rank divisible by 4. The same pair works for every $k$. [Theorem](Solution.lean)

The construction gives more information about this pair. Every optimal unitary is a product of a unitary commuting with the amplified output and one commuting with the amplified input, in that order. Every eigenvalue matching costs strictly more than $1+9/10000$, including after repetition. [Optimizers](AmplificationProof/RadicalFourRigidity.lean) · [Joint commutant](AmplificationProof/RadicalFourCommutantClassification.lean) · [Distance and matching gap](AmplificationProof/RadicalFourSolution.lean)

The identity alignment attains the upper bound of 1. For the reverse inequality, a Hermitian pencil has five negative eigenvalues on the input and at least six nonpositive eigenvalues on the shifted output. This discrepancy persists under repetition. Equality forces the contact vectors of an optimizer into the kernels of the pencil at the individual spectral points. Those kernels determine the optimizer up to symmetries of the two matrices. [Exact matrices](AmplificationProof/RadicalFourData.lean) · [Inertia bound](AmplificationProof/PhysicalSpinInertia.lean) · [Equality argument](AmplificationProof/RadicalFourRigidity.lean)

Marcoux and Zhang asked whether finite amplification preserves the distance for every normal pair. Their question remains open for arbitrary 4 × 4 matrices. Holden proved local invariance and classified optimizers around a three-dimensional example. The construction here treats a four-dimensional pair for which every optimal one-copy alignment is irreducible. [Question 5.4](https://doi.org/10.1016/j.jfa.2020.108778) · [Holden's three-point result](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/eb7c9d64f91757a82fbe9167e80ab9c1b7f36c22/references/holden-sp-continuations-2026-09-14/SP-09/submitted/prior_round2/new_results/manuscript/SP09_local_invariance.tex) · [SP-09](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/0dfc6f3a3a27adb3ad5c99c140eb53a1ac3a1627/eigenvalues-and-inverse-problems/SP-09/README.md)

## Verify the proof

Use the pinned Lean 4.35.0 toolchain and Mathlib revision in the Lake manifest.

```sh
lake exe cache get
lake --wfail build Solution
lake env leanchecker AmplificationProof Solution
```

The statement and solution use the operator norm and unrestricted unitaries on all $4k$ coordinates. Lean reports only `propext`, `Classical.choice` and `Quot.sound` for the main theorem, the optimizer classification and the matching gap. [Statement](Challenge.lean) · [Comparator configuration](irreducible-four.json)

Fridolin Haugg directed the project. OpenAI Codex developed the construction and formal proof.
