# Spectral conditions for finite matrix amplification

For two normal matrices, can repeating both in diagonal blocks bring their unitary orbits closer? The distance uses the operator norm and allows every unitary on the enlarged space. [Marcoux and Zhang, Question 5.4](https://doi.org/10.1016/j.jfa.2020.108778)

This project proves equality for every positive matrix size and copy count under each of three spectral hypotheses.

- Either spectrum has at most two distinct eigenvalues. The other spectrum and all eigenvalue multiplicities are unrestricted. [Holden, Corollary 2](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/ecc57b82bbcb33aa37dd403530669f74bdf2ec30/references/holden-spectral-2026-09-12/SP-09/proof.md#corollary-2)
- The spectra lie on concentric circles, which may have different radii. Bhatia and Holbrook prove the corresponding bound for eigenvalue matching. [Theorem 3.2](https://doi.org/10.1090/S0002-9939-1985-0787876-5)
- The spectra lie on perpendicular lines. Translating the intersection to zero and rotating gives the Hermitian and skew-Hermitian case of Sunder’s matching inequality. [Theorem 2](https://doi.org/10.1090/S0002-9939-1982-0643734-5)

In the two geometric cases, applying the published inequality after unitary conjugation bounds matching error by orbit distance. A permutation of the eigenvectors attains the reverse bound. Repetition preserves matching error because it multiplies both sides of Hall’s cardinality condition by the copy count. The Lean proofs establish the amplification equalities directly.

[Challenge.lean](Challenge.lean) states the three results. [Solution.lean](Solution.lean) proves them. Run `lake --wfail build Solution` with the pinned Lean 4.35.0 toolchain. Fridolin Haugg directed the project. OpenAI Codex developed and ported the Lean proofs. [Original public formalization](https://github.com/frido22/formal-conjectures/blob/4e41c9f7fde66a34126922d1e5828a6c62ccfbd5/AmplificationProof.lean)
