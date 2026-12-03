# Finite amplification for spectra with at most three values

Let $A$ and $B$ be normal complex matrices of the same positive order. If each matrix has at most three distinct eigenvalues, repeating both matrices in any positive number of diagonal blocks preserves their unitary-orbit distance in the operator norm. The eigenvalues can have different multiplicities on the two sides. This proves a case of Marcoux and Zhang's Question 5.4. [Original question](https://doi.org/10.1016/j.jfa.2020.108778) · [Earlier Lean proof](https://github.com/frido22/formal-conjectures/blob/4e41c9f7fde66a34126922d1e5828a6c62ccfbd5/AmplificationProof.lean#L31-L39)

Holden established the case where either matrix has at most two spectral values. [Corollary 2](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/ecc57b82bbcb33aa37dd403530669f74bdf2ec30/references/holden-spectral-2026-09-12/SP-09/proof.md#corollary-2)

The proof diagonalizes both matrices while retaining their multiplicities. A strict improvement under repetition would force a configuration of three spectral sites on each side. In that configuration, a matrix inequality or an explicit unitary alignment rules out the strict improvement. [Three-site argument](AmplificationProof/ThreeSiteSolution.lean)

Fridolin Haugg directed the project. OpenAI Codex developed and ported the Lean proof. Build the selected theorem with `lake --wfail build Solution`. [Statement](Challenge.lean) · [Proof](Solution.lean)
