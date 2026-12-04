# Spectral matching and unitary-orbit amplification

For normal matrices, the unitary-orbit distance is the smallest operator-norm distance obtained by unitarily conjugating one matrix. Amplification replaces both matrices by the same positive number of copies.

* [Line and circle](AmplificationProof/LineCircleMatching.lean). If one spectrum lies on a line through the center of a circle containing the other, a permutation of the eigenvalues attains the orbit distance. The distance is the same at every finite multiplicity.
* [Irreducible near-minimizers](AmplificationProof/RadicalFourBlockGap.lean). For the [explicit four-dimensional pair](https://github.com/frido22/formal-conjectures/tree/8839468a8799b7da951409a944ee8a5722851432) of orbit distance one, every single-copy alignment of cost at most 1.0000097499 has scalar joint commutant.
* [An open family of four-point pairs](AmplificationProof/MixedFourInversionNeighborhood.lean). In a neighborhood of an explicit diagonal pair, all eight eigenvalues can vary independently. For every positive number of copies, the orbit distance equals the distance between the same two labeled eigenvalues.

The general amplification question is Question 5.4 of [Marcoux and Zhang](https://doi.org/10.1016/j.jfa.2020.108778). The statements use the definitions from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/Paper/UnitaryOrbitAmplification.lean).

Build and replay the proofs with the pinned Lean 4.33.1 toolchain.

```sh
lake --wfail build AmplificationProof
lake env leanchecker -v AmplificationProof
```

Fridolin Haugg used OpenAI Codex to develop the Lean proofs.
