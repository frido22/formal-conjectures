# Spectral matching and unitary-orbit distance

* In each dimension at least three, two diagonal matrices with simple, disjoint spectra have unitary-orbit distance 36 at every positive copy count. Every matching of their eigenvalues has a larger maximum error. The construction extends Krause’s three-point pair. [All-order example](AmplificationProof/KrauseExtension.lean#L113-L169) · [Three-point certificate](AmplificationProof/Krause.lean#L344-L385)
* For the spectral variation constant in dimension three, the proofs give $\sqrt{28/27}\le c_3\le\sqrt{2}$ and a pair realizing the lower endpoint as a ratio. The definitions and theorem statement are those of [Formal Conjectures PR #8577](https://github.com/google-deepmind/formal-conjectures/pull/8577). [Bounds proof](SpectralVariation.lean#L222-L225) · [Tang’s paper](https://arxiv.org/html/2609.09177v2#S3)

Build with the pinned Lean 4.33.1 toolchain.

```sh
lake --wfail build
lake env leanchecker -v AmplificationProof.KrauseExtension
lake env leanchecker -v SpectralVariation
```
