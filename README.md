# Spectral matching and unitary-orbit distance

* In each dimension at least three, two diagonal matrices with simple, disjoint spectra have unitary-orbit distance 36 at every positive copy count. Every matching of their eigenvalues has a larger maximum error. The construction extends Krause’s three-point pair. [All-order example](AmplificationProof/KrauseExtension.lean#L113-L169) · [Three-point certificate](AmplificationProof/Krause.lean#L344-L385)
* For the spectral variation constant in dimension three, the proofs give $\sqrt{28/27}\le c_3\le\sqrt{2}$ and a pair realizing the lower endpoint as a ratio. The definitions and theorem statement are those of [Formal Conjectures PR #8577](https://github.com/google-deepmind/formal-conjectures/pull/8577). [Bounds proof](SpectralVariation.lean#L229) · [Tang’s paper](https://arxiv.org/html/2609.09177v2#S3)
* For normal $4\times4$ matrices, the sharp spectral matching constant satisfies $c_4\le\sqrt{3\sqrt{3}/(3\sqrt{3}-1)}<\sqrt{2}$. Tang’s operator-norm bound (3) therefore admits a smaller coefficient in dimension four. The same factor bounds the one-copy orbit distance by the distance after any positive number of copies. [Spectral constant](SpectralVariation.lean#L236) · [Amplification bound](AmplificationProof/OrderFourSymmetricVariance.lean#L255) · [Tang, §3, question 4](https://arxiv.org/html/2609.09177v2#S3)

Build with the pinned Lean 4.33.1 toolchain.

```sh
lake --wfail build
lake env leanchecker -v AmplificationProof.KrauseExtension
lake env leanchecker -v SpectralVariation
```
