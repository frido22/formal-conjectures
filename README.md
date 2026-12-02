# Finite amplification of normal matrices of order four

Let $A$ and $B$ be complex normal $4\times4$ matrices. Write $d_k$ for the infimum of the operator-norm distance between $A^{\oplus k}$ and a unitary conjugate of $B^{\oplus k}$. For every positive integer $k$, the formal theorem proves

$$d_1 \leq \sqrt{2}\,d_k.$$

Repeating a one-copy unitary gives $d_k\leq d_1$. Together the inequalities bound the improvement that larger unitaries can achieve, uniformly in the copy count and with arbitrary eigenvalue multiplicities. Marcoux and Zhang ask whether $d_k=d_1$ for all normal matrices. Equality in order four and the optimal factor in the displayed bound remain open in this development. [Marcoux and Zhang, Question 5.4](https://doi.org/10.1016/j.jfa.2020.108778)

## Why the constant is independent of the copy count

Let $\delta$ be the minimum, over bijections of the four eigenvalues counted with multiplicity, of their largest paired distance. Permuting eigenvectors gives $d_1\leq\delta$. If $0\leq r<\delta$, Hall's theorem gives sets of $p$ and $q$ eigenvalue indices on opposite sides with every cross-distance greater than $r$. By discarding indices we may arrange $p+q=5$. Hence $\min(p,q)\leq2$.

After $k$ repetitions, choose orthonormal eigenvector matrices $X,Y$ for those sets, with $pk$ and $qk$ columns, respectively, for $A^{\oplus k}$ and any unitary conjugate $C$ of $B^{\oplus k}$. Their column spaces intersect in dimension at least $k$. Thus $X^*Y$ has at least $k$ singular values equal to one. Each entry of $R=X^*(A^{\oplus k}-C)Y$ is the corresponding entry of $X^*Y$ multiplied by an eigenvalue difference. Its Frobenius norm therefore satisfies

$$k r^2\leq \|R\|_F^2\leq 2k\,\|A^{\oplus k}-C\|^2.$$

The last inequality uses $\operatorname{rank}R\leq 2k$. Taking the infimum over $C$ and then letting $r$ increase to $\delta$ proves the bound. If $\delta=0$, the bound follows immediately. This argument adapts the spectral-subspace calculation in Tang's Theorem 1.1. Tang's displayed bound depends on the ambient dimension, which here grows with $k$. [Tang, §2](https://arxiv.org/html/2609.09177v2#S2)

## Lean proof

The Lean proof uses the same Hall obstruction. It compresses an amplified unitary to the selected eigenvalue indices and bounds the resulting matrix using two orthogonal coordinate vectors on the smaller side. This is a port of the public Lean 4.33.1 proof with the comparison specialized to those two vectors. [Earlier statement and proof](https://github.com/frido22/formal-conjectures/blob/4e41c9f7fde66a34126922d1e5828a6c62ccfbd5/AmplificationProof.lean#L77-L83)

[Challenge.lean](Challenge.lean) specifies the operator norm, the unitary orbit, and the block repetition. [Solution.lean](Solution.lean) proves the same statement using Mathlib, unitary diagonalization, and the Hall-rectangle estimates in this repository. Lean indexes each repeated matrix by its base coordinate followed by its copy number. Run `lake --wfail build Solution` to build the proof. Fridolin Haugg directed the project. OpenAI Codex developed and ported the Lean proof. The author and automation details are recorded in [formalization.yaml](formalization.yaml).
