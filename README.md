# General QFT Results

This repository contains AI-generated results on classical problems in constructive quantum field theory. The manuscripts are **works in progress**. However, each has been thoroughly audited by LLMs.

## Results for $\Phi^4_3$

The results below hold for infinite-volume $\Phi^4_3$ in the high-temperature phase, where $\lambda > 0$ and $\mu > \mu_{c}(\lambda)$.

| Problem | Result | Manuscript |
|---|---|---|
| Type of Local Algebras | The local field algebra of every double cone is a factor of type $\mathrm{III}_1$. | [Factoriality, Thm. 1.1][factoriality] |
| Equivalence of the Hamiltonian and Euclidean Constructions | The vacuum representation obtained from the Hamiltonian is unitarily equivalent to the Osterwalder-Schrader reconstruction of the Euclidean field. | [Equivalence, Cor. 1.3][equivalence] |
| Essential Self-Adjointness | The Hamiltonian is essentially self-adjoint on both the Wightman domain and the span of Glimm-dressed vectors constructed in the thermodynamic limit.  | [Equivalence, Thms. 1.4 and 1.5][equivalence] |
| Nonclosability |  Glimm's dressing map from free Fock space to the interacting vacuum space is nonclosable. | [Equivalence, Thm. 1.6][equivalence] |

[factoriality]: Phi43/Phi43_Factoriality.pdf
[equivalence]: Phi43/Phi43_Equivalence.pdf

## Yang–Mills–Higgs theory

The planar results assume the large-subtraction-mass construction for fixed $SU(N)$, $N\geq 2$, with one fundamental Higgs field and positive gauge and quartic couplings.

| Problem | Result | Manuscript |
|---|---|---|
| Local algebras in two dimensions | In the Wilson-line vacuum net, every double-cone algebra is the hyperfinite type $\mathrm{III}_1$ factor. Every double cone contains a simple spacelike Wilson polygon with non-scalar based trace. | [Theorems A and B](YM-Higgs_2,3/Wilson_Factoriality_2D.pdf) · [Source](YM-Higgs_2,3/Wilson_Factoriality_2D.tex) |
| Reconstruction in two and three dimensions | The stated Euclidean inputs give local nets and Wightman fields. In each unique-vacuum representation the radius argument gives factoriality at almost every proper radius. The planar density net and the three-dimensional nets retain this qualification. | [Theorems 1.1, 2.4 and 3.10](YM-Higgs_2,3/Haag_Kastler_2D_3D.pdf) · [Source](YM-Higgs_2,3/Haag_Kastler_2D_3D.tex) |

## Licence

Original research material in this repository is licensed under [CC0-1.0](LICENSE). Third-party material retains its existing copyright and licence notices.
