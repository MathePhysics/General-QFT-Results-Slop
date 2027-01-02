# End-to-end formalization of three-dimensional Yang–Mills–Chern–Simons theory

**Next step.** Prove equivariance of the small logarithm for the twelve based holonomies in [Plaquette.lean](YMCSCertificates/Lattice/Plaquette.lean). Then use [centered_invariant](YMCSCertificates/Clover.lean) to prove gauge invariance of the six centered curvature bilinears for admissible $SU(N)$ links. The first milestone involving the action is the equality between the two-layer geometric lattice integral and the squared Hilbert–Schmidt norm of its one-layer transfer operator.

The plan covers [Mass_Gap.tex](../01_Mass_Gap/Mass_Gap.tex) (M) and [Chern_Simons_Limit.tex](../02_Chern_Simons_Limit/Chern_Simons_Limit.tex) (C) at [MathePhysics revision 4b304d7](https://github.com/MathePhysics/General-QFT-Results-Slop/tree/4b304d7e08661b89a0a4a61ee5fe2c03ec4c8117/Yang-Mills-Chern-Simons_3D). Labels such as `early:transfer` are searchable in the TeX sources. C cites [an earlier copy of M](https://github.com/MathePhysics/General-QFT-Results-Slop/blob/b7cc0bd08fc01163e4fec86cede29b7dd3d9f87b/YMCS_3/YMCS_SU_N_structured.tex) as `YMCS`. Both TeX copies have Git blob `55ee3309ce84bb0622ba572d4012eee44f087aa7`. The [Douglas project](https://github.com/math-commons/ym-cs/tree/ebb1462b40c7b93972b9aa83b4efe8d8757b6583) is a separate source of Lean proofs.

## What is checked

- [x] [Links](YMCSCertificates/Lattice/Links.lean) and [Plaquette](YMCSCertificates/Lattice/Plaquette.lean) prove the group identities for periodic paths and the covariance and orientation of every clover leaf. They also transfer any conjugation-invariant face predicate to all four corners.
- [x] [BosonicLevel](YMCSCertificates/BosonicLevel.lean) proves polarization and the SO(3) divisibility test from the supplied pairing and generator length. The global classification of levels is open in this package.
- [x] [Clover](YMCSCertificates/Clover.lean) proves gauge invariance given common conjugation of twelve face logarithms and a fixed centering scalar.
- [x] [ThreePowerSums](YMCSCertificates/ThreePowerSums.lean) proves C `lem:three` for a nonnegative summable sequence, including exact count and real powers. [Band](YMCSCertificates/Band.lean) also proves the scalar bounds for moments 2, 3 and 4 in M `mid:initial`.

[Audit.lean](Audit.lean) checks 47 declarations and two examples. All physical conclusions below remain open in this package. In particular, we still have to produce the sequence and its moment bounds from the geometric integral.

## How the proofs fit together

```mermaid
flowchart TD
  L["Admissible links and face logs"] --> P["Cell connection and geometric phase"]
  P --> T["Hermitian transfer and translated cuts"]
  P --> R["Multiscale integration and error bounds"]
  T --> H["Terminal integrals and pressure"]
  R --> H
  H --> F["Five starting traces"]
  T --> B["Skew cuts and low-energy band"]
  F --> B
  R --> U["Fixed-box field limits"]
  B --> M["Growing boxes and Euclidean energy gap"]
  U --> M
  M --> W["Ward identities and relativistic reconstruction"]
  H --> I["Initial return and period matrices"]
  T --> I
  I --> C["Pure plaquette and cube limits"]
  I --> Y["Finite-coupling continuum and large coupling"]
  R --> Y
  C --> G["Framed links and quotient sectors"]
  Y --> G
  G --> S["Sewing and metric dependence"]
```

The two papers share finite-volume estimates. Work on the Chern–Simons limit can proceed before the infinite-volume local theory is reconstructed. Requests 2, 3 and 4 below can now proceed in parallel.

**What determines the schedule.** Both branches need a geometric phase that composes under cutting (S2–S3) and estimates that survive arbitrarily fine meshes (S5–S7). Start these proofs as soon as the lattice conventions are fixed. Time spent checking the existing spectral lemmas gives little information about the effort needed for either construction.

## First pull requests

The file names below are proposals under `YMCSCertificates/`. Each item gives a test for accepting the change.

1. **Completed in [Links.lean](YMCSCertificates/Lattice/Links.lean) and [Plaquette.lean](YMCSCertificates/Lattice/Plaquette.lean).** Theorems `join`, `reverse_along`, `rotated_word`, `face_rotated` and `leaf_four` cover the path and plaquette algebra in M `early:plaquette` and C `sec:cell`. The theorem `period_two` distinguishes bonds with identical endpoints.
2. **`Lattice/FaceLog.lean` and `Lattice/Observable.lean`**. Use uniqueness of the small logarithm on a conjugation-invariant chart to prove equivariance. Apply `faces_rotate_iff` and `faces_iff_leaves` to the chart and cutoff, then combine `cloverLeaf_rotated` with `centered_invariant` on the resulting logs. The exported theorem should take links and a gauge transformation as inputs. Keep the subtraction fixed here until the normalized expectation exists.
3. **`Transfer/TwoLayers.lean`**. Start with a bounded measurable Hermitian kernel on a finite measure space. Prove the integral identity below, then specialize it to the slice space. The generic theorem remains conditional until the geometric phase obeys the path laws.
4. **`Spectrum/PowerWindow.lean`**. Finish the scalar step from C `eq:empty-hyp` to `eq:power-window`. For positive integer $d$ and positive adjusted returns at $l,2l,3l$ with $|\log Z-\log d|\le e$, take $\delta=d(\exp e-1)$. Prove the moment bounds, require $\delta<1/70$ and use `three_power_sums`. After ordering with multiplicity, the combined error is at most $68\delta$ from $16\delta+52\delta$. Exclude equality at $1/2$ using $16\delta<1/4$, and test the multiplicity count on the sequence $1,1,0,\ldots$. Constructing the rank-$d$ projection and proving `eq:free-powers` require the operator argument below.

## Shared construction

- [ ] **S1. Define the three lattice laws.** Build the product Haar measure and the measurable face domain. Keep the Yang–Mills weight at $\beta=(g_{\mathrm{YM}}^2a)^{-1}$ separate from the two pure phase restrictions in C `def:domains`. Test reversal, translation, seam orientation and normalization. Define unnormalized insertions first and prove nonvanishing before dividing by the empty integral.
- [ ] **S2. Construct the geometric phase.** For $SU(N)$, establish integral winding, section independence and the boundary formula in M `early:level` and `early:boundary`. Solve for the mean transports and synchronized frames, glue the connection across faces, recover the original links and prove compatibility with stationary layers. Derive `early:cell-current`, `early:transgression` and `early:smooth-matching`. The coarse phase survives blocking. Only the ratio to that phase receives a local expansion.
- [ ] **S3. Prove the transfer formula.** From M `early:loop-law`, construct a measurable open-path phase with composition and reversal laws. Integrate the temporal links with half the spatial energy at each end as in `eq:CP11`. For slice measure $\mu$ prove

$$
 Z(2,0)=\int K(y,x)K(x,y)\,d\mu(x)d\mu(y)
 =\lVert K\rVert_{\mathrm{HS}}^2=\operatorname{Tr}(K^2).
$$

Here $K$ denotes the Hermitian one-layer transfer. Its square is positive trace class. Prove that the translation operators $D_g$ are unitary and commute with $K$, then derive $Z(n,g)=\operatorname{Tr}(D_g K^n)$ for $n\ge2$ on ordinary and skew sections. Finish M `early:transfer`, `early:charged` and C `eq:static-return` for the applicable laws. Use positivity only for even powers. Check the $n=2$ identity directly by Fubini, without a continuity assumption across the cutoff.

- [ ] **S4. Identify the physical power sums.** Enumerate the nonzero eigenvalues with multiplicities and allow zero padding for finite rank. Use the Hilbert–Schmidt bound to prove summability of the absolute eigenvalues raised to powers of at least two. Derive the moment identities for adjusted even lengths and the trace-norm bounds for spectral projections. Apply the two moment certificates with their respective exponents. Obtain shifted heat sums using joint translation eigenvalues.
- [ ] **S5. Control a single change of scale.** M §§5–11 require the constrained Maxwell predictor, covariant Bianchi replacement, uniform row and column estimates, nonlinear coordinates and Haar Jacobian. Verify `early:uniform`, `early:chart`, `early:conditional`, `early:linear-level` and `early:disk` with constants uniform in mesh and periods on their stated domains.
- [ ] **S6. Iterate to the terminal lattice.** Prove the real local comparison, large-deviation and phase-cancellation bounds needed for M `mid:omission`. Sum the discarded domains and compose the analytic integrations through `mid:iteration`. At `mid:terminal-reduction` the error is absolute. Record its scale before passing to normalized quantities.
- [ ] **S7. Obtain relative trace estimates.** Use M §§15–20 to control almost commuting holonomies, the flat Hessian and the integral with three holonomies fixed. Prove the signed lower bound in `mid:pinned` before using relative errors. Combine `mid:ward`, `mid:periods`, `mid:relative` and `mid:volume` to isolate the common volume term. Track the precision available for empty integrals and for marked paths separately.

## M. Mass gap at fixed coupling

Fix $N\ge2$, $g_{\mathrm{YM}}^2>0$ and an integer level $k$ with sufficiently large $|k|$. Write $m_k=g_{\mathrm{YM}}^2|k|/(2\pi)$. Take a common mesh subsequence at the selected fixed boxes and auxiliary rectangles, then a subsequence of growing cubes. Preserve this order in the theorem statements.

- [ ] **M1. Prove the five starting estimates from S7.** For $T_0$ of order $\log |k|/m_k$, use the four boxes with zero through three doubled sides and the midpoint cube. At `mid:five-traces`, derive $0\le J_2=O(|k|^{-A})$ and $1\le D_2\le 2|k|^{6(N^2-1)+6}$ uniformly in refinement. Apply `mid:count` to the enlarged direct sum and select a constant counting integer with $J_2\le d^{-132}$.
- [ ] **M2. Prove the band theorem from S3, S4 and M1.** The five numbers alone leave the translation characters undetermined. Prove `mid:recut` and `mid:half-recut` by cutting the same shifted torus in perpendicular directions. Complete grid log-convexity in `mid:initial`, propagate heat and half-shift estimates, and match low energies through `mid:matching`. Remove the extra copies and convert back to physical units. For [M, Theorem 2](../01_Mass_Gap/Mass_Gap.tex#L198) (`thm:band`), show exponentially small width for a fixed positive finite rank $q_*$ and a positive limiting separation above it on the selected squares and rectangles. A missing next energy is $+\infty$.
- [ ] **M3. Construct the local fields.** Start the fixed-box work alongside M1 using the multiscale estimates. From `fields:fixed-box` through `fields:point-limits` and `fields:factorial`, prove convergence for the six separated centered bilinears and bounds in the number of insertions. Use the uniform heat and band estimates of `mid:transfer` to pass to larger boxes. Establish `fields:thermodynamic`, reflection positivity and the short-distance coefficient.
- [ ] **M4. Reconstruct the Euclidean theory.** From M3 and finite-rank compression, prove `fields:spectral-gap` before invoking continuous rotations. In parallel derive the stress insertion and `fields:zero-contact` by link variation. Use the gap to bound the far field in the angular Ward identity and deduce `fields:euclidean`. This order avoids assuming the covariance the proof has to establish.
- [ ] **M5. Prove the local mass gap.** Continue in the time gaps, prove tempered boundary values, Lorentz covariance and spacelike exchange. Establish `rec:split`, `rec:wick` and the translation charges on a core in `stress:generator`. For [M, Theorem 1](../01_Mass_Gap/Mass_Gap.tex#L160) (`thm:local`), every component of the finite vacuum decomposition must have a unique vacuum up to phase, nonempty positive-energy spectrum and $E\ge\sqrt{|p|^2+c_N^2m_k^2}$ away from the vacuum. Prove nontriviality in each component using the short-distance result `eq:G11`. The transfer rank $q_*$ does not determine the number of local vacua.
- [ ] **M6. Extend the group.** M Appendices A–C require integral level data and phases on arbitrary bundles, product and quotient comparisons, component actions and distinct level scales. Prove `thm:extension` and `spec:gap` with the stated minimum mass scale. Schedule `grp:transfer` and `grp:simple` early because C also needs them.

## C. Pure Chern–Simons theory, large coupling and sewing

Work on the fixed three-torus with $G=S/C$ for a compact simply connected simple cover $S$ and a central subgroup $C$. Use the integral bosonic levels of `eq:bosonic`. Follow `app:choices` when choosing the finite colour tests, accuracy exponents, two multiplicatively independent blocking ratios, chart radii and cutoff parameters. These choices precede the level threshold. Iteration must work arbitrarily many times at the same fixed level. In this branch $d$ counts alcove weights. Keep it distinct from M1’s auxiliary counting integer and M2’s physical band rank.

- [ ] **C1. Prove the conditional enlargement theorem.** In parallel with S5–S7, construct the alcove and target period matrices in `sec:torus`. Use S3 and S4 for the physical application of `thm:growth`. Its hypotheses include positive empty returns (`eq:empty-hyp`), translation invariance and simultaneous matrix estimates in one basis (`eq:matrix-hyp`), and a four-row bound (`eq:four-hyp`). Prove convergence of the volume and length corrections and `cor:word-limit`.
- [ ] **C2. Supply the initial data.** Extend the shared phase and terminal comparison to the required simple groups. The moments in `eq:purity` and `eq:jensen` give a candidate rank $d_*$ in `prop:initial`. The marked-path error discussed after `eq:comparison-volumes` is too large for matrix identification. Prove the flat-integral expansion, wall correction, open-end Ward reduction and braiding relations through `cor:measured-relations`. Establish `thm:finite-identification` and `cor:initial-matrices` before identifying $d_*$ with the alcove count $d$.
- [ ] **C3. Treat both pure cutoffs.** Verify the finite tests and oscillatory comparison for each of `eq:face-rule` and `eq:cube-rule`. Apply C1 with the data from C2 to get `prop:phase-only`. Compute the volume and length corrections separately for each law. Keep the two admissibility predicates distinct.
- [ ] **C4. Treat the Yang–Mills integral.** First send the mesh to zero at fixed coupling. Prove `prop:empty-uv`, line contraction, phase and vertex bounds, and `prop:periodic` with local uniformity in positive grid gaps. Establish the finite rates, `prop:uniform-growth` and `prop:row-uv`. Then send $g_{\mathrm{YM}}^2$ to infinity at fixed physical geometry and level for `thm:row-comparison`.
- [ ] **C5. Identify the framed observables.** For C3 and C4, pass from rows to static charges, grid limits, the local ribbon relations, the turn correction and the framing factor. On the cover, identify the limit as the Reshetikhin–Turaev evaluation divided by the empty value $d$. For the quotient, prove the flux sum and adjusted empty value $d_G$. Establish `thm:growing` and `cor:smooth` for the specified approximations. Close [C, Theorems 1.1 and 1.3, Corollary 1.2](../02_Chern_Simons_Limit/Chern_Simons_Limit.tex#L853) (`thm:main`, `cor:comparison`, `thm:large-coupling`).
- [ ] **C6. Construct the surface theory.** Use unnormalized amplitudes. Establish `thm:sewing-cover`, boundary tests recovering the uncut integral, magnetic sectors with electric projection, `thm:sewing-quotient`, the dimension formula and circle factorization. Verify composition with the signature correction, partial traces, tensor products and adjoints. Prove `thm:metric-sewing` including holomorphic metric dependence and reflection positivity to finish [C, Theorem 1.4](../02_Chern_Simons_Limit/Chern_Simons_Limit.tex#L895) (`thm:segal`). Record the separate counterexample `thm:strict-grids` to unrestricted invariance under changes of cubulation.

## Reuse and independent proof obligations

Douglas’s project pins Lean 4.32 and uses an $SU(2)$ Wilson determinant. This package pins Lean and Mathlib 4.36. For each port, compare the mathematical statement and normalize conventions before adapting the proof. Keep the source revision and notices with adapted code.

- **Lattice algebra.** The current proofs adapt [TorusRegulator](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Regulator/TorusRegulator.lean#L79), [face_rotated](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Regulator/GaugeLattice.lean#L49) and [leaf_rotated](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Regulator/TorusObservables.lean#L28). They work for any group. The small-log chart and the geometric phase require their own proofs.
- **Positive moments.** [PositiveSum.middle](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Regulator/ShortSums.lean#L35) and [Moments.middle](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Regulator/ShortWilson.lean#L23) give midpoint inequalities once S4 supplies the moment representation. The previous 4D Wilson proof uses a positive one-layer transfer and a continuous kernel. Reuse its operator lemmas only where their hypotheses hold.
- **Multiscale estimates.** Compare [four_G](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Kernels/Descent4G.lean#L69) with M `early:uniform`. Check the penalized predictor against the constrained one, odd ratios against the required ratios, and row bounds against the separate squared column estimate. [FaceRows4](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Kernels/FaceRows4.lean#L1) imports three external free-kernel modules. If compatibility fails, follow M’s Fourier proof.
- **Reflection positivity.** [positive_limit](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Observables/BoxPositiveForm.lean#L80) passes finite Gram positivity through entrywise convergence. S3 and M3 must establish those two inputs for this regulator.

Start the library work for global level integrality and bundle gluing with S2. In parallel, check the external results used in C `lem:scheme` on commuting holonomies, modular data and unitarity in the ribbon argument, and surgery, signatures and allowable metrics in sewing. For each cited result, find an exact Lean theorem or formalize the needed statement. Until then, name it as a hypothesis of any dependent theorem and keep that milestone open.

## When a milestone is complete

1. Match the statement to the cited manuscript, including the order of limits, the dependence of constants and all restrictions on the observable. Log a discrepancy if the argument needs a stronger assumption.
2. Import the result through [YMCSCertificates.lean](YMCSCertificates.lean), extend [Audit.lean](Audit.lean) and run the [build and audit](README.md#verification). Permit only `propext`, `Classical.choice` and `Quot.sound`. Reject admissions and new axioms.
3. Check both the type and the axiom list. A theorem taking its physical input as a hypothesis can pass the axiom audit. Close a final target only when its proof constructs every intermediate input from the stated lattice data and the hypotheses of the manuscript. Link the checked declaration beside its checkbox.
