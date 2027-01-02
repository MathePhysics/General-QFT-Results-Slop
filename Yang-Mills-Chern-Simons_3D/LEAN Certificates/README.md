# Lean certificates for three-dimensional Yang–Mills–Chern–Simons theory

The certificates cover selected arguments in the [mass-gap manuscript](../01_Mass_Gap/Mass_Gap.tex) and the [Chern–Simons limit manuscript](../02_Chern_Simons_Limit/Chern_Simons_Limit.tex). Each theorem states the inputs it needs. The manuscripts supply the physical interpretation of those inputs.

The [formalization roadmap](ROADMAP.md) traces the dependencies of both manuscripts, starting with the proof of clover covariance from admissible lattice links. It distinguishes the checked scalar estimates from the remaining work on the geometric phase and transfer operator.

## Links and plaquettes

[Links.lean](YMCSCertificates/Lattice/Links.lean) and [Plaquette.lean](YMCSCertificates/Lattice/Plaquette.lean) implement the transport convention of `early:plaquette` in the mass-gap paper and `sec:cell` in the limit paper for any group. A positive bond is indexed by its starting site and axis. For a written step from $v$ to $w$, the link $U_{vw}$ transports from $w$ to $v$. A backward step reads the inverse link at the preceding site.

The path product `along` obeys concatenation, backtracking and reversal. For a path $p$ from $x$ to $y$, `rotated_word` gives $U^g(p)=g(x)U(p)g(y)^{-1}$. At period two, opposite steps from $x$ have the same endpoint and read different positive bonds. [Audit.lean](Audit.lean) checks that both directed values can be assigned independently and instantiates the clover covariance theorem for $SU(N)$.

The theorem `along_face` identifies the four-step loop with the ordered product in the paper. The identity `leaf_four` checks all four cyclic starting vertices, including periodic wraparound. The function `cloverLeaf` returns the twelve group elements indexed by normal axis and corner. For a conjugation-invariant face predicate, `faces_rotate_iff` proves gauge invariance and `faces_iff_leaves` transfers the predicate to every based square. The next step is to prove these hypotheses for the small logarithm chart and derive the input to [centered_invariant](YMCSCertificates/Clover.lean).

The path proofs adapt [LatticePaths](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Regulator/LatticePaths.lean#L23), [CompactPaths](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Regulator/CompactPaths.lean#L45) and [CompactTree](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Regulator/CompactTree.lean#L15) from the YM–CS project. The plaquette calculations use [TimeFaces](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/FiniteLevel/TimeFaces.lean#L30) and [NoiseLeaf](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Observables/NoiseLeaf.lean#L24). The [roadmap](ROADMAP.md) records the lattice definitions and the remaining geometric assumptions.

## Three Power Sums

[ThreePowerSums.lean](YMCSCertificates/ThreePowerSums.lean) proves `three_power_sums`, corresponding to `lem:three` in the Chern–Simons limit manuscript. Given a nonnegative summable sequence $z_i$ with each of its first three power sums within $\delta$ of $D$, the theorem constructs the finite set $I=\{i:z_i\ge 1/2\}$. Each index counts once, including repeated eigenvalues. The proof gives

$$
\sum_{i\notin I} z_i + \sum_{i\in I}(z_i-1)^2 \le 16\delta,
\qquad
\bigl|\# I-D\bigr| \le 35\delta,
\qquad
\left|\sum_{i\in I}(z_i-1)\right| \le 52\delta.
$$

For integral $D$ and $\delta<1/70$ the count is exact. For real $x\ge 1$ the discarded tail contributes at most $(16\delta)^x$. When $x\sqrt{\delta}\le 1/8$, the full power sum satisfies

$$
\left|\sum_i z_i^x-D\right| \le 40(1+x)^2\delta.
$$

[PowerGrowth.lean](YMCSCertificates/PowerGrowth.lean) adapts the integer-power proof from [the YM–CS project](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/FiniteLevel/PowerGrowth.lean). OpenAI Astra and Claude Fable wrote the source formalization under the direction of Michael R. Douglas. This adaptation uses revision `ebb1462b40c7b93972b9aa83b4efe8d8757b6583` and derives summability of positive integer powers directly from summability of the sequence. [Band.lean](YMCSCertificates/Band.lean) proves the count and tail estimates at the manuscript's threshold of $1/2$. [RealPowers.lean](YMCSCertificates/RealPowers.lean) uses convexity in the exponent to extend the integer estimates to real times.

## Further results

**Bosonic levels.** In the Chern–Simons limit manuscript, `eq:bosonic` gives the integrality condition. [BosonicLevel.lean](YMCSCertificates/BosonicLevel.lean) derives the integral mixed pairing by polarization and proves that, for a generator of squared length $1/2$, the level condition at that generator is equivalent to $4\mid k$.

**Local curvature bilinears.** In the mass-gap manuscript, `eq:G4` defines the centered clover bilinear. [Clover.lean](YMCSCertificates/Clover.lean) proves its invariance for any matrix size, including the $\beta^4$ factor. The proof assumes common conjugation of the based face logarithms and holds the centering constant fixed.

**Initial trace estimate.** For the power-sum step of `mid:initial` in the mass-gap manuscript, [initial_trace_estimates](YMCSCertificates/Band.lean) takes the second, third and fourth moments within $e$ of $S$. It gives the defect bound $4e$, the split bound $16e$ and the count error $53e$, which implies the stated $133e$.

The clover calculation follows the conjugation argument in [TorusObservables.lean](https://github.com/math-commons/ym-cs/blob/ebb1462b40c7b93972b9aa83b4efe8d8757b6583/Lean/Regulator/TorusObservables.lean) with the manuscript's face logarithms. The package does not identify the geometric Chern–Simons phase with the heavy Wilson determinant. Establishing the trace estimates for the physical transfer operator, constructing the continuum limit and proving a mass gap remain outside these certificates.

## Verification

From this directory, use Lean and Mathlib 4.36.0 with the pinned dependency versions.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the axioms of the main results. The only permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. See [LICENSE](LICENSE) and [NOTICE](NOTICE) for the upstream attribution.
