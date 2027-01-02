module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Gauge invariance of the local curvature bilinears

This is the algebraic step for equation G4 of `Mass_Gap.tex`.
The argument follows the conjugation identities in
`math-commons/ym-cs`, `Lean/Regulator/TorusObservables.lean` at ebb1462b.
Here the four entries in each plane are consistently oriented face logarithms
based at one vertex. Their covariance on the chosen logarithm chart is a hypothesis.
-/

@[expose] public section

namespace YMCSCertificates.Clover

noncomputable section
open Matrix

abbrev Block (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev FaceLogs (N : ℕ) := Fin 3 → Fin 4 → Block N

variable {N : ℕ}

def conjugate (g : (Block N)ˣ) (X : Block N) : Block N :=
  (g : Block N) * X * (↑g⁻¹ : Block N)

/-- The four faces normal to axis `i` have already been based at the same vertex. -/
def clover (F : FaceLogs N) (i : Fin 3) : Block N :=
  (4 : ℂ)⁻¹ • ∑ r, F i r

def pairing (X Y : Block N) : ℂ := -(X * Y).trace

/-- The mean is the fixed subtraction for the chosen component and lattice. -/
def centered (β : ℝ) (mean : ℂ) (F : FaceLogs N) (i j : Fin 3) : ℂ :=
  (β : ℂ) ^ 4 * (pairing (clover F i) (clover F j) - mean)

theorem clover_covariant {F F' : FaceLogs N} (g : (Block N)ˣ)
    (h : ∀ i r, F' i r = conjugate g (F i r)) (i : Fin 3) :
    clover F' i = conjugate g (clover F i) := by
  simp only [clover, h, conjugate, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]

theorem pairing_invariant (g : (Block N)ˣ) (X Y : Block N) :
    pairing (conjugate g X) (conjugate g Y) = pairing X Y := by
  have cancel : (↑g⁻¹ : Block N) * ((g : Block N) * Y) = Y := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  unfold pairing conjugate
  rw [mul_assoc ((g : Block N) * X), ← mul_assoc (↑g⁻¹ : Block N), cancel,
    ← mul_assoc, mul_assoc (g : Block N) X Y, Matrix.trace_units_conj]

theorem centered_invariant {F F' : FaceLogs N} (g : (Block N)ˣ)
    (h : ∀ i r, F' i r = conjugate g (F i r))
    (β : ℝ) (mean : ℂ) (i j : Fin 3) :
    centered β mean F' i j = centered β mean F i j := by
  unfold centered
  rw [clover_covariant g h, clover_covariant g h, pairing_invariant]

end

end YMCSCertificates.Clover
