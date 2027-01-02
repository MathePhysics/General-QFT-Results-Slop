module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Arithmetic of bosonic levels

These are the two arithmetic consequences of `eq:bosonic` in
`02_Chern_Simons_Limit/Chern_Simons_Limit.tex`. The cocharacter lattice and
its symmetric pairing are inputs, as is the squared length of the SO(3) generator.
-/

@[expose] public section

namespace YMCSCertificates.BosonicLevel

variable {Λ : Type*} [AddCommGroup Λ]

/-- The bosonic level condition at one lattice vector. -/
def IntegralAt (B : Λ →+ Λ →+ ℝ) (k : ℤ) (s : Λ) : Prop :=
  ∃ m : ℤ, (k : ℝ) / 2 * B s s = (m : ℝ)

/-- Polarization gives an integral mixed pairing on the entire lattice. -/
theorem integral_pairing {B : Λ →+ Λ →+ ℝ} {k : ℤ}
    (hsym : ∀ s t, B s t = B t s) (h : ∀ s, IntegralAt B k s) (s t : Λ) :
    ∃ m : ℤ, (k : ℝ) * B s t = (m : ℝ) := by
  obtain ⟨u, hu⟩ := h (s + t)
  obtain ⟨v, hv⟩ := h s
  obtain ⟨w, hw⟩ := h t
  refine ⟨u - v - w, ?_⟩
  rw [Int.cast_sub, Int.cast_sub, ← hu, ← hv, ← hw]
  simp only [map_add, AddMonoidHom.add_apply, hsym t s]
  ring

/-- The SO(3) generator has squared length one half in the manuscript's normalization. -/
theorem so3_generator_iff {B : Λ →+ Λ →+ ℝ} {s : Λ}
    (hs : B s s = 1 / 2) (k : ℤ) : IntegralAt B k s ↔ 4 ∣ k := by
  unfold IntegralAt
  rw [hs]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have he : (k : ℝ) = 4 * (m : ℝ) := by linarith
    exact_mod_cast he
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [Int.cast_mul, Int.cast_ofNat]
    ring

end YMCSCertificates.BosonicLevel
