import YMCSCertificates
import Mathlib.LinearAlgebra.UnitaryGroup

open YMCSCertificates

#print axioms BosonicLevel.integral_pairing
#print axioms BosonicLevel.so3_generator_iff
#print axioms Clover.clover_covariant
#print axioms Clover.pairing_invariant
#print axioms Clover.centered_invariant
#print axioms ThreePowers.small_defect
#print axioms ThreePowers.line_control
#print axioms ThreePowers.initial_trace_estimates
#print axioms ThreePowers.three_estimates
#print axioms ThreePowers.exact_count
#print axioms ThreePowers.real_power_control
#print axioms ThreePowers.tail_powers
#print axioms ThreePowers.three_power_sums

#print axioms Lattice.step_prev
#print axioms Lattice.prev_step
#print axioms Lattice.steps
#print axioms Lattice.add_shift_pos
#print axioms Lattice.add_shift_neg
#print axioms Lattice.rev_rev
#print axioms Lattice.shift_rev
#print axioms Lattice.bond_rev
#print axioms Lattice.period_two
#print axioms Lattice.endAt_nil
#print axioms Lattice.start
#print axioms Lattice.endAt_append
#print axioms Lattice.edge_pos
#print axioms Lattice.edge_neg
#print axioms Lattice.edge_rev
#print axioms Lattice.join
#print axioms Lattice.cancel
#print axioms Lattice.reverse_along
#print axioms Lattice.rotate_one
#print axioms Lattice.rotate_mul
#print axioms Lattice.rotated_edge
#print axioms Lattice.rotated_word
#print axioms Lattice.rotated_loop
#print axioms Lattice.facePath_closed
#print axioms Lattice.along_face
#print axioms Lattice.face_inv
#print axioms Lattice.face_rotated
#print axioms Lattice.backLink_rotated
#print axioms Lattice.leaf_origin
#print axioms Lattice.leaf_rotated
#print axioms Lattice.leaf_four
#print axioms Lattice.cloverLeaf_rotated
#print axioms Lattice.faces_rotate_iff
#print axioms Lattice.faces_iff_leaves

section LatticeChecks

open Lattice

/-- Specialize the group proof to the manuscript's gauge group at arbitrary N. -/
example {L : Shape} {N : ℕ}
    (g : Frames L (Matrix.specialUnitaryGroup (Fin N) ℂ))
    (U : Links L (Matrix.specialUnitaryGroup (Fin N) ℂ))
    (x : Site L) (i : Axis) (r : Fin 4) :
    cloverLeaf (rotate g U) x i r = g x * cloverLeaf U x i r * (g x)⁻¹ :=
  cloverLeaf_rotated g U x i r

/-- On a period-two axis both directed values out of x can be prescribed freely. -/
example {L : Shape} {G : Type*} [Group G] (x : Site L) (i : Axis)
    (h : (L i).val = 2) (a b : G) :
    ∃ U : Links L G, edge U x (i, false) = a ∧ edge U x (i, true) = b := by
  classical
  have hne := (period_two x i h).2
  let U : Links L G := fun q => if q = bond x (i, false) then a else b⁻¹
  refine ⟨U, ?_, ?_⟩
  · change U (bond x (i, false)) = a
    simp [U]
  · change (U (bond x (i, true)))⁻¹ = b
    simp [U, hne.symm]

end LatticeChecks
