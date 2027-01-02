module

public import YMCSCertificates.Lattice.Links

/-!
# Plaquette holonomies and the four clover leaves

Adapted from math-commons/ym-cs at ebb1462b40c7b93972b9aa83b4efe8d8757b6583
under Apache 2.0. Sources in Lean are Regulator/TorusRegulator, Regulator/GaugeLattice,
Regulator/TorusObservables, FiniteLevel/TimeFaces and Observables/NoiseLeaf.

The four positive squares in a plane are based at one vertex as in
`Mass_Gap.tex`, definition `early:plaquette`. We retain the group elements
so that the small logarithm can be taken separately on each square.
-/

@[expose] public section

namespace YMCSCertificates.Lattice

variable {N : Shape} {G : Type*} [Group G]

/-- The orientation is +i, +j, -i, -j in the written path order. -/
def facePath (i j : Axis) : List Dir := [(i, false), (j, false), (i, true), (j, true)]

theorem facePath_closed (x : Site N) (i j : Axis) : endAt x (facePath i j) = x := by
  simp only [facePath, start, endAt_nil, add_shift_pos, add_shift_neg,
    steps x i j, prev_step]

def face (U : Links N G) (x : Site N) (i j : Axis) : G :=
  U (x, i) * U (step x i, j) * (U (step x j, i))⁻¹ * (U (x, j))⁻¹

theorem along_face (U : Links N G) (x : Site N) (i j : Axis) :
    along U x (facePath i j) = face U x i j := by
  simp only [facePath, along, add_shift_pos, add_shift_neg, edge_pos, edge_neg,
    steps x i j, prev_step, face, mul_one, mul_assoc]

theorem face_inv (U : Links N G) (x : Site N) (i j : Axis) :
    (face U x i j)⁻¹ = face U x j i := by
  unfold face
  group

theorem face_rotated (g : Frames N G) (U : Links N G) (x : Site N) (i j : Axis) :
    face (rotate g U) x i j = g x * face U x i j * (g x)⁻¹ := by
  rw [← along_face, ← along_face, rotated_loop g U x _ (facePath_closed x i j)]

/-- With a false flag the base point stays fixed. -/
def back (x : Site N) (i : Axis) (s : Bool) : Site N := if s then prev x i else x

def backLink (U : Links N G) (x : Site N) (i : Axis) (s : Bool) : G :=
  if s then edge U x (i, true) else 1

theorem backLink_rotated (g : Frames N G) (U : Links N G) (x : Site N)
    (i : Axis) (s : Bool) :
    backLink (rotate g U) x i s = g x * backLink U x i s * (g (back x i s))⁻¹ := by
  cases s
  · simp [backLink, back]
  · simp only [backLink, back, ite_true, rotated_edge, add_shift_neg]

/-- Rebase the square with origin z at x. For the doubly shifted corner,
traverse backwards in j and then i to undo the first two factors of the face. -/
def leaf (U : Links N G) (x : Site N) (i j : Axis) (s t : Bool) : G :=
  let y := back x j t
  let z := back y i s
  let p := backLink U x j t * backLink U y i s
  p * face U z i j * p⁻¹

@[simp] theorem leaf_origin (U : Links N G) (x : Site N) (i j : Axis) :
    leaf U x i j false false = face U x i j := by
  simp [leaf, backLink, back]

theorem leaf_rotated (g : Frames N G) (U : Links N G) (x : Site N)
    (i j : Axis) (s t : Bool) :
    leaf (rotate g U) x i j s t = g x * leaf U x i j s t * (g x)⁻¹ := by
  simp only [leaf, face_rotated, backLink_rotated]
  group

/-- A change of starting vertex preserves the orientation of the four factors. -/
def cycleFour (a b c d : G) (s t : Bool) : G :=
  if s then (if t then c*d*a*b else b*c*d*a)
  else (if t then d*a*b*c else a*b*c*d)

theorem leaf_four (U : Links N G) (x : Site N) (i j : Axis) (s t : Bool) :
    let z := back (back x j t) i s
    leaf U x i j s t = cycleFour (U (z, i)) (U (step z i, j))
      (U (step z j, i))⁻¹ (U (z, j))⁻¹ s t := by
  cases s <;> cases t <;>
    simp only [leaf, backLink, face, cycleFour, Bool.false_eq_true, ite_false, ite_true,
      back, edge_neg, step_prev] <;> group

/-- List the four corners cyclically, with the same indexing as `Clover.FaceLogs`. -/
def corner : Fin 4 ≃ Bool × Bool where
  toFun r := match r with
    | 0 => (false, false)
    | 1 => (true, false)
    | 2 => (true, true)
    | _ => (false, true)
  invFun c := if c.1 then (if c.2 then 2 else 1) else (if c.2 then 3 else 0)
  left_inv := by
    intro r
    fin_cases r <;> rfl
  right_inv := by
    rintro ⟨s, t⟩
    cases s <;> cases t <;> rfl

/-- All twelve based holonomies, indexed by the normal axis and the corner. -/
def cloverLeaf (U : Links N G) (x : Site N) (i : Axis) (r : Fin 4) : G :=
  leaf U x (i+1) (i+2) (corner r).1 (corner r).2

theorem cloverLeaf_rotated (g : Frames N G) (U : Links N G) (x : Site N)
    (i : Axis) (r : Fin 4) :
    cloverLeaf (rotate g U) x i r = g x * cloverLeaf U x i r * (g x)⁻¹ :=
  leaf_rotated g U x _ _ _ _

/-- Test one oriented face per site and normal axis. -/
def FacesSatisfy (P : G → Prop) (U : Links N G) : Prop :=
  ∀ x i, P (face U x (i+1) (i+2))

theorem faces_rotate_iff (P : G → Prop) (hP : ∀ g u, P (g * u * g⁻¹) ↔ P u)
    (g : Frames N G) (U : Links N G) : FacesSatisfy P (rotate g U) ↔ FacesSatisfy P U := by
  simp only [FacesSatisfy, face_rotated, hP]

theorem faces_iff_leaves (P : G → Prop) (hP : ∀ g u, P (g * u * g⁻¹) ↔ P u)
    (U : Links N G) : FacesSatisfy P U ↔ ∀ x i r, P (cloverLeaf U x i r) := by
  constructor
  · intro h x i r
    unfold cloverLeaf leaf
    exact (hP _ _).mpr (h _ i)
  · intro h x i
    have h₀ := h x i 0
    change P (leaf U x (i+1) (i+2) false false) at h₀
    rwa [leaf_origin] at h₀

end YMCSCertificates.Lattice
