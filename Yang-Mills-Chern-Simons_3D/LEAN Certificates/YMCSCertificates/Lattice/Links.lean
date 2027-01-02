module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Group

/-!
# Oriented links on a periodic three-dimensional lattice

Adapted from math-commons/ym-cs at ebb1462b40c7b93972b9aa83b4efe8d8757b6583
under Apache 2.0. The sources in Lean/Regulator are TorusRegulator, GaugeLattice,
LatticePaths, CompactPaths and CompactTree. We specialize the path algebra to
periodic sites and generalize the field and gauge action to an arbitrary group.

In the conventions of `early:plaquette` and `sec:cell`, the factor written for
a step from v to w transports from w to v. Products follow the written path.
-/

@[expose] public section

namespace YMCSCertificates.Lattice

abbrev Axis := Fin 3
abbrev Shape := Axis → ℕ+
abbrev Site (N : Shape) := ∀ i : Axis, ZMod (N i).val

/-- Each lifted positive edge has its own coordinate, even at period two. -/
abbrev Bond (N : Shape) := Site N × Axis
abbrev Links (N : Shape) (G : Type*) := Bond N → G
abbrev Frames (N : Shape) (G : Type*) := Site N → G

/-- The Boolean records a backward step when true. -/
abbrev Dir := Axis × Bool

variable {N : Shape} {G : Type*}

def step (x : Site N) (i : Axis) : Site N := x + Pi.single i 1
def prev (x : Site N) (i : Axis) : Site N := x - Pi.single i 1

@[simp] theorem step_prev (x : Site N) (i : Axis) : step (prev x i) i = x :=
  sub_add_cancel _ _

@[simp] theorem prev_step (x : Site N) (i : Axis) : prev (step x i) i = x :=
  add_sub_cancel_right _ _

theorem steps (x : Site N) (i j : Axis) : step (step x i) j = step (step x j) i :=
  add_right_comm _ _ _

def shift (N : Shape) (a : Dir) : Site N :=
  if a.2 then -Pi.single a.1 1 else Pi.single a.1 1

@[simp] theorem add_shift_pos (x : Site N) (i : Axis) :
    x + shift N (i, false) = step x i := rfl

@[simp] theorem add_shift_neg (x : Site N) (i : Axis) :
    x + shift N (i, true) = prev x i := (sub_eq_add_neg _ _).symm

def rev (a : Dir) : Dir := (a.1, !a.2)

@[simp] theorem rev_rev (a : Dir) : rev (rev a) = a := by simp [rev]

@[simp] theorem shift_rev (N : Shape) (a : Dir) : shift N (rev a) = -shift N a := by
  rcases a with ⟨i, b⟩
  cases b
  · rfl
  · exact (neg_neg (Pi.single i 1 : Site N)).symm

/-- The positive bond read by an oriented step beginning at x. -/
def bond (x : Site N) (a : Dir) : Bond N :=
  (if a.2 then prev x a.1 else x, a.1)

@[simp] theorem bond_rev (x : Site N) (a : Dir) :
    bond (x + shift N a) (rev a) = bond x a := by
  rcases a with ⟨i, b⟩
  cases b
  · rw [add_shift_pos]
    exact Prod.ext (prev_step x i) rfl
  · rw [add_shift_neg]
    rfl

/-- Opposite directions from x reach the same neighbour at period two.
They read distinct positive bonds, whereas reversing a step at its end reads
the same bond by `bond_rev`. -/
theorem period_two (x : Site N) (i : Axis) (h : (N i).val = 2) :
    step x i = prev x i ∧ bond x (i, false) ≠ bond x (i, true) := by
  have hs : -(1 : ZMod (N i).val) = 1 := by
    rw [h]
    decide
  have hn : (1 : ZMod (N i).val) ≠ 0 := by
    rw [h]
    decide
  have hv : -(Pi.single i 1 : Site N) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst j
      simpa using hs
    · simp [Pi.single_eq_of_ne hj]
  constructor
  · rw [prev, sub_eq_add_neg, hv, step]
  · intro e
    have t : x = prev x i := congrArg Prod.fst e
    have u : (Pi.single i 1 : Site N) = 0 := by
      apply add_left_cancel (a := x)
      rw [add_zero, ← show prev x i = x + Pi.single i 1 by rw [prev, sub_eq_add_neg, hv]]
      exact t.symm
    exact hn (by simpa using congrFun u i)

def endAt (x : Site N) (p : List Dir) : Site N := x + (p.map (shift N)).sum

def backward (p : List Dir) : List Dir := p.reverse.map rev

@[simp] theorem endAt_nil (x : Site N) : endAt x [] = x := by simp [endAt]

theorem start (x : Site N) (a : Dir) (p : List Dir) :
    endAt x (a :: p) = endAt (x + shift N a) p := by simp [endAt, add_assoc]

theorem endAt_append (x : Site N) (p q : List Dir) :
    endAt x (p ++ q) = endAt (endAt x p) q := by simp [endAt, add_assoc]

variable [Group G]

def edge (U : Links N G) (x : Site N) (a : Dir) : G :=
  if a.2 then (U (bond x a))⁻¹ else U (bond x a)

@[simp] theorem edge_pos (U : Links N G) (x : Site N) (i : Axis) :
    edge U x (i, false) = U (x, i) := rfl

@[simp] theorem edge_neg (U : Links N G) (x : Site N) (i : Axis) :
    edge U x (i, true) = (U (prev x i, i))⁻¹ := rfl

@[simp] theorem edge_rev (U : Links N G) (x : Site N) (a : Dir) :
    edge U (x + shift N a) (rev a) = (edge U x a)⁻¹ := by
  simp only [edge, bond_rev]
  cases h : a.2 <;> simp [rev, h]

def along (U : Links N G) (x : Site N) : List Dir → G
  | [] => 1
  | a :: p => edge U x a * along U (x + shift N a) p

theorem join (U : Links N G) (x : Site N) (p q : List Dir) :
    along U x (p ++ q) = along U x p * along U (endAt x p) q := by
  induction p generalizing x with
  | nil => simp [along]
  | cons a p ih => rw [List.cons_append, along, along, start, ih, mul_assoc]

theorem cancel (U : Links N G) (x : Site N) (a : Dir) (p : List Dir) :
    along U x (a :: rev a :: p) = along U x p := by
  simp [along, ← mul_assoc]

theorem reverse_along (U : Links N G) (x : Site N) (p : List Dir) :
    along U (endAt x p) (backward p) = (along U x p)⁻¹ ∧
    endAt (endAt x p) (backward p) = x := by
  induction p generalizing x with
  | nil => simp [along, backward]
  | cons a p ih =>
    have e : backward (a :: p) = backward p ++ [rev a] := by simp [backward]
    obtain ⟨h₁, h₂⟩ := ih (x + shift N a)
    rw [e, start, join, h₁, h₂, endAt_append, h₂]
    simp [along, endAt]

def rotate (g : Frames N G) (U : Links N G) : Links N G :=
  fun p => g p.1 * U p * (g (step p.1 p.2))⁻¹

@[simp] theorem rotate_one (U : Links N G) : rotate 1 U = U := by
  funext p
  simp [rotate]

theorem rotate_mul (g h : Frames N G) (U : Links N G) :
    rotate (g * h) U = rotate g (rotate h U) := by
  funext p
  simp [rotate, mul_assoc]

theorem rotated_edge (g : Frames N G) (U : Links N G) (x : Site N) (a : Dir) :
    edge (rotate g U) x a = g x * edge U x a * (g (x + shift N a))⁻¹ := by
  rcases a with ⟨i, b⟩
  cases b
  · rfl
  · rw [edge_neg, edge_neg, add_shift_neg]
    simp only [rotate, step_prev]
    group

theorem rotated_word (g : Frames N G) (U : Links N G) (x : Site N) (p : List Dir) :
    along (rotate g U) x p = g x * along U x p * (g (endAt x p))⁻¹ := by
  induction p generalizing x with
  | nil => simp [along]
  | cons a p ih =>
    rw [along, along, start, rotated_edge, ih]
    group

theorem rotated_loop (g : Frames N G) (U : Links N G) (x : Site N)
    (p : List Dir) (hp : endAt x p = x) :
    along (rotate g U) x p = g x * along U x p * (g x)⁻¹ := by
  rw [rotated_word, hp]

end YMCSCertificates.Lattice
