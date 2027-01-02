module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
Adapted from Michael Douglas's YM–CS project, Lean/FiniteLevel/PowerGrowth.lean,
revision ebb1462b40c7b93972b9aa83b4efe8d8757b6583, under Apache 2.0.
This version takes the spectrum directly and derives the power sums from
summability. It has no dependence on the Wilson determinant regulator.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Real
namespace YMCSCertificates.ThreePowers

variable {Z w : ℕ → ℝ} {a u : ℝ} {m n : ℕ}

/-- Absolute transfer eigenvalues, repeated with multiplicity. -/
def moment (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑' i, w i ^ n

structure PowerData (Z w : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  powers : ∀ n : ℕ, 0 < n → HasSum (fun i => w i ^ n) (Z n)

theorem powerData (hw : ∀ i, 0 ≤ w i) (hs : Summable w) : PowerData (moment w) w := by
  refine ⟨hw, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun i => pow_nonneg (hw i) _) ?_
    (hs.mul_left ((∑' i, w i) ^ k))
  intro i
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw i)
    (hs.le_tsum i (fun j _ => hw j)) k) (hw i)

def ThreeNear (Z : ℕ → ℝ) (a u : ℝ) :=
  |Z 1-a| ≤ u ∧ |Z 2-a| ≤ u ∧ |Z 3-a| ≤ u

lemma curvature_sum (h : PowerData Z w) (p : 0 < n) :
    HasSum (fun i => w i ^ n * (w i - 1)^2) (Z (n+2) - 2*Z (n+1) + Z n) := by
  have b := ((h.powers (n+2) (by omega)).sub ((h.powers (n+1) (by omega)).mul_left 2)).add
    (h.powers n p)
  refine b.congr_fun ?_
  intro i
  ring

lemma small_defect (h : PowerData Z w) (b : ThreeNear Z a u) :
    HasSum (fun i => w i * (w i - 1)^2) (Z 3 - 2*Z 2 + Z 1) ∧
    Z 3 - 2*Z 2 + Z 1 ≤ 4*u := by
  constructor
  · simpa only [pow_one] using curvature_sum h one_pos
  linarith only [(abs_le.mp b.1).2,(abs_le.mp b.2.1).1,(abs_le.mp b.2.2).2]

lemma weight_bound (h : PowerData Z w) (b : ThreeNear Z a u)
    (p : 0 < m) (v : 4*(m:ℝ)^2*u ≤ 1) (i : ℕ) : w i ≤ 1+1/(m:ℝ) := by
  have t : (0:ℝ) < m := Nat.cast_pos.mpr p
  by_cases k : w i ≤ 1
  · exact k.trans (le_add_of_nonneg_right (by positivity))
  have k' := lt_of_not_ge k
  obtain ⟨g,q⟩ := small_defect h b
  have d : w i * (w i-1)^2 ≤ 4*u := (le_hasSum g i fun j _ => mul_nonneg (h.nonneg j)
    (sq_nonneg _)).trans q
  have e := (le_mul_of_one_le_left (sq_nonneg (w i-1)) k'.le).trans d
  have y : (w i - 1)^2 ≤ (1/(m:ℝ))^2 := by
    rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans (by linarith only [v])
  have z := le_of_sq_le_sq y (by positivity)
  linarith only [z]

lemma all_powers (h : PowerData Z w) (b : ThreeNear Z a u)
    (p : 0 < m) (v : 4*(m:ℝ)^2*u ≤ 1) (j : n ≤ m) (i : ℕ) : w i ^ n ≤ 3 := by
  have t : (0:ℝ) < m := Nat.cast_pos.mpr p
  have f : 1+1/(m:ℝ) ≤ exp (1/(m:ℝ)) := by rw [add_comm]; exact add_one_le_exp _
  calc
    _ ≤ exp (1/(m:ℝ)) ^ n :=
      pow_le_pow_left₀ (h.nonneg _) ((weight_bound h b p v i).trans f) n
    _ ≤ exp (1/(m:ℝ)) ^ m :=
      pow_le_pow_right₀ ((le_add_of_nonneg_right (by positivity)).trans f) j
    _ ≤ _ := by
      rw [← exp_nat_mul,mul_one_div,div_self t.ne']
      exact exp_one_lt_d9.le.trans (by norm_num)


lemma curve_control (h : PowerData Z w) (b : ThreeNear Z a u) (p : 0 < m)
    (v : 4*(m:ℝ)^2*u ≤ 1) (k : 0 < n) (j : n ≤ m) :
    0 ≤ Z (n+2) - 2*Z (n+1) + Z n ∧ Z (n+2) - 2*Z (n+1) + Z n ≤ 12*u := by
  have t := curvature_sum h k
  obtain ⟨g,q⟩ := small_defect h b
  refine ⟨(tsum_nonneg (fun i => mul_nonneg (pow_nonneg (h.nonneg i) _) (sq_nonneg _))).trans_eq t.tsum_eq,?_⟩
  refine (hasSum_le ?_ t (g.mul_left 3)).trans (by linarith only [q])
  intro i
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero k.ne'
  change w i ^ (d+1) * (w i - 1)^2 ≤ 3*(w i * (w i - 1)^2)
  rw [pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_right (all_powers h b p v (by omega : d ≤ m) i)
    (mul_nonneg (h.nonneg _) (sq_nonneg _))

theorem line_control (h : PowerData Z w) (b : ThreeNear Z a u)
    (p : 0 < m) (v : 4*(m:ℝ)^2*u ≤ 1) :
    |Z m - a| ≤ 8*(m:ℝ)^2*u := by
  have q := (abs_nonneg _).trans b.1
  have I (n : ℕ) (hn : 0 < n) (hn' : n ≤ m) :
      |Z n - a| ≤ 8*(n:ℝ)^2*u ∧ |Z (n+1)-Z n| ≤ 12*n*u := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases z : n = 0
      · subst n
        norm_num
        constructor
        · linarith only [b.1,q]
        · rw [abs_le]
          constructor <;> linarith only [(abs_le.mp b.1).1,(abs_le.mp b.1).2,
            (abs_le.mp b.2.1).1,(abs_le.mp b.2.1).2,q]
      obtain ⟨x,y⟩ := ih (by omega) (by omega)
      obtain ⟨i,t⟩ := curve_control h b p v (by omega : 0 < n) (by omega)
      have f := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) q
      rw [Nat.cast_succ]
      constructor
      · rw [abs_le]
        constructor <;> linarith only [(abs_le.mp x).1,(abs_le.mp x).2,
          (abs_le.mp y).1,(abs_le.mp y).2,f,q]
      · rw [abs_le]
        constructor <;> linarith only [i,t,(abs_le.mp y).1,(abs_le.mp y).2,q]
  exact (I m p le_rfl).1

end YMCSCertificates.ThreePowers
