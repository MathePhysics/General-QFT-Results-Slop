module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Three Power Sums for real exponents

We interpolate the integer estimates by convexity in the exponent.
This part of `lem:three` in Section 2 of the Chern–Simons limit manuscript
does not require a Taylor estimate near each eigenvalue.
-/

@[expose] public section

namespace YMCSCertificates.ThreePowers

private lemma chord {z a b c : ℝ} (hz : 0 ≤ z) (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (c - a) * z ^ b ≤ (c - b) * z ^ a + (b - a) * z ^ c := by
  rcases hz.eq_or_lt with h | h
  · subst z
    rw [Real.zero_rpow ha.ne', Real.zero_rpow (ha.trans_le hab).ne',
        Real.zero_rpow ((ha.trans_le hab).trans_le hbc).ne']
    simp
  rcases hab.eq_or_lt with h₁ | h₁
  · subst b
    simp
  rcases hbc.eq_or_lt with h₂ | h₂
  · subst c
    simp
  have hs := (convexOn_rpow_left h).slope_mono_adjacent
    (Set.mem_univ a) (Set.mem_univ c) h₁ h₂
  have hq := (div_le_div_iff₀ (sub_pos.mpr h₁) (sub_pos.mpr h₂)).mp hs
  linarith only [hq]

private lemma sum_chord {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i)
    {a b c D : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (sa : Summable fun i => z i ^ a) (sb : Summable fun i => z i ^ b)
    (sc : Summable fun i => z i ^ c) :
    (c - a) * ((∑' i, z i ^ b) - D) ≤ (c - b) * ((∑' i, z i ^ a) - D) +
      (b - a) * ((∑' i, z i ^ c) - D) := by
  have he := hasSum_le (fun i => chord (hz i) ha hab hbc)
    (sb.hasSum.mul_left (c - a))
    ((sa.hasSum.mul_left (c - b)).add (sc.hasSum.mul_left (b - a)))
  linarith only [he]

/-- Interpolating integer returns gives the real-time estimate in Three Power Sums,
with the numerical constant 40. The bound uses only moments up to ⌈x⌉ + 1 and the
first three moments. -/
theorem real_power_control {z : ℕ → ℝ} {D δ : ℝ}
    (hz : ∀ i, 0 ≤ z i) (hδ : 0 ≤ δ)
    (hs : ∀ m : ℕ, 0 < m → Summable (fun i => z i ^ m))
    (hn : ∀ m : ℕ, 0 < m → 4 * (m : ℝ)^2 * δ ≤ 1 →
      |(∑' i, z i ^ m) - D| ≤ 8 * (m : ℝ)^2 * δ)
    {x : ℝ} (hx : 1 ≤ x) (hu : x * Real.sqrt δ ≤ 1/8) :
    Summable (fun i => z i ^ x) ∧
    |(∑' i, z i ^ x) - D| ≤ 40 * (1 + x)^2 * δ := by
  have hx0 : 0 < x := by linarith
  let m := ⌈x⌉₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmx : x < (m : ℝ) := by
    dsimp [m]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.le_ceil x]
  have hmx' : (m : ℝ) ≤ x + 2 := by
    dsimp [m]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hx0.le]
  have hmax : (m : ℝ) ≤ 3 * x := by linarith
  have useNat (n : ℕ) (hn0 : 0 < n) (h : (n : ℝ) ≤ 3 * x) :
      |(∑' i, z i ^ (n : ℝ)) - D| ≤ 8 * (n : ℝ)^2 * δ := by
    simp only [Real.rpow_natCast]
    apply hn n hn0
    have hn1 : (n : ℝ) * Real.sqrt δ ≤ 1/2 := by
      linarith only [hu, mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg δ)]
    have hsq := pow_le_pow_left₀ (by positivity) hn1 2
    rw [mul_pow, Real.sq_sqrt hδ] at hsq
    linarith only [hsq]
  have natSum (n : ℕ) (hn0 : 0 < n) : Summable fun i => z i ^ (n : ℝ) := by
    simpa only [Real.rpow_natCast] using hs n hn0
  have s1 : Summable fun i => z i ^ (1 : ℝ) := by simpa only [Nat.cast_one] using natSum 1 (by decide)
  have s2 : Summable fun i => z i ^ (2 : ℝ) := by simpa only [Nat.cast_ofNat] using natSum 2 (by decide)
  have s3 : Summable fun i => z i ^ (3 : ℝ) := by simpa only [Nat.cast_ofNat] using natSum 3 (by decide)
  have sm := natSum m hm
  have sx : Summable fun i => z i ^ x := by
    refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hz i) _) ?_ (s1.add sm)
    intro i
    change z i ^ x ≤ z i ^ (1 : ℝ) + z i ^ (m : ℝ)
    rcases (hz i).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hx0.ne']
      positivity
    rcases le_total (z i) 1 with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_ge h h1 hx).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg h.le _))
    exact (Real.rpow_le_rpow_of_exponent_le h1 hmx.le).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg h.le _))
  refine ⟨sx, abs_le.mpr ?_⟩
  have e1 : |(∑' i, z i ^ (1 : ℝ)) - D| ≤ 8 * δ := by
    simpa using useNat 1 (by decide) (by norm_num; linarith)
  have e2 : |(∑' i, z i ^ (2 : ℝ)) - D| ≤ 32 * δ := by
    convert useNat 2 (by decide) (by norm_num; linarith) using 1
    norm_num
  have e3 : |(∑' i, z i ^ (3 : ℝ)) - D| ≤ 72 * δ := by
    convert useNat 3 (by decide) (by norm_num; linarith) using 1
    norm_num
  constructor
  · rcases le_total x 2 with xle | xge
    · have h := sum_chord (D := D) hz hx0 xle (by norm_num : (2 : ℝ) ≤ 3) sx s2 s3
      have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp e2).1 (by linarith : 0 ≤ 3 - x)
      have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp e3).2 (by linarith : 0 ≤ 2 - x)
      have f : 32 * (3 - x) + 72 * (2 - x) ≤ 40 * (1 + x)^2 := by
        nlinarith only [hx, sq_nonneg (x - 1)]
      linarith only [h, h₂, h₃, mul_le_mul_of_nonneg_right f hδ]
    · have h := sum_chord (D := D) hz (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (1 : ℝ) ≤ 2) xge s1 s2 sx
      have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp e1).2 (sub_nonneg.mpr xge)
      have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp e2).1 (sub_nonneg.mpr hx)
      have f : 32 * (x - 1) + 8 * (x - 2) ≤ 40 * (1 + x)^2 := by
        nlinarith only [hx, sq_nonneg x]
      linarith only [h, h₁, h₂, mul_le_mul_of_nonneg_right f hδ]
  · have h := sum_chord (D := D) hz (by norm_num : (0 : ℝ) < 1) hx hmx.le s1 sx sm
    have e : 8 * (m : ℝ)^2 * δ ≤ 40 * (1 + x)^2 * δ := by
      apply mul_le_mul_of_nonneg_right _ hδ
      have w := pow_le_pow_left₀ (Nat.cast_nonneg m) hmx' 2
      nlinarith only [w, hx, sq_nonneg x]
    have u : 8 * δ ≤ 40 * (1 + x)^2 * δ := by
      apply mul_le_mul_of_nonneg_right _ hδ
      nlinarith only [hx, sq_nonneg x]
    have h₁ := mul_le_mul_of_nonneg_left ((abs_le.mp e1).2.trans u) (sub_nonneg.mpr hmx.le)
    have hₘ := mul_le_mul_of_nonneg_left ((abs_le.mp (useNat m hm hmax)).2.trans e)
      (sub_nonneg.mpr hx)
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) - 1 by linarith)
    linarith only [h, h₁, hₘ]

end YMCSCertificates.ThreePowers
