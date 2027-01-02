module

public import YMCSCertificates.PowerGrowth

/-!
# Counting the large transfer eigenvalues

This treats the powers 1, 2, 3 of the Chern–Simons limit manuscript
and the powers 2, 3, 4 in the initial trace estimate of the mass-gap manuscript.
All sums count repeated eigenvalues separately.
-/

@[expose] public section

noncomputable section
open Finset
namespace YMCSCertificates.ThreePowers

variable {w : ℕ → ℝ} {D δ : ℝ} {I : Finset ℕ} {n : ℕ}

def IsBand (w : ℕ → ℝ) (I : Finset ℕ) : Prop := ∀ i, i ∈ I ↔ 1/2 ≤ w i

theorem band_exists (hs : Summable w) : ∃ I, IsBand w I := by
  have h : {i | 1/2 ≤ w i}.Finite := by
    have h' := hs.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
    simpa [Filter.eventually_cofinite, not_lt] using h'
  exact ⟨h.toFinset, fun i => h.mem_toFinset⟩

private theorem onBand (I : Finset ℕ) (f : ℕ → ℝ) :
    HasSum (fun i => if i ∈ I then f i else 0) (∑ i ∈ I, f i) := by
  have h : HasSum (fun i => if i ∈ I then f i else (0 : ℝ))
      (∑ i ∈ I, if i ∈ I then f i else 0) :=
    hasSum_sum_of_ne_finset_zero (fun i hi => ite_eq_right hi)
  convert h using 1
  exact sum_congr rfl fun i hi => (ite_eq_left hi).symm

/-- Set the large entries to zero, retaining all remaining multiplicities. -/
def tail (w : ℕ → ℝ) (I : Finset ℕ) (i : ℕ) := if i ∈ I then 0 else w i

private theorem offBand (hs : Summable w) (I : Finset ℕ) : Summable (tail w I) := by
  have h : tail w I = Set.indicator {i | i ∉ I} w := by
    funext i
    by_cases hi : i ∈ I <;> simp [tail, Set.indicator, hi]
  rw [h]
  exact hs.indicator _

private theorem split_bound (hw : ∀ i, 0 ≤ w i) (hi : IsBand w I)
    (hn : 1 ≤ n) (hn' : n ≤ 2) (hs : Summable fun i => w i ^ n)
    {c : ℝ} (hc : HasSum (fun i => w i ^ n * (w i - 1)^2) c) (he : c ≤ 4*δ) :
    (∑' i, tail (fun j => w j ^ n) I i) + (∑ i ∈ I, (w i - 1)^2) ≤ 16*δ := by
  have h := (offBand hs I).hasSum.add (onBand I fun i => (w i - 1)^2)
  refine (hasSum_le ?_ h (hc.mul_left 4)).trans (by linarith only [he])
  intro i
  simp only [tail]
  split_ifs with hmem
  · have hhalf := (hi i).mp hmem
    have hl : 1 ≤ 4 * w i ^ n := by
      have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> nlinarith
    rw [zero_add, ← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) hl
  · have hhalf := lt_of_not_ge (mt (hi i).mpr hmem)
    have hl : 1 ≤ 4 * (w i - 1)^2 := by nlinarith
    rw [add_zero, mul_left_comm]
    exact le_mul_of_one_le_right (pow_nonneg (hw i) _) hl

private theorem count_bound {f : ℕ → ℝ} {A c B : ℝ}
    (hf : HasSum f A) (hc : HasSum (fun i => w i ^ n * (w i - 1)^2) c)
    (hp : ∀ i, |(if i ∈ I then (1 : ℝ) else 0) - f i| ≤ B * (w i ^ n * (w i - 1)^2)) :
    |(I.card : ℝ) - A| ≤ B * c := by
  have h : HasSum (fun i => if i ∈ I then (1 : ℝ) else 0) (I.card : ℝ) := by
    simpa using onBand I (fun _ => 1)
  have u := h.sub hf
  have v := hc.mul_left B
  exact abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (hp i)).1) v.neg u,
    hasSum_le (fun i => (abs_le.mp (hp i)).2) u v⟩

/-- The three estimates in equation `eq:three`. -/
theorem three_estimates (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (h : ThreeNear (moment w) D δ) (hi : IsBand w I) :
    (∑' i, tail w I i) + (∑ i ∈ I, (w i - 1)^2) ≤ 16*δ ∧
    |(I.card : ℝ) - D| ≤ 35*δ ∧ |∑ i ∈ I, (w i - 1)| ≤ 52*δ := by
  have p := powerData hw hs
  obtain ⟨hc, he⟩ := small_defect p h
  have hsplit := split_bound hw hi (by decide : 1 ≤ 1) (by decide)
    (p.powers 1 one_pos).summable (curvature_sum p one_pos) he
  simp only [pow_one] at hsplit
  have hfirst : HasSum w (moment w 1) := by simpa only [pow_one] using p.powers 1 one_pos
  have hf := (hfirst.mul_left 2).sub (p.powers 2 (by decide))
  have hcount := count_bound (I := I) (B := 8) hf (curvature_sum p one_pos) (by
    intro i
    simp only [pow_one]
    split_ifs with hmem
    · have hz := (hi i).mp hmem
      have hsq := mul_le_mul_of_nonneg_right (show 1 ≤ 8 * w i by linarith)
        (sq_nonneg (w i - 1))
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (w i - 1)]
    · have hz := lt_of_not_ge (mt (hi i).mpr hmem)
      have hsq := mul_le_mul_of_nonneg_left (show 2 ≤ 8 * (w i - 1)^2 by nlinarith) (hw i)
      apply abs_le.mpr
      constructor <;> nlinarith [hw i])
  have hcard : |(I.card : ℝ) - D| ≤ 35*δ := by
    rw [abs_le] at hcount ⊢
    constructor <;> linarith only [hcount, he, abs_le.mp h.1, abs_le.mp h.2.1]
  refine ⟨hsplit, hcard, ?_⟩
  have htotal : (∑' i, tail w I i) + (∑ i ∈ I, w i) = moment w 1 := by
    apply HasSum.unique _ hfirst
    refine ((offBand hs I).hasSum.add (onBand I w)).congr_fun ?_
    intro i
    simp only [tail]
    split_ifs <;> simp
  have htail : 0 ≤ ∑' i, tail w I i :=
    tsum_nonneg (fun i => by
      unfold tail
      split <;> simp [hw i])
  have hsq : 0 ≤ ∑ i ∈ I, (w i - 1)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, abs_le]
  constructor <;> linarith only [htotal, htail, hsq, hsplit, abs_le.mp h.1, abs_le.mp hcard]

theorem exact_count (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    {d : ℤ} (h : ThreeNear (moment w) d δ) (hi : IsBand w I) (hδ : δ < 1/70) :
    (I.card : ℤ) = d := by
  have hcard := (three_estimates hw hs h hi).2.1
  have bound : |(I.card : ℝ) - d| < 1 := by linarith
  have hint : |(I.card : ℤ) - d| < 1 := by exact_mod_cast bound
  rw [abs_lt] at hint
  omega

/-- The small eigenvalues contribute at most the first tail mass raised to `x`. -/
theorem tail_powers (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (h : ThreeNear (moment w) D δ) (hi : IsBand w I) {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun i => tail w I i ^ x) ∧ (∑' i, tail w I i ^ x) ≤ (16*δ) ^ x := by
  have hs' := offBand hs I
  have ht : ∀ i, 0 ≤ tail w I i := by
    intro i
    unfold tail
    split <;> simp [hw i]
  let t := ∑' i, tail w I i
  have ht0 : 0 ≤ t := tsum_nonneg ht
  have ht1 : t ≤ 16*δ := (le_add_of_nonneg_right
    (sum_nonneg (s := I) (f := fun i => (w i - 1)^2) fun _ _ => sq_nonneg _)).trans
      (three_estimates hw hs h hi).1
  have hx' := sub_nonneg.mpr hx
  have he (y : ℝ) (hy : 0 ≤ y) : y ^ x = y * y ^ (x-1) := by
    exact (congrArg (fun r : ℝ => y ^ r) (show x = 1 + (x-1) by ring)).trans
      ((Real.rpow_add_of_nonneg hy zero_le_one hx').trans (by rw [Real.rpow_one]))
  have hb (i : ℕ) : tail w I i ^ x ≤ tail w I i * t ^ (x-1) := by
    rw [he _ (ht i)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ht i) (hs'.le_tsum i (fun j _ => ht j)) hx') (ht i)
  have hg := Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (ht i) x)
    hb (hs'.mul_right (t ^ (x-1)))
  refine ⟨hg, (hasSum_le hb hg.hasSum (hs'.hasSum.mul_right _)).trans ?_⟩
  change t * t ^ (x-1) ≤ _
  rw [← he _ ht0]
  exact Real.rpow_le_rpow ht0 ht1 (by linarith)

/-- The power-sum step of `mid:initial` uses the next three moments.
The polynomial 3z² − 2z³ gives a count error of 53δ, which implies 133δ for δ ≥ 0. -/
theorem initial_trace_estimates (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (h₂ : |moment w 2 - D| ≤ δ) (h₃ : |moment w 3 - D| ≤ δ)
    (h₄ : |moment w 4 - D| ≤ δ) (hi : IsBand w I) :
    (∑' i, w i ^ 2 * (w i - 1)^2) ≤ 4*δ ∧
    (∑' i, tail (fun j => w j ^ 2) I i) + (∑ i ∈ I, (w i - 1)^2) ≤ 16*δ ∧
    |(I.card : ℝ) - D| ≤ 53*δ := by
  have p := powerData hw hs
  have hq := p.powers 2 (by decide)
  have hc := curvature_sum p (by decide : 0 < 2)
  have he : moment w 4 - 2 * moment w 3 + moment w 2 ≤ 4*δ := by
    linarith only [abs_le.mp h₂, abs_le.mp h₃, abs_le.mp h₄]
  refine ⟨hc.tsum_eq.trans_le he,
    split_bound hw hi (by decide) le_rfl hq.summable hc he, ?_⟩
  have hf := (hq.mul_left 3).sub ((p.powers 3 (by decide)).mul_left 2)
  have hcount := count_bound (I := I) (B := 12) hf hc (by
    intro i
    have hz := hw i
    split_ifs with hmem
    · have ht := (hi i).mp hmem
      rw [show 1 - (3*w i^2 - 2*w i^3) = (1+2*w i)*(w i - 1)^2 by ring,
        abs_of_nonneg (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    · have ht := lt_of_not_ge (mt (hi i).mpr hmem)
      rw [zero_sub, abs_neg, show 3*w i^2 - 2*w i^3 = w i^2*(3-2*w i) by ring,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith)), mul_left_comm 12]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _))
  rw [abs_le] at hcount ⊢
  constructor <;> linarith only [hcount, he, abs_le.mp h₂, abs_le.mp h₃]

end YMCSCertificates.ThreePowers
