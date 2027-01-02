module

public import YMCSCertificates.Band
public import YMCSCertificates.RealPowers

/-!
# Three Power Sums

The statement follows `lem:three` in `Chern_Simons_Limit.tex`.
The error bounds imply δ ≥ 0, and the proofs need no separate upper bound on δ.
-/

@[expose] public section

namespace YMCSCertificates.ThreePowers

/-- For a nonnegative summable sequence, the first three moments control
the band at 1/2, the trace at real times and the discarded tail.
Finite spectra may be padded by zeros. -/
theorem three_power_sums {w : ℕ → ℝ} {D δ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (h : ThreeNear (moment w) D δ) :
    ∃ I : Finset ℕ, IsBand w I ∧
      (∑' i, tail w I i) + (∑ i ∈ I, (w i - 1)^2) ≤ 16*δ ∧
      |(I.card : ℝ) - D| ≤ 35*δ ∧
      |∑ i ∈ I, (w i - 1)| ≤ 52*δ ∧
      (∀ d : ℤ, D = d → δ < 1/70 → (I.card : ℤ) = d) ∧
      (∀ x : ℝ, 1 ≤ x → x * Real.sqrt δ ≤ 1/8 →
        Summable (fun i => w i ^ x) ∧
        |(∑' i, w i ^ x) - D| ≤ 40 * (1 + x)^2 * δ) ∧
      (∀ x : ℝ, 1 ≤ x → Summable (fun i => tail w I i ^ x) ∧
        (∑' i, tail w I i ^ x) ≤ (16*δ) ^ x) := by
  obtain ⟨I, hi⟩ := band_exists hs
  obtain ⟨ht, hc, hd⟩ := three_estimates hw hs h hi
  refine ⟨I, hi, ht, hc, hd, ?_, ?_, fun _ hx => tail_powers hw hs h hi hx⟩
  · rintro d rfl hδ
    exact exact_count hw hs h hi hδ
  · intro x hx hu
    have p := powerData hw hs
    exact real_power_control hw ((abs_nonneg _).trans h.1)
      (fun m hm => (p.powers m hm).summable)
      (fun _ hm hv => line_control p h hm hv) hx hu

end YMCSCertificates.ThreePowers
