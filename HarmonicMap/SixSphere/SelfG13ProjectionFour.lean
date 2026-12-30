module

public import HarmonicMap.SixSphere.SelfProjection
import HarmonicMap.SixSphere.DegreeSums

/-!
# The fourth-degree projection in (G13)

III.1.21, `main.tex` lines 9324–9335. Bound the quadratic moment
in (Q4) by the chord on the interval from .10 to 1.754.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The normalized quadratic to quartic pairing for the final stress test. -/
theorem self_g_thirteen_q_four {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hl : 0.10 ≤ x (Fin.last 6)) (_hl' : x (Fin.last 6) ≤ 0.16)
    (_h₆ : 0.553 ≤ x 5) (hX : x 0 ≤ 1.754) (hd : spread x ≤ 0.194)
    (_hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let D := sixHarmonics u x
    D.N 2 ^ 2 ≤ D.q 2 * D.q 4 * 0.086 := by
  intro D
  obtain ⟨ω, hω, -, hsum, hθ, -, hzero, -, -, -, -, hN⟩ := self_quadratic_projection hF hs ht
  have hq (j : ℕ) (hj : j ≠ 1) : D.q j = degreeMass u j / D.t := ite_eq_right hj
  have ht' : 0 < D.t := sub_pos.mpr ht
  have hnn (j : ℕ) (hj : j ≠ 1) : 0 ≤ D.q j := by
    rw [hq j hj]
    exact div_nonneg ((degreeMass_sums hu).2.2.2.2 j) ht'.le
  have hw : ∑ i, ω i ≤ 1 := by
    by_cases h : D.q 2 = 0
    · rw [hq 2 (by decide), div_eq_zero_iff] at h
      simp only [hzero (h.resolve_right ht'.ne'), sum_const_zero, zero_le_one]
    · exact (hsum h).le
  have hx (i) : 0.10 ≤ x i := hl.trans (hF.antitone (Fin.le_last i))
  have hθ₀ : 0 ≤ D.θ := by
    rw [show D.θ = ∑ i, x i * ω i from hθ]
    exact sum_nonneg fun i _ => mul_nonneg (le_trans (by norm_num) (hx i)) (hω i)
  have hc : (∑ i, (1 - x i) ^ 2 * ω i) ≤ 0.8246 - 0.146 * D.θ := by
    have he (i) : (1 - x i) ^ 2 ≤ 0.8246 - 0.146 * x i := by
      have hm := (hF.antitone (Fin.zero_le i)).trans hX
      linarith only [mul_nonneg (sub_nonneg.mpr (hx i)) (sub_nonneg.mpr hm)]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i) (hω i)).trans ?_
    simp only [sub_mul, mul_assoc, sum_sub_distrib, ← Finset.mul_sum]
    rw [show D.θ = ∑ i, x i * ω i from hθ]
    linarith only [hw]
  refine hN.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hnn 2 (by decide))
    (hnn 4 (by decide))))
  change 0.098 * spread x + 0.106 * min (spread x) D.θ +
    0.056 * (∑ i, (1 - x i) ^ 2 * ω i) - 0.020 * (1 - D.θ) ^ 2 ≤ 0.086
  linarith only [hd, min_le_left (spread x) D.θ, hc, hθ₀, sq_nonneg (1 - D.θ)]

end HarmonicMap
