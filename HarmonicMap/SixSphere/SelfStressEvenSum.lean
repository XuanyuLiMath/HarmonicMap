module

public import HarmonicMap.SixSphere.SelfStressHigh
public import HarmonicMap.SixSphere.SelfStressAdjacent
public import HarmonicMap.SixSphere.SelfStressPayments
import HarmonicMap.SixSphere.EvenSums

/-!
# The even harmonic sum in the full stress comparisons

III.1.16, `main.tex` lines 8383–8427. Combine the higher diagonal
terms with the corrected adjacent pairs. The concentration threshold
is needed only for nonzero quadratic mass.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem stress_even_balance {b U T A p c q h h' r r' q₄ q₆ S : ℝ}
    (hq : p * q ≤ c * q) (h4 : h ≤ h') (h6 : r ≤ r') (hq4 : 0 ≤ q₄) (hq6 : 0 ≤ q₆)
    (hh : h' * q₄ + r' * q₆ + S ≤ -b * U + T)
    (ha : -(p * q + h * q₄ + r * q₆ + S) ≤ A) :
    0 ≤ c * q - b * U + T + A := by
  linarith only [hq, hh, ha, mul_le_mul_of_nonneg_right h4 hq4, mul_le_mul_of_nonneg_right h6 hq6]

/-- In either stress row the even terms cover the diagonal charges and
the adjacent losses with the correction to (AC). -/
theorem self_stress_even_sum {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {H β τ α c' q₀ u₀ : ℝ}
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ α = 0.90 ∧ c' = 0.240975 ∧ q₀ = 0.715 ∧ u₀ = 1.15 ∧
              x 0 ≤ 1.89 ∧ spread x ≤ 0.25 ∧ 0.57375 ≤ H ∧ H ≤ 0.641 ∧
              ((sixHarmonics u x).q 2 ≠ 0 → 0.20 ≤ (sixHarmonics u x).θ)) ∨
            (β = 0.48 ∧ τ = 0.0475 ∧ α = 0.72 ∧ c' = 0.3024 ∧ q₀ = 0.68 ∧ u₀ = 0.95 ∧
              x 0 ≤ 1.693 ∧ spread x ≤ 0.08 ∧ 0.648 ≤ H ∧ H ≤ 0.717 ∧
              ((sixHarmonics u x).q 2 ≠ 0 → 0.42 ≤ (sixHarmonics u x).θ))) :
    let D := sixHarmonics u x
    let a : ℝ := 0.60
    let γ : ℝ := 0
    let Q : ℝ := 0.44
    let G := 0.36 + β * (0.756 - 7 * τ)
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let Dm := (110 * L + 5 * J) / 7
    let QC := fun α : ℝ =>
      8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (Dm - α * Dm)) * D.θ
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * (G - c' / 8) - 52.5 * L - 2 * J
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    0 ≤ (QC α + c' * (4 / 11) * (1 - D.θ) - q₀) * D.q 2 - (G * 0.265 * spread x + u₀) * D.U +
      (∑' i, tail (2 * i + 4)) + (∑' i, A (2 * i + 2) * D.N (2 * i + 2)) := by
  intro D a γ Q G L J Dm QC A tail
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  let P := 0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * D.θ
  let K := QC α + c' * (4 / 11) * (1 - D.θ) - q₀
  rcases hrow with ⟨hβ, hτ, hα, hc, hq₀, hu₀, hX, hd, hH, hH', hθ⟩ |
    ⟨hβ, hτ, hα, hc, hq₀, hu₀, hX, hd, hH, hH', hθ⟩
  · have hp := fun {θ : ℝ} (hz : 0.20 ≤ θ) =>
      self_stress_payments (p₂ := 114.4) (p₄ := 15.6) (k₄ := 4.62) (k₆ := 2.50) (C₄ := 5.22)
        (.inl ⟨hβ, hτ, hα, hc, hq₀, rfl, rfl, rfl, rfl, rfl, hX, hd, hz, hH, hH'⟩)
    obtain ⟨h4, h6, h46, -⟩ := hp le_rfl
    have h2 : 114.4 / (12 * H + 4.62) * P * D.q 2 ≤ K * D.q 2 := by
      by_cases h : D.q 2 = 0
      · rw [h, mul_zero, mul_zero]
      exact mul_le_mul_of_nonneg_right (hp (hθ h)).2.2.2 (hq 2)
    have h6' : 42 * H + 2.50 + 1 ≤ 42 * H + 3.50 := by linarith only []
    exact stress_even_balance h2 h46 h6' (hq 4) (hq 6)
      (self_stress_high hu hharm hF hs ht (k₄ := 5.22) (k₆ := 3.50)
        (.inl ⟨hβ, hτ, hu₀, rfl, rfl, hX, hd, hH⟩))
      (self_stress_adjacent hu hharm hF hs ht (p₂ := 114.4) (p₄ := 15.6)
        (.inl ⟨hβ, hτ, hc, hX, rfl, rfl⟩) h4 h6)
  · have hp := fun {θ : ℝ} (hz : 0.42 ≤ θ) =>
      self_stress_payments (p₂ := 123) (p₄ := 13.7) (k₄ := 5) (k₆ := 2.8) (C₄ := 5.6)
        (.inr ⟨hβ, hτ, hα, hc, hq₀, rfl, rfl, rfl, rfl, rfl, hX, hd, hz, hH, hH'⟩)
    obtain ⟨h4, h6, h46, -⟩ := hp le_rfl
    have h2 : 123 / (12 * H + 5) * P * D.q 2 ≤ K * D.q 2 := by
      by_cases h : D.q 2 = 0
      · rw [h, mul_zero, mul_zero]
      exact mul_le_mul_of_nonneg_right (hp (hθ h)).2.2.2 (hq 2)
    have h6' : 42 * H + 2.8 + 1 ≤ 42 * H + 3.80 := by linarith only []
    rw [show (5.6 : ℝ) = 5.60 by norm_num] at h46
    exact stress_even_balance h2 h46 h6' (hq 4) (hq 6)
      (self_stress_high hu hharm hF hs ht (k₄ := 5.60) (k₆ := 3.80)
        (.inr ⟨hβ, hτ, hu₀, rfl, rfl, hX, hd, hH⟩))
      (self_stress_adjacent hu hharm hF hs ht (p₂ := 123) (p₄ := 13.7)
        (.inr ⟨hβ, hτ, hc, hX, rfl, rfl⟩) h4 h6)

end HarmonicMap
