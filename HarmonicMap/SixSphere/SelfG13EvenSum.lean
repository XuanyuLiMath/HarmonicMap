module

public import HarmonicMap.SixSphere.SelfStressHigh
public import HarmonicMap.SixSphere.SelfG13Adjacent
public import HarmonicMap.SixSphere.SelfG13Payments
import HarmonicMap.SixSphere.EvenSums

/-!
# Even terms in the improved stress comparison

III.1.21, `main.tex` lines 9263–9423. Combine the earlier high diagonal
bound with the adjusted adjacent costs. The angle is needed only for
nonzero quadratic mass.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- Stated once for its uses here and in `SelfCenteredEvenSum`, `SelfG14EvenSum`,
`SelfStressEvenSum`, `SelfZEvenSum`. -/
theorem self_g_thirteen_even_balance {b U T A p c q h h' r r' q₄ q₆ S : ℝ}
    (hq : p * q ≤ c * q) (h4 : h ≤ h') (h6 : r ≤ r') (hq4 : 0 ≤ q₄) (hq6 : 0 ≤ q₆)
    (hh : h' * q₄ + r' * q₆ + S ≤ -b * U + T)
    (ha : -(p * q + h * q₄ + r * q₆ + S) ≤ A) :
    0 ≤ c * q - b * U + T + A := by
  linarith only [hq, hh, ha, mul_le_mul_of_nonneg_right h4 hq4, mul_le_mul_of_nonneg_right h6 hq6]

/-- Nonnegativity of the even contribution after the new charges. -/
theorem self_g_thirteen_even_sum {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {H : ℝ}
    (hX : x 0 ≤ 1.754) (hd : spread x ≤ 0.194) (hH : 0.57375 ≤ H) (hH' : H ≤ 0.641)
    (hθ : (sixHarmonics u x).q 2 ≠ 0 → 0.22 ≤ (sixHarmonics u x).θ) :
    let D := sixHarmonics u x
    let a : ℝ := 0.60
    let γ : ℝ := 0
    let Q : ℝ := 0.44
    let G := 0.36 + 0.425 * (0.756 - 7 * 0.030)
    let L := 0.425 * a ^ 2
    let J := 18 * 0.425 * (a * (4.5 - 7.1 * a))
    let Dm := (110 * L + 5 * J) / 7
    let QC := fun α₀ : ℝ =>
      8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (Dm - α₀ * Dm)) * D.θ
    let A := fun j => 9 / 22 * Q * (cDegree j - 22) - 16 * (G - 0.2008125 / 8) - 52.5 * L - 2 * J
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + 0.3 * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - (0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24)
          + 8 * G + J + L * (36.25 + 12.5 / nuDegree j)) * D.M j
        - 5 * L * (contractionCost u j / D.t)
    0 ≤ (QC 0.90 + 0.2008125 * (4 / 11) * (1 - D.θ) - 0.78) * D.q 2 -
      (G * 0.265 * spread x + 1.15) * D.U +
      (∑' i, tail (2 * i + 4)) + (∑' i, A (2 * i + 2) * D.N (2 * i + 2)) := by
  intro D a γ Q G L J Dm QC A tail
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  let P := 0.098 * spread x + 0.036 + (0.146 + 0.056 * (x 0 - 2)) * D.θ
  let K := QC 0.90 + 0.2008125 * (4 / 11) * (1 - D.θ) - 0.78
  have hp := fun {θ : ℝ} (hz : 0.22 ≤ θ) =>
    self_g_thirteen_payments hX hd hz hH hH'
  obtain ⟨h4, h6, h46, -⟩ := hp le_rfl
  have h2 : 116.3 / (12 * H + 4.62) * P * D.q 2 ≤ K * D.q 2 := by
    by_cases h : D.q 2 = 0
    · rw [h, mul_zero, mul_zero]
    exact mul_le_mul_of_nonneg_right (hp (hθ h)).2.2.2 (hq 2)
  have h6' : 42 * H + 2.50 + 1 ≤ 42 * H + 3.50 := by linarith only []
  exact self_g_thirteen_even_balance h2 h46 h6' (hq 4) (hq 6)
    (self_stress_high hu hharm hF hs ht (β := 0.425) (τ := 0.030) (u₀ := 1.15)
      (k₄ := 5.22) (k₆ := 3.50)
      (.inl ⟨rfl, rfl, rfl, rfl, rfl, hX.trans (by norm_num), hd.trans (by norm_num), hH⟩))
    (self_g_thirteen_adjacent hu hharm hF hs ht hX h4 h6)

end HarmonicMap
