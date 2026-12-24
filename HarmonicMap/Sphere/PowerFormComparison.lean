module

public import HarmonicMap.Sphere.PowerFormMoments

/-!
# The comparison field for the variance bound

`main.tex` lines 3640–3670: the function with the denominator `1 + s + ε`, whose mean is zero. It
bounds the part of the variance of `φ` that is not a polynomial in `s = φ² - 1`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `1 + s + ε > 0` on the sphere, since `1 + s = ∑ (1 + p_i) ξ_i² ≥ 0`. -/
theorem lengthTest_denom_pos {p : Fin 7 → ℝ} (hp : ∀ i, -1 ≤ p i) {ε : ℝ} (hε : 0 < ε)
    (ξ : sphere (0 : 𝔼 6) 1) : 0 < 1 + powerForm p 1 ↑ξ + ε := by
  have h1 : (1 : ℝ) + powerForm p 1 ↑ξ = ∑ i, (1 + p i) * (↑ξ : 𝔼 6) i ^ 2 := by
    have hsum : ∑ i, (1 + p i) * (↑ξ : 𝔼 6) i ^ 2
        = (∑ i, (↑ξ : 𝔼 6) i ^ 2) + ∑ i, p i * (↑ξ : 𝔼 6) i ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, sum_sq_sphere ξ]
    simp only [powerForm, pow_one]
  rw [h1]
  have : 0 ≤ ∑ i, (1 + p i) * (↑ξ : 𝔼 6) i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hp i]) (sq_nonneg _)
  linarith

/-- `T5`, the comparison test field, has mean zero (`main.tex` lines 3640–3660). -/
theorem zeroMean_lengthTest {p : Fin 7 → ℝ} (hp : ∀ i, -1 ≤ p i) (h0 : ∑ i, p i = 0) {d ε : ℝ}
    (hd : ∑ i, p i ^ 2 = 7 * d) (hε : 0 < ε) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        -(5 / 2) * powerForm p 1 ↑ξ / (1 + powerForm p 1 ↑ξ + ε)
        - (2 * powerForm p 1 ↑ξ + 1) * (d - powerForm p 1 ↑ξ) / (1 + powerForm p 1 ↑ξ + ε) ^ 2
        - 4 / 7 * (1 + powerForm p 1 ↑ξ) * (d - powerForm p 1 ↑ξ) ^ 2
          / (1 + powerForm p 1 ↑ξ + ε) ^ 3
        + 4 / 7 * (∑ i, (1 + p i) * (p i - d) ^ 2 * (↑ξ : 𝔼 6) i ^ 2)
          / (1 + powerForm p 1 ↑ξ + ε) ^ 3) (sphereMeasure (𝔼 6)) ∧
      ∫ ξ, (-(5 / 2) * powerForm p 1 ↑ξ / (1 + powerForm p 1 ↑ξ + ε)
          - (2 * powerForm p 1 ↑ξ + 1) * (d - powerForm p 1 ↑ξ) / (1 + powerForm p 1 ↑ξ + ε) ^ 2
          - 4 / 7 * (1 + powerForm p 1 ↑ξ) * (d - powerForm p 1 ↑ξ) ^ 2
            / (1 + powerForm p 1 ↑ξ + ε) ^ 3
          + 4 / 7 * (∑ i, (1 + p i) * (p i - d) ^ 2 * (↑ξ : 𝔼 6) i ^ 2)
            / (1 + powerForm p 1 ↑ξ + ε) ^ 3) ∂(sphereMeasure (𝔼 6)) = 0 := by
  have hu := lengthTest_denom_pos hp hε
  -- F = 1/u and F = 1/u², with derivatives
  have hFa : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, ContDiffAt ℝ ∞ (fun t => (1 + t + ε)⁻¹)
      (powerForm p 1 ξ) := fun ξ hξ =>
    ((contDiffAt_const.add contDiffAt_id).add contDiffAt_const).inv (hu ⟨ξ, hξ⟩).ne'
  have hFa' : ∀ ξ ∈ sphere (0 : 𝔼 6) 1,
      HasDerivAt (fun t => (1 + t + ε)⁻¹) (-1 / (1 + powerForm p 1 ξ + ε) ^ 2)
        (powerForm p 1 ξ) := by
    intro ξ hξ
    have hc : HasDerivAt (fun t : ℝ => 1 + t + ε) 1 (powerForm p 1 ξ) := by
      simpa using ((hasDerivAt_id (powerForm p 1 ξ)).const_add 1).add_const ε
    exact hc.inv (hu ⟨ξ, hξ⟩).ne'
  have hFb : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, ContDiffAt ℝ ∞ (fun t => ((1 + t + ε) ^ 2)⁻¹)
      (powerForm p 1 ξ) := fun ξ hξ =>
    (((contDiffAt_const.add contDiffAt_id).add contDiffAt_const).pow 2).inv
      (pow_ne_zero 2 (hu ⟨ξ, hξ⟩).ne')
  have hFb' : ∀ ξ ∈ sphere (0 : 𝔼 6) 1,
      HasDerivAt (fun t => ((1 + t + ε) ^ 2)⁻¹) (-2 / (1 + powerForm p 1 ξ + ε) ^ 3)
        (powerForm p 1 ξ) := by
    intro ξ hξ
    have hc : HasDerivAt (fun t : ℝ => 1 + t + ε) 1 (powerForm p 1 ξ) := by
      simpa using ((hasDerivAt_id (powerForm p 1 ξ)).const_add 1).add_const ε
    have hune : (1 + powerForm p 1 ξ + ε) ≠ 0 := (hu ⟨ξ, hξ⟩).ne'
    convert (hc.pow 2).inv (pow_ne_zero 2 hune) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  obtain ⟨hI, hJ⟩ := zeroMean_add_smul
    (zeroMean_add_smul
      (zeroMean_powerForm_ibp (F := fun t => (1 + t + ε)⁻¹) (F' := fun t => -1 / (1 + t + ε) ^ 2)
        p 1 hFa hFa')
      (zeroMean_powerForm_ibp (F := fun t => ((1 + t + ε) ^ 2)⁻¹)
        (F' := fun t => -2 / (1 + t + ε) ^ 3) p 1 hFb hFb') (3 / 14) ((2 * d + ε) / 7))
    (zeroMean_powerForm_ibp (F := fun t => ((1 + t + ε) ^ 2)⁻¹)
      (F' := fun t => -2 / (1 + t + ε) ^ 3) p 2 hFb hFb') 1 (-1 / 7)
  -- expand the comparison sum S
  have hS : ∀ ξ : sphere (0 : 𝔼 6) 1,
      ∑ i, (1 + p i) * (p i - d) ^ 2 * (↑ξ : 𝔼 6) i ^ 2
      = powerForm p 3 ↑ξ + (1 - 2 * d) * powerForm p 2 ↑ξ + (d ^ 2 - 2 * d) * powerForm p 1 ↑ξ
        + d ^ 2 := by
    intro ξ
    have key : ∑ i, (1 + p i) * (p i - d) ^ 2 * (↑ξ : 𝔼 6) i ^ 2
        = (∑ i, p i ^ 3 * (↑ξ : 𝔼 6) i ^ 2) + (1 - 2 * d) * (∑ i, p i ^ 2 * (↑ξ : 𝔼 6) i ^ 2)
          + (d ^ 2 - 2 * d) * (∑ i, p i ^ 1 * (↑ξ : 𝔼 6) i ^ 2)
          + d ^ 2 * (∑ i, (↑ξ : 𝔼 6) i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [key, sum_sq_sphere ξ, mul_one]
    rfl
  refine ⟨hI.congr (Filter.Eventually.of_forall fun ξ => ?_),
    (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)).trans hJ⟩
  · have hune : (1 + powerForm p 1 ↑ξ + ε) ≠ 0 := (hu ξ).ne'
    simp only [pow_one, h0, hd, hS ξ]
    field_simp
    ring
  · have hune : (1 + powerForm p 1 ↑ξ + ε) ≠ 0 := (hu ξ).ne'
    simp only [pow_one, h0, hd, hS ξ]
    field_simp
    ring

end HarmonicMap
