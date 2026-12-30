module

public import HarmonicMap.SixSphere.SelfWRIntegral
import HarmonicMap.SixSphere.SelfG16Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The mixed radial residuals in (AK2)

III.5A.3 of `main.tex`. Both squared residuals are polynomials of
degree twelve in the radius. Their integrals are affine in its mean.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem ak_residual_first :
    ∃ c : ℕ → ℝ, (∀ r : ℝ,
      let x := 1 - r ^ 2
      let k := 1 + 0.10 * x
      let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
      let D := r * (39.6812 - 9.8865 * x)
      let V₀ := 30.15375 * r ^ 2 - 3.2385 * r ^ 4 - 0.14025 * r ^ 6
      let V := (-6) * lam - D + 0.75 * V₀
      (V + 0.0965 * V₀ + 31 * r) ^ 2 = ∑ j ∈ range 13, c j * r ^ j) ∧
      (∑ j ∈ range 13, c j * selfWRMoment (75 * Real.pi / 256) j) < 5.6 := by
  let c : ℕ → ℝ
    | 0 => 283.2489
    | 1 => -40.570398
    | 2 => -1022.5231398725
    | 3 => 406.112812683375
    | 4 => 1004.189088211062890625
    | 5 => -608.863425528525
    | 6 => -83.6711758508371875
    | 7 => 59.969857064025
    | 8 => 2.06329075945959375
    | 9 => 2.347482691125
    | 10 => 0.7235822449783125
    | 12 => 0.014094824242640625
    | _ => 0
  refine ⟨c, ?_, ?_⟩
  · intro r x k lam D V₀ V
    norm_num [sum_range_succ, c, V, V₀, lam, D, k, x]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    linarith only [self_radial_reference_bounds.1]

private theorem ak_residual_second :
    ∃ c : ℕ → ℝ, (∀ r : ℝ,
      let V₀ := 30.15375 * r ^ 2 - 3.2385 * r ^ 4 - 0.14025 * r ^ 6
      (V₀ - 26.775 * r) ^ 2 = ∑ j ∈ range 13, c j * r ^ j) ∧
      (∑ j ∈ range 13, c j * selfWRMoment (75 * Real.pi / 256) j) ≤ 2.70 ^ 2 := by
  let c : ℕ → ℝ
    | 2 => 716.900625
    | 3 => -1614.7333125
    | 4 => 909.2486390625
    | 5 => 173.421675
    | 6 => -195.30583875
    | 7 => 7.5103875
    | 8 => 2.029755375
    | 10 => 0.90839925
    | 12 => 0.0196700625
    | _ => 0
  refine ⟨c, ?_, ?_⟩
  · intro r V₀
    norm_num [sum_range_succ, c, V₀]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    linarith only [self_radial_reference_bounds.1]

/-- Squared radial norms of the two errors in the mixed coefficient of (AK2). -/
theorem self_ak_residual (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let x := fun t => 1 - r t ^ 2
    let k := fun t => 1 + 0.10 * x t
    let lam := fun t => 5.1 * k t ^ 2 - 4.5 * 0.68 * k t
    let D := fun t => r t * (39.6812 - 9.8865 * x t)
    let V₀ := fun t => 30.15375 * r t ^ 2 - 3.2385 * r t ^ 4 - 0.14025 * r t ^ 6
    let V := fun t => -6 * lam t - D t + 0.75 * V₀ t
    (∫ t, (V t + 0.0965 * V₀ t + 31 * r t) ^ 2 ∂ν) < 5.6 ∧
    (∫ t, (V₀ t - 26.775 * r t) ^ 2 ∂ν) ≤ 2.70 ^ 2 := by
  intro ν r x k lam D V₀ V
  obtain ⟨c, hc, h⟩ := ak_residual_first
  obtain ⟨d, hd, h'⟩ := ak_residual_second
  constructor
  · refine lt_of_eq_of_lt ?_ h
    exact (integral_congr_ae (ae_of_all ν fun t => hc (r t))).trans
      (self_wr_polynomial_integral a ha 13 c).1
  · refine le_of_eq_of_le ?_ h'
    exact (integral_congr_ae (ae_of_all ν fun t => hd (r t))).trans
      (self_wr_polynomial_integral a ha 13 d).1

end HarmonicMap
