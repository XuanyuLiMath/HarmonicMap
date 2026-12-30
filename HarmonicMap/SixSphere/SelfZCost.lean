module

public import HarmonicMap.Defs.ComparisonCore
import HarmonicMap.SixSphere.AngularEnergy
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.MatchedTest
import HarmonicMap.SixSphere.MeanCoupling
import HarmonicMap.SixSphere.NormalizedFrame
import HarmonicMap.SixSphere.SelfZSlope

/-!
# Extra cost of the centered projection

For the estimate after (ZC) in `main.tex` III.1.13, use the centered slope
bound with factor `4 / 21`. This allows the whole nonconstant even mass
in that bound. Completing one square then uses the squared estimate from
(D1) directly.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem z_cost_scalar {a b t q U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hU : 0 ≤ U)
    (hZ : a ≤ t * (q + U) / 750) (h₁ : b ≤ t * (0.060 * q + 0.225 * U)) :
    10.3 * a + 10.8 * √a * √b ≤ t * (0.13 * q + 0.24 * U) := by
  have hmix : 10.8 * √a * √b ≤ 45 * a + 0.648 * b := by
    linarith only [sq_nonneg (√a - 0.12 * √b), Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith only [hmix, hZ, h₁, mul_nonneg ht hq, mul_nonneg ht hU]

/-- The centered first coefficient for an arbitrary signed diagonal correction.
The bound is linear in the weighted square sum, including the zero trial. -/
theorem self_z_centered_bound {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hu : IsSmoothLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (T : TestCoeffs)
    {M : ℝ} (hT : ∑ i, x i * T.p i ^ 2 ≤ M) :
    let D := sixHarmonics u x
    let W := corrMap u e T
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - sphereAverage u⟫ : ℝ)).adjoint (1 : ℝ)
    ‖Z‖ ^ 2 / 7 ≤ 4 / 21 * M * (D.t * (D.q 2 + D.U)) := by
  intro D W Z
  have ht₀ : 0 < D.t := sub_pos.mpr ht
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have hmass : (∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ) = D.t * (D.q 2 + D.U) := by
    change _ = (linkEnergy u - 6) * ((sixHarmonics u x).q 2 + (sixHarmonics u x).U)
    rw [mul_add, sixHarmonics_q (by norm_num), mul_div_cancel₀ _ (sub_pos.mpr ht).ne',
      (reducedScalar_relations hu x hs ht).2.1, (evenPart_mean hu).2]
    ring
  have hW : ∑ i, ‖W (e i)‖ ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) hT
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold W
    rw [corrMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      (normalized_frame hF hs).1, ite_eq_left rfl, mul_comm]
  have hz (i : Fin 7) : (⟪e i, Z⟫ : ℝ) =
      7 * ∫ ξ, ⟪(ξ : 𝔼), e i⟫ * ⟪W ξ, u ξ - sphereAverage u⟫ ∂μ :=
    self_z_centered hu W (e i)
  rw [← e.sum_sq_inner_right Z]
  simp only [hz]
  refine (sum_correction_slopes_le hu e W).trans ?_
  rw [hmass]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num))
    (mul_nonneg ht₀.le (add_nonneg (hq 2) hU))

/-- Absorb the two extra terms of (ZC), given the first projection estimate
from (D1). The correction weights enter only through their squared mass. -/
theorem self_z_cost {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hu : IsSmoothLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (T : TestCoeffs)
    (hT : ∑ i, x i * T.p i ^ 2 ≤ 0.007)
    (h₁ : let D := sixHarmonics u x
          firstHarmonicMass (evenContraction u) ≤ D.t * (0.060 * D.q 2 + 0.225 * D.U)) :
    let D := sixHarmonics u x
    let W := corrMap u e T
    let Z := (firstHarmonic fun ξ => (⟪W ξ, u ξ - sphereAverage u⟫ : ℝ)).adjoint (1 : ℝ)
    10.3 * (‖Z‖ ^ 2 / 7) +
      10.8 * √(‖Z‖ ^ 2 / 7) * √(firstHarmonicMass (evenContraction u)) ≤
        D.t * (0.13 * D.q 2 + 0.24 * D.U) := by
  intro D W Z
  have ht₀ : 0 < D.t := sub_pos.mpr ht
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have hZ : ‖Z‖ ^ 2 / 7 ≤ D.t * (D.q 2 + D.U) / 750 :=
    (self_z_centered_bound hu hF hs ht T hT).trans_eq (by ring)
  exact z_cost_scalar (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    ht₀.le (hq 2) hU hZ h₁

/-- Squared form of the estimate for the first projection in III.1.13.
Apply (D1) and discard the factor `1 - vStar` before separating the masses. -/
theorem self_z_cost_first {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    (hu : IsSmoothLink 6 6 u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hZ : (sixHarmonics u x).Z₀ ≤ 0.50) :
    let D := sixHarmonics u x
    firstHarmonicMass (evenContraction u) ≤ D.t * (0.060 * D.q 2 + 0.225 * D.U) := by
  intro D
  have ht₀ : 0 < D.t := sub_pos.mpr ht
  obtain ⟨-, -, -, -, -, -, hR⟩ := reducedScalar_relations hu x hs ht
  have hq : ∀ j, 0 ≤ D.q j := (even_degree_identity (x := x) hu hs ht).2.2.2.1
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have hS : 0 ≤ 8 * D.q 2 + 30 * D.U := by
    have := hq 2
    positivity
  have hv : 0 ≤ D.vStar := div_nonneg hS hR.le
  have hRv : D.R₀ * D.vStar = 8 * D.q 2 + 30 * D.U := mul_div_cancel₀ _ hR.ne'
  have hZ₀ : 0 ≤ D.Z₀ := div_nonneg
    (add_nonneg ht₀.le (mul_nonneg (by norm_num) (sq_nonneg _))) hs.le
  have hZv : D.Z₀ * (1 - D.vStar) ≤ 0.50 :=
    (mul_le_of_le_one_right hZ₀ (sub_le_self _ hv)).trans hZ
  rw [mul_comm D.t, ← div_le_iff₀ ht₀]
  refine (angular_energy_estimates hu hharm hF hs ht).2.2.2.trans ?_
  change 0.015 * D.Z₀ * D.R₀ * D.vStar * (1 - D.vStar) ≤ _
  rw [mul_assoc (0.015 * D.Z₀), hRv]
  linarith only [mul_le_mul_of_nonneg_right hZv hS]

end HarmonicMap
