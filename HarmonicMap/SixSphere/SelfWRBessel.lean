module

public import HarmonicMap.SixSphere.SelfWRDerivative
import HarmonicMap.SixSphere.SelfWRODE
import HarmonicMap.SixSphere.SelfZonalOrtho
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bessel inequality for radial derivatives

III.4A.1–2, `main.tex` lines 13682–13753. Removing a zonal mode
preserves the earlier coefficients and subtracts its round energy.
The signed height density cancels the denominator in the energy integral.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- A continuous weighted derivative has finite radial energy. -/
theorem self_wr_energy_integrable (a : 𝔼) (ha : ‖a‖ = 1) {D : ℝ → ℝ}
    (hD : ContinuousOn D (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => D t ^ 2 / (1 - t ^ 2)) ν := by
  dsimp only
  have hs : Continuous fun t : ℝ => 1 - t ^ 2 := continuous_const.sub (continuous_id.pow 2)
  have hρ : Continuous fun t : ℝ => (15 / 16 : ℝ) * (1 - t ^ 2) ^ 2 :=
    continuous_const.mul (hs.pow 2)
  rw [self_signed_law a ha, integrable_withDensity_iff_integrable_smul'
    hρ.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hi : Integrable (fun t => (1 - t ^ 2) * D t ^ 2)
      (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    (hs.continuousOn.mul (hD.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (hi.const_mul (15 / 16 : ℝ)).congr (Filter.Eventually.of_forall fun t => ?_)
  change 15 / 16 * ((1 - t ^ 2) * D t ^ 2) =
    (ENNReal.ofReal (15 / 16 * (1 - t ^ 2) ^ 2)).toReal * (D t ^ 2 / (1 - t ^ 2))
  rw [ENNReal.toReal_ofReal (by positivity)]
  by_cases ht : 1 - t ^ 2 = 0
  · simp [ht]
  · field_simp

private theorem wr_energy_sub (a : 𝔼) (ha : ‖a‖ = 1) {D U p : ℝ → ℝ}
    (hD : ContinuousOn D (Icc (-1) 1)) (hU : ContinuousOn U (Icc (-1) 1))
    (hp : ContinuousOn p (Icc (-1) 1)) (c : ℝ)
    (hu : ∀ t, U t = D t - c * ((1 - t ^ 2) * p t)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, D t ^ 2 / (1 - t ^ 2) ∂ν) = (∫ t, U t ^ 2 / (1 - t ^ 2) ∂ν) +
      c * ((∫ t, D t * p t ∂ν) + ∫ t, U t * p t ∂ν) := by
  intro ν
  have hi : Integrable (fun t => D t * p t) ν := self_pair_integrable a ha (hD.mul hp)
  have hj : Integrable (fun t => U t * p t) ν := self_pair_integrable a ha (hU.mul hp)
  have hk : Integrable (fun t => c * (D t * p t + U t * p t)) ν := (hi.add hj).const_mul c
  have hu' : Integrable (fun t => U t ^ 2 / (1 - t ^ 2)) ν := self_wr_energy_integrable a ha hU
  rw [← integral_add hi hj, ← integral_const_mul,
    ← integral_add hu' hk]
  apply integral_congr_ae
  filter_upwards [(self_angular_poles a ha).1] with t ht
  rw [hu]
  field_simp
  ring

private theorem wr_energy_partial (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) (n : ℕ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∑ j ∈ Finset.range n, selfWRLambda j * selfZonalCoeff ν f j ^ 2 ≤
      ∫ t, D t ^ 2 / (1 - t ^ 2) ∂ν := by
  intro ν
  induction n generalizing f D with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact integral_nonneg_of_ae ((self_angular_poles a ha).1.mono fun _ ht =>
      div_nonneg (sq_nonneg _) ht.le)
  | succ n ih =>
    let c := selfZonalCoeff ν f n
    let p := deriv (selfZonal n)
    let g := fun t => 1 * f t + (-c) * selfZonal n t
    let U := fun t => D t - c * ((1 - t ^ 2) * p t)
    have hp : ContinuousOn p (Icc (-1) 1) :=
      ((self_wr_smooth n).continuous_deriv (by simp)).continuousOn
    have hs : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Icc (-1) 1) :=
      continuousOn_const.sub (continuousOn_id.pow 2)
    have hg : ContinuousOn g (Icc (-1) 1) := (continuousOn_const.mul hf).add
      (continuousOn_const.mul (self_zonal_continuous n).continuousOn)
    have hU : ContinuousOn U (Icc (-1) 1) := hD.sub (continuousOn_const.mul (hs.mul hp))
    have hgu : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (U t / (1 - t ^ 2)) t := by
      intro t ht
      have ht' : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hn : HasDerivAt (selfZonal n) (p t) t :=
        ((self_wr_smooth n).differentiable (by simp) t).hasDerivAt
      refine (((hd t ht).const_mul 1).add (hn.const_mul (-c))).congr_deriv ?_
      unfold U
      field_simp
      ring
    have hc (j : ℕ) : selfZonalCoeff ν g j = selfZonalCoeff ν f j +
        (-c) * (if n = j then 1 else 0) := by
      unfold g ν
      rw [self_zonal_linear a ha hf (self_zonal_continuous n).continuousOn,
        self_zonal_ortho a ha, one_mul]
    have hz : selfZonalCoeff ν g n = 0 := by simp [hc, c]
    have he := wr_energy_sub a ha hD hU hp c (fun _ => rfl)
    dsimp only [p] at he
    rw [self_wr_derivative a ha hf hD hd n, self_wr_derivative a ha hg hU hgu n] at he
    change (∫ t, D t ^ 2 / (1 - t ^ 2) ∂ν) = (∫ t, U t ^ 2 / (1 - t ^ 2) ∂ν) +
      c * (selfWRLambda n * c + selfWRLambda n * selfZonalCoeff ν g n) at he
    rw [hz, mul_zero, add_zero, mul_left_comm c, ← sq] at he
    rw [Finset.sum_range_succ, he]
    refine add_le_add ?_ le_rfl
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (ih hg hU hgu)
    intro j hj
    rw [hc, ite_eq_right (Finset.mem_range.mp hj).ne', mul_zero, add_zero]

/-- The sum of the round energies of all zonal projections is bounded by the energy. -/
theorem self_wr_bessel (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ L : ℝ, HasSum (fun j => selfWRLambda j * selfZonalCoeff ν f j ^ 2) L ∧
      L ≤ ∫ t, D t ^ 2 / (1 - t ^ 2) ∂ν := by
  intro ν
  have hn (j : ℕ) : 0 ≤ selfWRLambda j * selfZonalCoeff ν f j ^ 2 := by
    unfold selfWRLambda
    positivity
  have hb := wr_energy_partial a ha hf hD hd
  have hs := summable_of_sum_range_le hn hb
  exact ⟨_, hs.hasSum, hs.tsum_le_of_sum_range_le hb⟩

end HarmonicMap
