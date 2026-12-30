module

public import HarmonicMap.SixSphere.SelfXOIntegrable
public import HarmonicMap.SixSphere.SelfZonalBasic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Replacing the cubic by the unit zonal coefficient

III.4D.3 of `main.tex`. The cubic in (4D.1) and the monic
zonal cubic differ by a linear term. Orthogonality to height
annuls precisely that term before taking the squared norm.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Scaled zonal cubic and its leading coefficient in the monic expansion. -/
theorem self_xo_zonal_three :
    let c := selfZonalC 0 * selfZonalC 1 * selfZonalC 2
    c ^ 2 = 4 / 693 ∧ ∀ t : ℝ, c * selfZonal 3 t = t ^ 3 - t / 3 := by
  intro c
  constructor
  · unfold c
    rw [mul_pow, mul_pow, self_zonal_c_sq, self_zonal_c_sq, self_zonal_c_sq]
    norm_num
  intro t
  unfold c
  have hs : selfZonalC 0 ^ 2 + selfZonalC 1 ^ 2 = 1 / 3 := by
    rw [self_zonal_c_sq, self_zonal_c_sq]
    norm_num
  have h₀ := self_zonal_step 0 t
  have h₁ := self_zonal_step 1 t
  have h₂ := self_zonal_step 2 t
  have hz : selfZonal 0 t = 1 := by rw [selfZonal]
  norm_num only [selfZonalLower, Nat.reduceAdd, Nat.reduceSub, zero_mul, add_zero,
    hz, mul_one] at h₀ h₁ h₂
  linear_combination (selfZonalC 1 ^ 2 - t ^ 2) * h₀ - t * selfZonalC 0 * h₁ -
    selfZonalC 0 * selfZonalC 1 * h₂ - t * hs

/-- Norm of the cubic moment after removing the first degree. -/
theorem self_xo_cubic_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : 𝔼) (ha : ‖a‖ = 1) {g : ℝ → E}
    (hg : ContinuousOn g (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let o := ∫ z, selfZonal 3 z • g z ∂ν
    let H := ∫ z, (z * (z ^ 2 - 3 / 7)) • g z ∂ν
    (∫ z, z • g z ∂ν) = 0 → ‖H‖ ^ 2 = 4 / 693 * ‖o‖ ^ 2 := by
  intro ν o H hz
  let c := selfZonalC 0 * selfZonalC 1 * selfZonalC 2
  have hc : c ^ 2 = 4 / 693 := self_xo_zonal_three.1
  have hi : Integrable (fun z => selfZonal 3 z • g z) ν :=
    self_xo_integrable a ha ((self_zonal_continuous 3).continuousOn.smul hg)
  have hj : Integrable (fun z => z • g z) ν :=
    self_xo_integrable a ha (continuousOn_id.smul hg)
  have he : H = c • o := by
    calc
      H = ∫ z, c • (selfZonal 3 z • g z) - (2 / 21 : ℝ) • (z • g z) ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only
        rw [smul_smul, smul_smul, ← sub_smul, show c * selfZonal 3 z = z ^ 3 - z / 3
          from self_xo_zonal_three.2 z]
        congr 1
        ring
      _ = c • o := by
        have i₁ : Integrable (fun z => c • (selfZonal 3 z • g z)) ν := hi.smul c
        have i₂ : Integrable (fun z => (2 / 21 : ℝ) • (z • g z)) ν := hj.smul _
        rw [integral_sub i₁ i₂, integral_smul,
          integral_smul, hz, smul_zero, sub_zero]
  rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc]

end HarmonicMap
