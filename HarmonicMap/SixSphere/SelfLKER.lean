module

public import HarmonicMap.SixSphere.SelfZonalER
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The even remainder and the first derivative form

III.6B.2 of `main.tex`. The weighted tail has the mass of the
function after removing the two modes in (ER). Its next tail has
nonnegative weights, giving the derivative estimate directly.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Two consequences of (ER), with the unweighted and weighted masses separated. -/
theorem self_lk_er (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let m := ∫ t, f t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν)
    let Q := 6 / 7 * m ^ 2 - 1 / 7 * m * b + 5 / 56 * b ^ 2
    let Δ := (∫ t, s t * f t ^ 2 ∂ν) - Q
    let h := selfZonalH (selfZonalCoeff ν f)
    HasSum (fun i => h (2 * i + 4) ^ 2) Δ ∧
      8 * ((∫ t, f t ^ 2 ∂ν) - m ^ 2) + 18 * Δ ≤ ∫ t, D t ^ 2 ∂ν := by
  intro ν s m b Q Δ h
  obtain ⟨hs, ht⟩ := self_zonal_er a ha hf hD he hd
  have ht' : 0 ≤ (∫ t, D t ^ 2 ∂ν) -
      ((∫ t, (8 + 18 * s t) * f t ^ 2 ∂ν) - 8 * m ^ 2 - 18 * Q) := by
    refine hasSum_le ?_ hasSum_zero ht
    intro i
    apply mul_nonneg _ (sq_nonneg _)
    nlinarith only [Nat.cast_nonneg (α := ℝ) i]
  have hq : (∫ t, (8 + 18 * s t) * f t ^ 2 ∂ν) =
      8 * (∫ t, f t ^ 2 ∂ν) + 18 * (∫ t, s t * f t ^ 2 ∂ν) := by
    have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
    have hi : Integrable (fun t => f t ^ 2) ν := self_pair_integrable a ha (hf.pow 2)
    have hj : Integrable (fun t => s t * f t ^ 2) ν := self_pair_integrable a ha (cs.mul (hf.pow 2))
    simp_rw [add_mul, mul_assoc]
    rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul]
  refine ⟨?_, ?_⟩
  · rw [(self_even_projection a ha hf).2.2.2.2.1] at hs
    exact hs
  · rw [hq] at ht'
    unfold Δ
    linarith only [ht']

end HarmonicMap
