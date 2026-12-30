module

public import HarmonicMap.Defs.SelfLH
public import HarmonicMap.SixSphere.SelfPairIntegral

/-!
# Summing the quadratic energy correction

III.6B.2 of `main.tex`, (EV5). Collect the six coordinate integrals
in (EV3) and keep the degree-two coefficients separate.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Integral of the total quadratic energy minus the six projection costs. -/
theorem self_lm_cost (a : 𝔼) (ha : ‖a‖ = 1) {B T : ℝ → 𝓑}
    (hb : ContinuousOn B (Icc (-1) 1)) (ht : ContinuousOn T (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun t => (∑ i, ‖T t i‖ ^ 2) + (1 - 6 * t ^ 2) * (∑ i, ‖B t i‖ ^ 2)
    Integrable F ν ∧ selfLHCost ν B T = (∫ t, F t ∂ν) -
      14 * (∑ i, ‖selfLHQ ν (fun t => B t i)‖ ^ 2) := by
  intro ν F
  let G := fun i t => ‖T t i‖ ^ 2 + (1 - 6 * t ^ 2) * ‖B t i‖ ^ 2
  have hi (i : Fin 6) : Integrable (G i) ν :=
    self_pair_integrable a ha (((continuousOn_pi.mp ht i).norm.pow 2).add
      ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).mul
        ((continuousOn_pi.mp hb i).norm.pow 2)))
  have hF : F = fun t => ∑ i, G i t := by
    funext t
    simp only [F, G, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hF]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i), selfLHCost, Finset.sum_sub_distrib,
    Finset.mul_sum]

end HarmonicMap
