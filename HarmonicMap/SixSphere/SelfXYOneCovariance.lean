module

public import HarmonicMap.Sphere.Measure
import HarmonicMap.Analysis.IntegralCauchySchwarz
import HarmonicMap.Sphere.ParityParts
import Mathlib.Probability.Moments.Covariance

/-!
# Angular covariance and radial Cauchy–Schwarz in (XY1)

III.4C.1, `main.tex` lines 14676–14685. Center both angular
functions before pairing them. The bounds on the resulting radial
functions are needed only almost everywhere.
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The squared covariance is at most the product of the angular variances. -/
theorem self_xy_one_covariance {f g : 𝕋 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    let m := ∫ η, f η ∂σ
    let n := ∫ η, g η ∂σ
    ((∫ η, f η * g η ∂σ) - m * n) ^ 2 ≤
      ((∫ η, f η ^ 2 ∂σ) - m ^ 2) * ((∫ η, g η ^ 2 ∂σ) - n ^ 2) := by
  intro m n
  have hc {u v : 𝕋 → ℝ} (hu : Continuous u) (hv : Continuous v) :
      (∫ η, (u η - (∫ ξ, u ξ ∂σ)) * (v η - (∫ ξ, v ξ ∂σ)) ∂σ) =
        (∫ η, u η * v η ∂σ) - (∫ η, u η ∂σ) * (∫ η, v η ∂σ) :=
    ProbabilityTheory.covariance_eq_sub (memLp_of_continuous_sphere hu)
      (memLp_of_continuous_sphere hv)
  have cf : Continuous (fun η => f η - m) := hf.sub continuous_const
  have cg : Continuous (fun η => g η - n) := hg.sub continuous_const
  have h := sq_integral_le_of_sq_le (integrable_sphere_of_continuous 5 _ (cf.mul cg))
    (integrable_sphere_of_continuous 5 _ (cf.pow 2))
    (integrable_sphere_of_continuous 5 _ (cg.pow 2))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => (mul_pow _ _ 2).le)
  unfold m n
  simp only [sq]
  rw [← hc hf hg, ← hc hf hf, ← hc hg hg]
  simp only [sq, Pi.mul_apply] at h
  exact h

/-- Cauchy–Schwarz under an almost-everywhere bound on the radial pairing. -/
theorem self_xy_one_covariance_radial {ν : Measure ℝ} {A B C : ℝ → ℝ}
    (iA : Integrable A ν) (iB : Integrable B ν) (iC : Integrable C ν)
    (hA : ∀ᵐ z ∂ν, 0 ≤ A z) (hB : ∀ᵐ z ∂ν, 0 ≤ B z)
    (hC : ∀ᵐ z ∂ν, C z ^ 2 ≤ A z * B z) :
    (∫ z, C z ∂ν) ^ 2 ≤ (∫ z, A z ∂ν) * (∫ z, B z ∂ν) := by
  classical
  let S := {z | 0 ≤ A z ∧ 0 ≤ B z ∧ C z ^ 2 ≤ A z * B z}
  have he (f : ℝ → ℝ) : f =ᵐ[ν] S.indicator f := by
    filter_upwards [hA, hB, hC] with z ha hb hc
    exact (Set.indicator_of_mem (show z ∈ S from ⟨ha, hb, hc⟩) f).symm
  rw [integral_congr_ae (he C), integral_congr_ae (he A), integral_congr_ae (he B)]
  refine sq_integral_le_of_sq_le (iC.congr (he C)) (iA.congr (he A)) (iB.congr (he B))
    (fun z => ?_) (fun z => ?_) (fun z => ?_)
  · by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact hz.1
    · simp [hz]
  · by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact hz.2.1
    · simp [hz]
  · by_cases hz : z ∈ S
    · simp only [Set.indicator_of_mem hz]
      exact hz.2.2
    · simp [hz]

end HarmonicMap
