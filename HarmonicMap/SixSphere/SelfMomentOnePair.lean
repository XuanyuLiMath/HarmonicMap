module

public import HarmonicMap.Sphere.CurrentOperator
public import HarmonicMap.SixSphere.SelfMomentOneBand

/-!
# Pairing opposite parities through a coordinate

III.3E.1, `main.tex` lines 13107–13133. Apply the two adjacent
degree sums to square-integrable representatives on the six-sphere.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "μ" => sphereMeasure 𝔼

/-- Both adjacent degree pairings sum to the coordinate-weighted integral. -/
theorem self_moment_one_pair {a : 𝔼} (ha : ‖a‖ = 1)
    {f g : sphere (0 : 𝔼) 1 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    HasSum (fun j : ℕ =>
      ⟪sphereMul 6 a (harmonicProj 6 j f), harmonicProj 6 (j + 1) g⟫ +
      ⟪sphereMul 6 a (harmonicProj 6 (j + 1) f), harmonicProj 6 j g⟫)
      (∫ ξ, ⟪(ξ : 𝔼), a⟫ * f ξ * g ξ ∂μ) := by
  have he : ⇑(sphereMul 6 a (hf.toLp _)) =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), a⟫ * f ξ := by
    filter_upwards [coeFn_sphereMul 6 a (hf.toLp _), hf.coeFn_toLp] with ξ h₁ h₂
    rw [h₂] at h₁
    exact h₁
  rw [← inner_eq_integral_of_aeeq _ _ he hg.coeFn_toLp]
  simp only [harmonicProj_of_ae_eq hf.coeFn_toLp.symm, harmonicProj_of_ae_eq hg.coeFn_toLp.symm]
  exact self_moment_one_band (sphere_harmonicLadder (d := 6) (e := a) ha)
    hasSum_inner_starProjection (hf.toLp _) (hg.toLp _)

end HarmonicMap
