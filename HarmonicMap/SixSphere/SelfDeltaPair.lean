module

public import HarmonicMap.Sphere.CurrentOperator
public import HarmonicMap.SixSphere.SelfModeParseval

/-!
# Matched products in positive angular degrees

III.4B.4 and III.4C.2 of `main.tex`. Parseval removes exactly
the product of the two angular means in degree zero.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The angular covariance is the sum of the positive-degree pairings. -/
theorem self_delta_pair {f g : 𝕋 → ℝ} (hf : MemLp f 2 σ) (hg : MemLp g 2 σ) :
    HasSum (fun n : ℕ => ⟪harmonicProj 5 (n + 1) f, harmonicProj 5 (n + 1) g⟫)
      ((∫ η, f η * g η ∂σ) - (∫ η, f η ∂σ) * (∫ η, g η ∂σ)) := by
  have hs := hasSum_inner_starProjection (hf.toLp _) (hg.toLp _)
  rw [inner_eq_integral_of_aeeq _ _ hf.coeFn_toLp hg.coeFn_toLp] at hs
  simp only [← harmonicProj_of_ae_eq hf.coeFn_toLp.symm,
    ← harmonicProj_of_ae_eq hg.coeFn_toLp.symm] at hs
  have ht := (hasSum_nat_add_iff' 1).mpr hs
  rw [sum_range_one, inner_eq_integral_of_aeeq _ _ (self_mode_mean hf) (self_mode_mean hg)] at ht
  simpa using ht

end HarmonicMap
