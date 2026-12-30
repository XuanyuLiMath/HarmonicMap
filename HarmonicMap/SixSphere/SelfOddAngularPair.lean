module

public import HarmonicMap.Defs.CurrentOperator
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Tactic.Linarith

/-!
# Angular degrees one and five on a single slice

III.3B.3, `main.tex` lines 12273–12289 and 12344–12356, (RE12).
The orthogonal pair of projections uses 18.8 of the full squared norm.
Degree five receives another 11.2 from the difference with a function
having no degree-five component.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

private theorem odd_angular_pair_mass (X : 𝓛) :
    ‖(sphericalHarmonic 5 1).starProjection X‖ ^ 2 +
      ‖(sphericalHarmonic 5 5).starProjection X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  let P := fun j => (sphericalHarmonic 5 j).starProjection X
  have hm (j) : P j ∈ sphericalHarmonic 5 j := Submodule.starProjection_apply_mem _ _
  have hp (j) : ⟪X, P j⟫ = ‖P j‖ ^ 2 := by
    have h : ⟪X - P j, P j⟫ = 0 := Submodule.starProjection_inner_eq_zero X _ (hm j)
    rwa [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h
  have ho : ⟪P 1, P 5⟫ = 0 :=
    sphericalHarmonic_orthogonalFamily 5 (by decide : 1 ≠ 5) ⟨_, hm 1⟩ ⟨_, hm 5⟩
  have hn := sq_nonneg ‖X - (P 1 + P 5)‖
  rw [norm_sub_sq_real, inner_add_right, hp, hp, norm_add_sq_real, ho] at hn
  change ‖P 1‖ ^ 2 + ‖P 5‖ ^ 2 ≤ ‖X‖ ^ 2
  linarith only [hn]

/-- The two retained angular costs in round degree five of (RE12). -/
theorem self_odd_angular_pair (f g : 𝕋 → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : harmonicProj 5 5 g = 0) :
    18.8 * ‖harmonicProj 5 1 f‖ ^ 2 + 30 * ‖harmonicProj 5 5 f‖ ^ 2 ≤
      18.8 * (∫ η, f η ^ 2 ∂σ) + 11.2 * (∫ η, (f η - g η) ^ 2 ∂σ) := by
  let T := ContinuousMap.toLp (E := ℝ) 2 σ ℝ
  let X := T ⟨f, hf⟩
  let Y := T ⟨g, hg⟩
  have hx : ⇑X =ᵐ[σ] f := ContinuousMap.coeFn_toLp (p := 2) (μ := σ) (𝕜 := ℝ) ⟨f, hf⟩
  have hy : ⇑Y =ᵐ[σ] g := ContinuousMap.coeFn_toLp (p := 2) (μ := σ) (𝕜 := ℝ) ⟨g, hg⟩
  have hd : ⇑(X - Y) =ᵐ[σ] fun η => f η - g η := by
    filter_upwards [Lp.coeFn_sub X Y, hx, hy] with η hs h₁ h₂
    rw [hs, Pi.sub_apply, h₁, h₂]
  have hm {Z : 𝓛} {u : 𝕋 → ℝ} (hz : ⇑Z =ᵐ[σ] u) :
      (∫ η, u η ^ 2 ∂σ) = ‖Z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq Z Z hz hz]
    simp only [sq]
  rw [harmonicProj_of_ae_eq hy.symm] at h
  have h₅ := pow_le_pow_left₀ (norm_nonneg _)
    ((sphericalHarmonic 5 5).norm_starProjection_apply_le (X - Y)) 2
  rw [map_sub, h, sub_zero] at h₅
  rw [harmonicProj_of_ae_eq (j := 1) hx.symm, harmonicProj_of_ae_eq (j := 5) hx.symm,
    hm hx, hm hd]
  linarith only [odd_angular_pair_mass X, h₅]

end HarmonicMap
