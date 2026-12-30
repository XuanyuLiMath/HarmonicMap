module

public import HarmonicMap.SixSphere.SelfMFMean

/-!
# The even energy with reduced low pairing

III.6B.4 of `main.tex`. The other terms of the comparison
are unchanged when the credit on the mean is used.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Keep the quadratic inverse and the linear energy fixed in (6B.6). -/
theorem self_mf_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (l Rm δ hB δ₀ c w w' C C₀ x y z : ℝ) (hw : 1 < w) (hc : 0 < C) :
    selfMFEven u e f α l Rm δ hB δ₀ c w w' C C₀ x y z ≤
      selfMDEven u e f α l Rm δ hB δ₀ c w w' C C₀ := by
  have h := self_mf_mean hu e f α w C C₀ x y z hw hc
  unfold selfMFEven selfMDEven
  exact add_le_add (add_le_add (add_le_add h le_rfl) le_rfl) le_rfl

end HarmonicMap
