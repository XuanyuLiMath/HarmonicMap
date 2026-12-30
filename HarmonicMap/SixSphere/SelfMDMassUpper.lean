module

public import HarmonicMap.SixSphere.SelfLZMassUpper
public import HarmonicMap.SixSphere.SelfMDMatrix
import Mathlib.Tactic.FunProp

/-!
# The full matrix bound in row 3 of (EV7)

III.6B.3 of `main.tex`. The scalar bound sums over
all entries in the Frobenius norm.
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

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- Row 3 with both input directions and the full test. -/
theorem self_md_mass_upper (a : 𝔼) (ha : ‖a‖ = 1)
    {W D : ℝ → 𝕄} (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, ∀ i j,
      HasDerivAt (fun z => W z i j) (D t i j / (1 - t ^ 2)) t)
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∀ i j, (∫ t, Real.sqrt (1 - t ^ 2) * W t i j ∂ν) = 0) →
    3 / 16 * (∑ i, ∑ j, selfLZMass ν
        (selfLZEntry 1 (1 / 45) 0 (20 / 45) (-1) (1 / 5) (-2) (-0.4)
          (fun t => W t i j) (fun t => D t i j))) +
      1 / 24 * (∑ i, ∑ j, selfLZMass ν
        (selfLZEntry 1 (-1 / 9) (-3) (-5 / 9) 2 (-2 / 3) 4 (4 / 3)
          (fun t => W t i j) (fun t => D t i j))) ≤
      selfLZBound ν selfLYUpper 0.63 (fun t => ‖W t‖) (fun t => ‖D t‖) := by
  intro ν h₀
  have hp : Continuous selfLYUpper := by unfold selfLYUpper; fun_prop
  rw [self_md_matrix a ha hw hD hp]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact self_lz_mass_upper a ha (self_le_mat_entry hw i j) (self_le_mat_entry hD i j)
    (fun t ht => hd t ht i j)
    (fun t ht => congrArg (fun A : 𝕄 => A i j) (he t ht)) (h₀ i j)

end HarmonicMap
