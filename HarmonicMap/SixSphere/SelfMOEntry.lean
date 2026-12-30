module

public import HarmonicMap.Defs.SelfMO
public import HarmonicMap.SixSphere.SelfMGMatrix

/-!
# Summation of the angular prices

III.6B.4 of `main.tex`. Write the radial coefficient as thirty-six ordinary
integrals, keeping the matrix pairing on all entries.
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

/-- The matrix price equals the sum of the coordinate prices with the same shift. -/
theorem self_mo_entry (a : 𝔼) (ha : ‖a‖ = 1)
    (S : ℝ → 𝕄) (hs : ContinuousOn S (Icc (-1) 1)) (D C : 𝕄) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMOBlock ν S (fun z => S z + D) C =
      ∑ i, ∑ j, selfMOPrice ν (fun z => S z i j) (D i j) (C i j) := by
  intro ν
  have hc : ContinuousOn (fun z => S z + D) (Icc (-1) 1) := hs.add continuousOn_const
  dsimp only [selfMOBlock]
  rw [self_le_frobenius a ha hc]
  simp only [selfMOPrice, selfMOTail, self_ak_frobenius, self_ak_pair, selfMOMode,
    Matrix.of_apply, Matrix.add_apply, Finset.mul_sum, Finset.sum_add_distrib,
    mul_sub, Finset.sum_sub_distrib]
  rfl

end HarmonicMap
