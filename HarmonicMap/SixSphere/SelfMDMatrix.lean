module

public import HarmonicMap.Defs.SelfLZ
public import HarmonicMap.SixSphere.SelfLZMatrix

/-!
# The matrix form of the radial bound in (EV7)

III.6B.3 of `main.tex`. Each weight is independent of the matrix
indices, so the Frobenius bound is the sum of the scalar bounds.
-/

open MeasureTheory Set Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Sum the weighted derivative and mass terms over the matrix entries. -/
theorem self_md_matrix (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → 𝕄}
    (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    {P : ℝ → ℝ} (hp : Continuous P) (α : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfLZBound ν P α (fun t => ‖W t‖) (fun t => ‖D t‖) =
      ∑ u, ∑ v, selfLZBound ν P α (fun t => W t u v) (fun t => D t u v) := by
  intro ν
  have hs : Continuous (fun t : ℝ => 1 - t ^ 2) := continuous_const.sub (continuous_id.pow 2)
  have hb : Continuous (fun t : ℝ => 6.3536 + 1.14 * (1 - t ^ 2)) :=
    continuous_const.add (continuous_const.mul hs)
  have hq : Continuous (fun t : ℝ => P (t ^ 2)) := hp.comp (continuous_id.pow 2)
  dsimp only [selfLZBound, ν]
  rw [self_lz_frobenius a ha hd _ hb, self_le_frobenius a ha hw,
    self_lz_frobenius a ha hw _ hs, self_lz_frobenius a ha hw _ hq]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]

end HarmonicMap
