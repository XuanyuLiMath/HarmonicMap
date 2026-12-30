module

public import HarmonicMap.Sphere.ProjectionParity
import HarmonicMap.SixSphere.SelfREWeight
import HarmonicMap.Sphere.Moments

/-!
# The diagonal term of the mean in the rotated comparison

III.3C.2 and III.3C.4, `main.tex` lines 12470–12494 and 12599–12620.
The multiplier Ξ₀ has trace zero, so its diagonal pairing with the
constant harmonic vanishes. The mixed pairing with degree two remains.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The degree-zero diagonal of (3A.2) vanishes before forming (3C.1). -/
theorem self_even_zero {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {δ : Fin 6 → ℝ} (hd : ∑ i, δ i = 0) :
    let Ξ := fun ξ : 𝔼 => 11.5 * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * ∑ i : Fin 6, δ i * ⟪ξ, e i.castSucc⟫ ^ 2
    (∫ ξ, Ξ ξ * ‖harmonicPart u 0 ξ‖ ^ 2 ∂μ) = 0 := by
  intro Ξ
  obtain ⟨hw, -, hΞ⟩ := self_re_weight e hd
  have hi (i : Fin 7) : Integrable (fun ξ : 𝕊 =>
      selfREWeight δ i * ⟪(ξ : 𝔼), e i⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      (continuous_const.mul ((continuous_subtype_val.inner continuous_const).pow 2))
  calc
    _ = ∫ ξ : 𝕊, (∑ i, selfREWeight δ i * ⟪(ξ : 𝔼), e i⟫ ^ 2) *
        ‖sphereAverage u‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [harmonicPart_zero hu] with ξ hξ
      unfold Ξ
      rw [hξ, hΞ ξ]
    _ = 0 := by
      rw [integral_mul_const, integral_finsetSum _ (fun i _ => hi i)]
      simp only [integral_const_mul, sq, sphere_inner_moment, e.inner_eq_one, ← sum_mul,
        hw, zero_mul]

end HarmonicMap
