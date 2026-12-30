module

public import HarmonicMap.SixSphere.WeightedMean
import HarmonicMap.SixSphere.TestLinear

/-!
# Diagonal and off-diagonal quadratic mass in (DE)

III.3A.1, `main.tex` lines 11807–11875. In the singular frame the
quadratic moment is a weighted sum of the squared row norms. The
isometric normalization contributes a factor of 2/63 to both parts.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

/-- The diagonal and off-diagonal parts add up to the full quadratic slice moment. -/
theorem self_de_off (hu : IsSmoothLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {T : Fin 7 → 𝔼 →L[ℝ] 𝔼} {h : Fin 7 → 𝔼 → ℝ}
    (hT : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (T α) (h α)) :
    let D := sixHarmonics u x
    let V := 2 / 63 * ∑ α, ∑ i, x i * ⟪T α (e i), e i⟫ ^ 2
    let W := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪T α (e i), e j⟫ ^ 2
    V + W = D.θ * ((linkEnergy u - 6) * D.q 2) := by
  intro D V W
  have hmass : (linkEnergy u - 6) * D.q 2 = degreeMass u 2 := by
    rw [show D.q 2 = degreeMass u 2 / (linkEnergy u - 6) from rfl,
      mul_div_cancel₀ _ (sub_pos.mpr ht).ne']
  have hθ : D.θ * degreeMass u 2 =
      2 / 9 * ∑ α, ∫ ξ, ‖normalizedHarmonic u (T α ξ)‖ ^ 2 ∂μ :=
    (degreeMass_two_eq_quadratic hu hs ht x hT).2
  have he (α : Fin 7) : (∑ i, x i * ⟪T α (e i), e i⟫ ^ 2) +
      (∑ i, x i * ∑ j ∈ univ.erase i, ⟪T α (e i), e j⟫ ^ 2) =
      7 * ∫ ξ, ‖normalizedHarmonic u (T α ξ)‖ ^ 2 ∂μ := by
    have hi := integral_normSq_clm (d := 6) (k := 6) ((normalizedHarmonic u).comp (T α)) e
    simp only [ContinuousLinearMap.comp_apply] at hi
    conv_rhs at hi => simp only [normSq_normalizedHarmonic_eq hF hs, ← (hT α).symm]
    norm_num at hi
    rw [hi, mul_div_cancel₀ _ (by norm_num : (7 : ℝ) ≠ 0), ← sum_add_distrib, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← mul_sum]
    exact congrArg (x i * ·)
      (add_sum_erase univ (fun j => ⟪T α (e i), e j⟫ ^ 2) (mem_univ i))
  unfold V W
  rw [← mul_add, ← sum_add_distrib, hmass, hθ]
  simp_rw [he]
  rw [← mul_sum]
  ring

end HarmonicMap
