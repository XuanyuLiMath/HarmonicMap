module

public import HarmonicMap.SixSphere.SelfGapOddBounds
public import HarmonicMap.SixSphere.SelfOCProjection
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfXOIntegrable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The odd radial gap for vector profiles

III.5D.3 of `main.tex`. The projection onto twice the height divided by
the radius commutes with taking coordinates. Apply (2D.2) in each
coordinate and sum in an orthonormal basis.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem oc_gap_coordinate (a : 𝔼) (ha : ‖a‖ = 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Y D : ℝ → E} (hy : ContinuousOn Y (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, Y (-t) = -Y t)
    (hder : ∀ t ∈ Ioo (-1) 1, HasDerivAt Y ((1 - t ^ 2)⁻¹ • D t) t)
    {B : ℝ} (hb : 6.3536 ≤ B) (v : E) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => 2 * t / Real.sqrt (s t)
    let d := ∫ t, W t • Y t ∂ν
    let R := fun t => Y t - W t • d
    let g := fun t => (25.41 + 6.38 * s t) * ⟪v, R t⟫ ^ 2
    let k := fun t => (B + 1.14 * s t) * ⟪v, D t - dslope Y 0 t⟫ ^ 2
    Integrable g ν ∧ Integrable k ν ∧ (∫ t, g t ∂ν) ≤ ∫ t, k t ∂ν := by
  intro ν s W d R g k
  let f := fun t => ⟪v, Y t⟫
  let G := fun t => ⟪v, D t⟫
  have cf : ContinuousOn f (Icc (-1) 1) := continuousOn_const.inner (𝕜 := ℝ) hy
  have cG : ContinuousOn G (Icc (-1) 1) := continuousOn_const.inner (𝕜 := ℝ) hd
  have ef (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : f (-t) = -f t := by
    unfold f
    rw [he t ht, inner_neg_right]
  have df (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt f (G t / s t) t := by
    refine ((hasDerivAt_const t v).inner ℝ (hder t ht)).congr_deriv ?_
    rw [inner_zero_left, add_zero, real_inner_smul_right, div_eq_inv_mul]
  have h₀ := (hder 0 (by norm_num)).differentiableAt
  have cq : ContinuousOn (dslope Y 0) (Icc (-1) 1) :=
    (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2 ⟨hy, h₀⟩
  have iK : Integrable k ν := self_pair_integrable a ha (by unfold k s; fun_prop)
  obtain ⟨iW, -, iR, -⟩ := self_oc_projection a ha hy
  have mR : MemLp (fun t => ⟪v, R t⟫) 2 ν := iR.const_inner v
  have ig : Integrable g ν := by
    have h : Continuous (fun t => 25.41 + 6.38 * s t) := by unfold s; fun_prop
    refine mR.integrable_sq.bdd_mul (c := 31.79) h.aestronglyMeasurable ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    rw [Real.norm_eq_abs, abs_le]
    unfold s
    constructor <;> linarith only [ht, sq_nonneg t]
  have mY : MemLp Y 2 ν :=
    (memLp_two_iff_integrable_sq_norm (self_xo_integrable a ha hy).aestronglyMeasurable).mpr
      (self_pair_integrable a ha (hy.norm.pow 2))
  have hi : Integrable (fun t => W t • Y t) ν := memLp_one_iff_integrable.mp (iW.smul mY)
  let r := fun t => Real.sqrt (s t)
  have hv : ⟪v, d⟫ = 2 * (∫ t, t / r t * f t ∂ν) := by
    unfold d
    rw [← integral_inner hi, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change ⟪v, W t • Y t⟫ = 2 * (t / r t * f t)
    rw [real_inner_smul_right]
    unfold W r f
    ring
  have eg (t : ℝ) : ⟪v, R t⟫ = f t - 4 * (∫ z, z / r z * f z ∂ν) * (t / r t) := by
    unfold R
    rw [inner_sub_right, real_inner_smul_right, hv]
    change f t - (2 * t / r t) * _ = _
    ring
  have ek (t : ℝ) : ⟪v, D t - dslope Y 0 t⟫ = G t - dslope f 0 t := by
    have eq : dslope f 0 t = ⟪v, dslope Y 0 t⟫ :=
      (innerSL ℝ v).dslope_comp Y 0 t (fun _ => h₀)
    rw [inner_sub_right, eq]
  refine ⟨ig, iK, ?_⟩
  unfold g k
  simp_rw [eg, ek]
  exact (self_gap_odd_bounds a ha cf cG ef df hb).1

/-- The first odd radial projection gap for a finite-dimensional profile. -/
theorem self_oc_gap (a : 𝔼) (ha : ‖a‖ = 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Y D : ℝ → E} (hy : ContinuousOn Y (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, Y (-t) = -Y t)
    (hder : ∀ t ∈ Ioo (-1) 1, HasDerivAt Y ((1 - t ^ 2)⁻¹ • D t) t)
    {B : ℝ} (hb : 6.3536 ≤ B) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => 2 * t / Real.sqrt (s t)
    let d := ∫ t, W t • Y t ∂ν
    let R := fun t => Y t - W t • d
    (∫ t, (25.41 + 6.38 * s t) * ‖R t‖ ^ 2 ∂ν) ≤
      ∫ t, (B + 1.14 * s t) * ‖D t - dslope Y 0 t‖ ^ 2 ∂ν := by
  intro ν s W d R
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e := stdOrthonormalBasis ℝ E
  have h (i : Fin (Module.finrank ℝ E)) := oc_gap_coordinate a ha hy hd he hder hb (e i)
  simp_rw [← e.sum_sq_inner_right, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (h i).1), integral_finsetSum _ (fun i _ => (h i).2.1)]
  exact Finset.sum_le_sum fun i _ => (h i).2.2

end HarmonicMap
