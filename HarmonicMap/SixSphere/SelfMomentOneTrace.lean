module

public import HarmonicMap.SixSphere.MeanEnergy
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.Ring

/-!
# Scalar traces of the first moment

III.3E.1, `main.tex` lines 13107–13133, (M.1). Parseval in the target
frame reduces the two scalar traces to the ordinary first moment and the
first moment of the energy density.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Both scalar terms in (M.1) vanish in any orthonormal target frame. -/
theorem self_moment_one_trace {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (a : 𝔼) :
    let g := fun i (ξ : 𝕊) => ⟪u ξ, f i⟫
    let L := fun i (ξ : 𝕊) => gradNormSq (homExt u) ξ * g i ξ
    (∑ i, ∫ ξ, ⟪(ξ : 𝔼), a⟫ * g i ξ * g i ξ ∂μ) = 0 ∧
    (∑ i, ∫ ξ, ⟪(ξ : 𝔼), a⟫ * g i ξ * L i ξ ∂μ) = 0 := by
  intro g L
  have ca : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cg (i) : Continuous (g i) := continuous_inner_const hu.contDiffOn (f i)
  have ce : Continuous fun ξ : 𝕊 => gradNormSq (homExt u) ξ :=
    continuous_sphere_of_continuousOn (continuousOn_gradNormSq (d := 6) hu.contDiffOn)
  have hm (ξ : 𝕊) : ∑ i, g i ξ ^ 2 = 1 := by
    unfold g
    rw [f.sum_sq_inner_left, mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere _ ξ.2), one_pow]
  constructor
  · have hi (i : Fin 7) : Integrable (fun ξ : 𝕊 => ⟪(ξ : 𝔼), a⟫ * g i ξ * g i ξ) μ :=
      integrable_sphere_of_continuous 6 _ ((ca.mul (cg i)).mul (cg i))
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    refine Eq.trans ?_ (sphere_inner_mean_zero 6 a)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [mul_assoc, ← sq, ← mul_sum, hm, mul_one]
  · have hi (i : Fin 7) : Integrable (fun ξ : 𝕊 => ⟪(ξ : 𝔼), a⟫ * g i ξ * L i ξ) μ :=
      integrable_sphere_of_continuous 6 _ ((ca.mul (cg i)).mul (ce.mul (cg i)))
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    refine Eq.trans ?_ (integral_gradNormSq_mul_inner_eq_zero hu hharm a)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have he (i) : ⟪(ξ : 𝔼), a⟫ * g i ξ * L i ξ =
        gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼), a⟫ * g i ξ ^ 2 := by
      unfold L
      ring
    simp only [he, ← mul_sum, hm, mul_one]

end HarmonicMap
