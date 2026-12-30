module

public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfXOIntegrable
import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# The symmetric projection in the vector moment bound

III.5F.3 of `main.tex`, (5F.5). The symmetric trace-free part of the
integrated matrix gives the projected mass. Its columns are controlled
by the full vector moments in the target frame.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The height-radius projection of the symmetric part is bounded by the six vector moments. -/
theorem self_os_vector_bound (a : 𝔼) (ha : ‖a‖ = 1)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (m : Fin 6 → 𝔼)
    {O : ℝ → 𝕄} (co : ContinuousOn O (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∀ i j : Fin 6, (∫ t, t * r t * O t i j ∂ν) = 6 * ⟪m j, f i.castSucc⟫) →
      (∑ i, ∑ j, 21 / 2 * (∫ t, t * r t * selfAKSym (O t) i j ∂ν) ^ 2) ≤
        ∑ j, 63 * ‖m j‖ ^ 2 := by
  intro ν r hm
  let M := ∫ t, (t * r t) • O t ∂ν
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hi := self_xo_integrable a ha (f := fun t => (t * r t) • O t)
    ((continuous_id.mul cr).continuousOn.smul co)
  have hL (L : 𝕄 →L[ℝ] ℝ) : (∫ t, t * r t * L (O t) ∂ν) = L M := by
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
      (L.integral_comp_comm hi)
    exact (L.map_smul (t * r t) (O t)).symm
  let entry (i j : Fin 6) : 𝕄 →ₗ[ℝ] ℝ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hM (i j : Fin 6) : M i j = 6 * ⟪m j, f i.castSucc⟫ :=
    (hL (entry i j).toContinuousLinearMap).symm.trans (hm i j)
  obtain ⟨A, _, _, hA, -, -⟩ := self_ak_frame_maps
  have hS (i j : Fin 6) : (∫ t, t * r t * selfAKSym (O t) i j ∂ν) = selfAKSym M i j := by
    rw [← hA]
    exact hL ((entry i j).toContinuousLinearMap.comp A)
  have hcol : ‖M‖ ^ 2 ≤ 36 * ∑ j, ‖m j‖ ^ 2 := by
    rw [self_ak_frobenius, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := f.sum_sq_inner_left (m j)
    rw [Fin.sum_univ_castSucc] at h
    simp only [hM, mul_pow, ← Finset.mul_sum]
    linarith only [h, sq_nonneg (⟪m j, f (Fin.last 6)⟫ : ℝ)]
  simp only [hS, ← Finset.mul_sum]
  rw [← self_ak_frobenius]
  linarith only [hcol, (self_ak_frame M).2.2.2.2,
    sq_nonneg (selfAKTrace M), sq_nonneg ‖selfAKSkew M‖]

end HarmonicMap
