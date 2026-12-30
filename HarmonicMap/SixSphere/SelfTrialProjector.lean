module

public import HarmonicMap.Link.EqAll
import HarmonicMap.Link.AffineEnergy
import HarmonicMap.Link.SingularValues
import Mathlib.Tactic.NormNum

/-!
# Angular energy of the comparison projector

III.2A.3, `main.tex` lines 10672–10692. On the angular five-sphere,
the six projected columns have total squared norm five. Each of the two
terms in the derivative formula contributes the energy of the identity.
-/

open Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

/-- Pointwise squared norms of the projector, its derivative and the angular derivative. -/
theorem self_trial_projector (e : OrthonormalBasis (Fin 6) ℝ 𝔽)
    {η : 𝔽} (hη : η ∈ sphere (0 : 𝔽) 1) :
    let P := fun b w : 𝔽 => b - (⟪w, b⟫ : ℝ) • w
    (∑ i, ‖P (e i) η‖ ^ 2) = 5 ∧
      (∑ i, gradNormSq (homExt (P (e i))) η) = 10 ∧
      gradNormSq (homExt (fun w : 𝔽 => w)) η = 5 := by
  intro P
  let u := fun w : 𝔽 => w
  have hu : IsSmoothLink 5 5 u :=
    ⟨contDiffOn_homExt_of_contDiffOn contDiff_id.contDiffOn, fun _ hw => hw⟩
  have hn : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη
  have hd : gradNormSq (homExt u) η = 5 := by
    rw [gradNormSq_homExt_affine u 0 (ContinuousLinearMap.id ℝ 𝔽) 1
      (fun w _ => by simp [u]) (fun x y => by simp) η hη]
    norm_num [finrank_euclideanSpace_fin]
  have hp (i : Fin 6) : ‖P (e i) η‖ ^ 2 = 1 - ⟪e i, η⟫ ^ 2 :=
    normSq_proj_unit u hu (e.norm_eq_one i) hη
  have hg (i : Fin 6) : gradNormSq (homExt (P (e i))) η =
      gradNormSq (homExt fun w => (⟪u w, e i⟫ : ℝ)) η + ⟪e i, η⟫ ^ 2 * gradNormSq (homExt u) η := by
    have he : (fun w => (⟪e i, u w⟫ : ℝ)) = fun w => ⟪u w, e i⟫ :=
      funext fun w => real_inner_comm (u w) (e i)
    exact (gradNormSq_homExt_proj u hu (e i) hη).trans (by rw [he])
  have hs : (∑ i, gradNormSq (homExt fun w => (⟪u w, e i⟫ : ℝ)) η) =
      gradNormSq (homExt u) η := by
    simp only [gradNormSq_homExt_inner hu.contDiffOn _ hη]
    rw [sum_comm, gradNormSq_homExt_eq_sum_conformalField]
    exact sum_congr rfl fun j _ => e.sum_sq_inner_left _
  refine ⟨?_, ?_, hd⟩
  · simp only [hp, sum_sub_distrib, e.sum_sq_inner_right, hn]
    norm_num
  · simp only [hg, sum_add_distrib, ← sum_mul, e.sum_sq_inner_right, hs, hn]
    norm_num [hd]

end HarmonicMap
