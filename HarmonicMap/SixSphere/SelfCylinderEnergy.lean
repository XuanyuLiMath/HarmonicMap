module

public import HarmonicMap.SixSphere.SelfAngularSmooth
public import HarmonicMap.SixSphere.SelfCylinderTrace
public import HarmonicMap.Defs.ConformalField
import HarmonicMap.Calculus.HomExt

/-!
# Energy on one angular slice

III.2A.2, `main.tex` lines 10548–10561. Apply the trace formula to the
derivative of the homogeneous extension, in the frame used to define the
slice. This includes the collapsed polar slices.
-/

open Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Angular energy equals the height-weighted density minus the axial square. -/
theorem self_cylinder_energy {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (B : 𝔽 →ₗᵢ[ℝ] 𝔼)
    (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) (w : 𝔽) (hw : w ∈ sphere 0 1) :
    let a := e (Fin.last 6)
    let F := fun y => B (r • y) + z • a
    let U := fun y => u (F y)
    gradNormSq (homExt U) w = (1 - z ^ 2) * gradNormSq (homExt u) (F w) -
      ‖conformalField u a (F w)‖ ^ 2 := by
  intro a F U
  let b := EuclideanSpace.basisFun (Fin 6) ℝ
  let D := fderiv ℝ (homExt u) (F w)
  obtain ⟨hF, -, dU⟩ := (self_angular_smooth hu B a h (e.norm_eq_one _) r z hr).2 w hw
  have hd : D (F w) = 0 :=
    fderiv_homExt_apply_self_eq_zero hu.contDiffOn
      (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hF).trans_ne one_ne_zero))
  have h₁ : gradNormSq (homExt U) w =
      ∑ i, ‖D (B (r • (b i - (⟪w, b i⟫ : ℝ) • w)))‖ ^ 2 := by
    refine (sum_normSq_apply_orthonormalBasis (stdOrthonormalBasis ℝ 𝔽) b
      (fderiv ℝ (homExt U) w)).trans ?_
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v => ‖v‖ ^ 2) (dU (b i))
  have h₂ : (∑ i, ‖D (e i)‖ ^ 2) = gradNormSq (homExt u) (F w) :=
    sum_normSq_apply_orthonormalBasis e (stdOrthonormalBasis ℝ 𝔼) D
  rw [← h₂]
  exact h₁.trans (self_cylinder_trace e B hB w (mem_sphere_zero_iff_norm.mp hw) r z hr D hd)

end HarmonicMap
