module

public import HarmonicMap.Defs.SelfHD
public import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfAngularL2Joint
import HarmonicMap.SixSphere.SelfAngularL2Mass
import HarmonicMap.SixSphere.SelfAxesCoordinate
import Mathlib.Tactic.FunProp

/-!
# Continuity of the angular mean and mixed densities

III.5B.1, (AK0) and (LI) of `main.tex`. The quadratic projection
is used only through a continuous family in angular L².
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

private theorem hd_mean_theta (T : 𝕄) {F : ℝ → 𝔽 → 𝔽}
    (hf : ContinuousOn (fun x : ℝ × 𝕋 => F x.1 x.2) 𝕂)
    {W : ℝ → 𝔽} (hw : ContinuousOn W (Icc (-1) 1)) :
    ContinuousOn (fun t => ∫ η : 𝕋, selfAKTheta T η * ⟪W t, degreePart 5 2 (F t) η⟫ ∂σ)
      (Icc (-1) 1) := by
  let A := fun (t : ℝ) (η : 𝕋) => selfAKTheta T η • W t
  have ct : ContinuousOn (fun x : ℝ × 𝕋 => selfAKTheta T x.2) 𝕂 :=
    ((self_axes_tests_continuous T).2.comp
      (continuous_subtype_val.comp continuous_snd)).continuousOn
  have ca : ContinuousOn A.uncurry 𝕂 :=
    ct.smul (hw.comp continuous_fst.continuousOn (fun _ h => h.1))
  have cf := self_angular_l2_joint (F := fun t η => F t η) hf
  have h := self_angular_l2_inner (self_angular_l2_joint ca)
    (self_angular_l2_projection (F := F) cf 2).2
  simpa only [A, real_inner_smul_left] using h

/-- Continuity on the closed cylinder gives both densities up to the poles. -/
theorem self_hd_mean_regular (T : 𝕄) {F D : ℝ → 𝔽 → 𝔽}
    (hf : ContinuousOn (fun x : ℝ × 𝕋 => F x.1 x.2) 𝕂)
    (hd : ContinuousOn (fun x : ℝ × 𝕋 => D x.1 x.2) 𝕂) :
    ContinuousOn (fun t => selfHDMean (F t) (D t) t) (Icc (-1) 1) ∧
      ContinuousOn (fun t => selfHDMixed (F t) t T) (Icc (-1) 1) := by
  let W := fun t => ∫ η : 𝕋, F t η ∂σ
  let X := fun t => ∫ η : 𝕋, D t η ∂σ
  let G := fun t (η : 𝕋) => (⟪(η : 𝔽), F t η⟫ : ℝ) • (η : 𝔽)
  let U := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • (∫ η, G t η ∂σ) - W t)
  have cw : ContinuousOn W (Icc (-1) 1) := self_aw_mean (g := fun t η => F t η) hf
  have cx : ContinuousOn X (Icc (-1) 1) := self_aw_mean (g := fun t η => D t η) hd
  have cη : ContinuousOn (fun x : ℝ × 𝕋 => (x.2 : 𝔽)) 𝕂 :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  have cg : ContinuousOn G.uncurry 𝕂 := (cη.inner (𝕜 := ℝ) hf).smul cη
  have cu : ContinuousOn U (Icc (-1) 1) :=
    (continuousOn_const (c := (Real.sqrt 5)⁻¹)).smul
      (((continuousOn_const (c := (6 : ℝ))).smul (self_aw_mean cg)).sub cw)
  have cq := hd_mean_theta (F := F) T hf cw
  constructor
  · have cp : Continuous selfFEPotential := by unfold selfFEPotential; fun_prop
    exact ((show ContinuousOn (fun t : ℝ => selfWRBc + 1.14 * (1 - t ^ 2))
      (Icc (-1) 1) by fun_prop).mul (cx.norm.pow 2)).add (cp.continuousOn.mul (cw.norm.pow 2))
  · let V := fun t : ℝ => 30.15375 * (1 - t ^ 2) - 3.2385 * (1 - t ^ 2) ^ 2 -
      0.14025 * (1 - t ^ 2) ^ 3
    have cr : ContinuousOn (fun t : ℝ => 2 * Real.sqrt (1 - t ^ 2)) (Icc (-1) 1) := by
      fun_prop
    have cv : ContinuousOn (fun t => Real.sqrt 5 / 3 * V t) (Icc (-1) 1) := by
      unfold V
      fun_prop
    exact (cr.mul cq).sub (cv.mul (cw.inner (𝕜 := ℝ) cu))

end HarmonicMap
