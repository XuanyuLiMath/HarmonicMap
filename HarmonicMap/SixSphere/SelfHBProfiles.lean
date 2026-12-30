module

public import HarmonicMap.SixSphere.SelfHBRegular
public import HarmonicMap.SixSphere.SelfHBContinuous
public import HarmonicMap.SixSphere.SelfHTModeRotation
public import HarmonicMap.SixSphere.SelfECProfile
import Mathlib.Tactic.FunProp

/-!
# Continuity of the degree-two terms on either reflection

III.5D.1 of `main.tex`. The rotation identity avoids any need for
control of the pointwise angular derivative at the poles.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))
local notation "𝓑" => (Fin 6 → 𝓛)

/-- All the costs of the degree-two allocation before dividing by the height. -/
theorem self_hb_profiles {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c p : ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun t k => harmonicProj 5 2 (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 2 (fun η : 𝕋 => D t η k)
    let b := fun t k => harmonicProj 5 4 (fun η : 𝕋 => F t η k)
    let j := fun t k => harmonicProj 5 2 (fun η : 𝕋 => currentOperator (F t) η k)
    let C := fun t => ∑ k, ⟪j t k, x t k⟫
    let L := fun t => (selfModeV 4)⁻¹ • ∑ k, degreeStep 5 3 k (b t k)
    let V := fun t => selfHBAngular p (r t) (C t) (x t) (L t)
    let M := fun t => ∑ k, ‖x t k‖ ^ 2
    let Y := fun t => ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (x t k)‖ ^ 2
    let U := fun t => ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (X t k)‖ ^ 2
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => selfWRBc + 1.14 * s t
    let Q := fun t => W t * (∑ k, ‖X t k‖ ^ 2)
    ContinuousOn V (Icc (-1) 1) ∧ ContinuousOn M (Icc (-1) 1) ∧
      ContinuousOn Y (Icc (-1) 1) ∧ ContinuousOn U (Icc (-1) 1) ∧
      ContinuousOn Q (Icc (-1) 1) := by
  intro B a r Z q d F D x X b j C L V M Y U s W Q
  obtain ⟨cx, cX, -⟩ := self_ec_profile hu e f c 2
  have cb : ContinuousOn b (Icc (-1) 1) := (self_ec_profile hu e f c 4).1
  have cm : ContinuousOn M (Icc (-1) 1) := self_hb_mass_continuous cx
  have cy : ContinuousOn Y (Icc (-1) 1) :=
    (self_hb_step_continuous 1 (selfModeV 2)⁻¹ cx).norm.pow 2
  have cu : ContinuousOn U (Icc (-1) 1) :=
    (self_hb_step_continuous 1 (selfModeV 2)⁻¹ cX).norm.pow 2
  have cp := (self_hb_step_continuous 3 (selfModeU 2)⁻¹ cx).norm.pow 2
  have cc : ContinuousOn C (Icc (-1) 1) := by
    refine ((cm.add ((continuousOn_const (c := ((1 : ℕ) : ℝ) + 4)).mul cy)).sub
      ((continuousOn_const (c := ((1 : ℕ) : ℝ) + 2)).mul cp)).congr ?_
    exact fun t ht => (self_ht_mode_rotation 1 (self_hb_regular hu e f c t ht)).2
  have cw : ContinuousOn W (Icc (-1) 1) := by unfold W s; fun_prop
  exact ⟨self_hb_angular_continuous p cc cx (self_hb_step_continuous 3 (selfModeV 4)⁻¹ cb),
    cm, cy, cu, cw.mul (self_hb_mass_continuous cX)⟩

end HarmonicMap
