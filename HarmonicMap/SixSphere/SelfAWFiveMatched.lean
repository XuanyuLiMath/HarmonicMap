module

public import HarmonicMap.SixSphere.SelfAWFiveLift
public import HarmonicMap.SixSphere.SelfXYOneContinuous
import HarmonicMap.Calculus.HomExt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# The expression (XY) in angular coordinates

III.4C.1–2 of `main.tex`. The last integral is the signed error
bounded by (XY1). The first is the term of Chapter 4D. The middle
two integrals are exactly the terms in (4C.5).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Split the entire (XY) integrand in the matched frame. -/
theorem self_aw_five_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (ht : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc) (hT : T (e (Fin.last 6)) = 0)
    (j : 𝔽) (α : ℝ) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let P := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let X := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let p := fun z η => P (u (X z η))
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let w := fun ξ => (⟪u ξ, f (Fin.last 6)⟫ : ℝ)
    let τ := fun ξ => (⟪u ξ, T (B j)⟫ : ℝ)
    let m := ∫ ξ : 𝕊, w ξ ∂μ
    let b := 14 * ∫ ξ : 𝕊, (Z ξ ^ 2 - 1 / 7) * w ξ ∂μ
    let v := m + 0.2 * b
    let h := 0.69 * b - 3.5 * v
    let K₀ := 0.45 * b + 1.5 * v
    let Λ : ℝ := 5 - (9 / 4) * 0.68 / (1 + 0.10 / 4)
    let c := fun z => 62.5 * (α * z - (h + (z ^ 2 - 1 / 7) * K₀))
    let d := fun z => 37.5 * h + (18.5 / 7 - 38.5 * z ^ 2) * K₀ - (3.5 + 7 * Λ) * α * z
    let k := fun ξ => 1 + 0.10 * Z ξ ^ 2
    let u₁ := fun ξ => k ξ • T ξ
    let dk := fun ξ => 6 - 2 * 0.10 + 24 * 0.10 * Z ξ ^ 2
    let W := fun ξ => 6.25 * k ξ * ⟪ξ, B j⟫ - ⟪ξ, B j⟫ *
      (3 * gradInner (homExt u) (homExt u₁) ξ - dk ξ * ⟪u ξ, T ξ⟫) -
        ⟪u ξ, conformalField u₁ (B j) ξ⟫
    let R := fun ξ => 2 * 0.10 * w ξ ^ 2 * W ξ
    let A := fun ξ => c (Z ξ) * w ξ * τ ξ + 2 * ⟪ξ, B j⟫ * w ξ * d (Z ξ)
    let ν := (μ).map (fun ξ : 𝕊 => Z ξ)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Y := fun z => ∫ η, y z η ∂σ
    let F := fun z => ∫ η, p z η ∂σ
    let g := fun η : 𝕋 => (⟪(η : 𝔽), j⟫ : ℝ)
    let J := fun z => c z * Y z * ⟪F z, j⟫
    let K := fun z => c z * (∫ η, (y z η - Y z) * ⟪p z η, j⟫ ∂σ)
    let L := fun z => 2 * r z * d z * ⟪harmonicProj 5 1 g, harmonicProj 5 1 (y z)⟫
    Integrable J ν ∧ Integrable K ν ∧ Integrable L ν ∧ Integrable (fun ξ : 𝕊 => R ξ) μ ∧
      (∫ ξ : 𝕊, A ξ + R ξ ∂μ) =
        (∫ z, J z ∂ν) + (∫ z, K z ∂ν) + (∫ z, L z ∂ν) + ∫ ξ : 𝕊, R ξ ∂μ := by
  intro B a P X y p Z w τ m b v h K₀ Λ c d k u₁ dk W R A ν r Y F g J K L
  have hc : Continuous c := by unfold c; fun_prop
  have hd : Continuous d := by unfold d; fun_prop
  obtain ⟨ia, ij, ik, il, h₀⟩ := self_aw_five_lift hu e f T ht hT j hc hd
  have iw : Continuous fun ξ : 𝕊 => W ξ := by
    unfold W u₁ k dk
    rw [show (0.10 : ℝ) = 0.1 by norm_num]
    exact (self_xy_one_continuous hu a (e.norm_eq_one _) T (B j)).1
  have hw : Continuous fun ξ : 𝕊 => w ξ :=
    (continuous_sphere_restrict hu.contDiffOn.continuousOn).inner continuous_const
  have c₂ : Continuous fun _ : 𝕊 => (2 * 0.10 : ℝ) := continuous_const
  have ir : Integrable (fun ξ : 𝕊 => R ξ) μ :=
    integrable_sphere_of_continuous 6 _ ((c₂.mul (hw.pow 2)).mul iw)
  refine ⟨ij, ik, il, ir, ?_⟩
  change Integrable (fun ξ : 𝕊 => A ξ) μ at ia
  rw [integral_add ia ir]
  exact congrArg (· + ∫ ξ : 𝕊, R ξ ∂μ) h₀

end HarmonicMap
