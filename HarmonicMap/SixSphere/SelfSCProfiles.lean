module

public import HarmonicMap.SixSphere.SelfSCFirst
public import HarmonicMap.SixSphere.SelfSCLower
public import HarmonicMap.SixSphere.SelfSCStrong
public import HarmonicMap.SixSphere.SelfSCIdentity
import Mathlib.Tactic.Ring

/-!
# The linear functional on the actual even profiles

III.5C.3 of `main.tex`. Use the same projected averages and derivatives
in (FE2), the strong quadratic and the first part of (2B.2).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽


/-- The regularity and the strong linear identity used to lift (SC3). -/
theorem self_sc_profiles {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let Z := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let m := J (sphereAverage u)
    let b := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let G := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (u (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let N := fun t (i : Fin 6) => ∫ η, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let H := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (conformalField u a (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let X := fun t => WithLp.toLp 2 (fun i => (N t i - N (-t) i) / 2)
    let C := fun t => (1 / 2 : ℝ) • (G t + G (-t))
    let I := fun t => (1 / 2 : ℝ) • (H t - H (-t))
    let Y := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • C t - F t)
    let D := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • I t - X t)
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let K := fun t => -Real.sqrt 5 / 3 * (30.15375 * s t - 3.2385 * s t ^ 2 -
      0.14025 * s t ^ 3) * ⟪F t, Y t⟫ +
        ((26 + 5.28 * s t) * ‖Y t‖ ^ 2 + 5.5 * ‖D t‖ ^ 2)
    let S := (-75 * 1.69 - 2 * (8.67 + 1.02 / 7)) * ⟪m, j⟫ - 2.04 / 14 * ⟪b, j⟫
    ContinuousOn F (Icc (-1) 1) ∧ ContinuousOn X (Icc (-1) 1) ∧
      ContinuousOn Y (Icc (-1) 1) ∧ ContinuousOn D (Icc (-1) 1) ∧
      (∀ t ∈ Ioo (-1) 1, HasDerivAt Y ((s t)⁻¹ • D t) t) ∧
      (∫ t, selfSCForm b m t (F t) (Y t) (D t) ∂ν) + S =
        (selfStrongTerms u e f).1 + ∫ t, K t ∂ν := by
  intro B a ν s Z J m b V G N H F X C I Y D v j K S
  have h := self_fe_profiles hu e f
  obtain ⟨cG, cH, dg⟩ := self_sc_first hu e f
  obtain ⟨cF, cX, cY, cD, hg, hd⟩ := self_sc_lower (F := F) (X := X) (G := G) (H := H)
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1) cG cH dg
  refine ⟨cF, cX, cY, cD, hd, ?_⟩
  have hf (t : ℝ) : F t = (1 / 2 : ℝ) • (V t + V (-t)) := by
    ext i
    change (V t i + V (-t) i) / 2 = (1 / 2 : ℝ) * (V t i + V (-t) i)
    ring
  obtain ⟨cV, hl⟩ := self_sc_strong hu e f
  rw [hl]
  exact self_sc_identity a (e.norm_eq_one _) (m := m) (b := b) (V := V) (G := G)
    (F := F) (Y := Y) (D := D) cV cG cF cY cD hf hg (fun i => (h i).2.2.2.2.1)
    (fun i => (h i).2.2.2.2.2)

end HarmonicMap
