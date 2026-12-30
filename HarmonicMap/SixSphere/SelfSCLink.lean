module

public import HarmonicMap.SixSphere.SelfSCThree
public import HarmonicMap.SixSphere.SelfSCProfiles

/-!
# The strong even estimate on a smooth link

III.5C.3 of `main.tex`. The two squares have coefficients 14 and 5.5
after the deductions from (XO) and (WH9). The kinetic coefficient
may be taken equal to its lower bound or kept at the value in (W7).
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


/-- The smooth-link estimate (SC3) with the original linear correction. -/
theorem self_sc_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {c d : ℝ} (hc : 6.3536 ≤ c) (hp : 0.01 ≤ d) (α q l R : ℝ) :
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
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let p := fun t => F t - P t
    let g := fun t => X t - (21 / 4 * t * s t) • b
    let Δ := ∫ t, s t * ‖F t - (m + ((s t)⁻¹ - 5 / 4) • b)‖ ^ 2 ∂ν
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let K := fun t => -Real.sqrt 5 / 3 * (30.15375 * s t - 3.2385 * s t ^ 2 -
      0.14025 * s t ^ 3) * ⟪F t, Y t⟫ +
        ((26 + 5.28 * s t) * ‖Y t‖ ^ 2 + 5.5 * ‖D t‖ ^ 2)
    let U := fun t => Y t + (1 / Real.sqrt 5) • P t
    let T := fun t => D t + (45 * Real.sqrt 5 / 66 * (t * (1 - 0.8 * t ^ 2))) • b
    let E := ∫ t, ‖g t‖ ^ 2 / s t ∂ν
    let M := ∫ t, ‖p t‖ ^ 2 ∂ν
    (α - d) * E + (2.2 - q - 15.25 * l * R) * M +
      14 * (∫ t, ‖U t‖ ^ 2 ∂ν) + 5.5 * (∫ t, ‖T t‖ ^ 2 ∂ν) +
      (4.138 + selfFEValue d) * ‖b‖ ^ 2 + 140.147 * ‖v‖ ^ 2 - 0.722 * ⟪b, v⟫ -
      0.065 * ‖j‖ ^ 2 ≤
      (∫ t, selfFEForm c t ‖X t‖ ‖F t‖ ∂ν) + α * E +
      ((selfStrongTerms u e f).1 + ∫ t, K t ∂ν) - 9.14 * ‖j‖ ^ 2 -
      (6 * Δ + (q + 15.25 * l * R) * M) -
      ((∫ t, (2 + 10 * s t) * ‖p t‖ ^ 2 ∂ν) + 12 * (∫ t, ‖U t‖ ^ 2 ∂ν)) := by
  intro B a ν s Z J m b V G N H F X C I Y D v P p g Δ j K U T E M
  have h := self_fe_profiles hu e f
  obtain ⟨cF, cX, cY, cD, hd, hl⟩ := self_sc_profiles hu e f
  rw [← hl, ← add_assoc ((∫ t, selfFEForm c t ‖X t‖ ‖F t‖ ∂ν) + α * E)]
  exact self_sc_three a (e.norm_eq_one _) (b := b) (m := m)
    (F := F) (X := X) (Y := Y) (D := D) cF cX cY cD
    (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.1) hd hc hp α q l R
    (fun i => (h i).2.2.2.2.1) (fun i => (h i).2.2.2.2.2)

end HarmonicMap
