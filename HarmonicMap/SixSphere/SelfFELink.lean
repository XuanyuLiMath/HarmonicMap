module

public import HarmonicMap.SixSphere.SelfFEProfiles
public import HarmonicMap.SixSphere.SelfFEVector
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The even angular estimate on the link

III.5C.1–2 of `main.tex`. Apply (FE2) to the six actual angular
averages with the original derivative coefficient of (W7).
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

/-- The bound (FE2) for smooth links, at every d from the first knot onward. -/
theorem self_fe_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {d : ℝ} (hd : 0.01 ≤ d) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let Y := fun t (i : Fin 6) => ∫ η, (⟪u (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let H := fun t (i : Fin 6) => ∫ η, (⟪conformalField u a (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (Y t i + Y (-t) i) / 2)
    let D := fun t => WithLp.toLp 2 (fun i => (H t i - H (-t) i) / 2)
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let m := J (sphereAverage u)
    let b := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let v := m + (0.2 : ℝ) • b
    let p := fun t => F t - (m + (21 / 8 * (t ^ 2 - 1 / 7)) • b)
    let g := fun t => D t - (21 / 4 * t * s t) • b
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) • b
    (selfFEValue d + 0.011) * ‖b‖ ^ 2 + 0.65 * ‖v‖ ^ 2 +
      (-0.26 + 45.53 / 7 - 7.1) * ⟪b, v⟫ ≤
      (∫ t, selfFEForm selfWRBc t ‖D t‖ ‖F t‖ ∂ν) -
      (-90.7 * ‖m‖ ^ 2 + 7.1 * ⟪m, b⟫ - 3.36 * ‖b‖ ^ 2) +
      d * (∫ t, ‖g t‖ ^ 2 / s t ∂ν) - 36 * (∫ t, s t * ‖F t - P t‖ ^ 2 ∂ν) -
      (∫ t, (4.2 + 10 * s t) * ‖p t‖ ^ 2 ∂ν) := by
  intro B a ν s X Y H F D J m b v p g P
  have h := self_fe_profiles hu e f
  have hc : 6.3536 ≤ selfWRBc := by norm_num [selfWRBc]
  exact self_fe_vector a (e.norm_eq_one _) (F := F) (D := D) (m := m) (b := b)
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.2.1)
    (fun i => (h i).2.2.1) hc hd (fun i => (h i).2.2.2.2.1) (fun i => (h i).2.2.2.2.2)

end HarmonicMap
