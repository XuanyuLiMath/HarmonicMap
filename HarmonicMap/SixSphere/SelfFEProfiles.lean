module

public import HarmonicMap.SixSphere.SelfFEMean
public import HarmonicMap.SixSphere.SelfWRRegular
public import HarmonicMap.SixSphere.SelfWRProfiles
import Mathlib.Tactic.Ring

/-!
# The even mean on a smooth link

III.5C.1–2 of `main.tex`. Reindex the target frame to obtain the
scaled derivative of each strong coordinate. Project by reflection
before taking the two moments.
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

/-- Regularity and moments of the even angular average in the six strong directions. -/
theorem self_fe_profiles {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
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
    ∀ i, ContinuousOn (fun t => F t i) (Icc (-1) 1) ∧
      ContinuousOn (fun t => D t i) (Icc (-1) 1) ∧
      (∀ t ∈ Ioo (-1) 1, HasDerivAt (fun z => F z i) (D t i / s t) t) ∧
      (∀ t ∈ Icc (-1) 1, F (-t) i = F t i) ∧
      (∫ t, F t i ∂ν) = m i ∧ 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i := by
  intro B a ν s X Y H F D J m b i
  let w := Equiv.swap (Fin.last 6) i.castSucc
  have hw : f.reindex w (Fin.last 6) = f i.castSucc := by
    rw [OrthonormalBasis.reindex_apply]
    simp [w]
  have hr := self_wr_regular hu e (f.reindex w)
  dsimp only at hr
  rw [hw] at hr
  obtain ⟨hy, hD, hd⟩ := hr
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let α := 7 * ∫ t, t * Y t i ∂ν
  have hα : (∫ t, t * Y t i ∂ν) = α / 7 := by unfold α; ring
  obtain ⟨hf, hg, hp, he, -⟩ := self_wr_profiles a ha hy hD hd α hα
  exact ⟨hf, hg, hp, he, self_fe_mean hu e (f i.castSucc) hy⟩

end HarmonicMap
