module

public import HarmonicMap.SixSphere.SelfXOMoments
public import HarmonicMap.SixSphere.SelfWRRegular
public import HarmonicMap.SixSphere.SelfWRProfiles

/-!
# The odd strong angular average

III.5D.4 of `main.tex`, (FO3). The weak first harmonic is orthogonal
to the six strong target directions. Thus reflection requires no
linear correction to any of the six odd profiles.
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

/-- Regularity and vanishing height moment of the odd strong profiles. -/
theorem self_fo_profiles {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let Y := fun t (i : Fin 6) => ∫ η, (⟪u (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let H := fun t (i : Fin 6) => ∫ η, (⟪conformalField u a (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (Y t i - Y (-t) i) / 2)
    let D := fun t => WithLp.toLp 2 (fun i => (H t i + H (-t) i) / 2)
    ∀ i, ContinuousOn (fun t => F t i) (Icc (-1) 1) ∧
      ContinuousOn (fun t => D t i) (Icc (-1) 1) ∧
      (∀ t ∈ Ioo (-1) 1, HasDerivAt (fun z => F z i) (D t i / s t) t) ∧
      (∀ t ∈ Icc (-1) 1, F (-t) i = -F t i) ∧
      (∫ t, t * F t i ∂ν) = 0 := by
  intro B a ν s X Y H F D i
  let w := Equiv.swap (Fin.last 6) i.castSucc
  have hw : f.reindex w (Fin.last 6) = f i.castSucc := by
    rw [OrthonormalBasis.reindex_apply]
    simp [w]
  have hr := self_wr_regular hu e (f.reindex w)
  dsimp only at hr
  rw [hw] at hr
  obtain ⟨hy, hD, hd⟩ := hr
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hm : (∫ t, t * Y t i ∂ν) = ⟪firstHarmonic u (e (Fin.last 6)), f i.castSucc⟫ / 7 :=
    (self_xo_moments hu e (f i.castSucc)).2.2
  rw [hA, real_inner_smul_left, f.orthonormal.2 (Fin.castSucc_ne_last i).symm,
    mul_zero] at hm
  have hp := (self_wr_profiles a ha hy hD hd 0 hm).2.2.2.2
  simp only [zero_mul, sub_zero] at hp
  exact hp

end HarmonicMap
