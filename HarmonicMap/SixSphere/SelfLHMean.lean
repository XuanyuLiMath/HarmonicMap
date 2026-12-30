module

public import HarmonicMap.SixSphere.SelfFEProfiles
import HarmonicMap.SixSphere.SelfLHGap
import HarmonicMap.SixSphere.SelfHBEvenDerivative
import HarmonicMap.SixSphere.SelfWRLow
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The degree-four gap for the strong even mean

III.6B.1 of `main.tex`, (6B.2). The quadratic energy from the scalar
gap cancels the exact energy subtracted from the derivative.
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

private theorem lh_coordinate (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, F (-t) = F t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt F (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let m := ∫ t, F t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * F t ∂ν)
    36 * (∫ t, (F t - (m + 21 / 8 * (t ^ 2 - 1 / 7) * b)) ^ 2 ∂ν) ≤
      ∫ t, (D t - 21 / 4 * t * s t * b) ^ 2 / s t ∂ν := by
  intro ν s m b
  have hp (t : ℝ) : selfLEProj ν F t = m + 21 / 8 * (t ^ 2 - 1 / 7) * b := by
    unfold selfLEProj m b
    ring
  have h : 36 * (∫ t, (F t - selfLEProj ν F t) ^ 2 ∂ν) + 14 * selfZonalCoeff ν F 2 ^ 2 ≤
      ∫ t, D t ^ 2 / s t ∂ν := self_lh_gap a ha hf hD he hd
  have h₂ : selfZonalCoeff ν F 2 ^ 2 = 3 / 16 * b ^ 2 := (self_wr_low a ha hf).2.2.1
  simp_rw [hp, h₂] at h
  exact (le_sub_iff_add_le.mpr h).trans_eq (self_hb_even_derivative a ha hf hD hd)

/-- The residual mean is controlled by its residual radial derivative. -/
theorem self_lh_mean {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let Z := fun t => D t - (21 / 4 * t * s t) • b
    36 * (∫ t, ‖F t - P t‖ ^ 2 ∂ν) ≤ ∫ t, ‖Z t‖ ^ 2 / s t ∂ν := by
  intro B a ν s X Y H F D J m b P Z
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hi (i : Fin 6) : Integrable (fun t => (F t - P t) i ^ 2) ν := by
    have hc : ContinuousOn (fun t => (F t - P t) i) (Icc (-1) 1) := by
      simp only [P, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact (self_fe_profiles hu e f i).1.sub (by fun_prop)
    exact self_pair_integrable a ha (hc.pow 2)
  have hj (i : Fin 6) : Integrable (fun t => Z t i ^ 2 / s t) ν := by
    have hc : ContinuousOn (fun t => Z t i) (Icc (-1) 1) := by
      simp only [Z, s, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      exact (self_fe_profiles hu e f i).2.1.sub (by fun_prop)
    exact self_wr_energy_integrable a ha hc
  simp_rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
  rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hj i),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hf, hD, hd, he, hm, hb⟩ := self_fe_profiles hu e f i
  have h := lh_coordinate a ha (F := fun t => F t i) (D := fun t => D t i) hf hD he hd
  change (∫ t, F t i ∂ν) = m i at hm
  change 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i at hb
  dsimp only at h
  rw [hm, hb] at h
  simp only [P, Z, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  exact h

end HarmonicMap
