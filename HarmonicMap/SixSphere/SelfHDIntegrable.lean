module

public import HarmonicMap.Defs.SelfHD
public import HarmonicMap.SixSphere.SelfHBProfiles
import HarmonicMap.SixSphere.SelfPairContinuous
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# Integrability of the low angular terms

III.5B and III.5H.1 of `main.tex`. The angular and derivative
parts of the quadratic form are separately integrable. The raw
adjacent pairings and cubic mass also extend to both poles.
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

/-- Separate angular and weighted derivative terms in degree two, for either parity. -/
theorem self_hd_two_integrable {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c p : ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun (c : ℝ) t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun i t k => harmonicProj 5 i (fun η : 𝕋 => F c t η k)
    let X := fun t k => harmonicProj 5 2 (fun η : 𝕋 => D c t η k)
    let j := fun t k => harmonicProj 5 2 (fun η : 𝕋 => currentOperator (F c t) η k)
    let C := fun t => ∑ k, ⟪j t k, x 2 t k⟫
    let L := fun t => (selfModeV 4)⁻¹ • ∑ k, degreeStep 5 3 k (x 4 t k)
    let V₂ := fun t => selfHBAngular p (r t) (C t) (x 2 t) (L t)
    let Q₂ := fun t => (selfWRBc + 1.14 * (1 - t ^ 2)) * (∑ k, ‖X t k‖ ^ 2)
    Integrable V₂ ν ∧ Integrable Q₂ ν := by
  intro B a r Z q d F D ν x X j C L V₂ Q₂
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨cv, -, -, -, cq⟩ := self_hb_profiles hu e f c p
  exact ⟨self_pair_integrable a ha cv, self_pair_integrable a ha cq⟩

/-- The quadratic form, every adjacent pair, and the cubic mass are integrable in height. -/
theorem self_hd_integrable {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : ℝ) (b v : 𝔽) (p : ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun (c : ℝ) t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => selfHDTwo (F c t) (D c t) t p) ν ∧
      (∀ i, Integrable (fun t => selfHDPair (F c t) (D c t) t b v i) ν) ∧
      Integrable (fun t => ∑ k, ‖harmonicProj 5 3 (fun η : 𝕋 => F c t η k)‖ ^ 2) ν := by
  intro B a r Z q d F D ν
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨iv, iq⟩ := self_hd_two_integrable hu e f c p
  refine ⟨iv.add iq, fun i => ?_,
    self_pair_integrable a ha (self_hb_mass_continuous (self_ec_profile hu e f c 3).1)⟩
  let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
  let M := fun t => (63.75 * (1 + 0.10 * t ^ 2) * r t) • ((0.74 : ℝ) • b - (4.25 : ℝ) • v)
  have hJ : ContinuousOn J (Icc (-1) 1) := by
    unfold J selfWJCoeffB selfWJCoeffV selfWJD r
    fun_prop
  have hM : ContinuousOn M (Icc (-1) 1) := by
    unfold M r
    fun_prop
  obtain ⟨cx, cX, -⟩ := self_ec_profile hu e f c i
  obtain ⟨cy, cY, -⟩ := self_ec_profile hu e f c (i + 1)
  exact self_pair_integrable a ha (self_pair_raw_continuous i b v hJ hM cx cy cX cY)

end HarmonicMap
