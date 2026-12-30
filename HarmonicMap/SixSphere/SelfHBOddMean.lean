module

public import HarmonicMap.SixSphere.SelfFOLink
import HarmonicMap.SixSphere.SelfFOMoments
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# Separating the two charges on the odd angular mean

III.5D.4 of `main.tex`. Split the coefficient of (FO3) into the
remaining cost, the mass weighted by squared radius and the full mass.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The odd mean retains separate charges for (OC2) and (OC5). -/
theorem self_hb_odd_mean {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {d₀ : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = d₀ i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let Y := fun t (i : Fin 6) => ∫ η, (⟪u (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let H := fun t (i : Fin 6) => ∫ η, (⟪conformalField u a (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (Y t i - Y (-t) i) / 2)
    let D := fun t => WithLp.toLp 2 (fun i => (H t i + H (-t) i) / 2)
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, d₀ i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => d₀ i.castSucc - ρ₀)
    let p := 52 * ‖S₀‖ / 6.85
    let α := d₀ (Fin.last 6)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let β := (⟪B₀, f (Fin.last 6)⟫ : ℝ)
    let Y₀ := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
    let m := π₀ (sphereAverage u)
    let b := π₀ B₀
    let v := m + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let R := selfWRSixR β Y₀
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let ρ := 1 - 1.63 * α ^ 2
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (ρ - R))
    let A := selfWSScale u e f d₀
    let o := fun j => WithLp.toLp 2 (fun i : Fin 6 => selfZonalCoeff ν (fun t => F t i) j)
    let W := fun k => selfFOWeight (2 * k + 3) * ‖o (2 * k + 3)‖ ^ 2
    let V := fun t => (6.3536 + 1.14 * s t) * ‖D t‖ ^ 2 + selfFEPotential t * ‖F t‖ ^ 2
    let C := fun t => (1 + 6 * s t + 0.09 + 2 * t ^ 2 + 2.6 * χ) * ‖F t‖ ^ 2
    p < 1 → α ^ 2 ≤ 0.10 →
    (1.049 + 1.30 * α ^ 2) * ((0.15 * ‖B₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857)
      + 1.63 * α ^ 2 + 0.269 * p ^ 2 < 1 →
    Summable W ∧ Integrable V ν ∧ Integrable C ν ∧
      (∫ t, C t ∂ν) + (3.26 + 5.76 * p ^ 2) * (∫ t, s t * ‖F t‖ ^ 2 ∂ν) +
        selfFOH g * (∫ t, ‖F t‖ ^ 2 ∂ν) + (0.84 + 0.38 * τ) * ‖o 3‖ ^ 2 ≤
        (∫ t, V t ∂ν) + A * ∑' k, W k := by
  intro B a ν s X Y H F D M₀ ρ₀ S₀ p α B₀ π₀ β Y₀ m b v g R τ j ρ χ A o W V C hp hα h₃
  obtain ⟨hs, iV, -, h⟩ := self_fo_link hu hA hp hα h₃
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cf : ContinuousOn F (Icc (-1) 1) := (self_fo_moments hu hA).1
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cc : ContinuousOn (fun t => 1 + 6 * s t + 0.09 + 2 * t ^ 2 + 2.6 * χ)
      (Icc (-1) 1) := by fun_prop
  have iC : Integrable C ν := self_pair_integrable a ha (cc.mul (cf.norm.pow 2))
  let k := 3.26 + 5.76 * p ^ 2
  let Q := fun t => (1 + 6 * s t + 0.09 + 2 * t ^ 2 + 2.6 * χ + k * s t + selfFOH g) * ‖F t‖ ^ 2
  have iS : Integrable (fun t => k * (s t * ‖F t‖ ^ 2)) ν :=
    (self_pair_integrable a ha (cs.mul (cf.norm.pow 2))).const_mul k
  have iF : Integrable (fun t => selfFOH g * ‖F t‖ ^ 2) ν :=
    (self_pair_integrable a ha (cf.norm.pow 2)).const_mul _
  have iCS : Integrable (fun t => C t + k * (s t * ‖F t‖ ^ 2)) ν := iC.add iS
  have hQ : (∫ t, Q t ∂ν) = (∫ t, C t ∂ν) + k * (∫ t, s t * ‖F t‖ ^ 2 ∂ν) +
      selfFOH g * (∫ t, ‖F t‖ ^ 2 ∂ν) := by
    have he (t : ℝ) : Q t = C t + k * (s t * ‖F t‖ ^ 2) + selfFOH g * ‖F t‖ ^ 2 := by
      unfold Q C
      rw [add_mul, add_mul, mul_assoc k]
    simp_rw [he]
    rw [integral_add iCS iF, integral_add iC iS, integral_const_mul, integral_const_mul]
  refine ⟨hs, iV, iC, ?_⟩
  change (∫ t, Q t ∂ν) + (0.84 + 0.38 * τ) * ‖o 3‖ ^ 2 ≤ (∫ t, V t ∂ν) + A * ∑' k, W k at h
  rw [hQ] at h
  exact h

end HarmonicMap
