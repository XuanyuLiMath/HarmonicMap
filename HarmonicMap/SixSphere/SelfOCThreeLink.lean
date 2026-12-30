module

public import HarmonicMap.SixSphere.SelfOCThreeIntegral
public import HarmonicMap.SixSphere.SelfECProfile
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Payment for the radially odd one-to-two interaction

III.5E.1 of `main.tex`. The two reflected projections come from the
same smooth link. Their original pairing includes both radial derivatives.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- The odd comparison (OC3) with the residual (OC4) on angular degree one. -/
theorem self_oc_three_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b v : 𝔽) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let G := fun t w => (1 / 2 : ℝ) • (d t w - (-1 : ℝ) • d (-t) w)
    let B := fun z k => harmonicProj 5 1 (fun η : 𝕋 => F z η k)
    let D := fun z k => harmonicProj 5 2 (fun η : 𝕋 => F z η k)
    let X := fun z k => harmonicProj 5 1 (fun η : 𝕋 => G z η k)
    let Y := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := fun t => (51.8925 * r t - 4.7175 * r t ^ 3) • b +
      ((-298.03125) * r t + 27.09375 * r t ^ 3) • v
    let I := fun t => selfPairRaw 1 t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (B t) (D t) (X t) (Y t)
    let L := fun t => (selfModeV 1)⁻¹ • (∑ k, degreeStep 5 0 k (B t k))
    let A := fun t => (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (D t k))
    let U := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (D t k))
    let H := fun t => ‖L t‖ ^ 2
    let W := fun t => selfOCZ (r t) * ‖A t‖ ^ 2 +
      (selfOCZ (r t) + 6.12 + 12.67 * s t) *
        ((∑ k, ‖D t k‖ ^ 2) - ‖A t‖ ^ 2 - ‖U t‖ ^ 2) + selfOCY (r t) * ‖U t‖ ^ 2
    let N := fun t => ∑ k, ‖B t k‖ ^ 2
    let K := fun t => X t - (1 / t) • B t + t • B t
    let T := fun t => ((∑ k, ‖X t k‖ ^ 2) + 5 * N t) / s t
    let R := fun t => (1.43 + 1.375 * t ^ 2 / s t) * (N t - H t) +
      (3.28 + 1.175 * t ^ 2 / s t) * H t + 0.60 / s t * (∑ k, ‖K t k‖ ^ 2)
    Integrable I ν ∧ Integrable W ν ∧ Integrable N ν ∧ Integrable T ν ∧ Integrable R ν ∧
      |∫ t, I t ∂ν| + g * (∫ t, R t ∂ν) ≤
        g * ((∫ t, T t ∂ν) - 5.12 * (∫ t, N t ∂ν)) + (∫ t, W t ∂ν) := by
  intro ι a r Z q d F G B D X Y ν s g J M I L A U H W N K T R
  obtain ⟨cB, cX, dB⟩ := self_ec_profile hu e f (-1) 1
  obtain ⟨cD, cY, dD⟩ := self_ec_profile hu e f (-1) 2
  have h₀ : B 0 = 0 := by
    have hF (w : 𝔽) : F 0 w = 0 := by simp [F]
    funext k
    simp only [B, hF, PiLp.zero_apply, Pi.zero_apply]
    have hz : (fun _ : 𝕋 => (0 : ℝ)) =ᵐ[sphereMeasure 𝔽] ⇑(0 : Lp ℝ 2 (sphereMeasure 𝔽)) :=
      (Lp.coeFn_zero ℝ 2 _).symm
    simpa only [zero_mul, zero_add, zero_smul] using harmonicProj_linear_combo (j := 1) 0 0 hz hz
  have hb (z : ℝ) (k : Fin 6) : B z k ∈ sphericalHarmonic 5 1 := harmonicProj_mem 5 1 _
  have hd (z : ℝ) (k : Fin 6) : D z k ∈ sphericalHarmonic 5 2 := harmonicProj_mem 5 2 _
  have hx (z : ℝ) (k : Fin 6) : X z k ∈ sphericalHarmonic 5 1 := harmonicProj_mem 5 1 _
  exact self_oc_three_integral a (e.norm_eq_one _) b v cB cD cX cY hb hd hx h₀ dB dD

end HarmonicMap
