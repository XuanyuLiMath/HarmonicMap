module

public import HarmonicMap.SixSphere.SelfHJOddMerge
public import HarmonicMap.SixSphere.SelfHDOne
public import HarmonicMap.SixSphere.SelfHDMean
public import HarmonicMap.SixSphere.SelfHBOddComplete
public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.SixSphere.SelfAKMatched
import Mathlib.Tactic.NormNum

/-!
# Removal of the odd low angular modes

III.5H.1 of `main.tex`. Match all four low terms and keep the costs of the
first-mode matrix interaction, the mean and the quadratic.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The odd comparison with its three signed pairs restored, on the original frame. -/
theorem self_hj_odd {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) {s₀ w ℓ : ℝ}
    (hs : 0 ≤ s₀) (hs' : s₀ ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 0.059) (hl : 0 ≤ ℓ)
    (hα : α (Fin.last 6) ^ 2 ≤ 0.10) :
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * (75 * Real.pi / 256))) •
      diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let B' := 4.52 - 2.23 * p ^ 2
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let b := π₀ b₀
    let v := π₀ (sphereAverage u) + (0.2 : ℝ) • b
    let β := (⟪b₀, f (Fin.last 6)⟫ : ℝ)
    let y₀ := (⟪sphereAverage u, f (Fin.last 6)⟫ : ℝ)
    let R' := selfWRSixR β (10 * (y₀ + 0.2 * β))
    let L := 10 * α (Fin.last 6) ^ 2
    let δ := α (Fin.last 6) * (β + 95 * y₀)
    let q₀ := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d₀ := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q₀ t w + (-1 : ℝ) • q₀ (-t) w)
    let G := fun t w => (1 / 2 : ℝ) • (d₀ t w - (-1 : ℝ) • d₀ (-t) w)
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let E := fun t => (1 / 2 : ℝ) • (D t + D (-t))
    let H₀ := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let W := fun t => WithLp.toLp 2 (fun i => (H₀ t i - H₀ (-t) i) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let H := fun t => selfAKTrace (O t)
    let c := 7 * (∫ t, t * H t ∂ν)
    let R₀ := fun t => H t - c * t
    let S := fun t => selfAKSym (O t)
    let N := fun t => selfAKSkew (O t)
    let A := fun t => (1 / 2 : ℝ) • (A₀ t + A₀ (-t))
    let J₂ := fun t => 2 * δ * t * ((S t * (selfAKSym (A t))ᵀ).trace +
      (N t * (selfAKSkew (A t))ᵀ).trace)
    let Y₁ := fun t => ‖selfAKSym (A t) - S₀‖ ^ 2
    let Z₁ := fun t => t ^ 2 * ‖selfAKSkew (A t)‖ ^ 2
    let M₁ := fun t => ‖O t‖ ^ 2 / 6
    let T₁ := fun t => (‖E t‖ ^ 2 / 6 + 5 * M₁ t) / s t
    let D₂ := fun z k => harmonicProj 5 2 (fun η : 𝕋 => F z η k)
    let T₂ := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
    let U₂ := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (D₂ t k))
    let l := α (Fin.last 6) ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let hB := min (min (1 + 0.60 * g)
      (488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R') ^ 2))
      (1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l))
    let d := 0.05 + 0.19 * p ^ 2
    let W₀ := fun t => (7.90 * p ^ 2 - 1.6 * t ^ 2) * H t ^ 2 - 24.5 * R₀ t ^ 2
    let U₀ := fun t => 1.30 * r t * ‖S t‖ ^ 2
    let T := (54 : ℝ) • S₀
    let n₀ := 3 / 16 * ‖b₀‖ ^ 2
    let n₁ := ∑ i : Fin 6, 63 * ‖∫ ξ, (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), a⟫) •
      u ξ ∂μ‖ ^ 2
    let n₂ := degreeMass u 2 - n₀ - n₁
    let W₄ := ∑' i : ℕ, degreeMass u (2 * i + 4)
    let J₀ := 0.507 * s₀ * w + 0.0315 * (s₀ * ℓ) + 3.2 * ‖sphereAverage u‖ ^ 2
    let L₀ := (4.41 - 2.19 * Real.sqrt (w / 0.059) + 2.84 * ℓ) * n₁ +
      (0.55 + 2.41 * ℓ) * n₂ + 0.80 * W₄
    let M₅ := fun t => ∑ k, ‖D₂ t k‖ ^ 2
    let x₃ := fun t k => harmonicProj 5 3 (fun η : 𝕋 => F t η k)
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let M₃ := fun t => ∑ k, ‖x₃ t k‖ ^ 2
    let E₅ := fun t => ((∑ k, ‖T₂ t k‖ ^ 2) + (12 - 24 * s t) * M₅ t) / s t
    let N₂ := fun t => t ^ 2 * M₅ t
    let Y₂ := fun t => ‖U₂ t‖ ^ 2
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R'))
    let a₀ := selfWSScale u e f α
    let o := fun j => WithLp.toLp 2 (fun i : Fin 6 => selfZonalCoeff ν (fun t => W t i) j)
    let W₅ := fun k => selfFOWeight (2 * k + 3) * ‖o (2 * k + 3)‖ ^ 2
    let C₅ := fun t => (1 + 6 * s t + 0.09 + 2 * t ^ 2 + 2.6 * χ) * ‖W t‖ ^ 2
    let Low := fun t => selfHDLow (F t) (G t) t b v p T false
    p < 1 → p ^ 2 ≤ 17 * s₀ * w → 0 ≤ n₂ → J₀ + (0.55 + 2.41 * ℓ) * n₀ + L₀ < 0.03460 * s₀ →
    (0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α (Fin.last 6) ^ 2 →
    (1.049 + 1.30 * l) * ((0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857)
      + 1.63 * l + 0.269 * p ^ 2 < 1 →
      (∫ z, U₀ z ∂ν) + 5 * (∫ z, Y₁ z ∂ν) + (∫ t, C₅ t ∂ν) +
        (0.84 + 0.38 * τ) * ‖o 3‖ ^ 2 + 10.81 * (∫ t, N₂ t ∂ν) + 15 * (∫ t, Y₂ t ∂ν) ≤
          (∫ t, Low t ∂ν) + (19 + 41 * τ) * (∫ t, M₃ t ∂ν) +
          ((∫ z, W₀ z ∂ν) - (0.32 + 0.65 * l) * c ^ 2) +
          g * ((∫ z, T₁ z ∂ν) - 5.12 * (∫ z, M₁ z ∂ν)) +
          (8.88 * (d + 0.08 * (R' + L)) - hB) * (∫ z, M₁ z ∂ν) +
          (∫ z, J₂ z ∂ν) +
          (0.34 + 0.544 * Real.sqrt (R' * L)) * ‖S₀‖ ^ 2 +
          (5 + 4 * δ ^ 2 / B') * (∫ z, Y₁ z ∂ν) + 2.92 * (∫ z, Z₁ z ∂ν) +
          (13.5 * g * (∫ t, M₅ t ∂ν) + 1.44 * g * (∫ t, E₅ t ∂ν)) + a₀ * ∑' k, W₅ k := by
  intro m S₀ p B' ι a r Z b₀ π₀ b v β y₀ R' L δ q₀ d₀ F G A₀ D O E H₀ W ν s g H c R₀ S N A J₂ Y₁
    Z₁ M₁ T₁ D₂ T₂ U₂ l j hB d W₀ U₀ T n₀ n₁ n₂ W₄ J₀ L₀ M₅ x₃ τ M₃ E₅ N₂ Y₂ χ a₀ o W₅ C₅ Low hp
    hpw h₂ hj h₄ h₃
  have hb := self_hb_odd_complete hu hA hs hs' hw hw' hl hα hp hpw h₂ hj h₄ h₃
  obtain ⟨-, -, i₀, i₂, iq, -⟩ := self_hb_odd_total hu hA hp hα h₃
  obtain ⟨ht, ht₀, -⟩ := self_ak_matched_scale α
  change S₀ᵀ = S₀ at ht
  change S₀.trace = 0 at ht₀
  have hT : Tᵀ = T := by unfold T; rw [transpose_smul, ht]
  have ht' : T.trace = 0 := by unfold T; rw [trace_smul, ht₀, smul_zero]
  have hi : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t h
    exact abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp h).le)
  obtain ⟨im, ix, hm⟩ := self_hd_mean_odd hu e f T
  obtain ⟨iv, hv⟩ := self_hd_one_odd hu e f T hT ht'
  obtain ⟨i2, ip, -⟩ := self_hd_integrable hu e f (-1) b v p
  have hi₁ : Integrable (fun t => selfHDOne (F t) (G t) t T false) ν :=
    iv.congr (hi.mono fun t ht => (hv t ht).symm)
  refine self_hj_odd_merge hb ?_ (integral_mono_ae i₀ im ?_) (integral_congr_ae ?_)
    (integral_add i₂ iq) (integral_congr_ae ?_)
    (self_hd_coeffs hi F G b v p T false im hi₁ i2 ix ip)
  · exact integral_nonneg fun z => mul_nonneg (Real.sqrt_nonneg _)
      (integral_nonneg fun η => mul_nonneg (by norm_num) (sq_nonneg _))
  · exact hi.mono fun t ht => (hm t ht).1
  · exact hi.mono fun t ht => hv t ht
  · exact hi.mono fun t ht => (hm t ht).2.1

end HarmonicMap
