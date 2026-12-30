module

public import HarmonicMap.SixSphere.SelfHBEvenComplete
public import HarmonicMap.SixSphere.SelfHDCoeffs
public import HarmonicMap.SixSphere.SelfHDLow
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# The even sector of the low angular comparison

III.5H.1 of `main.tex`. The cubic test of (ET) restores the linear
term of (AX5). Combining it with (EC3) leaves the mean and the first
two adjacent pairs to be accounted for separately.
-/

open MeasureTheory Metric Matrix Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem hj_even_one {ρ : Measure ℝ} {V O L : ℝ → ℝ}
    (iv : Integrable V ρ) (il : Integrable L ρ) (h : ∀ᵐ t ∂ρ, O t + L t = V t) :
    Integrable O ρ ∧ (∫ t, V t ∂ρ) = (∫ t, O t ∂ρ) + ∫ t, L t ∂ρ := by
  have io : Integrable O ρ := (iv.sub il).congr
    (h.mono fun _ ht => sub_eq_of_eq_add ht.symm)
  refine ⟨io, ?_⟩
  rw [← integral_add io il]
  exact integral_congr_ae (h.mono fun _ ht => ht.symm)

private theorem hj_even_sum {X M V I T H Y Z B Q A L O R C D E P P' : ℝ}
    (he : X ≤ M + V + I - T + H - Y - Z - B + Q + A)
    (hv : V = O + L) (hq : R = Q)
    (hl : C = D + O + R + E + (P + P' + I)) :
    X ≤ M + L + C - D - E - P - P' - T + H - Y - Z - B + A := by
  linarith only [he, hv, hq, hl]

/-- The even-height comparison with the original low density and expanded pair coefficients. -/
theorem self_hj_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (b v : 𝔽) (l Rm δ hB δ₀ c : ℝ) (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let F := fun (z : ℝ) (η : 𝕋) => ι (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (F z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    let h₀ := ε / M₀
    let S := fun t => selfAKSym (O t)
    let R := fun t => S t - S₀
    let N := fun t => selfAKSkew (O t)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let E₁ := fun t => (1 / 2 : ℝ) • (D₁₁ t - D₁₁ (-t))
    let q := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ)) - w
    let G := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
    let K := (54 : ℝ) • S₀
    let d := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ))
    let D := fun z w => (1 / 2 : ℝ) • (d z w - (1 : ℝ) • d (-z) w)
    let B := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
    let T := fun z k => harmonicProj 5 2 (fun η : 𝕋 => D z η k)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let M := fun z => (51.8925 * r z - 4.7175 * r z ^ 3) • b +
      ((-298.03125) * r z + 27.09375 * r z ^ 3) • v
    let L₂ := fun z => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B z k))
    let I := fun z D => selfPairLeft 2 z 0 (J z) (M z) (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) (B z) D (T z)
    let Γ := fun z => (54 * Real.sqrt 3 / 2 - (Real.sqrt 3 / 4) * selfAKRatio z) / 150
    let γ := fun z => -Real.sqrt 3 / 600 * selfAKRatio z
    let U := fun z => Γ z • S₀ + γ z • (S z - S₀)
    let C := fun z k => harmonicProj 5 3 (fun w : 𝕋 => selfAKLower (U z) w k)
    let I₁ := fun z => I z (C z)
    let β := δ ^ 2 / (4.52 - 2.23 * p ^ 2)
    let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let F₀ := fun z => ∫ η, ⟪u (F z η), Ω (η : 𝔽)⟫ ∂σ
    let H₀ := fun z => 1 - (F₀ z + F₀ (-z)) / 2 - h₀
    let C₀ := fun z => 20.3558 + 0.684 * (1 - p ^ 2) * r z - (37 - 10 * p) * l +
      z ^ 2 * (42.7562 / (1 + r z) - 28.20 + 9.8865 * r z)
    let Q := 1 + 7.90 * p ^ 2 + 27 * l
    let G₁ := fun z => (1 - z ^ 2) / selfWRSixW (z ^ 2) * H₀ z ^ 2
    let Y₁ := fun z => ‖R z‖ ^ 2
    let Z₁ := fun z => z ^ 2 * ‖N z‖ ^ 2
    let M₂ := fun z => ‖O z‖ ^ 2 / 6
    let U₂ := fun z => selfETForm (O z) (E₁ z) S₀ h₀ p l Rm β
      (hB + 0.494 * p ^ 2 * Real.sqrt g) (r z)
    let s := fun z : ℝ => 1 - z ^ 2
    let M₀₂ := fun z => ∑ k, ‖B z k‖ ^ 2
    let T₀₂ := fun z => ∑ k, ‖T z k‖ ^ 2
    let Y₂ := fun z => ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (T z k)‖ ^ 2
    let K₂ := fun z => (26 + 5.28 * s z) * ‖L₂ z‖ ^ 2 + 5.5 * Y₂ z
    let A₂ := fun z => (g + δ₀) * ((12 / s z - 1.52 - c) * M₀₂ z + T₀₂ z / s z)
    let F₂ := fun z => selfECForm p (r z) g δ₀ c (B z) (T z)
    let L := fun z => Real.sqrt 3 * r z * (∫ η : 𝕋, ⟪G z η, selfAKLower K η⟫ ∂σ)
    let Low := fun z => selfHDLow (G z) (D z) z b v p K true
    let Mean := fun z => selfHDMean (G z) (D z) z
    let Mixed := fun z => selfHDMixed (G z) z K
    let x := fun i z k => harmonicProj 5 i (fun η : 𝕋 => G z η k)
    let X := fun i z k => harmonicProj 5 i (fun η : 𝕋 => D z η k)
    let P := fun i z => selfPairRaw i z (J z) (M z) (selfPairDOne b v z)
      (selfPairD b v z) (selfPairP b v z) (x i z) (x (i + 1) z) (X i z) (X (i + 1) z)
    p < 1 → 0 ≤ ε → ε ≤ 0.01865 →
      (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * ‖S₀‖ ^ 2 +
        (∫ z, U₂ z ∂ρ) - (∫ z, I₁ z ∂ρ) + (∫ z, F₂ z ∂ρ) +
        0.42 * (∫ z, M₀₂ z ∂ρ) + (∫ z, K₂ z ∂ρ) ≤
          M₀ * (54 * ‖S₀‖ ^ 2) + (∫ z, L z ∂ρ) + (∫ z, Low z ∂ρ) -
          (∫ z, Mean z ∂ρ) - (∫ z, Mixed z ∂ρ) - (∫ z, P 0 z ∂ρ) - (∫ z, P 1 z ∂ρ) -
          selfWSTrace u e f α +
          ((∫ z, C₀ z * H₀ z ^ 2 ∂ρ) - 1.04 * Q * (∫ z, H₀ z ^ 2 ∂ρ) - 14 * Rm * (∫ z, G₁ z ∂ρ)) -
          (5 + 4 * β) * (∫ z, Y₁ z ∂ρ) - 2.92 * (∫ z, Z₁ z ∂ρ) - hB * (∫ z, M₂ z ∂ρ) +
          ∫ z, A₂ z ∂ρ := by
  intro ι a M₀ m S₀ p F M₁ D₁₁ O ρ ε h₀ S R N r E₁ q G K d D B T g J M L₂ I Γ γ U C I₁
    β Ω F₀ H₀ C₀ Q G₁ Y₁ Z₁ M₂ U₂ s M₀₂ T₀₂ Y₂ K₂ A₂ F₂ L Low Mean Mixed x X P hp hε hε'
  obtain ⟨-, -, -, iv, iq, -, -, -, -, -, -, -, W, cw, hw, i₃, he⟩ :=
    self_hb_even_complete hu b v l Rm δ hB δ₀ c hA hp hε hε'
  obtain ⟨hs, ht, -⟩ := self_ak_matched_scale α
  change S₀ᵀ = S₀ at hs
  change S₀.trace = 0 at ht
  have hK : Kᵀ = K := by unfold K; rw [transpose_smul, hs]
  have hK₀ : K.trace = 0 := by unfold K; rw [trace_smul, ht, smul_zero]
  have hi : ∀ᵐ t ∂ρ, t ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t h
    exact abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp h).le)
  have h₃ := (self_hd_one_even hu e f K hK hK₀ W cw hw).2
  have il : Integrable L ρ := (self_hd_spread hu e f α).1
  obtain ⟨io, ho⟩ := hj_even_one (O := fun t => selfHDOne (G t) (D t) t K true)
    i₃ il (hi.mono fun t ht => h₃ t ht)
  obtain ⟨im, ix, -⟩ := self_hd_mean_even hu e f K
  obtain ⟨i₂, ip, -⟩ := self_hd_integrable hu e f 1 b v p
  have hl := self_hd_coeffs hi G D b v p K true im io i₂ ix ip
  exact hj_even_sum he ho (integral_add iv iq) hl

end HarmonicMap
