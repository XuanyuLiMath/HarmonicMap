module

public import HarmonicMap.SixSphere.SelfETComplete
public import HarmonicMap.SixSphere.SelfHBEvenLink
public import HarmonicMap.SixSphere.SelfHBEvenRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Even linear and quadratic forms on the same smooth link

III.5H.1 and III.6A.1 of `main.tex`. Both parts of (EC2) are
now covered. The signed (EC1) shift and the two charges from
(4G.1) and (SC3) remain explicit.
-/

open MeasureTheory Metric Matrix Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝓛" => Lp ℝ 2 σ

local notation "𝓑" => (Fin 6 → 𝓛)

private theorem hb_even_sum {A U I E R H S V F M K Q : ℝ}
    (he : A + U - I - E ≤ R)
    (hh : H + 0.42 * M + K ≤ V + Q)
    (hc : H + S - E = F) :
    A + U - I + F + 0.42 * M + K ≤ R + (V + Q) + S := by
  linarith only [he, hh, hc]

/-- The even comparison (ET) and (EC3) with the same original cubic witness. -/
theorem self_hb_even_complete {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let h := fun z => selfAKTrace (O z)
    let H := fun z => h z - h₀
    let S := fun t => selfAKSym (O t)
    let R := fun t => S t - S₀
    let N := fun t => selfAKSkew (O t)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let E₁ := fun t => (1 / 2 : ℝ) • (D₁₁ t - D₁₁ (-t))
    let DR := fun t => selfAKSym (E₁ t)
    let DN := fun t => selfAKSkew (E₁ t)
    let DH := fun t => selfAKTrace (E₁ t)
    let L₁ := fun t : ℝ => 50.2 + 13.5 * (1 - t ^ 2)
    let A₁ := fun t : ℝ => 6.3536 + 1.14 * (1 - t ^ 2)
    let U₁ := fun t => (selfWRBc + 1.14 * (1 - t ^ 2)) * (‖E₁ t‖ ^ 2 / 6)
    let q := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ)) - w
    let G := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
    let D₁ := fun z => selfAKDiagonal (S z) (N z) (h z) z
    let t := selfAKRatio
    let K := (54 : ℝ) • S₀
    let P := fun z => S z + N z - (h z / Real.sqrt 6) • (1 : 𝕄)
    let W := fun z => K - (t z / 2) • S z
    let J₁ := fun z => ∫ η : 𝕋, selfAKTheta K η *
      ⟪selfAKLinear (P z) η, selfAKLinear (P z) η⟫ ∂σ
    let a₃ := Real.sqrt 3 * (1 / 2)
    let B₃ := fun z => degreePart 5 3 (G z)
    let R₃ := fun z => selfAKProduct K (P z)
    let d := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ))
    let D := fun z w => (1 / 2 : ℝ) • (d z w - (1 : ℝ) • d (-z) w)
    let B := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
    let T := fun z k => harmonicProj 5 2 (fun η : 𝕋 => D z η k)
    let D₀ := fun z k => harmonicProj 5 3 (fun η : 𝕋 => G z η k)
    let T₃ := fun z k => harmonicProj 5 3 (fun η : 𝕋 => D z η k)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := fun z => selfWJCoeffB (r z) • b + selfWJCoeffV (r z) • v
    let M := fun z => (51.8925 * r z - 4.7175 * r z ^ 3) • b +
      ((-298.03125) * r z + 27.09375 * r z ^ 3) • v
    let L := fun z => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B z k))
    let I := fun z D => selfPairLeft 2 z 0 (J z) (M z) (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) (B z) D (T z)
    let Γ := fun z => (54 * Real.sqrt 3 / 2 - (Real.sqrt 3 / 4) * selfAKRatio z) / 150
    let γ := fun z => -Real.sqrt 3 / 600 * selfAKRatio z
    let U := fun z => Γ z • S₀ + γ z • (S z - S₀)
    let C := fun z k => harmonicProj 5 3 (fun w : 𝕋 => selfAKLower (U z) w k)
    let I₀ := fun z => selfPairRaw 2 z (J z) (M z) (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) (B z) (D₀ z) (T z) (T₃ z)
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
    let B₄ := fun z k => harmonicProj 5 4 (fun η : 𝕋 => G z η k)
    let j := fun z k => harmonicProj 5 2 (fun η : 𝕋 => currentOperator (G z) η k)
    let C₂ := fun z => ∑ k, ⟪j z k, B z k⟫
    let L₄ := fun z => (selfModeV 4)⁻¹ • ∑ k, degreeStep 5 3 k (B₄ z k)
    let V₂ := fun z => selfHBAngular p (r z) (C₂ z) (B z) (L₄ z)
    let M₀₂ := fun z => ∑ k, ‖B z k‖ ^ 2
    let T₀₂ := fun z => ∑ k, ‖T z k‖ ^ 2
    let Y₂ := fun z => ‖(selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (T z k)‖ ^ 2
    let K₂ := fun z => (26 + 5.28 * s z) * ‖L z‖ ^ 2 + 5.5 * Y₂ z
    let Q₂ := fun z => (selfWRBc + 1.14 * s z) * T₀₂ z
    let A₂ := fun z => (g + δ₀) * ((12 / s z - 1.52 - c) * M₀₂ z + T₀₂ z / s z)
    let F₂ := fun z => selfECForm p (r z) g δ₀ c (B z) (T z)
    p < 1 → 0 ≤ ε → ε ≤ 0.01865 →
    (∫ t, L₁ t * ‖R t‖ ^ 2 ∂ρ) ≤ (∫ t, A₁ t * ‖DR t‖ ^ 2 ∂ρ) ∧
    (∫ t, L₁ t * ‖N t‖ ^ 2 ∂ρ) ≤ (∫ t, A₁ t * ‖DN t‖ ^ 2 ∂ρ) ∧
    (∫ t, L₁ t * H t ^ 2 ∂ρ) ≤ (∫ t, A₁ t * DH t ^ 2 ∂ρ) ∧
    Integrable V₂ ρ ∧ Integrable Q₂ ρ ∧ Integrable M₀₂ ρ ∧ Integrable K₂ ρ ∧
    Integrable A₂ ρ ∧ Integrable F₂ ρ ∧ Integrable U₂ ρ ∧
    Integrable I₁ ρ ∧ Integrable I₀ ρ ∧
    ∃ X : ℝ → 𝕄,
      let E₃ := fun z => selfAKCubicEnergy (B₃ z) (R₃ z) (X z) (W z) a₃
      let V₃ := fun z => U₁ z + D₁ z + r z * (J₁ z + E₃ z)
      ContinuousOn X (Icc (-1) 1) ∧
      (∀ z ∈ Icc (-1) 1, (X z)ᵀ = X z ∧ (X z).trace = 0 ∧
        ∀ Y : 𝕄, Yᵀ = Y → Y.trace = 0 →
          (∫ η : 𝕋, ⟪B₃ z η - selfAKLower (X z) η, selfAKLower Y η⟫ ∂σ) = 0) ∧
      Integrable V₃ ρ ∧
      (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * ‖S₀‖ ^ 2 +
        (∫ z, U₂ z ∂ρ) - (∫ z, I₁ z ∂ρ) + (∫ z, F₂ z ∂ρ) +
        0.42 * (∫ z, M₀₂ z ∂ρ) + (∫ z, K₂ z ∂ρ) ≤
          M₀ * (54 * ‖S₀‖ ^ 2) + (∫ z, V₃ z ∂ρ) + (∫ z, I₀ z ∂ρ) - selfWSTrace u e f α +
          ((∫ z, C₀ z * H₀ z ^ 2 ∂ρ) - 1.04 * Q * (∫ z, H₀ z ^ 2 ∂ρ) - 14 * Rm * (∫ z, G₁ z ∂ρ)) -
          (5 + 4 * β) * (∫ z, Y₁ z ∂ρ) - 2.92 * (∫ z, Z₁ z ∂ρ) - hB * (∫ z, M₂ z ∂ρ) +
          ((∫ z, V₂ z ∂ρ) + ∫ z, Q₂ z ∂ρ) + ∫ z, A₂ z ∂ρ := by
  intro ι a M₀ m S₀ p F M₁ D₁₁ O ρ ε h₀ h H S R N r E₁ DR DN DH L₁ A₁ U₁ q G D₁ t K P W
    J₁ a₃ B₃ R₃ d D B T D₀ T₃ g J M L I Γ γ U C I₀ I₁ β Ω F₀ H₀ C₀ Q G₁ Y₁ Z₁ M₂ U₂
    s B₄ j C₂ L₄ V₂ M₀₂ T₀₂ Y₂ K₂ Q₂ A₂ F₂
    hp hε hε'
  obtain ⟨hR, hN, hH, iu, i₁, -, i₀, X, cx, hx, i₃, he⟩ :=
    self_et_complete hu b v l Rm δ hB hA hp hε hε'
  obtain ⟨iv, iq, -, im, ik, hh⟩ := self_hb_even_row hu e f p
  obtain ⟨-, ia, -, iF, hc⟩ := self_hb_even_link hu e f p g δ₀ c
  exact ⟨hR, hN, hH, iv, iq, im, ik, ia, iF, iu, i₁, i₀, X, cx, hx, i₃,
    hb_even_sum he hh hc⟩

end HarmonicMap
