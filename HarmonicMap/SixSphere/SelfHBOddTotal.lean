module

public import HarmonicMap.SixSphere.SelfHBMatched
public import HarmonicMap.SixSphere.SelfHBOddMean
public import HarmonicMap.SixSphere.SelfHBOddRow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The odd mean and quadratic on the smooth link

III.5D of `main.tex`. Pay both the mixed pairings at zero
and the two-to-three interaction. The angular masses for
(WH9) and (4G.1) keep their original coefficients.
-/

open MeasureTheory Set
open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => Metric.sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓔" => PiLp 2 (fun _ : Fin 6 => (sphericalHarmonic 5 2 : Type))
local notation "𝓗" => (sphericalHarmonic 5 2 : Type)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hb_odd_total {H N Y V Q W J I D S K C F X P : ℝ}
    (hr : H + 10.81 * N + 15 * Y ≤ V + Q)
    (hm : W + |J| ≤ H + I + D + S + K)
    (hf : C + D + F + X ≤ P) :
    C + F + X + W + |J| + 10.81 * N + 15 * Y ≤ V + Q + I + S + K + P := by
  linarith only [hr, hm, hf]

/-- The odd rows in (HB) and (FO3), retaining the degree-two part of (OC3). -/
theorem self_hb_odd_total {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * (75 * Real.pi / 256))) •
      diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let K := (54 : ℝ) • S₀
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - (-1 : ℝ) • d (-t) w)
    let x := fun t k => harmonicProj 5 2 (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 2 (fun η : 𝕋 => D t η k)
    let G := fun t => degreePart 5 2 (F t)
    let H := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let W := fun t => WithLp.toLp 2 (fun i => (H t i - H (-t) i) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let V := fun t => 30.15375 * s t - 3.2385 * s t ^ 2 - 0.14025 * s t ^ 3
    let A := fun t => ∫ η : 𝕋, selfAKTheta K η * ⟪W t, G t η⟫ ∂σ
    let U := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) •
      (∫ η : 𝕋, ⟪(η : 𝔽), F t η⟫ • (η : 𝔽) ∂σ) - ∫ η : 𝕋, F t η ∂σ)
    let I := fun t => 2 * r t * A t - Real.sqrt 5 / 3 * V t * ⟪W t, U t⟫
    let P₂ := fun t => (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (x t k))
    let U₂ := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (x t k))
    let M := fun t => ∑ k, ‖x t k‖ ^ 2
    let W₂ := fun t => selfOCZ (r t) * ‖P₂ t‖ ^ 2 +
      (selfOCZ (r t) + 6.12 + 12.67 * s t) *
        (M t - ‖P₂ t‖ ^ 2 - ‖U₂ t‖ ^ 2) + selfOCY (r t) * ‖U₂ t‖ ^ 2
    let B₃ := fun t k => harmonicProj 5 3 (fun η : 𝕋 => F t η k)
    let T₃ := fun t k => harmonicProj 5 3 (fun η : 𝕋 => D t η k)
    let B₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let b := π₀ B₀
    let v := π₀ (sphereAverage u) + (0.2 : ℝ) • b
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let N := fun t => (51.8925 * r t - 4.7175 * r t ^ 3) • b +
      ((-298.03125) * r t + 27.09375 * r t ^ 3) • v
    let I₃ := fun t => selfPairRaw 2 t (J t) (N t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x t) (B₃ t) (X t) (T₃ t)
    let M₃ := fun t => ∑ k, ‖B₃ t k‖ ^ 2
    let E := fun t => ((∑ k, ‖X t k‖ ^ 2) + (12 - 24 * s t) * M t) / s t
    let B₄ := fun t k => harmonicProj 5 4 (fun η : 𝕋 => F t η k)
    let j₄ := fun t k => harmonicProj 5 2 (fun η : 𝕋 => currentOperator (F t) η k)
    let C₂ := fun t => ∑ k, ⟪j₄ t k, x t k⟫
    let L₄ := fun t => (selfModeV 4)⁻¹ • ∑ k, degreeStep 5 3 k (B₄ t k)
    let V₂ := fun t => selfHBAngular p (r t) (C₂ t) (x t) (L₄ t)
    let Q₂ := fun t => (selfWRBc + 1.14 * s t) * (∑ k, ‖X t k‖ ^ 2)
    let N₂ := fun t => t ^ 2 * M t
    let Y₂ := fun t => ‖U₂ t‖ ^ 2
    let H₀ := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let D₀ := fun t => WithLp.toLp 2 (fun i => (H₀ t i + H₀ (-t) i) / 2)
    let β := (⟪B₀, f (Fin.last 6)⟫ : ℝ)
    let Y₀ := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
    let R₀ := selfWRSixR β Y₀
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let l := α (Fin.last 6) ^ 2
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R₀))
    let a₀ := selfWSScale u e f α
    let o := fun j => WithLp.toLp 2 (fun i : Fin 6 => selfZonalCoeff ν (fun t => W t i) j)
    let W₀ := fun k => selfFOWeight (2 * k + 3) * ‖o (2 * k + 3)‖ ^ 2
    let V₀ := fun t => (6.3536 + 1.14 * s t) * ‖D₀ t‖ ^ 2 + selfFEPotential t * ‖W t‖ ^ 2
    let C := fun t => (1 + 6 * s t + 0.09 + 2 * t ^ 2 + 2.6 * χ) * ‖W t‖ ^ 2
    p < 1 → l ≤ 0.10 →
    (1.049 + 1.30 * l) * ((0.15 * ‖B₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857)
      + 1.63 * l + 0.269 * p ^ 2 < 1 →
    Summable W₀ ∧ Integrable C ν ∧ Integrable V₀ ν ∧ Integrable V₂ ν ∧ Integrable Q₂ ν ∧
      Integrable N₂ ν ∧ Integrable Y₂ ν ∧ Integrable W₂ ν ∧ Integrable M ν ∧
      Integrable I ν ∧ Integrable I₃ ν ∧ Integrable M₃ ν ∧ Integrable E ν ∧
      (∫ t, C t ∂ν) + selfFOH g * (∫ t, ‖W t‖ ^ 2 ∂ν) + (0.84 + 0.38 * τ) * ‖o 3‖ ^ 2 +
        (∫ t, W₂ t ∂ν) + |∫ t, I₃ t ∂ν| + 10.81 * (∫ t, N₂ t ∂ν) + 15 * (∫ t, Y₂ t ∂ν) ≤
        (∫ t, V₂ t ∂ν) + (∫ t, Q₂ t ∂ν) + (∫ t, I t ∂ν) +
        (13.5 * g * (∫ t, M t ∂ν) + 1.44 * g * (∫ t, E t ∂ν)) +
        (19 + 41 * τ) * (∫ t, M₃ t ∂ν) + ((∫ t, V₀ t ∂ν) + a₀ * ∑' k, W₀ k) := by
  intro m S₀ p K B a r Z q d F D x X G H W ν s V A U I P₂ U₂ M W₂ B₃ T₃ B₀ π₀ b v τ g J N I₃
    M₃ E B₄ j₄ C₂ L₄ V₂ Q₂ N₂ Y₂ H₀ D₀ β Y₀ R₀ j l χ a₀ o W₀ V₀ C hp hl h₃
  obtain ⟨iv, iq, -, in', iy, hr⟩ := self_hb_odd_row hu e f p
  obtain ⟨iw, im, -, ii, i₃, im₃, ie, hm⟩ := self_hb_matched hu hA b v hp.le
  obtain ⟨sw, iv₀, ic, hf⟩ := self_hb_odd_mean hu hA hp hl h₃
  exact ⟨sw, ic, iv₀, iv, iq, in', iy, iw, im, ii, i₃, im₃, ie, hb_odd_total hr hm hf⟩

end HarmonicMap
