module

public import HarmonicMap.SixSphere.SelfHJPairMerge
public import HarmonicMap.SixSphere.SelfOSWeakTrace
public import HarmonicMap.SixSphere.SelfOSFrame
public import HarmonicMap.SixSphere.SelfHBOddCorrection
import Mathlib.Tactic.Positivity

/-!
# The mixed rotation at its actual multiplier

III.5H.1 of `main.tex`. Pair the two reflected fields, retaining
the even terms and the odd trace from item 2 of III.4G.4.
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

/-- Remove the odd height modes except the explicit radial charges in (RE11). -/
theorem self_hj_pair {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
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
    let A := fun t => (1 / 2 : ℝ) • (A₀ t + A₀ (-t))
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
    let Y₂ := fun t => ‖U₂ t‖ ^ 2
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R'))
    let a₀ := selfWSScale u e f α
    let o := fun j => WithLp.toLp 2 (fun i : Fin 6 => selfZonalCoeff ν (fun t => W t i) j)
    let W₅ := fun k => selfFOWeight (2 * k + 3) * ‖o (2 * k + 3)‖ ^ 2
    let B₀ := fun z w => (1 / 2 : ℝ) • (q₀ z w + (1 : ℝ) • q₀ (-z) w)
    let B₁ := fun z w => (1 / 2 : ℝ) • (d₀ z w - (1 : ℝ) • d₀ (-z) w)
    let Lh := fun t => Real.sqrt 3 * r t * (∫ η : 𝕋, ⟪B₀ t η, selfAKLower T η⟫ ∂σ)
    let Ah := fun t => selfHDLow (B₀ t) (B₁ t) t b v p T true
    let D₃ := fun t k => harmonicProj 5 2 (fun η : 𝕋 => B₀ t η k)
    let M₂ := fun t => ∑ i, ‖D₃ t i‖ ^ 2
    let Hh := fun c t => ∑' i, selfHRDensity u e f c i t
    let Ω := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let F₀ := fun z => ∫ η : 𝕋, ⟪u (Z z η), Ω (η : 𝔽)⟫ ∂σ
    let Hₒ := fun z => (F₀ (-z) - F₀ z) / 2
    let Z₀ := 7 * (∫ z, z * Hₒ z ∂ν)
    let V₁ := ∫ z, (7.90 * p ^ 2 - 1.6 * z ^ 2) * Hₒ z ^ 2 ∂ν
    let N₁ := ∫ z, (Hₒ z - Z₀ * z) ^ 2 ∂ν
    let Fs := fun z => ∫ η : 𝕋, π₀ (u (Z z η)) ∂σ
    let Rₜ := fun z (η : 𝕋) => π₀ (u (Z z η)) - F₀ z • (η : 𝔽) - Fs z
    let S' := fun z => ∫ η, ⟪(1 / 2 : ℝ) • (Rₜ z η + Rₜ (-z) η),
      (1 / 2 : ℝ) • (Rₜ z η - Rₜ (-z) η)⟫ ∂σ
    let Vs := fun z => (2 : ℝ)⁻¹ • (Fs z - Fs (-z))
    let o₃ := ∫ z, selfZonal 3 z • Vs z ∂ν
    let J := fun z => (1 + 6 * s z) * ‖W z‖ ^ 2
    let My := β + 95 * y₀
    let M₀ := 75 * Real.pi / 256
    p < 1 → p ^ 2 ≤ 17 * s₀ * w → 0 ≤ n₂ → J₀ + (0.55 + 2.41 * ℓ) * n₀ + L₀ < 0.03460 * s₀ →
    (0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α (Fin.last 6) ^ 2 →
    (1.049 + 1.30 * l) * ((0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857)
      + 1.63 * l + 0.269 * p ^ 2 < 1 →
    τ ≤ 1 → Integrable (Hh 1) ν → Integrable (Hh (-1)) ν →
    M₀ * (54 * ‖S₀‖ ^ 2) + (∫ t, Lh t ∂ν) + (∫ t, Ah t ∂ν) - 0.42 * (∫ t, M₂ t ∂ν) +
        ((∫ t, J t ∂ν) + 15 * (∫ t, Y₂ t ∂ν)) ≤
      selfWSTrial u e f + selfWSAdjacent u e f + selfWSSpread u e f α -
        selfWSHigh u e f - selfWSTwo u e f α + 36 * a₀ * (∫ t, M₃ t ∂ν) +
        τ * ((∫ t, Hh 1 t ∂ν) + ∫ t, Hh (-1) t ∂ν) +
        (V₁ - 24.5 * N₁ - (0.26 + 0.65 * l + 0.06) * Z₀ ^ 2) +
        g * ((∫ z, T₁ z ∂ν) - 5.12 * (∫ z, M₁ z ∂ν)) +
        (8.88 * (d + 0.08 * (R' + L)) - hB) * (∫ z, M₁ z ∂ν) +
        2 * α (Fin.last 6) * (∫ z, z * My * S' z ∂ν) +
        (0.34 + 0.544 * Real.sqrt (R' * L)) * ‖S₀‖ ^ 2 +
        (5 + 4 * δ ^ 2 / B') * (∫ z, Y₁ z ∂ν) + 2.92 * (∫ z, Z₁ z ∂ν) +
        (13.5 * g * (∫ t, M₅ t ∂ν) + 1.44 * g * (∫ t, E₅ t ∂ν)) + a₀ * (∑' k, W₅ k) -
        (2.6 * χ + 0.09) * (∫ t, ‖Vs t‖ ^ 2 ∂ν) - 2 * (∫ t, t ^ 2 * ‖Vs t‖ ^ 2 ∂ν) -
        (0.84 + 0.38 * τ) * ‖o₃‖ ^ 2 := by
  intro m S₀ p B' ι a r Z b₀ π₀ b v β y₀ R' L δ q₀ d₀ F G A₀ D O E H₀ W ν s g A Y₁ Z₁ M₁ T₁ D₂ T₂
    U₂ l j hB d T n₀ n₁ n₂ W₄ J₀ L₀ M₅ x₃ τ M₃ E₅ Y₂ χ a₀ o W₅ B₀ B₁ Lh Ah D₃ M₂ Hh Ω F₀ Hₒ Z₀ V₁
    N₁ Fs Rₜ S' Vs o₃ J My M₀ hp hpw h₂ hj h₄ h₃ hτ iH iH'
  have hp₀ : 0 ≤ p := (self_ak_matched_scale α).2.2.1
  obtain ⟨hr, hl₀, -, -, hδ⟩ := self_os_frame f b₀ (sphereAverage u) hp₀ hp.le hα h₄
  have ha : g ≤ a₀ := by
    change g ≤ g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R' + L)
    have hs : 0 ≤ R' := hr
    have ht : 0 ≤ L := hl₀
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hd := self_hd_comparison hu hA a₀ hp.le ha hτ iH iH'
  have ho := self_hj_odd hu hA hs hs' hw hw' hl hα hp hpw h₂ hj h₄ h₃
  obtain ⟨-, -, -, -, -, ht⟩ :=
    self_hb_pair_link hu e f (α := α (Fin.last 6)) (m := My) hδ.le
  exact self_hj_pair_merge hd ho ht (self_hb_odd_correction hu hA χ τ).2
    (self_os_weak_term hu e f p l)

end HarmonicMap
