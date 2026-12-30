module

public import HarmonicMap.SixSphere.SelfHKCosts
public import HarmonicMap.SixSphere.SelfOSOneMass
public import HarmonicMap.SixSphere.SelfHBOneSplit

/-!
# Joining the angular terms on the original frame

III.5H and III.6A.1 of `main.tex`. Use the integral identities on the same smooth
link. No choice of a cubic representative remains in the resulting bound.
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

/-- The joint angular reduction before (LP). The parameter d is the part used in (FE2). -/
theorem self_hk_join {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) {s₀ w ℓ : ℝ}
    (hs : 0 ≤ s₀) (hs' : s₀ ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 0.059) (hl : 0 ≤ ℓ)
    (hα : α (Fin.last 6) ^ 2 ≤ 0.10) (c : ℝ) {d : ℝ} (hd : 0.01 ≤ d) :
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
    let p := 52 * ‖S₀‖ / 6.85
    let a := e (Fin.last 6)
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let b := π₀ b₀
    let v := π₀ (sphereAverage u) + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let β := (⟪b₀, f (Fin.last 6)⟫ : ℝ)
    let y₀ := (⟪sphereAverage u, f (Fin.last 6)⟫ : ℝ)
    let R' := selfWRSixR β (10 * (y₀ + 0.2 * β))
    let R := (0.15 * β ^ 2 + 6.5 * y₀ ^ 2) / 0.03857
    let l := α (Fin.last 6) ^ 2
    let δ := α (Fin.last 6) * (β + 95 * y₀)
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let hB := min (min (1 + 0.60 * g)
      (488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R') ^ 2))
      (1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l))
    let d₀ := 0.05 + 0.19 * p ^ 2
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R'))
    let a₀ := selfWSScale u e f α
    let T := (54 : ℝ) • S₀
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Hh := fun c t => ∑' i, selfHRDensity u e f c i t
    let n₀ := 3 / 16 * ‖b₀‖ ^ 2
    let n₁ := ∑ i : Fin 6, 63 * ‖∫ ξ, (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), a⟫) •
      u ξ ∂μ‖ ^ 2
    let n₂ := degreeMass u 2 - n₀ - n₁
    let W₄ := ∑' i : ℕ, degreeMass u (2 * i + 4)
    let J₀ := 0.507 * s₀ * w + 0.0315 * (s₀ * ℓ) + 3.2 * ‖sphereAverage u‖ ^ 2
    let L₀ := (4.41 - 2.19 * Real.sqrt (w / 0.059) + 2.84 * ℓ) * n₁ +
      (0.55 + 2.41 * ℓ) * n₂ + 0.80 * W₄
    p < 1 → p ^ 2 ≤ 17 * s₀ * w → 0 ≤ n₂ → J₀ + (0.55 + 2.41 * ℓ) * n₀ + L₀ < 0.03460 * s₀ →
    (0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α (Fin.last 6) ^ 2 →
    (1.049 + 1.30 * l) * ((0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857)
      + 1.63 * l + 0.269 * p ^ 2 < 1 →
    0 ≤ ε → ε ≤ 0.01865 →
    τ ≤ 1 → Integrable (Hh 1) ν → Integrable (Hh (-1)) ν →
    selfHKAngular u e f α b v l R δ hB d₀ c +
        selfHKMean u e f a₀ d (2.2 * χ) l R' T + selfHKScalar u e f α d ≤
      selfWSBase u e f α + selfHRCharges u e f a₀ g (g + d₀) c +
        τ * ((∫ t, Hh 1 t ∂ν) + ∫ t, Hh (-1) t ∂ν) := by
  intro M₀ ρ₀ S₀ p a b₀ π₀ b v g τ β y₀ R' R l δ j hB d₀ χ a₀ T ε ν Hh n₀ n₁ n₂ W₄ J₀ L₀ hp hpw
    h₂ hj h₄ h₃ hε hε' hτ iH iH'
  have hP := self_hj_pair hu hA hs hs' hw hw' hl hα hp hpw h₂ hj h₄ h₃ hτ iH iH'
  have hE := self_hj_even hu b v l R δ hB d₀ c hA hp hε hε'
  have hS := self_hj_shift hu e f hd a₀ (2.2 * χ) l R' T
  have hA₀ : a₀ = g + d₀ + 0.08 * (R' + 10 * l) := rfl
  have h := self_hk_parities hP hE hA₀ (self_os_one_mass hu e f)
  have h' := self_hk_collect h hS (self_hb_one_split hu hA)
  exact self_hk_costs (Rm := R') (b := ‖j‖ ^ 2) h'

end HarmonicMap
