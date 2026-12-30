module

public import HarmonicMap.SixSphere.SelfLTEliminate
public import HarmonicMap.SixSphere.SelfLFProfiles
public import HarmonicMap.SixSphere.SelfAKMatched
public import HarmonicMap.SixSphere.SelfECProfile
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Tactic.Positivity

/-!
# The two-source completion at a smooth link

III.6B.3 of `main.tex`. Take the actual fixed and varying
angular data, including the weighted derivative.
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

/-- Apply the completion to the quadratic angular mode of the smooth link. -/
theorem self_lt_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    {s : ℝ} :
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
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let E₁ := fun t => (1 / 2 : ℝ) • (D₁₁ t - D₁₁ (-t))
    let π₀ := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let m₁ := π₀ (sphereAverage u)
    let b := π₀ ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let v := m₁ + (0.2 : ℝ) • b
    let q := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (ι (r z • w) + z • a), f i.castSucc⟫ : ℝ)) - w
    let G := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
    let B := fun z k => harmonicProj 5 2 (fun η : 𝕋 => G z η k)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let U := selfLSFixed b v h₀ S₀
    let V := fun t => selfLSSource b v (h₀ - selfAKTrace (O t)) (S t - S₀) (selfAKSkew (O t))
      (-selfAKTrace (E₁ t)) (selfAKSym (E₁ t)) (selfAKSkew (E₁ t)) t
    let W := fun t => selfLDSource b v (h₀ - selfAKTrace (O t)) (S t - S₀) (selfAKSkew (O t))
      (-selfAKTrace (E₁ t)) (selfAKSym (E₁ t)) (selfAKSkew (E₁ t)) t (B t)
    let δ₀ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * s - 6.72) 0
    p < 1 → g < 5 / 3 → s < 0.243 →
      (-selfLTFixed ρ p g δ₀ c U) / 4 +
      (∫ t, selfLSPair (V t) (selfLTStar ρ p g δ₀ c U t) ∂ρ) - selfLTVariable ρ p g δ₀ c V / 4 ≤
      selfLPBound ρ p g δ₀ c B + (∫ t, selfLCLow b v h₀ S₀ t (B t) ∂ρ) + (∫ t, W t ∂ρ) := by
  intro ι a M₀ m S₀ p F M₁ D₁₁ O ρ ε h₀ S r E₁ π₀ m₁ b v q G B g U V W δ₀ c hp' hg' hm
  obtain ⟨hS, hz, -⟩ := self_ak_matched_scale α
  obtain ⟨hh, hh', hs, hn, hs', hn', -⟩ := self_lf_profiles hu e f h₀ S₀ hS hz
  have hb := (self_ec_profile hu e f 1 2).1
  have hp : 0 ≤ p := by unfold p; positivity
  have hg : 0 ≤ g := by unfold g; positivity
  exact self_lt_eliminate a (e.norm_eq_one _) b v h₀ S₀ hh hs hn hh' hs' hn' hb
    (fun _ _ => harmonicProj_mem _ _ _) hp hp' hg hg' hm

end HarmonicMap
