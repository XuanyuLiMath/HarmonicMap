module

public import HarmonicMap.SixSphere.SelfMFDrop
public import HarmonicMap.Defs.SelfMFBalance
public import HarmonicMap.SixSphere.SelfLFProfiles
public import HarmonicMap.SixSphere.SelfAKMatched

/-!
# The reduced mean expression on the smooth link

III.6B.4 of `main.tex`. Use the same linear profiles and
the same low polynomial in both terms of (EV1).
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
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Apply (6B.6) on the singular frame without changing the fixed pairing. -/
theorem self_mf_mean {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (w C C₀ x y z : ℝ) (hw : 1 < w) (hc : 0 < C) :
    selfMFMean u e f α w C C₀ x y z ≤ selfLJMean u e f α w C C₀ := by
  let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
  let a := e (Fin.last 6)
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
  let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
  let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    ⟪conformalField u a (Z z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
  let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
  let E₁ := fun z => (1 / 2 : ℝ) • (D₁₁ z - D₁₁ (-z))
  let M₀ := 75 * Real.pi / 256
  let m := (∑ i : Fin 6, α i.castSucc) / 6
  let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
  let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let J := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
  let m₁ := J (sphereAverage u)
  let b := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
  let v := m₁ + (0.2 : ℝ) • b
  let h := fun t => h₀ - selfAKTrace (O t)
  let S := fun t => selfAKSym (O t) - S₀
  let N := fun t => selfAKSkew (O t)
  let h' := fun t => -selfAKTrace (E₁ t)
  let S' := fun t => selfAKSym (E₁ t)
  let N' := fun t => selfAKSkew (E₁ t)
  let s := fun t : ℝ => 1 - t ^ 2
  let B := fun t => 6.3536 + 1.14 * s t
  let E := (∫ t, B t * h' t ^ 2 ∂ν) - 50.2 * (∫ t, h t ^ 2 ∂ν) -
    13.5 * (∫ t, s t * h t ^ 2 ∂ν)
  let I := (∫ t, B t * ‖S' t‖ ^ 2 ∂ν) - 50.2 * (∫ t, ‖S t‖ ^ 2 ∂ν) -
    13.5 * (∫ t, s t * ‖S t‖ ^ 2 ∂ν)
  let J₁ := (∫ t, B t * ‖N' t‖ ^ 2 ∂ν) - 50.2 * (∫ t, ‖N t‖ ^ 2 ∂ν) -
    13.5 * (∫ t, s t * ‖N t‖ ^ 2 ∂ν)
  let wR := w / (w - 1)
  let wN := 5 * wR / (5 * wR - 3)
  let L₀ := w * (8.30 * 1 * E + ∫ t, selfLGTrace (t ^ 2) * h t ^ 2 ∂ν) +
    wR * (8.30 * 0.2 * I + ∫ t, selfLGSym (t ^ 2) * ‖S t‖ ^ 2 ∂ν) +
    wN * (8.30 * 0.12 * J₁ + ∫ t, selfLGSkew (t ^ 2) * ‖N t‖ ^ 2 ∂ν)
  obtain ⟨hs₀, ht₀, -⟩ := self_ak_matched_scale α
  obtain ⟨hh, hh', hs, hn, hs', hn', he, he'⟩ := self_lf_profiles hu e f h₀ S₀ hs₀ ht₀
  have hle := self_mf_drop a (e.norm_eq_one _) b v m₁ w C x y z L₀ hw hc
    hh hh' hs hn hs' hn' he he'
  unfold selfMFMean selfLJMean
  exact sub_le_sub (add_le_add hle le_rfl) le_rfl

end HarmonicMap
