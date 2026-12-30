module

public import HarmonicMap.SixSphere.SelfHDLink
public import HarmonicMap.SixSphere.SelfHDInstall
public import HarmonicMap.SixSphere.SelfHDContinuous
import Mathlib.Tactic.Linarith

/-!
# Elimination of the high angular degrees

III.5B of `main.tex`. Apply (HT) and (HT2) to the two
reflected fields. The difference between transferred and original
derivatives has zero integral. All other terms use the original data.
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

/-- The comparison after (HT3) in a smooth frame. The flag is true for even height. -/
theorem self_hd_effective {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (odd : Bool) (b v : 𝔽)
    (S₀ : 𝕄) (hv : S₀ᵀ = S₀) (hv₀ : S₀.trace = 0)
    {p : ℝ} (hk : 54 * ‖S₀‖ ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1) {a₀ : ℝ} :
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    τ ≤ 1 → g ≤ a₀ →
    let c : ℝ := if odd then 1 else -1
    let δ : ℝ := if odd then 0 else 1
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun i t k => harmonicProj 5 i (fun η : 𝕋 => F t η k)
    let T := (54 : ℝ) • S₀
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let N := fun t => ∑ k, ‖x 3 t k‖ ^ 2
    let L := fun t => ‖(selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (x 3 t k))‖ ^ 2
    let Q := fun t => ∫ η : 𝕋, selfAKTheta T η * ‖F t η‖ ^ 2 ∂σ
    let S := fun t => ∑' i, selfHRDensity u e f c i t
    let Y := fun t => ∑' i, ∑ k, ‖x (i + 3) t k‖ ^ 2
    let P := fun t => selfHDPair (F t) (D t) t b v
    ∃ R : ℝ → ℝ, Integrable R ν ∧ (∫ t, R t ∂ν) = 0 ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1,
        selfHDMean (F t) (D t) t + selfHDOne (F t) (D t) t T odd +
          selfHDTwo (F t) (D t) t p + selfHDMixed (F t) t T + (P t 0 + P t 1 + P t 2) +
          δ * (19 + 41 * τ) * N t + selfHDHigh (F t) t + 11 * L t + 2.13 * Y t ≤
        selfHDTrial (F t) (D t) t + selfHDInteraction (F t) (D t) t b v + r t * Q t +
          δ * (36 * a₀) * N t + τ * S t + R t := by
  intro τ g hτ ha c δ B a r Z q d F D x T ν N L Q S Y P
  have hk' : 54 * ‖S₀‖ ≤ 7.114 := by linarith only [hk, hp']
  obtain ⟨R, iR, hR, h⟩ := self_hd_link hu e f odd b v hk' hτ ha
  refine ⟨R, iR, hR, fun t ht => ?_⟩
  obtain ⟨w, X, hw, hX, H, hh, hy, hproj, hl⟩ := h t ht
  have hz : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr
    ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr (Ioo_subset_Icc_self ht)))
  have hf : ContDiffOn ℝ ∞ (homExt (F t)) {0}ᶜ ∧ Continuous (fun η : 𝕋 => D t η) :=
    self_hd_continuous hu e f c t (Ioo_subset_Icc_self ht)
  exact self_hd_install (b := w) (X := X) (H := H) S₀ hv hv₀ hk hp hp' hz hf.1 hf.2 hh hproj
    hw hX b v odd (δ * (19 + 41 * τ) * N t) (δ * (36 * a₀) * N t) (τ * S t) (R t) hy hl

end HarmonicMap
