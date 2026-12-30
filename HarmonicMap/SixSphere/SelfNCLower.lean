module

public import HarmonicMap.SixSphere.SelfNCNorm
public import HarmonicMap.SixSphere.SelfNCDiagonal
public import HarmonicMap.SixSphere.SelfNCTail
public import HarmonicMap.SixSphere.SelfNCColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The four lowering charges

III.7B.3 of `main.tex`. The signed first row is taken before
bounding the norms of the remaining three rows.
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

private theorem nc_envelope (b v : 𝔽) (L : 𝔽 →L[ℝ] 𝔽)
    {a c d f s A C D F X V : ℝ} (hs : 0 ≤ s) (hl : ∀ z, ‖L z‖ ≤ s * ‖z‖)
    (ha : |a| ≤ A) (hc : |c| ≤ C) (hd : |d| ≤ D) (hf : |f| ≤ F)
    (hx : A + s * D ≤ X) (hv : C + s * F ≤ V) :
    ‖a • b + c • v + L (d • b + f • v)‖ ≤ X * ‖b‖ + V * ‖v‖ := by
  refine (norm_add_le _ _).trans ?_
  have h := (hl _).trans (mul_le_mul_of_nonneg_left (self_nc_norm b v hd hf) hs)
  linarith only [h, self_nc_norm b v ha hc, mul_le_mul_of_nonneg_right hx (norm_nonneg b),
    mul_le_mul_of_nonneg_right hv (norm_nonneg v)]

/-- The lowering column of (7B.3), with the first signed gain in (FR26). -/
theorem self_nc_lower (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) (h : ℝ)
    (L : 𝔽 →L[ℝ] 𝔽) (e : Fin 6 → ℝ) (hL : ∀ z i, L z i = e i * z i)
    {A P Z H p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : 0 ≤ h) (hh' : h ≤ 0.0203)
    (he : ∀ i, |e i| ≤ 0.1203 * p) (hb : 30.3 + 6.7 * q ≤ A - P ^ 2 / Z)
    (hz : 81 + 18.6 * q ≤ Z) (hd : 63 + 20 * q ≤ H)
    (hu : -0.0455 ≤ P / Z) (hu' : P / Z ≤ 0) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun t => selfLCVector b v h t + L (selfLCLower b v t)
    selfMZData ν b v h →
    selfLRFixed ν A P Z H 2 x / 4 ≤ selfNCY p q ‖b‖ ‖v‖ -
      selfNCGain p ‖b‖ ‖v‖ ⟪b, v⟫ / (4 * (30.3 + 6.7 * q)) := by
  intro ν x hx
  obtain ⟨hy, a₀, a₁, a₂, c₀, c₁, c₂, ⟨ha₀, ha₁, ha₂⟩, ⟨hc₀, hc₁, hc₂⟩,
    hy₀, hy₁, hy₂, hy₃⟩ := hx.1
  obtain ⟨hd', d₀, d₁, d₂, f₀, f₁, f₂, ⟨hd₀, hd₁, hd₂⟩, ⟨hf₀, hf₁, hf₂⟩,
    hd₀', hd₁', hd₂', hd₃'⟩ := hx.2.1
  obtain ⟨hi, -, hj⟩ := self_nb_add a ha hy hd' L
  have hl := self_nc_operator L e hL hp he
  unfold selfNCY
  refine self_nc_column ν x (by positivity) (by positivity) (by positivity)
    (by norm_num) hb hz hd ?_ ?_ ?_ ?_
  · rw [hj, hy₀, hy₁, hd₀', hd₁', self_nc_combine, self_nc_combine]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := self_nc_bounds ha₀ ha₁ hc₀ hc₁ hd₀ hd₁ hf₀ hf₁ hu hu'
    exact self_nc_diagonal b v L e hL hp he h₁ h₂ h₃ h₄
  · rw [hi, hy₁, hd₁']
    refine nc_envelope b v L (A := 20.6) (C := 0.14) (D := 1.73) (F := 5.76)
      (by positivity) hl ?_ ?_ ?_ ?_ ?_ ?_
    · exact abs_le.mpr ⟨by linarith only [ha₁.1], by linarith only [ha₁.2]⟩
    · exact abs_le.mpr ⟨by linarith only [hc₁.1], by linarith only [hc₁.2]⟩
    · exact abs_le.mpr ⟨by linarith only [hd₁.1], by linarith only [hd₁.2]⟩
    · exact abs_le.mpr ⟨by linarith only [hf₁.1], by linarith only [hf₁.2]⟩
    · linarith only [hp]
    · linarith only [hp]
  · rw [hi, hy₂, hd₂']
    refine nc_envelope b v L (A := 4.35) (C := 0.024) (D := 6.35) (F := 2.96)
      (by positivity) hl ?_ ?_ ?_ ?_ ?_ ?_
    · exact abs_le.mpr ⟨by linarith only [ha₂.1], by linarith only [ha₂.2]⟩
    · exact abs_le.mpr ⟨by linarith only [hc₂.1], by linarith only [hc₂.2]⟩
    · exact abs_le.mpr ⟨by linarith only [hd₂.1], by linarith only [hd₂.2]⟩
    · exact abs_le.mpr ⟨by linarith only [hf₂.1], by linarith only [hf₂.2]⟩
    · linarith only [hp]
    · linarith only [hp]
  · refine (self_nc_tail a ha hy hd' L (by positivity) hl
      (by positivity) (by positivity) hy₃ hd₃').trans ?_
    apply pow_le_pow_left₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh' (norm_nonneg b),
      mul_le_mul_of_nonneg_right hh' (norm_nonneg v),
      mul_nonneg hp (norm_nonneg b), mul_nonneg hp (norm_nonneg v),
      norm_nonneg b, norm_nonneg v]

end HarmonicMap
