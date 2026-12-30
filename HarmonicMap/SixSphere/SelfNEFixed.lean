module

public import HarmonicMap.SixSphere.SelfNEBase
public import HarmonicMap.SixSphere.SelfNEFinish
public import HarmonicMap.SixSphere.SelfNEFrame
public import HarmonicMap.SixSphere.SelfNCTable
public import HarmonicMap.SixSphere.SelfNDSum
public import HarmonicMap.SixSphere.SelfMZData
import Mathlib.Tactic.Module

/-!
# The full fixed estimate with its signed correction

III.7B.3 of `main.tex`. The fixed inverse is clipped only within
its estimate. Retain the nonnegative completion for III.7D.3.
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


/-- (FI12) and (FR26) on the projected mean, with the full joint completion in (7B.2). -/
theorem self_ne_fixed (a : 𝔼) (ha : ‖a‖ = 1) (b v u : 𝔽)
    (hu : v = u + (0.2 : ℝ) • b) {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 0.0203)
    (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (hd : ∀ i j, i ≠ j → S i j = 0)
    {g m : ℝ} (hg : 0 ≤ g) (hg' : g < 5 / 3) (hm : m < 0.243) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    let q := min g 0.70
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * m - 6.72) 0
    let X := ‖b‖
    let V := ‖v‖
    let Y := ⟪b, v⟫
    let B := ⟪b, toEuclideanLin S b⟫
    let Z := ⟪b, toEuclideanLin S v⟫
    let W := ⟪v, toEuclideanLin S v⟫
    let P := fun t : ℝ => u + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    p < 1 →
    (0.225 - 2.996 * p - 2.065 * p ^ 2 + q * (0.285 + 0.070 * p + 0.28 * p ^ 2)) * X ^ 2 +
      (-1.12 + 3.976 * p - 132.45 * h) * Y -
      (0.56 + 2.72 * p + 5.75 * p ^ 2) * X * V + (1.48 - 12.4 * p - 6.2 * p ^ 2) * V ^ 2 +
      ((0.267 + 1.86 * p + 4.53 * p ^ 2) * (X * V + Y) - 2.81 * p * V ^ 2) +
      selfNEReserve p X V Y B Z W ≤
      ((∫ t, selfLAZeroLow b v (P t) t h S ∂ν) + (∫ t, selfLCCost b v t ∂ν)) -
        selfLTFixed ν p g δ c (selfLSFixed b v h S) / 4 := by
  intro ν p q δ c X V Y B Z W P hp
  have hp₀ : 0 ≤ p := by dsimp only [p]; positivity
  have hq : 0 ≤ q := le_min hg (by norm_num)
  have hq' : q ≤ 0.70 := min_le_right _ _
  have heq : P = selfLCMean b v := by
    funext t
    rw [hu]
    dsimp only [P, selfLCMean]
    module
  rw [heq]
  obtain ⟨hl, he⟩ := self_ne_frame S ht hd
  have hc := self_nc_table a ha b v hh hh' S hs ht (fun i => S i i) hl hg hg' hm hp he
    (self_mz_data a ha b v hh hh')
  exact self_ne_finish hp₀ hq (norm_nonneg _) (norm_nonneg _) (self_ne_base a ha b v hh S hs ht)
    hc (self_nd_sum hp₀ hq hq' (norm_nonneg _) (norm_nonneg _))

end HarmonicMap
