module

public import HarmonicMap.Defs.SelfOG
public import HarmonicMap.SixSphere.SelfOFFactor
public import HarmonicMap.SixSphere.SelfOFCubic
public import HarmonicMap.SixSphere.SelfNEFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fixed terms and the reserve for the first symmetric square

III.7D.4 of `main.tex`. Apply the fixed gain and keep
the signed improvement (FR26) throughout. Only the squared
trace height is replaced by a constant here.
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

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- The fixed part of the original comparison, including the axis reserve. -/
theorem self_og_fixed (a : 𝔼) (ha : ‖a‖ = 1) (b v m : 𝔽) (hm : v = m + (0.2 : ℝ) • b)
    (S : 𝕄) (hs : Sᵀ = S) (hz : S.trace = 0) (hd : ∀ i j, i ≠ j → S i j = 0)
    {g r h u C : ℝ} (hg : 0 ≤ g) (hg' : g < 5 / 3) (hr : r < 0.243)
    (hh : h ∈ Icc 0 0.0203) (hu : 0 ≤ u) (hc : 0 ≤ C) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * r - 6.72) 0
    let R := selfNEReserve p ‖b‖ ‖v‖ ⟪b, v⟫ ⟪b, toEuclideanLin S b⟫
      ⟪b, toEuclideanLin S v⟫ ⟪v, toEuclideanLin S v⟫
    p < 1 →
    selfOGFixed p g h u C ‖b‖ ‖v‖ ⟪b, v⟫ + R ≤
      selfMUFixed ν p g δ c C (0.30 + 0.50 * p ^ 2) h u b v m S := by
  intro ν p δ c R hp
  have he := self_ne_fixed a ha b v m hm hh.1 hh.2 S hs hz hd hg hg' hr hp
  have hA := self_of_factor b v m hm hc
  have hB : h ^ 2 ≤ 0.000413 := by linarith only [pow_le_pow_left₀ hh.1 hh.2 2]
  have hF : u * (h ^ 2 + ‖S‖ ^ 2) ≤ u * (0.000413 + (6.85 / 52) ^ 2 * p ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add hB (self_of_scale S).le) hu
  dsimp only [selfOGFixed, selfMUFixed]
  rw [show (1.2 : ℝ) + 2 * p ^ 2 = 4 * (0.30 + 0.50 * p ^ 2) by ring]
  refine le_trans (le_of_eq ?_) (sub_le_sub (sub_le_sub (sub_le_sub he hA) le_rfl) hF)
  dsimp only [selfOFGain, p, R]
  ring

end HarmonicMap
