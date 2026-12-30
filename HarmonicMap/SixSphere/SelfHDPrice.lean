module

public import HarmonicMap.SixSphere.SelfHTModeRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Paying for the cubic rotation

III.5B.1–4 of `main.tex`. Separate the lowering channel
and bound the raising mass by the remainder. Keep the cost of (4G.1).
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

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

private theorem hd_price {L M R C p r lam A D V : ℝ}
    (hm : 0 ≤ M) (hr : 0 ≤ r) (hp : p ≤ 1) (hl : 0 ≤ lam)
    (hb : R + L ≤ M) (hc : C = M + 6 * L - 4 * R) :
    (16 * A + 2 * lam - D + V / 4 - (12.75 * r + 15.13)) * L +
      (16 * A - 8 * lam - D - (12.75 * r + 9.73)) * (M - L) ≤
      A * (16 * M) + lam * (C - 5 * M) - D * M + V / 4 * L -
        12.75 * p * r * M - 11 * L - 5.6 * R - 2 * M - 2.13 * M := by
  rw [hc]
  linarith only [mul_le_mul_of_nonneg_left hb hl, hb,
    mul_le_mul_of_nonneg_right hp (mul_nonneg hr hm)]

/-- Charge the angular cubic before its interaction with angular degrees one and four. -/
theorem self_hd_price {z r p : ℝ} (hr : 0 ≤ r) (hp : p ≤ 1)
    {F : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ) :
    let x := fun k => harmonicProj 5 3 (fun η => F η k)
    let j := fun k => harmonicProj 5 3 (fun η => currentOperator F η k)
    let C := ∑ k, ⟪j k, x k⟫
    let R := ‖(selfModeU 3)⁻¹ • ∑ k, degreeStep 5 4 k (x k)‖ ^ 2
    let L := ‖(selfModeV 3)⁻¹ • ∑ k, degreeStep 5 2 k (x k)‖ ^ 2
    let N := ∑ k, ‖x k‖ ^ 2
    let s := 1 - z ^ 2
    let κ := 1 + 0.10 * z ^ 2
    let lam := 5.1 * κ ^ 2 - 4.5 * 0.68 * κ
    let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let D := r * (39.6812 - 9.8865 * z ^ 2)
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let P := 16 * A + 2 * lam - D + V / 4 - (12.75 * r + 15.13)
    let Q := 16 * A - 8 * lam - D - (12.75 * r + 9.73)
    P * L + Q * (N - L) ≤ A * (16 * N) + lam * (C - 5 * N) - D * N + V / 4 * L -
      12.75 * p * r * N - 11 * L - 5.6 * R - 2 * N - 2.13 * N := by
  intro x j C R L N s κ lam V D A P Q
  have hm : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hk : 1 ≤ κ := by unfold κ; linarith only [sq_nonneg z]
  have hl : 0 ≤ lam := by unfold lam; nlinarith only [hk]
  obtain ⟨hb, hc⟩ := self_ht_mode_rotation 2 hf
  simp only [Nat.cast_ofNat, show (2 : ℝ) + 4 = 6 by norm_num,
    show (2 : ℝ) + 2 = 4 by norm_num] at hc
  exact hd_price hm hr hp hl hb hc

end HarmonicMap
