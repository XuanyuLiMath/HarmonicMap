module

public import HarmonicMap.SixSphere.SelfAKSplit
public import HarmonicMap.SixSphere.SelfAKSpend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix costs for both radial parities

III.5A.2–3 of `main.tex`. Work in the given singular frame. Splitting the diagonal
avoids charging its scalar coupling to any off-diagonal entry.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The unnormalized matrix multiplier for a diagonal spread. -/
theorem self_ak_multiplier (z : Fin 6 → ℝ) (hz : (diagonal z).trace = 0) :
    let T := diagonal z
    let M := (Real.sqrt 24 / 4) • T
    ∃ m : Fin 6 → ℝ, M = diagonal m ∧ Mᵀ = M ∧ M.trace = 0 ∧
      ‖M‖ ^ 2 = 1.5 * ‖T‖ ^ 2 ∧ (∑ i, m i) = 0 ∧ (∑ i, m i ^ 2) = 1.5 * ‖T‖ ^ 2 := by
  intro T M
  let m := (Real.sqrt 24 / 4) • z
  have he : M = diagonal m := (diagonal_smul _ _).symm
  have ht : M.trace = 0 := by unfold M; rw [trace_smul, hz, smul_zero]
  have hn : ‖M‖ ^ 2 = 1.5 * ‖T‖ ^ 2 := by
    unfold M
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  refine ⟨m, he, by rw [he, diagonal_transpose], ht, hn, ?_, ?_⟩
  · rwa [he, trace_diagonal] at ht
  · rw [he, frobenius_norm_diagonal, PiLp.norm_sq_eq_of_L2] at hn
    simpa only [Real.norm_eq_abs, sq_abs] using hn

/-- Both matrix bounds after the mixed term of the cubic cost has been included. -/
theorem self_ak_matrix (z : Fin 6 → ℝ) (hz : (diagonal z).trace = 0)
    (S N : 𝕄) (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N)
    {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : ‖diagonal z‖ ≤ 7.114 * p)
    (ht : 0 ≤ t) (ht' : t ≤ 26.775) (h : ℝ) :
    let T := diagonal z
    let M := (Real.sqrt 24 / 4) • T
    let m := fun A B : 𝕄 => (A * M * Bᵀ).trace
    let Q := fun c d e : ℝ => c * m S S + 2 * d * m N S + m N N - e * h * (T * Sᵀ).trace
    let a := max (6.70 * p + 1.944) (1.215 * ‖T‖)
    let b := max (6.706 * p + 6.81 * p ^ 2) (8.582 * p)
    (-a * ‖S‖ ^ 2 - 7.51 * ‖N‖ ^ 2 - 8.31 * p ^ 2 * h ^ 2 ≤
      Q (1 + 0.3 * t / 155) (1 - 0.25 * t / 155) (1 + 0.75 * t / 155)) ∧
    -b * ‖S‖ ^ 2 - 8.24 * p * ‖N‖ ^ 2 - (3.075 - 0.684) * h ^ 2 ≤
      Q (1 + 0.002 * t) (1 - t / 600) (1 + 0.005 * t) := by
  intro T M m Q a b
  obtain ⟨w, he, hM, hM₀, hM₂, hw, hw₂⟩ := self_ak_multiplier z hz
  obtain ⟨D, R, hD, hD₀, hR, hR₀, hab, hS, hN, hT⟩ := self_ak_split S N hs hs₀ hn w z
  have hd := self_ak_symmetric D M hD hD₀ hM hM₀ (norm_nonneg T) hM₂
  have ha := self_ak_trace_bound T D hD₀
  have h₀ : ‖T‖ ≤ 7.114 := by unfold T; linarith only [hp', hk]
  have d₁ := self_ak_diagonal_odd hp (norm_nonneg T) hk ht ht' (norm_nonneg D) ha hd h
  have d₂ := self_ak_diagonal_even hp (norm_nonneg T) hk ht ht' (norm_nonneg D) ha hd h
  have r₁ := self_ak_entries_odd hw hw₂ (norm_nonneg T) h₀ ht ht' R N hR hR₀ hn
  have r₂ := self_ak_entries_even hw hw₂ hp (norm_nonneg T) hk ht ht' R N hR hR₀ hn
  change M = diagonal w at he
  unfold Q m
  rw [hab, he, hS, hN, hT]
  rw [he] at d₁ d₂
  constructor
  · have h₁ : 6.70 * p + 1.944 ≤ a := le_max_left _ _
    have h₂ : 1.215 * ‖T‖ ≤ a := le_max_right _ _
    linarith only [d₁, r₁, mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖D‖),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖R‖)]
  · have h₁ : 6.706 * p + 6.81 * p ^ 2 ≤ b := le_max_left _ _
    have h₂ : 8.582 * p ≤ b := le_max_right _ _
    linarith only [d₂, r₂, mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖D‖),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖R‖)]

end HarmonicMap
