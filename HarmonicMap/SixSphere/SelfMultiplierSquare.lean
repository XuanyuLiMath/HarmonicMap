module

public import HarmonicMap.SixSphere.SelfMultiplierOperator
public import HarmonicMap.SixSphere.SelfMultiplierFrame
public import Mathlib.Basic.Real.Basic
import HarmonicMap.SixSphere.SelfMultiplierMoment
import HarmonicMap.SixSphere.SelfMultiplierSlices
import HarmonicMap.SixSphere.SelfMultiplierDiagonal
import Mathlib.Tactic.Positivity

/-!
# The diagonal estimate for the quadratic multiplier

III.2C.2, `main.tex` lines 11285–11334. Use the same eigenbasis for the
diagonal representation and the moments of all slices. The quadratic
and cubic estimates improve the general constant.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- First column of (2C.3), in quadratic form. -/
theorem self_multiplier_square (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    (hn : ‖T‖ ^ 2 = 24) (i : ℕ)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 i) :
    |∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * (φ η) ^ 2 ∂σ| ≤
      (i : ℝ) / (i + 3) * Real.sqrt (if i = 2 then 12.8 else if i = 3 then 11 else 20) *
        ‖φ‖ ^ 2 := by
  obtain ⟨e, t, he, h₀, h₂, _⟩ := self_multiplier_basis T hs ht hn
  cases i with
  | zero =>
    rw [self_multiplier_frame_zero T e t he h₀ hφ]
    simp
  | succ i =>
    rw [(self_multiplier_frame T e t he φ).2]
    by_cases h : φ = 0
    · simp [h]
    let n := (i : ℝ) + 1
    let ρ := fun k => (2 * n + 4) * ‖dirStep 5 i (e k) φ‖ ^ 2 / (n * ‖φ‖ ^ 2)
    obtain ⟨_, hsum, hf⟩ := self_multiplier_fractions e i hφ h
    have hm := self_multiplier_moment e i hφ h
    have hd := self_multiplier_diagonal t ρ h₀ h₂ hsum (i + 1)
    have heq : (∑ k, t k * ‖sphereMul 5 (e k) φ‖ ^ 2) =
        (∑ k, t k * ((1 + 2 * n * ρ k) / (2 * n + 6))) * ‖φ‖ ^ 2 := by
      rw [sum_mul]
      exact sum_congr rfl fun k _ => by rw [hf, ← mul_assoc]
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg ‖φ‖), Nat.cast_succ]
    rw [Nat.cast_add, Nat.cast_one] at hd
    refine mul_le_mul_of_nonneg_right (hd.trans ?_) (sq_nonneg _)
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    simp only [show i + 1 = 2 ↔ i = 1 by omega, show i + 1 = 3 ↔ i = 2 by omega]
    exact hm

end HarmonicMap
