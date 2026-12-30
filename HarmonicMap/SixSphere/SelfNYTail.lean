module

public import HarmonicMap.SixSphere.SelfMPPair
public import HarmonicMap.SixSphere.SelfMPTail
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant shifts in the orthogonal remainder

III.7D.1–2 of `main.tex`. Use nonnegativity for every
scalar multiple of the shift to bound the mixed term even when
one of the norm estimates vanishes.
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

/-- Bound a sum of squared norms after the same shift in all coordinates. -/
theorem self_ny_quad {F : ℝ → ℝ} {A B C s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : A ≤ s ^ 2) (hc : C ≤ t ^ 2) (hf : ∀ r, 0 ≤ F r)
    (he : ∀ r, F r = A + 2 * r * B + r ^ 2 * C) :
    F 1 ≤ (s + t) ^ 2 := by
  have hq (x : ℝ) : 0 ≤ t ^ 2 * (x * x) + (2 * B) * x + s ^ 2 := by
    have hx := hf x
    rw [he] at hx
    linarith only [hx, ha, mul_le_mul_of_nonneg_left hc (sq_nonneg x)]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hb : B ≤ s * t := by
    apply (le_abs_self B).trans
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hs ht)).mp
    rw [sq_abs]
    linarith only [hd]
  rw [he]
  linarith only [ha, hb, hc]

/-- Constant shift of a single source. -/
theorem self_ny_line (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (x d : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMOTail ν (fun r => F r + x * d) = selfMOTail ν F +
      2 * x * (d * selfMPPair ν F (fun _ => 1)) +
      x ^ 2 * (d ^ 2 * selfMOTail ν (fun _ => 1)) := by
  intro ν
  have h := self_mp_shift a ha hf (G := fun _ => 1) continuousOn_const (x * d)
  simp only [mul_one] at h
  rw [h]
  ring

/-- The upper bound on the trace tail after the last constant correction. -/
theorem self_ny_tail (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (d : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMOTail ν F ≤ s ^ 2 → d ^ 2 * selfMOTail ν (fun _ => 1) ≤ t ^ 2 →
    selfMOTail ν (fun r => F r + d) ≤ (s + t) ^ 2 := by
  intro ν hF hd
  let Q := fun x : ℝ => selfMOTail ν (fun r => F r + x * d)
  have hq (x : ℝ) : 0 ≤ Q x := self_mp_tail a ha (hf.add continuousOn_const)
  have h := self_ny_quad hs ht hF hd hq (fun x => self_ny_line a ha hf x d)
  simpa only [Q, one_mul] using h

end HarmonicMap
