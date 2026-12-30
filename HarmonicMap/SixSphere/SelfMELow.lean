module

public import HarmonicMap.SixSphere.SelfMEWeighted
import Mathlib.Tactic.FunProp

/-!
# The low polynomial sees only the projection

III.6B.4 of `main.tex`. Test the scaled action against a
constant vector and a centered quadratic vector.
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

/-- Continuity with three separate scale factors. -/
theorem self_me_continuous (b : 𝔽) (x y z : ℝ) {h : ℝ → ℝ} {S N : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hs : ContinuousOn S (Icc (-1) 1))
    (hn : ContinuousOn N (Icc (-1) 1)) :
    ContinuousOn (fun t => selfMEAct x y z (h t) (S t) (N t) b) (Icc (-1) 1) :=
  self_le_act_continuous b ((continuousOn_const (c := x)).mul hh)
    ((continuousOn_const (c := y)).smul hs) ((continuousOn_const (c := z)).smul hn)

/-- Only the projected coefficients contribute to the low pairing. -/
theorem self_me_low (a : 𝔼) (ha : ‖a‖ = 1) (b p q : 𝔽) (x y z : ℝ)
    {h : ℝ → ℝ} {S N : ℝ → 𝕄} (hh : ContinuousOn h (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun t : ℝ => p + (t ^ 2 - 1 / 7) • q
    let A := fun t => selfMEAct x y z (selfLEProj ν h t) (selfLEMat ν S t) (selfLEMat ν N t) b
    let B := fun t => selfMEAct x y z (h t) (S t) (N t) b
    (∫ t, ⟪A t, F t⟫ ∂ν) = ∫ t, ⟪B t, F t⟫ ∂ν := by
  intro ν F A B
  have hc : ContinuousOn A (Icc (-1) 1) :=
    self_me_continuous b x y z (self_le_proj_continuous ν h).continuousOn
      (self_le_mat_continuous ν S).continuousOn (self_le_mat_continuous ν N).continuousOn
  have hd : ContinuousOn B (Icc (-1) 1) := self_me_continuous b x y z hh hs hn
  have split {Y : ℝ → 𝔽} (hy : ContinuousOn Y (Icc (-1) 1)) :
      (∫ t, ⟪Y t, F t⟫ ∂ν) = (∫ t, ⟪Y t, p⟫ ∂ν) + ∫ t, (t ^ 2 - 1 / 7) * ⟪Y t, q⟫ ∂ν := by
    have hz : ContinuousOn (fun t : ℝ => t ^ 2 - 1 / 7) (Icc (-1) 1) := by fun_prop
    simp only [F, inner_add_right, real_inner_smul_right]
    exact integral_add (self_pair_integrable a ha (hy.inner continuousOn_const))
      (self_pair_integrable a ha (hz.mul (hy.inner continuousOn_const)))
  rw [split hc, split hd]
  exact congrArg₂ (· + ·)
    (by simpa only [mul_zero, add_zero, one_mul] using
      self_me_weighted a ha b p x y z 1 0 hh hs hn)
    (by simpa only [mul_one, zero_add] using self_me_weighted a ha b q x y z 0 1 hh hs hn)

end HarmonicMap
