module

public import HarmonicMap.Defs.SelfNP
public import HarmonicMap.SixSphere.SelfNKHigh
public import HarmonicMap.SixSphere.SelfNILowTrace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Restoring the trace source in the fixed frame

III.7B.6 of `main.tex`. The two shift identities come from (FI13).
Only the unit trace is tested here.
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

private theorem np_line (S : 𝕄) (hs : Sᵀ = S) (b v : 𝔽) (r s u₁ u₂ v₁ v₂ : 𝓡) :
    selfNKLine S b v LinearMap.id r s u₁ u₂ v₁ v₂ =
      selfNPBlock (‖b‖ ^ 2) ⟪b, v⟫ ⟪b, v⟫ (‖v‖ ^ 2) r s u₁ u₂ +
      selfNPBlock ⟪b, toEuclideanLin S b⟫ ⟪b, toEuclideanLin S v⟫
        ⟪b, toEuclideanLin S v⟫ ⟪v, toEuclideanLin S v⟫ r s v₁ v₂ := by
  have h : ⟪v, toEuclideanLin S b⟫ = ⟪b, toEuclideanLin S v⟫ := by
    rw [real_inner_comm, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial, hs]
  simp only [selfNKLine, selfNKBlock, selfNPBlock, LinearMap.id_apply, h,
    real_inner_self_eq_norm_sq, real_inner_comm b v]
  ring

private theorem np_trace (S : 𝕄) (b v : 𝔽)
    (u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ H₁ H₂ R₁ R₂ A₁ A₂ B₁ B₂ L₁ L₂ D₁ D₂ : 𝓡) :
    selfNKForm S b v 1 0 0 u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂
        H₁ H₂ R₁ R₂ A₁ A₂ B₁ B₂ L₁ L₂ D₁ D₂ =
      Real.sqrt 5 / 6 * selfNKLine S b v LinearMap.id H₁ H₂ u₁ u₂ v₁ v₂ := by
  simp [selfNKForm, selfNKLine, selfNKBlock, selfNIRaise, selfNITangent, selfNISkew]

/-- The pointwise input to (FI14) after removal of the constant term in (FL2). -/
theorem self_np_point (ν : Measure ℝ) (p g δ c h u : ℝ) (b v m : 𝔽)
    (hm : v = m + (0.2 : ℝ) • b) (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡) (t : ℝ) (hr : 0 ≤ 1 - t ^ 2) :
    let Z := selfNGColumns S b v u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂
    let P := selfNJWeights (selfNJHY 1 0 t) t
    let Q := selfNJWeights (selfNJHY 0 1 t) t
    let R := fun F => selfMYRadial F 1 t
    selfLTStar ν p g δ c (selfLSFixed b v h S) = Z selfNGValue →
    selfMQStar ν p g δ c (selfLSFixed b v h S) = Z selfNGDeriv →
    selfMRTrace (selfMSForm ν p g δ c h u b v m S) t - 2 * u * h =
      0.84 * selfNPLow ‖b‖ ‖v‖ ⟪b, v⟫ (R selfNHHBB) (R selfNHHBV) (R selfNHHVV) +
        Real.sqrt 5 / 6 * (selfNPBlock (‖b‖ ^ 2) ⟪b, v⟫ ⟪b, v⟫ (‖v‖ ^ 2) P Q u₁ u₂ +
          selfNPBlock ⟪b, toEuclideanLin S b⟫ ⟪b, toEuclideanLin S v⟫
            ⟪b, toEuclideanLin S v⟫ ⟪v, toEuclideanLin S v⟫ P Q v₁ v₂) := by
  intro Z P Q R h₁ h₂
  have hP : m + (21 / 8 * (t ^ 2 - 1 / 7)) • b = selfLCMean b v t := by
    rw [hm, selfLCMean]
    module
  have he := self_nk_high S 1 0 0 hs ht (by simp) (by simp) (by simp)
    b v u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ t
  dsimp only [selfMRTrace, selfMSForm]
  rw [h₁, h₂, hP, self_ni_low_trace b v t hr, he, np_trace, np_line S hs]
  rw [show selfMJLinear h u 1 S 0 = 2 * u * h by simp [selfMJLinear]]
  dsimp only [R, selfMYRadial, selfNPLow, P, Q]
  ring

end HarmonicMap
