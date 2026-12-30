module

public import HarmonicMap.SixSphere.SelfNZBlock
public import HarmonicMap.SixSphere.SelfNZFactor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The shifted fifth symmetric source

III.7D.2 of `main.tex`. Restore the fixed-matrix
multiple from the projected units and combine its price with
the other tensor terms.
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

private theorem nz_five (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (b v : 𝔽) (a w : 𝓡) (f : 𝓒) (z : ℝ) :
    selfNTRead selfNTUnitR (selfNTSym S b v a f w) + z • S =
      selfNTRead selfNTUnitR (fun T =>
        selfNTLow b v a T + selfNTBlock b v (selfNTShift S) f T) +
      (z + (w.1 * ‖b‖ ^ 2 + w.2.1 * ⟪b, v⟫ + w.2.2 * ‖v‖ ^ 2)) • S := by
  ext i j
  have he : (selfNTUnitR i j * Sᵀ).trace = S i j := by
    rw [← trace_transpose, transpose_mul, transpose_transpose]
    exact (self_nt_entry S 0 hs ht (by simp) i j).1
  simp only [selfNTRead, selfNTSym, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, he]
  ring

/-- The fifth numerator in the first fraction of (FI23). -/
theorem self_nz_five {S R N : 𝕄} (hs : Sᵀ = S) (ht : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) {b v : 𝔽} (h : selfNWRow selfNWFive S b v R N)
    {ψ t u : ℝ} (hψ : 0 ≤ ψ) (hψ' : ψ ≤ 0.02970) (hu : 0 ≤ u) (hu' : u ≤ 5 * t)
    (hg : 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2 ≤ t) :
    let p := 52 * ‖S‖ / 6.85
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    ‖R + (ψ * (37.6 * t - 2 * u)) • S‖ ≤ (1.094 + 0.117 * p) * g + 0.148 * p * t := by
  intro p g
  obtain ⟨a, f, w, n, l, ⟨ha, hf, hw, -⟩, he, -⟩ := h
  have h₁ := self_nz_block S hs ht hp b v ha hf
  have h₂ := self_nz_factor hψ hψ' hu hu' hw b v hg
  rw [he, nz_five S hs ht]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg S)
  have h₀ : 0 ≤ g := by dsimp only [g]; positivity
  have ht₀ : 0 ≤ t := h₀.trans hg
  refine (add_le_add h₁ h₃).trans ?_
  change (1.094 + 0.102 * p) * g + (1.117 * t + 0.106 * g) * ‖S‖ ≤ _
  rw [show p = 1040 / 137 * ‖S‖ by unfold p; ring]
  linarith only [mul_nonneg h₀ (norm_nonneg S), mul_nonneg ht₀ (norm_nonneg S)]

end HarmonicMap
