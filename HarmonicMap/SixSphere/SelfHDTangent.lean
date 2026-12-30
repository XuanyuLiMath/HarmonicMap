module

public import HarmonicMap.SixSphere.SelfHTContract
import HarmonicMap.SixSphere.SelfHBZero
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two signed couplings in the tangential estimate

III.5B.1 of `main.tex`. Expand the first two squares
of (W7). The last square remains in the degree-two form.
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

private theorem hd_constant {x : 𝓑} (hx : ∀ k, x k ∈ sphericalHarmonic 5 0) :
    ‖(selfModeU 0)⁻¹ • ∑ k, degreeStep 5 1 k (x k)‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 := by
  have hu : selfModeU 0 ^ 2 = 1 / 6 := by
    unfold selfModeU
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hu, (self_mode_zero hx).2.2.2]
  norm_num

/-- Tangential energy pays for two signed couplings and the degree-two square. -/
theorem self_hd_tangent {F : 𝔽 → 𝔽} (hf : Continuous fun η : 𝕋 => F η) :
    let x := fun i k => harmonicProj 5 i (fun η => F η k)
    let M := fun i => ∑ k, ‖x i k‖ ^ 2
    let A := fun i => (selfModeU i)⁻¹ • ∑ k, degreeStep 5 (i + 1) k (x i k)
    let L := fun i => (selfModeV i)⁻¹ • ∑ k, degreeStep 5 (i - 1) k (x i k)
    let N := fun i => M i - ‖A i‖ ^ 2 - ‖L i‖ ^ 2
    let S := fun i => ‖selfModeV (i + 2) • A i - selfModeU i • L (i + 2)‖ ^ 2
    5 / 6 * M 0 + (N 1 + 3 / 4 * ‖A 1‖ ^ 2) + (‖L 2‖ ^ 2 / 6 + N 2 + S 2) +
      ‖L 3‖ ^ 2 / 4 - Real.sqrt 5 / 3 * ⟪A 0, L 2⟫ - Real.sqrt 3 / 2 * ⟪A 1, L 3⟫ ≤
      (∫ η : 𝕋, ‖F η‖ ^ 2 ∂σ) - ∫ η : 𝕋, ⟪(η : 𝔽), F η⟫ ^ 2 ∂σ := by
  intro x M A L N S
  have h₀ : S 0 = 5 / 6 * ‖A 0‖ ^ 2 + 1 / 6 * ‖L 2‖ ^ 2 -
      Real.sqrt 5 / 3 * ⟪A 0, L 2⟫ := self_hb_zero _ _
  have h₁ : S 1 = 0.75 * ‖A 1‖ ^ 2 + 0.25 * ‖L 3‖ ^ 2 -
      Real.sqrt 3 / 2 * ⟪A 1, L 3⟫ := self_hb_one _ _
  have ha : ‖A 0‖ ^ 2 = M 0 := hd_constant (x := x 0) (fun _ => harmonicProj_mem _ _ _)
  rw [ha] at h₀
  refine le_trans ?_ (show N 1 + N 2 + S 0 + S 1 + S 2 ≤ _ from self_ht_contract hf)
  rw [h₀, h₁]
  exact le_of_eq (by ring)

end HarmonicMap
