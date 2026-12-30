module

public import HarmonicMap.SixSphere.SelfXYOneProject
public import HarmonicMap.SixSphere.SelfXYOneSlice
public import HarmonicMap.SixSphere.SelfXYOneMean
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Seventh-column angular costs in ambient variables

III.4C.1, `main.tex` lines 14643–14675. Contract the displacement
and the axial derivative to the strong subspace, then bound their
costs by the quantities in (4C.1).
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- Both angular estimates with the full displacement and axial energy. -/
theorem self_xy_one_ambient {X V : 𝔽 → 𝔼} (hX : ContDiffOn ℝ ∞ (homExt X) {0}ᶜ)
    (hV : Continuous fun η : 𝕋 => V η)
    (P : 𝔼 →L[ℝ] 𝔽) (hp : ∀ ξ, ‖P ξ‖ ≤ ‖ξ‖) (j : 𝔽) (L z : ℝ) (hz : z ^ 2 ≤ 1) :
    let k := 1 + 0.1 * z ^ 2
    let D := (6.8 + 2.7 * z ^ 2) * (1 - z ^ 2)
    let t := 3 * z * (0.8 + 0.3 * z ^ 2)
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let B := fun y => P (X y)
    let T := fun η : 𝕋 => ∑ i, ⟪fderiv ℝ (homExt B) η (e i), e i⟫
    let W := fun η : 𝕋 => L * ⟪(η : 𝔽), j⟫ - k * ⟪B η, j⟫ +
      ⟪(η : 𝔽), j⟫ * (D * ⟪(η : 𝔽), B η⟫ - 3 * k * T η) +
      t * ⟪(η : 𝔽), j⟫ * ⟪(η : 𝔽), P (V η)⟫
    let N := ∫ η : 𝕋, ‖X η‖ ^ 2 ∂σ
    let E := ∫ η : 𝕋, gradNormSq (homExt X) η ∂σ
    let G := ∫ η : 𝕋, ‖V η‖ ^ 2 ∂σ
    (∫ η, W η ^ 2 ∂σ) ≤ (3.13 * (L ^ 2 / 6) + 50.2 * N + 54.45 * (E + 0.6 * G)) * ‖j‖ ^ 2 ∧
      (∫ η, W η ∂σ) ^ 2 ≤ (9 * N + 8.76 * (E + 0.6 * G)) * ‖j‖ ^ 2 := by
  intro k D t e B T W N E G
  obtain ⟨hk, hk', hd, hd', hu, hu', hc, hc'⟩ := self_xy_one_parameters (sq_nonneg z) hz
  have ht : |t| ≤ 3.3 := by
    have h : |z| ≤ 1 := by nlinarith [sq_abs z]
    unfold t
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) hc' hc
      (by norm_num)).trans (by norm_num)
  obtain ⟨hb, hn, he⟩ := self_xy_one_project hX P hp
  have hv : Continuous fun η : 𝕋 => P (V η) := P.continuous.comp hV
  have hg := self_xy_one_project_norm hV P hp
  obtain ⟨h₁, h₂⟩ := self_xy_one_slice (V := fun y => P (V y)) hb hv j L hk hk' hd hd' hu hu' ht
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩
  · unfold N E G
    gcongr
  · unfold N E G
    gcongr

end HarmonicMap
