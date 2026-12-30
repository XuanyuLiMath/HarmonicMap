module

public import HarmonicMap.SixSphere.SelfAWTwoAxis
public import HarmonicMap.SixSphere.SelfModeParseval
import HarmonicMap.SixSphere.SelfModeSecond
import HarmonicMap.SixSphere.SelfAngularMatrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The first angular mode in the degree-two contraction

III.2C.1 and III.4C.3, `main.tex` lines 11249–11276 and 14808–14818.
Subtract the cubic contribution from the full second projection to
identify the raising contribution of the symmetric first mode.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Twice the first-mode contribution equals the normalized quadratic for S. -/
theorem self_aw_two_linear {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    let M := Matrix.of (fun i j : Fin 6 => 6 * ∫ η, b η i * (η : 𝔽) j ∂σ)
    let t := M.trace / 6
    let K := M - t • (1 : 𝕄)
    let S := (2 * Real.sqrt 6)⁻¹ • (K + Kᵀ)
    let q := ∑ k, degreeStep 5 2 k (harmonicProj 5 1 (fun η : 𝕋 => b η k))
    Sᵀ = S ∧ S.trace = 0 ∧ (2 : ℝ) • q =
      harmonicProj 5 2 (fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S η⟫) := by
  intro M t K S q
  have hs : Sᵀ = S := (self_angular_matrix M).1
  have ht : S.trace = 0 := (self_angular_matrix M).2.1
  refine ⟨hs, ht, ?_⟩
  obtain ⟨Y, -, -, -, -, hY, hW⟩ := self_mode_second hb
  let W := (2 : ℝ)⁻¹ • (S + Real.sqrt 3 • Y)
  let P := harmonicProj 5 2 fun η => ⟪(η : 𝔽), b η⟫
  let r := ∑ k, degreeStep 5 2 k (harmonicProj 5 3 (fun η : 𝕋 => b η k))
  let v := Real.sqrt 3 / 2
  let ψ := v⁻¹ • r
  have hp : P = q + r := self_mode_contraction_proj hb 1
  have hP : ⇑P =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin W η⟫ :=
    hW.2.2.1
  have hψ : ⇑ψ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin Y η⟫ :=
    hY.1
  have hr : v • ψ = r := smul_inv_smul₀ (by unfold v; positivity) r
  rw [hp, ← hr] at hP
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (self_aw_two_isometry S hs ht).2.symm
  filter_upwards [hP, Lp.coeFn_add q (v • ψ), Lp.coeFn_smul v ψ, hψ,
    Lp.coeFn_smul (2 : ℝ) q] with η hη h₁ h₂ h₃ h₄
  rw [h₄, Pi.smul_apply, smul_eq_mul]
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃] at hη
  simp only [W, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    real_inner_smul_right, inner_add_right, v] at hη
  linear_combination 2 * hη

end HarmonicMap
