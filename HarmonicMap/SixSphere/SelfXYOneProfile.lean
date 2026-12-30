module

public import HarmonicMap.SixSphere.SelfXYOneIntegrable
public import HarmonicMap.SixSphere.SelfXYOneVariance
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# Angular mass of the square of a bounded profile

III.4C.1, `main.tex` lines 14676–14685. Removing the angular mean
after squaring costs at most four times the original variance.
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

/-- Total mass and integrated variance of the squared weak coordinate. -/
theorem self_xy_one_profile (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (y : 𝔼 → ℝ) (hy : Continuous fun ξ : 𝕊 => y ξ) (hb : ∀ ξ ∈ sphere (0 : 𝔼) 1, |y ξ| ≤ 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun (u : 𝔼 → ℝ) z => ∫ η, u (F z η) ∂σ
    let V := fun (u : 𝔼 → ℝ) z => M (fun x => u x ^ 2) z - M u z ^ 2
    let g := fun x => y x ^ 2
    (∫ ξ : 𝕊, g ξ ^ 2 ∂μ) ≤ (∫ ξ : 𝕊, y ξ ^ 2 ∂μ) ∧
      (∫ z, V g z ∂ν) ≤ 4 * (∫ z, V y z ∂ν) := by
  intro ν F M V g
  have hg : Continuous fun ξ : 𝕊 => g ξ := hy.pow 2
  obtain ⟨iy, iy', ey, cy⟩ := self_xy_one_integrable B a h ha p hp y y hy hy
  obtain ⟨ig, ig', eg, -⟩ := self_xy_one_integrable B a h ha p hp g g hg hg
  simp only [← sq] at iy iy' ey ig ig' eg
  have iv : Integrable (V y) ν := iy'.sub iy
  have iw : Integrable (V g) ν := ig'.sub ig
  have ht : ∀ᵐ z ∂ν, V g z ≤ 4 * V y z ∧ M (fun x => g x ^ 2) z ≤ M g z := by
    filter_upwards [cy, (self_angular_poles a ha).1] with z cz hz
    have hs (η : 𝕋) : F z η ∈ sphere (0 : 𝔼) 1 := by
      apply mem_sphere_zero_iff_norm.mpr
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      unfold F
      rw [self_angular_norm B a h ha, norm_smul, mem_sphere_zero_iff_norm.mp η.2,
        mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hz.le, sub_add_cancel, one_pow]
    have c : Continuous fun η => y (F z η) := cz.1
    obtain ⟨h₁, h₂⟩ := self_xy_one_variance_sq c (fun η => hb _ (hs η))
    have h₃ := self_xy_one_variance c
    have h₄ := self_xy_one_variance (f := fun η => y (F z η) ^ 2) (c.pow 2)
    dsimp only at h₃ h₄
    refine ⟨?_, h₂⟩
    unfold V M g
    rw [h₄, add_sub_cancel_left]
    linarith only [h₁, h₃]
  rw [eg, ey, ← integral_const_mul]
  exact ⟨integral_mono_ae ig' iy' (ht.mono fun _ ht' => ht'.2),
    integral_mono_ae iw (iv.const_mul _) (ht.mono fun _ ht' => ht'.1)⟩

end HarmonicMap
