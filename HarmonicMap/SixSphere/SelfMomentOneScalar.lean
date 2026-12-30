module

public import HarmonicMap.SixSphere.SelfMomentOneEquation
public import HarmonicMap.SixSphere.SelfMomentOneTrace
public import HarmonicMap.SixSphere.SelfMomentOnePair
import HarmonicMap.Sphere.Ladder
import Mathlib.Tactic.Ring

/-!
# The scalar part of the parity identity

III.3E.1, `main.tex` lines 13107–13133. The sum for the ordinary
moment counts each edge twice. For the energy-weighted moment
the same edge receives the sum of the two eigenvalues.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem moment_one_scalar_row {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {a : 𝔼} (ha : ‖a‖ = 1) (p : 𝔼) :
    let g := fun ξ : 𝕊 => ⟪u ξ, p⟫
    let L := fun ξ : 𝕊 => gradNormSq (homExt u) ξ * g ξ
    let P := fun j => harmonicProj 6 j g
    let B := fun j => ⟪sphereMul 6 a (P j), P (j + 1)⟫
    HasSum (fun j => 2 * B j) (∫ ξ, ⟪(ξ : 𝔼), a⟫ * g ξ * g ξ ∂μ) ∧
    HasSum (fun j => (sphericalEigenvalue 6 j + sphericalEigenvalue 6 (j + 1)) * B j)
      (∫ ξ, ⟪(ξ : 𝔼), a⟫ * g ξ * L ξ ∂μ) := by
  intro g L P B
  obtain ⟨hg, hl, hL⟩ := self_moment_one_equation hu hharm p
  have he (j) : ⟪sphereMul 6 a (P (j + 1)), P j⟫ = B j := by
    unfold B
    rw [(sphere_harmonicLadder ha).symm, real_inner_comm]
  constructor
  · refine (self_moment_one_pair ha hg hg).congr_fun fun j => ?_
    exact (two_mul _).trans (congrArg (B j + ·) (he j).symm)
  · refine (self_moment_one_pair ha hg hl).congr_fun fun j => ?_
    unfold B P g at he ⊢
    simp only [hL, real_inner_smul_right, he]
    ring

private theorem moment_one_scalar_sum (s : ℕ → Fin 7 → ℝ) (x y : Fin 7 → ℝ)
    (h : ∀ r, HasSum (fun j => 2 * s j r) (x r) ∧
      HasSum (fun j => (sphericalEigenvalue 6 j + sphericalEigenvalue 6 (j + 1)) * s j r) (y r))
    (hx : ∑ r, x r = 0) (hy : ∑ r, y r = 0) (t d : ℝ) :
    HasSum (fun j => (8 * t + (sphericalEigenvalue 6 j + sphericalEigenvalue 6 (j + 1) - 20)
      / 2 * d) * ∑ r, s j r) 0 := by
  have hx' := hasSum_sum (s := univ) fun r _ => (h r).1
  have hy' := hasSum_sum (s := univ) fun r _ => (h r).2
  have hz := (hx'.mul_left (4 * t - 5 * d)).add (hy'.mul_left (d / 2))
  rw [hx, hy, mul_zero, mul_zero, add_zero] at hz
  refine hz.congr_fun fun j => ?_
  simp only [← mul_sum]
  ring

/-- Scalar coefficient for one source coordinate in (M.1). -/
theorem self_moment_one_scalar {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {a : 𝔼} (ha : ‖a‖ = 1)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (t d : ℝ) :
    let P := fun j r => harmonicProj 6 j (fun ξ => ⟪u ξ, f r⟫)
    let b := fun j => (sphericalEigenvalue 6 j + sphericalEigenvalue 6 (j + 1) - 20) / 2
    HasSum (fun j => (8 * t + b j * d) *
      ∑ r, ⟪sphereMul 6 a (P j r), P (j + 1) r⟫) 0 := by
  intro P b
  obtain ⟨h₁, h₂⟩ := self_moment_one_trace hu hharm f a
  exact moment_one_scalar_sum (fun j r => ⟪sphereMul 6 a (P j r), P (j + 1) r⟫)
    (fun r => ∫ ξ, ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f r⟫ * ⟪u ξ, f r⟫ ∂μ)
    (fun r => ∫ ξ, ⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f r⟫ *
      (gradNormSq (homExt u) ξ * ⟪u ξ, f r⟫) ∂μ)
    (fun r => moment_one_scalar_row hu hharm ha (f r)) h₁ h₂ t d

end HarmonicMap
