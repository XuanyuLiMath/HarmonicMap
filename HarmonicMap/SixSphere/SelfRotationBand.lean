module

public import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.Analysis.HarmonicLadder
import HarmonicMap.Analysis.BandOperator

/-!
# The three bands in the rotation identity of III.1.18

The product of two linear coordinates connects only equal degrees and degrees
two apart. Apply the band summation theorem before subtracting the two
Laplacian pairings in (NE).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Multiplication by the product of two linear coordinates is symmetric. -/
theorem self_rotation_symm (a b : 𝔼) (φ ψ : 𝓛) :
    ⟪(sphereMul 6 b ∘L sphereMul 6 a) φ, ψ⟫ =
      ⟪φ, (sphereMul 6 b ∘L sphereMul 6 a) ψ⟫ := by
  simp only [ContinuousLinearMap.comp_apply]
  rw [sphereMul_symm, sphereMul_symm, sphereMul_comm]

private theorem rotation_band_zero {a b : 𝔼} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (i j : ℕ) (h0 : i ≠ j) (h1 : i ≠ j + 2) (h2 : j ≠ i + 2)
    (φ : 𝓛) (hφ : φ ∈ sphericalHarmonic 6 i) (ψ : 𝓛) (hψ : ψ ∈ sphericalHarmonic 6 j) :
    ⟪(sphereMul 6 b ∘L sphereMul 6 a) φ, ψ⟫ = 0 := by
  have A := sphere_harmonicLadder (d := 6) (e := a) ha
  have B := sphere_harmonicLadder (d := 6) (e := b) hb
  rw [ContinuousLinearMap.comp_apply, sphereMul_symm]
  rcases i with _ | i
  · rcases j with _ | j
    · exact absurd rfl h0
    · have h := (A.zero φ hφ).1
      obtain ⟨p, hp, q, hq, hpq, -⟩ := B.succ j ψ hψ
      rw [hpq, inner_add_right, A.inner_eq_zero h hp (by omega),
        A.inner_eq_zero h hq (by omega), add_zero]
  · rcases j with _ | j
    · have h := (B.zero ψ hψ).1
      obtain ⟨p, hp, q, hq, hpq, -⟩ := A.succ i φ hφ
      rw [hpq, inner_add_left, A.inner_eq_zero hp h (by omega),
        A.inner_eq_zero hq h (by omega), add_zero]
    · obtain ⟨p, hp, q, hq, hpq, -⟩ := A.succ i φ hφ
      obtain ⟨p', hp', q', hq', hpq', -⟩ := B.succ j ψ hψ
      rw [hpq, hpq', inner_add_left, inner_add_right, inner_add_right,
        A.inner_eq_zero hp hp' (by omega), A.inner_eq_zero hp hq' (by omega),
        A.inner_eq_zero hq hp' (by omega), A.inner_eq_zero hq hq' (by omega),
        add_zero, add_zero]

private theorem rotation_pair_integral (a b : 𝔼)
    {F G : sphere (0 : 𝔼) 1 → ℝ} (hF : MemLp F 2 (sphereMeasure 𝔼))
    (hG : MemLp G 2 (sphereMeasure 𝔼)) :
    ⟪(sphereMul 6 b ∘L sphereMul 6 a) (hF.toLp _), hG.toLp _⟫ =
      ∫ ξ, ⟪(ξ : 𝔼), b⟫ * (⟪(ξ : 𝔼), a⟫ * F ξ) * G ξ ∂(sphereMeasure 𝔼) := by
  have he : ⇑(sphereMul 6 b (sphereMul 6 a (hF.toLp _))) =ᵐ[sphereMeasure 𝔼]
      fun ξ => ⟪(ξ : 𝔼), b⟫ * (⟪(ξ : 𝔼), a⟫ * F ξ) := by
    filter_upwards [coeFn_sphereMul 6 b (sphereMul 6 a (hF.toLp _)),
      coeFn_sphereMul 6 a (hF.toLp _), hF.coeFn_toLp] with ξ h₁ h₂ h₃
    rw [h₂, h₃] at h₁
    exact h₁
  exact inner_eq_integral_of_aeeq _ _ he hG.coeFn_toLp

/-- The three bands of the pairing against two coordinate factors, for arbitrary
square-integrable representatives on the sphere. -/
theorem self_rotation_band {a b : 𝔼} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {F G : sphere (0 : 𝔼) 1 → ℝ} (hF : MemLp F 2 (sphereMeasure 𝔼))
    (hG : MemLp G 2 (sphereMeasure 𝔼)) :
    let T := sphereMul 6 b ∘L sphereMul 6 a
    HasSum (fun j : ℕ =>
      ⟪T (harmonicProj 6 j F), harmonicProj 6 j G⟫ +
      ⟪T (harmonicProj 6 j F), harmonicProj 6 (j + 2) G⟫ +
      ⟪T (harmonicProj 6 (j + 2) F), harmonicProj 6 j G⟫)
      (∫ ξ, ⟪(ξ : 𝔼), b⟫ * (⟪(ξ : 𝔼), a⟫ * F ξ) * G ξ ∂(sphereMeasure 𝔼)) := by
  intro T
  rw [← rotation_pair_integral a b hF hG]
  simp only [harmonicProj_of_ae_eq hF.coeFn_toLp.symm, harmonicProj_of_ae_eq hG.coeFn_toLp.symm]
  exact hasSum_inner_band (H := sphericalHarmonic 6) hasSum_inner_starProjection
    (T := T) (self_rotation_symm a b) (rotation_band_zero ha hb) (hF.toLp _) (hG.toLp _)

end HarmonicMap
