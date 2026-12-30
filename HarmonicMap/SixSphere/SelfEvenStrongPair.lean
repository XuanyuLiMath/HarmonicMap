module

public import HarmonicMap.SixSphere.SelfEvenStrongLift
import HarmonicMap.Sphere.LadderPolar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pairing two lifted strong quadratics

III.3C.4, `main.tex` lines 12717–12763. Apply the polarized ladder
on either side of multiplication by the last coordinate. After
orthogonal lowering, the two linear factors contribute the same
radial weight as the quadratic pairing.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem strong_pair_ladder (l : ℕ) (a b : 𝔼) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 (l + 1)) (hψ : ψ ∈ sphericalHarmonic 6 (l + 1)) :
    (2 * (l : ℝ) + 9) * ⟪sphereMul 6 a φ, sphereMul 6 b ψ⟫ =
      ⟪a, b⟫ * ⟪φ, ψ⟫ + (2 * (l : ℝ) + 7) *
        (⟪dirStep 6 l a φ, dirStep 6 l b ψ⟫ + ⟪dirStep 6 l b φ, dirStep 6 l a ψ⟫) := by
  have hp : (2 * (l : ℝ) + 6 + 3) *
      (⟪dirStep 6 (l + 2) a φ, dirStep 6 (l + 2) b ψ⟫ +
        ⟪dirStep 6 (l + 2) b φ, dirStep 6 (l + 2) a ψ⟫) =
      2 * (⟪a, b⟫ * ⟪φ, ψ⟫) + (2 * (l : ℝ) + 6 - 1) *
        (⟪dirStep 6 l a φ, dirStep 6 l b ψ⟫ + ⟪dirStep 6 l b φ, dirStep 6 l a ψ⟫) := by
    have h := ladder_split_polar (d := 6) (H := sphericalHarmonic 6) (m := sphereMul 6)
      sphereMul_add sphereMul_smul (fun x hx => sphere_harmonicLadder hx) l a b hφ hψ
    push_cast at h
    exact h
  have h₁ := inner_sphereMul_dirStep (l := l) a b hφ hψ
  have h₂ := inner_sphereMul_dirStep (l := l) b a hφ hψ
  rw [inner_sphereMul_comm] at h₂
  linarith only [hp, congrArg ((2 * (l : ℝ) + 9) * ·) h₁,
    congrArg ((2 * (l : ℝ) + 9) * ·) h₂]

private theorem strong_pair_axis (l : ℕ) (a : 𝔼) (ha : ‖a‖ = 1) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 (l + 1)) (hψ : ψ ∈ sphericalHarmonic 6 (l + 1))
    (hz : dirStep 6 l a φ = 0) :
    (2 * (l : ℝ) + 9) * ⟪sphereMul 6 a φ, sphereMul 6 a ψ⟫ = ⟪φ, ψ⟫ := by
  simpa only [real_inner_self_eq_norm_sq, ha, hz, inner_zero_left, one_pow, one_mul,
    zero_add, mul_zero, add_zero] using strong_pair_ladder l a a hφ hψ

private theorem strong_pair_lower (a b c : 𝔼) (ha : ‖a‖ = 1)
    (hab : ⟪a, b⟫ = (0 : ℝ)) (hac : ⟪a, c⟫ = (0 : ℝ))
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (hz : dirStep 6 1 a φ = 0) (hw : dirStep 6 1 a ψ = 0) :
    121 * ⟪dirStep 6 2 b (sphereMul 6 a φ), dirStep 6 2 c (sphereMul 6 a ψ)⟫ =
      9 * ⟪dirStep 6 1 b φ, dirStep 6 1 c ψ⟫ := by
  obtain ⟨-, hb, h₁⟩ := self_even_strong_lift a b ha hab hφ hz
  obtain ⟨-, -, h₂⟩ := self_even_strong_lift a c ha hac hψ hw
  have h := strong_pair_axis 0 a ha (dirStep_mem 1 b φ) (dirStep_mem 1 c ψ) hb
  norm_num at h
  simp only [h₁, h₂, real_inner_smul_left, real_inner_smul_right]
  linarith only [h]

/-- The last-coordinate lift divides the pairing of the two products by thirteen. -/
theorem self_even_strong_pair (a b c : 𝔼) (ha : ‖a‖ = 1)
    (hab : ⟪a, b⟫ = (0 : ℝ)) (hac : ⟪a, c⟫ = (0 : ℝ))
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (hz : dirStep 6 1 a φ = 0) (hw : dirStep 6 1 a ψ = 0) :
    let M := sphereMul 6
    13 * ⟪M b (M a φ), M c (M a ψ)⟫ = ⟪M b φ, M c ψ⟫ := by
  intro M
  have h₁ := strong_pair_axis 1 a ha hφ hψ hz
  have h₂ := strong_pair_ladder 1 b c hφ hψ
  have h₃ := strong_pair_ladder 2 b c (self_even_strong_lift a b ha hab hφ hz).1
    (self_even_strong_lift a c ha hac hψ hw).1
  norm_num at h₁ h₂ h₃
  unfold M
  linarith only [congrArg (⟪b, c⟫ * ·) h₁, h₂, h₃,
    strong_pair_lower a b c ha hab hac hφ hψ hz hw,
    strong_pair_lower a c b ha hac hab hφ hψ hz hw]

end HarmonicMap
