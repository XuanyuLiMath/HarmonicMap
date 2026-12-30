module

public import HarmonicMap.SixSphere.SelfEvenStrongPair
import HarmonicMap.Analysis.BandOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fourth projection of the radial square on a strong quadratic

III.3C.4, `main.tex` lines 12717–12763. The degree-two part of the
radial square has coefficient 1/11. Removing it from the lifted pairing
gives the signed coefficient −2/143 and the fourth mass 20/1573.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem strong_fourth_lower (a : 𝔼) (ha : ‖a‖ = 1)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hz : dirStep 6 1 a φ = 0) :
    dirStep 6 2 a (sphereMul 6 a φ) = (1 / 11 : ℝ) • φ := by
  have hn {θ : 𝓛} (hθ : θ ∈ sphericalHarmonic 6 2) :
      11 * ‖dirStep 6 3 a θ‖ ^ 2 = ‖θ‖ ^ 2 + 7 * ‖dirStep 6 1 a θ‖ ^ 2 := by
    have h := (sphereMul_eq_dirStep_add (l := 1) a hθ).2
    norm_num [ha] at h
    exact h
  have hp (θ : 𝓛) (hθ : θ ∈ sphericalHarmonic 6 2) :
      ⟪dirStep 6 2 a (sphereMul 6 a φ) - (1 / 11 : ℝ) • φ, θ⟫ = (0 : ℝ) := by
    have h := hn (Submodule.add_mem _ hφ hθ)
    have h₀ := hn hφ
    simp only [map_add, hz, zero_add, norm_zero, norm_add_sq_real] at h h₀
    rw [inner_sub_left, inner_dirStep_left _ _ _ hθ, real_inner_smul_left,
      inner_sphereMul_dirStep (l := 1) a a hφ hθ, hz, inner_zero_left]
    linarith only [h, h₀, hn hθ]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (hp _ (Submodule.sub_mem _ (dirStep_mem _ _ _) (Submodule.smul_mem _ _ hφ))))

private theorem strong_fourth_subtract {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (x y z : E) (ht : 13 * ⟪x, y⟫ = ⟪z, y⟫)
    (hd : x = K.starProjection x + (1 / 11 : ℝ) • z) :
    ⟪K.starProjection x, K.starProjection y⟫ = (-2 / 143) * ⟪z, y⟫ := by
  rw [hd, inner_add_left, real_inner_smul_left] at ht
  rw [inner_starProjection_of_mem (Submodule.starProjection_apply_mem K x)]
  linarith only [ht]

private theorem strong_fourth_norm (a : 𝔼) (ha : ‖a‖ = 1)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hz : dirStep 6 1 a φ = 0)
    (h₃ : sphereMul 6 a φ ∈ sphericalHarmonic 6 3) :
    ‖dirStep 6 4 a (sphereMul 6 a φ)‖ ^ 2 = 20 / 1573 * ‖φ‖ ^ 2 := by
  have hm := (sphereMul_eq_dirStep_add (l := 1) a hφ).2
  have h := (sphereMul_eq_dirStep_add (l := 2) a h₃).2
  rw [strong_fourth_lower a ha hφ hz, norm_smul] at h
  simp only [(sphereMul_eq_dirStep_add (l := 1) a hφ).1, hz, add_zero] at h ⊢
  norm_num [ha, hz] at hm h
  linarith only [h, hm]

/-- The degree-four radial square has a fixed pairing and squared norm on strong quadratics. -/
theorem self_even_strong_fourth (a b c : 𝔼) (ha : ‖a‖ = 1)
    (hab : ⟪a, b⟫ = (0 : ℝ)) (hac : ⟪a, c⟫ = (0 : ℝ))
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (hz : dirStep 6 1 a φ = 0) (hw : dirStep 6 1 a ψ = 0) :
    let M := sphereMul 6
    let P := (sphericalHarmonic 6 4).starProjection
    ⟪P (M a (M a φ)), P (M b (M c ψ))⟫ = (-2 / 143) * ⟪φ, M b (M c ψ)⟫ ∧
      ‖P (M a (M a φ))‖ ^ 2 = 20 / 1573 * ‖φ‖ ^ 2 := by
  intro M P
  have h₃ := (self_even_strong_lift a b ha hab hφ hz).1
  have hl := strong_fourth_lower a ha hφ hz
  constructor
  · have ht : 13 * ⟪M a (M a φ), M b (M c ψ)⟫ = ⟪φ, M b (M c ψ)⟫ := by
      unfold M
      rw [inner_sphereMul_comm, sphereMul_comm a c, ← sphereMul_symm 6 b φ]
      exact self_even_strong_pair a b c ha hab hac hφ hψ hz hw
    have hd : M a (M a φ) = P (M a (M a φ)) + (1 / 11 : ℝ) • φ := by
      have h := (sphereMul_eq_dirStep_add (l := 2) a h₃).1
      rw [hl] at h
      exact h
    exact strong_fourth_subtract (sphericalHarmonic 6 4) _ _ _ ht hd
  · exact strong_fourth_norm a ha hφ hz h₃

end HarmonicMap
