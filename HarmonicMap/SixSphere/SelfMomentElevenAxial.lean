module

public import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The axial recurrence for a raised linear harmonic on the six-sphere

III.3E.6, `main.tex` lines 13487–13507. Polarize the directional
ladder identity as in the angular chain on the five-sphere.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Stated once for its uses here and in `SelfRotationEigen`. -/
theorem self_moment_eleven_adjoint {m n : ℕ} (a : 𝔼) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 n) (hψ : ψ ∈ sphericalHarmonic 6 m) :
    ⟪dirStep 6 m a φ, ψ⟫ = ⟪φ, dirStep 6 n a ψ⟫ := by
  rw [inner_dirStep_left m a φ hψ, real_inner_comm (dirStep 6 n a ψ) φ,
    inner_dirStep_left n a ψ hφ, ← sphereMul_symm, real_inner_comm]

private theorem moment_eleven_raise (a : 𝔼) (ha : ‖a‖ = 1) (i : ℕ) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 (i + 1)) (hψ : ψ ∈ sphericalHarmonic 6 (i + 1)) :
    (2 * (i : ℝ) + 9) * ⟪dirStep 6 (i + 2) a φ, dirStep 6 (i + 2) a ψ⟫ =
      ⟪φ, ψ⟫ + (2 * (i : ℝ) + 5) * ⟪dirStep 6 i a φ, dirStep 6 i a ψ⟫ := by
  have hn {x : 𝓛} (hx : x ∈ sphericalHarmonic 6 (i + 1)) :
      (2 * (i : ℝ) + 9) * ‖dirStep 6 (i + 2) a x‖ ^ 2 =
        ‖x‖ ^ 2 + (2 * (i : ℝ) + 5) * ‖dirStep 6 i a x‖ ^ 2 := by
    have h := (sphereMul_eq_dirStep_add a hx).2
    rw [ha] at h
    push_cast at h
    linarith only [h]
  have h := hn (Submodule.add_mem _ hφ hψ)
  simp only [map_add, norm_add_sq_real] at h
  linear_combination (1 / 2 : ℝ) * (h - hn hφ - hn hψ)

/-- The second raising step has squared coefficient 16/99 above a mixed quadratic. -/
theorem self_moment_eleven_axial (a : 𝔼) (ha : ‖a‖ = 1) {Y : 𝓛}
    (hY : Y ∈ sphericalHarmonic 6 2)
    (hd : dirStep 6 2 a (dirStep 6 1 a Y) = (1 / 9 : ℝ) • Y) :
    dirStep 6 2 a (dirStep 6 3 a Y) = (16 / 99 : ℝ) • Y := by
  have h (Z : 𝓛) (hZ : Z ∈ sphericalHarmonic 6 2) :
      ⟪dirStep 6 2 a (dirStep 6 3 a Y) - (16 / 99 : ℝ) • Y, Z⟫ = (0 : ℝ) := by
    have hh := moment_eleven_raise a ha 1 hY hZ
    rw [← self_moment_eleven_adjoint a (dirStep_mem 1 a Y) hZ, hd, real_inner_smul_left] at hh
    rw [inner_sub_left, real_inner_smul_left, self_moment_eleven_adjoint a (dirStep_mem 3 a Y) hZ]
    norm_num at hh
    linarith only [hh]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (h _ (Submodule.sub_mem _ (dirStep_mem 2 a _)
    (Submodule.smul_mem _ _ hY))))

/-- The axial multiplier on the angular-one cubic has squared norm 16/99 + 27/143. -/
theorem self_moment_eleven_axial_inner (a : 𝔼) (ha : ‖a‖ = 1) {U V : 𝓛}
    (hu : U ∈ sphericalHarmonic 6 3) (hv : V ∈ sphericalHarmonic 6 3)
    (h : dirStep 6 3 a (dirStep 6 2 a U) = (16 / 99 : ℝ) • U) :
    ⟪sphereMul 6 a U, sphereMul 6 a V⟫ = (16 / 99 + 27 / 143) * ⟪U, V⟫ := by
  have hd : ⟪dirStep 6 2 a U, dirStep 6 2 a V⟫ = 16 / 99 * ⟪U, V⟫ := by
    rw [← self_moment_eleven_adjoint a (dirStep_mem 2 a U) hv, h, real_inner_smul_left]
  have hr := moment_eleven_raise a ha 2 hu hv
  norm_num at hr
  rw [inner_sphereMul_dirStep (l := 2) a a hu hv]
  linarith only [hd, hr]

end HarmonicMap
