module

public import HarmonicMap.SixSphere.SelfModeRaising
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Contraction of the lowering mode on the angular sphere

III.2C.1, `main.tex` lines 11214–11248. Multiplication by the
coordinate vector splits into the two neighboring degrees.
The two contractions add up to the original scalar harmonic.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The contraction factor is v² for vector degree i + 1, including constant input. -/
theorem self_mode_lowering (i : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 i) :
    (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (degreeStep 5 (i + 1) a φ)) =
      (((i : ℝ) + 4) / (2 * i + 4)) • φ := by
  cases i with
  | zero =>
    have he (a : Fin 6) : degreeStep 5 1 a φ = sphereMul 5 (EuclideanSpace.single a 1) φ := by
      rw [← dirStep_single]
      exact (sphereMul_zero_dirStep _ (EuclideanSpace.single a 1) hφ hφ).1.symm
    simp_rw [he]
    rw [sum_sphereMul_sphereMul]
    norm_num
  | succ i =>
    have he (a : Fin 6) : degreeStep 5 (i + 2) a φ + degreeStep 5 i a φ =
        sphereMul 5 (EuclideanSpace.single a 1) φ := by
      simpa only [dirStep_single] using
        (sphereMul_eq_dirStep_add (l := i) (EuclideanSpace.single a 1) hφ).1.symm
    have h :
        (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (degreeStep 5 (i + 2) a φ)) +
        (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (degreeStep 5 i a φ)) = φ := by
      rw [← sum_add_distrib]
      simp_rw [← map_add, he]
      exact sum_sphereMul_sphereMul φ
    rw [self_mode_raising i hφ] at h
    rw [eq_sub_of_add_eq h]
    have hc : ((i.succ : ℝ) + 4) / (2 * i.succ + 4) = 1 - ((i : ℝ) + 1) / (2 * i + 6) := by
      push_cast
      field_simp
      ring
    rw [hc, sub_smul, one_smul]

end HarmonicMap
