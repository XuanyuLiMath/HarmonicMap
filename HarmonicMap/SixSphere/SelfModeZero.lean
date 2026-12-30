module

public import HarmonicMap.SixSphere.SelfModeProjection
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.NormNum

/-!
# The degree-zero angular array

III.2C.1, `main.tex` lines 11214–11248. The degree-zero vector
mode is entirely raising. Its degree-one scalar contraction
determines every component.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Undoing contraction on a constant array requires the factor six. -/
theorem self_mode_zero {b : Fin 6 → 𝓛} (hb : ∀ a, b a ∈ sphericalHarmonic 5 0) :
    let p := ∑ a, degreeStep 5 1 a (b a)
    p ∈ sphericalHarmonic 5 1 ∧
      (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (b a)) = p ∧
      (∀ a, (6 : ℝ) • degreeStep 5 0 a p = b a) ∧
      (∑ a, ‖b a‖ ^ 2) = 6 * ‖p‖ ^ 2 := by
  intro p
  let e := EuclideanSpace.basisFun (Fin 6) ℝ
  have hp : p ∈ sphericalHarmonic 5 1 :=
    Submodule.sum_mem _ fun a _ => degreeStep_mem 1 a (b a)
  have he : (∑ a, sphereMul 5 (EuclideanSpace.single a 1) (b a)) = p := by
    refine sum_congr rfl fun a _ => ?_
    rw [← dirStep_single]
    exact (sphereMul_zero_dirStep _ (e a) (hb a) (hb a)).1
  have hpair (a : Fin 6) (ψ : 𝓛) (hψ : ψ ∈ sphericalHarmonic 5 0) :
      ⟪(6 : ℝ) • degreeStep 5 0 a p, ψ⟫ = ⟪b a, ψ⟫ := by
    rw [real_inner_smul_left, inner_degreeStep_left a p hψ, ← he, sum_inner, mul_sum]
    have hterm (k : Fin 6) :
        6 * ⟪sphereMul 5 (EuclideanSpace.single k 1) (b k),
            sphereMul 5 (EuclideanSpace.single a 1) ψ⟫ =
          if k = a then ⟪b k, ψ⟫ else 0 := by
      have h := (sphereMul_zero_dirStep (e k) (e a) (hb k) hψ).2
      rw [e.inner_eq_ite] at h
      norm_num [e, EuclideanSpace.basisFun_apply, ite_mul] at h
      exact h
    simp_rw [hterm]
    simp
  have ht (a : Fin 6) : (6 : ℝ) • degreeStep 5 0 a p = b a := by
    let z := (6 : ℝ) • degreeStep 5 0 a p - b a
    have hz : z ∈ sphericalHarmonic 5 0 := Submodule.sub_mem _
      (Submodule.smul_mem _ _ (degreeStep_mem 0 a p)) (hb a)
    have hzz : ⟪z, z⟫ = (0 : ℝ) := by
      change ⟪(6 : ℝ) • degreeStep 5 0 a p - b a, z⟫ = 0
      rw [inner_sub_left, hpair a z hz, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzz)
  refine ⟨hp, he, ht, ?_⟩
  have h : ∑ a, ⟪(6 : ℝ) • degreeStep 5 0 a p, b a⟫ = 6 * ‖p‖ ^ 2 := by
    simp_rw [real_inner_smul_left, ← mul_sum, self_mode_adjoint hb, he,
      real_inner_self_eq_norm_sq]
  simpa only [ht, real_inner_self_eq_norm_sq] using h

end HarmonicMap
