module

public import HarmonicMap.Sphere.DirStep
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The complement of the angular kernel is raised

III.3B.3, `main.tex` lines 12261–12370 and 16872–16878. Inside one
round degree, lowering is adjoint to raising. Project first onto the
finite-dimensional raising image to identify the complementary projection.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Subtracting the projection onto the lowering kernel leaves a raised harmonic. -/
theorem self_odd_raised (a : 𝔼) {j : ℕ} {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 (j + 1)) :
    let J := sphericalHarmonic 6 (j + 1) ⊓ LinearMap.ker (dirStep 6 j a).toLinearMap
    ∃ ψ ∈ sphericalHarmonic 6 j, φ - J.starProjection φ = dirStep 6 (j + 1) a ψ := by
  intro J
  have hadj {x y : 𝓛} (hx : x ∈ sphericalHarmonic 6 j)
      (hy : y ∈ sphericalHarmonic 6 (j + 1)) :
      ⟪dirStep 6 (j + 1) a x, y⟫ = ⟪dirStep 6 j a y, x⟫ := by
    rw [inner_dirStep_left _ _ _ hy, ← sphereMul_symm, real_inner_comm,
      ← inner_dirStep_left _ _ _ hx]
  let K := (sphericalHarmonic 6 j).map (dirStep 6 (j + 1) a).toLinearMap
  obtain ⟨w, hw, ho⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := K) φ
  obtain ⟨ψ, hψ, he⟩ := Submodule.mem_map.mp hw
  change dirStep 6 (j + 1) a ψ = w at he
  subst w
  let z := φ - dirStep 6 (j + 1) a ψ
  have hz : z ∈ sphericalHarmonic 6 (j + 1) := Submodule.sub_mem _ hφ (dirStep_mem _ _ _)
  have hker : dirStep 6 j a z = 0 := by
    have hq := dirStep_mem j a z
    have hm : dirStep 6 (j + 1) a (dirStep 6 j a z) ∈ K :=
      Submodule.mem_map.mpr ⟨_, hq, rfl⟩
    have hzero : ⟪dirStep 6 (j + 1) a (dirStep 6 j a z), z⟫ = (0 : ℝ) :=
      (Submodule.mem_orthogonal K _).mp ho _ hm
    rw [hadj hq hz] at hzero
    exact inner_self_eq_zero.mp hzero
  have hsub : φ - z = dirStep 6 (j + 1) a ψ := sub_sub_cancel _ _
  have hproj : J.starProjection φ = z := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨hz, hker⟩ fun y hy => ?_
    have hy₀ : dirStep 6 j a y = 0 := hy.2
    rw [hsub, hadj hψ hy.1, hy₀, inner_zero_left]
  exact ⟨ψ, hψ, hproj.symm ▸ hsub⟩

end HarmonicMap
