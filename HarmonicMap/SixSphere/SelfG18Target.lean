module

public import HarmonicMap.Defs.DirStep
public import HarmonicMap.Defs.Link
import HarmonicMap.LinearAlgebra.OrthonormalTrace
import HarmonicMap.Link.ArrayCurrent

/-!
# Target frame identities for (G18)

III.1.26, `main.tex` lines 10158–10212. For each degree the
projection of a target component depends linearly on the chosen
direction. Apply the two orthonormal trace identities to evaluate
the masses and pairings in any target frame.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem g_eighteen_target_map {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (j : ℕ) :
    ∃ T : 𝔼 →L[ℝ] 𝓛, (∀ v : 𝔼, harmonicProj 6 j (fun ξ => ⟪u ξ, v⟫) = T v) ∧
      ∀ i, T (EuclideanSpace.basisFun (Fin 7) ℝ i) = componentClass j u i := by
  let T : 𝔼 →L[ℝ] 𝓛 := ∑ i : Fin 7,
    (EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).smulRight (componentClass j u i)
  have hT (v : 𝔼) : T v = ∑ i, v i • componentClass j u i := by
    simp only [T, sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  refine ⟨T, fun v => (harmonicProj_inner_const j hu.contDiffOn v).trans (hT v).symm, ?_⟩
  intro i
  rw [hT, sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The total squared mass after a common operator is independent of the target frame. -/
theorem self_g_eighteen_target_mass {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (j : ℕ) (A : 𝓛 →L[ℝ] 𝓛) :
    ∑ i, ‖A (harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫))‖ ^ 2 =
      ∑ α, ‖A (componentClass j u α)‖ ^ 2 := by
  obtain ⟨T, hT, hα⟩ := g_eighteen_target_map hu j
  simp_rw [hT]
  simpa only [ContinuousLinearMap.comp_apply, hα] using
    sum_normSq_apply_orthonormalBasis f (EuclideanSpace.basisFun (Fin 7) ℝ) (A ∘L T)

/-- A pairing of two harmonic degrees summed over matched target indices. -/
theorem self_g_eighteen_target_pair {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (j k : ℕ) (A : 𝓛 →L[ℝ] 𝓛) :
    ∑ i, ⟪A (harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)),
      harmonicProj 6 k (fun ξ => ⟪u ξ, f i⟫)⟫ =
      ∑ α, ⟪A (componentClass j u α), componentClass k u α⟫ := by
  obtain ⟨S, hS, hα⟩ := g_eighteen_target_map hu j
  obtain ⟨T, hT, hβ⟩ := g_eighteen_target_map hu k
  simp_rw [hS, hT]
  simpa only [ContinuousLinearMap.comp_apply, hα, hβ] using
    sum_inner_apply_orthonormalBasis f (EuclideanSpace.basisFun (Fin 7) ℝ) (A ∘L S) T

end HarmonicMap
