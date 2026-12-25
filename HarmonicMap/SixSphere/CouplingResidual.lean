module

public import HarmonicMap.SixSphere.CouplingScalar
public import HarmonicMap.Sphere.ParityParts
public import HarmonicMap.Sphere.ProjectionParity

/-!
# The harmonic components of `z_o - v` and `p - ū`

`main.tex` lines 3307–3331. The component of degree three of `z_o - v` and the component of degree
two of `p - ū` are those of `u`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

/-- The adjoint representation of a coordinate of the first harmonic. -/
private theorem firstHarmonic_coord (u : 𝔼 6 → 𝔼 k) (α : Fin (k + 1)) (ξ : 𝔼 6) :
    firstHarmonic u ξ α
      = ⟪ξ, (ContinuousLinearMap.adjoint (firstHarmonic u)) (EuclideanSpace.single α 1)⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_right]; simp

/-- The degree-three harmonic component of `z_α - v_α` equals that of `u_α`. -/
theorem harmonicComponentSq_oddResidual (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    harmonicComponentSq 6 3 (fun ξ => oddPart u ξ α - firstHarmonic u ξ α)
      = harmonicComponentSq 6 3 (fun ξ => u ξ α) := by
  have hWeq : (fun ξ : 𝔼 6 => oddPart u ξ α - firstHarmonic u ξ α)
      = fun ξ => (fun ξ => oddPart u ξ α) ξ - 0
        - ⟪ξ, (ContinuousLinearMap.adjoint (firstHarmonic u)) (EuclideanSpace.single α 1)⟫ := by
    funext ξ; rw [firstHarmonic_coord u α ξ]; ring
  have hoddeq : (fun ξ : 𝔼 6 => oddPart u ξ α) = fun ξ => 1 / 2 * (u ξ α - u (-ξ) α) := by
    funext ξ; simp only [oddPart, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [hWeq, harmonicComponentSq_sub_const_sub_linear (show 2 ≤ 3 by norm_num)
      (contDiffOn_homExt_oddPart_coord hu α) 0 _, hoddeq,
    harmonicComponentSq_oddPart (contDiffOn_homExt_coord hu α) 3]
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

/-- The degree-two harmonic component of `p_α - ū_α` equals that of `u_α`. -/
theorem harmonicComponentSq_evenResidual (hu : IsSmoothLink 6 k u) (α : Fin (k + 1)) :
    harmonicComponentSq 6 2 (fun ξ => evenPart u ξ α - sphereAverage u α)
      = harmonicComponentSq 6 2 (fun ξ => u ξ α) := by
  have hPeq : (fun ξ : 𝔼 6 => evenPart u ξ α - sphereAverage u α)
      = fun ξ => (fun ξ => evenPart u ξ α) ξ - sphereAverage u α - ⟪ξ, (0 : 𝔼 6)⟫ := by
    funext ξ; rw [inner_zero_right, sub_zero]
  have heveneq : (fun ξ : 𝔼 6 => evenPart u ξ α) = fun ξ => 1 / 2 * (u ξ α + u (-ξ) α) := by
    funext ξ; simp only [evenPart, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [hPeq, harmonicComponentSq_sub_const_sub_linear (show 2 ≤ 2 by norm_num)
      (contDiffOn_homExt_evenPart_coord hu α) (sphereAverage u α) _, heveneq,
    harmonicComponentSq_evenPart (contDiffOn_homExt_coord hu α) 2]
  split_ifs with h
  · rfl
  · exact absurd (by decide) h

end HarmonicMap
