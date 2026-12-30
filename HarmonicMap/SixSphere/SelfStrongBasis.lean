module

public import HarmonicMap.SixSphere.SelfAngularCoordinates

/-!
# Explicit coordinates and their adjoint

III.2B.3, `main.tex` lines 11090–11178. Use a single isometry
for the strong embedding and its adjoint for the coordinate map.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The adjoint of the strong embedding has precisely the first six components. -/
theorem self_strong_basis (f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let a := f (Fin.last 6)
    let P := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
    ∃ C : 𝔽 →ₗᵢ[ℝ] 𝔼, (∀ w, C w = ∑ i : Fin 6, (w i : ℝ) • f i.castSucc) ∧
      (∀ w, ⟪C w, a⟫ = (0 : ℝ)) ∧ ⇑C.toContinuousLinearMap.adjoint = P := by
  intro a P
  obtain ⟨C, hC, h, hp⟩ := self_angular_frame f
  refine ⟨C, hC, h, ?_⟩
  funext x
  refine ext_inner_left ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪C w, x⟫ = ⟪w, P x⟫
  calc
    _ = ⟪C w, C (P x) + (⟪x, a⟫ : ℝ) • a⟫ :=
      congrArg (fun v => (⟪C w, v⟫ : ℝ)) (hp x)
    _ = _ := by
      rw [inner_add_right, C.inner_map_map, real_inner_smul_right, h, mul_zero, add_zero]

end HarmonicMap
