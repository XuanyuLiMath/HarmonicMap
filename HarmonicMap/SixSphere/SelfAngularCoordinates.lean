module

public import HarmonicMap.SixSphere.SelfAngularFrame
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Linear coordinates in an angular frame

III.2A.1, `main.tex` lines 10425–10468. The first six coordinates
are given by the adjoint of the angular embedding. Use the same
construction for either matched basis.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Strong and weak coordinates with their exact inverse and norm identity. -/
theorem self_angular_coordinates (e : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let a := e (Fin.last 6)
    ∃ (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (P : 𝔼 →L[ℝ] 𝔽),
      (∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc) ∧
      (∀ y, ⟪B y, a⟫ = (0 : ℝ)) ∧
      (∀ ξ i, P ξ i = ⟪ξ, e i.castSucc⟫) ∧
      (∀ ξ, ξ = B (P ξ) + (⟪ξ, a⟫ : ℝ) • a) ∧
      (∀ y z, P (B y + (z : ℝ) • a) = y) ∧
      (∀ y z, ⟪B y + (z : ℝ) • a, a⟫ = z) ∧
      (∀ ξ, ‖ξ‖ ^ 2 = ‖P ξ‖ ^ 2 + ⟪ξ, a⟫ ^ 2) := by
  intro a
  obtain ⟨B, hB, h, hp⟩ := self_angular_frame e
  let P := B.toContinuousLinearMap.adjoint
  let p := fun ξ : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, e i.castSucc⟫ : ℝ))
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have he (y : 𝔽) (z : ℝ) : P (B y + z • a) = y := by
    refine ext_inner_left ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪B w, B y + z • a⟫ = ⟪w, y⟫
    rw [inner_add_right, B.inner_map_map, real_inner_smul_right, h, mul_zero, add_zero]
  have hq (ξ : 𝔼) : P ξ = p ξ :=
    (congrArg P (hp ξ)).trans (he _ _)
  have hr (ξ : 𝔼) : ξ = B (P ξ) + (⟪ξ, a⟫ : ℝ) • a := by
    rw [hq]
    exact hp ξ
  refine ⟨B, P, hB, h, fun ξ i => ?_, hr, he, fun y z => ?_, fun ξ => ?_⟩
  · rw [hq]
  · rw [inner_add_left, h, real_inner_smul_left, real_inner_self_eq_norm_sq, ha,
      one_pow, mul_one, zero_add]
  · exact (congrArg (fun v : 𝔼 => ‖v‖ ^ 2) (hr ξ)).trans (self_angular_norm B a h ha _ _)

end HarmonicMap
