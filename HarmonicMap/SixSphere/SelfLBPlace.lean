module

public import HarmonicMap.SixSphere.SelfPairHTTwo
import HarmonicMap.SixSphere.SelfModeAdd

/-!
# Derivative placement for the linear and quadratic interaction

III.6A.5 of `main.tex`, (6A.2). Use the left placement on the constant
part of the linear field and the right placement on its remainder.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "σ" => sphereMeasure 𝔽
local notation "𝓑" => (Fin 6 → Lp ℝ 2 σ)

private theorem lb_right_sub (t : ℝ) (J M d D P : 𝔽) (x x₀ y Y : 𝓑) :
    selfPairRight 1 t 0 J M d D P (x - x₀) y Y =
      selfPairRight 1 t 0 J M d D P x y Y - selfPairRight 1 t 0 J M d D P x₀ y Y := by
  have h (u v : 𝓑) : selfPairRight 1 t 0 J M d D P (u + v) y Y =
      selfPairRight 1 t 0 J M d D P u y Y + selfPairRight 1 t 0 J M d D P v y Y := by
    simp only [selfPairRight, self_mode_add_left, mul_add, add_sub_add_comm]
  rw [eq_sub_iff_add_eq, ← h, sub_add_cancel]

/-- Split off a fixed linear field before transferring the derivative to degree two. -/
theorem self_lb_place (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {J M : ℝ → 𝔽} {x y X Y : ℝ → 𝓑}
    (hJ : ContinuousOn J (Icc (-1) 1)) (hM : ContinuousOn M (Icc (-1) 1))
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (hX : ContinuousOn X (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t)
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t) (x₀ : 𝓑) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let d := selfPairDOne b v
    let D := selfPairD b v
    let P := selfPairP b v
    let F := fun t => selfPairRaw 1 t (J t) (M t) (d t) (D t) (P t) (x t) (y t) (X t) (Y t)
    let L := fun t => selfPairLeft 1 t 0 (J t) (M t) (d t) (D t) (P t) x₀ (y t) 0
    let R := fun t => selfPairRight 1 t 0 (J t) (M t) (d t) (D t) (P t) (x t - x₀) (y t) (Y t)
    Integrable F ν ∧ Integrable L ν ∧ Integrable R ν ∧
      (∫ t, F t ∂ν) = (∫ t, L t ∂ν) + ∫ t, R t ∂ν := by
  intro ν d D P F L R
  let G := fun t => selfPairRight 1 t 0 (J t) (M t) (d t) (D t) (P t) (x t) (y t) (Y t)
  let H := fun t => selfPairRight 1 t 0 (J t) (M t) (d t) (D t) (P t) x₀ (y t) (Y t)
  obtain ⟨iF, -, iG, -, -, hG, -⟩ := self_pair_ht_two a ha 1 0 b v hJ hM hx hy hX hY hdx hdy
  have h₀ (t : ℝ) (_ : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun _ : ℝ => x₀) ((1 - t ^ 2)⁻¹ • (0 : 𝓑)) t := by
    rw [smul_zero]
    exact hasDerivAt_const t x₀
  obtain ⟨-, iL, iH, -, hL, hH, -⟩ := self_pair_ht_two a ha 1 0 b v
    (x := fun _ => x₀) (X := fun _ => 0) hJ hM continuousOn_const hy continuousOn_const hY h₀ hdy
  have hr : R = fun t => G t - H t := funext fun t => lb_right_sub t _ _ _ _ _ _ _ _ _
  rw [hr]
  refine ⟨iF, iL, iG.sub iH, ?_⟩
  have he : (∫ t, H t ∂ν) = ∫ t, L t ∂ν := hH.trans hL.symm
  have hf : (∫ t, G t ∂ν) = ∫ t, F t ∂ν := hG
  rw [integral_sub (show Integrable G ν from iG) (show Integrable H ν from iH),
    he, hf, add_comm, sub_add_cancel]

end HarmonicMap
