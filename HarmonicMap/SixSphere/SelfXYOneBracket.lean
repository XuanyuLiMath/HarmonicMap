module

public import HarmonicMap.SixSphere.SelfXYOneTrace
public import HarmonicMap.SixSphere.SelfXYOneDerivative
public import HarmonicMap.SixSphere.SelfXYOneAlgebra
import Mathlib.Tactic.Ring

/-!
# The bracket in the seventh-column error

III.4C.1 of `main.tex`. Identify the last bracket of (XY) with the
angular expression. The factor of the radius in the coordinate
test cancels the transverse derivative's scale.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- The seventh-column bracket at a point in cylinder coordinates. -/
theorem self_xy_one_bracket {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (B L : 𝔽 →ₗᵢ[ℝ] 𝔼) (P : 𝔼 →L[ℝ] 𝔽)
    (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (ht : T (e (Fin.last 6)) = 0) (hl : ∀ y, T (B y) = L y)
    (hp : ∀ x y, ⟪P x, y⟫ = ⟪x, L y⟫) (j : 𝔽)
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) (η : 𝕋) :
    let a := e (Fin.last 6)
    let b := EuclideanSpace.basisFun (Fin 6) ℝ
    let F := fun y => B (r • y) + z • a
    let X := fun y => P (u (F y)) - y
    let V := P (conformalField u a (F η))
    let U := ∑ i, ⟪fderiv ℝ (homExt X) η (b i), b i⟫
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + 0.1 * Z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let dk := fun ξ => 6 - 2 * 0.1 + 24 * 0.1 * Z ξ ^ 2
    let ξ := F η
    let K := 1 + 0.1 * z ^ 2
    let L₀ := 6.25 * r * K - 9.2 - 5.7 * z ^ 2 - 2.7 * (z ^ 2) ^ 2
    let D := (6.8 + 2.7 * z ^ 2) * (1 - z ^ 2)
    let c := 0.8 + 0.3 * z ^ 2
    6.25 * k ξ * ⟪ξ, B j⟫ - ⟪ξ, B j⟫ * (3 * gradInner (homExt u) (homExt v) ξ -
        dk ξ * ⟪u ξ, T ξ⟫) - ⟪u ξ, conformalField v (B j) ξ⟫ =
      L₀ * ⟪(η : 𝔽), j⟫ - K * ⟪X η, j⟫ +
        ⟪(η : 𝔽), j⟫ * (D * ⟪(η : 𝔽), X η⟫ - 3 * K * U) +
        3 * z * c * ⟪(η : 𝔽), j⟫ * ⟪(η : 𝔽), V⟫ := by
  intro a b F X V U Z k v dk ξ K L₀ D c
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hξ : ξ ∈ sphere (0 : 𝔼) 1 :=
    ((self_angular_smooth hu B a h ha r z hr).2 η η.2).1
  have hj : ⟪a, B j⟫ = (0 : ℝ) := (real_inner_comm _ _).trans (h j)
  have hz : Z ξ = z := by
    unfold Z ξ F
    rw [inner_add_left, h, real_inner_smul_left, real_inner_self_eq_norm_sq, ha]
    ring
  have hg : ⟪ξ, B j⟫ = r * ⟪(η : 𝔽), j⟫ := by
    unfold ξ F
    rw [inner_add_left, real_inner_smul_left, hj, LinearIsometry.inner_map_map,
      real_inner_smul_left, mul_zero, add_zero]
  have hk : k ξ = K := by rw [show k ξ = 1 + 0.1 * Z ξ ^ 2 from rfl, hz]
  have hdk : dk ξ = 6 - 2 * 0.1 + 24 * 0.1 * z ^ 2 := by unfold dk; rw [hz]
  have hT : T ξ = r • L η := by
    unfold ξ F
    rw [map_add, hl, map_smul T, ht, smul_zero, add_zero, map_smul]
  have hU : ⟪u ξ, T ξ⟫ = r * (1 + ⟪(η : 𝔽), X η⟫) := by
    rw [hT, real_inner_smul_right, ← hp, real_inner_comm (η : 𝔽)]
    unfold X
    rw [inner_sub_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp η.2, one_pow]
    ring
  have hV : ⟪conformalField u a ξ, T ξ⟫ = r * ⟪(η : 𝔽), V⟫ := by
    rw [hT, real_inner_smul_right, ← hp, real_inner_comm (η : 𝔽)]
  have hpj : ⟪u ξ, T (B j)⟫ = ⟪X η, j⟫ + ⟪(η : 𝔽), j⟫ := by
    unfold X
    rw [hl, ← hp, inner_sub_left, sub_add_cancel]
  obtain ⟨-, h₁, h₂⟩ := self_xy_one_derivative hu a ha T _ hj hξ
  change conformalField v (B j) ξ = k ξ • T (B j) -
    ((1 + 0.3 * Z ξ ^ 2) * ⟪ξ, B j⟫) • T ξ at h₁
  change gradInner (homExt u) (homExt v) ξ =
    k ξ * gradInner (homExt u) (homExt (fun y => T y)) ξ +
      0.2 * Z ξ * ⟪conformalField u a ξ, T ξ⟫ at h₂
  rw [h₁, h₂, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hpj,
    hU, hV, hdk, hk, hz, hg]
  exact self_xy_one_algebra r z _ _ _ _ _ _ hr
    (self_xy_one_trace hu e T B L P hB h ht hl hp r z hr η)

end HarmonicMap
