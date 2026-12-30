module

public import HarmonicMap.SixSphere.SelfXYOneCost
public import HarmonicMap.SixSphere.SelfXYOneContinuous
public import HarmonicMap.SixSphere.SelfXYOneDensity
public import HarmonicMap.SixSphere.SelfXYCylinder
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# Both spherical norms of the bracket in the matched frame

III.4C.1 of `main.tex`. Apply the cap and cylinder estimates
to the two angular bounds, with the same singular frame for
the weak direction and the energy identity.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The norm bound 6.43 and the angular mean bound 2.21 in (XY1). -/
theorem self_xy_one_norms {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (T : 𝔼 →L[ℝ] 𝔼) (ht : T (e (Fin.last 6)) = 0)
    (hT : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (p : 𝔼 → 𝔽)
    (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, e (Fin.last 6)⟫ : ℝ) • e (Fin.last 6)) (j : 𝔽) :
    let a := e (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + 0.1 * Z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    let dk := fun ξ => 6 - 2 * 0.1 + 24 * 0.1 * Z ξ ^ 2
    let W := fun ξ => 6.25 * k ξ * ⟪ξ, B j⟫ - ⟪ξ, B j⟫ *
      (3 * gradInner (homExt u) (homExt v) ξ - dk ξ * ⟪u ξ, T ξ⟫) -
        ⟪u ξ, conformalField v (B j) ξ⟫
    let ν := (μ).map (fun ξ : 𝕊 => Z ξ)
    let F := fun (z : ℝ) (y : 𝔽) => B (Real.sqrt (1 - z ^ 2) • y) + z • a
    let ε := 75 * Real.pi / 256 - (∑ i : Fin 6, α i.castSucc) / 7
    ε < 0.01865 → linkEnergy u - 6 < 0.388 →
    (∫ ξ : 𝕊, W ξ ^ 2 ∂μ) ≤ 6.43 ^ 2 * ‖j‖ ^ 2 ∧
      (∫ z, (∫ η : 𝕋, W (F z η) ∂σ) ^ 2 ∂ν) ≤ 2.21 ^ 2 * ‖j‖ ^ 2 := by
  intro a Z k v dk W ν F ε he hE
  obtain ⟨L, P, hL, h', -, hP, hi, -, hn⟩ := self_angular_coordinates f
  have hl (y : 𝔽) : T (B y) = L y := by
    simp only [hB, hL, map_sum, map_smul, hT]
  have hpi (y : 𝔽) : P (L y) = y := by simpa only [zero_smul, add_zero] using hi y 0
  have hpn (ξ : 𝔼) : ‖P ξ‖ ≤ ‖ξ‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hn]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hpl (x : 𝔼) (y : 𝔽) : ⟪P x, y⟫ = ⟪x, L y⟫ := by
    conv_rhs => rw [hP x]
    rw [inner_add_left, LinearIsometry.inner_map_map, real_inner_smul_left,
      real_inner_comm (L y), h', mul_zero, add_zero]
  let X := fun z y => u (F z y) - L y
  let N := fun z => ∫ η : 𝕋, ‖X z η‖ ^ 2 ∂σ
  let D := fun z => ∫ η : 𝕋, gradNormSq (homExt (X z)) η ∂σ
  let G := fun ξ => ‖conformalField u a ξ‖ ^ 2
  have hc := self_xy_cylinder hu hharm hA he hE
  rw [← show ⇑B = fun y => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc from funext hB,
    ← show ⇑L = fun y => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc from funext hL] at hc
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨cw, cg⟩ := self_xy_one_continuous hu a ha T (B j)
  refine self_xy_one_density B a h ha p hp W G cw cg ‖j‖ N D hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.2 ?_
  filter_upwards [(self_angular_poles a ha).1] with z hz
  exact self_xy_one_cost hu e T B L P hB h ht hl hpl hpi hpn j (Real.sqrt (1 - z ^ 2)) z
    (by rw [Real.sq_sqrt hz.le, sub_add_cancel])

end HarmonicMap
