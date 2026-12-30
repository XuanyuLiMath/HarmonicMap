module

public import HarmonicMap.SixSphere.SelfAngularFirst
public import HarmonicMap.SixSphere.SelfAngularEntry
import HarmonicMap.SixSphere.SelfRadialReference

/-!
# Displacement moments in matched coordinates

III.2A.1, `main.tex` lines 10468–10499. Evaluate the matrix of
weighted first moments relative to the comparison map. The two
different frames remain fixed in all the entries.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The first moment matrix of the strong displacement, integrated against r. -/
theorem self_angular_input {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (P : 𝔼 →L[ℝ] 𝔽)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (hc : ∀ ξ i, P ξ i = ⟪ξ, e i.castSucc⟫)
    (hp : ∀ ξ, ξ = B (P ξ) + (⟪ξ, e (Fin.last 6)⟫ : ℝ) • e (Fin.last 6))
    (hi : ∀ y z, P (B y + (z : ℝ) • e (Fin.last 6)) = y)
    (hz : ∀ y z, ⟪B y + (z : ℝ) • e (Fin.last 6), e (Fin.last 6)⟫ = z) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let F := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let p := fun (z : ℝ) (η : 𝕋) (i : Fin 6) => (⟪u (F z η), f i.castSucc⟫ : ℝ)
    let M := fun z (i j : Fin 6) => (6 : ℝ) * ∫ η, (p z η i - (η : 𝔽) i) * (η : 𝔽) j ∂σ
    ∀ (i j : Fin 6), Integrable (fun z => r z * M z i j) ν ∧
      (∫ z, r z * M z i j ∂ν) =
        if i = j then 6 * α i.castSucc / 7 - 75 * Real.pi / 256 else 0 := by
  intro a ν r F p M i j
  let Z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cz : Continuous Z := continuous_subtype_val.inner continuous_const
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have ir : Integrable r ν :=
    (integrable_map_measure cr.aestronglyMeasurable cz.aemeasurable).mpr
      (integrable_sphere_of_continuous 6 _ (cr.comp cz))
  have hr : (∫ z, r z ∂ν) = 75 * Real.pi / 256 :=
    (integral_map cz.aemeasurable cr.aestronglyMeasurable).trans (self_radial_reference a ha)
  have h₁ := (self_angular_first hu hA B P h hc hp hi hz).1 j i.castSucc
  have hm : (∫ z, ∫ η : 𝕋, r z * (η : 𝔽) j * p z η i ∂σ ∂ν) =
      if i = j then α i.castSucc / 7 else 0 := by
    refine h₁.trans ?_
    simp only [Fin.castSucc_inj, eq_comm]
  have hu' : Continuous fun ξ : 𝕊 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  let g := fun ξ : 𝔼 => (⟪ξ, e j.castSucc⟫ * ⟪u ξ, f i.castSucc⟫ : ℝ)
  have ig : Integrable (fun ξ : 𝕊 => g ξ) μ :=
    integrable_sphere_of_continuous 6 _
      ((continuous_subtype_val.inner continuous_const).mul (hu'.inner continuous_const))
  have hi' := (self_angular_fubini B a h ha P hp g ig).1
  have ht : Integrable (fun t : ℝ × 𝕋 => r t.1 * (t.2 : 𝔽) j * p t.1 t.2 i)
      (ν.prod σ) := by
    refine hi'.congr (Filter.Eventually.of_forall fun t => ?_)
    change g (F t.1 t.2) = r t.1 * (t.2 : 𝔽) j * p t.1 t.2 i
    have hv : ⟪F t.1 t.2, e j.castSucc⟫ = r t.1 * (t.2 : 𝔽) j := by
      rw [← hc]
      unfold F a
      rw [hi]
      rfl
    unfold g
    rw [hv]
  have H := self_angular_entry ν r ir i j (fun z η => p z η i) (α i.castSucc) ht hm
  dsimp only at H
  rw [hr] at H
  exact H

end HarmonicMap
