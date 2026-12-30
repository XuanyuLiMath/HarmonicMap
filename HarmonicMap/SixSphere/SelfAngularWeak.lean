module

public import HarmonicMap.SixSphere.SelfAngularCoordinates
public import HarmonicMap.SixSphere.SelfAngularFirst
public import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.Sphere.Moments
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# First moments involving the weak axis

III.2A.1, `main.tex` lines 10467–10500. The two off-diagonal blocks
of the first harmonic vanish in the matched frame. Height reflection
preserves the moment of the odd part of the angular mean.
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

private theorem angular_weak_odd {ν : Measure ℝ}
    (hr : MeasurePreserving (fun z : ℝ => -z) ν ν) (F : ℝ → ℝ)
    (hi : Integrable (fun z => z * F z) ν) (hm : (∫ z, z * F z ∂ν) = 0) :
    (∫ z, z * ((F z - F (-z)) / 2) ∂ν) = 0 := by
  let g := fun z => z * F z
  have hi' : Integrable (fun z => g (-z)) ν := hr.integrable_comp_of_integrable hi
  have hm' : (∫ z, g (-z) ∂ν) = 0 :=
    (hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding g).trans hm
  have he (z : ℝ) : z * ((F z - F (-z)) / 2) = (z * F z + g (-z)) / 2 := by
    unfold g
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_div, integral_add hi hi',
    hm, hm', add_zero, zero_div]

private theorem angular_weak_mean {ν : Measure ℝ} [IsFiniteMeasure ν]
    (i : Fin 6) (p : ℝ → 𝕋 → ℝ)
    (hi : Integrable (fun t : ℝ × 𝕋 => t.1 * p t.1 t.2) (ν.prod σ))
    (hm : (∫ z, ∫ η, z * p z η ∂σ ∂ν) = 0) :
    let F := fun z => ∫ η, p z η - (η : 𝔽) i ∂σ
    Integrable (fun z => z * F z) ν ∧ (∫ z, z * F z ∂ν) = 0 := by
  intro F
  have hc : Integrable (fun η : 𝕋 => (η : 𝔽) i) σ :=
    integrable_sphere_of_continuous 5 _ ((EuclideanSpace.proj i).continuous.comp
      continuous_subtype_val)
  have h₀ : (∫ η : 𝕋, (η : 𝔽) i ∂σ) = 0 :=
    sphere_integral_eq_zero_of_odd (d := 5) (f := fun x => x i) fun _ => rfl
  have he : (fun z => z * F z) =ᵐ[ν] fun z => ∫ η, z * p z η ∂σ := by
    filter_upwards [hi.prod_right_ae] with z hz
    unfold F
    rw [← integral_const_mul]
    simp only [mul_sub]
    rw [integral_sub hz (hc.const_mul z), integral_const_mul z (fun η : 𝕋 => (η : 𝔽) i),
      h₀, mul_zero, sub_zero]
  exact ⟨hi.integral_prod_left.congr he.symm, (integral_congr_ae he).trans hm⟩

/-- The weak coefficient and both mixed moments of the matched angular decomposition. -/
theorem self_angular_weak {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let y := fun z η => (⟪u (X z η), f (Fin.last 6)⟫ : ℝ)
    let b := fun z (η : 𝕋) (i : Fin 6) => ⟪u (X z η), f i.castSucc⟫ - (η : 𝔽) i
    let F := fun z i => ∫ η, b z η i ∂σ
    let y₁ := fun z (i : Fin 6) => (6 : ℝ) * ∫ η, y z η * (η : 𝔽) i ∂σ
    (∀ i, (∫ z, z * ((F z i - F (-z) i) / 2) ∂ν) = 0 ∧
      (∫ z, r z * y₁ z i ∂ν) = 0) ∧
      (∫ z, ∫ η, z * y z η ∂σ ∂ν) = α (Fin.last 6) / 7 := by
  intro B a ν r X y b F y₁
  obtain ⟨B', P, hB, h, hc, hp, hi, hz, -⟩ := self_angular_coordinates e
  have he : ⇑B' = B := funext hB
  obtain ⟨h₁, h₂⟩ := self_angular_first hu hA B' P h hc hp hi hz
  rw [he] at h₁ h₂
  refine ⟨fun i => ⟨?_, ?_⟩, (h₂ (Fin.last 6)).trans (ite_eq_left rfl)⟩
  · let p := fun z η => (⟪u (X z η), f i.castSucc⟫ : ℝ)
    let g := fun ξ : 𝔼 => (⟪ξ, a⟫ * ⟪u ξ, f i.castSucc⟫ : ℝ)
    have hu' : Continuous fun ξ : 𝕊 => u ξ :=
      continuous_sphere_restrict hu.contDiffOn.continuousOn
    have ig : Integrable (fun ξ : 𝕊 => g ξ) μ :=
      integrable_sphere_of_continuous 6 _
        ((continuous_subtype_val.inner continuous_const).mul (hu'.inner continuous_const))
    have ht := (self_angular_fubini B' a h (e.norm_eq_one _) P hp g ig).1
    rw [he] at ht hz
    have it : Integrable (fun t : ℝ × 𝕋 => t.1 * p t.1 t.2) (ν.prod σ) := by
      refine ht.congr (Filter.Eventually.of_forall fun t => ?_)
      change g (X t.1 t.2) = t.1 * p t.1 t.2
      have hX : ⟪X t.1 t.2, a⟫ = t.1 := hz _ _
      unfold g
      rw [hX]
    have hm : (∫ z, ∫ η, z * p z η ∂σ ∂ν) = 0 :=
      (h₂ i.castSucc).trans (ite_eq_right (Fin.castSucc_ne_last i).symm)
    obtain ⟨hiF, hF⟩ := angular_weak_mean i p it hm
    exact angular_weak_odd (self_angular_reflect a) (fun z => F z i) hiF hF
  · have hm : (∫ z, ∫ η : 𝕋, r z * (η : 𝔽) i * y z η ∂σ ∂ν) = 0 :=
      (h₁ i (Fin.last 6)).trans (ite_eq_right (Fin.castSucc_ne_last i))
    have hy (z : ℝ) : r z * y₁ z i = 6 * ∫ η : 𝕋, r z * (η : 𝔽) i * y z η ∂σ := by
      unfold y₁
      rw [mul_left_comm, ← integral_const_mul]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun η => by ring)
    rw [integral_congr_ae (Filter.Eventually.of_forall hy), integral_const_mul, hm, mul_zero]

end HarmonicMap
