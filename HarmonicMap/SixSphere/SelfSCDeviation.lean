module

public import HarmonicMap.SixSphere.SelfAWCoordinates
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.Sphere.Isometry
import HarmonicMap.Sphere.Measure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Angular moments of the displacement

III.5C.3 of `main.tex`. Subtracting the angular unit vector preserves
the mean and the first moment of the radial component.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem sc_displacement_integral (p : 𝕋 → 𝔽) (cp : Continuous p) :
    (∫ η, p η - (η : 𝔽) ∂σ) = ∫ η, p η ∂σ := by
  have iη : Integrable (fun η : 𝕋 => (η : 𝔽)) σ :=
    integrable_sphere_of_continuous 5 _ continuous_subtype_val
  have hη : (∫ η : 𝕋, (η : 𝔽) ∂σ) = 0 :=
    sphere_integral_eq_zero_of_odd' (d := 5) (f := fun x => x) fun _ => rfl
  rw [integral_sub (integrable_sphere_of_continuous 5 _ cp) iη, hη, sub_zero]

/-- The two displacement moments in the strong frame at each height. -/
theorem self_sc_deviation {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let s := fun t : ℝ => 1 - t ^ 2
    let X := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (s t) • (η : 𝔽)) + t • a
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let L := fun t (i : Fin 6) => ∫ η, (⟪u (X t η), f i.castSucc⟫ : ℝ) ∂σ
    let V := fun t => WithLp.toLp 2 (L t)
    let G := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (u (X t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let Q := fun t (η : 𝕋) => J (u (X t η)) - (η : 𝔽)
    ∀ t ∈ Icc (-1 : ℝ) 1, (∫ η, Q t η ∂σ) = V t ∧
      (∫ η : 𝕋, (⟪(η : 𝔽), Q t η⟫ : ℝ) • (η : 𝔽) ∂σ) = G t := by
  intro B a s X J L V G Q t ht
  let p := fun z η => J (u (X z η))
  have cp : Continuous (p t) :=
    self_aw_slice (g := p) (self_aw_coordinates hu e f).2 ht
  constructor
  · refine (sc_displacement_integral (p t) cp).trans ?_
    have hi : Integrable (p t) σ := integrable_sphere_of_continuous 5 _ cp
    ext i
    rw [eval_integral_piLp hi.eval_piLp]
  · let q := fun η : 𝕋 => (⟪(η : 𝔽), p t η⟫ : ℝ) • (η : 𝔽)
    have cq : Continuous q :=
      (continuous_subtype_val.inner (𝕜 := ℝ) cp).smul continuous_subtype_val
    refine Eq.trans ?_ (sc_displacement_integral q cq)
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    have hn : ‖(η : 𝔽)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using η.2
    change (⟪(η : 𝔽), p t η - (η : 𝔽)⟫ : ℝ) • (η : 𝔽) = q η - (η : 𝔽)
    unfold q
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hn, one_pow, sub_smul, one_smul]

end HarmonicMap
