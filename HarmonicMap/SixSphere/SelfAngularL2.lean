module

public import HarmonicMap.Defs.SelfAngularL2
public import HarmonicMap.SixSphere.SelfAKLowerPair
import HarmonicMap.Sphere.ParityParts
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Linear operations on angular fields

III.5A.1 of `main.tex`. A continuous family in angular L² can be projected, added
and scaled even when its representatives vary on null sets.
-/

open MeasureTheory Metric Matrix Finset Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓛" => Lp ℝ 2 σ

/-- Angular L² continuity is preserved by addition. -/
theorem self_angular_l2_add {F G : ℝ → 𝕋 → 𝔽} (hf : IsAngularL2Family F)
    (hg : IsAngularL2Family G) :
    IsAngularL2Family (fun t η => F t η + G t η) := by
  intro i
  obtain ⟨f, cf, ef⟩ := hf i
  obtain ⟨g, cg, eg⟩ := hg i
  refine ⟨fun t => f t + g t, cf.add cg, fun t ht => ?_⟩
  filter_upwards [Lp.coeFn_add (f t) (g t), ef t ht, eg t ht] with η h e d
  change _ = F t η i + G t η i
  rw [h, Pi.add_apply, e, d]

/-- Angular L² continuity is preserved by subtraction. -/
theorem self_angular_l2_sub {F G : ℝ → 𝕋 → 𝔽} (hf : IsAngularL2Family F)
    (hg : IsAngularL2Family G) :
    IsAngularL2Family (fun t η => F t η - G t η) := by
  intro i
  obtain ⟨f, cf, ef⟩ := hf i
  obtain ⟨g, cg, eg⟩ := hg i
  refine ⟨fun t => f t - g t, cf.sub cg, fun t ht => ?_⟩
  filter_upwards [Lp.coeFn_sub (f t) (g t), ef t ht, eg t ht] with η h e d
  change _ = F t η i - G t η i
  rw [h, Pi.sub_apply, e, d]

/-- A continuous scalar weight can be applied to the vector field. -/
theorem self_angular_l2_smul {F : ℝ → 𝕋 → 𝔽} {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc (-1) 1)) (hf : IsAngularL2Family F) :
    IsAngularL2Family (fun t η => c t • F t η) := by
  intro i
  obtain ⟨f, cf, ef⟩ := hf i
  refine ⟨fun t => c t • f t, hc.smul cf, fun t ht => ?_⟩
  filter_upwards [Lp.coeFn_smul (c t) (f t), ef t ht] with η h e
  change _ = c t • F t η i
  rw [h, Pi.smul_apply, e]

/-- Continuity passes to the componentwise spherical projection. -/
theorem self_angular_l2_projection {F : ℝ → 𝔽 → 𝔽}
    (hf : IsAngularL2Family (fun t η => F t η)) (n : ℕ) :
    ContinuousOn (fun t i => harmonicProj 5 n (fun η : 𝕋 => F t η i)) (Icc (-1) 1) ∧
      IsAngularL2Family (fun t => degreePart 5 n (F t)) := by
  have h : ContinuousOn (fun t i => harmonicProj 5 n (fun η : 𝕋 => F t η i)) (Icc (-1) 1) := by
    refine continuousOn_pi.mpr fun i => ?_
    obtain ⟨f, cf, ef⟩ := hf i
    refine ((sphericalHarmonic 5 n).starProjection.continuous.comp_continuousOn cf).congr
      (fun t ht => ?_)
    exact harmonicProj_of_ae_eq (ef t ht).symm
  exact ⟨h, fun i => ⟨_, continuousOn_pi.mp h i, fun _ _ => Filter.EventuallyEq.rfl⟩⟩

end HarmonicMap
