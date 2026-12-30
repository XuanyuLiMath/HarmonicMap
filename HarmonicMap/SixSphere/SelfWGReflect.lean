module

public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

/-!
# Integration of the paired first harmonic estimate

III.4G.1–3 of `main.tex`, (WH13) and (FI27). Reflection preserves
the signed height distribution, so averaging the interaction and
the strong mass over opposite heights preserves both integrals.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Recover the integrated comparison from the averages at opposite heights. -/
theorem self_wg_reflect (a : 𝔼) {P K J U F C B : ℝ → ℝ} (h : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable P ν → Integrable K ν → Integrable J ν → Integrable U ν →
    Integrable F ν → Integrable C ν → Integrable B ν →
    (∀ᵐ z ∂ν, P z + K z + J z + (U z + U (-z)) / 2 ≤
      F z + C z + h * ((B z + B (-z)) / 2)) →
    (∫ z, P z ∂ν) + (∫ z, K z ∂ν) + (∫ z, J z ∂ν) + (∫ z, U z ∂ν) ≤
      (∫ z, F z ∂ν) + (∫ z, C z ∂ν) + h * ∫ z, B z ∂ν := by
  intro ν hp hk hj hu hf hc hb he
  let A := fun (f : ℝ → ℝ) (z : ℝ) => (f z + f (-z)) / 2
  have havg (f : ℝ → ℝ) (hi : Integrable f ν) :
      Integrable (A f) ν ∧ (∫ z, A f z ∂ν) = ∫ z, f z ∂ν := by
    have hr := self_angular_reflect a
    have hi' : Integrable (fun z => f (-z)) ν := hr.integrable_comp_of_integrable hi
    have he' : (∫ z, f (-z) ∂ν) = ∫ z, f z ∂ν :=
      hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f
    exact self_pair_mean hi hi' rfl he' (ae_of_all _ fun _ => by unfold A; ring)
  obtain ⟨iu, eu⟩ := havg U hu
  obtain ⟨ib, eb⟩ := havg B hb
  have ik : Integrable (fun z => P z + K z) ν := hp.add hk
  have ij : Integrable (fun z => P z + K z + J z) ν := ik.add hj
  have ic : Integrable (fun z => F z + C z) ν := hf.add hc
  rw [← eu, ← eb, ← integral_const_mul, ← integral_add hp hk, ← integral_add ik hj,
    ← integral_add ij iu, ← integral_add hf hc, ← integral_add ic (ib.const_mul h)]
  exact integral_mono_ae (ij.add iu) (ic.add (ib.const_mul h)) he

end HarmonicMap
