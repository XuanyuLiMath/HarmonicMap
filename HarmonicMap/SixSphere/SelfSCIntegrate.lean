module

public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Integration of the completed squares

III.5C.3 of `main.tex`. The last integral is zero by the affine
integration-by-parts identity. Keep the two weighted masses
separate until their projections have been evaluated.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- Integrate the pointwise form of (SC3) before collecting the low coefficients. -/
theorem self_sc_integrate {ν : Measure ℝ} {A K W R U V L p q : ℝ → ℝ} (c : ℝ)
    (iA : Integrable A ν) (iK : Integrable K ν) (iW : Integrable W ν) (iR : Integrable R ν)
    (iU : Integrable U ν) (iV : Integrable V ν) (iL : Integrable L ν)
    (ip : Integrable p ν) (iq : Integrable q ν)
    (he : (∫ t, q t ∂ν) = ∫ t, p t ∂ν)
    (h : ∀ᵐ t ∂ν, A t - K t + (W t - R t / 24) ≤
        6 * U t + 24 * V t + L t + c * (p t - q t)) :
    (∫ t, A t ∂ν) - (∫ t, K t ∂ν) + ((∫ t, W t ∂ν) - (∫ t, R t ∂ν) / 24) ≤
      6 * (∫ t, U t ∂ν) + 24 * (∫ t, V t ∂ν) + (∫ t, L t ∂ν) := by
  have i₁ : Integrable (fun t => A t - K t) ν := iA.sub iK
  have i₂ : Integrable (fun t => W t - R t / 24) ν := iW.sub (iR.div_const 24)
  have i₃ : Integrable (fun t => 6 * U t + 24 * V t) ν :=
    (iU.const_mul _).add (iV.const_mul _)
  have i₄ : Integrable (fun t => 6 * U t + 24 * V t + L t) ν := i₃.add iL
  have i₅ : Integrable (fun t => c * (p t - q t)) ν := (ip.sub iq).const_mul _
  have hr := integral_mono_ae (i₁.add i₂) (i₄.add i₅) h
  simp only [Pi.add_apply] at hr
  rw [integral_add i₁ i₂, integral_sub iA iK, integral_sub iW (iR.div_const _),
    integral_div, integral_add i₄ i₅, integral_add i₃ iL,
    integral_add (iU.const_mul _) (iV.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_sub ip iq,
    he, sub_self, mul_zero, add_zero] at hr
  exact hr

end HarmonicMap
