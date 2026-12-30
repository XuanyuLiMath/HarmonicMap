module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Linearity of the integrals in the seven-column comparison

III.2A.4, `main.tex` lines 10772–10818. Combine the stress, projection,
rotation, distance, axial height and mixed contributions in this order.
-/

open MeasureTheory

public section

namespace HarmonicMap

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f g : Ω → ℝ} {x y : ℝ}

/-- Record an integrable term before combining its integral with other entries. -/
theorem self_trial_term (h : Integrable f μ) :
    Integrable f μ ∧ (∫ t, f t ∂μ) = ∫ t, f t ∂μ := ⟨h, rfl⟩

/-- Add two evaluated integrals and retain integrability. -/
theorem self_trial_plus (hf : Integrable f μ ∧ (∫ t, f t ∂μ) = x)
    (hg : Integrable g μ ∧ (∫ t, g t ∂μ) = y) :
    Integrable (fun t => f t + g t) μ ∧ (∫ t, f t + g t ∂μ) = x + y :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

/-- Subtract two evaluated integrals and retain integrability. -/
theorem self_trial_minus (hf : Integrable f μ ∧ (∫ t, f t ∂μ) = x)
    (hg : Integrable g μ ∧ (∫ t, g t ∂μ) = y) :
    Integrable (fun t => f t - g t) μ ∧ (∫ t, f t - g t ∂μ) = x - y :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

/-- Scale an evaluated integral and retain integrability. -/
theorem self_trial_scale (a : ℝ) (hf : Integrable f μ ∧ (∫ t, f t ∂μ) = x) :
    Integrable (fun t => a * f t) μ ∧ (∫ t, a * f t ∂μ) = a * x :=
  ⟨hf.1.const_mul _, by rw [integral_const_mul, hf.2]⟩

/-- Collect the integrated terms of (W7), preserving integrability of the full density. -/
theorem self_trial_collect (a d c α : ℝ)
    {C W R₆ R₁ k U Q V K T τ P r Z Y L : Ω → ℝ}
    (hC : Integrable C μ) (hW : Integrable W μ)
    (h₆ : Integrable R₆ μ) (h₁ : Integrable R₁ μ) (hk : Integrable k μ)
    (hU : Integrable U μ) (hQ : Integrable Q μ) (hV : Integrable V μ)
    (hK : Integrable K μ) (hT : Integrable T μ) (hτ : Integrable τ μ)
    (hP : Integrable P μ) (hr : Integrable r μ) (hZ : Integrable Z μ)
    (hY : Integrable Y μ) (hL : Integrable L μ) :
    let F := fun t => C t + c * W t +
      ((R₆ t + 0.10 * R₁ t + 22.5 * a * k t) -
        (U t + 5 * Q t + 0.10 * (Q t + V t) + 4.5 * a * K t)) +
      2 * d * ((T t + a * (13.5 * τ t)) - (P t + a * (13.5 * r t))) -
      α ^ 2 * Z t - 2 * α * (5 * Y t - 2.25 * a * 0.10 / (4 + 0.10) * L t)
    Integrable F μ ∧ (∫ t, F t ∂μ) =
      (∫ t, C t ∂μ) + c * (∫ t, W t ∂μ) +
      (((∫ t, R₆ t ∂μ) + 0.10 * (∫ t, R₁ t ∂μ) + 22.5 * a * (∫ t, k t ∂μ)) -
        ((∫ t, U t ∂μ) + 5 * (∫ t, Q t ∂μ) +
          0.10 * ((∫ t, Q t ∂μ) + ∫ t, V t ∂μ) + 4.5 * a * (∫ t, K t ∂μ))) +
      2 * d * (((∫ t, T t ∂μ) + a * (13.5 * ∫ t, τ t ∂μ)) -
        ((∫ t, P t ∂μ) + a * (13.5 * ∫ t, r t ∂μ))) -
      α ^ 2 * (∫ t, Z t ∂μ) -
      2 * α * (5 * (∫ t, Y t ∂μ) - 2.25 * a * 0.10 / (4 + 0.10) * ∫ t, L t ∂μ) := by
  have hB := self_trial_plus (self_trial_term hC) (self_trial_scale c (self_trial_term hW))
  have hR := self_trial_plus (self_trial_plus (self_trial_term h₆)
      (self_trial_scale 0.10 (self_trial_term h₁)))
    (self_trial_scale (22.5 * a) (self_trial_term hk))
  have hA := self_trial_plus
    (self_trial_plus (self_trial_plus (self_trial_term hU)
      (self_trial_scale 5 (self_trial_term hQ)))
      (self_trial_scale 0.10 (self_trial_plus (self_trial_term hQ) (self_trial_term hV))))
    (self_trial_scale (4.5 * a) (self_trial_term hK))
  have hD := self_trial_scale (2 * d) (self_trial_minus
    (self_trial_plus (self_trial_term hT)
      (self_trial_scale a (self_trial_scale 13.5 (self_trial_term hτ))))
    (self_trial_plus (self_trial_term hP)
      (self_trial_scale a (self_trial_scale 13.5 (self_trial_term hr)))))
  have hM := self_trial_minus (self_trial_scale 5 (self_trial_term hY))
    (self_trial_scale (2.25 * a * 0.10 / (4 + 0.10)) (self_trial_term hL))
  exact self_trial_minus (self_trial_minus
    (self_trial_plus (self_trial_plus hB (self_trial_minus hR hA)) hD)
    (self_trial_scale (α ^ 2) (self_trial_term hZ))) (self_trial_scale (2 * α) hM)

end HarmonicMap
