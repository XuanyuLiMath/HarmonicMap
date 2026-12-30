module

public import HarmonicMap.SixSphere.SelfHBOddMode
public import HarmonicMap.SixSphere.SelfOCLowering
import Mathlib.Tactic.NormNum

/-!
# The odd quadratic in Hilbert space

III.5D.3 of `main.tex`. The normalized lowering map realizes the
price in (OC2).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => Metric.sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓔" => PiLp 2 (fun _ : Fin 6 => (sphericalHarmonic 5 2 : Type))

/-- The odd row on the space of six quadratic spherical harmonics. -/
theorem self_hb_odd_lift {p r : ℝ} (hp : p ≤ 1) (hr : 0 ≤ r)
    {L : 𝔽 →ₗᵢ[ℝ] 𝓔} (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5)
    (y Y : 𝓔) (t : ℝ) :
    let b := fun i => (↑(y i) : 𝓛)
    let X := fun i => (↑(Y i) : 𝓛)
    let T := X - (1 / t) • b
    let s := r ^ 2
    let P := (selfModeU 2)⁻¹ • ∑ k, degreeStep 5 3 k (b k)
    let U := (selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (b k)
    let M := ∑ k, ‖b k‖ ^ 2
    let W := selfOCZ r * ‖P‖ ^ 2 + (selfOCZ r + 6.12 + 12.67 * s) *
      (M - ‖P‖ ^ 2 - ‖U‖ ^ 2) + selfOCY r * ‖U‖ ^ 2
    W + 2.40 * M + (1.4 * ‖L.toContinuousLinearMap.adjoint y‖ ^ 2 + 5.6 * ‖y‖ ^ 2) +
      (6.3536 + 1.14 * s) * ‖Y - (1 / t) • y‖ ^ 2 ≤ selfHBForm true p r b T := by
  intro b X T s P U M W
  rw [self_oc_lowering hl y, PiLp.norm_sq_eq_of_L2 _ y,
    PiLp.norm_sq_eq_of_L2 _ (Y - (1 / t) • y)]
  exact self_hb_odd_mode hp hr (b := b) (fun i => (y i).2) T

end HarmonicMap
