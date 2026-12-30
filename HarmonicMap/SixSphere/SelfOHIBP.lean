module

public import HarmonicMap.SixSphere.SelfZonalIBP
public import Mathlib.Analysis.Calculus.DSlope
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polarized integration by parts for the odd profiles

III.5E.2 of `main.tex`, (OC6). The height factor cancels both
divided differences, including at the equator. Each cancellation
contributes one additional squared radius to the divergence.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Transfer the two radial derivatives to a common scalar weight. -/
theorem self_oh_ibp (a : 𝔼) (ha : ‖a‖ = 1) {f g Q F G D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hQ : ContinuousOn Q (Icc (-1) 1)) (hF : ContinuousOn F (Icc (-1) 1))
    (hG : ContinuousOn G (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (df : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (F t / (1 - t ^ 2)) t)
    (dg : ∀ t ∈ Ioo (-1) 1, HasDerivAt g (G t / (1 - t ^ 2)) t)
    (dQ : ∀ t ∈ Ioo (-1) 1, HasDerivAt Q (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let Kf := fun t => F t - s t * dslope f 0 t
    let Kg := fun t => G t - s t * dslope g 0 t
    let L := fun t => t * Q t * (Kf t * g t + f t * Kg t)
    let R := fun t => ((6 - 9 * s t) * Q t - t * D t) * f t * g t
    Integrable L ν ∧ Integrable R ν ∧ (∫ t, L t ∂ν) = ∫ t, R t ∂ν := by
  intro ν s Kf Kg L R
  let U := fun t => t * Q t * (f t * g t)
  let V := fun t => (s t * Q t + t * D t) * (f t * g t) + t * Q t * (F t * g t + f t * G t)
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cu : ContinuousOn U (Icc (-1) 1) := (continuousOn_id.mul hQ).mul (hf.mul hg)
  have cv : ContinuousOn V (Icc (-1) 1) :=
    (((cs.mul hQ).add (continuousOn_id.mul hD)).mul (hf.mul hg)).add
      ((continuousOn_id.mul hQ).mul ((hF.mul hg).add (hf.mul hG)))
  have du (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt U (V t / (1 - t ^ 2)) t := by
    have hp : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    refine (((hasDerivAt_id' t).mul (dQ t ht)).mul ((df t ht).mul (dg t ht))).congr_deriv ?_
    simp only [V, s, Pi.mul_apply]
    field_simp
  have h (t : ℝ) : L t = V t - 6 * t * U t + R t := by
    have ef : t * dslope f 0 t = f t := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hf₀ t
    have eg : t * dslope g 0 t = g t := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hg₀ t
    calc
      _ = Q t * ((t * F t - s t * (t * dslope f 0 t)) * g t +
          f t * (t * G t - s t * (t * dslope g 0 t))) := by unfold L Kf Kg; ring
      _ = _ := by
        rw [ef, eg]
        unfold V U R s
        ring
  have ir : Integrable R ν := self_pair_integrable a ha
    (((((continuousOn_const.sub (continuousOn_const.mul cs)).mul hQ).sub
      (continuousOn_id.mul hD)).mul hf).mul hg)
  have iv : Integrable (fun t => V t - 6 * t * U t) ν :=
    self_pair_integrable a ha (cv.sub ((continuousOn_const.mul continuousOn_id).mul cu))
  have hz : (∫ t, V t - 6 * t * U t ∂ν) = 0 := self_zonal_ibp a ha cu cv du
  rw [show L = (fun t => V t - 6 * t * U t + R t) from funext h]
  refine ⟨iv.add ir, ir, ?_⟩
  rw [integral_add iv ir, hz, zero_add]

end HarmonicMap
