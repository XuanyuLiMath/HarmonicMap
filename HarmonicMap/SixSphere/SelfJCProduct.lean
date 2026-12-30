module

public import HarmonicMap.SixSphere.SelfJCVariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-!
# Combining the angular and radial gaps

III.2B.2, `main.tex` lines 11034–11038. Integrate the angular gap,
center at the equatorial mean, and apply the meridian bound in the
opposite order of integration.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- The two gap estimates with constant five imply a gap on the product. -/
theorem self_jc_product {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {ν : Measure I} {σ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {F E D : I × Ω → ℝ} {r : Ω → ℝ}
    (iF : Integrable F (ν.prod σ)) (iF₂ : Integrable (fun q => F q ^ 2) (ν.prod σ))
    (iE : Integrable E (ν.prod σ)) (iD : Integrable D (ν.prod σ))
    (ir : Integrable r σ) (ir₂ : Integrable (fun w => r w ^ 2) σ)
    (hA : ∀ᵐ t ∂ν, 5 * (∫ w, (F (t, w) - ∫ v, F (t, v) ∂σ) ^ 2 ∂σ) ≤
      ∫ w, E (t, w) - D (t, w) ∂σ)
    (hR : ∀ w, 5 * (∫ t, (F (t, w) - r w) ^ 2 ∂ν) ≤ ∫ t, D (t, w) ∂ν) :
    5 * ((∫ t, ∫ w, F (t, w) ^ 2 ∂σ ∂ν) - (∫ t, ∫ w, F (t, w) ∂σ ∂ν) ^ 2) ≤
      ∫ t, ∫ w, E (t, w) ∂σ ∂ν := by
  let m := ∫ w, r w ∂σ
  let V := fun q => (F q - m) ^ 2
  let R := fun q : I × Ω => (F q - r q.2) ^ 2
  have hF := (memLp_two_iff_integrable_sq iF.aestronglyMeasurable).mpr iF₂
  have iV : Integrable V (ν.prod σ) := (hF.sub (memLp_const m)).integrable_sq
  have hr : MemLp (fun q : I × Ω => r q.2) 2 (ν.prod σ) :=
    (memLp_two_iff_integrable_sq (ir.comp_snd ν).aestronglyMeasurable).mpr (ir₂.comp_snd ν)
  have iR : Integrable R (ν.prod σ) := (hF.sub hr).integrable_sq
  have iG : Integrable (fun q => E q - D q) (ν.prod σ) := iE.sub iD
  have ha : 5 * (∫ q, V q ∂ν.prod σ) ≤
      (∫ q, E q - D q ∂ν.prod σ) + 5 * (∫ q, R q ∂ν.prod σ) := by
    rw [integral_prod _ iV, integral_prod _ iG, integral_prod _ iR,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add iG.integral_prod_left (iR.integral_prod_left.const_mul _)]
    refine integral_mono_ae (iV.integral_prod_left.const_mul _)
      (iG.integral_prod_left.add (iR.integral_prod_left.const_mul _)) ?_
    filter_upwards [hA, iF.prod_right_ae, iF₂.prod_right_ae, iR.prod_right_ae]
      with t ht ht₁ ht₂ ht₃
    have h := self_jc_slice ht₁ ht₂ ir ht₃
    dsimp only [V, m, R] at *
    linarith only [h, ht]
  have hb : 5 * (∫ q, R q ∂ν.prod σ) ≤ ∫ q, D q ∂ν.prod σ := by
    rw [integral_prod_symm _ iR, integral_prod_symm _ iD, ← integral_const_mul]
    exact integral_mono (iR.integral_prod_right.const_mul _) iD.integral_prod_right hR
  rw [integral_sub iE iD] at ha
  unfold V at ha
  rw [self_jc_variance iF iF₂] at ha
  rw [← integral_prod _ iF₂, ← integral_prod _ iF, ← integral_prod _ iE]
  linarith only [ha, hb, sq_nonneg ((∫ q, F q ∂ν.prod σ) - m)]

end HarmonicMap
