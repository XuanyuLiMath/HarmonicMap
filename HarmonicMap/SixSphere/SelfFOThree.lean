module

public import HarmonicMap.SixSphere.SelfFOCharge
public import HarmonicMap.SixSphere.SelfFOPotential
public import HarmonicMap.SixSphere.SelfFOAx
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfFEForm
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The odd average estimate

III.5D.4 of `main.tex`. Use the round spectral weights for the same
zonal coefficients as in the radial derivative identity. Keep the cubic
coefficient separate for the next pairing.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Formula (FO3) on a scalar radial profile, with the potential from (5C.1). -/
theorem self_fo_three (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    {g τ p A χ : ℝ} (hg : 0 ≤ g) (hτ : τ ≤ g) (hp : p ^ 2 ≤ 1)
    (hA : g + 0.05 + 0.075 * p ^ 2 ≤ A) (hχ : 2.6 * χ ≤ selfXOQ g + 0.27) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let F := selfZonalCoeff ν f
    let W := fun i => selfFOWeight (2 * i + 3) * F (2 * i + 3) ^ 2
    let V := fun t => (6.3536 + 1.14 * s t) * D t ^ 2 + selfFEPotential t * f t ^ 2
    let C := fun t => (1 + 6 * s t + 0.09 + 2 * t ^ 2 + 2.6 * χ +
      (3.26 + 5.76 * p ^ 2) * s t + selfFOH g) * f t ^ 2
    (∫ t, t * f t ∂ν) = 0 →
    Summable W ∧ Integrable V ν ∧ Integrable C ν ∧
      (∫ t, C t ∂ν) + (0.84 + 0.38 * τ) * F 3 ^ 2 ≤ (∫ t, V t ∂ν) + A * ∑' i, W i := by
  intro ν s F W V C h₀
  obtain ⟨hw, hc⟩ := self_fo_charge a ha hf hD he hd hg hτ hp hA hχ h₀
  have hax := self_fo_ax a ha hf hD he hd h₀
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have iv : Integrable V ν := self_fe_integrable a ha hf hD 6.3536
  have ic : Integrable C ν := self_pair_integrable a ha (by unfold C; fun_prop)
  refine ⟨hw, iv, ic, ?_⟩
  let b := 10.59 - 5.76 * p ^ 2
  let q := 2.522 + 2.6 * χ + selfFOH g
  let L := fun t => b * (s t * f t ^ 2)
  let M := fun t => 6.3536 * D t ^ 2
  let N := fun t => 1.14 * s t * D t ^ 2
  let P := fun t => q * f t ^ 2
  let R := fun t => 6.3536 * ((8 + 8 * s t) * f t ^ 2)
  let T := fun t => 1.14 * (10 * s t ^ 2 + 72 * s t / 7) * f t ^ 2
  have iL : Integrable L ν := (self_pair_integrable a ha (cs.mul (hf.pow 2))).const_mul b
  have iM : Integrable M ν := (self_pair_integrable a ha (hD.pow 2)).const_mul _
  have iN : Integrable N ν := self_pair_integrable a ha (by unfold N; fun_prop)
  have iP : Integrable P ν := (self_pair_integrable a ha (hf.pow 2)).const_mul q
  have iR : Integrable R ν := self_pair_integrable a ha (by unfold R; fun_prop)
  have iT : Integrable T ν := self_pair_integrable a ha (by unfold T; fun_prop)
  have h : (∫ t, C t + L t + M t + N t ∂ν) ≤ ∫ t, V t + P t + R t + T t ∂ν := by
    refine integral_mono_ae (((ic.add iL).add iM).add iN) (((iv.add iP).add iR).add iT) ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    change C t + L t + M t + N t ≤ V t + P t + R t + T t
    unfold C L M N V P R T b q s
    linarith only [mul_le_mul_of_nonneg_right (self_fo_potential_height ht.le p)
      (sq_nonneg (f t))]
  have h₁ := integral_add (ic.add iL) iM
  have h₂ := integral_add ((ic.add iL).add iM) iN
  have h₃ := integral_add (iv.add iP) iR
  have h₄ := integral_add ((iv.add iP).add iR) iT
  simp only [Pi.add_apply] at h₁ h₂ h₃ h₄
  rw [h₂, h₁, integral_add ic iL, h₄, h₃, integral_add iv iP] at h
  unfold L M P R at h
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h
  change (∫ t, T t ∂ν) ≤ ∫ t, N t ∂ν at hax
  change q * (∫ t, f t ^ 2 ∂ν) + (0.84 + 0.38 * τ) * F 3 ^ 2 ≤
    b * (∫ t, s t * f t ^ 2 ∂ν) + 6.3536 * ((∫ t, D t ^ 2 ∂ν) -
      (∫ t, (8 + 8 * s t) * f t ^ 2 ∂ν)) + A * ∑' i, W i at hc
  linarith only [h, hc, hax]

end HarmonicMap
