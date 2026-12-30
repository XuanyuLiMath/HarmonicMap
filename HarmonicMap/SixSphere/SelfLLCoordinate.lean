module

public import HarmonicMap.SixSphere.SelfLKFive
public import HarmonicMap.SixSphere.SelfLLIntegral
public import HarmonicMap.SixSphere.SelfLLCoeff
public import HarmonicMap.SixSphere.SelfLHInner
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# A single angular coordinate of (EV5)

III.6B.2 of `main.tex`. The mixed entry is the product of
the coordinates of the two moments. The high mass is the
total mass less the two squared coordinates.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Apply (EV5) in any fixed direction of the angular Hilbert space. -/
theorem self_ll_coordinate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t)
    {C L k τ b : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ τ) (hb : 0 ≤ b) (hw : 0 < selfLKW L b)
    (w : E) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let m := selfLLCoeff ν f 0
    let n := selfLLCoeff ν f 2
    let R := selfLKD ν C L k τ b
    let F := fun t => ⟪f t, w⟫
    let Z := fun t => selfLLForm C L k b t (F t ^ 2) (⟪D t, w⟫ ^ 2)
    Integrable (fun t => F t ^ 2) ν ∧ Integrable Z ν ∧
    (selfLKA ν C L k τ - R) * ⟪m, w⟫ ^ 2 + 2 * selfLKP ν L k τ * (⟪m, w⟫ * ⟪n, w⟫) +
      (selfLKReduced ν C L k τ b - R) * ⟪n, w⟫ ^ 2 + R * (∫ t, F t ^ 2 ∂ν) ≤
      (∫ t, Z t ∂ν) + 14 * τ * ⟪selfLHQ ν f, w⟫ ^ 2 := by
  intro ν m n R F Z
  let G := fun t => ⟪D t, w⟫
  have cF : ContinuousOn F (Icc (-1) 1) := hf.inner (𝕜 := ℝ) continuousOn_const
  have cG : ContinuousOn G (Icc (-1) 1) := hD.inner (𝕜 := ℝ) continuousOn_const
  have dF (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt F (G t / (1 - t ^ 2)) t := by
    refine ((hd t ht).inner ℝ (hasDerivAt_const t w)).congr_deriv ?_
    rw [inner_zero_right, zero_add, real_inner_smul_left, div_eq_inv_mul]
  have eF : ∀ t ∈ Icc (-1 : ℝ) 1, F (-t) = F t := fun t h => by unfold F; rw [he t h]
  obtain ⟨hi, hz⟩ := self_ll_integral a ha cF cG C L k b
  have hq : ⟪selfLHQ ν f, w⟫ =
      ∫ t, Real.sqrt (1 - t ^ 2) * selfZonal 2 t * F t ∂ν := by
    refine (self_lh_inner a ha hf w).2.trans (integral_congr_ae ?_)
    filter_upwards with t
    unfold F
    ring
  refine ⟨self_pair_integrable a ha (cF.pow 2), hi, ?_⟩
  have h₀ : ⟪m, w⟫ = selfZonalCoeff ν F 0 := self_ll_coeff a ha hf w 0
  have h₂ : ⟪n, w⟫ = selfZonalCoeff ν F 2 := self_ll_coeff a ha hf w 2
  rw [hq, h₀, h₂]
  unfold Z ν
  rw [hz]
  refine le_trans (le_of_eq ?_) (self_lk_five a ha cF cG eF dF hk ht hb hw)
  unfold selfLKBound R ν
  rw [self_lk_mass a ha cF]
  ring

end HarmonicMap
