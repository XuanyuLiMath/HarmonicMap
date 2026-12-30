module

public import HarmonicMap.Defs.SixSphereHarmonics
public import Mathlib.Analysis.Calculus.Deriv.Basic
import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.Sphere.Measure
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-!
# Radial differentiation through angular projection

III.2C.4, `main.tex` lines 11503–11515. On the open height interval,
integrate the derivative in the space of continuous angular functions.
Point evaluation identifies the primitive, and projection into the
degree subspace of L² preserves the derivative.
-/

open MeasureTheory Metric Set Filter

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem pair_projection_family {f : ℝ → 𝕋 → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.prod (Icc (-1 : ℝ) 1) Set.univ)) :
    ∃ F : ℝ → C(𝕋, ℝ), Continuous F ∧ ∀ t ∈ Icc (-1 : ℝ) 1, ⇑(F t) = f t := by
  have h : (-1 : ℝ) ≤ 1 := by norm_num
  let p := projIcc (-1 : ℝ) 1 h
  have hp : Continuous p := continuous_projIcc
  let q := fun w : ℝ × 𝕋 => ((p w.1 : ℝ), w.2)
  have hq : Continuous q :=
    (continuous_subtype_val.comp (hp.comp continuous_fst)).prodMk continuous_snd
  let G : C(ℝ × 𝕋, ℝ) := ⟨Function.uncurry f ∘ q,
    hf.comp_continuous hq (fun w => ⟨(p w.1).property, mem_univ _⟩)⟩
  refine ⟨G.curry, G.curry.continuous, fun t ht => ?_⟩
  change f (projIcc (-1 : ℝ) 1 h t) = f t
  rw [projIcc_of_mem h ht]

private theorem pair_projection_derivative {F V : ℝ → C(𝕋, ℝ)}
    (hV : ContinuousOn V (Ioo (-1 : ℝ) 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ η, HasDerivAt (fun z => F z η) (V t η) t)
    (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt F (V t) t := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable V volume t t from IntervalIntegrable.refl)
    (hV.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hV.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine (h.add_const (F t)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
  have hs := ordConnected_Ioo.uIcc_subset ht hz
  have hi : IntervalIntegrable V volume t z := (hV.mono hs).intervalIntegrable
  change F z = (∫ r in t..z, V r) + F t
  rw [← sub_eq_iff_eq_add, eq_comm]
  ext η
  let L : C(𝕋, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ η
  change L (∫ r in t..z, V r) = F z η - F t η
  rw [← L.intervalIntegral_comp_comm hi]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => F r η)
    (fun r hr => hd r (hs hr) η) (L.continuous.comp_continuousOn (hV.mono hs)).intervalIntegrable

/-- Projection of a continuous family is continuous up to both poles and commutes with
the radial derivative at every interior height. -/
theorem self_pair_projection (i : ℕ) {f D : ℝ → 𝕋 → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.prod (Icc (-1 : ℝ) 1) Set.univ))
    (hD : ContinuousOn (Function.uncurry D) (Set.prod (Icc (-1 : ℝ) 1) Set.univ))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ η, HasDerivAt (fun z => f z η) (D t η / (1 - t ^ 2)) t) :
    ContinuousOn (fun t => harmonicProj 5 i (f t)) (Icc (-1) 1) ∧
    ContinuousOn (fun t => harmonicProj 5 i (D t)) (Icc (-1) 1) ∧
    ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun z => harmonicProj 5 i (f z))
      ((1 - t ^ 2)⁻¹ • harmonicProj 5 i (D t)) t := by
  obtain ⟨F, cF, hF⟩ := pair_projection_family hf
  obtain ⟨G, cG, hG⟩ := pair_projection_family hD
  let P := (sphericalHarmonic 5 i).starProjection.comp (ContinuousMap.toLp (E := ℝ) 2 σ ℝ)
  have hP (g : C(𝕋, ℝ)) : harmonicProj 5 i g = P g :=
    harmonicProj_of_ae_eq (ContinuousMap.coeFn_toLp (p := 2) (μ := σ) (𝕜 := ℝ) g).symm
  have pf (t) (ht : t ∈ Icc (-1 : ℝ) 1) : harmonicProj 5 i (f t) = P (F t) := by
    rw [← hF t ht, hP]
  have pg (t) (ht : t ∈ Icc (-1 : ℝ) 1) : harmonicProj 5 i (D t) = P (G t) := by
    rw [← hG t ht, hP]
  refine ⟨(P.continuous.comp cF).continuousOn.congr pf,
    (P.continuous.comp cG).continuousOn.congr pg, fun t ht => ?_⟩
  let V := fun z : ℝ => (1 - z ^ 2)⁻¹ • G z
  have cV : ContinuousOn V (Ioo (-1 : ℝ) 1) := by
    have hn (z : ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1) : 1 - z ^ 2 ≠ 0 := by
      linarith only [mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr hz.1)]
    exact ((continuousOn_const.sub (continuousOn_id.pow 2)).inv₀ hn).smul cG.continuousOn
  have dF : HasDerivAt F (V t) t := by
    refine pair_projection_derivative cV (fun z hz η => ?_) t ht
    have hv : V z η = D z η / (1 - z ^ 2) := by
      change (1 - z ^ 2)⁻¹ * G z η = _
      rw [hG z (Ioo_subset_Icc_self hz), div_eq_inv_mul]
    rw [hv]
    refine (hd z hz η).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with r hr
    exact congrFun (hF r (Ioo_subset_Icc_self hr)) η
  have dP := P.hasFDerivAt.comp_hasDerivAt t dF
  unfold V at dP
  rw [map_smul, ← pg t (Ioo_subset_Icc_self ht)] at dP
  refine dP.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact pf r (Ioo_subset_Icc_self hr)

/-- The full angular L² profiles in III.5B.2, (HT), before removing the low modes.
The scaled radial derivative has an L² representative up to both poles. -/
theorem self_ht_full_profile {f D : ℝ → 𝕋 → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.prod (Icc (-1 : ℝ) 1) Set.univ))
    (hD : ContinuousOn (Function.uncurry D) (Set.prod (Icc (-1 : ℝ) 1) Set.univ))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ η, HasDerivAt (fun z => f z η) (D t η / (1 - t ^ 2)) t) :
    ∃ x X : ℝ → Lp ℝ 2 σ, ContinuousOn x (Icc (-1) 1) ∧ ContinuousOn X (Icc (-1) 1) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(x t) =ᵐ[σ] f t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(X t) =ᵐ[σ] D t) := by
  obtain ⟨F, cF, hF⟩ := pair_projection_family hf
  obtain ⟨G, cG, hG⟩ := pair_projection_family hD
  let P := ContinuousMap.toLp (E := ℝ) 2 σ ℝ
  have hP (g : C(𝕋, ℝ)) : ⇑(P g) =ᵐ[σ] g :=
    ContinuousMap.coeFn_toLp (p := 2) (μ := σ) (𝕜 := ℝ) g
  refine ⟨P ∘ F, P ∘ G, (P.continuous.comp cF).continuousOn,
    (P.continuous.comp cG).continuousOn, ?_, fun t ht => by rw [← hF t ht]; exact hP (F t),
    fun t ht => by rw [← hG t ht]; exact hP (G t)⟩
  let V := fun z : ℝ => (1 - z ^ 2)⁻¹ • G z
  have cV : ContinuousOn V (Ioo (-1 : ℝ) 1) := by
    have hn (z : ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1) : 1 - z ^ 2 ≠ 0 := by
      linarith only [mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr hz.1)]
    exact ((continuousOn_const.sub (continuousOn_id.pow 2)).inv₀ hn).smul cG.continuousOn
  have dF (z : ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1) (η : 𝕋) :
      HasDerivAt (fun r => F r η) (V z η) z := by
    have hv : V z η = D z η / (1 - z ^ 2) := by
      change (1 - z ^ 2)⁻¹ * G z η = _
      rw [hG z (Ioo_subset_Icc_self hz), div_eq_inv_mul]
    rw [hv]
    refine (hd z hz η).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with r hr
    exact congrFun (hF r (Ioo_subset_Icc_self hr)) η
  intro t ht
  have dP := P.hasFDerivAt.comp_hasDerivAt t (pair_projection_derivative cV dF t ht)
  unfold V at dP
  rw [map_smul] at dP
  exact dP

end HarmonicMap
