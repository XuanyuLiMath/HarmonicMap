module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.Calculus.HomExt
import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfGapRadius
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centering the even trace with the radius weight

III.2A.1 and III.4A.6, `main.tex` lines 10419–10508 and 14041–14063.
The six matched diagonal moments determine the weighted angular trace.
Reflection preserves this moment, so subtracting ε/M gives the profile
orthogonal to the radius in the signed fourth projection.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

private theorem gp_trace_continuous (U : ℝ → 𝕋 → 𝔼) (Ω : 𝔽 → 𝔼)
    (hu : ContinuousOn U.uncurry (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)))
    (hΩ : Continuous Ω) :
    ContinuousOn (fun t => ∫ η, ⟪U t η, Ω (η : 𝔽)⟫ ∂σ) (Icc (-1) 1) := by
  let J := Icc (-1 : ℝ) 1
  let g := fun (t : J) (η : 𝕋) => ⟪U t η, Ω (η : 𝔽)⟫
  have hc : Continuous (fun q : J × 𝕋 => U q.1 q.2) :=
    hu.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.property, mem_univ _⟩)
  have hg : Continuous g.uncurry :=
    hc.inner (hΩ.comp (continuous_subtype_val.comp continuous_snd))
  have h := continuous_parametric_integral_of_continuous («μ» := σ) hg isCompact_univ
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun t : J => ∫ η, g t η ∂σ
  simpa only [setIntegral_univ] using h

private theorem gp_trace_center (a : 𝔼) (ha : ‖a‖ = 1) (F : ℝ → ℝ)
    (hf : ContinuousOn F (Icc (-1) 1)) (A : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := 75 * Real.pi / 256
    let ε := M - A
    let h := fun t => 1 - (F t + F (-t)) / 2 - ε / M
    (∫ t, r t * F t ∂ν) = A →
    ContinuousOn h (Icc (-1) 1) ∧ (∫ t, r t * h t ∂ν) = 0 := by
  intro ν r M ε h hA
  let p := fun t => (F t + F (-t)) / 2
  have hf' : ContinuousOn (fun t => F (-t)) (Icc (-1) 1) :=
    hf.comp continuousOn_id.neg fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have cp : ContinuousOn p (Icc (-1) 1) := (hf.add hf').div_const 2
  refine ⟨(continuousOn_const.sub cp).sub continuousOn_const, ?_⟩
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have ir : Integrable r ν := self_pair_integrable a ha cr.continuousOn
  have iw : Integrable (fun t => r t * F t) ν := self_pair_integrable a ha (cr.continuousOn.mul hf)
  have hr : MeasurePreserving (fun t : ℝ => -t) ν ν := self_angular_reflect a
  have iw' : Integrable (fun t => r (-t) * F (-t)) ν := hr.integrable_comp_of_integrable iw
  have er : (∫ t, r (-t) * F (-t) ∂ν) = A :=
    (hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t => r t * F t)).trans hA
  have he (t : ℝ) : 2 * (r t * p t) = r t * F t + r (-t) * F (-t) := by
    unfold r p
    rw [neg_sq]
    ring
  obtain ⟨ip, ep⟩ := self_pair_mean (H := fun t => r t * p t) iw iw' hA er (ae_of_all _ he)
  have hM : (∫ t, r t ∂ν) = M := (self_gap_radius a ha).1
  have hm : (1 - ε / M) * M = A := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (show M ≠ 0 by unfold M; positivity)]
    unfold ε
    ring
  calc
    _ = ∫ t, (1 - ε / M) * r t - r t * p t ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [h, p]
      ring
    _ = _ := by rw [integral_sub (ir.const_mul _) ip, integral_const_mul, hM, hm, ep, sub_self]

/-- The radius moment of the angular trace is the sum of the six diagonal moments. -/
theorem self_gp_trace_weighted {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let X := fun (t : ℝ) (η : 𝕋) => B (r t • (η : 𝔽)) + t • a
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    ContinuousOn F (Icc (-1) 1) ∧ (∫ t, r t * F t ∂ν) = (∑ i : Fin 6, α i.castSucc) / 7 := by
  intro B a ν r X Ω F
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B', P, hB, hb, hc, hp, hi, -, -⟩ := self_angular_coordinates e
  have hB' : ⇑B' = B := funext hB
  have hF : ContinuousOn F (Icc (-1) 1) := by
    have cu := (self_adjacent_continuous hu B' a hb ha).1
    rw [hB'] at cu
    obtain ⟨L, hL, -⟩ := self_angular_frame f
    have hΩ : ⇑L = Ω := funext hL
    exact gp_trace_continuous (fun t η => u (X t η)) Ω cu (hΩ ▸ L.continuous)
  refine ⟨hF, ?_⟩
  rw [hB'] at hi
  have hP (t : ℝ) (η : 𝕋) : P (X t η) = r t • (η : 𝔽) := hi _ _
  let T := fun ξ : 𝔼 => ∑ i : Fin 6, ⟪ξ, e i.castSucc⟫ * ⟪u ξ, f i.castSucc⟫
  have hT (t : ℝ) (η : 𝕋) : T (X t η) = r t * ⟪u (X t η), Ω (η : 𝔽)⟫ := by
    simp only [T, Ω, ← hc, hP, PiLp.smul_apply, smul_eq_mul, inner_sum,
      real_inner_smul_right, Finset.mul_sum, mul_assoc]
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have ci (i : Fin 6) : Continuous fun ξ : 𝕊 => ⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪u ξ, f i.castSucc⟫ :=
    (continuous_subtype_val.inner continuous_const).mul (cu.inner continuous_const)
  have ct : Continuous fun ξ : 𝕊 => T ξ := continuous_finsetSum _ fun i _ => ci i
  have ht := (self_angular_fubini B' a hb ha P hp T (integrable_sphere_of_continuous 6 _ ct)).2
  rw [hB'] at ht
  refine Eq.trans ?_ (ht.symm.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change r t * (∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ) = ∫ η, T (X t η) ∂σ
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun η => (hT t η).symm)
  · unfold T
    rw [integral_finsetSum _ (fun i _ => integrable_sphere_of_continuous 6 _ (ci i)),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sphere_integral_inner_mul_inner hu.contDiffOn, hA, real_inner_smul_left,
      real_inner_self_eq_norm_sq, f.norm_eq_one]
    norm_num

/-- The even trace fluctuation h' is continuous up to the poles and has zero r-moment. -/
theorem self_gp_trace {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let X := fun (t : ℝ) (η : 𝕋) => B (r t • (η : 𝔽)) + t • a
    let Ω := fun η : 𝔽 => ∑ i : Fin 6, (η i : ℝ) • f i.castSucc
    let F := fun t => ∫ η, ⟪u (X t η), Ω (η : 𝔽)⟫ ∂σ
    let M := 75 * Real.pi / 256
    let ε := M - (∑ i : Fin 6, α i.castSucc) / 7
    let h := fun t => 1 - (F t + F (-t)) / 2 - ε / M
    ContinuousOn h (Icc (-1) 1) ∧ (∫ t, r t * h t ∂ν) = 0 := by
  intro B a ν r X Ω F M ε h
  obtain ⟨hF, hR⟩ := self_gp_trace_weighted hu hA
  exact gp_trace_center a (e.norm_eq_one _) F hF ((∑ i : Fin 6, α i.castSucc) / 7) hR

end HarmonicMap
