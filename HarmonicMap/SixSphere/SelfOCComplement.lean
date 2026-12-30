module

public import HarmonicMap.SixSphere.SelfOCYoung
public import HarmonicMap.SixSphere.SelfOCCentered
public import HarmonicMap.SixSphere.SelfOCOrthogonal
public import HarmonicMap.SixSphere.SelfOCProjection
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Projection costs for the odd quadratic

III.5D.3 of `main.tex`. Combine the two complementary pairings
with the centered pairing on the first odd radial mode. The two
constant angular multipliers vanish on that mode.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem oc_price (a : 𝔼) (ha : ‖a‖ = 1) [CompleteSpace E]
    {Y : ℝ → E} (hy : ContinuousOn Y (Icc (-1) 1)) (b : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => 2 * t / Real.sqrt (s t)
    let d := ∫ t, W t • Y t ∂ν
    let R := fun t => Y t - W t • d
    let G := fun t => (25.41 + 6.38 * s t) * ‖R t‖ ^ 2
    let Q := fun t => G t + b * ‖R t‖ ^ 2
    Integrable Q ν ∧ (∫ t, Q t ∂ν) =
      (∫ t, G t ∂ν) + b * ((∫ t, ‖Y t‖ ^ 2 ∂ν) - ‖d‖ ^ 2) := by
  intro ν s W d R G Q
  obtain ⟨-, -, iR, hR⟩ := self_oc_projection a ha hy
  have i : Integrable (fun t => ‖R t‖ ^ 2) ν := iR.norm.integrable_sq
  have iG : Integrable G ν := by
    have h : Continuous (fun t => 25.41 + 6.38 * s t) := by unfold s; fun_prop
    refine i.bdd_mul (c := 31.79) h.aestronglyMeasurable ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    rw [Real.norm_eq_abs, abs_le]
    unfold s
    constructor <;> linarith only [ht, sq_nonneg t]
  refine ⟨iG.add (i.const_mul _), ?_⟩
  unfold Q
  rw [integral_add iG (i.const_mul _), integral_const_mul, hR, add_sub_cancel_left]

private theorem oc_separate (F Y d M : 𝔽) (Z e N : E) {p t : ℝ}
    (hp : 0 ≤ p) (hs : 0 < 1 - t ^ 2)
    (hm : ‖M‖ ≤ 3.56 * p * ‖F‖) (hn : ‖N‖ ≤ 7.114 * p * ‖F‖) :
    let s := 1 - t ^ 2
    let r := Real.sqrt s
    let T := Real.sqrt 5 / 12 * r * (60.3075 - 6.477 * s - 0.2805 * s ^ 2)
    let W := 2 * t / r
    let y := Y - W • d
    let z := Z - W • e
    let q := 25.41 + 6.38 * s
    (-(3.26 + 5.76 * p ^ 2 - 2.86 / 7)) * (s * ‖F‖ ^ 2) -
      (q * ‖y‖ ^ 2 + 7 * ‖y‖ ^ 2) - (q * ‖z‖ ^ 2 + 5.6 * ‖z‖ ^ 2) ≤
      2 * r * (⟪M, Y⟫ + ⟪N, Z⟫ - T * ⟪F, Y⟫) - 2 * (r * ⟪M, W • d⟫) -
        2 * (r * ⟪N, W • e⟫) + 2 * (T * (2 * t) * ⟪F, d⟫) := by
  intro s r T W y z q
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hr' : r ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hw : r * W = 2 * t := mul_div_cancel₀ _ hr.ne'
  have h := self_oc_young F y z hp hr.le hr' M N hm hn
  dsimp only at h
  rw [show r ^ 2 = s from Real.sq_sqrt hs.le] at h
  change _ ≤ 2 * r * (⟪M, y⟫ + ⟪N, z⟫ - T * ⟪F, y⟫) at h
  unfold y z at h ⊢
  rw [inner_sub_right, inner_sub_right, inner_sub_right, real_inner_smul_right F] at h
  unfold q
  linarith only [h, congrArg (fun x => 2 * T * x * ⟪F, d⟫) hw]

/-- The costs in (OC2), before applying the odd radial gaps. -/
theorem self_oc_complement (a : 𝔼) (ha : ‖a‖ = 1) [CompleteSpace E]
    {F Y : ℝ → 𝔽} {Z : ℝ → E} (hf : ContinuousOn F (Icc (-1) 1))
    (hy : ContinuousOn Y (Icc (-1) 1)) (hz : ContinuousOn Z (Icc (-1) 1))
    (M : 𝔽 →L[ℝ] 𝔽) (N : 𝔽 →L[ℝ] E) {p : ℝ} (hp : 0 ≤ p)
    (hm : ∀ w, ‖M w‖ ≤ 3.56 * p * ‖w‖) (hn : ∀ w, ‖N w‖ ≤ 7.114 * p * ‖w‖) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let T := fun t => Real.sqrt 5 / 12 * r t * (60.3075 - 6.477 * s t - 0.2805 * s t ^ 2)
    let I := fun t => 2 * r t * (⟪M (F t), Y t⟫ + ⟪N (F t), Z t⟫ - T t * ⟪F t, Y t⟫)
    let W := fun t => 2 * t / r t
    let d := ∫ t, W t • Y t ∂ν
    let e := ∫ t, W t • Z t ∂ν
    let G := fun t => 25.41 + 6.38 * s t
    (∫ t, t • F t ∂ν) = 0 → Integrable I ν ∧
      -(3.26 + 5.76 * p ^ 2) * (∫ t, s t * ‖F t‖ ^ 2 ∂ν) -
        7 * (∫ t, ‖Y t‖ ^ 2 ∂ν) - 5.6 * (∫ t, ‖Z t‖ ^ 2 ∂ν) ≤
        (∫ t, I t ∂ν) + (∫ t, G t * ‖Y t - W t • d‖ ^ 2 ∂ν) +
          (∫ t, G t * ‖Z t - W t • e‖ ^ 2 ∂ν) := by
  intro ν s r T I W d e G h₀
  let A := fun t => s t * ‖F t‖ ^ 2
  let P := fun t => T t * (2 * t) * ⟪F t, d⟫
  let K := fun t => r t * ⟪M (F t), W t • d⟫
  let L := fun t => r t * ⟪N (F t), W t • e⟫
  let B := fun t => G t * ‖Y t - W t • d‖ ^ 2 + 7 * ‖Y t - W t • d‖ ^ 2
  let C := fun t => G t * ‖Z t - W t • e‖ ^ 2 + 5.6 * ‖Z t - W t • e‖ ^ 2
  let c := -(3.26 + 5.76 * p ^ 2 - 2.86 / 7)
  have cT : Continuous T := by unfold T r s; fun_prop
  have cr : Continuous r := by unfold r s; fun_prop
  have iI : Integrable I ν := self_pair_integrable a ha (by unfold I; fun_prop)
  have iP : Integrable P ν := self_pair_integrable a ha (by unfold P; fun_prop)
  have iA : Integrable A ν := self_pair_integrable a ha (by unfold A s; fun_prop)
  obtain ⟨iK, hK⟩ : Integrable K ν ∧ (∫ t, K t ∂ν) = 0 := self_oc_orthogonal a ha hf M d h₀
  obtain ⟨iL, hL⟩ : Integrable L ν ∧ (∫ t, L t ∂ν) = 0 := self_oc_orthogonal a ha hf N e h₀
  have iB : Integrable B ν := (oc_price a ha hy 7).1
  have iC : Integrable C ν := (oc_price a ha hz 5.6).1
  have h : (∫ t, c * A t - B t - C t ∂ν) ≤
      ∫ t, I t - 2 * K t - 2 * L t + 2 * P t ∂ν := by
    refine integral_mono_ae (((iA.const_mul c).sub iB).sub iC)
      (((iI.sub (iK.const_mul 2)).sub (iL.const_mul 2)).add (iP.const_mul 2)) ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact oc_separate (F t) (Y t) d (M (F t)) (Z t) e (N (F t)) hp ht (hm _) (hn _)
  rw [integral_sub ((iA.const_mul _).sub' iB) iC, integral_sub (iA.const_mul _) iB,
    integral_add ((iI.sub' (iK.const_mul _)).sub' (iL.const_mul _)) (iP.const_mul _),
    integral_sub (iI.sub' (iK.const_mul _)) (iL.const_mul _), integral_sub iI (iK.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hK, hL] at h
  have hB : (∫ t, B t ∂ν) = (∫ t, G t * ‖Y t - W t • d‖ ^ 2 ∂ν) +
      7 * ((∫ t, ‖Y t‖ ^ 2 ∂ν) - ‖d‖ ^ 2) := (oc_price a ha hy 7).2
  have hC : (∫ t, C t ∂ν) = (∫ t, G t * ‖Z t - W t • e‖ ^ 2 ∂ν) +
      5.6 * ((∫ t, ‖Z t‖ ^ 2 ∂ν) - ‖e‖ ^ 2) := (oc_price a ha hz 5.6).2
  have hP : 2 * (∫ t, P t ∂ν) ≤ 2.86 / 7 * (∫ t, A t ∂ν) + 7 * ‖d‖ ^ 2 :=
    (le_abs_self _).trans (self_oc_centered a ha hf d h₀)
  refine ⟨iI, ?_⟩
  rw [hB, hC] at h
  unfold c A at h
  unfold A at hP
  linarith only [h, hP, sq_nonneg ‖e‖]

end HarmonicMap
