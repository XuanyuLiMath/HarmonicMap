module

public import HarmonicMap.SixSphere.SelfHBOddLift
public import HarmonicMap.SixSphere.SelfHBAdjusted
public import HarmonicMap.SixSphere.SelfHBGapLink
public import HarmonicMap.SixSphere.SelfOCTwoLink
public import HarmonicMap.SixSphere.SelfOCThreeWeights
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The odd quadratic after the two pairings with the mean

III.5D.3 of `main.tex`. Use (OC2) with the derivative left in (HB).
Keep the payment of 2.40 for (OC1) separate from the
potentials used in (OC3) and (OC4).
-/

open MeasureTheory Set
open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => Metric.sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓔" => PiLp 2 (fun _ : Fin 6 => (sphericalHarmonic 5 2 : Type))
local notation "𝓗" => (sphericalHarmonic 5 2 : Type)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hb_odd_integral {ν : Measure ℝ} {A M Y U D Q : ℝ → ℝ} {p W I : ℝ}
    (ia : Integrable A ν) (im : Integrable M ν) (iy : Integrable Y ν)
    (iu : Integrable U ν) (id' : Integrable D ν) (iq : Integrable Q ν)
    (h : ∀ᵐ t ∂ν, A t + 2.40 * M t + (1.4 * U t + 5.6 * Y t) + D t ≤ Q t)
    (hi : -(3.26 + 5.76 * p ^ 2) * W -
        1.4 * (∫ t, U t ∂ν) - 5.6 * (∫ t, Y t ∂ν) ≤ I + ∫ t, D t ∂ν) :
    (∫ t, A t ∂ν) + 2.40 * (∫ t, M t ∂ν) - (3.26 + 5.76 * p ^ 2) * W ≤
      (∫ t, Q t ∂ν) + I := by
  have i₁ : Integrable (fun t => A t + 2.40 * M t) ν := ia.add (im.const_mul _)
  have i₂ : Integrable (fun t => 1.4 * U t + 5.6 * Y t) ν :=
    (iu.const_mul _).add (iy.const_mul _)
  have i₃ : Integrable (fun t => A t + 2.40 * M t + (1.4 * U t + 5.6 * Y t)) ν :=
    i₁.add i₂
  have i₄ : Integrable (fun t => A t + 2.40 * M t + (1.4 * U t + 5.6 * Y t) + D t) ν :=
    i₃.add id'
  have he := integral_mono_ae i₄ iq h
  rw [integral_add i₃ id', integral_add i₁ i₂, integral_add ia (im.const_mul _),
    integral_add (iu.const_mul _) (iy.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at he
  linarith only [he, hi]

private theorem hb_odd_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} (hy : y 0 = 0) {t : ℝ} (ht : t ≠ 0) :
    dslope y 0 t = (1 / t) • y t := by
  rw [dslope_of_ne y ht, slope_def_module, hy, sub_zero, sub_zero, one_div]

private theorem hb_odd_subst {p r : ℝ} (hp : p ≤ 1) (hr : 0 ≤ r)
    {L : 𝔽 →ₗᵢ[ℝ] 𝓔} (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5)
    (y Y : 𝓔) (t : ℝ) {s : ℝ} {R : 𝓔} (hs : r ^ 2 = s) (hR : R = (1 / t) • y) :
    let b := fun i => (↑(y i) : 𝓛)
    let X := fun i => (↑(Y i) : 𝓛)
    let T := X - (1 / t) • b
    let P := (selfModeU 2)⁻¹ • ∑ k, degreeStep 5 3 k (b k)
    let U := (selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (b k)
    let M := ∑ k, ‖b k‖ ^ 2
    let W := selfOCZ r * ‖P‖ ^ 2 + (selfOCZ r + 6.12 + 12.67 * s) *
      (M - ‖P‖ ^ 2 - ‖U‖ ^ 2) + selfOCY r * ‖U‖ ^ 2
    W + 2.40 * M + (1.4 * ‖L.toContinuousLinearMap.adjoint y‖ ^ 2 + 5.6 * ‖y‖ ^ 2) +
      (6.3536 + 1.14 * s) * ‖Y - R‖ ^ 2 ≤ selfHBForm true p r b T := by
  subst s R
  exact self_hb_odd_lift hp hr hl y Y t

private theorem hb_odd_ae (a : 𝔼) (ha : ‖a‖ = 1) {p : ℝ} (hp : p ≤ 1)
    {L : 𝔽 →ₗᵢ[ℝ] 𝓔} (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5)
    {y Y : ℝ → 𝓔} (hy₀ : y 0 = 0) :
    let x := fun t i => (↑(y t i) : 𝓛)
    let X := fun t i => (↑(Y t i) : 𝓛)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let B₀ := fun t => 6.3536 + 1.14 * s t
    let U := fun t => L.toContinuousLinearMap.adjoint (y t)
    let P₂ := fun t => (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (x t k))
    let U₂ := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (x t k))
    let M := fun t => ∑ k, ‖x t k‖ ^ 2
    let W₂ := fun t => selfOCZ (r t) * ‖P₂ t‖ ^ 2 +
      (selfOCZ (r t) + 6.12 + 12.67 * s t) *
        (M t - ‖P₂ t‖ ^ 2 - ‖U₂ t‖ ^ 2) + selfOCY (r t) * ‖U₂ t‖ ^ 2
    let R := fun t => X t - (1 / t) • x t
    let Q := fun t => selfHBForm true p (r t) (x t) (R t)
    ∀ᵐ t ∂ν, W₂ t + 2.40 * M t + (1.4 * ‖U t‖ ^ 2 + 5.6 * ‖y t‖ ^ 2) +
      B₀ t * ‖Y t - dslope y 0 t‖ ^ 2 ≤ Q t := by
  intro x X ν s r B₀ U P₂ U₂ M W₂ R Q
  filter_upwards [self_pair_ae a ha, (self_angular_poles a ha).1] with t hn ht'
  exact hb_odd_subst hp (Real.sqrt_nonneg (s t)) hl (y t) (Y t) t (Real.sq_sqrt ht'.le)
    (hb_odd_slope hy₀ hn)

private theorem hb_odd_kinetic (a : 𝔼) (ha : ‖a‖ = 1)
    {y Y : ℝ → 𝓔} (cy : ContinuousOn y (Icc (-1) 1)) (cY : ContinuousOn Y (Icc (-1) 1))
    (dy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let B₀ := fun t => 6.3536 + 1.14 * s t
    Integrable (fun t => B₀ t * ‖Y t - dslope y 0 t‖ ^ 2) ν := by
  intro ν s B₀
  have cq : ContinuousOn (dslope y 0) (Icc (-1) 1) :=
    (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2
      ⟨cy, (dy 0 (by norm_num)).differentiableAt⟩
  have cb : ContinuousOn B₀ (Icc (-1) 1) := by unfold B₀ s; fun_prop
  exact self_pair_integrable a ha (cb.mul ((cY.sub cq).norm.pow 2))

private theorem hb_odd_estimate (a : 𝔼) (ha : ‖a‖ = 1) {p : ℝ} (hp : p ≤ 1)
    {L : 𝔽 →ₗᵢ[ℝ] 𝓔} (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5)
    {y Y : ℝ → 𝓔} (cy : ContinuousOn y (Icc (-1) 1)) (cY : ContinuousOn Y (Icc (-1) 1))
    (hy₀ : y 0 = 0) (dy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t)
    {J F : ℝ} :
    let x := fun t i => (↑(y t i) : 𝓛)
    let X := fun t i => (↑(Y t i) : 𝓛)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let B₀ := fun t => 6.3536 + 1.14 * s t
    let U := fun t => L.toContinuousLinearMap.adjoint (y t)
    let P₂ := fun t => (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (x t k))
    let U₂ := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (x t k))
    let M := fun t => ∑ k, ‖x t k‖ ^ 2
    let W₂ := fun t => selfOCZ (r t) * ‖P₂ t‖ ^ 2 +
      (selfOCZ (r t) + 6.12 + 12.67 * s t) *
        (M t - ‖P₂ t‖ ^ 2 - ‖U₂ t‖ ^ 2) + selfOCY (r t) * ‖U₂ t‖ ^ 2
    let R := fun t => X t - (1 / t) • x t
    let Q := fun t => selfHBForm true p (r t) (x t) (R t)
    ContinuousOn x (Icc (-1) 1) → Integrable Q ν →
    -(3.26 + 5.76 * p ^ 2) * F - 1.4 * (∫ t, ‖U t‖ ^ 2 ∂ν) -
      5.6 * (∫ t, ‖y t‖ ^ 2 ∂ν) ≤ J + (∫ t, B₀ t * ‖Y t - dslope y 0 t‖ ^ 2 ∂ν) →
    Integrable W₂ ν ∧ Integrable M ν ∧
      (∫ t, W₂ t ∂ν) + 2.40 * (∫ t, M t ∂ν) - (3.26 + 5.76 * p ^ 2) * F ≤
        (∫ t, Q t ∂ν) + J := by
  intro x X ν s r B₀ U P₂ U₂ M W₂ R Q cx iq hi
  have iw : Integrable W₂ ν := self_pair_integrable a ha (self_oc_three_weights cx cx).2
  have im : Integrable M ν := self_pair_integrable a ha
    (continuousOn_finsetSum _ fun k _ => (continuousOn_pi.mp cx k).norm.pow 2)
  have iy : Integrable (fun t => ‖y t‖ ^ 2) ν := self_pair_integrable a ha (cy.norm.pow 2)
  have iu : Integrable (fun t => ‖U t‖ ^ 2) ν := self_pair_integrable a ha
    ((L.toContinuousLinearMap.adjoint.continuous.comp_continuousOn cy).norm.pow 2)
  have ik := hb_odd_kinetic a ha cy cY dy
  have h := hb_odd_ae a ha hp hl (Y := Y) hy₀
  exact ⟨iw, im, hb_odd_integral iw im iy iu ik iq h hi⟩

/-- The odd row after adding the two signed pairings of angular degrees zero and two. -/
theorem self_hb_odd_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (K : 𝕄) (hs : Kᵀ = K) (ht : K.trace = 0)
    {p : ℝ} (hp : p ≤ 1) (hk : ‖K‖ ≤ 7.114 * p)
    {L : 𝔽 →ₗᵢ[ℝ] 𝓔} (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - (-1 : ℝ) • d (-t) w)
    let x := fun t k => harmonicProj 5 2 (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 2 (fun η : 𝕋 => D t η k)
    let y := fun t => WithLp.toLp 2 (fun k : Fin 6 => (⟨x t k, harmonicProj_mem 5 2 _⟩ : 𝓗))
    let G := fun t => degreePart 5 2 (F t)
    let H := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let W := fun t => WithLp.toLp 2 (fun i => (H t i - H (-t) i) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let V := fun t => 30.15375 * s t - 3.2385 * s t ^ 2 - 0.14025 * s t ^ 3
    let A := fun t => ∫ η : 𝕋, selfAKTheta K η * ⟪W t, G t η⟫ ∂σ
    let U := fun t => L.toContinuousLinearMap.adjoint (y t)
    let I := fun t => 2 * r t * A t - Real.sqrt 5 / 3 * V t * ⟪W t, U t⟫
    let P₂ := fun t => (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (x t k))
    let U₂ := fun t => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (x t k))
    let M := fun t => ∑ k, ‖x t k‖ ^ 2
    let W₂ := fun t => selfOCZ (r t) * ‖P₂ t‖ ^ 2 +
      (selfOCZ (r t) + 6.12 + 12.67 * s t) *
        (M t - ‖P₂ t‖ ^ 2 - ‖U₂ t‖ ^ 2) + selfOCY (r t) * ‖U₂ t‖ ^ 2
    let R := fun t => X t - (1 / t) • x t
    let Q := fun t => selfHBForm true p (r t) (x t) (R t)
    Integrable W₂ ν ∧ Integrable M ν ∧ Integrable Q ν ∧ Integrable I ν ∧
      (∫ t, W₂ t ∂ν) + 2.40 * (∫ t, M t ∂ν) -
        (3.26 + 5.76 * p ^ 2) * (∫ t, s t * ‖W t‖ ^ 2 ∂ν) ≤
        (∫ t, Q t ∂ν) + ∫ t, I t ∂ν := by
  intro B a r Z q d F D x X y G H W ν s V A U I P₂ U₂ M W₂ R Q
  let Y := fun t => WithLp.toLp 2 (fun k : Fin 6 => (⟨X t k, harmonicProj_mem 5 2 _⟩ : 𝓗))
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨cx, cX, dx⟩ := self_ec_profile hu e f (-1) 2
  obtain ⟨cy, cY, -, dy⟩ := self_oc_field hu e f
  have hx₀ : x 0 = 0 := self_hb_equator q 2
  have hy₀ : y 0 = 0 := by
    refine PiLp.ext fun i => Subtype.ext ?_
    exact congrFun hx₀ i
  have iq : Integrable Q ν := self_hb_adjusted a ha p cx cX hx₀ dx
  obtain ⟨ii, hi⟩ := self_oc_two_link hu hA K hs ht hk hl
  obtain ⟨iw, im, he⟩ := hb_odd_estimate a ha hp hl (y := y) (Y := Y) cy cY hy₀ dy
    (J := ∫ t, I t ∂ν) (F := ∫ t, s t * ‖W t‖ ^ 2 ∂ν) cx iq hi
  exact ⟨iw, im, iq, ii, he⟩

end HarmonicMap
