module

public import HarmonicMap.SixSphere.SelfOCAngular
public import HarmonicMap.SixSphere.SelfOCSplit
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The mixed terms on the odd average

III.5D.3 of `main.tex`. Both multipliers are tested against
the same degree-two field, with the sign from (LI).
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

private theorem oc_interaction_factor (s r a b : ℝ) (hr : r ^ 2 = s) :
    2 * r * (a - Real.sqrt 5 / 12 * r *
      (60.3075 - 6.477 * s - 0.2805 * s ^ 2) * b) =
      2 * r * a - Real.sqrt 5 / 3 *
        (30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3) * b := by
  subst s
  ring

/-- Pairing the two odd angular modes in (OC2) with the derivative in (HB). -/
theorem self_oc_interaction (a : 𝔼) (ha : ‖a‖ = 1)
    {F : ℝ → 𝔽} {P X : ℝ → 𝓔} (hf : ContinuousOn F (Icc (-1) 1))
    (hc : ContinuousOn P (Icc (-1) 1)) (hx : ContinuousOn X (Icc (-1) 1))
    (ep : ∀ t ∈ Icc (-1) 1, P (-t) = -P t)
    (dp : ∀ t ∈ Ioo (-1) 1, HasDerivAt P ((1 - t ^ 2)⁻¹ • X t) t)
    (K : 𝕄) (hs : Kᵀ = K) (ht : K.trace = 0)
    {p : ℝ} (hk : ‖K‖ ≤ 7.114 * p)
    {L : 𝔽 →ₗᵢ[ℝ] 𝓔} (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5)
    {G : ℝ → 𝕋 → 𝔽} (hg : ∀ t i, ⇑(↑(P t i) : 𝓛) =ᵐ[σ] fun η => G t η i) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let B := fun t => 6.3536 + 1.14 * s t
    let V := fun t => 30.15375 * s t - 3.2385 * s t ^ 2 - 0.14025 * s t ^ 3
    let A := fun t => ∫ η : 𝕋, selfAKTheta K η * ⟪F t, G t η⟫ ∂σ
    let Y := fun t => L.toContinuousLinearMap.adjoint (P t)
    let I := fun t => 2 * r t * A t - Real.sqrt 5 / 3 * V t * ⟪F t, Y t⟫
    (∫ t, t • F t ∂ν) = 0 → Integrable I ν ∧
      -(3.26 + 5.76 * p ^ 2) * (∫ t, s t * ‖F t‖ ^ 2 ∂ν) -
        1.4 * (∫ t, ‖Y t‖ ^ 2 ∂ν) - 5.6 * (∫ t, ‖P t‖ ^ 2 ∂ν) ≤
        (∫ t, I t ∂ν) + (∫ t, B t * ‖X t - dslope P 0 t‖ ^ 2 ∂ν) := by
  intro ν s r B V A Y I h₀
  have hp : 0 ≤ p := by linarith only [norm_nonneg K, hk]
  obtain ⟨N, hm, hn, he⟩ := self_oc_angular K hs ht hk hl
  let T := fun t => Real.sqrt 5 / 12 * r t * (60.3075 - 6.477 * s t - 0.2805 * s t ^ 2)
  let J := fun t => 2 * r t * (⟪N (F t), P t⟫ - T t * ⟪F t, Y t⟫)
  have hJ : J =ᵐ[ν] I := by
    filter_upwards [(self_angular_poles a ha).1] with t h
    unfold J I
    rw [he _ _ _ (hg t)]
    exact oc_interaction_factor _ _ _ _ (Real.sq_sqrt h.le)
  obtain ⟨iJ, hj⟩ := self_oc_split a ha hf hc hx ep dp L N hp hm hn h₀
  refine ⟨iJ.congr hJ, ?_⟩
  rw [← integral_congr_ae hJ]
  exact hj

end HarmonicMap
