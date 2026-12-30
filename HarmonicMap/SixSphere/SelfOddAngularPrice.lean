module

public import HarmonicMap.SixSphere.SelfOddRaisedCutoff
import HarmonicMap.SixSphere.SelfOddAngularCutoff
import HarmonicMap.SixSphere.SelfOddAngularMass
import HarmonicMap.SixSphere.SelfOddAngularPair
import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.Sphere.HarmonicPoly
import HarmonicMap.Sphere.ParityParts
import HarmonicMap.Analysis.L2Parseval
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Round degree five and its two retained angular degrees

III.3B.3 and III.5B, `main.tex` lines 12261–12370 and 16872–16878.
Use the vanishing of the raised part in angular degree five to charge
the extra 11.2 only to the projection onto the lowering kernel.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝓛" => Lp ℝ 2 μ

/-- The round mass is the integral of the sliced mass. -/
theorem self_odd_angular_norm (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (hB : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a)
    {φ : 𝓛} {f : 𝔼 → ℝ} (hf : Continuous f) (he : ⇑φ =ᵐ[μ] fun ξ => f ξ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    Integrable (fun z => ∫ η, f (F z η) ^ 2 ∂σ) ν ∧
      (∫ z, ∫ η, f (F z η) ^ 2 ∂σ ∂ν) = ‖φ‖ ^ 2 := by
  intro ν F
  obtain ⟨hi, h⟩ := self_angular_fubini B a hB ha p hp (fun ξ => f ξ ^ 2)
    (integrable_sphere_of_continuous 6 _ ((hf.comp continuous_subtype_val).pow 2))
  refine ⟨hi.integral_prod_left, h.symm.trans ?_⟩
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq φ φ he he]
  simp only [sq]

private theorem odd_integrate_pair {ν : Measure ℝ} {X Y M N : ℝ → ℝ}
    (hx : Integrable X ν) (hy : Integrable Y ν) (hm : Integrable M ν) (hn : Integrable N ν)
    (h : ∀ z, 18.8 * X z + 30 * Y z ≤ 18.8 * M z + 11.2 * N z) :
    18.8 * (∫ z, X z ∂ν) + 30 * (∫ z, Y z ∂ν) ≤
      18.8 * ((∫ z, M z ∂ν) - ∫ z, N z ∂ν) + 30 * (∫ z, N z ∂ν) := by
  have e := integral_mono ((hx.const_mul 18.8).add (hy.const_mul 30))
    ((hm.const_mul 18.8).add (hn.const_mul 11.2)) h
  simp only [Pi.add_apply] at e
  rw [integral_add (hx.const_mul _) (hy.const_mul _),
    integral_add (hm.const_mul _) (hn.const_mul _)] at e
  simp only [integral_const_mul] at e
  linarith only [e]

private theorem odd_angular_price_core (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (hB : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a)
    {φ ψ : 𝓛} {f g : 𝔼 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ⇑φ =ᵐ[μ] fun ξ => f ξ) (he' : ⇑(φ - ψ) =ᵐ[μ] fun ξ => g ξ)
    (hz : ∀ r t : ℝ, ∀ k : ℕ, 5 ≤ k →
      harmonicProj 5 k (fun η => g (B (r • (η : 𝔽)) + t • a)) = 0) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let Y := fun k z => harmonicProj 5 k (fun η => f (F z η))
    18.8 * (∫ z, ‖Y 1 z‖ ^ 2 ∂ν) + 30 * (∫ z, ‖Y 5 z‖ ^ 2 ∂ν) ≤
          18.8 * (‖φ‖ ^ 2 - ‖ψ‖ ^ 2) + 30 * ‖ψ‖ ^ 2 := by
  intro ν F Y
  have he'' : ⇑(ψ) =ᵐ[μ] fun ξ => f ξ - g ξ := by
    have hsub := Lp.coeFn_sub φ (φ - ψ)
    rw [sub_sub_cancel] at hsub
    filter_upwards [hsub, he, he'] with ξ hs hu hv
    rw [hs, Pi.sub_apply, hv, hu]
  obtain ⟨hi, hn⟩ := self_odd_angular_norm B a hB ha p hp hf he
  obtain ⟨hi', hn'⟩ := self_odd_angular_norm B a hB ha p hp (hf.sub hg) he''
  refine le_trans ?_ (le_of_eq (congrArg₂ (fun x y : ℝ => 18.8 * (x - y) + 30 * y) hn hn'))
  refine odd_integrate_pair (self_odd_angular_mass B a f hf 1).2
    (self_odd_angular_mass B a f hf 5).2 hi hi' ?_
  intro z
  have hF : Continuous (F z) := by unfold F; fun_prop
  exact self_odd_angular_pair _ _ (hf.comp hF) (hg.comp hF) (hz _ _ _ le_rfl)

/-- The angular contribution of degrees one and five is bounded by the
degree-five term in the smooth-link form of (RE12). -/
theorem self_odd_angular_price (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (hB : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 5) :
    let J := sphericalHarmonic 6 5 ⊓ LinearMap.ker (dirStep 6 4 a).toLinearMap
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    ∃ f : 𝔼 → ℝ, Continuous f ∧ (⇑φ =ᵐ[μ] fun ξ => f ξ) ∧
      let Y := fun k z => harmonicProj 5 k (fun η => f (F z η))
      (∀ k, 5 < k → ∀ z, Y k z = 0) ∧
        18.8 * (∫ z, ‖Y 1 z‖ ^ 2 ∂ν) + 30 * (∫ z, ‖Y 5 z‖ ^ 2 ∂ν) ≤
          18.8 * (‖φ‖ ^ 2 - ‖J.starProjection φ‖ ^ 2) + 30 * ‖J.starProjection φ‖ ^ 2 := by
  intro J ν F
  obtain ⟨P, hP, -, he⟩ := exists_harmonicPoly_of_mem hφ
  let f := fun ξ : 𝔼 => MvPolynomial.eval (fun i => ξ i) P
  have hf : Continuous f := (MvPolynomial.continuous_eval P).comp (by fun_prop)
  refine ⟨f, hf, he, ?_⟩
  intro Y
  refine ⟨fun k hk z => self_odd_angular_cutoff B a _ _ hP hk, ?_⟩
  obtain ⟨g, hg, he', hz⟩ := self_odd_raised_cutoff B a hB ha hφ
  exact odd_angular_price_core B a hB ha p hp hf hg he he' hz

end HarmonicMap
