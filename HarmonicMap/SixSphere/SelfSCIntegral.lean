module

public import HarmonicMap.Defs.SelfSC
public import HarmonicMap.SixSphere.SelfWRIntegral
public import HarmonicMap.SixSphere.SelfEvenRadius
public import HarmonicMap.SixSphere.SelfAngularAffine
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Integrating the affine test error

III.5C.3 of `main.tex`. Isolate the two singular terms at the poles.
All remaining powers have nonnegative exponents and use the
polynomial integral from (WR).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Integrate a polynomial in the radius divided by the squared radius. -/
theorem self_sc_integral (a : 𝔼) (ha : ‖a‖ = 1) (P : ℝ → ℝ) (p q : ℝ)
    (n : ℕ) (c : ℕ → ℝ) (V : ℝ → ℝ)
    (hp : ∀ x : ℝ, P x = p + q * x + x ^ 2 * ∑ j ∈ Finset.range n, c j * x ^ j)
    (hv : ∀ M, p * (5 / 4) + q * (6 / 5 * M) +
      (∑ j ∈ Finset.range n, c j * selfWRMoment M j) = V M) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    Integrable (fun t => P (r t) / s t) ν ∧
      (∫ t, P (r t) / s t ∂ν) = V (75 * Real.pi / 256) := by
  intro ν s r
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  let Q := fun x : ℝ => ∑ j ∈ Finset.range n, c j * x ^ j
  let y := fun t => (r t)⁻¹
  obtain ⟨_, hy, _, h₁, _, h₂, hs⟩ := self_even_radius a ha
  have hi : Integrable (fun t => p * y t ^ 2) ν := hy.integrable_sq.const_mul p
  have hj : Integrable (fun t => q * y t) ν := (hy.integrable (by norm_num)).const_mul q
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hk : Integrable (fun t => Q (r t)) ν :=
    self_pair_integrable a ha (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (cr.pow j)).continuousOn
  have he : (fun t => P (r t) / s t) =ᵐ[ν]
      (fun t => p * y t ^ 2 + q * y t + Q (r t)) := by
    filter_upwards [hs] with t ht
    have hr : r t ≠ 0 := left_ne_zero_of_mul_eq_one ht.2
    have hrs : r t ^ 2 = s t := ht.1
    dsimp only [y, Q]
    rw [← hrs, hp]
    field_simp
  have hi' : Integrable (fun t => p * y t ^ 2 + q * y t) ν := hi.add hj
  refine ⟨(hi'.add hk).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hi' hk, integral_add hi hj,
    integral_const_mul, integral_const_mul]
  change (∫ t, y t ^ 2 ∂ν) = 5 / 4 at h₂
  change (∫ t, y t ∂ν) = 6 / 5 * (75 * Real.pi / 256) at h₁
  rw [h₂, h₁, ← hv]
  exact congrArg (_ + ·) (self_wr_polynomial_integral a ha n c).1

end HarmonicMap
