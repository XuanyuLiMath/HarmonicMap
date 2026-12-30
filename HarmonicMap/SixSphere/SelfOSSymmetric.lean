module

public import HarmonicMap.SixSphere.SelfOSMixed
public import HarmonicMap.SixSphere.SelfOSSplit
public import HarmonicMap.SixSphere.SelfOSGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Payment of the odd symmetric square

III.5F.4 of `main.tex`. Use the first projection for
the derivative gap and the second projection for the
contribution of (5F.5).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- One entry of (5F.3) plus (5F.5) is nonnegative. -/
theorem self_os_symmetric (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let B := 4.52 - 2.23 * p ^ 2
    let C := 5.64 - 6.70 * p
    let c := -0.734 + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2
    let t₀ := min 2.45 (3.52 - 2.14 * p)
    let u := 0.17 * p ^ 2 / (1 - 0.86 * p ^ 2)
    let Z := ∫ t, t * r t * f t ∂ν
    let H := fun t => 3 * (D t - 1 / t * f t) ^ 2 +
      (selfOSPotential (r t) + C * r t + c - B * (t ^ 2 / 4)) * f t ^ 2
    Integrable H ν ∧
      0 ≤ (∫ t, H t ∂ν) + 0.8 * u * (∫ t, f t ^ 2 ∂ν) + t₀ * u * (21 / 2 * Z ^ 2) := by
  intro ν r B C c t₀ u Z H
  let e := fun t => 2 * (t / r t)
  let z := fun t => t * r t
  let b := ∫ t, e t * f t ∂ν
  let R := fun t => f t - b * e t
  let X := ∫ t, R t ^ 2 ∂ν
  let y := ∫ t, z t * R t ∂ν
  let K := fun t => D t - 1 / t * f t
  let Q := fun t => (selfOSPotential (r t) + C * r t - B * (t ^ 2 / 4)) * f t ^ 2
  have hx : 0 ≤ X := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨ie, iz, he₂, hez, hz₂, -⟩ := self_os_center a ha
  have if' : MemLp f 2 ν := self_gap_mem a ha hf
  obtain ⟨-, -, ef, ez, hy⟩ := self_os_decompose ie iz if' he₂ hez hz₂
  change (∫ t, f t ^ 2 ∂ν) = b ^ 2 + X at ef
  change Z = 2 / 7 * b + y at ez
  change y ^ 2 ≤ 2 / 147 * X at hy
  obtain ⟨ik, hk⟩ := self_os_gap a ha hf hD he hd
  change 4 * X ≤ ∫ t, K t ^ 2 ∂ν at hk
  change Integrable (fun t => K t ^ 2) ν at ik
  obtain ⟨iq, hq⟩ := self_os_mixed a ha hf hp hp'
  change Integrable Q ν at iq
  have hh : H = fun t => 3 * K t ^ 2 + Q t + c * f t ^ 2 := by
    funext t
    unfold H K Q
    ring
  have ih : Integrable (fun t => 3 * K t ^ 2 + Q t) ν := (ik.const_mul _).add iq
  rw [hh]
  refine ⟨ih.add (if'.integrable_sq.const_mul c), ?_⟩
  rw [integral_add ih (if'.integrable_sq.const_mul c),
    integral_add (ik.const_mul _) iq, integral_const_mul, integral_const_mul, ef, ez]
  apply self_os_split hp hp' hx hy
  have hv := (self_os_inputs a ha).2.2.2.2.2.2.1
  have hq' := mul_le_mul_of_nonneg_right (self_os_round hp hp' hv) (sq_nonneg b)
  let V := ∫ t, e t ^ 2 * selfOSPotential (r t) ∂ν
  change V * b ^ 2 + C * (15 * Real.pi / 64) * b ^ 2 - 3 * B / 28 * b ^ 2 -
    (2.44 + 1.06 + 1.13) * X - 2 * (0.53 + 0.172 * |C| + 0.0585 * B) * |b| * Real.sqrt X ≤
      (∫ t, Q t ∂ν) at hq
  change (-1.39 + 0.7363 * C) * b ^ 2 ≤ (V + C * (15 * Real.pi / 64) - 0.734) * b ^ 2 at hq'
  unfold C B at hq
  unfold C at hq'
  have hc : -0.734 ≤ c := by unfold c; linarith only [sq_nonneg p]
  have hX := mul_le_mul_of_nonneg_right hc hx
  unfold c at hX ⊢
  linarith only [hq, hk, hq', hX]

end HarmonicMap
