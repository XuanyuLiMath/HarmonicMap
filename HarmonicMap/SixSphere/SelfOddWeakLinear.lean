module

public import HarmonicMap.SixSphere.SelfOddWeakPair
import HarmonicMap.Analysis.L2Parseval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear terms on the weak target in (RE7)

III.3B.4, `main.tex` lines 12372–12422. The deviations sum to zero,
so the weighted strong diagonal only sees the trace-free part of the
lowered cubic. Apply Cauchy–Schwarz there and use the separate
normalization of the seventh slice.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ
local notation "L" => Fin.last 6

private theorem odd_weak_linear_scalar {a b α m t u N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ^ 2 = 231 / 2 * (3 / 2 * t ^ 2)) (hb' : b ^ 2 = 231 / 2 * (3 * N))
    (hu : u ^ 2 ≤ 7 * m ^ 2 * N) :
    α * (11.5 * t - 18 * u) ≤
      Real.sqrt (0.764 * α ^ 2) * a + Real.sqrt (6.55 * α ^ 2 * m ^ 2) * b := by
  rw [mul_sub, sub_eq_add_neg]
  apply add_le_add
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), ha']
    linarith only [sq_nonneg (α * t)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), hb']
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg α), sq_nonneg (α * u)]

/-- Bound the signed weak pairing by the masses of angular degrees zero and two. -/
theorem self_odd_weak_linear (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (δ : Fin 6 → ℝ)
    {α : ℝ} {P φ : 𝓛}
    (hp : ⇑P =ᵐ[μ] fun ξ => α * (11.5 * ⟪(ξ : 𝔼), e L⟫ *
      (⟪(ξ : 𝔼), e L⟫ ^ 2 - 1 / 3) -
      18 * ⟪(ξ : 𝔼), e L⟫ * (∑ i : Fin 6, δ i * ⟪(ξ : 𝔼), e i.castSucc⟫ ^ 2)))
    (hφ : φ ∈ sphericalHarmonic 6 3) (hs : ∑ i, δ i = 0)
    {m : ℝ} (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2) :
    let F := fun i j k => dirStep 6 0 (e k) (dirStep 6 1 (e j) (dirStep 6 2 (e i) φ))
    let A := fun i j : Fin 6 => F i.castSucc j.castSucc L
    let z := F L L L
    let B := fun i j => A i j + (if i = j then (6 : ℝ)⁻¹ • z else 0)
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a ^ 2 = 231 / 2 * (3 / 2 * ‖z‖ ^ 2) →
      b ^ 2 = 231 / 2 * (3 * (∑ i, ∑ j, ‖B i j‖ ^ 2)) →
      ⟪P, φ⟫ ≤ Real.sqrt (0.764 * α ^ 2) * a + Real.sqrt (6.55 * α ^ 2 * m ^ 2) * b := by
  intro F A z B a b ha hb ha' hb'
  let t := fun i => ∫ ξ, ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e L⟫ * φ ξ ∂μ
  let g := fun i : Fin 6 => t i.castSucc + (6 : ℝ)⁻¹ * t L
  have hz : (⇑z =ᵐ[μ] fun _ => t L) ∧ ‖z‖ ^ 2 = t L ^ 2 := self_odd_triple e hφ L L L
  have he (i : Fin 6) : ‖B i i‖ ^ 2 = g i ^ 2 := by
    have hi : ⇑(A i i) =ᵐ[μ] fun _ => t i.castSucc :=
      (self_odd_triple e hφ i.castSucc i.castSucc L).1
    have hg : ⇑(B i i) =ᵐ[μ] fun _ => g i := by
      filter_upwards [Lp.coeFn_add (A i i) ((6 : ℝ)⁻¹ • z), Lp.coeFn_smul (6 : ℝ)⁻¹ z,
        hi, hz.1] with ξ h₁ h₂ h₃ h₄
      unfold B g
      rw [ite_eq_left rfl, h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄]
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hg hg]
    simp [sq]
  have hsum : (∑ i : Fin 6, δ i * t i.castSucc) = ∑ i, δ i * g i := by
    simp only [g, mul_add, sum_add_distrib, ← sum_mul, hs, zero_mul, add_zero]
  have hp' : ⟪P, φ⟫ = α * (11.5 * t L - 18 * ∑ i : Fin 6, δ i * t i.castSucc) :=
    self_odd_weak_pair e δ hp hφ
  rw [hp', hsum]
  rw [hz.2] at ha'
  refine odd_weak_linear_scalar ha hb ha' hb' ?_
  refine (sum_mul_sq_le_sq_mul_sq univ δ g).trans ?_
  rw [hδ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun i _ => ?_
  rw [← he]
  exact single_le_sum (f := fun j => ‖B i j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

end HarmonicMap
