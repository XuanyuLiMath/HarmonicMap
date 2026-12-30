module

public import HarmonicMap.SixSphere.SelfOSSymmetric
public import HarmonicMap.SixSphere.SelfAKApply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The projected estimate for the symmetric matrix

III.5F.4 of `main.tex`. Apply the same coefficient and
the same two radial projections to all thirty-six entries
of the normalized symmetric matrix.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem os_sum_integral {ν : Measure ℝ} {F : ℝ → ℝ}
    (g : Fin 6 → Fin 6 → ℝ → ℝ) (hg : ∀ i j, Integrable (g i j) ν)
    (he : ∀ t, F t = ∑ i, ∑ j, g i j t) :
    Integrable F ν ∧ (∫ t, F t ∂ν) = ∑ i, ∑ j, ∫ t, g i j t ∂ν := by
  have h (i) : Integrable (fun t => ∑ j, g i j t) ν :=
    integrable_finsetSum _ fun j _ => hg i j
  rw [show F = fun t => ∑ i, ∑ j, g i j t from funext he]
  refine ⟨integrable_finsetSum _ fun i _ => h i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h i]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hg i j

/-- Inequality (5F.3) with the full payment in (5F.5) in the matched frame. -/
theorem self_os_symmetric_matrix (a : 𝔼) (ha : ‖a‖ = 1) {O E : ℝ → 𝕄}
    (co : ContinuousOn O (Icc (-1) 1)) (ce : ContinuousOn E (Icc (-1) 1))
    (ho : ∀ t ∈ Icc (-1) 1, O (-t) = -O t)
    (dO : ∀ t ∈ Ioo (-1) 1, HasDerivAt O ((1 - t ^ 2)⁻¹ • E t) t)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let S := fun t => selfAKSym (O t)
    let U := fun t => selfAKSym (E t)
    let B := 4.52 - 2.23 * p ^ 2
    let C := 5.64 - 6.70 * p
    let c := -0.734 + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2
    let t₀ := min 2.45 (3.52 - 2.14 * p)
    let u := 0.17 * p ^ 2 / (1 - 0.86 * p ^ 2)
    let Z := fun i j => ∫ t, t * r t * S t i j ∂ν
    let V := fun t => selfOSPotential (r t) + C * r t + c - B * (t ^ 2 / 4)
    let H := fun t => 3 * ‖U t - (1 / t) • S t‖ ^ 2 + V t * ‖S t‖ ^ 2
    Integrable H ν ∧ 0 ≤ (∫ t, H t ∂ν) + 0.8 * u * (∫ t, ‖S t‖ ^ 2 ∂ν) +
      t₀ * u * (∑ i, ∑ j, 21 / 2 * Z i j ^ 2) := by
  intro ν r S U B C c t₀ u Z V H
  obtain ⟨A, _, _, hA, -⟩ := self_ak_frame_maps
  have cs : ContinuousOn S (Icc (-1) 1) := by
    unfold S
    rw [← hA]
    exact A.continuous.comp_continuousOn co
  have cu : ContinuousOn U (Icc (-1) 1) := by
    unfold U
    rw [← hA]
    exact A.continuous.comp_continuousOn ce
  have he (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : S (-t) = -S t := by
    unfold S
    rw [ho t ht, ← hA, map_neg]
  have hd : ∀ i j, ∀ t ∈ Ioo (-1) 1,
      HasDerivAt (fun w => S w i j) (U t i j / (1 - t ^ 2)) t := by
    unfold S U
    rw [← hA]
    exact self_ak_entry_derivative A dO
  let Q := fun i j t => S t i j ^ 2
  let F := fun i j t => 3 * (U t i j - 1 / t * S t i j) ^ 2 + V t * Q i j t
  have h (i j : Fin 6) : Integrable (F i j) ν ∧
      0 ≤ (∫ t, F i j t ∂ν) + 0.8 * u * (∫ t, Q i j t ∂ν) + t₀ * u * (21 / 2 * Z i j ^ 2) :=
    self_os_symmetric a ha (f := fun t => S t i j) (D := fun t => U t i j)
      ((continuous_id.matrix_elem i j).comp_continuousOn cs)
      ((continuous_id.matrix_elem i j).comp_continuousOn cu)
      (fun t ht => by rw [he t ht, Matrix.neg_apply]) (hd i j) hp hp'
  have iq (i j) : Integrable (Q i j) ν :=
    self_pair_integrable a ha (((continuous_id.matrix_elem i j).comp_continuousOn cs).pow 2)
  have eq := (os_sum_integral (F := fun t => ‖S t‖ ^ 2) Q iq fun t =>
    self_ak_frobenius (S t)).2
  obtain ⟨ih, eh⟩ := os_sum_integral (F := H) F (fun i j => (h i j).1) (by
    intro t
    simp only [H, F, Q, self_ak_frobenius, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib])
  refine ⟨ih, ?_⟩
  rw [eh, eq]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (h i j).2

end HarmonicMap
