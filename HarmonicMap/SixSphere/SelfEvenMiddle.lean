module

public import HarmonicMap.SixSphere.SelfEvenEntryMass
public import HarmonicMap.SixSphere.SelfEvenTest
import HarmonicMap.Analysis.QuadraticLadder
import HarmonicMap.Sphere.Ladder

/-!
# The degree-two part of a diagonal multiplier

III.3C.2, `main.tex` lines 12469–12533. Polarization computes the
pairing with an arbitrary second quadratic. Taking the centered
coordinate tests then gives each entry after projection.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Addition of quadratic matrices. -/
theorem self_even_entry_add (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (i j : Fin 7) : selfEvenEntry e (φ + ψ) i j =
      selfEvenEntry e φ i j + selfEvenEntry e ψ i j := by
  obtain ⟨p, -, hp, -⟩ := self_even_test e i j
  rw [← hp _ ((sphericalHarmonic 6 2).add_mem hφ hψ), inner_add_right, hp _ hφ, hp _ hψ]

/-- Polarized matrix formula for a trace-free scalar multiplier. -/
theorem self_even_multiplier_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) c φ, ψ⟫ =
      4 / 11 * ∑ i, c i * ∑ j, selfEvenEntry e φ i j * selfEvenEntry e ψ i j := by
  let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
  have hs : ⟪Q ψ, φ⟫ = ⟪Q φ, ψ⟫ :=
    (quadraticOp_symm (fun i => sphere_harmonicLadder (e.norm_eq_one i)) c ψ φ).trans
      (real_inner_comm _ _)
  have h := self_even_multiplier e hc ((sphericalHarmonic 6 2).add_mem hφ hψ)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hs] at h
  have he (i j) : selfEvenEntry e (φ + ψ) i j ^ 2 =
      selfEvenEntry e φ i j ^ 2 + selfEvenEntry e ψ i j ^ 2 +
        2 * (selfEvenEntry e φ i j * selfEvenEntry e ψ i j) := by
    rw [self_even_entry_add e hφ hψ]
    ring
  simp only [he, sum_add_distrib, ← mul_sum, mul_add, mul_left_comm (c _) 2] at h
  linarith only [h, self_even_multiplier e hc hφ, self_even_multiplier e hc hψ]

private theorem even_product_select (c : Fin 7 → ℝ) (T : Fin 7 → Fin 7 → ℝ)
    (i j : Fin 7) :
    (∑ k, c k * ∑ l, T k l *
      (((if k = i ∧ l = j then 1 else 0) + (if k = j ∧ l = i then 1 else 0)) / 2 -
        if k = l ∧ i = j then 1 / 7 else 0)) =
      (c i * T i j + c j * T j i) / 2 - if i = j then (∑ k, c k * T k k) / 7 else 0 := by
  have he (k l : Fin 7) : T k l *
      (((if k = i ∧ l = j then 1 else 0) + (if k = j ∧ l = i then 1 else 0)) / 2 -
        if k = l ∧ i = j then 1 / 7 else 0) =
      ((if k = i then if l = j then T k l else 0 else 0) +
        (if k = j then if l = i then T k l else 0 else 0)) / 2 -
        if i = j then (if k = l then T k l else 0) / 7 else 0 := by
    simp only [and_comm (a := k = l) (b := i = j)]
    simp only [ite_and, mul_sub, ← mul_div_assoc, mul_add, mul_ite, mul_one, mul_zero,
      ite_div, zero_div]
  simp only [he, sum_sub_distrib, ← sum_div, sum_add_distrib, ← ite_sum_zero,
    sum_ite_eq, sum_ite_eq', mem_univ, ite_true, mul_sub, ← mul_div_assoc, mul_add, mul_ite,
    mul_zero]

/-- Each normalized entry of the projection onto the quadratic harmonics. -/
theorem self_even_multiplier_entry (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {c : Fin 7 → ℝ} (hc : ∑ i, c i = 0) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2)
    (i j : Fin 7) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) c
    let T := selfEvenEntry e φ
    selfEvenEntry e ((sphericalHarmonic 6 2).starProjection (Q φ)) i j =
      2 / 11 * ((c i + c j) * T i j - if i = j then 2 / 7 * ∑ k, c k * T k k else 0) := by
  intro Q T
  obtain ⟨p, hp, htest, he⟩ := self_even_test e i j
  rw [← htest _ (Submodule.starProjection_apply_mem _ _), inner_starProjection_of_mem hp,
    real_inner_comm, self_even_multiplier_pair e hc hφ hp]
  simp only [he]
  rw [even_product_select, self_even_entry_symm e φ j i]
  unfold T
  split <;> ring

end HarmonicMap
