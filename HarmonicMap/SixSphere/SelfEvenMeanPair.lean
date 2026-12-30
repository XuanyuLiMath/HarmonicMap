module

public import HarmonicMap.Defs.SelfEvenCore
import HarmonicMap.SixSphere.SelfEvenEntry
import HarmonicMap.SixSphere.SelfREPairing
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Analysis.QuadraticLadder
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairing the mean with the zonal and strong quadratics

III.3C.4, `main.tex` lines 12600–12629. The trace-free identity
extracts the centered square on the last axis. The remaining
diagonal weights sum to zero and the skew array has zero diagonal,
so both pair only with entries of the strong core.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_mean_entry (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {u : 𝓛} {z : ℝ} (hu : ⇑u =ᵐ[sphereMeasure 𝔼] fun _ => z) (φ : 𝓛) (i j : Fin 7) :
    ⟪sphereMul 6 (e i) (sphereMul 6 (e j) u), φ⟫ =
      z * selfEvenEntry e φ i j / Real.sqrt (63 / 2) := by
  rw [inner_eq_integral_of_aeeq _ _ (coeFn_sphereMul 6 (e i) (sphereMul 6 (e j) u))
    Filter.EventuallyEq.rfl, selfEvenEntry, mul_div_assoc,
    mul_div_cancel_left₀ _ (by positivity : Real.sqrt (63 / 2) ≠ 0), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sphereMul 6 (e j) u, hu] with ξ h₁ h₂
  rw [h₁, h₂]
  ring

private theorem even_mean_diag (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {u : 𝓛} {z : ℝ} (hu : ⇑u =ᵐ[sphereMeasure 𝔼] fun _ => z) (c : Fin 7 → ℝ) (φ : 𝓛) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) c u, φ⟫ =
      z * (∑ i, c i * selfEvenEntry e φ i i) / Real.sqrt (63 / 2) := by
  rw [quadraticOp_apply, sum_inner, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, even_mean_entry e hu φ i i, ← mul_div_assoc, mul_left_comm]

private theorem even_mean_weights (δ : Fin 6 → ℝ) (hδ : ∑ i, δ i = 0)
    (x y : Fin 7 → ℝ) (a : ℝ) (hx : ∑ i, x i = 0)
    (hy : ∀ i : Fin 6, y i.castSucc = x i.castSucc + a) :
    let cW : Fin 7 → ℝ := Fin.lastCases 0 (fun i => -18 * δ i)
    (∑ i, selfREWeight δ i * x i) = 11.5 * x (Fin.last 6) + ∑ i, cW i * y i := by
  intro cW
  have he (i : Fin 6) : selfREWeight δ i.castSucc * x i.castSucc =
      cW i.castSucc * y i.castSucc + (-11.5 / 7) * x i.castSucc + 18 * a * δ i := by
    simp only [selfREWeight, cW, Fin.lastCases_castSucc, hy]
    ring
  rw [Fin.sum_univ_castSucc] at hx
  rw [Fin.sum_univ_castSucc (n := 6), Fin.sum_univ_castSucc (n := 6)]
  simp only [he, sum_add_distrib, ← mul_sum, hδ, eq_neg_of_add_eq_zero_left hx]
  simp only [cW, selfREWeight, Fin.lastCases_last]
  ring

private theorem even_mean_skew (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (δ : Fin 6 → ℝ)
    (U : Fin 7 → 𝓛) (μ : Fin 7 → ℝ) (V G : Fin 7 → 𝓛)
    (hU : ∀ r, ⇑(U r) =ᵐ[sphereMeasure 𝔼] fun _ => μ r)
    (hG : ∀ r (i j : Fin 6), selfEvenEntry e (G r) i.castSucc j.castSucc =
      selfEvenCore e V r i j) (r : Fin 7) :
    ⟪selfRESkew e (selfREArray δ) U r, V r⟫ =
      ⟪selfRESkew e (selfREArray δ) U r, G r⟫ := by
  simp only [selfRESkew, sum_inner, real_inner_smul_left]
  refine sum_congr rfl fun i _ => ?_
  rw [even_mean_entry e (hU i) (V r), even_mean_entry e (hU i) (G r)]
  induction i using Fin.lastCases with
  | last => simp only [selfREArray, Fin.lastCases_last, zero_mul]
  | cast i =>
    induction r using Fin.lastCases with
    | last => simp only [selfREArray, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul]
    | cast r =>
      by_cases hr : r = i
      · subst r
        simp only [selfREArray, Fin.lastCases_castSucc, sub_self, zero_mul]
      · rw [hG, selfEvenCore, ite_eq_right hr, add_zero]

/-- In the mean pairing the entire zonal contribution comes from the last diagonal entry. -/
theorem self_even_mean_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (δ : Fin 6 → ℝ)
    (hδ : ∑ i, δ i = 0) (h : ℝ) (U : Fin 7 → 𝓛) (μ : Fin 7 → ℝ) (V G : Fin 7 → 𝓛)
    (hU : ∀ r, ⇑(U r) =ᵐ[sphereMeasure 𝔼] fun _ => μ r)
    (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hG : ∀ r (i j : Fin 6), selfEvenEntry e (G r) i.castSucc j.castSucc =
      selfEvenCore e V r i j) :
    let cW : Fin 7 → ℝ := Fin.lastCases 0 (fun i => -18 * δ i)
    ∀ r, ⟪selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) h U r, V r⟫ =
      11.5 * μ r * selfEvenEntry e (V r) (Fin.last 6) (Fin.last 6) / Real.sqrt (63 / 2) +
      ⟪selfREField e (Matrix.diagonal cW) (selfREArray δ) h U r, G r⟫ := by
  intro cW r
  have he := even_mean_weights δ hδ (fun i => selfEvenEntry e (V r) i i)
    (fun i => selfEvenEntry e (G r) i i) (selfEvenAxis e V r) (self_even_entry_trace e (hV r))
    (fun i => by rw [hG, selfEvenCore, ite_eq_left rfl])
  simp only [self_re_field_diagonal, inner_sub_left, real_inner_smul_left,
    even_mean_diag e (hU r), even_mean_skew e δ U μ V G hU hG r]
  rw [he]
  unfold cW
  ring

end HarmonicMap
