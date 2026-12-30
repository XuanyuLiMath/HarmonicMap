module

public import HarmonicMap.SixSphere.SelfEvenScalarRow

/-!
# Scalar cost in both target blocks

III.3C.4, `main.tex` lines 12622–12714. The bound is uniform for
a field with any subset of its target components zero. Sum the
scalar diagonal interaction by Cauchy–Schwarz.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_scalar_sum (a d o b p : Fin 7 → ℝ) (hD : ∀ r, 0 ≤ d r)
    (A B C D K : ℝ) (hC : 0 ≤ C)
    (h : ∀ r, A * (42 * a r ^ 2) + B * d r -
        C * (Real.sqrt 42 * |a r|) * Real.sqrt (d r) + D * o r ≤ b r - p r / K) :
    A * (∑ r, 42 * a r ^ 2) + B * (∑ r, d r) -
      C * Real.sqrt (∑ r, 42 * a r ^ 2) * Real.sqrt (∑ r, d r) + D * (∑ r, o r) ≤
      (∑ r, b r) - (∑ r, p r) / K := by
  have ht := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun r => Real.sqrt 42 * |a r|) (fun r => Real.sqrt (d r))
  simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 42), sq_abs,
    Real.sq_sqrt (hD _)] at ht
  have hh := sum_le_sum (s := univ) fun r _ => h r
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum _ _ A, ← mul_sum _ _ B,
    ← mul_sum _ _ C, ← mul_sum _ _ D, ← sum_div,
    mul_assoc C] at hh
  rw [mul_assoc C]
  exact le_trans (add_le_add (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left ht hC)) le_rfl) hh

/-- Scalar projection bound with diagonal and off-diagonal norms kept separately. -/
theorem self_even_scalar_block (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let m := Real.sqrt v
    let K := 27.636 + 20.5 * m
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) W
    let a := selfEvenAxis e V
    let F := selfEvenCore e V
    let P₂ := ∑ r, 42 * a r ^ 2
    let D₂ := selfEvenDiagSq F
    let O₂ := selfEvenOffSq F
    (4.8 + 15 * ℓ + (176 / 9) ^ 2 * 0.312 * m ^ 2 / K) * P₂ +
      (23.4 * (1 - m / 0.243) + 13.08 * (m / 0.243)) * D₂ -
      2 * (1.35 * (m / 0.243)) * Real.sqrt P₂ * Real.sqrt D₂ +
      (23.4 * (1 - m / 0.243) + 17.10 * (m / 0.243)) * O₂ ≤
        (∑ r, selfEvenBase e x (V r)) -
          (∑ r, ‖(sphericalHarmonic 6 4).starProjection (Q (V r))‖ ^ 2) / K := by
  intro ℓ v δ J W m K Q a F P₂ D₂ O₂
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  refine even_scalar_sum a (fun r => ∑ i, F r i i ^ 2)
    (fun r => ∑ i, ∑ j ∈ univ.erase i, F r i j ^ 2)
    (fun r => selfEvenBase e x (V r))
    (fun r => ‖(sphericalHarmonic 6 4).starProjection (Q (V r))‖ ^ 2)
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) _ _ _ _ K (by positivity) ?_
  exact self_even_scalar_row e V hV hz hs hl₀ hl hv hv'

end HarmonicMap
