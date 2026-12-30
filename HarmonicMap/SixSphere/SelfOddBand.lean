module

public import HarmonicMap.Analysis.BandOperator
public import HarmonicMap.SixSphere.SelfREWeight
public import HarmonicMap.Sphere.DirStepSums
import HarmonicMap.Analysis.QuadraticLadder
import Mathlib.Tactic.Linarith

/-!
# Joint bound on the scalar terms of a tail

III.3B.1, `main.tex` lines 12192–12203. The difference of the
upper bound and the scalar multiplier is positive semidefinite.
The tridiagonal estimate applies before summing over target rows.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem odd_band_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →L[ℝ] E) {K : ℝ} (hQ : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫)
    (hk : ∀ x, ⟪Q x, x⟫ ≤ K * ‖x‖ ^ 2)
    (v : ℕ → E) (ho : ∀ i j, i < j → ⟪v i, v j⟫ = 0)
    (hb : ∀ i j, i + 2 ≤ j → ⟪Q (v i), v j⟫ = 0) (n : ℕ) :
    0 ≤ (∑ i ∈ range (n + 1), (K * ‖v i‖ ^ 2 - ⟪Q (v i), v i⟫)) -
      2 * ∑ i ∈ range n, ⟪Q (v i), v (i + 1)⟫ := by
  let R := K • ContinuousLinearMap.id ℝ E - Q
  have he (x y) : ⟪R x, y⟫ = K * ⟪x, y⟫ - ⟪Q x, y⟫ := by
    change ⟪K • x - Q x, y⟫ = _
    rw [inner_sub_left, real_inner_smul_left]
  have hR (x y) : ⟪R x, y⟫ = ⟪x, R y⟫ := by
    rw [real_inner_comm (R y), he, he, hQ x y, real_inner_comm x y, real_inner_comm (Q y)]
  have hp (x) : 0 ≤ ⟪R x, x⟫ := by
    rw [he, real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (hk x)
  have hv (i j : ℕ) (h : i + 2 ≤ j) : ⟪R (v i), v j⟫ = 0 := by
    rw [he, ho i j (by omega), hb i j h, mul_zero, sub_zero]
  have hr := tridiagonal_nonneg hR hp hv (p := fun _ => 1) (κ := fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => by norm_num) n
  have ho' (i) := ho i (i + 1) (Nat.lt_succ_self _)
  simpa only [one_mul, he, real_inner_self_eq_norm_sq, ho', mul_zero, zero_sub,
    sum_neg_distrib, mul_neg, ← sub_eq_add_neg] using hr

private theorem odd_band_max (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {K : ℝ} {W : Fin 7 → ℝ} (hw : ∀ i, W i ≤ K) (r : 𝓛) :
    ⟪quadraticOp (fun i => sphereMul 6 (e i)) W r, r⟫ ≤ K * ‖r‖ ^ 2 := by
  have hm := fun i => sphere_harmonicLadder (e.norm_eq_one i)
  rw [inner_quadraticOp hm]
  have hs : ∑ i, ⟪sphereMul 6 (e i) r, sphereMul 6 (e i) r⟫ = ‖r‖ ^ 2 := by
    calc
      _ = ∑ i, ⟪r, sphereMul 6 (e i) (sphereMul 6 (e i) r)⟫ :=
        Finset.sum_congr rfl fun i _ => (hm i).symm r _
      _ = _ := by rw [← inner_sum, sum_sphereMul_sphereMul_basis, real_inner_self_eq_norm_sq]
  rw [← hs, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i)
    (by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)

/-- Joint tail bound for any starting degree, without an endpoint pairing. -/
theorem self_odd_band (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {K : ℝ} {w : Fin 7 → ℝ} (hw : ∀ i, w i ≤ K)
    (V : ℕ → Fin 7 → 𝓛) {l : ℕ} (hv : ∀ i r, V i r ∈ sphericalHarmonic 6 (2 * i + l))
    (n : ℕ) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) w
    (∑ i ∈ range (n + 1), ∑ r, ⟪Q (V i r), V i r⟫) +
      2 * (∑ i ∈ range n, ∑ r, ⟪Q (V i r), V (i + 1) r⟫) ≤
      K * (∑ i ∈ range (n + 1), ∑ r, ‖V i r‖ ^ 2) := by
  intro Q
  have hm := fun i => sphere_harmonicLadder (e.norm_eq_one i)
  have ho (r) (i j : ℕ) (h : i < j) : ⟪V i r, V j r⟫ = 0 :=
    (hm 0).inner_eq_zero (hv i r) (hv j r) (by omega)
  have hb (r) (i j : ℕ) (h : i + 2 ≤ j) : ⟪Q (V i r), V j r⟫ = 0 := by
    have hz : (sphericalHarmonic 6 (2 * j + l)).starProjection (Q (V i r)) = 0 :=
      starProjection_quadraticOp_eq_zero hm w (hv i r) (by omega) (by omega) (by omega)
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal] at hz
    rw [real_inner_comm]
    exact hz _ (hv j r)
  rw [sum_comm (s := range (n + 1)), sum_comm (s := range n), sum_comm (s := range (n + 1)),
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  have h := odd_band_form Q (quadraticOp_symm hm w) (odd_band_max e hw)
    (fun i => V i r) (ho r) (hb r) n
  rw [sum_sub_distrib, ← mul_sum] at h
  linarith only [h]

/-- Uniform upper bound of the diagonal coefficients, in units of Eⱼ. -/
theorem self_odd_weight {δ : Fin 6 → ℝ} (hd : ∀ i, |δ i| < 0.587) (i : Fin 7) :
    selfREWeight δ i ≤ 9.86 := by
  induction i using Fin.lastCases with
  | last =>
    simp only [selfREWeight, Fin.lastCases_last]
    norm_num
  | cast i =>
    simp only [selfREWeight, Fin.lastCases_castSucc]
    linarith only [(abs_lt.mp (hd i)).1]

end HarmonicMap
