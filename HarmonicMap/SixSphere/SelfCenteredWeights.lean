module

public import HarmonicMap.Defs.SixSphereArray
public import HarmonicMap.SixSphere.TestSlopes

/-!
# The negative weights of the centered variation

For the mean to degree two term in `main.tex` III.1.14, center the
coefficients before applying the fourth moment on the sphere. Their
sum vanishes, leaving the sum of their squares with factor `2 / 63`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem centered_diagonal_moment (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (A : Fin 7 → ℝ) (hA : ∑ i, A i = 0) :
    (∫ ξ, (∑ i, A i * (⟪(ξ : 𝔼), e i⟫ : ℝ) ^ 2) ^ 2 ∂μ) =
      2 / 63 * ∑ i, A i ^ 2 := by
  have hc (i : Fin 7) : Continuous fun ξ : sphere (0 : 𝔼) 1 => (⟪(ξ : 𝔼), e i⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hi (i j : Fin 7) : Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
      A i * A j * ((⟪(ξ : 𝔼), e i⟫ : ℝ) ^ 2 * ⟪(ξ : 𝔼), e j⟫ ^ 2)) μ :=
    integrable_sphere_of_continuous 6 _
      (continuous_const.mul (((hc i).pow 2).mul ((hc j).pow 2)))
  have he (ξ : sphere (0 : 𝔼) 1) :
      (∑ i, A i * (⟪(ξ : 𝔼), e i⟫ : ℝ) ^ 2) ^ 2 =
        ∑ i, ∑ j, A i * A j * ((⟪(ξ : 𝔼), e i⟫ : ℝ) ^ 2 * ⟪(ξ : 𝔼), e j⟫ ^ 2) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hm (i j : Fin 7) :
      A i * A j * ((‖e i‖ ^ 2 * ‖e j‖ ^ 2 + 2 * (⟪e j, e i⟫ : ℝ) ^ 2) / 63) =
        A i / 63 * A j + if j = i then 2 / 63 * A i ^ 2 else 0 := by
    rw [e.norm_eq_one, e.norm_eq_one, e.inner_eq_ite]
    split_ifs with h
    · subst j
      ring
    · ring
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [integral_finsetSum _ fun j _ => hi _ j, integral_const_mul,
    integral_inner_sq_mul_inner_sq, hm, Finset.sum_add_distrib, ← Finset.mul_sum, hA,
    mul_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem centered_weight_variance (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (W : Fin 7 → ℝ) :
    let F := fun ξ : 𝔼 => ∑ i, W i * (⟪ξ, e i⟫ : ℝ) ^ 2
    (∫ ξ, (F ξ - (∑ i, W i) / 7) ^ 2 ∂μ) =
      2 / 63 * ((∑ i, W i ^ 2) - (∑ i, W i) ^ 2 / 7) := by
  intro F
  let m := (∑ i, W i) / 7
  let A := fun i => W i - m
  have hA : ∑ i, A i = 0 := by
    unfold A m
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have he (ξ : sphere (0 : 𝔼) 1) : F ξ - (∑ i, W i) / 7 =
      ∑ i, A i * (⟪(ξ : 𝔼), e i⟫ : ℝ) ^ 2 := by
    have hn : ‖(ξ : 𝔼)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.property
    simp only [A, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      e.sum_sq_inner_left, hn, one_pow, mul_one, F, m]
  have hs : ∑ i, A i ^ 2 = (∑ i, W i ^ 2) - (∑ i, W i) ^ 2 / 7 := by
    have hsq (i) : A i ^ 2 = W i ^ 2 - (2 * m) * W i + m ^ 2 := by unfold A; ring
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    unfold m
    ring
  simp_rw [he]
  rw [centered_diagonal_moment e A hA, hs]

/-- The negative part of the signed diagonal correction in (J4) has
small total weight, pointwise bounds and the stated variance bound. -/
theorem self_centered_weights {x : Fin 7 → ℝ} (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 1.89)
    (T : TestCoeffs) (hp : ∀ i, -0.026 ≤ T.p i)
    (hN : ∑ i, max (-(x i * T.p i)) 0 ≤ 0.065) :
    let S := fun i => x i * T.p i
    let W := fun i => 0.31 * 0.026 * x i + 0.69 * max (-(S i)) 0
    let F := fun ξ : 𝔼 => ∑ i, W i * (⟪ξ, e i⟫ : ℝ) ^ 2
    (∑ i, W i) ≤ 0.102 ∧ (∀ i, 0 ≤ W i) ∧ (∀ i, W i ≤ 0.026 * x i) ∧
      (∀ i, W i ≤ 0.0492) ∧
      (∫ ξ, (F ξ - (∑ i, W i) / 7) ^ 2 ∂μ) ≤ 2 / 63 * (0.0492 * 0.102 - 0.102 ^ 2 / 7) := by
  intro S W F
  have hsum : ∑ i, W i ≤ 0.102 := by
    unfold W S
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]
    linarith only [hN]
  have hw (i) : 0 ≤ W i :=
    add_nonneg (mul_nonneg (by norm_num) (hx i)) (mul_nonneg (by norm_num) (le_max_right _ _))
  have hwi (i) : W i ≤ 0.026 * x i := by
    have hn : max (-(S i)) 0 ≤ 0.026 * x i := by
      refine max_le ?_ (mul_nonneg (by norm_num) (hx i))
      unfold S
      linarith only [mul_le_mul_of_nonneg_left (hp i) (hx i)]
    unfold W
    linarith only [hn]
  have hw' (i) : W i ≤ 0.0492 := by linarith only [hwi i, hX i]
  refine ⟨hsum, hw, hwi, hw', (centered_weight_variance e W).trans_le ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hsq : ∑ i, W i ^ 2 ≤ 0.0492 * ∑ i, W i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hw' i) (hw i)
  linarith only [hsq, hsum, sq_nonneg (0.102 - ∑ i, W i)]

end HarmonicMap
