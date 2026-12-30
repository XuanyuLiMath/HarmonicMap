module

public import HarmonicMap.SixSphere.SelfRotationIdentity
public import HarmonicMap.SixSphere.SelfPairSum

/-!
# Projection of the rotation identity

III.1.18, `main.tex` lines 8655–8694. Sum the identity on each
unordered pair. Skew symmetry gives the signed sum over all indices.
The tail from degree two on is absolutely summable.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem rotation_series_sum (g : ℕ → Fin 7 → Fin 7 → ℝ)
    {b : Fin 7 → Fin 7 → ℝ} (hb : ∀ i h, b i h = -b h i)
    (hs : ∀ i k, HasSum (fun j : ℕ => (4 * (j : ℝ) + 14) * (g j i k - g j k i)) 0) :
    HasSum (fun j : ℕ => (4 * (j : ℝ) + 14) *
      (Real.sqrt 63 * ∑ i, ∑ k, b i k * g j i k)) 0 := by
  have h := hasSum_sum (s := univ) fun i _ => hasSum_sum (s := Ioi i) fun k _ =>
    (hs i k).mul_left (b i k)
  simp only [mul_zero, sum_const_zero] at h
  have h' := h.mul_left (Real.sqrt 63)
  rw [mul_zero] at h'
  refine h'.congr_fun fun j => ?_
  have hg (i) : b i i * g j i i = 0 := by
    have hi : b i i = 0 := by linarith only [hb i i]
    exact mul_eq_zero_of_left hi _
  rw [self_pair_sum (fun i k => b i k * g j i k) hg, mul_left_comm (4 * _ + 14) (Real.sqrt 63)]
  apply congrArg (Real.sqrt 63 * ·)
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hb k i]
  ring

/-- The rotation identity for a skew array, before taking absolute values. -/
theorem self_rotation_series {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {b : Fin 7 → Fin 7 → ℝ}
    (hb : ∀ i h, b i h = -b h i) :
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N := fun j => Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    HasSum (fun j : ℕ => (4 * (j : ℝ) + 14) * N j) 0 := by
  intro P N
  refine rotation_series_sum (fun j i k =>
    ⟪sphereMul 6 (e k) (sphereMul 6 (e i) (P j i)), P (j + 2) k⟫) hb ?_
  intro i k
  refine (self_rotation_identity hu hharm (e i) (e k) (e.norm_eq_one i)
    (e.norm_eq_one k) (f i) (f k)).congr_fun fun j => ?_
  simp only [P, ContinuousLinearMap.comp_apply, sphereMul_comm (e i) (e k)]

/-- **(NE)** for the coefficients of the preceding rotation identity. -/
theorem self_rotation_ne {N : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (h : HasSum (fun j : ℕ => (4 * (j : ℝ) + 14) * N j) 0) :
    let F := fun j : ℕ => (4 * ((j : ℝ) + 2) + 14) * |N (j + 2)| / (18 * t)
    Summable F ∧ |N 1| / t ≤ 7 * |N 0| / (9 * t) + ∑' j, F j := by
  intro F
  let W := fun j : ℕ => (4 * ((j : ℝ) + 2) + 14) * N (j + 2)
  have hs : HasSum W (-(14 * N 0 + 18 * N 1)) := by
    have hs' := (hasSum_nat_add_iff' 2).mpr h
    rw [sum_range_succ, sum_range_one] at hs'
    norm_num [W] at hs' ⊢
    exact hs'
  have hf : F = fun j => ‖W j‖ / (18 * t) := by
    funext j
    dsimp only [F, W]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * ((j : ℝ) + 2) + 14)]
  rw [hf, tsum_div_const]
  refine ⟨hs.summable.norm.div_const _, ?_⟩
  have hm := norm_tsum_le_tsum_norm hs.summable.norm
  rw [hs.tsum_eq, norm_neg, Real.norm_eq_abs] at hm
  have hn := norm_sub_le (14 * N 0 + 18 * N 1) (14 * N 0)
  simp only [Real.norm_eq_abs] at hn
  rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 18),
    abs_of_pos (by norm_num : (0 : ℝ) < 14)] at hn
  field_simp
  linarith only [hm, hn]

end HarmonicMap
