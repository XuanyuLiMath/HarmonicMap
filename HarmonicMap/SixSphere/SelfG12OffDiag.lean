module

public import HarmonicMap.SixSphere.TestSlopes
import HarmonicMap.SixSphere.SelfPairSum

/-!
# The off-diagonal quadratic term in (G12)

In `main.tex` III.1.20, lines 9119–9133, pair both orientations of
each rotation. Skew symmetry gives pointwise orthogonality to the mean.
The spherical fourth moment computes the integrated norm column by column.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

variable (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (v : 𝔼) {b : Fin 7 → Fin 7 → ℝ}

/-- The rotation term with skew coefficients is perpendicular to the mean at every point. -/
theorem self_g_twelve_off_inner (hb : ∀ i h, b i h = -b h i) (ξ : 𝔼) :
    let R := fun ξ : 𝔼 => Real.sqrt 63 • ∑ h,
      (∑ i, b i h * ⟪v, f i⟫ * ⟪ξ, e i⟫ * ⟪ξ, e h⟫) • f h
    ⟪R ξ, v⟫ = 0 := by
  intro R
  have hd (i) : b i i = 0 := by linarith only [hb i i]
  unfold R
  rw [real_inner_smul_left, sum_inner]
  simp only [real_inner_smul_left, sum_mul]
  refine mul_eq_zero_of_right _ ?_
  rw [self_pair_sum _ (by intro i; simp [hd])]
  refine sum_eq_zero fun i _ => sum_eq_zero fun h _ => ?_
  rw [hb h i, real_inner_comm (f i) v, real_inner_comm (f h) v]
  ring

private theorem off_diag_norm (c : Fin 7 → ℝ) :
    ‖∑ i, c i • e i‖ ^ 2 = ∑ i, c i ^ 2 := by
  rw [← e.sum_sq_inner_left]
  refine sum_congr rfl fun i _ => ?_
  simp [sum_inner, real_inner_smul_left, e.inner_eq_ite]

private theorem off_diag_mass (hb : ∀ i h, b i h = -b h i)
    (hb' : ∑ i, ∑ h ∈ Ioi i, b i h ^ 2 ≤ 1) :
    (∑ h, ∑ i, (b i h * ⟪v, f i⟫) ^ 2) ≤ ‖v‖ ^ 2 := by
  have hd (i) : b i i = 0 := by linarith only [hb i i]
  rw [self_pair_sum _ (by intro i; simp [hd])]
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg ‖v‖) hb')
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun h hh => ?_
  have hpair : ⟪v, f i⟫ ^ 2 + ⟪v, f h⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← f.sum_sq_inner_left, ← add_sum_erase univ _ (mem_univ i)]
    exact add_le_add le_rfl (single_le_sum (fun j _ => sq_nonneg ⟪v, f j⟫)
      (mem_erase.mpr ⟨(mem_Ioi.mp hh).ne.symm, mem_univ h⟩))
  rw [hb h i, mul_pow, mul_pow, neg_sq, add_comm, ← mul_add]
  exact mul_le_mul_of_nonneg_left hpair (sq_nonneg _)

/-- The off-diagonal quadratic test has mass at most the squared norm of the
mean and pairs to zero against every scalar multiple of the mean. -/
theorem self_g_twelve_off_diag (hb : ∀ i h, b i h = -b h i)
    (hb' : ∑ i, ∑ h ∈ Ioi i, b i h ^ 2 ≤ 1) :
    let R := fun ξ : 𝔼 => Real.sqrt 63 • ∑ h,
      (∑ i, b i h * ⟪v, f i⟫ * ⟪ξ, e i⟫ * ⟪ξ, e h⟫) • f h
    (∫ ξ, ‖R ξ‖ ^ 2 ∂μ) ≤ ‖v‖ ^ 2 ∧
      ∀ g : 𝔼 → ℝ, (∫ ξ, g ξ * ⟪R ξ, v⟫ ∂μ) = 0 := by
  intro R
  have ho (ξ : 𝔼) : ⟪R ξ, v⟫ = 0 := self_g_twelve_off_inner e f v hb ξ
  refine ⟨?_, fun g => by simp [ho]⟩
  let z := fun h => ∑ i, (b i h * ⟪v, f i⟫) • e i
  have hz (h) : ⟪e h, z h⟫ = 0 := by
    have hd : b h h = 0 := by linarith only [hb h h]
    simp [z, inner_sum, real_inner_smul_right, e.inner_eq_ite, hd]
  have he (ξ : 𝔼) : ‖R ξ‖ ^ 2 =
      63 * ∑ h, ⟪ξ, z h⟫ ^ 2 * ⟪ξ, e h⟫ ^ 2 := by
    unfold R
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num),
      off_diag_norm f]
    simp only [z, inner_sum, real_inner_smul_right, ← sum_mul, mul_pow]
  have hi (h) : Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
      ⟪(ξ : 𝔼), z h⟫ ^ 2 * ⟪(ξ : 𝔼), e h⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      (((continuous_subtype_val.inner continuous_const).pow 2).mul
        ((continuous_subtype_val.inner continuous_const).pow 2))
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ fun h _ => hi h, mul_sum]
  refine le_trans (le_of_eq ?_) (off_diag_mass f v hb hb')
  refine sum_congr rfl fun h _ => ?_
  rw [integral_inner_sq_mul_inner_sq, hz, e.norm_eq_one]
  unfold z
  rw [off_diag_norm e]
  ring

end HarmonicMap
