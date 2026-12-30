module

public import HarmonicMap.Sphere.FirstMoment
import HarmonicMap.Sphere.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The angular cubic on the five-sphere

III.3A.2, `main.tex` lines 12031–12062, (RE13). Integration by parts
against a coordinate gives the fourth and sixth moments of a diagonal
quadratic. Removing the linear projection leaves the angular cubic.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔽

private theorem re_moment_step (e : OrthonormalBasis (Fin 6) ℝ 𝔽) (Q : Fin 6 → ℝ)
    (i k : Fin 6) (n : ℕ) :
    let X := fun j (ξ : 𝔽) => (⟪ξ, e j⟫ : ℝ)
    let F := fun ξ => ∑ j, Q j * X j ξ ^ 2
    (8 + 2 * (n : ℝ)) * (∫ ξ : 𝕊, X i ξ * X k ξ * F ξ ^ (n + 1) ∂μ) =
      ⟪e i, e k⟫ * (∫ ξ : 𝕊, F ξ ^ (n + 1) ∂μ) +
      2 * (n + 1 : ℝ) * Q i * (∫ ξ : 𝕊, X i ξ * X k ξ * F ξ ^ n ∂μ) := by
  intro X F
  let g := fun ξ => X k ξ * F ξ ^ (n + 1)
  have cX (j) : ContDiff ℝ ∞ (X j) := contDiff_id.inner ℝ contDiff_const
  have cF : ContDiff ℝ ∞ F := ContDiff.sum fun j _ => contDiff_const.mul ((cX j).pow 2)
  have cg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn ((cX k).mul (cF.pow (n + 1))).contDiffOn
  let L := fun j => innerSL ℝ (e j)
  have hL (j) (v : 𝔽) : L j v = X j v := by
    unfold L X
    rw [innerSL_apply_apply, real_inner_comm]
  have hD (ξ : 𝕊) : fderiv ℝ (homExt g) ξ (e i) =
      ⟪e i, e k⟫ * F ξ ^ (n + 1) + 2 * (n + 1 : ℝ) * Q i * (X i ξ * X k ξ * F ξ ^ n) -
        (3 + 2 * (n : ℝ)) * (X i ξ * X k ξ * F ξ ^ (n + 1)) := by
    let A := ∑ j, (2 * Q j * X j ξ) • L j
    have dX (j) : HasFDerivAt (X j) (L j) (ξ : 𝔽) := by
      rw [show X j = ⇑(L j) from funext fun v => (hL j v).symm]
      exact (L j).hasFDerivAt
    have dF : HasFDerivAt F A (ξ : 𝔽) := by
      apply HasFDerivAt.fun_sum
      intro j _
      refine (((dX j).pow 2).const_mul (Q j)).congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    have dP : HasFDerivAt (fun y => F y ^ (n + 1))
        ((((n : ℝ) + 1) * F ξ ^ n) • A) (ξ : 𝔽) := by
      refine (dF.pow (n + 1)).congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    have hA : A (e i) = 2 * Q i * X i ξ := by
      simp only [A, sum_apply, smul_apply, smul_eq_mul, L, innerSL_apply_apply,
        e.inner_eq_ite, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    have hA' : A ξ = 2 * F ξ := by
      simp only [A, sum_apply, smul_apply, smul_eq_mul, hL, F, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have dg : HasFDerivAt g
        (X k ξ • ((((n : ℝ) + 1) * F ξ ^ n) • A) + F ξ ^ (n + 1) • L k) (ξ : 𝔽) :=
      (dX k).mul dP
    rw [fderiv_homExt_of_differentiableAt ξ.2 dg.differentiableAt, dg.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, map_sub, map_smul, hA, hA', hL,
      show ⟪(ξ : 𝔽), e i⟫ = X i ξ from rfl, show X k (e i) = ⟪e i, e k⟫ from rfl,
      pow_succ]
    ring
  have h := sphere_integral_fderiv_homExt_apply (d := 5) cg (e i)
  have cx (j) : Continuous (fun ξ : 𝕊 => X j ξ) := (cX j).continuous.comp continuous_subtype_val
  have cf : Continuous (fun ξ : 𝕊 => F ξ) := cF.continuous.comp continuous_subtype_val
  have hi (m : ℕ) : Integrable (fun ξ : 𝕊 => X i ξ * X k ξ * F ξ ^ m) μ :=
    integrable_sphere_of_continuous 5 _ (((cx i).mul (cx k)).mul (cf.pow m))
  have hf : Integrable (fun ξ : 𝕊 => F ξ ^ (n + 1)) μ :=
    integrable_sphere_of_continuous 5 _ (cf.pow (n + 1))
  simp_rw [hD] at h
  have ha : Integrable (fun ξ : 𝕊 => ⟪e i, e k⟫ * F ξ ^ (n + 1) +
      2 * (n + 1 : ℝ) * Q i * (X i ξ * X k ξ * F ξ ^ n)) μ :=
    (hf.const_mul _).add ((hi n).const_mul _)
  rw [integral_sub ha ((hi (n + 1)).const_mul _),
    integral_add (hf.const_mul _) ((hi n).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  simp only [g, show ∀ ξ : 𝕊, ⟪(ξ : 𝔽), e i⟫ = X i ξ from fun _ => rfl,
    ← mul_assoc, Nat.cast_ofNat] at h
  linarith only [h]

/-- The centered angular cubic in (RE13) is orthogonal to all linear
coordinates and has the stated squared norm on the unit five-sphere. -/
theorem self_re_cubic_moment (e : OrthonormalBasis (Fin 6) ℝ 𝔽) (i : Fin 6)
    {Q : Fin 6 → ℝ} (hQ : ∑ j, Q j = 0) :
    let P := fun ξ : 𝔽 => ⟪ξ, e i⟫ * ((∑ j, Q j * ⟪ξ, e j⟫ ^ 2) - Q i / 4)
    (∀ k, (∫ ξ : 𝕊, P ξ * ⟪(ξ : 𝔽), e k⟫ ∂μ) = 0) ∧
    (∫ ξ : 𝕊, (P ξ) ^ 2 ∂μ) = ((∑ j, Q j ^ 2) + 1.5 * Q i ^ 2) / 240 := by
  intro P
  let X := fun j (ξ : 𝔽) => (⟪ξ, e j⟫ : ℝ)
  let F := fun ξ => ∑ j, Q j * X j ξ ^ 2
  have cx (j) : Continuous (fun ξ : 𝕊 => X j ξ) :=
    continuous_subtype_val.inner continuous_const
  have cf : Continuous (fun ξ : 𝕊 => F ξ) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul ((cx j).pow 2)
  have hi (j k) : Integrable (fun ξ : 𝕊 => X j ξ * X k ξ) μ :=
    integrable_sphere_of_continuous 5 _ ((cx j).mul (cx k))
  have hf (j k) : Integrable (fun ξ : 𝕊 => X j ξ * X k ξ * F ξ) μ :=
    integrable_sphere_of_continuous 5 _ (((cx j).mul (cx k)).mul cf)
  have h₂ (j k) : (∫ ξ : 𝕊, X j ξ * X k ξ ∂μ) = ⟪e j, e k⟫ / 6 := by
    simpa only [Nat.cast_ofNat, show (5 : ℝ) + 1 = 6 by norm_num] using
      sphere_inner_moment 5 (e j) (e k)
  have h₀ : (∫ ξ : 𝕊, F ξ ∂μ) = 0 := by
    simp only [F, sq]
    rw [integral_finsetSum _ fun j _ => (hi j j).const_mul (Q j)]
    simp only [integral_const_mul, h₂, e.inner_eq_one, ← sum_mul, hQ, zero_mul]
  have h₄ (j k) : (∫ ξ : 𝕊, X j ξ * X k ξ * F ξ ∂μ) =
      Q j / 4 * (∫ ξ : 𝕊, X j ξ * X k ξ ∂μ) := by
    have h : 8 * (∫ ξ : 𝕊, X j ξ * X k ξ * F ξ ∂μ) =
        ⟪e j, e k⟫ * (∫ ξ : 𝕊, F ξ ∂μ) +
          2 * Q j * (∫ ξ : 𝕊, X j ξ * X k ξ ∂μ) := by
      simpa only [Nat.zero_add, pow_one, pow_zero, mul_one, Nat.cast_zero, mul_zero,
        add_zero, zero_add] using re_moment_step e Q j k 0
    rw [h₀] at h
    linarith only [h]
  constructor
  · intro k
    have he (ξ : 𝕊) : P ξ * ⟪(ξ : 𝔽), e k⟫ =
        X i ξ * X k ξ * F ξ - Q i / 4 * (X i ξ * X k ξ) := by
      change X i ξ * (F ξ - Q i / 4) * X k ξ = _
      ring
    simp_rw [he]
    rw [integral_sub (hf i k) ((hi i k).const_mul _), integral_const_mul, h₄, sub_self]
  · have hFF : (∫ ξ : 𝕊, F ξ ^ 2 ∂μ) = (∑ j, Q j ^ 2) / 24 := by
      have he (ξ : 𝕊) : F ξ ^ 2 = ∑ j, Q j * (X j ξ * X j ξ * F ξ) := by
        rw [sq, show F ξ * F ξ = (∑ j, Q j * X j ξ ^ 2) * F ξ from rfl, sum_mul]
        exact sum_congr rfl fun j _ => by ring
      simp_rw [he]
      rw [integral_finsetSum _ fun j _ => (hf j j).const_mul (Q j), sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, h₄, h₂, e.inner_eq_one]
      ring
    have h₆ : 10 * (∫ ξ : 𝕊, X i ξ * X i ξ * F ξ ^ 2 ∂μ) =
        (∫ ξ : 𝕊, F ξ ^ 2 ∂μ) + 4 * Q i * (∫ ξ : 𝕊, X i ξ * X i ξ * F ξ ∂μ) := by
      simpa only [Nat.cast_one, e.inner_eq_one, one_mul, mul_one, pow_one,
        show (8 : ℝ) + 2 = 10 by norm_num, show (2 : ℝ) * (1 + 1) = 4 by norm_num] using
        re_moment_step e Q i i 1
    have he (ξ : 𝕊) : (P ξ) ^ 2 = X i ξ * X i ξ * F ξ ^ 2 -
        Q i / 2 * (X i ξ * X i ξ * F ξ) + (Q i ^ 2 / 16) * (X i ξ * X i ξ) := by
      change (X i ξ * (F ξ - Q i / 4)) ^ 2 = _
      ring
    have hi₂ : Integrable (fun ξ : 𝕊 => X i ξ * X i ξ * F ξ ^ 2) μ :=
      integrable_sphere_of_continuous 5 _ (((cx i).mul (cx i)).mul (cf.pow 2))
    have hsub : Integrable (fun ξ : 𝕊 => X i ξ * X i ξ * F ξ ^ 2 -
        Q i / 2 * (X i ξ * X i ξ * F ξ)) μ :=
      hi₂.sub ((hf i i).const_mul _)
    simp_rw [he]
    rw [integral_add hsub ((hi i i).const_mul _),
      integral_sub hi₂ ((hf i i).const_mul _), integral_const_mul, integral_const_mul]
    rw [hFF] at h₆
    rw [h₄, h₂, e.inner_eq_one] at h₆ ⊢
    linarith only [h₆]

end HarmonicMap
