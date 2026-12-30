module

public import HarmonicMap.Defs.Sphere
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
import HarmonicMap.Sphere.QuadraticPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isometric normalization of the two angular matrix coordinates

III.2C.1 and (AX5), `main.tex` lines 11245–11275 and 11154–11178.
The fourth moment contracts a symmetric trace-free quadratic to twice
the squared Frobenius norm divided by 48. The length of the associated
cubic then requires only the second moment of the linear field.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem axes_matrix_moments (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    let L := Matrix.toEuclideanLin T
    24 * (∫ η : 𝕋, ⟪(η : 𝔽), L η⟫ ^ 2 ∂σ) = ‖T‖ ^ 2 ∧
      (∫ η : 𝕋, ‖L η‖ ^ 2 ∂σ) = ‖T‖ ^ 2 / 6 := by
  intro L
  let e := EuclideanSpace.basisFun (Fin 6) ℝ
  let R := fun i : Fin 6 => (WithLp.toLp 2 (T i) : 𝔽)
  have hR (i : Fin 6) (w : 𝔽) : ⟪w, R i⟫ = (L w i : ℝ) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  have hT : ‖T‖ ^ 2 = ∑ i, ‖R i‖ ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have hc (v : 𝔽) : Continuous fun η : 𝕋 => (⟪(η : 𝔽), v⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  rw [hT]
  constructor
  · let p := fun (i : Fin 6) (η : 𝕋) => ⟪(η : 𝔽), e i⟫ * ⟪(η : 𝔽), R i⟫
    have hp (η : 𝕋) : ⟪(η : 𝔽), L η⟫ = ∑ i, p i η := by
      rw [PiLp.inner_apply]
      simp only [p, hR, e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
        conj_trivial, one_mul, RCLike.inner_apply]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    have hi (i j) : Integrable (fun η : 𝕋 => p i η * p j η) σ :=
      integrable_sphere_of_continuous 5 _
        (((hc (e i)).mul (hc (R i))).mul ((hc (e j)).mul (hc (R j))))
    have he (i j) : ⟪e i, R j⟫ = T j i := by
      rw [show e i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply _ _ i,
        EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    have hpair (i j) : 48 * (∫ η : 𝕋, p i η * p j η ∂σ) =
        T i i * T j j + (if i = j then ⟪R i, R j⟫ else 0) + T i j ^ 2 := by
      have h := sphere_fourth_moment (d := 5) (e i) (R i) (e j) (R j)
      have hji : T j i = T i j := congrArg (fun M : 𝕄 => M i j) hs
      rw [he, he, e.inner_eq_ite, he, real_inner_comm (e j) (R i), he, hji,
        ite_mul, one_mul, zero_mul, ← sq] at h
      norm_num only [Nat.cast_ofNat] at h
      exact h
    have hrow (i) : 48 * (∫ η : 𝕋, ∑ j, p i η * p j η ∂σ) = 2 * ‖R i‖ ^ 2 := by
      rw [integral_finsetSum _ fun j _ => hi i j, mul_sum]
      simp only [hpair, sum_add_distrib, ← mul_sum, show ∑ j, T j j = 0 from ht,
        mul_zero, zero_add, sum_ite_eq, mem_univ, ite_true, real_inner_self_eq_norm_sq]
      rw [two_mul, EuclideanSpace.real_norm_sq_eq]
    have hsum : 48 * (∫ η : 𝕋, ⟪(η : 𝔽), L η⟫ ^ 2 ∂σ) = 2 * ∑ i, ‖R i‖ ^ 2 := by
      simp_rw [hp, sq (∑ i, p i _), sum_mul, mul_sum]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j,
        mul_sum]
      exact sum_congr rfl fun i _ => hrow i
    linarith only [hsum]
  · have hi (i) : Integrable (fun η : 𝕋 => ⟪(η : 𝔽), R i⟫ ^ 2) σ :=
      integrable_sphere_of_continuous 5 _ ((hc _).pow 2)
    simp_rw [EuclideanSpace.real_norm_sq_eq (L _), ← hR]
    rw [integral_finsetSum _ fun i _ => hi i, sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [sq, sphere_inner_moment, real_inner_self_eq_norm_sq, Nat.cast_ofNat,
      show (5 : ℝ) + 1 = 6 by norm_num]

private theorem axes_cubic_length (w v : 𝔽) (hw : ‖w‖ = 1) :
    ‖(Real.sqrt 3)⁻¹ •
        ((2 * Real.sqrt 24 * ⟪w, v⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • v)‖ ^ 2 =
      16 * ⟪w, v⟫ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hr : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num),
    norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    hw, hr]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  ring

/-- The normalized quadratic and the associated cubic field both preserve the
Frobenius norm of a symmetric trace-free matrix on the angular five-sphere. -/
theorem self_axes_isometry (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) :
    let L := Matrix.toEuclideanLin T
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
    let θ := fun w : 𝔽 => Real.sqrt 24 * ⟪w, L w⟫
    (∫ η : 𝕋, θ η ^ 2 ∂σ) = ‖T‖ ^ 2 ∧ (∫ η : 𝕋, ‖H η‖ ^ 2 ∂σ) = ‖T‖ ^ 2 := by
  intro L H θ
  obtain ⟨hq, hl⟩ := axes_matrix_moments T hs ht
  constructor
  · simp only [θ, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24), integral_const_mul]
    exact hq
  · have cL : Continuous fun η : 𝕋 => L η :=
      L.continuous_of_finiteDimensional.comp continuous_subtype_val
    have iq : Integrable (fun η : 𝕋 => ⟪(η : 𝔽), L η⟫ ^ 2) σ :=
      integrable_sphere_of_continuous 5 _ ((continuous_subtype_val.inner (𝕜 := ℝ) cL).pow 2)
    have il : Integrable (fun η : 𝕋 => ‖L η‖ ^ 2) σ :=
      integrable_sphere_of_continuous 5 _ (cL.norm.pow 2)
    have he (η : 𝕋) : ‖H η‖ ^ 2 = 16 * ⟪(η : 𝔽), L η⟫ ^ 2 + 2 * ‖L η‖ ^ 2 :=
      axes_cubic_length η (L η) (mem_sphere_zero_iff_norm.mp η.2)
    rw [integral_congr_ae (Filter.Eventually.of_forall he),
      integral_add (iq.const_mul _) (il.const_mul _), integral_const_mul, integral_const_mul]
    unfold L
    linarith only [hq, hl]

end HarmonicMap
