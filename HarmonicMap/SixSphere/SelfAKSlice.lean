module

public import HarmonicMap.SixSphere.SelfMultiplierProjection
public import HarmonicMap.SixSphere.SelfMultiplierFrame
public import HarmonicMap.SixSphere.SelfAKPair
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sixth moments in an eigenbasis

III.5A.1 of `main.tex`. The ladder relation at degree two expresses each slice
mass in terms of a constant and the norm of one matrix column.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_axis_sum (T S : 𝕄) (e : OrthonormalBasis (Fin 6) ℝ 𝔽)
    (t : Fin 6 → ℝ) (he : ∀ k, Matrix.toEuclideanLin T (e k) = t k • e k) :
    (∑ k, t k * ‖Matrix.toEuclideanLin S (e k)‖ ^ 2) = (S * T * Sᵀ).trace := by
  let R := fun i : Fin 6 => (WithLp.toLp 2 (S i) : 𝔽)
  have hR (i : Fin 6) (w : 𝔽) : ⟪w, R i⟫ = Matrix.toEuclideanLin S w i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rfl
  simp_rw [EuclideanSpace.real_norm_sq_eq (Matrix.toEuclideanLin S _), ← hR, mul_sum]
  rw [sum_comm, Matrix.mul_assoc, Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  have hv : Matrix.toEuclideanLin T (R i) = ∑ k, ⟪e k, R i⟫ • (t k • e k) := by
    conv_lhs => rw [← e.sum_repr' (R i)]
    simp only [map_sum, map_smul, he]
  change _ = Matrix.toEuclideanLin S (Matrix.toEuclideanLin T (R i)) i
  rw [← hR, hv, sum_inner]
  refine sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_left]
  ring

private theorem ak_axis_slice (S : 𝕄) (hs : Sᵀ = S) (hz : S.trace = 0)
    (a : 𝔽) (ha : ‖a‖ = 1) :
    let L := Matrix.toEuclideanLin S
    let φ := harmonicProj 5 2 (fun η : 𝕋 => ⟪(η : 𝔽), L η⟫)
    60 * ‖sphereMul 5 a φ‖ ^ 2 = 6 * ‖φ‖ ^ 2 + ‖L a‖ ^ 2 := by
  intro L φ
  have hφ : φ ∈ sphericalHarmonic 5 2 := harmonicProj_mem 5 2 _
  have hS : S.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  have hL := isSymmetric_toEuclideanLin_iff.mpr hS
  have hq : ⇑(dirStep 5 1 a φ) =ᵐ[σ] fun η => ⟪(η : 𝔽), L a⟫ / 4 := by
    filter_upwards [(self_multiplier_projection S hs hz).2 a] with η h
    rw [h, ← hL a (η : 𝔽), real_inner_comm]
  have hd : 96 * ‖dirStep 5 1 a φ‖ ^ 2 = ‖L a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hq hq]
    simp only [div_mul_div_comm, integral_div, sphere_inner_moment,
      real_inner_self_eq_norm_sq, Nat.cast_ofNat]
    ring
  have hu := (sphereMul_eq_dirStep_add (l := 1) a hφ).2
  have hp := inner_sphereMul_dirStep (l := 1) a a hφ hφ
  simp only [real_inner_self_eq_norm_sq] at hp
  norm_num [ha] at hu
  linarith only [hu, hp, hd]

/-- The sixth moment of three unnormalized quadratic factors with two identical. -/
theorem self_ak_slice (T S : 𝕄) (ht : Tᵀ = T) (ht₀ : T.trace = 0)
    (hs : Sᵀ = S) (hs₀ : S.trace = 0) :
    let q := fun (A : 𝕄) (η : 𝕋) => ⟪(η : 𝔽), Matrix.toEuclideanLin A η⟫
    60 * (∫ η : 𝕋, q T η * (q S η) ^ 2 ∂σ) = (S * T * Sᵀ).trace := by
  intro q
  have hT : T.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ht]
  let e := hT.eigenvectorBasis
  let t := hT.eigenvalues
  have he (k : Fin 6) : Matrix.toEuclideanLin T (e k) = t k • e k :=
    congrArg (WithLp.toLp 2) (hT.mulVec_eigenvectorBasis k)
  have h₀ : ∑ k, t k = 0 := hT.trace_eq_sum_eigenvalues.symm.trans ht₀
  let φ := harmonicProj 5 2 (q S)
  have heq : (∫ η : 𝕋, q T η * (q S η) ^ 2 ∂σ) =
      ∑ k, t k * ‖sphereMul 5 (e k) φ‖ ^ 2 := by
    refine Eq.trans ?_ (self_multiplier_frame T e t he φ).2
    apply integral_congr_ae
    filter_upwards [(self_multiplier_projection S hs hs₀).1] with η hη
    exact congrArg (fun z => q T η * z ^ 2) hη.symm
  have h (k : Fin 6) : 60 * (t k * ‖sphereMul 5 (e k) φ‖ ^ 2) =
      t k * (6 * ‖φ‖ ^ 2) + t k * ‖Matrix.toEuclideanLin S (e k)‖ ^ 2 := by
    rw [mul_left_comm, ak_axis_slice S hs hs₀ (e k) (e.norm_eq_one k), mul_add]
  rw [heq, mul_sum]
  simp only [h, sum_add_distrib, ← sum_mul, h₀, zero_mul, zero_add]
  exact ak_axis_sum T S e t he

end HarmonicMap
