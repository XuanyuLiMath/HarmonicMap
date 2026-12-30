module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.SixSphere.ExteriorTail
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Angular cutoff on a round harmonic slice

III.3B.3 and III.5B, `main.tex` lines 12261–12370 and 16872–16878.
Euler's identity reduces a homogeneous polynomial to its first derivatives
times coordinates. Each coordinate on a slice is affine in the angular
variable and can raise its harmonic degree by at most one.
-/

open MeasureTheory Metric MvPolynomial
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

private theorem odd_cutoff_affine (b : 𝔽) (c : ℝ) {j : ℕ} {φ : 𝓛}
    (hφ : ∀ k, j < k → (sphericalHarmonic 5 k).starProjection φ = 0)
    (k : ℕ) (hk : j + 1 < k) :
    (sphericalHarmonic 5 k).starProjection (sphereMul 5 b φ + c • φ) = 0 := by
  cases k with
  | zero => omega
  | succ l =>
    rw [map_add, map_smul, hφ _ (by omega), smul_zero, add_zero]
    change dirStep 5 (l + 1) b φ = 0
    rw [dirStep_eq_neighbours, hφ l (by omega), hφ (l + 2) (by omega), map_zero, add_zero]

private theorem odd_cutoff_class (B : 𝔽 →L[ℝ] 𝔼) (a : 𝔼)
    {j : ℕ} {P : MvPolynomial (Fin 7) ℝ} (hP : P.IsHomogeneous j) :
    ∃ φ : 𝓛, (⇑φ =ᵐ[σ] fun η => eval (fun i => (B η + a) i) P) ∧
      ∀ k, j < k → (sphericalHarmonic 5 k).starProjection φ = 0 := by
  induction j generalizing P with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hP.totalDegree_le)]
    obtain ⟨φ, hφ, he⟩ := exists_mem_of_harmonicPoly (d := 5)
      (isHomogeneous_C (Fin 6) (P.coeff 0)) (by simp)
    refine ⟨φ, by simpa only [eval_C] using he, fun k hk => ?_⟩
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    exact fun χ hχ => sphericalHarmonic_orthogonalFamily 5 hk.ne' ⟨χ, hχ⟩ ⟨φ, hφ⟩
  | succ j ih =>
    have hd (i : Fin 7) : (pderiv i P).IsHomogeneous j := by
      simpa using IsHomogeneous.pderiv (i := i) hP
    choose φ he hφ using fun i => ih (hd i)
    let b := fun i : Fin 7 => B.adjoint (EuclideanSpace.single i 1)
    let Y := fun i => sphereMul 5 (b i) (φ i) + a i • φ i
    have hY : ∀ᵐ η ∂σ, ∀ i, Y i η =
        (B η + a) i * eval (fun l => (B η + a) l) (pderiv i P) := by
      refine ae_all_iff.mpr fun i => ?_
      filter_upwards [Lp.coeFn_add (sphereMul 5 (b i) (φ i)) (a i • φ i),
        coeFn_sphereMul 5 (b i) (φ i), Lp.coeFn_smul (a i) (φ i), he i] with η ha hm hs hp
      unfold Y
      rw [ha, Pi.add_apply, hm, hs, Pi.smul_apply, smul_eq_mul, hp, PiLp.add_apply,
        clm_apply_eq_inner_adjoint B η i, add_mul]
    let n := (j.succ : ℝ)
    refine ⟨n⁻¹ • ∑ i, Y i, ?_, fun k hk => ?_⟩
    · filter_upwards [Lp.coeFn_smul n⁻¹ (∑ i, Y i), Lp.coeFn_finsetSum Finset.univ Y,
        hY] with η hs hsum hη
      have hE := congrArg (eval (fun i => (B η + a) i)) hP.sum_X_mul_pderiv
      rw [map_sum, map_nsmul] at hE
      simp only [eval_mul, eval_X, nsmul_eq_mul] at hE
      rw [hs, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_apply,
        Finset.sum_congr rfl (fun i _ => hη i), hE]
      exact inv_mul_cancel_left₀ (by positivity : (j.succ : ℝ) ≠ 0) _
    · rw [map_smul, map_sum, Finset.sum_eq_zero (fun i _ =>
        odd_cutoff_affine (b i) (a i) (hφ i) k hk), smul_zero]

/-- An affine angular slice of a homogeneous polynomial of degree `j` has
zero angular projection in every degree above `j`, including at the poles. -/
theorem self_odd_angular_cutoff (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (r t : ℝ)
    {j k : ℕ} {P : MvPolynomial (Fin 7) ℝ} (hP : P.IsHomogeneous j) (hk : j < k) :
    harmonicProj 5 k (fun η => eval (fun i => (B (r • (η : 𝔽)) + t • a) i) P) = 0 := by
  obtain ⟨φ, he, hφ⟩ := odd_cutoff_class (r • B.toContinuousLinearMap) (t • a) hP
  simp_rw [map_smul]
  exact (harmonicProj_of_ae_eq he.symm).trans (hφ k hk)

end HarmonicMap
