module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Derivatives of polynomial functions, and the Laplacian of `X_a P` and `|X|² Q`
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d : ℕ}

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The derivative of a polynomial function. -/
theorem hasFDerivAt_evalPoly (P : MvPolynomial (Fin (d + 1)) ℝ) (x : 𝔼 d) :
    HasFDerivAt (fun x : 𝔼 d => MvPolynomial.eval (fun i => x i) P)
      (∑ c, MvPolynomial.eval (fun i => x i) (MvPolynomial.pderiv c P)
        • (EuclideanSpace.proj c : (𝔼 d) →L[ℝ] ℝ)) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const (𝕜 := ℝ) a x
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p n hp =>
    have hX : HasFDerivAt (fun x : 𝔼 d => x n) (EuclideanSpace.proj n : (𝔼 d) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj n : (𝔼 d) →L[ℝ] ℝ).hasFDerivAt
    simp only [map_mul, MvPolynomial.eval_X]
    refine (hp.fun_mul hX).congr_fderiv ?_
    ext v
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, add_apply,
      smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    have h1 : ∀ c, MvPolynomial.eval (fun i => x i)
        (MvPolynomial.pderiv c (MvPolynomial.X n : MvPolynomial (Fin (d + 1)) ℝ))
        = if c = n then 1 else 0 := fun c => by
      by_cases h : c = n
      · subst h; simp
      · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm h), h]
    simp only [h1, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by ring

/-- The gradient of a linear polynomial. -/
theorem eval_pderiv_of_linear {P : MvPolynomial (Fin (d + 1)) ℝ} {a : 𝔼 d}
    (ha : ∀ ξ : 𝔼 d, MvPolynomial.eval (fun i => ξ i) P = ⟪ξ, a⟫) (b : Fin (d + 1)) (ξ : 𝔼 d) :
    MvPolynomial.eval (fun i => ξ i) (MvPolynomial.pderiv b P) = a b := by
  have h4 : HasFDerivAt (fun x : 𝔼 d => MvPolynomial.eval (fun i => x i) P) (innerSL ℝ a) ξ := by
    have h5 : (fun x : 𝔼 d => MvPolynomial.eval (fun i => x i) P) = fun x => innerSL ℝ a x := by
      funext x; rw [ha, innerSL_apply_apply, real_inner_comm]
    rw [h5]; exact (innerSL ℝ a).hasFDerivAt
  have h6 := congrArg (fun T => T (EuclideanSpace.single b 1))
    ((hasFDerivAt_evalPoly P ξ).unique h4)
  simp only [sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h6
  rw [← h6, Finset.sum_eq_single b]
  · simp
  · intro c _ hcb; simp [hcb]
  · simp

/-- The Laplacian of `X_a R` for a harmonic polynomial `R`. -/
theorem laplacian_X_mul (a : Fin (d + 1)) {R : MvPolynomial (Fin (d + 1)) ℝ}
    (hR : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) R)) = 0) :
    ∑ l, (MvPolynomial.pderiv l) ((MvPolynomial.pderiv l) (MvPolynomial.X a * R))
      = 2 * MvPolynomial.pderiv a R := by
  classical
  have h1 : ∀ l, (MvPolynomial.pderiv l) ((MvPolynomial.pderiv l) (MvPolynomial.X a * R))
      = (if l = a then 2 * MvPolynomial.pderiv a R else 0)
        + MvPolynomial.X a * MvPolynomial.pderiv l (MvPolynomial.pderiv l R) := fun l => by
    have hx : MvPolynomial.pderiv l (MvPolynomial.X a : MvPolynomial (Fin (d + 1)) ℝ)
        = if l = a then 1 else 0 := by
      rw [MvPolynomial.pderiv_X, Pi.single_apply]; simp only [eq_comm]
    by_cases hl : l = a
    · subst hl
      simp only [MvPolynomial.pderiv_mul, hx, ite_true, map_add, one_mul]
      ring
    · simp only [MvPolynomial.pderiv_mul, hx, hl, ite_false, zero_mul, zero_add]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum, hR, mul_zero, add_zero]

/-- A derivative of a harmonic polynomial is harmonic. -/
theorem laplacian_pderiv (c : Fin (d + 1)) {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0) :
    ∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) (MvPolynomial.pderiv c P)) = 0 := by
  have h : ∀ l, MvPolynomial.pderiv l (MvPolynomial.pderiv l (MvPolynomial.pderiv c P))
      = MvPolynomial.pderiv c (MvPolynomial.pderiv l (MvPolynomial.pderiv l P)) := fun l => by
    rw [MvPolynomial.pderiv_comm l c P, MvPolynomial.pderiv_comm l c]
  simp only [h, ← map_sum, hP, map_zero]

/-- The Laplacian of `|X|² Q` for a harmonic homogeneous polynomial `Q` of degree `l`. -/
theorem laplacian_normSq_mul {l : ℕ} {Q : MvPolynomial (Fin (d + 1)) ℝ} (hQ : Q.IsHomogeneous l)
    (hQ' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) Q)) = 0) :
    ∑ c, (MvPolynomial.pderiv c) ((MvPolynomial.pderiv c)
        ((∑ i, MvPolynomial.X i * MvPolynomial.X i) * Q))
      = 2 * ((2 * (l : MvPolynomial (Fin (d + 1)) ℝ)
          + (d : MvPolynomial (Fin (d + 1)) ℝ) + 1) * Q) := by
  classical
  have h1 : ∀ c, (MvPolynomial.pderiv c) ((MvPolynomial.pderiv c)
      ((∑ i, MvPolynomial.X i * MvPolynomial.X i) * Q))
      = 2 * Q + 4 * (MvPolynomial.X c * MvPolynomial.pderiv c Q)
        + (∑ i, MvPolynomial.X i * MvPolynomial.X i)
          * MvPolynomial.pderiv c (MvPolynomial.pderiv c Q) := fun c => by
    have hN : MvPolynomial.pderiv c (∑ i, MvPolynomial.X i * MvPolynomial.X i :
        MvPolynomial (Fin (d + 1)) ℝ) = 2 * MvPolynomial.X c := by
      rw [map_sum, Finset.sum_eq_single c]
      · simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]; ring
      · intro i _ hi; simp [MvPolynomial.pderiv_X_of_ne hi]
      · simp
    have h2 : MvPolynomial.pderiv c (2 : MvPolynomial (Fin (d + 1)) ℝ) = 0 := by
      rw [show (2 : MvPolynomial (Fin (d + 1)) ℝ) = MvPolynomial.C 2 from
        (map_ofNat MvPolynomial.C 2).symm, MvPolynomial.pderiv_C]
    simp only [MvPolynomial.pderiv_mul, hN, map_add, MvPolynomial.pderiv_X_self, h2]
    ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hQ', hQ.sum_X_mul_pderiv,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end HarmonicMap
