module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# The Cauchy–Schwarz inequality for trace-free tangential matrices

For two matrices whose rows are perpendicular to a unit vector `ξ`, the trace-free parts with
respect to the projection `I - ξ ξᵗ` satisfy the Cauchy–Schwarz inequality. Used for the stress and
the Hessian of a function on the sphere (`main.tex` lines 949–957).
-/

@[expose] public section

namespace HarmonicMap

/-- The Cauchy–Schwarz inequality for two matrices. -/
theorem double_cauchy_schwarz {n : ℕ} (f h : Fin n → Fin n → ℝ) :
    (∑ a, ∑ i, f a i * h a i) ^ 2
      ≤ (∑ a, ∑ i, f a i ^ 2) * (∑ a, ∑ i, h a i ^ 2) := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p => f p.1 p.2) (fun p => h p.1 p.2)
  simp only [Fintype.sum_prod_type] at key
  exact key

/-- Pointwise matrix Cauchy–Schwarz against the tangential projector `P = I - ξ ξᵀ`. -/
theorem matrix_tangential_cauchy_schwarz {n : ℕ} (hm : ((n : ℝ) - 1) ≠ 0) (ξ : Fin n → ℝ)
    (hξ : ∑ a, ξ a ^ 2 = 1) (g t : Fin n → Fin n → ℝ)
    (hg : ∀ i, ∑ a, ξ a * g a i = 0) (ht : ∀ i, ∑ a, ξ a * t a i = 0) :
    ((∑ a, ∑ i, g a i * t a i) - (∑ a, g a a) * (∑ a, t a a) / ((n : ℝ) - 1)) ^ 2
      ≤ ((∑ a, ∑ i, g a i ^ 2) - (∑ a, g a a) ^ 2 / ((n : ℝ) - 1))
        * ((∑ a, ∑ i, t a i ^ 2) - (∑ a, t a a) ^ 2 / ((n : ℝ) - 1)) := by
  classical
  set m : ℝ := (n : ℝ) - 1 with hmdef
  set sg : ℝ := ∑ a, g a a with hsg
  set st : ℝ := ∑ a, t a a with hst
  set P : Fin n → Fin n → ℝ := fun a i => (if a = i then (1 : ℝ) else 0) - ξ a * ξ i with hP
  have hξP : ∀ i, ∑ a, ξ a * P a i = 0 := by
    intro i
    have e : ∀ a, ξ a * P a i = (if a = i then ξ a else 0) - ξ i * ξ a ^ 2 := by
      intro a; simp only [hP]; split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, hξ, mul_one, sub_self]
  have hPf : ∀ (f : Fin n → Fin n → ℝ), (∀ i, ∑ a, ξ a * f a i = 0) →
      ∑ a, ∑ i, f a i * P a i = ∑ a, f a a := by
    intro f hf
    have e1 : ∀ a, ∑ i, f a i * P a i = f a a - ξ a * ∑ i, f a i * ξ i := by
      intro a
      have e : ∀ i, f a i * P a i = (if a = i then f a i else 0) - ξ a * (f a i * ξ i) := by
        intro i; simp only [hP]; split_ifs <;> ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum]
    simp only [e1, Finset.sum_sub_distrib]
    have hz : ∑ a, ξ a * ∑ i, f a i * ξ i = 0 := by
      have h2 : ∀ a, ξ a * ∑ i, f a i * ξ i = ∑ i, ξ i * (ξ a * f a i) := fun a => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      simp only [h2]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hf i, mul_zero]
    rw [hz, sub_zero]
  have trP : ∑ a, P a a = m := by
    have e : ∀ a, P a a = 1 - ξ a ^ 2 := fun a => by simp [hP, sq]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hξ, hmdef]
  have hPP : ∑ a, ∑ i, P a i * P a i = m := (hPf P hξP).trans trP
  have hcontract : ∀ (c c' : ℝ) (p q : Fin n → Fin n → ℝ),
      (∀ i, ∑ a, ξ a * p a i = 0) → (∀ i, ∑ a, ξ a * q a i = 0) →
      ∑ a, ∑ i, (p a i - c * P a i) * (q a i - c' * P a i)
        = (∑ a, ∑ i, p a i * q a i) - c' * (∑ a, p a a) - c * (∑ a, q a a) + c * c' * m := by
    intro c c' p q hp hq
    have expand : ∀ a i, (p a i - c * P a i) * (q a i - c' * P a i)
        = p a i * q a i - c' * (p a i * P a i) - c * (q a i * P a i)
          + c * c' * (P a i * P a i) := fun a i => by ring
    simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hPf p hp, hPf q hq, hPP]
  have v1 : ∑ a, ∑ i, (g a i - sg / m * P a i) * (t a i - st / m * P a i)
      = (∑ a, ∑ i, g a i * t a i) - sg * st / m := by
    rw [hcontract (sg / m) (st / m) g t hg ht, ← hsg, ← hst]; field_simp; ring
  have v2 : ∑ a, ∑ i, (g a i - sg / m * P a i) ^ 2
      = (∑ a, ∑ i, g a i ^ 2) - sg ^ 2 / m := by
    simp only [pow_two]
    rw [hcontract (sg / m) (sg / m) g g hg hg, ← hsg]; field_simp; ring
  have v3 : ∑ a, ∑ i, (t a i - st / m * P a i) ^ 2
      = (∑ a, ∑ i, t a i ^ 2) - st ^ 2 / m := by
    simp only [pow_two]
    rw [hcontract (st / m) (st / m) t t ht ht, ← hst]; field_simp; ring
  have cs := double_cauchy_schwarz (fun a i => g a i - sg / m * P a i)
    (fun a i => t a i - st / m * P a i)
  rw [v1, v2, v3] at cs
  exact cs

/-- Trace-free square expansion. -/
theorem quad_identity {n : ℕ} (ξ : Fin n → ℝ) (hξ : ∑ a, ξ a ^ 2 = 1)
    (B : Fin n → Fin n → ℝ) (X : Fin n → ℝ)
    (hsnd : ∀ a, ∑ i, ξ i * B a i = -X a) (hX : ∑ i, ξ i * X i = 0) :
    ∑ a, ∑ i, (B a i + ξ a * X i + ξ i * X a) ^ 2
      = (∑ a, ∑ i, (B a i + ξ a * X i) ^ 2) - ∑ a, X a ^ 2 := by
  have key : ∑ a, ∑ i, (2 * (B a i * (ξ i * X a)) + 2 * (ξ a * X i) * (ξ i * X a)
      + ξ i ^ 2 * X a ^ 2) = -∑ a, X a ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (fun i => 2 * (B a i * (ξ i * X a)) + 2 * (ξ a * X i) * (ξ i * X a)
        + ξ i ^ 2 * X a ^ 2)
      = (fun i => (2 * X a) * (ξ i * B a i) + (2 * ξ a * X a) * (ξ i * X i)
        + X a ^ 2 * ξ i ^ 2) from funext fun i => by ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hsnd a, hX, hξ]
    ring
  have hsub : ∑ a, ∑ i, (B a i + ξ a * X i + ξ i * X a) ^ 2
      - ∑ a, ∑ i, (B a i + ξ a * X i) ^ 2 = -∑ a, X a ^ 2 := by
    rw [← key, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith [hsub]

/-- `(tr t)² ≤ (n - 1) |t|²` for a matrix whose columns are perpendicular to a unit vector. -/
theorem sq_trace_le_of_tangential {n : ℕ} (ξ : Fin n → ℝ) (hξ : ∑ a, ξ a ^ 2 = 1)
    (t : Fin n → Fin n → ℝ) (ht : ∀ i, ∑ a, ξ a * t a i = 0) :
    (∑ a, t a a) ^ 2 ≤ ((n : ℝ) - 1) * ∑ a, ∑ i, t a i ^ 2 := by
  have h := double_cauchy_schwarz (fun a i => (if a = i then (1 : ℝ) else 0) - ξ a * ξ i) t
  have e1 : ∑ a, ∑ i, ((if a = i then (1 : ℝ) else 0) - ξ a * ξ i) * t a i = ∑ a, t a a := by
    have e : ∀ a i, ((if a = i then (1 : ℝ) else 0) - ξ a * ξ i) * t a i
        = (if a = i then t a i else 0) - ξ i * (ξ a * t a i) := fun a i => by
      split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (f := fun a i => ξ i * (ξ a * t a i))]
    simp only [← Finset.mul_sum, ht, mul_zero, Finset.sum_const_zero, sub_zero]
  have e2 : ∑ a, ∑ i, ((if a = i then (1 : ℝ) else 0) - ξ a * ξ i) ^ 2 = (n : ℝ) - 1 := by
    have e : ∀ a i, ((if a = i then (1 : ℝ) else 0) - ξ a * ξ i) ^ 2
        = (if a = i then 1 - 2 * ξ a ^ 2 else 0) + ξ a ^ 2 * ξ i ^ 2 := fun a i => by
      split_ifs with hai
      · subst hai; ring
      · ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, hξ, mul_one, Finset.sum_sub_distrib]
    simp
    ring
  rw [e1, e2] at h
  exact h

end HarmonicMap
