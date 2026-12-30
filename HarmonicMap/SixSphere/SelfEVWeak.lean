module

public import HarmonicMap.Defs.SelfSphere
public import HarmonicMap.SixSphere.SelfEVMean
import Mathlib.Tactic.NormNum

/-!
# The seventh coordinate of the mean form

III.6A.2 of `main.tex`. Reduce the norm and cross term in
the weak part of (RE11) to their signed coordinates.
-/

public section

namespace HarmonicMap

private theorem ev_weak_pair (a b : Fin 7 → ℝ) :
    (∑ i, selfWeakMoment a i * selfWeakMoment b i) = a (Fin.last 6) * b (Fin.last 6) := by
  rw [Finset.sum_eq_single (Fin.last 6)]
  · simp [selfWeakMoment]
  · intro i _ hi
    simp only [selfWeakMoment, ite_eq_right hi, zero_mul]
  · simp

private theorem ev_weak_norm (a : Fin 7 → ℝ) :
    Real.sqrt (∑ i, selfWeakMoment a i ^ 2) = |a (Fin.last 6)| := by
  simp only [sq, ev_weak_pair]
  rw [← sq]
  exact Real.sqrt_sq_eq_abs _

/-- The weak penalty in the spherical multiplier controls its scalar quadratic. -/
theorem self_ev_weak (M B : Fin 7 → ℝ) (ℓ : ℝ) {v a : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.059)
    (ha : 0 ≤ a) :
    let m := Real.sqrt v
    let t := a / (1 - m)
    let μ := M (Fin.last 6)
    let b := B (Fin.last 6)
    let Q := 0.90 * b ^ 2 + 3.38 * μ ^ 2 - 23 * μ * b / 14
    a * (1 + 0.83 * m) * Q + t * ℓ * (2.8125 * b ^ 2 + 6.72 * μ ^ 2) ≤
      t * selfREPenalty ℓ v 1.644 8.5 (selfWeakMoment M) (selfWeakMoment B) := by
  intro m t μ b Q
  unfold selfREPenalty
  rw [ev_weak_norm, ev_weak_norm, ev_weak_pair]
  exact self_ev_mean b μ ℓ hv hv' ha

end HarmonicMap
