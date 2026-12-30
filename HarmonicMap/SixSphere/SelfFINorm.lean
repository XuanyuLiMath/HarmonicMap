module

public import HarmonicMap.SixSphere.SelfFITrace
public import HarmonicMap.SixSphere.SelfFINormBound
public import HarmonicMap.SixSphere.SelfRESpreadCenter
public import HarmonicMap.SixSphere.SelfFIRatio
import HarmonicMap.SixSphere.SelfFIResidual
import HarmonicMap.SixSphere.SelfFIResidualIdentity
import HarmonicMap.SixSphere.SelfFIResidualRates
import HarmonicMap.SixSphere.SelfFIResidualSmall

/-!
# The trace-free norm of the diagonal cubic forcing

III.3D.1, `main.tex` lines 12894–12978. Apply the two estimates
of the residual to the same diagonal coefficients as the trace.
-/

open Finset

public section

namespace HarmonicMap

/-- Squared norm in (FI3), retaining the signed dependence on η. -/
theorem self_fi_norm (a δ : Fin 6 → ℝ) {ℓ v s : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (ha : ∀ i, a i ^ 2 = (7 - ℓ) / 6 + δ i)
    (ha₀ : ∀ i, 0.75 ≤ a i) (hd : ∀ i, |δ i| < 0.587) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hv' : v < 0.059) (hs : 0 ≤ s) (hn : (∑ i, (a i - (∑ j, a j) / 6) ^ 2) ≤ 0.1255) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let Di := fun i => 15.36 - 12.9 * v + 38 / 13 * δ i - 3.44 * δ i ^ 2
    let C := fun i => 2 * Real.sqrt (16 * s / 6237) * (99 / 128 * Di i * a i - b i)
    let η := (∑ i, δ i ^ 3) / (7 * v)
    ∑ i, (C i - (∑ j, C j) / 6) ^ 2 ≤ s * v * (18.8 + 8.4 * η) := by
  intro S T b Di C η
  let A := S / 6
  let t := fun i => a i - A
  let n := ∑ i, t i ^ 2
  let m₀ := 0.38 - 99 / 128 * 12.9 * v
  let m₂ : ℝ := 4.5 - 99 / 128 * (38 / 13)
  let J := (12 + m₂) * A - m₀ / (2 * A)
  let q := fun i => m₂ / (a i + A) + 2.660625 * a i - 3.86
  let R := fun i => m₀ / (2 * A) * (t i ^ 2 - n / 6) + (m₂ * n / (6 * (a i + A))) * δ i
  let D := fun i => 3.86 * (δ i ^ 2 - 7 * v / 6) + (q i * δ i ^ 2 + R i)
  let c := 8 / Real.sqrt 6237 * Real.sqrt s
  let d := m₀ * A + 2 * T - 3.86 * (7 * v / 6)
  have hv₀ : 0 ≤ v := by
    have h : 0 ≤ ∑ i, δ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h, hv]
  obtain ⟨hA, hA'⟩ := self_fi_trace_mean a δ hδ ha ha₀ hl hl' hn
  obtain ⟨ht, hS, hD⟩ := self_re_spread_center a δ hδ ha
  have hr := (self_fi_ratio t δ ht (rfl : ∑ i, t i ^ 2 = n) hv hS hD hl hl' hn).1
  obtain ⟨hm, hj, hj', hq⟩ := self_fi_residual_rates hv₀ hv'.le hA.le hA'.le
  have hq' (i) : |q i| ≤ 0.65 := by
    apply hq _ (ha₀ i)
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith only [ha i, hl, (abs_lt.mp (hd i)).2]
  have hs' := self_fi_residual_small a t δ ht (rfl : ∑ i, t i ^ 2 = n) hv ha₀ hA.le hm hn hr
  obtain ⟨hp, hD'⟩ := self_fi_residual δ q R hδ hv hv' hq' hs'
  have hc (i) : C i = -c * (J * δ i + D i) + c * d := by
    have hi : δ i = 2 * A * t i + t i ^ 2 - n / 6 := by
      rw [show 2 * A = S / 3 by unfold A; ring]
      exact hD i
    refine (self_fi_trace_point a δ (v := v) hs i).trans ?_
    have he := self_fi_residual_identity (v := v) (T := T) (m₀ := m₀) (m₂ := m₂)
      (ha₀ i) hA.le (rfl : t i = a i - A) hi
    exact (congrArg (c * ·) he).trans (by rw [mul_add, mul_neg, neg_mul])
  exact self_fi_norm_bound C δ D hj hj' (self_re_eta hδ hv hv').2.2.2.le hs hv hv' hc hp hD'

end HarmonicMap
