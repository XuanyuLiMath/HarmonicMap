module

public import HarmonicMap.SixSphere.SelfG17Bounds
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The three moment estimates of (G17)

III.1.25, `main.tex` lines 9990–10032. In (G15c) absorb the energy
term using (RB) and use the two square completions for the spread.
In (G15a) a uniform bound on the quadratic coefficient suffices.
-/

public section

namespace HarmonicMap

private theorem seventeen_pair {z v Q : ℝ} (hv : 0 ≤ v) (hq : 0 ≤ Q) (hQ : Q ≤ 0.044) :
    let Y := 0.43 * v + (1.28 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v) * Q +
      0.4799 * (z - 0.248021 / 0.9598) ^ 2
    0.016 * 17 * v + 0.9251 * Q ≤ Y ∧ 0.009 * 17 * v + 0.9916 * Q ≤ Y := by
  intro Y
  have hz : 0.80 * z * Q ≤
      0.4799 * (z - 0.248021 / 0.9598) ^ 2 + 0.207 * Q + 0.334 * Q ^ 2 := by
    linarith only [hq, sq_nonneg Q,
      sq_nonneg (0.4799 * (z - 0.248021 / 0.9598) - 0.40 * Q)]
  have h₁ : 1.154 * Real.sqrt v * Q ≤ 0.11 * v + 0.333 / 0.11 * Q ^ 2 := by
    linarith only [sq_nonneg (0.11 * Real.sqrt v - 0.577 * Q), Real.sq_sqrt hv, sq_nonneg Q]
  have h₂ : 1.154 * Real.sqrt v * Q ≤ 0.22 * v + 0.333 / 0.22 * Q ^ 2 := by
    linarith only [sq_nonneg (0.22 * Real.sqrt v - 0.577 * Q), Real.sq_sqrt hv, sq_nonneg Q]
  have hq₂ := mul_le_mul_of_nonneg_right hQ hq
  have hvq := mul_le_mul_of_nonneg_left hQ hv
  unfold Y
  constructor
  · linarith only [hz, h₁, hq₂, hvq, hv, hq]
  · linarith only [hz, h₂, hq₂, hvq, hv, hq]

private theorem seventeen_third {z v Q : ℝ} (hz : z ≤ 0.388) (hv : 0 ≤ v)
    (hv' : v ≤ 0.059) (hq : 0 ≤ Q) :
    0.0298 * 17 * v + 0.55 * Q ≤
      0.507 * v + (1.20 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v) * Q := by
  have h : Real.sqrt v ≤ 0.243 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.trans (by norm_num)⟩
  have hc : 0.55 ≤ 1.20 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v := by
    linarith only [h, hv', hz]
  exact add_le_add (by linarith only [hv]) (mul_le_mul_of_nonneg_right hc hq)

/-- **(G17)** The three estimates for the total mean, the quadratic moment,
the trace-free moment and the last axis, in the normalization of (G15). -/
theorem self_g_seventeen_scalar {s z v ℓ q U E r b p : ℝ} (hs : 0 < s)
    (hz : 0 < z) (hz' : z ≤ 0.388) (hv : 0 ≤ v) (hv' : v ≤ 0.059) (hl : 0 ≤ ℓ)
    (hq : 0 ≤ q) (hU : 0 ≤ U) (_hE : 0 ≤ E) (hr : 0 ≤ r)
    (hQ : z * q ≤ 0.044) (hp : p ^ 2 ≤ 17 * s * v) (hb : 3 / 16 * b ^ 2 ≤ s * (z * q))
    (ha :
      0.507 * v + 0.0315 * ℓ +
        (1.20 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * (z * q) +
        0.80 * (z * U) + 3.2 * (z * E) + 0.10 * z * r ≤
        (1.87934 + 0.00771 * z - 1.60 / (1 - 0.2407 * z)) * z - 0.0129)
    (hc :
      0.43 * v + 0.063 * ℓ +
        (1.28 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * (z * q) +
        3.79 * (z * E) + 1.12 * (z * U) + 0.212 * z * r ≤
        0.00248 + z * (2.3071 + 0.00997 * z - 2.0352 / (1 - 0.2407 * z))) :
    3.79 * (s * (z * E)) + (0.173 + 0.451 * ℓ) * b ^ 2 + 0.016 * p ^ 2 +
      0.063 * (s * ℓ) < 0.03857 * s ∧
    3.79 * (s * (z * E)) + (0.185 + 0.451 * ℓ) * b ^ 2 + 0.009 * p ^ 2 +
      0.063 * (s * ℓ) < 0.03857 * s ∧
    3.20 * (s * (z * E)) + (0.103 + 0.451 * ℓ) * b ^ 2 + 0.0298 * p ^ 2 +
      0.0315 * (s * ℓ) < 0.03460 * s := by
  have hq' := mul_nonneg hz.le hq
  have hu := mul_nonneg hz.le hU
  have ho := mul_nonneg hz.le hr
  obtain ⟨h₁, h₂⟩ := seventeen_pair (z := z) hv hq' hQ
  have h₃ := seventeen_third hz' hv hv' hq'
  have hR := hc.trans_lt (self_g_seventeen_bounds hz.le hz')
  have hR' := ha.trans_lt (self_g_seventeen_a_bound hz.le hz')
  have hA : 3.79 * (z * E) + (0.9251 + 2.41 * ℓ) * (z * q) + 0.016 * 17 * v +
      0.063 * ℓ < 0.03856 := by linarith only [h₁, hR, hu, ho]
  have hB : 3.79 * (z * E) + (0.9916 + 2.41 * ℓ) * (z * q) + 0.009 * 17 * v +
      0.063 * ℓ < 0.03856 := by linarith only [h₂, hR, hu, ho]
  have hC : 3.20 * (z * E) + (0.55 + 2.41 * ℓ) * (z * q) + 0.0298 * 17 * v +
      0.0315 * ℓ < 0.03460 := by linarith only [h₃, hR', hu, ho]
  have hℓb := mul_le_mul_of_nonneg_left hb hl
  have hb₀ := sq_nonneg b
  have hb₁ := mul_nonneg hl hb₀
  refine ⟨?_, ?_, ?_⟩
  · linarith only [mul_lt_mul_of_pos_left hA hs, hp, hb, hℓb, hb₀, hb₁, hs]
  · linarith only [mul_lt_mul_of_pos_left hB hs, hp, hb, hℓb, hb₀, hb₁, hs]
  · linarith only [mul_lt_mul_of_pos_left hC hs, hp, hb, hℓb, hb₀, hb₁]

end HarmonicMap
