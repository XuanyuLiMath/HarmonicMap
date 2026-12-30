module

public import HarmonicMap.SixSphere.SelfAKPair
public import HarmonicMap.SixSphere.SelfAKFourth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The strong symmetric multiplier

III.5A.1 of `main.tex`. Combine the fourth moment with
the subtraction of one sixth of the squared trace.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The sharp diagonal bound for the symmetric coefficient in (5A.1). -/
theorem self_ak_symmetric (S M : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hm : Mᵀ = M) (hz : M.trace = 0) {K : ℝ} (hk : 0 ≤ K) (hn : ‖M‖ ^ 2 = 1.5 * K ^ 2) :
    |(S * M * Sᵀ).trace| ≤ Real.sqrt 0.8 * K * ‖S‖ ^ 2 := by
  have hc := self_ak_pair_sq (S * S) M hz
  have htr : (S * S).trace = ‖S‖ ^ 2 := by simpa only [hs] using self_ak_trace S
  rw [hm, htr, hn] at hc
  have h := mul_le_mul_of_nonneg_right (self_ak_fourth S hs ht) (sq_nonneg K)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, hs, trace_mul_comm, ← Matrix.mul_assoc, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 0.8)]
  linarith only [hc, h]

end HarmonicMap
