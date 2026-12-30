module

public import HarmonicMap.SixSphere.SelfChainLift
public import HarmonicMap.SixSphere.SelfChainWeight
public import HarmonicMap.SixSphere.SelfChainOperator
import Mathlib.Tactic.Positivity

/-!
# Downward action on each scalar chain

III.2C.3, `main.tex` lines 11380–11402. The operator recurrence gives
the same squared coefficient as the numerical recurrence. On a primitive
the preceding lowering step is zero.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem rescale {f g : 𝓛 →L[ℝ] 𝓛} {z : 𝓛} {r : ℝ} (he : g (f z) = r ^ 2 • z) :
    f (g (r⁻¹ • f z)) = r ^ 2 • (r⁻¹ • f z) := by
  simp only [map_smul, he]
  rw [smul_comm]

private theorem scale_cancel {x y : 𝓛} {c : ℝ} (hc : c ≠ 0)
    (h : c • x = c • y) : x = y := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using
    congrArg (fun z : 𝓛 => c⁻¹ • z) h

/-- The weight at the absent incoming step vanishes exactly. -/
theorem self_chain_boundary (i : ℕ) : selfChainWeight i (i + 1) = 0 := by
  simp [selfChainWeight]

private theorem next_eigen {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ} (hp : p ≤ i + 1)
    {z : 𝓛} (hz : z ∈ sphericalHarmonic 5 (i + 1))
    (hd : dirStep 5 (i + 1) a (dirStep 5 i a z) = selfChainWeight i p ^ 2 • z) :
    dirStep 5 (i + 1) a (dirStep 5 (i + 2) a z) =
      selfChainWeight (i + 1) p ^ 2 • z := by
  apply scale_cancel (by positivity : 2 * (i : ℝ) + 8 ≠ 0)
  rw [self_chain_operator a ha i hz, hd, smul_smul, smul_smul,
    self_chain_recurrence hp, add_smul, one_smul]

/-- Raising and then lowering has eigenvalue q² on the lifted primitive space. -/
theorem self_chain_eigen {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ} (hp : p ≤ i)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    dirStep 5 i a (dirStep 5 (i + 1) a (selfChainLift a p i x)) =
      selfChainWeight i p ^ 2 • selfChainLift a p i x := by
  induction i with
  | zero =>
    have hz : p = 0 := by omega
    subst p
    apply scale_cancel (by norm_num : (6 : ℝ) ≠ 0)
    rw [self_chain_start, self_chain_operator_zero a ha (self_chain_base hx),
      smul_smul, self_chain_zero, one_smul]
  | succ i ih =>
    have hd : dirStep 5 (i + 1) a (dirStep 5 i a (selfChainLift a p (i + 1) x)) =
        selfChainWeight i p ^ 2 • selfChainLift a p (i + 1) x := by
      rcases eq_or_lt_of_le hp with h | h
      · subst p
        have hz : dirStep 5 i a x = 0 := hx.2
        rw [self_chain_start, hz, map_zero, self_chain_boundary, zero_pow (by decide), zero_smul]
      · have ht : p ≤ i := by omega
        rw [self_chain_lift a ht]
        exact rescale (ih ht)
    exact next_eigen ha hp (self_chain_mem hp hx) hd

/-- The rising edge of a normalized chain. -/
theorem self_chain_up (a : 𝔽) {i p : ℕ} (hp : p ≤ i) (x : 𝓛) :
    dirStep 5 (i + 1) a (selfChainLift a p i x) =
      selfChainWeight i p • selfChainLift a p (i + 1) x := by
  rw [self_chain_lift a hp, smul_smul, mul_inv_cancel₀ (self_chain_pos hp).ne', one_smul]

/-- The same coefficient occurs on the falling edge, including a new primitive. -/
theorem self_chain_down {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ} (hp : p ≤ i + 1)
    {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    dirStep 5 i a (selfChainLift a p (i + 1) x) =
      selfChainWeight i p • selfChainLift a p i x := by
  rcases eq_or_lt_of_le hp with h | h
  · subst p
    have hz : dirStep 5 i a x = 0 := hx.2
    rw [self_chain_start, hz, self_chain_boundary, zero_smul]
  · have ht : p ≤ i := by omega
    rw [self_chain_lift a ht, map_smul, self_chain_eigen ha ht hx, smul_smul, sq,
      inv_mul_cancel_left₀ (self_chain_pos ht).ne']

end HarmonicMap
