module

public import HarmonicMap.SixSphere.SelfWRUpper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Passing the projected bounds to the full weak average

III.4A.2–3, `main.tex` lines 13743–13817. The last pivot
is a fixed multiple of the round eigenvalue. The summable
energy series therefore controls the boundary term.
-/

open Filter Finset Topology

public section

namespace HarmonicMap

/-- Apply the finite comparison and then take the limit in the scalar costs. -/
theorem self_wr_limit (F D Z : ℕ → ℝ)
    (hD : ∀ i, D i = ((i : ℝ) + 6) * selfZonalC i * F (i + 1) +
      (1 - (i : ℝ)) * selfZonalLower i * F (i - 1))
    (hZ : ∀ i, Z i = selfZonalC i * F (i + 1) + selfZonalLower i * F (i - 1))
    {S V L : ℝ} (hs : HasSum (fun j => D j ^ 2) S)
    (hv : HasSum (fun j => Z j ^ 2) V)
    (hl : HasSum (fun j => selfWRLambda j * F j ^ 2) L)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (E : ℝ) (r : ℕ) (h₀ : selfWRLower A B F r = 0)
    {M : ℝ} (hm : HasSum (fun i => F (2 * i + r) ^ 2) M)
    (p H W : ℝ)
    (hp : ∀ n : ℕ, 12 ≤ n → H ≤
      (∑ i ∈ range n, selfWRBand A B C E F (2 * i + r)) +
        p * selfWRLambda (2 * n + r) * F (2 * n + r) ^ 2 + W) :
    H ≤ A * S + B * V + C * L - E * M + W := by
  have hs' : Summable (fun i => selfWRLambda (2 * i + r) * F (2 * i + r) ^ 2) :=
    hl.summable.comp_injective (i := fun i => 2 * i + r) (fun _ _ h => by simpa using h)
  have hk := (((hm.tendsto_sum_nat.const_mul E).const_sub (A * S + B * V + C * L)).add
    (hs'.tendsto_atTop_zero.const_mul p)).add_const W
  rw [mul_zero, add_zero] at hk
  apply ge_of_tendsto hk
  filter_upwards [eventually_ge_atTop 12] with n hn
  rw [← mul_assoc p]
  exact (hp n hn).trans (add_le_add
    (add_le_add (self_wr_upper F D Z hD hZ hs hv hl hA hB hC E r h₀ n) le_rfl) le_rfl)

end HarmonicMap
