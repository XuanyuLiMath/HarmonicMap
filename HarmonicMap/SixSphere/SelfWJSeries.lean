module

public import HarmonicMap.SixSphere.SelfWJBase
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-!
# Summing the high angular degrees for the first multiplier

III.4E.1 of `main.tex`. The two additional allowances at degrees four
and five have finite support. The multiplier cost on all remaining
degrees is proportional to the total mass of the tail.
-/

public section

namespace HarmonicMap

/-- The angular energy from degree four pays for the two low pairings
and the quadratic multiplier on the tail. -/
theorem self_wj_series {z : ℝ} (hz : 0 < 1 - z ^ 2)
    (m : ℕ → ℝ) (hm : ∀ i, 0 ≤ m i) (M : ℝ) (hM : HasSum (fun n : ℕ => m (n + 4)) M)
    (hL : Summable (fun n : ℕ => ((n : ℝ) + 4) * (n + 8) * m (n + 4))) :
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let L := fun n : ℕ => (n : ℝ) * (n + 4)
    let W := fun n => selfWRPotential z + L n * (A + selfWRSigma / s)
    (∑' n : ℕ, 3 * L (n + 4) * m (n + 4)) + 100 * r * m 4 + 160 * r * m 5 +
        Real.sqrt 20 * 7.114 * r * M ≤
      ∑' n : ℕ, W (n + 4) * m (n + 4) := by
  intro s r A L W
  have sl : Summable (fun n : ℕ => L (n + 4) * m (n + 4)) := by
    refine hL.congr fun n => ?_
    simp only [L, Nat.cast_add, Nat.cast_ofNat]
    ring
  have st : Summable (fun n : ℕ => 3 * L (n + 4) * m (n + 4)) :=
    (sl.mul_left 3).congr fun n => (mul_assoc _ _ _).symm
  have sw : Summable (fun n : ℕ => W (n + 4) * m (n + 4)) := by
    refine ((hM.summable.mul_left (selfWRPotential z)).add
      (sl.mul_left (A + selfWRSigma / s))).congr fun n => ?_
    unfold W
    ring
  let B := fun n : ℕ => if n = 4 then (100 : ℝ) else if n = 5 then 160 else 0
  have hb : HasSum (fun n : ℕ => B (n + 4) * r * m (n + 4))
      (100 * r * m 4 + 160 * r * m 5) := by
    refine ((hasSum_ite_eq (0 : ℕ) (100 * r * m 4)).add
      (hasSum_ite_eq (1 : ℕ) (160 * r * m 5))).congr_fun fun n => ?_
    by_cases h₀ : n = 0
    · subst n
      norm_num [B]
    by_cases h₁ : n = 1
    · subst n
      norm_num [B]
    simp [B, h₀, h₁, show n + 4 ≠ 5 by omega]
  rw [add_assoc _ (100 * r * m 4)]
  refine hasSum_le ?_ ((st.hasSum.add hb).add (hM.mul_left (Real.sqrt 20 * 7.114 * r))) sw.hasSum
  intro n
  have h := (self_wj_base hz).2.2 (n + 4) (by omega)
  have ht := mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp h) (hm (n + 4))
  rw [add_mul, add_mul] at ht
  exact ht

end HarmonicMap
