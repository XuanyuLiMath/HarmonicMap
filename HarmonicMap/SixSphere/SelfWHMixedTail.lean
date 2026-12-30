module

public import HarmonicMap.SixSphere.SelfWHShift
public import HarmonicMap.SixSphere.SelfWHMasses
public import HarmonicMap.SixSphere.SelfWJEnergy
import Mathlib.Tactic.Ring

/-!
# The common price for the tail in (AW3)

III.4E.2 of `main.tex`. At weak degrees five and above, both
orthogonal components cost nine and the weak term costs three
halves of its angular eigenvalue.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

private theorem wh_mixed_tail_sum {f g : ℕ → ℝ} (hg : Summable g) (h : ∀ i, |f i| ≤ g i) :
    Summable f ∧ |∑' i, f i| ≤ ∑' i, g i := by
  have hf : Summable f := Summable.of_norm_bounded hg fun i => by
    rw [Real.norm_eq_abs]
    exact h i
  refine ⟨hf, abs_le.mpr ⟨?_, hf.tsum_le_tsum (fun i => (abs_le.mp (h i)).2) hg⟩⟩
  simpa only [tsum_neg] using hg.neg.tsum_le_tsum (fun i => (abs_le.mp (h i)).1) hf

/-- Summable costs for all terms of the mixed series with weak degree at least five. -/
theorem self_wh_mixed_tail (b Y α z : ℝ) (hR : selfWRSixR b Y ≤ 1 - 1.63 * α ^ 2)
    (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) (g : Fin 6 → 𝕋 → ℝ) (hg : ∀ k, Continuous (g k))
    {y : 𝔽 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) :
    let r := Real.sqrt (1 - z ^ 2)
    let C := fun i => selfAWC i b Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let B := fun n k => harmonicProj 5 n (g k)
    let Q := fun n j => ∑ k, degreeStep 5 (n + 1) k (B j k)
    let A := fun n => (selfModeU n)⁻¹ • Q n n
    let L := fun n => (selfModeV (n + 2))⁻¹ • Q n (n + 2)
    let V := fun n => harmonicProj 5 (n + 1) (fun η : 𝕋 => y η)
    let T := fun n : ℕ => 2 * r * (C (-(n : ℝ)) * ⟪Q n n, V n⟫ +
      C ((n : ℝ) + 6) * ⟪Q n (n + 2), V n⟫)
    let F := fun n : ℕ => 9 * ‖A n‖ ^ 2 + 9 * ‖L n‖ ^ 2 +
      1.5 * ((n : ℝ) + 1) * (n + 5) * ‖V n‖ ^ 2
    Summable T ∧ Summable F ∧ |∑' i, T (i + 4)| ≤ ∑' i, F (i + 4) := by
  intro r C B Q A L V T F
  obtain ⟨-, ha, hd, -⟩ := self_wh_masses g hg
  have hv : Summable (fun n : ℕ => 1.5 * ((n : ℝ) + 1) * (n + 5) * ‖V n‖ ^ 2) := by
    have h := (hasSum_nat_add_iff' 1).mpr (sphere_dirichlet_parseval 5 y hy)
    refine (h.summable.mul_left (1.5 : ℝ)).congr fun n => ?_
    simp only [harmonicComponentSq_eq_normSq, V, sphericalEigenvalue, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    ring
  have hf : Summable F := ((ha.mul_left 9).add (hd.mul_left 9)).add hv
  have he (i : ℕ) : |T (i + 4)| ≤ F (i + 4) := by
    have h := self_wh_shift b Y α z hR hl hz (i + 4) (by omega) B (V (i + 4))
    dsimp only at h
    simp only [ite_eq_right (show i + 4 ≠ 2 by omega), ite_eq_right (show i + 4 ≠ 3 by omega)]
      at h
    exact h
  have ht := wh_mixed_tail_sum ((summable_nat_add_iff 4).mpr hf) he
  exact ⟨(summable_nat_add_iff 4).mp ht.1, hf, ht.2⟩

end HarmonicMap
