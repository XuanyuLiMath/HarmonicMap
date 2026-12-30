module

public import HarmonicMap.SixSphere.SelfCylStartRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Combining the odd zonal and quadratic costs

III.5D.2–4 of `main.tex`. The two columns share the odd reflection
mass at every round degree. The common weights are 13.5 at three,
51 at five and the affine energy rate from seven onwards.
-/

public section

namespace HarmonicMap

/-- The degree-by-degree allocation is summable and remains valid after weighting. -/
theorem self_hb_two_odd_join {m z n : ℕ → ℝ} {a X : ℝ}
    (ha : 0 ≤ a) (hm : ∀ j, 0 ≤ m j) (hz : ∀ j, 0 ≤ z j)
    (hb : ∀ j, Odd j → z j + m j ≤ n j) :
    let c := fun i => 2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
    let F := fun (x : ℕ → ℝ) i => c i * x (2 * i + 7)
    let A := fun (x : ℕ → ℝ) => 13.5 * x 3 + 51 * x 5 + ∑' i, F x i
    Summable (F n) → X ≤ a * A m → Summable (F z) ∧ X + a * A z ≤ a * A n := by
  intro c F A hn hx
  have hc (i) : 0 ≤ c i := by
    unfold c
    linarith only [self_cyl_lambda_odd i]
  have hm' (i) : 0 ≤ F m i := mul_nonneg (hc i) (hm _)
  have hz' (i) : 0 ≤ F z i := mul_nonneg (hc i) (hz _)
  have h (i) : F z i + F m i ≤ F n i := by
    unfold F
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hb _ ⟨i + 3, by omega⟩) (hc i)
  have sm : Summable (F m) :=
    Summable.of_nonneg_of_le hm' (fun i => (le_add_of_nonneg_left (hz' i)).trans (h i)) hn
  have sz : Summable (F z) :=
    Summable.of_nonneg_of_le hz' (fun i => (le_add_of_nonneg_right (hm' i)).trans (h i)) hn
  have h₀ := (sz.add sm).tsum_le_tsum h hn
  rw [sz.tsum_add sm] at h₀
  refine ⟨sz, le_trans (add_le_add hx (le_refl (a * A z))) ?_⟩
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ha
  unfold A
  linarith only [hb 3 ⟨1, rfl⟩, hb 5 ⟨2, rfl⟩, h₀]

end HarmonicMap
