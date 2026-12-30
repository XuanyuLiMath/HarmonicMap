module

public import HarmonicMap.Defs.Harmonics
import HarmonicMap.SixSphere.ReductionRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Allocation of the odd round weights

III.5D.2 of `main.tex`. Separate the cubic and quintic masses in
(RE11). From degree seven on, the eigenvalue is at least 84, so
the remaining weights cover the excess over the cubic energy.
-/

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The odd round penalty pays for the mass and the shifted derivative in (OC1). -/
theorem self_oc_allocation {C F g a : ℝ} {u : ℕ → ℝ}
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hu : ∀ i, 0 ≤ u i) (hs : Summable u)
    (he : Summable (fun i => sphericalEigenvalue 6 (2 * i + 7) * u i))
    (hg : 0 ≤ g) (ha : g ≤ a) :
    let mass := C + F + ∑' i, u i
    let energy := 24 * C + 50 * F + ∑' i, sphericalEigenvalue 6 (2 * i + 7) * u i
    13.5 * g * mass + 1.44 * g * (energy - 24 * mass) ≤
      a * (13.5 * C + 51 * F +
        ∑' i, (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * u i) := by
  intro mass energy
  let E := fun i : ℕ => sphericalEigenvalue 6 (2 * i + 7) * u i
  have h₀ : 0 ≤ ∑' i, u i := tsum_nonneg hu
  have h₁ : 84 * (∑' i, u i) ≤ ∑' i, E i := by
    rw [← tsum_mul_left]
    refine (hs.mul_left 84).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_right ?_ (hu i)) he
    exact le_trans (by norm_num [sphericalEigenvalue]) (eig6_mono (i := 7) (by omega))
  have ht : HasSum (fun i => (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * u i)
      (2.33 * (∑' i, E i) - 47.78 * (∑' i, u i)) := by
    refine ((he.hasSum.mul_left 2.33).sub (hs.hasSum.mul_left 47.78)).congr_fun fun i => ?_
    rw [sub_mul, mul_assoc]
  rw [ht.tsum_eq]
  have hp : 0 ≤ 13.5 * C + 51 * F + (2.33 * (∑' i, E i) - 47.78 * (∑' i, u i)) := by
    linarith only [hC, hF, h₀, h₁]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hp)
  change 13.5 * g * (C + F + ∑' i, u i) +
    1.44 * g * (24 * C + 50 * F + (∑' i, E i) - 24 * (C + F + ∑' i, u i)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₁ hg, mul_nonneg hg h₀, mul_nonneg hg hF]

/-- The unused part of the cubic charge upgrades its spread coefficient from 17 to 41. -/
theorem self_oc_allocation_cubic (b v : 𝔽) :
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    19 + 41 * σ ≤ 19 + 17 * σ + 36 * (g - σ) := by
  dsimp only
  linarith only [sq_nonneg ‖v‖]

end HarmonicMap
