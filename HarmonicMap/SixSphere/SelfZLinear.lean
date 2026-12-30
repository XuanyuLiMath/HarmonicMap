module

public import HarmonicMap.SixSphere.CoreUses
import HarmonicMap.SixSphere.LinkScalars

/-!
# The linear bound for the positive diagonal variations

III.1.13, `main.tex` lines 7703–7707. The mass estimate in (E.AX)
with the improved bounds following (G7) gives the constant three.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The choice `D_f = 61.5` in (FM) for (J3). -/
theorem self_z_linear {k : ℕ} {u : 𝔼 6 → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
    {x : Fin 7 → ℝ} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0.932 ≤ firstHarmonicMass u) (hx : x 0 ≤ 1.89) (hB : ‖sphereAverage u‖ ^ 2 ≤ 0.010) :
    IsLinearBound u 6 61.5 := by
  have hs0 : 0 < firstHarmonicMass u := lt_of_lt_of_le (by norm_num) hs
  have hm := degreeMass_two_le hu
  have hs1 : firstHarmonicMass u ≤ 1 := by
    linarith only [hm, (degreeMass_sums hu).2.2.2.2 2, sq_nonneg ‖sphereAverage u‖]
  refine isLinearBound_of_unit (c₀ := 3) (by norm_num) (fun b hb => ?_) (by norm_num)
  have hAb : ‖firstHarmonic u b‖ ^ 2 ≤ 1.89 := by
    have h := normSq_normalizedHarmonic_le hF hs0 b
    rw [hb, one_pow, mul_one, normalizedHarmonic, smul_apply, norm_smul, mul_pow, norm_inv,
      Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt hs0.le, inv_mul_le_iff₀ hs0] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hx hs0.le).trans (by linarith only [hs1]))
  linarith only [energy_linear_ge hu hharm hb, hAb, hm, hs, hB]

end HarmonicMap
