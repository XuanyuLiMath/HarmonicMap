module

public import HarmonicMap.SixSphere.SelfJEight
public import Mathlib.Analysis.Real.Sqrt
import HarmonicMap.SixSphere.AngularFrame

/-!
# Maximizing the right side of (J8)

III.1.21, `main.tex` lines 9374–9386. The pointwise comparison
also implies the displayed inequality with the function D from
III.1.16. For (G13) we use the stronger pointwise estimate directly.
-/

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The maximum used in the scalar exclusion, by completing the square. -/
theorem self_stress_maximum {C b z : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hz : 0 < 1 - 0.2407 * z) :
    z * (C - b / (1 - 0.2407 * z)) ≤ (Real.sqrt C - Real.sqrt b) ^ 2 / 0.2407 := by
  have h := sq_nonneg (Real.sqrt C * (1 - 0.2407 * z) - Real.sqrt b)
  rw [sub_sq, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hb] at h
  rw [sub_sq (Real.sqrt C), Real.sq_sqrt hC, Real.sq_sqrt hb]
  rw [le_div_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_right _ hz
  rw [mul_right_comm _ (0.2407 : ℝ), mul_assoc z, sub_mul, div_mul_cancel₀ _ hz.ne']
  linarith only [h]

/-- The square-root form of (J8). -/
theorem self_j_eight_maximum {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hz' : (sixHarmonics u x).z < 0.44)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725)
    (hl : 0.10 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) < 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let d := spread x
    let T := correctionMass 0.030 x
    let ℓ := x (Fin.last 6)
    let y := (7 - ℓ) / 6
    let n := 0.03 * (1 / y + 1 / ℓ)
    (0.042 + 0.308 * spreadGain x) * d - 2.669 * T +
      ((1 - ℓ) ^ 2 / 6) * (4 * y * ℓ / (y + ℓ) ^ 2) *
        (0.090 + 0.419 * n + 1.72 * n ^ 2) ≤
      (Real.sqrt (1.8142 + 0.0091 * 0.44 + 0.0379 * d + 1.803 * T) -
        Real.sqrt 1.7) ^ 2 / 0.2407 := by
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨hx, -, -⟩ := frame_facts hF hs0
  have hT : 0 ≤ correctionMass 0.030 x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)
  have h := self_j_eight hu hF hA hs ht ht' hZ hz' hze hw0 hl hl' hv
  dsimp only at h ⊢
  exact h.trans (self_stress_maximum (by linarith only [hT, spread_nonneg x])
    (by norm_num) (by linarith only [hz']))

end HarmonicMap
