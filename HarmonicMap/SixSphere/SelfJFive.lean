module

public import HarmonicMap.SixSphere.SelfStressRow
public import HarmonicMap.SixSphere.SelfStressInverse
public import HarmonicMap.SixSphere.SelfStressTheta
public import HarmonicMap.SixSphere.SelfStressSquare
public import HarmonicMap.SixSphere.SelfStressSmall
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.LastScalar
import HarmonicMap.SixSphere.StressEven

/-!
# The two full stress tests

III.1.16, `main.tex` lines 8164–8199 and 8454–8476.
Apply the two rows separately so that all trial coefficients
are explicit at the point where the angular estimates enter.
-/

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **(J5)** in the region with least axis at least .16. -/
theorem self_j_five {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hz' : (sixHarmonics u x).z < 0.44)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89)
    (hd : spread x ≤ 0.25) (hl : 0.16 ≤ x (Fin.last 6)) :
    let z := (sixHarmonics u x).z
    1.7 / (1 - 0.2407 * z) - 1.8136 - 0.0091 * z - 0.0379 * spread x
      + (0.0566 + 0.308 * spreadGain x + 0.080 * pairRatio x) * spread x / z -
        (1.849 / z + 1.803) * correctionMass 0.030 x ≤ 0 := by
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨-, hsum, -⟩ := frame_facts hF hs0
  have hx (i) : 0.16 ≤ x i ∧ x i ≤ 1.89 :=
    ⟨hl.trans (hF.antitone (Fin.le_last i)), (hF.antitone (Fin.zero_le i)).trans hX.le⟩
  have hp (i) : -0.015 ≤ (sevenTest 0.030 x).p i := by
    have hi : 0 < x i := lt_of_lt_of_le (by norm_num) (hx i).1
    change -0.015 ≤ 0.030 * (1 / x i - 1)
    field_simp
    linarith only [(hx i).2]
  have hT : correctionMass 0.030 x ≤ 0.0076 := by
    refine (self_stress_square (l := 0.16) (by norm_num) (by norm_num)
      (fun i => (hx i).1) hsum 0.030).trans ?_
    have hd₀ := spread_nonneg x
    rw [div_le_iff₀ (by positivity), show (1 : ℝ) - 0.16 = 21 / 25 by norm_num,
      div_div_eq_mul_div]
    linarith only [hd]
  have h := self_stress_row hu hF hA hs ht ht' hZ hz' hze hw0 hX
    (β := 0.425) (τ := 0.030) (α' := 0.90) (κ := 11.8) (ε := 0.015) (C := 0.078) (cD := 0.522)
    (DF := 9.96) (E := 11.4) (F := 12.2) (rc := 0.0073) (M := 0.0076) (q₀ := 0.133)
    (u₀ := 0.264) (c' := 0.240975) (σ := 2.82) (vC := 0.152) (dM := 0.25) (l := 0.16)
    (Zt := 2.669) (Zd := 0.01157) (Zc := 0.00358) (Zm := 1.803) (ZQ := 0.269) (ZE := 3.484)
    (ZU := 0.327) (xM := 1.89) (cP := 0.161) (C₀ := 0.080) (g₁ := 0.01452) (g₂ := 0.821)
    (qq := 0.715) (uu := 1.15) (mmin := 6.58) (hmin := 0.57375) (hmax := 0.641) (th := 0.20)
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩)
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (self_stress_inverse_one hsum hs.le hx hd) hd hx hp hT (self_stress_theta hF hs0 ht hd hl)
  exact h.1 rfl

/-- The second stress inequality, valid even at zero spread. -/
theorem self_j_five_small {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hz' : (sixHarmonics u x).z < 0.44)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89)
    (hd : spread x ≤ 0.08) :
    let z := (sixHarmonics u x).z
    let T := correctionMass 0.0475 x
    1.92 / (1 - 0.2407 * z) - 1.906 - 0.0103 * z - 0.0402 * spread x - 2.04 * T
      + ((0.0597 - 0.0328 + 0.0324 + 0.308 * spreadGain x + 0.113 * pairRatio x)
        * spread x - 2.06 * T) / z ≤ 0 := by
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨-, hsum, -⟩ := frame_facts hF hs0
  have hx := (self_stress_small_two hsum hd).1
  have hp (i) : -0.020 ≤ (sevenTest 0.0475 x).p i := by
    have hi : 0 < x i := lt_of_lt_of_le (by norm_num) (hx i).1
    change -0.020 ≤ 0.0475 * (1 / x i - 1)
    field_simp
    linarith only [(hx i).2]
  have hT := correctionMass_le_II (fun i => (hx i).1) hsum hd
  have hθ (hq : (sixHarmonics u x).q 2 ≠ 0) : 0.42 ≤ (sixHarmonics u x).θ := by
    have h := theta_ge hu.toIsSmoothLink hF hs0 ht (r := 0.116) (by norm_num)
      (hd.trans (by norm_num)) hq
    linarith only [h]
  have h := self_stress_row hu hF hA hs ht ht' hZ hz' hze hw0 hX
    (β := 0.48) (τ := 0.0475) (α' := 0.72) (κ := 14) (ε := 0.020) (C := 0.074) (cD := 0.182)
    (DF := 10.1) (E := 13) (F := 13) (rc := 0.009) (M := 0.0037) (q₀ := 0.13) (u₀ := 0.18)
    (c' := 0.3024) (σ := 2.32) (vC := 0.062) (dM := 0.08) (l := 0.307) (Zt := 3.014)
    (Zd := 0.0328) (Zc := 0.0053) (Zm := 2.04) (ZQ := 0.178) (ZE := 3.872) (ZU := 0.176)
    (xM := 1.693) (cP := 0.303) (C₀ := 0.113) (g₁ := 0.0324) (g₂ := 0.954) (qq := 0.68)
    (uu := 0.95) (mmin := 6.9) (hmin := 0.648) (hmax := 0.717) (th := 0.42)
    (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩)
    (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (self_stress_inverse_two hsum hs.le hx hd) hd hx hp hT hθ
  exact h.2 rfl

end HarmonicMap
