module

public import HarmonicMap.SixSphere.SelfStressComparison
public import HarmonicMap.SixSphere.SelfStressEvenSum
public import HarmonicMap.SixSphere.SelfStressFinish
public import HarmonicMap.SixSphere.SelfStressHeight
public import HarmonicMap.SixSphere.SelfStressLeading
public import HarmonicMap.SixSphere.SelfStressShift
public import HarmonicMap.SixSphere.SelfStressVariance
public import HarmonicMap.SixSphere.SelfZLinear
public import HarmonicMap.SixSphere.SelfJBounds
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.CoupledScalars

/-!
# Full stress moment in a matched frame

III.1.16, `main.tex` lines 8164–8476. Specialize the diagonal
comparison to the given row, then apply the bounds for the mean,
the quadratic coefficient and the remaining even degrees.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- Both numerical stress inequalities, with the same seven axes used throughout. -/
theorem self_stress_row {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hz' : (sixHarmonics u x).z < 0.44)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89)
    {β τ α' κ ε C cD DF E F rc M q₀ u₀ c' σ vC dM l Zt Zd Zc Zm ZQ ZE ZU xM cP C₀ g₁ g₂ : ℝ}
    {qq uu mmin hmin hmax th : ℝ}
    (hrp : (β = 0.425 ∧ τ = 0.030 ∧ α' = 0.90 ∧ κ = 11.8 ∧ ε = 0.015 ∧ C = 0.078 ∧
         cD = 0.522 ∧ DF = 9.96 ∧ E = 11.4 ∧ F = 12.2 ∧ rc = 0.0073 ∧ M = 0.0076 ∧
         q₀ = 0.133 ∧ u₀ = 0.264 ∧ c' = 0.240975 ∧ σ = 2.82 ∧ vC = 0.152 ∧ dM = 0.25) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ α' = 0.72 ∧ κ = 14 ∧ ε = 0.020 ∧ C = 0.074 ∧
         cD = 0.182 ∧ DF = 10.1 ∧ E = 13 ∧ F = 13 ∧ rc = 0.009 ∧ M = 0.0037 ∧
         q₀ = 0.13 ∧ u₀ = 0.18 ∧ c' = 0.3024 ∧ σ = 2.32 ∧ vC = 0.062 ∧ dM = 0.08))
    (hrm : (β = 0.425 ∧ τ = 0.030 ∧ l = 0.16 ∧ M = 0.0076 ∧ Zt = 2.669 ∧ Zd = 0.01157 ∧
         Zc = 0.00358 ∧ Zm = 1.803 ∧ ZQ = 0.269 ∧ ZE = 3.484 ∧ ZU = 0.327) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ l = 0.307 ∧ M = 0.0037 ∧ Zt = 3.014 ∧ Zd = 0.0328 ∧
         Zc = 0.0053 ∧ Zm = 2.04 ∧ ZQ = 0.178 ∧ ZE = 3.872 ∧ ZU = 0.176))
    (hrw : (β = 0.425 ∧ τ = 0.030 ∧ l = 0.16 ∧ xM = 1.89 ∧ dM = 0.25 ∧ ε = 0.015 ∧
         c' = 0.240975 ∧ cD = 0.522 ∧ cP = 0.161 ∧ C₀ = 0.080 ∧ g₁ = 0.01452 ∧
         g₂ = 0.821) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ l = 0.307 ∧ xM = 1.693 ∧ dM = 0.08 ∧ ε = 0.020 ∧
         c' = 0.3024 ∧ cD = 0.182 ∧ cP = 0.303 ∧ C₀ = 0.113 ∧ g₁ = 0.0324 ∧ g₂ = 0.954))
    (hrf : (σ = 2.82 ∧ ZE = 3.484 ∧ cP = 0.161 ∧ vC = 0.152 ∧ q₀ = 0.133 ∧ u₀ = 0.264 ∧
         ZQ = 0.269 ∧ ZU = 0.327 ∧ c' = 0.240975 ∧ rc = 0.0073 ∧ qq = 0.715 ∧
         uu = 1.15 ∧ mmin = 6.58 ∧ xM = 1.89) ∨
        (σ = 2.32 ∧ ZE = 3.872 ∧ cP = 0.303 ∧ vC = 0.062 ∧ q₀ = 0.13 ∧ u₀ = 0.18 ∧
         ZQ = 0.178 ∧ ZU = 0.176 ∧ c' = 0.3024 ∧ rc = 0.009 ∧ qq = 0.68 ∧ uu = 0.95 ∧
         mmin = 6.9 ∧ xM = 1.693))
    (hrl : (β = 0.425 ∧ τ = 0.030 ∧ rc = 0.0073 ∧ Zt = 2.669 ∧ Zd = 0.01157 ∧
         Zc = 0.00358 ∧ Zm = 1.803 ∧ C₀ = 0.080 ∧ g₁ = 0.01452 ∧ g₂ = 0.821) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ rc = 0.009 ∧ Zt = 3.014 ∧ Zd = 0.0328 ∧ Zc = 0.0053 ∧
         Zm = 2.04 ∧ C₀ = 0.113 ∧ g₁ = 0.0324 ∧ g₂ = 0.954))
    (hr : (β = 0.425 ∧ τ = 0.030 ∧ α' = 0.90 ∧ κ = 11.8 ∧ c' = 0.240975 ∧ dM = 0.25 ∧
         xM = 1.89 ∧ hmin = 0.57375 ∧ hmax = 0.641 ∧ mmin = 6.58 ∧ qq = 0.715 ∧
         uu = 1.15 ∧ th = 0.20) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ α' = 0.72 ∧ κ = 14 ∧ c' = 0.3024 ∧ dM = 0.08 ∧
         xM = 1.693 ∧ hmin = 0.648 ∧ hmax = 0.717 ∧ mmin = 6.9 ∧ qq = 0.68 ∧ uu = 0.95 ∧
         th = 0.42))
    (hC : IsInverseMomentConstant (firstHarmonicMass u) x C)
    (hd : spread x ≤ dM) (hx' : ∀ i, l ≤ x i ∧ x i ≤ xM)
    (hp : ∀ i, -ε ≤ (sevenTest τ x).p i) (hT : correctionMass τ x ≤ M)
    (hθ : (sixHarmonics u x).q 2 ≠ 0 → th ≤ (sixHarmonics u x).θ) :
    let z := (sixHarmonics u x).z
    let T := correctionMass τ x
    (β = 0.425 → 1.7 / (1 - 0.2407 * z) - 1.8136 - 0.0091 * z - 0.0379 * spread x
      + (0.0566 + 0.308 * spreadGain x + 0.080 * pairRatio x) * spread x / z -
        (1.849 / z + 1.803) * T ≤ 0) ∧
    (β = 0.48 → 1.92 / (1 - 0.2407 * z) - 1.906 - 0.0103 * z - 0.0402 * spread x - 2.04 * T
      + ((0.0597 - 0.0328 + 0.0324 + 0.308 * spreadGain x + 0.113 * pairRatio x)
        * spread x - 2.06 * T) / z ≤ 0) := by
  let D := sixHarmonics u x
  let d := spread x
  let a : ℝ := 0.60
  obtain ⟨hs0, hz, hzmax, -, he, -, -, hw, hzw, hzt⟩ :=
    self_row_data (x := x) hu.toIsSmoothLink (lt_trans (by norm_num) hs) ht
      (hZ.trans (by norm_num))
  have hz0 : 0 < D.z := div_pos (sub_pos.mpr ht) hs0
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := hc.w_le.trans_eq (by ring)
  have hd0 : 0 ≤ d := spread_nonneg x
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu.toIsSmoothLink
  have hs1 : D.s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  have hts : D.t = D.s * D.z := (mul_div_cancel₀ D.t hs0.ne').symm
  have hmean : ‖sphereAverage u‖ ^ 2 ≤ 0.010 := by
    have ht0 : 0 < D.t := sub_pos.mpr ht
    have h : D.B = D.t * D.eStar := (mul_div_cancel₀ D.B ht0.ne').symm
    change D.B ≤ 0.010
    rw [h, hts, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hz he) hs1).trans hze.le
  have hzW : 4.8 * a ^ 2 * (D.w + D.z / 18) =
      4.8 * a ^ 2 * D.z * ((1 - D.s) / D.t + 1 / 18) := by
    rw [← hzw]
    ring
  have hh := self_stress_height hz hz'.le hw hw0.le hd0 (β := β) (hmin := hmin)
    (hmax := hmax) (by
      rcases hr with ⟨rfl, -, -, -, -, rfl, -, rfl, rfl, -⟩ |
        ⟨rfl, -, -, -, -, rfl, -, rfl, rfl, -⟩
      · exact Or.inl ⟨rfl, hd, rfl, rfl⟩
      · exact Or.inr ⟨rfl, hd, rfl, rfl⟩)
  have hm := self_stress_mean_coeff hs.le hs1 hts hz hz'.le he hw hw0.le hw' hze.le hd0
    (β := β) (τ := τ) (κ := κ) (mmin := mmin) (by
      rcases hr with ⟨rfl, rfl, -, rfl, -, rfl, -, -, -, rfl, -⟩ |
        ⟨rfl, rfl, -, rfl, -, rfl, -, -, -, rfl, -⟩
      · exact Or.inl ⟨rfl, rfl, rfl, hd, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl, hd, rfl⟩)
  dsimp only at hh hm
  rw [hzt, hzW] at hh
  rw [hzW] at hm
  have hxmax : ∀ i, x i ≤ 1.89 := fun i => (hF.antitone (Fin.zero_le i)).trans hX.le
  have hv := self_stress_variance hx hsum hxmax hs0 (β := β) (τ := τ) (c' := c') (by
    rcases hr with ⟨rfl, rfl, -, -, rfl, rfl, -⟩ | ⟨rfl, rfl, -, -, rfl, rfl, -⟩
    · exact Or.inl ⟨rfl, rfl, rfl, hd⟩
    · exact Or.inr ⟨rfl, rfl, rfl, hd⟩)
  have hd' : spread x ≤ 0.25 := by
    rcases hr with ⟨-, -, -, -, -, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ <;> linarith only [hd]
  have hem := self_even_mean_le_small hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (hd'.trans (by norm_num))
  have hlin := self_z_linear hu.toIsSmoothLink hu.harmonic hF hs.le hX.le hmean
  have hg := self_stress_comparison hu hF hs ht ht' hzmax hZ.le hlin hem hA
    hrp hrm hrw hC hd hx' hp hT hv
  let H := β * ((13.5 + 30 * a ^ 2 + 0.8 * a ^ 2 * D.z +
    4.8 * a ^ 2 * D.z * ((1 - D.s) / D.t + 1 / 18) + 0.756 * d +
    4 * (D.t / (1 - 8 * D.t / 27)) / (1 - 13 * D.z / 54)) / 18) + 0.36 * d / 18
  have hh' : hmin ≤ H ∧ H ≤ hmax := hh
  have hb := self_stress_even_sum hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (H := H) (β := β) (τ := τ) (α := α') (c' := c') (q₀ := qq) (u₀ := uu) (by
      rcases hr with ⟨rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, (hx' 0).2, hd, hh'.1, hh'.2, hθ⟩
      · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, (hx' 0).2, hd, hh'.1, hh'.2, hθ⟩)
  have hH : 0.57375 ≤ H := by
    have hh₀ := hh'.1
    rcases hr with ⟨-, -, -, -, -, -, -, rfl, -⟩ | ⟨-, -, -, -, -, -, -, rfl, -⟩ <;>
      linarith only [hh₀]
  have hshift := self_stress_shift hu.toIsSmoothLink hu.harmonic hF hs0
    (0.36 + β * (0.756 - 7 * τ)) (β * 0.60 ^ 2) (18 * β * (0.60 * (4.5 - 7.1 * 0.60))) c'
  have hT0 : 0 ≤ correctionMass τ x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)
  obtain ⟨-, -, -, hq, hro⟩ := even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have h₀ : 2.5 * (2.25 * (1 - (0.60 : ℝ)) ^ 2) - 0.60 * (4.5 - 7.1 * 0.60) = 0.756 := by
    norm_num
  have hF₀ : 4 / (1 - 13 * D.z / 54) - (13.5 + 30 * 0.60 ^ 2) / 18 -
      3.5 * (2.25 * (1 - 0.60) ^ 2) - 0.8 * 0.60 ^ 2 * (1 + 2 * D.z / 27) =
      4 / (1 - 13 * D.z / 54) - 2.898 - 0.576 / 27 * D.z := by ring
  have hF₁ : 4.2 * 0.60 ^ 2 + 0.756 * (1 + D.z / 18) = 2.268 + 0.042 * D.z := by ring
  dsimp only at hg hb hshift
  simp only [mul_zero, zero_mul, zero_div, add_zero, h₀] at hg hb
  rw [hshift, hF₀, hF₁] at hg
  apply self_stress_leading hz0 hz'.le hd0 hT0 hrl
  exact self_stress_finish (H := H) (R := D.R₀) hrf (hx' 0).2 hH hm hro he (hq 2) hU
    rfl rfl hb hg

end HarmonicMap
