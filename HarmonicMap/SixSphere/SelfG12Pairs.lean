module

public import HarmonicMap.SixSphere.SelfG12Weights
public import HarmonicMap.SixSphere.SelfG12Ratio
public import HarmonicMap.SixSphere.SelfG12Incident

/-!
# The row gain at the first localized comparison

III.1.20, `main.tex` lines 8922–8977. Average the inverse weight
on the first six axes and add the lower bound for the incident pairs.
-/

open Finset

public section

namespace HarmonicMap

private theorem g_twelve_gain {R H a : ℝ} (hR : 0.810 ≤ R)
    (hH : R / 9 + 0.0084 * (1 - R) ≤ H) (ha : 0.124 ≤ a) (ha' : a ≤ 0.157) :
    let T := 0.44 ^ 2 - (0.44 + 0.4) ^ 2 + 2 * a * 0.4 - 2 * 0.62 ^ 2 * R +
      (3 * (0.44 + 0.4) + 6 * 0.62 - 2 * a) ^ 2 / 3 * H
    (-0.014) ≤ (35 / 22) / 7 * (6 * T - 2 * (0.44 - a) * 0.4 - 0.4 ^ 2) := by
  intro T
  have hs : 5.926 ^ 2 ≤ (6.24 - 2 * a) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num)
    linarith only [ha']
  have hd := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hR)
  have hq := mul_le_mul_of_nonneg_left hH (sq_nonneg (6.24 - 2 * a))
  have ht : 0.059 ≤ T := by
    unfold T
    linarith only [hd, hq, hR, ha, sq_nonneg (a - 0.124)]
  linarith only [ht, ha]

/-- The two localized row-cost terms after removing the common factor `1/z`. -/
theorem self_g_twelve_pairs {x : Fin 7 → ℝ} (hx : Antitone x) (hs : ∑ i, x i = 7)
    (hX : x 0 ≤ 1.89) (h₆ : 0.53 ≤ x 5) (hl : 0 ≤ x (Fin.last 6))
    (hl' : x (Fin.last 6) ≤ 0.16) (hd : spread x ≤ 0.25)
    (hv : 0.059 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.088) :
    let L : ℝ := 0.44
    let p : ℝ := 0.4
    let g : ℝ := 0.62
    let y := (7 - x (Fin.last 6)) / 6
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let z := fun i : Fin 6 => x i.castSucc
    let R := fun i j => 4 * z i * z j / (z i + z j) ^ 2
    let H := fun i j => z i * z j / ((z i + 2 * z j) * (z j + 2 * z i))
    let W := fun i j => (z i - z j) ^ 2
    let avg := fun f : Fin 6 → Fin 6 → ℝ => (∑ i, ∑ j ∈ Ioi i, W i j * f i j) / (42 * v)
    let ℓ := x (Fin.last 6)
    let I := fun i => z i * ℓ / ((z i + 2 * ℓ) * (ℓ + 2 * z i))
    let a := L * spreadGain x
    let T := L ^ 2 - (L + p) ^ 2 + 2 * a * p - 2 * g ^ 2 * avg R +
      (3 * (L + p) + 6 * g - 2 * a) ^ 2 / 3 * avg H
    let S := ∑ i, I i * ((3 * L - 2 * a) * (z i - ℓ) + 3 * p * (z i - y)) ^ 2
    0.810 ≤ avg R ∧ avg R ≤ 1 ∧
      -0.014 * v + 0.013 * ℓ ≤ (35 / 22) * v / 7 * (6 * T - 2 * (L - a) * p - p ^ 2) +
        (35 / 22) / 147 * S := by
  intro L p g y v z R H W avg ℓ I a T S
  have hy : 1.14 ≤ y := by unfold y; linarith only [hl']
  have hy' : y ≤ 7 / 6 := by unfold y; linarith only [hl]
  have hz (i : Fin 6) : 0.53 ≤ z i ∧ z i ≤ 1.89 :=
    ⟨h₆.trans (hx (show i.castSucc ≤ (5 : Fin 7) from Nat.le_of_lt_succ i.isLt)),
      (hx (Fin.zero_le _)).trans hX⟩
  have hsum : ∑ i, z i = 6 * y := by
    rw [Fin.sum_univ_castSucc] at hs
    unfold z y
    linarith only [hs]
  have hvar : ∑ i, (z i - y) ^ 2 = 7 * v := (self_ea_split hs (hl'.trans (by norm_num))).1
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hR : 0.810 ≤ avg R := self_g_twelve_ratio hz hsum hvar hy hy' hv hv'
  have hanti : Antitone z := fun _ _ h => hx (Fin.castSucc_le_castSucc_iff.mpr h)
  obtain ⟨hR', hH⟩ := self_g_twelve_weights hz hanti hsum hvar hv0
  have hd' : 0.1766 ≤ spread x := by
    linarith only [hv, hl', sq_nonneg (x (Fin.last 6) - 0.16)]
  have ha : 0.124 ≤ a ∧ a ≤ 0.157 := by
    have hd0 : 0 < spread x := by linarith only [hd']
    unfold a L spreadGain
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith only [hd, hd']
  have he := self_g_twelve_incident hz hsum hy hl hl' ha.2
  have hg := mul_le_mul_of_nonneg_right (g_twelve_gain hR hH ha.1 ha.2) hv0.le
  refine ⟨hR, hR', add_le_add ?_ he⟩
  exact hg.trans_eq (by unfold T L p g; ring)

end HarmonicMap
