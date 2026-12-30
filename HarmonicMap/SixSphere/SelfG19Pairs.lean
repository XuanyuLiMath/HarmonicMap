module

public import HarmonicMap.SixSphere.SelfG15Weights
public import HarmonicMap.SixSphere.SelfG15Incident
public import HarmonicMap.SixSphere.SelfEA

/-!
# The localized pair gain in (G19)

III.1.27, `main.tex` lines 10253–10283. Retain the dependence of the
six-axis pair ratio on the variance in (EA6), then use the affine
lower bound for the inverse weights. The case of vanishing variance
needs only the incident pairs.
-/

open Finset

public section

namespace HarmonicMap

/-- The first six pair ratios have average at least `1 - 2.51 v`. -/
theorem self_g_nineteen_ratio {x : Fin 6 → ℝ} {y v : ℝ}
    (hs : ∑ i, x i = 6 * y) (hv : ∑ i, (x i - y) ^ 2 = 7 * v)
    (hy : 1.15 ≤ y) (hv₀ : 0 < v) (hv' : v ≤ 0.059) :
    1 - 2.51 * v ≤ (∑ i, ∑ j ∈ Ioi i, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2)) /
      (42 * v) := by
  let t := Real.sqrt (35 * v / 6) / y
  have hy₀ : 0 < y := by linarith only [hy]
  have ht₂ : 1.15 ^ 2 * t ^ 2 ≤ 35 * v / 6 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hy 2)
      (sq_nonneg t)).trans_eq ?_
    unfold t
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hy₀.ne'), Real.sq_sqrt (by positivity)]
  have ht' : t ≤ 0.511 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [ht₂, hv']
  have hratio : 1 - 2.51 * v ≤ 4 * (1 - t) * (1 + t / 5) / (2 - 4 * t / 5) ^ 2 := by
    rw [le_div_iff₀ (pow_pos (by linarith only [ht']) _)]
    have hlow : 2 - 4 * 0.511 / 5 ≤ 2 - 4 * t / 5 := by linarith only [ht']
    have hsq := pow_le_pow_left₀ (by norm_num) hlow 2
    linarith only [ht₂, hv₀, mul_le_mul_of_nonneg_left hsq hv₀.le]
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 42 * v)).trans
    (self_ea_six hy₀ hs hv (by change t < 1; linarith only [ht']))

private theorem g_nineteen_gain {R H a : ℝ} (hR : 0.8518 ≤ R)
    (hH : R / 9 + 0.0093 * (1 - R) ≤ H) (ha : 0.103 ≤ a) (ha' : a ≤ 0.148) :
    let T := 0.44 ^ 2 - (0.44 + 0.30) ^ 2 + 2 * a * 0.30 - 2 * 0.50 ^ 2 * R +
      (3 * (0.44 + 0.30) + 6 * 0.50 - 2 * a) ^ 2 / 3 * H
    0.0515 + 0.43 * (R - 0.8518) ≤ (35 / 22) / 7 * (6 * T - 2 * (0.44 - a) * 0.30 - 0.30 ^ 2) := by
  intro T
  have hs : 4.924 ^ 2 ≤ (5.22 - 2 * a) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num)
    linarith only [ha']
  have hd := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hR)
  have hq := mul_le_mul_of_nonneg_left hH (sq_nonneg (5.22 - 2 * a))
  unfold T
  linarith only [hd, hq, hR, ha, sq_nonneg (a - 0.103)]

/-- The two localized row-cost terms after removing the common factor `1/z`. -/
theorem self_g_nineteen_pairs {x : Fin 7 → ℝ} (hx : Antitone x) (hs : ∑ i, x i = 7)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : 0 ≤ x (Fin.last 6))
    (hl' : x (Fin.last 6) ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let L : ℝ := 0.44
    let p : ℝ := 0.30
    let g : ℝ := 0.50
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
    (0 < v → 1 - 2.51 * v ≤ avg R ∧ avg R ≤ 1) ∧
      (0.0515 + 0.43 * (avg R - 0.8518)) * v + 0.0185 * ℓ ≤
        (35 / 22) * v / 7 * (6 * T - 2 * (L - a) * p - p ^ 2) +
        (35 / 22) / 147 * S := by
  intro L p g y v z R H W avg ℓ I a T S
  have hy : 1.15 ≤ y := by unfold y; linarith only [hl']
  have hz (i : Fin 6) : 0.563 ≤ z i ∧ z i ≤ 1.754 :=
    ⟨h₆.trans (hx (show i.castSucc ≤ (5 : Fin 7) from Nat.le_of_lt_succ i.isLt)),
      (hx (Fin.zero_le _)).trans hX⟩
  have hsum : ∑ i, z i = 6 * y := by
    rw [Fin.sum_univ_castSucc] at hs
    unfold z y
    linarith only [hs]
  have hvar : ∑ i, (z i - y) ^ 2 = 7 * v := (self_ea_split hs (hl'.trans (by norm_num))).1
  have hd' : 0.135 ≤ spread x := by
    linarith only [hv, hl', sq_nonneg (x (Fin.last 6) - 0.10)]
  have ha : 0.103 ≤ a ∧ a ≤ 0.148 := by
    have hd0 : 0 < spread x := by linarith only [hd']
    unfold a L spreadGain
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith only [hd, hd']
  have he : 0.0185 * ℓ ≤ (35 / 22) / 147 * S :=
    self_g_fifteen_incident hz hsum hy hl hl' ha.2
  rcases (show 0 ≤ v from hv).eq_or_lt with hzero | hv0
  · refine ⟨fun h => False.elim (h.ne hzero), ?_⟩
    rw [← hzero, mul_zero, mul_zero, zero_div, zero_mul, zero_add, zero_add]
    exact he
  have hR : 1 - 2.51 * v ≤ avg R := self_g_nineteen_ratio hsum hvar hy hv0 hv'
  have hR₀ : 0.8518 ≤ avg R := by
    change v ≤ 0.059 at hv'
    linarith only [hR, hv']
  have hanti : Antitone z := fun _ _ h => hx (Fin.castSucc_le_castSucc_iff.mpr h)
  obtain ⟨hR', hH⟩ := self_g_fifteen_weights hz hanti hsum hvar hv0
  have hg := mul_le_mul_of_nonneg_right (g_nineteen_gain hR₀ hH ha.1 ha.2) hv0.le
  refine ⟨fun _ => ⟨hR, hR'⟩, add_le_add ?_ he⟩
  exact hg.trans_eq (by unfold T L p g; ring)

end HarmonicMap
