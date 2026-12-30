module

public import HarmonicMap.SixSphere.EvenSums
public import HarmonicMap.SixSphere.SelfG16Polynomial

/-!
# The displacement estimate from the combined comparison

III.1.24, `main.tex` lines 9830–9898. Bound the loss in the first
mass by the quadratic and mean masses. The coefficient of the latter
in (G15c) covers the cost of both terms in the displacement bound.
-/

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The energy expansion with the quadratic contribution kept separate. -/
theorem self_g_sixteen_energy {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (x : Fin 7 → ℝ) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    let D := sixHarmonics u x
    D.w ≤ D.z / 18 + 5 / 9 * (D.z * D.q 2) + 4 / 3 * (D.z * D.eStar) := by
  intro D
  have hz : 0 < D.z := div_pos (sub_pos.mpr ht) hs
  obtain ⟨h, -, -, hq, hr⟩ := even_degree_identity (x := x) hu hs ht
  have hsum : 0 ≤ ∑' i : ℕ,
      (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4) := by
    apply tsum_nonneg
    intro i
    exact mul_nonneg (sub_nonneg.mpr (le_trans (by norm_num)
      (sphericalEigenvalue_six_ge (by omega)))) (hq _)
  have h' : D.w / D.z ≤ 1 / 18 + 5 / 9 * D.q 2 + 4 / 3 * D.eStar := by
    linarith only [h, hr, hsum]
  exact ((div_le_iff₀ hz).mp h').trans_eq (by ring)

/-- **(G16), first inequality.** Positivity of the comparison polynomial
forces a strict upper bound even at zero variance. -/
theorem self_g_sixteen_displacement {z w v ℓ q U E r : ℝ} (hz : 0 < z)
    (hz' : z ≤ 0.388) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hv : 0 ≤ v) (hv' : v ≤ 0.059)
    (hU : 0 ≤ U) (he : 0 ≤ E) (hr : 0 ≤ r)
    (hw : w ≤ z / 18 + 5 / 9 * (z * q) + 4 / 3 * (z * E))
    (hc :
      0.43 * v + 0.063 * ℓ +
        (1.28 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * (z * q) +
        3.79 * (z * E) + 1.12 * (z * U) + 0.212 * z * r ≤
        0.00248 + z * (2.3071 + 0.00997 * z - 2.0352 / (1 - 0.2407 * z))) :
    w + 0.29 * v + 0.060 * ℓ < 0.044 := by
  let a := Real.sqrt v
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha' : a ≤ 0.243 := Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.trans (by norm_num)⟩
  have h := self_g_sixteen_polynomial hz.le hz' ha ha' hl hl'
  rw [show a ^ 2 = v from Real.sq_sqrt hv] at h
  let L := 1.28 - 0.80 * z - 1.154 * a - 0.98 * v + 2.41 * ℓ
  have hL : 0 ≤ L := by unfold L; linarith only [hz', ha', hv', hl]
  have hL' : L ≤ 1.521 := by unfold L; linarith only [hz, ha, hv, hl']
  have hcost := mul_le_mul_of_nonneg_right hL' (mul_nonneg hz.le he)
  by_contra! hn
  have hlower : 0.044 - z / 18 - 0.29 * v - 0.060 * ℓ ≤
      5 / 9 * (z * q) + 4 / 3 * (z * E) := by linarith only [hn, hw]
  have hterm := mul_le_mul_of_nonneg_left hlower hL
  unfold L at hterm hcost
  unfold a at hterm hcost h
  linarith only [h, hc, hterm, hcost, mul_nonneg hz.le he, mul_nonneg hz.le hU,
    mul_nonneg hz.le hr]

end HarmonicMap
