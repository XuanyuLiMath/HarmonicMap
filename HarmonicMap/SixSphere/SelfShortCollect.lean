module

public import HarmonicMap.SixSphere.SelfShortInputs

/-!
# Collecting the payments after (28)

III.1.9, `main.tex` lines 6596–6620. The variance and projection
costs use the same mass of centered even harmonics.
-/

public section

namespace HarmonicMap

/-- Collect a bounded variance loss and an even-degree loss. -/
theorem self_short_collect
    {F A o r m k M σ e V y q U RC Q G d T N R v B p L : ℝ}
    (he : 0 ≤ e) (hr : 0 ≤ r) (ho : 0 < o)
    (hq : 0 ≤ q) (hU : 0 ≤ U) (h8 : 8 * (q + U) ≤ R * v)
    (hB : 0 ≤ B) (hy : 0 ≤ y) (hV : V ≤ y)
    (hl : L ≤ F - A) (hm : M ≤ m - k)
    (hb : -(B * q) ≤ Q * q + (-G * 0.40 * d * U + T) + N)
    (hp : RC ≤ R * p)
    (hg : F + o * r + ((m - k - σ) * e - V * (q + U) - RC + Q * q
      - G * 0.40 * d * U + T + N) ≤ A) :
    L + (M - σ) * e ≤ R * (p + v * ((B + y) / 8)) := by
  have hc : B * q + V * (q + U) ≤ R * v * ((B + y) / 8) := by
    linarith only [mul_le_mul_of_nonneg_left h8 (add_nonneg hB hy),
      mul_le_mul_of_nonneg_right hV (add_nonneg hq hU), mul_nonneg hB hU]
  linarith only [hl, hg, hp, hb, hc, mul_le_mul_of_nonneg_right hm he, mul_nonneg ho.le hr]

/-- The mass of the centered even harmonics in the projection cost. -/
theorem self_even_mass_cost {D : SixHarmonics} (hc : D.Coupled) :
    0 ≤ D.U ∧ 8 * (D.q 2 + D.U) ≤ D.R₀ * D.vStar := by
  have he : 0 ≤ D.eStar := div_nonneg hc.B_nonneg hc.t_pos.le
  have hR : 0 < D.R₀ := by change 0 < 1 + 6 * D.eStar; positivity
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hc.q_nonneg (2 * i + 4)
  have hv : D.R₀ * D.vStar = 8 * D.q 2 + 30 * D.U := mul_div_cancel₀ _ hR.ne'
  exact ⟨hU, by linarith only [hv, hU]⟩

/-- The mean coefficient pays six times the maximal loss in the third bound. -/
theorem self_third_collect {L z d t e R T : ℝ} (hz : 0 ≤ z) (ht : t ≤ z)
    (hd : d ≤ 0.75) (he : 0 ≤ e) (hR : R = 1 + 6 * e) (hR' : R ≤ 1.39)
    (hT : T ≤ 0.18)
    (h : L + ((5.45 - 0.806 * d + 0.74 * z + 1.55 * z ^ 2 - 1.3 * (t * R))
      - 3.45) * e ≤ R * T) : L ≤ T := by
  have hr : 0 ≤ R := by linarith only [he, hR]
  have ht' : t * R ≤ z * 1.39 := mul_le_mul ht hR' hr hz
  have hm : 6 * T ≤ 5.45 - 0.806 * d + 0.74 * z + 1.55 * z ^ 2
      - 1.3 * (t * R) - 3.45 := by
    linarith only [hd, ht', hT, sq_nonneg (z - 0.345), hz]
  linarith only [h, mul_le_mul_of_nonneg_right hm he, congrArg (· * T) hR]

end HarmonicMap
