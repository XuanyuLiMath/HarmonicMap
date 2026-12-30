module

public import HarmonicMap.SixSphere.SelfSecondBounds

/-!
# The improved initial range after (G2)

III.1.9, `main.tex` lines 6526–6542. Substitute the improved energy and
mean estimates in (21), then apply the one-axis projection bound (14).
The normalized cubic moment is also bounded at zero spread.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The small-spread and low-energy branch has the stronger mass, axis and cubic bounds
used at the start of III.1.9. -/
theorem self_short_range {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hz : (sixHarmonics u x).z < 0.94) (he : (sixHarmonics u x).eStar < 0.065) :
    let D := sixHarmonics u x
    D.R₀ < 1.39 ∧ D.w < 0.225 ∧ 0.816 < D.s ∧ x 0 < 2.45 ∧
      7 / 11 + 14 / 99 * ((∑ i, x i * (x i - 1) ^ 2) / (7 * spread x)) < 1.005 := by
  intro D
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hz0 : 0 < D.z := div_pos ht0 hs
  have hr : D.R₀ < 1.39 := by
    change 1 + 6 * D.eStar < 1.39
    linarith only [he]
  have hx := (frame_facts hF hs).1
  have hw : D.w < 0.225 := by
    have hc := (coupled_sixHarmonics hu.toIsSmoothLink hF hs ht (hx 0)).w_le
    linarith only [hc, hz, mul_lt_mul_of_pos_left he hz0]
  have hs' : 0.816 < D.s := by
    have hs0 : 0 < D.s := hs
    change (1 - D.s) / D.s < 0.225 at hw
    linarith only [(div_lt_iff₀ hs0).mp hw]
  have hX : x 0 < 2.45 := by
    have ht' : linkEnergy u - 6 < 0.94 * firstHarmonicMass u := (div_lt_iff₀ hs).mp hz
    have hp := (projection_bounds le_rfl hu ht.le).2.1 (e 0) (e.norm_eq_one 0)
    rw [← real_inner_self_eq_norm_sq, hF.inner_firstHarmonic, ite_eq_left rfl] at hp
    apply lt_of_mul_lt_mul_left _ hs.le
    change 0.816 < firstHarmonicMass u at hs'
    linarith only [hp, ht', hs']
  have hθ : (∑ i, x i * (x i - 1) ^ 2) / (7 * spread x) ≤ 2.45 := by
    rcases (spread_nonneg x).eq_or_lt with hd | hd
    · rw [← hd]; norm_num
    rw [div_le_iff₀ (by positivity), spread, mul_div_cancel₀ _ (by norm_num : (7 : ℝ) ≠ 0),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ((hF.antitone (Fin.zero_le i)).trans hX.le) (sq_nonneg _)
  exact ⟨hr, hw, hs', hX, by linarith only [hθ]⟩

end HarmonicMap
