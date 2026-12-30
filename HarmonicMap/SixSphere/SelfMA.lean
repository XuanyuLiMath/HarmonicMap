module

public import HarmonicMap.SixSphere.SelfAB

/-!
# Mean control after (G5)

III.1.12, the first four conclusions of (MA) in the same singular frame.
-/

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The mean mass, missing mass, first harmonic and adjusted excess bounds of (MA). -/
theorem self_ma_bounds {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.877 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.779)
    (hd : spread x ≤ 0.335) (hz : (sixHarmonics u x).z < 0.50)
    (he : (sixHarmonics u x).eStar < 0.065) :
    let D := sixHarmonics u x
    D.z * D.eStar < 0.010 ∧ D.w < 0.080 ∧ 0.925 < D.s ∧ D.Z₀ < 0.56 := by
  intro D
  have hs0 : 0 < D.s := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hprod := (self_b_estimates hu hF hs ht ht' (hZ.trans (by norm_num)) hd
    (hz.trans (by norm_num)) he).2
  have hx := (frame_facts hF hs0).1
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw : D.w < 0.080 := by
    have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := hc.w_le.trans_eq (by ring)
    linarith only [hw', hz, hprod]
  have hZ' : D.Z₀ = D.z * (1 + 6 * D.eStar) := by
    change (D.t + 6 * D.B) / D.s = D.t / D.s * (1 + 6 * (D.B / D.t))
    field_simp
  refine ⟨hprod, hw, ?_, by linarith only [hZ', hz, hprod]⟩
  have : 1 - D.s < 0.080 * D.s := (div_lt_iff₀ hs0).mp hw
  linarith only [this]

end HarmonicMap
