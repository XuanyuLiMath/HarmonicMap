module

public import HarmonicMap.SixSphere.SelfSpread
public import HarmonicMap.SixSphere.SelfSecondData
public import HarmonicMap.SixSphere.SelfSecondEnergy
public import HarmonicMap.SixSphere.SelfSecondLow
public import HarmonicMap.SixSphere.SelfSecondMean

/-!
# The first two energy and mean improvements

III.1.8, (G2). Apply the two comparisons in order. All scalars refer to
the same original smooth link and the same ordered singular frame.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem self_mean_adjusted_energy {t B : ℝ} (ht : 0 < t) (ht' : t < 1.8)
    (hB : 0 ≤ B) (he : B / t ≤ 0.2) (hm : (t + 6) / (1 - B) - 6 < 1.8) :
    t * (1 + 6 * (B / t)) ≤ 1.8 := by
  have hd : 0 < 1 - B := by linarith only [ht', (div_le_iff₀ ht).mp he]
  have h : (t + 6) / (1 - B) < 1.8 + 6 := by linarith only [hm]
  rw [show t * (1 + 6 * (B / t)) = t + 6 * B by field_simp]
  linarith only [hB, (div_lt_iff₀ hd).mp h]

/-- **(G2)** from the two versions of row II and (G1). -/
theorem self_second_bounds {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.704 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 2.323)
    (hX : x 0 ≤ 2.963) (hd : spread x ≤ 0.75)
    (hB : (sixHarmonics u x).eStar ≤ 0.2)
    (hm : linkEnergy u / (1 - (sixHarmonics u x).B) - 6 < 1.8) :
    (sixHarmonics u x).z < 0.94 ∧ (sixHarmonics u x).eStar < 0.065 := by
  let D := sixHarmonics u x
  obtain ⟨hs0, -, hz', hZ0, he, -⟩ := self_row_data (x := x) hu.toIsSmoothLink hs ht hZ
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hz : 0 < D.z := div_pos ht0 hs0
  have hR : D.R₀ = 1 + 6 * D.eStar := rfl
  have hZr : D.Z₀ = D.z * D.R₀ := by
    change (D.t + 6 * D.B) / D.s = D.t / D.s * (1 + 6 * (D.B / D.t))
    have h : 0 < D.s := hs0
    field_simp
  have htr : D.t * D.R₀ ≤ 1.8 := by
    apply self_mean_adjusted_energy ht0 ht' (sq_nonneg _) hB
    rw [show D.t + 6 = linkEnergy u from sub_add_cancel _ _]
    exact hm
  have hx := (frame_facts hF hs0).1
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  obtain ⟨hl, hH, hU⟩ := self_second_data hu hF hs ht ht' hZ hX hd
  have hz₁ : D.z < 0.94 := self_second_energy hR hZr hZ0 hZ.le he htr
    hc.v_nonneg hc.v_le hz'.le (spread_nonneg x) hd hH hU hl
    (self_comparison_two hu hF hs ht ht' hZ hX hd)
  exact ⟨hz₁, self_second_mean hR hZr hZ.le hc.v_nonneg hc.v_le hz hz₁.le
    (spread_nonneg x) hd hH hU hl (self_comparison_two_low hu hF hs ht ht' hZ hX hd)⟩

/-- After (G1) and (G2), the non-isometric branch has small spread,
normalized excess energy and normalized squared mean, in a matched frame. -/
theorem isometry_or_second_bounds_self
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        u ξ = toEuclideanLin A ξ) ∨
    ∃ (e f : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))
      (α x : Fin 7 → ℝ), IsSingularFrame u e x ∧ Antitone α ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, firstHarmonic u (e i) = α i • f i) ∧
      (∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) ∧
      let D := sixScalars u x
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧
      linkEnergy u / (1 - D.B) - 6 < 1.8 ∧
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.065 ∧ D.z < 0.94 ∧
      D.Z₀ < 2.323 ∧ 0.704 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 2.963 ∧ spread x < 0.75 := by
  rcases isometry_or_small_spread_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hB', hZ, hs, hw, hX, hd⟩
  · exact Or.inl h
  obtain ⟨hz, hb⟩ := self_second_bounds hu hF hs (sub_pos.mp ht) ht' hZ hX.le hd.le hB'.le he
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz,
    hZ, hs, hw, hX, hd⟩

end HarmonicMap
