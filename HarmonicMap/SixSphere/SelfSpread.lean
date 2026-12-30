module

public import HarmonicMap.SixSphere.SelfInitialBounds
public import HarmonicMap.SixSphere.SelfInterpolation
public import HarmonicMap.SixSphere.SelfRowExclusion
public import HarmonicMap.SixSphere.SelfNecessary

/-!
# First spread improvement for a stable self-link

III.1.8, (G1). The exact maximum in (24) satisfies the five interpolated
bounds. It is incompatible with the initial bounds if the spread is at
least 0.75. The argument keeps the original ordered pair of frames.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **(G1)** from the initial range (21), in any supplied singular frame. -/
theorem self_spread_lt_three_quarters {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.704 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 2.323)
    (hX : x 0 ≤ 2.963) (hd : spread x ≤ 1.51)
    (he' : (sixHarmonics u x).eStar ≤ 0.2) : spread x < 0.75 := by
  by_contra! hd'
  obtain ⟨hs0, -, hz', -, he, -⟩ := self_row_data (x := x) hu.toIsSmoothLink hs ht hZ
  have hz : 0 < (sixHarmonics u x).z := div_pos (sub_pos.mpr ht) hs0
  rcases le_total (spread x) 1.35 with hd1 | hd1
  · have hn := self_row_one_necessary hu hF hs ht ht' hZ hX hd
      (Y := 0.030) (.inl ⟨hd1, rfl⟩) hd'
    have h := self_row_chords (Y := 0.030) (.inl rfl) hd' hz'.le
    exact (not_lt_of_ge hn) (self_row_exclusion hz hz'.le hd' hd he he' (.inl rfl) h)
  · have hn := self_row_one_necessary hu hF hs ht ht' hZ hX hd (Y := 0.097) (.inr rfl) hd'
    have h := self_row_chords (Y := 0.097) (.inr rfl) hd' hz'.le
    exact (not_lt_of_ge hn) (self_row_exclusion hz hz'.le hd' hd he he'
      (Y := 0.097) (.inr hd1) h)

/-- The isometry alternative with the improved spread and the same matched axes. -/
theorem isometry_or_small_spread_self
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
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.2 ∧
      D.Z₀ < 2.323 ∧ 0.704 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 2.963 ∧ spread x < 0.75 := by
  rcases isometry_or_matched_bounds_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hB', hZ, hs, hw, hX, hd⟩
  · exact Or.inl h
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hB', hZ,
    hs, hw, hX,
    self_spread_lt_three_quarters hu hF hs (sub_pos.mp ht) ht' hZ hX.le hd.le hB'.le⟩

end HarmonicMap
