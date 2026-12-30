module

public import HarmonicMap.SixSphere.SelfAxis
public import HarmonicMap.SixSphere.SelfMA

/-!
# The matched singular frame through (MA)

III.1.12. Apply (AX2) to the largest axis in the frame from (G5),
retaining the original singular vectors.
-/

open Metric Matrix

public section

namespace HarmonicMap

/-- A stable nonconstant smooth self-link is orthogonal or satisfies all five
bounds of (MA) in a single ordered frame. -/
theorem isometry_or_mean_bounds_self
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
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.065 ∧ D.z < 0.50 ∧
      D.z * D.eStar < 0.010 ∧ D.w < 0.080 ∧ D.Z₀ < 0.56 ∧ 0.925 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 2 ∧ spread x < 0.335 := by
  rcases isometry_or_fifth_bounds_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hZ, hs,
      hw, -, hd⟩
  · exact Or.inl h
  obtain ⟨hp, hw', hs', hZ'⟩ :=
    self_ma_bounds hu hF hs (sub_pos.mp ht) ht' hZ hd.le hz hb
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨hJ, hX⟩ :=
    self_axis_bound hu.toIsSmoothLink hu.harmonic hF hs0 (sub_pos.mp ht) 0
  have hz0 : 0 ≤ (sixHarmonics u x).z := (div_pos ht hs0).le
  have hX' : x 0 < 2 := by
    change (sixHarmonics u x).z < 0.50 at hz
    linarith only [hX, hz, hp, mul_nonneg hz0 hJ]
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    hz, hp, hw', hZ', hs', hw, hX', hd⟩

end HarmonicMap
