module

public import HarmonicMap.SixSphere.SelfJComparison

/-!
# Matched singular vectors after the two odd wedge comparisons

III.1.12–13, `main.tex` lines 7470–7585. Keep the axes from (MA)
through (G6) and (G7), then sharpen the elementary bounds in that frame.
-/

open Metric Matrix

public section

namespace HarmonicMap

/-- The smooth self-link is orthogonal or lies in the range following (G7). -/
theorem isometry_or_j_bounds_self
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
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.065 ∧ D.z < 0.44 ∧
      D.z * D.eStar < 0.010 ∧ D.w < 0.0725 ∧ D.Z₀ < 0.50 ∧ 0.932 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 1.89 ∧ spread x < 0.30 := by
  rcases isometry_or_mean_bounds_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hp, hw,
      hZ, hs, hw', hX, hd⟩
  · exact Or.inl h
  let D := sixHarmonics u x
  have hs0 : 0 < D.s := lt_trans (by norm_num) hs
  have ht0 : 0 < D.t := ht
  have hz0 : 0 < D.z := div_pos ht0 hs0
  have hJ1 := self_j_one hu hF hs (sub_pos.mp ht) ht' hZ hd.le hz hb hp hw hX
  have hd' : spread x < 0.30 :=
    self_g6_of_j_one hx h7 hF.antitone hX.le hd.le hz0 hz.le hJ1
  have hJ2 := self_j_two hu hF hs (sub_pos.mp ht) ht' hZ hd'.le hz hp hw hX
  have hz' : D.z < 0.44 :=
    self_g7_of_j_two hx h7 hF.antitone hX.le hd'.le hz0 hz.le hJ2
  obtain ⟨hJ, haxis⟩ :=
    self_axis_bound hu.toIsSmoothLink hu.harmonic hF hs0 (sub_pos.mp ht) 0
  change D.z * D.eStar < 0.010 at hp
  have hX' : x 0 < 1.89 := by
    change x 0 - 1 ≤ 1.75 * D.z + 12 * D.z * D.eStar - D.z * _ at haxis
    linarith only [haxis, hz', hp, mul_nonneg hz0.le hJ]
  have hw1 : D.w < 0.0725 := by
    change D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) at hw'
    linarith only [hw', hz', hp]
  have hs1 : 0.932 < D.s := by
    have h : 1 - D.s < 0.0725 * D.s := (div_lt_iff₀ hs0).mp hw1
    linarith only [h]
  have hZ1 : D.Z₀ < 0.50 := by
    have h : D.Z₀ = D.z * (1 + 6 * D.eStar) := by
      change (D.t + 6 * D.B) / D.s = D.t / D.s * (1 + 6 * (D.B / D.t))
      field_simp
    linarith only [h, hz', hp]
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    hz', hp, hw1, hZ1, hs1, hw', hX', hd'⟩

end HarmonicMap
