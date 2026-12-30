module

public import HarmonicMap.SixSphere.SelfG8
public import HarmonicMap.SixSphere.SelfJFive
public import HarmonicMap.SixSphere.SelfStressSecond
public import HarmonicMap.SixSphere.SelfStressLarge
public import HarmonicMap.SixSphere.SelfStressChord
public import HarmonicMap.SixSphere.SelfStressExclusion
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.SpreadBasic

/-!
# The least axis and the lower bound on spread (G9)

III.1.16, `main.tex` lines 8164–8526. When the least axis is at
least .16, the second stress row excludes small spread. In the
remaining range the first row contradicts the pair and cost bounds.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **(G9)** for the matched frame surviving (G8). -/
theorem self_g_nine {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hz' : (sixHarmonics u x).z < 0.44)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89)
    (hd : spread x ≤ 0.25) :
    x (Fin.last 6) < 0.16 ∧ 0.1176 < spread x := by
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨-, hsum, -⟩ := frame_facts hF hs0
  have hz : 0 < (sixHarmonics u x).z := div_pos (sub_pos.mpr ht) hs0
  have hl : x (Fin.last 6) < 0.16 := by
    by_contra! hl
    rcases le_total (spread x) 0.08 with h | h
    · exact (self_stress_second hsum h hz hz'.le).not_ge
        (self_j_five_small hu hF hA hs ht ht' hZ hz' hze hw0 hX h)
    exact self_stress_exclusion h hd hz hz'.le (self_stress_chord hsum h)
      (self_stress_large hsum hF.antitone hl hX.le)
      (self_j_five hu hF hA hs ht ht' hZ hz' hze hw0 hX hd hl)
  refine ⟨hl, ?_⟩
  linarith only [sq_sub_one_le_spread hsum (Fin.last 6), hl, sq_nonneg (x (Fin.last 6) - 0.16)]

/-- An orthogonal self-link or a matched frame satisfying (G1) through (G9). -/
theorem isometry_or_g_nine_self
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
      x 0 < 1.89 ∧ spread x < 0.25 ∧ x (Fin.last 6) < 0.16 ∧ 0.1176 < spread x := by
  rcases isometry_or_g_eight_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hp, hw,
      hZ, hs, hw', hX, hd⟩
  · exact Or.inl h
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    hz, hp, hw, hZ, hs, hw', hX, hd,
    self_g_nine hu hF hA hs (sub_pos.mp ht) ht' hZ hz hp hw hX hd.le⟩

end HarmonicMap
