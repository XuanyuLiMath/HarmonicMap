module

public import HarmonicMap.SixSphere.SelfG12
public import HarmonicMap.SixSphere.SelfG13Scalar
public import HarmonicMap.SixSphere.SelfJEight
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.SelfEASplit

/-!
# Improved bound for the least axis (G13)

III.1.21, `main.tex` lines 9263–9415. The full stress comparison
excludes the closed lower endpoint .10 and everything up to .16.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **(G13)** on the matched frame obtained in (G12). -/
theorem self_g_thirteen {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hz' : (sixHarmonics u x).z < 0.44)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725)
    (hl' : x (Fin.last 6) < 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    x (Fin.last 6) < 0.10 := by
  by_contra! hl
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨-, hsum, -⟩ := frame_facts hF hs0
  have hz : 0 < (sixHarmonics u x).z := div_pos (sub_pos.mpr ht) hs0
  have hv0 : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6 := by
    have ha := (self_ea_split hsum (hl'.le.trans (by norm_num))).1
    have hb : 0 ≤ 7 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6) := by
      rw [← ha]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith only [hb]
  have hT := (self_g_thirteen_mass hF.antitone hsum hl hl' hv).1
  have hJ := self_j_eight hu hF hA hs ht ht' hZ hz' hze hw0 hl hl' hv
  exact self_g_thirteen_scalar hz hz'.le hl hl'.le rfl hv0 hv.le hT hJ

/-- An orthogonal self-link or a matched frame satisfying (G1) through (G13). -/
theorem isometry_or_g_thirteen_self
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
      x 0 < 1.89 ∧ spread x < 0.25 ∧ x (Fin.last 6) < 0.10 ∧ 0.1176 < spread x ∧
      0.53 < x 5 ∧ spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059 := by
  rcases isometry_or_g_twelve_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hp, hw,
      hZ, hs, hw', hX, hd, hl, hd', h₆, hv⟩
  · exact Or.inl h
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    hz, hp, hw, hZ, hs, hw', hX, hd,
    self_g_thirteen hu hF hA hs (sub_pos.mp ht) ht' hZ hz hp hw hl hv, hd', h₆, hv⟩

end HarmonicMap
