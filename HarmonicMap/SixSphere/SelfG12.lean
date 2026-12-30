module

public import HarmonicMap.SixSphere.SelfG11
public import HarmonicMap.SixSphere.SelfG12Scalar
public import HarmonicMap.SixSphere.SelfJSeven
import HarmonicMap.SixSphere.AngularFrame

/-!
# Improved bound on the spread of the first six axes (G12)

III.1.20, `main.tex` lines 9246–9261. Exclude the upper interval of
six-axis spread using the localized comparison on the same matched frame.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **(G12)** for the same matched frame as (G11). -/
theorem self_g_twelve {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hX : x 0 ≤ 1.89) (h₆ : 0.53 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.16) (hd : spread x ≤ 0.25)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.088)
    (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hz' : (sixHarmonics u x).z < 0.44)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) :
    spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059 := by
  by_contra! hv
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨hx, -, -⟩ := frame_facts hF hs0
  have hz : 0 < (sixHarmonics u x).z := div_pos (sub_pos.mpr ht) hs0
  have hj := self_j_seven hu hF hs ht hα hA hA' hX h₆ hl hd hv hv' hZ hz' hze hw0
  exact hv.not_gt (self_g_twelve_scalar hz hz'.le (spread_nonneg x) hd
    (hx (Fin.last 6)) hl rfl hv' hj)

/-- An orthogonal self-link or a matched frame satisfying (G1) through (G12). -/
theorem isometry_or_g_twelve_self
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
      x 0 < 1.89 ∧ spread x < 0.25 ∧ x (Fin.last 6) < 0.16 ∧ 0.1176 < spread x ∧
      0.53 < x 5 ∧ spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059 := by
  rcases isometry_or_g_eleven_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hp, hw,
      hZ, hs, hw', hX, hd, hl, hd', h₆, hv⟩
  · exact Or.inl h
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    hz, hp, hw, hZ, hs, hw', hX, hd, hl, hd', h₆,
    self_g_twelve hu hF hs (sub_pos.mp ht) hα₀ hA hA' hX.le h₆.le hl.le hd.le hv.le hZ hz hp hw⟩

end HarmonicMap
