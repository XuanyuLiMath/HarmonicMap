module

public import HarmonicMap.SixSphere.SelfG13
public import HarmonicMap.SixSphere.SelfG14Frame
public import HarmonicMap.SixSphere.SelfG14Ratio
public import HarmonicMap.SixSphere.SelfG14Scalar
public import HarmonicMap.SixSphere.SelfJNine
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.EvenSums

/-!
# Improved energy bound from the unshifted comparison (G14)

III.1.22, `main.tex` lines 9506–9528. Drop the nonnegative masses
in (J9) and apply the improved pair-ratio estimate.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **(G14)** on the matched frame obtained in (G13). -/
theorem self_g_fourteen {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hz' : (sixHarmonics u x).z < 0.44)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    (sixHarmonics u x).z < 0.388 := by
  let D := sixHarmonics u x
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hz : 0 < D.z := div_pos (sub_pos.mpr ht) hs0
  obtain ⟨hd, hd', -, hX⟩ := self_g_fourteen_frame hF.antitone hsum (hx _) hl hv
  have hr := self_g_fourteen_ratio hF.antitone hsum (hx _) hl hv
  have hj := self_j_nine hu hF hs ht ht' hZ hd' hz' hze hw0 hX
  obtain ⟨-, -, -, hq, ho⟩ := even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) (sub_pos.mpr ht).le
  apply self_g_fourteen_scalar hz hz'.le hd hd' hr
  dsimp only at hj
  unfold spreadGain at hj
  linarith only [hj, ho, hq 2, hU, he]

/-- An orthogonal self-link or a matched frame satisfying (G1) through (G14). -/
theorem isometry_or_g_fourteen_self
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
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.065 ∧ D.z < 0.388 ∧
      D.z * D.eStar < 0.010 ∧ D.w < 0.0725 ∧ D.Z₀ < 0.50 ∧ 0.932 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 1.89 ∧ spread x < 0.25 ∧ x (Fin.last 6) < 0.10 ∧ 0.1176 < spread x ∧
      0.53 < x 5 ∧ spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059 := by
  rcases isometry_or_g_thirteen_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hp, hw,
      hZ, hs, hw', hX, hd, hl, hd', h₆, hv⟩
  · exact Or.inl h
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    self_g_fourteen hu hF hs (sub_pos.mp ht) ht' hZ hz hp hw hl.le hv.le,
    hp, hw, hZ, hs, hw', hX, hd, hl, hd', h₆, hv⟩

end HarmonicMap
