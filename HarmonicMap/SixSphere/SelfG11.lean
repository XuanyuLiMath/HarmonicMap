module

public import HarmonicMap.SixSphere.SelfG10
public import HarmonicMap.SixSphere.SelfG11Choice
public import HarmonicMap.SixSphere.SelfG11Upper
import HarmonicMap.SixSphere.AngularFrame

/-!
# First bound on the spread of the first six axes (G11)

III.1.17, `main.tex` lines 8616–8653. Apply the centered comparison
with the improved lower bound for the sixth axis.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **(G11)** for the same matched frame as (G10). -/
theorem self_g_eleven {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hz' : (sixHarmonics u x).z < 0.44)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89)
    (hd : spread x < 0.25) (hl : x (Fin.last 6) < 0.16) (h₆ : 0.53 < x 5) :
    spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.088 := by
  by_contra! hv
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  obtain ⟨p, τ, hp, hp', hτ, hp₆, hp₇, hP, hm, hL, hL', hT, hlow⟩ :=
    self_g_eleven_choice hx hsum hF.antitone hX.le hv h₆.le hl.le
  have hj := self_j_four hu hF hA hs ht ht' hZ (hd.le.trans (by norm_num)) hz' hze hw0 hX
    hp hp' (le_trans (by norm_num) h₆.le) (hl.le.trans (by norm_num)) hτ
    hp₆ hp₇ hP (hm.trans (by norm_num)) (hT.trans (by norm_num))
  have hz : 0 < (sixHarmonics u x).z := div_pos (sub_pos.mpr ht) hs0
  dsimp only at hj
  unfold spreadGain at hj
  rw [mul_add τ (0.585 * _) (0.13 * _),
    mul_left_comm τ (0.585 : ℝ), mul_left_comm τ (0.13 : ℝ)] at hj
  exact self_g_eleven_upper hz hz'.le (spread_nonneg x) hd.le hL hL' hm hT hlow hj

/-- An orthogonal self-link or a matched frame satisfying (G1) through (G11). -/
theorem isometry_or_g_eleven_self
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
      0.53 < x 5 ∧ spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.088 := by
  rcases isometry_or_g_ten_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hp, hw,
      hZ, hs, hw', hX, hd, hl, hd', h₆⟩
  · exact Or.inl h
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    hz, hp, hw, hZ, hs, hw', hX, hd, hl, hd', h₆,
    self_g_eleven hu hF hA hs (sub_pos.mp ht) ht' hZ hz hp hw hX hd hl h₆⟩

end HarmonicMap
