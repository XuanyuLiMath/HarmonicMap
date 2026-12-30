module

public import HarmonicMap.SixSphere.SelfG9
public import HarmonicMap.SixSphere.SelfG10Axes
public import HarmonicMap.SixSphere.SelfG10Test
public import HarmonicMap.SixSphere.SelfG10Lower
public import HarmonicMap.SixSphere.SelfG10Ratio
public import HarmonicMap.SixSphere.SelfG10Exclusion
import HarmonicMap.SixSphere.AngularFrame

/-!
# Separation of the two smallest axes (G10)

III.1.17, `main.tex` lines 8528–8614. If the next axis were also
small, the trial supported on these two axes would contradict the
comparison with the retained diagonal gain.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **(G10)** for the matched frame surviving (G9). -/
theorem self_g_ten {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hz' : (sixHarmonics u x).z < 0.44)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89)
    (hd : spread x < 0.25) (hl : x (Fin.last 6) < 0.16) :
    0.53 < x 5 := by
  by_contra! h₆
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hz : 0 < (sixHarmonics u x).z := div_pos (sub_pos.mpr ht) hs0
  let a := x 5
  let l := x (Fin.last 6)
  let b := a + l
  let w := (a ^ 2 + l ^ 2) / b
  obtain ⟨ha, hb, -, hsep, hvar⟩ := self_g_ten_axes hsum hF.antitone hx hd hl h₆
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hw : 2 * b * w - b ^ 2 = (a - l) ^ 2 := by
    unfold w
    rw [mul_assoc, mul_div_cancel₀ _ hb0.ne']
    unfold b
    ring
  have hvar' : (2 - b) ^ 2 / 10 + (2 * b * w - b ^ 2) / 14 ≤ spread x := by
    rw [hw]
    exact hvar
  have hR := self_g_ten_ratio hsum hF.antitone (hx _) hl.le ha h₆
  have hlow := self_g_ten_lower ha h₆ (hx _) hl.le hb
  obtain ⟨p, hmono, hp, hp', hp0, hS, hT, hZ'⟩ := self_g_ten_test hF.antitone hx hsep h₆ hb
  have hT' : (∑ i, x i * p i ^ 2) ≤ 0.007 := by
    rw [hT, div_le_iff₀ hb0]
    change 0.418 ≤ b at hb
    linarith only [hb]
  have hj := self_j_three_refined hu hF hA hs ht ht' hZ (hd.le.trans (by norm_num)) hz' he'
    hze hw0 hX hmono hp hp' hp0 hS.le hT' (A := 1.631) (B := 1.435) (C := 0.476)
    (Or.inl ⟨rfl, rfl, rfl⟩)
  dsimp only at hj
  rw [hS, hT] at hj
  exact self_g_ten_exclusion hz hd (spread_nonneg x) hb hz'.le hvar' hR hZ' hlow hj

/-- An orthogonal self-link or a matched frame satisfying (G1) through (G10). -/
theorem isometry_or_g_ten_self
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
      0.53 < x 5 := by
  rcases isometry_or_g_nine_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hp, hw,
      hZ, hs, hw', hX, hd, hl, hd'⟩
  · exact Or.inl h
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    hz, hp, hw, hZ, hs, hw', hX, hd, hl, hd',
    self_g_ten hu hF hA hs (sub_pos.mp ht) ht' hZ hz hb hp hw hX hd hl⟩

end HarmonicMap
