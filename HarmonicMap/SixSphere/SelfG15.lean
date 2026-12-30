module

public import HarmonicMap.SixSphere.SelfG14
public import HarmonicMap.SixSphere.SelfG15Frame
public import HarmonicMap.SixSphere.SelfG15Range
public import HarmonicMap.SixSphere.SelfG15SharpRatio
public import HarmonicMap.SixSphere.SelfG15ThetaTwo
public import HarmonicMap.SixSphere.SelfG15Scalar
public import HarmonicMap.SixSphere.SelfJTen
import HarmonicMap.SixSphere.SelfEASplit
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.EvenSums

/-!
# The displacement inequalities on a single frame

III.1.24, `main.tex` lines 9754–9832. Combine (J10) and (J9) with the
same six-axis variance, singular frames and harmonic masses.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- (G15a), (G15b) and (G15c) with their full coefficients. -/
theorem self_g_fifteen {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.448)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw : (sixHarmonics u x).w < 0.066) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let D := sixHarmonics u x
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let ℓ := x (Fin.last 6)
    let z := D.z
    let q := D.q 2
    let E := D.eStar
    let r := D.rOdd
    let U := D.U
    0.507 * v + 0.0315 * ℓ +
      (1.20 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * (z * q) +
      0.80 * (z * U) + 3.2 * (z * E) + 0.10 * z * r ≤
      (1.87934 + 0.00771 * z - 1.60 / (1 - 0.2407 * z)) * z - 0.0129 ∧
    -0.467 * v + 0.202 * ℓ + 0.50 * (z * q) + 2 * (z * U) + 3.7 * (z * E) +
      0.70 * z * r ≤ (2.67335 + 0.0141 * z - 2.72 / (1 - 0.2407 * z)) * z + 0.096084 ∧
    0.43 * v + 0.063 * ℓ +
      (1.28 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * (z * q) +
      3.79 * (z * E) + 1.12 * (z * U) + 0.212 * z * r ≤
      0.00248 + z * (2.3071 + 0.00997 * z - 2.0352 / (1 - 0.2407 * z)) := by
  let D := sixHarmonics u x
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hz : 0 < D.z := div_pos (sub_pos.mpr ht) hs0
  obtain ⟨-, hd, h₆, hX⟩ := self_g_fourteen_frame hF.antitone hsum (hx _) hl hv'
  have hR := self_g_fifteen_sharp_ratio hF.antitone hsum (hx _) hl hv'
  have hθ := self_g_fifteen_theta_two hF hs0 ht hl hv hv'
  have h₉ := self_j_nine hu hF (lt_trans (by norm_num) hs) ht ht'
    (hZ.trans (by norm_num)) hd (hz'.trans (by norm_num)) hze (hw.trans (by norm_num)) hX
  have h₁₀ := self_j_ten hu hF hs ht hα hA hA' hX h₆ hl hd hv hv' hZ hz' hze hw
  obtain ⟨-, -, -, hq, -⟩ := even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) (sub_pos.mpr ht).le
  have ha := self_g_fifteen_a hz hz'.le (spread_nonneg x) (hx _) hl rfl hv (hq 2) hθ h₁₀
  have hb := self_g_fifteen_b hz hz'.le (spread_nonneg x) (hx _) hl rfl hv hR h₉
  exact ⟨ha, hb, self_g_fifteen_c hz (hx _) hv he ha hb⟩

/-- An orthogonal self-link or a matched frame satisfying (G1) through (G15c). -/
theorem isometry_or_g_fifteen_self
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
      let D := sixHarmonics u x
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧
      linkEnergy u / (1 - D.B) - 6 < 1.8 ∧
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.065 ∧ D.z < 0.388 ∧
      D.z * D.eStar < 0.010 ∧ D.w < 0.066 ∧ D.Z₀ < 0.448 ∧ 0.938 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 1.754 ∧ spread x < 0.226 ∧ x (Fin.last 6) < 0.10 ∧ 0.135 < spread x ∧
      0.563 < x 5 ∧ 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ∧
      spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059 ∧
      let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
      let ℓ := x (Fin.last 6)
      let z := D.z
      let q := D.q 2
      let E := D.eStar
      let r := D.rOdd
      let U := D.U
      0.507 * v + 0.0315 * ℓ +
        (1.20 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * (z * q) +
        0.80 * (z * U) + 3.2 * (z * E) + 0.10 * z * r ≤
        (1.87934 + 0.00771 * z - 1.60 / (1 - 0.2407 * z)) * z - 0.0129 ∧
      -0.467 * v + 0.202 * ℓ + 0.50 * (z * q) + 2 * (z * U) + 3.7 * (z * E) +
        0.70 * z * r ≤ (2.67335 + 0.0141 * z - 2.72 / (1 - 0.2407 * z)) * z + 0.096084 ∧
      0.43 * v + 0.063 * ℓ +
        (1.28 - 0.80 * z - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * (z * q) +
        3.79 * (z * E) + 1.12 * (z * U) + 0.212 * z * r ≤
        0.00248 + z * (2.3071 + 0.00997 * z - 2.0352 / (1 - 0.2407 * z)) := by
  rcases isometry_or_g_fourteen_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hp, _,
      _, hs, hw', _, _, hl, _, _, hv⟩
  · exact Or.inl h
  let D := sixHarmonics u x
  obtain ⟨hw, hs', hZ⟩ := self_g_fifteen_range (D := D.toSixScalars)
    (lt_trans (by norm_num) hs) ht hz hp hw'
  obtain ⟨hd, hd', h₆, hX⟩ := self_g_fifteen_frame h7 (hx _) hl hv
  have hv₀ : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6 := by
    have h := (self_ea_split h7 (hl.le.trans (by norm_num))).1
    have h' : 0 ≤ ∑ i : Fin 6, (x i.castSucc - (7 - x (Fin.last 6)) / 6) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h, h']
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    hz, hp, hw, hZ, hs', hw', hX, hd', hl, hd, h₆, hv₀, hv,
    self_g_fifteen hu hF hs' (sub_pos.mp ht) hα₀ hA hA' ht' hZ hz hp hw hl.le hv₀ hv.le⟩

end HarmonicMap
