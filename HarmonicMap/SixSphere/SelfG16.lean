module

public import HarmonicMap.SixSphere.SelfG15
public import HarmonicMap.SixSphere.SelfG16Displacement
public import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.SixSphere.SelfG16Variance
import HarmonicMap.SixSphere.SelfDiagonal

/-!
# The displacement bounds in the singular frame

III.1.24, `main.tex` lines 9830–9944. The displacement ε is the
difference between the reference 75π/256 and the radial moment M.
-/

open Metric Matrix

public section

namespace HarmonicMap

/-- The isometry alternative or the same singular bases with (G15), (VS)
in its numerical form and both strict displacement bounds (G16). -/
theorem isometry_or_g_sixteen_self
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
      let m := (∑ i : Fin 6, α i.castSucc) / 6
      let V := (∑ i : Fin 6, (α i.castSucc - m) ^ 2) / 7
      let M := (∑ i : Fin 6, α i.castSucc) / 7
      D.w + 0.29 * v + 0.060 * ℓ < 0.044 ∧ V ≤ 0.29 * D.s * v ∧
      V < 0.01711 ∧ 75 * Real.pi / 256 - M < 0.01465 + 0.040 * ℓ ∧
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
  rcases isometry_or_g_fifteen_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hp, hw,
      hZ, hs, hw', hX, hd, hl, hd', h₆, hv₀, hv, ha, hb', hc⟩
  · exact Or.inl h
  let D := sixHarmonics u x
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have hu' := hu.toIsSmoothLink
  obtain ⟨-, -, -, hq, hr⟩ := even_degree_identity (x := x) hu' hs0 (sub_pos.mp ht)
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  have hw₀ := self_g_sixteen_energy hu' x hs0 (sub_pos.mp ht)
  have hw₁ := self_g_sixteen_displacement (div_pos ht hs0) hz.le (hx _) hl.le hv₀ hv.le
    hU hB hr hw₀ hc
  have haxes := self_axis_sq hF hA
  have hV := self_g_sixteen_variance hs0 h7 hα₀ haxes (hx _) hl.le hv.le
  have hm := self_g_sixteen_moment_sq h7 haxes
  have hM : 0 ≤ (∑ i : Fin 6, α i.castSucc) / 7 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => hα₀ _) (by norm_num)
  have hε := self_g_sixteen_epsilon hs0 (hx _) hl.le hv.le hw₁ hV hM hm
  obtain ⟨hsum, -, -, h₁, hn⟩ := degreeMass_sums hu'
  have hs1 : firstHarmonicMass u ≤ 1 := h₁.ge.trans (le_hasSum hsum 1 fun j _ => hn j)
  refine Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    hz, hp, hw, hZ, hs, hw', hX, hd, hl, hd', h₆, hv₀, hv, hw₁, hV, ?_, hε, ha, hb', hc⟩
  refine hV.trans_lt ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 0.29) hs1) hv₀).trans_lt
      ((mul_lt_mul_of_pos_left hv (by norm_num)).trans_eq (by norm_num))

end HarmonicMap
