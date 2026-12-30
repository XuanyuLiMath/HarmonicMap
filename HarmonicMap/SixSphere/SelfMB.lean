module

public import HarmonicMap.SixSphere.SelfG17
public import HarmonicMap.SixSphere.SelfMBOne
public import HarmonicMap.SixSphere.SelfMBTwo
public import HarmonicMap.SixSphere.SelfMBThreeFour

/-!
# Low moments with the mixed contribution retained

III.1.25, `main.tex` lines 10039–10142. The sum of the two
directional costs is expressed using the full mean and zonal moment.
-/

open Metric Matrix MeasureTheory
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The joint moment bounds in a single matched frame, with the alternative of isometry. -/
theorem isometry_or_joint_mean_bounds_self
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
      let R := 75 * Real.pi / 256
      let S := (Real.sqrt 6 / (7 * R)) •
        Matrix.diagonal (fun i : Fin 6 => α i.castSucc - m)
      let p := 52 * ‖S‖ / 6.85
      let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ
        ∂(sphereMeasure 𝔼))
      ‖S‖ ^ 2 = 6 / (7 * R ^ 2) * V ∧ p ^ 2 ≤ 17 * D.s * v ∧ p < 1 ∧
      3.79 * ‖sphereAverage u‖ ^ 2 + (0.173 + 0.451 * ℓ) * ‖b‖ ^ 2 + 0.016 * p ^ 2 +
        0.063 * (D.s * ℓ) < 0.03857 * D.s ∧
      3.79 * ‖sphereAverage u‖ ^ 2 + (0.185 + 0.451 * ℓ) * ‖b‖ ^ 2 + 0.009 * p ^ 2 +
        0.063 * (D.s * ℓ) < 0.03857 * D.s ∧
      3.20 * ‖sphereAverage u‖ ^ 2 + (0.103 + 0.451 * ℓ) * ‖b‖ ^ 2 + 0.0298 * p ^ 2 +
        0.0315 * (D.s * ℓ) < 0.03460 * D.s ∧
      let z := D.z
      let l := D.s * ℓ
      let T := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857
      (1.049 + 1.30 * l) * T + 1.63 * l + 0.269 * p ^ 2 < 1 ∧
      T ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l ∧
      (∀ σ c : ℝ, 1.24 ≤ σ → 0 < c → c ≤ 0.3868 →
        0 ≤ 1.305 - 0.014652 / c - 1.381 / σ + 2.41 * ℓ →
        (10.32 - σ) * ‖sphereAverage u‖ ^ 2 + (0.3868 - c) / 17 * p ^ 2 + 0.063 * l +
          3 / 16 * (1.305 - 0.014652 / c - 1.381 / σ + 2.41 * ℓ) * ‖b‖ ^ 2 < 0.03856 * D.s) ∧
      let q := D.q 2
      let E := D.eStar
      let r := D.rOdd
      let U := D.U
      let Q := z * q
      let B := z * E
      let W := z * U
      0.43 * v + 0.063 * ℓ + (1.32 - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * Q +
        (11.36 - 23.60 * Q + 12.98 * B) * B + 1.12 * W - 0.334 * Q ^ 2 -
        2.35 * Real.sqrt (B * (Q + W)) < 0.03856 ∧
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
  rcases isometry_or_g_seventeen_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hp, hw,
      hZ, hs, hw', hX, hd, hl, hd', h₆, hv₀, hv, hw₁, hV, hV', hε, hS, hp₂, hp₁,
      h₁, h₂, h₃, ha, hb', hc⟩
  · exact Or.inl h
  let D := sixHarmonics u x
  have hs0 : 0 < D.s := lt_trans (by norm_num) hs
  have hu' := hu.toIsSmoothLink
  obtain ⟨-, -, -, hq, -⟩ := even_degree_identity (x := x) hu' hs0 (sub_pos.mp ht)
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  obtain ⟨hbu, hQ⟩ := self_g_seventeen_zonal hu' e x hs0 (sub_pos.mp ht)
  have hz₀ : 0 ≤ D.z := (div_pos ht hs0).le
  have hw₀ : D.w < 0.044 := by linarith only [hw₁, hv₀, hx (Fin.last 6)]
  have hmb := self_mb_one hu hF hs (sub_pos.mp ht) hα₀ hA hA' hX.le h₆.le hl.le hd.le
    hv₀ hv.le hZ hz hp hw₀ hb'
  have hmass : D.s * (D.z * D.eStar) = ‖sphereAverage u‖ ^ 2 := by
    change D.s * (D.t / D.s * (D.B / D.t)) = D.B
    have ht₀ : 0 < D.t := ht
    field_simp
  have hmb₂ := fun (σ c : ℝ) (hσ : 1.24 ≤ σ) (hc₀ : 0 < c) (hc₁ : c ≤ 0.3868)
      (hC : 0 ≤ 1.305 - 0.014652 / c - 1.381 / σ + 2.41 * x (Fin.last 6)) =>
    self_mb_two (B := D.z * D.eStar) hs0 hv₀ (hx _)
      (mul_nonneg hz₀ (hq 2)) (hQ.trans hw₀.le)
      (mul_nonneg hz₀ hB) hp.le (mul_nonneg hz₀ hU) hp₂ hbu hσ hc₀ hc₁ hC hmb
  simp only [hmass] at hmb₂
  obtain ⟨hsum, -, -, hdeg, hn⟩ := degreeMass_sums hu'
  have hs1 : D.s ≤ 1 := hdeg.ge.trans (le_hasSum hsum 1 fun j _ => hn j)
  obtain ⟨hmb₃, hmb₄⟩ := self_mb_three_four hs0 hs1 (hx _) hl.le h₃ hmb₂
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    hz, hp, hw, hZ, hs, hw', hX, hd, hl, hd', h₆, hv₀, hv, hw₁, hV, hV', hε,
    hS, hp₂, hp₁, h₁, h₂, h₃, hmb₃, hmb₄, hmb₂, hmb, ha, hb', hc⟩

end HarmonicMap
