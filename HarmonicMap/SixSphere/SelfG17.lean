module

public import HarmonicMap.SixSphere.SelfG16
public import HarmonicMap.SixSphere.SelfG17Scalar
public import HarmonicMap.SixSphere.SelfG17Size
public import HarmonicMap.SixSphere.SelfG17Zonal

/-!
# Joint estimates on the low moments of a smooth self-link

III.1.25, `main.tex` lines 9946–10037. Use the trace-free first moment,
the zonal quadratic moment and the mean of the original map.
-/

open Metric Matrix MeasureTheory
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The isometry alternative or a single matched frame retaining (G15),
(G16), the size bounds (SM) and all three inequalities of (G17). -/
theorem isometry_or_g_seventeen_self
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
  rcases isometry_or_g_sixteen_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hp, hw,
      hZ, hs, hw', hX, hd, hl, hd', h₆, hv₀, hv, hw₁, hV, hV', hε, ha, hb', hc⟩
  · exact Or.inl h
  let D := sixHarmonics u x
  have hs0 : 0 < D.s := lt_trans (by norm_num) hs
  have hu' := hu.toIsSmoothLink
  obtain ⟨-, -, -, hq, hr⟩ := even_degree_identity (x := x) hu' hs0 (sub_pos.mp ht)
  have hU : 0 ≤ D.U := tsum_nonneg fun i => hq (2 * i + 4)
  obtain ⟨hS, hp₂, hp₁⟩ := self_g_seventeen_sm (α := α) hs0.le hv₀ hV hV'
  obtain ⟨hbu, hQ⟩ := self_g_seventeen_zonal hu' e x hs0 (sub_pos.mp ht)
  have hQ' : D.z * D.q 2 ≤ 0.044 := by linarith only [hQ, hw₁, hv₀, hx (Fin.last 6)]
  have hj := self_g_seventeen_scalar (z := D.z) (E := D.eStar) hs0 (div_pos ht hs0) hz.le
    hv₀ hv.le (hx _)
    (hq 2) hU hB hr hQ' hp₂ hbu ha hc
  have hmass : D.s * (D.z * D.eStar) = ‖sphereAverage u‖ ^ 2 := by
    change D.s * (D.t / D.s * (D.B / D.t)) = D.B
    have ht₀ : 0 < D.t := ht
    field_simp
  rw [hmass] at hj
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb,
    hz, hp, hw, hZ, hs, hw', hX, hd, hl, hd', h₆, hv₀, hv, hw₁, hV, hV', hε,
    hS, hp₂, hp₁, hj.1, hj.2.1, hj.2.2, ha, hb', hc⟩

end HarmonicMap
