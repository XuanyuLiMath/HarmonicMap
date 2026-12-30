module

public import HarmonicMap.SixSphere.SelfMHAlternative
public import HarmonicMap.SixSphere.SelfMIParameters
import HarmonicMap.SixSphere.SelfREMatched
import HarmonicMap.SixSphere.SelfFITwentySixSum
import HarmonicMap.SixSphere.DegreeSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Isometry or the comparison with the uniform coefficient bounds

III.7A.1 and III.7C.1 of `main.tex`. The same frame determines
the moment estimates, multiplier and inverse weights.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- A nonconstant stable smooth link is isometric or satisfies the new comparison. -/
theorem isometry_or_mi_self
    {u : 𝔼 → 𝔼}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : 𝔼) 1,
      ∃ η ∈ sphere (0 : 𝔼) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : 𝔼) 1,
        u ξ = toEuclideanLin A ξ) ∨
    ∃ (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
      (α x : Fin 7 → ℝ), IsSingularFrame u e x ∧ Antitone α ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, firstHarmonic u (e i) = α i • f i) ∧
      (∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) ∧
      (∀ i, α i ^ 2 = firstHarmonicMass u * x i) ∧
      selfHRBalance u e f α x ∧ selfHKBalance u e f α x ∧
      selfLMBalance u e f α x ∧ selfLPBalance u e f α x ∧ selfLTBalance u e f α x ∧
      selfMDBalance u e f α x ∧ selfMFBalance u e f α x ∧ selfMHBalance u e f α x ∧
      (let M₀ := 75 * Real.pi / 256
       let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
       let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
       let p := 52 * ‖S₀‖ / 6.85
       let a := e (Fin.last 6)
       let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
       selfMHBounds f b₀ (sphereAverage u) p (α (Fin.last 6) ^ 2)) ∧
      (let M₀ := 75 * Real.pi / 256
       let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
       let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
       let p := 52 * ‖S₀‖ / 6.85
       let a := e (Fin.last 6)
       let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
       let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
       let b := π₀ b₀
       let v := π₀ (sphereAverage u) + (0.2 : ℝ) • b
       let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
       let β := (⟪b₀, f (Fin.last 6)⟫ : ℝ)
       let y₀ := (⟪sphereAverage u, f (Fin.last 6)⟫ : ℝ)
       let R := (0.15 * β ^ 2 + 6.5 * y₀ ^ 2) / 0.03857
       let l := α (Fin.last 6) ^ 2
       let m := Real.sqrt (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
       selfMIParameters p l R g m) ∧
      let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ
        ∂(sphereMeasure 𝔼))
      let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
      20 * ‖P b₀‖ ^ 2 + 280 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b₀‖ ^ 2 < 5 / 3 ∧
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
        0.00248 + z * (2.3071 + 0.00997 * z - 2.0352 / (1 - 0.2407 * z)) ∧
      let ρ := fun ξ : sphere (0 : 𝔼) 1 => Real.sqrt (1 - ⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2)
      let Y := fun ξ : sphere (0 : 𝔼) 1 =>
        ∑ i : Fin 6, (⟪(ξ : 𝔼), e i.castSucc⟫ : ℝ) • f i.castSucc
      (R - M = (∫ ξ, ρ ξ * (1 - ⟪u ξ, (ρ ξ)⁻¹ • Y ξ⟫) ∂(sphereMeasure 𝔼)) ∧ 0 ≤ R - M) ∧
      let n₀ := 3 / 16 * ‖b‖ ^ 2
      let n₁ := ∑ i : Fin 6, 63 * ‖∫ ξ, (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), e (Fin.last 6)⟫) •
        u ξ ∂(sphereMeasure 𝔼)‖ ^ 2
      let n₂ := degreeMass u 2 - n₀ - n₁
      let W₄ := ∑' i : ℕ, degreeMass u (2 * i + 4)
      let A := 0.507 * D.s * v + 0.0315 * (D.s * ℓ) + 3.2 * ‖sphereAverage u‖ ^ 2
      let L := (4.41 - 2.19 * Real.sqrt (v / 0.059) + 2.84 * ℓ) * n₁ +
        (0.55 + 2.41 * ℓ) * n₂ + 0.80 * W₄
      0 ≤ n₀ ∧ 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ D.t * D.U = W₄ ∧
        A + (0.55 + 2.41 * ℓ) * n₀ + L < 0.03460 * D.s ∧
        A + (0.103 + 0.451 * ℓ) * ‖b‖ ^ 2 + L < 0.03460 * D.s ∧
      let Q₂ := degreeMass u 2 / D.s
      let Q₀ := n₀ / D.s
      let B₀ := ‖sphereAverage u‖ ^ 2 / D.s
      0.545 * v + 0.024 * ℓ + 6.45 * B₀ + (0.50 + 2.17 * ℓ) * Q₀ +
        0.80 * (Q₂ - Q₀ + W) < 0.03394 ∧
      0.545 * D.s * v + 0.024 * l + 6.45 * ‖sphereAverage u‖ ^ 2 +
        (0.09375 + 0.406875 * ℓ) * ‖b‖ ^ 2 +
        0.80 * (n₁ + n₂ + W₄) < 0.03394 * D.s := by
  rcases isometry_or_mh_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hsq, hR, hK, hM, hP, hT, hJ, hV, hW, hb, hg, hD⟩
  · exact Or.inl h
  refine Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hsq, hR, hK, hM, hP, hT, hJ, hV, hW,
    hb, ?_, hg, hD⟩
  intro M₀ ρ₀ S₀ p a b₀ π₀ b v g β y₀ R l m
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hs, -, -, -, hℓ, -, h₅, hv, hv',
    hw, -, -, -, hS, -, hp, -⟩ := hD
  have hs₀ : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have hp₀ : 0 ≤ p := by unfold p; positivity
  obtain ⟨h₁, h₂, -⟩ := self_re_matched hu.toIsSmoothLink hF hs₀ hA' hα₀ hsq h₅.le hℓ.le
    hv hv' hw.le ‖S₀‖ p rfl hp₀ hp.le hS
  obtain ⟨hm, -⟩ := self_fi_twenty_six_width hp₀ hp.le hℓ.le h₁ h₂
  have hm' : m < 0.243 := by
    have he : m ^ 2 = spread x - (1 - x (Fin.last 6)) ^ 2 / 6 := Real.sq_sqrt hv
    nlinarith only [he, hv']
  obtain ⟨hfull, -, -, hj₁, hn⟩ := degreeMass_sums hu.toIsSmoothLink
  have hs₁ : firstHarmonicMass u ≤ 1 := hj₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  have hl : l ≤ 0.10 := by
    unfold l
    rw [hsq]
    exact (mul_le_mul_of_nonneg_left hℓ.le hs₀.le).trans (by linarith only [hs₁])
  obtain ⟨hR₀, -, -, -, -, -, -, -, -, hR₁, -⟩ := hb
  have hg₀ : 0 ≤ g := by unfold g; positivity
  exact self_mi_parameters hp₀ hp (sq_nonneg _) hl hR₀ hR₁ hg₀ hg hm h₂ hm'

end HarmonicMap
