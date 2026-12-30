module

public import HarmonicMap.SixSphere.SelfAngularBudget
public import HarmonicMap.SixSphere.SelfAngularCoordinates
public import HarmonicMap.SixSphere.SelfG19
import Mathlib.Tactic.NormNum

/-!
# Angular budgets in the matched target frame

III.2A.1, `main.tex` lines 10495–10526. Split the quadratic moment and the
mean in the same frame as the singular values in (G19).
-/

open Metric Matrix MeasureTheory
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Resolve both moment bounds into the six strong coordinates and the last coordinate. -/
theorem self_angular_split_budget (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b m : 𝔼)
    {p l : ℝ} (hl : 0 ≤ l)
    (h₃ : (1.049 + 1.30 * l) * ((0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857)
      + 1.63 * l + 0.269 * p ^ 2 < 1)
    (h₄ : (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l) :
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let y := (⟪b, f (Fin.last 6)⟫ : ℝ)
    let μ := (⟪m, f (Fin.last 6)⟫ : ℝ)
    let R := (0.15 * y ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let S := (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) / 0.03857
    let v := P m + (0.2 : ℝ) • P b
    let g := 20 * ‖P b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let σ := 12 * ‖P b‖ ^ 2 + 160 * ‖v‖ ^ 2
    0 ≤ R ∧ 0 ≤ S ∧ (1.049 + 1.30 * l) * (S + R) + 1.63 * l + 0.269 * p ^ 2 < 1 ∧
      S + R ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l ∧
      σ ≤ 0.60 * g ∧ g ≤ 228 * (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) ∧
        228 * (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) < 8.4 ∧ g < 8.4 := by
  intro P y μ
  obtain ⟨_, Q, _, _, hQ, _, _, _, hn⟩ := self_angular_coordinates f
  have h (ξ : 𝔼) : ‖ξ‖ ^ 2 = ‖P ξ‖ ^ 2 + ⟪ξ, f (Fin.last 6)⟫ ^ 2 := by
    have he : Q ξ = P ξ := PiLp.ext (hQ ξ)
    exact he ▸ hn ξ
  exact self_angular_budget (P b) (P m) y μ (h b) (h m) hl h₃ h₄

/-- The angular budgets and the displacement bound use the matched frame from (G19). -/
theorem isometry_or_angular_budget_self {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : 𝔼) 1, ∃ η ∈ sphere (0 : 𝔼) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : 𝔼) 1, u ξ = toEuclideanLin A ξ) ∨
    ∃ (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α x : Fin 7 → ℝ),
      IsSingularFrame u e x ∧ Antitone α ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, firstHarmonic u (e i) = α i • f i) ∧
      (∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) ∧
      let D := sixHarmonics u x
      let ℓ := x (Fin.last 6)
      let l := D.s * ℓ
      let d := spread x - (1 - ℓ) ^ 2 / 6
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧ (∀ i, α i ^ 2 = D.s * x i) ∧
      0.938 < D.s ∧ x 0 < 1.754 ∧ 0.563 < x 5 ∧ ℓ < 0.10 ∧ 0 ≤ l ∧
      0 ≤ d ∧ d < 0.059 ∧ D.w + 0.29 * d + 0.060 * ℓ < 0.044 ∧
      let a := (∑ i : Fin 6, α i.castSucc) / 6
      let V := (∑ i : Fin 6, (α i.castSucc - a) ^ 2) / 7
      let M := 75 * Real.pi / 256
      let ε := M - (∑ i : Fin 6, α i.castSucc) / 7
      let S₀ := (Real.sqrt 6 / (7 * M)) •
        Matrix.diagonal (fun i : Fin 6 => α i.castSucc - a)
      let p := 52 * ‖S₀‖ / 6.85
      V ≤ 0.29 * D.s * d ∧ V < 0.01711 ∧ 0 ≤ ε ∧ ε < 0.01465 + 0.040 * ℓ ∧
      0 ≤ ε / M ∧ ε / M < 0.0203 ∧ ‖S₀‖ ^ 2 = 6 / (7 * M ^ 2) * V ∧
      p ^ 2 ≤ 17 * D.s * d ∧ 0 ≤ p ∧ p < 1 ∧
      let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ
        ∂(sphereMeasure 𝔼))
      let m := sphereAverage u
      let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
      let y := (⟪b, f (Fin.last 6)⟫ : ℝ)
      let μ := (⟪m, f (Fin.last 6)⟫ : ℝ)
      let R := (0.15 * y ^ 2 + 6.5 * μ ^ 2) / 0.03857
      let S := (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) / 0.03857
      let v := P m + (0.2 : ℝ) • P b
      let g := 20 * ‖P b‖ ^ 2 + 280 * ‖v‖ ^ 2
      let σ := 12 * ‖P b‖ ^ 2 + 160 * ‖v‖ ^ 2
      0 ≤ R ∧ 0 ≤ S ∧ (1.049 + 1.30 * l) * (S + R) + 1.63 * l + 0.269 * p ^ 2 < 1 ∧
        S + R ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l ∧
        σ ≤ 0.60 * g ∧ g ≤ 228 * (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) ∧
        228 * (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) < 8.4 ∧ g < 8.4 := by
  rcases isometry_or_g_nineteen_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, _, _, _, _, _, _, _, _, _, hs, _,
      hX, _, hℓ, _, h₆, hd, hd', hw, hV, hV', hε, hS, hp₂, hp₁, _, _, _, h₃, h₄,
      _, _, _, _, _, hrad, _⟩
  · exact Or.inl h
  have hl := mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 0.938) hs.le) (hx (Fin.last 6))
  obtain ⟨h₀, h₀'⟩ := self_angular_mean hrad.2 hℓ hε
  refine Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, self_axis_sq hF hA, hs, hX,
    h₆, hℓ, hl, hd, hd', hw, hV, hV', hrad.2, hε, h₀, h₀', hS, hp₂, ?_, hp₁, ?_⟩
  · exact div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (by norm_num)
  · exact self_angular_split_budget f _ (sphereAverage u) hl h₃ h₄

end HarmonicMap
