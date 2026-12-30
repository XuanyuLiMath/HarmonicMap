module

public import HarmonicMap.SixSphere.SelfJC
public import HarmonicMap.SixSphere.SelfAngularSplitBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Strong correction cost in the matched angular frame

III.2A.1 and III.2B.2, `main.tex` lines 10495–10526 and 10985–11088.
The scalar estimates for the link are independent of the frame. Use
the angular budgets and the cost bound with the same partial isometry.
-/

open Metric Matrix MeasureTheory
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Isometry or a single angular budget with the strong cost (JC) for the witness in (W7). -/
theorem isometry_or_jc_self {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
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
        228 * (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) < 8.4 ∧ g < 8.4 ∧
      (∀ T : 𝔼 →L[ℝ] 𝔼, T.adjoint (f (Fin.last 6)) = 0 →
        (∀ i : Fin 6, T.adjoint (f i.castSucc) = e i.castSucc) →
        ∀ c : 𝔼, ⟪e (Fin.last 6), c⟫ = (0 : ℝ) →
          let J := fun ξ : 𝔼 => T c - (⟪ξ, c⟫ : ℝ) • u ξ
          let J₇ := arrayColumn (d := 6) u J 0 (f (Fin.last 6))
          reducedTrace (d := 6) 6 (hShift 6) u J 0 +
            0.10 * shiftedJacobiForm (hShift 6) u J₇ ≤ 9.14 * ‖c‖ ^ 2) := by
  rcases isometry_or_g_nineteen_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, _, ht, _, _, _, hz, hzB, _, _, hs, _,
      hX, _, hℓ, _, h₆, hd, hd', hw, hV, hV', hε, hS, hp₂, hp₁, _, _, _, h₃, h₄,
      _, _, _, _, _, hrad, _⟩
  · exact Or.inl h
  have hl := mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 0.938) hs.le) (hx (Fin.last 6))
  obtain ⟨h₀, h₀'⟩ := self_angular_mean hrad.2 hℓ hε
  obtain ⟨hR, hS₀, h₅, h₆', h₇, h₈, h₉, h₁₀⟩ :=
    self_angular_split_budget f _ (sphereAverage u) hl h₃ h₄
  have hsq := self_axis_sq hF hA
  refine Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, hsq, hs, hX,
    h₆, hℓ, hl, hd, hd', hw, hV, hV', hrad.2, hε, h₀, h₀', hS, hp₂, ?_, hp₁,
    hR, hS₀, h₅, h₆', h₇, h₈, h₉, h₁₀, ?_⟩
  · exact div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (by norm_num)
  · let D := sixHarmonics u x
    have hs₀ : 0 < D.s := lt_trans (by norm_num) hs
    have ht₀ : D.t ≤ 0.388 * D.s := ((div_lt_iff₀ hs₀).mp hz).le
    have he : D.B / D.s = D.z * D.eStar := by
      change D.B / D.s = D.t / D.s * (D.B / D.t)
      have ht' : 0 < D.t := ht
      field_simp
    have hB : D.B ≤ 0.010 * D.s := ((div_lt_iff₀ hs₀).mp (he.trans_lt hzB)).le
    exact self_jc hu.toIsSmoothLink hu.harmonic e f α x hA hA' hα₀ hsq h7 hs ht₀ hB
      (hx _) hℓ.le hd hd' hw

end HarmonicMap
