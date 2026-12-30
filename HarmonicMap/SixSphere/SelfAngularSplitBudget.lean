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

end HarmonicMap
