module

public import HarmonicMap.SixSphere.SelfNLCongr
public import HarmonicMap.SixSphere.SelfNLJoin

/-!
# Signed products with an arbitrary minimizing triple

III.7B.5 of `main.tex`. Group the three columns by projected degree.
This retains both orders of every mixed product.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- Three interval rows acting on a common triple of the shift in (FI13). -/
theorem self_nm_row (a : 𝔼) (ha : ‖a‖ = 1) (P : ℝ → 𝓡)
    {F G H : ℝ → ℝ} (hf : Continuous F) (hg : Continuous G) (hh : Continuous H)
    (he : ∀ t : ℝ, 0 ≤ 1 - t ^ 2 → P t = (F t, G t, H t))
    {a₁ b₁ c₁ d₁ e₁ f₁ a₂ b₂ c₂ d₂ e₂ f₂ a₃ b₃ c₃ d₃ e₃ f₃ l m n : ℝ}
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTable ν F a₁ b₁ c₁ d₁ e₁ f₁ l →
    selfNHTable ν G a₂ b₂ c₂ d₂ e₂ f₂ m →
    selfNHTable ν H a₃ b₃ c₃ d₃ e₃ f₃ n →
    ∃ x y z : 𝓡, selfNFWithin x a₁ b₁ a₂ b₂ a₃ b₃ ∧
      selfNFWithin y c₁ d₁ c₂ d₂ c₃ d₃ ∧ selfNFWithin z e₁ f₁ e₂ f₂ e₃ f₃ ∧
      ∀ q, selfNLBound ν (fun t => selfNJDot (P t) q)
        (selfNJDot x q, selfNJDot y q, selfNJDot z q) (selfNLNorm l m n q) := by
  intro ν h₁ h₂ h₃
  let X := selfNLProj ν F
  let Y := selfNLProj ν G
  let Z := selfNLProj ν H
  let x := (X.1, Y.1, Z.1)
  let y := (X.2.1, Y.2.1, Z.2.1)
  let z := (X.2.2, Y.2.2, Z.2.2)
  refine ⟨x, y, z, ⟨h₁.1, h₂.1, h₃.1⟩, ⟨h₁.2.1, h₂.2.1, h₃.2.1⟩,
    ⟨h₁.2.2.1, h₂.2.2.1, h₃.2.2.1⟩, ?_⟩
  intro q
  have hX : selfNLBound ν F X l := ⟨hf.continuousOn, rfl, hl, h₁.2.2.2⟩
  have hY : selfNLBound ν G Y m := ⟨hg.continuousOn, rfl, hm, h₂.2.2.2⟩
  have hZ : selfNLBound ν H Z n := ⟨hh.continuousOn, rfl, hn, h₃.2.2.2⟩
  have hd : (selfNJDot x q, selfNJDot y q, selfNJDot z q) = selfNLMul X Y Z q := by
    have aux (i j k : ℝ) : selfNJDot (i, j, k) q =
        q.1 * i + q.2.1 * j + q.2.2 * k := by
      dsimp only [selfNJDot]
      rw [mul_comm i, mul_comm j, mul_comm k]
    exact Prod.ext (aux _ _ _) (Prod.ext (aux _ _ _) (aux _ _ _))
  rw [hd]
  refine self_nl_congr a ha ?_ (self_nl_mul a ha q hX hY hZ)
  intro t ht
  rw [he t ht]

end HarmonicMap
