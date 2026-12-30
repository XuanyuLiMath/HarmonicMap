module

public import HarmonicMap.SixSphere.SelfHKJoin
public import HarmonicMap.SixSphere.SelfHKFL
import Mathlib.Tactic.Linarith

/-!
# The even meridional inequality

III.5H and III.6A.1 of `main.tex`. The scalar remainder and the integral costs use the
same spherical multiplier. Keep the angular-one penalty from (RE12) with its
uniform bound on the tail.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hk_sum {B C Y J K X A D S W : ℝ}
    (h : B + (C + Y + J + K - X) ≤ 0) (hi : A + D + S ≤ B + C + J)
    (hf : W ≤ S + K - X) : A + D + W + Y ≤ 0 := by
  linarith only [h, hi, hf]

/-- Pass from (4G.4) and the spherical estimate to the input of III.6A. -/
theorem self_hk_frame {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (hb : selfHRBalance u e f α x) :
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
    let p := 52 * ‖S₀‖ / 6.85
    let a := e (Fin.last 6)
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let l := α (Fin.last 6) ^ 2
    let s₀ := firstHarmonicMass u
    let ℓ := x (Fin.last 6)
    let w := spread x - (1 - ℓ) ^ 2 / 6
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    let n₀ := 3 / 16 * ‖b₀‖ ^ 2
    let n₁ := ∑ i : Fin 6, 63 * ‖∫ ξ, (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), a⟫) •
      u ξ ∂μ‖ ^ 2
    let n₂ := degreeMass u 2 - n₀ - n₁
    let W₄ := ∑' i : ℕ, degreeMass u (2 * i + 4)
    let J₀ := 0.507 * s₀ * w + 0.0315 * (s₀ * ℓ) + 3.2 * ‖sphereAverage u‖ ^ 2
    let L₀ := (4.41 - 2.19 * Real.sqrt (w / 0.059) + 2.84 * ℓ) * n₁ +
      (0.55 + 2.41 * ℓ) * n₂ + 0.80 * W₄
    0 < s₀ → s₀ ≤ 1 → (1 - s₀) / s₀ ≤ 0.044 →
    0 ≤ ℓ → ℓ ≤ 0.10 → l = s₀ * ℓ → 0 ≤ ε → ε ≤ 0.01465 + 0.040 * ℓ →
    0 ≤ w → w ≤ 0.059 →
    p < 1 → p ^ 2 ≤ 17 * s₀ * w → 0 ≤ n₂ → J₀ + (0.55 + 2.41 * ℓ) * n₀ + L₀ < 0.03460 * s₀ →
    (0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * α (Fin.last 6) ^ 2 →
    (1.049 + 1.30 * l) * ((0.15 * ‖b₀‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857)
      + 1.63 * l + 0.269 * p ^ 2 < 1 →
    selfHKBalance u e f α x := by
  intro M₀ ρ₀ S₀ p a b₀ l s₀ ℓ w ε n₀ n₁ n₂ W₄ J₀ L₀ hs hs' hz hl hl' he hε hε' hw hw' hp hpw h₂
    hj h₄ h₃
  obtain ⟨hr, ha, hd, hf⟩ :=
    self_hk_scalar u e f α x hs hs' hz hl hl' he hε hε' hw hw' h₄
  have hα : α (Fin.last 6) ^ 2 ≤ 0.10 :=
    he.trans_le ((mul_le_of_le_one_left hl hs').trans hl')
  have hε₁ : ε ≤ 0.01865 := by linarith only [hε', hl']
  obtain ⟨-, hτ, hH, hR⟩ := hb
  have hi := self_hk_join hu hA hs.le hs' hw hw' hl hα (max (40 * Real.sqrt w - 6.72) 0)
    hd hp hpw h₂ hj h₄ h₃ hε hε₁ hτ (hH 1 (Or.inl rfl)).2 (hH (-1) (Or.inr rfl)).2
  rw [hr, ha] at hi
  change α (Fin.last 6) ^ 2 = firstHarmonicMass u * x (Fin.last 6) at he
  rw [ha, ← he] at hR
  exact hk_sum hR hi hf

end HarmonicMap
