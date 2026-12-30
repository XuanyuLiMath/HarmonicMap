module

public import HarmonicMap.SixSphere.SelfAWFourMatched
public import HarmonicMap.SixSphere.SelfAWTwoLink
import HarmonicMap.SixSphere.SelfAWThreeLink
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reassembling the mixed angular series

III.4G.4 of `main.tex`, (4C.4). The first summand pairs with weak degree one.
The next summand together with the mean pairing of (4C.3) gives (AW2).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

private theorem wz_four_move {M H D P x y : ℝ} (h : M = x) (h' : P = y + D) :
    M + (H - x - y) = H + D - P := by
  rw [h, h']
  ring

/-- Recover the first term and the tail of (4C.4) by removing the degree-two pairing. -/
theorem self_wz_four {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {d₀ : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = d₀ i • f i) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let y := fun z (η : 𝕋) => (⟪U z η, b⟫ : ℝ)
    let b₁ := fun z (i : Fin 6) (η : 𝕋) => (⟪U z η, f i.castSucc⟫ : ℝ) - (η : 𝔽) i
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let M₀ := 75 * Real.pi / 256
    let ρ := (∑ i : Fin 6, d₀ i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => d₀ i.castSucc - ρ)
    let k := 54 * ‖S₀‖
    let ψ := harmonicProj 5 2 (fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫)
    let θ := NormedSpace.normalize ψ
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let β := ⟪b₀, b⟫
    let Y := 10 * (⟪sphereAverage u, b⟫ + 0.2 * β)
    let α := d₀ (Fin.last 6)
    let Q := fun n m z => ∑ i, degreeStep 5 (n + 1) i (harmonicProj 5 m (b₁ z i))
    let V := fun n z => harmonicProj 5 (n + 1) (y z)
    let C := fun i z => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let T := fun (n : ℕ) z => C (-(n : ℝ)) z * ⟪Q n n z, V n z⟫ +
      C ((n : ℝ) + 6) z * ⟪Q n (n + 2) z, V n z⟫
    let H := fun z => 2 * r z * ∑' n, T n z
    let T₀ := fun z => H z - 2 * r z * T 0 z - 2 * r z * T 1 z
    let M := fun z => 2 * r z * (C 0 z * ⟪Q 0 0 z, V 0 z⟫ + C 6 z * ⟪Q 0 2 z, V 0 z⟫)
    let L := fun z => (2 : ℝ) • Q 1 1 z
    let W := fun z => (Real.sqrt 3 / 2)⁻¹ • Q 1 3 z
    let y₀ := fun z => ∫ η, y z η ∂σ
    let P := fun z => 2 * r z * (C (-1) z * ⟪(1 / 2 : ℝ) • L z, V 1 z⟫ +
      C 7 z * ⟪(Real.sqrt 3 / 2) • W z, V 1 z⟫ + k * y₀ z * ⟪θ, V 1 z⟫)
    let D := fun z => 2 * r z * (k * y₀ z * ⟪θ, V 1 z⟫)
    Integrable T₀ ν → Integrable M ν →
    (∫ z, M z ∂ν) + (∫ z, T₀ z ∂ν) = (∫ z, H z ∂ν) + (∫ z, D z ∂ν) - (∫ z, P z ∂ν) := by
  intro B a b r U y b₁ ν M₀ ρ S₀ k ψ θ b₀ β Y α Q V C T H T₀ M L W y₀ P D it im
  have ih : Integrable H ν := (self_aw_four_matched hu e f β Y α).2.2.2.1
  have id' : Integrable D ν := (self_aw_three_link hu hA).2.2.2.2.2.2.1
  have ip : Integrable P ν := (self_aw_two_link hu hA).2.2.1
  have ihd : Integrable (fun z => H z + D z) ν := ih.add id'
  rw [← integral_add im it, ← integral_add ih id', ← integral_sub ihd ip]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change M z + (H z - 2 * r z * T 0 z - 2 * r z * T 1 z) = H z + D z - P z
  refine wz_four_move ?_ ?_
  · unfold M T
    rw [Nat.cast_zero, neg_zero, zero_add (6 : ℝ)]
  · have hL : (1 / 2 : ℝ) • L z = Q 1 1 z := by
      unfold L
      rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    have hW : (Real.sqrt 3 / 2) • W z = Q 1 3 z := smul_inv_smul₀ (by positivity) _
    unfold P T D
    rw [hL, hW, Nat.cast_one, show (1 : ℝ) + 6 = 7 by norm_num, mul_add]

end HarmonicMap
