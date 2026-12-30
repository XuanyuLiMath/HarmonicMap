module

public import HarmonicMap.SixSphere.SelfAKDiagonalSplit
public import HarmonicMap.SixSphere.SelfAKSquareHeight
public import HarmonicMap.SixSphere.SelfAKSquareProfiles
public import HarmonicMap.SixSphere.SelfAKSquareContinuous
public import HarmonicMap.SixSphere.SelfAKLinearContinuous
import Mathlib.Tactic.Linarith

/-!
# The integrated cubic comparison in the even height mode

III.5A.1 of `main.tex`. Choose both lowering matrices at all heights. Use the continuous
representatives in the weighted integrals, including both shifted squares.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_even_height_aux {r q x y v j e : ℝ} (hr : 0 ≤ r)
    (h : x + q + y ≤ v + j + e) (d : ℝ) :
    d + r * x + r * (q + y) ≤ r * v + (d + r * (j + e)) := by
  linarith only [mul_le_mul_of_nonneg_left h hr]

/-- The radially even input together with both squares in (5A.2) and the surplus
is bounded by the diagonal, the first angular multiplier and the cubic energy. -/
theorem self_ak_even_height (d : 𝔼) (hd : ‖d‖ = 1)
    (v : 𝕄) (hv : vᵀ = v) (hv₀ : v.trace = 0)
    {p : ℝ} (hk : 54 * ‖v‖ ≤ 7.114 * p)
    (b : ℝ → 𝔽 → 𝔽) (hb : ∀ z ∈ Icc (-1 : ℝ) 1, Continuous (fun η : 𝕋 => b z η))
    (cb : IsAngularL2Family (fun z η => b z η))
    (S N : ℝ → 𝕄) (h : ℝ → ℝ)
    (cS : ContinuousOn S (Icc (-1) 1)) (cN : ContinuousOn N (Icc (-1) 1))
    (ch : ContinuousOn h (Icc (-1) 1))
    (hs : ∀ z ∈ Icc (-1) 1, (S z)ᵀ = S z)
    (hs₀ : ∀ z ∈ Icc (-1) 1, (S z).trace = 0)
    (hn : ∀ z ∈ Icc (-1) 1, (N z)ᵀ = -N z)
    (U : ℝ → ℝ) (cU : ContinuousOn U (Icc (-1) 1)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), d⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let G := fun z => selfAKEvenRaw v (S z) (N z) (h z) p (r z)
    let D := fun z => selfAKDiagonal (S z) (N z) (h z) z
    let t := selfAKRatio
    let T := (54 : ℝ) • v
    let A := fun z => S z + N z - (h z / Real.sqrt 6) • (1 : 𝕄)
    let W := fun z => T - (t z / 2) • S z
    let J := fun z => ∫ η : 𝕋, selfAKTheta T η *
      ⟪selfAKLinear (A z) η, selfAKLinear (A z) η⟫ ∂σ
    let a := Real.sqrt 3 * (1 / 2)
    let B := fun z => degreePart 5 3 (b z)
    let P := fun z => selfAKProduct T (A z)
    Integrable (fun z => U z + G z) ρ →
    ∃ X Y : ℝ → 𝕄,
      let Q := fun z => selfAKLowerSquare (X z) (Y z) (W z) a +
        selfAKComplementSquare (B z) (P z) (X z) (Y z) + ‖Y z‖ ^ 2 / 300
      let E := fun z => selfAKCubicEnergy (B z) (P z) (X z) (W z) a
      let V := fun z => U z + D z + r z * (J z + E z)
      ContinuousOn X (Icc (-1) 1) ∧ ContinuousOn Y (Icc (-1) 1) ∧
      (∀ z ∈ Icc (-1) 1, (X z)ᵀ = X z ∧ (X z).trace = 0 ∧ (Y z)ᵀ = Y z ∧ (Y z).trace = 0 ∧
      (∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
        (∫ η : 𝕋, ⟪B z η - selfAKLower (X z) η, selfAKLower U η⟫ ∂σ) = 0) ∧
      (∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
        (∫ η : 𝕋, ⟪P z η - selfAKLower (Y z) η, selfAKLower U η⟫ ∂σ) = 0)) ∧
      Integrable (fun z => r z * Q z) ρ ∧ Integrable V ρ ∧
      (∫ z, U z + G z ∂ρ) + (∫ z, r z * Q z ∂ρ) ≤
        75 * Real.pi / 256 * (54 * ‖v‖ ^ 2) + ∫ z, V z ∂ρ := by
  intro ρ r G D t T A W J a B P iG
  obtain ⟨X, Y, cX, cY, he⟩ := self_ak_square_profiles v hv hv₀ hk b hb cb S N h t
    cS cN ch hs hs₀ hn self_ak_ratio.2
  refine ⟨X, Y, ?_⟩
  intro Q E V
  have cA : ContinuousOn A (Icc (-1) 1) :=
    (cS.add cN).sub ((ch.div_const _).smul continuousOn_const)
  have cW : ContinuousOn W (Icc (-1) 1) :=
    continuousOn_const.sub ((self_ak_ratio.1.continuousOn.div_const _).smul cS)
  obtain ⟨cE, cL, cP⟩ := self_ak_square_continuous (self_angular_l2_projection (F := b) cb 3).2
    (self_angular_l2_product T cA).2 cX cY cW a
  have cQ : ContinuousOn Q (Icc (-1) 1) := (cL.add cP).add ((cY.norm.pow 2).div_const _)
  refine ⟨cX, cY, ?_, self_ak_square_height d hd (F := G) (c := 54 * ‖v‖ ^ 2)
    cQ cU (self_ak_diagonal_continuous cS cN ch) (self_ak_linear_continuous T cA) cE iG ?_⟩
  · intro z hz
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := he z hz
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  · intro z hz
    unfold G r
    rw [(self_ak_diagonal_split v (S z) (N z) (h z) p hz).2]
    exact ak_even_height_aux (Real.sqrt_nonneg _) (he z hz).2.2.2.2.2.2 _

end HarmonicMap
