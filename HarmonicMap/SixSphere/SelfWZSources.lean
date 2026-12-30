module

public import HarmonicMap.SixSphere.SelfWZAlgebra
public import HarmonicMap.SixSphere.SelfWGLinear
public import HarmonicMap.Defs.SelfAW
import Mathlib.Tactic.Ring

/-!
# Both sources of the weak first harmonic

III.4G.4 of `main.tex`. Combine the height pairing with the degree-zero and
degree-two shifts from (4C.4). The angular projections carry the factor
one over the square root of six.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The contribution of (4C.3–5) retained for (WH6), before integration. -/
theorem self_wz_sources (b v : 𝔽) (β Y x r a y u : ℝ) (hr : r ^ 2 = 1 - x)
    (E O : 𝓗) :
    let X := fun c : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), c⟫ : ℝ))
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let Λ := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
    let w := h + (x - 1 / 7) * K
    let d := fun t => 37.5 * h + (18.5 / 7 - 38.5 * x) * K - (3.5 + 7 * Λ) * t
    let W := X v + (2.625 * x - 0.575) • X b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let T := fun (t m : ℝ) (Z : 𝓗) => m * ⟪Z, X J⟫ +
      (62.5 * (t - w) * ⟪Z, X j⟫ + 2 * r * d t * ⟪X j, Z⟫)
    let F := selfWRSixF β Y x
    let I := ((y - u) / 2 - a) * ⟪E, X J⟫ + ((y + u) / 2 - F) * ⟪O, X J⟫
    let L := 2 * a * r * (selfAWU 6 x - selfAWU 0 x) * ⟪E, W⟫ +
      2 * r * (selfAWC 0 β Y x - selfAWC 6 β Y x) * ⟪O, W⟫
    let B := fun p : 𝓗 => (⟪p, X b⟫ : ℝ)
    let V := fun p : 𝓗 => (⟪p, X v⟫ : ℝ)
    let P := fun p => V p + (2.625 * x - 0.575) * B p
    let Q := fun p => 0.74 * B p - 4.25 * V p
    let H := fun p => selfWJCoeffB r * B p + selfWJCoeffV r * V p
    let A := a * (H E + 2 * r * (selfAWU 6 x - selfAWU 0 x) * P E +
      (62.5 - (7 + 14 * Λ) * r) * Q E)
    let D := H O * F + 2 * r * (selfAWC 0 β Y x - selfAWC 6 β Y x) * P O +
      selfWHSixL r h K * Q O
    (T a y (E + O) + T (-a) u (O - E)) / 2 + L = I + A + D := by
  intro X h K Λ w d W j J T F I L B V P Q H A D
  have hJ (p : 𝓗) : ⟪p, X J⟫ = H p := by
    have he : X J = selfWJCoeffB r • X b + selfWJCoeffV r • X v :=
      self_wg_linear_add b v _ _
    simp only [he, inner_add_right, real_inner_smul_right, H, B, V]
  have hj (p : 𝓗) : ⟪p, X j⟫ = Q p := by
    have he : X j = (0.74 : ℝ) • X b + (-4.25 : ℝ) • X v := by
      unfold j
      rw [sub_eq_add_neg, ← neg_smul]
      exact self_wg_linear_add b v _ _
    simp only [he, inner_add_right, real_inner_smul_right, neg_mul, sub_eq_add_neg, Q, B, V]
  have hw (p : 𝓗) : ⟪p, W⟫ = P p := by
    simp only [W, inner_add_right, real_inner_smul_right, P, V, B]
  have hs := self_wz_algebra x r a h K Λ y u F (H E) (H O) (Q E) (Q O) hr
  dsimp only at hs
  unfold T I L
  rw [real_inner_comm (E + O) (X j), real_inner_comm (O - E) (X j)]
  simp only [inner_add_left, inner_sub_left]
  simp only [hJ, hj, hw]
  unfold w d
  rw [hs]
  unfold A D
  ring

end HarmonicMap
