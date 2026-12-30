module

public import HarmonicMap.SixSphere.SelfLFEV
public import HarmonicMap.SixSphere.SelfLGEV
import Mathlib.Tactic.Positivity

/-!
# Eliminating the unprojected cost in (EV1)

III.6B.1 and III.6C.1 of `main.tex`. The coefficient of the full price
is nonpositive, even if both input vectors vanish. Retain the entire
projection credit and the pairing with the polynomial mean.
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

private theorem lg_replace {g C L M K Q X : ℝ} (hg : 0 ≤ g) (hc : 0 < C)
    (h : -g / (4 * C) * (L - K) + Q ≤ X) (hl : L ≤ M) :
    -g / (4 * C) * (M - K) + Q ≤ X := by
  have ht : -g / (4 * C) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) (by positivity)
  exact (add_le_add (mul_le_mul_of_nonpos_left (sub_le_sub hl le_rfl) ht) le_rfl).trans h

/-- The projected estimate (EV1) with the three upper bounds of (EV2). -/
theorem self_lg_high {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (w C : ℝ) (hw : 1 < w) (hc : 0 < C) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let E₁ := fun z => (1 / 2 : ℝ) • (D₁₁ z - D₁₁ (-z))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let N₁ := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let X := fun t => WithLp.toLp 2 (fun i => (N₁ t i - N₁ (-t) i) / 2)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let J := fun x : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪x, f i.castSucc⟫ : ℝ))
    let m₁ := J (sphereAverage u)
    let b := J ((14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ))
    let v := m₁ + (0.2 : ℝ) • b
    let U := fun t : ℝ => m₁ + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let Y := fun t => F t - U t
    let h := fun t => h₀ - selfAKTrace (O t)
    let S := fun t => selfAKSym (O t) - S₀
    let N := fun t => selfAKSkew (O t)
    let h' := fun t => -selfAKTrace (E₁ t)
    let S' := fun t => selfAKSym (E₁ t)
    let N' := fun t => selfAKSkew (E₁ t)
    let H := fun B V t => selfLFTrace B V t (h t) (h' t)
    let T := fun B V t => selfLFSym B V t (S t) (S' t)
    let R := fun B V t => selfLFSkew B V t (N t) (N' t)
    let P := fun B V => selfLEProj ν (H B V)
    let A := fun B V => selfLEMat ν (T B V)
    let D := fun B V => selfLEMat ν (R B V)
    let K := fun t => selfLEPair w (P 1 0 t) (P 0 1 t) (A 1 0 t) (D 1 0 t) (A 0 1 t) (D 0 1 t)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let Q := fun t => selfLFForm b v (U t) t (h t) (S t) (N t) (h' t) (S' t) (N' t)
    let W := fun t => selfLAZeroHigh b v (F t) (X t) t (h t) (S t) (N t)
    let s := fun t : ℝ => 1 - t ^ 2
    let B := fun t => 6.3536 + 1.14 * s t
    let E := (∫ t, B t * h' t ^ 2 ∂ν) - 50.2 * (∫ t, h t ^ 2 ∂ν) -
      13.5 * (∫ t, s t * h t ^ 2 ∂ν)
    let I := (∫ t, B t * ‖S' t‖ ^ 2 ∂ν) - 50.2 * (∫ t, ‖S t‖ ^ 2 ∂ν) -
      13.5 * (∫ t, s t * ‖S t‖ ^ 2 ∂ν)
    let J₁ := (∫ t, B t * ‖N' t‖ ^ 2 ∂ν) - 50.2 * (∫ t, ‖N t‖ ^ 2 ∂ν) -
      13.5 * (∫ t, s t * ‖N t‖ ^ 2 ∂ν)
    let wR := w / (w - 1)
    let wN := 5 * wR / (5 * wR - 3)
    let L₀ := w * (8.30 * 1 * E + ∫ t, selfLGTrace (t ^ 2) * h t ^ 2 ∂ν) +
      wR * (8.30 * 0.2 * I + ∫ t, selfLGSym (t ^ 2) * ‖S t‖ ^ 2 ∂ν) +
      wN * (8.30 * 0.12 * J₁ + ∫ t, selfLGSkew (t ^ 2) * ‖N t‖ ^ 2 ∂ν)
    (-g) / (4 * C) * (L₀ - (∫ t, K t ∂ν)) + (∫ t, Q t ∂ν) ≤
      C * (∫ t, ‖Y t‖ ^ 2 ∂ν) + ∫ t, W t ∂ν := by
  intro ι a r Z M₁ D₁₁ O E₁ V N₁ F X M₀ m S₀ h₀ ν J m₁ b v U Y h S N h' S' N' H T R P A D K g Q W
    s B E I J₁ wR wN L₀
  have hg : 0 ≤ g := by unfold g; positivity
  exact lg_replace hg hc (self_lf_ev hu e f α w C hw hc) (self_lg_ev hu e f α hA w hw)

end HarmonicMap
