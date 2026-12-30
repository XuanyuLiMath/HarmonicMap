module

public import HarmonicMap.SixSphere.SelfLFSplit
public import HarmonicMap.SixSphere.SelfLFLink
public import HarmonicMap.SixSphere.SelfLFProfiles
public import HarmonicMap.SixSphere.SelfLEMean
import Mathlib.Tactic.FunProp

/-!
# The high mean of a smooth link

III.6A.4 and III.6B.1 of `main.tex`. Use (EV1) on the residual of the mean.
The projection credit and the signed term from its polynomial
part are kept for (6B.6).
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

private theorem lf_add {x y z u q p : ℝ} (he : u = z) (hf : p = z - q)
    (h : x ≤ y + p) : x + q ≤ y + u := by
  rw [he, ← le_sub_iff_add_le, add_sub_assoc, ← hf]
  exact h

/-- The elimination of the high mean from the varying term (EC6) by (EV1). -/
theorem self_lf_ev {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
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
    let L := fun t => selfLEPair w (H 1 0 t) (H 0 1 t) (T 1 0 t) (R 1 0 t) (T 0 1 t) (R 0 1 t)
    let K := fun t => selfLEPair w (P 1 0 t) (P 0 1 t) (A 1 0 t) (D 1 0 t) (A 0 1 t) (D 0 1 t)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let Q := fun t => selfLFForm b v (U t) t (h t) (S t) (N t) (h' t) (S' t) (N' t)
    let W := fun t => selfLAZeroHigh b v (F t) (X t) t (h t) (S t) (N t)
    (-g) / (4 * C) * ((∫ t, L t ∂ν) - (∫ t, K t ∂ν)) + (∫ t, Q t ∂ν) ≤
      C * (∫ t, ‖Y t‖ ^ 2 ∂ν) + ∫ t, W t ∂ν := by
  intro ι a r Z M₁ D₁₁ O E₁ V N₁ F X M₀ m S₀ h₀ ν J m₁ b v U Y h S N h' S' N' H T R P A D L K g Q
    W
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hs₀, ht₀, -⟩ := self_ak_matched_scale α
  obtain ⟨hh, hh', hs, hn, hs', hn', he, he'⟩ := self_lf_profiles hu e f h₀ S₀ hs₀ ht₀
  obtain ⟨hy, ho⟩ := self_le_mean hu e f
  have hf : ContinuousOn F (Icc (-1) 1) := (self_sc_profiles hu e f).1
  have hp : ContinuousOn U (Icc (-1) 1) := by
    unfold U
    fun_prop
  have h₁ := (self_lf_link hu e f α b v).2
  have h₂ := self_lf_mean a ha b v hh hh' hs hn hs' hn' he he' hf hp
  have h₃ := self_lf_one a ha b v w C hw hc hh hh' hs hn hs' hn' he he' hy ho
  exact lf_add h₁ h₂ h₃

end HarmonicMap
