module

public import HarmonicMap.SixSphere.SelfMEPoint
public import HarmonicMap.SixSphere.SelfMELow
public import HarmonicMap.SixSphere.SelfLEPrice
public import HarmonicMap.SixSphere.SelfLEShape
import Mathlib.Tactic.FunProp

/-!
# Payment for a fraction of each low pairing

III.6B.4 of `main.tex`. The integrated cost is proportional
to the norm of the polynomial mean alone.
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

/-- The two-column bound in (6B.6), with the unprojected signed pairing. -/
theorem self_me_one (a : 𝔼) (ha : ‖a‖ = 1) (b v p q : 𝔽)
    (w C x y z : ℝ) (hw : 1 < w) (hc : 0 < C)
    {h k : ℝ → ℝ} {S N T R : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hk : ContinuousOn k (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (ht : ContinuousOn T (Icc (-1) 1)) (hr : ContinuousOn R (Icc (-1) 1))
    (he : ∀ t, (S t)ᵀ = S t ∧ (S t).trace = 0 ∧ (N t)ᵀ = -N t)
    (he' : ∀ t, (T t)ᵀ = T t ∧ (T t).trace = 0 ∧ (R t)ᵀ = -R t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := selfLEProj ν h
    let K := selfLEProj ν k
    let A := selfLEMat ν S
    let B := selfLEMat ν N
    let D := selfLEMat ν T
    let E := selfLEMat ν R
    let F := fun t : ℝ => p + (t ^ 2 - 1 / 7) • q
    let P := fun t => selfLEPair w (H t) (K t) (A t) (B t) (D t) (E t)
    let Q := fun t => selfMEPair b v (F t) x y z (h t) (k t) (S t) (N t) (T t) (R t)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    Integrable Q ν ∧
      -g / (4 * C) * (∫ t, P t ∂ν) ≤
        selfMEFactor w C x y z * (∫ t, ‖F t‖ ^ 2 ∂ν) + ∫ t, Q t ∂ν := by
  intro ν H K A B D E F P Q g
  let X := fun t => selfMEAct x y z (H t) (A t) (B t) b
  let Y := fun t => selfMEAct x y z (K t) (D t) (E t) v
  let X₀ := fun t => selfMEAct x y z (h t) (S t) (N t) b
  let Y₀ := fun t => selfMEAct x y z (k t) (T t) (R t) v
  have cF : ContinuousOn F (Icc (-1) 1) := by unfold F; fun_prop
  have ch := (self_le_proj_continuous ν h).continuousOn (s := Icc (-1) 1)
  have ck := (self_le_proj_continuous ν k).continuousOn (s := Icc (-1) 1)
  have ca := (self_le_mat_continuous ν S).continuousOn (s := Icc (-1) 1)
  have cb := (self_le_mat_continuous ν N).continuousOn (s := Icc (-1) 1)
  have cd := (self_le_mat_continuous ν T).continuousOn (s := Icc (-1) 1)
  have ce := (self_le_mat_continuous ν R).continuousOn (s := Icc (-1) 1)
  have iP : Integrable P ν :=
    ((self_le_price a ha w ch ca cb).1.div_const 20).fun_add
      ((self_le_price a ha w ck cd ce).1.div_const 280)
  have iF : Integrable (fun t => selfMEFactor w C x y z * ‖F t‖ ^ 2) ν :=
    (self_pair_integrable a ha (cF.norm.pow 2)).const_mul (selfMEFactor w C x y z)
  have iX : Integrable (fun t => ⟪X t, F t⟫) ν :=
    self_pair_integrable a ha ((self_me_continuous b x y z ch ca cb).inner cF)
  have iY : Integrable (fun t => ⟪Y t, F t⟫) ν :=
    self_pair_integrable a ha ((self_me_continuous v x y z ck cd ce).inner cF)
  have iX₀ : Integrable (fun t => ⟪X₀ t, F t⟫) ν :=
    self_pair_integrable a ha ((self_me_continuous b x y z hh hs hn).inner cF)
  have iY₀ : Integrable (fun t => ⟪Y₀ t, F t⟫) ν :=
    self_pair_integrable a ha ((self_me_continuous v x y z hk ht hr).inner cF)
  have hQ : Q = fun t => ⟪X₀ t, F t⟫ + ⟪Y₀ t, F t⟫ :=
    funext fun _ => inner_add_left _ _ _
  rw [hQ]
  refine ⟨iX₀.fun_add iY₀, ?_⟩
  have eX : (∫ t, ⟪X t, F t⟫ ∂ν) = ∫ t, ⟪X₀ t, F t⟫ ∂ν := self_me_low a ha b p q x y z hh hs hn
  have eY : (∫ t, ⟪Y t, F t⟫ ∂ν) = ∫ t, ⟪Y₀ t, F t⟫ ∂ν := self_me_low a ha v p q x y z hk ht hr
  rw [integral_add iX₀ iY₀, ← eX, ← eY, ← integral_add iX iY, ← integral_const_mul,
    ← integral_const_mul, ← integral_add iF (iX.fun_add iY)]
  refine integral_mono (iP.const_mul _) (iF.fun_add (iX.fun_add iY)) fun t => ?_
  obtain ⟨h₁, h₂, h₃, -⟩ := self_le_shape a ha hs he t
  obtain ⟨h₄, h₅, h₆, -⟩ := self_le_shape a ha ht he' t
  have hp := self_me_point b v (F t) w C x y z (H t) (K t) hw hc
    (A t) (B t) (D t) (E t) h₁ h₂ h₃ h₄ h₅ h₆
  rw [selfMEPair, inner_add_left] at hp
  exact hp

end HarmonicMap
