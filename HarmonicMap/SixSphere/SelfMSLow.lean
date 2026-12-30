module

public import HarmonicMap.SixSphere.SelfMSParts
public import HarmonicMap.SixSphere.SelfMSWeights
public import HarmonicMap.SixSphere.SelfMSSplit
public import HarmonicMap.SixSphere.SelfMSContinuous
public import HarmonicMap.SixSphere.SelfMRMean
public import HarmonicMap.SixSphere.SelfLSAngular
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Transfer on the low mean

III.6B.4 of `main.tex`. Test the varying linear coefficient against an
arbitrary mean profile with a continuous weighted derivative.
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

local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

/-- Adjoint placement for the source on the low mean in (FL2). -/
theorem self_ms_low (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {W D : ℝ → 𝓦} {P Q : ℝ → 𝔽}
    (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (hp : ContinuousOn P (Icc (-1) 1)) (hq : ContinuousOn Q (Icc (-1) 1))
    (dw : ∀ t ∈ Ioo (-1) 1, HasDerivAt W ((1 - t ^ 2)⁻¹ • D t) t)
    (dp : ∀ t ∈ Ioo (-1) 1, HasDerivAt P ((1 - t ^ 2)⁻¹ • Q t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let X := fun t => selfLFForm b v (P t) t (W t).1 (W t).2.1 (W t).2.2
      (D t).1 (D t).2.1 (D t).2.2
    let Y := fun t => selfLAZeroHigh b v (P t) (Q t) t (W t).1 (W t).2.1 (W t).2.2
    Integrable X ν ∧ Integrable Y ν ∧ (∫ t, X t ∂ν) = ∫ t, Y t ∂ν := by
  intro ν X Y
  obtain ⟨L, hl⟩ := self_mr_zero
  obtain ⟨cu, cm, -, cg, cg', cd, ce, -⟩ := self_ms_continuous b v
  let J := fun t => selfLAZeroRow (selfLAU b v t) (selfLAM b v t) 0 (P t)
    (W t).1 (W t).2.1 (W t).2.2
  have cj : ContinuousOn J (Icc (-1) 1) := by
    have cs := (self_ls_angular hw.snd.fst hp).1
    have cn := (self_ls_angular hw.snd.snd hp).1
    have ch := hw.fst
    unfold J selfLAZeroRow
    fun_prop
  have hb {A B : ℝ → 𝔽} {x y : 𝔽} {r t : ℝ} (hx : HasDerivAt A (r • x) t)
      (hy : HasDerivAt B (r • y) t) :
      HasDerivAt (fun z => ⟪A z, B z⟫) (r * (⟪x, B t⟫ + ⟪A t, y⟫)) t := by
    refine (hx.inner ℝ hy).congr_deriv ?_
    rw [real_inner_smul_right, real_inner_smul_left, ← mul_add, add_comm]
  have h := self_ms_parts a ha L (fun x y => ⟪x, y⟫)
    (fun x y q s => by rw [inner_add_left, real_inner_smul_left])
    (fun hx hy => hx.inner hy) hb hw hd cd.continuousOn ce.continuousOn
    cg.continuousOn cg'.continuousOn hp hq cj dw (self_ms_low_d b v).1 dp (self_ms_low_d b v).2
  have H (w : 𝓦) (x y : 𝔽) : ⟪L w x, y⟫ = selfLAZeroRow 0 0 x y w.1 w.2.1 w.2.2 :=
    hl _ _ _ _ _
  have hx : X = fun t => J t + ⟪L (W t) (selfLAG b v t), P t⟫ +
      t * ⟪L (D t) (selfMSLowD b v t), P t⟫ := by
    funext t
    unfold X J selfLFForm selfMSLowD
    rw [self_ms_mean _ _ (selfLAG b v t), map_smul, real_inner_smul_left, H, H]
    ring
  have hy : Y = fun t => J t + ⟪L (W t) (selfLAGDual b v t), P t⟫ -
      t * ⟪L (W t) (selfMSLowD b v t), Q t⟫ := by
    funext t
    unfold Y J selfLAZeroHigh selfMSLowD
    rw [self_ms_mean _ _ (selfLAGDual b v t), map_smul, real_inner_smul_left, H, H]
    ring
  rw [hx, hy]
  exact h

end HarmonicMap
