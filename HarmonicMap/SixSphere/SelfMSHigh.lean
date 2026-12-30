module

public import HarmonicMap.SixSphere.SelfMSParts
public import HarmonicMap.SixSphere.SelfMSWeights
public import HarmonicMap.SixSphere.SelfMSForward
public import HarmonicMap.SixSphere.SelfMSContinuous
public import HarmonicMap.SixSphere.SelfMRRows
public import HarmonicMap.SixSphere.SelfMRPair
public import HarmonicMap.SixSphere.SelfLSAngular

/-!
# Transfer onto the minimizing shift

III.6B.4 of `main.tex`. The three angular columns pair independently. Only
the common derivative coefficient has to be differentiated.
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

private theorem ms_back (L : 𝓦 →L[ℝ] (𝔽 × 𝔽) →L[ℝ] 𝓢)
    (hl : ∀ h S N H A c, L (h, S, N) (H, A) = selfLSRows h S N 0 0 H A c)
    (w : 𝓦) (b v : 𝔽) (t : ℝ) (P Q : 𝓢) :
    let J := selfLSPair (selfLSRows w.1 w.2.1 w.2.2
      (selfLAU b v t) (selfLAM b v t) 0 0 (selfLCNu t)) P
    selfMSHigh b v P Q t w =
      J + selfLSPair (L w (selfLAHDual b v t, selfLDADual b v t)) P -
        t * selfLSPair (L w (selfMSHighD b v t)) Q := by
  intro J
  have H (y z) : L w (y, z) = selfLSRows w.1 w.2.1 w.2.2 0 0 y z (selfLCNu t) :=
    hl _ _ _ _ _ _
  dsimp only [selfMSHigh]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact (self_ms_backward w (selfLAU b v t) (selfLAM b v t) (selfLAHDual b v t)
      (selfLDADual b v t) (selfLCNu t) P).trans (congrArg (fun z => J + selfLSPair z P)
        (H (selfLAHDual b v t) (selfLDADual b v t)).symm)
  · exact congrArg (fun z => t * selfLSPair z Q)
      (H (selfMSHighD b v t).1 (selfMSHighD b v t).2).symm

/-- Place the derivative on the three components of the minimizing quadratic. -/
theorem self_ms_high (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {W D : ℝ → 𝓦} {P Q : ℝ → 𝓢}
    (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (hp : ContinuousOn P (Icc (-1) 1)) (hq : ContinuousOn Q (Icc (-1) 1))
    (dw : ∀ t ∈ Ioo (-1) 1, HasDerivAt W ((1 - t ^ 2)⁻¹ • D t) t)
    (dp : ∀ t ∈ Ioo (-1) 1, HasDerivAt P ((1 - t ^ 2)⁻¹ • Q t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let X := fun t => selfLSPair (selfLSSource b v (W t).1 (W t).2.1 (W t).2.2
      (D t).1 (D t).2.1 (D t).2.2 t) (P t)
    let Y := fun t => selfMSHigh b v (P t) (Q t) t (W t)
    Integrable X ν ∧ Integrable Y ν ∧ (∫ t, X t ∂ν) = ∫ t, Y t ∂ν := by
  intro ν X Y
  obtain ⟨L, hl⟩ := self_mr_flux
  obtain ⟨cu, cm, cn, -, -, -, -, cg, cg', cd, ce⟩ := self_ms_continuous b v
  let J := fun t => selfLSPair (selfLSRows (W t).1 (W t).2.1 (W t).2.2
    (selfLAU b v t) (selfLAM b v t) 0 0 (selfLCNu t)) (P t)
  have cj : ContinuousOn J (Icc (-1) 1) :=
    self_mr_pair_continuous (self_ls_continuous hw.fst hw.snd.fst hw.snd.snd
      cu.continuousOn cm.continuousOn continuousOn_const continuousOn_const cn.continuousOn) hp
  have h := self_ms_parts a ha L selfLSPair (fun x y q s => self_ls_pair x y q s)
    self_mr_pair_continuous self_mr_pair hw hd cd.continuousOn ce.continuousOn
    cg.continuousOn cg'.continuousOn hp hq cj dw (fun _ ht => self_ms_high_d b v ht)
    dp (self_ms_high_dual b v)
  have H (w : 𝓦) (y z c) : L w (y, z) = selfLSRows w.1 w.2.1 w.2.2 0 0 y z c :=
    hl _ _ _ _ _ _
  have hx : X = fun t => J t +
      selfLSPair (L (W t) (selfLAH b v t, selfLDA b v t)) (P t) +
      t * selfLSPair (L (D t) (selfMSHighD b v t)) (P t) := by
    funext t
    unfold selfMSHighD
    rw [H (W t) _ _ (selfLCNu t), H (D t) _ _ (selfLCNu t)]
    exact self_ms_forward (W t) (D t) (selfLAU b v t) (selfLAM b v t) (selfLAH b v t)
      (selfLDA b v t) ((2 : ℝ) • selfPairD b v t) ((-2 * selfLCNu t) • selfPairD b v t)
      (selfLCNu t) t (P t)
  have hy : Y = fun t => J t +
      selfLSPair (L (W t) (selfLAHDual b v t, selfLDADual b v t)) (P t) -
      t * selfLSPair (L (W t) (selfMSHighD b v t)) (Q t) := by
    exact funext fun t => ms_back L hl (W t) b v t (P t) (Q t)
  rw [hx, hy]
  exact h

end HarmonicMap
