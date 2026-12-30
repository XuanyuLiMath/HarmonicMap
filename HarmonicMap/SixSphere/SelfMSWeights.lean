module

public import HarmonicMap.Defs.SelfMS
public import HarmonicMap.SixSphere.SelfLCWeight
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Flux coefficients of the two radial sources

III.6B.4 of `main.tex`. The linear derivative terms have the same column D.
Only the third-degree correction introduces the multiplier ν.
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

/-- The weighted derivative of the common column. -/
theorem self_ms_dt (b v : 𝔽) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (selfPairD b v) ((1 - t ^ 2)⁻¹ • selfMSDT b t) t := by
  have hs : 0 < 1 - t ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  have hd : HasDerivAt (fun s : ℝ => 13 + 6 * s ^ 2) (12 * t) t := by
    refine (((hasDerivAt_pow 2 t).const_mul 6).const_add 13).congr_deriv ?_
    norm_num
    ring
  have he := (hd.smul_const b).add_const ((16 : ℝ) • v)
  unfold selfMSDT
  rw [smul_smul, show (1 - t ^ 2)⁻¹ * (12 * t * (1 - t ^ 2)) = 12 * t by
    rw [mul_comm (12 * t), inv_mul_cancel_left₀ hs.ne']]
  exact he

/-- Weighted differentiation and the divergence correction on the mean column. -/
theorem self_ms_low_d (b v : 𝔽) :
    let e := fun t => (-2 : ℝ) • selfMSDT b t
    (∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (selfMSLowD b v) ((1 - t ^ 2)⁻¹ • e t) t) ∧
    ∀ t : ℝ, selfLAG b v t =
      selfLAGDual b v t + (1 - 7 * t ^ 2) • selfMSLowD b v t + t • e t := by
  intro e
  constructor
  · intro t ht
    rw [show (1 - t ^ 2)⁻¹ • e t =
      (-2 : ℝ) • ((1 - t ^ 2)⁻¹ • selfMSDT b t) from smul_comm _ _ _]
    exact (self_ms_dt b v ht).const_smul (-2 : ℝ)
  · intro t
    unfold selfLAG selfLAGDual selfMSLowD e selfMSDT selfPairD selfPairDOne selfPairP
    module

/-- Differentiation of the two varying coefficients on the quadratic column. -/
theorem self_ms_high_d (b v : 𝔽) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (selfMSHighD b v) ((1 - t ^ 2)⁻¹ • selfMSHighT b v t) t := by
  have hd := self_ms_dt b v ht
  have hc := (self_lc_weight_deriv ht).2.const_mul (-2)
  refine ((hd.const_smul (2 : ℝ)).prodMk (hc.smul hd)).congr_deriv ?_
  simp only [selfMSHighT, Prod.smul_mk, Prod.mk.injEq]
  constructor <;> module

/-- Both coefficients after the transfer agree with the dual row of (6A.3). -/
theorem self_ms_high_dual (b v : 𝔽) (t : ℝ) :
    (selfLAH b v t, selfLDA b v t) =
      (selfLAHDual b v t, selfLDADual b v t) +
        (1 - 7 * t ^ 2) • selfMSHighD b v t + t • selfMSHighT b v t := by
  simp only [selfLAH, selfLDA, selfLAHDual, selfLDADual, selfMSHighD, selfMSHighT, selfMSDT,
    selfPairDOne, selfPairD, selfPairP, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> module

end HarmonicMap
