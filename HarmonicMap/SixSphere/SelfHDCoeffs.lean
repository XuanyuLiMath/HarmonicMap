module

public import HarmonicMap.SixSphere.SelfHDIntegrable
public import HarmonicMap.Defs.SelfHDLow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The three remaining signed pairings

III.5B of `main.tex`. Expand the multiplier in powers of the latitude radius.
Both height parities use the same coefficients.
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

private theorem hd_coefficients {t r : ℝ} (h : r ^ 2 = 1 - t ^ 2) (b v : 𝔽) :
    (63.75 * (1 + 0.10 * t ^ 2) * r) • ((0.74 : ℝ) • b - (4.25 : ℝ) • v) =
      (51.8925 * r - 4.7175 * r ^ 3) • b +
        ((-298.03125) * r + 27.09375 * r ^ 3) • v := by
  rw [show t ^ 2 = 1 - r ^ 2 by linarith only [h], smul_sub, smul_smul, smul_smul,
    sub_eq_add_neg, ← neg_smul]
  congr 2 <;> ring

/-- Integrate the three adjacent pairs with their signs and expanded coefficients. -/
theorem self_hd_coeffs {ν : Measure ℝ} (hi : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1)
    (F D : ℝ → 𝔽 → 𝔽) (b v : 𝔽) (p : ℝ) (T : 𝕄) (odd : Bool)
    (h₀ : Integrable (fun t => selfHDMean (F t) (D t) t) ν)
    (h₁ : Integrable (fun t => selfHDOne (F t) (D t) t T odd) ν)
    (h₂ : Integrable (fun t => selfHDTwo (F t) (D t) t p) ν)
    (hm : Integrable (fun t => selfHDMixed (F t) t T) ν)
    (hp : ∀ i, Integrable (fun t => selfHDPair (F t) (D t) t b v i) ν) :
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := fun t => (51.8925 * r t - 4.7175 * r t ^ 3) • b +
      ((-298.03125) * r t + 27.09375 * r t ^ 3) • v
    let x := fun i t k => harmonicProj 5 i (fun η : 𝕋 => F t η k)
    let X := fun i t k => harmonicProj 5 i (fun η : 𝕋 => D t η k)
    let P := fun i t => selfPairRaw i t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x i t) (x (i + 1) t) (X i t) (X (i + 1) t)
    (∫ t, selfHDLow (F t) (D t) t b v p T odd ∂ν) =
      (∫ t, selfHDMean (F t) (D t) t ∂ν) + (∫ t, selfHDOne (F t) (D t) t T odd ∂ν) +
      (∫ t, selfHDTwo (F t) (D t) t p ∂ν) + (∫ t, selfHDMixed (F t) t T ∂ν) +
      ((∫ t, P 0 t ∂ν) + (∫ t, P 1 t ∂ν) + ∫ t, P 2 t ∂ν) := by
  intro r J M x X P
  have he (i : ℕ) : (∫ t, selfHDPair (F t) (D t) t b v i ∂ν) = ∫ t, P i t ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hi] with t ht
    have hs := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))
    dsimp only [selfHDPair]
    rw [hd_coefficients (Real.sq_sqrt hs)]
  rw [← he, ← he, ← he, ← integral_add' h₀ h₁, ← integral_add' (h₀.add h₁) h₂,
    ← integral_add' ((h₀.add h₁).add h₂) hm, ← integral_add' (hp 0) (hp 1),
    ← integral_add' ((hp 0).add (hp 1)) (hp 2),
    ← integral_add' (((h₀.add h₁).add h₂).add hm) (((hp 0).add (hp 1)).add (hp 2))]
  rfl

end HarmonicMap
