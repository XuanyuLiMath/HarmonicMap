module

public import HarmonicMap.SixSphere.SelfOFMatrix
public import HarmonicMap.SixSphere.SelfNPTrace
public import HarmonicMap.SixSphere.SelfNWMatrix
public import HarmonicMap.SixSphere.SelfNYSigned
public import HarmonicMap.SixSphere.SelfMSForm
public import HarmonicMap.Defs.SelfMU
import HarmonicMap.SixSphere.SelfLEMat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The three inverse costs on the original sources

III.7D.4 of `main.tex`. Use the trace and matrix
profiles of the same radial functional. Keep the third and
fifth trace coordinates for the final scalar comparison.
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

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- Apply (FI21)–(FI24) to the negative inverse contribution of (FL3). -/
theorem self_of_inverse (a : 𝔼) (ha : ‖a‖ = 1) (b v m : 𝔽) (hm : v = m + (0.2 : ℝ) • b)
    (S : 𝕄) (hs : Sᵀ = S) (hz : S.trace = 0) (hd : ∀ i j, i ≠ j → S i j = 0)
    (d : Fin 6 → ℝ) {h u t Z c r s : ℝ} (hh : h ∈ Icc 0 0.0203) (hu : u ∈ Icc 0 (5 * t))
    (ht : 0.05 ≤ t) (ht' : t ≤ 2.71) (hZ : 0 < Z) (hZ' : Z ≤ 28)
    (hc : 0 ≤ c) (hc' : c ≤ 3) (hr : 0 ≤ r) (hr' : r ≤ 0.059) (hs' : Real.sqrt s ≤ 1)
    (htr : Real.sqrt s * (0.100 - 2.56 * r) ≤ (∑ i, d i) / Real.sqrt 6)
    (htr' : (∑ i, d i) / Real.sqrt 6 ≤ Real.sqrt s * (0.102 - 1.67 * r)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let δ := 0.05 + 0.19 * p ^ 2
    let C := selfMOCubic d
    let R := selfNEReserve p ‖b‖ ‖v‖ ⟪b, v⟫ ⟪b, toEuclideanLin S b⟫
      ⟪b, toEuclideanLin S v⟫ ⟪v, toEuclideanLin S v⟫
    p ≤ 1 → g ≤ 5 / 3 → g ≤ t →
    (∃ l : ℝ, 8.4 < l ∧ l < 9 ∧
      ∀ i, C i i + l * S i i ∈ Icc (-(0.402 * p ^ 2)) (0.095 * p ^ 2)) →
    (∃ K : ℝ, 5.05 ≤ K ∧ K ≤ 12.35 ∧
      (∑ i, C i i * S i i) = -(K * ‖S‖ ^ 2)) →
    ∃ J B : ℝ, selfOFTrace p g r ‖b‖ ‖v‖ ⟪b, v⟫ Z t u J B ∧
      -selfMUInverse ν p g δ c h u b v m S Z (selfNYZ t) t d ≤
        selfOFWeight t * t * ‖C‖ ^ 2 + selfOFDebit p g t u ‖b‖ ‖v‖ ⟪b, v⟫ +
        R + selfOFT p g Z t J B := by
  intro ν p g δ C R hp hg' hgt he hk
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hg : 0 ≤ g := by unfold g; positivity
  obtain ⟨hf, hG, -⟩ := self_mr_continuous (self_ms_form ν p g δ c h u b v m S)
  have hH := self_np_trace a ha b v m hm S hs hz hh.1 hh.2 u hg hg' hc hc' hp
  have hM := self_nw_matrix a ha b v m hm S hs hz hh.1 hh.2 u hg hg' hc hc' hp
  obtain ⟨hb, hb₁, hj, hcost⟩ := self_ny_signed a ha hf.continuousOn hZ hZ' ht ht' hu hh hp₀ hp
    (norm_nonneg b) (norm_nonneg v) (abs_real_inner_le_norm b v) hgt
    (Real.sqrt_nonneg _) hs' hr hr' htr htr' hH
  have hmat := self_of_matrix a ha (self_le_mat_entry hG.continuousOn) S hs hz hd b v d
    ht ht' hu hgt hp he hk hM
  refine ⟨_, _, ⟨hb, hb₁, hj⟩, le_trans (le_of_eq ?_) ((add_le_add hcost hmat).trans_eq ?_)⟩
  · dsimp only [selfMUInverse, selfMPFull, p, δ, g, C, ν]
    ring
  · dsimp only [selfOFT, p, g, C, R, ν]
    ring

end HarmonicMap
