module

public import HarmonicMap.Defs.SelfOF
public import HarmonicMap.SixSphere.SelfOERow
public import HarmonicMap.SixSphere.SelfOFCubic
public import HarmonicMap.SixSphere.SelfNXSkew
public import HarmonicMap.SixSphere.SelfNZCost
import Mathlib.Tactic.Ring

/-!
# The two matrix costs in the finite comparison

III.7D.4 of `main.tex`. Keep the cubic term separate
for (FI26) and the joint reserve for (FI12). Both projections
of the symmetric row use the same witness in (FI23) and (FI24).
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

/-- The two matrix costs including all signed shifts in the original sources. -/
theorem self_of_matrix (a : 𝔼) (ha : ‖a‖ = 1) {G J : ℝ → 𝕄}
    (hG : ∀ i j, ContinuousOn (fun z => G z i j) (Icc (-1) 1))
    (S : 𝕄) (hs : Sᵀ = S) (hz : S.trace = 0) (hd : ∀ i j, i ≠ j → S i j = 0)
    (b v : 𝔽) (d : Fin 6 → ℝ) {t u : ℝ} (ht : 0.05 ≤ t) (ht' : t ≤ 2.71)
    (hu : u ∈ Icc 0 (5 * t)) (hg : 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2 ≤ t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let C := selfMOCubic d
    let R := selfNEReserve p ‖b‖ ‖v‖ ⟪b, v⟫ ⟪b, toEuclideanLin S b⟫
      ⟪b, toEuclideanLin S v⟫ ⟪v, toEuclideanLin S v⟫
    p ≤ 1 →
    (∃ l : ℝ, 8.4 < l ∧ l < 9 ∧
      ∀ i, C i i + l * S i i ∈ Icc (-(0.402 * p ^ 2)) (0.095 * p ^ 2)) →
    (∃ K : ℝ, 5.05 ≤ K ∧ K ≤ 12.35 ∧
      (∑ i, C i i * S i i) = -(K * ‖S‖ ^ 2)) →
    selfNWData ν S b v (fun z => G z + (2 * u) • S) J →
    -(∑ i, ∑ j, selfMPResult ν 0.885 (selfNYZ t) t (S i j) (C i j) (fun z => G z i j)) -
      (∑ i, ∑ j, selfMPResult ν 0.90 18.5 t 0 0 (fun z => J z i j)) ≤
    selfOFWeight t * t * ‖C‖ ^ 2 + selfOFDebit p g t u ‖b‖ ‖v‖ ⟪b, v⟫ + R +
      (0.134 * g) ^ 2 / (4 * (18.5 + 38.72 * t)) + selfNYPrice p g t := by
  intro ν p g C R hp he hr h
  have hskew := self_nx_skew hs hz hp ht h
  obtain ⟨R₃, N₃, R₅, N₅, h₃, h₅, hR, -⟩ := h
  obtain ⟨hc, hc', ho, -⟩ := self_of_cubic d
  have hsym := self_nz_cost a ha hG hs hz hp ht hu.1 hu.2 hg h₅ C hR
  have hfirst := self_oe_row S C hs hz hd hc hc' ho b v ht ht' hu.1 hu.2 hg h₃ h₅ hp he hr
  rw [sub_eq_add_neg]
  refine (add_le_add (hsym.trans (add_le_add hfirst le_rfl)) hskew).trans_eq ?_
  dsimp only [selfOFDebit, selfOFWeight, p, g, C, R, ν]
  rw [self_of_scale]
  ring

end HarmonicMap
