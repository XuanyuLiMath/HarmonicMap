module

public import HarmonicMap.Defs.SelfNU
public import HarmonicMap.SixSphere.SelfNLCongr
public import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Tactic.Linarith

/-!
# Combining the two orthogonal matrix remainders

III.7B.7–8 of `main.tex`. For every entry the mass
above five is its seventh coefficient squared plus the mass
above seven. Sum the identity over both matrix indices.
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

/-- Transfer the three tested projections and the two norm bounds to the full source. -/
theorem self_nu_close (a : 𝔼) (ha : ‖a‖ = 1) {P : 𝓟}
    {F : ℝ → 𝕄 → ℝ} {x y z : 𝕄 → ℝ} {G : ℝ → 𝕄} {s t d : ℝ}
    (he : ∀ r : ℝ, 0 ≤ 1 - r ^ 2 → ∀ i j, G r i j = F r (P i j))
    (hz : ‖selfNTRead P z‖ ≤ t) (hd : t ^ 2 + s ^ 2 ≤ d ^ 2) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNTBound ν P F x y z s →
    selfNUResult ν G (selfNTRead P x) (selfNTRead P y) d := by
  intro ν h
  obtain ⟨M, hm, hM⟩ := h
  have hG (i j : Fin 6) : selfNLBound ν (fun r => G r i j)
      (x (P i j), y (P i j), z (P i j)) (M i j) :=
    self_nl_congr a ha (fun r hr => he r hr i j) (hM i j)
  constructor
  · intro i j
    have e := (hG i j).2.1
    exact ⟨congrArg Prod.fst e, congrArg (fun q : 𝓡 => q.2.1) e⟩
  calc
    _ ≤ ‖selfNTRead P z‖ ^ 2 + ‖M‖ ^ 2 := by
      rw [self_ak_frobenius, self_ak_frobenius, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h₇ : (∫ r, selfNHSeven r * G r i j ∂ν) = z (P i j) :=
        congrArg (fun q : 𝓡 => q.2.2) (hG i j).2.1
      have ht := (hG i j).2.2.2
      unfold selfNHTail at ht
      rw [h₇] at ht
      rw [add_comm]
      exact sub_le_iff_le_add.mp ht
    _ ≤ t ^ 2 + s ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz _)
      (pow_le_pow_left₀ (norm_nonneg _) hm _)
    _ ≤ _ := hd

end HarmonicMap
