module

public import HarmonicMap.SixSphere.SelfNYTail
public import HarmonicMap.SixSphere.SelfAKPair

/-!
# Frobenius control of the shifted matrix tail

III.7D.1–2 of `main.tex`. The shift is a fixed matrix.
Sum the mixed terms over all entries before using the discriminant.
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

/-- The upper bound for the matrix remainder, with both off-diagonal orders. -/
theorem self_ny_matrix (a : 𝔼) (ha : ‖a‖ = 1) {G : ℝ → 𝕄}
    (hg : ∀ i j, ContinuousOn (fun r => G r i j) (Icc (-1) 1))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (M : 𝕄) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∑ i, ∑ j, selfMOTail ν (fun r => G r i j)) ≤ s ^ 2 →
    ‖M‖ ^ 2 * selfMOTail ν (fun _ => 1) ≤ t ^ 2 →
    (∑ i, ∑ j, selfMOTail ν (fun r => G r i j + M i j)) ≤ (s + t) ^ 2 := by
  intro ν hG hm
  let Q := fun x : ℝ => ∑ i, ∑ j, selfMOTail ν (fun r => G r i j + x * M i j)
  let B := ∑ i, ∑ j, M i j * selfMPPair ν (fun r => G r i j) (fun _ => 1)
  have hq (x : ℝ) : 0 ≤ Q x := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact self_mp_tail a ha ((hg i j).add continuousOn_const)
  have h : Q 1 ≤ (s + t) ^ 2 := by
    refine self_ny_quad (B := B) hs ht hG hm hq ?_
    intro x
    unfold Q B
    rw [self_ak_frobenius]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact self_ny_line a ha (hg i j) x (M i j)
  simpa only [Q, one_mul] using h

end HarmonicMap
