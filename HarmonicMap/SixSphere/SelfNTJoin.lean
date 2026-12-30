module

public import HarmonicMap.Defs.SelfNT
public import HarmonicMap.SixSphere.SelfNPParts
public import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Tactic.Linarith

/-!
# Linear combinations of matrix sources

III.7B.7–8 of `main.tex`. Keep the tail estimate in the
Frobenius norm. Each rank-one contribution consists of a radial
function times one fixed functional on the test matrices.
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

/-- Multiply one radial function by one angular coefficient. -/
theorem self_nt_mul {ν : Measure ℝ} {P : 𝓟} {F : ℝ → ℝ} {x : 𝓡} {s c : ℝ}
    {f : 𝕄 → ℝ} (hf : selfNLBound ν F x s) (hc : ‖selfNTRead P f‖ ≤ c) :
    selfNTBound ν P (fun t T => F t * f T)
      (fun T => x.1 * f T) (fun T => x.2.1 * f T) (fun T => x.2.2 * f T) (s * c) := by
  let M := selfNTRead P (fun T => |f T|)
  have hn : ‖M‖ = ‖selfNTRead P f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [self_ak_frobenius, M, selfNTRead, Matrix.of_apply, sq_abs]
  refine ⟨s • M, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hf.2.2.1, hn]
    exact mul_le_mul_of_nonneg_left hc hf.2.2.1
  intro i j
  change selfNLBound ν _ _ (s * |f (P i j)|)
  dsimp only
  rw [mul_comm s, mul_comm x.1, mul_comm x.2.1, mul_comm x.2.2]
  rw [show (fun t => F t * f (P i j)) = (fun t => f (P i j) * F t) from
    funext fun _ => mul_comm _ _]
  exact self_nl_scale hf (f (P i j))

/-- Sum the three signed projections and apply the triangle inequality to the tail. -/
theorem self_nt_add (a : 𝔼) (ha : ‖a‖ = 1) {P : 𝓟} {F G : ℝ → 𝕄 → ℝ}
    {x y z u v w : 𝕄 → ℝ} {s t : ℝ} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNTBound ν P F x y z s → selfNTBound ν P G u v w t →
    selfNTBound ν P (fun r T => F r T + G r T)
      (fun T => x T + u T) (fun T => y T + v T) (fun T => z T + w T) (s + t) := by
  intro ν h k
  obtain ⟨M, hm, hM⟩ := h
  obtain ⟨N, hn, hN⟩ := k
  exact ⟨M + N, (norm_add_le _ _).trans (add_le_add hm hn),
    fun i j => self_np_add a ha (hM i j) (hN i j)⟩

/-- Subtraction keeps the same price on the tail. -/
theorem self_nt_sub (a : 𝔼) (ha : ‖a‖ = 1) {P : 𝓟} {F G : ℝ → 𝕄 → ℝ}
    {x y z u v w : 𝕄 → ℝ} {s t : ℝ} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNTBound ν P F x y z s → selfNTBound ν P G u v w t →
    selfNTBound ν P (fun r T => F r T - G r T)
      (fun T => x T - u T) (fun T => y T - v T) (fun T => z T - w T) (s + t) := by
  intro ν h k
  obtain ⟨M, hm, hM⟩ := h
  obtain ⟨N, hn, hN⟩ := k
  refine ⟨M + N, (norm_add_le _ _).trans (add_le_add hm hn), ?_⟩
  intro i j
  have e := self_nl_add a ha (-1) (hM i j) (hN i j)
  simp only [neg_one_smul, neg_one_mul, abs_neg, abs_one, one_mul] at e
  simp only [sub_eq_add_neg]
  exact e

/-- Increase the common bound on all the remaining entries. -/
theorem self_nt_le {ν : Measure ℝ} {P : 𝓟} {F : ℝ → 𝕄 → ℝ}
    {x y z : 𝕄 → ℝ} {s t : ℝ} (h : selfNTBound ν P F x y z s) (ht : s ≤ t) :
    selfNTBound ν P F x y z t := by
  obtain ⟨M, hm, hM⟩ := h
  exact ⟨M, hm.trans ht, hM⟩

end HarmonicMap
