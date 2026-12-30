module

public import HarmonicMap.Defs.SelfMR
public import HarmonicMap.SixSphere.SelfMQEntries
public import HarmonicMap.SixSphere.SelfMQProject
public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfMPMatrix

/-!
# Projection of a linear source onto the three rows

III.6B.4 of `main.tex`. The test matrices in the actual source are trace-free
symmetric and skew. Recover the corresponding dual coefficients.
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

/-- The two projected matrix coefficients have the required symmetries. -/
theorem self_mr_shape (F : ℝ → 𝓦 → ℝ) (t : ℝ) :
    (selfMRSym F t)ᵀ = selfMRSym F t ∧ (selfMRSym F t).trace = 0 ∧
      (selfMRSkew F t)ᵀ = -selfMRSkew F t := by
  unfold selfMRSym selfMRSkew
  rw [transpose_smul, (self_ak_frame _).1, trace_smul, (self_ak_frame _).2.1, smul_zero,
    transpose_smul, (self_ak_frame _).2.2.1, smul_neg]
  exact ⟨rfl, rfl, rfl⟩

/-- The coordinates are continuous if every fixed test has a continuous response. -/
theorem self_mr_continuous {F : ℝ → 𝓦 → ℝ} (hf : ∀ x, Continuous (fun t => F t x)) :
    Continuous (selfMRTrace F) ∧ Continuous (selfMRSym F) ∧ Continuous (selfMRSkew F) := by
  obtain ⟨A, B, _, ha, hb, _⟩ := self_ak_frame_maps
  refine ⟨hf (1, 0, 0), ?_, ?_⟩
  · unfold selfMRSym
    rw [← ha]
    exact (A.continuous.comp (continuous_matrix fun i j =>
      hf (0, Matrix.single i j 1, 0))).const_smul (Real.sqrt 6)
  · unfold selfMRSkew
    rw [← hb]
    exact (B.continuous.comp (continuous_matrix fun i j =>
      hf (0, 0, Matrix.single i j 1))).const_smul (Real.sqrt 6)

/-- Pointwise recovery of the dual pairing on admissible profiles. -/
theorem self_mr_eval (F : ℝ → 𝓦 → ℝ) (t : ℝ)
    (hf : ∀ x y : 𝓦, ∀ q : ℝ, F t (x + q • y) = F t x + q * F t y)
    (h : ℝ) (S N : 𝕄) (hs : Sᵀ = S) (hz : S.trace = 0) (hn : Nᵀ = -N) :
    F t (h, S, N) = selfMRTrace F t * h +
      (selfMRSym F t * Sᵀ).trace + (selfMRSkew F t * Nᵀ).trace := by
  let G := Matrix.of fun i j : Fin 6 => F t (0, Matrix.single i j 1, 0)
  let J := Matrix.of fun i j : Fin 6 => F t (0, 0, Matrix.single i j 1)
  obtain ⟨hg, hj⟩ := self_mq_project G J S N hs hz hn
  have e : F t (h, S, N) = F t (1, 0, 0) * h + (G * Sᵀ).trace + (J * Nᵀ).trace :=
    self_mq_entries (F t) hf h S N
  rw [e, hg, hj]
  rfl

end HarmonicMap
