module

public import HarmonicMap.Defs.SelfNT
public import HarmonicMap.SixSphere.SelfMRSource
public import HarmonicMap.SixSphere.SelfAKPair

/-!
# Testing on projected matrix units

III.7B.7–8 of `main.tex`. Duality in the Frobenius norm
converts a scalar estimate on all admissible tests to a bound
on the matrix of entries.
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

local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

/-- The two test families take values in the prescribed matrix subspaces. -/
theorem self_nt_shape (i j : Fin 6) :
    (selfNTUnitR i j)ᵀ = selfNTUnitR i j ∧ (selfNTUnitR i j).trace = 0 ∧
      (selfNTUnitN i j)ᵀ = -selfNTUnitN i j := by
  unfold selfNTUnitR selfNTUnitN
  rw [transpose_smul, (self_ak_frame _).1, trace_smul, (self_ak_frame _).2.1, smul_zero,
    transpose_smul, (self_ak_frame _).2.2.1, smul_neg]
  exact ⟨rfl, rfl, rfl⟩

/-- Pairing an admissible matrix with its projected unit recovers the entry. -/
theorem self_nt_entry (S N : 𝕄) (hs : Sᵀ = S) (hz : S.trace = 0) (hn : Nᵀ = -N)
    (i j : Fin 6) :
    (S * (selfNTUnitR i j)ᵀ).trace = S i j ∧
    (N * (selfNTUnitN i j)ᵀ).trace = N i j := by
  let E : 𝕄 := Matrix.single i j 1
  obtain ⟨h, k⟩ := self_mq_project E E S N hs hz hn
  have swap (A B : 𝕄) : (A * Bᵀ).trace = (B * Aᵀ).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose]
  rw [swap S, swap N]
  change (Real.sqrt 6 • selfAKSym E * Sᵀ).trace = _ ∧
    (Real.sqrt 6 • selfAKSkew E * Nᵀ).trace = _
  rw [← h, ← k]
  simp [E, Matrix.trace_single_mul]

/-- The two projected sources are entrywise evaluations on the projected units. -/
theorem self_nt_read (F : ℝ → 𝓦 → ℝ) (t : ℝ)
    (hf : ∀ x y : 𝓦, ∀ q : ℝ, F t (x + q • y) = F t x + q * F t y) (i j : Fin 6) :
    F t (0, selfNTUnitR i j, 0) = selfMRSym F t i j ∧
    F t (0, 0, selfNTUnitN i j) = selfMRSkew F t i j := by
  obtain ⟨hs, hz, hn⟩ := self_nt_shape i j
  obtain ⟨hS, hZ, hN⟩ := self_mr_shape F t
  obtain ⟨hr, hk⟩ := self_nt_entry _ _ hS hZ hN i j
  rw [self_mr_eval F t hf 0 _ _ hs hz (by simp),
    self_mr_eval F t hf 0 _ _ (by simp) (by simp) hn, hr, hk]
  simp

private theorem nt_price {M : 𝕄} {c : ℝ} (hc : 0 ≤ c)
    (h : |(M * Mᵀ).trace| ≤ c * ‖M‖) : ‖M‖ ≤ c := by
  rw [self_ak_trace, abs_of_nonneg (sq_nonneg _), sq] at h
  rcases (norm_nonneg M).eq_or_lt with e | e
  · exact e.ge.trans hc
  · exact le_of_mul_le_mul_right h e

/-- Frobenius bound from a family of linear estimates on symmetric tests. -/
theorem self_nt_sym (f : 𝕄 → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ X Y : 𝕄, ∀ r : ℝ, f (X + r • Y) = f X + r * f Y)
    (hb : ∀ T : 𝕄, Tᵀ = T → T.trace = 0 → |f T| ≤ c * ‖T‖) :
    ‖selfNTRead selfNTUnitR f‖ ≤ c := by
  let F := fun (_ : ℝ) (x : 𝓦) => f x.2.1
  have h : ∀ x y : 𝓦, ∀ q : ℝ, F 0 (x + q • y) = F 0 x + q * F 0 y :=
    fun x y q => hf _ _ q
  have he : selfNTRead selfNTUnitR f = selfMRSym F 0 := by
    ext i j
    exact (self_nt_read F 0 h i j).1
  rw [he]
  obtain ⟨hs, hz, -⟩ := self_mr_shape F 0
  have hb' := hb _ hs hz
  have e := self_mr_eval F 0 h 0 _ 0 hs hz (by simp)
  simp only [transpose_zero, trace_zero, add_zero, mul_zero, zero_add] at e
  apply nt_price hc
  rw [← e]
  exact hb'

/-- Frobenius bound from a family of linear estimates on skew tests. -/
theorem self_nt_skew (f : 𝕄 → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ X Y : 𝕄, ∀ r : ℝ, f (X + r • Y) = f X + r * f Y)
    (hb : ∀ N : 𝕄, Nᵀ = -N → |f N| ≤ c * ‖N‖) :
    ‖selfNTRead selfNTUnitN f‖ ≤ c := by
  let F := fun (_ : ℝ) (x : 𝓦) => f x.2.2
  have h : ∀ x y : 𝓦, ∀ q : ℝ, F 0 (x + q • y) = F 0 x + q * F 0 y :=
    fun x y q => hf _ _ q
  have he : selfNTRead selfNTUnitN f = selfMRSkew F 0 := by
    ext i j
    exact (self_nt_read F 0 h i j).2
  rw [he]
  obtain ⟨-, -, hn⟩ := self_mr_shape F 0
  have hb' := hb _ hn
  have e := self_mr_eval F 0 h 0 0 _ (by simp) (by simp) hn
  simp only [transpose_zero, trace_zero, add_zero, mul_zero, zero_add] at e
  apply nt_price hc
  rw [← e]
  exact hb'

end HarmonicMap
