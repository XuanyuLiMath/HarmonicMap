module

public import HarmonicMap.SixSphere.SelfOddWeakCubic
public import HarmonicMap.SixSphere.SelfOddWeakZonal
import HarmonicMap.SixSphere.SelfG18Orthogonal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Combining the two parities of the weak cubic

III.3B.4, `main.tex` lines 12372–12422. Retain the square of the
coefficient against the normalized zonal cubic of the original input.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼
local notation "L" => Fin.last 6

private theorem odd_weak_split {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (Q : 𝓛 →L[ℝ] 𝓛)
    (hQ : ∀ φ, T (Q φ) = Q (T φ)) {P : 𝓛} (hp : T P = -P) (φ : 𝓛) :
    let E := (2 : ℝ)⁻¹ • (φ + T φ)
    let O := (2 : ℝ)⁻¹ • (φ - T φ)
    φ = E + O ∧ ‖φ‖ ^ 2 = ‖E‖ ^ 2 + ‖O‖ ^ 2 ∧
      ⟪Q φ, φ⟫ = ⟪Q E, E⟫ + ⟪Q O, O⟫ ∧ ⟪P, φ⟫ = ⟪P, O⟫ := by
  intro E O
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold E O
    rw [← smul_add, show (φ + T φ) + (φ - T φ) = φ + φ by abel,
      ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · have h := parallelogram_law_with_norm ℝ φ (T φ)
    rw [T.norm_map] at h
    simp only [E, O, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linarith only [h]
  · simp only [E, O, map_smul, map_add, map_sub, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, ← hQ, T.inner_map_map]
    ring
  · have h := T.inner_map_map P φ
    rw [hp, inner_neg_left] at h
    unfold O
    rw [real_inner_smul_right, inner_sub_right]
    linarith only [h]

/-- The cubic diagonal and signed source charge in (RE7). -/
theorem self_odd_weak_diagonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {δ : Fin 6 → ℝ} (hs : ∑ i, δ i = 0) {m : ℝ}
    (hm₀ : 0 ≤ m) (hv : m ^ 2 < 0.059)
    (hδ : ∑ i, δ i ^ 2 = 7 * m ^ 2) (hb : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6)
    {α : ℝ} {P φ : 𝓛}
    (hp : ⇑P =ᵐ[μ] fun ξ => α * (11.5 * ⟪(ξ : 𝔼), e L⟫ *
      (⟪(ξ : 𝔼), e L⟫ ^ 2 - 1 / 3) -
      18 * ⟪(ξ : 𝔼), e L⟫ * (∑ i : Fin 6, δ i * ⟪(ξ : 𝔼), e i.castSucc⟫ ^ 2)))
    (hP : T P = -P) (hφ : φ ∈ sphericalHarmonic 6 3) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    let E := (2 : ℝ)⁻¹ • (φ + T φ)
    let O := (2 : ℝ)⁻¹ • (φ - T φ)
    let Z := (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), e L⟫ * φ ξ ∂μ) ^ 2
    let A := 12 * ‖E‖ ^ 2 + 6 * (1 - m) * ‖O‖ ^ 2 + 6 * m * Z
    ⟪Q φ, φ⟫ + 2 * ⟪P, φ⟫ ≤
      (18 - 0.554) * ‖φ‖ ^ 2 - A + α ^ 2 * (0.0957 + m ^ 2) := by
  intro Q E O Z A
  have hd := fun j => (self_flip_degree e hT h₀ hm j).2.2
  have ht := (self_flip_degree e hT h₀ hm 3).1 _ hφ
  have hE : E ∈ sphericalHarmonic 6 3 :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hφ ht)
  have hO : O ∈ sphericalHarmonic 6 3 :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hφ ht)
  have he : T E = E := by unfold E; rw [map_smul, map_add, hT, add_comm]
  have ho : T O = -O := by unfold O; rw [map_smul, map_sub, hT, ← neg_sub, smul_neg]
  obtain ⟨h, hn, hq, hl⟩ := odd_weak_split Q
    (self_reflection_quadratic e L hm (selfREWeight δ)) hP φ
  have hh := self_odd_weak_even e h₀ hd hs hm₀ hv hδ hb hE he
  have hk := self_odd_weak_odd e h₀ hd hs hm₀ hv hδ hb hp hO ho
  let F := fun ψ => dirStep 6 0 (e L) (dirStep 6 1 (e L) (dirStep 6 2 (e L) ψ))
  have hF : F φ = F O := by
    have hz : F E = 0 := (self_odd_vanish_even e h₀ hd he).2
    have ha : F φ = F E + F O := by
      calc
        F φ = F (E + O) := congrArg F h
        _ = _ := by simp only [F, map_add]
    rw [ha, hz, zero_add]
  have hz : 693 / 4 * ‖F O‖ ^ 2 = Z := by
    rw [← hF]
    exact self_odd_weak_zonal e hφ
  change ⟪Q O, O⟫ + 2 * ⟪P, O⟫ ≤ (18 - 0.554 - 6 * (1 - m)) * ‖O‖ ^ 2 -
    6 * m * (693 / 4 * ‖F O‖ ^ 2) + α ^ 2 * (0.0957 + m ^ 2) at hk
  rw [hz] at hk
  rw [hq, hl, hn]
  unfold A
  change ⟪Q E, E⟫ ≤ (18 - 0.554 - 12) * ‖E‖ ^ 2 at hh
  linear_combination hh + hk

end HarmonicMap
