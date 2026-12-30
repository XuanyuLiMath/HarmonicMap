module

public import HarmonicMap.SixSphere.SelfOAAlignment
public import HarmonicMap.SixSphere.SelfOAPair
public import HarmonicMap.SixSphere.SelfOAMean
public import HarmonicMap.SixSphere.SelfFIThree
public import HarmonicMap.Defs.SelfHR
public import HarmonicMap.Defs.SelfMO
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.DegreeSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two diagonal estimates in the singular frame

III.7D.3 of `main.tex`. Identify the six entries of
the actual mean and cubic source in (FL3) before using the
common residual to control their pairing.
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

private theorem oa_frame_variance {n V s p : ℝ} (hs : 0 < s) (hn : n = 7 * V / s)
    (hV : V = 7 * (75 * Real.pi / 256) ^ 2 / 6 * (6.85 * p / 52) ^ 2) :
    s * n ≤ 7 * 0.01716 * p ^ 2 := by
  obtain ⟨hl, hu⟩ := self_radial_reference_bounds
  have h := pow_le_pow_left₀ (by linarith only [hl]) hu.le 2
  rw [hn, mul_div_cancel₀ _ hs.ne', hV]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg p), sq_nonneg p]

/-- The entrywise and parallel estimates for the actual source, also at zero spread. -/
theorem self_oa_frame {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hα : ∀ i, 0 ≤ α i) (hα₂ : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044) :
    let s := firstHarmonicMass u
    let M := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S := (Real.sqrt 6 / (7 * M)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S‖ / 6.85
    let C := selfMOCubic (selfHRSource x s)
    0 ≤ p → p ≤ 1 → ‖S‖ ^ 2 = 6 / (7 * M ^ 2) *
      ((∑ j : Fin 6, (α j.castSucc - m) ^ 2) / 7) →
    (∃ k : ℝ, 8.4 < k ∧ k < 9 ∧
      ∀ i, C i i + k * S i i ∈ Icc (-(0.402 * p ^ 2)) (0.095 * p ^ 2)) ∧
    ∃ K : ℝ, 5.05 ≤ K ∧ K ≤ 12.35 ∧
      (∑ i, C i i * S i i) = -(K * ‖S‖ ^ 2) := by
  intro s M m S p C hp₀ hp' hr
  let ℓ := x (Fin.last 6)
  let v := spread x - (1 - ℓ) ^ 2 / 6
  let a := fun i : Fin 6 => Real.sqrt (x i.castSucc)
  let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
  have hp : p = 52 * ‖S‖ / 6.85 := rfl
  obtain ⟨hx, h7, -⟩ := frame_facts hF hs
  have hℓ := hx (Fin.last 6)
  have hw₀ : (1 - s) / s ≤ 0.044 := by
    change (sixHarmonics u x).w ≤ _
    linarith only [hw, hv, hℓ]
  obtain ⟨hs', haxis, ha', ha₀, hn⟩ := self_re_frame hs hw₀ hα hα₂ hF.antitone h₆
  obtain ⟨hfull, -, -, h₁, hNN⟩ := degreeMass_sums hu
  have hs₁ : s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hNN j)
  obtain ⟨hd, hd2, -, hd', -⟩ := self_re_spread h7 hl hv'
  have ha (i) : a i ^ 2 = (7 - ℓ) / 6 + δ i := by
    unfold a δ
    rw [Real.sq_sqrt (hx _)]
    ring
  have hV := self_re_scale_p hp hr
  obtain ⟨-, hm', -⟩ := self_re_bounds a δ hd hd2 ha ha₀ hℓ hl hs' hs₁ hp₀ hp' hV hn
  have hS := (self_re_spread_center a δ hd ha).2.1
  have hn' := (self_re_n_bounds hs' hs₁ hp₀ hp' hl hV hn hS).2.1
  obtain ⟨k, hk, hk', he, hd₀⟩ :=
    self_oa_alignment a δ hd hd2 ha (fun i => (ha' i).le) hd' hℓ hl hv' hs.le hs₁ hp₀ hp' hn'
      (oa_frame_variance hs hn hV) (hm'.trans
        (mul_le_mul_of_nonneg_right (by linarith only [hp']) hp₀))
  let D := selfHRSource x s
  have hc (i) : C i i = D i - (∑ j, D j) / 6 := by
    simp only [C, D, selfMOCubic, Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_eq, mul_one]
  have hmean (i) : S i i = 6 / (7 * M * Real.sqrt 6) * Real.sqrt s *
      (a i - (∑ j, a j) / 6) := self_oa_mean haxis i
  have ho (i j : Fin 6) (hij : i ≠ j) : S i j = 0 := by
    simp [S, hij]
  have hn₂ := self_oa_diag S ho
  have hn₃ : (∑ i, (S i i) ^ 2) = (6.85 * p / 52) ^ 2 := by
    rw [hn₂, hp]
    ring
  have he' : (∑ i, (C i i + k * S i i) ^ 2) ≤ (0.44 * p ^ 2) ^ 2 := by
    simp only [hc, hmean]
    exact he
  refine ⟨⟨k, hk, hk', fun i => ?_⟩, ?_⟩
  · rw [hc, hmean]
    exact hd₀ i
  · rw [← hn₂]
    exact self_oa_pair (fun i => C i i) (fun i => S i i) hp₀ hp' hk hk' hn₃ he'

end HarmonicMap
