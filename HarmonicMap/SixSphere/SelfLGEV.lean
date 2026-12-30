module

public import HarmonicMap.SixSphere.SelfLGTraceRow
public import HarmonicMap.SixSphere.SelfLGSymRow
public import HarmonicMap.SixSphere.SelfLGSkewRow
public import HarmonicMap.SixSphere.SelfLGPair
public import HarmonicMap.SixSphere.SelfLGProfiles
public import HarmonicMap.SixSphere.SelfLFProfiles
public import HarmonicMap.SixSphere.SelfLFFields
public import HarmonicMap.SixSphere.SelfAKProfileMean
public import HarmonicMap.SixSphere.SelfAKMatched
import Mathlib.Tactic.Linarith

/-!
# The unprojected cost of both columns

III.6B.1 and III.6C.1 of `main.tex`. All three estimates in (EV2) are
applied to the linear profiles of the same smooth link. The
constant shifts are fixed by orthogonality to the radius.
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

private theorem lg_weight {w x y z X Y Z L : ℝ} (hw : 1 < w) :
    let u := w / (w - 1)
    let v := 5 * u / (5 * u - 3)
    L = w * x + u * y + v * z → x ≤ X → y ≤ Y → z ≤ Z →
      L ≤ w * X + u * Y + v * Z := by
  intro u v h hx hy hz
  have hu : 1 < u := (one_lt_div (sub_pos.mpr hw)).mpr (by linarith)
  have hv : 0 < v := div_pos (by linarith) (by linarith)
  rw [h]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (by linarith))
    (mul_le_mul_of_nonneg_left hy (by linarith))) (mul_le_mul_of_nonneg_left hz hv.le)

/-- Estimate (EV2), summed with all three weights in (EV1). -/
theorem self_lg_ev {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (w : ℝ) (hw : 1 < w) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let E₁ := fun z => (1 / 2 : ℝ) • (D₁₁ z - D₁₁ (-z))
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let h := fun t => h₀ - selfAKTrace (O t)
    let S := fun t => selfAKSym (O t) - S₀
    let N := fun t => selfAKSkew (O t)
    let h' := fun t => -selfAKTrace (E₁ t)
    let S' := fun t => selfAKSym (E₁ t)
    let N' := fun t => selfAKSkew (E₁ t)
    let H := fun B V t => selfLFTrace B V t (h t) (h' t)
    let T := fun B V t => selfLFSym B V t (S t) (S' t)
    let R := fun B V t => selfLFSkew B V t (N t) (N' t)
    let L := fun t => selfLEPair w (H 1 0 t) (H 0 1 t) (T 1 0 t) (R 1 0 t) (T 0 1 t) (R 0 1 t)
    let s := fun t : ℝ => 1 - t ^ 2
    let B := fun t => 6.3536 + 1.14 * s t
    let E := (∫ t, B t * h' t ^ 2 ∂ν) - 50.2 * (∫ t, h t ^ 2 ∂ν) -
      13.5 * (∫ t, s t * h t ^ 2 ∂ν)
    let I := (∫ t, B t * ‖S' t‖ ^ 2 ∂ν) - 50.2 * (∫ t, ‖S t‖ ^ 2 ∂ν) -
      13.5 * (∫ t, s t * ‖S t‖ ^ 2 ∂ν)
    let J₁ := (∫ t, B t * ‖N' t‖ ^ 2 ∂ν) - 50.2 * (∫ t, ‖N t‖ ^ 2 ∂ν) -
      13.5 * (∫ t, s t * ‖N t‖ ^ 2 ∂ν)
    let wR := w / (w - 1)
    let wN := 5 * wR / (5 * wR - 3)
    let L₀ := w * (8.30 * 1 * E + ∫ t, selfLGTrace (t ^ 2) * h t ^ 2 ∂ν) +
      wR * (8.30 * 0.2 * I + ∫ t, selfLGSym (t ^ 2) * ‖S t‖ ^ 2 ∂ν) +
      wN * (8.30 * 0.12 * J₁ + ∫ t, selfLGSkew (t ^ 2) * ‖N t‖ ^ 2 ∂ν)
    (∫ t, L t ∂ν) ≤ L₀ := by
  intro ι a r Z M₁ D₁₁ O E₁ M₀ m S₀ h₀ ν h S N h' S' N' H T R L s B E I J₁ wR wN L₀
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨hs₀, ht₀, -⟩ := self_ak_matched_scale α
  obtain ⟨hh, hh', hs, hn, hs', hn', he, he'⟩ := self_lf_profiles hu e f h₀ S₀ hs₀ ht₀
  obtain ⟨ce, cd⟩ := self_lg_profiles hu e f h₀ S₀
  obtain ⟨ms, mn, mh⟩ := self_ak_profile_mean hu hA
  have mh' : (∫ t, r t * h t ∂ν) = 0 := by
    have hneg (t : ℝ) : r t * h t = -(r t * (selfAKTrace (O t) - h₀)) := by
      rw [← mul_neg, neg_sub]
    simp_rw [hneg]
    rw [integral_neg, neg_eq_zero]
    exact mh
  obtain ⟨h₁, h₂, h₃, -⟩ := self_lf_fields 1 0 hh hh' hs hn hs' hn' he he'
  obtain ⟨k₁, k₂, k₃, -⟩ := self_lf_fields 0 1 hh hh' hs hn hs' hn' he he'
  have ht := self_lg_trace_row a ha hh hh' (fun t _ => (ce t).1)
    (fun t ht => (cd t ht).1) mh'
  have hs₁ := self_lg_sym_row a ha hs hs' (fun t _ => (ce t).2.1)
    (fun t ht => (cd t ht).2.1) ms h₂ k₂
  have hn₁ := self_lg_skew_row a ha hn hn' (fun t _ => (ce t).2.2)
    (fun t ht => (cd t ht).2.2) mn h₃ k₃
  exact lg_weight hw (self_lg_pair a ha w h₁ k₁ h₂ h₃ k₂ k₃) ht hs₁ hn₁

end HarmonicMap
