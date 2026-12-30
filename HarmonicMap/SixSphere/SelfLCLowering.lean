module

public import HarmonicMap.Defs.SelfLB
public import HarmonicMap.Defs.ConformalField
import HarmonicMap.SixSphere.SelfHDMeanData
import HarmonicMap.SixSphere.SelfHDOriginal
import HarmonicMap.SixSphere.SelfLBMean
import Mathlib.Tactic.Ring

/-!
# Lowering fields in the even comparison

III.6A.1 and III.6A.5 of `main.tex`, (EV9). Identify the two normalized
linear harmonics of the quadratic mode and its meridional derivative
in the moment coordinates of (SC3).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem lc_lowering_difference {x y : 𝕋 → 𝔽} (hx : Continuous x) (hy : Continuous y) :
    let G := fun p : 𝕋 → 𝔽 => ∫ η : 𝕋, ⟪(η : 𝔽), p η⟫ • (η : 𝔽) ∂σ
    G (fun η => (1 / 2 : ℝ) • (x η - (1 : ℝ) • y η)) =
      (1 / 2 : ℝ) • (G x - G y) := by
  intro G
  have hi {p : 𝕋 → 𝔽} (hp : Continuous p) :
      Integrable (fun η : 𝕋 => (⟪(η : 𝔽), p η⟫ : ℝ) • (η : 𝔽)) σ :=
    integrable_sphere_of_continuous 5 _
      ((continuous_subtype_val.inner (𝕜 := ℝ) hp).smul continuous_subtype_val)
  unfold G
  rw [← integral_sub (hi hx) (hi hy), ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [one_smul, real_inner_smul_right, inner_sub_right, ← smul_smul, sub_smul]

/-- Both lowering fields agree with the normalized linear tests of the actual moments. -/
theorem self_lc_lowering {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let s := fun t : ℝ => 1 - t ^ 2
    let Z := fun t (w : 𝔽) => B (Real.sqrt (s t) • w) + t • a
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let G := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (u (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let N := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let H := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (conformalField u a (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let X := fun t => WithLp.toLp 2 (fun i => (N t i - N (-t) i) / 2)
    let C := fun t => (1 / 2 : ℝ) • (G t + G (-t))
    let I := fun t => (1 / 2 : ℝ) • (H t - H (-t))
    let Y := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • C t - F t)
    let D := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • I t - X t)
    let q := fun t w => J (u (Z t w)) - w
    let d := fun t w => J (conformalField u a (Z t w))
    let U := fun t w => (1 / 2 : ℝ) • (q t w + (1 : ℝ) • q (-t) w)
    let U' := fun t w => (1 / 2 : ℝ) • (d t w - (1 : ℝ) • d (-t) w)
    let x := fun t k => harmonicProj 5 2 (fun η : 𝕋 => U t η k)
    let x' := fun t k => harmonicProj 5 2 (fun η : 𝕋 => U' t η k)
    ∀ t ∈ Icc (-1 : ℝ) 1,
      selfLBLower (x t) = Real.sqrt 6 • selfLALinear (Y t) ∧
      selfLBLower (x' t) = Real.sqrt 6 • selfLALinear (D t) := by
  intro B a s Z J V G N H F X C I Y D q d U U' x x' t ht
  obtain ⟨h₁, h₂, h₃⟩ := (self_hd_mean_data hu e f 1 0).2.2 t ht
  have hF : (∫ η : 𝕋, U t η ∂σ) = F t := by
    refine h₁.trans ?_
    rw [one_smul]
    ext i
    change 1 / 2 * (V t i + V (-t) i) = (V t i + V (-t) i) / 2
    ring
  have hX : (∫ η : 𝕋, U' t η ∂σ) = X t := by
    refine h₂.trans ?_
    rw [one_smul]
    ext i
    change 1 / 2 * (N t i - N (-t) i) = (N t i - N (-t) i) / 2
    ring
  have hC : (∫ η : 𝕋, ⟪(η : 𝔽), U t η⟫ • (η : 𝔽) ∂σ) = C t := by
    refine h₃.trans ?_
    rw [one_smul]
  have hd (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : Continuous fun η : 𝕋 => d z η :=
    (self_hd_original hu e f z hz).2.1
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hI : (∫ η : 𝕋, ⟪(η : 𝔽), U' t η⟫ • (η : 𝔽) ∂σ) = I t :=
    lc_lowering_difference (hd t ht) (hd (-t) hn)
  obtain ⟨hu₀, cu'⟩ := self_hd_continuous hu e f 1 t ht
  have hu₁ := self_lb_mean (U t) (continuous_sphere_restrict hu₀.continuousOn)
  have hu₂ := self_lb_mean (U' t) cu'
  dsimp only at hu₁ hu₂
  rw [hC, hF] at hu₁
  rw [hI, hX] at hu₂
  exact ⟨hu₁, hu₂⟩

end HarmonicMap
