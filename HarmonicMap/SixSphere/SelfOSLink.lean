module

public import HarmonicMap.SixSphere.SelfOCFiveLink
public import HarmonicMap.SixSphere.SelfOSIntegral
public import HarmonicMap.SixSphere.SelfOSAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd comparison for the original angular mean

III.5F.1–2 and III.5F.5 of `main.tex`. The projection is performed on
the signed pairing before taking the absolute value. The two
matrix charges cancel. This leaves the trace term, the
remainder in (OC4), and the odd average.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem os_link_sum {I A D T G R H W q n g h d : ℝ}
    (hi : |I| ≤ q * A + n * D + H + d * W)
    (ht : q * A + n * D + T ≤ G + g * R)
    (hd : d ≤ h) (hw : 0 ≤ W) :
    |I| + T ≤ G + g * R + H + h * W := by
  linarith only [hi, ht, mul_le_mul_of_nonneg_right hd hw]

/-- The odd mean and first harmonic after (OC5), (OH1) and the derivative shifts. -/
theorem self_os_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (b v : 𝔽)
    (p : ℝ) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let q₀ := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d₀ := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q₀ t w + (-1 : ℝ) • q₀ (-t) w)
    let G := fun t w => (1 / 2 : ℝ) • (d₀ t w - (-1 : ℝ) • d₀ (-t) w)
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let E := fun t => (1 / 2 : ℝ) • (D t + D (-t))
    let H₀ := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let W := fun t => WithLp.toLp 2 (fun i => (H₀ t i - H₀ (-t) i) / 2)
    let x := fun t k => harmonicProj 5 0 (fun η : 𝕋 => F t η k)
    let y := fun t k => harmonicProj 5 1 (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 0 (fun η : 𝕋 => G t η k)
    let Y := fun t k => harmonicProj 5 1 (fun η : 𝕋 => G t η k)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := fun t => (51.8925 * r t - 4.7175 * r t ^ 3) • b +
      ((-298.03125) * r t + 27.09375 * r t ^ 3) • v
    let I := fun t => selfPairRaw 0 t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x t) (y t) (X t) (Y t)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let H := fun t => selfAKTrace (O t)
    let c := 7 * (∫ t, t * H t ∂ν)
    let R₀ := fun t => H t - c * t
    let K := fun t => selfAKTrace (E t) - s t * dslope H 0 t
    let P := fun t => (6.3536 + 1.14 * s t) * K t ^ 2 + 0.60 * g * (K t ^ 2 / s t) +
      (selfOHW (r t) - 1 + 2.68 * g) * H t ^ 2 - 24.5 * R₀ t ^ 2 - 2.26 * c ^ 2 * t ^ 2
    let S := fun t => selfAKSym (O t)
    let N := fun t => selfAKSkew (O t)
    let U := fun t => selfAKSym (E t)
    let V := fun t => selfAKSkew (E t)
    let B := fun t => selfWRBc + 1.14 * s t
    let R := fun t => (0.83 + 1.375 * t ^ 2 / s t) * (‖S t‖ ^ 2 + ‖N t‖ ^ 2) +
      0.60 / s t * (‖U t - (s t / t) • S t‖ ^ 2 + ‖V t - (s t / t) • N t‖ ^ 2)
    let C := -0.734 + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2
    let J₁ := fun t => B t * ‖U t - selfAKShift t • S t‖ ^ 2 +
      B t * ‖V t - selfAKShift t • N t‖ ^ 2 +
      selfAKOddBound p (S t) (N t) 0 t + (C - 1.30 * r t) * ‖S t‖ ^ 2 - 0.734 * ‖N t‖ ^ 2
    let T := fun t => 3 * ‖U t - (1 / t) • S t‖ ^ 2 +
      (selfOSPotential (r t) + (5.64 - 6.70 * p) * r t + C) * ‖S t‖ ^ 2 + 1.55 * ‖N t‖ ^ 2
    Integrable I ν ∧ Integrable P ν ∧ Integrable R ν ∧ Integrable J₁ ν ∧ Integrable T ν ∧
      |∫ t, I t ∂ν| + (∫ t, T t ∂ν) ≤ (∫ t, J₁ t ∂ν) + g * (∫ t, R t ∂ν) +
        (∫ t, P t ∂ν) + selfFOH g * (∫ t, ‖W t‖ ^ 2 ∂ν) := by
  intro ι a r Z q₀ d₀ F G A₀ D O E H₀ W x y X Y ν s J M I g H c R₀ K P S N U V B R C J₁ T
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B', hB, hb, -⟩ := self_angular_frame e
  have hm := self_ak_link_matrix hu B' a hb ha (fun i => f i.castSucc)
  rw [show ⇑B' = ι from funext hB] at hm
  obtain ⟨ca, cd, da⟩ := hm
  obtain ⟨co, ce, ho, dO⟩ := self_wd_meridian ca cd da
  have hg : 0 ≤ g := by unfold g; positivity
  have hq : 0 < 0.014 + 0.009 * g := by positivity
  obtain ⟨iI, -, -, iP, hi⟩ := self_oc_five_link hu hA b v hq (by norm_num : (0 : ℝ) < 0.030)
  obtain ⟨iR, iG, iT, ht⟩ := self_os_integral a ha co ce ho dO p hg
  have hw : 0 ≤ ∫ t, ‖W t‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  exact ⟨iI, iP, iR, iG, iT, os_link_sum hi ht (self_os_average hg) hw⟩

end HarmonicMap
