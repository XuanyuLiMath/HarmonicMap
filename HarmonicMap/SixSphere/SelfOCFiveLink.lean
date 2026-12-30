module

public import HarmonicMap.SixSphere.SelfOCFiveIntegral
public import HarmonicMap.SixSphere.SelfOCFiveMean
public import HarmonicMap.SixSphere.SelfOCFiveLinear
public import HarmonicMap.SixSphere.SelfECProfile
public import HarmonicMap.SixSphere.SelfFOMoments
public import HarmonicMap.SixSphere.SelfAKLinkMatrix
public import HarmonicMap.SixSphere.SelfAngularFrame
public import HarmonicMap.SixSphere.SelfWDMeridian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The odd zero-to-one comparison on a smooth link

III.5E.2 of `main.tex`. Use the same two frames as in (FO3).
The symmetric and skew rows are left in the form needed for (5F.2).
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

/-- Estimate (5E.2) after applying (OH1), with the original signed derivative pairing. -/
theorem self_oc_five_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (b v : 𝔽)
    {q n : ℝ} (hq : 0 < q) (hn : 0 < n) :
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
    let h := 0.018 + 0.013 * min g 3
    let d := g / 4 * (1 / q + max (1 / h) (1 / n))
    let A := fun t => 5 / 36 * (‖selfOCFiveSB t (r t) (O t) (E t)‖ ^ 2 / 20 +
      ‖selfOCFiveSV t (r t) (O t) (E t)‖ ^ 2 / 280)
    let B := fun t => 1 / 12 * (‖selfOCFiveNB t (r t) (O t) (E t)‖ ^ 2 / 20 +
      ‖selfOCFiveNV t (r t) (O t) (E t)‖ ^ 2 / 280)
    let H := fun t => selfAKTrace (O t)
    let c := 7 * (∫ t, t * H t ∂ν)
    let R := fun t => H t - c * t
    let K := fun t => selfAKTrace (E t) - s t * dslope H 0 t
    let T := fun t => (6.3536 + 1.14 * s t) * K t ^ 2 + 0.60 * g * (K t ^ 2 / s t) +
      (selfOHW (r t) - 1 + 2.68 * g) * H t ^ 2 - 24.5 * R t ^ 2 - 2.26 * c ^ 2 * t ^ 2
    Integrable I ν ∧ Integrable A ν ∧ Integrable B ν ∧ Integrable T ν ∧
      |∫ t, I t ∂ν| ≤ q * (∫ t, A t ∂ν) + n * (∫ t, B t ∂ν) +
        (∫ t, T t ∂ν) + d * (∫ t, ‖W t‖ ^ 2 ∂ν) := by
  intro ι a r Z q₀ d₀ F G A₀ D O E H₀ W x y X Y ν s J M I g h d A B H c R K T
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B', hB, hb, -⟩ := self_angular_frame e
  have hm := self_ak_link_matrix hu B' a hb ha (fun i => f i.castSucc)
  rw [show ⇑B' = ι from funext hB] at hm
  obtain ⟨ca, cd, da⟩ := hm
  obtain ⟨co, ce, -, dO⟩ := self_wd_meridian ca cd da
  have ho (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : O (-t) = -O t := by
    unfold O
    rw [neg_neg, ← smul_neg, neg_sub]
  obtain ⟨cx, cX, dx⟩ := self_ec_profile hu e f (-1) 0
  obtain ⟨cy, cY, dy⟩ := self_ec_profile hu e f (-1) 1
  obtain ⟨cw, hw, -⟩ := self_fo_moments hu hA
  exact self_oc_five_integral a ha b v cx cy cX cY dx dy co ce ho dO cw hw
    (self_oc_five_mean hu e f) (self_oc_five_linear hu e f) hq hn

end HarmonicMap
