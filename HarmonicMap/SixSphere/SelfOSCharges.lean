module

public import HarmonicMap.SixSphere.SelfOSPositive
public import HarmonicMap.SixSphere.SelfOSPayments
public import HarmonicMap.SixSphere.SelfOSLink
public import HarmonicMap.SixSphere.SelfAKLinkProfiles
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The first harmonic payments in (FI25)

III.5F of `main.tex`. Take the signed (4G.1) terms on the
same matrices as the symmetric comparison. The 0.34
allowance uses the projection from (G18) only once.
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


private theorem os_charges_eq (x y z k b : ℝ) :
    3 * x + k * y + 1.55 * z = 3 * x + (k - b) * y + (b * y + 1.55 * z) := by
  ring

private theorem os_charges_sum {ν : Measure ℝ} {T P H : ℝ → ℝ} {δ B R L b I J X Y Z G : ℝ}
    (hp : Integrable P ν) (hh : Integrable H ν)
    (he : ∀ t, T t = H t + P t) (hn : 0 ≤ (∫ t, H t ∂ν) + 0.34 * b ^ 2)
    (hi : |I| + (∫ t, T t ∂ν) ≤ G)
    (hj : J + 5 * Y ≤ (∫ t, P t ∂ν) + 0.7104 * (R + L) * X + (5 + 4 * δ ^ 2 / B) * Y +
      2.92 * Z + 0.544 * Real.sqrt (R * L) * b ^ 2) :
    |I| + J + 5 * Y ≤ G + 0.7104 * (R + L) * X + (0.34 + 0.544 * Real.sqrt (R * L)) * b ^ 2 +
      (5 + 4 * δ ^ 2 / B) * Y + 2.92 * Z := by
  simp_rw [he] at hi
  rw [integral_add hh hp] at hi
  linarith only [hi, hj, hn]

/-- The original zero-to-one interaction with the signed terms of (4G.1) and (AW2). -/
theorem self_os_charges {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (b v : 𝔽)
    (S₀ : 𝕄) {s₀ w ℓ R' L δ : ℝ}
    (hs : 0 ≤ s₀) (hs' : s₀ ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 0.059) (hl : 0 ≤ ℓ)
    (hr : 0 ≤ R') (hl' : 0 ≤ L) (hd' : δ ^ 2 ≤ 5.4 * R' * L) :
    let p := 52 * ‖S₀‖ / 6.85
    let B' := 4.52 - 2.23 * p ^ 2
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
    let A := fun t => (1 / 2 : ℝ) • (A₀ t + A₀ (-t))
    let J₂ := fun t => 2 * δ * t * ((S t * (selfAKSym (A t))ᵀ).trace +
      (N t * (selfAKSkew (A t))ᵀ).trace)
    let X₁ := fun t => ‖S t‖ ^ 2
    let Y₁ := fun t => ‖selfAKSym (A t) - S₀‖ ^ 2
    let Z₁ := fun t => t ^ 2 * ‖selfAKSkew (A t)‖ ^ 2
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let n₀ := 3 / 16 * ‖b₀‖ ^ 2
    let n₁ := ∑ i : Fin 6, 63 * ‖∫ ξ, (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), a⟫) •
      u ξ ∂μ‖ ^ 2
    let n₂ := degreeMass u 2 - n₀ - n₁
    let W₄ := ∑' i : ℕ, degreeMass u (2 * i + 4)
    let J₀ := 0.507 * s₀ * w + 0.0315 * (s₀ * ℓ) + 3.2 * ‖sphereAverage u‖ ^ 2
    let L₀ := (4.41 - 2.19 * Real.sqrt (w / 0.059) + 2.84 * ℓ) * n₁ +
      (0.55 + 2.41 * ℓ) * n₂ + 0.80 * W₄
    p ≤ 1 → p ^ 2 ≤ 17 * s₀ * w → 0 ≤ n₂ → J₀ + (0.55 + 2.41 * ℓ) * n₀ + L₀ < 0.03460 * s₀ →
    δ ^ 2 ≤ B' →
      Integrable I ν ∧ Integrable P ν ∧ Integrable R ν ∧ Integrable J₁ ν ∧
      Integrable J₂ ν ∧ Integrable X₁ ν ∧ Integrable Y₁ ν ∧ Integrable Z₁ ν ∧
      |∫ t, I t ∂ν| + (∫ t, J₂ t ∂ν) + 5 * (∫ t, Y₁ t ∂ν) ≤
        (∫ t, J₁ t ∂ν) + g * (∫ t, R t ∂ν) + (∫ t, P t ∂ν) +
          selfFOH g * (∫ t, ‖W t‖ ^ 2 ∂ν) + 0.7104 * (R' + L) * (∫ t, X₁ t ∂ν) +
          (0.34 + 0.544 * Real.sqrt (R' * L)) * ‖S₀‖ ^ 2 +
          (5 + 4 * δ ^ 2 / B') * (∫ t, Y₁ t ∂ν) + 2.92 * (∫ t, Z₁ t ∂ν) := by
  intro p B' ι a r Z q₀ d₀ F G A₀ D O E H₀ W x y X Y ν s J M I g H c R₀ K P S N U V B R C J₁
    A J₂ X₁ Y₁ Z₁ b₀ n₀ n₁ n₂ W₄ J₀ L₀ hp hpw h₂ hj hd
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨iI, iP, iR, iJ, -, hi⟩ := self_os_link hu hA b v p
  obtain ⟨ih, hn⟩ := self_os_positive hu e f S₀ hs hs' hw hw' hl hp hpw h₂ hj
  have h₁ := self_ak_link_profiles hu e f (-1)
  have h₀ := self_ak_link_profiles hu e f 1
  simp only [neg_one_smul, ← sub_eq_add_neg] at h₁
  simp only [one_smul] at h₀
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hb : 0 < B' := by
    unfold B'
    linarith only [pow_le_pow_left₀ hp₀ hp 2]
  have hb' : B' ≤ 4.52 := by unfold B'; linarith only [sq_nonneg p]
  obtain ⟨im, ip, ix, iy, iz, hm⟩ := self_os_payments a ha S₀ h₁.1 h₁.2.1 h₀.1 h₀.2.1
    hr hl' hb hb' hd hd'
  refine ⟨iI, iP, iR, iJ, im, ix, iy, iz, os_charges_sum ip ih ?_ hn hi hm⟩
  intro t
  exact os_charges_eq _ _ _ _ _

end HarmonicMap
