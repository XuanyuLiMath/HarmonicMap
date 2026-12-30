module

public import HarmonicMap.SixSphere.SelfOSProjection
public import HarmonicMap.SixSphere.SelfOSBudget
public import HarmonicMap.SixSphere.SelfOSSymmetricMatrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The symmetric comparison on the smooth link

III.5F.3–4 of `main.tex`. Use the global quadratic bound
(G18) with exactly the same first odd matrix as in (5E.2).
The mixed payment B*x/4 has already been subtracted.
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

/-- The symmetric estimate (5F.3) with the 0.34 allowance from (FI25). -/
theorem self_os_positive {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (S₀ : 𝕄) {s v ℓ : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 0.059) (hl : 0 ≤ ℓ) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let E := fun t => (1 / 2 : ℝ) • (D t + D (-t))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let S := fun t => selfAKSym (O t)
    let U := fun t => selfAKSym (E t)
    let p := 52 * ‖S₀‖ / 6.85
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let n₀ := 3 / 16 * ‖b‖ ^ 2
    let n₁ := ∑ i : Fin 6, 63 * ‖∫ ξ, (⟪(ξ : 𝔼), e i.castSucc⟫ * ⟪(ξ : 𝔼), a⟫) •
      u ξ ∂μ‖ ^ 2
    let n₂ := degreeMass u 2 - n₀ - n₁
    let W₄ := ∑' i : ℕ, degreeMass u (2 * i + 4)
    let J := 0.507 * s * v + 0.0315 * (s * ℓ) + 3.2 * ‖sphereAverage u‖ ^ 2
    let L := (4.41 - 2.19 * Real.sqrt (v / 0.059) + 2.84 * ℓ) * n₁ +
      (0.55 + 2.41 * ℓ) * n₂ + 0.80 * W₄
    let B := 4.52 - 2.23 * p ^ 2
    let C := 5.64 - 6.70 * p
    let c := -0.734 + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2
    let V := fun t => selfOSPotential (r t) + C * r t + c - B * (t ^ 2 / 4)
    let H := fun t => 3 * ‖U t - (1 / t) • S t‖ ^ 2 + V t * ‖S t‖ ^ 2
    p ≤ 1 → p ^ 2 ≤ 17 * s * v → 0 ≤ n₂ → J + (0.55 + 2.41 * ℓ) * n₀ + L < 0.03460 * s →
      Integrable H ν ∧ 0 ≤ (∫ t, H t ∂ν) + 0.34 * ‖S₀‖ ^ 2 := by
  intro ι a r Z A₀ D O E ν S U p b n₀ n₁ n₂ W₄ J L B C c V H hp' hpv h₂ hj
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B', hB, hb, -⟩ := self_angular_frame e
  have hm := self_ak_link_matrix hu B' a hb ha (fun i => f i.castSucc)
  rw [show ⇑B' = ι from funext hB] at hm
  obtain ⟨ca, cd, da⟩ := hm
  obtain ⟨co, ce, -, dO⟩ := self_wd_meridian ca cd da
  have ho (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : O (-t) = -O t := by
    unfold O
    rw [neg_neg, ← smul_neg, neg_sub]
  have hp : 0 ≤ p := by unfold p; positivity
  obtain ⟨iH, hH⟩ := self_os_symmetric_matrix a ha co ce ho dO hp hp'
  obtain ⟨hX, hY⟩ := self_os_projection hu e f
  have h₀ : 0 ≤ n₀ := by unfold n₀; positivity
  have h₁ : 0 ≤ n₁ := Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sq_nonneg _)
  have h := self_os_budget hp hp' hpv hv hv' hs hs' hl h₀ h₁ h₂
    (integral_nonneg fun _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by norm_num) (sq_nonneg _))
    hX hY (m := ‖sphereAverage u‖) (b := ‖S₀‖) hj rfl
  refine ⟨iH, hH.trans ?_⟩
  rw [add_assoc]
  exact add_le_add le_rfl h

end HarmonicMap
