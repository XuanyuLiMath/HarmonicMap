module

public import HarmonicMap.Defs.SelfFinal
import HarmonicMap.SixSphere.SelfFinalCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction to the four edges

III.8.5 of `main.tex`. The inverse costs are attained at some values of the dual variables. At
fixed dual variables the form is affine in `Y` and in `R`, apart from the concave function in (FE2),
and concave in `L` on the two edges in `R`. So it is at least the average of its values at
`Y = ± X V` and at the four points (8.13).
-/

@[expose] public section

namespace HarmonicMap

/-- The form in (8.11) plus `k B₁`, with the inverse costs at fixed dual variables. -/
noncomputable def selfPLinear (p g R L c d c₁ c₂ τ q f N k X₂ W V₂ Y U V e₁ e₂ e₃ : ℝ) : ℝ :=
  let a := selfPA p g R L
  let Z := selfPZ p g R L
  let s := selfPS p g R L
  let T := τ * a
  selfPK p g R L c d c₁ c₂ τ q + 0.0253 * s - (0.000893 + 0.000868 * p) * g +
    selfPI p g R L q f N * X₂ + selfPJ p g R L * V₂ - selfPMinus p g R L * (W - Y) / 2 -
    selfPPlus p g R L * (W + Y) / 2 +
    k * (-0.03394 + 0.545 * ((0.28064 - 0.0365 * p) * p) ^ 2 + 0.0024 * L +
      (0.0241 + 0.0104 * L) * R + (0.35175 + 0.04068 * L) * X₂ + 6.45 * V₂ - 2.58 * Y) -
    (((1.448 * T + 0.187 * g) * e₁ - (Z + 38.72 * T) * e₁ ^ 2) +
      (0.134 * g * e₂ - (18.5 + 38.72 * g) * e₂ ^ 2) +
      (((1.094 + 0.117 * p) * g + 0.148 * p * T) * e₃ - (47.25 + 11.68 * g) * e₃ ^ 2)) -
    (((31.1 + 5.5 * p) * X₂ - 62.5 * Y + (4.4 + 15.2 * p) * W + 26 * V₂ + 0.102 * T -
        0.116 * p ^ 2 * a + 0.008) * U +
      ((-2.3 + 1.1 * p) * X₂ - 12.5 * Y + (2.8 + 3.3 * p) * W + 5 * V₂ + 1.120 * T) * V -
      ((Z + 22.87) * U ^ 2 - 65.32 * (U * V) + (Z + 46.4 + 7.12 * s) * V ^ 2))

/-- The value of an inverse cost at its dual variable. -/
private theorem dual_value {b d : ℝ} (hd : 0 < d) :
    b ^ 2 / (4 * d) = b * (b / (2 * d)) - d * (b / (2 * d)) ^ 2 := by
  field_simp
  ring

/-- The elimination in (8.7) at the dual variables `U` and `s + κ U`. -/
private theorem dual_pair {M D x y κ s U : ℝ} (h : D * κ = 32.66) :
    (x + κ * y) * U - (M - 32.66 * κ) * U ^ 2 + (y * s - D * s ^ 2) =
      x * U + y * (s + κ * U) - (M * U ^ 2 - 65.32 * (U * (s + κ * U)) + D * (s + κ * U) ^ 2) := by
  linear_combination (2 * s * U + κ * U ^ 2) * h

/-- The inverse costs are attained, so (8.11) plus `k B₁` is the linear form at some dual
variables. -/
theorem self_final_attained {p g R L c d c₁ c₂ τ q f N k X V Y : ℝ} (hg : 0 ≤ g)
    (hT : 0 ≤ τ * selfPA p g R L) (hZ : 0 < selfPZ p g R L) (hs : 0.05 ≤ selfPS p g R L) :
    ∃ U W e₁ e₂ e₃ : ℝ, selfPForm p g R L c d c₁ c₂ τ q f N X V Y + k * selfPB p R L X V Y =
      selfPLinear p g R L c d c₁ c₂ τ q f N k (X ^ 2) (X * V) (V ^ 2) Y U W e₁ e₂ e₃ := by
  obtain ⟨hD, hQ⟩ := self_final_schur hZ hs
  have h₁ : 0 < selfPZ p g R L + 38.72 * (τ * selfPA p g R L) := by positivity
  have h₂ : 0 < 18.5 + 38.72 * g := by positivity
  have h₃ : 0 < 47.25 + 11.68 * g := by positivity
  let a := selfPA p g R L
  let D := selfPZ p g R L + 46.4 + 7.12 * selfPS p g R L
  let Q := selfPZ p g R L + 22.87 - 32.66 * (32.66 / D)
  let x := selfPBZero p a (τ * a) X V Y
  let y := selfPBOne p (τ * a) X V Y
  let U := (x + 32.66 / D * y) / (2 * Q)
  refine ⟨U, y / (2 * D) + 32.66 / D * U,
    (1.448 * (τ * a) + 0.187 * g) / (2 * (selfPZ p g R L + 38.72 * (τ * a))),
    0.134 * g / (2 * (18.5 + 38.72 * g)),
    ((1.094 + 0.117 * p) * g + 0.148 * p * (τ * a)) / (2 * (47.25 + 11.68 * g)), ?_⟩
  have hD' : D ≠ 0 := hD.ne'
  have hv : selfPInverse (selfPZ p g R L) (selfPS p g R L) x y =
      x * U + y * (y / (2 * D) + 32.66 / D * U) - ((selfPZ p g R L + 22.87) * U ^ 2 -
        65.32 * (U * (y / (2 * D) + 32.66 / D * U)) + D * (y / (2 * D) + 32.66 / D * U) ^ 2) := by
    have e₁ : selfPInverse (selfPZ p g R L) (selfPS p g R L) x y =
        (x + 32.66 / D * y) ^ 2 / (4 * Q) + y ^ 2 / (4 * D) := rfl
    have e₂ : (x + 32.66 / D * y) ^ 2 / (4 * Q) = (x + 32.66 / D * y) * U - Q * U ^ 2 :=
      dual_value hQ
    have e₃ : y ^ 2 / (4 * D) = y * (y / (2 * D)) - D * (y / (2 * D)) ^ 2 := dual_value hD
    rw [e₁, e₂, e₃]
    exact dual_pair (mul_div_cancel₀ _ hD')
  unfold selfPForm selfPCost selfPScalar selfPB selfPLinear
  dsimp only
  rw [show selfPInverse (selfPZ p g R L) (selfPS p g R L)
    (selfPBZero p (selfPA p g R L) (τ * selfPA p g R L) X V Y)
    (selfPBOne p (τ * selfPA p g R L) X V Y) = _ from hv, dual_value h₁, dual_value h₂,
    dual_value h₃]
  have hx : x = selfPBZero p a (τ * a) X V Y := rfl
  have hy : y = selfPBOne p (τ * a) X V Y := rfl
  have hD₀ : D = selfPZ p g R L + 46.4 + 7.12 * selfPS p g R L := rfl
  have ha : a = selfPA p g R L := rfl
  clear_value U D x y a
  subst hx hy hD₀ ha
  unfold selfPBZero selfPBOne
  ring

/-- At fixed dual variables the form is affine in `Y`. -/
theorem self_final_sign (p g R L c d c₁ c₂ τ q f N k X₂ W V₂ σ U V e₁ e₂ e₃ : ℝ) :
    let F := fun Y => selfPLinear p g R L c d c₁ c₂ τ q f N k X₂ W V₂ Y U V e₁ e₂ e₃
    F (σ * W) = (1 + σ) / 2 * F W + (1 - σ) / 2 * F (-W) := by
  intro F
  unfold F selfPLinear
  ring

/-- At fixed dual variables the form is affine in `R`, apart from the value of the function in
(FE2). -/
theorem self_final_affine (p g R L c d c₁ c₂ τ q f f₀ f₁ N k X₂ W V₂ Y U V e₁ e₂ e₃ ρ : ℝ) :
    selfPLinear p g (ρ * R) L c d c₁ c₂ τ q f N k X₂ W V₂ Y U V e₁ e₂ e₃ =
      (1 - ρ) * selfPLinear p g 0 L c d c₁ c₂ τ q f₀ N k X₂ W V₂ Y U V e₁ e₂ e₃ +
        ρ * selfPLinear p g R L c d c₁ c₂ τ q f₁ N k X₂ W V₂ Y U V e₁ e₂ e₃ +
        (f - ((1 - ρ) * f₀ + ρ * f₁)) * X₂ := by
  simp only [selfPLinear, selfPK, selfPI, selfPJ, selfPMinus, selfPPlus, selfPS, selfPZ, selfPA]
  ring

/-- On the edge `R = r (B - .22 L)` the form at fixed dual variables is above its chord in `L`. The
multiplier is `k₀ + k₁ L`. -/
theorem self_final_concave {p g B L r c d c₁ c₂ τ q f f₀ f₁ N k₀ k₁ X₂ W V₂ Y U V e₁ e₂ e₃ : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hB' : B ≤ 0.954) (hL : 0 ≤ L)
    (hL' : L ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 0.02) (hc : 0 ≤ c₂)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 2) (hk₀ : 0 ≤ k₀) (hk : 0 ≤ k₁) (hk' : k₁ ≤ 1)
    (hX : 0 ≤ X₂) (hX' : X₂ ≤ 1 / 12) (hV : 0 ≤ V₂) (hV' : V₂ ≤ 1 / 168) (hW : 0 ≤ W)
    (hW' : W ≤ 1 / 80) (hf : (1 - L) * f₀ + L * f₁ ≤ f) :
    (1 - L) * selfPLinear p g (r * B) 0 c d c₁ c₂ τ q f₀ N k₀ X₂ W V₂ Y U V e₁ e₂ e₃ +
        L * selfPLinear p g (r * (B - 0.22)) 1 c d c₁ c₂ τ q f₁ N (k₀ + k₁) X₂ W V₂ Y U V e₁ e₂
          e₃ ≤
      selfPLinear p g (r * (B - 0.22 * L)) L c d c₁ c₂ τ q f N (k₀ + k₁ * L) X₂ W V₂ Y U V e₁ e₂
        e₃ := by
  let E := 0.0858 - 0.0104 * (B * k₁ * r) - 0.000312 * (B * r) + 0.08 * d - 0.0176 * (d * r) +
    0.0176 * (c₂ * r) + 0.0035552 * (c₂ * r * p) + 0.002288 * (k₀ * r) + 0.00759 * (k₁ * r) -
    0.04068 * (k₁ * X₂) - 0.0024 * k₁ - 0.00002904 * (r * τ) + 0.000132 * τ - 2.4596 * (r * V₂) +
    0.0049456 * (r * X₂) - 0.05984 * (r * W) - 0.00670846 * r - 0.02248 * X₂ +
    0.000858 * (r * g) + 0.00016302 * (r * p ^ 2) + (0.002288 * (k₁ * r) + 0.00006864 * r) * L
  have hE : 0 ≤ E := by
    have h₁ : B * k₁ * r ≤ 0.954 * 1 * 1 := by gcongr
    have h₂ : B * r ≤ 0.954 * 1 := by gcongr
    have h₃ : d * r ≤ 0.02 * 1 := by gcongr
    have h₄ : k₁ * X₂ ≤ 1 * (1 / 12) := by gcongr
    have h₅ : r * τ ≤ 1 * 2 := by gcongr
    have h₆ : r * V₂ ≤ 1 * (1 / 168) := by gcongr
    have h₇ : r * W ≤ 1 * (1 / 80) := by gcongr
    have h₈ : 0 ≤ 0.08 * d + 0.0176 * (c₂ * r) + 0.0035552 * (c₂ * r * p) + 0.002288 * (k₀ * r) +
        0.00759 * (k₁ * r) + 0.000132 * τ + 0.0049456 * (r * X₂) + 0.000858 * (r * g) +
        0.00016302 * (r * p ^ 2) + (0.002288 * (k₁ * r) + 0.00006864 * r) * L := by positivity
    unfold E
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hk', hr', hX']
  have h₁ := mul_nonneg (mul_nonneg hL (sub_nonneg.mpr hL')) hE
  have h₂ := mul_nonneg (sub_nonneg.mpr hf) hX
  refine sub_nonneg.mp ((add_nonneg h₁ h₂).trans_eq ?_)
  unfold E
  simp only [selfPLinear, selfPK, selfPI, selfPJ, selfPMinus, selfPPlus, selfPS, selfPZ, selfPA]
  ring

end HarmonicMap
