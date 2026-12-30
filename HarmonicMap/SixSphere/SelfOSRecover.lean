module

public import HarmonicMap.SixSphere.SelfOSRecoverPoint
public import HarmonicMap.SixSphere.SelfOSRecoverSum
public import HarmonicMap.SixSphere.SelfOHRelease
public import HarmonicMap.SixSphere.SelfOSRegular
public import HarmonicMap.SixSphere.SelfOCFivePrices
public import HarmonicMap.SixSphere.SelfAKOddComplete
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The trace and the full first odd matrix

III.5F.1–2 of `main.tex`. Return the two costs of the odd
comparisons to (AK1), the trace in (WR4), and the
spherical terms. Include the complete (AW2) weight on S.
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

/-- The odd symmetric and trace payments with the exact remaining weights on the link. -/
theorem self_os_recover {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) {l g y h : ℝ}
    (hl : l ≤ 0.10) (hy : 0 ≤ y) (hh : h ≤ 1 + 0.60 * g) :
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * (75 * Real.pi / 256))) •
      diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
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
    let s := fun t : ℝ => 1 - t ^ 2
    let H := fun t => selfAKTrace (O t)
    let c := 7 * (∫ t, t * H t ∂ν)
    let R₀ := fun t => H t - c * t
    let K := fun t => selfAKTrace (E t) - s t * dslope H 0 t
    let P₀ := fun t => (6.3536 + 1.14 * s t) * K t ^ 2 +
      (selfOHW (r t) - 1) * H t ^ 2 - 24.5 * R₀ t ^ 2 - 2.26 * c ^ 2 * t ^ 2
    let S := fun t => selfAKSym (O t)
    let N := fun t => selfAKSkew (O t)
    let U := fun t => selfAKSym (E t)
    let V := fun t => selfAKSkew (E t)
    let B := fun t => selfWRBc + 1.14 * s t
    let C := -0.734 + 0.666 * p ^ 2 + 0.1776 + 1.0212 * p ^ 2
    let J₁ := fun t => B t * ‖U t - selfAKShift t • S t‖ ^ 2 +
      B t * ‖V t - selfAKShift t • N t‖ ^ 2 +
      selfAKOddBound p (S t) (N t) 0 t + (C - 1.30 * r t) * ‖S t‖ ^ 2 - 0.734 * ‖N t‖ ^ 2
    let X₁ := fun t => ‖S t‖ ^ 2
    let M₁ := fun t => ‖O t‖ ^ 2 / 6
    let T₁ := fun t => (‖E t‖ ^ 2 / 6 + 5 * M₁ t) / s t
    let G := fun t => B t * ‖U t - selfAKShift t • S t‖ ^ 2 +
      B t * ‖V t - selfAKShift t • N t‖ ^ 2 + B t * selfAKTrace (E t) ^ 2 +
      selfAKOddBound p (S t) (N t) (H t) t
    let W := fun t => (7.90 * p ^ 2 - 1.6 * t ^ 2) * H t ^ 2 - 24.5 * R₀ t ^ 2
    let A := fun t => 1.30 * r t * ‖S t‖ ^ 2
    let δ := 0.05 + 0.19 * p ^ 2
    p < 1 → Integrable G ν ∧ Integrable W ν ∧ Integrable A ν ∧
      (∫ t, J₁ t ∂ν) + (∫ t, P₀ t ∂ν) + g * ((∫ t, T₁ t ∂ν) - 5.72 * (∫ t, M₁ t ∂ν)) +
        0.7104 * y * (∫ t, X₁ t ∂ν) + (∫ t, A t ∂ν) ≤
        (∫ t, G t ∂ν) + ((∫ t, W t ∂ν) - (0.32 + 0.65 * l) * c ^ 2) +
          g * ((∫ t, T₁ t ∂ν) - 5.12 * (∫ t, M₁ t ∂ν)) +
          (8.88 * (δ + 0.08 * y) - h) * (∫ t, M₁ t ∂ν) := by
  intro m S₀ p ι a r Z A₀ D O E ν s H c R₀ K P₀ S N U V B C J₁ X₁ M₁ T₁ G W A δ hp
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  obtain ⟨B', hB, hb, -⟩ := self_angular_frame e
  have hm := self_ak_link_matrix hu B' a hb ha (fun i => f i.castSucc)
  rw [show ⇑B' = ι from funext hB] at hm
  obtain ⟨ca, cd, da⟩ := hm
  obtain ⟨co, ce, h₀, dO⟩ := self_wd_meridian ca cd da
  have ho (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : O (-t) = -O t := by
    unfold O
    rw [neg_neg, ← smul_neg, neg_sub]
  obtain ⟨-, -, -, -, ch, ce'⟩ := self_oc_five_continuous co ce
  obtain ⟨L₁, _, L, hL₁, -, hL⟩ := self_ak_frame_maps
  have cs : ContinuousOn S (Icc (-1) 1) := by
    unfold S
    rw [← hL₁]
    exact L₁.continuous.comp_continuousOn co
  have he : ∀ t ∈ Icc (-1) 1, H (-t) = -H t := by
    intro t ht
    unfold H
    rw [← hL, ho t ht, map_neg]
  have dh (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt H (selfAKTrace (E t) / (1 - t ^ 2)) t := by
    have hl := L.hasFDerivAt.comp_hasDerivAt t (dO t ht)
    unfold H
    rw [← hL]
    have hm : L ((1 - t ^ 2)⁻¹ • E t) = L (E t) / (1 - t ^ 2) := by
      rw [L.map_smul, smul_eq_mul, div_eq_inv_mul]
    exact hl.congr_deriv hm
  obtain ⟨-, ia, iw, hw⟩ := self_oh_release a ha ch ce' he dh p l hl
  rw [add_sub_assoc] at hw
  have ig : Integrable G ν := (self_ak_odd_complete hu e f α hp).1
  have ij : Integrable J₁ ν := (self_os_regular a ha co ce h₀ dO p).2.1
  have ix : Integrable X₁ ν := self_pair_integrable a ha (cs.norm.pow 2)
  have ih : Integrable (fun t => H t ^ 2) ν := self_pair_integrable a ha (ch.pow 2)
  have im : Integrable M₁ ν := self_pair_integrable a ha ((co.norm.pow 2).div_const _)
  have cr : Continuous r := by unfold r; fun_prop
  have iu : Integrable A ν := self_pair_integrable a ha (by unfold A; fun_prop)
  refine ⟨ig, iw, iu, self_os_recover_sum ij ia ix ih iu ig im hw ?_⟩
  exact fun t => self_os_recover_point (O t) (E t) t p hy hh

end HarmonicMap
