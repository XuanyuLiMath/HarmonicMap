module

public import HarmonicMap.SixSphere.SelfHBGapLink
public import HarmonicMap.SixSphere.SelfHBProfiles
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# The integral of the adjusted kinetic term

III.5B.4 of `main.tex`. The quotient correction is zero
for the height-even field. For the height-odd field apply (2D.1).
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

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

/-- The derivative adjustment, including its potential, has zero net cost. -/
theorem self_hd_kinetic {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (odd : Bool) (i : ℕ) :
    let c : ℝ := if odd then 1 else -1
    let δ : ℝ := if odd then 0 else 1
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun t k => harmonicProj 5 i (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 i (fun η : 𝕋 => D t η k)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => selfWRBc + 1.14 * s t
    let M := fun t => ∑ k, ‖x t k‖ ^ 2
    let L := fun t => X t - (δ / t) • x t
    let Q := fun t => W t * (∑ k, ‖X t k‖ ^ 2)
    let G := fun t => δ * ((5 * selfWRBc + 7 * 1.14 * s t) * M t)
    let R := fun t => W t * (∑ k, ‖L t k‖ ^ 2)
    let H := fun t => (G t + R t) - Q t
    Integrable H ν ∧ (∫ t, H t ∂ν) = 0 := by
  intro c δ B a r Z q d F D x X ν s W M L Q G R H
  cases odd with
  | true =>
    have hz : H = fun _ => 0 := by
      funext t
      simp [H, G, R, L, δ, Q]
    rw [hz]
    simp
  | false =>
    have hg : G = fun t => (5 * selfWRBc + 7 * 1.14 * s t) * M t := by
      funext t
      simp [G, δ]
    have hr : Integrable Q ν ∧ Integrable (fun t => (5 * selfWRBc + 7 * 1.14 * s t) * M t) ν ∧
        Integrable R ν ∧ (∫ t, Q t ∂ν) =
          (∫ t, (5 * selfWRBc + 7 * 1.14 * s t) * M t ∂ν) + ∫ t, R t ∂ν :=
      self_hb_gap_link hu e f i
    rw [← hg] at hr
    obtain ⟨iq, ig, ir, h⟩ := hr
    refine ⟨(ig.add ir).sub iq, ?_⟩
    unfold H
    have it : Integrable (fun t => G t + R t) ν := ig.add ir
    rw [integral_sub it iq, integral_add ig ir, h, sub_self]

end HarmonicMap
