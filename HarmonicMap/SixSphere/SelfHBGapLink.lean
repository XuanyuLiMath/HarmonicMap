module

public import HarmonicMap.SixSphere.SelfHBGapModes
public import HarmonicMap.SixSphere.SelfECProfile
import HarmonicMap.Sphere.DirStep

/-!
# The derivative in each odd profile

III.5D.1 of `main.tex`. Use the odd reflection and its even
derivative before taking harmonic projections.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- Every angular component of the odd slice vanishes at height zero. -/
theorem self_hb_equator (q : ℝ → 𝔽 → 𝔽) (i : ℕ) :
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let x := fun t k => harmonicProj 5 i (fun η : 𝕋 => F t η k)
    x 0 = 0 := by
  intro F x
  have hF (w : 𝔽) : F 0 w = 0 := by simp [F]
  funext k
  simp only [x, hF, PiLp.zero_apply, Pi.zero_apply]
  have hz : (fun _ : 𝕋 => (0 : ℝ)) =ᵐ[sphereMeasure 𝔽] ⇑(0 : Lp ℝ 2 (sphereMeasure 𝔽)) :=
    (Lp.coeFn_zero ℝ 2 _).symm
  simpa only [zero_mul, zero_add, zero_smul] using harmonicProj_linear_combo (j := i) 0 0 hz hz

/-- Identity (2D.1) on the original link in any angular degree. -/
theorem self_hb_gap_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : ℕ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - (-1 : ℝ) • d (-t) w)
    let x := fun t k => harmonicProj 5 i (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 i (fun η : 𝕋 => D t η k)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => selfWRBc + 1.14 * s t
    let M := fun t => ∑ k, ‖x t k‖ ^ 2
    let L := fun t => X t - (1 / t) • x t
    let Q := fun t => W t * (∑ k, ‖X t k‖ ^ 2)
    let G := fun t => (5 * selfWRBc + 7 * 1.14 * s t) * M t
    let R := fun t => W t * (∑ k, ‖L t k‖ ^ 2)
    Integrable Q ν ∧ Integrable G ν ∧ Integrable R ν ∧
      (∫ t, Q t ∂ν) = (∫ t, G t ∂ν) + ∫ t, R t ∂ν := by
  intro B a r Z q d F D x X
  obtain ⟨cx, cX, dx⟩ := self_ec_profile hu e f (-1) i
  exact self_hb_gap_modes a (e.norm_eq_one _) cx cX (self_hb_equator q i) dx

end HarmonicMap
