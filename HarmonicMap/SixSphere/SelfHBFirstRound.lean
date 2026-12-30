module

public import HarmonicMap.SixSphere.SelfHBColumnMatch
public import HarmonicMap.SixSphere.SelfHBFirstMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Matrix energy of angular degree one

III.5E.1 and III.5H.1 of `main.tex`. The even round term in (RE11) is the odd
latitude contribution used with the first-mode estimate in (OC4).
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Match the mass and the full angular and radial energy of the odd linear mode. -/
theorem self_hb_first_round {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let E := fun t => (1 / 2 : ℝ) • (D₀ t + D₀ (-t))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H₀ := fun k ξ => (y k ξ + y k (-ξ)) / 2
    let V := fun k i t => harmonicProj 5 i (fun η : 𝕋 => H₀ k (Z t η))
    let W' := fun k i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt (H₀ k)) (Z t η) a)
    let A := fun k i t => (‖W' k i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V k i t‖ ^ 2) / s t
    let M := fun t => ‖O t‖ ^ 2 / 6
    let R := fun t => (‖E t‖ ^ 2 / 6 + 5 * M t) / s t
    (∀ k, Integrable (A k 1) ν) →
      (∑ k, ∫ t, ‖V k 1 t‖ ^ 2 ∂ν) = (∫ t, M t ∂ν) ∧
      Integrable R ν ∧ (∑ k, ∫ t, A k 1 t ∂ν) = ∫ t, R t ∂ν := by
  intro B a r Z A₀ D₀ O E ν s y H₀ V W' A M R hA
  let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
    (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
  let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
    (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
  let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
  let D := fun t w => (1 / 2 : ℝ) • (d t w - (-1 : ℝ) • d (-t) w)
  let x := fun t k => harmonicProj 5 1 (fun η : 𝕋 => F t η k)
  let X := fun t k => harmonicProj 5 1 (fun η : 𝕋 => D t η k)
  let m := fun t => ∑ k, ‖x t k‖ ^ 2
  let T := fun t => ((∑ k, ‖X t k‖ ^ 2) + sphericalEigenvalue 5 1 * m t) / s t
  have h := self_hb_column_match hu e f false 1 (Or.inr rfl)
  simp only [pow_one, one_mul, Bool.false_eq_true, ite_false] at h
  have hm : (∑ k, ∫ t, ‖V k 1 t‖ ^ 2 ∂ν) = (∫ t, m t ∂ν) := h.1
  have he : Integrable T ν ∧ (∑ k, ∫ t, A k 1 t ∂ν) = ∫ t, T t ∂ν := h.2 hA
  have hh : ∀ᵐ t ∂ν, m t = M t ∧ T t = R t := by
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
    have h₁ : m t = M t ∧ (∑ k, ‖X t k‖ ^ 2) = ‖E t‖ ^ 2 / 6 :=
      self_hb_first_mass hu e f t ⟨by nlinarith, by nlinarith⟩
    refine ⟨h₁.1, ?_⟩
    unfold T R
    rw [h₁.1, h₁.2, show sphericalEigenvalue 5 1 = 5 by norm_num [sphericalEigenvalue]]
  have hr : T =ᵐ[ν] R := hh.mono fun _ h => h.2
  exact ⟨hm.trans (integral_congr_ae (hh.mono fun _ h => h.1)), he.1.congr hr,
    he.2.trans (integral_congr_ae hr)⟩

end HarmonicMap
