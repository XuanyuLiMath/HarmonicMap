module

public import HarmonicMap.SixSphere.SelfOCInteraction
public import HarmonicMap.SixSphere.SelfOCField
public import HarmonicMap.SixSphere.SelfFOMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The odd smooth-link pairing from zero to two

III.5D.3 of `main.tex`. The angular moments and the odd
quadratic come from the same frame and reflected displacement.
-/

open MeasureTheory Set
open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => Metric.sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓔" => PiLp 2 (fun _ : Fin 6 => (sphericalHarmonic 5 2 : Type))
local notation "𝓗" => (sphericalHarmonic 5 2 : Type)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The cost of the last two odd pairings of (LI) before adding (FO3). -/
theorem self_oc_two_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (K : 𝕄) (hs : Kᵀ = K) (ht : K.trace = 0)
    {p : ℝ} (hk : ‖K‖ ≤ 7.114 * p)
    {L : 𝔽 →ₗᵢ[ℝ] 𝓔} (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5) :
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
    let x := fun t k => harmonicProj 5 2 (fun η : 𝕋 => F t η k)
    let X := fun t k => harmonicProj 5 2 (fun η : 𝕋 => D t η k)
    let y := fun t => WithLp.toLp 2 (fun k : Fin 6 => (⟨x t k, harmonicProj_mem 5 2 _⟩ : 𝓗))
    let Y := fun t => WithLp.toLp 2 (fun k : Fin 6 => (⟨X t k, harmonicProj_mem 5 2 _⟩ : 𝓗))
    let G := fun t => degreePart 5 2 (F t)
    let H := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let W := fun t => WithLp.toLp 2 (fun i => (H t i - H (-t) i) / 2)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let B₀ := fun t => 6.3536 + 1.14 * s t
    let V := fun t => 30.15375 * s t - 3.2385 * s t ^ 2 - 0.14025 * s t ^ 3
    let A := fun t => ∫ η : 𝕋, selfAKTheta K η * ⟪W t, G t η⟫ ∂σ
    let U := fun t => L.toContinuousLinearMap.adjoint (y t)
    let I := fun t => 2 * r t * A t - Real.sqrt 5 / 3 * V t * ⟪W t, U t⟫
    Integrable I ν ∧
      -(3.26 + 5.76 * p ^ 2) * (∫ t, s t * ‖W t‖ ^ 2 ∂ν) -
        1.4 * (∫ t, ‖U t‖ ^ 2 ∂ν) - 5.6 * (∫ t, ‖y t‖ ^ 2 ∂ν) ≤
        (∫ t, I t ∂ν) + (∫ t, B₀ t * ‖Y t - dslope y 0 t‖ ^ 2 ∂ν) := by
  intro B a r Z q d F D x X y Y G H W ν s B₀ V A U I
  obtain ⟨hc, hx, ep, dp⟩ := self_oc_field hu e f
  obtain ⟨hf, h₀, -⟩ := self_fo_moments hu hA
  have hg : ∀ t i, ⇑(↑(y t i) : 𝓛) =ᵐ[σ] fun η => G t η i := fun _ _ => Filter.EventuallyEq.rfl
  exact self_oc_interaction a (e.norm_eq_one _) hf hc hx ep dp K hs ht hk hl hg h₀

end HarmonicMap
