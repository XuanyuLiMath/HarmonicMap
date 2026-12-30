module

public import HarmonicMap.SixSphere.SelfLIRows
public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Separating the polynomial mean from the fixed pairing

III.6B.1 and III.6C.2 of `main.tex`. The same two columns act on the
polynomial mean and its residual, with no derivative terms.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem li_integrable (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) (h : ℝ) (S : 𝕄)
    (hs : Sᵀ = S) {F : ℝ → 𝔽} (hf : ContinuousOn F (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => selfLAZeroLow b v (F t) t h S) ν := by
  intro ν
  let H := fun t => -h / 6 * (selfLIHB t * ⟪b, F t⟫ + selfLIHV t * ⟪v, F t⟫) +
    (selfLISB t * ⟪toEuclideanLin S b, F t⟫ + selfLISV t * ⟪toEuclideanLin S v, F t⟫) /
      Real.sqrt 6
  have hw (A B C D E : ℝ) : Continuous (selfLIWeight A B C D E) := by
    unfold selfLIWeight
    fun_prop
  have iH : Integrable H ν := self_pair_integrable a ha (by
    unfold H selfLIHB selfLIHV selfLISB selfLISV
    fun_prop)
  refine iH.congr ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht
  exact (self_li_rows b v (F t) h S hs t ht.le).symm

/-- Subtract the polynomial pairing inside the integral in (EV4). -/
theorem self_li_split (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) (h : ℝ) (S : 𝕄)
    (hs : Sᵀ = S) {F P : ℝ → 𝔽} (hf : ContinuousOn F (Icc (-1) 1))
    (hp : ContinuousOn P (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let L := fun t X => selfLAZeroLow b v X t h S
    (∫ t, L t (F t - P t) ∂ν) = (∫ t, L t (F t) ∂ν) - ∫ t, L t (P t) ∂ν := by
  intro ν L
  have hu (t : ℝ) : L t (F t - P t) = L t (F t) - L t (P t) := by
    simp only [L, selfLAZeroLow, selfLAZeroRow, map_sub, inner_sub_right]
    ring
  have iF : Integrable (fun t => L t (F t)) ν := li_integrable a ha b v h S hs hf
  have iP : Integrable (fun t => L t (P t)) ν := li_integrable a ha b v h S hs hp
  simp_rw [hu]
  rw [integral_sub iF iP]

end HarmonicMap
