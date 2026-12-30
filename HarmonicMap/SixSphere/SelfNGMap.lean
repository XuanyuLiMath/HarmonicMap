module

public import HarmonicMap.Defs.SelfMQ
public import HarmonicMap.SixSphere.SelfNBAdd
import Mathlib.Tactic.Abel

/-!
# Linear images of the minimizing quadratic

III.7B.4–5 of `main.tex`. The three retained coefficients commute with
each column map. In the lowering column the two contributions to the
shift therefore separate before evaluation at a height.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The minimizing quadratic commutes with a continuous linear map of the source. -/
theorem self_ng_map {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (a : 𝔼) (ha : ‖a‖ = 1) {x : ℝ → E}
    (hx : ContinuousOn x (Icc (-1) 1)) (L : E →L[ℝ] F) (A P Z D t : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfLRStar ν A P Z D (fun r => L (x r)) t = L (selfLRStar ν A P Z D x t) := by
  intro ν
  obtain ⟨hc, -, -⟩ := self_nb_map a ha hx L
  simp only [ν, selfLRStar, selfLRPoly, selfLRTwo, selfLRZero, selfLRFour, hc, map_smul,
    map_sub, map_add]

/-- Split the lowering shift into the direct and matrix contributions in (FI13). -/
theorem self_ng_add (a : 𝔼) (ha : ‖a‖ = 1) {x y : ℝ → 𝔽}
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (L : 𝔽 →L[ℝ] 𝔽) (A P Z D t : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfLRStar ν A P Z D (fun r => x r + L (y r)) t =
      selfLRStar ν A P Z D x t + L (selfLRStar ν A P Z D y t) := by
  intro ν
  obtain ⟨hc, -, -⟩ := self_nb_add a ha hx hy L
  simp only [ν, selfLRStar, selfLRPoly, selfLRTwo, selfLRZero, selfLRFour, hc, map_smul,
    map_sub, map_add, smul_add, smul_sub]
  abel

/-- The weighted derivative of the minimizing quadratic commutes with the column map. -/
theorem self_ng_deriv_map {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (a : 𝔼) (ha : ‖a‖ = 1) {x : ℝ → E}
    (hx : ContinuousOn x (Icc (-1) 1)) (L : E →L[ℝ] F) (A P Z D t : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMQDeriv ν A P Z D (fun r => L (x r)) t = L (selfMQDeriv ν A P Z D x t) := by
  intro ν
  obtain ⟨hc, -, -⟩ := self_nb_map a ha hx L
  simp only [ν, selfMQDeriv, selfLRTwo, selfLRZero, selfLRFour, hc, map_smul,
    map_sub, map_add]

/-- The lowering shift's weighted derivative splits into the same two contributions. -/
theorem self_ng_deriv_add (a : 𝔼) (ha : ‖a‖ = 1) {x y : ℝ → 𝔽}
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (L : 𝔽 →L[ℝ] 𝔽) (A P Z D t : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfMQDeriv ν A P Z D (fun r => x r + L (y r)) t =
      selfMQDeriv ν A P Z D x t + L (selfMQDeriv ν A P Z D y t) := by
  intro ν
  obtain ⟨hc, -, -⟩ := self_nb_add a ha hx hy L
  simp only [ν, selfMQDeriv, selfLRTwo, selfLRZero, selfLRFour, hc, map_smul,
    map_sub, map_add, smul_add, smul_sub]
  abel

end HarmonicMap
