module

public import HarmonicMap.SixSphere.SelfMOMode
public import HarmonicMap.SixSphere.SelfMOJoin
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Orthogonal decomposition of the full radial block

III.6B.4 of `main.tex`. Split all three projections of the shifted matrix and
the cubic term of the centered matrix before completing any squares.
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
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The shifted mass and each of the three projected norms split orthogonally. -/
theorem self_mo_squared (a : 𝔼) (ha : ‖a‖ = 1)
    {h : ℝ → ℝ} {S N A : ℝ → 𝕄} (hh : ContinuousOn h (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (hS : ∀ z, (S z)ᵀ = S z) (hz : ∀ z, (S z).trace = 0) (hN : ∀ z, (N z)ᵀ = -N z) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∀ᵐ t ∂ν, A t = selfMOJoin (h t) (S t) (N t)) →
      (∫ z, ‖A z‖ ^ 2 ∂ν) =
        (∫ z, h z ^ 2 ∂ν) + (∫ z, ‖S z‖ ^ 2 ∂ν) + (∫ z, ‖N z‖ ^ 2 ∂ν) ∧
      ∀ F : ℝ → ℝ, Continuous F → ‖selfMOMode ν F A‖ ^ 2 =
        (∫ z, F z * h z ∂ν) ^ 2 + ‖selfMOMode ν F S‖ ^ 2 + ‖selfMOMode ν F N‖ ^ 2 := by
  intro ν he
  constructor
  · have ih : Integrable (fun z => h z ^ 2) ν := self_pair_integrable a ha (hh.pow 2)
    have iS : Integrable (fun z => ‖S z‖ ^ 2) ν := self_pair_integrable a ha (hs.norm.pow 2)
    have in' : Integrable (fun z => ‖N z‖ ^ 2) ν := self_pair_integrable a ha (hn.norm.pow 2)
    have ix : Integrable (fun t => h t ^ 2 + ‖S t‖ ^ 2) ν := ih.add iS
    rw [← integral_add ih iS, ← integral_add ix in']
    refine integral_congr_ae ?_
    filter_upwards [he] with z hz'
    rw [hz', self_mo_join _ _ _ (hS z) (hz z) (hN z)]
  · intro F hf
    obtain ⟨s, z, n, e⟩ := self_mo_mode a ha hh hs hn hS hz hN hf he
    rw [e, self_mo_join _ _ _ s z n]

/-- Removing the mean diagonal leaves a trace-free pairing unchanged. -/
theorem self_mo_cubic (d : Fin 6 → ℝ) (S : 𝕄) (hz : S.trace = 0) :
    (selfMOCubic d * Sᵀ).trace = (diagonal d * Sᵀ).trace := by
  rw [selfMOCubic, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub,
    trace_smul, trace_transpose, hz, smul_zero, sub_zero]

/-- Place the entire diagonal cubic source on the trace and symmetric parts. -/
theorem self_mo_split (a : 𝔼) (ha : ‖a‖ = 1)
    {h : ℝ → ℝ} {S N A T : ℝ → 𝕄} (hh : ContinuousOn h (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (hS : ∀ z, (S z)ᵀ = S z) (hz : ∀ z, (S z).trace = 0) (hN : ∀ z, (N z)ᵀ = -N z)
    {D : 𝕄} (hd : Dᵀ = D) (hD : D.trace = 0) (b : ℝ) (d : Fin 6 → ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∀ᵐ t ∂ν, T t = selfMOJoin (h t) (S t) (N t)) →
    (∀ᵐ t ∂ν, A t = selfMOJoin (h t + b) (S t + D) (N t + 0)) →
    selfMOBlock ν T A (diagonal d) =
      selfMOPrice ν h b ((∑ i, d i) / Real.sqrt 6) +
      selfMOBlock ν S (fun z => S z + D) (selfMOCubic d) +
      selfMOBlock ν N (fun z => N z + 0) 0 := by
  intro ν ht he
  have i₁ : Continuous selfMOOne := by unfold selfMOOne; fun_prop
  obtain ⟨i₃, -, i₅, -⟩ := self_mg_mode
  obtain ⟨s, z, n, e⟩ := self_mo_mode a ha hh hs hn hS hz hN i₃ ht
  obtain ⟨m, p⟩ := self_mo_squared a ha (A := A)
    (h := fun t => h t + b) (S := fun t => S t + D) (N := fun t => N t + 0)
    (hh.add (continuousOn_const (c := b)))
    (hs.add (continuousOn_const (c := D))) (hn.add (continuousOn_const (c := (0 : 𝕄))))
    (fun t => by rw [transpose_add, hS, hd]) (fun t => by rw [trace_add, hz, hD, zero_add])
    (fun t => by rw [add_zero, hN]) he
  dsimp only [selfMOPrice, selfMOBlock, selfMOTail]
  rw [m, p _ i₁, p _ i₃, p _ i₅, e, self_mo_join _ _ _ s z n, self_mo_pair _ _ _ d n,
    self_mo_cubic d _ z, Matrix.zero_mul, trace_zero]
  simp only [add_zero]
  ring

end HarmonicMap
