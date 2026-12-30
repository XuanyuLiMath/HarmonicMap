module

public import HarmonicMap.SixSphere.SelfWHOneSpan
public import HarmonicMap.SixSphere.SelfWHOneTest
public import HarmonicMap.SixSphere.SelfWHOnePairings
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The first angular profiles in round degrees two and three

III.4F.2 of `main.tex`. Orthogonality to the lower round degrees removes
the constant and, for degree three, the linear coefficient.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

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

local notation "𝓚" => sphericalHarmonic 5 1

private theorem wh_one_orthogonal {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛}
    {U : ℝ → 𝓗} {j : ℕ} (hj : 2 ≤ j) (hp : φ ∈ sphericalHarmonic 6 j)
    (hu : selfCylProfile e φ U) {A B C : 𝓗} (hA : A ∈ 𝓚) (hB : B ∈ 𝓚)
    (he : ∀ t ∈ Icc (-1 : ℝ) 1, U t = Real.sqrt (1 - t ^ 2) • A +
      (Real.sqrt (1 - t ^ 2) * t) • B + (Real.sqrt (1 - t ^ 2) * (t ^ 2 - 1 / 9)) • C) :
    A = 0 ∧ (3 ≤ j → B = 0) := by
  let a := e (Fin.last 6)
  let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let V := fun t => r t • A + (r t * t) • B + (r t * (t ^ 2 - 1 / 9)) • C
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have h (n : ℕ) (hn : n + 1 < j) (v : 𝓗) (hv : v ∈ 𝓚) :
      (∫ t, (t ^ n * r t) * ⟪V t, v⟫ ∂ν) = 0 := by
    refine Eq.trans ?_ (self_wh_one_test hn hp hu hv)
    refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have h₁ : t ∈ Icc (-1 : ℝ) 1 :=
      abs_le.mp ((sq_le_one_iff_abs_le_one t).mp (sub_pos.mp ht).le)
    rw [he t h₁]
  constructor
  · have h₁ := h 0 (by omega) A hA
    simp only [pow_zero, one_mul] at h₁
    have hx := (self_wh_one_pairings a ha A B C A).1.symm.trans h₁
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by norm_num))
  intro hj'
  have h₂ := h 1 (by omega) B hB
  simp only [pow_one, mul_comm _ (r _)] at h₂
  have hx := (self_wh_one_pairings a ha A B C B).2.1.symm.trans h₂
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by norm_num))

private theorem wh_one_center {X : Type*} [AddCommGroup X] [Module ℝ X]
    (a b c : X) (r t : ℝ) :
    r • (a + t • b + (t ^ 2) • c) =
      r • (a + (1 / 9 : ℝ) • c) + (r * t) • b + (r * (t ^ 2 - 1 / 9)) • c := by
  module

private theorem wh_one_select {j : ℕ} (hl : 2 ≤ j) {U : ℝ → 𝓗}
    {A b c : 𝓗} (hb : b ∈ 𝓚) (hc : c ∈ 𝓚) (h₀ : j < 3 → c = 0)
    (he' : ∀ t ∈ Icc (-1 : ℝ) 1, U t =
      Real.sqrt (1 - t ^ 2) • A + (Real.sqrt (1 - t ^ 2) * t) • b +
        (Real.sqrt (1 - t ^ 2) * (t ^ 2 - 1 / 9)) • c)
    (h₁ : A = 0) (h₂ : 3 ≤ j → b = 0) :
    ∃ v ∈ 𝓚, ∀ t ∈ Icc (-1 : ℝ) 1, U t =
      (Real.sqrt (1 - t ^ 2) * (if j = 2 then t else t ^ 2 - 1 / 9)) • v := by
  by_cases h : j = 2
  · refine ⟨b, hb, fun t ht => ?_⟩
    simp only [he' t ht, h₁, h₀ (by omega), smul_zero, zero_add, add_zero, ite_eq_left h]
  refine ⟨c, hc, fun t ht => ?_⟩
  simp only [he' t ht, h₁, h₂ (by omega), smul_zero, zero_add, ite_eq_right h]

/-- The angular-one part of the quadratic or cubic has just one radial factor. -/
theorem self_wh_one_modes {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    {j : ℕ} (hl : 2 ≤ j) (hj : j ≤ 3) (hp : φ ∈ sphericalHarmonic 6 j)
    (hu : selfCylProfile e φ U) (hv : ∀ t ∈ Icc (-1 : ℝ) 1, U t ∈ 𝓚) :
    ∃ v ∈ 𝓚, ∀ t ∈ Icc (-1 : ℝ) 1, U t =
      (Real.sqrt (1 - t ^ 2) * (if j = 2 then t else t ^ 2 - 1 / 9)) • v := by
  obtain ⟨a, ha, b, hb, c, hc, h₀, he⟩ := self_wh_one_span hj hp hu hv
  let A := a + (1 / 9 : ℝ) • c
  have hA : A ∈ 𝓚 := (𝓚).add_mem ha ((𝓚).smul_mem _ hc)
  have he' (t) (ht : t ∈ Icc (-1 : ℝ) 1) :
      U t = Real.sqrt (1 - t ^ 2) • A + (Real.sqrt (1 - t ^ 2) * t) • b +
        (Real.sqrt (1 - t ^ 2) * (t ^ 2 - 1 / 9)) • c := by
    rw [he t ht]
    exact wh_one_center a b c _ _
  obtain ⟨h₁, h₂⟩ := wh_one_orthogonal hl hp hu hA hb he'
  exact wh_one_select hl hb hc h₀ he' h₁ h₂

end HarmonicMap
