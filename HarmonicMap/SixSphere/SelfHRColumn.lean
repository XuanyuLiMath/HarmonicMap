module

public import HarmonicMap.SixSphere.SelfHBColumnMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reuniting the two reflection signs in each angular column

III.5B.2 of `main.tex`. In each column of angular degree at least four,
the odd and even round projections have opposite latitude parity.
Both give nonnegative integrable energy densities.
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
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Reunite the two energies with both density and integral estimates. -/
theorem self_hr_column {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {j : ℕ} (hj : 4 ≤ j) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun (c : ℝ) t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun c i t l => harmonicProj 5 i (fun η : 𝕋 => F c t η l)
    let X := fun c i t l => harmonicProj 5 i (fun η : 𝕋 => D c t η l)
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun (odd : Bool) k => if odd then (fun ξ => (y k ξ - y k (-ξ)) / 2)
      else (fun ξ => (y k ξ + y k (-ξ)) / 2)
    let V := fun o k i t => harmonicProj 5 i (fun η : 𝕋 => H o k (Z t η))
    let W := fun o k i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt (H o k)) (Z t η) a)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let A := fun o k i t =>
      (‖W o k i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V o k i t‖ ^ 2) / s t
    let E := fun o i => ∑ k, ∫ t, A o k i t ∂ν
    let L := fun c i t => ((∑ k, ‖X c i t k‖ ^ 2) +
      sphericalEigenvalue 5 i * (∑ k, ‖x c i t k‖ ^ 2)) / s t
    let R := fun c i => ∫ t, L c i t ∂ν
    (∀ o k, Integrable (A o k j) ν) →
    (∀ o, 0 ≤ E o j) ∧
    (∀ c, c = 1 ∨ c = -1 → Integrable (L c j) ν ∧ (∀ᵐ t ∂ν, 0 ≤ L c j t)) ∧
    R 1 j + R (-1) j = E false j + E true j := by
  intro B a r Z q d F D x X y H V W ν s A E L R hi
  let p := (-1 : ℝ) ^ j
  have h₀ : Integrable (L p j) ν ∧ E false j = R p j := by
    have h := (self_hb_column_match hu e f false j (.inr rfl)).2 (hi false)
    change Integrable (L (1 * p) j) ν ∧ E false j = R (1 * p) j at h
    rwa [one_mul] at h
  have h₁ : Integrable (L (-p) j) ν ∧ E true j = R (-p) j := by
    have h := (self_hb_column_match hu e f true j (.inl (by omega))).2 (hi true)
    change Integrable (L (-1 * p) j) ν ∧ E true j = R (-1 * p) j at h
    rwa [neg_one_mul] at h
  have hn (c) : ∀ᵐ t ∂ν, 0 ≤ L c j t := by
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
    have he : 0 ≤ sphericalEigenvalue 5 j := by
      unfold sphericalEigenvalue
      push_cast
      exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    exact div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg he (Finset.sum_nonneg fun _ _ => sq_nonneg _))) ht.le
  have hp : p = 1 ∨ p = -1 := (Nat.even_or_odd j).imp Even.neg_one_pow Odd.neg_one_pow
  refine ⟨?_, fun c hc => ⟨?_, hn c⟩, ?_⟩
  · intro o
    cases o
    · rw [h₀.2]
      exact integral_nonneg_of_ae (hn _)
    · rw [h₁.2]
      exact integral_nonneg_of_ae (hn _)
  · have hc' : c = p ∨ c = -p := by rcases hc with h | h <;> rcases hp with g | g <;> simp [h, g]
    rcases hc' with rfl | rfl
    · exact h₀.1
    · exact h₁.1
  · rw [h₀.2, h₁.2]
    rcases hp with h | h
    · rw [h]
    · rw [h, neg_neg, add_comm]

end HarmonicMap
