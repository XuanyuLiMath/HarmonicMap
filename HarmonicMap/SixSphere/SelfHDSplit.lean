module

public import HarmonicMap.SixSphere.SelfHTHighMass
public import HarmonicMap.SixSphere.SelfWJParseval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The four low masses and angular Dirichlet energy

III.5B.2 of `main.tex`. Separate the low degrees from a
square-integrable field, then do the same for the angular derivative.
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

/-- Orthogonal splitting of the displacement or its weighted derivative. -/
theorem self_hd_mass {F : 𝔽 → 𝔽} {x : 𝓑} (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => F η k) :
    let q := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
    let y := x - q 0 - q 1 - q 2 - q 3
    let M := fun n => ∑ k, ‖q n k‖ ^ 2
    (∑ k, ‖x k‖ ^ 2) = M 0 + M 1 + M 2 + M 3 + ∑ k, ‖y k‖ ^ 2 := by
  intro q y M
  have h : HasSum M (∑ k, ‖x k‖ ^ 2) := by
    unfold M
    refine hasSum_sum (s := Finset.univ) fun k _ => ?_
    simp only [q, harmonicProj_of_ae_eq (hx k).symm]
    simpa only [real_inner_self_eq_norm_sq] using hasSum_inner_starProjection (d := 5) (x k) (x k)
  have h' : HasSum (fun n => M (n + 4)) (∑ k, ‖y k‖ ^ 2) := by
    unfold M
    refine hasSum_sum (s := Finset.univ) fun k _ => ?_
    simp only [y, Pi.sub_apply, q, harmonicProj_of_ae_eq (hx k).symm]
    exact self_wj_parseval (x k)
  have he := ((hasSum_nat_add_iff' 4).mpr h).unique h'
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at he
  exact (sub_eq_iff_eq_add'.mp he)

/-- Only degrees one through three contribute below the high Dirichlet energy. -/
theorem self_hd_gradient {F H : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    (hh : ContDiffOn ℝ ∞ (homExt H) {0}ᶜ)
    (hp : ∀ n k, harmonicProj 5 n (fun η => H η k) =
      if n < 4 then 0 else harmonicProj 5 n (fun η => F η k)) :
    let M := fun n => ∑ k, ‖harmonicProj 5 n (fun η => F η k)‖ ^ 2
    (∫ η : 𝕋, gradNormSq (homExt F) η ∂σ) =
      5 * M 1 + 12 * M 2 + 21 * M 3 + ∫ η : 𝕋, gradNormSq (homExt H) η ∂σ := by
  intro M
  let V := fun i => sphericalEigenvalue 5 (i + 1) * M (i + 1)
  have hf' : HasSum V (∫ η : 𝕋, gradNormSq (homExt F) η ∂σ) := self_xy_two_energy hf
  have hh' := (hasSum_nat_add_iff' 3).mpr (self_xy_two_energy hh)
  have hz (i : ℕ) (hi : i < 3) (k) : harmonicProj 5 (i + 1) (fun η => H η k) = 0 := by
    rw [hp, ite_eq_left (Nat.succ_lt_succ hi)]
  have h₀ : (∑ i ∈ Finset.range 3, sphericalEigenvalue 5 (i + 1) *
      ∑ k, ‖harmonicProj 5 (i + 1) (fun η => H η k)‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [hz i (Finset.mem_range.mp hi)]
  have h' : HasSum (fun n => V (n + 3)) (∫ η : 𝕋, gradNormSq (homExt H) η ∂σ) := by
    rw [h₀, sub_zero] at hh'
    refine hh'.congr_fun fun n => ?_
    simp only [hp, ite_eq_right (show ¬ n + 3 + 1 < 4 by omega)]
    rfl
  have he := ((hasSum_nat_add_iff' 3).mpr hf').unique h'
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at he
  norm_num [V, sphericalEigenvalue] at he
  linarith only [he]

end HarmonicMap
