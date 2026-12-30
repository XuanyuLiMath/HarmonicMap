module

public import HarmonicMap.SixSphere.SelfHRCoefficient
public import HarmonicMap.SixSphere.SelfCylParity
public import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix coefficients in the odd angular column

III.3B.3 and III.6A.1 of `main.tex`. Use the antipodally odd part of
the original link. Its first angular coefficients are radially even,
and the projected matrix includes the constant term of (DE5).
-/

open MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace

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

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Sum the six target rows with the Frobenius normalization in (RE12). -/
theorem self_hr_matrix_row {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {j : ℕ} (hj : Odd (j + 1))
    {h : ℝ → ℝ} {b : ℝ} (hb : b ≠ 0)
    (hf : ∀ w ∈ sphericalHarmonic 5 1,
      (fun z => h z • w) - selfCylAtom j 1 (b • w) ∈ selfCylSpan j)
    {q : Fin 6 → 𝓛} (hq : ∀ k, q k ∈ sphericalHarmonic 6 (j + 1)) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let A := fun t => Matrix.of (fun i j : Fin 6 => Real.sqrt 6 *
      ∫ η : 𝕋, H i (Z t η) * (η : 𝔽) j ∂σ)
    let P := fun j i => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, f i⟫)
    let C := fun (h : ℝ → ℝ) => Matrix.of (fun i j => ∫ z, h z * A z i j ∂ν)
    (∀ k, ∃ U : ℝ → 𝓗, selfCylProfile e (P (j + 1) k.castSucc) U ∧
      selfCylProfile e (q k) (fun z => (sphericalHarmonic 5 1).starProjection (U z))) →
    (∀ n : ℕ, n < j → (∫ z, h z * (z ^ n * r z) ∂ν) = 0) →
    (∫ z, h z ^ 2 ∂ν) = 1 →
    (∑ k, ‖q k‖ ^ 2) = ‖C h‖ ^ 2 := by
  intro B a r Z ν y H A P C hp hm hn
  rw [self_ak_frobenius]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨-, hH, -, -, hP⟩ := self_cyl_parity hu (f k.castSucc) a
  have he : harmonicProj 6 (j + 1) (fun ξ : 𝕊 => H k ξ) = P (j + 1) k.castSucc :=
    (hP _).trans (ite_eq_right (Nat.not_even_iff_odd.mpr hj))
  obtain ⟨U, hU, hq'⟩ := hp k
  rw [← he] at hU
  let M := fun i z => ∫ η : 𝕋, H k (Z z η) * (η : 𝔽) i ∂σ
  have ha : ‖q k‖ ^ 2 = 6 * ∑ i, (∫ z, h z * M i z ∂ν) ^ 2 :=
    self_hr_coefficient e hb hf hH (hq k) hU hq' hm hn
  rw [ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : C h k i = Real.sqrt 6 * ∫ z, h z * M i z ∂ν := by
    change (∫ z, h z * (Real.sqrt 6 * M i z) ∂ν) = _
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  rw [hc, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

end HarmonicMap
