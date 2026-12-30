module

public import HarmonicMap.SixSphere.SelfAngularSmooth
public import HarmonicMap.SixSphere.SelfAngularCurrentShift
public import HarmonicMap.Link.Array
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.Ring

/-!
# Angular current in the two matched bases

III.2A.4, `main.tex` lines 10737–10763. In the alternating angular
derivative the radial correction cancels. The resulting sum agrees
with the ambient current of the strong coordinate map.
-/

open Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

private theorem trial_angular_deriv {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a b : 𝔼) (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) {η : 𝔽} (hη : η ∈ sphere 0 1) (i j : Fin 6) :
    let F := fun w => B (r • w) + z • a
    let U := fun w => u (F w)
    let d := fun l => ⟪conformalField u (B (EuclideanSpace.single l 1)) (F η), b⟫
    angularDeriv i j (fun w => ⟪U w, b⟫) η = r * (η i * d j - η j * d i) := by
  intro F U d
  obtain ⟨hc, hs⟩ := self_angular_smooth hu B a h ha r z hr
  have hd := (hs η hη).2.2
  have hp := (hasFDerivAt_homExt_sphere (d := 5) hc hη).inner ℝ (hasFDerivAt_const b η)
  have hd' (l : Fin 6) : fderiv ℝ (homExt fun w => (⟪U w, b⟫ : ℝ)) η
      (EuclideanSpace.single l 1) =
      r * (d l - η l * ⟪conformalField u (B η) (F η), b⟫) := by
    refine (congrArg (fun D => D (EuclideanSpace.single l 1)) hp.fderiv).trans ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      zero_apply, inner_zero_right, zero_add]
    rw [hd]
    simp only [map_smul, map_sub,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, real_inner_smul_left,
      inner_sub_left, d, conformalField, F]
  rw [angularDeriv, hd', hd']
  ring

private theorem trial_current_sum (p η : Fin 6 → ℝ) (d : Fin 6 → Fin 6 → ℝ) (r : ℝ) :
    (∑ i, ∑ j, p i * (r * (η i * d j j - η j * d i j))) =
      ∑ i, ((∑ j, r * η j * p j) * d i i - p i * ∑ j, r * η j * d i j) := by
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  · simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The ambient current of the strong linear map is the angular rotation density. -/
theorem self_trial_current {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (h₀ : T (e (Fin.last 6)) = 0) (hT : ∀ i : Fin 6, T (e i.castSucc) = f i.castSucc)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) {η : 𝔽} (hη : η ∈ sphere 0 1) :
    let F := fun w => B (r • w) + z • e (Fin.last 6)
    let p := fun w => WithLp.toLp 2 (fun i : Fin 6 => (⟪u (F w), f i.castSucc⟫ : ℝ))
    currentPairing (d := 6) u (fun x => T x) T (F η) = ⟪p η, currentOperator p η⟫ := by
  intro F p
  let d := fun i j : Fin 6 =>
    (⟪conformalField u (e i.castSucc) (F η), f j.castSucc⟫ : ℝ)
  have he (i : Fin 6) : B (EuclideanSpace.single i 1) = e i.castSucc := by
    rw [hB]
    simp [EuclideanSpace.single, PiLp.single_apply, ite_smul]
  have hd (i j : Fin 6) : angularDeriv i j (fun w => p w j) η =
      r * (η i * d j j - η j * d i j) := by
    have hd' := trial_angular_deriv hu B _ (f j.castSucc) h (e.norm_eq_one _) r z hr hη i j
    dsimp only at hd'
    rw [he, he] at hd'
    exact hd'
  have ht : T (F η) = ∑ j : Fin 6, (r * η j) • f j.castSucc := by
    simp only [F, map_add, hB, map_sum, map_smul, h₀, hT, smul_zero, add_zero,
      PiLp.smul_apply, smul_eq_mul]
  have hp : ⟪p η, currentOperator p η⟫ =
      ∑ i, ∑ j, p η i * (r * (η i * d j j - η j * d i j)) := by
    simp only [currentOperator, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hd, mul_comm]
  rw [hp, trial_current_sum, currentPairing_eq_sum_basis u (fun x => T x) T e,
    Fin.sum_univ_castSucc]
  simp only [h₀, inner_zero_right, mul_zero, zero_mul, sub_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  simp only [ht, hT, inner_sum, real_inner_smul_right, d, p]

end HarmonicMap
