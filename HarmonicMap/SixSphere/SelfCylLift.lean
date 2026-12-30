module

public import HarmonicMap.SixSphere.SelfCylConstant
public import HarmonicMap.SixSphere.SelfCylRound
public import HarmonicMap.SixSphere.SelfCylProfileMul
public import HarmonicMap.SixSphere.SelfCylReconstruct
import Mathlib.Tactic.Positivity

/-!
# Lifting the angular generators

III.2A.1 and III.4E.3 of `main.tex`. For radius power k
reconstruct the angular harmonic from its lower neighbors and
use horizontal coordinate multiplication in the round space.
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

private theorem cyl_recover {k : ℕ} {v : 𝓗} (hv : v ∈ sphericalHarmonic 5 (k + 1)) :
    let b := EuclideanSpace.basisFun (Fin 6) ℝ
    let W := fun i (z : ℝ) => Real.sqrt (1 - z ^ 2) •
      sphereMul 5 (b i) (selfCylAtom 0 k (dirStep 5 k (b i) v) z)
    (2 * (k : ℝ) + (5 : ℕ) + 1) • (∑ i, W i) =
      ((k : ℝ) + 1) • selfCylAtom 0 (k + 1) v := by
  intro b W
  funext z
  by_cases hz : z ∈ Icc (-1 : ℝ) 1
  · let r := Real.sqrt (1 - z ^ 2)
    have he (i : Fin 6) : W i z =
        r ^ (k + 1) • sphereMul 5 (b i) (dirStep 5 k (b i) v) := by
      simp only [W, selfCylAtom, ite_eq_left hz, pow_zero, one_mul, map_smul,
        smul_smul, r, pow_succ']
    simp only [Pi.smul_apply, Finset.sum_apply, he, ← Finset.smul_sum, selfCylAtom,
      ite_eq_left hz, pow_zero, one_mul]
    rw [smul_comm _ (r ^ (k + 1)), self_cyl_reconstruct b k hv, smul_comm]
  · simp only [Pi.smul_apply, Finset.sum_apply, W, selfCylAtom, ite_eq_right hz,
      map_zero, smul_zero, Finset.sum_const_zero]

/-- A pure angular mode, with its radius factor, comes from the corresponding round span. -/
theorem self_cyl_lift (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {k : ℕ} {v : 𝓗} (hv : v ∈ sphericalHarmonic 5 k) :
    ∃ φ ∈ selfCylRound k, selfCylProfile e φ (selfCylAtom 0 k v) := by
  induction k generalizing v with
  | zero =>
    obtain ⟨φ, hp, h⟩ := self_cyl_zero_in e hv
    exact ⟨φ, self_cyl_round_mem le_rfl hp, h⟩
  | succ k ih =>
    let b := EuclideanSpace.basisFun (Fin 6) ℝ
    let A := fun i => selfCylAtom 0 k (dirStep 5 k (b i) v)
    have h (i : Fin 6) : ∃ φ ∈ selfCylRound k, selfCylProfile e φ (A i) :=
      ih (dirStep_mem k (b i) v)
    choose F hf hp using h
    let G := fun i : Fin 6 => sphereMul 6 (e i.castSucc) (F i)
    let W := fun i (z : ℝ) => Real.sqrt (1 - z ^ 2) • sphereMul 5 (b i) (A i z)
    have hsum := self_cyl_profile_sum Finset.univ G W
      (fun i _ => self_cyl_profile_succ (hp i) i)
    have hm : ∑ i, G i ∈ selfCylRound (k + 1) :=
      Submodule.sum_mem _ (fun i _ => self_cyl_round_mul (hf i) (e i.castSucc))
    let c := 2 * (k : ℝ) + (5 : ℕ) + 1
    let t := ((k : ℝ) + 1)⁻¹
    have hd : t • (c • (∑ i, W i)) = selfCylAtom 0 (k + 1) v := by
      have he : c • (∑ i, W i) = ((k : ℝ) + 1) • selfCylAtom 0 (k + 1) v :=
        cyl_recover hv
      rw [he]
      exact inv_smul_smul₀ (by positivity : (k : ℝ) + 1 ≠ 0) _
    have h' := self_cyl_profile_smul t (self_cyl_profile_smul c hsum)
    rw [hd] at h'
    exact ⟨_, Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hm), h'⟩

end HarmonicMap
