module

public import HarmonicMap.Defs.SelfEvenCore
public import HarmonicMap.Defs.SixSphere
import HarmonicMap.SixSphere.SelfEvenCoreSplit
import HarmonicMap.SixSphere.SelfEvenStrongMean
import HarmonicMap.SixSphere.SelfEvenStrongSquare
import HarmonicMap.SixSphere.SelfEvenStrongInner
import HarmonicMap.SixSphere.SelfEvenStrongCost
import HarmonicMap.SixSphere.SelfEvenTenSkew
import HarmonicMap.SixSphere.SelfRESpread
import HarmonicMap.Sphere.Parseval
import HarmonicMap.Analysis.L2Parseval
import Mathlib.Tactic.NormNum

/-!
# The fourth-degree skew square on the reflection-even field

III.3C.4, `main.tex` lines 12707–12763. Use a constant field for the
zonal amplitudes. Its skew image is a strong quadratic, so the mixed
cost uses the strong pairing before the radial fourth projection.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem strong_bound_constant (a : Fin 7 → ℝ) :
    ∃ C : Fin 7 → 𝓛, (∀ r, C r ∈ sphericalHarmonic 6 0) ∧
      (∀ r, ⇑(C r) =ᵐ[μ] fun _ => Real.sqrt 42 * a r) ∧
      selfOddMass C = ∑ r, 42 * a r ^ 2 := by
  let one : 𝓛 := (memLp_const (1 : ℝ)).toLp (fun _ : 𝕊 => (1 : ℝ))
  have hone : ⇑one =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have h₀ : one ∈ sphericalHarmonic 6 0 := by
    rw [sphericalHarmonic_zero_eq]
    exact Submodule.mem_span_singleton_self one
  let C := fun r => (Real.sqrt 42 * a r) • one
  have hc (r) : ⇑(C r) =ᵐ[μ] fun _ => Real.sqrt 42 * a r := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt 42 * a r) one, hone] with ξ hs hξ
    unfold C
    rw [hs, Pi.smul_apply, smul_eq_mul, hξ, mul_one]
  refine ⟨C, fun _ => Submodule.smul_mem _ _ h₀, hc, sum_congr rfl fun r _ => ?_⟩
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ (hc r) (hc r),
    integral_const, probReal_univ, one_smul, ← sq, mul_pow, Real.sq_sqrt (by norm_num)]

private theorem strong_bound_rows (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (C U G : Fin 7 → 𝓛) (hC : ∀ r, C r ∈ sphericalHarmonic 6 0)
    (hU : ∀ r, ⇑(U r) =ᵐ[μ] fun ξ => C r ξ *
      (Real.sqrt 147 / 2 * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7)))
    (hG : ∀ r, G r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, dirStep 6 1 (e (Fin.last 6)) (G r) = 0) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let m := Real.sqrt v
    let P := Real.sqrt (selfOddMass C)
    let Q := Real.sqrt (selfOddMass G)
    let L := selfRESkew e (selfREArray δ)
    (∑ r, ‖(sphericalHarmonic 6 4).starProjection (L (G + U) r)‖ ^ 2) ≤
      0.312 * m ^ 2 * P ^ 2 + 1.764 * m ^ 2 * Q ^ 2 + 2 * 0.095 * m ^ 2 * P * Q := by
  intro ℓ v δ m P Q L
  let A := L C
  let H := ∑ r, ‖(sphericalHarmonic 6 4).starProjection (L G r)‖ ^ 2
  let X := ∑ r, ⟪A r, L G r⟫
  have hm : m ^ 2 = v := Real.sq_sqrt hv
  have hP : P ^ 2 = selfOddMass C := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hQ : Q ^ 2 = selfOddMass G := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have ha := self_even_strong_mean e δ hC
  have hA (r) : A r ∈ sphericalHarmonic 6 2 := (ha r).1
  have hN : selfOddMass A ≤ 2 * m ^ 2 / 3 * P ^ 2 := by
    rw [hm, hP]
    have h : (∑ r, ‖(sphericalHarmonic 6 2).starProjection (A r)‖ ^ 2) ≤
        2 * v / 3 * selfOddMass C := self_even_ten_skew_zero e hs hl hv hv' C hC
    simpa only [fun r => Submodule.starProjection_eq_self_iff.mpr (hA r), selfOddMass] using h
  have hH : H ≤ 1.764 * m ^ 2 * Q ^ 2 := by
    rw [hm, hQ]
    exact self_even_ten_skew e hs hl hv hv' G hG
  have hX : |X| ≤ 2 / 11 * Real.sqrt (56 * m ^ 2) * Q * Real.sqrt (selfOddMass A) := by
    obtain ⟨hδ, h₂, -, -, -, hw⟩ := self_re_spread hs hl hv'
    rw [hm]
    exact self_even_strong_inner e δ hv hδ h₂ hw A G hA hG (fun r => (ha r).2) hz
  refine (self_even_strong_square e δ C U hC hU G hG hz).trans_le ?_
  exact self_even_strong_cost (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) hN hH hX

/-- The zonal, strong and mixed costs of the skew square in (RE10). -/
theorem self_even_strong_bound (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (hV : ∀ r, V r ∈ sphericalHarmonic 6 2)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let m := Real.sqrt v
    let F := selfEvenCore e V
    let P := Real.sqrt (∑ r, 42 * (selfEvenAxis e V r) ^ 2)
    let Q := Real.sqrt (selfEvenDiagSq F + selfEvenOffSq F)
    let L := selfRESkew e (selfREArray δ) V
    (∑ r, ‖(sphericalHarmonic 6 4).starProjection (L r)‖ ^ 2) ≤
      0.312 * m ^ 2 * P ^ 2 + 1.764 * m ^ 2 * Q ^ 2 + 2 * 0.095 * m ^ 2 * P * Q := by
  obtain ⟨G, hG, hg, -, hU, hQ⟩ := self_even_core_split e V hV hz
  obtain ⟨C, hC, hc, hP⟩ := strong_bound_constant (selfEvenAxis e V)
  have hu (r) : ⇑((V - G) r) =ᵐ[μ] fun ξ => C r ξ *
      (Real.sqrt 147 / 2 * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7)) := by
    filter_upwards [hU r, hc r] with ξ h₁ h₂
    rw [Pi.sub_apply, h₁, h₂]
  have h := strong_bound_rows e hs hl hv hv' C (V - G) G hC hu hG hg
  have he : G + (V - G) = V := by rw [add_comm, sub_add_cancel]
  simp only [he, hP, hQ] at h
  exact h

end HarmonicMap
