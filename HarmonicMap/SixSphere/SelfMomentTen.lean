module

public import HarmonicMap.SixSphere.SelfMomentElevenCubic
public import HarmonicMap.SixSphere.SelfMomentElevenFourth
import HarmonicMap.SixSphere.SelfMomentTenCollect
import HarmonicMap.SixSphere.SelfMomentTenSplit
import HarmonicMap.SixSphere.SelfMomentTwelve
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Completing the three strong squares

III.3E.6–7, `main.tex` lines 13443–13580. With the quadratic
charge and the leading identity fixed, separate the other
two charges and apply the uniform scalar estimate.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- After (M.7) the remaining three modes cost at most the uniform (M.12) bound. -/
theorem self_moment_ten (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (b v : Fin 6 → ℝ) (Q Z J K N : Fin 7 → 𝓛)
    (hQ : ∀ r, Q r ∈ sphericalHarmonic 6 2)
    (hK : ∀ r, K r ∈ sphericalHarmonic 6 3)
    (hN : ∀ r, N r ∈ sphericalHarmonic 6 4)
    (hZ : ∀ j : Fin 6, ⇑(Z j.castSucc) =ᵐ[μ] fun ξ =>
      21 / 8 * b j * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7))
    (hz : Z (Fin.last 6) = 0)
    {β m o : ℝ} (hβ : 0 ≤ β) (hm : 0 ≤ m) (hm' : m ≤ 0.232)
    (ho : 0 ≤ o) (ho' : o ≤ 0.107)
    (U F : Fin 6 → 𝓛) (B : Fin 6 → ℝ)
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (hUU : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (h₃ : ∀ i, F i ∈ sphericalHarmonic 6 3) (hf : ∀ i j, ⟪U j, F i⟫ = 0)
    (hB : (∑ i, B i ^ 2) ≤ 6 * 0.264 ^ 2 * m ^ 2)
    (S P H X₀ R A : ℝ) :
    let D := 16.70 - 20.1 * m - 37.7 * m ^ 2
    let h := Real.sqrt (0.708 + 5.50 * m + 114.24 * m ^ 2) / D
    let F₂ := 0.069 + m * Real.sqrt ((13.73 + 1.26 * m + 8.25 * h) ^ 2 / 12 +
      (8.54 + 16.8 * m + 80 * h) ^ 2 / 168)
    let x := fun i => β * b i
    let X := Real.sqrt (∑ i, x i ^ 2)
    let t := fun i => 0.6 * x i + 8 * v i
    let d := fun i => -0.5 * x i
    let q := Real.sqrt (selfOddMass Q)
    let C : Fin 7 → 𝓛 := Fin.lastCases 0 fun i =>
      ((o + B i) / Real.sqrt 6) • U i + D⁻¹ • F i
    10 < D → Real.sqrt (∑ i, ‖F i‖ ^ 2) / D ≤ m * h →
    12 * (∑ i, x i ^ 2) + 168 * (∑ i, v i ^ 2) = 1 → X = β * X₀ →
    S = P + (23.4 - 51.1 * m) * q ^ 2 - 5.9 * m * X₀ * q - 2 * R →
    -(β * (A + selfMomentPair e 8 0 t d Z J + selfMomentPair e (-10) 9 t d Z C)) = H →
    5.9 * m * X * q + (selfMomentPair e 8 0 t d Q J + selfMomentPair e (-10) 9 t d Q C) +
        2 * β * R ≤ F₂ * q →
    β ^ 2 * P + H - (0.008 + 0.112 * m + m ^ 2) ≤
      β ^ 2 * S + 10 * selfOddMass (K - C) + (16.1 + 6 * m) * (β ^ 2 * selfOddMass N) -
        β * (A + selfMomentPair e 8 0 t d (Q + Z) J +
          selfMomentPair e (-10) 9 t d (Q + Z) K + selfMomentPair e 12 20 t d N K) := by
  intro D h F₂ x X t d q C hd hF hn hX hS h₇ hq
  let W := K - C
  have hW (r) : W r ∈ sphericalHarmonic 6 3 := by
    apply Submodule.sub_mem _ (hK r)
    induction r using Fin.lastCases with
    | last =>
      simp only [C, Fin.lastCases_last]
      exact Submodule.zero_mem _
    | cast i =>
      simp only [C, Fin.lastCases_castSucc]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hU i)) (Submodule.smul_mem _ _ (h₃ i))
  have hsplit := self_moment_ten_split e x v hn hβ hQ hW hN Z C J
  dsimp only at hsplit
  rw [show C + W = K by unfold W; rw [add_comm, sub_add_cancel]] at hsplit
  have hw := self_moment_eleven_cubic e b v β Z W hZ hz hW U hu hUU hn
  have hd₀ : 0 < D := lt_trans (by norm_num) hd
  have h₄ := self_moment_eleven_fourth e x v hn ho ho' U F B hU hu hUU h₃ hf hd₀ hm hB hF hN
  have hlow := self_moment_ten_collect hβ hX hS h₇ hsplit hq hw h₄
  have hq₀ : 0 ≤ q := Real.sqrt_nonneg _
  have h₁ := self_moment_twelve (W := Real.sqrt (selfOddMass W)) hm hm' hd
    (mul_nonneg hβ hq₀) (mul_nonneg hβ (Real.sqrt_nonneg (selfOddMass N)))
  have he (Y : Fin 7 → 𝓛) : Real.sqrt (selfOddMass Y) ^ 2 = selfOddMass Y := by
    apply Real.sq_sqrt
    exact sum_nonneg fun _ _ => sq_nonneg _
  rw [he W, he N] at hlow
  rw [he W] at h₁
  rw [sub_eq_add_neg]
  exact (add_le_add le_rfl h₁).trans hlow

end HarmonicMap
