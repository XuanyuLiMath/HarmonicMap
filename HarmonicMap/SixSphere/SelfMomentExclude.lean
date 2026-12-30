module

public import HarmonicMap.SixSphere.SelfMomentPairRetain
import HarmonicMap.SixSphere.SelfMomentTenLink
import Mathlib.Tactic.NormNum

/-!
# Exclusion of the normalized large moment

III.3E.7, `main.tex` lines 13564–13605. Retain the weak
row on the upper side. Only its final scalar charge requires
the estimate on the last singular value.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- Contradiction between (M.5) and the strict lower estimate (M.13). -/
theorem self_moment_exclude {u : 𝔼 → 𝔼} (hu₀ : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (B : Fin 6 → ℝ) (o β : ℝ) (U F : Fin 6 → 𝓛)
    (hU : ∀ i, U i ∈ sphericalHarmonic 6 3)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9))
    (ho : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (hF : ∀ i, F i ∈ sphericalHarmonic 6 3)
    (hf : ∀ i j, ⟪U j, F i⟫ = 0) (hB : ∑ i, B i = 0)
    (hTF : ∀ i, T (F i) = F i) (hβ' : β ^ 2 ≤ 1)
    (hβ : 0 ≤ β) (hs₀ : 1 / 1.044 ≤ firstHarmonicMass u) (hs₁ : firstHarmonicMass u ≤ 1)
    (hα : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (hl : 0 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6) :
    let ℓ := x (Fin.last 6)
    let z := spread x - (1 - ℓ) ^ 2 / 6
    let m := Real.sqrt z
    let D := 16.70 - 20.1 * m - 37.7 * z
    let h := Real.sqrt (0.708 + 5.50 * m + 114.24 * z) / D
    let J := fun n r => harmonicProj 6 n (fun ξ => ⟪u ξ, f r⟫)
    let E := selfRadialEven T (J 2)
    let V := selfStrongTarget E
    let u₀ := selfStrongTarget (J 0)
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let a₀ := fun r => ⟪sphereAverage u, f r⟫
    let b₁ := fun r => ⟪b₀, f r⟫
    let b := fun i : Fin 6 => b₁ i.castSucc
    let ρ := (∑ i : Fin 6, α i.castSucc) / 6
    let M := fun i : Fin 6 => α i.castSucc - ρ
    let a := fun i : Fin 6 => β * ⟪sphereAverage u, f i.castSucc⟫
    let w := fun i => β * b i
    let v := fun i => a i + 0.2 * w i
    let S := selfMomentCost e x u₀ V (selfStrongMoment a₀) (selfStrongMoment b₁)
    let N₀ := ∑ i, M i ^ 2
    m ≤ 0.232 → 10 < D →
    12 * (∑ i, w i ^ 2) + 168 * (∑ i, v i ^ 2) = 1 →
    1.052 < ρ → ρ < 1.074 → 0.0965 < o → o < 0.107 →
    (∑ i, M i) = 0 → 1.86 ^ 2 * N₀ ≤ 7 * z → (∀ i, |M i| ≤ 1.30 * m) →
    (∑ i, (M i ^ 2 - N₀ / 6) ^ 2) ≤ (1.51 * z) ^ 2 →
    (∑ i, B i ^ 2) ≤ 6 * 0.264 ^ 2 * z →
    Real.sqrt (∑ i, ‖F i‖ ^ 2) / D ≤ m * h →
    (∃ k : ℝ, 0.430 < k ∧ k < 0.455 ∧ (∑ i, (B i - k * M i) ^ 2) ≤ (0.80 * z) ^ 2) →
    let n := degreeMass u
    let W := fun i : Fin 6 => J 3 i.castSucc - ((o + B i) / Real.sqrt 6) • U i - D⁻¹ • F i
    let Y := selfMomentCost e x (selfWeakTarget (J 0)) (selfWeakTarget E)
      (selfWeakMoment a₀) (selfWeakMoment b₁)
    let R := 0.1291 + 0.0551 * ℓ - (2.33 - 11.43 * z - 1.01 * ℓ) * z
    2 * selfEvenAngularMass e (selfWeakTarget E) +
      0.038 * (∑ i, selfWeakMoment b₁ i ^ 2) ≤ Y →
    β ^ 2 * (selfMomentTail m n + 6.72 * selfOddMass (selfRadialOdd T (J 2)) + (S + Y)) +
      (10 * (∑ i, ‖W i‖ ^ 2) + 6 * (1 - m) * ‖J 3 (Fin.last 6)‖ ^ 2 +
        18.8 * n 5 + 0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7))) ≤ R →
    False := by
  intro ℓ z m D h J E V u₀ b₀ a₀ b₁ b ρ M a w v S N₀ hm' hd hn hρ hρ' ho₀ ho₁
    hM hN hM' hN' hB' hF' hk n W Y R hY hR
  have hj := self_moment_ten_link hu₀ hA hs hT h₀ hm B o β U F hU hu ho hF hf hB hβ hs₀ hs₁
    hα hl hl' hv
  dsimp only at hj
  rw [Real.sq_sqrt hv] at hj
  have hlow := hj hm' hd hn hρ hρ' ho₀ ho₁ hM hN hM' hN' hB' hF' hk
  have hm₀ : 0 ≤ m := Real.sqrt_nonneg _
  have hhigh := self_moment_pair_retain hu₀ hharm hA hT h₀ hm hs U F o D B hU hu ho hTF
    w v hn hβ hβ' hm₀ hm' S Y R hY hR
  have ha : α (Fin.last 6) ^ 2 ≤ ℓ := by
    rw [hα]
    exact mul_le_of_le_one_left hl hs₁
  exact (hlow.trans_le (hhigh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ha (by norm_num))))).false

end HarmonicMap
