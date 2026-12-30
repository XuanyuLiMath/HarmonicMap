module

public import HarmonicMap.SixSphere.SelfMomentFour
public import HarmonicMap.SixSphere.SelfMomentFourCubic
public import HarmonicMap.SixSphere.SelfMomentFourProfile
public import HarmonicMap.SixSphere.SelfMomentCenteredCost
public import HarmonicMap.SixSphere.SelfMomentFive
public import HarmonicMap.SixSphere.SelfMomentSix
import HarmonicMap.SixSphere.SelfRotationMass

/-!
# The centered comparison in the original singular frame

III.3E.3, `main.tex` lines 13223–13307. Retain the translated
strong cubic and the full weak cubic at their stated costs.
The same frame, reflection and quadratic split are used throughout.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The full comparison after both shifts in (M.4) and the reduction (M.5). -/
theorem self_moment_centered {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {α : Fin 7 → ℝ} (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hA' : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hα₀ : ∀ i, 0 ≤ α i) (hα : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.226) (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5)
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) < 0.044)
    (r p : ℝ) (hp : p = 52 * r / 6.85) (hp₀ : 0 ≤ p) (hp' : p ≤ 1)
    (hr : let m := (∑ j : Fin 6, α j.castSucc) / 6
          r ^ 2 = 6 / (7 * (75 * Real.pi / 256) ^ 2) *
            ((∑ j : Fin 6, (α j.castSucc - m) ^ 2) / 7)) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let J := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let m := Real.sqrt v
    let D := 16.70 - 20.1 * m - 37.7 * v
    let n := degreeMass u
    let ρ := (∑ i : Fin 6, α i.castSucc) / 6
    let M := fun i : Fin 6 => α i.castSucc - ρ
    let N₀ := ∑ i, M i ^ 2
    let τ := fun i => if Fin.last 6 = i then (-1 : ℝ) else 1
    m ≤ 0.232 → p ^ 2 ≤ 17 * v → 10 < D →
    ∃ T : 𝓛 →ₗᵢ[ℝ] 𝓛, Function.Involutive T ∧ (∀ φ ∈ sphericalHarmonic 6 0, T φ = φ) ∧
      (∀ i φ, T (sphereMul 6 (e i) φ) = τ i • sphereMul 6 (e i) (T φ)) ∧
      ∃ Uₛ : Fin 6 → 𝓛, (∀ i, Uₛ i ∈ sphericalHarmonic 6 3) ∧
        (∀ i, ⇑(Uₛ i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
          (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) ∧
        (∀ i j, ⟪Uₛ i, Uₛ j⟫ = if i = j then 1 else 0) ∧
      ∃ (F : Fin 6 → 𝓛) (o : ℝ) (B : Fin 6 → ℝ),
        (∀ i j, ⟪Uₛ j, F i⟫ = 0) ∧ (∀ i, F i ∈ sphericalHarmonic 6 3) ∧
        (∀ i, T (F i) = F i) ∧ (∑ i, B i) = 0 ∧
        (1.052 < ρ ∧ ρ < 1.074 ∧ 0.0965 < o ∧ o < 0.107 ∧
        (∑ i, M i) = 0 ∧ 1.86 ^ 2 * N₀ ≤ 7 * v ∧ (∀ i, |M i| ≤ 1.30 * m) ∧
        (∑ i, (M i ^ 2 - N₀ / 6) ^ 2) ≤ (1.51 * v) ^ 2 ∧
        (∑ i, B i ^ 2) ≤ 6 * 0.264 ^ 2 * v ∧
        Real.sqrt (∑ i, ‖F i‖ ^ 2) / D ≤ m * (Real.sqrt (0.708 + 5.50 * m + 114.24 * v) / D) ∧
        (∃ k' : ℝ, 0.430 < k' ∧ k' < 0.455 ∧
          (∑ i, (B i - k' * M i) ^ 2) ≤ (0.80 * v) ^ 2)) ∧
      let W := fun i : Fin 6 => J 3 i.castSucc - ((o + B i) / Real.sqrt 6) • Uₛ i - D⁻¹ • F i
      (∀ i, W i ∈ sphericalHarmonic 6 3) ∧
      let A := fun r => ⟪sphereAverage u, f r⟫
      let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
      let b₂ := fun r => ⟪b₀, f r⟫
      let E₂ := selfRadialEven T (J 2)
      let O₂ := selfRadialOdd T (J 2)
      let S₂ := selfMomentCost e x (selfStrongTarget (J 0)) (selfStrongTarget E₂)
        (selfStrongMoment A) (selfStrongMoment b₂)
      let W₂ := selfMomentCost e x (selfWeakTarget (J 0)) (selfWeakTarget E₂)
        (selfWeakMoment A) (selfWeakMoment b₂)
      let Rₑ := selfMomentTail m n + 6.72 * selfOddMass O₂ + (S₂ + W₂)
      2 * selfEvenAngularMass e (selfStrongTarget E₂) +
        0.038 * (∑ r, selfStrongMoment b₂ r ^ 2) ≤ S₂ ∧
      2 * selfEvenAngularMass e (selfWeakTarget E₂) +
        0.038 * (∑ r, selfWeakMoment b₂ r ^ 2) ≤ W₂ ∧
      0 ≤ Rₑ ∧ ∀ β : ℝ, β ^ 2 ≤ 1 →
        β ^ 2 * Rₑ + (10 * (∑ i, ‖W i‖ ^ 2) + 6 * (1 - m) * ‖J 3 (Fin.last 6)‖ ^ 2 +
          18.8 * n 5 + 0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7))) ≤
          0.1291 + 0.0551 * ℓ - (2.33 - 11.43 * v - 1.01 * ℓ) * v := by
  intro ℓ v J m D n ρ M N₀ τ hm hp₂ hD
  have hs₀ : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have hs₁ : 0.932 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have h₅ := self_moment_five hu.toIsSmoothLink hF hs₀ hα₀ hα h₆ hl hv hv' hw.le r p
    hp hp₀ hp' hr hp₂ hD
  have h₆' := self_moment_six hu.toIsSmoothLink hF hs hA' hα₀ hα h₆ hl hv hv' hw r p
    hp hp₀ hp' hr hp₂ hD
  refine Exists.elim
    (self_moment_four hu hF f hA hα₀ hα hs₁ ht ht' hZ hd hz' hze hX h₆ hl hv hv' hw.le) ?_
  intro T h₁
  refine ⟨T, h₁.1, h₁.2.1, h₁.2.2.1, ?_⟩
  have h₂ := h₁.2.2.2.2
  refine Exists.elim h₂.2.2.2.2.2 ?_
  intro U hU
  refine ⟨U, hU.1, hU.2.1, hU.2.2.1, ?_⟩
  refine Exists.elim hU.2.2.2 ?_
  intro F hF₃
  have hT := self_moment_four_profile e h₁.1 h₁.2.1 h₁.2.2.1 hU.1 hU.2.1
  let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
  let P := fun r => (sphericalHarmonic 6 3).starProjection
    (selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) 16 (J 1) r)
  have hP (i) : P i ∈ sphericalHarmonic 6 3 := Submodule.starProjection_apply_mem _ _
  have hV (i) : J 3 i ∈ sphericalHarmonic 6 3 := harmonicProj_mem _ _ _
  have hc := self_moment_four_cubic (V := J 3) (P := P) (F := F) hU.1 hU.2.2.1 hT
    hV hP h₁.2.2.2.1 hF₃.1 hF₃.2.1 _ _ _ _ _ D h₆'.2.1 (h₂.2.2.2.1 0) (h₂.2.2.2.2.1 0)
  refine ⟨F, _, _, hF₃.2.1, hc.1, hc.2.1, h₆'.1, ?_, hc.2.2.1, ?_⟩
  · rw [hF₃.2.2.1]
    exact h₆'.2.2
  intro A b₀ b₂ E₂ O₂ S₂ W₂ Rₑ
  have hR := hF₃.2.2.2
  refine ⟨hR.1, hR.2.1, hR.2.2.1, fun β hβ => ?_⟩
  let V := fun i => J (2 * i + 3)
  have hM (i) : selfOddMass (V i) = n (2 * i + 3) := self_rotation_mass hu.toIsSmoothLink f _
  refine self_moment_centered_cost T V n hM (Real.sqrt_nonneg v) hm hD.le
    h₂.1.2 h₂.2.1.2 h₂.2.2.1.2 hc.2.2.2 ((hR.2.2.2 β hβ).trans h₅) ?_ ?_ ?_ ?_
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · exact sq_nonneg _

end HarmonicMap
