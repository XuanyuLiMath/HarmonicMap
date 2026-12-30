module

public import HarmonicMap.SixSphere.SelfMomentCentered
public import HarmonicMap.SixSphere.SelfMomentPairSeries
public import HarmonicMap.SixSphere.SelfMomentNormalized
public import HarmonicMap.SixSphere.SelfG19
import HarmonicMap.SixSphere.SelfDiagonal

/-!
# Simultaneous centered comparison and parity sum

III.3E.1–3, `main.tex` lines 13081–13307. In the nonisometric
branch of (G19), assuming the large-moment alternative gives
the normalized parameters (M.3), parity identity (M.1) and
the centered estimates (M.2), (M.4)–(M.6) in one frame.
-/

open Matrix MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The large-moment branch, using only stability and nonconstancy of the smooth link. -/
theorem isometry_or_moment_centered_self
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        u ξ = toEuclideanLin A ξ) ∨
    ∃ (e f : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))
      (α x : Fin 7 → ℝ), IsSingularFrame u e x ∧ Antitone α ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, firstHarmonic u (e i) = α i • f i) ∧
      (∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) ∧
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧
      0.938 < firstHarmonicMass u ∧ 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ∧
      x (Fin.last 6) < 0.10 ∧
      let ℓ := x (Fin.last 6)
      let v := spread x - (1 - ℓ) ^ 2 / 6
      let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
      let ρ := (∑ i : Fin 6, α i.castSucc) / 6
      let R := 75 * Real.pi / 256
      let S := (Real.sqrt 6 / (7 * R)) •
        Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ)
      let p := 52 * ‖S‖ / 6.85
      let m := Real.sqrt v
      let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
      let a := P (sphereAverage u)
      let w := a + (0.2 : ℝ) • P b
      let g := 20 * ‖P b‖ ^ 2 + 280 * ‖w‖ ^ 2
      let β := Real.sqrt ((5 / 3) / g)
      let X := β * ‖P b‖
      let V := β * ‖w‖
      5 / 3 ≤ g → 0 < β ∧ β ^ 2 ≤ 1 ∧ 12 * X ^ 2 + 168 * V ^ 2 = 1 ∧
        0.545 * m ^ 2 + 0.09375 * X ^ 2 + 6.45 * (β * ‖a‖) ^ 2 < 0.03394 ∧
        m < 0.232 ∧ p ^ 2 ≤ 17 * m ^ 2 ∧ 10 < 16.70 - 20.1 * m - 37.7 * m ^ 2 ∧
      let J := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
      (∀ t d : Fin 6 → ℝ,
        let A := fun i j => selfMomentPair e (sphericalEigenvalue 6 i - sphericalEigenvalue 6 j)
          ((sphericalEigenvalue 6 i + sphericalEigenvalue 6 j - 20) / 2) t d (J i) (J j)
        HasSum (fun n => β * (if Even n then A n (n + 1) else A (n + 1) n)) 0) ∧
      let D := 16.70 - 20.1 * m - 37.7 * v
      let n := degreeMass u
      let M := fun i : Fin 6 => α i.castSucc - ρ
      let N₀ := ∑ i, M i ^ 2
      let τ := fun i => if Fin.last 6 = i then (-1 : ℝ) else 1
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
        let b₂ := fun r => ⟪b, f r⟫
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
        0 ≤ Rₑ ∧ ∀ γ : ℝ, γ ^ 2 ≤ 1 →
          γ ^ 2 * Rₑ + (10 * (∑ i, ‖W i‖ ^ 2) + 6 * (1 - m) * ‖J 3 (Fin.last 6)‖ ^ 2 +
            18.8 * n 5 + 0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7))) ≤
            0.1291 + 0.0551 * ℓ - (2.33 - 11.43 * v - 1.01 * ℓ) * v := by
  rcases isometry_or_g_nineteen_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, -, ht, ht', -, -, hz, hze, -,
      hZ, hs, -, hX, hd, hl, -, h₆, hv, hv', hw, -, -, -, hr, -, hp, -⟩
  · exact Or.inl h
  refine Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, hs, hv, hl, ?_⟩
  intro ℓ v b ρ R S p m P a w g β X V hg
  obtain ⟨hβ, hβ', h₁, h₂, hm, hp₂, hD⟩ :=
    self_moment_normalized hu hF hs (sub_pos.mp ht) hα₀ hA hA' hX.le h₆.le hl.le hd.le
      hv hv' hZ hz hze hw hg
  refine ⟨hβ, hβ', h₁, h₂, hm, hp₂, hD, ?_⟩
  intro J
  refine ⟨fun t d => self_moment_pair_series hu.toIsSmoothLink hu.harmonic e f t d β, ?_⟩
  have hs' : (sixHarmonics u x).Z₀ < 0.50 := hZ.trans (by norm_num)
  have hsq : m ^ 2 = v := Real.sq_sqrt hv
  exact self_moment_centered hu hF f hA' hA hα₀ (self_axis_sq hF hA) hs (sub_pos.mp ht)
    ht' hs' hd.le hz hze hX.le h₆.le hl.le hv hv' hw ‖S‖ p rfl (by unfold p; positivity)
    hp.le hr hm.le (by rw [hsq] at hp₂; exact hp₂) (by rw [hsq] at hD; exact hD)

end HarmonicMap
