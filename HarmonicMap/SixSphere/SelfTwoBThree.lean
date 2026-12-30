module

public import HarmonicMap.Defs.SelfComparison
public import HarmonicMap.SixSphere.SelfWSeven
public import HarmonicMap.SixSphere.SelfAE
public import HarmonicMap.SixSphere.SelfAFXY
public import HarmonicMap.SixSphere.SelfJCMatched
public import HarmonicMap.SixSphere.SelfAxesMatched
public import HarmonicMap.SixSphere.SelfAdjacentMatched
import HarmonicMap.SixSphere.SelfTwoBThreeScalar
import HarmonicMap.SixSphere.SelfJCAxis

/-!
# The comparison to be estimated

III.2B.4, `main.tex` lines 11179–11200. The second branch keeps
the moment constraints and uses the same weak axis in every term
of (2B.3). The corrected form is S'', the two parts of (2B.2)
are L₁ and L₂, and the spread constraint is 𝒦. The normalization
of the spread matrix is absorbed into the two polynomial tests.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Isometry or the matched comparison (2B.3) with the angular moment budgets. -/
theorem isometry_or_two_b_three_self {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : 𝔼) 1, ∃ η ∈ sphere (0 : 𝔼) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : 𝔼) 1, u ξ = toEuclideanLin A ξ) ∨
    ∃ (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α x : Fin 7 → ℝ),
      IsSingularFrame u e x ∧ Antitone α ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, firstHarmonic u (e i) = α i • f i) ∧
      (∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) ∧
      let D := sixHarmonics u x
      let ℓ := x (Fin.last 6)
      let l := D.s * ℓ
      let d := spread x - (1 - ℓ) ^ 2 / 6
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧ (∀ i, α i ^ 2 = D.s * x i) ∧
      0.938 < D.s ∧ x 0 < 1.754 ∧ 0.563 < x 5 ∧ ℓ < 0.10 ∧ 0 ≤ l ∧
      0 ≤ d ∧ d < 0.059 ∧ D.w + 0.29 * d + 0.060 * ℓ < 0.044 ∧
      let a := (∑ i : Fin 6, α i.castSucc) / 6
      let V := (∑ i : Fin 6, (α i.castSucc - a) ^ 2) / 7
      let M := 75 * Real.pi / 256
      let ε := M - (∑ i : Fin 6, α i.castSucc) / 7
      let S₀ := (Real.sqrt 6 / (7 * M)) •
        Matrix.diagonal (fun i : Fin 6 => α i.castSucc - a)
      let p := 52 * ‖S₀‖ / 6.85
      V ≤ 0.29 * D.s * d ∧ V < 0.01711 ∧ 0 ≤ ε ∧ ε < 0.01465 + 0.040 * ℓ ∧
      0 ≤ ε / M ∧ ε / M < 0.0203 ∧ ‖S₀‖ ^ 2 = 6 / (7 * M ^ 2) * V ∧
      p ^ 2 ≤ 17 * D.s * d ∧ 0 ≤ p ∧ p < 1 ∧ 54 * ‖S₀‖ ≤ 7.114 * p ∧
      let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ
        ∂(sphereMeasure 𝔼))
      let m := sphereAverage u
      let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
      let y := (⟪b, f (Fin.last 6)⟫ : ℝ)
      let μ₇ := (⟪m, f (Fin.last 6)⟫ : ℝ)
      let R := (0.15 * y ^ 2 + 6.5 * μ₇ ^ 2) / 0.03857
      let S := (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) / 0.03857
      let v := P m + (0.2 : ℝ) • P b
      let g := 20 * ‖P b‖ ^ 2 + 280 * ‖v‖ ^ 2
      let σ₀ := 12 * ‖P b‖ ^ 2 + 160 * ‖v‖ ^ 2
      0 ≤ R ∧ 0 ≤ S ∧ (1.049 + 1.30 * l) * (S + R) + 1.63 * l + 0.269 * p ^ 2 < 1 ∧
        S + R ≤ min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l ∧
        σ₀ ≤ 0.60 * g ∧ g ≤ 228 * (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) ∧
        228 * (0.15 * ‖P b‖ ^ 2 + 6.5 * ‖P m‖ ^ 2) < 8.4 ∧ g < 8.4 ∧
      ∃ T : 𝔼 →L[ℝ] 𝔼,
        (∀ ξ, T ξ = ∑ i : Fin 6, (⟪ξ, e i.castSucc⟫ : ℝ) • f i.castSucc) ∧
        (∀ ξ, T.adjoint ξ = ∑ i : Fin 6, (⟪ξ, f i.castSucc⟫ : ℝ) • e i.castSucc) ∧
        T (e (Fin.last 6)) = 0 ∧ T.adjoint (f (Fin.last 6)) = 0 ∧
        (∀ i : Fin 6, T (e i.castSucc) = f i.castSucc) ∧
        (∀ i : Fin 6, T.adjoint (f i.castSucc) = e i.castSucc) ∧
        (∀ ξ, ‖T ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪ξ, e (Fin.last 6)⟫ ^ 2) ∧
        (∀ ξ, ⟪T ξ, f (Fin.last 6)⟫ = 0) ∧
        let α₇ := α (Fin.last 6)
        let j := (0.74 : ℝ) • P b - (4.25 : ℝ) • v
        let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
        let j' := B j
        let G := ∫ ξ : 𝕊, ‖conformalField u (e (Fin.last 6)) ξ‖ ^ 2 ∂μ
        let H₀ := 396203 / 5600 - 9226893 / 409600 * Real.pi
        let 𝒟 := selfTrialDifference u e f α₇
        let 𝒜 := selfWeakCorrection u e f α₇
        let a := e (Fin.last 6)
        let b := f (Fin.last 6)
        let c : ℝ := 0.68
        let d : ℝ := 1.69
        let b₀ : ℝ := 0.10
        let m := Real.sqrt 1.1
        let Λ : ℝ := 5 - (9 / 4) * c / (1 + b₀ / 4)
        let β := α₇ * Λ / (9 / 4 * m)
        let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
        let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
        let k := fun ξ => 1 + b₀ * z ξ ^ 2
        let v := fun ξ => k ξ • T ξ
        let Z := fun ξ => z ξ • b
        let V := arrayColumn (d := 6) u v 0 b
        let P₇ := arrayColumn (d := 6) u u 0 b
        let W := fun ξ => m • V ξ + (-d / m) • P₇ ξ + β • conformalField u a ξ
        let H := shiftedJacobiForm (hShift 6) u
        let q := fun ξ => z ξ ^ 2 - 1 / 7
        let μy := ∫ ξ : 𝕊, y ξ ∂μ
        let by₀ := 14 * ∫ ξ : 𝕊, q ξ * y ξ ∂μ
        let vy := μy + 0.2 * by₀
        let h := 0.69 * by₀ - 3.5 * vy
        let K := 0.45 * by₀ + 1.5 * vy
        let w := fun ξ => h + q ξ * K
        let Y := fun ξ => w ξ • b
        let g := fun ξ : 𝔼 => (⟪ξ, j'⟫ : ℝ)
        let J := fun ξ => T j' - g ξ • u ξ
        let J₇ := arrayColumn (d := 6) u J 0 b
        let A'' := arrayColumn (d := 6) u (fun ξ => v ξ + (-d) • u ξ + α₇ • Z ξ - Y ξ - J ξ) (c • T)
        let W' := fun ξ => W ξ - m • J₇ ξ
        let S'' := (∑ i : Fin 6, H (A'' (f i.castSucc))) + H W'
        let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
        let p := fun ξ => (⟪u ξ, T j'⟫ : ℝ)
        let D := fun ξ => gradInner (homExt u) (homExt v) ξ
        let E := fun ξ => (⟪u ξ, conformalField v j' ξ⟫ : ℝ)
        let dk := fun ξ => 6 - 2 * b₀ + 24 * b₀ * z ξ ^ 2
        let X := fun ξ => 62.5 * (α₇ * z ξ - w ξ) * y ξ * p ξ +
          2 * g ξ * y ξ * (37.5 * h + (18.5 / 7 - 38.5 * z ξ ^ 2) * K - (3.5 + 7 * Λ) * α₇ * z ξ) +
          2 * 0.10 * y ξ ^ 2 * (6.25 * k ξ * g ξ - g ξ * (3 * D ξ - dk ξ * τ ξ) - E ξ)
        let 𝒳 := ∫ ξ : 𝕊, X ξ ∂μ
        let L₁ := (selfStrongTerms u e f).1
        let L₂ := (selfStrongTerms u e f).2
        let 𝒦 := selfSpreadCorrection u e f S₀
        let n := 1 - firstHarmonicMass u
        let Δ := min (5.44 * n) (3.8 * n + 4.2 * ‖sphereAverage u‖ ^ 2)
        H₀ < -0.0188 ∧
        G ≤ 1 / 7 + (linkEnergy u - 6) / 2 + 5 * ‖firstHarmonic u a‖ ^ 2 / 7 + Δ ∧
        (∀ i : Fin 6, IsLinkVariation u (A'' (f i.castSucc))) ∧
        IsLinkVariation u W' ∧ Integrable (fun ξ : 𝕊 => X ξ) μ ∧
        0 ≥ -S'' ∧ -S'' ≥ -H₀ + 𝒟 + 𝒜 + 𝒳 - 9.14 * ‖j‖ ^ 2 + L₁ + L₂ + 𝒦 := by
  rcases isometry_or_jc_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, hsq, hs, hX,
      h₆, hℓ, hl, hd, hd', hw, hV, hV', hε₀, hε, h₀, h₀', hS, hp₂, hp₀, hp₁,
      hR, hS₀, h₅, h₆', h₇, h₈, h₉, h₁₀, hjc⟩
  · exact Or.inl h
  let α₇ := α (Fin.last 6)
  obtain ⟨T, ht, ht', hT, hf, he, he', hn, ho, _, _, hneg, hD⟩ :=
    self_w_seven hu e f α₇ (hA _)
  have hG := (self_jc_axis hu.toIsSmoothLink hu.harmonic (e (Fin.last 6))).2 (e.norm_eq_one _)
  obtain ⟨_, _, _, _, _, hAE⟩ := self_ae hu e f T ht ht' hT hf α₇
  obtain ⟨hj, hnorm, _, _, _, hr⟩ :=
    self_adjacent_matched hu.toIsSmoothLink hu.harmonic e f T he hT
  obtain ⟨ha, hw', hs'', _, ix, hxy⟩ := self_af_xy hu e f T hT hf hn α₇ _ hj
  have hc := hjc T hf he' _ hj
  rw [hnorm] at hc
  have hk := (self_axes_matched hu.toIsSmoothLink hA).2.2.2.2
  refine Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, hsq, hs, hX,
    h₆, hℓ, hl, hd, hd', hw, hV, hV', hε₀, hε, h₀, h₀', hS, hp₂, hp₀, hp₁,
    self_axes_multiplier (norm_nonneg _), hR, hS₀, h₅, h₆', h₇, h₈, h₉, h₁₀,
    T, ht, ht', hT, hf, he, he', hn, ho,
    hneg, hG, ha, hw', ix, ?_⟩
  exact self_two_b_three_scalar hD hAE hs'' hxy hc hr hk

end HarmonicMap
