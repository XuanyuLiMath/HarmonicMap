module

public import HarmonicMap.SixSphere.SelfAdjusted
public import HarmonicMap.SixSphere.SelfInitialBounds
public import HarmonicMap.SixSphere.SelfInverseMoments
public import HarmonicMap.SixSphere.SelfLinearBound
public import HarmonicMap.SixSphere.SelfEvenMean

/-!
# Reduction of a stable self-link to the adjusted comparisons

III.1.2–8. A nonconstant stable link is either an isometry or admits a
single frame on which (21), the three inverse moment estimates, (EM2),
and the corrected (GC) all hold. The elimination of the second alternative
requires the subsequent scalar estimates.
-/

open MeasureTheory Metric Matrix
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- Necessary conditions on the non-isometric branch, with the linear
denominator fixed to `69.5` as in III.1.8. -/
theorem isometry_or_adjusted_comparison_self {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : 𝔼) 1, ∃ η ∈ sphere (0 : 𝔼) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : 𝔼) 1, u ξ = toEuclideanLin A ξ) ∨
    ∃ (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α x : Fin 7 → ℝ),
      IsSingularFrame u e x ∧ Antitone α ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, firstHarmonic u (e i) = α i • f i) ∧
      (∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) ∧
      let D := sixHarmonics u x
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧ linkEnergy u / (1 - D.B) - 6 < 1.8 ∧
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.2 ∧
      D.Z₀ < 2.323 ∧ 0.704 < D.s ∧ D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 2.963 ∧ spread x < 1.51 ∧
      (spread x ≤ 0.75 → IsInverseMomentConstant D.s x 0.120) ∧
      (spread x ≤ 1.35 → IsInverseMomentConstant D.s x 0.164) ∧
      IsInverseMomentConstant D.s x 0.213 ∧
      14 * ‖weightedEvenMean u‖ ^ 2 / D.t ≤ 1.2 * D.θ * D.q 2 + 0.40 * spread x * D.U ∧
      ∀ a c β γ : ℝ, 0 < β → 0 ≤ γ →
          let r := (1 - D.s) / D.t
          let h₀ := a * (4.5 - 7.1 * a)
          let b₂ := 2.25 * (1 - a) ^ 2
          let T := 2.5 * b₂ - h₀
          let L := 13.5 + 30 * a ^ 2
          let g := D.t / (1 - 8 * D.t / 27)
          let F₀ := 4 / (1 - 13 * D.z / 54) - L / 18 - 3.5 * b₂
            - 0.8 * a ^ 2 * (1 + 2 * D.z / 27)
          let F₁ := 4.2 * a ^ 2 + T * (1 + D.z / 18)
          let B := (L + 0.8 * a ^ 2 * D.z + 4.8 * a ^ 2 * D.z * (r + 1 / 18) + T * spread x
            + 4 * g / (1 - 13 * D.z / 54)) / 18
          let C := (a ^ 2 * (31.25 * wedgeMass u + 0.8 * currentDefect u) + h₀ * wedgeDefect u)
            / (D.s * D.t)
          let b := 1 - a
          let V := normalizedHarmonic u
          let v := sphereAverage u
          let Y := ∫ ξ, ⟪u ξ, v⟫ ^ 2 ∂(sphereMeasure 𝔼)
          let j := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, V ξ⟫ ∂(sphereMeasure 𝔼)
          let p := 13.5 - 4 * D.t
          let d₀ := 13.5 * D.s / p
          let MR := 2 * c * (37.5 * d₀ * D.B - 31.25 * a * √D.s * j)
            - c ^ 2 * (6.25 * (D.B + 5 * Y - 225 * D.B ^ 2 / p))
          let w := (70 * a - 15.75 * b + 37.5 * c) • V.adjoint v +
            (3.5 * a + 15.75 * b) • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
          let FM := ‖w‖ ^ 2 / (7 * 69.5 * D.t)
          let Θ := (∑ i, x i * (x i - 1) ^ 2) / (7 * spread x)
          let J := 7 / 11 + 14 / 99 * Θ
          let Q := 0.44 + 2 * γ
          let A₀ := 0.36 + 3 * γ / 11
          let H := β * B + A₀ * spread x / 18
          let G := A₀ + β * T
          let rₑ := ∑' i, (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4)
          β * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - β * F₁
            + γ * (23 / 11 - J - D.z / 66)) * D.m
            + H * (rₑ - 10 * D.q 2 - 24 * D.eStar)
            + (H - 0.10 + γ - 13 / 44 * Q * (x 0 - 1)) * D.rOdd + G * D.deltaPhi
            + β * (C + (MR / (D.s * D.t) + FM))
            + (∑' i, ((0.3 + γ) * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
                + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
                   - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
                + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)))
            ≤ 0.66 + 14 / 11 * γ := by
  rcases isometry_or_matched_bounds_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hB', hZ, hs, hw, hX, hd⟩
  · exact Or.inl h
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have ht0 : 6 < linkEnergy u := sub_pos.mp ht
  have hz : (sixHarmonics u x).z < 2.323 := by
    apply lt_of_le_of_lt _ hZ
    exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))) hs0.le
  obtain ⟨hI, hII, hIII⟩ := self_inverse_moment_table hx h7
    (fun i => (hF.antitone (Fin.zero_le i)).trans hX.le) hs.le
  refine Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hB', hZ,
    hs, hw, hX, hd, hI, hII, hIII hd.le,
    self_even_mean_le hu.toIsSmoothLink hu.harmonic hF hs0 ht0 hX.le hd.le, ?_⟩
  intro a c β γ hβ hγ
  exact self_adjusted_gc hu hF hs0 ht0 ht' hz (by norm_num : (0 : ℝ) < 69.5)
    (isLinearBound_self hu hs ht0 ht') a c hβ hγ

end HarmonicMap
