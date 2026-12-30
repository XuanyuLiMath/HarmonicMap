module

public import HarmonicMap.SixSphere.SelfFM
public import HarmonicMap.SixSphere.SelfGC

/-!
# The scalar comparison with both physical corrections

III.1.7, `main.tex` lines 5888–5969. Apply the mean and linear variations
to the same shifted trace before using the two spectral identities.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem self_adjusted_scalar {s t p a c j Y B Z Df H : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hp : 0 < p) (hDf : 0 < Df)
    (h : 0 ≤ H + 2 * (c / √s) * (31.25 * (a * j)) + (c / √s) ^ 2 * (6.25 * (B + 5 * Y))
      - (13.5 * √s + 37.5 * (c / √s) * B) ^ 2 / p - Z / (7 * Df)) :
    let d₀ := 13.5 * s / p
    let MR := 2 * c * (37.5 * d₀ * B - 31.25 * a * √s * j)
      - c ^ 2 * (6.25 * (B + 5 * Y - 225 * B ^ 2 / p))
    MR / (s * t) + Z / (7 * Df * t) ≤ (H - 13.5 ^ 2 * s / p) / t := by
  intro d₀ MR
  have he : (H - 13.5 ^ 2 * s / p) / t - (MR / (s * t) + Z / (7 * Df * t)) =
      (H + 2 * (c / √s) * (31.25 * (a * j)) + (c / √s) ^ 2 * (6.25 * (B + 5 * Y))
        - (13.5 * √s + 37.5 * (c / √s) * B) ^ 2 / p - Z / (7 * Df)) / t := by
    dsimp only [MR, d₀]
    have hs' : 0 < √s := Real.sqrt_pos.mpr hs
    generalize hρ : √s = ρ at *
    have hρ₂ : s = ρ ^ 2 := by rw [← hρ, Real.sq_sqrt hs.le]
    rw [hρ₂]
    field_simp
    ring
  rw [← sub_nonneg, he]
  exact div_nonneg h ht.le

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

/-- **(GC) with (MR) and (FM)**. The expression for the projected mean cost
uses the unnormalized mean, so the same theorem applies when the mean vanishes. -/
theorem self_adjusted_gc_reserve (hu : IsStableLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hz : (sixHarmonics u x).z < 2.323)
    {Df : ℝ} (hDf : 0 < Df) (hlin : IsLinearBound u 6 Df) (a c : ℝ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) :
    let D := sixHarmonics u x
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
    let Y := ∫ ξ, ⟪u ξ, v⟫ ^ 2 ∂μ
    let j := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, V ξ⟫ ∂μ
    let p := 13.5 - 4 * D.t
    let d₀ := 13.5 * D.s / p
    let MR := 2 * c * (37.5 * d₀ * D.B - 31.25 * a * √D.s * j)
      - c ^ 2 * (6.25 * (D.B + 5 * Y - 225 * D.B ^ 2 / p))
    let w := (70 * a - 15.75 * b + 37.5 * c) • V.adjoint v +
      (3.5 * a + 15.75 * b) • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let FM := ‖w‖ ^ 2 / (7 * Df * D.t)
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
      ≤ 0.66 + 14 / 11 * γ - (11.7 * (6 / 13 * D.q 3 - D.M 3) -
        (0.44 * (9 * weightedPair u 1 / (linkEnergy u - 6)) -
          0.308 * (1 - spreadGain x) * D.m)) := by
  intro D r h₀ b₂ T L g F₀ F₁ B C b V v Y j p d₀ MR w FM Θ J Q A₀ H G rₑ
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hp : 0 < p := by
    change 0 < 13.5 - 4 * (linkEnergy u - 6)
    linarith
  let H₀ := reducedTrace (d := 6) 6 (hShift 6) u (fun ξ => (a • V) ξ) (b • V)
  have hgain : MR / (D.s * D.t) + FM ≤ (H₀ - 13.5 ^ 2 * D.s / p) / D.t :=
    self_adjusted_scalar (H := H₀) (B := D.B) (Z := ‖w‖ ^ 2) (Y := Y)
      (j := j) (a := a) (c := c) hs ht0 hp hDf (self_mean_linear hu hF hs ht' hDf hlin a c)
  have he : F₀ - F₁ * D.m + B * (1 - 18 * r) + T * D.deltaPhi + C =
      -((H₀ - 13.5 ^ 2 * D.s / p) / D.t) :=
    self_gd_eq hu.toIsSmoothLink hu.harmonic hF hs ht ht' hz a
  have hgd : F₀ - F₁ * D.m + B * (1 - 18 * r) + T * D.deltaPhi
      + (C + (MR / (D.s * D.t) + FM)) ≤ 0 := by
    rw [← add_assoc, he]
    linarith only [hgain]
  exact self_gc_of_gd_reserve hu hF hs ht hβ hγ (F₀ := F₀) (F₁ := F₁) (B := B) (T := T)
    (C := C + (MR / (D.s * D.t) + FM)) hgd

/-- **(GC) with (MR) and (FM)**. The expression for the projected mean cost
uses the unnormalized mean, so the same theorem applies when the mean vanishes. -/
theorem self_adjusted_gc (hu : IsStableLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hz : (sixHarmonics u x).z < 2.323)
    {Df : ℝ} (hDf : 0 < Df) (hlin : IsLinearBound u 6 Df) (a c : ℝ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) :
    let D := sixHarmonics u x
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
    let Y := ∫ ξ, ⟪u ξ, v⟫ ^ 2 ∂μ
    let j := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, V ξ⟫ ∂μ
    let p := 13.5 - 4 * D.t
    let d₀ := 13.5 * D.s / p
    let MR := 2 * c * (37.5 * d₀ * D.B - 31.25 * a * √D.s * j)
      - c ^ 2 * (6.25 * (D.B + 5 * Y - 225 * D.B ^ 2 / p))
    let w := (70 * a - 15.75 * b + 37.5 * c) • V.adjoint v +
      (3.5 * a + 15.75 * b) • (firstHarmonic (evenContraction u)).adjoint (1 : ℝ)
    let FM := ‖w‖ ^ 2 / (7 * Df * D.t)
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
  have h := self_adjusted_gc_reserve hu hF hs ht ht' hz hDf hlin a c hβ hγ
  exact h.trans (sub_le_self _ (sub_nonneg.mpr (self_third_estimates
    hu.toIsSmoothLink hF hs ht).2.2))

end HarmonicMap
