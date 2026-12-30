module

public import HarmonicMap.SixSphere.TestGain

/-!
# The mean coefficient in the adjusted comparison

III.1.7, `main.tex` lines 6005–6031. Keep the unnormalized mean in (MR)
and separate its first-harmonic square and its mixed pairing. The error
in the lower bound is a nonnegative multiple of the height estimate.
-/

open MeasureTheory
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

private theorem self_mean_coeff_scalar {s t β B F Y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ht' : t < 1.8) (hβ : 0 ≤ β) (hY : Y ≤ s * F + (1 - s) * B)
    (j a c A : ℝ) :
    let p := 13.5 - 4 * t
    let d₀ := 13.5 * s / p
    let MR := 2 * c * (37.5 * d₀ * B - 31.25 * a * √s * j)
      - c ^ 2 * (6.25 * (B + 5 * Y - 225 * B ^ 2 / p))
    let w := (1 - s) / s
    let z := t / s
    let eStar := B / t
    let g := t / (1 - 8 * t / 27)
    let Lc := 62.5 * β * a * c
    let mc := A + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
      - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * eStar * (1 + 8 * g / 27))
    mc * B - Lc * (j / √s - B) - 31.25 * β * c ^ 2 * F ≤ A * B + β * (MR / s) := by
  intro p d₀ MR w z eStar g Lc mc
  have hp : 0 < p := by unfold p; linarith only [ht']
  have hg : 1 + 8 * g / 27 = 13.5 / p := by
    have h : 0 < 1 - 8 * t / 27 := by linarith only [ht']
    have hgt : g * (1 - 8 * t / 27) = t := div_mul_cancel₀ t h.ne'
    rw [eq_div_iff hp.ne']
    unfold p
    linarith only [hgt]
  have hc : 32 * c / 9 * g = 12 * c * (13.5 / p - 1) := by
    rw [← hg]
    ring
  have hz : z * eStar = B / s := by
    unfold z eStar
    field_simp
  have hj : j / √s = √s * j / s := by
    have hs' := Real.sqrt_pos.mpr hs
    field_simp
    rw [Real.sq_sqrt hs.le]
  have he : A * B + β * (MR / s) -
      (mc * B - Lc * (j / √s - B) - 31.25 * β * c ^ 2 * F) =
      31.25 * β * c ^ 2 / s * (s * F + (1 - s) * B - Y) := by
    dsimp only [mc, MR, Lc, w, d₀]
    rw [hc, hg, mul_assoc (50 / 3 * c ^ 2) z eStar, hz, hj]
    field_simp
    ring
  rw [← sub_nonneg, he]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hY)

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **III.1.7, (MC)** in units of `t` times (GC). The mixed term with `j`
and the linear square `F` are retained for the subsequent completions.
No division by the mean mass `B` is needed. -/
theorem self_mean_coeff {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 < 1.8)
    {β : ℝ} (hβ : 0 ≤ β) (a c H G L₀ γ : ℝ) :
    let s := firstHarmonicMass u
    let t := linkEnergy u - 6
    let V := normalizedHarmonic u
    let v := sphereAverage u
    let B := ‖v‖ ^ 2
    let F := ∫ ξ, ⟪V ξ, v⟫ ^ 2 ∂(sphereMeasure 𝔼)
    let Y := ∫ ξ, ⟪u ξ, v⟫ ^ 2 ∂(sphereMeasure 𝔼)
    let j := ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, V ξ⟫ ∂(sphereMeasure 𝔼)
    let p := 13.5 - 4 * t
    let d₀ := 13.5 * s / p
    let MR := 2 * c * (37.5 * d₀ * B - 31.25 * a * √s * j)
      - c ^ 2 * (6.25 * (B + 5 * Y - 225 * B ^ 2 / p))
    let w := (1 - s) / s
    let z := t / s
    let eStar := B / t
    let g := t / (1 - 8 * t / 27)
    let Lc := 62.5 * β * a * c
    let mc := -24 * H - 6 * (0.3 + γ) + 61.25 * L₀ - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * eStar * (1 + 8 * g / 27))
    mc * B - Lc * (j / √s - B) - 31.25 * β * c ^ 2 * F ≤
      (-24 * H - 6 * (0.3 + γ) + 61.25 * L₀ - 6 * G) * B + β * (MR / s) := by
  intro s t V v B F Y j p d₀ MR w z eStar g Lc mc
  exact self_mean_coeff_scalar hs (sub_pos.mpr ht) ht' hβ (integral_sq_link_le hu hs v).1
    j a c (-24 * H - 6 * (0.3 + γ) + 61.25 * L₀ - 6 * G)

end HarmonicMap
