module

public import HarmonicMap.SixSphere.SelfGD
public import HarmonicMap.SixSphere.SelfGCScalar
public import HarmonicMap.SixSphere.SelfEvenSum
public import HarmonicMap.SixSphere.SelfOddSum
public import HarmonicMap.SixSphere.SelfCubicMass
public import HarmonicMap.SixSphere.EvenSums

/-!
# The comparison with selectable coefficients

III.1.7, `main.tex` lines 5888–5925. The two spectral identities give
opposite bounds on the same cubic pairing. Its coefficient after adding
the cubic mass bound is `0.44 + 2 γ`.
-/

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}

/-- Keep the full difference in (TC1) available for (JW). -/
theorem self_gc_of_gd_reserve (hu : IsStableLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) {F₀ F₁ B T C : ℝ}
    (hgd : let D := sixHarmonics u x
           F₀ - F₁ * D.m + B * (1 - 18 * ((1 - D.s) / D.t)) + T * D.deltaPhi + C ≤ 0) :
    let D := sixHarmonics u x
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
      + (H - 0.10 + γ - 13 / 44 * Q * (x 0 - 1)) * D.rOdd + G * D.deltaPhi + β * C
      + (∑' i, ((0.3 + γ) * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
          + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
             - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
          + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)))
      ≤ 0.66 + 14 / 11 * γ - (11.7 * (6 / 13 * D.q 3 - D.M 3) -
        (0.44 * (9 * weightedPair u 1 / (linkEnergy u - 6)) -
          0.308 * (1 - spreadGain x) * D.m)) := by
  intro D Θ J Q A₀ H G rₑ
  let r := (1 - D.s) / D.t
  dsimp only at hgd
  have hu' := hu.toIsSmoothLink
  have hcm := (self_cubic_mass hu' hF hs ht).2.trans
    (mul_le_mul_of_nonneg_left (self_q_three_le_odd_mass (x := x) hu' ht) (by norm_num))
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hs0 : 0 < D.s := hs
  have h := self_gc_scalar hβ.le hγ (self_kE_split D hs0 ht0)
    (self_odd_mass_eq (x := x) hu' ht)
    (self_spectral_even_le_reserve hu' hu.harmonic hF hs ht)
    (self_cubic_even_le hu' hu.harmonic hF hs ht) hcm hgd
  obtain ⟨hM, hL, hN, hC⟩ := self_spectral_summable hu' hu.harmonic hF hs
  have hS := self_gc_even_sum D (self_spectral_parseval (x := x) hu' ht).2.summable
    hM hL hN hC γ Q
  have he : 1 - 18 * r = D.rOdd - 24 * D.eStar - 10 * D.q 2 + rₑ := by
    have hw : r = D.w / D.z := by
      change (1 - D.s) / D.t = (1 - D.s) / D.s / (D.t / D.s)
      field_simp
    rw [hw]
    exact (even_degree_identity (x := x) hu' hs ht).1
  rw [← hS]
  change β * F₀ + (0.852 + 0.308 * spreadGain x - 0.02 * D.z - β * F₁
    + γ * (23 / 11 - J - D.z / 66)) * D.m + H * (1 - 18 * r)
    + (-0.10 + γ - 13 / 44 * Q * (x 0 - 1)) * D.rOdd + G * D.deltaPhi + β * C
    + _ ≤ _ at h
  rw [he] at h
  linear_combination h

/-- The spectral step of (GC) accepts an upper bound on the full cost, so
that the gains (MR) and (FM) can be included before the series are split. -/
theorem self_gc_of_gd (hu : IsStableLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) {F₀ F₁ B T C : ℝ}
    (hgd : let D := sixHarmonics u x
           F₀ - F₁ * D.m + B * (1 - 18 * ((1 - D.s) / D.t)) + T * D.deltaPhi + C ≤ 0) :
    let D := sixHarmonics u x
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
      + (H - 0.10 + γ - 13 / 44 * Q * (x 0 - 1)) * D.rOdd + G * D.deltaPhi + β * C
      + (∑' i, ((0.3 + γ) * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
          + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
             - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
          + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)))
      ≤ 0.66 + 14 / 11 * γ := by
  have h := self_gc_of_gd_reserve hu hF hs ht hβ hγ (F₀ := F₀) (F₁ := F₁)
    (B := B) (T := T) (C := C) hgd
  exact h.trans (sub_le_self _ (sub_nonneg.mpr (self_third_estimates
    hu.toIsSmoothLink hF hs ht).2.2))

/-- **III.1.7, (GC)**, with the odd and even reserves separated. -/
theorem self_gc (hu : IsStableLink 6 6 u) (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hz : (sixHarmonics u x).z < 2.323)
    {a : ℝ} (ha : 0 < a) (hc : 0 ≤ 4.5 * (20 / 9 - (1 - a) / a) - 5)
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
      + (H - 0.10 + γ - 13 / 44 * Q * (x 0 - 1)) * D.rOdd + G * D.deltaPhi + β * C
      + (∑' i, ((0.3 + γ) * (sphericalEigenvalue 6 (2 * i) - 6) * D.q (2 * i)
          + (13 / 44 * Q * (sphericalEigenvalue 6 (2 * i) - 24)
             - 0.4 * sphericalEigenvalue 6 (2 * i) - 2.1) * D.M (2 * i)
          + 9 / 22 * Q * (cDegree (2 * i) - 22) * D.N (2 * i)))
      ≤ 0.66 + 14 / 11 * γ := by
  intro D r h₀ b₂ T L g F₀ F₁ B C Θ J Q A₀ H G rₑ
  exact self_gc_of_gd hu hF hs ht hβ hγ (F₀ := F₀) (F₁ := F₁) (B := B) (T := T)
    (C := C) (self_gd hu hF hA hs ht ht' hz ha hc)

end HarmonicMap
