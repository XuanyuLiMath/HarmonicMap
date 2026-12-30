module

public import HarmonicMap.SixSphere.SelfCenteredRows
public import HarmonicMap.SixSphere.SelfCenteredSigns
public import HarmonicMap.SixSphere.SelfCenteredCost
public import HarmonicMap.SixSphere.SelfCenteredMoments
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.EvenSums

/-!
# Centered diagonal variation in the smooth case

III.1.14, `main.tex` lines 7899–7933. Use the zero sum of the
signed entries, and keep the harmonic products for the even estimate.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}

/-- The signed diagonal gain before compensating the even products. -/
theorem self_centered_change (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0.932 ≤ firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    {p : Fin 7 → ℝ} (hp : ∀ i, -0.026 ≤ p i) (hp' : ∀ i, p i ≤ 0.10)
    (h₆ : 0.45 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.20) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp₆ : ∀ i : Fin 6, p i.castSucc = -τ * (x i.castSucc - (7 - x (Fin.last 6)) / 6) /
      x i.castSucc) (hp₇ : p (Fin.last 6) = 0)
    (hP : ∑ i, max (x i * p i) 0 ≤ 0.065)
    (hm : τ * ((7 - x (Fin.last 6)) / 6 - x 5) ≤ 0.045)
    (hT : ∑ i, x i * p i ^ 2 ≤ 0.00475) :
    let l := x (Fin.last 6)
    let y := (7 - l) / 6
    let v := spread x - (1 - l) ^ 2 / 6
    let r := fun i : Fin 6 => x i.castSucc - y
    let Lpos := ∑ i, max (r i) 0
    let B := ∑ i, max (r i) 0 ^ 2
    let D := sixHarmonics u x
    let k : ℝ := 391 / 261
    let ρ := 2.25 * 0.42 * k
    let H := 2.25 * k ^ 2
    let L := fun i => x i * p i
    let N := fun i => x i * p i ^ 2
    let δ := 4.5 * k - 5
    let T := ∑ i, N i
    let a' := fun i => max (0.4 * (2 * ρ * L i + H * N i)) 0
    let g := fun (i : Fin 7) (ξ : 𝔼) => (⟪ξ, e i⟫ : ℝ) • evenPart u ξ
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let J := fun i => -(α i ^ 2) / 7 + ∑' j : ℕ, ((j : ℝ) + 7) *
      harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)
    D.s * ((7.98 * τ - 11.42 * τ ^ 2) * v - 2.489 * T +
        0.308 * τ * (B + (y - 1) * Lpos)) -
      D.t * (τ * (0.585 * Lpos + 0.13 * (y - x 5)) + 1.58 * T +
        0.094 * D.q 2 + 0.207 * D.eStar) +
      (∑ i, a' i * (-13.8 * degreeMass (g i) 1 + 31.2 * degreeMass (g i) 3)) ≤
      0.4 * (-(2 * ∑ i, L i * (0.58 * (5.5 + 5 * Y i) + ρ * G i)) -
        (∑ i, N i * (5.5 + 5 * Y i + H * G i)) - δ * (∑ i, N i * J i)) +
      12.18 * 0.69 * (∑ i, max (L i) 0 * (degreeMass (g i) 1 + degreeMass (g i) 3)) := by
  intro l y v r Lpos B D k ρ H L N δ T a' g Y G J
  have hs0 : 0 < firstHarmonicMass u := lt_of_lt_of_le (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  obtain ⟨hv, hm0, hmax, hneg⟩ := self_centered_signs hF.antitone hsum h₆ hl hτ hp₆ hp₇ hs
  obtain ⟨hS, hL, hN, hlin, hsq, hgain⟩ :=
    self_centered_moments hF.antitone hsum h₆ hl hτ hp₆ hp₇ D.s
  have hrow := self_centered_rows hu hharm hF hs0 ht hA hp hp' hneg hmax hS
  dsimp only at hrow
  rw [hgain, hN, hlin, hsq] at hrow
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)
  have hL0 : 0 ≤ τ * Lpos := (Finset.sum_nonneg fun i _ => le_max_right (x i * p i) 0).trans hL.le
  have hL' : τ * Lpos ≤ 0.065 := hL.ge.trans hP
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  let a := D.w / D.z
  have ha : 1 - D.s = D.t * a := by
    change 1 - D.s = D.t * ((1 - D.s) / D.s / (D.t / D.s))
    have hsD : 0 < D.s := hs0
    field_simp
  obtain ⟨hdeg, -, -, hq, ho⟩ := even_degree_identity (x := x) hu hs0 ht
  have hr' : a ≤ 1 / 18 + 5 * D.q 2 / 9 + 4 * D.eStar / 3 := by
    have heven : 0 ≤ ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4) :=
      tsum_nonneg fun i => mul_nonneg
        (sub_nonneg.mpr (le_trans (by norm_num) (sphericalEigenvalue_six_ge (by omega)))) (hq _)
    unfold a
    unfold D at heven ⊢
    linarith only [hdeg, ho, heven]
  have hc := self_centered_cost (hq 2) he hr' hL0 hL' hm0 hm hT0 hT
  dsimp only at hc
  have hc' := mul_le_mul_of_nonneg_left hc ht0.le
  have h0 : 0 ≤ D.s * τ * v := mul_nonneg (mul_nonneg hs0.le hτ) hv
  rw [ha, show (sixHarmonics u x).R₀ = 1 + 6 * D.eStar from rfl] at hrow
  unfold T a' L N δ H ρ k v B Lpos r y l Y G J g
  unfold T N Lpos r y l at hc'
  unfold v l at h0
  linarith only [hrow, hc', h0]

end HarmonicMap
