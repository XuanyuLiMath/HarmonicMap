module

public import HarmonicMap.SixSphere.SelfZA
public import HarmonicMap.SixSphere.SelfZProducts
public import HarmonicMap.SixSphere.SelfZCurrent
public import HarmonicMap.SixSphere.SelfZEven
import HarmonicMap.SixSphere.EvenSums

/-!
# Diagonal comparison with the even exterior product

III.1.13, `main.tex` lines 7598–7681. In (ZB), keep the projection costs
explicit and use the exact vanishing of the current for a single axis.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}

/-- The diagonal gain and its first and third harmonic payments in units of
`t` times (GC). The second choice of coefficients includes the zero trial. -/
theorem self_zb (hu : IsSmoothLink 6 6 u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 < 1.8)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (hw : (sixHarmonics u x).w ≤ (sixHarmonics u x).z * (1 / 8 + 1.75 * (sixHarmonics u x).eStar))
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (U : TestCoeffs) (ha : U.a = 0.58)
    (hp : ∀ i, 0 ≤ U.p i) (hp' : ∀ i, U.p i ≤ 0.22) (hp0 : ∀ i, 1 < x i → U.p i = 0)
    (hS : ∑ i, x i * U.p i ≤ 0.05) (hT : ∑ i, x i * U.p i ^ 2 ≤ 0.007)
    {A B C : ℝ}
    (hc : (A = 1.631 ∧ B = 1.435 ∧ C = 0.586) ∨ (A = 1.731 ∧ B = 1.13 ∧ C = 0.685 ∧
      ∃ i, ∀ j, j ≠ i → U.p j = 0)) :
    let D := sixHarmonics u x
    let k : ℝ := 391 / 261
    let R := 13.5 * (1 + k) / 7
    let ρ := 2.25 * 0.42 * k
    let H := 2.25 * k ^ 2
    let d₀ := 13.5 * D.s / (13.5 - 4 * D.t)
    let L := fun i => x i * U.p i
    let N := fun i => x i * U.p i ^ 2
    let S := ∑ i, L i
    let T := ∑ i, N i
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let Z := ∑ i, (1.14 * (1 - x i) * L i - (2.489 + A * x i) * N i)
    let W := corrMap u e U
    let V := normalizedHarmonic u
    let P := fun M : 𝔼 →L[ℝ] 𝔼 =>
      ∫ ξ, (‖M ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪M ξ, evenPart u ξ⟫ ^ 2) ∂μ
    let I := (4.5 * k - 5) * (∫ ξ, currentPairing (d := 6) u (fun ζ => W ζ) W ξ ∂μ)
    let ZA := 2 * (R * d₀ * S - ∑ i, L i * (0.58 * (5.5 + 5 * Y i) + ρ * G i)) -
      (∑ i, N i * (5.5 + 5 * Y i + H * G i)) - I + R ^ 2 * D.s * S ^ 2 / (13.5 - 4 * D.t)
    D.s * (C * S ^ 2 + Z) +
      D.t * ((0.293 + 0.255 * min 0.44 (D.t / 0.932)) * S - (B + 0.139) * T -
      0.22 * D.q 2 -
      11.4 * S * D.eStar - (0.176 * D.eStar + 0.41 * √(D.eStar * D.q 2) + 0.67 * D.U)) -
      1.065 * evenContractionMass u ≤ 0.4 * (ZA + 26.25 * (P (U.a • V + W) - P (U.a • V))) := by
  intro D k R ρ H d₀ L N S T Y G Z W V P I ZA
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hE : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hq : 0 ≤ D.q 2 := by
    rw [sixHarmonics_q (by decide : 2 ≠ 1)]
    exact div_nonneg (degreeMass_nonneg u _) ht0.le
  have hx (i : Fin 7) : 0 ≤ x i := by
    rw [← normSq_normalizedHarmonic_basis hF hs]
    exact sq_nonneg _
  have hL (i : Fin 7) : 0 ≤ L i := mul_nonneg (hx i) (hp i)
  have hN (i : Fin 7) : 0 ≤ N i := mul_nonneg (hx i) (sq_nonneg _)
  have hST : T ≤ 0.22 * S := by
    unfold S T
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := mul_le_mul_of_nonneg_right (hp' i) (hL i)
    unfold L at h
    unfold N L
    linarith only [h]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hL i
  change S ≤ 0.05 at hS
  change T ≤ 0.007 at hT
  have hQE : (4 * S + 2.4 * T) * D.q 2 + (9.62 * S + 1.86 * T) * D.eStar ≤
      0.22 * D.q 2 + 11.4 * S * D.eStar :=
    add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hS, hT]) hq)
      (mul_le_mul_of_nonneg_right (by linarith only [hST, hS0]) hE)
  let a' := fun i => 0.4 * (2 * ρ * L i + H * N i)
  have ha' (i : Fin 7) : 0 ≤ a' i := by
    have hl := hL i
    have hn := hN i
    unfold a' ρ H k
    positivity
  have hasum : ∑ i, a' i ≤ 0.0709 := by
    unfold a'
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change 0.4 * (2 * ρ * S + H * T) ≤ _
    unfold ρ H k
    linarith only [hS, hT]
  let J := fun i => -(α i ^ 2) / 7 + ∑' j : ℕ, ((j : ℝ) + 7) *
    harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)
  obtain ⟨δ, hc', hi⟩ : ∃ δ : ℝ,
      ((δ = 4.5 * (391 / 261) - 5 ∧ A = 1.631 ∧ B = 1.435 ∧ C = 0.586) ∨
       (δ = 0 ∧ A = 1.731 ∧ B = 1.13 ∧ C = 0.685)) ∧
      I ≤ δ * (D.s * S ^ 2 / 7 + ∑ i, N i * J i) := by
    rcases hc with h | ⟨h₁, h₂, h₃, h₄⟩
    · refine ⟨4.5 * k - 5, Or.inl ⟨rfl, h⟩, ?_⟩
      exact mul_le_mul_of_nonneg_left (self_z_current hu hF hs hA U) (by unfold k; norm_num)
    · refine ⟨0, Or.inr ⟨rfl, h₁, h₂, h₃⟩, ?_⟩
      have hz := self_z_current_single (u := u) (e := e) U h₄
      change (∫ ξ, currentPairing (d := 6) u (fun ζ => W ζ) W ξ ∂μ) = 0 at hz
      unfold I
      rw [hz, mul_zero, zero_mul]
  let g := fun (i : Fin 7) (ξ : 𝔼) => (⟪ξ, e i⟫ : ℝ) • evenPart u ξ
  let M := ∑ i, L i * (degreeMass (g i) 1 + degreeMass (g i) 3)
  let Q := ∑ i, a' i * (-17.3 * degreeMass (g i) 1 + 27.7 * degreeMass (g i) 3)
  have heven : 4.50 * M - 1.065 * evenContractionMass u ≤
      26.25 * 0.4 * (P (U.a • V + W) - P (U.a • V)) := self_z_even hu hF hs U ha hp hp'
  have hprod : -(0.176 * D.eStar + 0.41 * √(D.eStar * D.q 2) + 0.67 * D.U) ≤
      Q / D.t := self_z_products (x := x) hu ht e ha' hasum
  rw [le_div_iff₀ ht0] at hprod
  have hza : D.s * (C * S ^ 2 + Z) +
      D.t * ((0.293 + 0.255 * min 0.44 (D.t / 0.932)) * S - (B + 0.139) * T -
      (4 * S + 2.4 * T) * D.q 2 - (9.62 * S + 1.86 * T) * D.eStar) + Q ≤
      0.4 * (2 * (R * d₀ * S - ∑ i, L i * (0.58 * (5.5 + 5 * Y i) + ρ * G i)) -
        (∑ i, N i * (5.5 + 5 * Y i + H * G i)) -
        δ * (D.s * S ^ 2 / 7 + ∑ i, N i * J i) + R ^ 2 * D.s * S ^ 2 / (13.5 - 4 * D.t)) +
      4.5 * M := self_za hu hharm hF hs ht ht' he' hw hA hp hp' hp0 hc'
  unfold ZA
  linarith only [hza, hi, heven, hprod, mul_le_mul_of_nonneg_left hQE ht0.le]

end HarmonicMap
