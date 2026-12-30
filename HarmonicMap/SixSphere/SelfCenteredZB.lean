module

public import HarmonicMap.SixSphere.SelfCenteredChange
public import HarmonicMap.SixSphere.SelfCenteredWeights
public import HarmonicMap.SixSphere.SelfCenteredNegative
public import HarmonicMap.SixSphere.SelfCenteredPositive
public import HarmonicMap.SixSphere.SelfCenteredProducts
public import HarmonicMap.SixSphere.SelfZCurrent
import HarmonicMap.SixSphere.AngularFrame

/-!
# Restoring the even exterior product for signed entries

III.1.14, `main.tex` lines 7899–7981. The current estimate has no
sign restriction. Its trace term vanishes for the centered correction.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}

/-- The centered diagonal bound after all harmonic product costs. -/
theorem self_centered_zb (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0.932 ≤ firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hX : x 0 ≤ 1.89) (U : TestCoeffs) (ha : U.a = 0.58)
    (hp : ∀ i, -0.026 ≤ U.p i) (hp' : ∀ i, U.p i ≤ 0.10)
    (h₆ : 0.45 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.20) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp₆ : ∀ i : Fin 6, U.p i.castSucc = -τ * (x i.castSucc - (7 - x (Fin.last 6)) / 6) /
      x i.castSucc) (hp₇ : U.p (Fin.last 6) = 0)
    (hP : ∑ i, max (x i * U.p i) 0 ≤ 0.065)
    (hm : τ * ((7 - x (Fin.last 6)) / 6 - x 5) ≤ 0.045)
    (hT : ∑ i, x i * U.p i ^ 2 ≤ 0.00475) :
    let l := x (Fin.last 6)
    let y := (7 - l) / 6
    let v := spread x - (1 - l) ^ 2 / 6
    let r := fun i : Fin 6 => x i.castSucc - y
    let Lpos := ∑ i, max (r i) 0
    let B := ∑ i, max (r i) 0 ^ 2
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
    let W := corrMap u e U
    let V := normalizedHarmonic u
    let P := fun M : 𝔼 →L[ℝ] 𝔼 =>
      ∫ ξ, (‖M ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪M ξ, evenPart u ξ⟫ ^ 2) ∂μ
    let I := (4.5 * k - 5) * (∫ ξ, currentPairing (d := 6) u (fun ζ => W ζ) W ξ ∂μ)
    let ZA := 2 * (R * d₀ * S - ∑ i, L i * (0.58 * (5.5 + 5 * Y i) + ρ * G i)) -
      (∑ i, N i * (5.5 + 5 * Y i + H * G i)) - I + R ^ 2 * D.s * S ^ 2 / (13.5 - 4 * D.t)
    D.s * ((7.98 * τ - 11.42 * τ ^ 2) * v - 2.489 * T +
        0.308 * τ * (B + (y - 1) * Lpos)) -
      D.t * (τ * (0.585 * Lpos + 0.13 * (y - x 5)) + 1.58 * T +
        (0.242 + 0.116 * D.θ) * D.q 2 + 0.55 * D.eStar +
        0.651 * √(D.eStar * D.q 2) + 1.64 * D.U) -
      0.924 * evenContractionMass u ≤ 0.4 * (ZA + 26.25 * (P (U.a • V + W) - P (U.a • V))) := by
  intro l y v r Lpos B D k R ρ H d₀ L N S T Y G W V P I ZA
  have hs0 : 0 < firstHarmonicMass u := lt_of_lt_of_le (by norm_num) hs
  have ht0 : 0 < D.t := sub_pos.mpr ht
  obtain ⟨hx, hsum, -⟩ := frame_facts hF hs0
  have hx' (i : Fin 7) : x i ≤ 1.89 := (hF.antitone (Fin.zero_le i)).trans hX
  obtain ⟨hS, hpos, hneg, -⟩ := self_centered_moments hF.antitone hsum h₆ hl hτ hp₆ hp₇ D.s
  change S = 0 at hS
  have hN : ∑ i, max (-(x i * U.p i)) 0 ≤ 0.065 :=
    hneg.le.trans (hpos.ge.trans hP)
  obtain ⟨hW, hw, hwx, hw', -⟩ := self_centered_weights e hx hsum hx' U hp hN
  let a' := fun i => max (0.4 * (2 * ρ * L i + H * N i)) 0
  have hasum : ∑ i, a' i ≤ 0.0833 := by
    have hr : 0 ≤ ρ := by unfold ρ k; norm_num
    have hh : 0 ≤ H := by unfold H; positivity
    calc
      _ ≤ ∑ i, 0.4 * (2 * ρ * max (L i) 0 + H * N i) := by
        refine Finset.sum_le_sum fun i _ => max_le ?_ ?_
        · exact mul_le_mul_of_nonneg_left
            (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left _ _)
              (by positivity : 0 ≤ 2 * ρ)) _) (by norm_num)
        · have hn : 0 ≤ N i := mul_nonneg (hx i) (sq_nonneg _)
          have hl' : 0 ≤ max (L i) 0 := le_max_right _ _
          positivity
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        unfold ρ H k L N
        linarith only [hP, hT]
  let J := fun i => -(α i ^ 2) / 7 + ∑' j : ℕ, ((j : ℝ) + 7) *
    harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)
  have hi : I ≤ (4.5 * k - 5) * (D.s * S ^ 2 / 7 + ∑ i, N i * J i) :=
    mul_le_mul_of_nonneg_left (self_z_current hu hF hs0 hA U) (by unfold k; norm_num)
  have hc := self_centered_change hu hharm hF hs ht hA hp hp' h₆ hl hτ hp₆ hp₇ hP hm hT
  have heven := self_centered_positive hu hF hs0 U ha hp hp'
  have hcost := self_centered_negative hu hF hs0 ht hW hw hwx hw'
  have hprod := self_centered_products (x := x) hu ht e (a := a') (fun _ => le_max_right _ _) hasum
  dsimp only at hprod heven hc hcost
  rw [le_div_iff₀ ht0] at hprod
  unfold ZA
  rw [hS] at hi ⊢
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero, zero_add] at hi ⊢
  unfold a' ρ H k L N at hprod
  unfold N J k at hi
  unfold T L N Y G ρ H k v B Lpos r y l P V W
  linarith only [hi, hc, heven, hprod, hcost]

end HarmonicMap
