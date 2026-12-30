module

public import HarmonicMap.SixSphere.SelfRotationSNThree
public import HarmonicMap.SixSphere.SelfG15Slice
public import HarmonicMap.Defs.SixSphereComparison
import HarmonicMap.SixSphere.SelfG15Loss
import HarmonicMap.SixSphere.SelfG15Theta
import HarmonicMap.SixSphere.SelfG15QFour

/-!
# The degree-two contribution to (J10)

III.1.23, `main.tex` lines 9696–9751. Combine the scalar coupling of
degrees two and four with the normalized rotation estimate (SN3).
Complete a square against the remaining degree-four mass.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

private theorem fifteen_degree_two_square {q p K : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hK : 0 < K) (A : ℝ) :
    A * Real.sqrt (q * p) ≤ A ^ 2 / (4 * K) * q + K * p := by
  have h := sq_nonneg (A * Real.sqrt q - 2 * K * Real.sqrt p)
  rw [sub_sq, mul_pow, mul_pow (2 * K), Real.sq_sqrt hq, Real.sq_sqrt hp] at h
  rw [Real.sqrt_mul hq, div_mul_eq_mul_div, ← sub_le_iff_le_add,
    le_div_iff₀ (by positivity)]
  linarith only [h]

/-- Complete the square for any quadratic input with the two pairing bounds. -/
theorem self_g_nineteen_degree_two_scalar {q p θ H a b z B : ℝ}
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hθ : q ≠ 0 → 0.147 ≤ θ)
    (hH : 0.5166 ≤ H) (hH' : H ≤ 0.572 - 0.096 * (0.388 - z)) (hz : z ≤ 0.388)
    (hB : 0 ≤ B) (hB' : B ≤ 1)
    (ha : a ^ 2 ≤ q * p * (0.059 + 0.140 * θ))
    (hb : b ^ 2 ≤ 378 / (143 * 6) * (1 + 2 * θ / 0.563 + 1.33 * (θ - 0.135)) * q * p) :
    (0.846 - 0.270 * B + 3.1 * (θ - 0.147) + 0.80 * (0.388 - z)) * q +
      (2.16 + 21.182886) * a + 0.893 * B * (22 / 18 * b) ≤
      (7.029 - 10 * H + 6.08 * θ + 0.061047 * (4 / 11) * (1 - θ) - 0.337 * θ - 0.417) * q +
        (12 * H + 5.1) * p := by
  have hK : 0 < 12 * H + 5.1 := by linarith only [hH]
  rcases eq_or_ne q 0 with h | h
  · rw [h, zero_mul, zero_mul] at ha
    rw [h, mul_zero, zero_mul] at hb
    have ha0 : a = 0 := by nlinarith only [ha]
    have hb0 : b = 0 := by nlinarith only [hb]
    simp only [h, ha0, hb0, mul_zero, add_zero, zero_add]
    exact mul_nonneg hK.le hp
  have ht := hθ h
  let X := 0.059 + 0.140 * θ
  let Y := 0.441 * (1 + 2 * θ / 0.563 + 1.33 * (θ - 0.135))
  let A := 23.35 * Real.sqrt X + 1.092 * B * Real.sqrt Y
  have hn := mul_nonneg hq hp
  have ha' : a ≤ Real.sqrt X * Real.sqrt (q * p) := by
    rw [mul_comm, ← Real.sqrt_mul hn]
    exact Real.le_sqrt_of_sq_le ha
  have hb' : b ≤ Real.sqrt Y * Real.sqrt (q * p) := by
    rw [mul_comm, ← Real.sqrt_mul hn]
    refine Real.le_sqrt_of_sq_le (hb.trans ?_)
    rw [mul_assoc _ q, mul_comm (q * p)]
    unfold Y
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) ?_) hn
    exact add_nonneg (add_nonneg zero_le_one (div_nonneg
      (mul_nonneg (by norm_num) (le_trans (by norm_num) ht)) (by norm_num)))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (le_trans (by norm_num) ht)))
  have hsum : (2.16 + 21.182886) * a + 0.893 * B * (22 / 18 * b) ≤
      A * Real.sqrt (q * p) := by
    unfold A
    linarith only [ha', mul_le_mul_of_nonneg_left hb' hB,
      mul_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg (q * p)),
      mul_nonneg (mul_nonneg hB (Real.sqrt_nonneg Y)) (Real.sqrt_nonneg (q * p))]
  have hloss := self_g_fifteen_loss hH hH' hz ht hB hB'
  dsimp only at hloss
  have hs := fifteen_degree_two_square hq hp hK A
  unfold A X Y at hs hsum
  linarith only [hsum, hs, mul_le_mul_of_nonneg_right hloss hq]

/-- The rounded degree-two coefficient, also used on the complementary input of (G18). -/
theorem self_g_fifteen_degree_two_scalar {q p θ H a b z B : ℝ}
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hθ : q ≠ 0 → 0.147 ≤ θ)
    (hH : 0.5166 ≤ H) (hH' : H ≤ 0.572 - 0.096 * (0.388 - z)) (hz : z ≤ 0.388)
    (hB : 0 ≤ B) (hB' : B ≤ 1)
    (ha : a ^ 2 ≤ q * p * (0.059 + 0.140 * θ))
    (hb : b ^ 2 ≤ 378 / (143 * 6) * (1 + 2 * θ / 0.563 + 1.33 * (θ - 0.135)) * q * p) :
    (0.83 - 0.28 * B + 3.1 * (θ - 0.147) + 0.80 * (0.388 - z)) * q +
      (2.16 + 21.182886) * a + 0.893 * B * (22 / 18 * b) ≤
      (7.029 - 10 * H + 6.08 * θ + 0.061047 * (4 / 11) * (1 - θ) - 0.337 * θ - 0.417) * q +
        (12 * H + 5.1) * p := by
  have h := self_g_nineteen_degree_two_scalar hq hp hθ hH hH' hz hB hB' ha hb
  linarith only [h, hq, mul_nonneg hB hq]

/-- The localized degree-two pairing in (J10) retains the dependence on
the centered variance, the angle and the energy ratio. -/
theorem self_g_fifteen_degree_two {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (h₆ : 0.563 ≤ x 5) (hX : x 0 ≤ 1.754) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hz : (sixHarmonics u x).z ≤ 0.388)
    {H : ℝ} (hH : 0.5166 ≤ H) (hH' : H ≤ 0.572 - 0.096 * (0.388 - (sixHarmonics u x).z)) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let M := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ) / D.t
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    let b := fun i h => w i h / Real.sqrt A
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N' := fun j => Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    let F := fun j : ℕ => (4 * (j : ℝ) + 14) * |N' j| / (18 * D.t)
    let G : ℝ := 0.672741
    let a : ℝ := 0.57
    let L₀ := 0.4 * a ^ 2
    let JStar := 18 * 0.4 * (a * (4.5 - 7.1 * a))
    let D' := 1 * ((110 * L₀ + 5 * JStar) / 7)
    let QC := 8 * 0.3 - 10 * H + 8 * G + JStar + L₀ * (36.25 + 100 / 18 - 5 * x 0 / 3)
      - 4 / 11 * (1 - D.θ) * (9 + 8 * G + JStar + L₀ * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * JStar / 9 - 5 * L₀ / 9 + 4 / 3 * ((110 * L₀ + 5 * JStar) / 7 - D')) * D.θ
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let B := Real.sqrt (v / 0.059)
    (0.846 - 0.270 * B + 3.1 * (D.θ - 0.147) + 0.80 * (0.388 - D.z)) * D.q 2 ≤
      (QC + 0.061047 * (4 / 11) * (1 - D.θ) - 0.416) * D.q 2 +
      0.30 * (13 / 44) * ((sphericalEigenvalue 6 2 - 24) * M 2) + (12 * H + 5.1) * D.q 4 +
      ((0.18 * (cDegree 2 - 22) - 21.182886) * D.N 2 +
        (9 / 22) * 0.30 * (cDegree 2 - 22) * N 2 - 0.893 * B * F 2) := by
  intro y r ζ D M N w A b P N' F G a L₀ JStar D' QC v B
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hq : 0 ≤ D.q 2 := div_nonneg (degreeMass_nonneg u 2) ht0.le
  have hp : 0 ≤ D.q 4 := div_nonneg (degreeMass_nonneg u 4) ht0.le
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB' : B ≤ 1 := by
    unfold B
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by rw [one_pow, div_le_iff₀ (by norm_num), one_mul]; exact hv⟩
  have hθ (h : D.q 2 ≠ 0) : 0.147 ≤ D.θ := by
    have hℓ := (frame_weights hF hs).1 (Fin.last 6)
    exact le_trans (by linarith only [hℓ]) (self_g_fifteen_theta hu hF hs ht hX h₆ hl hd hv h)
  have hθq : 0 ≤ D.θ * D.q 2 := by
    by_cases h : D.q 2 = 0
    · rw [h, mul_zero]
    exact mul_nonneg (le_trans (by norm_num) (hθ h)) hq
  have hR : |N' 2| ^ 2 ≤ 378 / (143 * 6) *
      (1 + 2 * D.θ / 0.563 + 1.33 * (D.θ - 0.135)) * degreeMass u 2 * degreeMass u 4 :=
    self_rotation_sn_three hu hF hs ht (hd.trans (by norm_num))
      (le_trans (by norm_num) h₆) (hX.trans (by norm_num)) (hl.trans (by norm_num))
      (hv.trans (by norm_num)) f (by norm_num) h₆
  have hR' : (|N' 2| / D.t) ^ 2 ≤ 378 / (143 * 6) *
      (1 + 2 * D.θ / 0.563 + 1.33 * (D.θ - 0.135)) * D.q 2 * D.q 4 := by
    have he2 : D.q 2 = degreeMass u 2 / D.t := rfl
    have he4 : D.q 4 = degreeMass u 4 / D.t := rfl
    rw [he2, he4, div_pow, ← mul_div_assoc _ (degreeMass u 2), div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hR (sq_nonneg _)
  let κ : ℝ := 12 * (9 / 22) * 0.30 / (2.16 + 21.182886)
  have hQ : (D.N 2 + κ * N 2) ^ 2 ≤ D.q 2 * D.q 4 * (0.059 + 0.140 * D.θ) :=
    self_g_fifteen_q_four hu hF hs ht hX h₆ hl hd hv
  have hloss := self_g_nineteen_degree_two_scalar hq hp hθ hH hH' hz hB hB' hQ hR'
  have hm : M 2 ≤ 0.587 / 0.563 * (4 / 11 * D.θ * D.q 2) :=
    self_g_fifteen_slice hF hs ht h₆ hl hv
  have hqc : (7.029 - 10 * H + 6.08 * D.θ) * D.q 2 ≤ QC * D.q 2 := by
    unfold QC D' JStar L₀ G a
    linarith only [hq, hθq, mul_le_mul_of_nonneg_right hX hq]
  have hf : F 2 = 22 / 18 * (|N' 2| / D.t) := by
    unfold F
    push_cast
    ring
  rw [hf, show cDegree 2 = 10 by norm_num [cDegree],
    show sphericalEigenvalue 6 2 = 14 by norm_num [sphericalEigenvalue]]
  unfold κ at hloss
  linarith only [hloss, hm, hqc, hθq, hq]

end HarmonicMap
