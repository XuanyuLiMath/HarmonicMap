module

public import HarmonicMap.SixSphere.SelfRotationEstimates
public import HarmonicMap.SixSphere.SelfG12Slice
public import HarmonicMap.Defs.SixSphereComparison
import HarmonicMap.SixSphere.SelfG12Loss

/-!
# The degree-two contribution to (J7)

III.1.20, `main.tex` lines 9198–9235. Combine the scalar coupling of
degrees two and four with the normalized rotation estimate (SN3).
Complete a square against the remaining degree-four mass.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

private theorem degree_two_square {q p K : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hK : 0 < K) (A : ℝ) :
    A * Real.sqrt (q * p) ≤ A ^ 2 / (4 * K) * q + K * p := by
  have h := sq_nonneg (A * Real.sqrt q - 2 * K * Real.sqrt p)
  rw [sub_sq, mul_pow, mul_pow (2 * K), Real.sq_sqrt hq, Real.sq_sqrt hp] at h
  rw [Real.sqrt_mul hq, div_mul_eq_mul_div, ← sub_le_iff_le_add,
    le_div_iff₀ (by positivity)]
  linarith only [h]

private theorem degree_two_scalar {q p θ H a b : ℝ}
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hθ : q ≠ 0 → 0.135 ≤ θ)
    (hH : 0.5166 ≤ H) (hH' : H ≤ 0.580)
    (ha : a ^ 2 ≤ q * p * (0.0621 + 0.149 * θ))
    (hb : b ^ 2 ≤ 378 / (143 * 6) * (1 + 2 * θ / 0.53 + 1.33 * (θ - 0.135)) * q * p) :
    (2.16 + 21.120642) * a + 1.353 * (22 / 18 * b) ≤
      (7.00 - 10 * H + 6.08 * θ + 0.092169 * (4 / 11) * (1 - θ) - 0.518 * θ - 0.545) * q +
        (12 * H + 5.39) * p := by
  have hK : 0 < 12 * H + 5.39 := by linarith only [hH]
  rcases eq_or_ne q 0 with h | h
  · rw [h, zero_mul, zero_mul] at ha
    rw [h, mul_zero, zero_mul] at hb
    rw [h, mul_zero]
    have ha0 : a = 0 := by nlinarith only [ha]
    have hb0 : b = 0 := by nlinarith only [hb]
    rw [ha0, hb0, mul_zero, mul_zero, mul_zero, add_zero, zero_add]
    exact mul_nonneg hK.le hp
  have ht := hθ h
  let X := 0.0621 + 0.149 * θ
  let Y := 0.441 * (1 + 2 * θ / 0.53 + 1.33 * (θ - 0.135))
  let A := 23.3 * Real.sqrt X + 1.654 * Real.sqrt Y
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
      (mul_nonneg (by norm_num) (sub_nonneg.mpr ht))
  have hsum : (2.16 + 21.120642) * a + 1.353 * (22 / 18 * b) ≤
      A * Real.sqrt (q * p) := by
    unfold A
    linarith only [ha', hb', mul_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg (q * p)),
      mul_nonneg (Real.sqrt_nonneg Y) (Real.sqrt_nonneg (q * p))]
  refine hsum.trans ((degree_two_square hq hp hK A).trans (add_le_add ?_ le_rfl))
  apply mul_le_mul_of_nonneg_right _ hq
  exact le_trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.11))
    (self_g_twelve_loss hH hH' ht)

/-- The degree-two coefficient and the remaining degree-four coefficient
absorb the scalar and rotation pairings under the centered (Q4) estimate. -/
theorem self_g_twelve_degree_two {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.25)
    (h₆ : 0.53 ≤ x 5) (hX : x 0 ≤ 1.89) (hl : x (Fin.last 6) ≤ 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.088)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) {H : ℝ} (hH : 0.5166 ≤ H) (hH' : H ≤ 0.580) :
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
    let κ : ℝ := 12 * (9 / 22) * 0.4 / (2.16 + 21.120642)
    (D.N 2 + κ * N 2) ^ 2 ≤ D.q 2 * D.q 4 * (0.0621 + 0.149 * D.θ) →
    0 ≤ (QC + 0.092169 * (4 / 11) * (1 - D.θ) - 0.545) * D.q 2 +
      0.4 * (13 / 44) * ((sphericalEigenvalue 6 2 - 24) * M 2) + (12 * H + 5.39) * D.q 4 +
      ((0.18 * (cDegree 2 - 22) - 21.120642) * D.N 2 +
        (9 / 22) * 0.4 * (cDegree 2 - 22) * N 2 - 1.353 * F 2) := by
  intro y r ζ D M N w A b P N' F G a L₀ JStar D' QC κ hQ
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hq : 0 ≤ D.q 2 := div_nonneg (degreeMass_nonneg u 2) ht0.le
  have hp : 0 ≤ D.q 4 := div_nonneg (degreeMass_nonneg u 4) ht0.le
  obtain ⟨hθ, hθ'⟩ := (self_quadratic_concentration hF hs ht).2.2.2.1 hd
  have hθq : 0 ≤ D.θ * D.q 2 := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.135) hq).trans hθ
  have hR : |N' 2| ^ 2 ≤ 378 / (143 * 6) *
      (1 + 2 * D.θ / 0.53 + 1.33 * (D.θ - 0.135)) * degreeMass u 2 * degreeMass u 4 :=
    (self_rotation_estimates hu hharm hF hs ht hd h₆ hX hl hv f).2.2.2.2.1
  have hR' : (|N' 2| / D.t) ^ 2 ≤ 378 / (143 * 6) *
      (1 + 2 * D.θ / 0.53 + 1.33 * (D.θ - 0.135)) * D.q 2 * D.q 4 := by
    have he2 : D.q 2 = degreeMass u 2 / D.t := rfl
    have he4 : D.q 4 = degreeMass u 4 / D.t := rfl
    rw [he2, he4, div_pow, ← mul_div_assoc _ (degreeMass u 2), div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hR (sq_nonneg _)
  have hloss := degree_two_scalar hq hp (fun h => (hθ' h).le) hH hH' hQ hR'
  have hm : M 2 ≤ 0.637 / 0.53 * (4 / 11 * D.θ * D.q 2) := by
    rw [← self_g_twelve_slice_two ht x]
    have h := (self_g_twelve_slice hu hF hs ht hX h₆ hl hd (j := 2) le_rfl).2.2
    simp only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num,
      show (4 : ℝ) + 7 = 11 by norm_num] at h
    exact h
  have hqc : (7 - 10 * H + 6.08 * D.θ) * D.q 2 ≤ QC * D.q 2 := by
    unfold QC D' JStar L₀ G a
    linarith only [hq, hθq, mul_le_mul_of_nonneg_right hX hq]
  have hf : F 2 = 22 / 18 * (|N' 2| / D.t) := by
    unfold F
    push_cast
    ring
  rw [hf, show cDegree 2 = 10 by norm_num [cDegree],
    show sphericalEigenvalue 6 2 = 14 by norm_num [sphericalEigenvalue]]
  unfold κ at hloss
  linarith only [hloss, hm, hqc, hθq]

end HarmonicMap
