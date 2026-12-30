module

public import HarmonicMap.SixSphere.SelfZARow
public import HarmonicMap.SixSphere.SelfJ6Axis
public import HarmonicMap.SixSphere.SelfZAxis
public import HarmonicMap.SixSphere.SelfAxisUpper
import HarmonicMap.SixSphere.EvenSums

/-!
# The projected diagonal estimate for a smooth self-link

III.1.13, `main.tex` lines 7598–7666. Use the spectral expansion for the
missing mass and keep the ordinary and single-axis coefficients together.
For III.1.17 keep the gain up to min .44 (t / .932), which dominates z
when the improved bounds on z and the first harmonic mass apply.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}

private theorem za_square {s t δ C : ℝ} (hs : s ≤ 1)
    (hd : 1 ≤ 13.5 * s / (13.5 - 4 * t))
    (hc : (δ = 4.5 * (391 / 261) - 5 ∧ C = 0.586) ∨ (δ = 0 ∧ C = 0.685))
    (S : ℝ) :
    let R : ℝ := 13.5 * (1 + 391 / 261) / 7
    s * (C * S ^ 2) ≤ 0.4 * (R ^ 2 * s * S ^ 2 / (13.5 - 4 * t) - δ * (s * S ^ 2 / 7)) := by
  intro R
  have h : R ^ 2 * s * S ^ 2 / (13.5 - 4 * t) =
      (R ^ 2 / 13.5) * (13.5 * s / (13.5 - 4 * t)) * S ^ 2 := by ring
  rw [h]
  have h1 := mul_le_mul_of_nonneg_right hd (sq_nonneg S)
  have h2 := mul_le_mul_of_nonneg_right hs (sq_nonneg S)
  unfold R
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith only [h1, h2, sq_nonneg S]

/-- (ZA), with the square of the weighted sum and both choices of the current. -/
theorem self_za (hu : IsSmoothLink 6 6 u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (ht' : linkEnergy u - 6 < 1.8)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (hw : (sixHarmonics u x).w ≤ (sixHarmonics u x).z * (1 / 8 + 1.75 * (sixHarmonics u x).eStar))
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    {p : Fin 7 → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 0.22)
    (hp0 : ∀ i, 1 < x i → p i = 0) {δ A B C : ℝ}
    (hc : (δ = 4.5 * (391 / 261) - 5 ∧ A = 1.631 ∧ B = 1.435 ∧ C = 0.586) ∨
      (δ = 0 ∧ A = 1.731 ∧ B = 1.13 ∧ C = 0.685)) :
    let D := sixHarmonics u x
    let k : ℝ := 391 / 261
    let R := 13.5 * (1 + k) / 7
    let ρ := 2.25 * 0.42 * k
    let H := 2.25 * k ^ 2
    let d₀ := 13.5 * D.s / (13.5 - 4 * D.t)
    let L := fun i => x i * p i
    let N := fun i => x i * p i ^ 2
    let S := ∑ i, L i
    let T := ∑ i, N i
    let a' := fun i => 0.4 * (2 * ρ * L i + H * N i)
    let g := fun (i : Fin 7) (ξ : 𝔼) => (⟪ξ, e i⟫ : ℝ) • evenPart u ξ
    let Y := fun i => ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ
    let G := fun i => ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ
    let J := fun i => -(α i ^ 2) / 7 + ∑' j : ℕ, ((j : ℝ) + 7) *
      harmonicComponentSq 6 (j + 2) (fun ξ => ⟪u ξ, f i⟫)
    let Z := ∑ i, (1.14 * (1 - x i) * L i - (2.489 + A * x i) * N i)
    D.s * (C * S ^ 2 + Z) +
      D.t * ((0.293 + 0.255 * min 0.44 (D.t / 0.932)) * S - (B + 0.139) * T -
        (4 * S + 2.4 * T) * D.q 2 -
      (9.62 * S + 1.86 * T) * D.eStar) +
      (∑ i, a' i * (-17.3 * degreeMass (g i) 1 + 27.7 * degreeMass (g i) 3)) ≤
      0.4 * (2 * (R * d₀ * S - ∑ i, L i * (0.58 * (5.5 + 5 * Y i) + ρ * G i)) -
        (∑ i, N i * (5.5 + 5 * Y i + H * G i)) -
        δ * (D.s * S ^ 2 / 7 + ∑ i, N i * J i) + R ^ 2 * D.s * S ^ 2 / (13.5 - 4 * D.t)) +
      4.5 * (∑ i, L i * (degreeMass (g i) 1 + degreeMass (g i) 3)) := by
  intro D k R ρ H d₀ L N S T a' g Y G J Z
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hs0 : 0 < D.s := hs
  have hz : 0 < D.z := div_pos ht0 hs0
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu
  have hs1 : D.s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  let r := D.w / D.z
  have hr : 1 - D.s = D.t * r := by
    change 1 - D.s = D.t * ((1 - D.s) / D.s / (D.t / D.s))
    field_simp
  have hr8 : r ≤ 8 / 27 := by
    have hr1 : r ≤ 1 / 8 + 1.75 * D.eStar :=
      (div_le_iff₀ hz).mpr (hw.trans_eq (mul_comm _ _))
    change D.eStar < 0.065 at he'
    linarith only [hr1, he']
  obtain ⟨hdeg, -, -, hq, ho⟩ := even_degree_identity (x := x) hu hs ht
  have hr' : r ≤ 1 / 18 + 5 * D.q 2 / 9 + 4 * D.eStar / 3 := by
    have heven : 0 ≤ ∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 24) * D.q (2 * i + 4) :=
      tsum_nonneg fun i => mul_nonneg
        (sub_nonneg.mpr (le_trans (by norm_num) (sphericalEigenvalue_six_ge (by omega)))) (hq _)
    unfold r
    unfold D at heven ⊢
    linarith only [hdeg, ho, heven]
  have hden : 0 < 13.5 - 4 * D.t := by
    change D.t < 1.8 at ht'
    linarith only [ht']
  have hd := self_z_factor hden hr hr8
  have hζ : 0 ≤ min 0.44 (D.t / 0.932) := le_min (by norm_num) (by positivity)
  have hd' := self_j_six_factor hden hr hr8 hζ (by
    rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 0.932)]
    exact min_le_right _ _)
  have hd0 : 1 ≤ d₀ :=
    (le_add_of_nonneg_right (mul_nonneg ht0.le (sub_nonneg.mpr hr8))).trans hd
  have hsq := za_square (t := D.t) hs1 hd0 (δ := δ) (C := C) (by grind only) S
  have hrow (i : Fin 7) :
      D.s * (1.14 * (1 - x i) * L i - (2.489 + A * x i) * N i) +
        D.t * ((0.293 + 0.255 * min 0.44 (D.t / 0.932)) * L i - (B + 0.139) * N i -
          (4 * L i + 2.4 * N i) * D.q 2 -
          (9.62 * L i + 1.86 * N i) * D.eStar) +
        a' i * (-17.3 * degreeMass (g i) 1 + 27.7 * degreeMass (g i) 3) ≤
        0.4 * (2 * (R * d₀ * L i - L i * (0.58 * (5.5 + 5 * Y i) + ρ * G i)) -
          N i * (5.5 + 5 * Y i + H * G i) - δ * (N i * J i)) +
          4.5 * (L i * (degreeMass (g i) 1 + degreeMass (g i) 3)) := by
    have hx : 0 ≤ x i := by
      apply nonneg_of_mul_nonneg_right _ hs
      rw [← self_axis_sq hF hA i]
      exact sq_nonneg _
    have hi : 0 ≤ L i := mul_nonneg hx (hp i)
    have hj : 0 ≤ N i := mul_nonneg hx (sq_nonneg _)
    have hij : N i ≤ 0.22 * L i := by
      have h0 := mul_le_mul_of_nonneg_right (hp' i) hi
      unfold L at h0
      unfold N L
      linarith only [h0]
    have hxi : x i * L i ≤ L i := by
      rcases le_or_gt (x i) 1 with h | h
      · exact mul_le_of_le_one_left hi h
      · simp [L, hp0 i h]
    obtain ⟨hY, hW⟩ := self_z_axis hu hF ht hA i
    rw [← mul_assoc 4.5]
    exact self_j_six_axis hs0.le ht0.le (hq 2) he hr hr' hζ (min_le_left _ _) hd'
      hx hi hj hij hxi
      (degreeMass_nonneg _ _) (degreeMass_nonneg _ _) hY
      (self_axis_upper hu hharm hF i) hW (by grind only)
  have htogether := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  unfold Z S T
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul] at htogether ⊢
  change D.s * (C * S ^ 2) ≤ 0.4 * (R ^ 2 * D.s * S ^ 2 / (13.5 - 4 * D.t) -
    δ * (D.s * S ^ 2 / 7)) at hsq
  unfold S at hsq
  linarith only [htogether, hsq]

end HarmonicMap
