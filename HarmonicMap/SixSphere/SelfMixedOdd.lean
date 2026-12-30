module

public import HarmonicMap.SixSphere.SelfPolarized
public import HarmonicMap.SixSphere.SelfProjection
public import HarmonicMap.SixSphere.SelfSpectral

/-!
# III.1.20. Odd degrees in the mixed cubic estimate

The first-six variance alone suffices for the lower bound on the multiplier.
We use the slice weights of (Q) to evaluate both the projection cost in the
odd sum and the remainder in the estimate after (TC1).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

local notation "𝓙 " i:max => (2 * (i : ℕ) + 5)
local notation "𝓟" => (fun j : ℕ => sphericalEigenvalue 6 j - 24)
local notation "𝓡" => (fun i : Fin 7 => ite (i = 6) (0 : ℝ) (x i - (7 - x 6) / 6))
local notation "𝓦" => (fun i : Fin 7 => 0.44 * (1 - x i) + 0.40 * (-𝓡 i))
local notation "𝓩" => (fun ξ : 𝔼 => 0.44 * lengthDefect u ξ
  + 0.40 * (∑ i, (-𝓡 i) * ⟪ξ, e i⟫ ^ 2))
local notation "𝓐" => (fun i : ℕ =>
  13 / 44 * 𝓟 (𝓙 i) * ((∫ ξ, 𝓩 ξ * ‖harmonicPart u (𝓙 i) ξ‖ ^ 2
    ∂(sphereMeasure 𝔼)) / (linkEnergy u - 6)) +
  9 / 22 * (cDegree (𝓙 i) - 22) * ((∫ ξ, 𝓩 ξ *
    ⟪harmonicPart u (𝓙 i) ξ, harmonicPart u (𝓙 i + 2) ξ⟫
    ∂(sphereMeasure 𝔼)) / (linkEnergy u - 6)))
local notation "𝓓" => (sixHarmonics u x)
local notation "𝓔" => (fun i : ℕ =>
  5.4 * SixHarmonics.q 𝓓 (𝓙 i) + 0.4 * (𝓟 (𝓙 i) * SixHarmonics.q 𝓓 (𝓙 i))
    - (0.4 * sphericalEigenvalue 6 (𝓙 i) + 2.1) * SixHarmonics.M 𝓓 (𝓙 i))

private theorem mixed_weight (hx : ∀ i, 0 ≤ x i) (hx7 : ∑ i, x i = 7)
    (hv : (∑ i, 𝓡 i ^ 2) / 7 ≤ 0.088) :
    (∑ i, 𝓦 i) = 0 ∧ ∀ i, 0.44 * (1 - x 6) ≤ 𝓦 i + 0.60 * x i := by
  let y := (7 - x 6) / 6
  have hr : ∑ i, 𝓡 i = 0 := by
    have he : ∀ i, 𝓡 i = x i - y - (if i = 6 then x 6 - y else 0) := by
      intro i
      by_cases hi : i = 6
      · subst i
        simp
      · simp [hi, y]
    simp only [he, Finset.sum_sub_distrib, hx7, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, y]
    push_cast
    ring
  constructor
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib,
      hr, Finset.sum_sub_distrib, hx7, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hs : (∑ j, (𝓡 j + 0.12) ^ 2) ≤ 0.7168 := by
    simp only [add_sq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith only [hv]
  intro i
  have hi : (𝓡 i + 0.12) ^ 2 ≤ 0.7168 :=
    (Finset.single_le_sum (f := fun j => (𝓡 j + 0.12) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hs
  have hb : 𝓡 i ≤ 0.75 := by linarith only [hi, sq_nonneg (𝓡 i - 0.75)]
  by_cases h : i = 6
  · subst i
    simp only [↓reduceIte]
    linarith only [hx 6]
  · simp only [h, ↓reduceIte] at hb ⊢
    linarith only [hx 6, hb]

private theorem mixed_weight_eq (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ξ : sphere (0 : 𝔼) 1) : 𝓩 ξ = ∑ i, 𝓦 i * ⟪(ξ : 𝔼), e i⟫ ^ 2 := by
  dsimp only
  rw [lengthDefect_eq hF hs (mem_sphere_zero_iff_norm.mp ξ.2), Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mixed_remainder (j : ℕ) {M q θ : ℝ}
    (hM : M = 2 * j / (2 * j + 7 : ℝ) * q * (1 - θ)) :
    q - M = (7 + 2 * j * θ) / (2 * j + 7 : ℝ) * q ∧
    5.4 * q + 0.4 * (𝓟 j * q) - (0.4 * sphericalEigenvalue 6 j + 2.1) * M =
      (1.4 * ((j : ℝ) - 3) + 0.2 * j * (2 * j + 3 : ℝ) * θ) * q := by
  rw [hM]
  simp only [sphericalEigenvalue]
  push_cast
  constructor <;> field_simp <;> ring

/-- Exact remainder after (TC1) and the diagonal projection factor with the same (Q) slices. -/
theorem self_odd_slices (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (i : ℕ) :
    let j := 𝓙 i
    ∃ ω : Fin 7 → ℝ, (∀ h, 0 ≤ ω h) ∧ (degreeMass u j ≠ 0 → ∑ h, ω h = 1) ∧
      (degreeMass u j = 0 → ∀ h, ω h = 0) ∧
      (∀ h, (2 * (j : ℝ) + 5) * ∑ α, ‖(sphericalHarmonic 6 (j - 1)).starProjection
        (sphereMul 6 (e h) (harmonicProj 6 j fun η => u η α))‖ ^ 2 =
          j * degreeMass u j * ω h) ∧
      let θ := ∑ h, x h * ω h
      SixHarmonics.q 𝓓 j - SixHarmonics.M 𝓓 j =
        (7 + 2 * j * θ) / (2 * j + 7 : ℝ) * SixHarmonics.q 𝓓 j ∧
      𝓔 i = (1.4 * ((j : ℝ) - 3) + 0.2 * j * (2 * j + 3 : ℝ) * θ) * SixHarmonics.q 𝓓 j := by
  intro j
  obtain ⟨ω, hω, h1, h0, hw, hM, -⟩ := self_quadratic_moment hF hs ht j (by unfold j; omega)
  refine ⟨ω, hω, h1, h0, hw, mixed_remainder j ?_⟩
  rw [hM]
  by_cases hn : degreeMass u j = 0
  · have hq : SixHarmonics.q 𝓓 j = degreeMass u j / (linkEnergy u - 6) := by
      simp only [sixHarmonics, ite_eq_right (show j ≠ 1 by unfold j; omega)]
    rw [hq, hn, zero_div, mul_zero, zero_mul, zero_mul]
  · simp only [sub_mul, one_mul, Finset.sum_sub_distrib, h1 hn]

private theorem mixed_raw (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hv : (∑ i, 𝓡 i ^ 2) / 7 ≤ 0.088) :
    let B := fun i => 𝓐 i - 13 / 44 * 𝓟 (𝓙 i) *
      (0.44 * (1 - x 6) * SixHarmonics.q 𝓓 (𝓙 i)
        - 1.02 * (SixHarmonics.q 𝓓 (𝓙 i) - SixHarmonics.M 𝓓 (𝓙 i)))
    Summable B ∧ 0 ≤ ∑' i, B i := by
  intro B
  obtain ⟨hx, -, hx7⟩ := frame_weights hF hs
  obtain ⟨hw, hb⟩ := mixed_weight hx hx7 hv
  have hz := mixed_weight_eq hF hs
  have h := polarized_odd_estimate (ζ := 𝓩) hu hharm hF hs hw hz hb
  have hi : Function.Injective (fun i : ℕ => 𝓙 i) := fun _ _ h => by simpa using h
  obtain ⟨hM, hL, -⟩ := weighted_spectral_identities hu hharm hF hs
  obtain ⟨hD, hLD, -⟩ := degreeMass_sums hu
  have h1 : Summable fun i => 𝓟 (𝓙 i) * weightedMass u (𝓙 i) :=
    ((hL.sub (hM.mul_left 24)).comp_injective hi).congr fun i => by
      simp only [Function.comp_apply, sub_mul]
  have h2 : Summable fun i => 𝓟 (𝓙 i) * degreeMass u (𝓙 i) :=
    ((hLD.summable.sub (hD.summable.mul_left 24)).comp_injective hi).congr fun i => by
      simp only [Function.comp_apply, sub_mul]
  have h3 := (polarized_raw_Rb (ζ := 𝓩) (e := e) hu hharm hw hz).summable.comp_injective hi
  have hq : ∀ i, SixHarmonics.q 𝓓 (𝓙 i) = degreeMass u (𝓙 i) / (linkEnergy u - 6) :=
    fun i => by simp only [sixHarmonics, ite_eq_right (show 𝓙 i ≠ 1 by omega)]
  have hm : ∀ i, SixHarmonics.M 𝓓 (𝓙 i) = weightedMass u (𝓙 i) / (linkEnergy u - 6) :=
    fun i => by simp only [sixHarmonics, ite_eq_right (show 𝓙 i ≠ 1 by omega)]
  constructor
  · refine (((h3.mul_left (1/44)).sub (((h2.mul_left (0.44 * (1 - x 6))).sub
      ((h2.sub h1).mul_left 1.02)).mul_left (13/44))).div_const (linkEnergy u - 6)).congr
        fun i => ?_
    simp only [B, hq, hm, Function.comp_apply]
    ring
  · have hp := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 44) h) (sub_pos.mpr ht).le
    rw [← tsum_mul_left, ← tsum_div_const] at hp
    apply hp.trans_eq
    refine tsum_congr fun i => ?_
    simp only [B, hq, hm]
    ring

/-- III.1.20, the mixed odd sum for the weight `.44 ζ + .40 ζ₆`, with the slice
factor from (Q) inserted. Here `θ i` is the moment of degree `2*i+5`. The
constant `1.02` is the product of the multiplier loss `.60` and the correlation
factor `1.70`. -/
theorem self_mixed_odd (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hv : (∑ i, 𝓡 i ^ 2) / 7 ≤ 0.088) :
    ∃ ω : ℕ → Fin 7 → ℝ,
      let θ := fun i => ∑ h, x h * ω i h
      let B := fun i =>
        let j := 𝓙 i
        𝓐 i - 13 / 44 * (0.44 * (1 - x 6) - 1.02 * ((7 + 2 * j * θ i) / (2 * j + 7 : ℝ))) *
          (𝓟 j * SixHarmonics.q 𝓓 j)
      (∀ i, let j := 𝓙 i
        (∀ h, 0 ≤ ω i h) ∧ (degreeMass u j ≠ 0 → ∑ h, ω i h = 1) ∧
        (degreeMass u j = 0 → ∀ h, ω i h = 0) ∧
        (∀ h, (2 * (j : ℝ) + 5) * ∑ α, ‖(sphericalHarmonic 6 (j - 1)).starProjection
          (sphereMul 6 (e h) (harmonicProj 6 j fun η => u η α))‖ ^ 2 =
            j * degreeMass u j * ω i h) ∧
        𝓔 i = (1.4 * ((j : ℝ) - 3) + 0.2 * j * (2 * j + 3 : ℝ) * θ i) *
          SixHarmonics.q 𝓓 j) ∧
      Summable B ∧ 0 ≤ ∑' i, B i := by
  choose ω hω using self_odd_slices hF hs ht
  refine ⟨ω, ?_⟩
  intro θ B
  refine ⟨fun i => ⟨(hω i).1, (hω i).2.1, (hω i).2.2.1, (hω i).2.2.2.1,
    (hω i).2.2.2.2.2⟩, ?_⟩
  have hb : B = fun i => 𝓐 i - 13 / 44 * 𝓟 (𝓙 i) *
      (0.44 * (1 - x 6) * SixHarmonics.q 𝓓 (𝓙 i)
        - 1.02 * (SixHarmonics.q 𝓓 (𝓙 i) - SixHarmonics.M 𝓓 (𝓙 i))) := by
    funext i
    rw [(hω i).2.2.2.2.1]
    dsimp only [B, θ]
    ring
  rw [hb]
  exact mixed_raw hu hharm hF hs ht hv

private theorem mixed_absorb (j : ℕ) (hj : 5 ≤ j) {q θ E : ℝ}
    (hq : 0 ≤ q) (hθ : 0 ≤ θ)
    (hE : E = (1.4 * ((j : ℝ) - 3) + 0.2 * j * (2 * j + 3 : ℝ) * θ) * q) (b A : ℝ) :
    (A - 13 / 44 * (b - 1.02 * ((7 + 2 * j * θ) / (2 * j + 7 : ℝ))) * (𝓟 j * q))
      + 13 / 44 * (b - 1.02 * (7 / 17)) * (𝓟 j * q) ≤ A + E := by
  have hj' : (5 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 ≤ 𝓟 j := by
    simp only [sphericalEigenvalue]
    push_cast
    linarith only [hj', sq_nonneg (j : ℝ)]
  have hh : (7 + 2 * j * θ) / (2 * j + 7 : ℝ) ≤ 7 / 17 + θ := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * j + 7)).mpr
    linarith only [hj', hθ]
  have hc : 13 / 44 * 1.02 * ((7 + 2 * j * θ) / (2 * j + 7 : ℝ) - 7 / 17) ≤ 0.31 * θ :=
    by linarith only [hh, hθ]
  have ha : 0.31 * 𝓟 j ≤ 0.2 * j * (2 * j + 3 : ℝ) := by
    simp only [sphericalEigenvalue]
    push_cast
    linarith only [hj', sq_nonneg ((j : ℝ) - 5.3)]
  rw [hE]
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hp hq),
    mul_le_mul_of_nonneg_right ha (mul_nonneg hθ hq),
    mul_nonneg (show 0 ≤ (j : ℝ) - 3 by linarith only [hj']) hq]

local notation "𝓞" => (fun i : ℕ => 𝓟 (𝓙 i) * SixHarmonics.q 𝓓 (𝓙 i))

private theorem mixed_sums (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hv : (∑ i, 𝓡 i ^ 2) / 7 ≤ 0.088) :
    Summable 𝓐 ∧ Summable 𝓔 ∧ Summable 𝓞 := by
  obtain ⟨hx, -, hx7⟩ := frame_weights hF hs
  have hw := (mixed_weight hx hx7 hv).1
  have hz := mixed_weight_eq hF hs
  have hi : Function.Injective (fun i : ℕ => 𝓙 i) := fun _ _ h => by simpa using h
  have h3 := (polarized_raw_Rb (ζ := 𝓩) (e := e) hu hharm hw hz).summable.comp_injective hi
  obtain ⟨hq, hL⟩ := self_spectral_parseval (x := x) hu ht
  obtain ⟨hM, hLM, -⟩ := self_spectral_summable hu hharm hF hs
  have hq5 := hq.summable.comp_injective hi
  have hr : Summable 𝓞 := by
    refine ((hL.summable.comp_injective hi).sub (hq5.mul_left 18)).congr fun i => ?_
    simp only [Function.comp_apply]
    ring
  refine ⟨?_, ?_, hr⟩
  · refine ((h3.mul_left (1 / 44)).div_const (linkEnergy u - 6)).congr fun i => ?_
    simp only [Function.comp_apply]
    ring
  · refine (((hq5.mul_left 5.4).add (hr.mul_left 0.4)).sub
      (((hLM.mul_left 0.4).add (hM.mul_left 2.1)).comp_injective hi)).congr fun i => ?_
    simp only [Function.comp_apply]
    ring

private theorem mixed_tsum {A B E R : ℕ → ℝ} {c : ℝ}
    (hA : Summable A) (hB : Summable B) (hE : Summable E) (hR : Summable R)
    (hB0 : 0 ≤ ∑' i, B i) (h : ∀ i, B i + c * R i ≤ A i + E i) :
    c * (∑' i, R i) ≤ (∑' i, A i) + ∑' i, E i := by
  have hs := (hB.add (hR.mul_left c)).tsum_le_tsum h (hA.add hE)
  rw [hB.tsum_add (hR.mul_left c), hA.tsum_add hE, tsum_mul_left] at hs
  exact (le_add_of_nonneg_left hB0).trans hs

/-- The retained lower bound after absorbing the slice terms. The second inequality
uses `H ≥ .5166` at its lower endpoint in the term `(H − .10) r_o`. -/
theorem self_mixed_odd_retained (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hv : (∑ i, 𝓡 i ^ 2) / 7 ≤ 0.088) :
    let R := SixHarmonics.rOdd 𝓓
    let S := (∑' i, 𝓐 i) + ∑' i, 𝓔 i
    13 / 44 * (0.44 * (1 - x 6) - 1.02 * (7 / 17)) * R ≤ S ∧
    (x 6 ≤ 0.16 → 0 < R → 0.400 * R < 0.4166 * R + S) := by
  intro R S
  obtain ⟨ω, hω, hB, hB0⟩ := self_mixed_odd hu hharm hF hs ht hv
  obtain ⟨hA, hE, hR⟩ := mixed_sums hu hharm hF hs ht hv
  have hq (i : ℕ) : 0 ≤ SixHarmonics.q 𝓓 (𝓙 i) := by
    simp only [sixHarmonics, ite_eq_right (show 𝓙 i ≠ 1 by omega)]
    exact div_nonneg ((degreeMass_sums hu).2.2.2.2 _) (sub_pos.mpr ht).le
  have hθ (i : ℕ) : 0 ≤ ∑ h, x h * ω i h :=
    Finset.sum_nonneg fun h _ => mul_nonneg ((frame_weights hF hs).1 h) ((hω i).1 h)
  have h : 13 / 44 * (0.44 * (1 - x 6) - 1.02 * (7 / 17)) * R ≤ S :=
    mixed_tsum hA hB hE hR hB0 (fun i => mixed_absorb (𝓙 i) (by omega) (hq i) (hθ i)
      (hω i).2.2.2.2 (0.44 * (1 - x 6)) (𝓐 i))
  refine ⟨h, ?_⟩
  intro hx hr
  linarith only [h, hr, mul_le_mul_of_nonneg_right hx hr.le]

end HarmonicMap
