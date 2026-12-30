module

public import HarmonicMap.SixSphere.SelfJW
public import HarmonicMap.SixSphere.SelfStressPair
public import HarmonicMap.SixSphere.SelfStressPairMoments
import HarmonicMap.SixSphere.OddReservePair
import HarmonicMap.SixSphere.AngularFrame

/-!
# Summing the stress gains

III.1.16, `main.tex` lines 8431–8457. Multiply by the spread
before estimating the two moments, including when all axes coincide.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)}
  {x : Fin 7 → ℝ}

/-- The two stress rows of (JW), with no division by the spread. -/
theorem self_stress_jw (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {β τ X C₀ C₁ C₂ : ℝ}
    (hr : (β = 0.425 ∧ τ = 0.030 ∧ X = 1.89 ∧ spread x ≤ 0.25 ∧
          (∀ i, 0.16 ≤ x i) ∧ C₀ = 0.080 ∧ C₁ = 0.350 ∧ C₂ = 1.438) ∨
         (β = 0.48 ∧ τ = 0.0475 ∧ X = 1.693 ∧ spread x ≤ 0.08 ∧
          (∀ i, 0.307 ≤ x i) ∧ C₀ = 0.113 ∧ C₁ = 0.46 ∧ C₂ = 1.67))
    (hX : ∀ i, x i ≤ X) :
    firstHarmonicMass u * (C₀ * (spread x * pairRatio x) + C₁ * (4 * τ / (1 + X) * spread x)
        + C₂ * (4 / 7 * correctionMass τ x)) ≤
      26.25 * β * oddReserve u e (sevenTest τ x) +
        0.308 * (1 - spreadGain x) * (firstHarmonicMass u * spread x)
        + 11.7 * (6 / 13 * degreeMass u 3 - weightedMass u 3) - 3.96 * weightedPair u 1 := by
  obtain ⟨hβ, hτ, hc⟩ : 0 ≤ β ∧ 0 ≤ τ ∧ 0 ≤ C₁ := by
    rcases hr with ⟨rfl, rfl, -, -, -, -, rfl, -⟩ | ⟨rfl, rfl, -, -, -, -, rfl, -⟩ <;> norm_num
  obtain ⟨-, hsum, -⟩ := frame_facts hF hs
  have hx (i) : 0 < x i := by
    rcases hr with ⟨-, -, -, -, hl, -⟩ | ⟨-, -, -, -, hl, -⟩ <;> linarith only [hl i]
  let p := fun i => τ * (1 / x i - 1)
  let n := fun i j => (p j - p i) * (x i + x j) / (x i - x j)
  let R := fun i j => 4 * x i * x j / (x i + x j) ^ 2
  let W := fun i j => (x i - x j) ^ 2 / 49 * R i j
  obtain ⟨hratio, h1, h2⟩ := self_stress_pair_moments hx hsum hX hτ
  change spread x * pairRatio x = ∑ i, ∑ j ∈ Ioi i, W i j at hratio
  change 4 * τ / (1 + X) * spread x ≤ ∑ i, ∑ j ∈ Ioi i, W i j * n i j at h1
  change (∑ i, ∑ j ∈ Ioi i, W i j * n i j ^ 2) = 4 / 7 * correctionMass τ x at h2
  refine le_trans ?_ (self_jw hu hF hs (sevenTest τ x) hβ)
  apply mul_le_mul_of_nonneg_left _ hs.le
  rw [hratio, ← h2]
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hc)) le_rfl) ?_
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  have hji := hF.antitone (mem_Ioi.mp hj).le
  have hp : p i ≤ p j :=
    mul_le_mul_of_nonneg_left (sub_le_sub (one_div_le_one_div_of_le (hx j) hji) le_rfl) hτ
  have h := self_stress_pair (β := β) (C₀ := C₀) (C₁ := C₁) (C₂ := C₂) (hx j) hji hp
    (spreadGain_nonneg x)
  have hi := hx i
  have hj' := hx j
  specialize h (by
    rcases hr with ⟨rfl, rfl, rfl, hd, hl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, hd, hl, rfl, rfl, rfl⟩
    · left
      refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · unfold p
        field_simp
        linarith only [hX i]
      · unfold p
        field_simp
        linarith only [hl j]
      · unfold spreadGain
        rw [div_le_iff₀ (by linarith only [spread_nonneg x])]
        linarith only [hd]
    · right
      refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · unfold p
        field_simp
        linarith only [hX i]
      · unfold p
        field_simp
        linarith only [hl j]
      · unfold spreadGain
        rw [div_le_iff₀ (by linarith only [spread_nonneg x])]
        linarith only [hd])
  dsimp only at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h
    (by positivity : (0 : ℝ) ≤ (x i - x j) ^ 2 / 49))
  unfold W R n
  exact le_of_eq (by ring)

end HarmonicMap
