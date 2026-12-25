module

public import HarmonicMap.SixSphere.TensorLink
public import HarmonicMap.SixSphere.NormalizedFrame
public import HarmonicMap.Defs.SixSphereComparison

/-!
# The degree-balance and theta identities

`main.tex` II.B.3. The two equalities (E.Q), (E.L) that balance the raised and lowered masses of the
degree-`j` array of a link, the weighted-average identity for `θ` and `θ₄`, and the combined
degree-balance identity used by chapter II.B.3.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- The lowered-degree balance: `(4l+14) T⁻ = (2l+2) n - (2l+9) M'` and the vector-ladder
identity `(2l+7)(W⁻ + d⁻) = (2l+7) T⁻ + U' + (2l+5) d⁻ - (2l+9) d⁺`. -/
theorem degree_lowered (hs : 0 < firstHarmonicMass u) (l : ℕ) :
    (4 * (l : ℝ) + 14) * loweredTensor u l
        = (2 * l + 2) * degreeMass u (l + 1) - (2 * l + 9) * weightedMass u (l + 1)
      ∧ (2 * (l : ℝ) + 7) * (loweredWedge u (l + 1) + loweredMass u (l + 1))
        = (2 * l + 7) * loweredTensor u l + transposeMass u (l + 1)
          + (2 * l + 5) * loweredMass u (l + 1) - (2 * l + 9) * raisedMass u (l + 1) := by
  have hmem : ∀ α, componentClass (l + 1) u α ∈ sphericalHarmonic 6 (l + 1) :=
    fun α => harmonicProj_mem 6 (l + 1) _
  -- with `∑‖adj‖² = 7` and `∑‖uⱼ‖² = n`
  have h := tensorStep_ladder (d := 6) l (normalizedHarmonic u) hmem
  rw [sum_normSq_adjoint_eq_seven u hs, ← degreeMass_eq_sum_componentClass] at h
  push_cast at h
  -- Sp + Sm = ∑ ‖sphereMul‖²
  have hadd := tensorStep_add_eq (d := 6) l (normalizedHarmonic u) hmem
  -- weighted mass : M' = n - ∑ ‖sphereMul‖²
  have hwm := weightedMass_eq u (l + 1)
  -- wedge relation : loweredWedge = Sm - X
  have hlw : loweredWedge u (l + 1)
      = (∑ β, ∑ α,
          ‖tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α‖ ^ 2)
        - ∑ β, ∑ α, ⟪tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α,
            tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) α β⟫ := by
    have hA6 := sum_inner_wedge
      (fun β α => tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α)
      (fun β α => tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α)
    simp only [real_inner_self_eq_norm_sq] at hA6
    change (∑ p, ‖wedgeStep l (normalizedHarmonic u) (componentClass (l + 1) u) p‖ ^ 2) = _
    simp only [wedgeStep]
    rw [hA6]
  -- the vector ladder
  have hVL := contractStep_vector_ladder (d := 6) l (normalizedHarmonic u) hmem
  push_cast at hVL
  -- link quantities as array quantities
  have hlm := loweredMass_eq u l
  have hrm : raisedMass u (l + 1)
      = ‖contractStep (l + 2) (normalizedHarmonic u) (componentClass (l + 1) u)‖ ^ 2 :=
    raisedMass_eq u (l + 1)
  have htm : transposeMass u (l + 1)
      = ∑ a, ‖∑ α, (normalizedHarmonic u (EuclideanSpace.single a 1)) α
          • componentClass (l + 1) u α‖ ^ 2 := by
    rw [transposeMass_eq u hs (EuclideanSpace.basisFun (Fin 7) ℝ) (l + 1)]
    simp only [EuclideanSpace.basisFun_apply]
  refine ⟨?_, ?_⟩
  · change (4 * (l : ℝ) + 14)
        * (∑ β, ∑ α,
          ‖tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α‖ ^ 2) = _
    linear_combination -h + (2 * (l : ℝ) + 9) * hadd + (2 * (l : ℝ) + 9) * hwm
  · change (2 * (l : ℝ) + 7)
        * (loweredWedge u (l + 1) + loweredMass u (l + 1)) = (2 * (l : ℝ) + 7)
        * (∑ β, ∑ α,
          ‖tensorStep l (normalizedHarmonic u) (componentClass (l + 1) u) β α‖ ^ 2)
        + transposeMass u (l + 1) + (2 * (l : ℝ) + 5) * loweredMass u (l + 1)
        - (2 * (l : ℝ) + 9) * raisedMass u (l + 1)
    rw [hlw, hlm, hrm, htm]
    linear_combination hVL
/-- If the degree-`j` mass vanishes then so does the weighted degree-`j` mass. -/
theorem weightedMass_zero (j : ℕ) (h0 : degreeMass u j = 0) : weightedMass u j = 0 := by
  have hsum : ∑ α, ‖componentClass j u α‖ ^ 2 = 0 := by
    rw [← degreeMass_eq_sum_componentClass]; exact h0
  have hG : ∀ α, componentClass j u α = 0 := fun α => by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun α _ => sq_nonneg _).mp hsum α
      (Finset.mem_univ α)
    exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
  rw [weightedMass_eq u j, h0]
  simp only [hG, map_zero, norm_zero]
  simp

/-- The weighted-average identities `θ n₂ = n₂ - (11/4) M'₂` and
`θ₄ n₄ = n₄ - (15/8) M'₄` (`main.tex` lines 1368–1369, 2202). -/
theorem theta_mul (ht : 6 < linkEnergy u) (x : Fin 7 → ℝ) :
    (sixHarmonics u x).θ * degreeMass u 2 = degreeMass u 2 - 11 / 4 * weightedMass u 2
      ∧ (sixHarmonics u x).θ₄ * degreeMass u 4 = degreeMass u 4 - 15 / 8 * weightedMass u 4 := by
  have ht' : linkEnergy u - 6 ≠ 0 := by linarith
  have hq2 : (sixHarmonics u x).q 2 = degreeMass u 2 / (linkEnergy u - 6) := rfl
  have hM2 : (sixHarmonics u x).M 2 = weightedMass u 2 / (linkEnergy u - 6) := rfl
  have hq4 : (sixHarmonics u x).q 4 = degreeMass u 4 / (linkEnergy u - 6) := rfl
  have hM4 : (sixHarmonics u x).M 4 = weightedMass u 4 / (linkEnergy u - 6) := rfl
  refine ⟨?_, ?_⟩
  · simp only [SixHarmonics.θ, hq2, hM2]
    split_ifs with hc
    · have h0 : degreeMass u 2 = 0 := by rwa [div_eq_zero_iff, or_iff_left ht'] at hc
      rw [h0, weightedMass_zero u 2 h0]; ring
    · have h0 : degreeMass u 2 ≠ 0 := fun h => hc (by rw [h, zero_div])
      field_simp
  · simp only [SixHarmonics.θ₄, hq4, hM4]
    split_ifs with hc
    · have h0 : degreeMass u 4 = 0 := by rwa [div_eq_zero_iff, or_iff_left ht'] at hc
      rw [h0, weightedMass_zero u 4 h0]; ring
    · have h0 : degreeMass u 4 ≠ 0 := fun h => hc (by rw [h, zero_div])
      field_simp

end HarmonicMap
