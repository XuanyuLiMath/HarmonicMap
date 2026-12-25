module

public import P2.QuadraticPart
public import HarmonicMap.Link.ArrayLinear

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}
  {N : (𝔼 6) →L[ℝ] 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}

/-- **(F1)** In an orthogonal frame `‖N v‖² = ∑ᵢ cᵢ ⟨v, eᵢ⟩²`. -/
theorem normSq_apply_of_frame (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0)
    (v : 𝔼 6) : ‖N v‖ ^ 2 = ∑ i, c i * ⟪v, e i⟫ ^ 2 := by
  conv_lhs => rw [← e.sum_repr' v]
  rw [map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right, hN, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [real_inner_comm (e i) v]; ring

/-- The second moment of a coordinate against the low part `(β + ⟨ξ, T ξ⟩)²`. -/
theorem integral_linear_sq_mul_low_sq (hs : QuadraticSplit y β T h) (v : 𝔼 6) :
    ∫ ξ, ⟪(ξ : 𝔼 6), v⟫ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6))
      = ‖v‖ ^ 2 * β ^ 2 / 7 + 4 / 63 * β * ⟪T v, v⟫
        + (‖v‖ ^ 2 * (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) + 8 / 63 * ‖T v‖ ^ 2)
          / 11 := by
  have cE : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), v⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cq := continuous_sphere_quadratic T
  have iA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => β ^ 2 * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), v⟫))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ((cE.mul cE).const_mul _)
  have iB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      2 * β * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫)) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (((cE.mul cE).mul cq).const_mul _)
  have iC : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ((cE.mul cq).pow 2)
  have iBC : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      2 * β * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫)
        + (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((((cE.mul cE).mul cq).const_mul _).add ((cE.mul cq).pow 2))
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      ⟪(ξ : 𝔼 6), v⟫ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
        = β ^ 2 * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), v⟫)
          + (2 * β * (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫)
            + (⟪(ξ : 𝔼 6), v⟫ * ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) := fun ξ => by ring
  have hI3 := hs.integral_sq_linear_mul v
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add iA iBC,
    integral_const_mul, integral_add iB iC, integral_const_mul, sphere_inner_moment,
    hs.moment v v, real_inner_self_eq_norm_sq]
  push_cast
  linear_combination (1 / 11) * hI3

/-- **(F2)** The integral of `‖N ξ‖²` against the low part. -/
theorem integral_normSq_mul_low_sq (hs : QuadraticSplit y β T h)
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0) :
    ∫ ξ, ‖N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6))
      = (∑ i, c i) / 7 * β ^ 2 + 4 / 63 * β * (∑ i, c i * ⟪T (e i), e i⟫)
        + (∑ i, c i) / 11 * (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 8 / 693 * ∑ i, c i * ‖T (e i)‖ ^ 2 := by
  have cq := continuous_sphere_quadratic T
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖N (ξ : 𝔼 6)‖ ^ 2 :=
    ((N.continuous.comp continuous_subtype_val).norm.pow 2)
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖N (ξ : 𝔼 6)‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
      = ∑ i, c i * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) := fun ξ => by
    rw [normSq_apply_of_frame hN, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hint : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      c i * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)) (sphereMeasure (𝔼 6)) := fun i =>
    (integrable_sphere_of_continuous 6 _
      (((continuous_subtype_val.inner continuous_const).pow 2).mul
        ((continuous_const.add cq).pow 2))).const_mul _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_finsetSum _ fun i _ => hint i]
  have hterm : ∀ i, (∫ ξ, c i * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      ∂(sphereMeasure (𝔼 6)))
      = c i * (β ^ 2 / 7) + 4 / 63 * β * (c i * ⟪T (e i), e i⟫)
        + c i / 11 * (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 8 / 693 * (c i * ‖T (e i)‖ ^ 2) := fun i => by
    rw [integral_const_mul, integral_linear_sq_mul_low_sq hs (e i), e.norm_eq_one i]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div,
    ← Finset.mul_sum]
  ring

/-- **(F3)** The pairing with the omitted field is close to `.6 σ` in `L²`. -/
theorem integral_sq_pairing_sub_le (hu : IsSmoothLink 6 k u)
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0) (hcS : ∑ i, c i ≤ 2.5279)
    {σ : ℝ} (hσ : 0.976944 ≤ σ ^ 2) (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ) :
    ∫ ξ, (⟪u ξ, N ξ⟫ - 0.6 * σ) ^ 2 ∂(sphereMeasure (𝔼 6)) ≤ 0.00943 := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (ξ : 𝔼 6) :=
    N.continuous.comp continuous_subtype_val
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) := cu.inner cN
  have hNc : ∀ i, ‖N (e i)‖ ^ 2 = c i := fun i => by
    rw [← real_inner_self_eq_norm_sq, hN i i]; simp
  have hnorm : (∫ ξ, ‖N ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) = (∑ i, c i) / 7 := by
    rw [integral_normSq_clm (d := 6) N e]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => hNc i
    · push_cast; ring
  have hp2 : (∫ ξ, (⟪u ξ, N ξ⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6)))
      ≤ ∫ ξ, ‖N ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    refine integral_mono (integrable_sphere_of_continuous 6 _ (cp.pow 2))
      (integrable_sphere_of_continuous 6 _ (cN.norm.pow 2)) fun ξ => ?_
    have hle := abs_real_inner_le_norm (u (ξ : 𝔼 6)) (N (ξ : 𝔼 6))
    rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_mul] at hle
    calc (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) ^ 2 = |⟪u (ξ : 𝔼 6), N ξ⟫| ^ 2 := (sq_abs _).symm
      _ ≤ ‖N (ξ : 𝔼 6)‖ ^ 2 := by nlinarith [abs_nonneg (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ), norm_nonneg (N (ξ : 𝔼 6))]
  have hexp : (∫ ξ, (⟪u ξ, N ξ⟫ - 0.6 * σ) ^ 2 ∂(sphereMeasure (𝔼 6)))
      = (∫ ξ, (⟪u ξ, N ξ⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6))) - 0.36 * σ ^ 2 := by
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ((⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) - 0.6 * σ) ^ 2
        = (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) ^ 2
          + ((-(1.2 * σ)) * ⟪u (ξ : 𝔼 6), N ξ⟫ + 0.36 * σ ^ 2) := fun ξ => by ring
    have iBC : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (-(1.2 * σ)) * (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) + 0.36 * σ ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ ((cp.const_mul _).add continuous_const)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add (integrable_sphere_of_continuous 6
        (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) ^ 2) (cp.pow 2)) iBC,
      integral_add ((integrable_sphere_of_continuous 6 _ cp).const_mul _) (integrable_const _),
      integral_const_mul, hp, integral_const, probReal_univ]
    simp; ring
  rw [hexp]
  have : (∑ i, c i) / 7 - 0.36 * σ ^ 2 ≤ 0.00943 := by
    have h1 : (∑ i, c i) / 7 ≤ 2.5279 / 7 := by linarith
    nlinarith [h1, hσ]
  linarith [hp2.trans_eq hnorm]

end HarmonicMap
