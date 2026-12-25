module

public import HarmonicMap.Sphere.QuadraticPart
public import HarmonicMap.Link.ArrayLinear

/-!
# The pairing of `u · N ξ` with an omitted height

`main.tex` lines 2502–2551. The function `u · N ξ` is close to its mean `.6 √s` in `L²`; its
pairings with the square of the part of degree at most two, and with the product of the two parts
of the height, are estimated through the fourth moments of the sphere.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

section

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}
  {N : (𝔼 6) →L[ℝ] 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}

/-- In an orthogonal frame `‖N v‖² = ∑ᵢ cᵢ ⟨v, eᵢ⟩²`. -/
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

/-- The integral of `‖N ξ‖²` against the low part. -/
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

/-- The pairing with the omitted field is close to `.6 σ` in `L²`. -/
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
      _ ≤ ‖N (ξ : 𝔼 6)‖ ^ 2 := by
          nlinarith [abs_nonneg (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ), norm_nonneg (N (ξ : 𝔼 6))]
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

end

section

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}
  {N : (𝔼 6) →L[ℝ] 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}

/-- `∑ ‖T eᵢ‖² = (63/2) G²`. -/
theorem sum_normSq_T_frame (hs : QuadraticSplit y β T h)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) {G : ℝ}
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    ∑ i, ‖T (e i)‖ ^ 2 = 63 / 2 * G ^ 2 := by
  have hq := hs.integral_quadratic_sq e; rw [← hG2] at hq; linarith

/-- `∫ (β + ⟨ξ, T ξ⟩)² = β² + G²`. -/
theorem integral_low_sq_eq (hs : QuadraticSplit y β T h) {G : ℝ}
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6))) = β ^ 2 + G ^ 2 := by
  have cq := continuous_sphere_quadratic T
  have iq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cq
  have iq2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cq.pow 2)
  have iz1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * ⟪(ξ : 𝔼 6), T ξ⟫)
      (sphereMeasure (𝔼 6)) := iq.const_mul (2 * β)
  have iz : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2)
      (sphereMeasure (𝔼 6)) := iz1.add iq2
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
      = β ^ 2 + (2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2) := fun ξ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (integrable_const (β ^ 2)) iz, integral_add iz1 iq2,
    integral_const, probReal_univ, integral_const_mul, hs.mean, ← hG2]
  simp

/-- `∫ ‖.6 u - N ξ‖² = .36 - 1.2 (.6 σ) + (∑ c)/7`. -/
theorem integral_proj_normSq_eq (hu : IsSmoothLink 6 k u)
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0) {σ : ℝ}
    (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ) :
    (∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = 0.36 - 1.2 * (0.6 * σ) + (∑ i, c i) / 7 := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (ξ : 𝔼 6) :=
    N.continuous.comp continuous_subtype_val
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) := cu.inner cN
  have hunorm : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u (ξ : 𝔼 6)‖ = 1 := fun ξ =>
    mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
  have hNc : ∀ i, ‖N (e i)‖ ^ 2 = c i := fun i => by
    rw [← real_inner_self_eq_norm_sq, hN i i]; simp
  have hNsum : (∫ ξ, ‖N ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) = (∑ i, c i) / 7 := by
    rw [integral_normSq_clm (d := 6) N e]; congr 1
    · exact Finset.sum_congr rfl fun i _ => hNc i
    · push_cast; ring
  have ip : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cp
  have iN : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ‖N (ξ : 𝔼 6)‖ ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cN.norm.pow 2)
  have ipm : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => -1.2 * ⟪u (ξ : 𝔼 6), N ξ⟫)
      (sphereMeasure (𝔼 6)) := ip.const_mul (-1.2)
  have isum : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => -1.2 * ⟪u (ξ : 𝔼 6), N ξ⟫ + ‖N ξ‖ ^ 2)
      (sphereMeasure (𝔼 6)) := ipm.add iN
  have hsub : (∫ ξ, (-1.2 * ⟪u (ξ : 𝔼 6), N ξ⟫ + ‖N ξ‖ ^ 2) ∂(sphereMeasure (𝔼 6)))
      = -1.2 * (0.6 * σ) + (∑ i, c i) / 7 := by
    rw [integral_add ipm iN, integral_const_mul, hp, hNsum]
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2
      = 0.36 + (-1.2 * ⟪u (ξ : 𝔼 6), N ξ⟫ + ‖N ξ‖ ^ 2) := fun ξ => by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, hunorm ξ]
    norm_num; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (integrable_const (0.36 : ℝ)) isum, hsub,
    integral_const, probReal_univ]
  ring

/-- Linearity: `∫ (r f + (g - h)) = r ∫ f + (∫ g - ∫ h)`. -/
theorem integral_lin3 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g j : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hj : Integrable j ν) (r : ℝ) :
    (∫ ξ, (r * f ξ + (g ξ - j ξ)) ∂ν)
      = r * (∫ ξ, f ξ ∂ν) + ((∫ ξ, g ξ ∂ν) - ∫ ξ, j ξ ∂ν) := by
  have hgj : Integrable (fun ξ => g ξ - j ξ) ν := hg.sub hj
  rw [integral_add (hf.const_mul r) hgj, integral_sub hg hj, integral_const_mul]

/-- The retained square identity for the omitted column. -/
theorem integral_pairing_low_eq (hu : IsSmoothLink 6 k u) (T : (𝔼 6) →L[ℝ] 𝔼 6) (β : ℝ) :
    1.2 * (∫ ξ, ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
      = 0.36 * (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, ‖N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
        - ∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
            ∂(sphereMeasure (𝔼 6)) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (ξ : 𝔼 6) :=
    N.continuous.comp continuous_subtype_val
  have cq := continuous_sphere_quadratic T
  have cz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 :=
    (continuous_const.add cq).pow 2
  have cM : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 :=
    ((cu.const_smul (0.6 : ℝ)).sub cN).norm.pow 2
  have hunorm : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖u (ξ : 𝔼 6)‖ = 1 := fun ξ =>
    mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
  have hMpt : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2
      = 0.36 - 1.2 * ⟪u (ξ : 𝔼 6), N ξ⟫ + ‖N ξ‖ ^ 2 := fun ξ => by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, hunorm ξ]
    norm_num; ring
  have iNz : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => ‖N (ξ : 𝔼 6)‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ((cN.norm.pow 2).mul cz)
  have iMz : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cM.mul cz)
  have iz2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cz
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      1.2 * (⟪u (ξ : 𝔼 6), N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      = 0.36 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 + (‖N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
        - ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2) := fun ξ => by
    rw [hMpt ξ]; ring
  have key : (∫ ξ, 1.2 * (⟪u (ξ : 𝔼 6), N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2)
      ∂(sphereMeasure (𝔼 6)))
      = 0.36 * (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
        + ((∫ ξ, ‖N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
          - ∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
            ∂(sphereMeasure (𝔼 6))) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_lin3 iz2 iNz iMz 0.36]
  rw [← integral_const_mul, key]; ring

end

section

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}
  {N : (𝔼 6) →L[ℝ] 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}

/-- The pointwise bound `(β + ⟨ξ, T ξ⟩)² ≤ (|β| + 5.197 G)²` on the sphere. -/
theorem low_sq_le (hs : QuadraticSplit y β T h) {G : ℝ} (hG : 0 ≤ G)
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) {ξ : 𝔼 6} (hξ : ‖ξ‖ = 1) :
    (β + ⟪ξ, T ξ⟫) ^ 2 ≤ (|β| + 5.197 * G) ^ 2 := by
  have hq := hs.sq_quadratic_le hξ
  rw [← hG2] at hq
  have hqa : |⟪ξ, T ξ⟫| ≤ 5.197 * G := by
    rw [abs_le]; exact abs_le_of_sq_le_sq' (by nlinarith [hq, sq_nonneg G]) (by positivity)
  have hz : |β + ⟪ξ, T ξ⟫| ≤ |β| + 5.197 * G := (abs_add_le _ _).trans (by linarith [hqa])
  calc (β + ⟪ξ, T ξ⟫) ^ 2 = |β + ⟪ξ, T ξ⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (|β| + 5.197 * G) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz 2

/-- The pairing with the omitted field against the remainder is small in `L²`. -/
theorem pairing_high_sq_le (hu : IsSmoothLink 6 k u) (hs : QuadraticSplit y β T h)
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0) (hcS : ∑ i, c i ≤ 2.5279)
    {σ : ℝ} (hσ2 : 0.976944 ≤ σ ^ 2)
    (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ) {G : ℝ} (hG : 0 ≤ G)
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    (∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ 0.0973 ^ 2 * ((|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (ξ : 𝔼 6) :=
    N.continuous.comp continuous_subtype_val
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) := cu.inner cN
  have cq := continuous_sphere_quadratic T
  have ch : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) :=
    continuous_sphere_restrict hs.smooth.continuousOn
  have cz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫) :=
    continuous_const.add cq
  have cw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) * (β + ⟪(ξ : 𝔼 6), T ξ⟫) :=
    ch.mul cz
  have ipsub : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) - 0.6 * σ :=
    cp.sub continuous_const
  -- `∫ h (β + q) = 0`
  have ibh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => β * h (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := (integrable_sphere_of_continuous 6 _ ch).const_mul β
  have iqh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cq.mul ch)
  have hz0 : (∫ ξ, h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ∂(sphereMeasure (𝔼 6))) = 0 := by
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) = β * h ξ + ⟪(ξ : 𝔼 6), T ξ⟫ * h ξ := fun ξ => by ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add ibh iqh,
      integral_const_mul, hs.rest_zero, hs.integral_quadratic_mul_rest, mul_zero, add_zero]
  -- replace `⟪u, N ξ⟫` by `⟪u, N ξ⟫ - 0.6 σ`
  have iw : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cw
  have hrepl : (∫ ξ, ⟪u ξ, N ξ⟫ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, (⟪u ξ, N ξ⟫ - 0.6 * σ) * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
          ∂(sphereMeasure (𝔼 6)) := by
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
        = (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫))
          + 0.6 * σ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) := fun ξ => by ring
    have if1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (ipsub.mul cw)
    have if2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        0.6 * σ * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)))
        (sphereMeasure (𝔼 6)) := iw.const_mul (0.6 * σ)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add if1 if2, integral_const_mul, hz0, mul_zero, add_zero]
  rw [hrepl]
  -- Cauchy–Schwarz
  have hCS := sq_integral_le_of_sq_le
    (h := fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)))
    (f := fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) ^ 2)
    (g := fun ξ : sphere (0 : 𝔼 6) 1 => (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ^ 2)
    (integrable_sphere_of_continuous 6 _ (ipsub.mul cw))
    (integrable_sphere_of_continuous 6 _ (ipsub.pow 2))
    (integrable_sphere_of_continuous 6 _ (cw.pow 2))
    (fun ξ => sq_nonneg _) (fun ξ => sq_nonneg _) (fun ξ => le_of_eq (by rw [mul_pow]))
  have hF3 := integral_sq_pairing_sub_le hu hN hcS hσ2 hp
  -- bound `∫ (h z)² ≤ (|β|+5.197 G)² ∫ h²`
  have cconst : Continuous fun _ : sphere (0 : 𝔼 6) 1 => (|β| + 5.197 * G) ^ 2 := continuous_const
  have ch2 : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) ^ 2 := ch.pow 2
  have hHZ : (∫ ξ, (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ^ 2 ∂(sphereMeasure (𝔼 6)))
      ≤ (|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have hb : ∀ ξ : sphere (0 : 𝔼 6) 1, (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ^ 2
        ≤ (|β| + 5.197 * G) ^ 2 * h ξ ^ 2 := fun ξ => by
      rw [mul_pow, mul_comm ((|β| + 5.197 * G) ^ 2)]
      exact mul_le_mul_of_nonneg_left (low_sq_le hs hG hG2 (mem_sphere_zero_iff_norm.mp ξ.2))
        (sq_nonneg _)
    calc (∫ ξ, (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ^ 2 ∂(sphereMeasure (𝔼 6)))
        ≤ ∫ ξ, (|β| + 5.197 * G) ^ 2 * h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
          integral_mono (integrable_sphere_of_continuous 6 _ (cw.pow 2))
            (integrable_sphere_of_continuous 6 _ (cconst.mul ch2)) hb
      _ = (|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := integral_const_mul _ _
  -- combine
  have hfnn : 0 ≤ ∫ ξ, (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => sq_nonneg _
  have hgnn : 0 ≤ ∫ ξ, (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    integral_nonneg fun ξ => sq_nonneg _
  have hX : 0 ≤ (|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun ξ => sq_nonneg _)
  calc (∫ ξ, (⟪u ξ, N ξ⟫ - 0.6 * σ) * (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ∂(sphereMeasure (𝔼 6))) ^ 2
      ≤ (∫ ξ, (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) ^ 2 ∂(sphereMeasure (𝔼 6)))
          * ∫ ξ, (h ξ * (β + ⟪(ξ : 𝔼 6), T ξ⟫)) ^ 2 ∂(sphereMeasure (𝔼 6)) := hCS
    _ ≤ 0.00943 * ((|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) :=
        mul_le_mul hF3 hHZ hgnn (by norm_num)
    _ ≤ 0.0973 ^ 2 * ((|β| + 5.197 * G) ^ 2 * ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) :=
        mul_le_mul_of_nonneg_right (by norm_num) hX

end

section

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}
  {N : (𝔼 6) →L[ℝ] 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}

/-- The pairing with the omitted field dominates the retained square. -/
theorem pairing_low_ge (hu : IsSmoothLink 6 k u) {y : (𝔼 6) → ℝ}
    (hs : QuadraticSplit y β T h)
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0) (hc0 : ∀ i, 0.086 ≤ c i)
    (hc1 : ∑ i, (c i - 0.36) ^ 2 ≤ 0.10669) (hcL : 2.52 ≤ ∑ i, c i) (hcS : ∑ i, c i ≤ 2.5279)
    {σ : ℝ} (hσ : 0.9884 ≤ σ) (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ) {G : ℝ}
    (hG : 0 ≤ G) (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    0.6 * β ^ 2 + 0.5169 * G ^ 2 - 0.098 * (|β| * G) - 0.00792 * (|β| + 5.197 * G) ^ 2
      ≤ ∫ ξ, ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have cq := continuous_sphere_quadratic T
  have cz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 :=
    (continuous_const.add cq).pow 2
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (ξ : 𝔼 6) :=
    N.continuous.comp continuous_subtype_val
  have cM : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 :=
    ((cu.const_smul (0.6 : ℝ)).sub cN).norm.pow 2
  -- `z² ≤ (|β| + 5.197 G)²`
  have hzbound : ∀ ξ : sphere (0 : 𝔼 6) 1, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ≤ (|β| + 5.197 * G) ^ 2 := by
    intro ξ
    have hq := hs.sq_quadratic_le (mem_sphere_zero_iff_norm.mp ξ.2)
    rw [← hG2] at hq
    have hqa : |⟪(ξ : 𝔼 6), T ξ⟫| ≤ 5.197 * G := by
      rw [abs_le]; exact abs_le_of_sq_le_sq' (by nlinarith [hq, sq_nonneg G]) (by positivity)
    have hz : |β + ⟪(ξ : 𝔼 6), T ξ⟫| ≤ |β| + 5.197 * G := (abs_add_le _ _).trans (by linarith [hqa])
    calc (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 = |β + ⟪(ξ : 𝔼 6), T ξ⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (|β| + 5.197 * G) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hzsq := integral_low_sq_eq hs hG2
  have hMval := integral_proj_normSq_eq hu hN hp
  have cconst : Continuous fun _ : sphere (0 : 𝔼 6) 1 => (|β| + 5.197 * G) ^ 2 := continuous_const
  have hMintle : (∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
      ∂(sphereMeasure (𝔼 6))) ≤ (|β| + 5.197 * G) ^ 2 * 0.009481 := by
    have hb : ∀ ξ : sphere (0 : 𝔼 6) 1,
        ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
          ≤ (|β| + 5.197 * G) ^ 2 * ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 := fun ξ => by
      rw [mul_comm ((|β| + 5.197 * G) ^ 2)]
      exact mul_le_mul_of_nonneg_left (hzbound ξ) (sq_nonneg _)
    calc (∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2 * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
            ∂(sphereMeasure (𝔼 6)))
        ≤ ∫ ξ, (|β| + 5.197 * G) ^ 2 * ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2
            ∂(sphereMeasure (𝔼 6)) :=
          integral_mono (integrable_sphere_of_continuous 6 _ (cM.mul cz))
            (integrable_sphere_of_continuous 6 _ (cconst.mul cM)) hb
      _ = (|β| + 5.197 * G) ^ 2 * ∫ ξ, ‖(0.6 : ℝ) • u (ξ : 𝔼 6) - N ξ‖ ^ 2
            ∂(sphereMeasure (𝔼 6)) := integral_const_mul _ _
      _ = (|β| + 5.197 * G) ^ 2 * (0.36 - 1.2 * (0.6 * σ) + (∑ i, c i) / 7) := by rw [hMval]
      _ ≤ (|β| + 5.197 * G) ^ 2 * 0.009481 :=
          mul_le_mul_of_nonneg_left
            (by nlinarith [show (∑ i, c i) / 7 ≤ 2.5279 / 7 from by linarith, hσ]) (sq_nonneg _)
  have hTEsum := sum_normSq_T_frame hs e hG2
  have hS1 : (∑ i, c i * ⟪T (e i), e i⟫) ^ 2 ≤ 0.10669 * (63 / 2 * G ^ 2) := by
    have hsum0 := hs.sum_inner_apply e
    have heq : ∑ i, c i * ⟪T (e i), e i⟫ = ∑ i, (c i - 0.36) * ⟪T (e i), e i⟫ := by
      rw [Finset.sum_congr rfl (fun i _ => (by ring : (c i - 0.36) * ⟪T (e i), e i⟫
        = c i * ⟪T (e i), e i⟫ - 0.36 * ⟪T (e i), e i⟫)), Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum0, mul_zero, sub_zero]
    rw [heq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => c i - 0.36)
      (fun i => (⟪T (e i), e i⟫ : ℝ))
    have hTEsqle : ∑ i, (⟪T (e i), e i⟫ : ℝ) ^ 2 ≤ ∑ i, ‖T (e i)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        have hle := abs_real_inner_le_norm (T (e i)) (e i)
        rw [e.norm_eq_one i, mul_one] at hle
        rw [← sq_abs (⟪T (e i), e i⟫ : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    calc (∑ i, (c i - 0.36) * ⟪T (e i), e i⟫) ^ 2
        ≤ (∑ i, (c i - 0.36) ^ 2) * ∑ i, (⟪T (e i), e i⟫ : ℝ) ^ 2 := hcs
      _ ≤ 0.10669 * (63 / 2 * G ^ 2) := by
        rw [← hTEsum]
        exact mul_le_mul hc1 hTEsqle (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hS2 : 0.086 * (63 / 2 * G ^ 2) ≤ ∑ i, c i * ‖T (e i)‖ ^ 2 := by
    rw [← hTEsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc0 i) (sq_nonneg _)
  have hS1abs : |∑ i, c i * ⟪T (e i), e i⟫| ≤ 1.8334 * G := by
    rw [abs_le]; exact abs_le_of_sq_le_sq' (by nlinarith [hS1, sq_nonneg G]) (by positivity)
  have hF2 := integral_normSq_mul_low_sq hs hN
  rw [← hG2] at hF2
  have hc7 : 2.52 / 7 * β ^ 2 ≤ (∑ i, c i) / 7 * β ^ 2 := by nlinarith [hcL, sq_nonneg β]
  have hc11 : 2.52 / 11 * G ^ 2 ≤ (∑ i, c i) / 11 * G ^ 2 := by nlinarith [hcL, sq_nonneg G]
  have hcross : -(4 / 63 * 1.8334) * (|β| * G) ≤ 4 / 63 * β * (∑ i, c i * ⟪T (e i), e i⟫) := by
    have h1 : |β| * |∑ i, c i * ⟪T (e i), e i⟫| ≤ |β| * (1.8334 * G) :=
      mul_le_mul_of_nonneg_left hS1abs (abs_nonneg β)
    nlinarith [neg_abs_le (β * (∑ i, c i * ⟪T (e i), e i⟫)),
      abs_mul β (∑ i, c i * ⟪T (e i), e i⟫), h1]
  have hS2b : 8 / 693 * (0.086 * (63 / 2 * G ^ 2)) ≤ 8 / 693 * (∑ i, c i * ‖T (e i)‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hS2 (by norm_num)
  have hgoal : 1.2 * (0.6 * β ^ 2 + 0.5169 * G ^ 2 - 0.098 * (|β| * G)
      - 0.00792 * (|β| + 5.197 * G) ^ 2)
      ≤ 1.2 * (∫ ξ, ⟪u ξ, N ξ⟫ * (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6))) := by
    rw [integral_pairing_low_eq hu T β, hzsq, hF2]
    nlinarith [hc7, hc11, hcross, hS2b, hMintle, sq_nonneg G, mul_nonneg (abs_nonneg β) hG,
      sq_nonneg (|β| + 5.197 * G)]
  linarith [hgoal]

end

end HarmonicMap
