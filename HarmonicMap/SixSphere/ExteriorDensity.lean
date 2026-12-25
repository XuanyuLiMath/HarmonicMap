module

public import HarmonicMap.Link.ArrayLinear
public import HarmonicMap.Link.Array
public import HarmonicMap.Calculus.LinearHomExt
public import HarmonicMap.Calculus.Bivector
public import HarmonicMap.SixSphere.NormalizedFrame

/-!
# Pointwise densities and integrals for the exterior-product identities

`main.tex` II.B.3, lines 3133–3161. The contraction identities for the differential of a linear
map, the frame diagonalization of `AᵗA`, the pointwise densities of `ℛ` and `𝒥`, and the nine
integrals that enter the two identities (E.D).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-! ### Contraction identities -/

/-- Parseval for the standard basis. -/
theorem sum_inner_single_mul (a c : 𝔼 6) :
    ∑ i, ⟪a, EuclideanSpace.single i 1⟫ * ⟪c, EuclideanSpace.single i 1⟫ = ⟪a, c⟫ := by
  rw [← (EuclideanSpace.basisFun (Fin 7) ℝ).sum_inner_mul_inner a c]
  exact Finset.sum_congr rfl fun i _ => by
    rw [EuclideanSpace.basisFun_apply, real_inner_comm c (EuclideanSpace.single i 1)]

/-- Parseval, squared, for the standard basis. -/
theorem sum_inner_single_sq (a : 𝔼 6) :
    ∑ i, ⟪a, EuclideanSpace.single i 1⟫ ^ 2 = ‖a‖ ^ 2 := by
  rw [← (EuclideanSpace.basisFun (Fin 7) ℝ).sum_sq_inner_left a]
  exact Finset.sum_congr rfl fun i _ => by rw [EuclideanSpace.basisFun_apply]

/-- The contraction of two target vectors against the differential of a linear map. -/
theorem sum_inner_conformalField_linear (A : (𝔼 6) →L[ℝ] 𝔼 k) (w w' : 𝔼 k)
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    ∑ i, ⟪w, conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫
        * ⟪w', conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫
      = ⟪A.adjoint w, A.adjoint w'⟫ - ⟪w, A ξ⟫ * ⟪w', A ξ⟫ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hstep : ∀ (v : 𝔼 k) (i : Fin 7),
      ⟪v, conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫
      = ⟪A.adjoint v, EuclideanSpace.single i 1⟫ - ⟪ξ, EuclideanSpace.single i 1⟫ * ⟪v, A ξ⟫ :=
    fun v i => by
      rw [conformalField_clm A _ hξ, inner_sub_right, real_inner_smul_right,
        ← ContinuousLinearMap.adjoint_inner_left A (EuclideanSpace.single i 1) v]
  simp only [hstep]
  have expand : ∀ i : Fin 7,
      (⟪A.adjoint w, EuclideanSpace.single i 1⟫ - ⟪ξ, EuclideanSpace.single i 1⟫ * ⟪w, A ξ⟫)
        * (⟪A.adjoint w', EuclideanSpace.single i 1⟫
          - ⟪ξ, EuclideanSpace.single i 1⟫ * ⟪w', A ξ⟫)
      = ⟪A.adjoint w, EuclideanSpace.single i 1⟫ * ⟪A.adjoint w', EuclideanSpace.single i 1⟫
        - ⟪w', A ξ⟫ * (⟪A.adjoint w, EuclideanSpace.single i 1⟫ * ⟪ξ, EuclideanSpace.single i 1⟫)
        - ⟪w, A ξ⟫ * (⟪A.adjoint w', EuclideanSpace.single i 1⟫ * ⟪ξ, EuclideanSpace.single i 1⟫)
        + ⟪w, A ξ⟫ * ⟪w', A ξ⟫
          * (⟪ξ, EuclideanSpace.single i 1⟫ * ⟪ξ, EuclideanSpace.single i 1⟫) := fun i => by ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_inner_single_mul (A.adjoint w) (A.adjoint w'), sum_inner_single_mul (A.adjoint w) ξ,
    sum_inner_single_mul (A.adjoint w') ξ, sum_inner_single_mul ξ ξ,
    ContinuousLinearMap.adjoint_inner_left A ξ w, ContinuousLinearMap.adjoint_inner_left A ξ w',
    real_inner_self_eq_norm_sq, hξn]
  ring

/-- The squared norm of the differential of a linear map, summed over the standard frame. -/
theorem sum_normSq_conformalField_linear (A : (𝔼 6) →L[ℝ] 𝔼 k)
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    ∑ i, ‖conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ‖ ^ 2
      = (∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2) - ‖A ξ‖ ^ 2 := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hstep : ∀ i : Fin 7,
      ‖conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ‖ ^ 2
      = ‖A (EuclideanSpace.single i 1)‖ ^ 2
        - 2 * (⟪ξ, EuclideanSpace.single i 1⟫ * ⟪A (EuclideanSpace.single i 1), A ξ⟫)
        + ⟪ξ, EuclideanSpace.single i 1⟫ ^ 2 * ‖A ξ‖ ^ 2 := by
    intro i
    rw [conformalField_clm A _ hξ, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (A ξ) (A (EuclideanSpace.single i 1))]
    ring
  have emid : ∑ i, ⟪ξ, EuclideanSpace.single i 1⟫ * ⟪A (EuclideanSpace.single i 1), A ξ⟫
      = ‖A ξ‖ ^ 2 := by
    have hcoord : ∀ i : Fin 7, ⟪A (EuclideanSpace.single i 1), A ξ⟫
        = ⟪A.adjoint (A ξ), EuclideanSpace.single i 1⟫ := fun i =>
      ((ContinuousLinearMap.adjoint_inner_left A (EuclideanSpace.single i 1) (A ξ)).trans
        (real_inner_comm (A (EuclideanSpace.single i 1)) (A ξ))).symm
    simp only [hcoord]
    rw [sum_inner_single_mul ξ (A.adjoint (A ξ)), ContinuousLinearMap.adjoint_inner_right A ξ (A ξ),
      real_inner_self_eq_norm_sq]
  simp only [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [emid, sum_inner_single_sq ξ, hξn]
  ring

/-! ### Frame diagonalization -/

/-- In a singular frame, `AᵗA e_i = s x_i e_i`. -/
theorem adjoint_firstHarmonic_eq {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (i : Fin 7) :
    (firstHarmonic u).adjoint (firstHarmonic u (e i)) = (firstHarmonicMass u * x i) • e i := by
  conv_lhs => rw [← e.sum_repr' ((firstHarmonic u).adjoint (firstHarmonic u (e i)))]
  have hterm : ∀ j, ⟪e j, (firstHarmonic u).adjoint (firstHarmonic u (e i))⟫ • e j
      = (if j = i then firstHarmonicMass u * x i else 0) • e j := by
    intro j
    rw [ContinuousLinearMap.adjoint_inner_right, hF.inner_firstHarmonic j i]
    split_ifs with h
    · rw [h]
    · rfl
  simp only [hterm, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp

/-- The sum of eigenvalue squares, `∑ x_i² = 7 (d + 1)`. -/
theorem sum_x_sq {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    ∑ i, x i ^ 2 = 7 * (spread x + 1) := by
  have hsum7 : ∑ i, x i = 7 := (normalized_frame hF hs).2.2
  have hexp : ∑ i, (x i - 1) ^ 2 = (∑ i, x i ^ 2) - 2 * (∑ i, x i) + 7 := by
    have h : ∀ i : Fin 7, (x i - 1) ^ 2 = x i ^ 2 - 2 * x i + 1 := fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  rw [spread, hexp, hsum7]; ring

/-- `∑ ‖A single i 1‖² = 7 s`, the trace of `AᵗA`. -/
theorem sum_normSq_firstHarmonic_single (u : (𝔼 6) → 𝔼 k) :
    ∑ i, ‖firstHarmonic u (EuclideanSpace.single i 1)‖ ^ 2 = 7 * firstHarmonicMass u := by
  have h := integral_normSq_clm (d := 6) (firstHarmonic u) (EuclideanSpace.basisFun (Fin 7) ℝ)
  simp only [EuclideanSpace.basisFun_apply] at h
  rw [firstHarmonicMass, h]; push_cast; ring

/-- `∑ ⟪A e_i, A e_i⟫ = 7 s`. -/
theorem sum_inner_firstHarmonic_frame {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    ∑ i, ⟪firstHarmonic u (e i), firstHarmonic u (e i)⟫ = 7 * firstHarmonicMass u := by
  have hsum7 : ∑ i, x i = 7 := (normalized_frame hF hs).2.2
  have : ∀ i, ⟪firstHarmonic u (e i), firstHarmonic u (e i)⟫ = firstHarmonicMass u * x i := by
    intro i; rw [hF.inner_firstHarmonic i i]; simp
  simp only [this, ← Finset.mul_sum, hsum7]; ring

/-! ### The density of the current defect -/

/-- The squared norm of a three-term combination in a real inner product space. -/
theorem normSq_comb {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (P Q S : W) :
    ‖P - S - (5 / 2 : ℝ) • (Q - S)‖ ^ 2
      = ‖P‖ ^ 2 + 25 / 4 * ‖Q‖ ^ 2 + 9 / 4 * ‖S‖ ^ 2
        - 5 * ⟪P, Q⟫ + 3 * ⟪P, S⟫ - 15 / 2 * ⟪Q, S⟫ := by
  simp only [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm S P, real_inner_comm Q P, real_inner_comm S Q]
  ring

/-- The pointwise density of `ℛ`: the sum of `|ω_i|²` for `ω = u ∧ du - v ∧ dv - (5/2)(u-v) ∧ dv`,
`v = A ξ`, in the nine scalars of `main.tex` lines 3150–3161. -/
theorem currentDefect_density (hu : IsSmoothLink 6 k u) (A : (𝔼 6) →L[ℝ] 𝔼 k)
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    ∑ i, ‖bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
        - bivector (A ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)
        - (5 / 2 : ℝ) • bivector (u ξ - A ξ)
          (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)‖ ^ 2
      = gradNormSq (homExt u) ξ
        + 25 / 4 * ((∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2) - ‖A ξ‖ ^ 2
          - ‖A.adjoint (u ξ)‖ ^ 2 + ⟪u ξ, A ξ⟫ ^ 2)
        + 9 / 4 * (‖A ξ‖ ^ 2 * (∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2) - ‖A.adjoint (A ξ)‖ ^ 2)
        - 5 * currentPairing u u A ξ + 3 * currentPairing u (fun ζ => A ζ) A ξ
        - 15 / 2 * (⟪u ξ, A ξ⟫ * (∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2)
          - ⟪A.adjoint (u ξ), A.adjoint (A ξ)⟫) := by
  have hξn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  -- sub-sum of `|P_i|²`
  have hP : ∑ i, ‖bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)‖ ^ 2
      = gradNormSq (homExt u) ξ := by
    rw [gradNormSq_homExt_eq_sum_conformalField]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [normSq_bivector, hξn, inner_conformalField_eq_zero hu _ hξ]; ring
  -- sub-sum of `|Q_i|²`
  have hQ : ∑ i, ‖bivector (u ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)‖ ^ 2
      = (∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2) - ‖A ξ‖ ^ 2 - ‖A.adjoint (u ξ)‖ ^ 2
        + ⟪u ξ, A ξ⟫ ^ 2 := by
    have e1 :
        ∑ i, ‖bivector (u ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)‖ ^ 2
        = (∑ i, ‖conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ‖ ^ 2)
          - ∑ i, ⟪u ξ, conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [normSq_bivector, hξn]; ring
    have e2 : ∑ i, ⟪u ξ, conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫ ^ 2
        = ‖A.adjoint (u ξ)‖ ^ 2 - ⟪u ξ, A ξ⟫ ^ 2 := by
      have h := sum_inner_conformalField_linear A (u ξ) (u ξ) hξ
      simp only [← pow_two, real_inner_self_eq_norm_sq] at h
      exact h
    rw [e1, sum_normSq_conformalField_linear A hξ, e2]; ring
  -- sub-sum of `|S_i|²`
  have hS : ∑ i, ‖bivector (A ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)‖ ^ 2
      = ‖A ξ‖ ^ 2 * (∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2) - ‖A.adjoint (A ξ)‖ ^ 2 := by
    have e1 :
        ∑ i, ‖bivector (A ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)‖ ^ 2
        = ‖A ξ‖ ^ 2 * (∑ i, ‖conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ‖ ^ 2)
          - ∑ i, ⟪A ξ, conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [normSq_bivector]
    have e2 : ∑ i, ⟪A ξ, conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫ ^ 2
        = ‖A.adjoint (A ξ)‖ ^ 2 - (‖A ξ‖ ^ 2) ^ 2 := by
      have h := sum_inner_conformalField_linear A (A ξ) (A ξ) hξ
      simp only [← pow_two, real_inner_self_eq_norm_sq] at h
      exact h
    rw [e1, sum_normSq_conformalField_linear A hξ, e2]; ring
  -- cross sum `⟪P_i, Q_i⟫` as a current pairing
  have hPQ : ∑ i, ⟪bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ),
        bivector (u ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)⟫
      = currentPairing u u A ξ := by
    rw [← wedgePairing_clm hu.contDiffOn u A hξ, wedgePairing]
    exact Finset.sum_congr rfl fun i _ => inner_bivector _ _ _ _
  -- cross sum `⟪P_i, S_i⟫` as a current pairing
  have hPS : ∑ i, ⟪bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ),
        bivector (A ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)⟫
      = currentPairing u (fun ζ => A ζ) A ξ := by
    rw [← wedgePairing_clm hu.contDiffOn (fun ζ => A ζ) A hξ, wedgePairing]
    exact Finset.sum_congr rfl fun i _ => inner_bivector _ _ _ _
  -- cross sum `⟪Q_i, S_i⟫`
  have hQS : ∑ i, ⟪bivector (u ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ),
        bivector (A ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)⟫
      = ⟪u ξ, A ξ⟫ * (∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2)
        - ⟪A.adjoint (u ξ), A.adjoint (A ξ)⟫ := by
    have e1 : ∑ i, ⟪bivector (u ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ),
          bivector (A ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)⟫
        = ⟪u ξ, A ξ⟫ * (∑ i, ‖conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ‖ ^ 2)
          - ∑ i, ⟪u ξ, conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫
            * ⟪A ξ, conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_bivector, real_inner_self_eq_norm_sq,
        real_inner_comm (A ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)]
    rw [e1, sum_normSq_conformalField_linear A hξ,
      sum_inner_conformalField_linear A (u ξ) (A ξ) hξ, real_inner_self_eq_norm_sq]
    ring
  -- assemble via the per-index expansion
  have key : ∀ i, ‖bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
        - bivector (A ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)
        - (5 / 2 : ℝ) • bivector (u ξ - A ξ)
          (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)‖ ^ 2
      = ‖bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)‖ ^ 2
        + 25 / 4 * ‖bivector (u ξ)
            (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)‖ ^ 2
        + 9 / 4 * ‖bivector (A ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)‖ ^ 2
        - 5 * ⟪bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ),
            bivector (u ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)⟫
        + 3 * ⟪bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ),
            bivector (A ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)⟫
        - 15 / 2 * ⟪bivector (u ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ),
            bivector (A ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)⟫ := by
    intro i
    rw [bivector_sub_left, normSq_comb]
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hP, hQ, hS, hPQ, hPS, hQS]

/-! ### The density of the wedge defect -/

/-- The radial part of `∑ ⟨∂ᵢu, ∂ᵢv⟩` vanishes: `∑ ⟨∂ᵢu, V_i⟩ = ∑ ⟨∂ᵢu, A e_i⟩`. -/
theorem sum_inner_conformalField_radial (hu : IsSmoothLink 6 k u) (A : (𝔼 6) →L[ℝ] 𝔼 k)
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
        conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫
      = ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, A (EuclideanSpace.single i 1)⟫ := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
  have h0 : ∑ i, (ξ : 𝔼 6) i • conformalField u (EuclideanSpace.single i 1) ξ = 0 := by
    have h1 : ∀ (T : (𝔼 6) →L[ℝ] 𝔼 k) (w : 𝔼 6),
        ∑ i, w i • T (EuclideanSpace.single i 1) = T w := fun T w => by
      have hw : w = ∑ i, w i • (EuclideanSpace.single i 1 : 𝔼 6) := by
        simpa using ((EuclideanSpace.basisFun (Fin 7) ℝ).sum_repr w).symm
      conv_rhs => rw [hw]
      simp only [map_sum, map_smul]
    exact (h1 (fderiv ℝ (homExt u) ξ) ξ).trans (fderiv_homExt_apply_self_eq_zero hu.contDiffOn hξ0)
  have hstep : ∀ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
        conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫
      = ⟪conformalField u (EuclideanSpace.single i 1) ξ, A (EuclideanSpace.single i 1)⟫
        - ⟪ξ, EuclideanSpace.single i 1⟫
          * ⟪conformalField u (EuclideanSpace.single i 1) ξ, A ξ⟫ := fun i => by
    rw [conformalField_clm A _ hξ, inner_sub_right, real_inner_smul_right]
  simp only [hstep, Finset.sum_sub_distrib]
  rw [sub_eq_self]
  have hcomm : ∑ i, ⟪ξ, EuclideanSpace.single i 1⟫
      * ⟪conformalField u (EuclideanSpace.single i 1) ξ, A ξ⟫
      = ⟪∑ i, (ξ : 𝔼 6) i • conformalField u (EuclideanSpace.single i 1) ξ, A ξ⟫ := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_smul_left, EuclideanSpace.inner_single_right]; simp
  rw [hcomm, h0, inner_zero_left]

/-- The pointwise density of `𝒥` (`main.tex` line 3134). -/
theorem wedgeDefect_density (hu : IsSmoothLink 6 k u) (A : (𝔼 6) →L[ℝ] 𝔼 k)
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    (∑ i, ‖bivector (conformalField u (EuclideanSpace.single i 1) ξ) (A ξ)
        + bivector (u ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)‖ ^ 2)
      - 6 * ‖bivector (u ξ) (A ξ)‖ ^ 2
      + ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, A ξ⟫ ^ 2
      = ‖A ξ‖ ^ 2 * gradNormSq (homExt u) ξ + (∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2)
        - 7 * ‖A ξ‖ ^ 2 - ‖A.adjoint (u ξ)‖ ^ 2 + 7 * ⟪u ξ, A ξ⟫ ^ 2
        - 2 * (⟪u ξ, A ξ⟫
          * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
              A (EuclideanSpace.single i 1)⟫) := by
  have hξn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  have huU : ∀ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, u ξ⟫ = 0 := fun i => by
    rw [real_inner_comm]; exact inner_conformalField_eq_zero hu _ hξ
  have huV2 : ∑ i, ⟪u ξ, conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫ ^ 2
      = ‖A.adjoint (u ξ)‖ ^ 2 - ⟪u ξ, A ξ⟫ ^ 2 := by
    have h := sum_inner_conformalField_linear A (u ξ) (u ξ) hξ
    simp only [← pow_two, real_inner_self_eq_norm_sq] at h
    exact h
  have hS1 : (∑ i, ‖bivector (conformalField u (EuclideanSpace.single i 1) ξ) (A ξ)
        + bivector (u ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)‖ ^ 2)
      = ‖A ξ‖ ^ 2 * (∑ i, ‖conformalField u (EuclideanSpace.single i 1) ξ‖ ^ 2)
        - (∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, A ξ⟫ ^ 2)
        - 2 * (⟪u ξ, A ξ⟫ * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
            conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫)
        + (∑ i, ‖conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ‖ ^ 2)
        - (∑ i, ⟪u ξ, conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫ ^ 2) := by
    have hper : ∀ i, ‖bivector (conformalField u (EuclideanSpace.single i 1) ξ) (A ξ)
          + bivector (u ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)‖ ^ 2
        = ‖A ξ‖ ^ 2 * ‖conformalField u (EuclideanSpace.single i 1) ξ‖ ^ 2
          - ⟪conformalField u (EuclideanSpace.single i 1) ξ, A ξ⟫ ^ 2
          - 2 * (⟪u ξ, A ξ⟫ * ⟪conformalField u (EuclideanSpace.single i 1) ξ,
              conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫)
          + ‖conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ‖ ^ 2
          - ⟪u ξ, conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ⟫ ^ 2 := fun i => by
      rw [norm_add_sq_real, normSq_bivector, normSq_bivector, inner_bivector, hξn, huU i,
        real_inner_comm (u ξ) (A ξ)]
      ring
    simp only [hper, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hS1, normSq_bivector (u ξ) (A ξ), hξn, sum_normSq_conformalField_linear A hξ,
    sum_inner_conformalField_radial hu A hξ, huV2,
    ← gradNormSq_homExt_eq_sum_conformalField u ξ]
  ring

/-! ### The nine integrals -/

/-- `∫ u · A ξ = s`. -/
theorem integral_inner_u_firstHarmonic (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, ⟪u ξ, firstHarmonic u ξ⟫ ∂(sphereMeasure (𝔼 6)) = firstHarmonicMass u := by
  rw [(integral_inner_clm hu hharm (firstHarmonic u) e).1, sum_inner_firstHarmonic_frame hF hs]
  push_cast; ring

/-- `∫ |Aᵗ v|² = s² (d + 1)` for `v = A ξ`. -/
theorem integral_normSq_adjoint_firstHarmonic
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, ‖(firstHarmonic u).adjoint (firstHarmonic u ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = firstHarmonicMass u ^ 2 * (spread x + 1) := by
  have hnorm : ∀ i, ‖(firstHarmonic u).adjoint (firstHarmonic u (e i))‖ ^ 2
      = (firstHarmonicMass u * x i) ^ 2 := fun i => by
    rw [adjoint_firstHarmonic_eq hF i, norm_smul, mul_pow, e.norm_eq_one i, one_pow, mul_one,
      Real.norm_eq_abs, sq_abs]
  have hsum : ∑ i, ‖(firstHarmonic u).adjoint (firstHarmonic u (e i))‖ ^ 2
      = firstHarmonicMass u ^ 2 * (7 * (spread x + 1)) := by
    simp only [hnorm, mul_pow, ← Finset.mul_sum, sum_x_sq hF hs]
  have hcomp : (fun ξ : sphere (0 : 𝔼 6) 1 => ‖(firstHarmonic u).adjoint (firstHarmonic u ξ)‖ ^ 2)
      = fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖((firstHarmonic u).adjoint ∘L firstHarmonic u) (ξ : 𝔼 6)‖ ^ 2 := rfl
  rw [hcomp, integral_normSq_clm (d := 6) ((firstHarmonic u).adjoint ∘L firstHarmonic u) e]
  simp only [ContinuousLinearMap.comp_apply, hsum]
  push_cast; ring

/-- `∫ u · (A Aᵗ A) ξ = s² (d + 1)` = `∫ Aᵗ u · Aᵗ v`. -/
theorem integral_inner_u_AAtA (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, ⟪u ξ, (firstHarmonic u ∘L (firstHarmonic u).adjoint ∘L firstHarmonic u) ξ⟫
        ∂(sphereMeasure (𝔼 6))
      = firstHarmonicMass u ^ 2 * (spread x + 1) := by
  rw [(integral_inner_clm hu hharm
    (firstHarmonic u ∘L (firstHarmonic u).adjoint ∘L firstHarmonic u) e).1]
  have hsum : ∑ i, ⟪firstHarmonic u (e i),
      (firstHarmonic u ∘L (firstHarmonic u).adjoint ∘L firstHarmonic u) (e i)⟫
      = firstHarmonicMass u ^ 2 * (7 * (spread x + 1)) := by
    have hterm : ∀ i, ⟪firstHarmonic u (e i),
        (firstHarmonic u ∘L (firstHarmonic u).adjoint ∘L firstHarmonic u) (e i)⟫
        = (firstHarmonicMass u * x i) ^ 2 := fun i => by
      simp only [ContinuousLinearMap.comp_apply, adjoint_firstHarmonic_eq hF i, map_smul,
        real_inner_smul_right, hF.inner_firstHarmonic i i]
      simp; ring
    simp only [hterm, mul_pow, ← Finset.mul_sum, sum_x_sq hF hs]
  rw [hsum]; push_cast; ring

/-- `∫ ⟨u ∧ du, v ∧ dv⟩ density` as a current, `∫ cp(u,u) = d s`. -/
theorem integral_currentPairing_self_firstHarmonic (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, currentPairing u u (firstHarmonic u) ξ ∂(sphereMeasure (𝔼 6))
      = 6 * firstHarmonicMass u := by
  rw [integral_currentPairing_self hu (firstHarmonic u) e, sum_inner_firstHarmonic_frame hF hs]
  push_cast; ring

end HarmonicMap
