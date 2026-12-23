module

public import HarmonicMap.Link.ArrayLinear
public import HarmonicMap.Sphere.CurrentOperator

/-!
# The current `∫ ⟨u ∧ du, Lξ ∧ d(Lξ)⟩` by degrees

`main.tex` II.A.1, lines 2696–2712: the number `ℒ_L` of (E.A3) is `∫ U · 𝒯 U` for `U = Lᵗ u`. Its
first-harmonic part is explicit, and degree `j ≥ 2` contributes between `-j` and `j + d - 1` times
the mass of `U` in degree `j`. For every `d`; shared with Part III.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d k : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-! ### The current of a link -/

/-- `⟨u ∧ du, Lξ ∧ d(Lξ)⟩ = U · 𝒯 U` for `U = Lᵗ u`. -/
theorem currentPairing_clm_eq (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (L : (𝔼 d) →L[ℝ] 𝔼 k)
    {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    currentPairing u (fun ζ => L ζ) L ξ
      = ⟪L.adjoint (u ξ), currentOperator (fun ζ => L.adjoint (u ζ)) ξ⟫ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ0
  have hU := ((hu.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have hb : ∀ (v : 𝔼 k) (b : Fin (d + 1)),
      (L.adjoint v) b = ⟪v, L (EuclideanSpace.single b 1)⟫ := fun v b => by
    rw [← ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_right]; simp
  -- the derivative of the coordinates of `Lᵗ u`
  have hD : ∀ (b : Fin (d + 1)) (v : 𝔼 d),
      fderiv ℝ (homExt fun ζ => (L.adjoint (u ζ)) b) ξ v
        = ⟪conformalField u v ξ, L (EuclideanSpace.single b 1)⟫ := fun b v => by
    have h := hU.inner ℝ (hasFDerivAt_const (𝕜 := ℝ) (L (EuclideanSpace.single b 1)) ξ)
    have h2 : (homExt fun ζ => (L.adjoint (u ζ)) b)
        = fun x => (⟪homExt u x, L (EuclideanSpace.single b 1)⟫ : ℝ) := by
      funext x; simp only [homExt, hb]
    rw [h2]
    refine (congrArg (fun T => T v) h.fderiv).trans ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      zero_apply, inner_zero_right, zero_add, conformalField]
  have hL : L ξ = ∑ b, ξ b • L (EuclideanSpace.single b 1) := by
    have h1 : ξ = ∑ i, ξ i • (EuclideanSpace.single i 1 : 𝔼 d) := by
      simpa using ((EuclideanSpace.basisFun (Fin (d + 1)) ℝ).sum_repr ξ).symm
    conv_lhs => rw [h1]
    simp only [map_sum, map_smul]
  have hin : ⟪L.adjoint (u ξ), currentOperator (fun ζ => L.adjoint (u ζ)) ξ⟫
      = ∑ i, (∑ b, angularDeriv i b (fun ζ => (L.adjoint (u ζ)) b) ξ) * (L.adjoint (u ξ)) i := by
    simp only [currentOperator, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [hin]
  simp only [currentPairing, angularDeriv, hD]
  simp only [hb]
  have e1 : ∀ w : 𝔼 k, ⟪w, L ξ⟫ = ∑ b, ξ b * ⟪w, L (EuclideanSpace.single b 1)⟫ := fun w => by
    rw [hL, inner_sum]
    exact Finset.sum_congr rfl fun b _ => real_inner_smul_right _ _ _
  have e2 : ∀ i : Fin (d + 1), ∑ b, (ξ i * ⟪conformalField u (EuclideanSpace.single b 1) ξ,
          L (EuclideanSpace.single b 1)⟫
        - ξ b * ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single b 1)⟫)
      = ξ i * (∑ b, ⟪conformalField u (EuclideanSpace.single b 1) ξ,
          L (EuclideanSpace.single b 1)⟫)
        - ⟪conformalField u (EuclideanSpace.single i 1) ξ, L ξ⟫ := fun i => by
    rw [e1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [e2, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  · rw [e1 (u ξ), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `∑_i ‖Π_j(U · e_i)‖²` does not depend on the orthonormal basis `e`. -/
theorem sum_harmonicComponentSq_basis (j : ℕ) {U : (𝔼 d) → 𝔼 d}
    (hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (𝔼 d)) :
    ∑ i, harmonicComponentSq d j (fun ξ => ⟪U ξ, e i⟫)
      = ∑ i, harmonicComponentSq d j fun ξ => U ξ i := by
  sorry

/-- The trace terms of the first harmonic of `Lᵗ u` in an orthonormal basis of the source. -/
theorem trace_firstHarmonic_adjoint (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (L : (𝔼 d) →L[ℝ] 𝔼 k)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (𝔼 d)) :
    ∑ i, firstHarmonic (fun ζ => L.adjoint (u ζ)) (EuclideanSpace.single i 1) i
        = ∑ i, ⟪firstHarmonic u (e i), L (e i)⟫ ∧
      ∑ i, ∑ b, firstHarmonic (fun ζ => L.adjoint (u ζ)) (EuclideanSpace.single i 1) b
          * firstHarmonic (fun ζ => L.adjoint (u ζ)) (EuclideanSpace.single b 1) i
        = ∑ i, ∑ j, ⟪firstHarmonic u (e i), L (e j)⟫ * ⟪firstHarmonic u (e j), L (e i)⟫ := by
  sorry

/-- `∑_j j ‖Π_j g‖²` converges for smooth `g`. -/
theorem summable_mul_harmonicComponentSq {g : (𝔼 d) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    Summable fun j : ℕ => (j : ℝ) * harmonicComponentSq d j g := by
  sorry

/-- **The current of a link by degrees**: the first harmonic contributes
`((A : L)² - ∑ (A e_i · L e_j) (A e_j · L e_i)) / (d + 1)`, and degree `j ≥ 2` contributes between
`-j m_j` and `(j + d - 1) m_j`, `m_j = ∑_i ‖Π_j(u · L e_i)‖²`. Used in II.1.3, II.5.2 and II.D.1. -/
theorem integral_currentPairing_clm_bounds (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (L : (𝔼 d) →L[ℝ] 𝔼 k) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (𝔼 d)) :
    ((∑ i, ⟪firstHarmonic u (e i), L (e i)⟫) ^ 2
          - ∑ i, ∑ j, ⟪firstHarmonic u (e i), L (e j)⟫ * ⟪firstHarmonic u (e j), L (e i)⟫)
          / (d + 1)
        - ∑' j : ℕ, ((j : ℝ) + 2) * ∑ i, harmonicComponentSq d (j + 2) (fun ξ => ⟪u ξ, L (e i)⟫)
      ≤ ∫ ξ, currentPairing u (fun ζ => L ζ) L ξ ∂(sphereMeasure (𝔼 d)) ∧
    ∫ ξ, currentPairing u (fun ζ => L ζ) L ξ ∂(sphereMeasure (𝔼 d))
      ≤ ((∑ i, ⟪firstHarmonic u (e i), L (e i)⟫) ^ 2
          - ∑ i, ∑ j, ⟪firstHarmonic u (e i), L (e j)⟫ * ⟪firstHarmonic u (e j), L (e i)⟫)
          / (d + 1)
        + ∑' j : ℕ, ((j : ℝ) + d + 1)
            * ∑ i, harmonicComponentSq d (j + 2) (fun ξ => ⟪u ξ, L (e i)⟫) := by
  set U : (𝔼 d) → 𝔼 d := fun ζ => L.adjoint (u ζ) with hUdef
  have hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ := contDiffOn_homExt_CLM_comp L.adjoint hu
  have hUe : ∀ (ξ : 𝔼 d) i, ⟪u ξ, L (e i)⟫ = ⟪U ξ, e i⟫ := fun ξ i =>
    (ContinuousLinearMap.adjoint_inner_left L (e i) (u ξ)).symm
  have hint : ∫ ξ, currentPairing u (fun ζ => L ζ) L ξ ∂(sphereMeasure (𝔼 d))
      = ∫ ξ, ⟪U ξ, currentOperator U ξ⟫ ∂(sphereMeasure (𝔼 d)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => currentPairing_clm_eq hu L ξ.2)
  obtain ⟨ht1, ht2⟩ := trace_firstHarmonic_adjoint hu L e
  have hone := degreeCurrent_one hU
  rw [ht1, ht2] at hone
  -- the two lowest degrees split off
  have hs := hasSum_degreeCurrent hU
  have htail : HasSum (fun j => degreeCurrent d (j + 2) U)
      (∫ ξ, ⟪U ξ, currentOperator U ξ⟫ ∂(sphereMeasure (𝔼 d)) - degreeCurrent d 1 U) := by
    have h := (hasSum_nat_add_iff' 2).2 hs
    simpa [Finset.sum_range_succ, degreeCurrent_zero] using h
  set m : ℕ → ℝ := fun j => ∑ i, harmonicComponentSq d j fun ξ => U ξ i with hm
  have hm' : ∀ j, ∑ i, harmonicComponentSq d j (fun ξ => ⟪u ξ, L (e i)⟫) = m j := fun j => by
    simp only [hUe]
    exact sum_harmonicComponentSq_basis j hU e
  have hc : ∀ i, ContDiffOn ℝ ∞ (homExt fun ξ => U ξ i) {0}ᶜ := fun i =>
    contDiffOn_homExt_CLM_comp (EuclideanSpace.proj i : (𝔼 d) →L[ℝ] ℝ) hU
  have sm : Summable m := summable_sum fun i _ => (sphere_l2_parseval d _ (hc i)).summable
  have sj : Summable fun j : ℕ => (j : ℝ) * m j := by
    simp only [hm, Finset.mul_sum]
    exact summable_sum fun i _ => summable_mul_harmonicComponentSq (hc i)
  have s1 : Summable fun j : ℕ => ((j : ℝ) + 2) * m (j + 2) := by
    have h := (summable_nat_add_iff 2).2 sj
    simpa using h
  have s2 : Summable fun j : ℕ => ((j : ℝ) + d + 1) * m (j + 2) := by
    refine (s1.add (((summable_nat_add_iff 2).2 sm).mul_left ((d : ℝ) - 1))).congr fun j => ?_
    ring
  have hb := fun j : ℕ => degreeCurrent_bounds (j := j + 2) (by omega) U
  simp only [hm']
  rw [hint, ← hone]
  constructor
  · have h := hasSum_le (fun j => ?_) (s1.hasSum.neg) htail
    · linarith
    · have := (hb j).1
      push_cast at this
      linarith
  · have h := hasSum_le (fun j => ?_) htail s2.hasSum
    · linarith
    · have := (hb j).2
      push_cast at this
      linarith

end HarmonicMap
