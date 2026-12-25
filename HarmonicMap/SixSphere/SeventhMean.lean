module

public import HarmonicMap.SixSphere.SeventhPairings
public import HarmonicMap.Link.Residual
public import HarmonicMap.Sphere.FirstMoment

/-!
# The term with the mean of an omitted height

`main.tex` lines 2436–2452: the integral `∫ y (u · W)` of the height against the scalar part of the
column is a multiple of the mean `β` of `y` up to a small error.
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

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}
  {N : (𝔼 6) →L[ℝ] 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {c : Fin 7 → ℝ}

/-- The mean term `∫ y ⟨u, F - χ u⟩` splits into a mean part proportional to `β` and a small
remainder `E₁`. -/
theorem mean_term_eq (hu : IsSmoothLink 6 k u) {b : 𝔼 k}
    (hb1 : ∀ v, ⟪firstHarmonic u v, b⟫ = 0)
    (hs : QuadraticSplit (fun ξ => (⟪u ξ, b⟫ : ℝ)) β T h)
    (hN : ∀ i j, ⟪N (e i), N (e j)⟫ = if i = j then c i else 0) (hcS : ∑ i, c i ≤ 2.5279)
    {σ : ℝ} (hσ2 : 0.976944 ≤ σ ^ 2)
    (hp : ∫ ξ, ⟪u ξ, N ξ⟫ ∂(sphereMeasure (𝔼 6)) = 0.6 * σ)
    (w₀ : 𝔼 k) (a : 𝔼 6) (χ₀ : ℝ) (hw : ‖w₀‖ ^ 2 ≤ 0.00865)
    (hres : ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) ≤ 0.02306) :
    ∃ E₁ : ℝ, (∫ ξ, ⟪u ξ, b⟫ * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫ ∂(sphereMeasure (𝔼 6)))
        = (0.6 * σ + ⟪sphereAverage u, w₀⟫ - χ₀) * β + E₁ ∧
      E₁ ^ 2 ≤ 0.0124 * ((∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6))) := by
  have hUc := hu.contDiffOn
  -- continuity facts
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u (ξ : 𝔼 6) :=
    continuous_sphere_restrict hUc.continuousOn
  have cy : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), b⟫ : ℝ) :=
    cu.inner continuous_const
  have cN : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => N (ξ : 𝔼 6) :=
    N.continuous.comp continuous_subtype_val
  have cp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) := cu.inner cN
  have clr : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => linkResidual u (ξ : 𝔼 6) := by
    simp only [linkResidual]
    exact (cu.sub continuous_const).sub ((firstHarmonic u).continuous.comp continuous_subtype_val)
  have cr : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪linkResidual u (ξ : 𝔼 6), w₀⟫ : ℝ) :=
    clr.inner continuous_const
  have cq := continuous_sphere_quadratic T
  have ch : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) :=
    continuous_sphere_restrict hs.smooth.continuousOn
  -- `∫ ⟨ξ, v⟩ y = 0`
  have h1 : ∀ v : 𝔼 6, (∫ ξ, (⟪(ξ : 𝔼 6), v⟫ : ℝ) * ⟪u ξ, b⟫ ∂(sphereMeasure (𝔼 6))) = 0 := by
    intro v
    rw [sphere_integral_inner_mul_inner (d := 6) hUc v b, hb1 v, zero_div]
  -- `∫ y = β`
  have hyβ : (∫ ξ, (⟪u (ξ : 𝔼 6), b⟫ : ℝ) ∂(sphereMeasure (𝔼 6))) = β := by
    have iq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cq
    have ich : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ ch
    have ibq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => β + ⟪(ξ : 𝔼 6), T ξ⟫)
        (sphereMeasure (𝔼 6)) := (integrable_const β).add iq
    have heq : (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), b⟫ : ℝ))
        =ᵐ[sphereMeasure (𝔼 6)] fun ξ => (β + ⟪(ξ : 𝔼 6), T ξ⟫) + h (ξ : 𝔼 6) :=
      Filter.Eventually.of_forall fun ξ => hs.eq (ξ : 𝔼 6)
    rw [integral_congr_ae heq, integral_add ibq ich, integral_add (integrable_const β) iq,
      integral_const, probReal_univ, hs.mean, hs.rest_zero]
    simp
  -- `∫ ⟨lr, w₀⟩ = 0`
  have hr0 : (∫ ξ, (⟪linkResidual u (ξ : 𝔼 6), w₀⟫ : ℝ) ∂(sphereMeasure (𝔼 6))) = 0 := by
    rw [← (inner_linkResidual_moments (d := 6) hUc w₀).1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => real_inner_comm _ _)
  -- the pointwise expansion of the column inner product on the sphere
  have hcol : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (⟪u (ξ : 𝔼 6), columnField u N w₀ a χ₀ (ξ : 𝔼 6)⟫ : ℝ)
      = (⟪u (ξ : 𝔼 6), N ξ⟫ + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫)
        + (⟪sphereAverage u, w₀⟫ - χ₀)
        + ⟪(ξ : 𝔼 6), (firstHarmonic u).adjoint w₀ - a⟫ := fun ξ => by
    have huu : (⟪u (ξ : 𝔼 6), u (ξ : 𝔼 6)⟫ : ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)]
      norm_num
    have hur : u (ξ : 𝔼 6)
        = linkResidual u (ξ : 𝔼 6) + sphereAverage u + firstHarmonic u (ξ : 𝔼 6) := by
      rw [linkResidual]; abel
    have hw2 : (⟪u (ξ : 𝔼 6), w₀⟫ : ℝ)
        = ⟪linkResidual u (ξ : 𝔼 6), w₀⟫ + ⟪sphereAverage u, w₀⟫
          + ⟪firstHarmonic u (ξ : 𝔼 6), w₀⟫ := by
      conv_lhs => rw [hur]
      rw [inner_add_left, inner_add_left]
    have hadj : (⟪firstHarmonic u (ξ : 𝔼 6), w₀⟫ : ℝ)
        = ⟪(ξ : 𝔼 6), (firstHarmonic u).adjoint w₀⟫ := by
      rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    rw [columnField, inner_sub_right, inner_add_right, real_inner_smul_right, huu, mul_one, hw2,
      hadj, inner_sub_right]
    ring
  -- continuity of the residual-pairing part `F` and the linear part `L`
  have cF : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫ :=
    (cp.sub continuous_const).add cr
  have cL : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪(ξ : 𝔼 6), (firstHarmonic u).adjoint w₀ - a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have iF : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cF
  -- `∫ F = 0`
  have hIp : (∫ ξ, (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) ∂(sphereMeasure (𝔼 6))) = 0 := by
    have ipp : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cp
    rw [integral_sub ipp (integrable_const _), hp, integral_const, probReal_univ]; simp
  have ipc : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪u (ξ : 𝔼 6), N ξ⟫ : ℝ) - 0.6 * σ)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cp.sub continuous_const)
  have irc : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪linkResidual u (ξ : 𝔼 6), w₀⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cr
  have hIF : (∫ ξ, (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫
      ∂(sphereMeasure (𝔼 6))) = 0 := by rw [integral_add ipc irc, hIp, hr0, add_zero]
  -- the remainder `E₁ = ∫ (q + h) F`
  refine ⟨∫ ξ, (⟪(ξ : 𝔼 6), T ξ⟫ + h ξ)
      * ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫) ∂(sphereMeasure (𝔼 6)), ?_, ?_⟩
  · -- the mean identity
    have iyF : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪u (ξ : 𝔼 6), b⟫ : ℝ)
          * ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫))
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cy.mul cF)
    have iCy : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (0.6 * σ + (⟪sphereAverage u, w₀⟫ - χ₀)) * ⟪u (ξ : 𝔼 6), b⟫)
        (sphereMeasure (𝔼 6)) :=
      (integrable_sphere_of_continuous 6 _ cy).const_mul _
    have iyL : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪u (ξ : 𝔼 6), b⟫ : ℝ) * ⟪(ξ : 𝔼 6), (firstHarmonic u).adjoint w₀ - a⟫)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cy.mul cL)
    have iyFC : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪u (ξ : 𝔼 6), b⟫ : ℝ)
            * ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫)
          + (0.6 * σ + (⟪sphereAverage u, w₀⟫ - χ₀)) * ⟪u (ξ : 𝔼 6), b⟫)
        (sphereMeasure (𝔼 6)) := iyF.add iCy
    -- `∫ y F = E₁` (the `β F` part integrates to `0`)
    have hIyF : (∫ ξ, (⟪u ξ, b⟫ : ℝ)
          * ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫) ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, (⟪(ξ : 𝔼 6), T ξ⟫ + h ξ)
            * ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫)
            ∂(sphereMeasure (𝔼 6)) := by
      have ibF : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          β * ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫))
          (sphereMeasure (𝔼 6)) := iF.const_mul β
      have iqhF : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          (⟪(ξ : 𝔼 6), T ξ⟫ + h ξ)
            * ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫))
          (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ((cq.add ch).mul cF)
      have hpt3 : ∀ ξ : sphere (0 : 𝔼 6) 1, (⟪u (ξ : 𝔼 6), b⟫ : ℝ)
            * ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫)
          = β * ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫)
            + (⟪(ξ : 𝔼 6), T ξ⟫ + h ξ)
              * ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫) := fun ξ => by
        rw [hs.eq (ξ : 𝔼 6)]; ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt3), integral_add ibF iqhF,
        integral_const_mul, hIF, mul_zero, zero_add]
    have hpt2 : ∀ ξ : sphere (0 : 𝔼 6) 1, (⟪u (ξ : 𝔼 6), b⟫ : ℝ) * ⟪u ξ, columnField u N w₀ a χ₀ ξ⟫
        = (⟪u (ξ : 𝔼 6), b⟫
            * ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫)
          + (0.6 * σ + (⟪sphereAverage u, w₀⟫ - χ₀)) * ⟪u (ξ : 𝔼 6), b⟫)
          + ⟪u (ξ : 𝔼 6), b⟫ * ⟪(ξ : 𝔼 6), (firstHarmonic u).adjoint w₀ - a⟫ := fun ξ => by
      rw [hcol ξ]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt2), integral_add iyFC iyL,
      integral_add iyF iCy, hIyF, integral_const_mul, hyβ,
      show (∫ ξ, (⟪u (ξ : 𝔼 6), b⟫ : ℝ) * ⟪(ξ : 𝔼 6), (firstHarmonic u).adjoint w₀ - a⟫
          ∂(sphereMeasure (𝔼 6))) = 0 from by
        rw [← h1 ((firstHarmonic u).adjoint w₀ - a)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => mul_comm _ _), add_zero]
    ring
  · -- the bound `E₁² ≤ 0.0124 (Q + R)`
    have ich : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ ch
    -- `∫ (q + h)² = Q + R`
    have hQR : (∫ ξ, (⟪(ξ : 𝔼 6), T ξ⟫ + h ξ) ^ 2 ∂(sphereMeasure (𝔼 6)))
        = (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
          + ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
      have iq2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) ^ 2)
          (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cq.pow 2)
      have iqh2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6)))
          (sphereMeasure (𝔼 6)) := (integrable_sphere_of_continuous 6 _ (cq.mul ch)).const_mul 2
      have ih2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => h (ξ : 𝔼 6) ^ 2)
          (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (ch.pow 2)
      have iqhih : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          2 * (⟪(ξ : 𝔼 6), T ξ⟫ * h (ξ : 𝔼 6)) + h (ξ : 𝔼 6) ^ 2)
          (sphereMeasure (𝔼 6)) := iqh2.add ih2
      have hpt4 : ∀ ξ : sphere (0 : 𝔼 6) 1, (⟪(ξ : 𝔼 6), T ξ⟫ + h ξ) ^ 2
          = ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 + (2 * (⟪(ξ : 𝔼 6), T ξ⟫ * h ξ) + h ξ ^ 2) := fun ξ => by ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt4), integral_add iq2 iqhih,
        integral_add iqh2 ih2, integral_const_mul, hs.integral_quadratic_mul_rest, mul_zero,
        zero_add]
    -- `∫ F² ≤ 0.0124`
    have hF2 : (∫ ξ, ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫) ^ 2
        ∂(sphereMeasure (𝔼 6))) ≤ 0.0124 := by
      have ipsq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          1.15 * (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) ^ 2) (sphereMeasure (𝔼 6)) :=
        (integrable_sphere_of_continuous 6 _ ((cp.sub continuous_const).pow 2)).const_mul _
      have irsq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          23 / 3 * (⟪linkResidual u (ξ : 𝔼 6), w₀⟫ : ℝ) ^ 2) (sphereMeasure (𝔼 6)) :=
        (integrable_sphere_of_continuous 6 _ (cr.pow 2)).const_mul _
      have hbnd : (∫ ξ, ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫) ^ 2
          ∂(sphereMeasure (𝔼 6)))
          ≤ 1.15 * (∫ ξ, (⟪u ξ, N ξ⟫ - 0.6 * σ) ^ 2 ∂(sphereMeasure (𝔼 6)))
            + 23 / 3 * ∫ ξ, (⟪linkResidual u (ξ : 𝔼 6), w₀⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6)) := by
        have hpt5 : ∀ ξ : sphere (0 : 𝔼 6) 1,
            ((⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫) ^ 2
            ≤ 1.15 * (⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ) ^ 2
              + 23 / 3 * (⟪linkResidual u (ξ : 𝔼 6), w₀⟫ : ℝ) ^ 2 := fun ξ => by
          nlinarith [sq_nonneg ((⟪u (ξ : 𝔼 6), N ξ⟫ - 0.6 * σ)
            - 20 / 3 * ⟪linkResidual u (ξ : 𝔼 6), w₀⟫)]
        calc (∫ ξ, ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫) ^ 2
                ∂(sphereMeasure (𝔼 6)))
            ≤ ∫ ξ, (1.15 * (⟪u ξ, N ξ⟫ - 0.6 * σ) ^ 2
                + 23 / 3 * (⟪linkResidual u (ξ : 𝔼 6), w₀⟫ : ℝ) ^ 2) ∂(sphereMeasure (𝔼 6)) :=
              integral_mono (integrable_sphere_of_continuous 6 _ (cF.pow 2))
                (integrable_sphere_of_continuous 6 _
                  (((cp.sub continuous_const).pow 2).const_mul _ |>.add
                    ((cr.pow 2).const_mul _))) hpt5
          _ = 1.15 * (∫ ξ, (⟪u ξ, N ξ⟫ - 0.6 * σ) ^ 2 ∂(sphereMeasure (𝔼 6)))
              + 23 / 3 * ∫ ξ, (⟪linkResidual u (ξ : 𝔼 6), w₀⟫ : ℝ) ^ 2
                ∂(sphereMeasure (𝔼 6)) := by
            rw [integral_add ipsq irsq, integral_const_mul, integral_const_mul]
      have hF3 := integral_sq_pairing_sub_le hu hN hcS hσ2 hp
      -- `∫ r² ≤ ‖w₀‖² ∫ ‖lr‖² ≤ ‖w₀‖² · 0.02306`
      have hrsq : (∫ ξ, (⟪linkResidual u (ξ : 𝔼 6), w₀⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6)))
          ≤ 0.00865 * 0.02306 := by
        have hb : ∀ ξ : sphere (0 : 𝔼 6) 1, (⟪linkResidual u (ξ : 𝔼 6), w₀⟫ : ℝ) ^ 2
            ≤ ‖w₀‖ ^ 2 * ‖linkResidual u (ξ : 𝔼 6)‖ ^ 2 := fun ξ => by
          have := abs_real_inner_le_norm (linkResidual u (ξ : 𝔼 6)) w₀
          rw [← sq_abs (⟪linkResidual u (ξ : 𝔼 6), w₀⟫ : ℝ)]
          calc |⟪linkResidual u (ξ : 𝔼 6), w₀⟫| ^ 2
              ≤ (‖linkResidual u (ξ : 𝔼 6)‖ * ‖w₀‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) this 2
            _ = ‖w₀‖ ^ 2 * ‖linkResidual u (ξ : 𝔼 6)‖ ^ 2 := by ring
        have cnorm : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖linkResidual u (ξ : 𝔼 6)‖ ^ 2 :=
          clr.norm.pow 2
        have cwconst : Continuous fun _ : sphere (0 : 𝔼 6) 1 => ‖w₀‖ ^ 2 := continuous_const
        calc (∫ ξ, (⟪linkResidual u (ξ : 𝔼 6), w₀⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6)))
            ≤ ∫ ξ, ‖w₀‖ ^ 2 * ‖linkResidual u (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
              integral_mono (integrable_sphere_of_continuous 6 _ (cr.pow 2))
                (integrable_sphere_of_continuous 6 _ (cwconst.mul cnorm)) hb
          _ = ‖w₀‖ ^ 2 * ∫ ξ, ‖linkResidual u (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
              integral_const_mul _ _
          _ ≤ 0.00865 * 0.02306 :=
              mul_le_mul hw hres (integral_nonneg fun ξ => sq_nonneg _) (by norm_num)
      nlinarith [hbnd, hF3, hrsq]
    -- Cauchy–Schwarz and the final bound
    have hCS := sq_integral_le_of_sq_le
      (h := fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ + h ξ)
        * ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫))
      (f := fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ + h ξ) ^ 2)
      (g := fun ξ : sphere (0 : 𝔼 6) 1 =>
        ((⟪u ξ, N ξ⟫ - 0.6 * σ) + ⟪linkResidual u (ξ : 𝔼 6), w₀⟫) ^ 2)
      (integrable_sphere_of_continuous 6 _ ((cq.add ch).mul cF))
      (integrable_sphere_of_continuous 6 _ ((cq.add ch).pow 2))
      (integrable_sphere_of_continuous 6 _ (cF.pow 2))
      (fun ξ => sq_nonneg _) (fun ξ => sq_nonneg _) (fun ξ => le_of_eq (by rw [mul_pow]))
    have hQRnn : 0 ≤ (∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + ∫ ξ, h ξ ^ 2 ∂(sphereMeasure (𝔼 6)) :=
      add_nonneg (integral_nonneg fun ξ => sq_nonneg _) (integral_nonneg fun ξ => sq_nonneg _)
    rw [hQR] at hCS
    nlinarith [hCS, hF2, hQRnn, mul_le_mul_of_nonneg_left hF2 hQRnn]

end

end HarmonicMap
