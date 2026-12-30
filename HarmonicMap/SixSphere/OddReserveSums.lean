module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import HarmonicMap.SixSphere.CubicCoupling
public import HarmonicMap.SixSphere.ThirdHarmonicScalar
public import HarmonicMap.SixSphere.ProductMean
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.SixSphere.StressFrame
public import HarmonicMap.Defs.ComparisonCore

/-!
# Parts of the estimate of the odd exterior reserve

`main.tex` lines 4042–4109. The pointwise exterior estimate, the cubic moment of the odd part, the
lower bound for `oddReserve` from an antisymmetric weight, and the elementary double-sum identities
over the singular axes used in (E.JW).
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The pointwise exterior square estimate, allowing zero axes. -/
theorem exterior_sum_le_nonneg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : Fin 7 → F} {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hg : ∀ i j, ⟪g i, g j⟫ = if i = j then x i else 0) (c : Fin 7 → ℝ) (z : F)
    (ψ : Fin 7 → Fin 7 → ℝ) :
    ∑ i, ∑ j, ((c i * x i * ⟪z, g j⟫ - c j * x j * ⟪z, g i⟫) * ψ i j - x i * x j * ψ i j ^ 2 / 2)
      ≤ ‖∑ i, c i • g i‖ ^ 2 * ‖z‖ ^ 2 - ⟪∑ i, c i • g i, z⟫ ^ 2 := by
  set ζ : Fin 7 → ℝ := fun i => ⟪z, g i⟫ with hζ
  have hzeta (i : Fin 7) (hi : x i = 0) : ζ i = 0 := by
    have h := hg i i
    rw [ite_eq_left rfl, hi, real_inner_self_eq_norm_sq] at h
    have hgi : g i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    simp [hζ, hgi]
  -- The termwise bound.
  have hterm : ∀ i j,
      (c i * x i * ζ j - c j * x j * ζ i) * ψ i j - x i * x j * ψ i j ^ 2 / 2
        ≤ c i ^ 2 * x i * ζ j ^ 2 / (2 * x j) - c i * c j * ζ i * ζ j
          + c j ^ 2 * x j * ζ i ^ 2 / (2 * x i) := by
    intro i j
    rcases (hx i).eq_or_lt with hi | hxip
    · simp [← hi, hzeta i hi.symm]
    rcases (hx j).eq_or_lt with hj | hxjp
    · simp [← hj, hzeta j hj.symm]
    have hxi := hxip.ne'
    have hxj := hxjp.ne'
    rw [← sub_nonneg]
    have hid : c i ^ 2 * x i * ζ j ^ 2 / (2 * x j) - c i * c j * ζ i * ζ j
          + c j ^ 2 * x j * ζ i ^ 2 / (2 * x i)
        - ((c i * x i * ζ j - c j * x j * ζ i) * ψ i j - x i * x j * ψ i j ^ 2 / 2)
        = (c i * x i * ζ j - c j * x j * ζ i - x i * x j * ψ i j) ^ 2 / (2 * (x i * x j)) := by
      field_simp
      ring
    rw [hid]
    positivity
  -- The value of the double sum of the upper bounds.
  have hmid : ∑ i, ∑ j, (c i ^ 2 * x i * ζ j ^ 2 / (2 * x j) - c i * c j * ζ i * ζ j
        + c j ^ 2 * x j * ζ i ^ 2 / (2 * x i))
      = (∑ i, c i ^ 2 * x i) * (∑ j, ζ j ^ 2 / x j) - (∑ i, c i * ζ i) ^ 2 := by
    have hS1 : ∑ i : Fin 7, ∑ j : Fin 7, c i ^ 2 * x i * ζ j ^ 2 / (2 * x j)
        = (∑ i, c i ^ 2 * x i) * (∑ j, ζ j ^ 2 / x j) / 2 := by
      rw [Fintype.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hS2 : ∑ i : Fin 7, ∑ j : Fin 7, c i * c j * ζ i * ζ j = (∑ i, c i * ζ i) ^ 2 := by
      rw [pow_two, Fintype.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hS3 : ∑ i : Fin 7, ∑ j : Fin 7, c j ^ 2 * x j * ζ i ^ 2 / (2 * x i)
        = (∑ i, c i ^ 2 * x i) * (∑ j, ζ j ^ 2 / x j) / 2 := by
      rw [Finset.sum_comm, Fintype.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hS1, hS2, hS3]
    ring
  -- The Bessel inequality `∑ ζ_j² / x_j ≤ ‖z‖²`.
  have hbessel : ∑ j, ζ j ^ 2 / x j ≤ ‖z‖ ^ 2 := by
    have hnn : (0 : ℝ) ≤ ‖z - ∑ j, (ζ j / x j) • g j‖ ^ 2 := sq_nonneg _
    have ha : ⟪z, ∑ j, (ζ j / x j) • g j⟫ = ∑ j, ζ j ^ 2 / x j := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right]
      change ζ j / x j * ζ j = ζ j ^ 2 / x j
      ring
    have hc : ‖∑ j, (ζ j / x j) • g j‖ ^ 2 = ∑ j, ζ j ^ 2 / x j := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_smul_right, hg i i, ite_eq_left rfl]
        rcases eq_or_ne (x i) 0 with hxi | hxi
        · simp [hxi]
        field_simp
      · intro j _ hj
        rw [real_inner_smul_left, real_inner_smul_right, hg i j, ite_eq_right (Ne.symm hj)]
        ring
      · intro h; exact absurd (Finset.mem_univ i) h
    have hexp : ‖z - ∑ j, (ζ j / x j) • g j‖ ^ 2 = ‖z‖ ^ 2 - ∑ j, ζ j ^ 2 / x j := by
      rw [norm_sub_sq_real, ha, hc]; ring
    linarith [hexp ▸ hnn]
  -- Assemble.
  have hnormeq : ‖∑ i, c i • g i‖ ^ 2 = ∑ i, c i ^ 2 * x i := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, hg i i, ite_eq_left rfl]; ring
    · intro j _ hj
      rw [real_inner_smul_left, real_inner_smul_right, hg i j, ite_eq_right (Ne.symm hj)]; ring
    · intro h; exact absurd (Finset.mem_univ i) h
  have hinnereq : ⟪∑ i, c i • g i, z⟫ = ∑ i, c i * ζ i := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_comm]
  calc ∑ i, ∑ j, ((c i * x i * ζ j - c j * x j * ζ i) * ψ i j - x i * x j * ψ i j ^ 2 / 2)
      ≤ ∑ i, ∑ j, (c i ^ 2 * x i * ζ j ^ 2 / (2 * x j) - c i * c j * ζ i * ζ j
          + c j ^ 2 * x j * ζ i ^ 2 / (2 * x i)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (∑ i, c i ^ 2 * x i) * (∑ j, ζ j ^ 2 / x j) - (∑ i, c i * ζ i) ^ 2 := hmid
    _ ≤ (∑ i, c i ^ 2 * x i) * ‖z‖ ^ 2 - (∑ i, c i * ζ i) ^ 2 := by
        have hnn : 0 ≤ ∑ i, c i ^ 2 * x i :=
          Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hx i)
        nlinarith [hbessel, hnn]
    _ = ‖∑ i, c i • g i‖ ^ 2 * ‖z‖ ^ 2 - ⟪∑ i, c i • g i, z⟫ ^ 2 := by
        rw [hnormeq, hinnereq]

/-- A pointwise estimate for the odd part of the exterior square. -/
theorem exterior_sum_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : Fin 7 → F} {x : Fin 7 → ℝ} (hx : ∀ i, 0 < x i)
    (hg : ∀ i j, ⟪g i, g j⟫ = if i = j then x i else 0) (c : Fin 7 → ℝ) (z : F)
    (ψ : Fin 7 → Fin 7 → ℝ) :
    ∑ i, ∑ j, ((c i * x i * ⟪z, g j⟫ - c j * x j * ⟪z, g i⟫) * ψ i j - x i * x j * ψ i j ^ 2 / 2)
      ≤ ‖∑ i, c i • g i‖ ^ 2 * ‖z‖ ^ 2 - ⟪∑ i, c i • g i, z⟫ ^ 2 :=
  exterior_sum_le_nonneg (fun i => (hx i).le) hg c z ψ

/-- The cubic moment of the odd part equals that of `u` (the even part drops by parity). -/
theorem integral_cubic_oddPart (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) {i j : Fin 7} (hij : i ≠ j) :
    ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪oddPart u ξ, firstHarmonic u (e i)⟫
        ∂(sphereMeasure (𝔼 6))
      = cubicEntry u e i j + firstHarmonicMass u * x i / 63 := by
  set w := firstHarmonic u (e i) with hw
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cev : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ := continuous_evenPart_sphere hu
  have cξi : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e i⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cξj : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e j⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hg : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪u ξ, w⟫) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((cξi.mul (cξj.pow 2)).mul (cu.inner continuous_const))
  have hh : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪evenPart u ξ, w⟫) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ ((cξi.mul (cξj.pow 2)).mul (cev.inner continuous_const))
  have key : ∀ ξ : sphere (0 : 𝔼 6) 1,
      ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪oddPart u ξ, w⟫
        = ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪u ξ, w⟫
          - ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪evenPart u ξ, w⟫ := by
    intro ξ
    have hodd : oddPart u (ξ : 𝔼 6) = u ξ - evenPart u ξ := by
      simp only [oddPart, evenPart]; module
    rw [hodd, inner_sub_left]; ring
  have hzero : ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 * ⟪evenPart u ξ, w⟫
      ∂(sphereMeasure (𝔼 6)) = 0 := by
    refine sphere_integral_eq_zero_of_odd
      (f := fun η : 𝔼 6 => ⟪η, e i⟫ * ⟪η, e j⟫ ^ 2 * ⟪evenPart u η, w⟫) (fun η => ?_)
    have hev : evenPart u (-η) = evenPart u η := by
      simp only [evenPart, neg_neg, add_comm]
    rw [inner_neg_left, inner_neg_left, hev]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_sub hg hh, hzero, sub_zero,
    integral_cubic_link hu hF hs hij]

/-- `⟨V e_i, V e_j⟩ = x_i δ_ij` in a singular frame. -/
theorem inner_normalizedHarmonic_basis (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (i j : Fin 7) :
    ⟪normalizedHarmonic u (e i), normalizedHarmonic u (e j)⟫ = if i = j then x i else 0 := by
  simp only [normalizedHarmonic, smul_apply, real_inner_smul_left,
    real_inner_smul_right, hF.inner_firstHarmonic]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs.le]
  rcases eq_or_ne i j with h | h
  · subst h; simp [inv_mul_cancel_left₀ hs.ne']
  · simp [h]

/-- `rotMap` written on the basis. -/
theorem rotMap_apply_sum (T : TestCoeffs) (v : 𝔼 6) :
    rotMap u e T v = ∑ i, ((T.a + T.p i) * ⟪(v : 𝔼 6), e i⟫) • normalizedHarmonic u (e i) := by
  rw [rotMap, ContinuousLinearMap.comp_apply, sourceDiag_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, real_inner_comm]

/-- `√s ⟨z, V e_k⟩ = ⟨z, A e_k⟩`. -/
theorem sqrt_smul_inner_normalized (hs : 0 < firstHarmonicMass u) (z : 𝔼 k) (ek : 𝔼 6) :
    √(firstHarmonicMass u) * ⟪z, normalizedHarmonic u ek⟫ = ⟪z, firstHarmonic u ek⟫ := by
  rw [normalizedHarmonic, smul_apply, real_inner_smul_right, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hs), one_mul]

/-- The odd reserve bound for antisymmetric weights, allowing zero axes. -/
theorem oddReserve_ge_nonneg (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hx : ∀ i, 0 ≤ x i) (T : TestCoeffs)
    {γ : Fin 7 → Fin 7 → ℝ} (hγ : ∀ i j, γ j i = -γ i j) :
    firstHarmonicMass u / 63 * ∑ i, ∑ j, x i * x j * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2)
        - 2 * ∑ i, ∑ j, γ i j * (T.a + T.p j) * x j * cubicEntry u e i j
      ≤ oddReserve u e T := by
  set μ := sphereMeasure (𝔼 6) with hμ
  set sq := √(firstHarmonicMass u) with hsq
  have hsq0 : 0 < sq := Real.sqrt_pos.2 hs
  have hVV := inner_normalizedHarmonic_basis hF hs
  have hγii : ∀ i, γ i i = 0 := fun i => by have := hγ i i; linarith
  -- continuity
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have coz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u ξ := continuous_oddPart_sphere hu
  have cR : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => rotMap u e T ξ :=
    (rotMap u e T).continuous.comp continuous_subtype_val
  have cin : ∀ i : Fin 7, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e i⟫ : ℝ) :=
    fun i => continuous_subtype_val.inner continuous_const
  -- the pointwise `J1` inequality
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      ∑ i, ∑ j, (((T.a + T.p i) * ⟪(ξ : 𝔼 6), e i⟫ * x i * ⟪oddPart u ξ, normalizedHarmonic u (e j)⟫
          - (T.a + T.p j) * ⟪(ξ : 𝔼 6), e j⟫ * x j * ⟪oddPart u ξ, normalizedHarmonic u (e i)⟫)
          * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫))
        - x i * x j * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫)) ^ 2 / 2)
      ≤ ‖rotMap u e T (ξ : 𝔼 6)‖ ^ 2 * ‖oddPart u ξ‖ ^ 2
        - ⟪rotMap u e T (ξ : 𝔼 6), oddPart u ξ⟫ ^ 2 := by
    intro ξ
    have h := exterior_sum_le_nonneg (F := 𝔼 k) (g := fun i => normalizedHarmonic u (e i)) (x := x)
      hx hVV (fun i => (T.a + T.p i) * ⟪(ξ : 𝔼 6), e i⟫) (oddPart u ξ)
      (fun i j => sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫))
    rw [← rotMap_apply_sum (u := u) (e := e) T (ξ : 𝔼 6)] at h
    convert h using 2
  -- integrability of the right side
  have iRHS : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖rotMap u e T (ξ : 𝔼 6)‖ ^ 2 * ‖oddPart u ξ‖ ^ 2
        - ⟪rotMap u e T (ξ : 𝔼 6), oddPart u ξ⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      (((cR.norm.pow 2).mul (coz.norm.pow 2)).sub ((cR.inner coz).pow 2))
  -- the per-pair summand and its integrability
  have cG : ∀ i j, Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (((T.a + T.p i) * ⟪(ξ : 𝔼 6), e i⟫ * x i * ⟪oddPart u ξ, normalizedHarmonic u (e j)⟫
          - (T.a + T.p j) * ⟪(ξ : 𝔼 6), e j⟫ * x j * ⟪oddPart u ξ, normalizedHarmonic u (e i)⟫)
          * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫))
        - x i * x j * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫)) ^ 2 / 2)) := by
    intro i j
    have c1 : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪oddPart u (ξ : 𝔼 6), normalizedHarmonic u (e j)⟫ : ℝ)) := coz.inner continuous_const
    have c2 : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪oddPart u (ξ : 𝔼 6), normalizedHarmonic u (e i)⟫ : ℝ)) := coz.inner continuous_const
    fun_prop (disch := assumption)
  have iLHS : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ∑ i, ∑ j,
      (((T.a + T.p i) * ⟪(ξ : 𝔼 6), e i⟫ * x i * ⟪oddPart u ξ, normalizedHarmonic u (e j)⟫
          - (T.a + T.p j) * ⟪(ξ : 𝔼 6), e j⟫ * x j * ⟪oddPart u ξ, normalizedHarmonic u (e i)⟫)
          * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫))
        - x i * x j * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫)) ^ 2 / 2)) μ :=
    integrable_sphere_of_continuous 6 _
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => cG i j)
  have hmono := integral_mono iLHS iRHS hpt
  have hodd : oddReserve u e T
      = ∫ ξ, ‖rotMap u e T (ξ : 𝔼 6)‖ ^ 2 * ‖oddPart u ξ‖ ^ 2
          - ⟪rotMap u e T (ξ : 𝔼 6), oddPart u ξ⟫ ^ 2 ∂μ := rfl
  rw [← hodd] at hmono
  -- compute the integral of the left side
  have hcompute : ∫ ξ, ∑ i, ∑ j,
      (((T.a + T.p i) * ⟪(ξ : 𝔼 6), e i⟫ * x i * ⟪oddPart u ξ, normalizedHarmonic u (e j)⟫
          - (T.a + T.p j) * ⟪(ξ : 𝔼 6), e j⟫ * x j * ⟪oddPart u ξ, normalizedHarmonic u (e i)⟫)
          * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫))
        - x i * x j * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫)) ^ 2 / 2) ∂μ
      = firstHarmonicMass u / 63
          * ∑ i, ∑ j, x i * x j * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2)
        - 2 * ∑ i, ∑ j, γ i j * (T.a + T.p j) * x j * cubicEntry u e i j := by
    have hs2 : sq ^ 2 = firstHarmonicMass u := Real.sq_sqrt hs.le
    -- the three moment integrals
    have m4 : ∀ i j, i ≠ j →
        ∫ ξ, (⟪(ξ : 𝔼 6), e i⟫ : ℝ) ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 ∂μ = 1 / 63 := by
      intro i j hij
      have h := sphere_inner_sq_mul_inner_sq (d := 6) (e.orthonormal.1 i) (e j)
      rw [e.orthonormal.2 (Ne.symm hij)] at h
      have hnj : ‖e j‖ ^ 2 = 1 := by rw [e.orthonormal.1 j]; norm_num
      rw [hnj] at h
      push_cast at h
      linarith [h]
    -- per-pair value
    have hGval : ∀ i j, ∫ ξ,
        (((T.a + T.p i) * ⟪(ξ : 𝔼 6), e i⟫ * x i * ⟪oddPart u ξ, normalizedHarmonic u (e j)⟫
            - (T.a + T.p j) * ⟪(ξ : 𝔼 6), e j⟫ * x j * ⟪oddPart u ξ, normalizedHarmonic u (e i)⟫)
            * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫))
          - x i * x j * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫)) ^ 2 / 2) ∂μ
        = (T.a + T.p i) * x i * γ i j * (cubicEntry u e j i + firstHarmonicMass u * x j / 63)
          - (T.a + T.p j) * x j * γ i j * (cubicEntry u e i j + firstHarmonicMass u * x i / 63)
          - x i * x j * firstHarmonicMass u * γ i j ^ 2 / 2 * (1 / 63) := by
      intro i j
      rcases eq_or_ne i j with hij | hij
      · subst hij
        rw [hγii i]
        simp only [mul_zero, zero_mul, mul_zero, zero_pow, sub_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true]
        simp
      · -- rewrite to the `A`-form and integrate
        have hAform : ∀ ξ : sphere (0 : 𝔼 6) 1,
            (((T.a + T.p i) * ⟪(ξ : 𝔼 6), e i⟫ * x i * ⟪oddPart u ξ, normalizedHarmonic u (e j)⟫
                - (T.a + T.p j) * ⟪(ξ : 𝔼 6), e j⟫ * x j
                  * ⟪oddPart u ξ, normalizedHarmonic u (e i)⟫)
                * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫))
              - x i * x j * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫)) ^ 2 / 2)
            = (T.a + T.p i) * x i * γ i j
                * (⟪(ξ : 𝔼 6), e j⟫ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2
                  * ⟪oddPart u ξ, firstHarmonic u (e j)⟫)
              - (T.a + T.p j) * x j * γ i j
                * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2
                  * ⟪oddPart u ξ, firstHarmonic u (e i)⟫)
              - x i * x j * firstHarmonicMass u * γ i j ^ 2 / 2
                * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2) := by
          intro ξ
          rw [← sqrt_smul_inner_normalized hs (oddPart u (ξ : 𝔼 6)) (e j),
            ← sqrt_smul_inner_normalized hs (oddPart u (ξ : 𝔼 6)) (e i), ← hsq, ← hs2]
          ring
        rw [integral_congr_ae (Filter.Eventually.of_forall hAform)]
        have iT1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
            (⟪(ξ : 𝔼 6), e j⟫ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2
              * ⟪oddPart u ξ, firstHarmonic u (e j)⟫ : ℝ)) μ :=
          integrable_sphere_of_continuous 6 _
            (((cin j).mul ((cin i).pow 2)).mul (coz.inner continuous_const))
        have iT2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
            (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2
              * ⟪oddPart u ξ, firstHarmonic u (e i)⟫ : ℝ)) μ :=
          integrable_sphere_of_continuous 6 _
            (((cin i).mul ((cin j).pow 2)).mul (coz.inner continuous_const))
        have iT3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
            (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2 : ℝ)) μ :=
          integrable_sphere_of_continuous 6 _ (((cin i).pow 2).mul ((cin j).pow 2))
        have hg1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (T.a + T.p i) * x i * γ i j
            * (⟪(ξ : 𝔼 6), e j⟫ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2
              * ⟪oddPart u ξ, firstHarmonic u (e j)⟫)) μ := iT1.const_mul _
        have hg2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (T.a + T.p j) * x j * γ i j
            * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2
              * ⟪oddPart u ξ, firstHarmonic u (e i)⟫)) μ := iT2.const_mul _
        have hg3 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
            x i * x j * firstHarmonicMass u * γ i j ^ 2 / 2
            * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2)) μ := iT3.const_mul _
        have v1 : ∫ ξ, (T.a + T.p i) * x i * γ i j
              * (⟪(ξ : 𝔼 6), e j⟫ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2
                * ⟪oddPart u ξ, firstHarmonic u (e j)⟫) ∂μ
            = (T.a + T.p i) * x i * γ i j
              * (cubicEntry u e j i + firstHarmonicMass u * x j / 63) := by
          rw [integral_const_mul, integral_cubic_oddPart hu hF hs (Ne.symm hij)]
        have v2 : ∫ ξ, (T.a + T.p j) * x j * γ i j
              * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2
                * ⟪oddPart u ξ, firstHarmonic u (e i)⟫) ∂μ
            = (T.a + T.p j) * x j * γ i j
              * (cubicEntry u e i j + firstHarmonicMass u * x i / 63) := by
          rw [integral_const_mul, integral_cubic_oddPart hu hF hs hij]
        have v3 : ∫ ξ, x i * x j * firstHarmonicMass u * γ i j ^ 2 / 2
              * (⟪(ξ : 𝔼 6), e i⟫ ^ 2 * ⟪(ξ : 𝔼 6), e j⟫ ^ 2) ∂μ
            = x i * x j * firstHarmonicMass u * γ i j ^ 2 / 2 * (1 / 63) := by
          rw [integral_const_mul, m4 i j hij]
        rw [integral_sub (hg1.sub' hg2) hg3, integral_sub hg1 hg2, v1, v2, v3]
    -- integrability of the inner sums
    have iInner : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ∑ j,
        (((T.a + T.p i) * ⟪(ξ : 𝔼 6), e i⟫ * x i * ⟪oddPart u ξ, normalizedHarmonic u (e j)⟫
            - (T.a + T.p j) * ⟪(ξ : 𝔼 6), e j⟫ * x j
              * ⟪oddPart u ξ, normalizedHarmonic u (e i)⟫)
            * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫))
          - x i * x j * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫)) ^ 2 / 2)) μ :=
      fun i => integrable_sphere_of_continuous 6 _
        (continuous_finsetSum _ fun j _ => cG i j)
    rw [integral_finsetSum _ fun i _ => iInner i]
    have hinner : ∀ i, ∫ ξ, ∑ j,
        (((T.a + T.p i) * ⟪(ξ : 𝔼 6), e i⟫ * x i * ⟪oddPart u ξ, normalizedHarmonic u (e j)⟫
            - (T.a + T.p j) * ⟪(ξ : 𝔼 6), e j⟫ * x j
              * ⟪oddPart u ξ, normalizedHarmonic u (e i)⟫)
            * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫))
          - x i * x j * (sq * γ i j * (⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫)) ^ 2 / 2) ∂μ
        = ∑ j, ((T.a + T.p i) * x i * γ i j
              * (cubicEntry u e j i + firstHarmonicMass u * x j / 63)
            - (T.a + T.p j) * x j * γ i j * (cubicEntry u e i j + firstHarmonicMass u * x i / 63)
            - x i * x j * firstHarmonicMass u * γ i j ^ 2 / 2 * (1 / 63)) := by
      intro i
      rw [integral_finsetSum _ fun j _ => integrable_sphere_of_continuous 6 _ (cG i j)]
      exact Finset.sum_congr rfl fun j _ => hGval i j
    simp_rw [hinner]
    -- the double-sum algebra
    have hcub : ∑ i, ∑ j, (T.a + T.p i) * x i * γ i j * cubicEntry u e j i
        = -∑ i, ∑ j, γ i j * (T.a + T.p j) * x j * cubicEntry u e i j := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hγ i j]; ring
    have hexp : ∀ i j, (T.a + T.p i) * x i * γ i j
            * (cubicEntry u e j i + firstHarmonicMass u * x j / 63)
          - (T.a + T.p j) * x j * γ i j * (cubicEntry u e i j + firstHarmonicMass u * x i / 63)
          - x i * x j * firstHarmonicMass u * γ i j ^ 2 / 2 * (1 / 63)
        = (T.a + T.p i) * x i * γ i j * cubicEntry u e j i
          - γ i j * (T.a + T.p j) * x j * cubicEntry u e i j
          + firstHarmonicMass u / 63
            * (x i * x j * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2)) := fun i j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcub]
    ring
  rw [hcompute] at hmono
  exact hmono

/-- The lower bound for the odd reserve from an antisymmetric weight `γ`. -/
theorem oddReserve_ge (hu : IsSmoothLink 6 k u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hx : ∀ i, 0 < x i) (T : TestCoeffs)
    {γ : Fin 7 → Fin 7 → ℝ} (hγ : ∀ i j, γ j i = -γ i j) :
    firstHarmonicMass u / 63 * ∑ i, ∑ j, x i * x j * (γ i j * (T.p i - T.p j) - γ i j ^ 2 / 2)
        - 2 * ∑ i, ∑ j, γ i j * (T.a + T.p j) * x j * cubicEntry u e i j
      ≤ oddReserve u e T :=
  oddReserve_ge_nonneg hu hF hs (fun i => (hx i).le) T hγ

/-- If the spread is zero then all eigenvalues equal one. -/
theorem all_eq_one_of_spread_zero {x : Fin 7 → ℝ} (hd : spread x = 0)
    (i : Fin 7) : x i = 1 := by
  rw [spread, div_eq_zero_iff] at hd
  rcases hd with hd | hd
  · have hnn : ∀ j ∈ (Finset.univ : Finset (Fin 7)), 0 ≤ (x j - 1) ^ 2 := fun j _ => sq_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hd i (Finset.mem_univ i)
    have : x i - 1 = 0 := by nlinarith [this]
    linarith
  · norm_num at hd

/-- `∑_{i,j} (x_i - x_j)^2 = 98 d`. -/
theorem sum_sum_sq_sub (x : Fin 7 → ℝ) (h7 : ∑ i, x i = 7) :
    ∑ i, ∑ j, (x i - x j) ^ 2 = 98 * spread x := by
  rw [spread]
  simp only [Fin.sum_univ_seven] at h7 ⊢
  linear_combination (-2 * (x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) + 14) * h7

/-- The ratio sum, `∑_{i,j} (x_i-x_j)^2 · 4 x_i x_j/(x_i+x_j)^2 = 98 d R`. -/
theorem sum_sum_pairRatio (x : Fin 7 → ℝ) :
    ∑ i, ∑ j, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2)
      = 98 * (spread x * pairRatio x) := by
  rw [pairRatio]
  split_ifs with hd
  · have h1 : ∀ i, x i = 1 := all_eq_one_of_spread_zero hd
    have hz : ∀ i, ∑ j, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2) = 0 := by
      intro i; apply Finset.sum_eq_zero; intro j _; rw [h1 i, h1 j]; ring
    simp only [hz, Finset.sum_const_zero]; rw [hd]; ring
  · exact sum_sum_eq_pairAverage (fun a b => 4 * a * b / (a + b) ^ 2)
      (fun a b => by rw [add_comm a b]; ring)

/-- `∑_{i,j} (x_i-x_j)^2 (x_i+x_j)`, bounded by `98 d c` when `1 + x_i ≤ c`. -/
theorem sum_sum_sq_sub_mul_le {x : Fin 7 → ℝ} (_hx : ∀ i, 0 < x i) (h7 : ∑ i, x i = 7) {c : ℝ}
    (hc : ∀ i, 1 + x i ≤ c) :
    ∑ i, ∑ j, (x i - x j) ^ 2 * (x i + x j) ≤ 98 * spread x * c := by
  have hidentity : ∑ i, ∑ j, (x i - x j) ^ 2 * (x i + x j)
      = 98 * spread x + 14 * ∑ i, x i * (x i - 1) ^ 2 := by
    rw [spread]
    simp only [Fin.sum_univ_seven] at h7 ⊢
    linear_combination (14 - 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2
      + x 6 ^ 2)) * h7
  have h7spread : ∑ i, (x i - 1) ^ 2 = 7 * spread x := by rw [spread]; field_simp
  have hbound : ∑ i, x i * (x i - 1) ^ 2 ≤ (c - 1) * (7 * spread x) := by
    rw [← h7spread, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hxi : x i ≤ c - 1 := by linarith [hc i]
    nlinarith [sq_nonneg (x i - 1), hxi]
  rw [hidentity]; nlinarith [hbound]

/-- `98 d / c ≤ ∑_{i,j} (x_i-x_j)^2/(x_i+x_j)`. -/
theorem sum_sum_recip_ge {x : Fin 7 → ℝ} (hx : ∀ i, 0 < x i) (h7 : ∑ i, x i = 7) {c : ℝ}
    (hc : ∀ i, 1 + x i ≤ c) :
    98 * spread x / c ≤ ∑ i, ∑ j, (x i - x j) ^ 2 / (x i + x j) := by
  have hc0 : 0 < c := by have := hc 0; have := hx 0; linarith
  have hS0 : ∑ i, ∑ j, (x i - x j) ^ 2 = 98 * spread x := sum_sum_sq_sub x h7
  have hS1 : ∑ i, ∑ j, (x i - x j) ^ 2 * (x i + x j) ≤ 98 * spread x * c :=
    sum_sum_sq_sub_mul_le hx h7 hc
  have hterm : ∀ i j, (x i - x j) ^ 2 * (2 / c - (x i + x j) / c ^ 2)
      ≤ (x i - x j) ^ 2 / (x i + x j) := by
    intro i j
    have hy : 0 < x i + x j := by have := hx i; have := hx j; linarith
    have hid : (x i - x j) ^ 2 / (x i + x j) - (x i - x j) ^ 2 * (2 / c - (x i + x j) / c ^ 2)
        = (x i - x j) ^ 2 * (c - (x i + x j)) ^ 2 / ((x i + x j) * c ^ 2) := by
      field_simp; ring
    nlinarith [hid, div_nonneg (mul_nonneg (sq_nonneg (x i - x j)) (sq_nonneg (c - (x i + x j))))
      (le_of_lt (mul_pos hy (by positivity : (0:ℝ) < c ^ 2)))]
  have hsum_lower : (2 / c) * (98 * spread x) - (1 / c ^ 2) * (98 * spread x * c)
      ≤ ∑ i, ∑ j, (x i - x j) ^ 2 / (x i + x j) := by
    calc (2 / c) * (98 * spread x) - (1 / c ^ 2) * (98 * spread x * c)
        ≤ (2 / c) * (∑ i, ∑ j, (x i - x j) ^ 2)
          - (1 / c ^ 2) * ∑ i, ∑ j, (x i - x j) ^ 2 * (x i + x j) := by
          rw [hS0]
          have : (0:ℝ) ≤ 1 / c ^ 2 := by positivity
          nlinarith [hS1, this]
      _ = ∑ i, ∑ j, (x i - x j) ^ 2 * (2 / c - (x i + x j) / c ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          congr 1; ext i
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          congr 1; ext j; ring
      _ ≤ ∑ i, ∑ j, (x i - x j) ^ 2 / (x i + x j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
  have harith : 98 * spread x / c
      = (2 / c) * (98 * spread x) - (1 / c ^ 2) * (98 * spread x * c) := by
    field_simp; ring
  rw [harith]; exact hsum_lower

/-- `∑_{i,j} (x_i-x_j)^2 · 4 τ^2/(x_i x_j) = 56 T`. -/
theorem sum_sum_correction {x : Fin 7 → ℝ} (hx : ∀ i, 0 < x i) (h7 : ∑ i, x i = 7) (τ : ℝ) :
    ∑ i, ∑ j, (x i - x j) ^ 2 * (4 * τ ^ 2 / (x i * x j)) = 56 * correctionMass τ x := by
  have hterm : ∀ i j, (x i - x j) ^ 2 * (4 * τ ^ 2 / (x i * x j))
      = 4 * τ ^ 2 * (x i / x j + x j / x i - 2) := by
    intro i j; have hi := (hx i).ne'; have hj := (hx j).ne'; field_simp; ring
  have hcm : correctionMass τ x = τ ^ 2 * ((∑ i, 1 / x i) + (∑ i, x i) - 14) := by
    rw [correctionMass]
    have he : ∀ i, x i * (τ * (1 / x i - 1)) ^ 2 = τ ^ 2 * (1 / x i + x i - 2) := by
      intro i; have hi := (hx i).ne'; field_simp; ring
    simp_rw [he]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  have hdbl : ∑ i, ∑ j, (x i / x j + x j / x i - 2)
      = 2 * (∑ i, x i) * (∑ i, 1 / x i) - 98 := by
    have e1 : ∑ i, ∑ j, x i / x j = (∑ i, x i) * (∑ j, 1 / x j) := by
      rw [Fintype.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [div_eq_mul_inv, one_div]
    have e2 : ∑ i, ∑ j, x j / x i = (∑ i, x i) * (∑ j, 1 / x j) := by
      rw [Finset.sum_comm, Fintype.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [div_eq_mul_inv, one_div]
    have e3 : (∑ i : Fin 7, ∑ j : Fin 7, (2 : ℝ)) = 98 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [e1, e2, e3]; ring
  simp_rw [hterm]
  rw [show (∑ i, ∑ j, 4 * τ ^ 2 * (x i / x j + x j / x i - 2))
      = 4 * τ ^ 2 * ∑ i, ∑ j, (x i / x j + x j / x i - 2) from by
      rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]]
  rw [hdbl, hcm, h7]; ring

end HarmonicMap
