module

public import HarmonicMap.Defs.CurrentStep
public import HarmonicMap.SixSphere.CurrentPairing

/-!
# Bessel's inequality for the current

`main.tex` lines 3165–3182: the squared norm `ℛ` of the current is at least the sum of the squared
norms of its projections onto the gradients of the harmonics of degree `2 i + 1`, `i < N`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The exterior step lies in the degree-`m` harmonics. -/
theorem wedgeStep_mem {d k : ℕ} (m : ℕ) (V : (𝔼 d) →L[ℝ] 𝔼 k) (G : Fin (k + 1) → 𝓛 d)
    (p : Fin (k + 1) × Fin (k + 1)) : wedgeStep m V G p ∈ sphericalHarmonic d m := by
  rw [wedgeStep]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (dirStep_mem m _ _) (dirStep_mem m _ _))

/-- A coordinate of a bivector of two smooth fields is smooth off the origin. -/
theorem contDiffOn_bivector_coord {k : ℕ} {a b : (𝔼 6) → 𝔼 k}
    (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (hb : ContDiffOn ℝ ∞ b {0}ᶜ)
    (p : Fin (k + 1) × Fin (k + 1)) :
    ContDiffOn ℝ ∞ (fun x => bivector (a x) (b x) p) {0}ᶜ := by
  have he : (fun x => bivector (a x) (b x) p)
      = fun x => (a x p.1 * b x p.2 - a x p.2 * b x p.1) / √2 := by
    funext x; rw [bivector_apply]
  rw [he]
  have h1 : ContDiffOn ℝ ∞ (fun x => a x p.1) {0}ᶜ :=
    (EuclideanSpace.proj (𝕜 := ℝ) p.1).contDiff.comp_contDiffOn ha
  have h2 : ContDiffOn ℝ ∞ (fun x => a x p.2) {0}ᶜ :=
    (EuclideanSpace.proj (𝕜 := ℝ) p.2).contDiff.comp_contDiffOn ha
  have h3 : ContDiffOn ℝ ∞ (fun x => b x p.1) {0}ᶜ :=
    (EuclideanSpace.proj (𝕜 := ℝ) p.1).contDiff.comp_contDiffOn hb
  have h4 : ContDiffOn ℝ ∞ (fun x => b x p.2) {0}ᶜ :=
    (EuclideanSpace.proj (𝕜 := ℝ) p.2).contDiff.comp_contDiffOn hb
  exact ((h1.mul h4).sub (h2.mul h3)).div_const _

/-- The current one-form, as a function on `ℝ⁷ \ {0}`, is smooth off the origin. -/
theorem contDiffOn_currentForm {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u) (i : Fin 7)
    (p : Fin (k + 1) × Fin (k + 1)) :
    ContDiffOn ℝ ∞ (fun x => (bivector (homExt u x) (conformalField u (EuclideanSpace.single i 1) x)
        - bivector (firstHarmonic u x)
          (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) x)
        - (5 / 2 : ℝ) • bivector (homExt u x - firstHarmonic u x)
          (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) x)) p) {0}ᶜ := by
  have hA : ContDiffOn ℝ ∞ (homExt fun x : 𝔼 6 => firstHarmonic u x) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (firstHarmonic u).contDiff.contDiffOn
  have cU : ContDiffOn ℝ ∞ (conformalField u (EuclideanSpace.single i 1)) {0}ᶜ :=
    contDiffOn_conformalField hu.contDiffOn _
  have cV : ContDiffOn ℝ ∞
      (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1)) {0}ᶜ :=
    contDiffOn_conformalField hA _
  have cfh : ContDiffOn ℝ ∞ (fun x : 𝔼 6 => firstHarmonic u x) {0}ᶜ :=
    (firstHarmonic u).contDiff.contDiffOn
  have hbiv1 := contDiffOn_bivector_coord hu.contDiffOn cU p
  have hbiv2 := contDiffOn_bivector_coord cfh cV p
  have hbiv3 := contDiffOn_bivector_coord (hu.contDiffOn.sub cfh) cV p
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  exact (hbiv1.sub hbiv2).sub (contDiffOn_const.mul hbiv3)

section

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- The Bessel inequality for the current one-form's `p`-coordinate. -/
theorem current_bessel_term (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hs : 0 < firstHarmonicMass u)
    (p : Fin (k + 1) × Fin (k + 1)) (N : ℕ) :
    25 / 4 * firstHarmonicMass u * ∑ i ∈ Finset.range N,
        ‖currentZ u p i‖ ^ 2 / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 6))
      ≤ ∫ ξ, ∑ i, (bivector (homExt u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
            - bivector (firstHarmonic u ξ)
              (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
            - (5 / 2 : ℝ) • bivector (homExt u ξ - firstHarmonic u ξ)
              (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)) p ^ 2
        ∂(sphereMeasure (𝔼 6)) := by
  classical
  set s := firstHarmonicMass u with hsdef
  set c : ℕ → ℝ := fun i => -(5 / 2) * √s / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 6)) with hc
  -- the test family and its properties
  have hposL : ∀ i : ℕ, (0 : ℝ) < (2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 6) := fun i => by positivity
  have hψmem : ∀ i, (c i • currentZ u p i) ∈ sphericalHarmonic 6 (2 * i + 1) := fun i =>
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (wedgeStep_mem _ _ _ _))
      (Submodule.smul_mem _ _ (wedgeStep_mem _ _ _ _)))
  obtain ⟨y, hy, hyEn, hyPair⟩ := exists_test_function (N := N) hψmem
  -- the current one-form, abstracted
  obtain ⟨om, homd⟩ : ∃ f : Fin 7 → (𝔼 6) → ℝ,
      (fun i x => (bivector (homExt u x) (conformalField u (EuclideanSpace.single i 1) x)
          - bivector (firstHarmonic u x)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) x)
          - (5 / 2 : ℝ) • bivector (homExt u x - firstHarmonic u x)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) x)) p) = f :=
    ⟨_, rfl⟩
  have homv : ∀ i x, om i x
      = (bivector (homExt u x) (conformalField u (EuclideanSpace.single i 1) x)
      - bivector (firstHarmonic u x)
        (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) x)
      - (5 / 2 : ℝ) • bivector (homExt u x - firstHarmonic u x)
        (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) x)) p :=
    fun i x => (congrFun (congrFun homd i) x).symm
  have homcont : ∀ i, ContinuousOn (om i) {0}ᶜ := fun i =>
    (congrFun homd i) ▸ (contDiffOn_currentForm hu i p).continuousOn
  -- the inequality for one component
  have hE4 := one_form_bessel (d := 6) (om := om) homcont hy
  -- the gradient pairing
  have hE5 := integral_component_pairing u hu hharm hs p.1 p.2 hy hyPair
  have hωY : (∫ ξ, ∑ i, om i ξ * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)
      ∂(sphereMeasure (𝔼 6)))
      = -(5 / 2) * √s * ∑ i ∈ Finset.range N,
        ⟪currentZ u p i, c i • currentZ u p i⟫ := by
    rw [show (∫ ξ, ∑ i, om i ξ * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)
          ∂(sphereMeasure (𝔼 6)))
        = ∫ ξ, (∑ i, (bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
              - bivector (firstHarmonic u ξ)
                (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
              - (5 / 2 : ℝ) • bivector (u ξ - firstHarmonic u ξ)
                (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ))
                (p.1, p.2)
            * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) ∂(sphereMeasure (𝔼 6))
        from integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
          Finset.sum_congr rfl fun i _ => by
            simp only [homv, homExt_apply_sphere u ξ.2])]
    exact hE5
  -- combine
  rw [hωY, hyEn] at hE4
  simp only [homv] at hE4
  refine le_trans (le_of_eq ?_) hE4
  have hssq : √s * √s = s := Real.mul_self_sqrt hs.le
  have hev : ∀ i : ℕ, sphericalEigenvalue 6 (2 * i + 1)
      = (2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 6) := fun i => by
    simp only [sphericalEigenvalue]; push_cast; ring
  rw [Finset.mul_sum,
    show (2 : ℝ) * (-(5 / 2) * √s * ∑ i ∈ Finset.range N, ⟪currentZ u p i, c i • currentZ u p i⟫)
        = -5 * √s * ∑ i ∈ Finset.range N, ⟪currentZ u p i, c i • currentZ u p i⟫ from by ring,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, hev, hc]
  have hne := (hposL i).ne'
  field_simp
  nlinarith [hssq, sq_nonneg (√s), ‖currentZ u p i‖ ^ 2, hne, hposL i,
    mul_pos (hposL i) (hposL i)]

end

section

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- The current one-form's `p`-coordinate squared, summed over directions, is integrable. -/
private theorem integrable_currentForm_sq (hu : IsSmoothLink 6 k u)
    (p : Fin (k + 1) × Fin (k + 1)) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ∑ i, (bivector (homExt u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
          - bivector (firstHarmonic u ξ)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
          - (5 / 2 : ℝ) • bivector (homExt u ξ - firstHarmonic u ξ)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)) p ^ 2)
      (sphereMeasure (𝔼 6)) :=
  integrable_sphere_of_continuous 6 _ (continuous_finsetSum _ fun i _ =>
    (((contDiffOn_currentForm hu i p).continuousOn.comp_continuous continuous_subtype_val
      fun ξ => ne_zero_of_mem_unit_sphere ξ).pow 2))

/-- Bessel's inequality for the current, summed over the components. -/
theorem current_bessel (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hs : 0 < firstHarmonicMass u) (N : ℕ) :
    25 / 4 * firstHarmonicMass u * ∑ i ∈ Finset.range N,
        (∑ p, ‖currentZ u p i‖ ^ 2) / ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 6))
      ≤ currentDefect u := by
  classical
  -- `currentDefect` is the sum over coordinates of the squared current one-form
  have hCD : currentDefect u
      = ∑ p : Fin (k + 1) × Fin (k + 1), ∫ ξ,
          ∑ i, (bivector (homExt u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
              - bivector (firstHarmonic u ξ)
                (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
              - (5 / 2 : ℝ) • bivector (homExt u ξ - firstHarmonic u ξ)
                (conformalField (fun η => firstHarmonic u η)
                  (EuclideanSpace.single i 1) ξ)) p ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    rw [← integral_finsetSum _ (fun p _ => integrable_currentForm_sq u hu p), currentDefect]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (bivector (u (ξ : 𝔼 6)) (conformalField u (EuclideanSpace.single i 1) ξ)
          - bivector (firstHarmonic u ξ)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
          - (5 / 2 : ℝ) • bivector (u ξ - firstHarmonic u ξ)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ))
        = (bivector (homExt u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
          - bivector (firstHarmonic u ξ)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
          - (5 / 2 : ℝ) • bivector (homExt u ξ - firstHarmonic u ξ)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ))
        from by simp only [homExt_apply_sphere u ξ.2], EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun p _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [hCD]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun p _ => current_bessel_term u hu hharm hs p N)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_div]

end

end HarmonicMap
