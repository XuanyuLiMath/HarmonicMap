module

public import P2.Work_e6a

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- The vector `Z_i` appearing in E5/E6, built from the exterior steps of degrees `2i` and
`2i + 2`. -/
noncomputable def currentZ (p : Fin (k + 1) × Fin (k + 1)) (i : ℕ) : 𝓛 6 :=
  (2 * (i : ℝ) + 6) • wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) p
    - (2 * (i : ℝ) + 1)
      • wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i + 2) u) p

/-- **E6, per component.** The Bessel inequality for the current one-form's `p`-coordinate. -/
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
  -- E4
  have hE4 := one_form_bessel (d := 6) (om := om) homcont hy
  -- E5: the gradient pairing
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

end HarmonicMap
