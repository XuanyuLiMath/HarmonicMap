module

public import HarmonicMap.Sphere.PowerForm
public import HarmonicMap.SixSphere.LengthKernel

/-!
# Coordinate second moments of the Laplace kernel

`main.tex` lines 3510–3516.  The one-coordinate integration by parts on `S⁶` is extended to the
second-coordinate identity for `g(ξ) = ξ_j ξ_i² F(φ²)` and the cube identity for `ξ_i³ F(φ²)`.
Applied to `F(s) = (1+ts)^{-9/2}` these give the off-diagonal and diagonal fourth moments
`63 ∫ ξ_i² ξ_j² (1+t φ²)^{-11/2} = (1 + 2 δ_ij) J(t)/((1+x_i t)(1+x_j t))`.
-/

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- Mean–zero identity for `g(y) = y_j y_i² F(s)` in direction `e_j`, for `i ≠ j`
(`main.tex` lines 3493–3516): the integrand
`(ξ_i² - 9 ξ_i² ξ_j²) F(s) + 2 ξ_i² ξ_j² (x_j - s) F'(s)` has mean zero on `S⁶`. -/
theorem twoCoord_ibp (x : Fin 7 → ℝ) {i j : Fin 7} (hij : i ≠ j) {F F' : ℝ → ℝ}
    (hF : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, ContDiffAt ℝ ∞ F (powerForm x 1 ξ))
    (hF' : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, HasDerivAt F (F' (powerForm x 1 ξ)) (powerForm x 1 ξ)) :
    ∫ ξ, ((((ξ : 𝔼 6) i ^ 2 - 9 * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2)) * F (powerForm x 1 ξ))
        + 2 * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2) * (x j - powerForm x 1 ξ) * F' (powerForm x 1 ξ))
        ∂(sphereMeasure (𝔼 6)) = 0 := by
  classical
  set g : (𝔼 6) → ℝ := fun y => y j * y i ^ 2 * F (powerForm x 1 y) with hgdef
  set e : 𝔼 6 := EuclideanSpace.single j (1 : ℝ) with hedef
  have hproj : ∀ (v : 𝔼 6) (k : Fin 7), (EuclideanSpace.proj k : (𝔼 6) →L[ℝ] ℝ) v = v k :=
    fun _ _ => rfl
  have hinner : ∀ ζ : 𝔼 6, (⟪ζ, e⟫ : ℝ) = ζ j := fun ζ => by
    rw [hedef, EuclideanSpace.inner_single_right]; simp
  have hesingle : ∀ k : Fin 7, e k = if k = j then (1 : ℝ) else 0 := fun k => by
    rw [hedef, EuclideanSpace.single, PiLp.single_apply]
  have hej : e j = (1 : ℝ) := by rw [hesingle j]; simp
  have hei : e i = (0 : ℝ) := by rw [hesingle i]; simp [hij]
  -- smoothness of `g` near the sphere
  have hgd : ∀ ζ ∈ sphere (0 : 𝔼 6) 1, ContDiffAt ℝ ∞ g ζ := by
    intro ζ hζ
    have h1 : ContDiffAt ℝ ∞ (fun y : 𝔼 6 => y j) ζ :=
      (EuclideanSpace.proj j : (𝔼 6) →L[ℝ] ℝ).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun y : 𝔼 6 => y i ^ 2) ζ :=
      ((EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).contDiff.contDiffAt).pow 2
    have h3 : ContDiffAt ℝ ∞ (fun y : 𝔼 6 => F (powerForm x 1 y)) ζ :=
      (hF ζ hζ).comp ζ (contDiff_powerForm x 1).contDiffAt
    exact (h1.mul h2).mul h3
  have hg : ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set (𝔼 6)) := by
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
    have hInv : ContDiffAt ℝ ∞ (fun z : 𝔼 6 => ‖z‖⁻¹) y :=
      (contDiffAt_norm ℝ hy).inv (norm_pos_iff.mpr hy).ne'
    have hnorm : ContDiffAt ℝ ∞ (fun z : 𝔼 6 => ‖z‖⁻¹ • z) y := hInv.smul contDiffAt_id
    have hmem : (‖y‖⁻¹ • y) ∈ sphere (0 : 𝔼 6) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hy
    have hcomp : ContDiffAt ℝ ∞ (g ∘ (fun z : 𝔼 6 => ‖z‖⁻¹ • z)) y :=
      ContDiffAt.comp (f := fun z : 𝔼 6 => ‖z‖⁻¹ • z) y (hgd _ hmem) hnorm
    exact hcomp.contDiffWithinAt
  -- pointwise identity
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (((ξ : 𝔼 6) i ^ 2 - 9 * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2)) * F (powerForm x 1 ξ))
        + 2 * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2) * (x j - powerForm x 1 ξ)
          * F' (powerForm x 1 ξ)
      = fderiv ℝ (homExt g) (ξ : 𝔼 6) e - 6 * ((ξ : 𝔼 6) j * g ξ) := by
    intro ξ
    have hξ := ξ.2
    have hcj : HasFDerivAt (fun y : 𝔼 6 => y j) (EuclideanSpace.proj j : (𝔼 6) →L[ℝ] ℝ)
        (ξ : 𝔼 6) := (EuclideanSpace.proj j : (𝔼 6) →L[ℝ] ℝ).hasFDerivAt
    have hci : HasFDerivAt (fun y : 𝔼 6 => y i) (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ)
        (ξ : 𝔼 6) := (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).hasFDerivAt
    have hci2 : HasFDerivAt (fun y : 𝔼 6 => y i ^ 2)
        ((2 • (ξ : 𝔼 6) i ^ (2 - 1)) • (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ)) (ξ : 𝔼 6) :=
      hci.pow 2
    have hu : HasFDerivAt (fun y : 𝔼 6 => y j * y i ^ 2)
        ((ξ : 𝔼 6) j • ((2 • (ξ : 𝔼 6) i ^ (2 - 1))
            • (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ))
          + (ξ : 𝔼 6) i ^ 2 • (EuclideanSpace.proj j : (𝔼 6) →L[ℝ] ℝ)) (ξ : 𝔼 6) :=
      hcj.mul hci2
    have hq := hasFDerivAt_powerForm x 1 (ξ : 𝔼 6)
    have hFcomp : HasFDerivAt (fun y : 𝔼 6 => F (powerForm x 1 y))
        (F' (powerForm x 1 ↑ξ)
          • (∑ k, (2 * x k ^ 1 * (ξ : 𝔼 6) k) • (EuclideanSpace.proj k : (𝔼 6) →L[ℝ] ℝ)))
        (ξ : 𝔼 6) := (hF' ξ hξ).comp_hasFDerivAt (ξ : 𝔼 6) hq
    have hgfd : HasFDerivAt g
        (((ξ : 𝔼 6) j * (ξ : 𝔼 6) i ^ 2) • (F' (powerForm x 1 ↑ξ)
            • (∑ k, (2 * x k ^ 1 * (ξ : 𝔼 6) k) • (EuclideanSpace.proj k : (𝔼 6) →L[ℝ] ℝ)))
          + F (powerForm x 1 ↑ξ) • ((ξ : 𝔼 6) j • ((2 • (ξ : 𝔼 6) i ^ (2 - 1))
              • (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ))
            + (ξ : 𝔼 6) i ^ 2 • (EuclideanSpace.proj j : (𝔼 6) →L[ℝ] ℝ))) (ξ : 𝔼 6) :=
      hu.mul hFcomp
    have hDqe : (∑ k, (2 * x k ^ 1 * (ξ : 𝔼 6) k)
        • (EuclideanSpace.proj k : (𝔼 6) →L[ℝ] ℝ)) e = 2 * x j * (ξ : 𝔼 6) j := by
      simp only [sum_apply, smul_apply, smul_eq_mul, hproj, hesingle, pow_one,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ j (fun k => 2 * x k * (ξ : 𝔼 6) k)]
      simp
    have hDqxi : (∑ k, (2 * x k ^ 1 * (ξ : 𝔼 6) k)
        • (EuclideanSpace.proj k : (𝔼 6) →L[ℝ] ℝ)) (ξ : 𝔼 6) = 2 * powerForm x 1 (ξ : 𝔼 6) := by
      simp only [sum_apply, smul_apply, smul_eq_mul, hproj, powerForm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hA : fderiv ℝ (homExt g) (ξ : 𝔼 6) e
        = ((ξ : 𝔼 6) i ^ 2 - 3 * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2)) * F (powerForm x 1 ↑ξ)
          + 2 * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2) * (x j - powerForm x 1 ↑ξ)
            * F' (powerForm x 1 ↑ξ) := by
      rw [fderiv_homExt_of_differentiableAt hξ hgfd.differentiableAt e, hgfd.fderiv, hinner]
      simp only [add_apply, smul_apply, smul_eq_mul, map_sub, map_smul, hDqe, hDqxi, hproj,
        hej, hei]
      ring
    rw [hA, hgdef]
    simp only []
    ring
  have intA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => fderiv ℝ (homExt g) (ξ : 𝔼 6) e)
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuousOn 6 _ (contDiffOn_conformalField hg e).continuousOn
  have hgcont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => g (ξ : 𝔼 6)) :=
    continuous_sphere_restrict hg.continuousOn
  have hcoord : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) j) :=
    (EuclideanSpace.proj j : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have intB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 6 * ((ξ : 𝔼 6) j * g (ξ : 𝔼 6)))
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul (hcoord.mul hgcont))
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub intA intB,
    sphere_integral_fderiv_homExt_apply (d := 6) hg e]
  rw [show (∫ ξ, 6 * ((ξ : 𝔼 6) j * g ξ) ∂(sphereMeasure (𝔼 6)))
      = 6 * ∫ ξ, ((ξ : 𝔼 6) j * g ξ) ∂(sphereMeasure (𝔼 6)) from integral_const_mul 6 _]
  have hmatch : ∫ ξ, (⟪(ξ : 𝔼 6), e⟫ : ℝ) * g ξ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ((ξ : 𝔼 6) j * g ξ) ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [hinner])
  rw [hmatch]; push_cast; ring

/-- Mean–zero identity for `g(y) = y_i³ F(s)` in direction `e_i` (`main.tex` lines 3510–3516): the
integrand `(3 ξ_i² - 9 ξ_i⁴) F(s) + 2 ξ_i⁴ (x_i - s) F'(s)` has mean zero on `S⁶`. -/
theorem cube_ibp (x : Fin 7 → ℝ) (i : Fin 7) {F F' : ℝ → ℝ}
    (hF : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, ContDiffAt ℝ ∞ F (powerForm x 1 ξ))
    (hF' : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, HasDerivAt F (F' (powerForm x 1 ξ)) (powerForm x 1 ξ)) :
    ∫ ξ, (((3 * (ξ : 𝔼 6) i ^ 2 - 9 * (ξ : 𝔼 6) i ^ 4) * F (powerForm x 1 ξ))
        + 2 * (ξ : 𝔼 6) i ^ 4 * (x i - powerForm x 1 ξ) * F' (powerForm x 1 ξ))
        ∂(sphereMeasure (𝔼 6)) = 0 := by
  classical
  set g : (𝔼 6) → ℝ := fun y => y i ^ 3 * F (powerForm x 1 y) with hgdef
  set e : 𝔼 6 := EuclideanSpace.single i (1 : ℝ) with hedef
  have hproj : ∀ (v : 𝔼 6) (k : Fin 7), (EuclideanSpace.proj k : (𝔼 6) →L[ℝ] ℝ) v = v k :=
    fun _ _ => rfl
  have hinner : ∀ ζ : 𝔼 6, (⟪ζ, e⟫ : ℝ) = ζ i := fun ζ => by
    rw [hedef, EuclideanSpace.inner_single_right]; simp
  have hesingle : ∀ k : Fin 7, e k = if k = i then (1 : ℝ) else 0 := fun k => by
    rw [hedef, EuclideanSpace.single, PiLp.single_apply]
  have hei : e i = (1 : ℝ) := by rw [hesingle i]; simp
  have hgd : ∀ ζ ∈ sphere (0 : 𝔼 6) 1, ContDiffAt ℝ ∞ g ζ := by
    intro ζ hζ
    have h1 : ContDiffAt ℝ ∞ (fun y : 𝔼 6 => y i ^ 3) ζ :=
      ((EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).contDiff.contDiffAt).pow 3
    have h2 : ContDiffAt ℝ ∞ (fun y : 𝔼 6 => F (powerForm x 1 y)) ζ :=
      (hF ζ hζ).comp ζ (contDiff_powerForm x 1).contDiffAt
    exact h1.mul h2
  have hg : ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set (𝔼 6)) := by
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
    have hInv : ContDiffAt ℝ ∞ (fun z : 𝔼 6 => ‖z‖⁻¹) y :=
      (contDiffAt_norm ℝ hy).inv (norm_pos_iff.mpr hy).ne'
    have hnorm : ContDiffAt ℝ ∞ (fun z : 𝔼 6 => ‖z‖⁻¹ • z) y := hInv.smul contDiffAt_id
    have hmem : (‖y‖⁻¹ • y) ∈ sphere (0 : 𝔼 6) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hy
    have hcomp : ContDiffAt ℝ ∞ (g ∘ (fun z : 𝔼 6 => ‖z‖⁻¹ • z)) y :=
      ContDiffAt.comp (f := fun z : 𝔼 6 => ‖z‖⁻¹ • z) y (hgd _ hmem) hnorm
    exact hcomp.contDiffWithinAt
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      ((3 * (ξ : 𝔼 6) i ^ 2 - 9 * (ξ : 𝔼 6) i ^ 4) * F (powerForm x 1 ξ))
        + 2 * (ξ : 𝔼 6) i ^ 4 * (x i - powerForm x 1 ξ) * F' (powerForm x 1 ξ)
      = fderiv ℝ (homExt g) (ξ : 𝔼 6) e - 6 * ((ξ : 𝔼 6) i * g ξ) := by
    intro ξ
    have hξ := ξ.2
    have hci : HasFDerivAt (fun y : 𝔼 6 => y i) (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ)
        (ξ : 𝔼 6) := (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).hasFDerivAt
    have hu : HasFDerivAt (fun y : 𝔼 6 => y i ^ 3)
        ((3 • (ξ : 𝔼 6) i ^ (3 - 1)) • (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ)) (ξ : 𝔼 6) :=
      hci.pow 3
    have hq := hasFDerivAt_powerForm x 1 (ξ : 𝔼 6)
    have hFcomp : HasFDerivAt (fun y : 𝔼 6 => F (powerForm x 1 y))
        (F' (powerForm x 1 ↑ξ)
          • (∑ k, (2 * x k ^ 1 * (ξ : 𝔼 6) k) • (EuclideanSpace.proj k : (𝔼 6) →L[ℝ] ℝ)))
        (ξ : 𝔼 6) := (hF' ξ hξ).comp_hasFDerivAt (ξ : 𝔼 6) hq
    have hgfd : HasFDerivAt g
        (((ξ : 𝔼 6) i ^ 3) • (F' (powerForm x 1 ↑ξ)
            • (∑ k, (2 * x k ^ 1 * (ξ : 𝔼 6) k) • (EuclideanSpace.proj k : (𝔼 6) →L[ℝ] ℝ)))
          + F (powerForm x 1 ↑ξ) • ((3 • (ξ : 𝔼 6) i ^ (3 - 1))
              • (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ))) (ξ : 𝔼 6) :=
      hu.mul hFcomp
    have hDqe : (∑ k, (2 * x k ^ 1 * (ξ : 𝔼 6) k)
        • (EuclideanSpace.proj k : (𝔼 6) →L[ℝ] ℝ)) e = 2 * x i * (ξ : 𝔼 6) i := by
      simp only [sum_apply, smul_apply, smul_eq_mul, hproj, hesingle, pow_one,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ i (fun k => 2 * x k * (ξ : 𝔼 6) k)]
      simp
    have hDqxi : (∑ k, (2 * x k ^ 1 * (ξ : 𝔼 6) k)
        • (EuclideanSpace.proj k : (𝔼 6) →L[ℝ] ℝ)) (ξ : 𝔼 6) = 2 * powerForm x 1 (ξ : 𝔼 6) := by
      simp only [sum_apply, smul_apply, smul_eq_mul, hproj, powerForm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hA : fderiv ℝ (homExt g) (ξ : 𝔼 6) e
        = (3 * (ξ : 𝔼 6) i ^ 2 - 3 * (ξ : 𝔼 6) i ^ 4) * F (powerForm x 1 ↑ξ)
          + 2 * (ξ : 𝔼 6) i ^ 4 * (x i - powerForm x 1 ↑ξ) * F' (powerForm x 1 ↑ξ) := by
      rw [fderiv_homExt_of_differentiableAt hξ hgfd.differentiableAt e, hgfd.fderiv, hinner]
      simp only [add_apply, smul_apply, smul_eq_mul, map_sub, map_smul, hDqe, hDqxi, hproj, hei]
      ring
    rw [hA, hgdef]
    simp only []
    ring
  have intA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => fderiv ℝ (homExt g) (ξ : 𝔼 6) e)
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuousOn 6 _ (contDiffOn_conformalField hg e).continuousOn
  have hgcont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => g (ξ : 𝔼 6)) :=
    continuous_sphere_restrict hg.continuousOn
  have hcoord : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i) :=
    (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have intB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 6 * ((ξ : 𝔼 6) i * g (ξ : 𝔼 6)))
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul (hcoord.mul hgcont))
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub intA intB,
    sphere_integral_fderiv_homExt_apply (d := 6) hg e]
  rw [show (∫ ξ, 6 * ((ξ : 𝔼 6) i * g ξ) ∂(sphereMeasure (𝔼 6)))
      = 6 * ∫ ξ, ((ξ : 𝔼 6) i * g ξ) ∂(sphereMeasure (𝔼 6)) from integral_const_mul 6 _]
  have hmatch : ∫ ξ, (⟪(ξ : 𝔼 6), e⟫ : ℝ) * g ξ ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, ((ξ : 𝔼 6) i * g ξ) ∂(sphereMeasure (𝔼 6)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [hinner])
  rw [hmatch]; push_cast; ring

/-- Continuity on the sphere of `ξ ↦ ξ_i² ξ_j² (1 + t s)^p` for `t ≥ 0`. -/
private theorem cont_coordSq2_rpow (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t)
    (i j : Fin 7) (p : ℝ) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ p) := by
  have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
    (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
  have hcoordi : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i) :=
    (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have hcoordj : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) j) :=
    (EuclideanSpace.proj j : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  refine ((hcoordi.pow 2).mul (hcoordj.pow 2)).mul (Continuous.rpow_const (by fun_prop) ?_)
  intro ξ
  left
  have hs := (powerForm_sphere_bound hx hsum ξ).1
  exact (by nlinarith [mul_nonneg ht hs] : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6)).ne'

/-- Smoothness hypotheses for `F(s) = (1 + t s)^{-9/2}`, `t > 0`. -/
private theorem hF9_contdiff {t : ℝ} (ht : 0 < t) (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) :
    ∀ ξ ∈ sphere (0 : 𝔼 6) 1,
      ContDiffAt ℝ ∞ (fun s => (1 + t * s) ^ (-(9:ℝ)/2)) (powerForm x 1 ξ) := by
  intro ξ hξ
  have hpos : (0:ℝ) < 1 + t * powerForm x 1 ξ := by
    have hs := (powerForm_sphere_bound hx hsum ⟨ξ, hξ⟩).1
    nlinarith [mul_nonneg ht.le hs]
  have hpoly : ContDiffAt ℝ ∞ (fun s : ℝ => 1 + t * s) (powerForm x 1 ξ) := by fun_prop
  exact hpoly.rpow_const_of_ne hpos.ne'

/-- Derivative hypothesis for `F(s) = (1 + t s)^{-9/2}`, `t > 0`. -/
private theorem hF9_deriv {t : ℝ} (ht : 0 < t) (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) :
    ∀ ξ ∈ sphere (0 : 𝔼 6) 1,
      HasDerivAt (fun s => (1 + t * s) ^ (-(9:ℝ)/2))
        ((fun s => -(9:ℝ)/2 * t * (1 + t * s) ^ (-(11:ℝ)/2)) (powerForm x 1 ξ))
        (powerForm x 1 ξ) := by
  intro ξ hξ
  have hpos : (0:ℝ) < 1 + t * powerForm x 1 ξ := by
    have hs := (powerForm_sphere_bound hx hsum ⟨ξ, hξ⟩).1
    nlinarith [mul_nonneg ht.le hs]
  have hb : HasDerivAt (fun s : ℝ => (1 + t * s) ^ (-(9:ℝ)/2))
      (t * 1 * (-(9:ℝ)/2) * (1 + t * powerForm x 1 ξ) ^ (-(9:ℝ)/2 - 1)) (powerForm x 1 ξ) :=
    ((HasDerivAt.const_mul t (hasDerivAt_id _)).const_add 1).rpow_const (Or.inl hpos.ne')
  convert hb using 1
  rw [show (-(9:ℝ)/2 - 1) = -(11:ℝ)/2 by ring]; ring

/-- Off-diagonal fourth moment (`main.tex` lines 3510–3516): for `i ≠ j` and `t > 0`,
`63 ∫ ξ_i² ξ_j² (1+t s)^{-11/2} = J(t)/((1 + x_i t)(1 + x_j t))`. -/
theorem moment4_ne (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t)
    {i j : Fin 7} (hij : i ≠ j) :
    63 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
        * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) ∂(sphereMeasure (𝔼 6))
      = jKer x t / ((1 + x i * t) * (1 + x j * t)) := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hdi : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
  have hdj : (0:ℝ) < 1 + x j * t := by nlinarith [mul_nonneg (hx j) ht.le]
  have hibp := twoCoord_ibp x hij (F := fun s => (1 + t * s) ^ (-(9:ℝ)/2))
    (F' := fun s => -(9:ℝ)/2 * t * (1 + t * s) ^ (-(11:ℝ)/2))
    (hF9_contdiff ht hx hsum) (hF9_deriv ht hx hsum)
  -- rewrite the integrand as `ξ_i² a^{-9/2} - 9 (1 + t x_j) (ξ_i² ξ_j² a^{-11/2})`
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (((ξ : 𝔼 6) i ^ 2 - 9 * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2))
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2))
        + 2 * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2) * (x j - powerForm x 1 (ξ : 𝔼 6))
          * (-(9:ℝ)/2 * t * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2))
      = (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)
        - 9 * (1 + t * x j) * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
            * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)) := by
    intro ξ
    have hpos : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by
      have hs := (powerForm_sphere_bound hx hsum ξ).1
      nlinarith [mul_nonneg ht.le hs]
    have hab : (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)
        = (1 + t * powerForm x 1 (ξ : 𝔼 6)) * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) := by
      rw [show (-(9:ℝ)/2) = 1 + (-(11:ℝ)/2) by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [hab]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hibp
  have hintA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)) σ :=
    integrable_sphere_of_continuous 6 _ (cont_coordSq_rpow hx hsum ht.le i _)
  have hintB0 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)) σ :=
    integrable_sphere_of_continuous 6 _ (cont_coordSq2_rpow hx hsum ht.le i j _)
  rw [integral_sub hintA (hintB0.const_mul _), integral_const_mul] at hibp
  -- `∫ ξ_i² a^{-9/2} = jKer/(7(1+x_i t))`
  have hL1 := iKer_moment2 hx hsum ht i
  have hM9 : (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ)
      = jKer x t / (1 + x i * t) / 7 := by
    rw [eq_div_iff (by norm_num : (7:ℝ) ≠ 0)]
    rw [show (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ) * 7
        = 7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ by ring]
    rw [hL1]
  rw [hM9] at hibp
  -- solve
  set M := ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
    * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) ∂σ with hMdef
  have hsolve : 63 * M = jKer x t / ((1 + x i * t) * (1 + x j * t)) := by
    have h9j : (0:ℝ) < 1 + t * x j := by nlinarith [mul_nonneg (hx j) ht.le]
    field_simp at hibp ⊢
    nlinarith [hibp, h9j, hdi, hdj, mul_comm (x j) t]
  exact hsolve

/-- Diagonal fourth moment (`main.tex` lines 3510–3516): for `t > 0`,
`21 ∫ ξ_i⁴ (1+t s)^{-11/2} = J(t)/(1 + x_i t)²`. -/
theorem moment4_diag (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t) (i : Fin 7) :
    21 * ∫ ξ, (ξ : 𝔼 6) i ^ 4
        * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) ∂(sphereMeasure (𝔼 6))
      = jKer x t / (1 + x i * t) ^ 2 := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hdi : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
  have hibp := cube_ibp x i (F := fun s => (1 + t * s) ^ (-(9:ℝ)/2))
    (F' := fun s => -(9:ℝ)/2 * t * (1 + t * s) ^ (-(11:ℝ)/2))
    (hF9_contdiff ht hx hsum) (hF9_deriv ht hx hsum)
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      ((3 * (ξ : 𝔼 6) i ^ 2 - 9 * (ξ : 𝔼 6) i ^ 4)
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2))
        + 2 * (ξ : 𝔼 6) i ^ 4 * (x i - powerForm x 1 (ξ : 𝔼 6))
          * (-(9:ℝ)/2 * t * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2))
      = 3 * ((ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2))
        - 9 * (1 + t * x i) * ((ξ : 𝔼 6) i ^ 4
            * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)) := by
    intro ξ
    have hpos : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by
      have hs := (powerForm_sphere_bound hx hsum ξ).1
      nlinarith [mul_nonneg ht.le hs]
    have hab : (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)
        = (1 + t * powerForm x 1 (ξ : 𝔼 6)) * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) := by
      rw [show (-(9:ℝ)/2) = 1 + (-(11:ℝ)/2) by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [hab]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hibp
  have hcont4 : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 4
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)) := by
    have hcoordi : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i) :=
      (EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
    have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
      (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
    refine (hcoordi.pow 4).mul (Continuous.rpow_const (by fun_prop) ?_)
    intro ξ; left
    have hs := (powerForm_sphere_bound hx hsum ξ).1
    exact (by nlinarith [mul_nonneg ht.le hs] : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6)).ne'
  have hintA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)) σ :=
    integrable_sphere_of_continuous 6 _ (cont_coordSq_rpow hx hsum ht.le i _)
  have hintB0 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 4
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)) σ :=
    integrable_sphere_of_continuous 6 _ hcont4
  rw [integral_sub (hintA.const_mul _) (hintB0.const_mul _), integral_const_mul,
    integral_const_mul] at hibp
  have hL1 := iKer_moment2 hx hsum ht i
  have hM9 : (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ)
      = jKer x t / (1 + x i * t) / 7 := by
    rw [eq_div_iff (by norm_num : (7:ℝ) ≠ 0)]
    rw [show (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ) * 7
        = 7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ by ring]
    rw [hL1]
  rw [hM9] at hibp
  set M := ∫ ξ, (ξ : 𝔼 6) i ^ 4 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) ∂σ with hMdef
  have h9i : (0:ℝ) < 1 + t * x i := by nlinarith [mul_nonneg (hx i) ht.le]
  field_simp at hibp ⊢
  nlinarith [hibp, h9i, hdi, mul_comm (x i) t]

end HarmonicMap
