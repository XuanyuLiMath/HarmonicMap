module

public import HarmonicMap.Sphere.CurrentOperator
public import HarmonicMap.Defs.SixSphereMoments
public import HarmonicMap.Sphere.Isometry
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Analysis.IntegralCauchySchwarz
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Axis integrals on `S⁶` (`main.tex` II.B.5, lines 3336–3392)

Elementary facts about integrals of `x`-weighted coordinate powers over `S⁶` that feed the
inverse-moment estimates of II.B.5: the rotation (integration-by-parts) formula for the length
`φ(ξ) = (∑ xₖ ξₖ²)^{1/2}` and its derivatives, dominated convergence for the regularization
`c → 0⁺`, Bessel's inequality for an orthogonal family, and the scalar inequality behind (E.ID).
-/

open MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {d : ℕ}

/-- For a function differentiable at a point `ξ` of the unit sphere, the rotation derivative
`(ξ_i ∂_b - ξ_b ∂_i)` of its degree-0 extension equals the ambient directional derivative. -/
theorem angularDeriv_eq_of_hasFDerivAt {g : 𝔼 d → ℝ} {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) {g' : 𝔼 d →L[ℝ] ℝ} (hg : HasFDerivAt g g' ξ) (i b : Fin (d + 1)) :
    angularDeriv i b g ξ
      = ξ i * g' (EuclideanSpace.single b 1) - ξ b * g' (EuclideanSpace.single i 1) := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  -- the normalization `N = homExt id`
  have hNdiff : DifferentiableAt ℝ (homExt fun ζ : 𝔼 d => ζ) ξ :=
    ((contDiffOn_homExt_clm (ContinuousLinearMap.id ℝ (𝔼 d))).contDiffAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hξ0))).differentiableAt (by simp)
  have hNval : ∀ v : 𝔼 d, fderiv ℝ (homExt fun ζ : 𝔼 d => ζ) ξ v = v - ⟪ξ, v⟫ • ξ := by
    intro v
    have := conformalField_clm (ContinuousLinearMap.id ℝ (𝔼 d)) v hξ
    simpa [conformalField] using this
  have hNξ : (homExt fun ζ : 𝔼 d => ζ) ξ = ξ := by
    simp [homExt, hξn]
  -- chain rule: homExt g = g ∘ N
  have hcomp : HasFDerivAt (homExt g) (g'.comp (fderiv ℝ (homExt fun ζ : 𝔼 d => ζ) ξ)) ξ := by
    have h1 : HasFDerivAt (homExt fun ζ : 𝔼 d => ζ) (fderiv ℝ (homExt fun ζ : 𝔼 d => ζ) ξ) ξ :=
      hNdiff.hasFDerivAt
    have h2 : HasFDerivAt g g' ((homExt fun ζ : 𝔼 d => ζ) ξ) := by rw [hNξ]; exact hg
    exact h2.comp ξ h1
  have hfd : ∀ v : 𝔼 d, fderiv ℝ (homExt g) ξ v = g' v - ⟪ξ, v⟫ * g' ξ := by
    intro v
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, hNval v, map_sub, map_smul, smul_eq_mul]
  have hinner : ∀ a : Fin (d + 1), ⟪ξ, EuclideanSpace.single a (1 : ℝ)⟫ = ξ a := by
    intro a; rw [EuclideanSpace.inner_single_right]; simp
  simp only [angularDeriv, hfd, hinner]
  ring

/-- The projection of a basis vector. -/
private theorem proj_single (k b : Fin (d + 1)) :
    (EuclideanSpace.proj k : 𝔼 d →L[ℝ] ℝ) (EuclideanSpace.single b 1) = if k = b then 1 else 0 := by
  simp only [EuclideanSpace.coe_proj, EuclideanSpace.single, PiLp.single_apply]

/-- **Rotation formula**. For `x_i ≥ 0`, `i ≠ j`, `c > 0`, `g` smooth on `(0, ∞)` with derivative
`g'`, and `q(ξ) = ∑ x_k ξ_k²`: integrating the rotation `ξ_i ∂_j - ξ_j ∂_i` applied to `ξ_i ξ_j g(q
+ c)` to zero gives `∫ (ξ_i² - ξ_j²) g(q + c) = 2 (x_i - x_j) ∫ ξ_i² ξ_j² g'(q + c)`. -/
theorem integral_axis_rotation {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) {i j : Fin 7} (hij : i ≠ j)
    {g g' : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ioi 0)) (hg' : ∀ r, 0 < r → HasDerivAt g (g' r) r)
    {c : ℝ} (hc : 0 < c) :
    ∫ ξ, ((ξ : 𝔼 6) i ^ 2 - (ξ : 𝔼 6) j ^ 2) * g ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)
        ∂(sphereMeasure (𝔼 6))
      = 2 * (x i - x j) * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
          * g' ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) ∂(sphereMeasure (𝔼 6)) := by
  have hqpos : ∀ ζ : 𝔼 6, 0 < (∑ k, x k * ζ k ^ 2) + c := by
    intro ζ
    have : (0 : ℝ) ≤ ∑ k, x k * ζ k ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
    linarith
  -- `q` is smooth with the stated derivative
  have hqderiv : ∀ ζ : 𝔼 6, HasFDerivAt (fun ζ' : 𝔼 6 => ∑ k, x k * ζ' k ^ 2)
      (∑ k, (2 * x k * ζ k) • (EuclideanSpace.proj k : 𝔼 6 →L[ℝ] ℝ)) ζ := by
    intro ζ
    apply HasFDerivAt.fun_sum
    intro k _
    have h1 : HasFDerivAt (fun ζ' : 𝔼 6 => ζ' k) (EuclideanSpace.proj k : 𝔼 6 →L[ℝ] ℝ) ζ :=
      ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj k : 𝔼 6 →L[ℝ] ℝ)
    have h2 := (h1.pow 2).const_mul (x k)
    convert h2 using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    push_cast
    ring
  -- `G = g (q + c)` is smooth with directional derivatives `g'(q+c) · 2 x_b ξ_b`
  have hGderiv : ∀ ζ : 𝔼 6, HasFDerivAt (fun ζ' : 𝔼 6 => g ((∑ k, x k * ζ' k ^ 2) + c))
      ((g' ((∑ k, x k * ζ k ^ 2) + c)) •
        (∑ k, (2 * x k * ζ k) • (EuclideanSpace.proj k : 𝔼 6 →L[ℝ] ℝ))) ζ := by
    intro ζ
    exact (hg' _ (hqpos ζ)).comp_hasFDerivAt ζ ((hqderiv ζ).add_const c)
  -- directional-derivative value of `q`
  have hqapp : ∀ (ζ : 𝔼 6) (b : Fin 7),
      (∑ k, (2 * x k * ζ k) • (EuclideanSpace.proj k : 𝔼 6 →L[ℝ] ℝ))
        (EuclideanSpace.single b 1) = 2 * x b * ζ b := by
    intro ζ b
    rw [sum_apply]
    simp only [smul_apply, smul_eq_mul, proj_single, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ b]
    simp
  -- smoothness for the skew-symmetry lemma
  have hfF : ContDiffOn ℝ ∞ (homExt fun ζ : 𝔼 6 => ζ i * ζ j) ({0}ᶜ : Set (𝔼 6)) :=
    (contDiffOn_homExt_clm (EuclideanSpace.proj i : 𝔼 6 →L[ℝ] ℝ)).mul
      (contDiffOn_homExt_clm (EuclideanSpace.proj j : 𝔼 6 →L[ℝ] ℝ))
  have hgG : ContDiffOn ℝ ∞ (homExt fun ζ : 𝔼 6 => g ((∑ k, x k * ζ k ^ 2) + c))
      ({0}ᶜ : Set (𝔼 6)) := by
    refine contDiffOn_homExt_of_contDiffOn ?_
    have hinner_cd : ContDiff ℝ ∞ (fun ζ : 𝔼 6 => (∑ k, x k * ζ k ^ 2) + c) := by
      refine ContDiff.add ?_ contDiff_const
      refine ContDiff.sum fun k _ => ?_
      exact contDiff_const.mul (((EuclideanSpace.proj k : 𝔼 6 →L[ℝ] ℝ).contDiff).pow 2)
    exact (ContDiffOn.comp (t := Set.Ioi 0) hg hinner_cd.contDiffOn
      (fun ζ _ => hqpos ζ)).mono (Set.subset_univ _)
  -- skew-symmetry identity, with both integrands rewritten to clean forms
  have hskew := integral_mul_angularDeriv i j hfF hgG
  have e1 : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (fun ζ : 𝔼 6 => ζ i * ζ j) (ξ : 𝔼 6)
          * angularDeriv i j (fun ζ => g ((∑ k, x k * ζ k ^ 2) + c)) (ξ : 𝔼 6)
      = 2 * (x j - x i)
          * ((ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * g' ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c)) := by
    intro ξ
    change ((ξ : 𝔼 6) i * (ξ : 𝔼 6) j)
        * angularDeriv i j (fun ζ => g ((∑ k, x k * ζ k ^ 2) + c)) (ξ : 𝔼 6) = _
    rw [angularDeriv_eq_of_hasFDerivAt ξ.2 (hGderiv (ξ : 𝔼 6)) i j]
    simp only [smul_apply, smul_eq_mul, hqapp]
    ring
  have e2 : ∀ ξ : sphere (0 : 𝔼 6) 1,
      angularDeriv i j (fun ζ : 𝔼 6 => ζ i * ζ j) (ξ : 𝔼 6)
          * (fun ζ : 𝔼 6 => g ((∑ k, x k * ζ k ^ 2) + c)) (ξ : 𝔼 6)
      = ((ξ : 𝔼 6) i ^ 2 - (ξ : 𝔼 6) j ^ 2) * g ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) := by
    intro ξ
    have hF : HasFDerivAt (fun ζ' : 𝔼 6 => ζ' i * ζ' j)
        (((ξ : 𝔼 6) i) • (EuclideanSpace.proj j : 𝔼 6 →L[ℝ] ℝ)
          + ((ξ : 𝔼 6) j) • (EuclideanSpace.proj i : 𝔼 6 →L[ℝ] ℝ)) (ξ : 𝔼 6) :=
      (ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj i : 𝔼 6 →L[ℝ] ℝ)).mul
        (ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj j : 𝔼 6 →L[ℝ] ℝ))
    change angularDeriv i j (fun ζ : 𝔼 6 => ζ i * ζ j) (ξ : 𝔼 6)
        * g ((∑ k, x k * (ξ : 𝔼 6) k ^ 2) + c) = _
    rw [angularDeriv_eq_of_hasFDerivAt ξ.2 hF i j]
    simp only [add_apply, smul_apply, smul_eq_mul, proj_single, hij, Ne.symm hij,
      reduceIte]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e1),
    integral_congr_ae (Filter.Eventually.of_forall e2), integral_const_mul] at hskew
  linear_combination hskew

/-- **Dominated convergence for the regularization `c → 0⁺`** (DT). If `w · h(q + c)` is uniformly
bounded and `w` vanishes where `q = 0`, the regularized integrals converge to the integral with
`c = 0`. -/
theorem tendsto_integral_regularized {q w : sphere (0 : 𝔼 6) 1 → ℝ} (hq : Continuous q)
    (hq0 : ∀ ξ, 0 ≤ q ξ) (hw : Continuous w) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Ioi 0)) {M : ℝ}
    (hb : ∀ ξ c, 0 < c → |w ξ * h (q ξ + c)| ≤ M) (h0 : ∀ ξ, q ξ = 0 → w ξ = 0) :
    Filter.Tendsto (fun c => ∫ ξ, w ξ * h (q ξ + c) ∂(sphereMeasure (𝔼 6)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ ξ, w ξ * h (q ξ) ∂(sphereMeasure (𝔼 6)))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (F := fun c ξ => w ξ * h (q ξ + c)) (f := fun ξ => w ξ * h (q ξ)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have hcpos : (0 : ℝ) < c := hc
    have hcont : Continuous (fun ξ => h (q ξ + c)) := by
      refine hh.comp_continuous (hq.add continuous_const) fun ξ => ?_
      have : (0 : ℝ) < q ξ + c := by linarith [hq0 ξ]
      exact this
    exact (hw.mul hcont).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have hcpos : (0 : ℝ) < c := hc
    filter_upwards with ξ
    rw [Real.norm_eq_abs]; exact hb ξ c hcpos
  · exact integrable_const M
  · filter_upwards with ξ
    by_cases hξ : q ξ = 0
    · simp only [h0 ξ hξ, zero_mul]; exact tendsto_const_nhds
    · have hpos : 0 < q ξ := lt_of_le_of_ne (hq0 ξ) (Ne.symm hξ)
      have hcont : ContinuousAt h (q ξ) := hh.continuousAt (Ioi_mem_nhds hpos)
      have hinner : Filter.Tendsto (fun c => q ξ + c) (nhdsWithin 0 (Set.Ioi 0)) (nhds (q ξ)) := by
        have hc0 : Filter.Tendsto (fun c : ℝ => q ξ + c) (nhds 0) (nhds (q ξ)) := by
          have hid : Filter.Tendsto (fun c : ℝ => c) (nhds (0 : ℝ)) (nhds 0) := tendsto_id
          simpa using (tendsto_const_nhds (x := q ξ)).add hid
        exact hc0.mono_left nhdsWithin_le_nhds
      exact (hcont.tendsto.comp hinner).const_mul (w ξ)

/-- **(E.ID) scalar inequality**. The arithmetic behind the inverse-moment estimate: under the
constant conditions `c ≤ C`, `1 + η ≤ 18 s C`, `c η ≤ (C - c)(18 s C - 1 - η)` and the bounds
`X ≤ s c I`, `Y ≤ η F`, `Z² ≤ X Y`, one has `F + X + 2 Z + Y ≤ s C (I + 18 F)`. -/
theorem inverse_moment_scalar {s c C η I F X Y Z : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (_hη : 0 ≤ η)
    (hI : 0 ≤ I) (hF : 0 ≤ F) (h1 : c ≤ C) (h2 : 1 + η ≤ 18 * s * C)
    (h3 : c * η ≤ (C - c) * (18 * s * C - 1 - η)) (_hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hX : X ≤ s * c * I) (hY : Y ≤ η * F) (hZ : Z ^ 2 ≤ X * Y) :
    F + X + 2 * Z + Y ≤ s * C * (I + 18 * F) := by
  have ha0 : (0 : ℝ) ≤ s * I * (C - c) := mul_nonneg (mul_nonneg hs.le hI) (by linarith)
  have hb0 : (0 : ℝ) ≤ F * (18 * s * C - 1 - η) := mul_nonneg hF (by linarith)
  have hsIF : (0 : ℝ) ≤ s * I * F := mul_nonneg (mul_nonneg hs.le hI) hF
  have hscI : (0 : ℝ) ≤ s * c * I := mul_nonneg (mul_nonneg hs.le hc) hI
  have hXY : X * Y ≤ (s * c * I) * (η * F) := mul_le_mul hX hY hY0 hscI
  have key : Z ^ 2 ≤ (s * I * (C - c)) * (F * (18 * s * C - 1 - η)) := by
    have hprod := mul_le_mul_of_nonneg_left h3 hsIF
    nlinarith [hZ, hXY, hprod]
  have h2Z : 2 * Z ≤ s * I * (C - c) + F * (18 * s * C - 1 - η) := by
    have hsq : (2 * Z) ^ 2 ≤ (s * I * (C - c) + F * (18 * s * C - 1 - η)) ^ 2 := by
      nlinarith [key, sq_nonneg (s * I * (C - c) - F * (18 * s * C - 1 - η))]
    exact (abs_le_of_sq_le_sq' hsq (by linarith)).2
  nlinarith [hX, hY, h2Z]

/-- **Bessel's inequality** (DB). For an orthogonal family `(h i)` in `L²` with
`∫ (h i)² ≤ κ`, and any `w ∈ L²`, the sum of squared pairings is `≤ κ ∫ w²`. -/
theorem sum_sq_integral_le_of_orthogonal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [Fintype ι] {h : ι → α → ℝ} {w : α → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hh : ∀ i, MemLp (h i) 2 μ) (hw : MemLp w 2 μ)
    (hortho : ∀ i j, i ≠ j → ∫ a, h i a * h j a ∂μ = 0)
    (hnorm : ∀ i, ∫ a, h i a ^ 2 ∂μ ≤ κ) :
    ∑ i, (∫ a, h i a * w a ∂μ) ^ 2 ≤ κ * ∫ a, w a ^ 2 ∂μ := by
  classical
  set Iw : ℝ := ∫ a, w a ^ 2 ∂μ with hIw
  -- `φ = ∑ (∫ h_i w) h_i`
  set φ : α → ℝ := fun a => ∑ i, (∫ b, h i b * w b ∂μ) * h i a with hφ
  have hmul : ∀ i, Integrable (fun a => h i a * w a) μ := fun i => (hh i).integrable_mul hw
  have hhh : ∀ i j, Integrable (fun a => h i a * h j a) μ := fun i j => (hh i).integrable_mul (hh j)
  have hhiφ_int : ∀ i, Integrable (fun a => h i a * φ a) μ := by
    intro i
    have e : (fun a => h i a * φ a)
        = fun a => ∑ j, (∫ b, h j b * w b ∂μ) * (h i a * h j a) := by
      funext a; rw [hφ]; simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [e]; exact integrable_finsetSum _ (fun j _ => (hhh i j).const_mul _)
  have hφ2_int : Integrable (fun a => φ a ^ 2) μ := by
    have e : (fun a => φ a ^ 2) = fun a => ∑ i, (∫ b, h i b * w b ∂μ) * (h i a * φ a) := by
      funext a; rw [sq]; nth_rewrite 1 [hφ]
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    rw [e]; exact integrable_finsetSum _ (fun i _ => (hhiφ_int i).const_mul _)
  have hφw_int : Integrable (fun a => φ a * w a) μ := by
    have e : (fun a => φ a * w a) = fun a => ∑ i, (∫ b, h i b * w b ∂μ) * (h i a * w a) := by
      funext a; rw [hφ]; simp only [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    rw [e]; exact integrable_finsetSum _ (fun i _ => (hmul i).const_mul _)
  -- `∫ φ w = ∑ (∫ h_i w)²`
  have hintφw : ∫ a, φ a * w a ∂μ = ∑ i, (∫ a, h i a * w a ∂μ) ^ 2 := by
    have e : (fun a => φ a * w a) = fun a => ∑ i, (∫ b, h i b * w b ∂μ) * (h i a * w a) := by
      funext a; rw [hφ]; simp only [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    rw [e, integral_finsetSum _ (fun i _ => (hmul i).const_mul _)]
    apply Finset.sum_congr rfl; intro i _
    rw [integral_const_mul, pow_two]
  -- `∫ h_i φ = (∫ h_i w) ∫ h_i²`
  have hhiφ : ∀ i, ∫ a, h i a * φ a ∂μ = (∫ a, h i a * w a ∂μ) * ∫ a, h i a ^ 2 ∂μ := by
    intro i
    have e : (fun a => h i a * φ a)
        = fun a => ∑ j, (∫ b, h j b * w b ∂μ) * (h i a * h j a) := by
      funext a; rw [hφ]; simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [e, integral_finsetSum _ (fun j _ => (hhh i j).const_mul _)]
    rw [Finset.sum_eq_single i]
    · rw [integral_const_mul]; congr 1; apply integral_congr_ae
      filter_upwards with a; rw [pow_two]
    · intro j _ hji; rw [integral_const_mul, hortho i j (Ne.symm hji), mul_zero]
    · intro h0; exact absurd (Finset.mem_univ i) h0
  -- `∫ φ² = ∑ (∫ h_i w)² ∫ h_i²`
  have hintφ2 : ∫ a, φ a ^ 2 ∂μ = ∑ i, (∫ a, h i a * w a ∂μ) ^ 2 * ∫ a, h i a ^ 2 ∂μ := by
    have e : (fun a => φ a ^ 2) = fun a => ∑ i, (∫ b, h i b * w b ∂μ) * (h i a * φ a) := by
      funext a; rw [sq]; nth_rewrite 1 [hφ]
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    rw [e, integral_finsetSum _ (fun i _ => (hhiφ_int i).const_mul _)]
    apply Finset.sum_congr rfl; intro i _
    rw [integral_const_mul, hhiφ i, ← mul_assoc, ← pow_two]
  -- `∫ φ² ≤ κ ∑ (∫ h_i w)²`
  have hφ2_le : ∫ a, φ a ^ 2 ∂μ ≤ κ * ∑ i, (∫ a, h i a * w a ∂μ) ^ 2 := by
    rw [hintφ2, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [mul_comm κ]
    exact mul_le_mul_of_nonneg_left (hnorm i) (sq_nonneg _)
  have hSnn : 0 ≤ ∑ i, (∫ a, h i a * w a ∂μ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hIwnn : 0 ≤ Iw := integral_nonneg fun a => sq_nonneg _
  have hCS : (∑ i, (∫ a, h i a * w a ∂μ) ^ 2) ^ 2
      ≤ (κ * ∑ i, (∫ a, h i a * w a ∂μ) ^ 2) * Iw := by
    have h1 : (∫ a, φ a * w a ∂μ) ^ 2 ≤ (∫ a, φ a ^ 2 ∂μ) * ∫ a, w a ^ 2 ∂μ :=
      sq_integral_le_of_sq_le hφw_int hφ2_int hw.integrable_sq
        (fun a => sq_nonneg _) (fun a => sq_nonneg _) (fun a => le_of_eq (by ring))
    rw [hintφw, ← hIw] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hφ2_le hIwnn)
  rcases hSnn.eq_or_lt with hS0 | hSpos
  · rw [← hS0]; exact mul_nonneg hκ hIwnn
  · refine le_of_mul_le_mul_right ?_ hSpos
    nlinarith [hCS]

/-- **A.e. the length is nonzero**. If the largest eigenvalue is positive, the length
`φ(ξ) = (∑ xₖ ξₖ²)^{1/2}` is almost everywhere nonzero. -/
theorem ae_firstLength_ne_zero {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : 0 < x 0) :
    ∀ᵐ ξ : sphere (0 : 𝔼 6) 1 ∂(sphereMeasure (𝔼 6)), firstLength x (ξ : 𝔼 6) ≠ 0 := by
  filter_upwards [ae_coord_ne_zero (d := 6) 0] with ξ hξ
  rw [firstLength]
  intro h
  rw [Real.sqrt_eq_zero'] at h
  have hpos : 0 < ∑ k, x k * (ξ : 𝔼 6) k ^ 2 := by
    refine Finset.sum_pos' (fun k _ => mul_nonneg (hx k) (sq_nonneg _)) ⟨0, Finset.mem_univ 0, ?_⟩
    exact mul_pos hx0 ((sq_nonneg _).lt_of_ne (Ne.symm (pow_ne_zero 2 hξ)))
  linarith

end HarmonicMap
