module

public import HarmonicMap.Model.RadialProjection
public import HarmonicMap.LinearAlgebra.Isometry
public import HarmonicMap.Calculus.GradInner
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The radial isometric embedding is a stable harmonic map

`main.tex` smooth converse of `th:main` (2) (`lem:model` and `pr:link`, lines 273–284), for the map
`N(x) = L (x / |x|)` on `ℝ⁷ \ {0}` with `L : ℝ⁷ → ℝ^{k+1}` a linear isometric embedding
(`O : Matrix (Fin (k+1)) (Fin 7) ℝ` with `Oᵀ O = 1`), `k ≥ 7`.

The map is smooth off `0`, sphere-valued, degree-0 homogeneous and harmonic, exactly as in the
square case `isStableTangentMap_linearIsometryEquiv_normalize`. For stability an admissible test
field `Ψ` (with `Ψ · N = 0`) is split as `Ψ = L X + Y` where `X = L* Ψ` and `Y ⟂ range L`. Then
`|∇Ψ|² = |∇X|² + |∇Y|²`, `|Ψ|² = |X|² + |Y|²` and `x · X = 0`, so the `X` part is the square case
(nonnegative by `secondVariation_normalize_nonneg`), and the `Y` part is nonnegative by the radial
Hardy inequality `integral_radialPart_nonneg` together with `|∇Y|² ≥ |∂_r Y|²` and
`hShift 6 - 6 = 1/4 ≥ 0`.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `|∇(L ∘ f)|² = |∇f|²` for a linear isometric embedding `L` of the target, at a point of
differentiability. -/
private theorem gradNormSq_linearIsometry_comp {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (L : F →ₗᵢ[ℝ] G) {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    gradNormSq (fun y => L (f y)) x = gradNormSq f x := by
  have hc : HasFDerivAt (fun y => L (f y)) (L.toContinuousLinearMap.comp (fderiv ℝ f x)) x := by
    have h := L.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt
    simpa only [Function.comp_def, LinearIsometry.coe_toContinuousLinearMap] using h
  simp only [gradNormSq, hc.fderiv, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]

/-- A function continuous off `0` and vanishing outside a compact set avoiding `0` is integrable. -/
private theorem integrable_of_continuousOn_compl_zero {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {f : E → ℝ} {K : Set E}
    (hK : IsCompact K) (h0 : (0 : E) ∉ K) (hf : ContinuousOn f {0}ᶜ) (hz : ∀ x ∉ K, f x = 0) :
    Integrable f (volume : Measure E) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · have hev : f =ᶠ[nhds (0 : E)] fun _ => 0 :=
        Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds h0) fun y hy => hz y hy
      exact continuousAt_const.congr hev.symm
    · exact hf.continuousAt (isOpen_compl_singleton.mem_nhds hx)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hz)

/-- `x ↦ L (x / |x|)` is a smooth stable harmonic map `ℝ⁷ \ {0} → Sᵏ`, homogeneous of degree zero,
for every linear isometric embedding `L : ℝ⁷ → ℝ^{k+1}`. -/
private theorem isStableTangentMap_linearIsometry_normalize {k : ℕ}
    (L : EuclideanSpace ℝ (Fin 7) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :
    IsStableTangentMap 7 k (fun x => L (‖x‖⁻¹ • x)) := by
  have hN : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 7) => ‖x‖⁻¹ • x) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (g := fun y => y) contDiff_id.contDiffOn
  refine { contDiffOn := L.contDiff.comp_contDiffOn hN
           mapsTo_sphere := fun x hx => ?_
           homogeneous := fun c hc x => ?_
           harmonic := fun x hx => ?_
           stable := fun Ψ hΨ => ?_ }
  · rw [mem_sphere_zero_iff_norm, L.norm_map]
    exact norm_smul_inv_norm (𝕜 := ℝ) hx
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, _root_.mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hc.ne', mul_one]
  · -- `L` commutes with `Δ` and preserves `|∇·|²`.
    have hC : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 7) => ‖x‖⁻¹ • x) x :=
      (hN.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by norm_cast)
    have hdiffnrm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) x :=
      (hN.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hx)
    have h2 := hC.laplacian_CLM_comp_left (l := L.toContinuousLinearMap)
    change Laplacian.laplacian (fun y => L (‖y‖⁻¹ • y)) x = _ at h2
    rw [h2, gradNormSq_linearIsometry_comp L hdiffnrm]
    simpa [map_add, map_smul, LinearIsometry.coe_toContinuousLinearMap, Function.comp_def] using
      congrArg L (isHarmonicMapOn_normalize x hx)
  · -- Stability.  Split `Ψ = L X + Y` with `X = L* Ψ` and `Y ⟂ range L`.
    obtain ⟨hs, hc, h0, hperp⟩ := hΨ
    set Lc : EuclideanSpace ℝ (Fin 7) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      L.toContinuousLinearMap with hLc
    set Ladj : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
      Lc.adjoint with hLadj
    have hadjR : ∀ (a : EuclideanSpace ℝ (Fin 7)) (w : EuclideanSpace ℝ (Fin (k + 1))),
        (⟪a, Ladj w⟫) = ⟪L a, w⟫ := fun a w => by
      rw [hLadj, ContinuousLinearMap.adjoint_inner_right, hLc,
        LinearIsometry.coe_toContinuousLinearMap]
    -- The components `X : ℝ⁷ → ℝ⁷` and `Y : ℝ⁷ → ℝ^{k+1}`.
    have hXs : ContDiff ℝ ∞ (fun x => Ladj (Ψ x)) := Ladj.contDiff.comp hs
    set X : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7) :=
      fun x => Ladj (Ψ x) with hXdef
    have hYs : ContDiff ℝ ∞ (fun x => Ψ x - L (X x)) := hs.sub (L.contDiff.comp hXs)
    set Y : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)) :=
      fun x => Ψ x - L (X x) with hYdef
    have hXdiff : ∀ x, DifferentiableAt ℝ X x := fun x =>
      (hXs.differentiable (by simp)).differentiableAt
    have hYdiff : ∀ x, DifferentiableAt ℝ Y x := fun x =>
      (hYs.differentiable (by simp)).differentiableAt
    -- Adjoint identities.
    have hadjX : ∀ (a : EuclideanSpace ℝ (Fin 7)) (x : EuclideanSpace ℝ (Fin 7)),
        (⟪a, X x⟫) = ⟪L a, Ψ x⟫ := fun a x => hadjR a (Ψ x)
    have hperp' : ∀ x, (⟪L (‖x‖⁻¹ • x), Ψ x⟫) = 0 := hperp
    have hXtan : ∀ x, (⟪(‖x‖⁻¹ • x), X x⟫) = 0 := fun x => by rw [hadjX]; exact hperp' x
    -- `Y` is orthogonal to the range of `L`.
    have hYperp : ∀ (a : EuclideanSpace ℝ (Fin 7)) (x : EuclideanSpace ℝ (Fin 7)),
        (⟪L a, Y x⟫) = 0 := fun a x => by
      have hYx : Y x = Ψ x - L (X x) := rfl
      rw [hYx, inner_sub_right, L.inner_map_map, hadjX a x, sub_self]
    have hYderivperp : ∀ (x a v : EuclideanSpace ℝ (Fin 7)),
        (⟪(L a : EuclideanSpace ℝ (Fin (k + 1))), fderiv ℝ Y x v⟫) = 0 := by
      intro x a v
      have key := fderiv_inner_apply (𝕜 := ℝ) (differentiableAt_const (L a)) (hYdiff x) v
      rw [show (fun t : EuclideanSpace ℝ (Fin 7) =>
          (⟪(fun _ : EuclideanSpace ℝ (Fin 7) => (L a : EuclideanSpace ℝ (Fin (k + 1)))) t,
            Y t⟫)) = fun _ => (0 : ℝ) from funext fun t => hYperp a t] at key
      simp only [fderiv_const_apply, zero_apply, inner_zero_left, add_zero] at key
      exact key.symm
    -- `Ψ = L X + Y` and the resulting splittings.
    have hsplit : Ψ = (fun y => L (X y)) + Y := by
      funext x
      have hYx : Y x = Ψ x - L (X x) := rfl
      simp only [Pi.add_apply, hYx]
      abel
    have hdecomp : ∀ x, gradNormSq Ψ x = gradNormSq X x + gradNormSq Y x := by
      intro x
      have hfLX : HasFDerivAt (fun y => L (X y))
          (L.toContinuousLinearMap.comp (fderiv ℝ X x)) x := by
        have h := L.toContinuousLinearMap.hasFDerivAt.comp x (hXdiff x).hasFDerivAt
        simpa only [Function.comp_def, LinearIsometry.coe_toContinuousLinearMap] using h
      have hcross : gradInner (fun y => L (X y)) Y x = 0 := by
        rw [gradInner]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hfLX.fderiv, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
        exact hYderivperp x (fderiv ℝ X x (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 7)) i))
          (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 7)) i)
      have hgLX : gradNormSq (fun y => L (X y)) x = gradNormSq X x :=
        gradNormSq_linearIsometry_comp L (hXdiff x)
      have hadd := gradNormSq_add (fun y => L (X y)) Y x
        ((L.contDiff.comp hXs).differentiable (by simp)).differentiableAt (hYdiff x)
      rw [hcross, mul_zero, add_zero, hgLX] at hadd
      rwa [show (fun y => L (X y)) + Y = Ψ from hsplit.symm] at hadd
    have hnormΨ : ∀ x, ‖Ψ x‖ ^ 2 = ‖X x‖ ^ 2 + ‖Y x‖ ^ 2 := fun x => by
      have hsp : Ψ x = L (X x) + Y x := by
        have hYx : Y x = Ψ x - L (X x) := rfl
        rw [hYx]; abel
      rw [hsp, norm_add_sq_real, hYperp (X x) x, L.norm_map]; ring
    have hgradNpt : ∀ x : EuclideanSpace ℝ (Fin 7), x ≠ 0 →
        gradNormSq (fun z => L (‖z‖⁻¹ • z)) x = gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) =>
          ‖y‖⁻¹ • y) x := fun x hx =>
      gradNormSq_linearIsometry_comp L
        ((hN.differentiableOn (by simp)).differentiableAt
          (isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hx)))
    -- Support facts.
    have hsuppX : Function.support X ⊆ Function.support Ψ := fun x hx => by
      rw [Function.mem_support] at hx ⊢
      intro hΨ0
      exact hx (by change Ladj (Ψ x) = 0; rw [hΨ0, map_zero])
    have hsuppY : Function.support Y ⊆ Function.support Ψ := fun x hx => by
      rw [Function.mem_support] at hx ⊢
      intro hΨ0
      have hXx0 : X x = 0 := by change Ladj (Ψ x) = 0; rw [hΨ0, map_zero]
      exact hx (by change Ψ x - L (X x) = 0; rw [hΨ0, hXx0, map_zero, sub_zero])
    have htsX : tsupport X ⊆ tsupport Ψ := closure_mono hsuppX
    have htsY : tsupport Y ⊆ tsupport Ψ := closure_mono hsuppY
    have hX0' : ∀ x ∉ tsupport Ψ, X x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (htsX h))
    have hdX0' : ∀ x ∉ tsupport Ψ, fderiv ℝ X x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (htsX (tsupport_fderiv_subset ℝ h)))
    have hY0' : ∀ x ∉ tsupport Ψ, Y x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (htsY h))
    have hdY0' : ∀ x ∉ tsupport Ψ, fderiv ℝ Y x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (htsY (tsupport_fderiv_subset ℝ h)))
    -- Compact supports and admissibility of `X`.
    have hXc : HasCompactSupport X := hc.mono hsuppX
    have hYc : HasCompactSupport Y := hc.mono hsuppY
    have hXadm : IsAdmissibleVariation (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) X :=
      ⟨hXs, hXc, fun h => h0 (htsX h), hXtan⟩
    -- Continuities for integrability.
    have hd1Y : Continuous (fderiv ℝ Y) := hYs.continuous_fderiv (by simp)
    have hn : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 7) => ‖x‖⁻¹) {0}ᶜ :=
      continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.mpr hx
    have hn2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 7) => (‖x‖ ^ 2)⁻¹) {0}ᶜ :=
      (continuous_norm.pow 2).continuousOn.inv₀ fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    have cnrm : ContinuousOn (gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y)) {0}ᶜ :=
      (contDiffOn_gradNormSq hN isOpen_compl_singleton).continuousOn
    have cGX : ContinuousOn (gradNormSq X) {0}ᶜ :=
      (contDiffOn_gradNormSq (contDiffOn_univ.mpr hXs) isOpen_univ).continuousOn.mono
        (subset_univ _)
    have cGY : ContinuousOn (gradNormSq Y) {0}ᶜ :=
      (contDiffOn_gradNormSq (contDiffOn_univ.mpr hYs) isOpen_univ).continuousOn.mono
        (subset_univ _)
    have cnormX : ContinuousOn (fun x => ‖X x‖ ^ 2) {0}ᶜ := (hXs.continuous.norm.pow 2).continuousOn
    have cnormY : ContinuousOn (fun x => ‖Y x‖ ^ 2) {0}ᶜ := (hYs.continuous.norm.pow 2).continuousOn
    have cRY : ContinuousOn (fun x => ‖fderiv ℝ Y x (‖x‖⁻¹ • x)‖ ^ 2) {0}ᶜ :=
      ((hd1Y.continuousOn.clm_apply (hn.smul continuousOn_id)).norm).pow 2
    -- Integrabilities.
    have iX : Integrable (fun x => gradNormSq X x
        - gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) x * ‖X x‖ ^ 2) :=
      integrable_of_continuousOn_compl_zero hc h0 (cGX.sub (cnrm.mul cnormX))
        (fun x hx => by simp [hX0' x hx, hdX0' x hx, gradNormSq])
    have iY : Integrable (fun x => gradNormSq Y x
        - gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) x * ‖Y x‖ ^ 2) :=
      integrable_of_continuousOn_compl_zero hc h0 (cGY.sub (cnrm.mul cnormY))
        (fun x hx => by simp [hY0' x hx, hdY0' x hx, gradNormSq])
    have iR : Integrable (fun x => ‖fderiv ℝ Y x (‖x‖⁻¹ • x)‖ ^ 2
        - hShift 6 * (‖x‖ ^ 2)⁻¹ * ‖Y x‖ ^ 2) :=
      integrable_of_continuousOn_compl_zero hc h0
        (cRY.sub ((continuousOn_const.mul hn2).mul cnormY))
        (fun x hx => by simp [hY0' x hx, hdY0' x hx])
    -- Nonnegativity of the two parts.
    have hX0nn : 0 ≤ ∫ x, (gradNormSq X x
        - gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) x * ‖X x‖ ^ 2) := by
      have h := secondVariation_normalize_nonneg (d := 6) (by norm_num) hXadm
      rwa [secondVariation] at h
    have hR0nn : 0 ≤ ∫ x, (‖fderiv ℝ Y x (‖x‖⁻¹ • x)‖ ^ 2
        - hShift 6 * (‖x‖ ^ 2)⁻¹ * ‖Y x‖ ^ 2) :=
      integral_radialPart_nonneg (d := 6) (by norm_num) hYs hYc iR
    -- Pointwise comparison of the `Y` part with the radial Hardy integrand.
    have hRYpt : ∀ x : EuclideanSpace ℝ (Fin 7), x ≠ 0 →
        ‖fderiv ℝ Y x (‖x‖⁻¹ • x)‖ ^ 2 - hShift 6 * (‖x‖ ^ 2)⁻¹ * ‖Y x‖ ^ 2
        ≤ gradNormSq Y x - gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) x
            * ‖Y x‖ ^ 2 := fun x hx => by
      have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
      have hξmem : (‖x‖⁻¹ • x) ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 := by
        rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (𝕜 := ℝ) hx
      have hxrξ : x = ‖x‖ • (‖x‖⁻¹ • x) := by
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have hsp := gradNormSq_smul_sphere_eq (Ψ := Y) (hYs.differentiable (by simp)) hr hξmem
      rw [← hxrξ] at hsp
      have hgNN : 0 ≤ gradNormSq (homExt fun ζ => Y (‖x‖ • ζ)) (‖x‖⁻¹ • x) := by
        rw [gradNormSq]; positivity
      have hang : 0 ≤ (‖x‖ ^ 2)⁻¹ * gradNormSq (homExt fun ζ => Y (‖x‖ • ζ)) (‖x‖⁻¹ • x) :=
        mul_nonneg (by positivity) hgNN
      have hgn : gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) x
          = (6 : ℝ) * (‖x‖ ^ 2)⁻¹ := by
        have h := gradNormSq_normalize (d := 6) hx; simpa using h
      have hsh : hShift 6 = (25 : ℝ) / 4 := by rw [hShift]; norm_num
      have hB : 0 ≤ (‖x‖ ^ 2)⁻¹ * ‖Y x‖ ^ 2 := by positivity
      rw [hgn, hsp, hsh]
      nlinarith [hang, hB]
    -- Assemble.
    have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 7))),
        x ≠ (0 : EuclideanSpace ℝ (Fin 7)) := by
      rw [ae_iff]
      simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using
        measure_singleton (0 : EuclideanSpace ℝ (Fin 7))
    have hNXY : (fun x => gradNormSq Ψ x
          - gradNormSq (fun z => L (‖z‖⁻¹ • z)) x * ‖Ψ x‖ ^ 2)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 7)))]
        fun x => (gradNormSq X x
            - gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) x * ‖X x‖ ^ 2)
          + (gradNormSq Y x
            - gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) x * ‖Y x‖ ^ 2) :=
      hae.mono fun x hx => by
        simp only
        rw [hgradNpt x hx, hdecomp x, hnormΨ x]; ring
    have hRY : (fun x => ‖fderiv ℝ Y x (‖x‖⁻¹ • x)‖ ^ 2 - hShift 6 * (‖x‖ ^ 2)⁻¹ * ‖Y x‖ ^ 2)
        ≤ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 7)))]
        fun x => gradNormSq Y x
          - gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) x * ‖Y x‖ ^ 2 :=
      hae.mono fun x hx => hRYpt x hx
    have hYnn : 0 ≤ ∫ x, (gradNormSq Y x
        - gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) x * ‖Y x‖ ^ 2) :=
      le_trans hR0nn (integral_mono_ae iR iY hRY)
    have heq : secondVariation (fun x => L (‖x‖⁻¹ • x)) Ψ
        = (∫ x, (gradNormSq X x
            - gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) x * ‖X x‖ ^ 2))
          + (∫ x, (gradNormSq Y x
            - gradNormSq (fun y : EuclideanSpace ℝ (Fin 7) => ‖y‖⁻¹ • y) x * ‖Y x‖ ^ 2)) := by
      rw [show secondVariation (fun x => L (‖x‖⁻¹ • x)) Ψ
          = ∫ x, (gradNormSq Ψ x - gradNormSq (fun z => L (‖z‖⁻¹ • z)) x * ‖Ψ x‖ ^ 2) from rfl,
        integral_congr_ae hNXY, integral_add iX iY]
    rw [heq]
    linarith [hX0nn, hYnn]

-- `hk` is not used: the embedding is stable for every `k`. The statement is frozen with `7 ≤ k`.
set_option linter.unusedVariables false in
/-- **The hypotheses of `main_n7_high` are satisfiable** (smooth converse of `th:main` (2)). For
`k ≥ 7` and an isometric embedding `O : ℝ⁷ → ℝ^{k+1}`, the map `x ↦ O (x / |x|)` is a stable tangent
map and is nonconstant. -/
theorem isStableTangentMap_radialIsometry (k : ℕ) (hk : 7 ≤ k)
    (O : Matrix (Fin (k + 1)) (Fin 7) ℝ) (hO : Oᵀ * O = 1) :
    IsStableTangentMap 7 k (fun x => Matrix.toEuclideanLin O (‖x‖⁻¹ • x)) ∧
      ∃ x y : EuclideanSpace ℝ (Fin 7), x ≠ 0 ∧ y ≠ 0 ∧
        Matrix.toEuclideanLin O (‖x‖⁻¹ • x) ≠ Matrix.toEuclideanLin O (‖y‖⁻¹ • y) := by
  -- `O` is a linear isometric embedding `L`.
  set L : EuclideanSpace ℝ (Fin 7) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    (Matrix.toEuclideanLin O).isometryOfInner
      (inner_toEuclideanLin_of_transpose_mul_self O hO) with hLdef
  have hLeq : ∀ v, L v = Matrix.toEuclideanLin O v := fun v => rfl
  refine ⟨isStableTangentMap_linearIsometry_normalize L,
    EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1, by simp, by simp, fun h => ?_⟩
  -- Antipodal points have antipodal images under the injective `L`.
  simp only [← hLeq] at h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 7) => v 0) (L.injective h)
  simp at h1
  linarith

end HarmonicMap
