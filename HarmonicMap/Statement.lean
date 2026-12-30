module

public import HarmonicMap.Defs.TangentMap
public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.RadialTest
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Calculus.Harmonic
public import HarmonicMap.Analysis.RadialHardy
public import HarmonicMap.Link.RadialTest
public import HarmonicMap.Link.Separation
public import HarmonicMap.Link.JacobiForm
public import HarmonicMap.Link.EqAll
public import HarmonicMap.Link.Defect
public import HarmonicMap.Link.LowFour
public import HarmonicMap.Link.FiveSphere
public import HarmonicMap.Link.Rigidity
public import HarmonicMap.LinearAlgebra.Isometry
public import HarmonicMap.Model.RadialIsometry
public import HarmonicMap.Model.RadialProjection
public import HarmonicMap.SixSphere.Comparison
public import HarmonicMap.SixSphere.EightColumns
public import HarmonicMap.SixSphere.Exclusion
public import HarmonicMap.SixSphere.FirstReduction
public import HarmonicMap.SixSphere.InitialBounds
public import HarmonicMap.SixSphere.LastTests
public import HarmonicMap.SixSphere.SelfClassification
public import HarmonicMap.SixSphere.SevenColumns
public import HarmonicMap.SixSphere.StressTest
public import HarmonicMap.Sphere.Defect
public import HarmonicMap.Sphere.Measure

/-!
# Headline statements

Smooth version of `th:main` (`main.tex` lines 95–109; scope in `CLAUDE.md`), cases `n = 4`,
`k = 3` (`main_n4`), `n = 5`, `k = 4` (`main_n5`), `n = 6`, `k = 5` (`main_n6`), `n = 7`, `k ≥ 7`
(`main_n7_high`) and `n = 7`, `k = 6` (`main_n7_self`), the two cases with `n = 7` together
(`main_n7`), and the intermediate statements:

* `link_of_homogeneous`: the smooth half of `pr:link` (`main.tex` lines 232–271), for every `d`;
* `link_classification_d3`: `pr:low` for `d = k = 3` (`main.tex` lines 404–410);
* `link_classification_d4`: `pr:low` for `d = k = 4` (`main.tex` lines 404–435);
* `link_classification_d5`: `pr:five`, `d = k = 5` (`main.tex` lines 438–831);
* `link_classification_d6_high`: `pr:high`, `d = 6`, `k ≥ 7` (`main.tex` lines 833–2619);
* `link_classification_d6_self`: `pr:self`, `d = k = 6` (`main.tex` lines 4181–21925).

`radial_projection_satisfies_hypotheses` and, for `n = 7`, `k ≥ 7`,
`radial_isometry_satisfies_hypotheses` say that the maps `x ↦ A (x / |x|)` satisfy the hypotheses of
the headlines, so these are not vacuous.

All proofs are written in full and use only proved lemmas from the imported files: `#print axioms`
reports only `propext`, `Classical.choice` and `Quot.sound`. The proof of
`link_classification_d6_high`, from which `main_n7_high` follows, uses one lemma for each chapter of
Part II of `main.tex`; they are in `HarmonicMap/SixSphere/`. The proof of
`link_classification_d6_self` is `isometry_of_stable_self` in `SixSphere/SelfClassification.lean`;
it uses the files `SixSphere/Self*.lean` for Part III. Definitions are in `HarmonicMap/Defs/`.
-/

open Metric Matrix MeasureTheory
open scoped ContDiff ENNReal

@[expose] public section

namespace HarmonicMap

/-- Arithmetic core of the stability step: a single Hardy test field (parameters `c > h`, with
`a < c·b`, `b > 0`) turns stability `0 ≤ M (a·N + b·Q)` into the bound `0 ≤ Q + c·N`. -/
private lemma link_of_homogeneous_perTest {M a b N Q c : ℝ} (hM : 0 < M) (hb : 0 < b)
    (hN : 0 ≤ N) (hab : a < c * b) (hstab : 0 ≤ M * (a * N + b * Q)) : 0 ≤ Q + c * N := by
  have h1 : 0 ≤ a * N + b * Q := nonneg_of_mul_nonneg_right hstab hM
  nlinarith [h1, hb, hN, mul_nonneg (show (0 : ℝ) ≤ c * b - a by linarith) hN]

/-- Passing to the limit `c ↓ h`: if `0 ≤ Q + c·N` for every `c > h` (and `N ≥ 0`), then the
bound persists at `c = h`. -/
private lemma link_of_homogeneous_limit {Q N h : ℝ} (hN : 0 ≤ N)
    (key : ∀ c, h < c → 0 ≤ Q + c * N) : 0 ≤ Q + h * N := by
  by_contra hcon
  rw [not_le] at hcon
  have hN1 : (0 : ℝ) < N + 1 := by linarith
  set ε : ℝ := -(Q + h * N) / (N + 1) with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; exact div_pos (by linarith) hN1
  have hck := key (h + ε) (by linarith)
  have hkey : ε * (N + 1) = -(Q + h * N) := by rw [hεdef]; exact div_mul_cancel₀ _ hN1.ne'
  nlinarith [hck, hkey, hεpos]

/-- **Smooth half of `pr:link`.** The restriction to `S^d` of a smooth stable degree-0
homogeneous harmonic map `U : ℝ^{d+1} \ {0} → S^k` satisfies `eq:link`: it is a smooth harmonic
link with `H(W) ≥ 0` for every smooth `W` along `U|_{S^d}` perpendicular to it. -/
theorem link_of_homogeneous (d k : ℕ)
    (U : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hU : IsStableTangentMap (d + 1) k U) :
    IsStableLink d k U := by
  -- `homExt U` agrees with the smooth homogeneous `U` off the origin, hence is smooth there.
  have hsmoothU : ContDiffOn ℝ ∞ (homExt U)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    hU.contDiffOn.congr (fun x hx => homExt_eqOn_of_homogeneous hU.homogeneous hx)
  -- The unit sphere avoids the origin.
  have hsub : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ⊆
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro ξ hξ
    rw [mem_sphere_zero_iff_norm] at hξ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    rw [norm_zero] at hξ
    exact zero_ne_one hξ
  refine
    { toIsSmoothLink :=
        { contDiffOn := hsmoothU
          mapsTo_sphere := fun ξ hξ => hU.mapsTo_sphere ξ (hsub hξ) }
      harmonic :=
        isHarmonicMapOn_congr_of_eqOn_isOpen
          (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
          (homExt_eqOn_of_homogeneous hU.homogeneous) hsub
          (fun x hx => hU.harmonic x (hsub hx))
      stable := ?_ }
  -- Stability.  Separate variables with the Hardy test field, then let `c ↓ hShift d`.
  intro W hW
  have hsmoothW : ContDiffOn ℝ ∞ (homExt W)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := hW.1
  rw [shiftedJacobiForm_hShift_eq (hShift d) hsmoothU hsmoothW]
  have hN0 : 0 ≤ ∫ ξ, ‖W ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_nonneg (fun ξ => by positivity)
  refine link_of_homogeneous_limit hN0 ?_
  intro c hc
  obtain ⟨η, hηsmooth, hηc, hη0, hbpos, hab⟩ := exists_radialHardy_sharp d hc
  have hadm : IsAdmissibleVariation U (sepTestField η W) :=
    sepTestField_isAdmissibleVariation hU.homogeneous hW hηsmooth hηc hη0
  have hstab := hU.stable _ hadm
  rw [secondVariation_sepTestField_eq hU.toIsSmoothTangentMap hW hηsmooth hηc hη0] at hstab
  have hM : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere.real Set.univ := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_def]
    have hpos : (0 : ℝ≥0∞) < volume (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
      measure_ball_pos _ _ one_pos
    exact mul_pos (by positivity) (ENNReal.toReal_pos hpos.ne' measure_ball_ne_top)
  exact link_of_homogeneous_perTest hM hbpos hN0 hab hstab

/-- **`pr:low`, `d = k = 3`.** A nonconstant smooth link `u : S³ → S³` satisfying `eq:link` is
the restriction of an orthogonal map. -/
theorem link_classification_d3 (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hu : IsStableLink 3 3 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, u ξ ≠ u η) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, u ξ = toEuclideanLin A ξ := by
  -- `c := 1 − ‖ū‖² > 0` since `u` is nonconstant (`defect-pos`).
  have hc := defect_pos 3 3 u hu.toIsSmoothLink hnc
  -- Energy bound `E ≤ 3c` for `d = k = 3` (`energy-le-three-c-d3`).
  have hE := energy_le_three_c_d3 u hu
  -- `∫ ‖u‖² = 1` (`sphere-integral-normsq-one`), so `E ≤ 3(∫ ‖u‖² − ‖ū‖²)`.
  have hN := sphere_integral_normSq_one 3 3 u hu.toIsSmoothLink
  -- The energy-equality rigidity (`eq-affine-of-energy-le`, `d = 3`) forces
  -- `u = ū + firstHarmonic u`.
  have haff : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      u ξ = sphereAverage u + firstHarmonic u ξ := by
    apply eq_affine_of_energy_le 3 u hu.toIsSmoothLink.contDiffOn
    rw [hN]; push_cast; linarith
  -- The affine link is orthogonal (`orthogonal-of-affine`).
  exact orthogonal_of_affine 3 3 (by norm_num) u hu.toIsSmoothLink hu.harmonic hc haff

/-- **Smooth `th:main`, `n = 4`, `k = 3`.** A nonconstant smooth stable harmonic map
`U : ℝ⁴ \ {0} → S³`, homogeneous of degree zero, is `x ↦ A (x / |x|)` for an orthogonal `A`. -/
theorem main_n4 (U : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hU : IsStableTangentMap 4 3 U)
    (hnc : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ * A = 1 ∧
      ∀ x, x ≠ 0 → U x = toEuclideanLin A (‖x‖⁻¹ • x) := by
  have hlink := link_of_homogeneous 3 3 U hU
  have hmem : ∀ z : EuclideanSpace ℝ (Fin 4), z ≠ 0 →
      ‖z‖⁻¹ • z ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hhom : ∀ z : EuclideanSpace ℝ (Fin 4), z ≠ 0 → U (‖z‖⁻¹ • z) = U z := by
    intro z hz
    exact hU.homogeneous ‖z‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hz)) z
  obtain ⟨x, y, hx, hy, hxy⟩ := hnc
  have hnc' : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, U ξ ≠ U η :=
    ⟨‖x‖⁻¹ • x, hmem x hx, ‖y‖⁻¹ • y, hmem y hy, by rw [hhom x hx, hhom y hy]; exact hxy⟩
  obtain ⟨A, hA, hAeq⟩ := link_classification_d3 U hlink hnc'
  refine ⟨A, hA, ?_⟩
  intro z hz
  rw [← hhom z hz]
  exact hAeq _ (hmem z hz)

/-- **`pr:low`, `d = k = 4`.** A nonconstant smooth link `u : S⁴ → S⁴` satisfying `eq:link` is
the restriction of an orthogonal map. -/
theorem link_classification_d4 (u : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5))
    (hu : IsStableLink 4 4 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1, u ξ ≠ u η) :
    ∃ A : Matrix (Fin 5) (Fin 5) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1, u ξ = toEuclideanLin A ξ := by
  -- `c := 1 − ‖ū‖² > 0` since `u` is nonconstant.
  have hc := defect_pos 4 4 u hu.toIsSmoothLink hnc
  -- Energy bound `E ≤ 4c` for `d = k = 4`.
  have hE := energy_le_four_c_d4 hu hc
  have hN := sphere_integral_normSq_one 4 4 u hu.toIsSmoothLink
  -- Equality in `eq:defect` forces `u = ū + firstHarmonic u`.
  have haff : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      u ξ = sphereAverage u + firstHarmonic u ξ := by
    apply eq_affine_of_energy_le 4 u hu.toIsSmoothLink.contDiffOn
    rw [hN]
    push_cast
    linarith
  exact orthogonal_of_affine 4 4 (by norm_num) u hu.toIsSmoothLink hu.harmonic hc haff

/-- **Smooth `th:main`, `n = 5`, `k = 4`.** A nonconstant smooth stable harmonic map
`U : ℝ⁵ \ {0} → S⁴`, homogeneous of degree zero, is `x ↦ A (x / |x|)` for an orthogonal `A`. -/
theorem main_n5 (U : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5))
    (hU : IsStableTangentMap 5 4 U)
    (hnc : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) :
    ∃ A : Matrix (Fin 5) (Fin 5) ℝ, Aᵀ * A = 1 ∧
      ∀ x, x ≠ 0 → U x = toEuclideanLin A (‖x‖⁻¹ • x) := by
  have hlink := link_of_homogeneous 4 4 U hU
  have hmem : ∀ z : EuclideanSpace ℝ (Fin 5), z ≠ 0 →
      ‖z‖⁻¹ • z ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hhom : ∀ z : EuclideanSpace ℝ (Fin 5), z ≠ 0 → U (‖z‖⁻¹ • z) = U z := by
    intro z hz
    exact hU.homogeneous ‖z‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hz)) z
  obtain ⟨x, y, hx, hy, hxy⟩ := hnc
  have hnc' : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1, U ξ ≠ U η :=
    ⟨‖x‖⁻¹ • x, hmem x hx, ‖y‖⁻¹ • y, hmem y hy, by rw [hhom x hx, hhom y hy]; exact hxy⟩
  obtain ⟨A, hA, hAeq⟩ := link_classification_d4 U hlink hnc'
  refine ⟨A, hA, ?_⟩
  intro z hz
  rw [← hhom z hz]
  exact hAeq _ (hmem z hz)

/-- **`pr:five`.** A nonconstant smooth link `u : S⁵ → S⁵` satisfying `eq:link` is the restriction
of an orthogonal map. For `d = 5` the shift is `h = 4`, so `H(W) ≥ 0` says that the first Jacobi
eigenvalue of `u` is at least `-4`, as in the paper. -/
theorem link_classification_d5 (u : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
    (hu : IsStableLink 5 5 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1, u ξ ≠ u η) :
    ∃ A : Matrix (Fin 6) (Fin 6) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1, u ξ = toEuclideanLin A ξ := by
  -- `c := 1 − ‖ū‖² > 0` since `u` is nonconstant.
  have hc := defect_pos 5 5 u hu.toIsSmoothLink hnc
  -- Energy bound `E ≤ 5c` for `d = k = 5`.
  have hE := energy_le_five_c_d5 hu hc
  have hN := sphere_integral_normSq_one 5 5 u hu.toIsSmoothLink
  -- Equality in `eq:defect` forces `u = ū + firstHarmonic u`.
  have haff : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1,
      u ξ = sphereAverage u + firstHarmonic u ξ := by
    apply eq_affine_of_energy_le 5 u hu.toIsSmoothLink.contDiffOn
    rw [hN]
    push_cast
    linarith
  exact orthogonal_of_affine 5 5 (by norm_num) u hu.toIsSmoothLink hu.harmonic hc haff

/-- **Smooth `th:main`, `n = 6`, `k = 5`.** A nonconstant smooth stable harmonic map
`U : ℝ⁶ \ {0} → S⁵`, homogeneous of degree zero, is `x ↦ A (x / |x|)` for an orthogonal `A`. -/
theorem main_n6 (U : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
    (hU : IsStableTangentMap 6 5 U)
    (hnc : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) :
    ∃ A : Matrix (Fin 6) (Fin 6) ℝ, Aᵀ * A = 1 ∧
      ∀ x, x ≠ 0 → U x = toEuclideanLin A (‖x‖⁻¹ • x) := by
  have hlink := link_of_homogeneous 5 5 U hU
  have hmem : ∀ z : EuclideanSpace ℝ (Fin 6), z ≠ 0 →
      ‖z‖⁻¹ • z ∈ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hhom : ∀ z : EuclideanSpace ℝ (Fin 6), z ≠ 0 → U (‖z‖⁻¹ • z) = U z := by
    intro z hz
    exact hU.homogeneous ‖z‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hz)) z
  obtain ⟨x, y, hx, hy, hxy⟩ := hnc
  have hnc' : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 6)) 1, U ξ ≠ U η :=
    ⟨‖x‖⁻¹ • x, hmem x hx, ‖y‖⁻¹ • y, hmem y hy, by rw [hhom x hx, hhom y hy]; exact hxy⟩
  obtain ⟨A, hA, hAeq⟩ := link_classification_d5 U hlink hnc'
  refine ⟨A, hA, ?_⟩
  intro z hz
  rw [← hhom z hz]
  exact hAeq _ (hmem z hz)

-- `hn7` is not used: the maps are stable for every `n ≥ 4`. The statement is frozen with `n ≤ 7`.
set_option linter.unusedVariables false in
/-- **The headline hypotheses are satisfiable** (smooth converse of `th:main` (1), from `lem:model`
and the converse in `pr:link`). For `n = k + 1` with `4 ≤ n ≤ 7` and an orthogonal `A`, the map
`x ↦ A (x / |x|)` satisfies both hypotheses of `main_n4`, `main_n5` and `main_n6`: it is smooth on
`ℝⁿ \ {0}`, `Sᵏ`-valued, homogeneous of degree zero, harmonic and stable (`IsStableTangentMap`),
and it is nonconstant. The matrix is square: for `n ≤ 6` and a target sphere of larger dimension the
corresponding maps are unstable. -/
theorem radial_projection_satisfies_hypotheses (k : ℕ) (hn4 : 4 ≤ k + 1) (hn7 : k + 1 ≤ 7)
    (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hA : Aᵀ * A = 1) :
    IsStableTangentMap (k + 1) k (fun x => toEuclideanLin A (‖x‖⁻¹ • x)) ∧
      ∃ x y : EuclideanSpace ℝ (Fin (k + 1)), x ≠ 0 ∧ y ≠ 0 ∧
        toEuclideanLin A (‖x‖⁻¹ • x) ≠ toEuclideanLin A (‖y‖⁻¹ • y) := by
  -- `A` is a linear isometry equivalence `L`.
  set L : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    ((toEuclideanLin A).isometryOfInner
      (inner_toEuclideanLin_of_transpose_mul_self A hA)).toLinearIsometryEquiv rfl
  refine ⟨isStableTangentMap_linearIsometryEquiv_normalize (by omega) L,
    EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1, by simp, by simp, fun h => ?_⟩
  -- Antipodal points have antipodal images.
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) => v 0) (L.injective h)
  simp at h1
  linarith


/-- **`pr:high`.** Let `k ≥ 7`. A nonconstant smooth link `u : S⁶ → S^k` satisfying `eq:link` is the
restriction of an isometric embedding `O : ℝ⁷ → ℝ^{k+1}`. For `d = 6` the shift is `h = 25/4`, so
`H(W) ≥ 0` says that the first Jacobi eigenvalue of `u` is at least `-25/4`, as in the paper. The
steps are chapters II.1–II.7 and appendix II.D of `main.tex`. -/
theorem link_classification_d6_high (k : ℕ) (hk : 7 ≤ k)
    (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsStableLink 6 k u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    ∃ O : Matrix (Fin (k + 1)) (Fin 7) ℝ, Oᵀ * O = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ = toEuclideanLin O ξ := by
  -- II.1: an isometric embedding, or the bounds (E.1) in a singular frame.
  obtain h | ⟨e, x, hF, h1⟩ := isometry_or_initialBounds hk hu hnc
  · exact h
  exfalso
  -- II.2 and II.3: the comparison (E.12) for the first test.
  have h12 := fun P hP hDf =>
    comparison_sum_nonpos hk hu hF h1 firstTest_isPlain (firstTest_trace_nonneg hk hu hF h1)
      (P := P) hP hDf
  -- II.4 and II.5: the bounds (E.13) and (E.17).
  have h13 := reducedBounds_of_comparison hk hu hF h1 h12
  have h17 := spreadBounds_of_reducedBounds hk hu hF h1 h13
  -- II.6 and II.D: the seven-column tests and the inequalities (E.25a), (E.25b).
  obtain ⟨hI, hII⟩ := lastSums_nonpos hk hu hF h1 h13 h17
    fun _ hτ => sevenTest_trace_nonneg hk hu hF h1 h13 h17 hτ
  -- II.7: these are impossible.
  exact lastSums_exclusion h1.sum_x h17.lt_x h17.x_lt h17.spread_lt h1.z_pos
    (h1.z_lt_of_Z₀_lt h17.Z₀_lt) hI hII

/-- **Smooth `th:main` (2), `n = 7`, `k ≥ 7`.** A nonconstant smooth stable harmonic map
`U : ℝ⁷ \ {0} → S^k`, homogeneous of degree zero, is `x ↦ O (x / |x|)` for an isometric embedding
`O : ℝ⁷ → ℝ^{k+1}`. -/
theorem main_n7_high (k : ℕ) (hk : 7 ≤ k)
    (U : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
    (hU : IsStableTangentMap 7 k U)
    (hnc : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) :
    ∃ O : Matrix (Fin (k + 1)) (Fin 7) ℝ, Oᵀ * O = 1 ∧
      ∀ x, x ≠ 0 → U x = toEuclideanLin O (‖x‖⁻¹ • x) := by
  have hlink := link_of_homogeneous 6 k U hU
  have hmem : ∀ z : EuclideanSpace ℝ (Fin 7), z ≠ 0 →
      ‖z‖⁻¹ • z ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hhom : ∀ z : EuclideanSpace ℝ (Fin 7), z ≠ 0 → U (‖z‖⁻¹ • z) = U z := by
    intro z hz
    exact hU.homogeneous ‖z‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hz)) z
  obtain ⟨x, y, hx, hy, hxy⟩ := hnc
  have hnc' : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, U ξ ≠ U η :=
    ⟨‖x‖⁻¹ • x, hmem x hx, ‖y‖⁻¹ • y, hmem y hy, by rw [hhom x hx, hhom y hy]; exact hxy⟩
  obtain ⟨O, hO, hOeq⟩ := link_classification_d6_high k hk U hlink hnc'
  refine ⟨O, hO, ?_⟩
  intro z hz
  rw [← hhom z hz]
  exact hOeq _ (hmem z hz)

/-- **The hypotheses of `main_n7_high` are satisfiable** (smooth converse of `th:main` (2)). For
`k ≥ 7` and an isometric embedding `O : ℝ⁷ → ℝ^{k+1}`, the map `x ↦ O (x / |x|)` is a stable tangent
map and is nonconstant. -/
theorem radial_isometry_satisfies_hypotheses (k : ℕ) (hk : 7 ≤ k)
    (O : Matrix (Fin (k + 1)) (Fin 7) ℝ) (hO : Oᵀ * O = 1) :
    IsStableTangentMap 7 k (fun x => toEuclideanLin O (‖x‖⁻¹ • x)) ∧
      ∃ x y : EuclideanSpace ℝ (Fin 7), x ≠ 0 ∧ y ≠ 0 ∧
        toEuclideanLin O (‖x‖⁻¹ • x) ≠ toEuclideanLin O (‖y‖⁻¹ • y) :=
  isStableTangentMap_radialIsometry k hk O hO

/-- **`pr:self`.** A nonconstant smooth link `u : S⁶ → S⁶` satisfying `eq:link` is the restriction
of an orthogonal map. For `d = 6` the shift is `h = 25/4`, so `H(W) ≥ 0` says that the first Jacobi
eigenvalue of `u` is at least `-25/4`, as in the paper. -/
theorem link_classification_d6_self (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    ∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ = toEuclideanLin A ξ := by
  exact isometry_of_stable_self hu hnc

/-- **Smooth `th:main` (1), `n = 7`, `k = 6`.** A nonconstant smooth stable harmonic map
`U : ℝ⁷ \ {0} → S⁶`, homogeneous of degree zero, is `x ↦ A (x / |x|)` for an orthogonal `A`. By
`radial_projection_satisfies_hypotheses` with `k = 6` these maps satisfy the hypotheses. -/
theorem main_n7_self (U : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (hU : IsStableTangentMap 7 6 U)
    (hnc : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) :
    ∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ x, x ≠ 0 → U x = toEuclideanLin A (‖x‖⁻¹ • x) := by
  have hlink := link_of_homogeneous 6 6 U hU
  have hmem : ∀ z : EuclideanSpace ℝ (Fin 7), z ≠ 0 →
      ‖z‖⁻¹ • z ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hhom : ∀ z : EuclideanSpace ℝ (Fin 7), z ≠ 0 → U (‖z‖⁻¹ • z) = U z := by
    intro z hz
    exact hU.homogeneous ‖z‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hz)) z
  obtain ⟨x, y, hx, hy, hxy⟩ := hnc
  have hnc' : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, U ξ ≠ U η :=
    ⟨‖x‖⁻¹ • x, hmem x hx, ‖y‖⁻¹ • y, hmem y hy, by rw [hhom x hx, hhom y hy]; exact hxy⟩
  obtain ⟨A, hA, hAeq⟩ := link_classification_d6_self U hlink hnc'
  refine ⟨A, hA, ?_⟩
  intro z hz
  rw [← hhom z hz]
  exact hAeq _ (hmem z hz)

/-- **Smooth `th:main`, `n = 7`, every `k ≥ 6`.** A nonconstant smooth stable harmonic map
`U : ℝ⁷ \ {0} → S^k`, homogeneous of degree zero, is `x ↦ O (x / |x|)` for an isometric embedding
`O : ℝ⁷ → ℝ^{k+1}`; for `k = 6` this says that `O` is orthogonal. It is `main_n7_self` for `k = 6`
and `main_n7_high` for `k ≥ 7`. -/
theorem main_n7 (k : ℕ) (hk : 6 ≤ k)
    (U : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
    (hU : IsStableTangentMap 7 k U)
    (hnc : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) :
    ∃ O : Matrix (Fin (k + 1)) (Fin 7) ℝ, Oᵀ * O = 1 ∧
      ∀ x, x ≠ 0 → U x = toEuclideanLin O (‖x‖⁻¹ • x) := by
  rcases hk.eq_or_lt with rfl | hk
  · exact main_n7_self U hU hnc
  · exact main_n7_high k hk U hU hnc

end HarmonicMap
