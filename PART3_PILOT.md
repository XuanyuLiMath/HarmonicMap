# Part III · Exact Lean commands for author review

**2026-12-26 UTC.** The plan and choice of pilot are approved. Every change below is proposed. No project Lean file was edited for this rehearsal. No draft was registered, no source graph was built and neither seal was issued. The `FROZEN_ANCHOR_*` lines are ordinary comments in the displayed source.

**Current input check, 2026-12-26 UTC.** The independent reviewer `pilot_refresh` confirmed the eight B and common module hashes, the three draft docstrings and signatures through `:=`, and the four diff hunks with the stated post-image hash. The scoped statement comparisons passed. The [original consumer hash](#source-and-bytes) is historical. The current SHA-256 of `SelfInitialBounds.lean` is `f34b7da889976e9d1c6e01d9231a146f67df29b227f7ef68762cb8660d10b66e`. [`isometry_or_matched_bounds_self`](HarmonicMap/SixSphere/SelfInitialBounds.lean#L132) calls the original theorem directly and [`isometry_or_initial_bounds_self`](HarmonicMap/SixSphere/SelfInitialBounds.lean#L220) now goes through that result. Both must be checked on any migrated tree. Neither uses the proposed `_l2` theorem. The current checkout has no approval of the exact commands or placement exception yet. The earlier rehearsal does not certify a migration of this tree.

**Author-confirmed scope.** Classify maps with smooth links, as in the earlier cases. Keep `IsStableLink 6 6 u` and the existing smooth `IsStableTangentMap` corollaries. The general $W^{1,2}$ mapping class and regularity theory are out of scope. The L² norm in (11) concerns the scalar energy density of a smooth link.

## Decisions

1. **Pilot.** [Layout A](#a-existing-public-type) is the approved plan's rehearsal. It keeps the exact existing public theorem, reuses its proof and preserves the caller. The scoped mathematical reviews passed. For a strict statement freeze, the audit found an obstacle in the unrestricted definition of `harmonicComponentSq`. [Layout B](#b-direct-projection-on-l²) is a proposed solution for that separate audit. It leaves the existing API and proof file alone and adds a separately named theorem that projects the actual L² density. Its proof is open. Both layouts have the same smooth-link hypotheses. B would need its own approval and a proof connecting the two formulations.
2. **Three existing headlines.** [Move the three exact commands](#three-headline-drafts) to individual files and give each its own reserved proof module. This requires an explicit exception to the headline placement convention in `CLAUDE.md`. For either layout the [Statement.lean diff](#statementlean-diff) removes just their declarations and catalogue references and restores the documentation for the proved results. All proved signatures, bodies and imports stay in place. The umbrella file stays unchanged. An ordinary import of either `HarmonicMap.Statement` or `HarmonicMap` would **stop exporting the three unproved names**. No existing production source uses them.
3. **Before a freeze.** Resolve the [legacy checker issues](#checker-and-definition-issues) in a separate reviewed change. I recommend keeping the legacy definition files intact while preparing an independently reviewed way to bind each definition and its containing file. No empty dependency list, blanket exemption, implicit reapproval or modification of an installed skill is proposed. No change to the meaning of the frozen definitions at `877c543` is requested.

A layout decision does not give proof credit. Any implementation must be reviewed against the approved commands, including imports, full declaration, proof boundary and source pin. If the inputs drift, stop for a fresh comparison. For the three common drafts and the optional B draft, later proof exports would use the namespace `HarmonicMap.PartIIIProof` with the same theorem basename. Those exports do not yet exist.

## A. Existing public type

Replace `HarmonicMap/SixSphere/SelfEnergy.lean` by the following module. The implementation and helper move to the [complete proof module](#a-proof-module). The helper keeps its original name. The wrapper applies the two explicit arguments in their original order. No proof placeholder is needed for this rehearsal.

`HarmonicMap/SixSphere/SelfEnergy.lean`

```lean
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import HarmonicMap.SixSphere.SelfEnergyProof

open Metric Matrix

public section

namespace HarmonicMap

/-- **III.1.2, (10)–(11).** A nonconstant stable self-map is orthogonal or has
strictly positive excess energy, with the stated mean and degree-two bounds. -/
theorem isometry_or_energy_bounds_self
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        u ξ = toEuclideanLin A ξ) ∨
    let E := linkEnergy u
    let a := (355 / 32 - 7 * E / 12) / 14
    6 < E ∧ ‖sphereAverage u‖ ^ 2 / (E - 6) ≤ a / (E - 6 * a) ∧
      a / (E - 6 * a) < 0.2 ∧
      harmonicComponentSq 6 2 (gradNormSq (homExt u)) / E ^ 2 ≤
        4 / 7 * (355 / (32 * E) - 7 / 12) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact HarmonicMap.SelfEnergyProof.isometry_or_energy_bounds_self hu hnc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HarmonicMap
-- FROZEN_ANCHOR_SUFFIX_END
```

## B. Direct projection on L²

This alternative keeps **both** existing files `SelfEnergy.lean` and `SelfInitialBounds.lean` unchanged. It would add the two files below **instead of** the two changes in A. In particular, B does not additionally introduce `SelfEnergyProof.lean`. As displayed, B is a quarantined proposal for an **unproved** result. The existing consumer still uses its original theorem. It is not evidence for this new export.

`HarmonicMap/Frozen/PartIII/EnergySelf.lean`

```lean
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import HarmonicMap.SixSphere.MeanEnergy
import HarmonicMap.SixSphere.Providers.EnergySelf

open Metric Matrix

public section

namespace HarmonicMap

/-- **III.1.2, (10)–(11).** A nonconstant stable self-map is orthogonal or has
strictly positive excess energy, with the stated mean and degree-two bounds. -/
theorem isometry_or_energy_bounds_self_l2
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        u ξ = toEuclideanLin A ξ) ∨
    let E := linkEnergy u
    let a := (355 / 32 - 7 * E / 12) / 14
    6 < E ∧ ‖sphereAverage u‖ ^ 2 / (E - 6) ≤ a / (E - 6 * a) ∧
      a / (E - 6 * a) < 0.2 ∧
      ‖(sphericalHarmonic 6 2).orthogonalProjectionOnto
        ((memLp_sphere_of_continuousOn_homExt 6 (gradNormSq (homExt u))
          (contDiffOn_homExt_gradNormSq hu.toIsSmoothLink).continuousOn).toLp _)‖ ^ 2 / E ^ 2 ≤
        4 / 7 * (355 / (32 * E) - 7 / 12) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HarmonicMap
-- FROZEN_ANCHOR_SUFFIX_END
```

`HarmonicMap/SixSphere/Providers/EnergySelf.lean`

```lean
module

public import HarmonicMap.SixSphere.MeanEnergy
import HarmonicMap.SixSphere.SelfEnergy

/-! Reserved for the direct L² formulation of (11). No result is declared here. -/
```

The last bound uses the normalized measure, degree two, and the same density. `hu.toIsSmoothLink` supplies the smoothness used by [the existing continuity result](HarmonicMap/SixSphere/MeanEnergy.lean#L165). [The existing integrability result](HarmonicMap/Sphere/Measure.lean#L102) constructs the `MemLp` proof needed by `toLp`. No integrability, energy bound, nonorthogonality assumption or projection identity was added as a hypothesis. If selected, the proof task would reuse the existing dichotomy and identify the valid branch of [the old definition](HarmonicMap/Defs/Harmonics.lean#L112). No new proof was written.

## Three headline drafts

Common to A and B. Each file has one public theorem and a single visible `by sorry`. Each private proof import names a different [reserved module](#reserved-headline-modules). No production module or other draft may import the draft or its reserved proof module. Only its own draft may import a reserved proof module. Re-export from the headline entry point only after proof and audit. Before re-export, check that the proof modules do not import `Statement` transitively. Any need to move proved prerequisites into lower modules requires its own reviewed diff.

`HarmonicMap/Frozen/PartIII/LinkSelf.lean`

```lean
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import HarmonicMap.Defs.Link
import HarmonicMap.SixSphere.Providers.LinkSelf

open Metric Matrix

public section

namespace HarmonicMap

/-- **`pr:self`.** A nonconstant smooth link `u : S⁶ → S⁶` satisfying `eq:link` is the restriction
of an orthogonal map. For `d = 6` the shift is `h = 25/4`, so `H(W) ≥ 0` says that the first Jacobi
eigenvalue of `u` is at least `-25/4`, as in the paper. -/
theorem link_classification_d6_self (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    ∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ = toEuclideanLin A ξ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HarmonicMap
-- FROZEN_ANCHOR_SUFFIX_END
```

`HarmonicMap/Frozen/PartIII/MainSelf.lean`

```lean
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import HarmonicMap.Defs.TangentMap
import HarmonicMap.SixSphere.Providers.MainSelf

open Metric Matrix

public section

namespace HarmonicMap

/-- **Smooth `th:main` (1), `n = 7`, `k = 6`.** A nonconstant smooth stable harmonic map
`U : ℝ⁷ \ {0} → S⁶`, homogeneous of degree zero, is `x ↦ A (x / |x|)` for an orthogonal `A`. By
`radial_projection_satisfies_hypotheses` with `k = 6` these maps satisfy the hypotheses. -/
theorem main_n7_self (U : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
    (hU : IsStableTangentMap 7 6 U)
    (hnc : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) :
    ∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ x, x ≠ 0 → U x = toEuclideanLin A (‖x‖⁻¹ • x) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HarmonicMap
-- FROZEN_ANCHOR_SUFFIX_END
```

`HarmonicMap/Frozen/PartIII/MainSeven.lean`

```lean
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import HarmonicMap.Defs.TangentMap
import HarmonicMap.SixSphere.Providers.MainSeven

open Metric Matrix

public section

namespace HarmonicMap

/-- **Smooth `th:main`, `n = 7`, every `k ≥ 6`.** A nonconstant smooth stable harmonic map
`U : ℝ⁷ \ {0} → S^k`, homogeneous of degree zero, is `x ↦ O (x / |x|)` for an isometric embedding
`O : ℝ⁷ → ℝ^{k+1}`; for `k = 6` this says that `O` is orthogonal. It is `main_n7_self` for `k = 6`
and `main_n7_high` for `k ≥ 7`. -/
theorem main_n7 (k : ℕ) (hk : 6 ≤ k)
    (U : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
    (hU : IsStableTangentMap 7 k U)
    (hnc : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) :
    ∃ O : Matrix (Fin (k + 1)) (Fin 7) ℝ, Oᵀ * O = 1 ∧
      ∀ x, x ≠ 0 → U x = toEuclideanLin O (‖x‖⁻¹ • x) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end HarmonicMap
-- FROZEN_ANCHOR_SUFFIX_END
```

## Statement.lean diff

Compared against the actual working copy, including the pre-existing uncommitted drafts. The proposed result matches the text of `640ce9724af6210a019363784ef298b64791baf8:HarmonicMap/Statement.lean` with LF line endings. Apply by moving only the shown material after approval. Never restore or overwrite a later working copy from Git.

```diff
--- a/HarmonicMap/Statement.lean
+++ b/HarmonicMap/Statement.lean
@@ -35,3 +35,2 @@
-`k = 3` (`main_n4`), `n = 5`, `k = 4` (`main_n5`), `n = 6`, `k = 5` (`main_n6`), `n = 7`, `k ≥ 7`
-(`main_n7_high`) and `n = 7`, `k = 6` (`main_n7_self`), the two cases with `n = 7` together
-(`main_n7`), and the intermediate statements:
+`k = 3` (`main_n4`), `n = 5`, `k = 4` (`main_n5`), `n = 6`, `k = 5` (`main_n6`) and `n = 7`, `k ≥ 7`
+(`main_n7_high`), and the intermediate statements:
@@ -43,2 +42 @@
-* `link_classification_d6_high`: `pr:high`, `d = 6`, `k ≥ 7` (`main.tex` lines 833–2619);
-* `link_classification_d6_self`: `pr:self`, `d = k = 6` (`main.tex` lines 4179–22637).
+* `link_classification_d6_high`: `pr:high`, `d = 6`, `k ≥ 7` (`main.tex` lines 833–2619).
@@ -50,2 +48 @@
-The statements `link_classification_d6_self`, `main_n7_self` and `main_n7` are not proved yet. All
-other proofs are written in full and use only proved lemmas from the imported files: `#print axioms`
+All proofs are written in full and use only proved lemmas from the imported files: `#print axioms`
@@ -373,33 +369,0 @@
-/-- **`pr:self`.** A nonconstant smooth link `u : S⁶ → S⁶` satisfying `eq:link` is the restriction
-of an orthogonal map. For `d = 6` the shift is `h = 25/4`, so `H(W) ≥ 0` says that the first Jacobi
-eigenvalue of `u` is at least `-25/4`, as in the paper. -/
-theorem link_classification_d6_self (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
-    (hu : IsStableLink 6 6 u)
-    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
-      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
-    ∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
-      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ = toEuclideanLin A ξ := by
-  sorry
-
-/-- **Smooth `th:main` (1), `n = 7`, `k = 6`.** A nonconstant smooth stable harmonic map
-`U : ℝ⁷ \ {0} → S⁶`, homogeneous of degree zero, is `x ↦ A (x / |x|)` for an orthogonal `A`. By
-`radial_projection_satisfies_hypotheses` with `k = 6` these maps satisfy the hypotheses. -/
-theorem main_n7_self (U : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7))
-    (hU : IsStableTangentMap 7 6 U)
-    (hnc : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) :
-    ∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
-      ∀ x, x ≠ 0 → U x = toEuclideanLin A (‖x‖⁻¹ • x) := by
-  sorry
-
-/-- **Smooth `th:main`, `n = 7`, every `k ≥ 6`.** A nonconstant smooth stable harmonic map
-`U : ℝ⁷ \ {0} → S^k`, homogeneous of degree zero, is `x ↦ O (x / |x|)` for an isometric embedding
-`O : ℝ⁷ → ℝ^{k+1}`; for `k = 6` this says that `O` is orthogonal. It is `main_n7_self` for `k = 6`
-and `main_n7_high` for `k ≥ 7`. -/
-theorem main_n7 (k : ℕ) (hk : 6 ≤ k)
-    (U : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
-    (hU : IsStableTangentMap 7 k U)
-    (hnc : ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ U x ≠ U y) :
-    ∃ O : Matrix (Fin (k + 1)) (Fin 7) ℝ, Oᵀ * O = 1 ∧
-      ∀ x, x ≠ 0 → U x = toEuclideanLin O (‖x‖⁻¹ • x) := by
-  sorry
-
```

## Reserved headline modules

`HarmonicMap/SixSphere/Providers/LinkSelf.lean`

```lean
module

public import HarmonicMap.Defs.Link

/-! Reserved for the proof of `link_classification_d6_self`. No result is declared here. -/
```

`HarmonicMap/SixSphere/Providers/MainSelf.lean`

```lean
module

public import HarmonicMap.Defs.TangentMap

/-! Reserved for the proof of `main_n7_self`. No result is declared here. -/
```

`HarmonicMap/SixSphere/Providers/MainSeven.lean`

```lean
module

public import HarmonicMap.Defs.TangentMap

/-! Reserved for the proof of `main_n7`. No result is declared here. -/
```

## A. Proof module

The only changes to the text currently in `SelfEnergy.lean` are a nested `namespace SelfEnergyProof` and its closing `end` with separating blank lines. The public names are `HarmonicMap.energy_quadratic_le_self` and `HarmonicMap.SelfEnergyProof.isometry_or_energy_bounds_self`.

`HarmonicMap/SixSphere/SelfEnergyProof.lean`

```lean
module

public import HarmonicMap.SixSphere.InitialBounds

/-!
# III.1.2: the energy dichotomy for self-maps of the six-sphere

Equation (10) forces rigidity up to and including energy six. In the remaining case
it controls the mean relative to the excess energy. For the last bound in (11) we
only need the degree-two term of (9), obtained from Parseval and the stress estimate.
-/

open MeasureTheory Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

variable {u : 𝔼 → 𝔼}

/-- The degree-two term in (9) of III.1.2, before division by `E²`. -/
theorem energy_quadratic_le_self (hu : IsStableLink 6 6 u) :
    7 / 4 * harmonicComponentSq 6 2 (gradNormSq (homExt u)) ≤
      linkEnergy u * (355 / 32 - 7 * linkEnergy u / 12) := by
  have hs := hu.toIsSmoothLink
  let e := gradNormSq (homExt u)
  have he := contDiffOn_homExt_gradNormSq hs
  have h0 : harmonicComponentSq 6 0 e = linkEnergy u ^ 2 := harmonicComponentSq_zero he
  have h2 : harmonicComponentSq 6 2 e ≤ energySq u - linkEnergy u ^ 2 := by
    have h := le_hasSum (hasSum_degree_tail (d := 6) he).1 0
      (fun j _ => harmonicComponentSq_nonneg 6 (j + 2) e)
    exact h.trans ((sub_le_self _ (harmonicComponentSq_nonneg 6 1 e)).trans_eq
      (congrArg (fun t => energySq u - t) h0))
  have hZ := harmonic_energy_le_stressMass hs hu.harmonic
  have hV := energy_variance_le le_rfl hu
  norm_num at hV
  dsimp [e] at h2
  linarith only [hV, h2, hZ, harmonicComponentSq_nonneg 6 3 (gradNormSq (homExt u))]

namespace SelfEnergyProof

/-- **III.1.2, (10)–(11).** A nonconstant stable self-map is orthogonal or has
strictly positive excess energy, with the stated mean and degree-two bounds. -/
theorem isometry_or_energy_bounds_self
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        u ξ = toEuclideanLin A ξ) ∨
    let E := linkEnergy u
    let a := (355 / 32 - 7 * E / 12) / 14
    6 < E ∧ ‖sphereAverage u‖ ^ 2 / (E - 6) ≤ a / (E - 6 * a) ∧
      a / (E - 6 * a) < 0.2 ∧
      harmonicComponentSq 6 2 (gradNormSq (homExt u)) / E ^ 2 ≤
        4 / 7 * (355 / (32 * E) - 7 / 12) := by
  have hs := hu.toIsSmoothLink
  have hc := defect_pos 6 6 u hs hnc
  have hT := (energy_splitting hs).1
  have hm := energy_mean_le_self hu
  have hq := energy_quadratic_le_self hu
  set E := linkEnergy u
  set B := ‖sphereAverage u‖ ^ 2
  have hE0 : 0 < E := by linarith only [hc, hT]
  rcases le_or_gt E 6 with hE | hE
  · left
    -- For E ≤ 6, the defect T = E - 6(1-B) satisfies T ≤ E B ≤ a T with a < 1.
    have hEB : E - 6 * (1 - B) ≤ E * B := by
      linarith only [mul_nonneg hc.le (sub_nonneg.mpr hE)]
    have ha : (355 / 32 - 7 * E / 12) / 14 ≤ 0.8 := by linarith only [hE0]
    have hle : E ≤ 6 * (1 - B) := by
      linarith only [hEB, hm, mul_le_mul_of_nonneg_right ha hT]
    refine orthogonal_of_affine 6 6 (by decide) u hs hu.harmonic hc ?_
    apply eq_affine_of_energy_le 6 u hs.contDiffOn
    rw [sphere_integral_normSq_one 6 6 u hs]
    push_cast
    exact hle
  · right
    have ha : 0 < E - 6 * ((355 / 32 - 7 * E / 12) / 14) := by linarith only [hE]
    refine ⟨hE, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ (sub_pos.mpr hE) ha]
      linarith only [hm]
    · rw [div_lt_iff₀ ha]
      linarith only [hE]
    · rw [div_le_iff₀ (sq_pos_of_pos hE0)]
      field_simp
      linarith only [hq]

end SelfEnergyProof

end HarmonicMap
```

## Independent review

The coordinator prepared the files. Three read-only Codex subagents (`gpt-6.3-astra`, xhigh) compared the mathematics, draft placement and proof use independently. None wrote these declarations. These are scoped findings before author review.

| Review | Finding |
|---|---|
| `pilot_statement` · A and its provider | PASS for (11) on the stated inputs, reconfirmed after elaboration. FAIL for global approval of the unrestricted definition of `harmonicComponentSq`. |
| `pilot_layout` · three headlines | PASS for the exact headers, hypotheses and draft placement, reconfirmed after elaboration. Each docstring and theorem header matches the working copy after newline normalization. |
| `pilot_proof` · A and III.1.3 | PASS for the two cases, constants, and actual use by the caller. The final degree-two conjunct is discarded there. |
| `pilot_proof` · B | PASS for the direct projection statement on its full input domain. The provider currently contains no proof. |

### Source and assumptions

[Main theorem](main.tex#L95), [link reduction](main.tex#L232), [round harmonics](main.tex#L324), [self-map statement](main.tex#L4181), [nonorthogonal branch](main.tex#L4346), [III.1.1](main.tex#L4377), [III.1.2](main.tex#L4483) and [the two target dimensions combined](main.tex#L22646). Only the smooth forward problem is in scope. Each conclusion uses one isometry for every point. Every inequality in (11) is about the same map. No new splitting of a joint witness is proposed.

| Target | Expanded inputs in Lean order | SOURCE / STANDING / TYPING / RULED / EXCESS |
|---|---|---|
| A, its implementation and B | Implicit `u` is typing data. Smoothness, sphere-valuedness, harmonicity, stability and nonconstancy are standing inputs from 236–244, 4182–4190, 4348–4349 and 4379–4391. | 0 / 5 / 1 / 0 / 0 |
| `link_classification_d6_self` | Explicit `u` is typing data. The four fields of `hu` come from 4182–4190 and 236–244. Nonconstancy selects the standing branch at 4348. | 4 / 1 / 1 / 0 / 0 |
| `main_n7_self` | `U` is typing data. Smoothness, positive homogeneity, harmonicity and stability are standing hypotheses of the smooth scope. Sphere-valuedness and nonconstancy come from 96–112. | 2 / 4 / 1 / 0 / 0 |
| `main_n7` | `k` and `U` are typing data. Add the source range `6 ≤ k` from 100–104 and 22646–22649 to the preceding assumptions. | 3 / 4 / 2 / 0 / 0 |

There are no further implicit or instance inputs. Link tests quantify over all smooth perpendicular fields on the sphere with the closed shift `25/4`. The ambient tests are smooth, perpendicular and compactly supported away from zero, as specified in [the project scope](CLAUDE.md) and lines 115–128. The ambient conclusions exclude zero. Positive dilation at zero is automatic.

### What the pilot proves

Write `B = ‖ū‖²`, `a = (355/32 − 7E/12)/14` and `T = E − 6(1 − B)`. Nonconstancy gives `1 − B > 0`. The energy splitting gives `T ≥ 0`, hence `E > 0`. If `E ≤ 6`, then `T ≤ EB ≤ aT ≤ 0.8T` by the inequality in (10). Thus `T = 0`, including at the endpoint. Affine rigidity and vanishing mean give the isometry. For `E > 6`, both denominators `E − 6` and `E − 6a` are positive before division. Rearranging (10) gives the mean bound, strictly below `0.2`. The degree-two coefficient is `7/12 + 5(7/30) = 7/4`, giving the last bound of (11).

The proof uses [energy_mean_le_self](HarmonicMap/SixSphere/MeanEnergy.lean#L412), the degree-two estimate, `energy_splitting`, `defect_pos`, `eq_affine_of_energy_le` and `orthogonal_of_affine`. It uses stress for degrees two and three and variance for higher degrees. The full weighted series in (9) and the Parseval equality in (10) are separate obligations if requested. The [III.1.3 caller](HarmonicMap/SixSphere/SelfInitialBounds.lean#L132) passes through the orthogonal branch and uses the energy and both mean bounds. It obtains [the weighted conformal mass estimate](HarmonicMap/SixSphere/SelfInitialBounds.lean#L90) separately from `sum_weight_conformalMass_le_of_six_le`. It does not establish the further refinement at 4822–4823.

## Checks and limits

- The working checkout passed `lake build HarmonicMap.SixSphere.SelfEnergy HarmonicMap.SixSphere.SelfInitialBounds HarmonicMap.Statement`. The three pre-existing drafts still warn there. The frozen definition diff against `877c543` was empty. The three earlier frozen headline headers were also compared directly.
- Isolation used the Lean 4.36.0 executable in the Lake environment with two threads, unchanged pinned dependencies and a scratch copy of project artifacts. For A, all 11 modules below were built serially with fresh output paths. Only the three draft files warned about `sorry`. B was tested separately with the original energy module and caller, the common draft layout, and its two additional modules. Only B's extra theorem added a warning.
- Baseline and A headers, including all binders and conclusions through the final `:=`, match. In separate `lean --stdin` runs, `#check @HarmonicMap.<name>` for the four public targets using `pp.all`, `pp.proofs` and `pp.universes` produced matching displayed types. The compared text hashed to `71362331f5e7fa4ef464a72f7a94861a95473f6b3df74cb38fa5623ae3006c47`. This is a local comparison. Trusted-base verification remains pending.
- After `import HarmonicMap` and `import HarmonicMap.SixSphere.SelfInitialBounds`, Lean reported exactly three unknown draft names for A and four for B. Direct imports of the proposed modules made the respective names available in isolated probes.
- The local axiom checks below found only `propext`, `Classical.choice`, `Quot.sound` for the proved names. Each draft additionally reported `sorryAx`. There was no clean rebuild of all dependencies, independent kernel replay, manifest approval, statement seal, proof seal, or integration.

| Checks in namespace `HarmonicMap` | Exact exported names |
|---|---|
| A · standard axioms | `energy_mean_le_self`, `energy_quadratic_le_self`, `SelfEnergyProof.isometry_or_energy_bounds_self`, `isometry_or_energy_bounds_self`, `isometry_or_initial_bounds_self`, `link_of_homogeneous`, `main_n4`, `main_n5`, `main_n6`, `link_classification_d6_high`, `main_n7_high`, `radial_isometry_satisfies_hypotheses`, `radial_projection_satisfies_hypotheses` |
| B · standard axioms | `isometry_or_energy_bounds_self`, `isometry_or_initial_bounds_self`, `contDiffOn_homExt_gradNormSq`, `memLp_sphere_of_continuousOn_homExt` |
| A and B · open | `link_classification_d6_self`, `main_n7_self`, `main_n7` |
| B only · open | `isometry_or_energy_bounds_self_l2` |

Reproduction uses `lake env` to obtain the pinned paths. Replace the project library entry of `LEAN_PATH` with the isolated library. Keep all dependency paths. With `$src` as the isolated source root and `$obj` as a fresh module output, invoke the pinned compiler once per module.

```powershell
$env:LEAN_NUM_THREADS = '2'
lean -R $src -o $obj -Dpp.unicode.fun=true -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false -DmaxSynthPendingDepth=3 $file
```

For A the build order under `HarmonicMap` is `SixSphere.SelfEnergyProof`, `SixSphere.SelfEnergy`, `SixSphere.SelfInitialBounds`, `Statement`, the umbrella `HarmonicMap`, then `SixSphere.Providers.<slug>` followed by `Frozen.PartIII.<slug>` for each of `LinkSelf`, `MainSelf` and `MainSeven`. B uses the original `SelfEnergy` and `SelfInitialBounds`, the proposed common modules and the additional pair with slug `EnergySelf`.

## Checker and definition issues

1. **Meaning of the projection.** The [legacy definition](HarmonicMap/Defs/Harmonics.lean#L112) returns zero outside L², where the paper does not define projection. For these smooth maps, [lines 165–176](HarmonicMap/SixSphere/MeanEnergy.lean#L165) exclude that branch. This supports A for its given inputs. It cannot justify approving the unrestricted definition on its entire domain. B removes the fallback from the statement expression. Any proof through the existing API must still verify the valid branch. The remaining definitions still require review.
2. **Ownership of grouped definitions.** The bundled checker expects every definition dependency to be owned by a one-declaration manifest entry. The current files include multiple declarations, for example `Defs/Link.lean` has five and `Defs/SixSphere.lean` has 21. A way to preserve them would bind each name, elaborated type and body, relevant imports and the entire file hash to an independently audited legacy record. This requires a separately reviewed checker change, with negative tests for a missing name and changed type, body or file. If the stock checker is required unchanged, the alternative is a versioned one-definition-per-file migration with the original names preserved and a separately approved full diff. Neither route is implemented.
3. **Five reporting strings.** With no manifest, the stock placeholder scan returned eight hits in the checkout and in A. Three are real draft proofs. The other five are nested strings in `.blueprint/edges.lean:108`, `edgesArray.lean:49`, `edgesInitial.lean:52`, `edgesProjection.lean:43` and `edgesStrain.lean:44`. Applying the following one-line refactor at each site in a disposable copy reduced the count to exactly three for A and four for B. No tracked script was edited. A fresh source scan matched the original line at all five sites. The local Lean probe `report_same` proved by `rfl` that both expressions produce equal output arrays for every `out : Array String`, `n : Lean.Name`, `file doc : String` and `direct : Bool`. The probe used only the three standard axioms. This checks the proposed formatting change independently of the checker. The five original lines remain in place.

```diff
-      out := out.push s!"NODE\t{n}\t{file}\t{if direct then "sorry" else "done"}\t{doc}"
+      let nodeStatus := if direct then "sorry" else "done"
+      out := out.push s!"NODE\t{n}\t{file}\t{nodeStatus}\t{doc}"
```

4. **Quarantine.** The installed checker ignores paths containing `.lake`. Its individual checks ran against disposable trees outside that path with **330** baseline Lean files, **337** in A and **338** in B, including all 13 hidden `.blueprint` sources. The single-declaration and simulated quarantine checks passed. A's proof-body check accepted `hu hnc` and rejected reversed arguments. A deliberately added importer triggered both expected violations for a draft and its provider. The A scan found zero project `axiom` or `constant` commands. These were component tests with temporary inputs, without a manifest or an author signature. The global checker remains blocked.

## Source and bytes

Branch `n7-self` at `640ce9724af6210a019363784ef298b64791baf8`. [Manuscript](main.tex#L4483) Git blob `e9aeb648588f8103e9db60d7146b59f3821c38c9`, SHA-256 `984946b7442953d0e189d5e9088f7e8f4a0667b5476371f444b2814eb137aae3`. Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Review hashes below cover the full UTF-8 files. Proposed files use LF with a final newline. The working inputs include their actual line endings. These review hashes do not constitute a manifest.

| Role | Path | SHA-256 |
|---|---|---|
| Input | `HarmonicMap/Statement.lean` | `d241eff9da90b4d9305df269d6819aab5c29f71dfaed7bdfe3844fd1648267f4` |
| Input | `HarmonicMap/SixSphere/SelfEnergy.lean` | `c182f4c71414ec2ad3be4b473a503db190d14e41b4a876342f4f08344107eacf` |
| Input | `HarmonicMap/SixSphere/SelfInitialBounds.lean` | `5197e611e66cf710f65953edf57c09d17202c0ae4988ac9ea8ce2ba5bf15081b` |
| Common | `HarmonicMap/Statement.lean` | `e7781e6c1958732a51a7bdd54a0ebebbfed2d2cfcfbddf2118eaa675a6bbf30f` |
| A | `HarmonicMap/SixSphere/SelfEnergy.lean` | `7191a1825319a535739232730a14a3681f29712f7ea67a43e45d857f22a22b09` |
| A | `HarmonicMap/SixSphere/SelfEnergyProof.lean` | `0dc375a695c00c6e031f8f81cfd5e827444e6728bcc86b3602d4f45db64fc1c9` |
| B | `HarmonicMap/Frozen/PartIII/EnergySelf.lean` | `ab420e60eaf2957b843fd1f90a6f581facb5e8c378cab12037438e77fa55c43d` |
| B | `HarmonicMap/SixSphere/Providers/EnergySelf.lean` | `6ac8c00a8a3ecdd730ae57e3b0f2c0eca90c8112d8c5dbddb9e3780354f211c7` |
| Common | `HarmonicMap/Frozen/PartIII/LinkSelf.lean` | `35a4cb8fbbd76744fb6e3cfa41fd9d0130c8ba4004fd5aef7af7233e10b3ccfd` |
| Common | `HarmonicMap/SixSphere/Providers/LinkSelf.lean` | `7030cfaf93576408ab9e9cd293eab7117ae168dae320f5af06d3797677e65ad5` |
| Common | `HarmonicMap/Frozen/PartIII/MainSelf.lean` | `86173a39a3a273ad1123015ed5330798c0e667b276d748a13d259c6a4a3572cc` |
| Common | `HarmonicMap/SixSphere/Providers/MainSelf.lean` | `ab0502df047ff190106e7bc9a5dc0b927173af3ce3bc5ec82140dcfebe55ee1f` |
| Common | `HarmonicMap/Frozen/PartIII/MainSeven.lean` | `c8ab601aa937ce74f081624814cc8d01e6aec696d06880c8dcba58bc2a9b7350` |
| Common | `HarmonicMap/SixSphere/Providers/MainSeven.lean` | `f177989b151bfa605f8c73691e905b6f79cc849ebfef978a861999bc46ea4cbe` |
