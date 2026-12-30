module

public import HarmonicMap.SixSphere.SelfXYTwoEnergy
public import HarmonicMap.SixSphere.SelfXYTwoProject
public import HarmonicMap.SixSphere.SelfXYTwoInputs
public import HarmonicMap.SixSphere.SelfXYTwoProduct
public import HarmonicMap.SixSphere.SelfXYTwoMass
public import HarmonicMap.SixSphere.SelfXYTwoReindex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Angular derivative bound for the seventh-column multiplier

III.4C.1, (XY2) of `main.tex`. The raising energy of vector
degree i + 1 goes to scalar degree i + 2, the lowering energy to i.
Their sum costs at most the Dirichlet energy of the whole field.
-/

open MeasureTheory Metric
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The normalized error bound for a mean-free array with the prescribed rotations. -/
theorem self_xy_two_weighted {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2.27) {a : 𝔽} (ha : ‖a‖ = 1)
    (C : Fin 6 → 𝓛) (h₀ : ∀ k, (sphericalHarmonic 5 0).starProjection (C k) = 0)
    (hc : ∀ i k, (sphericalHarmonic 5 (i + 1)).starProjection (C k) =
      u • harmonicProj 5 (i + 1) (fun η => B η k) -
        harmonicProj 5 (i + 1) (fun η => currentOperator B η k)) :
    ‖sphereMul 5 a (selfModeContract C)‖ ^ 2 ≤
      1.5 * ∫ η : 𝕋, gradNormSq (homExt B) η ∂σ := by
  let b := fun (i : ℕ) (k : Fin 6) => harmonicProj 5 (i + 1) fun η => B η k
  let p := fun i => ∑ k, degreeStep 5 (i + 2) k (b i k)
  let q := fun i => ∑ k, degreeStep 5 i k (b i k)
  let A := fun i => selfXYRaise i * ‖p i‖ ^ 2
  let L := fun i => selfXYLower i * ‖q i‖ ^ 2
  let E := fun i => sphericalEigenvalue 5 (i + 1) * ∑ k, ‖b i k‖ ^ 2
  let F := fun n => (if 2 ≤ n then A (n - 2) else 0) + L n
  have ha' (i) : 0 ≤ A i := by unfold A selfXYRaise; positivity
  have hl (i) : 0 ≤ L i := by unfold L selfXYLower; positivity
  have hb (i k) : b i k ∈ sphericalHarmonic 5 (i + 1) := harmonicProj_mem _ _ _
  have he : HasSum E (∫ η : 𝕋, gradNormSq (homExt B) η ∂σ) := self_xy_two_energy hB
  obtain ⟨hs, ht⟩ := self_xy_two_reindex A L E ha' hl he.summable
    (fun i => self_xy_two_mass i (hb i))
  have hn (i) : 0 ≤ F i := by
    refine add_nonneg ?_ (hl _)
    split
    · exact ha' _
    · exact le_rfl
  rw [← he.tsum_eq]
  refine (self_xy_two_product ha _ F hs hn ?_).trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  intro i
  have h := self_xy_two_project hB u C h₀ hc i
  dsimp only at h
  rw [h]
  exact self_xy_two_inputs p q i hu hu'

end HarmonicMap
