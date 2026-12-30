module

public import HarmonicMap.Sphere.CurrentOperator

/-!
# Angular mass starting in degree four

III.4E.1, `main.tex` lines 15108–15155. Removing the first four
angular projections leaves all higher degrees unchanged. Parseval
then identifies their mass with the squared norm of the residual.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

/-- Projections of the residual after removing degrees zero through three. -/
theorem self_wj_residual (y : 𝓛) (i : ℕ) :
    let X := fun k => (sphericalHarmonic 5 k).starProjection y
    let R := y - X 0 - X 1 - X 2 - X 3
    (sphericalHarmonic 5 i).starProjection R = if i < 4 then 0 else X i := by
  intro X R
  have hp (k : ℕ) : (sphericalHarmonic 5 i).starProjection (X k) =
      if i = k then X i else 0 := by
    have hk : X k ∈ sphericalHarmonic 5 k := Submodule.starProjection_apply_mem _ _
    split
    · next h =>
        subst k
        exact Submodule.starProjection_eq_self_iff.mpr hk
    · next h =>
        rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
        exact fun x hx => sphericalHarmonic_orthogonalFamily 5 h ⟨x, hx⟩ ⟨X k, hk⟩
  unfold R
  simp only [map_sub, hp]
  split_ifs <;> first | omega | simp [X]

/-- The sum of squared norms of all projections in degrees at least four. -/
theorem self_wj_parseval (y : 𝓛) :
    let X := fun i => (sphericalHarmonic 5 i).starProjection y
    let R := y - X 0 - X 1 - X 2 - X 3
    HasSum (fun n : ℕ => ‖X (n + 4)‖ ^ 2) (‖R‖ ^ 2) := by
  intro X R
  have hp (i : ℕ) : (sphericalHarmonic 5 i).starProjection R =
      if i < 4 then 0 else X i := self_wj_residual y i
  have hs : HasSum (fun i => ‖(sphericalHarmonic 5 i).starProjection R‖ ^ 2) (‖R‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hasSum_inner_starProjection (d := 5) R R
  have hz : (∑ i ∈ Finset.range 4, ‖(sphericalHarmonic 5 i).starProjection R‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hp, ite_eq_left (Finset.mem_range.mp hi), norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have ht := (hasSum_nat_add_iff' 4).mpr hs
  rw [hz, sub_zero] at ht
  refine ht.congr_fun fun n => ?_
  rw [hp, ite_eq_right (by omega : ¬n + 4 < 4)]

end HarmonicMap
