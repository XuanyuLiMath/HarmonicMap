module

public import HarmonicMap.Defs.HarmonicLadder
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Linarith

/-!
# Estimates for multiplication by a coordinate in low degrees

`main.tex` lines 602–647 for `d = 5`, derived from the structure `HarmonicLadder` instead of the
matrix elements `b_l` of an explicit basis. The constants are those of the paper:
`3 / 200 + 9 / 50` (line 612), `11 / 24` (line 628), `3 / 64` and `7 / 320` (line 639).
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap.HarmonicLadder

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {H : ℕ → Submodule ℝ 𝓗}
  {m : 𝓗 →L[ℝ] 𝓗}

/-- `‖down φ‖² ≤ (1 / 6) ‖φ‖²` on degree one (`x` against constants). -/
theorem down_one_le (hm : HarmonicLadder 5 H m) {φ p q : 𝓗} (hφ : φ ∈ H 1) (hp : p ∈ H 2)
    (hq : q ∈ H 0) (hpq : m φ = p + q) : ‖q‖ ^ 2 ≤ 1 / 6 * ‖φ‖ ^ 2 := by
  sorry

/-- `‖up φ‖² ≤ (5 / 24) ‖φ‖²` on degree one (`b_1² ≤ 5 / 24`, `main.tex` line 607). -/
theorem up_one_le (hm : HarmonicLadder 5 H m) {φ p q : 𝓗} (hφ : φ ∈ H 1) (hp : p ∈ H 2)
    (hq : q ∈ H 0) (hpq : m φ = p + q) : ‖p‖ ^ 2 ≤ 5 / 24 * ‖φ‖ ^ 2 := by
  sorry

/-- `‖down φ‖² ≤ (5 / 24) ‖φ‖²` on degree two, the adjoint of `up_one_le`. -/
theorem down_two_le (hm : HarmonicLadder 5 H m) {φ p q : 𝓗} (hφ : φ ∈ H 2) (hp : p ∈ H 3)
    (hq : q ∈ H 1) (hpq : m φ = p + q) : ‖q‖ ^ 2 ≤ 5 / 24 * ‖φ‖ ^ 2 := by
  sorry

/-- `‖up φ‖² ≤ (9 / 40) ‖φ‖²` on degree two (`b_2² ≤ 9 / 40`, `main.tex` line 607). -/
theorem up_two_le (hm : HarmonicLadder 5 H m) {φ p q : 𝓗} (hφ : φ ∈ H 2) (hp : p ∈ H 3)
    (hq : q ∈ H 1) (hpq : m φ = p + q) : ‖p‖ ^ 2 ≤ 9 / 40 * ‖φ‖ ^ 2 := by
  sorry

/-- `‖x φ‖² ≤ (11 / 24) ‖φ‖²` on degree three (`main.tex` line 628). -/
theorem norm_sq_three_le (hm : HarmonicLadder 5 H m) {φ : 𝓗} (hφ : φ ∈ H 3) :
    ‖m φ‖ ^ 2 ≤ 11 / 24 * ‖φ‖ ^ 2 := by
  sorry

/-- The degree-two facts of `main.tex` lines 611–612: with `x φ = p + q`, `q` of degree one,
`‖x φ‖² = ‖φ‖² / 10 + 8 ‖q‖² / 5`, and the degree-four part `p'` of `x² φ` satisfies
`‖p'‖² ≤ (3 / 200) ‖φ‖² + (9 / 50) ‖q‖²`. -/
theorem up_up_two_le (hm : HarmonicLadder 5 H m) {φ p q p' q' : 𝓗} (hφ : φ ∈ H 2)
    (hp : p ∈ H 3) (hq : q ∈ H 1) (hpq : m φ = p + q) (hp' : p' ∈ H 4) (hq' : q' ∈ H 2)
    (hpq' : m p = p' + q') :
    ‖m φ‖ ^ 2 = 1 / 10 * ‖φ‖ ^ 2 + 8 / 5 * ‖q‖ ^ 2 ∧
      ‖p'‖ ^ 2 ≤ 3 / 200 * ‖φ‖ ^ 2 + 9 / 50 * ‖q‖ ^ 2 := by
  sorry

variable [∀ j, (H j).HasOrthogonalProjection]

/-- **The quadratic moment** (`main.tex` lines 614–634, even and odd parts together). For `g`
orthogonal to degrees zero and one, with the weighted tail `9 W₃ + 20 W₄ + 33 W₅ + 48 W_{≥ 6} ≤ F`,
`W_j = ‖Π_j g‖²`:
`‖x g‖² ≤ (23 / 200) ‖g‖² + (89 / 50) ‖Π₁(x g)‖² + F / 10`. -/
theorem quadratic_le (hm : HarmonicLadder 5 H m) {g : 𝓗} (h0 : ∀ φ ∈ H 0, ⟪φ, g⟫ = 0)
    (h1 : ∀ φ ∈ H 1, ⟪φ, g⟫ = 0) {F : ℝ}
    (hF : 9 * ‖(H 3).orthogonalProjectionOnto g‖ ^ 2 + 20 * ‖(H 4).orthogonalProjectionOnto g‖ ^ 2
      + 33 * ‖(H 5).orthogonalProjectionOnto g‖ ^ 2
      + 48 * (‖g‖ ^ 2 - ‖(H 2).orthogonalProjectionOnto g‖ ^ 2
        - ‖(H 3).orthogonalProjectionOnto g‖ ^ 2 - ‖(H 4).orthogonalProjectionOnto g‖ ^ 2
        - ‖(H 5).orthogonalProjectionOnto g‖ ^ 2) ≤ F) :
    ‖m g‖ ^ 2 ≤ 23 / 200 * ‖g‖ ^ 2 + 89 / 50 * ‖(H 1).orthogonalProjectionOnto (m g)‖ ^ 2
      + 1 / 10 * F := by
  sorry

/-- **The cubic coupling** (`main.tex` lines 636–647): `⟨x² v, g⟩² ≤ (3 / 64) ‖v‖² ‖Π₃ g‖²` for
`v` of degree one and `g` orthogonal to degree one. -/
theorem cubic_le (hm : HarmonicLadder 5 H m) {v g : 𝓗} (hv : v ∈ H 1)
    (h1 : ∀ φ ∈ H 1, ⟪φ, g⟫ = 0) :
    ⟪m (m v), g⟫ ^ 2 ≤ 3 / 64 * ‖v‖ ^ 2 * ‖(H 3).orthogonalProjectionOnto g‖ ^ 2 := by
  sorry

/-- **The cubic coupling, transverse case** (`main.tex` lines 637–640): if `x v` has no constant
part, the constant improves to `7 / 320`. -/
theorem cubic_le_of_orthogonal (hm : HarmonicLadder 5 H m) {v g : 𝓗} (hv : v ∈ H 1)
    (hv0 : ∀ φ ∈ H 0, ⟪φ, m v⟫ = 0) (h1 : ∀ φ ∈ H 1, ⟪φ, g⟫ = 0) :
    ⟪m (m v), g⟫ ^ 2 ≤ 7 / 320 * ‖v‖ ^ 2 * ‖(H 3).orthogonalProjectionOnto g‖ ^ 2 := by
  sorry

end HarmonicMap.HarmonicLadder
