module

public import HarmonicMap.SixSphere.SelfAWFourLink
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extracting the degree-two interaction

III.4C.2–3 of `main.tex`, (4C.4) and (AW2). The summand at index
one has rotation eigenvalues −1 and 7. Together with the mean pairing
from (4C.3) it gives the integrand estimated in (AW2).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

/-- Separate the weak degree-two term from the first degree and the tail. -/
theorem self_aw_two_extraction {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y α k : ℝ) (θ : 𝓛) (z : ℝ) (hz : z ^ 2 ≤ 1) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let y := fun z (η : 𝕋) => (⟪U z η, b⟫ : ℝ)
    let b₁ := fun z (i : Fin 6) (η : 𝕋) => (⟪U z η, f i.castSucc⟫ : ℝ) - (η : 𝔽) i
    let Q := fun n m z => ∑ i, degreeStep 5 (n + 1) i (harmonicProj 5 m (b₁ z i))
    let V := fun n z => harmonicProj 5 (n + 1) (y z)
    let C := fun i z => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let T := fun (n : ℕ) z => C (-(n : ℝ)) z * ⟪Q n n z, V n z⟫ +
      C ((n : ℝ) + 6) z * ⟪Q n (n + 2) z, V n z⟫
    let L := fun t => (2 : ℝ) • Q 1 1 t
    let D := fun t => (Real.sqrt 3 / 2)⁻¹ • Q 1 3 t
    let P := fun t => 2 * r t *
      (C (-1) t * ⟪(1 / 2 : ℝ) • L t, V 1 t⟫ +
        C 7 t * ⟪(Real.sqrt 3 / 2) • D t, V 1 t⟫ +
        k * (∫ η, y t η ∂σ) * ⟪θ, V 1 t⟫)
    2 * r z * (∑' n, T n z) + 2 * r z * k * (∫ η, y z η ∂σ) * ⟪θ, V 1 z⟫ =
      P z + 2 * r z * (T 0 z + ∑' n : ℕ, T (n + 2) z) := by
  intro B a b r U y b₁ Q V C T L D P
  have hs : Summable (fun n => T n z) := (self_aw_four_link hu e f β Y α z hz).1
  have hL : (1 / 2 : ℝ) • L z = Q 1 1 z := by
    unfold L
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have hD : (Real.sqrt 3 / 2) • D z = Q 1 3 z := smul_inv_smul₀ (by positivity) _
  have hT : T 1 z = C (-1) z * ⟪Q 1 1 z, V 1 z⟫ + C 7 z * ⟪Q 1 3 z, V 1 z⟫ := by
    unfold T
    rw [Nat.cast_one, show (1 : ℝ) + 6 = 7 by norm_num]
  unfold P
  rw [hL, hD, ← hT, ← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  ring

end HarmonicMap
