module

public import HarmonicMap.SixSphere.SelfECGamma
public import HarmonicMap.SixSphere.SelfECProduct
public import HarmonicMap.SixSphere.SelfECExpand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Removing the even radial cubic

III.5G.1 of `main.tex`. The signed correction is retained in the
angular pairing. Use only the two completed squares of (5A.2),
leaving the additional nonnegative lowering term untouched.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓛" => Lp ℝ 2 σ

/-- The pointwise deduction (EC2) and the signed term (EC1) on the original witnesses. -/
theorem self_ec_point (b v : 𝔽) {r z : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hz : z ^ 2 = 1 - r ^ 2)
    {B T : Fin 6 → 𝓛} (hb : ∀ k, B k ∈ sphericalHarmonic 5 2)
    (ht : ∀ k, T k ∈ sphericalHarmonic 5 2)
    (F : 𝔽 → 𝔽) (hF : Continuous fun w : 𝕋 => F w)
    (S₀ S N X Y : 𝕄) (h p : ℝ) (hs₀ : S₀ᵀ = S₀) (ht₀ : S₀.trace = 0)
    (hs : Sᵀ = S) (htr : S.trace = 0) (hn : Nᵀ = -N)
    (hx : Xᵀ = X) (hx₀ : X.trace = 0)
    (ho : ∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
      (∫ w : 𝕋, ⟪degreePart 5 3 F w - selfAKLower X w, selfAKLower U w⟫ ∂σ) = 0)
    {η : ℝ} (hη : 0 < η) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := (51.8925 * r - 4.7175 * r ^ 3) • b +
      ((-298.03125) * r + 27.09375 * r ^ 3) • v
    let L := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B k))
    let A := g / r ^ 2 * (0.30 * (∑ k, ‖T k‖ ^ 2) +
      3.1 * ((∑ k, ‖B k‖ ^ 2) - 0.5 * ‖L‖ ^ 2))
    let I := fun D => selfPairLeft 2 z 0 J M (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) B D T
    let D₀ := fun k => harmonicProj 5 3 (fun w : 𝕋 => F w k)
    let K := (54 : ℝ) • S₀
    let W := K - (selfAKRatio z / 2) • S
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let R := selfAKProduct K P
    let a := Real.sqrt 3 * (1 / 2)
    let Q := selfAKLowerSquare X Y W a + selfAKComplementSquare (degreePart 5 3 F) R X Y
    let Γ := (54 * Real.sqrt 3 / 2 - (Real.sqrt 3 / 4) * selfAKRatio z) / 150
    let γ := -Real.sqrt 3 / 600 * selfAKRatio z
    let U := Γ • S₀ + γ • (S - S₀)
    let C := fun k => harmonicProj 5 3 (fun w : 𝕋 => selfAKLower U w k)
    ‖K‖ ≤ 7.114 * p →
    (∫ w, ⟪R w - selfAKLower Y w, selfAKLower Y w⟫ ∂σ) = 0 →
    -I C - (0.684 * p ^ 2 * r / η * ‖P‖ ^ 2 + (1 + η) * A) ≤ r * Q + I D₀ := by
  intro g J M L A I D₀ K W P R a Q Γ γ U C hk ho'
  have hK : Kᵀ = K := by simp [K, hs₀]
  have hK₀ : K.trace = 0 := by simp [K, ht₀]
  have hw : Wᵀ = W := by simp [W, hK, hs]
  have hw₀ : W.trace = 0 := by simp [W, hK₀, htr]
  have hR : MemLp R 2 σ :=
    self_ak_degree_mem (fun w => selfAKTheta K w • selfAKLinear P w) 3
  have hprod : (∫ w, ‖R w‖ ^ 2 ∂σ) / 100 ≤ 0.684 * p ^ 2 * ‖P‖ ^ 2 :=
    self_ec_product K S N hK hK₀ hs htr hn h hk
  have hc : r * ((∫ w, ‖R w‖ ^ 2 ∂σ) / 100) / η ≤
      0.684 * p ^ 2 * r / η * ‖P‖ ^ 2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hr.le) hη.le).trans_eq ?_
    ring
  have hγ : (a / 150) • (fun k => harmonicProj 5 3 (fun w : 𝕋 => selfAKLower W w k)) =
      C := self_ec_gamma S₀ S z
  rw [← hγ]
  refine le_trans (sub_le_sub_left (add_le_add_left hc ((1 + η) * A)) _) ?_
  exact self_ec_expand b v hr hr' hz hb ht F hF X W hx hx₀ hw hw₀ ho R hR Y ho' a hη

end HarmonicMap
