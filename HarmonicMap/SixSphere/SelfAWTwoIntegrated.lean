module

public import HarmonicMap.SixSphere.SelfAWTwoPoint
public import HarmonicMap.SixSphere.SelfAWTwoHeight
import Mathlib.Tactic.FunProp

/-!
# Integrated degree-two bound

III.4C.3 of `main.tex`. The fields V, L, D are the weak degree-two
projection and the normalized raising and lowering coordinates,
respectively. The last integral is the squared-source term of (4C.6).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem aw_two_cost_continuous {V L D : ℝ → E}
    (hV : ContinuousOn V (Icc (-1) 1)) (hL : ContinuousOn L (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1)) (θ : E) (b Y α k p : ℝ) :
    let H := fun z : ℝ =>
      let U := (1 / 2 : ℝ) • (V z + V (-z))
      let W := (1 / 2 : ℝ) • (V z - V (-z))
      let S := (1 / 2 : ℝ) • (L z - L (-z))
      let R := (1 / 2 : ℝ) • (L z + L (-z)) - (k / 54) • θ
      let Q := (1 / 2 : ℝ) • (D z + D (-z))
      let T := (1 / 2 : ℝ) • (D z - D (-z))
      let x := z ^ 2
      let r := Real.sqrt (1 - x)
      let M := selfWRSixR b Y
      let l := α ^ 2
      let qE := (31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3) * M + (395 - 76.5 * x) * l * x
      let qO := (70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3) * M + (417 - 134.5 * x) * l * x
      1.30 * r * ‖S‖ ^ 2 + 5 * ‖R‖ ^ 2 + 11 * (‖Q‖ ^ 2 + ‖T‖ ^ 2) +
        r * ((qE + 37 * p ^ 2) * ‖U‖ ^ 2 + (qO + 52 * p ^ 2) * ‖W‖ ^ 2)
    ContinuousOn H (Icc (-1) 1) := by
  intro H
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hV' := hV.comp' continuous_neg.continuousOn hn
  have hL' := hL.comp' continuous_neg.continuousOn hn
  have hD' := hD.comp' continuous_neg.continuousOn hn
  have hU := (continuousOn_const (c := (1 / 2 : ℝ))).smul (hV.add hV')
  have hW := (continuousOn_const (c := (1 / 2 : ℝ))).smul (hV.sub hV')
  have hS := (continuousOn_const (c := (1 / 2 : ℝ))).smul (hL.sub hL')
  have hR := ((continuousOn_const (c := (1 / 2 : ℝ))).smul (hL.add hL')).sub
    (continuousOn_const (c := (k / 54) • θ))
  have hQ := (continuousOn_const (c := (1 / 2 : ℝ))).smul (hD.add hD')
  have hT := (continuousOn_const (c := (1 / 2 : ℝ))).smul (hD.sub hD')
  have hr : ContinuousOn (fun z => Real.sqrt (1 - z ^ 2)) (Icc (-1 : ℝ) 1) := by fun_prop
  have he : ContinuousOn (fun z => (31 - 20 * z ^ 2 + 18 * (z ^ 2) ^ 2 -
      6.5 * (z ^ 2) ^ 3) * selfWRSixR b Y + (395 - 76.5 * z ^ 2) * α ^ 2 * z ^ 2 +
      37 * p ^ 2) (Icc (-1 : ℝ) 1) := by fun_prop
  have ho : ContinuousOn (fun z => (70 - 47 * z ^ 2 + 29 * (z ^ 2) ^ 2 -
      6 * (z ^ 2) ^ 3) * selfWRSixR b Y + (417 - 134.5 * z ^ 2) * α ^ 2 * z ^ 2 +
      52 * p ^ 2) (Icc (-1 : ℝ) 1) := by fun_prop
  exact (((((continuousOn_const (c := (1.30 : ℝ))).mul hr).mul (hS.norm.pow 2)).add
      ((continuousOn_const (c := (5 : ℝ))).mul (hR.norm.pow 2))).add
      ((continuousOn_const (c := (11 : ℝ))).mul ((hQ.norm.pow 2).add (hT.norm.pow 2)))).add
    (hr.mul ((he.mul (hU.norm.pow 2)).add (ho.mul (hW.norm.pow 2))))

/-- Both signed interactions integrated in the height variable. -/
theorem self_aw_two_integrated (a : 𝔼) (ha : ‖a‖ = 1) {V L D : ℝ → E}
    {y : ℝ → ℝ} (hV : ContinuousOn V (Icc (-1) 1)) (hL : ContinuousOn L (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (θ : E) (hθ : ‖θ‖ ≤ 1) (b Y α : ℝ) {k p : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 7.114 * p) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun t : ℝ => 2 * Real.sqrt (1 - t ^ 2) *
      ((selfAWC (-1) b Y (t ^ 2) - α * t * selfAWU (-1) (t ^ 2)) *
        ⟪(1 / 2 : ℝ) • L t, V t⟫ +
       (selfAWC 7 b Y (t ^ 2) - α * t * selfAWU 7 (t ^ 2)) *
        ⟪(Real.sqrt 3 / 2) • D t, V t⟫ + k * y t * ⟪θ, V t⟫)
    let H := fun z : ℝ =>
      let U := (1 / 2 : ℝ) • (V z + V (-z))
      let W := (1 / 2 : ℝ) • (V z - V (-z))
      let S := (1 / 2 : ℝ) • (L z - L (-z))
      let R := (1 / 2 : ℝ) • (L z + L (-z)) - (k / 54) • θ
      let Q := (1 / 2 : ℝ) • (D z + D (-z))
      let T := (1 / 2 : ℝ) • (D z - D (-z))
      let x := z ^ 2
      let r := Real.sqrt (1 - x)
      let M := selfWRSixR b Y
      let l := α ^ 2
      let qE := (31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3) * M + (395 - 76.5 * x) * l * x
      let qO := (70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3) * M + (417 - 134.5 * x) * l * x
      1.30 * r * ‖S‖ ^ 2 + 5 * ‖R‖ ^ 2 + 11 * (‖Q‖ ^ 2 + ‖T‖ ^ 2) +
        r * ((qE + 37 * p ^ 2) * ‖U‖ ^ 2 + (qO + 52 * p ^ 2) * ‖W‖ ^ 2)
    let A := fun z => (y z + y (-z)) / 2 + selfAWC (-1) b Y (z ^ 2) / 108
    let B := fun z => (y z - y (-z)) / 2 - α * z * selfAWU (-1) (z ^ 2) / 108
    let G := fun z => 50.61 / 37 * A z ^ 2 + 50.61 / 52 * B z ^ 2
    Integrable P ν ∧ Integrable H ν ∧
      |∫ z, P z ∂ν| ≤ (∫ z, H z ∂ν) + ∫ z, G z ∂ν := by
  intro ν P H A B G
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hy' := hy.comp' continuous_neg.continuousOn hn
  have hc (i : ℝ) : ContinuousOn (fun z => selfAWC i b Y (z ^ 2)) (Icc (-1) 1) := by
    unfold selfAWC selfWRSixA
    fun_prop
  have hu (i : ℝ) : ContinuousOn (fun z => selfAWU i (z ^ 2)) (Icc (-1) 1) := by
    unfold selfAWU selfWRU
    fun_prop
  have ip : Integrable P ν := self_pair_integrable a ha (by unfold P; fun_prop)
  have ih : Integrable H ν := self_pair_integrable a ha
    (aw_two_cost_continuous hV hL hD θ b Y α k p)
  have ha' : ContinuousOn A (Icc (-1) 1) :=
    ((hy.add hy').div_const 2).add ((hc (-1)).div_const 108)
  have hb' : ContinuousOn B (Icc (-1) 1) :=
    ((hy.sub hy').div_const 2).sub
      ((((continuousOn_const (c := α)).mul continuousOn_id).mul (hu (-1))).div_const 108)
  have ig : Integrable G ν := self_pair_integrable a ha
    (((continuousOn_const (c := (50.61 / 37 : ℝ))).mul (ha'.pow 2)).add
     ((continuousOn_const (c := (50.61 / 52 : ℝ))).mul (hb'.pow 2)))
  exact ⟨ip, ih, self_aw_two_height a ha
    (fun z hz => self_aw_two_point V L D θ hθ y b Y α z hz hk hk') ip ih ig⟩

end HarmonicMap
