module

public import HarmonicMap.SixSphere.SelfAWDiagonalMatched
public import HarmonicMap.SixSphere.SelfAWDiagonalMeasurable
public import HarmonicMap.SixSphere.SelfAWDiagonalParity
public import HarmonicMap.SixSphere.SelfAWDiagonalExchange
public import HarmonicMap.SixSphere.SelfAWDiagonalMass
public import HarmonicMap.SixSphere.SelfAWDiagonalBound
import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAWProjection
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Termwise integration of the diagonal series

III.4C.2, (4C.2) of `main.tex`. In each positive angular degree
the antipodal pairing is a difference of squared masses. The
weighted sum of the two variances controls every negative part.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- Formula (4C.2) as a sum of signed-height integrals, with the mean removed. -/
theorem self_aw_diagonal_radial {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y₀ α : ℝ) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => I (r t • w) + t • a
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun t η => w (F t η)
    let D := fun t (η : 𝕋) => (⟪conformalField u a (F t η), b⟫ : ℝ)
    let G := fun t (η : 𝕋) => gradNormSq (homExt (y t)) η
    let H := fun t (η : 𝕋) => gradNormSq (homExt w) (F t η)
    let M := fun t => (∫ η : 𝕋, y t η ^ 2 ∂σ) - (∫ η : 𝕋, y t η ∂σ) ^ 2
    let Y := fun n t => harmonicProj 5 (n + 1) (fun η : 𝕋 => y t η)
    let X := fun n t => harmonicProj 5 (n + 1) (D t)
    let E := fun t (η : 𝕋) => (y t η + y (-t) (-(η : 𝔽))) / 2
    let O := fun t (η : 𝕋) => (y t η - y (-t) (-(η : 𝔽))) / 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    let B := fun z => selfWRBc + 1.14 * s z
    let A := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let W := fun z : ℝ => selfWRSixD β Y₀ (z ^ 2)
    let C := fun z : ℝ => selfWRFourC β Y₀ (z ^ 2)
    let k := fun z => 2 * α * z * C z
    let R := fun z => ∫ η, B z * D z η ^ 2 + A z * G z η + selfWRSigma * H z η +
      selfWRPotential z * y z η ^ 2 ∂σ
    let L := fun z => selfWRForm z (∫ η, D z η ∂σ) (∫ η : 𝕋, y z η ∂σ)
    let P := fun z => (W z + 2.625 + 2.15) * M z
    let J := fun z => k z * ((M z - M (-z)) / 4)
    let T := fun (n : ℕ) z => (B z + selfWRSigma / s z) * ‖X n z‖ ^ 2 +
      (selfWRPotential z + ((n : ℝ) + 1) * ((n : ℝ) + 5) * (A z + selfWRSigma / s z) -
        W z - 2.625 - 2.15) * ‖Y n z‖ ^ 2 +
      k z * ⟪harmonicProj 5 (n + 1) (E z), harmonicProj 5 (n + 1) (O z)⟫
    (∀ n, Integrable (T n) ν) ∧
      HasSum (fun n => ∫ z, T n z ∂ν)
        ((∫ z, R z ∂ν) - (∫ z, L z ∂ν) - (∫ z, P z ∂ν) + ∫ z, J z ∂ν) := by
  intro I a b r F w y D G H M Y X E O ν s B A W C k R L P J T
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B s; fun_prop
  have hW : Continuous W := by unfold W selfWRSixD; fun_prop
  have hk : Continuous k := by unfold k C selfWRFourC selfWRFourB; fun_prop
  let p := fun z => |selfWRPotential z - W z - 2.625 - 2.15| + |k z|
  have hp : Continuous p := by
    have hv : Continuous selfWRPotential := by unfold selfWRPotential; fun_prop
    unfold p
    fun_prop
  let N := fun n z => p z * (‖Y n z‖ ^ 2 + ‖Y n (-z)‖ ^ 2)
  have cy : ContinuousOn (fun q : ℝ × 𝕋 => y q.1 q.2) 𝕂 := (self_aw_four_profiles hu e f).2.1
  obtain ⟨im, hm⟩ := self_aw_diagonal_mass a ha (y := fun t (η : 𝕋) => y t η) cy hp
  have hy (z : ℝ) (hz : z ^ 2 ≤ 1) : ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 z hz).inner ℝ contDiffOn_const
  have he (z : ℝ) (hz : 0 < 1 - z ^ 2) (n : ℕ) :
      ⟪harmonicProj 5 (n + 1) (E z), harmonicProj 5 (n + 1) (O z)⟫ =
        (‖Y n z‖ ^ 2 - ‖Y n (-z)‖ ^ 2) / 4 :=
    self_aw_diagonal_parity (hy z (sub_pos.mp hz).le)
      (hy (-z) (by rw [neg_sq]; exact (sub_pos.mp hz).le)) (n + 1)
  have hi : Integrable (fun z => ∑' n, T n z) ν ∧
      (∫ z, ∑' n, T n z ∂ν) =
        (∫ z, R z ∂ν) - (∫ z, L z ∂ν) - (∫ z, P z ∂ν) + ∫ z, J z ∂ν :=
    (self_aw_diagonal_matched hu e f β Y₀ α).2.2.2.2
  rw [← hi.2]
  refine self_aw_diagonal_exchange (N := N) hi.1 im ?_ ?_
  · intro n
    have hx : ContinuousOn (X n) (Icc (-1) 1) := (self_aw_projection hu e b (n + 1)).2.1
    have hy' : ContinuousOn (Y n) (Icc (-1) 1) := (self_aw_projection hu e b (n + 1)).1
    refine (self_aw_diagonal_measurable a ha hx.norm hy'.norm hA hB hW hk n).congr ?_
    filter_upwards [(self_angular_poles a ha).1] with z hz
    unfold T
    rw [he z hz n]
  · filter_upwards [(self_angular_poles a ha).1] with z hz
    have h₁ : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
    have ht := self_aw_diagonal_link hu e f z hz (A z) (B z) selfWRSigma
      (selfWRPotential z) (W z) (k z)
    refine ⟨ht.summable, hm z h₁, fun n => ?_⟩
    unfold T
    rw [he z hz n]
    exact self_aw_diagonal_bound n z (W z) (k z) ‖X n z‖ ‖Y n z‖ ‖Y n (-z)‖ hz

end HarmonicMap
