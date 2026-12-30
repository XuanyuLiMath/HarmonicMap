module

public import HarmonicMap.SixSphere.SelfWJRadial
import HarmonicMap.SixSphere.SelfAWDiagonalProfiles
import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The angular spread estimate with the first three degrees separated

III.4G.4 of `main.tex`. The angular series in Section 4E.1 recovers the
gradient and variance in (4C.2). Retain the first diagonal, the
spread cost and the odd part of the second mode separately.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

private theorem wz_spread_split {ν : Measure ℝ} {P H Z Q M : ℝ → ℝ}
    (ih : Integrable H ν) (iz : Integrable Z ν) (iq : Integrable Q ν) (im : Integrable M ν)
    (hp : ∀ z, P z = H z - Z z + Q z + 82 * M z) :
    (∫ z, H z ∂ν) - (∫ z, Z z ∂ν) + (∫ z, Q z ∂ν) + 82 * (∫ z, M z ∂ν) =
      ∫ z, P z ∂ν := by
  have hi : Integrable (fun z => H z - Z z) ν := ih.sub iz
  have hj : Integrable (fun z => H z - Z z + Q z) ν := hi.add iq
  rw [← integral_sub ih iz, ← integral_add hi iq, ← integral_const_mul,
    ← integral_add hj (im.const_mul 82)]
  exact integral_congr_ae (ae_of_all _ fun z => (hp z).symm)

/-- The centered multiplier comparison with the full angular energy on the right. -/
theorem self_wz_spread {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => I (r t • w) + t • a
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun t η => w (F t η)
    let M := 75 * Real.pi / 256
    let m₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let T := (Real.sqrt 6 / (7 * M)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - m₀)
    let p := 52 * ‖T‖ / 6.85
    let s := fun z : ℝ => 1 - z ^ 2
    let A := fun z : ℝ => 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let L := fun n : ℕ => (n : ℝ) * (n + 4)
    let W := fun n z => selfWRPotential z + L n * (A z + selfWRSigma / s z)
    let m := fun i z => ‖harmonicProj 5 i (fun η : 𝕋 => y z η)‖ ^ 2
    let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫
    let Y := fun z => ∫ η : 𝕋, y z η ∂σ
    let C := fun z => 54 * r z * (∫ η : 𝕋, θ η * (y z η - Y z) ^ 2 ∂σ)
    let O := fun z (η : 𝕋) => (y z η - y (-z) (-(η : 𝔽))) / 2
    let X := fun z (η : 𝕋) => (⟪conformalField u a (F z η), b⟫ : ℝ)
    let D := fun z => (selfWRBc + 1.14 * s z + selfWRSigma / s z) *
      ‖harmonicProj 5 2 (X z)‖ ^ 2
    let U := fun (n : ℕ) z => 3 * L (n + 4) * m (n + 4) z
    let H := fun (n : ℕ) z => W (n + 1) z * m (n + 1) z
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let E := fun z => (A z + selfWRSigma / s z) *
      (∫ η : 𝕋, gradNormSq (homExt (y z)) η ∂σ) +
      selfWRPotential z * ((∫ η : 𝕋, y z η ^ 2 ∂σ) - (∫ η : 𝕋, y z η ∂σ) ^ 2)
    let Z := fun z => 8.62 * p * r z * m 1 z
    let Q := fun z => (22.49 + 53.31 * s z + 9.34 / s z - 14 * r z) * m 2 z
    p ≤ 1 →
    Integrable E ν ∧ Integrable (H 0) ν ∧ Integrable D ν ∧ Integrable Q ν ∧
      (∫ z, H 0 z ∂ν) - (∫ z, Z z ∂ν) + (∫ z, Q z ∂ν) + 82 * (∫ z, m 3 z ∂ν) +
        (∑' n, ∫ z, U n z ∂ν) + 36 * (∫ z, ‖harmonicProj 5 2 (O z)‖ ^ 2 ∂ν) ≤
      (∫ z, E z ∂ν) + (∫ z, C z ∂ν) + ∫ z, D z ∂ν := by
  intro I a b r F w y M m₀ T p s A L W m θ Y C O X D U H ν E Z Q hp
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have ca : Continuous A := by unfold A; fun_prop
  have cv : Continuous selfWRPotential := by unfold selfWRPotential; fun_prop
  have ha' (z : ℝ) (hz : 0 < 1 - z ^ 2) : 0 ≤ A z := by
    unfold A
    linarith only [hz]
  have hs (z : ℝ) (hz : 0 < 1 - z ^ 2) : ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 z (sub_pos.mp hz).le).inner ℝ contDiffOn_const
  have hj (n) : ContinuousOn (fun z => harmonicProj 5 n (fun η : 𝕋 => y z η)) (Icc (-1) 1) :=
    (self_aw_projection hu e b n).1
  have hm (n) : ContinuousOn (m n) (Icc (-1) 1) := (hj n).norm.pow 2
  obtain ⟨hy, -, hg, -⟩ := self_aw_diagonal_profiles hu e f
  obtain ⟨iE, iH, hH⟩ := self_wj_exchange a ha (y := y) hy hg hs hj ca cv
    (show 0 ≤ selfWRSigma by norm_num [selfWRSigma]) ha'
  have i₀ : Integrable (H 0) ν := iH 0
  have heq : (∑' n, ∫ z, H n z ∂ν) = ∫ z, E z ∂ν := hH.tsum_eq
  have iD : Integrable D ν := by
    have cb : Continuous fun z => selfWRBc + 1.14 * s z := by unfold s; fun_prop
    exact self_wj_integrable a ha cb ((self_aw_projection hu e b 2).2.1.norm.pow 2) selfWRSigma
  have iQ : Integrable Q ν := by
    have cq : Continuous fun z => 22.49 + 53.31 * s z - 14 * r z := by unfold s r; fun_prop
    refine (self_wj_integrable a ha cq (hm 2) 9.34).congr (ae_of_all _ fun z => ?_)
    dsimp only [Q, s]
    rw [sub_add_eq_add_sub]
  have iZ : Integrable Z ν := by
    have cr : Continuous fun z => 8.62 * p * r z := by unfold r; fun_prop
    exact self_pair_integrable a ha (cr.continuousOn.mul (hm 1))
  let P := fun z => (W 1 z - 8.62 * p * r z) * m 1 z + Q z + 82 * m 3 z
  have hP := wz_spread_split (P := P) i₀ iZ iQ (self_pair_integrable a ha (hm 3))
    (fun z => by unfold P H Z; rw [sub_mul])
  refine ⟨iE, i₀, iD, iQ, ?_⟩
  rw [hP, ← heq]
  exact (self_wj_radial hu hA hp).2.2

end HarmonicMap
