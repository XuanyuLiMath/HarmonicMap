module

public import HarmonicMap.SixSphere.SelfWJAngular
public import HarmonicMap.SixSphere.SelfWJCentered
public import HarmonicMap.SixSphere.SelfWJEnergy
import Mathlib.Tactic.Positivity

/-!
# The smooth angular comparison for the spread matrix

III.4E.1 of `main.tex`. Recover the centered term of (AX5) without
any restriction on the rank or norm of the spread matrix.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem wj_slice_series (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    {p : ℝ} (hk : 54 * ‖S‖ ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {z : ℝ} (hz : 0 < 1 - z ^ 2) {y : 𝔽 → ℝ} (h : MemLp (fun η : 𝕋 => y η) 2 σ)
    (hL : Summable (fun n : ℕ => ((n : ℝ) + 4) * (n + 8) *
      ‖harmonicProj 5 (n + 4) (fun η : 𝕋 => y η)‖ ^ 2)) :
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let L := fun n : ℕ => (n : ℝ) * (n + 4)
    let W := fun n => selfWRPotential z + L n * (A + selfWRSigma / s)
    let m := fun i => ‖harmonicProj 5 i (fun η : 𝕋 => y η)‖ ^ 2
    let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S η⟫
    let Y := ∫ η : 𝕋, y η ∂σ
    (W 1 - 8.62 * p * r) * m 1 + (22.49 + 53.31 * s + 9.34 / s - 14 * r) * m 2 +
      82 * m 3 + (∑' n : ℕ, 3 * L (n + 4) * m (n + 4)) ≤
      W 1 * m 1 + W 2 * m 2 + W 3 * m 3 + (∑' n : ℕ, W (n + 4) * m (n + 4)) +
        54 * r * (∫ η, θ η * (y η - Y) ^ 2 ∂σ) := by
  intro s r A L W m θ Y
  obtain ⟨T, hs', ht', hn, he⟩ := self_wj_normalize S hs ht
  have e (i) : (sphericalHarmonic 5 i).starProjection (h.toLp _) =
      harmonicProj 5 i (fun η : 𝕋 => y η) := (harmonicProj_of_ae_eq h.coeFn_toLp.symm).symm
  let X := fun i => (sphericalHarmonic 5 i).starProjection (h.toLp _)
  let Y' := h.toLp _ - X 0
  let m' := fun i => ‖X i‖ ^ 2
  have hm : m = m' := funext fun i => congrArg (fun v => ‖v‖ ^ 2) (e i).symm
  have hL' : Summable (fun n : ℕ => ((n : ℝ) + 4) * (n + 8) * m' (n + 4)) := by
    rw [← hm]
    exact hL
  have q : r * (54 * ‖S‖ * (∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * Y' η * Y' η ∂σ)) =
      54 * r * (∫ η, θ η * (y η - Y) ^ 2 ∂σ) := self_wj_centered S T he h r
  rw [hm, ← q]
  exact self_wj_angular T hs' ht' hn (show 0 ≤ 54 * ‖S‖ by positivity) hk hp hp' hz
    (h.toLp _) hL'

/-- The weak potential and angular energy absorb the first multiplier of (4C.3). -/
theorem self_wj_slice (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    {p : ℝ} (hk : 54 * ‖S‖ ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {z : ℝ} (hz : 0 < 1 - z ^ 2) {y : 𝔽 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) :
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let L := fun n : ℕ => (n : ℝ) * (n + 4)
    let W := fun n => selfWRPotential z + L n * (A + selfWRSigma / s)
    let m := fun i => ‖harmonicProj 5 i (fun η : 𝕋 => y η)‖ ^ 2
    let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S η⟫
    let Y := ∫ η : 𝕋, y η ∂σ
    let M := (∫ η : 𝕋, y η ^ 2 ∂σ) - Y ^ 2
    let G := ∫ η : 𝕋, gradNormSq (homExt y) η ∂σ
    (W 1 - 8.62 * p * r) * m 1 + (22.49 + 53.31 * s + 9.34 / s - 14 * r) * m 2 +
      82 * m 3 + (∑' n : ℕ, 3 * L (n + 4) * m (n + 4)) ≤
      (A + selfWRSigma / s) * G + selfWRPotential z * M +
        54 * r * (∫ η, θ η * (y η - Y) ^ 2 ∂σ) := by
  intro s r A L W m θ Y M G
  have h := memLp_sphere_of_continuousOn_homExt 5 y hy.continuousOn
  obtain ⟨hL, hG⟩ := self_wj_energy hy (A + selfWRSigma / s) (selfWRPotential z)
  exact (wj_slice_series S hs ht hk hp hp' hz (y := y) h hL).trans_eq
    (congrArg (fun u => u + 54 * r * (∫ η, θ η * (y η - Y) ^ 2 ∂σ)) hG)

end HarmonicMap
