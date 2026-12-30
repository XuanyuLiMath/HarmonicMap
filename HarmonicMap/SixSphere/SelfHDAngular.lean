module

public import HarmonicMap.SixSphere.SelfHDCollect
public import HarmonicMap.SixSphere.SelfHDCurrent
public import HarmonicMap.SixSphere.SelfHDSplit
public import HarmonicMap.SixSphere.SelfHDPrice
public import HarmonicMap.SixSphere.SelfHDTangent
public import HarmonicMap.SixSphere.SelfHTAngular
public import HarmonicMap.SixSphere.SelfHTTrace
public import HarmonicMap.Defs.SelfHBForm
public import HarmonicMap.Defs.SelfFEForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The ordinary and quadratic terms at one latitude

III.5B of `main.tex`. Pay (AX5) from the high estimate, using the
signed low pairings in (LI) and (5A.1).
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hd_v_nonneg {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3 := by
  have h₂ : s ^ 2 ≤ s := by nlinarith
  have h₃ : s ^ 3 ≤ s ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hs'
  linarith only [hs, h₂, h₃]

/-- Angular comparison before combining the cubic with the high modes. -/
theorem self_hd_angular (v : 𝕄) (hv : vᵀ = v) (hv₀ : v.trace = 0)
    {p : ℝ} (hk : 54 * ‖v‖ ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {z : ℝ} (hz : 0 ≤ 1 - z ^ 2)
    {F H : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    (hh : ContDiffOn ℝ ∞ (homExt H) {0}ᶜ)
    (hproj : ∀ n k, harmonicProj 5 n (fun η => H η k) =
      if n < 4 then 0 else harmonicProj 5 n (fun η => F η k))
    {b : 𝓑} (hb : ∀ k, ⇑(b k) =ᵐ[σ] fun η => F η k) :
    let x := fun i k => harmonicProj 5 i (fun η => F η k)
    let M := fun i => ∑ k, ‖x i k‖ ^ 2
    let j := fun i k => harmonicProj 5 i (fun η => currentOperator F η k)
    let C := fun i => ∑ k, ⟪j i k, x i k⟫
    let A := fun i => (selfModeU i)⁻¹ • ∑ k, degreeStep 5 (i + 1) k (x i k)
    let L := fun i => (selfModeV i)⁻¹ • ∑ k, degreeStep 5 (i - 1) k (x i k)
    let T := (54 : ℝ) • v
    let K₀ := 54 * ‖v‖
    let B := fun i => degreePart 5 i F
    let Q := fun i j => ∫ η : 𝕋, selfAKTheta T η * ⟪B i η, B j η⟫ ∂σ
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let κ := 1 + 0.10 * z ^ 2
    let lam := 5.1 * κ ^ 2 - 4.5 * 0.68 * κ
    let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let D := r * (39.6812 - 9.8865 * z ^ 2)
    let W := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let P := 16 * W + 2 * lam - D + V / 4 - (12.75 * r + 15.13)
    let U := 16 * W - 8 * lam - D - (12.75 * r + 9.73)
    let N := M 1 - ‖A 1‖ ^ 2 - ‖L 1‖ ^ 2
    let P₀ := selfFEPotential z * M 0
    let P₁ := lam * (C 1 - 5 * M 1) - D * M 1 + V * (N + 3 / 4 * ‖A 1‖ ^ 2)
    let P₂ := selfHBAngular p r (C 2) (x 2) (L 4)
    let I₀ := 2 * r * Q 0 2 - Real.sqrt 5 / 3 * V * ⟪A 0, L 2⟫
    let I₁ := 2 * r * Q 1 3 - Real.sqrt 3 / 2 * V * ⟪A 1, L 3⟫
    let P₃ := P * ‖L 3‖ ^ 2 + U * (M 3 - ‖L 3‖ ^ 2)
    let R := 12 * lam * ‖L 4‖ ^ 2 + 100 * r * M 4 + 160 * r * M 5
    let E := fun f : 𝔽 → 𝔽 => ∫ η : 𝕋, gradNormSq (homExt f) η ∂σ
    let Z := fun f : 𝔽 → 𝔽 => ∫ η : 𝕋, ⟪f η, currentOperator f η⟫ ∂σ
    let Y := b - x 0 - x 1 - x 2 - x 3
    let m := ∑ k, ‖Y k‖ ^ 2
    let A₀ := W * (E H - 5 * m) + lam * (Z H - 5 * m) -
      (D + Real.sqrt 20 * K₀ * r + 17.43) * m
    let G := 4.42 * r * ‖A 2‖ ^ 2 + 5.6 * ‖A 3‖ ^ 2 + 2 * M 2 + 2 * M 3 + 15.3 * m
    let m' := ∫ η : 𝕋, ‖F η‖ ^ 2 ∂σ
    let h := ∫ η : 𝕋, ⟪(η : 𝔽), F η⟫ ^ 2 ∂σ
    let J := W * (E F - 5 * m') + lam * (Z F - 5 * m') - D * m' + V * (m' - h)
    let q := ∫ η : 𝕋, selfAKTheta T η * ‖F η‖ ^ 2 ∂σ
    P₀ + (P₁ + r * Q 1 1) + P₂ + I₀ + I₁ + (P₃ + A₀ - R) + G + 11 * ‖L 3‖ ^ 2 +
      2.13 * (M 3 + m) ≤ J + r * q := by
  intro x M j C A L T K₀ B Q s r κ lam V D W P U N P₀ P₁ P₂ I₀ I₁ P₃ R E Z Y m A₀ G m' h J q
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₂ : r ^ 2 = s := Real.sq_sqrt hz
  have hx : 1 - s = z ^ 2 := by unfold s; ring
  have hV : 0 ≤ V := hd_v_nonneg hz (sub_le_self _ (sq_nonneg _))
  have hm : m' = M 0 + M 1 + M 2 + M 3 + m :=
    (self_ht_mass hb).trans (self_hd_mass hb)
  have h₁ := self_hd_current hf hh hproj
  have h₂ := self_hd_gradient hf hh hproj
  have ht := self_hd_tangent (continuous_sphere_restrict hf.continuousOn)
  have hw := self_ht_angular v hv hv₀ hk hp hp' hb
  have hu := self_hd_price (z := z) hr hp' hf
  have he := self_hd_collect (a₂ := ‖A 2‖ ^ 2) (b₄ := ‖L 4‖ ^ 2) hr hV
    hm h₁ h₂ ht hw hu
  unfold P₂ selfHBAngular
  dsimp only
  rw [hr₂, hx]
  exact he

end HarmonicMap
