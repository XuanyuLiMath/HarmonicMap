module

public import HarmonicMap.SixSphere.SelfWHHigh
public import HarmonicMap.SixSphere.SelfWHMixedLink
public import HarmonicMap.SixSphere.SelfWHVectorLink
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.Sphere.ParityParts
import HarmonicMap.Sphere.Parseval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two high interactions on a single latitude

III.4E.2 of `main.tex`. The same angular projections occur in
both interactions. At degree two the first line of (4C.5) retains
its height-dependent price.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- (AW3) and the high same-degree pairs of (4C.5), with the cost for (4C.2). -/
theorem self_wh_high_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b m : 𝔽) (β Y α z : ℝ)
    (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) :
    let B := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let U := fun (z : ℝ) (w : 𝔽) => u (B (r z • w) + z • a)
    let p := fun z w => WithLp.toLp 2 (fun i : Fin 6 => (⟪U z w, f i.castSucc⟫ : ℝ))
    let y := fun w => (⟪U z w, a'⟫ : ℝ)
    let g := fun i (η : 𝕋) => p z η i - (η : 𝔽) i
    let D := fun n i => harmonicProj 5 n (g i)
    let V := fun n => harmonicProj 5 n (fun η : 𝕋 => y η)
    let P := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    let R := selfWRSixR β Y
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • (m + (0.2 : ℝ) • b)
    let w := 0.69 * β - 3.5 * (Y / 10) + (z ^ 2 - 1 / 7) * (0.45 * β + 1.5 * (Y / 10))
    let Q := 62.5 * ‖j‖ * (Real.sqrt (α ^ 2 * z ^ 2) + 0.369 * Real.sqrt R)
    let c := 62.5 * (α * z - w)
    let J := ∑ i : Fin 6, j i • harmonicProj 5 1 (fun η => p z η i)
    let K := c * (∫ η : 𝕋, (y η - ∫ ξ : 𝕋, y ξ ∂σ) * ⟪p z η, j⟫ ∂σ)
    let M := fun n => ∑ i : Fin 6, ‖D n i‖ ^ 2
    let C := fun i => selfAWC i β Y (z ^ 2) - α * z * selfAWU i (z ^ 2)
    let Z := fun n j => ∑ k, degreeStep 5 (n + 1) k (D j k)
    let A := fun n => (selfModeU n)⁻¹ • Z n n
    let T := fun n : ℕ => C (-(n : ℝ)) * ⟪Z n n, V (n + 1)⟫ +
      C ((n : ℝ) + 6) * ⟪Z n (n + 2), V (n + 1)⟫
    let δ := fun n : ℕ => (n : ℝ) * (n + 4)
    let v := fun n => ‖V n‖ ^ 2
    let S := 4.42 * r z * ‖A 2‖ ^ 2 + 5.6 * ‖A 3‖ ^ 2 + 2 * M 2 + 2 * M 3 +
      15.3 * (∑' i, M (i + 4))
    P + R ≤ 1 - 1.63 * α ^ 2 →
    |2 * r z * (∑' n, T n) - 2 * r z * T 0 - 2 * r z * T 1| + |K - c * ⟪V 1, J⟫| +
      15.15 * (∑' i, v (i + 3)) +
        (16.85 * v 3 + 27.5 * v 4 + 45 * (∑' i, v (i + 5))) ≤
      S + Q ^ 2 / 8 * v 2 + 82 * v 3 + ∑' i, 3 * δ (i + 4) * v (i + 4) := by
  intro B a a' r U p y g D V P R j w Q c J K M C Z A T δ v S hs
  have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
  have cp : Continuous (fun η : 𝕋 => p z η) := self_aw_slice (self_aw_coordinates hu e f).2 hz'
  have h₁ (i) : Continuous (g i) := by
    let π := EuclideanSpace.proj (𝕜 := ℝ) i
    exact (π.continuous.comp cp).sub (π.continuous.comp continuous_subtype_val)
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 z hz).inner ℝ contDiffOn_const
  obtain ⟨hm, ha, hl', ho⟩ := self_wh_masses g h₁
  have hR : selfWRSixR β Y ≤ 1 - 1.63 * α ^ 2 := (le_add_of_nonneg_left
    (show 0 ≤ P by unfold P; positivity)).trans hs
  have hq : Q ^ 2 < 64 := (self_wh_five_cost (D 2) (V 2) b m β Y α z hl hz hs).1
  have hd : Summable (fun n => δ n * v n) := by
    refine (sphere_dirichlet_parseval 5 y hy).summable.congr fun n => ?_
    simp only [harmonicComponentSq_eq_normSq, sphericalEigenvalue, Nat.cast_ofNat, δ, v, V]
    ring
  have hv : Summable v := by
    apply (summable_nat_add_iff 1).mp
    have h := memLp_sphere_of_continuousOn_homExt 5 y hy.continuousOn
    simpa only [v, V, real_inner_self_eq_norm_sq] using (self_delta_pair h h).summable
  have he (i) : 3 * δ (i + 4) * v (i + 4) = 3 * (δ (i + 4) * v (i + 4)) := mul_assoc _ _ _
  simp_rw [he]
  exact self_wh_high (r := r z) (Z := Q ^ 2 / 8) ha hl' hm hv
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ho
    (by linarith only [hq]) hd (self_wh_mixed_link hu e f β Y α z hz hR hl)
    (self_wh_vector_link hu e f b m β Y α z hl hz hs).2

end HarmonicMap
