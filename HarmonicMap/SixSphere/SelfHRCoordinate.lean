module

public import HarmonicMap.SixSphere.SelfHRFive
public import HarmonicMap.SixSphere.SelfHRPrice
public import HarmonicMap.SixSphere.SelfHRSummable
public import HarmonicMap.SixSphere.SelfCylResolve
public import HarmonicMap.SixSphere.SelfCylTail
public import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfCylParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Odd angular columns in the strong odd round sector

III.3B.3, III.5B.2 and III.6A.1 of `main.tex`. The higher odd angular degrees keep 0.60
of their full spherical energy. Preserve the first angular projection at
each round degree for the subsequent shifted estimate.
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

/-- The projected first column and the high derivative allocation of (RE12). -/
theorem self_hr_coordinate {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (k : Fin 6) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ)) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let y := fun ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun ξ => (y ξ - y (-ξ)) / 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let R := fun j => (2 : ℝ)⁻¹ • (P j + T (P j))
    let n := fun j => ‖R j‖ ^ 2
    let J := sphericalHarmonic 6 5 ⊓ LinearMap.ker (dirStep 6 4 a).toLinearMap
    let N := ‖J.starProjection (R 5)‖ ^ 2
    let V := fun i t => harmonicProj 5 i (fun η : 𝕋 => H (Z t η))
    let W' := fun i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt H) (Z t η) a)
    let A := fun i t => (‖W' i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V i t‖ ^ 2) / s t
    let E := fun i => ∫ t, A (2 * i + 5) t ∂ν
    let F := fun (x : ℕ → ℝ) i => sphericalEigenvalue 6 (2 * i + 7) * x (2 * i + 7)
    (∀ i, Integrable (A i) ν) ∧ Summable (F n) ∧ Summable E ∧
      ∃ q : ℕ → 𝓛,
        let l := fun j => ‖q j‖ ^ 2
        (∀ j, Odd j → ∃ U : ℝ → 𝓗, selfCylProfile e (P j) U ∧
          selfCylProfile e (q j) (fun z => (sphericalHarmonic 5 1).starProjection (U z))) ∧
        (∀ j, q j ∈ sphericalHarmonic 6 j) ∧ (∀ j, q (2 * j) = 0) ∧
        HasSum l (∫ t, ‖V 1 t‖ ^ 2 ∂ν) ∧ Summable (F l) ∧
        18.8 * l 5 + 0.60 * (∑' i, F l i) + 0.60 * (∑' i, E i) ≤
          18.8 * (n 5 - N) + 30 * N + 0.60 * (∑' i, F n i) := by
  intro B a r Z y H ν s P R n J N V W' A E F
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have sn : Summable (F n) := self_hr_summable hy T
  obtain ⟨-, hH, -, -, hP⟩ := self_cyl_parity hu (f k.castSucc) a
  let Q := fun j => harmonicProj 6 j (fun ξ : 𝕊 => H ξ)
  have he (j) (hj : Odd j) : Q j = P j :=
    (hP j).trans (ite_eq_right (Nat.not_even_iff_odd.mpr hj))
  have hq (j : ℕ) : Q (2 * j) = 0 := (hP _).trans (ite_eq_left (even_two_mul j))
  obtain ⟨p, hU, hp, -, hr, hs⟩ := self_cyl_resolve_profiles (y := H) hH e hT h₀ hM
  let l := fun j => ‖p j 1‖ ^ 2
  let m := fun j i => ‖p j (2 * i + 5)‖ ^ 2
  let w := fun j => ∑ i ∈ Finset.range (j + 1), m j i
  have hb (j) (hj : Odd j) : l j + w j ≤ n j :=
    self_hr_row (T := T) (p := p j) hj ((hr j).1.trans (he j hj))
      (fun i => (hp j i).2.1) (fun i => (hp j i).2.2) (hr j).2.2
  obtain ⟨U, -, h₅⟩ := hU 5
  have hf : 18.8 * l 5 + 30 * w 5 ≤ 18.8 * (n 5 - N) + 30 * N :=
    self_hr_five e (T := T) (p := p 5) (U := U) ((hr 5).1.trans (he 5 ⟨2, rfl⟩))
      (fun i => (hp 5 i).2.1) (fun i => (hp 5 i).2.2) (hr 5).2.2 (hp 5 5).1 (h₅ 5)
  have hv (j) : ∀ i, p (2 * j) i = 0 := by
    have h := self_cyl_tail (P := Q) (p := p) (fun j => (hr j).2.1) (fun j i => (hp j i).2.2)
    exact ((h (2 * j)).2.2 (hq j)).1
  have ho (j i) : m (2 * j) i = 0 := by simp [m, hv]
  have hE (i) : 0 ≤ E i := by
    apply integral_nonneg_of_ae
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have hi : 0 ≤ sphericalEigenvalue 5 (2 * i + 5) := by
      unfold sphericalEigenvalue
      push_cast
      exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hi (sq_nonneg _))) ht.le
  obtain ⟨sl, se, h'⟩ := self_hr_price (m := m) (n := n) (l := l) (N := N)
    (fun _ _ => sq_nonneg _) (fun j i h => by simp [m, (hp j (2 * i + 5)).2.2 h])
    ho (fun _ => sq_nonneg _) hE (fun i => (hs (2 * i + 5)).2.2.2) hb hf sn
  refine ⟨fun i => (hs i).2.1, sn, se, fun j => p j 1, ?_, fun j => (hp j 1).1,
    fun j => hv j 1, (hs 1).1, sl, h'⟩
  intro j hj
  obtain ⟨W, hw, hw'⟩ := hU j
  rw [← he j hj]
  exact ⟨W, hw, hw' 1⟩

end HarmonicMap
