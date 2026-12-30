module

public import HarmonicMap.SixSphere.SelfHBTwoColumn
public import HarmonicMap.SixSphere.SelfHBTwoCost
public import HarmonicMap.SixSphere.SelfHBEvenSpectrum
public import HarmonicMap.SixSphere.SelfCylSummable
public import HarmonicMap.SixSphere.SelfCylLow
public import HarmonicMap.SixSphere.SelfCylTail
public import HarmonicMap.SixSphere.SelfCylZonalParity
public import HarmonicMap.SixSphere.SelfXOIntegrable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Even strong spherical estimate

III.5D.2 and III.6A.1 of `main.tex`. The projected energy on one strong coordinate
includes the low modes and the shifted quadratic in (EC3). It retains
36 times the cubic mass and the energy from angular degree four onwards.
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

/-- Pay for all even round contributions in the same decomposition. -/
theorem self_hb_two_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (k : Fin 6) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {g b a₀ δ : ℝ} (hg : 0 ≤ g) (ha : g ≤ a₀) (hb : 0 ≤ b) (hb' : b ≤ a₀)
    (hd : 0 ≤ δ) (hd' : δ ≤ 12.48) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let c : ℝ := 1
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let x := fun t i => harmonicProj 5 2 (fun η : 𝕋 => F t η i)
    let X := fun t i => harmonicProj 5 2 (fun η : 𝕋 => D t η i)
    let y := fun ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun ξ => (y ξ + y (-ξ)) / 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let m := fun t => ‖x t k‖ ^ 2
    let I := fun t => b * ((12 / s t - 1.52 - δ) * m t + ‖X t k‖ ^ 2 / s t)
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let V := fun i t => harmonicProj 5 i (fun η : 𝕋 => H (Z t η))
    let W := fun i t => harmonicProj 5 i (fun η : 𝕋 => fderiv ℝ (homExt H) (Z t η) a)
    let A := fun i t => (‖W i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V i t‖ ^ 2) / s t
    let E := fun i => ∫ t, A i t ∂ν
    let M := ∫ t, ‖V 1 t‖ ^ 2 ∂ν
    let M₃ := ∫ t, ‖V 3 t‖ ^ 2 ∂ν
    let Z₂ := (∫ ξ, selfZonal 2 ⟪(ξ : 𝔼), a⟫ * y ξ ∂μ) ^ 2
    let U := ‖(2 : ℝ)⁻¹ • (P 2 - T (P 2))‖ ^ 2
    let R := ‖(2 : ℝ)⁻¹ • (P 2 + T (P 2))‖ ^ 2 - Z₂
    let L := fun j => sphericalEigenvalue 6 (2 * j + 4) * ‖P (2 * j + 4)‖ ^ 2
    Integrable I ν ∧ (∀ i, Integrable (A i) ν) ∧ Summable L ∧
      Summable (fun i => E (i + 4)) ∧
      a₀ * (E 0 - 14 * Z₂) + (g * (E 1 - 5.12 * M) + 8.88 * (a₀ - g) * M) +
        (∫ t, I t ∂ν) + a₀ * (36 * M₃ + ∑' i, E (i + 4)) ≤
        a₀ * (∑' j, L j) + 8.88 * a₀ * U + (12.48 - δ) * a₀ * R := by
  intro B a r Z q d c F D x X y H ν s m I P V W A E M M₃ Z₂ U R L
  have ha' : ‖a‖ = 1 := e.norm_eq_one _
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have sl : Summable L := (self_cyl_summable hy (z := fun _ => 0)
    (fun _ => le_rfl) (fun _ => sq_nonneg _)).1
  have im : Integrable m ν := self_xo_integrable a ha'
    ((continuousOn_pi.mp (self_ec_profile hu e f c 2).1 k).norm.pow 2)
  obtain ⟨p, -, hp, hz, hr, hs, hm, hi, -⟩ := self_hb_two_column hu e f k false hT h₀ hM
  have hpos : ∀ᵐ t ∂ν, 0 < s t := (self_angular_poles a ha').1
  obtain ⟨ii, hI, -⟩ := self_hb_two_cost (d := fun t => ‖X t k‖ ^ 2) im δ b hpos hi
  let Q := fun j => harmonicProj 6 j (fun ξ : 𝕊 => H ξ)
  have hP (j) : Q j = if Even j then P j else 0 :=
    (self_cyl_parity hu (f k.castSucc) a).2.2.2.1 j
  have hQ (j : ℕ) : Q (2 * j + 4) = P (2 * j + 4) :=
    (hP _).trans (ite_eq_left ⟨j + 2, by omega⟩)
  have sQ : Summable (fun j => sphericalEigenvalue 6 (2 * j + 4) * ‖Q (2 * j + 4)‖ ^ 2) := by
    simp only [hQ]
    exact sl
  have h₂ : Q 2 = P 2 := (hP _).trans (ite_eq_left (by decide))
  have hZ : ‖p 2 0‖ ^ 2 = Z₂ := (hz 2).trans (congrArg (fun x : ℝ => x ^ 2)
    ((self_cyl_zonal_parity hu (f k.castSucc) a ha').1 2 (by decide)))
  obtain ⟨hR', hU'⟩ := self_cyl_quadratic (T := T) (φ := P 2) (p := p 2)
    ((hr 2).1.trans h₂) (fun i => (hp 2 i).2.1) (hr 2).2.2
  have hU : U = ‖p 2 1‖ ^ 2 := congrArg (fun x : 𝓛 => ‖x‖ ^ 2) hU'
  have hR : R = ‖p 2 2‖ ^ 2 := by unfold R; rw [hR', hZ, add_sub_cancel_left]
  have ht := self_cyl_tail (P := Q) (p := p) (fun j => (hr j).2.1) (fun j i => (hp j i).2.2)
  have ho (j i) : ‖p (2 * j + 1) i‖ ^ 2 = 0 := by
    have h := (ht (2 * j + 1)).2.2 ((hP _).trans (ite_eq_right
      (Nat.not_even_iff_odd.mpr ⟨j, by omega⟩)))
    simp [h.1 i]
  have hE (i) : 0 ≤ E i := by
    apply integral_nonneg_of_ae
    filter_upwards [hpos] with t h
    have hi : 0 ≤ sphericalEigenvalue 5 i := by
      unfold sphericalEigenvalue
      push_cast
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hi (sq_nonneg _))) h.le
  have hm' : (∫ t, m t ∂ν) = ∫ t, ‖V 2 t‖ ^ 2 ∂ν := hm.unique (hs 2).1
  have hA : (∫ t, I t ∂ν) = b * (E 2 - (1.52 + δ) * (∫ t, ‖V 2 t‖ ^ 2 ∂ν)) := by
    change (∫ t, I t ∂ν) = b * (_ - (1.52 + δ) * (∫ t, m t ∂ν)) at hI
    rw [hI, hm']
    obtain ⟨hv, hw⟩ := self_hb_two_profile hu e f k false
    congr 2
    apply integral_congr_ae
    filter_upwards [hpos] with t h
    have hi' : t ∈ Ioo (-1 : ℝ) 1 := by constructor <;> nlinarith [show 0 < 1 - t ^ 2 from h]
    have h₁ : V 2 t = x t k := hv t (Ioo_subset_Icc_self hi')
    have h₂ : W 2 t = X t k := hw t hi'
    unfold A m s
    rw [h₁, h₂, show sphericalEigenvalue 5 2 = 12 by norm_num [sphericalEigenvalue]]
  obtain ⟨se, he⟩ := self_hb_even_spectrum (m := fun j i => ‖p j i‖ ^ 2)
    (M := fun i => ∫ t, ‖V i t‖ ^ 2 ∂ν) (E := E) (N := fun j => ‖Q j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun j i h => by simp [(hp j i).2.2 h]) ho
    (fun j => (hr j).2.1) sQ (fun i => (hs i).1) (fun i => (hs i).2.2.1)
    (fun i => (hs i).2.2.2) hE hg ha hb hb' hd hd'
  refine ⟨ii, fun i => (hs i).2.1, sl, se, ?_⟩
  rw [hA, hU, hR, ← hZ]
  simpa only [hQ] using he

end HarmonicMap
