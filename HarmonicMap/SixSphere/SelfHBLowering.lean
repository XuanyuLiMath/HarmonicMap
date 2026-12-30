module

public import HarmonicMap.SixSphere.SelfOCLowering
public import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfStrongBasis
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.Sphere.Isometry
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Lowering coordinates for the even quadratic and its derivative

III.5C.3 and III.5D.1 of `main.tex`. The two vector moments in (SC3)
are the normalized lowering coordinates in (HB). The identity field
has zero angular mean and zero first moment of its radial component.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓔" => PiLp 2 (fun _ : Fin 6 => (sphericalHarmonic 5 2 : Type))

private theorem hb_lowering_mass {q : 𝕋 → 𝔽} (hq : Continuous q) :
    let v := (Real.sqrt 5)⁻¹ • ((6 : ℝ) • (∫ η : 𝕋, ⟪(η : 𝔽), q η⟫ • (η : 𝔽) ∂σ) -
      ∫ η, q η ∂σ)
    let y := fun i => harmonicProj 5 2 (fun η => q η i)
    ‖v‖ ^ 2 = ‖(selfModeV 2)⁻¹ • (∑ i, degreeStep 5 1 i (y i))‖ ^ 2 := by
  intro v y
  obtain ⟨L, hl⟩ := self_oc_isometry
  let P : 𝓔 := WithLp.toLp 2 (fun i => ⟨y i, harmonicProj_mem 5 2 _⟩)
  have h : L.toContinuousLinearMap.adjoint P = v := self_oc_coordinate hl hq
  rw [← h]
  exact self_oc_lowering hl P

private theorem hb_lowering_sum {x y : 𝕋 → 𝔽} (hx : Continuous x) (hy : Continuous y)
    (c a : ℝ) :
    (∫ η : 𝕋, (1 / 2 : ℝ) • (x η + c • y η) - a • (η : 𝔽) ∂σ) =
      (1 / 2 : ℝ) • ((∫ η, x η ∂σ) + c • ∫ η, y η ∂σ) := by
  have ix := integrable_sphere_of_continuous 5 _ hx
  have iy : Integrable (fun η => c • y η) σ :=
    integrable_sphere_of_continuous 5 _ (hy.const_smul c)
  have iη : Integrable (fun η : 𝕋 => a • (η : 𝔽)) σ :=
    integrable_sphere_of_continuous 5 _ (continuous_subtype_val.const_smul a)
  have hη : (∫ η : 𝕋, (η : 𝔽) ∂σ) = 0 :=
    sphere_integral_eq_zero_of_odd' (d := 5) (f := fun x => x) fun _ => rfl
  have i : Integrable (fun η => (1 / 2 : ℝ) • (x η + c • y η)) σ :=
    integrable_sphere_of_continuous 5 _ ((hx.add (hy.const_smul c)).const_smul (1 / 2 : ℝ))
  rw [integral_sub i iη, integral_smul, integral_smul, hη, smul_zero, sub_zero,
    integral_add ix iy, integral_smul]

private theorem hb_lowering_mix {x y : 𝕋 → 𝔽} (hx : Continuous x) (hy : Continuous y)
    (c a : ℝ) {q : 𝕋 → 𝔽}
    (h : ∀ η, q η = (1 / 2 : ℝ) • (x η + c • y η) - a • (η : 𝔽)) :
    let G := fun p : 𝕋 → 𝔽 => ∫ η : 𝕋, ⟪(η : 𝔽), p η⟫ • (η : 𝔽) ∂σ
    let F := WithLp.toLp 2 (fun i => ((∫ η, x η i ∂σ) + c * (∫ η, y η i ∂σ)) / 2)
    let v := (Real.sqrt 5)⁻¹ • ((6 : ℝ) • ((1 / 2 : ℝ) • (G x + c • G y)) - F)
    let b := fun i => harmonicProj 5 2 (fun η => q η i)
    ‖v‖ ^ 2 = ‖(selfModeV 2)⁻¹ • (∑ i, degreeStep 5 1 i (b i))‖ ^ 2 := by
  intro G F v b
  have hq : Continuous q := by
    rw [funext h]
    exact ((hx.add (hy.const_smul c)).const_smul (1 / 2 : ℝ)).sub
      (continuous_subtype_val.const_smul a)
  have hF : (∫ η, q η ∂σ) = F := by
    rw [funext h, hb_lowering_sum hx hy]
    have ix := integrable_sphere_of_continuous 5 _ hx
    have iy := integrable_sphere_of_continuous 5 _ hy
    ext i
    simp only [F, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      eval_integral_piLp ix.eval_piLp, eval_integral_piLp iy.eval_piLp]
    ring
  have hG : G q = (1 / 2 : ℝ) • (G x + c • G y) := by
    have cr (p : 𝕋 → 𝔽) (hp : Continuous p) :
        Continuous (fun η : 𝕋 => (⟪(η : 𝔽), p η⟫ : ℝ) • (η : 𝔽)) :=
      (continuous_subtype_val.inner (𝕜 := ℝ) hp).smul continuous_subtype_val
    refine Eq.trans (integral_congr_ae ?_) (hb_lowering_sum (cr x hx) (cr y hy) c a)
    filter_upwards with η
    rw [h, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp η.2]
    module
  have hm : ‖(Real.sqrt 5)⁻¹ • ((6 : ℝ) • G q - ∫ η, q η ∂σ)‖ ^ 2 =
      ‖(selfModeV 2)⁻¹ • (∑ i, degreeStep 5 1 i (b i))‖ ^ 2 := hb_lowering_mass hq
  rw [hG, hF] at hm
  exact hm

/-- Both squared norms used in (SC3) equal their degree-two lowering masses. -/
theorem self_hb_lowering {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let s := fun t : ℝ => 1 - t ^ 2
    let Z := fun t (w : 𝔽) => B (Real.sqrt (s t) • w) + t • a
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let G := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (u (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let N := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let H := fun t => ∫ η : 𝕋, (⟪(η : 𝔽), J (conformalField u a (Z t η))⟫ : ℝ) • (η : 𝔽) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let X := fun t => WithLp.toLp 2 (fun i => (N t i - N (-t) i) / 2)
    let C := fun t => (1 / 2 : ℝ) • (G t + G (-t))
    let I := fun t => (1 / 2 : ℝ) • (H t - H (-t))
    let Y := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • C t - F t)
    let D := fun t => (Real.sqrt 5)⁻¹ • ((6 : ℝ) • I t - X t)
    let q := fun t w => J (u (Z t w)) - w
    let d := fun t w => J (conformalField u a (Z t w))
    let U := fun t w => (1 / 2 : ℝ) • (q t w + (1 : ℝ) • q (-t) w)
    let U' := fun t w => (1 / 2 : ℝ) • (d t w - (1 : ℝ) • d (-t) w)
    let x := fun t k => harmonicProj 5 2 (fun η : 𝕋 => U t η k)
    let x' := fun t k => harmonicProj 5 2 (fun η : 𝕋 => U' t η k)
    ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖Y t‖ ^ 2 = ‖(selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (x t k))‖ ^ 2 ∧
      ‖D t‖ ^ 2 = ‖(selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (x' t k))‖ ^ 2 := by
  intro B a s Z J V G N H F X C I Y D q d U U' x x' t ht
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  obtain ⟨cu, cd, -⟩ := self_adjacent_continuous hu B' a h (e.norm_eq_one _)
  rw [show ⇑B' = B from funext hB] at cu cd
  obtain ⟨T, -, -, hT⟩ := self_strong_basis f
  have cj : Continuous J := by
    rw [← show ⇑T.toContinuousLinearMap.adjoint = J from hT]
    exact T.toContinuousLinearMap.adjoint.continuous
  let p := fun t (η : 𝕋) => J (u (Z t η))
  have cp (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : Continuous (p z) :=
    cj.comp (self_aw_slice (g := fun t η => u (Z t η)) cu hz)
  have hd (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : Continuous fun η : 𝕋 => d z η :=
    cj.comp (self_aw_slice (g := fun t η => conformalField u a (Z t η)) cd hz)
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  constructor
  · have he (η : 𝕋) : U t η = (1 / 2 : ℝ) • (p t η + (1 : ℝ) • p (-t) η) -
        (1 : ℝ) • (η : 𝔽) := by
      unfold U q p
      module
    have hY := hb_lowering_mix (cp t ht) (cp (-t) hn) 1 1 (q := fun η => U t η) he
    simp only [one_smul, one_mul] at hY
    exact hY
  · have he (η : 𝕋) : U' t η = (1 / 2 : ℝ) • (d t η + (-1 : ℝ) • d (-t) η) -
        (0 : ℝ) • (η : 𝔽) := by
      simp only [U', one_smul, neg_one_smul, zero_smul, sub_zero, ← sub_eq_add_neg]
    have hD := hb_lowering_mix (hd t ht) (hd (-t) hn) (-1) 0 (q := fun η => U' t η) he
    simp only [neg_one_smul, neg_one_mul, ← sub_eq_add_neg] at hD
    exact hD

end HarmonicMap
