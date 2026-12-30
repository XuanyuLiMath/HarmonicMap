module

public import HarmonicMap.SixSphere.SelfOSTwoPoint
public import HarmonicMap.Defs.SelfWS
public import HarmonicMap.SixSphere.SelfAKLinkProfiles
public import HarmonicMap.SixSphere.SelfAWTwoProfiles
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The first and third harmonics in the weak interaction

III.4G.4 and III.5H.1 of `main.tex`. Express both first harmonic
costs in (AW2) using the matrices in (FI25), keeping the
two cubic contributions separate.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The original (AW2) integral with the two matrix costs treated in III.5F.1 and III.5F.2. -/
theorem self_os_two {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
    let n := e (Fin.last 6)
    let G := fun c : 𝔽 => ∑ i : Fin 6, (c i : ℝ) • e i.castSucc
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let u₀ := fun (z : ℝ) (η : 𝔽) => u (G (r z • η) + z • n)
    let p₀ := fun z η => WithLp.toLp 2 (fun i : Fin 6 => (⟪u₀ z η, f i.castSucc⟫ : ℝ))
    let B := fun i k z => harmonicProj 5 i (fun η : 𝕋 => p₀ z η k - (η : 𝔽) k)
    let Zh := fun n j z => ∑ k, degreeStep 5 (n + 1) k (B j k z)
    let A₀ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (p₀ z η i - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (A₀ z - A₀ (-z))
    let A := fun z => (1 / 2 : ℝ) • (A₀ z + A₀ (-z))
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let L₃ := fun z => (Real.sqrt 3 / 2)⁻¹ • Zh 1 3 z
    let Q := fun z => (1 / 2 : ℝ) • (L₃ z + L₃ (-z))
    let T := fun z => (1 / 2 : ℝ) • (L₃ z - L₃ (-z))
    let U := fun z => 1.30 * r z * ‖selfAKSym (O z)‖ ^ 2
    let Y := fun z => ‖selfAKSym (A z) - S₀‖ ^ 2
    selfWSTwo u e f α = (∫ z, U z ∂ν) + 5 * (∫ z, Y z ∂ν) +
      11 * ((∫ z, ‖Q z‖ ^ 2 ∂ν) + (∫ z, ‖T z‖ ^ 2 ∂ν)) := by
  intro M₀ ρ₀ S₀ n G r u₀ p₀ B Zh A₀ O A ν L₃ Q T U Y
  let θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫
  let κ := 54 * ‖S₀‖
  let θ₀ := NormedSpace.normalize (harmonicProj 5 2 θ)
  let L₂ := fun z => (2 : ℝ) • Zh 1 1 z
  let Sv := fun z => (1 / 2 : ℝ) • (L₂ z - L₂ (-z))
  let R₁ := fun z => (1 / 2 : ℝ) • (L₂ z + L₂ (-z)) - (κ / 54) • θ₀
  have hn : ‖n‖ = 1 := e.norm_eq_one _
  have cn : ContinuousOn (fun z => selfAKSym (O z)) (Icc (-1) 1) := by
    have h := (self_ak_link_profiles hu e f (-1)).1
    simp only [neg_one_smul, ← sub_eq_add_neg] at h
    exact h
  have ca : ContinuousOn (fun z => selfAKSym (A z)) (Icc (-1) 1) := by
    have h := (self_ak_link_profiles hu e f 1).1
    simp only [one_smul] at h
    exact h
  have cl : ContinuousOn L₃ (Icc (-1) 1) := (self_aw_two_profiles hu e f).2.2.1
  have cl' : ContinuousOn (fun z => L₃ (-z)) (Icc (-1) 1) :=
    cl.comp continuousOn_id.neg fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have cq : ContinuousOn Q (Icc (-1) 1) := (cl.add cl').const_smul (1 / 2 : ℝ)
  have ct : ContinuousOn T (Icc (-1) 1) := (cl.sub cl').const_smul (1 / 2 : ℝ)
  have cr : Continuous r := by unfold r; fun_prop
  have iu : Integrable U ν := self_pair_integrable n hn
    ((continuousOn_const.mul cr.continuousOn).mul (cn.norm.pow 2))
  have iy : Integrable Y ν := self_pair_integrable n hn ((ca.sub continuousOn_const).norm.pow 2)
  have iq : Integrable (fun z => ‖Q z‖ ^ 2) ν := self_pair_integrable n hn (cq.norm.pow 2)
  have it : Integrable (fun z => ‖T z‖ ^ 2) ν := self_pair_integrable n hn (ct.norm.pow 2)
  have i₁ : Integrable (fun z => U z + 5 * Y z) ν := iu.add (iy.const_mul _)
  have i₂ : Integrable (fun z => ‖Q z‖ ^ 2 + ‖T z‖ ^ 2) ν := iq.add it
  have he : selfWSTwo u e f α =
      ∫ z, U z + 5 * Y z + 11 * (‖Q z‖ ^ 2 + ‖T z‖ ^ 2) ∂ν := by
    change (∫ z, 1.30 * r z * ‖Sv z‖ ^ 2 + 5 * ‖R₁ z‖ ^ 2 +
      11 * (‖Q z‖ ^ 2 + ‖T z‖ ^ 2) ∂ν) = _
    refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles n hn).1] with z hz
    have hm : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hs, hr⟩ : ‖Sv z‖ ^ 2 = ‖selfAKSym (O z)‖ ^ 2 ∧ ‖R₁ z‖ ^ 2 = Y z :=
      self_os_two_point hu hA z hm
    unfold U
    rw [hs, hr]
  rw [he, integral_add i₁ (i₂.const_mul 11), integral_add iu (iy.const_mul 5),
    integral_const_mul, integral_const_mul, integral_add iq it]

end HarmonicMap
