module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FunProp

/-!
# Regularity of the even comparison

III.5A.3 of `main.tex`. After the angular estimate, the integrands only involve traces,
norms and continuous functions of height.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_even_pair_continuous {U V : ℝ → 𝕄}
    (hu : ContinuousOn U (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1)) :
    ContinuousOn (fun z => (U z * (V z)ᵀ).trace) (Icc (-1) 1) := by
  have hc : Continuous (fun p : 𝕄 × 𝕄 => (p.1 * p.2ᵀ).trace) :=
    (continuous_fst.matrix_mul continuous_snd.matrix_transpose).matrix_trace
  exact hc.comp_continuousOn (hu.prodMk hv)

private theorem ak_even_angular_continuous (v : 𝕄) (p : ℝ)
    {S N : ℝ → 𝕄} {h t : ℝ → ℝ}
    (cS : ContinuousOn S (Icc (-1) 1)) (cN : ContinuousOn N (Icc (-1) 1))
    (ch : ContinuousOn h (Icc (-1) 1)) (ct : ContinuousOn t (Icc (-1) 1)) :
    ContinuousOn (fun z => selfAKEvenTerms v (S z) (N z) (h z) p (t z)) (Icc (-1) 1) := by
  let M := (Real.sqrt 24 / 4) • ((54 : ℝ) • v)
  have cSM : ContinuousOn (fun z => S z * M) (Icc (-1) 1) := cS.mul continuousOn_const
  have cNM : ContinuousOn (fun z => N z * M) (Icc (-1) 1) := cN.mul continuousOn_const
  have cv : ContinuousOn (fun _ : ℝ => v) (Icc (-1) 1) := continuousOn_const
  have c₁ := ak_even_pair_continuous cSM cS
  have c₂ := ak_even_pair_continuous cNM cS
  have c₃ := ak_even_pair_continuous cNM cN
  have c₄ := ak_even_pair_continuous cSM cv
  have c₅ := ak_even_pair_continuous cv cS
  dsimp only [selfAKEvenTerms]
  fun_prop

/-- Continuity of the even input with (5A.3) substituted. -/
theorem self_ak_even_raw_continuous (v : 𝕄) (p : ℝ)
    {S N : ℝ → 𝕄} {h : ℝ → ℝ}
    (cS : ContinuousOn S (Icc (-1) 1)) (cN : ContinuousOn N (Icc (-1) 1))
    (ch : ContinuousOn h (Icc (-1) 1)) :
    ContinuousOn (fun z => selfAKEvenRaw v (S z) (N z) (h z) p
      (Real.sqrt (1 - z ^ 2))) (Icc (-1) 1) := by
  let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
  let x := fun z => 1 - r z ^ 2
  let k := fun z => 1 + 0.10 * x z
  let lam := fun z => 5.1 * k z ^ 2 - 4.5 * 0.68 * k z
  let D := fun z => r z * (39.6812 - 9.8865 * x z)
  let V₀ := fun z => 30.15375 * r z ^ 2 - 3.2385 * r z ^ 4 - 0.14025 * r z ^ 6
  let Vₙ := fun z => (-4) * lam z - D z + V₀ z
  let t := fun z => r z * (26.775 + 3.519 * x z - 0.14025 * x z ^ 2)
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have cx : Continuous x := by unfold x; fun_prop
  have cl : Continuous lam := by unfold lam k; fun_prop
  have cd : Continuous D := by unfold D; fun_prop
  have cv : Continuous V₀ := by unfold V₀; fun_prop
  have cV : Continuous (fun z => selfAKV (r z)) :=
    (((continuous_const (y := (-6 : ℝ))).mul cl).sub cd).add
      ((continuous_const (y := (0.75 : ℝ))).mul cv)
  have cn : Continuous Vₙ := by unfold Vₙ; fun_prop
  have ct : Continuous t := by unfold t; fun_prop
  have ca := ak_even_angular_continuous v p cS cN ch ct.continuousOn
  exact (((cV.continuousOn.mul (cS.norm.pow 2)).add
    (cn.continuousOn.mul (cN.norm.pow 2))).sub
      (cd.continuousOn.mul (ch.pow 2))).add (cr.continuousOn.mul ca)

/-- Continuity of (4A.4) and the three remaining potentials. -/
theorem self_ak_even_bound_continuous (h₀ p : ℝ)
    {R N : ℝ → 𝕄} {H : ℝ → ℝ}
    (cR : ContinuousOn R (Icc (-1) 1)) (cN : ContinuousOn N (Icc (-1) 1))
    (cH : ContinuousOn H (Icc (-1) 1)) :
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    ContinuousOn (fun z => selfAKEvenBound (R z) (N z) (H z) p (r z)) (Icc (-1) 1) ∧
    ContinuousOn (fun z => selfAKTraceTerm (H z) h₀ p (r z)) (Icc (-1) 1) := by
  intro r
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  constructor
  · dsimp only [selfAKEvenBound]
    fun_prop
  · dsimp only [selfAKTraceTerm]
    fun_prop

end HarmonicMap
