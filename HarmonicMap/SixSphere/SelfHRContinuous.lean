module

public import HarmonicMap.SixSphere.SelfHRMatrix
public import HarmonicMap.SixSphere.SelfAKLinkMatrix
public import HarmonicMap.SixSphere.SelfAngularFrame

/-!
# Continuity of the matrix before the shift

III.3B.3 and III.6A.1 of `main.tex`. The same radial matrix appears
in the odd round projections and the even latitude profile.
-/

open MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace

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

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The unshifted first angular matrix extends to both poles. -/
theorem self_hr_continuous {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let A := fun t => Matrix.of (fun i j : Fin 6 => Real.sqrt 6 * ∫ η : 𝕋,
      H i (Z t η) * (η : 𝔽) j ∂σ)
    ContinuousOn A (Icc (-1) 1) := by
  intro B a r Z y H A
  let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
    (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
  obtain ⟨L, hL, hb, -⟩ := self_angular_frame e
  have hm := (self_ak_link_matrix hu L a hb (e.norm_eq_one _) (fun i => f i.castSucc)).1
  rw [show ⇑L = B from funext hL] at hm
  have cm : ContinuousOn A₀ (Icc (-1) 1) := hm
  have hn : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have cr : ContinuousOn (fun t => A₀ (-t)) (Icc (-1 : ℝ) 1) := cm.comp continuousOn_id.neg hn
  have h₁ : ContinuousOn (fun _ : ℝ => (1 : 𝕄)) (Icc (-1) 1) := continuousOn_const
  have h : ContinuousOn (fun t => (Real.sqrt 6)⁻¹ •
      ((1 / 2 : ℝ) • (A₀ t + A₀ (-t)) + 1)) (Icc (-1 : ℝ) 1) :=
    (((cm.add cr).const_smul (1 / 2 : ℝ)).add h₁).const_smul (Real.sqrt 6)⁻¹
  exact h.congr fun t ht => self_hr_matrix hu e f t ht

end HarmonicMap
