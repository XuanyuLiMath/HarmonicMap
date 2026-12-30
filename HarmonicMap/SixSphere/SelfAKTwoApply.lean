module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfAKTwo
public import HarmonicMap.SixSphere.SelfAKFrame

/-!
# The even estimate on an angular matrix

III.5A.3 of `main.tex`. Take the even height part before subtracting each of the
radius-weighted means. This step also covers the two endpoint heights.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Apply the potential estimate of (AK2) to the even part of a first moment matrix. -/
theorem self_ak_two_apply (a : 𝔼) (ha : ‖a‖ = 1) (v : 𝕄) (hv : vᵀ = v) (hz : v.trace = 0)
    (z : Fin 6 → ℝ) (he : (54 : ℝ) • v = diagonal z)
    {p ε : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 54 * ‖v‖ ≤ 7.114 * p)
    (hε : 0 ≤ ε) (hε' : ε ≤ 0.01865) {M : ℝ → 𝕄} (cM : ContinuousOn M (Icc (-1) 1)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M₀ := 75 * Real.pi / 256
    let h₀ := ε / M₀
    let O := fun t => (1 / 2 : ℝ) • (M t + M (-t))
    let S := fun t => selfAKSym (O t)
    let R := fun t => S t - v
    let N := fun t => selfAKSkew (O t)
    let h := fun t => selfAKTrace (O t)
    let H := fun t => h t - h₀
    let F := fun t => selfAKEvenRaw v (S t) (N t) (h t) p (r t)
    let B := fun t => selfAKEvenBound (R t) (N t) (H t) p (r t)
    let T := fun t => selfAKTraceTerm (H t) h₀ p (r t)
    (∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ h t) →
    (∀ i j, (∫ t, r t * R t i j ∂ρ) = 0) → (∫ t, r t * H t ∂ρ) = 0 →
    Integrable F ρ ∧ Integrable B ρ ∧ Integrable T ρ ∧
    (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * ‖v‖ ^ 2 +
      ((∫ t, T t ∂ρ) - 39.55 * ε ^ 2 / M₀) + (∫ t, B t ∂ρ) ≤ ∫ t, F t ∂ρ := by
  intro ρ r M₀ h₀ O S R N h H F B T hh hR hH
  have hm : MapsTo (fun t => -t) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) :=
    fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have cn : ContinuousOn (fun t => M (-t)) (Icc (-1) 1) := cM.comp continuousOn_id.neg hm
  have cO : ContinuousOn O (Icc (-1) 1) := (cM.add cn).const_smul (1 / 2 : ℝ)
  obtain ⟨A, J, C, hA, hJ, hC⟩ := self_ak_frame_maps
  have cR : ContinuousOn R (Icc (-1) 1) := by
    unfold R S
    rw [← hA]
    exact (A.continuous.comp_continuousOn cO).sub continuousOn_const
  have cN : ContinuousOn N (Icc (-1) 1) := by
    unfold N
    rw [← hJ]
    exact J.continuous.comp_continuousOn cO
  have cH : ContinuousOn H (Icc (-1) 1) := by
    unfold H h
    rw [← hC]
    exact (C.continuous.comp_continuousOn cO).sub continuousOn_const
  have hr (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : (R t)ᵀ = R t := by
    unfold R S
    rw [transpose_sub, hv, (self_ak_frame (O t)).1]
  have hr₀ (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : (R t).trace = 0 := by
    unfold R S
    rw [trace_sub, hz, (self_ak_frame (O t)).2.1, sub_zero]
  have hn (t : ℝ) (_ : t ∈ Icc (-1 : ℝ) 1) : (N t)ᵀ = -N t :=
    (self_ak_frame (O t)).2.2.1
  have es (t : ℝ) : v + R t = S t := by unfold R; rw [add_comm, sub_add_cancel]
  have eh (t : ℝ) : ε / (75 * Real.pi / 256) + H t = h t := by
    change h₀ + (h t - h₀) = h t
    rw [add_comm, sub_add_cancel]
  have q := self_ak_two a ha v hv hz z he hp hp' hk hε hε' cR cN cH hr hr₀ hn
    (fun t ht => (hh t ht).trans_eq (eh t).symm) hR hH
  simp only [es, eh] at q
  exact q

end HarmonicMap
