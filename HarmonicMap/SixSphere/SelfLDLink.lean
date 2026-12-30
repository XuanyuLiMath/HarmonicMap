module

public import HarmonicMap.SixSphere.SelfLDIntegral
public import HarmonicMap.SixSphere.SelfLDProfile
public import HarmonicMap.SixSphere.SelfLAProfile
public import HarmonicMap.SixSphere.SelfAKMatched
public import HarmonicMap.SixSphere.SelfECProfile

/-!
# Two placements of the varying quadratic source for a link

III.6A.5 of `main.tex`. Specialize (6A.3) to the first angular
coefficient and its actual weighted derivative.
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

/-- Integrated table (6A.3) for the actual varying coefficients. -/
theorem self_ld_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α : Fin 7 → ℝ) (b v : 𝔽) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
    let π₀ := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let q := fun z w => π₀ (u (Z z w)) - w
    let d := fun z w => π₀ (conformalField u a (Z z w))
    let G := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
    let D := fun z w => (1 / 2 : ℝ) • (d z w - (1 : ℝ) • d (-z) w)
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let E₁ := fun z => (1 / 2 : ℝ) • (D₁₁ z - D₁₁ (-z))
    let x := fun i z k => harmonicProj 5 i (fun η : 𝕋 => G z η k)
    let y := fun i z k => harmonicProj 5 i (fun η : 𝕋 => D z η k)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let T := fun t => selfAKSym (O t) - S₀
    let A := fun t => selfLDSource b v (h₀ - selfAKTrace (O t)) (T t) (selfAKSkew (O t))
      (-selfAKTrace (E₁ t)) (selfAKSym (E₁ t)) (selfAKSkew (E₁ t)) t (x 2 t)
    let B := fun t => selfLBVarying b v (h₀ - selfAKTrace (O t)) (T t) (selfAKSkew (O t))
      t (x 2 t) (y 2 t)
    Integrable A ν ∧ Integrable B ν ∧ (∫ t, A t ∂ν) = ∫ t, B t ∂ν := by
  intro ι a r Z π₀ q d G D M₁ D₁₁ O E₁ x y M₀ m S₀ h₀ ν T A B
  obtain ⟨hs, ht, -⟩ := self_ak_matched_scale α
  obtain ⟨hx, hX, hdx⟩ := self_ec_profile hu e f 1 1
  obtain ⟨hy, hY, hdy⟩ := self_ec_profile hu e f 1 2
  obtain ⟨hS, hR, hdS⟩ := self_ld_profile hu e f S₀
  refine self_ld_integral a (e.norm_eq_one _) b v h₀ S₀ hs ht O E₁ hS hR hdS hx hy hX hY
    hdx hdy ?_
  intro t ht
  obtain ⟨-, -, hx', hX'⟩ := self_la_profile hu e f t ht
  exact ⟨hx', hX', fun _ => harmonicProj_mem _ _ _, fun _ => harmonicProj_mem _ _ _⟩

end HarmonicMap
