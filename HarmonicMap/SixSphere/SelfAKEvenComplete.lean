module

public import HarmonicMap.SixSphere.SelfAKEvenHeight
public import HarmonicMap.SixSphere.SelfAKEvenMatched
public import HarmonicMap.SixSphere.SelfAKLinkFamily
public import HarmonicMap.SixSphere.SelfAKLinkProfiles

/-!
# The even first mode with the full shifted cubic

III.5A.1 of `main.tex`. Insert both parts of (5A.2) into (AK2) on the smooth link.
The orthogonality tests identify the lowering matrices used later in §5G.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The even comparison, including the two positive squares and the mean contribution. -/
theorem self_ak_even_complete {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (F z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M z + M (-z))
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let ε := M₀ - (∑ i : Fin 6, α i.castSucc) / 7
    let h₀ := ε / M₀
    let h := fun z => selfAKTrace (O z)
    let H := fun z => h z - h₀
    let S := fun t => selfAKSym (O t)
    let R := fun t => S t - S₀
    let N := fun t => selfAKSkew (O t)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let C := fun t => selfAKEvenBound (R t) (N t) (H t) p (r t)
    let E := fun t => (1 / 2 : ℝ) • (D t - D (-t))
    let DR := fun t => selfAKSym (E t)
    let DN := fun t => selfAKSkew (E t)
    let DH := fun t => selfAKTrace (E t)
    let L := fun t : ℝ => 50.2 + 13.5 * (1 - t ^ 2)
    let A := fun t : ℝ => 6.3536 + 1.14 * (1 - t ^ 2)
    let U := fun t => (selfWRBc + 1.14 * (1 - t ^ 2)) * (‖E t‖ ^ 2 / 6)
    let V := fun t => A t * (‖DR t‖ ^ 2 + ‖DN t‖ ^ 2 + DH t ^ 2)
    let q := fun z (w : 𝔽) => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (B (r z • w) + z • a), f i.castSucc⟫ : ℝ)) - w
    let b := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
    let D₁ := fun z => selfAKDiagonal (S z) (N z) (h z) z
    let t := selfAKRatio
    let T := (54 : ℝ) • S₀
    let P₁ := fun z => S z + N z - (h z / Real.sqrt 6) • (1 : 𝕄)
    let W := fun z => T - (t z / 2) • S z
    let J := fun z => ∫ η : 𝕋, selfAKTheta T η *
      ⟪selfAKLinear (P₁ z) η, selfAKLinear (P₁ z) η⟫ ∂σ
    let a₃ := Real.sqrt 3 * (1 / 2)
    let B₃ := fun z => degreePart 5 3 (b z)
    let P := fun z => selfAKProduct T (P₁ z)
    p < 1 → 0 ≤ ε → ε ≤ 0.01865 →
    (∫ t, L t * ‖R t‖ ^ 2 ∂ρ) ≤ (∫ t, A t * ‖DR t‖ ^ 2 ∂ρ) ∧
    (∫ t, L t * ‖N t‖ ^ 2 ∂ρ) ≤ (∫ t, A t * ‖DN t‖ ^ 2 ∂ρ) ∧
    (∫ t, L t * H t ^ 2 ∂ρ) ≤ (∫ t, A t * DH t ^ 2 ∂ρ) ∧
    Integrable (fun t => V t + C t) ρ ∧
    ∃ X Y : ℝ → 𝕄,
      let Q := fun z => selfAKLowerSquare (X z) (Y z) (W z) a₃ +
        selfAKComplementSquare (B₃ z) (P z) (X z) (Y z) + ‖Y z‖ ^ 2 / 300
      let E₃ := fun z => selfAKCubicEnergy (B₃ z) (P z) (X z) (W z) a₃
      let V₃ := fun z => U z + D₁ z + r z * (J z + E₃ z)
      ContinuousOn X (Icc (-1) 1) ∧ ContinuousOn Y (Icc (-1) 1) ∧
      (∀ z ∈ Icc (-1) 1, (X z)ᵀ = X z ∧ (X z).trace = 0 ∧ (Y z)ᵀ = Y z ∧ (Y z).trace = 0 ∧
      (∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
        (∫ η : 𝕋, ⟪B₃ z η - selfAKLower (X z) η, selfAKLower U η⟫ ∂σ) = 0) ∧
      (∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
        (∫ η : 𝕋, ⟪P z η - selfAKLower (Y z) η, selfAKLower U η⟫ ∂σ) = 0)) ∧
      Integrable (fun z => r z * Q z) ρ ∧ Integrable V₃ ρ ∧
      (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * ‖S₀‖ ^ 2 +
        selfWSTrace u e f α + (∫ t, V t + C t ∂ρ) + (∫ z, r z * Q z ∂ρ) ≤
          M₀ * (54 * ‖S₀‖ ^ 2) + ∫ z, V₃ z ∂ρ := by
  intro B a M₀ m S₀ p F M D O ρ ε h₀ h H S R N r C E DR DN DH L A U V q b D₁ t T P₁ W
    J a₃ B₃ P hp hε hε'
  obtain ⟨gR, gN, gH, iG, iV, hg⟩ := self_ak_even_matched hu hA hp hε hε'
  obtain ⟨hv, hv₀, -, hk, -⟩ := self_ak_matched_scale α
  obtain ⟨hb, cb⟩ := self_ak_link_family hu e f 1
  obtain ⟨cS, cN, ch, -, cU⟩ := self_ak_link_profiles hu e f 1
  simp only [one_smul] at cS cN ch cU
  obtain ⟨X, Y, cX, cY, hx, iQ, iE, he⟩ :=
    self_ak_even_height a (e.norm_eq_one _) S₀ hv hv₀ hk b hb cb S N h cS cN ch
      (fun z _ => (self_ak_frame (O z)).1)
      (fun z _ => (self_ak_frame (O z)).2.1)
      (fun z _ => (self_ak_frame (O z)).2.2.1) U cU iG
  exact ⟨gR, gN, gH, iV, X, Y, cX, cY, hx, iQ, iE, (add_le_add_left hg _).trans he⟩

end HarmonicMap
