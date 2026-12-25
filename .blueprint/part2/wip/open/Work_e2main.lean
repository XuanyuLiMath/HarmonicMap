module

public import P2.Work_e2h
public import P2.Work_e1

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "μS" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {k : ℕ} {u : 𝔼 6 → EuclideanSpace ℝ (Fin (k + 1))}

/-- (E.PM) for a general continuous linear map `L` and shift `a` (`main.tex` lines 3414–3422). -/
theorem productMean_general (hu : IsSmoothLink 6 k u)
    (L : 𝔼 6 →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    {e₀ : EuclideanSpace ℝ (Fin (k + 1))} (he₀ : ‖e₀‖ = 1) (a : ℝ) :
    ⟪e₀, (∫ ξ, ⟪L ξ, u ξ⟫ • u ξ ∂μS) - (∫ ξ, ⟪L ξ, oddPart u ξ⟫ ∂μS) • sphereAverage u
        - a • ∫ ξ, ‖L ξ‖ • (evenPart u ξ - sphereAverage u) ∂μS⟫ ^ 2
      ≤ ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μS) - ⟪sphereAverage u, e₀⟫ ^ 2)
        * ((∫ ξ, ‖a • L ξ - ‖L ξ‖ • oddPart u ξ‖ ^ 2 ∂μS)
          - ((∫ ξ, ⟪L ξ, oddPart u ξ⟫ ∂μS) - a * ∫ ξ, ‖L ξ‖ ∂μS) ^ 2) := by
  have he₀2 : ‖e₀‖ ^ 2 = 1 := by rw [he₀]; norm_num
  set κ' : ℝ := (∫ ξ, ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ∂μS) - a * ∫ ξ, ‖L (ξ : 𝔼 6)‖ ∂μS
    with hκ'
  -- pointwise Cauchy–Schwarz bound for the paired scalar field
  have hle : ∀ ξ : sphere (0 : 𝔼 6) 1,
      ((⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫)
          * (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')
          + ⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ * ⟪oddPart u (ξ : 𝔼 6), e₀⟫) ^ 2
        ≤ ((⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫) ^ 2
            + (‖evenPart u (ξ : 𝔼 6)‖ ^ 2 - ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ^ 2))
          * ((⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ') ^ 2
            + (‖oddPart u (ξ : 𝔼 6)‖ ^ 2 * ‖L (ξ : 𝔼 6)‖ ^ 2
              - ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ^ 2)) := fun ξ => by
    have hE1 := productMean_cauchy (p := evenPart u (ξ : 𝔼 6)) (z := oddPart u (ξ : 𝔼 6))
      (e := e₀) (V := L (ξ : 𝔼 6)) (inner_evenPart_oddPart hu ξ.2) he₀
    have hα : 0 ≤ ‖evenPart u (ξ : 𝔼 6)‖ ^ 2 - ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ^ 2 := by
      nlinarith [cs_sq (evenPart u (ξ : 𝔼 6)) e₀, he₀2]
    have hβ : 0 ≤ ‖oddPart u (ξ : 𝔼 6)‖ ^ 2 * ‖L (ξ : 𝔼 6)‖ ^ 2
        - ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ^ 2 := by
      nlinarith [cs_sq (L (ξ : 𝔼 6)) (oddPart u (ξ : 𝔼 6))]
    exact pm_elementary
      (x := ⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫)
      (y := ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')
      (c := ⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ * ⟪oddPart u (ξ : 𝔼 6), e₀⟫) hE1 hα hβ
  -- continuity for the integrability of the three fields
  have hcL : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L (ξ : 𝔼 6) :=
    L.continuous.comp continuous_subtype_val
  have hcp : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u (ξ : 𝔼 6) :=
    continuous_evenPart_sphere hu
  have hcz : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => oddPart u (ξ : 𝔼 6) :=
    continuous_oddPart_sphere hu
  have hcPf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪evenPart u (ξ : 𝔼 6), e₀⟫ : ℝ) :=
    hcp.inner continuous_const
  have hcZf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪oddPart u (ξ : 𝔼 6), e₀⟫ : ℝ) :=
    hcz.inner continuous_const
  have hcbf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ : ℝ) :=
    hcL.inner hcp
  have hcgf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ : ℝ) :=
    hcL.inner hcz
  have hcφf : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖L (ξ : 𝔼 6)‖ := hcL.norm
  have ih : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫)
          * (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')
        + ⟪L (ξ : 𝔼 6), evenPart u (ξ : 𝔼 6)⟫ * ⟪oddPart u (ξ : 𝔼 6), e₀⟫) μS :=
    integrable_sphere_of_continuous 6 _
      (((hcPf.sub continuous_const).mul ((hcgf.sub (continuous_const.mul hcφf)).sub
        continuous_const)).add (hcbf.mul hcZf))
  have iF : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫) ^ 2
        + (‖evenPart u (ξ : 𝔼 6)‖ ^ 2 - ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ^ 2)) μS :=
    integrable_sphere_of_continuous 6 _ (((hcPf.sub continuous_const).pow 2).add
      ((hcp.norm.pow 2).sub (hcPf.pow 2)))
  have iG : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ') ^ 2
        + (‖oddPart u (ξ : 𝔼 6)‖ ^ 2 * ‖L (ξ : 𝔼 6)‖ ^ 2
          - ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ^ 2)) μS :=
    integrable_sphere_of_continuous 6 _
      ((((hcgf.sub (continuous_const.mul hcφf)).sub continuous_const).pow 2).add
        (((hcz.norm.pow 2).mul (hcφf.pow 2)).sub (hcgf.pow 2)))
  have hF0 : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 ≤ (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫) ^ 2
      + (‖evenPart u (ξ : 𝔼 6)‖ ^ 2 - ⟪evenPart u (ξ : 𝔼 6), e₀⟫ ^ 2) := fun ξ => by
    nlinarith [cs_sq (evenPart u (ξ : 𝔼 6)) e₀, he₀2,
      sq_nonneg (⟪evenPart u (ξ : 𝔼 6), e₀⟫ - ⟪sphereAverage u, e₀⟫)]
  have hG0 : ∀ ξ : sphere (0 : 𝔼 6) 1,
      0 ≤ (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ') ^ 2
        + (‖oddPart u (ξ : 𝔼 6)‖ ^ 2 * ‖L (ξ : 𝔼 6)‖ ^ 2
          - ⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ ^ 2) := fun ξ => by
    nlinarith [cs_sq (L (ξ : 𝔼 6)) (oddPart u (ξ : 𝔼 6)),
      sq_nonneg (⟪L (ξ : 𝔼 6), oddPart u (ξ : 𝔼 6)⟫ - a * ‖L (ξ : 𝔼 6)‖ - κ')]
  have hCS := sq_integral_le_of_sq_le ih iF iG hF0 hG0 hle
  rw [pm_bigid hu L e₀ a, ← hκ']
  refine hCS.trans_eq ?_
  rw [pm_Fint hu e₀, pm_Gint hu L a hκ']

end HarmonicMap
