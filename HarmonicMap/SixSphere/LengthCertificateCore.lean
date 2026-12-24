module

public import HarmonicMap.Defs.LengthCertificate

/-!
# Concavity of the length-variance certificate in the spread

The certificate polynomial `(C)` of `main.tex` (lines 3573–3726) is concave in the spread `d`: the
coefficient of `-d²` is `c1² (φ² + ε)³ + (4/7) lam φ² ≥ 0`. Hence nonnegativity at the two endpoints
of a range `[d0, d1]` yields nonnegativity throughout. This reduces the two-variable certificate to
eight one-variable polynomial inequalities (four rows, two endpoints each).
-/

@[expose] public section

namespace HarmonicMap

/-- Concavity in `d` of the certificate: nonnegativity at the two endpoints `d0 < d1` of a range
implies nonnegativity throughout, since `(C)` is concave in `d`. -/
theorem lengthCertificate_nonneg_of_endpoints
    {r c0 c1 ε lam e01 e10 e11 q00 q01 q1 q2 d0 d1 d φ : ℝ}
    (hlam : 0 ≤ lam) (hε : 0 ≤ ε) (h01 : d0 < d1) (hd0 : d0 ≤ d) (hd1 : d ≤ d1)
    (h0 : 0 ≤ lengthCertificate r (c0 + c1 * d0) ε lam (e01 * d0) (e10 + e11 * d0)
      (q00 + q01 * d0) q1 q2 d0 φ)
    (h1 : 0 ≤ lengthCertificate r (c0 + c1 * d1) ε lam (e01 * d1) (e10 + e11 * d1)
      (q00 + q01 * d1) q1 q2 d1 φ) :
    0 ≤ lengthCertificate r (c0 + c1 * d) ε lam (e01 * d) (e10 + e11 * d) (q00 + q01 * d) q1 q2 d
      φ := by
  have key : (d1 - d0) * lengthCertificate r (c0 + c1 * d) ε lam (e01 * d) (e10 + e11 * d)
        (q00 + q01 * d) q1 q2 d φ
      = (d1 - d) * lengthCertificate r (c0 + c1 * d0) ε lam (e01 * d0) (e10 + e11 * d0)
          (q00 + q01 * d0) q1 q2 d0 φ
        + (d - d0) * lengthCertificate r (c0 + c1 * d1) ε lam (e01 * d1) (e10 + e11 * d1)
          (q00 + q01 * d1) q1 q2 d1 φ
        + (d - d0) * (d1 - d) * (d1 - d0)
          * (c1 ^ 2 * (φ ^ 2 + ε) ^ 3 + 4 / 7 * lam * φ ^ 2) := by
    unfold lengthCertificate; ring
  have hrhs : 0 ≤ (d1 - d) * lengthCertificate r (c0 + c1 * d0) ε lam (e01 * d0) (e10 + e11 * d0)
          (q00 + q01 * d0) q1 q2 d0 φ
        + (d - d0) * lengthCertificate r (c0 + c1 * d1) ε lam (e01 * d1) (e10 + e11 * d1)
          (q00 + q01 * d1) q1 q2 d1 φ
        + (d - d0) * (d1 - d) * (d1 - d0)
          * (c1 ^ 2 * (φ ^ 2 + ε) ^ 3 + 4 / 7 * lam * φ ^ 2) := by
    have hp1 : 0 ≤ (d1 - d) * lengthCertificate r (c0 + c1 * d0) ε lam (e01 * d0) (e10 + e11 * d0)
          (q00 + q01 * d0) q1 q2 d0 φ := mul_nonneg (by linarith) h0
    have hp2 : 0 ≤ (d - d0) * lengthCertificate r (c0 + c1 * d1) ε lam (e01 * d1) (e10 + e11 * d1)
          (q00 + q01 * d1) q1 q2 d1 φ := mul_nonneg (by linarith) h1
    have hp3 : 0 ≤ (d - d0) * (d1 - d) * (d1 - d0)
          * (c1 ^ 2 * (φ ^ 2 + ε) ^ 3 + 4 / 7 * lam * φ ^ 2) := by
      apply mul_nonneg
      · apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      · have : 0 ≤ (φ ^ 2 + ε) ^ 3 := by positivity
        nlinarith [sq_nonneg c1, sq_nonneg φ, mul_nonneg hlam (sq_nonneg φ)]
    linarith
  have hmul : 0 ≤ (d1 - d0) * lengthCertificate r (c0 + c1 * d) ε lam (e01 * d) (e10 + e11 * d)
      (q00 + q01 * d) q1 q2 d φ := by rw [key]; exact hrhs
  exact (mul_nonneg_iff_of_pos_left (sub_pos.2 h01)).1 hmul

end HarmonicMap
