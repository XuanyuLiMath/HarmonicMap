# Part III · Progress and handoff

**2026-12-30 UTC · Campaign active.** The author authorized autonomous completion of the smooth-link case, including subagent work. Full Sobolev regularity is outside the requested scope. The current goal requires approval of the [exact pilot and placement change](PART3_PILOT.md) before any new freeze. That decision is pending. Independent helper proofs continue. The three existing public drafts are still open. No new placeholders, frozen declarations or completed audit seals have been added.

```text
DRAFT_ANCHORS: 0 registered for Part III
UNREGISTERED_SORRIES: 3 in HarmonicMap/Statement.lean at lines 382, 392 and 404
DRAFT_IMPORT_VIOLATIONS: 0 for registered anchors. HarmonicMap.lean:312 imports the legacy drafts via HarmonicMap.Statement
SEALED_THIS_TURN: 0
```

### Source recovery · 2026-12-27 UTC

While writing the new skew-tail argument I reused the path of the untracked [SelfOddSum](HarmonicMap/SixSphere/SelfOddSum.lean). I moved that argument to [SelfOddSkewSum](HarmonicMap/SixSphere/SelfOddSkewSum.lean) and reconstructed `self_odd_sum_le`, `self_spectral_even_le_reserve` and `self_spectral_even_le` from [III.1.4](main.tex#L5094), [III.1.7](main.tex#L5912) and the audited name ledger. No earlier file copy was available to verify byte equality or the exact types of the two exports without external callers. An independent review and a caller check exposed the need to subtract the (TC1) surplus from the even sum in the middle declaration. The corrected proof preserves that surplus. The 6,635-job check passed for the unchanged consumers `SelfGC`, `SelfG12OddSum` and `SelfG15OddSum`. The coordinator now checks for prior files before adding new modules.

### Revised manuscript · 2026-12-29 UTC

At the author's request I reviewed the remaining Part III proof before continuing Lean. The working [main.tex](main.tex#L13564) has Git blob `b2c0bead4436e1b7f2859154bb9e1658231a6359` and SHA-256 `0BC596ECD1C137C3962AA3BC997F973F0946AF59005A0EEC0CDA3DA9635DCA52`. The historical source hashes in the baseline and pilot refer to the earlier file. The text through III.3E.6 and the final classification proof are unchanged. The latter now starts at [21929](main.tex#L21929). All 482 explicit labels were preserved. The updated [plan](PART3_PLAN.md#work-sequence-after-the-pilot) is a source outline. No graph or audit seal is inferred from this review.

| Source | Replacement and independent check |
|---|---|
| [III.3E.7](main.tex#L13564) | Use uniform bounds on the two linear coefficients, complete three squares in (M.12) and check four quadratics in (M.13). The least minimum exceeds .00157. |
| [III.4A.2](main.tex#L13743) and [III.4B.1](main.tex#L14136) | Reserve 28.9 on the even remainder directly. A single elimination with pivots 3.75, 47, 143, 261, 395 and 2.5 times the round eigenvalue leaves at least .7015 on the second moment. This removes the minimizing profile and weak limit. Reviewed through (WR5) and subsequent uses. |
| [III.4A.3](main.tex#L13826) | Expand the shifted weight directly. The two moment recurrences give an upper bound .293 below the required .37. Rational evaluation checked locally. |
| [III.4B.2–3](main.tex#L14255) | The weighted mean gives a homogeneous quartic and the projection off the two low modes gives two sextics by endpoint convexity. The shift Y = 1.8 b + z′ works in all three. An independent rational calculation confirmed all 19 coefficient bounds and eight subsequent pivots. No division by b is needed. |
| [III.4B.4](main.tex#L14363) | Use the non-strict trace bound for the zero profile. |
| [III.4B.5](main.tex#L14427) | Clear the two denominators of (W4b). Bernstein coefficients of degree (4,2) on two intervals in squared height give minima above 17.69 and 17.27. Both values independently confirmed. |
| [III.4C.1](main.tex#L14631) | For (XY2) use weights 4/5 and 3/5 at degrees 0 and 2, and 1 elsewhere. The first five rational costs are 3/2, 35/24, 5967/4000, 11/8 and 16262/11025. All later costs are at most 5/4. |
| [III.4C.1](main.tex#L14643) | In (XY1) the odd base term and even mean term are orthogonal. The second moment and Jensen give 6.43 and 2.21, eliminating a fourth moment and the bound .04215 on the matched mean. The final costs remain .60, .346 and 2.15. Independent arithmetic checked both this estimate and (XY2). |
| [III.4E.1](main.tex#L15190) and [III.4E.4](main.tex#L15476) | Direct degree-14 Bernstein bounds in the radius replace the concavity argument for (WJ2) and the individual coefficient estimates for (WH12) and (WH14). All 17 tests, including their 255 coefficients and interval coverage, passed independent exact checks. The largest coefficient in the weighted test is below 11.953. [The degree-two radial gain](main.tex#L15150) uses the tangent of III.4A.3 and the gap five on an odd height profile. |
| [III.4E.3](main.tex#L15386) | For (WJ3) use the intersection of the two moment bounds, then six polynomial tests per parity and row. Independent arithmetic confirmed all 860 degree-nine coefficients with minimum 7/4000 and the stronger small-radius bound. |
| [III.4E.4](main.tex#L15496) | For (4E.1) the variable t is the squared multiplier divided by the bound on the second column of (WJ2). The first six cubics have all 24 Bernstein coefficients greater than 32. The remaining ten quadratic discriminants are less than −480. Both margins and the zero cases passed independent arithmetic review. |
| [III.4F.2](main.tex#L15687) | A further simplification during formalization replaces the auxiliary polynomial bounds by two tables. Integrate the six squared norms and ten low pairings with the single radius recurrence through degree sixteen. Exact interval arithmetic checked all entries and the twelve resulting norm comparisons. Tectonic rendered the tables on pages 168 and 169. |
| [III.4F.3](main.tex#L15836) | Use the first diagonal and determinant of four cleared forms and three scalar polynomials on the whole interval. An independent computation passed all 69 Bernstein checks. Retain the bound on w for III.4G.1 by an explicit quadratic identity. The new proof renders on pages 169 and 170. |
| [III.4G.2](main.tex#L16031) | Two polynomial bounds in (WH17) cover all 13 rows of the even comparison. Keep the odd estimate. |
| [III.5A.2](main.tex#L16436) | Use the nine nonnegative coefficients of the degree-eight potential difference in the radius. Complete squares around 3/4 for the remainder. The two skew differences factor with positive coefficients. All four identities agree at eleven distinct rational radii and have degree at most eight. |
| [III.5A.3](main.tex#L16621) | Integrate the two residual squares directly using the same radius recurrence through degree twelve. The squared norms are below 5.41 and 4.12. Use non-strict homogeneous bounds to include zero spread. Pages 176 and 178 of the Tectonic build were checked visually. |
| [III.5B.2](main.tex#L16778) | In the trace pairing, project to degrees at least four using the test field. The degree-four output has only the lowering input at cost 1.2. Higher outputs have squared dual cost at most 1.25. Independent review confirmed the single coefficient 6.306 and the unchanged charge 72.4. The degree-three output need not vanish before testing. |
| [III.5B.3](main.tex#L16844) | Bound the six blocks in (HT5) by their signed entries. Use the two independent coefficient maxima at each degree-12 Bernstein index. The smallest margin exceeds 19 across the 72 ordered choices of parity and blocks. Tectonic pages 180 and 181 checked visually. |
| [III.5C.2](main.tex#L17089) | Keep the 30 scalar recurrence checks, then rescale the two outer variables and check the three trailing principal minors at each of nine knots. Independent rational verification gave minima exceeding 1,100, 9,600 and 100,000. Tectonic pages 183 and 184 checked visually. |
| [III.5C.3](main.tex#L17159) | Test the remaining 6Δ term with an affine function of s. Evaluate the squared error by the radius moments from −2 to 10. The reviewer identified a factor of two in the preliminary arithmetic for the cross term in Q. Both checks now give A > 0.125, abs(B) < 0.77 and C > 2. No weakening of (SC3) is needed. |
| [III.5D.2](main.tex#L17351) and [III.5G.2](main.tex#L18351) | Weighted Cauchy on (TM) and degree-13 Bernstein coefficients handle the odd and even parities. All coefficient margins and absent entries checked. |
| [III.5E.1](main.tex#L17718) | For (OC3), apply degree-20 Bernstein coefficients directly to the original weights on the full interval. Independent exact calculations for all 16 order pairs and 21 indices agree. The minimum before rounding exceeds 4.905 at index 10 and orders 0, 1. The printed bounds leave 3. |
| [III.5E.3](main.tex#L17869) | For (OH1) use rational numerator coordinates, then test the determinant on the two halves of the radius interval. Independent computations agreed on the four floors 57, 11, 443 and 68 and the centered variance below 77. |
| [III.5F.1](main.tex#L18000) and [III.5F.2](main.tex#L18090) | The degree-12 tests give (ON) and the pointwise part of (5F.4) directly. The remaining degree-6 test splits at .46. The exact potential and shifted square have averages above −.616 and below .252, respectively. |
| [III.6B](main.tex#L19104) and [III.6C](main.tex#L19644) | Dual matrix identity and one negative square for the mixing terms. Seven degree-24 tests, 175 strict coefficient inequalities. |
| [III.6B.4](main.tex#L19541) | For (ET2) test the nonnegative form on W − λe₃ and integrate the derivative of e₃ by parts. The exact residual −128r/891 vanishes by orthogonality. Independent checks confirmed the signs, norms and ratio 72/1859. Tectonic regenerated pages 208–209. The replacement preserves line numbers. |
| [III.6C.2](main.tex#L19674) | The projection minimizes over multiples of r. An integer multiple suffices for each of the twelve upper bounds. One moment recurrence evaluates the squares through degree 22. Independent rational checks passed for all twelve at both endpoints for π, with the four weighted sums below 85, 30, 74 and 149. The revision keeps the original table bounds and line numbers. Tectonic regenerated pages 210–211. The missing bibliography still leaves unresolved citations. |
| [III.7B.2](main.tex#L20084) and [III.7B.5](main.tex#L20446) | For (7B.1), (EV13), (7B.4) and (7B.5), integrate in r and subtract the exact low projections. The squared remainders use moments through degrees 22 and 30 respectively. Independent rational checks confirmed all rows and the sign of the derivative. All labels survived the 67-line reduction. Tectonic regenerated the PDF and pages 215, 216 and 219 were checked visually. |
| [III.7B.8](main.tex#L20650) | Apply the same .708 skew estimate to pure and mixed terms. Exact rounding with this factor gives the two skew triples bounded by (2.19, 2.88, .73) before D and (.6, 3.7, .75) at degree seven including D. All ten coefficients of the two quartic differences are positive. Rechecked the 482 labels, embedded computations and rebuilt pages 221–222. |
| [III.7D.2](main.tex#L21202) | For (FI22) the sharper factor 1/2 is needed. Apply the two elementary projection identities directly to the orthogonal pair z and Tz. This avoids the choice of an adapted frame. For [the fifth symmetric mode](main.tex#L21248) in (FI23), one square (X − 35V)² suffices throughout 0 ≤ p ≤ 1. The coefficients of X² and V² are bounded by 21.877 + 1.980p and 269. |
| [III.7D.3](main.tex#L21335) | In the centered alignment formula, the inequality m₂² < 6 gives an absolute bound on the mixed product by 3tᵢ² + δᵢ²/2. Every uncentered term is nonnegative and the sum is at most 5.29p². The separate estimate with the reciprocal of aᵢ + A is unnecessary. |
| [III.7C.1](main.tex#L20772) | (FI6) uses a cubic remainder and one positive quadratic. In [(FI7)](main.tex#L20814) a finite polynomial with nonnegative coefficients in the two endpoint distances replaces the infinite series. The [weighted correction](main.tex#L20828) follows by clearing the four denominators and using g(g−1)² ≥ 0. Independent arithmetic confirmed all three remainders. The earlier PDF pages 223–224 were checked before the III.7B revision. |
| [III.7C.3](main.tex#L20878) | For (FI29), 28 quadratics on two intervals with the two endpoint values of T. The leading coefficient can equal 2.87. |
| [III.7C.4](main.tex#L21023) | The (FR5) numerator after subtracting .0008Bg² is affine in g. Both endpoints on each side of the join follow by squares and affine remainders. Independent exact checks passed for all four lower bounds. The earlier PDF page 226 was checked before the III.7B revision. |
| [III.8.3](main.tex#L21575) and [III.8.6](main.tex#L21819) | Use the lower parameter in the denominator and the upper parameter in the source. Apply Bernstein averaging to polynomial inputs before the inverse costs. The two-variable degree is now (4,2). Both signs at 1,800 indices and the case g = 0 checked. |

Independent mathematical reviewers found no outstanding issues in the first revision, the new even estimate or the direct norm calculation. These are manuscript checks. See the verified checkpoints below for Lean evidence. The embedded Python ran with assertions enabled and returned the five-sphere counts [331, 2095, 0, 8093], depth 28, and passed the spread and final tests. Tectonic produced a PDF with no overfull boxes or unresolved equation labels. The repository lacks `references.bib`, so bibliography citations remain unresolved. No bibliography entries were fabricated.

## Verified checkpoint

[**`HarmonicMap.isometry_or_g_nineteen_self`**](HarmonicMap/SixSphere/SelfG19.lean#L23) starts from a nonconstant stable smooth self-link. Its second alternative retains a single pair of singular bases and gives x₆ > .563, v < .059, .135 < d < .226, ℓ < .10, z < .388, e_* < .065, z e_* < .010, w < .066, Z₀ < .448, s > .938 and X < 1.754. The orthogonal branch has the same matrix and pointwise conclusion as the classification target. The remaining branch requires further exclusions, using the angular comparison in [III.2A](main.tex#L10418). The angular budgets, stress and target identities and the exact formulas [(W7)](main.tex#L10713), [(AE), (AF) and (XY)](main.tex#L10844), [the cost bound (JC)](main.tex#L10985), (2B.2), (AX5), [the comparison (2B.3)](main.tex#L11179), [the angular identities and bounds (2C.1)–(2C.4)](main.tex#L11206), [the full transverse reduction (TM)](main.tex#L11380), [the single-pair transfers (HT2)](main.tex#L11444), [the smooth scalar gaps](main.tex#L11526), [the two even moments](main.tex#L11620), [the scalar derivative expansions](main.tex#L11662), [the retained spherical comparison (DE), (3A.1) and (FL4)](main.tex#L11794), [the rotation identity and cubic bounds (RE1), (3A.2), (SN1), (RE3), (RE13) and (RE14)](main.tex#L11922), [the odd signed comparison](main.tex#L12139), [the even tail and fourth projection](main.tex#L12429), [the angular-linear bound (RE9)](main.tex#L12527), [the two moment costs (RE10)](main.tex#L12599), [the spherical comparison in reflection coordinates (RE11)](main.tex#L12815), [the signed cubic estimates (FI3), (FI4) and (FI26)](main.tex#L12894), [the parity identity, even bounds and normalization (M.1)–(M.3)](main.tex#L13107), [the cubic centering and leading terms (M.4)–(M.7)](main.tex#L13223), [the leading bound and adjacent pairings (M.8)–(M.9)](main.tex#L13341), [the weak block and two sources in (M.11)](main.tex#L13413), [the strict strong moment bound](HarmonicMap/SixSphere/SelfMomentGlobal.lean#L25) through (M.13), [the weak radial estimate (WR)](HarmonicMap/SixSphere/SelfWRApplied.lean#L30), [the weak estimate with the signed trace (GP2)](HarmonicMap/SixSphere/SelfGPMatched.lean#L125), [the even weak rotation (WR5)](HarmonicMap/SixSphere/SelfWRFiveApplied.lean#L31), [the combined odd estimate (4B.4)](HarmonicMap/SixSphere/SelfWRFourMatched.lean#L52), [the displacement bound (4C.1)](HarmonicMap/SixSphere/SelfXYCylinder.lean#L30), [the multiplier bound (XY2)](HarmonicMap/SixSphere/SelfXYTwoScaled.lean#L25), [the matched bound (XY1)](HarmonicMap/SixSphere/SelfXYOneMatched.lean#L33), [the displacement split](HarmonicMap/SixSphere/SelfDeltaApplied.lean#L32), [the weak average (XY3a)](HarmonicMap/SixSphere/SelfXYThreeMatched.lean#L37), [the combined degree-two estimate](HarmonicMap/SixSphere/SelfAWTwoMatched.lean#L39), [the diagonal series (4C.2)](HarmonicMap/SixSphere/SelfAWDiagonalRadial.lean#L39), [the strong even tail (4D.2)](HarmonicMap/SixSphere/SelfXOFourTwo.lean#L29), [the matched estimate (XO)](HarmonicMap/SixSphere/SelfXOMatched.lean#L37), [the angular comparison of III.4E.1](HarmonicMap/SixSphere/SelfWJLink.lean#L30), [its integrated form](HarmonicMap/SixSphere/SelfWJRadial.lean#L39), [the high mixed terms of (AW3)](HarmonicMap/SixSphere/SelfWHMixedLink.lean#L29), [the seven diagonal bounds (WJ3)](HarmonicMap/SixSphere/SelfWDTable.lean#L29), [the reflected estimate (WH12)](HarmonicMap/SixSphere/SelfWDLink.lean#L51), [the radial gap six](HarmonicMap/SixSphere/SelfWDSixLink.lean#L42), [the matched interaction](HarmonicMap/SixSphere/SelfWDMatched.lean#L33), [the round energy comparison by angular degree](HarmonicMap/SixSphere/SelfCylResolve.lean), [the weak allocation of (RE11)](HarmonicMap/SixSphere/SelfCylPair.lean), [the combined high interactions](HarmonicMap/SixSphere/SelfWHHighLink.lean), [both bounds in (WH4)](HarmonicMap/SixSphere/SelfWHFour.lean), the [even](HarmonicMap/SixSphere/SelfWHSixLinkEven.lean) and [odd](HarmonicMap/SixSphere/SelfWHSixLinkOdd.lean) sources of (WH6), the [signed low interaction](HarmonicMap/SixSphere/SelfWHLowLink.lean), the [integrated (4F.1) balance](HarmonicMap/SixSphere/SelfWHRemaining.lean), the [(WH13) and (FI27) application](HarmonicMap/SixSphere/SelfWGLink.lean), the [positive weak angular comparison](HarmonicMap/SixSphere/SelfWZTotal.lean), the [full Chapter 4 comparison](HarmonicMap/SixSphere/SelfWSAlternative.lean), [the odd first mode (AK1)](HarmonicMap/SixSphere/SelfAKMatched.lean), [the even first mode (AK2)](HarmonicMap/SixSphere/SelfAKEvenMatched.lean), [the odd](HarmonicMap/SixSphere/SelfAKOddComplete.lean) and [even](HarmonicMap/SixSphere/SelfAKEvenComplete.lean) shifted cubic forms, [the two-direction scalar comparison (HT5)](HarmonicMap/SixSphere/SelfHTFive.lean), [the high angular tail](HarmonicMap/SixSphere/SelfHTTail.lean), [the radial transfer](HarmonicMap/SixSphere/SelfHTLinkTransfer.lean), [the signed cubic pair](HarmonicMap/SixSphere/SelfHTPairLeft.lean), [the even angular estimate](HarmonicMap/SixSphere/SelfFELink.lean), [(SC3)](HarmonicMap/SixSphere/SelfSCLink.lean), [the odd two-to-three pairing](HarmonicMap/SixSphere/SelfOCOnePair.lean), [the even dual estimate](HarmonicMap/SixSphere/SelfECTwo.lean), [the even pairing](HarmonicMap/SixSphere/SelfECLink.lean), [the odd pairing](HarmonicMap/SixSphere/SelfOCLink.lean), [(FO3)](HarmonicMap/SixSphere/SelfFOLink.lean), [(OC2)](HarmonicMap/SixSphere/SelfOCTwoLink.lean), [(OC3)–(OC4)](HarmonicMap/SixSphere/SelfOCThreeLink.lean), [(5E.2)](HarmonicMap/SixSphere/SelfOCFiveLink.lean), [the combined odd comparison](HarmonicMap/SixSphere/SelfOSComplete.lean), [the even comparison](HarmonicMap/SixSphere/SelfETComplete.lean), [the scalar bound](HarmonicMap/SixSphere/SelfFLFrame.lean), [the even quadratic](HarmonicMap/SixSphere/SelfHBEvenComplete.lean), [the odd quadratic](HarmonicMap/SixSphere/SelfHBOddComplete.lean), [the even round estimate](HarmonicMap/SixSphere/SelfHBEvenRound.lean), [the odd round estimate](HarmonicMap/SixSphere/SelfHBOddRound.lean), [the latitude alternative](HarmonicMap/SixSphere/SelfHRAlternative.lean), [the angular reduction](HarmonicMap/SixSphere/SelfHDComparison.lean), [the actual rotation](HarmonicMap/SixSphere/SelfHJPair.lean), [the even forms](HarmonicMap/SixSphere/SelfHJEven.lean), [the shifted mean](HarmonicMap/SixSphere/SelfHJShift.lean), [the combined alternative](HarmonicMap/SixSphere/SelfHKAlternative.lean), [the first signed pair](HarmonicMap/SixSphere/SelfLAZeroLink.lean), [the second pair with cubic correction](HarmonicMap/SixSphere/SelfLBLink.lean), [the full six-row comparison](HarmonicMap/SixSphere/SelfLDBalance.lean), [the projected high mean](HarmonicMap/SixSphere/SelfLFEV.lean), [the elimination of that mean](HarmonicMap/SixSphere/SelfLJBalance.lean), [the three angular columns](HarmonicMap/SixSphere/SelfLMBalance.lean), [the alternative with (FI1)](HarmonicMap/SixSphere/SelfLPAlternative.lean), [the quadratic completion](HarmonicMap/SixSphere/SelfLTAlternative.lean), [the angular part of (EV7)](HarmonicMap/SixSphere/SelfLVBound.lean), [the (EV7) estimate](HarmonicMap/SixSphere/SelfMDAlternative.lean), [the reduced mean](HarmonicMap/SixSphere/SelfMFAlternative.lean), [the energy estimate](HarmonicMap/SixSphere/SelfMGLink.lean), [the fixed costs](HarmonicMap/SixSphere/SelfMHAlternative.lean), [the common parameters](HarmonicMap/SixSphere/SelfMIAlternative.lean), [the three rows](HarmonicMap/SixSphere/SelfMJAlternative.lean), [the trace and skew estimates](HarmonicMap/SixSphere/SelfMLAlternative.lean), [the positivity bounds](HarmonicMap/SixSphere/SelfMNAlternative.lean), [the finite comparison](HarmonicMap/SixSphere/SelfMUAlternative.lean), [the signed input data](HarmonicMap/SixSphere/SelfMZData.lean), [the fixed gain](HarmonicMap/SixSphere/SelfNEFixed.lean), [the scalar source](HarmonicMap/SixSphere/SelfNPTrace.lean) and [the matrix sources](HarmonicMap/SixSphere/SelfNWMatrix.lean) are integrated via [SelfEstimates](HarmonicMap/SixSphere/SelfEstimates.lean).

The full local build passed 14,620 jobs. The [ledger](#consolidated-axiom-probe-ledger) lists 4,717 public theorems in the closure of 3,641 Self modules and twelve shared names. The 723 auxiliary definitions are in [Defs/SelfComparison](HarmonicMap/Defs/SelfComparison.lean), the four files listed under (TM), [Defs/SelfRadialPair](HarmonicMap/Defs/SelfRadialPair.lean), [Defs/SelfZonal](HarmonicMap/Defs/SelfZonal.lean), [Defs/SelfDE](HarmonicMap/Defs/SelfDE.lean), [Defs/SelfRE](HarmonicMap/Defs/SelfRE.lean), [Defs/SelfOdd](HarmonicMap/Defs/SelfOdd.lean), [Defs/SelfEven](HarmonicMap/Defs/SelfEven.lean), [Defs/SelfEvenForm](HarmonicMap/Defs/SelfEvenForm.lean), [Defs/SelfEvenPrice](HarmonicMap/Defs/SelfEvenPrice.lean), [Defs/SelfEvenCore](HarmonicMap/Defs/SelfEvenCore.lean), [Defs/SelfEvenComm](HarmonicMap/Defs/SelfEvenComm.lean), [Defs/SelfSphere](HarmonicMap/Defs/SelfSphere.lean), [Defs/SelfMoment](HarmonicMap/Defs/SelfMoment.lean), [Defs/SelfMomentTwo](HarmonicMap/Defs/SelfMomentTwo.lean), [Defs/SelfMomentPair](HarmonicMap/Defs/SelfMomentPair.lean), [Defs/SelfMomentAction](HarmonicMap/Defs/SelfMomentAction.lean), [Defs/SelfWR](HarmonicMap/Defs/SelfWR.lean), [Defs/SelfWRBand](HarmonicMap/Defs/SelfWRBand.lean), [Defs/SelfWRDensity](HarmonicMap/Defs/SelfWRDensity.lean), [Defs/SelfWRMoment](HarmonicMap/Defs/SelfWRMoment.lean), [Defs/SelfWRWeight](HarmonicMap/Defs/SelfWRWeight.lean), [Defs/SelfWRSix](HarmonicMap/Defs/SelfWRSix.lean), [Defs/SelfWRFour](HarmonicMap/Defs/SelfWRFour.lean), [Defs/SelfWHSharp](HarmonicMap/Defs/SelfWHSharp.lean), [Defs/SelfXY](HarmonicMap/Defs/SelfXY.lean), [Defs/SelfAW](HarmonicMap/Defs/SelfAW.lean), [Defs/SelfXO](HarmonicMap/Defs/SelfXO.lean), [Defs/SelfWJ](HarmonicMap/Defs/SelfWJ.lean), [Defs/SelfWD](HarmonicMap/Defs/SelfWD.lean), [Defs/SelfWDPair](HarmonicMap/Defs/SelfWDPair.lean), [Defs/SelfWDFees](HarmonicMap/Defs/SelfWDFees.lean), [Defs/SelfCyl](HarmonicMap/Defs/SelfCyl.lean), [Defs/SelfWHOne](HarmonicMap/Defs/SelfWHOne.lean), [Defs/SelfWHLower](HarmonicMap/Defs/SelfWHLower.lean), [Defs/SelfWHForm](HarmonicMap/Defs/SelfWHForm.lean), [Defs/SelfWHSix](HarmonicMap/Defs/SelfWHSix.lean), [Defs/SelfWHTen](HarmonicMap/Defs/SelfWHTen.lean), [Defs/SelfWG](HarmonicMap/Defs/SelfWG.lean), [Defs/SelfWS](HarmonicMap/Defs/SelfWS.lean), [Defs/SelfWSBalance](HarmonicMap/Defs/SelfWSBalance.lean), [Defs/SelfWSStrong](HarmonicMap/Defs/SelfWSStrong.lean), [Defs/SelfWSPenalty](HarmonicMap/Defs/SelfWSPenalty.lean), [Defs/SelfAK](HarmonicMap/Defs/SelfAK.lean), [Defs/SelfAKOdd](HarmonicMap/Defs/SelfAKOdd.lean), [Defs/SelfAKFrame](HarmonicMap/Defs/SelfAKFrame.lean), [Defs/SelfAKEven](HarmonicMap/Defs/SelfAKEven.lean), [Defs/SelfAngularL2](HarmonicMap/Defs/SelfAngularL2.lean), [Defs/SelfAKSquare](HarmonicMap/Defs/SelfAKSquare.lean), [Defs/SelfAKDiagonal](HarmonicMap/Defs/SelfAKDiagonal.lean), [Defs/SelfHTBlock](HarmonicMap/Defs/SelfHTBlock.lean), [Defs/SelfFE](HarmonicMap/Defs/SelfFE.lean), [Defs/SelfFEMinors](HarmonicMap/Defs/SelfFEMinors.lean), [Defs/SelfFEForm](HarmonicMap/Defs/SelfFEForm.lean), [Defs/SelfSC](HarmonicMap/Defs/SelfSC.lean), [Defs/SelfSCForm](HarmonicMap/Defs/SelfSCForm.lean), [Defs/SelfHB](HarmonicMap/Defs/SelfHB.lean), [Defs/SelfOCBlock](HarmonicMap/Defs/SelfOCBlock.lean), [Defs/SelfOCNorm](HarmonicMap/Defs/SelfOCNorm.lean), [Defs/SelfFO](HarmonicMap/Defs/SelfFO.lean), [Defs/SelfOCThree](HarmonicMap/Defs/SelfOCThree.lean), [Defs/SelfOCFive](HarmonicMap/Defs/SelfOCFive.lean), [Defs/SelfOCFiveRows](HarmonicMap/Defs/SelfOCFiveRows.lean), [Defs/SelfOH](HarmonicMap/Defs/SelfOH.lean), [Defs/SelfOS](HarmonicMap/Defs/SelfOS.lean), [Defs/SelfOSDiv](HarmonicMap/Defs/SelfOSDiv.lean), [Defs/SelfOSMove](HarmonicMap/Defs/SelfOSMove.lean), [Defs/SelfET](HarmonicMap/Defs/SelfET.lean), [Defs/SelfFL](HarmonicMap/Defs/SelfFL.lean), [Defs/SelfHBForm](HarmonicMap/Defs/SelfHBForm.lean), [Defs/SelfHR](HarmonicMap/Defs/SelfHR.lean), [Defs/SelfHD](HarmonicMap/Defs/SelfHD.lean), [Defs/SelfHDLow](HarmonicMap/Defs/SelfHDLow.lean), [Defs/SelfHK](HarmonicMap/Defs/SelfHK.lean), [Defs/SelfLA](HarmonicMap/Defs/SelfLA.lean), [Defs/SelfLAZero](HarmonicMap/Defs/SelfLAZero.lean), [Defs/SelfLAProduct](HarmonicMap/Defs/SelfLAProduct.lean), [Defs/SelfLB](HarmonicMap/Defs/SelfLB.lean), [Defs/SelfLBCoeff](HarmonicMap/Defs/SelfLBCoeff.lean), [Defs/SelfLBRadial](HarmonicMap/Defs/SelfLBRadial.lean), [Defs/SelfLBPair](HarmonicMap/Defs/SelfLBPair.lean), [Defs/SelfLC](HarmonicMap/Defs/SelfLC.lean), [Defs/SelfLCTerms](HarmonicMap/Defs/SelfLCTerms.lean), [Defs/SelfLD](HarmonicMap/Defs/SelfLD.lean), [Defs/SelfLDBalance](HarmonicMap/Defs/SelfLDBalance.lean), [Defs/SelfLE](HarmonicMap/Defs/SelfLE.lean), [Defs/SelfLF](HarmonicMap/Defs/SelfLF.lean), [Defs/SelfLG](HarmonicMap/Defs/SelfLG.lean), [Defs/SelfLH](HarmonicMap/Defs/SelfLH.lean), [Defs/SelfLI](HarmonicMap/Defs/SelfLI.lean), [Defs/SelfLJ](HarmonicMap/Defs/SelfLJ.lean), [Defs/SelfLK](HarmonicMap/Defs/SelfLK.lean), [Defs/SelfLL](HarmonicMap/Defs/SelfLL.lean), [Defs/SelfLM](HarmonicMap/Defs/SelfLM.lean), [Defs/SelfLMForm](HarmonicMap/Defs/SelfLMForm.lean), [Defs/SelfLMBalance](HarmonicMap/Defs/SelfLMBalance.lean), [Defs/SelfLO](HarmonicMap/Defs/SelfLO.lean), [Defs/SelfLP](HarmonicMap/Defs/SelfLP.lean), [Defs/SelfLPBalance](HarmonicMap/Defs/SelfLPBalance.lean), [Defs/SelfLQ](HarmonicMap/Defs/SelfLQ.lean), [Defs/SelfLR](HarmonicMap/Defs/SelfLR.lean), [Defs/SelfLS](HarmonicMap/Defs/SelfLS.lean), [Defs/SelfLT](HarmonicMap/Defs/SelfLT.lean), [Defs/SelfLTBalance](HarmonicMap/Defs/SelfLTBalance.lean), [Defs/SelfLU](HarmonicMap/Defs/SelfLU.lean), [Defs/SelfLV](HarmonicMap/Defs/SelfLV.lean), [Defs/SelfLW](HarmonicMap/Defs/SelfLW.lean), [Defs/SelfLY](HarmonicMap/Defs/SelfLY.lean), [Defs/SelfLZ](HarmonicMap/Defs/SelfLZ.lean), [Defs/SelfMC](HarmonicMap/Defs/SelfMC.lean), [Defs/SelfMD](HarmonicMap/Defs/SelfMD.lean), [Defs/SelfMDBalance](HarmonicMap/Defs/SelfMDBalance.lean), [Defs/SelfME](HarmonicMap/Defs/SelfME.lean), [Defs/SelfMFBalance](HarmonicMap/Defs/SelfMFBalance.lean), [Defs/SelfMG](HarmonicMap/Defs/SelfMG.lean), [Defs/SelfMHBalance](HarmonicMap/Defs/SelfMHBalance.lean), [Defs/SelfMI](HarmonicMap/Defs/SelfMI.lean), [Defs/SelfMIParameters](HarmonicMap/Defs/SelfMIParameters.lean), [Defs/SelfMJ](HarmonicMap/Defs/SelfMJ.lean), [Defs/SelfMJCost](HarmonicMap/Defs/SelfMJCost.lean), [Defs/SelfMJBalance](HarmonicMap/Defs/SelfMJBalance.lean), [Defs/SelfML](HarmonicMap/Defs/SelfML.lean), [Defs/SelfMLPoly](HarmonicMap/Defs/SelfMLPoly.lean), [Defs/SelfMLBalance](HarmonicMap/Defs/SelfMLBalance.lean), [Defs/SelfMN](HarmonicMap/Defs/SelfMN.lean), [Defs/SelfMNBalance](HarmonicMap/Defs/SelfMNBalance.lean), [Defs/SelfMO](HarmonicMap/Defs/SelfMO.lean), [Defs/SelfMP](HarmonicMap/Defs/SelfMP.lean), [Defs/SelfMPFull](HarmonicMap/Defs/SelfMPFull.lean), [Defs/SelfMQ](HarmonicMap/Defs/SelfMQ.lean), [Defs/SelfMR](HarmonicMap/Defs/SelfMR.lean), [Defs/SelfMS](HarmonicMap/Defs/SelfMS.lean), [Defs/SelfMU](HarmonicMap/Defs/SelfMU.lean), [Defs/SelfMY](HarmonicMap/Defs/SelfMY.lean), [Defs/SelfMYProfiles](HarmonicMap/Defs/SelfMYProfiles.lean), [Defs/SelfMZ](HarmonicMap/Defs/SelfMZ.lean), [Defs/SelfNB](HarmonicMap/Defs/SelfNB.lean), [Defs/SelfNC](HarmonicMap/Defs/SelfNC.lean), [Defs/SelfNE](HarmonicMap/Defs/SelfNE.lean), [Defs/SelfNF](HarmonicMap/Defs/SelfNF.lean), [Defs/SelfNG](HarmonicMap/Defs/SelfNG.lean), [Defs/SelfNH](HarmonicMap/Defs/SelfNH.lean), [Defs/SelfNHProfiles](HarmonicMap/Defs/SelfNHProfiles.lean), [Defs/SelfNI](HarmonicMap/Defs/SelfNI.lean), [Defs/SelfNJ](HarmonicMap/Defs/SelfNJ.lean), [Defs/SelfNK](HarmonicMap/Defs/SelfNK.lean), [Defs/SelfNL](HarmonicMap/Defs/SelfNL.lean), [Defs/SelfNN](HarmonicMap/Defs/SelfNN.lean), [Defs/SelfNO](HarmonicMap/Defs/SelfNO.lean), [Defs/SelfNP](HarmonicMap/Defs/SelfNP.lean), [Defs/SelfNR](HarmonicMap/Defs/SelfNR.lean), [Defs/SelfNS](HarmonicMap/Defs/SelfNS.lean), [Defs/SelfNT](HarmonicMap/Defs/SelfNT.lean), [Defs/SelfNU](HarmonicMap/Defs/SelfNU.lean), [Defs/SelfNW](HarmonicMap/Defs/SelfNW.lean) and [Defs/SelfWGThirteen](HarmonicMap/Defs/SelfWGThirteen.lean). All 5,452 axiom probes returned exactly `propext`, `Classical.choice` and `Quot.sound`. See [next steps](#resume) for the outstanding proof and workflow obligations.

## Baseline

- Branch `n7-self`, HEAD `640ce9724af6210a019363784ef298b64791baf8`. The three headline drafts were present in an uncommitted edit to [Statement.lean](HarmonicMap/Statement.lean#L373) before this session's edits. The coordinator left that file untouched. The new proof files are untracked. The umbrella now imports the proof-only entry point at [SelfEstimates.lean](HarmonicMap/SixSphere/SelfEstimates.lean) separately from the existing `Statement` import.
- [`main.tex`](main.tex#L4179) Git blob `e9aeb648588f8103e9db60d7146b59f3821c38c9`. Working-file SHA-256 `984946B7442953D0E189D5E9088F7E8F4A0667B5476371F444B2814EB137AAE3`. Lean 4.36.0 and Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Recheck with `git hash-object main.tex`, `Get-FileHash main.tex`, `lake --version`, and `git -C .lake/packages/mathlib rev-parse HEAD`.
- No Part III anchor manifest or dependency graph exists. The [chapter outline](PART3_PLAN.md#work-sequence-after-the-pilot) records planning decisions. It assigns no proof status.

## Pilot statement

Current candidate in [`HarmonicMap/SixSphere/SelfEnergy.lean`, lines 44–88](HarmonicMap/SixSphere/SelfEnergy.lean#L44). That link gives the complete existing Lean command and proof. The module publicly imports `HarmonicMap.SixSphere.InitialBounds`, opens `MeasureTheory Metric Matrix` and declares the theorem in `HarmonicMap` in a public section. The exact existing header is reproduced here for review. The one-declaration layout is still a proposal.

```lean
theorem isometry_or_energy_bounds_self
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        u ξ = toEuclideanLin A ξ) ∨
    let E := linkEnergy u
    let a := (355 / 32 - 7 * E / 12) / 14
    6 < E ∧ ‖sphereAverage u‖ ^ 2 / (E - 6) ≤ a / (E - 6 * a) ∧
      a / (E - 6 * a) < 0.2 ∧
      harmonicComponentSq 6 2 (gradNormSq (homExt u)) / E ^ 2 ≤
        4 / 7 * (355 / (32 * E) - 7 / 12)
```

### Independent pre-review

Two read-only Codex subagents separately reviewed the source and the proof. Neither authored the implementation. Their conclusions apply to the current working file, SHA-256 `C182F4C71414EC2AD3BE4B473A503DB190D14E41B4A876342F4F08344107EACF`. Recheck with `Get-FileHash HarmonicMap/SixSphere/SelfEnergy.lean`. Re-audit after any change.

| Expanded input | Class | Evidence |
|---|---|---|
| Implicit `u` on ambient ℝ⁷ with values in ℝ⁷ | TYPING | `pr:self` 4182, III.1.1 4379, project convention for sphere restrictions |
| `hu.contDiffOn` | STANDING | 4182, smooth homogeneous extension off zero |
| `hu.mapsTo_sphere` | STANDING | 4182, 4379, unit spheres |
| `hu.harmonic` | STANDING | 4382–4390, ambient Laplacian of the extension |
| `hu.stable` | STANDING | 236–244, 4183–4190, 4385–4386, all smooth perpendicular fields, closed shift 25/4 |
| `hnc` | STANDING | 4348–4349, two distinct images on the sphere |

Counts for the intermediate consequence are SOURCE 0, STANDING 5, TYPING 1, RULED 0, EXCESS 0. No further instance arguments. The disjunction discharges the paper's nonorthogonality assumption. One matrix works for every sphere point. The normalized measure has total mass one. Smoothness ensures the energy density belongs to L², so the off-domain branch of `harmonicComponentSq` is unreachable here.

The source reviewer matched the strict and non-strict bounds in (11). The proof reviewer confirmed the use of (10) at lines 61, 73 and 83. For `E ≤ 6`, the nonnegative defect `T = E − 6(1 − B)` satisfies `T ≤ EB ≤ 0.8 T`. This handles equality before dividing by `E − 6`. The degree-two weight is `7/12 + (2/3)(14/8) = 7/4`. [The consumer](HarmonicMap/SixSphere/SelfInitialBounds.lean#L132) uses the orthogonal branch and the energy and mean bounds from the other branch. It discards the final degree-two conjunct. [The weighted conformal mass bound](HarmonicMap/SixSphere/SelfInitialBounds.lean#L90) comes independently from `sum_weight_conformalMass_le_of_six_le`.

**Coverage and deviations.** The candidate proves the dichotomy and (11). It uses the inequality in (10) and a degree-two consequence of (9). The full series in (9) and the Parseval equality in (10) have not been separately certified here. The route to (19) retains three weights, with a zero third entry when necessary, and uses rational polynomial comparisons. Confirm both proof routes at statement review. The latter has local Lean checks only. No source erratum was identified.

## Local checks

The following commands succeeded. Lake rebuilt affected project modules using the cached dependencies. Only the three existing headline declarations issued `sorry` warnings in the final statement build.

```powershell
lake build HarmonicMap.SixSphere.MeanEnergy
lake build HarmonicMap.SixSphere.InitialBounds
lake build HarmonicMap.SixSphere.SelfEnergy
lake build HarmonicMap.SixSphere.InitialScalar
lake build HarmonicMap.SixSphere.SelfComparison HarmonicMap.SixSphere.InitialScalar
lake build HarmonicMap.SixSphere.SelfComparison HarmonicMap.SixSphere.SelfEnergy
lake build HarmonicMap.SixSphere.SelfInitialScalar
lake build HarmonicMap.SixSphere.SelfNormalization
lake build HarmonicMap.SixSphere.SelfInitialBounds
lake build HarmonicMap.Statement
& 'D:/Program Files/Git/bin/sh.exe' .blueprint/sigSweep.sh 877c543
git diff 877c543 -- 'HarmonicMap/Defs/SixSphere*.lean'
git diff --check
```

No changed or removed frozen headline appeared in the signature sweep. The frozen definition diff was empty. The sweep reads tracked files. The five new files were checked separately. Earlier local errors in the spread proof were resolved by supplying the three-entry partial-sum bound. No new `sorry` was introduced.

The final transient probe used `lake env lean --stdin` with UTF-8 input without a BOM. Each name below was checked as `#print axioms HarmonicMap.<name>` after importing `HarmonicMap.SixSphere.SelfInitialBounds` and `HarmonicMap.Statement`. The first 24 returned exactly `[propext, Classical.choice, Quot.sound]`. The last three additionally returned `sorryAx`.

| Group | Exact names in namespace `HarmonicMap` |
|---|---|
| III.1.2 | `energy_mean_le_self`, `energy_quadratic_le_self`, `isometry_or_energy_bounds_self` |
| Shared extensions | `sum_weight_conformalMass_le_of_six_le`, `second_comparison_upper_of_nonneg` |
| III.1.3 comparisons | `self_slot_weights`, `self_first_comparison`, `self_second_comparison`, `self_weighted_mass` |
| III.1.3 assembly | `self_normalized_bounds`, `self_bounds_of_tests`, `self_spread_lt`, `isometry_or_initial_bounds_self` |
| Preserved Part II signatures | `energy_mean_le`, `sum_weight_conformalMass_le`, `second_comparison_upper` |
| Established results | `link_of_homogeneous`, `main_n4`, `main_n5`, `main_n6`, `link_classification_d6_high`, `main_n7_high`, `radial_isometry_satisfies_hypotheses`, `radial_projection_satisfies_hypotheses` |
| Open headlines with `sorryAx` | `link_classification_d6_self`, `main_n7_self`, `main_n7` |

Local builds and probes do not confer either seal. No whole-library clean build, isolated kernel replay, trusted-base comparison, independent formal proof audit or author-approved migration has occurred.

## Pilot rehearsal · 2026-12-26 UTC

At the baseline above, the coordinator checked the [III.1.2 pilot](main.tex#L4483) and the [III.1.3 consumer](HarmonicMap/SixSphere/SelfInitialBounds.lean#L132) on isolated copies. The only durable edits in this rehearsal are this record, the plan status and [the review packet](PART3_PILOT.md). The exact imports, provider contents, source hashes, line references, expanded binders, checked names, axiom sets and validation procedure are in that packet. The three independent readers were `pilot_statement`, `pilot_layout` and `pilot_proof`.

- The normal Lake build passed, with three existing draft warnings. The signature sweep against `877c543` exited successfully. The three previously frozen headline headers matched by direct comparison. The frozen six-sphere definition diff was empty.
- A kept the same public name and existing proof. All 11 isolated modules compiled. The four public headers and displayed types matched. The pilot, provider, unchanged consumer and ten other results gave only the three standard axioms. Only the three open headlines added `sorryAx`. The production import probe rejected all three draft names as expected.
- Independent review passed the smooth theorem, existing proof, actual caller and three draft statements. The unrestricted legacy projection fails a separate definition audit for its off-domain fallback. Smoothness already implies square integrability for the scalar density. The alternative [direct projection statement](PART3_PILOT.md#b-direct-projection-on-l²) passed statement review and elaboration as a separate, unproved proposal. B's four test drafts reported `sorryAx` and were absent from ordinary imports.
- Both simulated quarantines passed. The checker also flags five output strings in the blueprint scripts. These are documented separately from the three real placeholders. The installed checker cannot register multi-declaration legacy definition files as single anchors. No checker changes, proof seals or graph updates were made.

## III.1.4–5 · First campaign build, 2026-12-26 UTC

Same source and baseline as above. Local Lake builds succeeded for the following modules in `HarmonicMap.SixSphere`. They use the existing definitions. A separate import probe ran `#print axioms` for all 34 public theorems in the 16 built `Self*.lean` modules at this point, including the earlier III.1.2–3 results. Every output was exactly `[propext, Classical.choice, Quot.sound]`. The modules do not import the public drafts.

| Source | Files and exports in namespace `HarmonicMap` |
|---|---|
| (S), (S1) and odd lower estimate | SelfSpectral • `self_spectral_parseval`, `self_spectral_summable`, `self_spectral_identities`, `self_spectral_cubic`, `self_spectral_odd_tail` |
| (PL), (Q1) | SelfQuadraticMoment • `self_pair_le`, `self_frame_moment_le` |
| (Q), (Q4) | SelfProjection • `self_quadratic_moment`, `self_quadratic_projection` |
| (CM) | SelfCubicMass • `self_cubic_raw`, `self_cubic_mass` |
| Cubic selection | SelfCubicPair • `integral_lengthDefect_inner_firstHarmonic`, `firstHarmonicMass_sub_normSq_eq`, `integral_weighted_residual_sq`, `self_cubic_pair` |
| (TC), (TC1) | SelfThird • `self_third_estimates` |
| Stability trace | SelfDiagonalTrace • `self_shift_trace`, `self_diag_adjoint`, `self_diagonal_trace` |
| Current and scalar estimates | SelfDiagonalCurrent • `self_diagonal_current_le` and SelfDiagonalScalar • `self_diagonal_scalar` |
| (DI) | SelfDiagonal • `self_axis_sq`, `self_diagonal_inequality` |
| Even contraction | SelfParity • `harmonicProj_one_evenContraction_sub_mean` |

The independent spectral reviewer checked the corrected projection witness and (DI). The projection theorem now connects the same weights to their defining equation, zero-mass clause and (Q1). The diagonal proof uses all seven columns and allows singular axes. The projection reviewer checked the two spectral identities and the cubic selection proof, including the degree-one sign. The divisions in identities without `ht` require the positive-energy branch for use as ratios. These are scoped source reviews, with no manifest or formal seal.

Reuse Part II's ladder estimate, fourth moment, row cost, exterior identities and parity estimates. This route need not export every intermediate tensor or sixth-moment identity separately. The first build does not yet provide the arbitrary polarized multiplier, the odd upper sum, the matched target frame as an output, or the full downstream combination. Keep source order in the plan separate from this proof evidence.

## III.1.6–8 · Smooth-link campaign

The proof entry point is [SelfEstimates](HarmonicMap/SixSphere/SelfEstimates.lean). It is imported by the umbrella immediately before the existing public statement file. Work is confined to the smooth-link hypotheses of the other cases. The current reduction [isometry_or_adjusted_comparison_self](HarmonicMap/SixSphere/SelfReduction.lean) starts from a nonconstant stable smooth link, and supplies an isometry or a single matched frame with (21), the three initial inverse-moment constants, (EM2), and the corrected (GC) at the linear denominator 69.5. The second branch remains open.

- **III.1.4–5 follow-up.** The matched target frame now includes the two singular equations, even when an axis vanishes. The polarized version of (S), (S1) works with a trace-free diagonal in a supplied orthonormal basis. The six-axis specialization and the mixed odd coefficient calculation of III.1.20 are available. The latter still needs the geometric bound on the axis variance for its numerical application.
- **III.1.6.** The comparison, angular and length estimates apply through spread 1.51. The rank-four and beta estimates yield inverse constants .120, .164, .213 on the initial ranges. The variance certificates give .024d, .022d and .0188d at the relevant radii. (EM2) has coefficients 1.2 and .40, improved to .265 at small spread. This route does not yet supply all later inverse-moment refinements.
- **III.1.7.** The spectral sums, diagonal trace and exterior identities imply (GD) and (GC). The mean and linear variations (MR), (FM) give [self_adjusted_gc](HarmonicMap/SixSphere/SelfAdjusted.lean). Collection of the even series and the mean, projection and inverse-moment costs give [self_scalar_comparison](HarmonicMap/SixSphere/SelfScalarComparison.lean), with the exact higher diagonal series. (HC) is proved term by term. The adjacent series begins at degree two. The zero-mean case uses the unnormalized variation.
- **III.1.8 and later inputs.** The linear denominator 69.5, initial row constants, radius choices, projection costs and positive odd coefficients are checked. A bound on the normalized excess of 1.61 implies the improved axis and spread bounds. These estimates alone do not imply a contradiction.

### Integration and independent review

The first full `lake build HarmonicMap` in this stage completed with the three existing placeholder warnings. The entry-point audit at that point checked 93 public theorems and eight shared exports. All depended only on `[propext, Classical.choice, Quot.sound]`. The direct import did not expose any of the three public drafts. A separate draft probe confirmed the presence of `sorryAx` on exactly those three among the checked headlines.

The rollout of the wider spread premise touches `AngularFrame`, `AngularInverse`, `AngularVariance`, `AxisCrossMoment`, `InverseDefect`, `InverseMoments`, `LengthBridge`, `LengthChebyshev`, `LengthComparison`, `LengthCrossing`, `LengthIntegrability`, `PowerDecay`, `WeightedOddMoment`. Of the changed internal APIs, 31 helpers now accept 1.51 directly. Four also have wrappers retaining the old 1.35 input. The new names are `angular_inverse_estimates_wide`, `isInverseMomentConstant_of_wide`, `chi_row_wide` and `nuDiag_row_wide`. An earlier caller of a directly widened helper may need to pass `hd.trans (by norm_num)`. Existing Part II consumers built with these changes.

Independent readers checked the signed spectral and stability calculations, the polarized and mixed odd estimates, and the scalar decomposition against the source. One review identified the 1.35 restriction in the mean coupling. The wider angular estimate now handles that step. A further review checked the two positive parts in (RC), the factors of excess energy, the zero-mean case, and the reduced lowering payment in (QC) in SelfCollection, SelfReserve, SelfMeanAbsorption and SelfAbsorbed. No circular hypothesis was found there. These are scoped reviews. The earlier constraints on manifests, seals and migration still apply.

## III.1.8 · The two scalar comparisons and (24)

Full build `lake build HarmonicMap` succeeded with 7,032 jobs, with the existing three draft warnings in `HarmonicMap/Statement.lean`. A probe using only `import HarmonicMap.SixSphere.SelfEstimates` reported exactly `[propext, Classical.choice, Quot.sound]` for the 123 public theorems listed here and the four wider APIs and four compatibility wrappers above. A separate negative probe rejected all three draft names. Under `HarmonicMap.Statement`, the three drafts still include `sorryAx` and the three previously frozen headlines use only the standard axioms. Direct header comparisons against `877c543` and the six-sphere definition diff passed. These are local build and axiom checks, independent of the source outline in [the plan](PART3_PLAN.md).

- **Series and (22).** The higher diagonal and adjacent sums converge. The two sums use common tail budgets .20λ and .30λ from degree eight, including the transition from six. The mean result (MM) uses an algebraic comparison after separating the term 27te. (MM2) and both rows of (22) follow on the initial domain.
- **Row I.** `self_comparison_one` uses κ = 4.5, σ = 3. The projection payment may use .030 through d = 1.35, and .097 on the whole initial range. `self_row_one_necessary` derives (24) with the exact maximum over the even proportion evaluated at (23), before interpolation.
- **Row II.** Independent review found that the first implementation mixed the two choices of κ and variance payment. The updated `self_comparison_two` uses κ = 9, σ = 3.6 and pays the extra 2.7tR₀ in the mean coefficient. `self_comparison_two_low` uses κ = 6.3, retains the separate variance term and optimizes over all positive σ. The square-root estimate includes zero mean.
- Independent source readers checked these updates, both mean bounds, the (HC) and (AC) sums, the scalar comparison, the zero cases, and (23)–(24). Above z = 1.8 the constant 3.858 majorizes the minimum in (23). The literal switch is slightly above 1.8. Use the majorant for interpolation.

## III.1.8 · First spread, energy and mean exclusions

The [main consumer](HarmonicMap/SixSphere/SelfSecondBounds.lean#L65) is `HarmonicMap.isometry_or_second_bounds_self`. The inputs are `hu : IsStableLink 6 6 u` and the usual nonconstancy witness on the sphere. Either the link is an isometry or there is a matched frame with (21) and the strict bounds d < .75, z < .94 and e_* < .065. The same frame retains both singular equations. The [short-range estimate](HarmonicMap/SixSphere/SelfShortRange.lean#L23) also gives R₀ < 1.39, w < .225, s > .816, X < 2.45 and J < 1.005. There is no elimination of this small-parameter branch yet.

- **(G1).** [SelfSpread](HarmonicMap/SixSphere/SelfSpread.lean) combines (24) with the two projection choices and five closed intervals. [SelfInterpolation](HarmonicMap/SixSphere/SelfInterpolation.lean) uses the larger envelope value .404 in both columns at z = 1.50. [SelfRowExclusion](HarmonicMap/SixSphere/SelfRowExclusion.lean) uses a common upper line for the mean endpoint .2, so the extra 1.35 tangent is unnecessary. Both changes preserve the strict contradiction. The build through (G1) and the 141-declaration axiom probe passed. The only extra warning at this point was an overlong documentation line, subsequently fixed.
- **(G2).** [SelfSecondEnergy](HarmonicMap/SixSphere/SelfSecondEnergy.lean) excludes z ≥ .94 using the high-energy row and a chord bound at fixed even proportion. [SelfSecondMean](HarmonicMap/SixSphere/SelfSecondMean.lean) excludes e_* ≥ .065 by a square-root increment estimate at the lower endpoint. The bound on tR₀ follows from the initial energy bound and positivity of 1 − B. Independent source reviewers checked both exclusions, all interval endpoints, the projection choices, zero cases, and preservation of the matched axes. These scoped checks carry no release seals.

The subsequent `lake build HarmonicMap` completed 7,066 jobs with the three existing warnings in [Statement.lean](HarmonicMap/Statement.lean#L376). The direct probe at the (G2) integration checked 149 public self-map declarations and eight shared results. All 157 depended only on `[propext, Classical.choice, Quot.sound]`. The three drafts were inaccessible from `SelfEstimates`. Probing `Statement` showed `sorryAx` only on the three open headlines among the six checked. All 81 self-map modules were included. The three old headline types and frozen definitions still matched the baseline.

## III.1.9 · Estimates for the shorter range

Start with [the matched frame after (G2)](HarmonicMap/SixSphere/SelfSecondBounds.lean#L65). In [the next source section](main.tex#L6525) the following inputs are separate from the later scalar exclusions.

| Source | Proof and use |
|---|---|
| Lines 6525–6542, (25) | [SelfShortMean](HarmonicMap/SixSphere/SelfShortMean.lean) uses the stronger zero-mean estimate to recover 1.55 and 2.17. [SelfShortLeading](HarmonicMap/SixSphere/SelfShortLeading.lean) proves the leading lower bounds for all three multipliers. |
| Lines 6543–6595, (26)–(28) | [SelfAdjacentSum](HarmonicMap/SixSphere/SelfAdjacentSum.lean) retains both old interfaces and shares the proof of the variable-axis bound. [SelfShortEven](HarmonicMap/SixSphere/SelfShortEven.lean) pays the degree-two losses and cancels the higher terms for all three rows. This uses the proved .40 coefficient in (EM2), with the variance payment kept separate. The last row requires X ≤ 2.32 and pays the 30% lowering reduction once. |
| Lines 6596–6706, inverse constants | [SelfShortInverse](HarmonicMap/SixSphere/SelfShortInverse.lean) derives the rank 100/21 estimate by integrating a quadratic lower bound at rank five. C = .108 works on the entire short interval. For d ≤ .47 use .10, or .097 with s ≥ .865. |
| Lines 6596–6706, length variances | [SelfShortVariance](HarmonicMap/SixSphere/SelfShortVariance.lean) bounds the variance by .0207d, .019d, .0165d and .0151d for the indicated radii, all through d = .75 with X ≤ 2.6. [SelfShortInputs](HarmonicMap/SixSphere/SelfShortInputs.lean) supplies the resulting estimates for the same smooth link. |

Independent source reviewers checked (25)–(28), the axis and determinant bounds, and the variance certificates. The numerical conditions for using the third row were discharged in the subsequent proof of (G3).

### Integration of the shorter-range inputs

`lake build HarmonicMap` completed **7,082 jobs** with warnings on the three existing public drafts. A fresh proof-only probe checked **169 declarations** comprising 161 public theorems in the 89 self-map modules and eight shared exports. Each returned exactly `[propext, Classical.choice, Quot.sound]`. The import closure covered all self-map modules. The expected negative test produced three unknown identifiers. Only the three open declarations among the six probed in `HarmonicMap.Statement` reported `sorryAx`. Direct header comparisons, the frozen definition diff and `git diff --check` passed.

For the latest group the coordinator assembled the shorter mean and leading coefficients, payments, higher-degree row calculations and the combined variance and inverse inputs. The projection worker supplied the rank estimates, the spectral worker supplied length variance, and the raising worker generalized the adjacent sum while preserving both previous public types. The raising worker independently checked the short-range, inverse and variance proofs against the source. The projection worker checked the coefficient and sum calculations and the combined theorem's use of the third radius. No further discrepancies were found in those reviews. This is incremental build evidence. A clean kernel replay and both formal audit seals remain outstanding.

## III.1.9 · Matched-frame reductions (G3) and (G4)

The integrated [fourth bound](HarmonicMap/SixSphere/SelfSeventh.lean#L250) takes only `IsStableLink 6 6 u` and the nonconstancy witness. It gives the orthogonal alternative or a matched frame with d < .36, z < .56, e_* < .065, s > .877, X < 2.19 and Z₀ < .807. In this theorem the small-parameter alternative is still possible. The conclusions of the individual reductions can be recovered on the same frame from the local lemmas listed below.

- [III.1.9, lines 6596–6758](main.tex#L6596). The row I comparison at κ = 5.8, σ = 3.45 implies `self_spread_lt_047`. Row II at κ = 6.3 and the optimum over σ > 0, including zero mean, gives `self_mean_lt_023` for z ≥ .58. On z ≥ .665 this improves the mass, yielding the linear bound 68. The β = .47 comparison uses α = .70, κ = 12 and σ = 6.25. Its cost chord and strict lower bound give `self_energy_lt_0665`. [SelfFifth](HarmonicMap/SixSphere/SelfFifth.lean#L176) collects (G3).
- [Lines 6760–6832](main.tex#L6760). The split at .58 bounds w, s, X and Z₀. The fourth row I payment uses C = .095, κ = 4.5, σ = 4.65 and α = .55. The higher-degree estimate charges .471d on q + U before the positive part. The chord of slope 3/11 gives [d < .36](HarmonicMap/SixSphere/SelfSixth.lean#L48). For (CT), [loweredMass_two_le](HarmonicMap/SixSphere/ExteriorDegree.lean#L150) already gives the factor 4/3 including zero axes. [SelfEvenCoeffs](HarmonicMap/SixSphere/SelfEvenCoeffs.lean#L25) combines this with the full payment from `core_degree_two`. The stronger factor now propagates through (QC) and all earlier comparisons. No change to Part II was needed for (CT).
- [Lines 6835–6909](main.tex#L6835). The second part of `self_sixth_inverse` proves C = .086 for d ≤ .36 using a pairwise estimate and η = .0912, c = .064. The separate version of (IS) for d ≤ .40 has not been proved by this argument. A polynomial bound at radius .90 and interpolation to 1 give the .0136d variance estimate. At β = .48, γ = .045 and α = .60 the even-degree remainder is nonnegative after paying .32d on q + U. The mean absorbs the factor 6e_* and leaves the upper bound .0135. A direct square estimate proves strict contradiction on the entire closed rectangle starting at z = .56.
- Independent readers checked the hypotheses of the combined (G3) and (G4) theorems, the linear estimate, the cost chords and tangents, the degree payments and the variance interpolation. No excess hypothesis was found. The proofs use weak intermediate inequalities when sufficient for the strict final exclusions. The reviewers did not audit their own files.
- Local verification after the (CT) upgrade and (G4) integration passed `lake build HarmonicMap` with 7,136 jobs. The only warnings were the three existing drafts. In 116 Self modules, 194 public theorems plus the eight shared names below returned exactly `[propext, Classical.choice, Quot.sound]`. The draft probe found `sorryAx` in the same three existing headlines. The three frozen headlines matched the original statement headers and used only the three standard axioms. This is local incremental evidence. Neither formal audit seal has been applied.

## III.1.10 · Quadratic concentration and (G5)

[Quadratic concentration](HarmonicMap/SixSphere/SelfConcentration.lean#L25) gives every row of the [table after (TH)](main.tex#L6966). At d ≤ .36, .335, .30, .25 and .20 the strict lower bounds for θ are .04, .07, .10, .135 and .15 respectively when q₂ ≠ 0. Each weighted inequality τ q₂ ≤ θ q₂ holds also at zero mass. The hypotheses are a singular frame, positive first harmonic mass and E > 6. The target dimension is arbitrary.

- The trace-free estimate uses weighted Cauchy on the diagonal and symmetry on each off-diagonal pair. Two lowering steps convert it to a bound on the quadratic mass, including the factors 1/7 and 2/9. For the last-axis deficit p > 0, the reciprocal majorant uses an affine lower bound for the other six shifted axes. The [five certificates](HarmonicMap/SixSphere/SelfReciprocalRows.lean#L21) increase each threshold by .0001, so their weak inequalities imply the listed strict inequalities. They prove the table directly. The closed-form (TH) for arbitrary τ remains open. Local integration passed 7,146 jobs and 207 axiom checks.
- The [row A and B comparison](HarmonicMap/SixSphere/SelfAB.lean#L381) gives `isometry_or_fifth_bounds_self` from stability and nonconstancy. It retains the two singular equations, s > .877 and X < 2.19. In the non-isometric branch it gives d < .335, z < .50, Z₀ < .779 and e_* < .065. Row A uses the .04 weighted bound and the earlier .018d variance estimate. Row B uses the .07 bound and .0136d. Both imply the required payments, .40d and .345d respectively. The common lower bound .50 for the mean coefficient covers the factor 6e_* in both rows.
- Independent reviewers checked the trace normalization, the five thresholds, the zero-mass and zero-axis cases, the two rows' projection and adjacent-degree costs, the strict exclusions, and the combined hypotheses. The Lake build found an argument order error in a fraction bound in SelfABHeight and an incorrect commutation in the same proof. Both were corrected before integration.
- Local verification passed `lake build HarmonicMap` with 7,164 jobs and the three pre-existing draft warnings. All 130 Self modules occur in the import closure of [SelfEstimates](HarmonicMap/SixSphere/SelfEstimates.lean). The 218 public theorems listed below plus eight shared exports returned exactly `[propext, Classical.choice, Quot.sound]`. The three frozen headers matched the baseline. The definition diff against `877c543` was empty. The campaign has no new placeholders. Source reviews and local checks are separate from the two outstanding formal seals.

## III.1.11–12 · Odd exterior product, pair averages and (MA)

This work continues the reusable estimates for Part III already under development. The coordinator integrated proofs into the proof-only entry point. They precede any new anchor freeze. This evidence does not register a source graph, promote drafts or close a source node by import.

- [Lines 7097–7200](main.tex#L7097). The exterior estimate now includes zero axes. The two original positive-axis theorems remain available. The cubic projection, pairwise completion in both orders and off-diagonal sum give [`self_jw`](HarmonicMap/SixSphere/SelfJW.lean#L29) with the original adjustments. No positive lower bound on the smallest singular value is used. Equal pairs contribute zero. [`self_jw_zero`](HarmonicMap/SixSphere/SelfJWZero.lean#L27) specializes to zero corrections. The ratio at d = 0 is harmless since m = 0.
- The refined odd sum, (GC) and adjusted (GC) retain the cubic remainder. The even collection and absorbed cost now only charge `evenWedgeMass`. The difference funds the 26.25 odd-wedge coefficient with 5 left over. [`self_scalar_comparison_jw`](HarmonicMap/SixSphere/SelfScalarComparison.lean#L48) subtracts the (JW0) gain once from the right side of the comparison. The existing comparison discards the nonnegative gain for earlier callers. The general diagonal perturbation in (DI) remains to be combined with (JW).
- [Lines 7200–7273](main.tex#L7200). A sum of squares proves the fourth-moment estimate. The tangent inequality for reciprocals, the mixed moments and Cauchy give [`self_ea` and `self_ea_six`](HarmonicMap/SixSphere/SelfEA.lean#L29). [`self_ea_split`](HarmonicMap/SixSphere/SelfEASplit.lean#L45) includes the exact contribution of pairs meeting the last axis. Multiplication by the full spread avoids any division by zero.
- [Lines 7278–7311](main.tex#L7278). The variance estimate .0134d, the 4.79 mean coefficient and the adjusted even cost give the first four strict bounds in (MA). The refactored `self_b_estimates` supplies z < .50 before the new product bound. `self_energy_lt_050` still has its earlier type.
- [Lines 7314–7365](main.tex#L7314). The exact axis identity follows by harmonic decomposition of a directional derivative and the product energy, with cancellation by the eigenvalue difference. The summable series retains the low degrees explicitly. The lower estimate keeps the coefficient 63 of the squared projected mass. [`self_axis_upper_unit`](HarmonicMap/SixSphere/SelfAxisUpper.lean#L124) and [`self_axis_products`](HarmonicMap/SixSphere/SelfAxisProducts.lean#L43) give all three (AX1) estimates for unit directions. The latter has one witness for all δ, with witness zero if the quadratic mass vanishes. The square completion and [`self_axis_bound`](HarmonicMap/SixSphere/SelfAxis.lean) retain the nonnegative tail of (AX2). Applied to the largest axis, this gives the fifth strict bound in (MA).
- Independent source reviews by `projection`, `jw_ea_ma_audit`, `axis_audit` and `scalar_audit` covered the zero-mass cases, spectral normalization, pair weights, all five (MA) bounds and charge accounting. The latter reviews identified the remaining (AX1) projections and the future need for arbitrary directions. Both projections were supplied and the direction generalization subsequently passed Lean. These reviews have no seal status.
- The build passed with three legacy warnings. The definition diff against `877c543` was empty and the three earlier frozen headers matched. The repository sweep still reports historical changes to other intermediate declarations. [The fresh pilot comparison](PART3_PILOT.md) matched all eight B/common modules and the proposed diff. The earlier caller hash had changed. Both `isometry_or_matched_bounds_self` and `isometry_or_initial_bounds_self` now pass the local checks on the current tree. The direct L² pilot has no production consumer or proof yet.

### Verification through (MA)

The 7,224-job build through (MA) checked 263 public theorems and twelve shared names. A local replay loaded only external dependencies into the base, replayed 5,400 project constants from 402 modules and traversed 61,316 constants for the axiom scan. No unsafe or partial declaration was skipped and only the three standard axioms were found. The base reused existing external dependencies. This supplementary check does not confer either audit seal.

## III.1.12 · Comparisons (J1) and (J2), exclusions (G6) and (G7)

- [Inputs and costs](main.tex#L7369). `self_j_linear` uses the joint bound B + n₂ ≤ 1 − s and obtains the needed 2.625 for D_f = 63. The inverse estimate [`self_j_inverse`](HarmonicMap/SixSphere/SelfSixthInverse.lean#L251) reuses the moment witnesses .0912 and .064 with C = .08353. The source uses .088, .062 and .083. The two reserve costs still fit .0015 R₀ and .0051 R₀. The variance bounds .0165d and .0136d cost at most .43d and .31d. The proofs retain the mass-weighted concentration bounds at q = 0. The common high-degree bound .21 λⱼ suffices for the tail. These estimates do not assert the sharper intermediate tables.
- [The comparisons](HarmonicMap/SixSphere/SelfJComparison.lean#L51). `self_j_one` and [`self_j_two`](HarmonicMap/SixSphere/SelfJComparison.lean#L145) derive the printed comparisons from stability and previous frame estimates. Both preserve the odd wedge gain and distinguish the pair average R from R₀ = 1 + 6 e_*. The even estimates pay the variance on U and q once each. The second row retains the positive part at .44. The upper chord and mean budget absorb the remaining costs.
- [The two exclusions](HarmonicMap/SixSphere/SelfJExclusion.lean#L33). The last-axis decomposition uses the exact weight 6 v_sp / (7d) when d > 0. A common three-interval [table](HarmonicMap/SixSphere/SelfJPairTable.lean#L65) gives R > .14 on [.265,.312] and R > .17 on [.30,.312]. The large-axis alternative uses .181. The scalar proofs clear positive denominators and complete squares, including the closed endpoints. In the combined theorem the first comparison supplies d < .30 before the second gives z < .44. Applying (AX2) and (MA) again gives [the four bounds at the start of III.1.13](main.tex#L7579).
- Native proof workers `j_linear`, `j_minimum` and `j_pairs` contributed the linear, reserve, payment, scalar minimum, mean, budget, pair-weight and adjacent-degree arguments. The coordinator supplied the remaining arguments and checked integration. The independent reader `j_audit` checked the two comparisons, underlying stability route, all constants changed above, weights, strict endpoints, the continued use of both bases and the arbitrary-direction (AX1) export. The reader found no hidden input or duplicated term. The review does not cover (J3) or later exclusions.
- `lake build HarmonicMap.SixSphere.SelfJComparison` passed 7,089 jobs and `lake build HarmonicMap` passed 7,254 jobs. Only the three legacy headline drafts warned. The normalized source comparisons and the definition diff against `877c543` still pass for the frozen names. The combined module SHA-256 is `537F1A60ADAC57A939FACA0FCDD3E4F2B86D5CD215D5F6734EC76226777822CD`. The companion comparison module is `6699683A36826857E280EDF06FE71EEAB38D5417D3128C89F2102F302F9140C7`.

### Local verification through (G7)

The entry point `HarmonicMap.SixSphere.SelfEstimates` reached all 175 Self modules. All 306 names below were checked and cross-checked against the ledger. The negative probe importing that entry point failed as intended with exactly three unknown names, `link_classification_d6_self`, `main_n7_self` and `main_n7`. Through `HarmonicMap.Statement` those three still report `sorryAx`. In the same probe `link_classification_d6_high`, `main_n7_high` and `radial_isometry_satisfies_hypotheses` report only the standard three.

For the local replay the runner gathered the project constants and direct external imports in the proof-only closure. It rejected imports of the umbrella and `HarmonicMap.Statement`, checked that the external base contained no project module and that the root contained `isometry_or_j_bounds_self`, then ran `Lean.Kernel.Environment.replay` over the project constants. All **5,467** project constants from **417** modules passed, with zero unsafe or partial declarations skipped. Traversing referenced constants from every replayed declaration visited **61,383** constants. The only axioms were `Quot.sound`, `Classical.choice` and `propext`. The local toolchain and external dependency cache remain trusted for this run. It is separate from clean, independently isolated seal evidence.

On this machine the transient runner is `.lake/part3-run.ps1`. The generated probes can be reproduced by importing the proof-only entry point and applying `#print axioms HarmonicMap.<name>` to every entry below, followed by the three negative `#check` commands in a separate file. The local replay program is `.lake/Part3Replay.lean`, run with `lean --run` in the pinned Lake environment. The repository sweep compares the three frozen names against `877c543`, with a separate empty definition diff. No freeze, source graph, trusted-base comparison or formal seal has been registered.

## III.1.13 · Positive diagonal variations and (J3)

[`HarmonicMap.self_j_three`](HarmonicMap/SixSphere/SelfJThree.lean#L60) proves [both versions of (J3)](main.tex#L7556) on the matched frame from (G7). The trial has `0 ≤ pᵢ ≤ .22`, vanishes above 1, is ordered oppositely to the spectrum and is constant on each tie. It has weighted sum at most .05 and weighted square sum at most .007. The general triple of coefficients `(A, B, C)` is `(1.631, 1.435, .476)`. A trial supported on at most one axis also permits `(1.731, 1.13, .575)`. The file SHA-256 is `A1926D8423ECCB4E367F5F742446183CCE2A25497124E0E95F994CEE9B3D2604`.

- [`self_z_adjusted_gc`](HarmonicMap/SixSphere/SelfZAdjusted.lean) carries the same signed correction through the projection, mean, optimized linear field and trace calculation. [`self_zb`](HarmonicMap/SixSphere/SelfZB.lean) restores the first and third harmonic terms in (ZA) and uses the exact vanishing of the current for a single axis.
- [`self_z_gain`](HarmonicMap/SixSphere/SelfZGain.lean) combines (ZB), the new mean term, exterior parity and [the sum (ZE)](HarmonicMap/SixSphere/SelfZE.lean). It handles zero spread and zero corrections without division by a pair difference in the final estimate.
- [`self_z_projection`](HarmonicMap/SixSphere/SelfZProjection.lean) uses the earlier inverse-moment constant .08353. [The new reserve bound](HarmonicMap/SixSphere/SelfZReserve.lean) accounts for both positive parts in (RC), splitting at v_* = .94, and retains .005 R₀. The proof uses the squared (D1) estimate and `sum_correction_slopes_le` for the extra cost in (ZC). Splitting 6.95 as 3.36 and 3.59 covers the old and new mixed terms separately. These are changes of proof route. They leave the conclusion of (J3) unchanged.
- [`self_z_comparison`](HarmonicMap/SixSphere/SelfZComparison.lean) cancels the full 1.065 contraction charge. [`self_z_even_sum`](HarmonicMap/SixSphere/SelfZEvenSum.lean) pays the costs .75 q + 1.31 U using the sharpened fourth-degree estimate (ZD). Its proof deals separately with zero quadratic mass. The final theorem supplies the linear, variance, inverse and even-mean bounds from previously established link estimates.
- Independent read-only reviews checked the normalization, current sign, projected square, (ZE) moments, (ZD) coefficient, the modified (RC) proof, the two coefficient triples, and applicability to the frame from (G7). No mathematical mismatch was found. The equal-axis extension at [III.1.15](main.tex#L8039) has a separate proof obligation. No formal seal follows from these reviews.

### Local verification through (J3)

The full build `lake build HarmonicMap` passed **7,406 jobs** with only the three legacy draft warnings. The proof-only entry point reached 212 Self modules. At this checkpoint the table contained 337 public theorems. The 337 names and the 12 shared exports were compared against all 349 distinct successful `#print axioms` results. Each reported exactly `propext`, `Classical.choice` and `Quot.sound`. The three draft theorems still report `sorryAx` under `HarmonicMap.Statement`, while the three previously frozen results in that probe reported only the standard three. The negative probe importing only `SelfEstimates` failed as intended on exactly the three missing names `link_classification_d6_self`, `main_n7_self` and `main_n7`.

The local replay required the earlier (G7) result, `self_z_adjusted_gc` and `self_j_three` in the root closure. It accepted all **5,749** project constants from **454** modules. No unsafe or partial declarations were skipped. The reference walk traversed **61,704** constants and found only the standard three axioms. The comparison to `877c543` detected no change to the earlier frozen statements or six-sphere definition files. The tracked whitespace check passed. These results concern the local pinned build. They do not certify a public release or a completed classification.

## III.1.14–15 · Axis restrictions and centered trial inputs

[`HarmonicMap.self_l_three_axes`](HarmonicMap/SixSphere/SelfLThreeAxes.lean#L50) shows that under the bounds in the second branch of (G7), `0.25 ≤ spread x` forces `x (Fin.last 6) < 0.20 ∧ 0.45 ≤ x 5`. This is the reduction at [the start of the centered case](main.tex#L8120). File SHA-256 `1C6B6C91EBF57E53567FE4AAD4E5FAFA4B74A6A22058CD261F8DAB5F4CA38248`. It still takes a separate argument to prove (G8).

- [`self_j_three_ties`](HarmonicMap/SixSphere/SelfTieThree.lean) lifts both (J3) triples to unequal corrections on tied axes. Averaging within each tie class preserves the linear sums and reduces the quadratic losses. For a repeated active axis the reduction is by at least a factor of two, enough to pay for the coefficient change. This proves the comparison needed here without proving a continuity assertion about the individual (ZE) factors.
- [`self_l_three`](HarmonicMap/SixSphere/SelfLThree.lean) proves the .0227 and .0206 thresholds by completing the square. [The suffix trial](HarmonicMap/SixSphere/SelfLThreeTrial.lean) covers a cutoff through a tie. The [single](HarmonicMap/SixSphere/SelfLThreeLast.lean) and [two-axis](HarmonicMap/SixSphere/SelfLThreeTwo.lean) estimates use the [pair bounds](HarmonicMap/SixSphere/SelfLThreePairs.lean). The latter trial allows a zero last axis.
- The integrated [centered inputs](main.tex#L7852) include the signed moments, lower axis estimates, one signed row, harmonic product costs, negative weights and their variance, two pair bounds, the projection reserve and the high even terms. The quadratic estimate uses the stronger threshold 1/8 when degree two has nonzero mass. The fourth-degree estimate retains its mass factor. The reserve uses .08353, a sharper bound on the projection cost and a cubic inequality for the remaining terms.
- Independent read-only audits of the ties, axis restrictions and twelve centered inputs found no missing case or mathematical mismatch. At ties, the explicit expression for the divided difference is only needed after multiplication by the squared axis difference. Use the ordered pair estimate on the first six axes only. The last axis needs the baseline estimate. These reviews grant no formal seals.

### Local verification through the axis restrictions

The full build `lake build HarmonicMap` passed **7,448 jobs**, with only the three warnings in `Statement.lean`. The import closure of `SelfEstimates` includes **233** Self modules. The 366 public names in the ledger and 12 shared exports matched 378 distinct successful axiom probes, all with exactly `propext`, `Classical.choice` and `Quot.sound`. The three draft names were unknown in the negative probe importing just `SelfEstimates`, as intended. In the separate statement probe the drafts reported `sorryAx`, and the three protected theorems used only the standard three axioms. The signature check against `877c543` found no protected header change. The six-sphere definition comparison and tracked whitespace checks passed.

The local kernel replay of the proof-only entry point accepted **5,872** project constants from **475** modules. No unsafe or partial declarations were skipped. The walk traversed **61,835** referenced constants and found only the standard three axioms. The replay explicitly required `self_l_three_axes`, `self_j_three`, `self_z_adjusted_gc` and `isometry_or_j_bounds_self`, and excluded both the umbrella and `Statement`.

### III.1.14–15 · Centered variation and (G8)

[SelfJFour](HarmonicMap/SixSphere/SelfJFour.lean#L60) gives the numerical form of (J4) used in the exclusion. In [III.1.14](main.tex#L7852) the signed correction has zero trace. Adding .026 makes the exterior-product estimate applicable. For the negative term, separate the degrees 0, 2 and ≥ 4 of the centered quadratic operator. The high part costs .0492, and the quadratic ladder estimate controls its cross term. The costs combine to .178 e_* + (.148 + .116 θ) q + 1.25 U + .261 √(e_* q). The additional pair gain applies only among the first six axes. The squared differences make ties harmless. The direct estimate R ≥ .62 on [.45, 1.89] gives the needed .015 × .62 term. The mean payment splits 6.70 into 3.22 and 3.48, leaving the costs (.782 + .116 θ) q + 2.26 U and the .0054 R₀ term.

[SelfG8](HarmonicMap/SixSphere/SelfG8.lean#L51) combines the centered trial with the preceding restrictions at d ≥ .25. A weighted square with fixed coefficient 5/48 gives T ≤ .00425. Splitting the last scalar bound at z = .27 avoids differentiating D(C). The independent review found the frame, normalizations, ties, constants and inequality directions consistent. The stronger symbolic .015 R₆ form of (J4) is outside this numerical lemma. A comment was corrected to specify the pairs among the first six axes.

The full build passed **7,512 jobs**, with only the three existing draft warnings. The updated ledger covers 265 Self modules and 403 public theorems plus 12 shared exports. All **415** distinct probes matched the ledger and returned exactly `propext`, `Classical.choice` and `Quot.sound`. The negative isolation probe rejected all three draft names as expected. The comparison to `877c543` found no change to the protected signatures or six-sphere definitions. Tracked whitespace checks passed. The proof-only kernel replay accepted **6,079** project constants from **507** modules with zero unsafe or partial skips, traversing **62,056** constants with just the three standard axioms. It required both `self_j_four` and `isometry_or_g_eight_self`. Ongoing stress modules are outside this checkpoint.

SHA-256 for SelfJFour is `8E3117779B27BD8CE3A2AD32C76D257B56A16E153EEC7DB9E3A93FFA41C852BD`. SelfG8 is `4855143E1A7AD64C53A964DD324A5067925FC6E2F6A5DC1ED2C48301E0AB0513`.

### III.1.16 · The two stress rows and (G9)

[SelfJFive](HarmonicMap/SixSphere/SelfJFive.lean#L27) proves (J5) through d = .25. Its [second row](HarmonicMap/SixSphere/SelfJFive.lean#L73) includes d = .08 and keeps the positive .308 A_* and .113 R terms. [SelfG9](HarmonicMap/SixSphere/SelfG9.lean#L29) uses these rows to force ℓ < .16 and d > .1176 in the original frame. [The full alternative](HarmonicMap/SixSphere/SelfG9.lean#L54) has only the original stable smooth self-link and nonconstancy inputs. The other branch gives the orthogonal conclusion of [the classification draft](HarmonicMap/Statement.lean#L376).

Independent review checked the four statements and their consumers against [III.1.16](main.tex#L8164) and the frame conventions. Counts of source, standing and typing inputs after expanding the structures were 2/15/5 for row I, 1/15/5 for row II, 0/16/5 for the conditional exclusion and 5/0/1 for the full alternative. No excess hypotheses or blocking issues were found. The reviewer checked ties, zero spread, normalization, the adjoint identities and the sign of each payment. This was a helper review. No statement freeze or formal audit seal occurred.

The proof differs from the manuscript in several estimates.

- [SelfStressLinear](HarmonicMap/SixSphere/SelfStressLinear.lean#L28) derives zero weighted trace and ∑ xᵢ Tᵢ = 7τ²d. The loss −7βτδφ is paid through G, keeping the original H in [SelfStressComparison](HarmonicMap/SixSphere/SelfStressComparison.lean#L70). The projection subtracts c_D once via the adjusted D₀. The weighted, absorbed and shifted bounds keep the mean and the +2c′Nⱼ term.
- The mixed payment splits σ as 3.28 + 2.82 and 3.68 + 2.32. The projection charges in q and U are (.133, .264) and (.13, .18). The total allowances (.715, 1.15) and (.68, .95) fit the mean floors 6.58 and 6.9. For nonzero q the θ floors .20 and .42 are non-strict. The affine coupling estimate and dropping the fourth-degree slope give C₄ and C₆ of (5.22, 3.50) and (5.60, 3.80), with K₄ = 12H + 4.62 and 12H + 5, and tail .21 λⱼ.
- [SelfStressSecond](HarmonicMap/SixSphere/SelfStressSecond.lean#L22) uses T ≤ .05146 d and T ≤ .0037. [SelfStressExclusion](HarmonicMap/SixSphere/SelfStressExclusion.lean#L26) uses affine bounds on three closed intervals and a quadratic in z. There is no separate assertion of the square-root maximum in (S5). [SelfStressRatio](HarmonicMap/SixSphere/SelfStressRatio.lean#L49) requires a common pointwise lower bound among the first six axes. This is sufficient for .58 here. Future applications using only a conditional average R₆ need a separate argument.

The full build passed **7,602 jobs** with only the three pre-existing draft warnings. The 43 stress modules, SelfJFive and SelfG9 add 51 theorems. All **466** distinct axiom probes matched their names and returned exactly the three standard axioms. The isolation probe rejected all three draft names. Separate probes found `sorryAx` in those drafts and only the standard axioms in the protected headlines. The signature sweep against `877c543`, six-sphere definition diff and tracked whitespace checks passed. The proof-only kernel replay required both `isometry_or_g_nine_self` and `self_j_five`. It accepted **6,551** project constants from **558** modules, skipped zero unsafe or partial constants and traversed **62,532** constants with only the three standard axioms. The later work in III.1.17 is outside this checkpoint.

SHA-256 for SelfJFive is `EA32B06CFCFFE190B729A6D3DA71D4819701BCA96A293AA618E762290778D2FA`. SelfG9 is `E0DFF229FD2E35A6028DB05D8BA0D8552734CCB9A1DE3265DE9D9526D7323B8B`.

### III.1.17 · Separation and first spread bound (G10) and (G11)

[SelfJ6Axis](HarmonicMap/SixSphere/SelfJ6Axis.lean#L20) retains the factor 1 + .276 ζ. The intermediate estimates `self_za`, `self_zb`, `self_z_gain` and `self_z_comparison` now retain (.293 + .255 ζ) S − (B + .139) T with ζ = min(.44, t/.932). [SelfJThree](HarmonicMap/SixSphere/SelfJThree.lean#L61) specializes this at z ≤ ζ and recovers the original J3 signature for both cases from T ≤ .22 S. The proof keeps 1.8782 and .073 R. The full printed (J6) with 1.8732 and .079 R remains outside this result.

[SelfG10](HarmonicMap/SixSphere/SelfG10.lean#L28) proves x₆ > .53. Under the opposite hypothesis Cauchy excludes a tie across the trial boundary. Two disjoint Jensen sums give d R ≥ .0455 + .31 ℓ, including ℓ = 0. With b = x₆ + ℓ the lower bound is .04710 on the full interval and .04830 for b ≤ .515. The [upper comparison](HarmonicMap/SixSphere/SelfG10Upper.lean#L21) gives the strict opposite bound by completing a square. The two-axis trial then contradicts the refined (J3).

[SelfG11](HarmonicMap/SixSphere/SelfG11.lean#L24) proves v = d − (1 − ℓ)²/6 < .088. Use τ = .019/√v when v ≥ .088, a square with coefficient 3/25 to obtain T ≤ .0042 and the bound .684 in (RE). The separate term from (J4) keeps .015 × .62, sufficient for the constant .0621. [SelfG11Scalar](HarmonicMap/SixSphere/SelfG11Scalar.lean#L21) splits at z = .27 and uses the tangent at J′ = .059. No symbolic .015 R₆ bound is asserted.

Independent statement and consumer review of [III.1.17](main.tex#L8528) found no mathematical or statement blocker. The two conditional exclusions each have 0 source, 18 standing and 5 typing inputs. Both unconditional alternatives have 5 source, 0 standing and 1 typing input. There are no excess inputs. Both retain the same pair of bases, both singular-vector identities and the exact orthogonal conclusion. The reviewer checked the index convention, normalization, ties, endpoints, and the unchanged consumer for unequal corrections on ties. The entry point now imports SelfG11. No formal seal is claimed.

The full build passed **7,634 jobs** with only the three pre-existing draft warnings. There are 477 public theorems in the 326 Self modules and 12 shared names. All **489** distinct axiom probes matched their names and used only `propext`, `Classical.choice` and `Quot.sound`. The protected signature sweep, six-sphere definition diff and tracked whitespace checks passed. The three draft probes found `sorryAx` and the isolated entry point rejected all three names. The separate probe of the protected headlines used only standard axioms. Proof-only kernel replay required `self_j_three_refined`, `isometry_or_g_ten_self` and `isometry_or_g_eleven_self`. It accepted **6,602** project constants across **574** modules with zero unsafe or partial skips and traversed **62,583** constants with only the three standard axioms. The rotation files are outside this checkpoint.

SHA-256 for SelfJThree is `D8C8B7AB33C4A444BDA330056F6162D071F27A3E8698838EA13160D9AFE86EB9`. SelfG10 is `B1FE4E15A2CC2D52387AEF8A242F79ED80E59C5BE701F2FB3201F033A399CC96`. SelfG11 is `44380E982CFC0F74EEE608FB7AEB6B33ECAF54EEA7C4DC5B5E88CB651AC6A361`.

### III.1.18 · Projecting the rotation identity

[SelfRotationEstimates](HarmonicMap/SixSphere/SelfRotationEstimates.lean#L43) proves (NE), (NE1), (NE2) and (SN3) for a common array under the bounds from (G11). The [signed series](HarmonicMap/SixSphere/SelfRotationSeries.lean) uses the two adjacent degrees of the band operator. Both parity sums converge. [The spectral slice](HarmonicMap/SixSphere/SelfRotationSlice.lean) uses the scaled lowering operator and the discrete degree-five calculation to give 18/65. [The zero mode](HarmonicMap/SixSphere/SelfRotationZero.lean) keeps its off-diagonal column norm for later use.

[SelfRotationRaw](HarmonicMap/SixSphere/SelfRotationRaw.lean) keeps the partial and double swaps separate in the six symmetrized pairings. The two lowering factors are 2/63 and 24/(7 × 9 × 11 × 13). [SelfRotationSNThree](HarmonicMap/SixSphere/SelfRotationSNThree.lean#L27) obtains 378/(143 × 6) for any positive lower bound m on the sixth axis, including m = .53. The normalized array vanishes at zero variance. The trace inequality is applied before normalizing by the quadratic mass.

### III.1.19 · The second cubic functional

[SelfLRCubic](HarmonicMap/SixSphere/SelfLRCubic.lean#L39) applies the existing square completion to the changed rows. [SelfLEChange](HarmonicMap/SixSphere/SelfLEChange.lean#L27) proves the absolute error directly through |N₁|/t. Exchanging the two ordered indices gives the signed minus in (LE). [SelfLRAverage](HarmonicMap/SixSphere/SelfLRAverage.lean) proves the squared normalizing constant is 42vR₆. [SelfLRCost](HarmonicMap/SixSphere/SelfLRCost.lean) gives the exact cost difference at shift .44 A_* with the seventh-axis square retained. [SelfLSCancel](HarmonicMap/SixSphere/SelfLSCancel.lean#L49) uses the previously checked (LS) to cancel the first-six stress term for the prescribed correction. It leaves the variation on the last axis free.

Independent source and consumer review found no blocking coefficient, sign or hypothesis mismatch. The reviewer checked the two lowering factors, zero variance and zero quadratic mass, ties among the first six axes and a zero seventh axis. The seventh-axis gap follows from (G11). Follow-up review confirmed the convergence and normalization issues were resolved. No formal seal was applied.

The full build passed **7,728 jobs** with only the three pre-existing draft warnings. The [ledger](#consolidated-axiom-probe-ledger) lists 537 public theorems across 373 Self modules and 12 shared names. All **549** distinct axiom probes matched and used only `propext`, `Classical.choice` and `Quot.sound`. The three existing drafts still depend on `sorryAx` and are unavailable through the proof-only entry point. The three protected statements use only the standard axioms. The signature sweep, six-sphere definition diff and tracked whitespace checks passed. The initial scan matched a word in a prose comment. The comment was rephrased and the unchanged scan passed. Proof-only kernel replay required `self_rotation_estimates`, `self_lr_cubic` and `self_ls_cancel`. It accepted **6,889** project constants in **621** modules with zero unsafe or partial skips. It traversed **62,870** constants and found only the three standard axioms. The G12 files in development are outside this checkpoint.

### III.1.20 · Localized comparison through the first projection

[SelfG12Spectral](HarmonicMap/SixSphere/SelfG12Spectral.lean) combines (S1), (LS), (LR) and (LE) for the same frame and six-axis rotation. The reciprocal pair estimate gives R₆ ≥ .810, and the incident pairs contribute .013ℓ. The combined odd sum in [SelfG12OddSum](HarmonicMap/SixSphere/SelfG12OddSum.lean) starts at degree five. It uses the erased degree-one coefficients directly. The alternative earlier [SelfMixedOdd](HarmonicMap/SixSphere/SelfMixedOdd.lean) gives a slice formula for the integrated polynomial. Both reuse the polarized estimate. The .4166 residual and the .400 rotation payment leave .8166. Parseval removes .3, leaving the coefficient H − .5166 in [SelfG12GC](HarmonicMap/SixSphere/SelfG12GC.lean).

[SelfG12Adjusted](HarmonicMap/SixSphere/SelfG12Adjusted.lean) applies this comparison to a signed variation at a = .57. [SelfG12Trial](HarmonicMap/SixSphere/SelfG12Trial.lean) selects its coefficients with p₇ = .05, S = .05ℓ and T ≤ .00083. [SelfG12Diagonal](HarmonicMap/SixSphere/SelfG12Diagonal.lean) accounts for the signed six-column stress term and leaves .486v + .0538ℓ in the numerator. [SelfG12Wedge](HarmonicMap/SixSphere/SelfG12Wedge.lean) drops a nonnegative corrected odd square. The even part retains the signed pairs, with the diagonal tail **already** charged as −.092169(X − 1)U. [SelfG12Projection](HarmonicMap/SixSphere/SelfG12Projection.lean) uses C = .080. The cost is .0035 R₀ + .115 q + .335 U after retaining the .081 contraction cost. The three earlier helper proofs now also available for reuse are `self_centered_axis_residual`, `self_stress_axis_scalar` and `self_mean_harmonic_pairing`.

An independent read-only review of the conditional estimates through [line 9116](main.tex#L9116) found no blocking sign, coefficient, parity or premise mismatch. The reviewer checked erasure at one, the separate degree-three pairing, the position of the stress correction on the right of the comparison, the two trace-square terms, the exterior charge and the producers of the auxiliary hypotheses. The proof uses direct moment polynomials, non-strict endpoints, a rank-5.6 integral bound and a centered slope cost 4T(q + U)/21. The combined mean argument, higher even degrees and the final (J7) consumer require their own review.

The full build passed **7,786 jobs**, with only the three existing draft warnings. The [ledger](#consolidated-axiom-probe-ledger) covers 574 public names in 402 Self modules, plus twelve shared declarations. All 586 distinct probes used exactly `propext`, `Classical.choice` and `Quot.sound`. The protected statements have the same axiom set. All three drafts still use `sorryAx` and the proof-only isolation check rejected all three names. The frozen signature and definition comparisons and tracked whitespace checks passed. Local kernel replay checked the proof-only closure containing `self_g_twelve_adjusted`, `self_g_twelve_diagonal` and `self_g_twelve_projection`. It accepted **7,091** project constants in **650** modules, with no unsafe or partial skips. The traversal of **63,074** constants found only the three standard axioms.

### III.1.20 · The localized inequality (J7) and improved spread (G12)

[SelfG12Comparison](HarmonicMap/SixSphere/SelfG12Comparison.lean) combines the signed trial with the mean and projection costs. The mixed term uses pointwise skew orthogonality and 2.28 + .446 + .071 ≤ 2.8. [SelfG12Zero](HarmonicMap/SixSphere/SelfG12Zero.lean) cancels the signed degree-zero contribution. [SelfG12EvenSum](HarmonicMap/SixSphere/SelfG12EvenSum.lean) combines the high diagonal terms and adjacent estimates with the quadratic contribution. The proof uses a lower bound .546 λⱼ − 25 − .90 for j ≥ 8, pays for the adjacent terms once at degree eight, and handles zero quadratic mass separately. [SelfJSeven](HarmonicMap/SixSphere/SelfJSeven.lean) proves `self_j_seven` for .059 ≤ v ≤ .088. Its mean coefficient of 7.60 covers 7.271 + 6(.0035).

[SelfG12Scalar](HarmonicMap/SixSphere/SelfG12Scalar.lean) uses the tangent from (G10) and a square to separate .050242 + .636(v − .059) from .0496 + .04(v − .059). [SelfG12](HarmonicMap/SixSphere/SelfG12.lean) gives `self_g_twelve` and `isometry_or_g_twelve_self` with v < .059. Both endpoints of the excluded interval are covered. An independent read-only review from [line 9116](main.tex#L9116) through [the end of III.1.20](main.tex#L9262) found no blocking issue. It checked the producers of the auxiliary hypotheses and the use of the same e, f, α and x as in (G11). The review of the alternative counted one typing input, five standing inputs and no excess premise. This review concerns intermediate proofs only.

The full build passed **7,844 jobs**, with only the three existing draft warnings. The [ledger](#consolidated-axiom-probe-ledger) covers 609 public names in 431 Self modules, plus twelve shared declarations. All 621 distinct probes used exactly `propext`, `Classical.choice` and `Quot.sound`. The protected statements have the same axiom set. All three drafts still use `sorryAx` and the proof-only isolation check rejected all three names. The frozen signature and definition comparisons and tracked whitespace checks passed. Local kernel replay checked the proof-only closure containing `self_j_seven`, `self_g_twelve` and `isometry_or_g_twelve_self`. It accepted **7,317** project constants in **679** modules, with no unsafe or partial skips. The traversal of **63,307** constants found only the three standard axioms.

### III.1.21–22 · The last axis (G13) and the energy bound (G14)

[SelfJEight](HarmonicMap/SixSphere/SelfJEight.lean) proves the pointwise comparison and [SelfJEightMaximum](HarmonicMap/SixSphere/SelfJEightMaximum.lean) gives the displayed maximum by a square. The proof in [SelfG13Comparison](HarmonicMap/SixSphere/SelfG13Comparison.lean) rescales only the homogeneous quadratic estimate. The mean absorption costs .119 + .188 = .307 on q + U. The resulting coefficients fit within .78 and 1.15. The projection proof reuses the affine estimate with K₄ = 12H + 4.62 and handles q = 0 separately. [SelfG13ProjectionFour](HarmonicMap/SixSphere/SelfG13ProjectionFour.lean) also supplies the .086 bound. The six incident pairs and Jensen give the strict scalar separation in [SelfG13](HarmonicMap/SixSphere/SelfG13.lean). This proves ℓ < .10, including at v = 0.

[SelfJNine](HarmonicMap/SixSphere/SelfJNine.lean) keeps all four mass terms of (J9). An earlier unweighted estimate and K₄ = 12H + 6 suffice for the .5q term without the stricter fourth-degree angle estimate. [SelfG14](HarmonicMap/SixSphere/SelfG14.lean) uses nonnegativity of the masses and the concave quadratic exclusion to obtain z < .388. Independent read-only reviews checked the inputs, signs, budgets and zero-mass cases, including the displayed maximum. They found no blockers. Each alternative still uses the same e, f, α and x, with one typing input, five standing inputs and no excess premise. These are reviews of intermediate results.

The full build passed **7,924 jobs**, with only the three existing draft warnings. The source scan encountered the word “admit” in a module comment of [SelfG13Jensen](HarmonicMap/SixSphere/SelfG13Jensen.lean#L13). The proof code was clean and the local scan passed after excluding module documentation. The [ledger](#consolidated-axiom-probe-ledger) covers 653 public names in 471 Self modules and twelve shared names. All 665 distinct probes used exactly `propext`, `Classical.choice` and `Quot.sound`. The protected declarations have the same axiom set. The three drafts still depend on `sorryAx` and were unknown to the proof-only import. Signature, definition and tracked whitespace checks passed. Local kernel replay covered `self_j_eight_maximum`, `self_j_nine` and `isometry_or_g_fourteen_self`. It accepted **7502** project constants in **719** modules, with no unsafe or partial skips. The traversal of **63492** constants found only the three standard axioms.

### III.1.23 · The second localized comparison and (G15)

[SelfJTen](HarmonicMap/SixSphere/SelfJTen.lean) proves (J10) with all four masses and keeps the factor .893√(v/.059) in the even series. The quadratic estimate handles zero mass without imposing an angle bound. [SelfG15ThetaTwo](HarmonicMap/SixSphere/SelfG15ThetaTwo.lean) gives (TH2), including v = 0. The comparison reuses the earlier inverse moment bound and obtains the localized inequalities with the .16 constant. The adjacent high terms use a common charge 10.8 and distribute 1.8q₆ + 16.4q₈ in place of 1.5q₆ + 16.67q₈. The deduction 1.40 suffices for .80 and the costs of at most .551. Independent review verified this accounting and found a stale .90 in a comment. The comment was corrected. [SelfG15](HarmonicMap/SixSphere/SelfG15.lean) retains the strict bounds, including .135 < d < .226, .563 < x₆, X < 1.754, w < .066, s > .938 and Z₀ < .448.

### III.1.24 · (G16), (G17) and the radial reference

[SelfG16](HarmonicMap/SixSphere/SelfG16.lean) gives both variance estimates, the squared first-moment identity, the bound 75π/256 − M < .01465 + .040ℓ and w + .29v + .060ℓ < .044. The polynomial estimate uses exact coefficients and the endpoint .34. The comparison uses Mathlib bounds for π. [SelfG17](HarmonicMap/SixSphere/SelfG17.lean) uses the Frobenius norm on the diagonal matrix, proves p₀² ≤ 17sv and p₀ < 1, and retains all three mean inequalities. The normalized zonal quadratic has squared norm 4/147. The coefficient 14 gives (3/16)‖b‖² ≤ szq and zq ≤ w. Independent review confirmed the signs, constants and zero-mass treatment, and separated the remaining geometric identifications from these numerical bounds.

The focused build of [SelfRadialReference](HarmonicMap/SixSphere/SelfRadialReference.lean) separately proves both the value of the radial integral and the nonnegative displacement identity. The proof uses integration by parts for even height moments, polynomial approximation on [0,1] and a trigonometric substitution. Independent review confirms the squared-height law suffices and the pole cases are included. The signed-height marginal is a separate question. This focused module is outside the present integration and axiom totals.

### III.1.25 · Joint moment bounds

[SelfMBOne](HarmonicMap/SixSphere/SelfMBOne.lean) uses the 7.1 reserve and costs .0076R₀ + .0594q + .1265U. The square completion uses the unrestricted shifted odd variable in the uncompleted trial. Only the original odd mass requires a sign. [SelfMB](HarmonicMap/SixSphere/SelfMB.lean) combines (MB1)–(MB4) and the three (G17) inequalities with the same witnesses. The total cost uses the full vector norms and denominator .03857. Separate directional costs will require the orthogonal decomposition into the first six and the last coordinate. Independent review verified both (MB2) substitutions and the treatment of zero masses. The new name preserves the earlier `isometry_or_mean_bounds_self`.

All three reviewed roots have the map as typing data, the five expanded source assumptions, and no additional premises. The full build passed 8,070 jobs with only the three known draft warnings. The signature sweep and the frozen definitions diff were clean. All 749 axiom results matched their requested names. The three drafts still use `sorryAx` when imported directly. They are absent from the proof-only imports. Local kernel replay covered `self_j_ten`, `self_mb_one`, `isometry_or_g_sixteen_self`, `isometry_or_g_seventeen_self` and `isometry_or_joint_mean_bounds_self`. It accepted **7953** project constants in **792** modules, with no unsafe or partial skips. The traversal of **64012** constants found only the three standard axioms.

### III.1.26 · Separating the quadratic components

[SelfG18](HarmonicMap/SixSphere/SelfG18.lean) retains the matched bases, α, x and all earlier bounds. It combines [the radial displacement](HarmonicMap/SixSphere/SelfRadialReference.lean) with the split into the zonal quadratic, six mixed moments and a nonnegative residual. [SelfG18J](HarmonicMap/SixSphere/SelfG18J.lean) combines the signed diagonal, improved adjacent-pair bounds and the mixed savings in the mean and (EM2). The unscaled inequality retains the strict .03460 s in both forms. The residual n₂ is degreeMass u 2 − n₀ − n₁. Its trace-free angular representation remains a separate obligation for later arguments.

### III.1.27 · Final joint estimate

[SelfG19](HarmonicMap/SixSphere/SelfG19.lean) gives the normalized and unscaled forms of (G19) simultaneously with (G16)–(G18) and the moment bounds. The earlier (G15) API remains available after sharpening the diagonal, even and rotation inequalities. The independent statement reviews checked both roots, the same witnesses, the five expanded smooth-link assumptions and the absence of additional inputs. They verified the .885 reserve, the factor 3/16, the .545 and .024 coefficients and both one-sided bounds from [SelfG19Tangent](HarmonicMap/SixSphere/SelfG19Tangent.lean). The exact tangent avoids relying on a single rounded slope on opposite sides of 1/6.

The full build passed 8,228 jobs with only the three known warnings. The frozen signature sweep, definitions diff and whitespace checks were clean. The [ledger](#consolidated-axiom-probe-ledger) lists every public theorem in the proof-only Self closure. The 867 axiom results matched the requested names. The three unregistered headlines still use `sorryAx` and are absent from that closure. The independent kernel replay included `self_radial_displacement`, `self_g_eighteen_j`, `isometry_or_g_eighteen_self`, `self_g_nineteen_theta`, `self_g_nineteen_trial` and `isometry_or_g_nineteen_self`. It accepted **8615** project constants in **871** modules, with no unsafe or partial skips. The traversal of **64952** constants found only the three standard axioms.

### III.2A.1 · Angular coordinates, parity and moments

[SelfAngularLaw](HarmonicMap/SixSphere/SelfAngularLaw.lean) proves the product law and Fubini formula for integrable functions from rotations of the angular frame. [SelfSignedLaw](HarmonicMap/SixSphere/SelfSignedLaw.lean) identifies the signed height measure. [SelfAngularDensity](HarmonicMap/SixSphere/SelfAngularDensity.lean) gives the change of variables and equivalence of integrability with density (15/16) cosh⁻⁶ T. [SelfAngularPowers](HarmonicMap/SixSphere/SelfAngularPowers.lean) proves integrability and the recurrence for every real j > −6. [SelfAngularCurve](HarmonicMap/SixSphere/SelfAngularCurve.lean) differentiates the explicit curve and identifies the derivative of the displacement with the axial conformal field.

[SelfAngularMatched](HarmonicMap/SixSphere/SelfAngularMatched.lean) takes the smooth link and its matched first harmonic equations. It gives the trace mean −ε, the symmetric integral M_* S₀, zero skew integral and weighted integrability entrywise. The reviewed [angular budget](HarmonicMap/SixSphere/SelfAngularSplitBudget.lean) retains the same singular frame, splits the simultaneous moment budget into strong and weak parts and gives h₀ < .0203, σ ≤ .60g and g ≤ 228(.15|b_s|² + 6.5|μ_s|²) < 8.4. The projection, parity and current results are separate tools. The affine projection has exact quadratic mass 3|b|²/16. The even and odd projections have the radial signs in [III.2A.1](main.tex#L10465).

### III.2A.2 · Cylinder stress

[SelfCylinderMatched](HarmonicMap/SixSphere/SelfCylinderMatched.lean) proves (Cyl) and (2A.1) in the same two bases. The weighted variation and scalar derivative are smooth across both poles. The axial integral uses the original sphere measure. The angular terms use the product formula and the displacement shift. Independent source reviews checked the signs, trace scaling, change of variables, endpoints, hypotheses and matching of the frames.

The full build passed 8,330 jobs with only the three existing draft warnings. The frozen signature sweep, definitions diff and whitespace checks were clean. The 923 axiom results matched the requested names. The three drafts still use `sorryAx` when imported directly. They are absent from the proof-only imports. Kernel replay accepted **9088** project constants in **913** modules with zero unsafe or partial skips. The traversal of **67274** constants found only the three standard axioms.

### III.2A.1–2 · Residuals and target rotations

[SelfAngularResidual](HarmonicMap/SixSphere/SelfAngularResidual.lean) proves the three weighted orthogonalities in the strong coordinates. [SelfAngularWeak](HarmonicMap/SixSphere/SelfAngularWeak.lean) handles the last component. [SelfTargetMatched](HarmonicMap/SixSphere/SelfTargetMatched.lean) gives (2A.2) for smooth profiles with the weights r³ and r² and proves (2A.3) together with the two odd moments. The second weight uses regularization and dominated convergence. The pole estimates in [SelfAngularPoles](HarmonicMap/SixSphere/SelfAngularPoles.lean) justify the singular majorant. The independent review checked the scaling and the conversion of the transverse derivative. In particular the last component in the angular bracket is −5g₀y.

### III.2A.3–4 · The trial and its pairings

[SelfTrialMatched](HarmonicMap/SixSphere/SelfTrialMatched.lean) constructs the common six-axis partial isometry and the columns of (2A.4), proves admissibility and nonnegativity, and expands the form. [SelfTrialPower](HarmonicMap/SixSphere/SelfTrialPower.lean) computes the integrable radial form for real powers with i+j > −4. [SelfTrialComparison](HarmonicMap/SixSphere/SelfTrialComparison.lean) evaluates the matrix entries using the same moment formula. [SelfTrialConstants](HarmonicMap/SixSphere/SelfTrialConstants.lean) proves H_* = 396203/5600 − (9226893/409600)π < −.0188. [SelfTrialProjector](HarmonicMap/SixSphere/SelfTrialProjector.lean) gives the angular squared norms 5, 10 and 5. This last 5 is before the factor 1/s in the cylinder metric.

[SelfTrialForms](HarmonicMap/SixSphere/SelfTrialForms.lean) evaluates both rotation forms with a common scalar current. The other pairings are in SelfTrialLinear, SelfTrialProjection, SelfTrialAxial, SelfTrialHeight, SelfTrialCross and SelfTrialMixed. [SelfTrialCylinder](HarmonicMap/SixSphere/SelfTrialCylinder.lean) gives the weighted combination of stress identities on the original sphere. Its scalar c denotes the coefficient .68. [SelfTrialCurrent](HarmonicMap/SixSphere/SelfTrialCurrent.lean) identifies the pointwise angular current, and SelfTrialSplit splits the squared derivative. Independent source reviews checked signs, constants, dimensions and hypotheses. The current shift and the displacement shift require angular integration. The mixed bracket has the sign corresponding to W₀ < 0. The assembled (W7) is outside this checkpoint.

The full build passed 8,428 jobs with only the three existing draft warnings. The frozen signature sweep, definitions diff and whitespace checks were clean. The 980 axiom results matched the requested names. The three drafts still use `sorryAx` when imported directly. They are absent from the proof-only imports. Kernel replay accepted **9564** project constants in **962** modules with zero unsafe or partial skips. The traversal of **67760** constants found only the three standard axioms.

### III.2A.3–4 · The exact comparison (W7)

[SelfWSeven](HarmonicMap/SixSphere/SelfWSeven.lean#L32) proves `self_w_seven hu e f α hα` for a stable smooth self-link, two orthonormal bases and just the last first-harmonic equation. It returns the matched partial isometry, integrability of the combined angular average, nonnegativity of the seven-column form, the strict upper bound −.0188 for H_* and [the identity (W7)](main.tex#L10713). The term involving α²G stays outside the angular integral. The input follows from [SelfAngularSplitBudget](HarmonicMap/SixSphere/SelfAngularSplitBudget.lean#L56) even if α vanishes.

The [pairing evaluation](HarmonicMap/SixSphere/SelfTrialEvaluated.lean) uses the first moment and target rotation to eliminate the axial current. [SelfTrialDensity](HarmonicMap/SixSphere/SelfTrialDensity.lean) subtracts the normalized comparison and combines the stress identities. [SelfTrialTransfer](HarmonicMap/SixSphere/SelfTrialTransfer.lean) passes to the two angular averages. SelfTrialPoint and SelfTrialSlice handle the pointwise terms first. SelfTrialAverage shifts the energy and current only after angular integration. Independent source review found no excess hypotheses, sign, normalization or frame mismatch. For later splitting, prove individual integrability when needed. For (AE) recover the admissible columns from `self_trial_array` on this same witness T.

The full build passed 8,456 jobs with only the three existing draft warnings. The frozen signature sweep, definitions diff and whitespace checks were clean. The 995 axiom results matched the requested names. The three drafts still use `sorryAx` when imported directly. They are absent from the proof-only imports. Kernel replay accepted **9722** project constants in **976** modules with zero unsafe or partial skips. The traversal of **67918** constants found only the three standard axioms.

### III.2B.1 · Mean corrections (AE), (AF) and (XY)

[SelfAE](HarmonicMap/SixSphere/SelfAE.lean#L32) proves `self_ae hu e f T ht ht' hT hf α`. It keeps the last column unchanged and gives the exact change from S in [SelfWSeven](HarmonicMap/SixSphere/SelfWSeven.lean#L32) to S′. The integrals use the signed height law and normalized angular measure. The [current identity](HarmonicMap/SixSphere/SelfMeanCurrent.lean), [mixed entries](HarmonicMap/SixSphere/SelfMeanMixed.lean), [transfer](HarmonicMap/SixSphere/SelfMeanTransfer.lean) and [weak cost](HarmonicMap/SixSphere/SelfMeanChange.lean) are used with the same frame. Independent review verified [the signs and constants](main.tex#L10844), including 27/49 and the transverse term −4 N_w K_y. Identify the weak moments from the split budget by moving the inner product through the integral.

[SelfAFXY](HarmonicMap/SixSphere/SelfAFXY.lean#L31) proves `self_af_xy hu e f T hT hf hn α j hj`. Use the norm law from (W7). For any j perpendicular to the last source axis it supplies admissibility, 0 ≤ S″, integrability of both densities and S′ − S″ = ∫ S + ∫ X − cost. [SelfStrongMixed](HarmonicMap/SixSphere/SelfStrongMixed.lean) evaluates the pairings with [Green's identity](HarmonicMap/SixSphere/SelfStrongGreen.lean) and the [seventh-column correction](HarmonicMap/SixSphere/SelfStrongColumn.lean). [SelfStrongCollect](HarmonicMap/SixSphere/SelfStrongCollect.lean) verifies the coefficients and reuses the four integral operations now exposed by SelfTrialCollect.

Independent review confirmed the [cost sign and column weights](main.tex#L10862), including the negative derivative term in (XY). Neither proof divides by α or j. To apply (2B.2), embed the prescribed six-vector by the **source** basis, with T j in the target. For (JC), the last squared singular value l is s₁ times the normalized ℓ. Keep the matched basis equations and the two energy bounds from (G19) for this step.

The full build passed 8,522 jobs with only the three existing draft warnings. The frozen signature sweep, definitions diff and whitespace checks were clean. The 1,038 axiom results matched the requested names. The three drafts still use `sorryAx` when imported directly. They are absent from the proof-only imports. Kernel replay accepted **10,046** project constants in **1,009** modules with zero unsafe or partial skips. The traversal of **68,247** constants found only the three standard axioms.

### III.2B.2 · Cost of the strong correction

[SelfJCMatched](HarmonicMap/SixSphere/SelfJCMatched.lean#L27) proves `isometry_or_jc_self hu hnc`. The nonisometry alternative retains the same singular frames, the two signed budgets, the spread parameters and the bound [cost ≤ 9.14 ‖c‖²](main.tex#L10985) for every strong source vector c. Specialize at the operator from [SelfWSeven](HarmonicMap/SixSphere/SelfWSeven.lean) with its equations for the adjoint. The column in [SelfAFXY](HarmonicMap/SixSphere/SelfAFXY.lean) then has target T c.

[SelfJCAxis](HarmonicMap/SixSphere/SelfJCAxis.lean) gives the weighted energy estimate in any direction. Use it separately on the last basis vector for the axial term in (W7). The [radial inequality](HarmonicMap/SixSphere/SelfRadialFive.lean) compares a meridian with its equatorial value. The [product estimate](HarmonicMap/SixSphere/SelfJCProduct.lean) combines this with the gap five on the angular sphere. [SelfJCWeighted](HarmonicMap/SixSphere/SelfJCWeighted.lean) and [SelfJCScaled](HarmonicMap/SixSphere/SelfJCScaled.lean) keep the full energy normalization and treat zero scale. [SelfJCLoss](HarmonicMap/SixSphere/SelfJCLoss.lean) retains the mixed term −76.25 ⟪T c, firstHarmonic u c⟫ / 7. [SelfJCScalar](HarmonicMap/SixSphere/SelfJCScalar.lean) uses the (G16) excess and the sufficient scalar endpoint bound 1.91. [SelfJC](HarmonicMap/SixSphere/SelfJC.lean) applies this to the six strong directions.

Independent source review found no statement or mathematical discrepancy in (JC) or (2B.1). Application to the prescribed j and subtraction in (2B.3) remain separate obligations.

The full build passed 8,570 jobs with only the three existing draft warnings. The frozen signature sweep, definitions diff and whitespace checks were clean. All 1,065 axiom results matched the requested names. The three drafts still use `sorryAx` when imported directly. They are absent from the proof-only imports. Kernel replay accepted **10,267** project constants in **1,033** modules with zero unsafe or partial skips. The traversal of **68,502** constants found only the three standard axioms.

### III.2B.3–4 · Strong current, spread and comparison

[SelfTwoBThree](HarmonicMap/SixSphere/SelfTwoBThree.lean#L37) proves `isometry_or_two_b_three_self hu hnc` directly from smooth stability and nonconstancy. Either the required pointwise orthogonal matrix exists or a single pair of frames satisfies the angular moment budgets and [both inequalities in (2B.3)](main.tex#L11179). This is an alternative, with the second branch still open. It includes H_* < −.0188, the bound on G from (2B.1), 54 ‖S₀‖ ≤ 7.114 p and admissibility of the corrected array. Its proof uses (W7), (AE), (AF)/(XY), (JC), (2B.2) and (AX5) in those same frames. The signs of all changes, including the negative cost, are checked by [SelfTwoBThreeScalar](HarmonicMap/SixSphere/SelfTwoBThreeScalar.lean).

The four transparent definitions in [Defs/SelfComparison](HarmonicMap/Defs/SelfComparison.lean) are the integral formulas `selfTrialDifference`, `selfWeakCorrection`, `selfStrongTerms` and `selfSpreadCorrection`. Their dedicated axiom checks supplement the public theorem ledger. Expanding every formula inline exceeded the normal elaboration limit. Extraction keeps that limit and preserves the hypotheses. All four definitions were independently compared with the source and their uses, including the Frobenius norm in (AX5). No frozen file changed.

[SelfAdjacentMatched](HarmonicMap/SixSphere/SelfAdjacentMatched.lean) proves `self_adjacent_matched` for the exact j, b_s and v_s of [III.2A.1](main.tex#L10504). [SelfAdjacent](HarmonicMap/SixSphere/SelfAdjacent.lean) proves the combined integral using arbitrary E. It derives integrability of the original expression by continuity. The two zeros in [SelfAdjacentZero](HarmonicMap/SixSphere/SelfAdjacentZero.lean) are combined with the pointwise length identity. [SelfAdjacentSplit](HarmonicMap/SixSphere/SelfAdjacentSplit.lean) splits the terms for continuous E and proves separate integrability. The specialization uses [SelfAdjacentProfile](HarmonicMap/SixSphere/SelfAdjacentProfile.lean) to avoid the pole singularity. The linear terms contain precisely F, G₁ and the projected mean.

[SelfAxesMatched](HarmonicMap/SixSphere/SelfAxesMatched.lean) proves `self_axes_matched` by applying the first moment identity and averaging [SelfAxesSlice](HarmonicMap/SixSphere/SelfAxesSlice.lean). It keeps S₀ inside both test functions, so the zero-spread case needs no division. [SelfAxesCubic](HarmonicMap/SixSphere/SelfAxesCubic.lean) proves the cubic test is of pure degree three. [SelfAxesIsometry](HarmonicMap/SixSphere/SelfAxesIsometry.lean) proves both normalizations. The comparison uses the pairing directly. A separate dual-coordinate representation in [SelfAxesDual](HarmonicMap/SixSphere/SelfAxesDual.lean) has a focused build and awaits Chapter 2C integration.

Independent reviews caught a missing target embedding, a missing Frobenius scope and an unnecessary integrability premise. After corrections, the reviewed statements agree with the manuscript. Separate integrability is exported by `self_adjacent_matched`. The four new definitions are intermediate and have no audit seal.

The full build passed 8,644 jobs with only the three existing draft warnings. The frozen signature sweep, definitions diff and whitespace checks were clean. All 1,111 axiom results matched the requested names. The three drafts still use `sorryAx` when imported directly. They are absent from the proof-only imports. Kernel replay accepted **10,793** project constants in **1,070** modules with zero unsafe or partial skips. The traversal of **69,033** constants found only the three standard axioms.

### III.2C.1–3 · Angular harmonics through (2C.4)

The proof-only entry point now includes [the first two sections and the start of the third](main.tex#L11206). This checkpoint covers (2C.1)–(2C.4). The transverse decomposition, the matrix (TM) and its operator estimates are separate obligations.

[SelfModeSplit](HarmonicMap/SixSphere/SelfModeSplit.lean) proves the normalized raising, lowering and tangential decomposition with all norm and orthogonality identities. [SelfModeZero](HarmonicMap/SixSphere/SelfModeZero.lean) treats the endpoint. [SelfModeCurrent](HarmonicMap/SixSphere/SelfModeCurrent.lean) diagonalizes the quadratic form. The projected operator itself is computed by [SelfModeSpectrum](HarmonicMap/SixSphere/SelfModeSpectrum.lean). [SelfModeFields](HarmonicMap/SixSphere/SelfModeFields.lean) gives smooth representatives with pointwise rotation eigenvalues −i, i + 4 and 1. [SelfModeTrace](HarmonicMap/SixSphere/SelfModeTrace.lean) deduces (2C.2) from the pointwise eigenrelation by angular integration by parts.

[SelfModeNormalized](HarmonicMap/SixSphere/SelfModeNormalized.lean) gives (2C.1) as a convergent series. Its L i uses vector degree i + 2. The first two masses are ‖F + √5 Y‖² / 6 and ‖S + √3 Y₃‖² / 4. [SelfModeVectorProjection](HarmonicMap/SixSphere/SelfModeVectorProjection.lean) and [SelfModeSecond](HarmonicMap/SixSphere/SelfModeSecond.lean) identify the actual projections and retain the normalized cubic field. The latter uses [SelfModeTensor](HarmonicMap/SixSphere/SelfModeTensor.lean) for arbitrary degree-two harmonics and invokes [SelfModeCubicProjection](HarmonicMap/SixSphere/SelfModeCubicProjection.lean) with the very same dual matrix. The shared quadratic polynomial and derivative now live in [SelfAxesQuadratic](HarmonicMap/SixSphere/SelfAxesQuadratic.lean).

[SelfMultiplierBounds](HarmonicMap/SixSphere/SelfMultiplierBounds.lean) proves both columns of (2C.3) as norms of projections, and vanishing at every other gap. It handles all natural degrees and zero inputs. The first column uses the centered slice fractions, with the degree-two bound from a sum of squares for the fourth moment and the degree-three bound from the harmonic ladder. [SelfMultiplierJump](HarmonicMap/SixSphere/SelfMultiplierJump.lean) uses the double raising projection and the sharper linear case. [SelfMultiplierNorm](HarmonicMap/SixSphere/SelfMultiplierNorm.lean) proves square integrability and converts the scalar pairings to projection estimates.

[SelfModeSymmetric](HarmonicMap/SixSphere/SelfModeSymmetric.lean) proves the signed difference identity for arbitrary directions. [SelfModeCoefficients](HarmonicMap/SixSphere/SelfModeCoefficients.lean) proves (2C.4) coordinate by coordinate for both scalar embeddings before normalization, including i = 0. The adjacent operator and transverse estimates remain to be assembled. Independent read-only reviews found no coefficient or direction discrepancy. The reviewers identified missing explicit projection bounds and the cubic identification. The new statements cover both issues. These checks carry no statement or final seal.

The 8,754-job build passed with only the three pre-existing warnings. All 1,194 axiom probes matched. The frozen signature sweep, definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **11,508** project constants in **1,125** modules with zero unsafe or partial skips. The traversal of **70,781** constants found only the three standard axioms.

### III.2C.3 · The transverse blocks (TM)

[The adjacent interaction](main.tex#L11336) is in the proof-only closure. The angular degree is arbitrary. This part uses real L² on the five-sphere. The axis is a unit vector and the rotation operator acts on the smooth representatives. The underlying definitions are [SelfChain](HarmonicMap/Defs/SelfChain.lean), [SelfMode](HarmonicMap/Defs/SelfMode.lean), [SelfTransverse](HarmonicMap/Defs/SelfTransverse.lean) and [SelfBlock](HarmonicMap/Defs/SelfBlock.lean).

- [SelfChainSpan](HarmonicMap/SixSphere/SelfChainSpan.lean), [SelfChainInner](HarmonicMap/SixSphere/SelfChainInner.lean) and [SelfChainDown](HarmonicMap/SixSphere/SelfChainDown.lean) implement the scalar recurrence and orthogonal decomposition using kernels of the downward step. No choice of a Jacobi basis is needed. The bound for the entire raising map is [self_chain_norm](HarmonicMap/SixSphere/SelfChainNorm.lean).
- [SelfTransverseTangent](HarmonicMap/SixSphere/SelfTransverseTangent.lean) proves the axial expansion, including a proof that the residual is zero at zero weight. [SelfTransverseComplement](HarmonicMap/SixSphere/SelfTransverseComplement.lean) characterizes the remaining tangents by vanishing of their component along the axis. [SelfBlockExpansion](HarmonicMap/SixSphere/SelfBlockExpansion.lean) proves existence and exact preservation of mass for every vector harmonic.
- [SelfBlockPair](HarmonicMap/SixSphere/SelfBlockPair.lean) assembles the six entries and three zeros for two arbitrary transverse labels. [SelfBlockSum](HarmonicMap/SixSphere/SelfBlockSum.lean) sums the diagonal terms and includes the separate complement pairing, with both mixed terms eliminated. [SelfModeComplementBound](HarmonicMap/SixSphere/SelfModeComplementBound.lean) bounds that pairing by the degree-zero chain coefficient times the absolute multiplication weight and both field norms.
- [SelfBlockLift](HarmonicMap/SixSphere/SelfBlockLift.lean) passes from scalar triples to primitive vectors through a common orthonormal basis of their span. [SelfBlockBound](HarmonicMap/SixSphere/SelfBlockBound.lean) proves the norm estimate from scalar bounds on the indicated rows and columns and the complement bound. [SelfModeDirections](HarmonicMap/SixSphere/SelfModeDirections.lean) combines two directions with the source weights 12 and 160. The later numerical scalar bounds, including any weighted columns, are still obligations.

An independent reviewer made two read-only passes and checked the indices, signs, masks and norm reduction against the source. Neither found a mismatch. The second noted that the sufficient complement condition in `self_block_bound` can be unnecessary for degree zero. The degree-zero expansion in `self_mode_zero` is available for sharper specializations. The two reviews are not formal seals.

The 22 new definition probes covered `selfChainWeight`, `selfChainBase`, `selfChainLift`, `selfModeContract`, `selfModeAxis`, `selfModeProduct`, `selfModeInteraction`, `selfModeU`, `selfModeV`, `selfModeEmbed`, `selfModeAxial`, `selfTransverseA`, `selfTransverseN`, `selfTransverseL`, `selfChainRaise`, `selfChainLower`, `selfChainResidual`, `selfChainTangent`, `selfBlockValid`, `selfBlockField`, `selfBlockMass`, `selfBlockForm`. The 8,864-job build passed with only the three pre-existing warnings. All 1,334 axiom probes matched. The frozen signature sweep, definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **12,138** project constants in **1,180** modules with zero unsafe or partial skips. The traversal of **71,414** constants found only the three standard axioms.

### Consecutive modes and radial gaps · III.2C.4–III.2D.1

[Source for (HT2)](main.tex#L11444) and [source for the gaps](main.tex#L11526). The following are proof results. They do not certify the full dependency graph or discharge the headline drafts.

- [Defs/SelfRadialPair](HarmonicMap/Defs/SelfRadialPair.lean) records the coefficients and pair integrands. [SelfPairTrace](HarmonicMap/SixSphere/SelfPairTrace.lean) gives the two trace factors −i and i+5. [SelfPairRawAngular](HarmonicMap/SixSphere/SelfPairRawAngular.lean) evaluates the seven angular terms on consecutive harmonics. [SelfPairHTTwo](HarmonicMap/SixSphere/SelfPairHTTwo.lean) proves integrability and equality of the two derivative placements and their average. [SelfPairSmooth](HarmonicMap/SixSphere/SelfPairSmooth.lean) applies them to consecutive projections of the smooth difference from the comparison, with the polynomial extension of the matched coefficients and arbitrary real δ.
- [SelfGapGeneral](HarmonicMap/SixSphere/SelfGapGeneral.lean) proves the gap 2j−1. [SelfGapEven](HarmonicMap/SixSphere/SelfGapEven.lean) gives 4(j−1) on even functions, with and without the extra squared height. Use n = j−1 in the interval formulas. Both proofs use explicit one-dimensional inequalities. [SelfGapEvenMean](HarmonicMap/SixSphere/SelfGapEvenMean.lean) gives all four inequalities in (AX6) with the radius-weighted center.
- [SelfGapProjection](HarmonicMap/SixSphere/SelfGapProjection.lean) gives the projection coefficients 4∫(z/r)f and 7∫zf and the two orthogonalities. [SelfGapQuotient](HarmonicMap/SixSphere/SelfGapQuotient.lean) extends the divided difference at zero. [SelfGapTwin](HarmonicMap/SixSphere/SelfGapTwin.lean) gives the four separate interval bounds 4, 28/5, 8 and 72/7. [SelfGapOddBounds](HarmonicMap/SixSphere/SelfGapOddBounds.lean) proves (2D.1), (2D.2) and (Ax) for the same odd profile.

Independent read-only reviews checked the angular signs, profile parity, measure conversion, projection normalizations, rounding and treatment of the equator and poles. No mismatch was found. The single-pair equality still needs the explicit low-mode formulas, parity splitting, identification with the matched moments and convergence of the angular expansion in the required norms. The scalar radial results assume continuous profiles and continuous weighted derivatives on the closed interval. The form-closure argument at [the end of III.2D.3](main.tex#L11764) remains open. For later estimates requiring only one weight, use the separate bounds in `self_gap_twin_first` and `self_gap_twin_second`. These reviews are not formal seals.

The nine new definition probes covered `selfPairDOne`, `selfPairD`, `selfPairP`, `selfPairI`, `selfPairRaw`, `selfPairLeft`, `selfPairRight`, `selfPairAverage`, `selfPairDiv`. The 8,940-job build passed with only the three pre-existing warnings. All 1,402 axiom probes matched. The frozen signature sweep, definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **12,552** project constants in **1,217** modules with zero unsafe or partial skips. The traversal of **71,992** constants found only the three standard axioms.

### Two even moments and derivative expansions · III.2D.2–III.2D.3

[Even moments](main.tex#L11620) and [derivative expansions](main.tex#L11662). These are scalar results for continuous profiles. The derivative statements require the weighted derivative on the open interval to extend continuously to both poles.

- [SelfEvenAffine](HarmonicMap/SixSphere/SelfEvenAffine.lean), [SelfEvenProjection](HarmonicMap/SixSphere/SelfEvenProjection.lean) and [SelfEvenMoments](HarmonicMap/SixSphere/SelfEvenMoments.lean) give the ordinary and weighted projections, the common moments, Q and Δ, (2D.3) and the two general power moments. [SelfEvenDual](HarmonicMap/SixSphere/SelfEvenDual.lean) bounds the pairing with a continuous test for any affine correction. Identification of the optimal squared dual norm with the infimum is separate.
- [Defs/SelfZonal](HarmonicMap/Defs/SelfZonal.lean) uses the positive three-term recurrence in dimension six. [SelfZonalOrtho](HarmonicMap/SixSphere/SelfZonalOrtho.lean), [SelfZonalDense](HarmonicMap/SixSphere/SelfZonalDense.lean) and [SelfZonalParseval](HarmonicMap/SixSphere/SelfZonalParseval.lean) prove orthonormality, continuous approximation and Parseval in the height law. [SelfZonalByParts](HarmonicMap/SixSphere/SelfZonalByParts.lean) computes each derivative coefficient. [SelfZonalFirst](HarmonicMap/SixSphere/SelfZonalFirst.lean) proves the two convergent sums in (2D.4). [SelfZonalSecond](HarmonicMap/SixSphere/SelfZonalSecond.lean) proves (2D.5), indexing the first positive degree by zero. Both arguments use the mass difference between a profile and its product with height. The row formula and all five low-degree values are in [SelfZonalRow](HarmonicMap/SixSphere/SelfZonalRow.lean).
- [SelfZonalLow](HarmonicMap/SixSphere/SelfZonalLow.lean) identifies the projected energy Q in degrees zero and two. [SelfZonalER](HarmonicMap/SixSphere/SelfZonalER.lean) gives both (ER) sums and the odd formula with its height-orthogonality hypothesis. The even sums use degrees 2i+4 and 2i+6. The odd sum uses 2i+5.

An independent read-only review checked both moment formulas, the projection and radius estimate, the signed row, the two mass decompositions and the degree shifts. It found no mismatch. The assembled parity remainders were added after that pass. The recurrence defines the positive zonal modes directly on the height interval. A separate identification with round spherical-harmonic projections in every degree and the general Dirichlet/form closure arguments remain open. These are needed when passing beyond the scalar profiles covered here. The review is not a formal seal.

The eleven new definition probes covered `selfZonalC`, `selfZonal`, `selfZonalCoeff`, `selfZonalA`, `selfZonalD`, `selfZonalH`, `selfZonalLower`, `selfZonalM`, `selfZonalT`, `selfZonalU`, `selfZonalRow`. The 9,000-job build passed with only the three pre-existing warnings. All 1,462 axiom probes matched. The frozen signature sweep, definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **12,857** project constants in **1,247** modules with zero unsafe or partial skips. The traversal of **72,422** constants found only the three standard axioms.

### Retained spherical comparison · III.3A.1

[Source](main.tex#L11794). [Defs/SelfDE](HarmonicMap/Defs/SelfDE.lean) defines `selfDECost` (ℒ) and `selfDEHeight` (H₀'). The sequence, signed degree-two/four pairing and off-diagonal quadratic moment have the same normalization. [SelfDEScale](HarmonicMap/SixSphere/SelfDEScale.lean) proves the exact change of units for both series.

- [SelfDEOff](HarmonicMap/SixSphere/SelfDEOff.lean) separates the diagonal and off-diagonal moments in the same frame. The unscaled quadratic split contributes the factor 2/63. [SelfDEEMOff](HarmonicMap/SixSphere/SelfDEEMOff.lean) keeps the diagonal part in the bound on the weighted mean. [SelfDEEven](HarmonicMap/SixSphere/SelfDEEven.lean) retains the signed 2,4 pairing, the 4,6 and 6,8 losses, and the diagonal and adjacent sums starting at degree eight.
- [SelfDEJNine](HarmonicMap/SixSphere/SelfDEJNine.lean) assembles the sharpened mean, projection reserve and off-diagonal gain. [SelfDEThreeAOne](HarmonicMap/SixSphere/SelfDEThreeAOne.lean) gives (3A.1) in original mass units. [SelfDE](HarmonicMap/SixSphere/SelfDE.lean) combines the curve and parity expansion with the comparison in `self_de_budget` and `self_de`.
- [SelfDELower](HarmonicMap/SixSphere/SelfDELower.lean) proves ℒ ≥ .82 n₂ including zero quadratic mass. [SelfDEColumn](HarmonicMap/SixSphere/SelfDEColumn.lean) uses it in (FL4). [SelfDEMatched](HarmonicMap/SixSphere/SelfDEMatched.lean) starts with a stable nonconstant smooth self-link. Its second branch supplies a single quadratic splitting, (DE) and (FL4) for every frame satisfying the displacement bounds of (2B.3). The energy estimates from (G16) are independent of these bases.

An independent review of the assembled scalar remainders (ER), (DE), (3A.1), (FL4), their normalizations and the frame conditions found no discrepancy. This review gave no formal seal. Combining the frame consumers for the final contradiction, including the additional projection remainder in [the seventh-column test](main.tex#L13890), is still open.

The two new definition probes covered `selfDECost`, `selfDEHeight`. The 9,058-job build passed with only the three pre-existing warnings. All 1,495 axiom probes matched. The frozen signature sweep, definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **13,079** project constants in **1,278** modules with zero unsafe or partial skips. The traversal of **72,645** constants found only the three standard axioms.

### Rotation and cubic estimates · III.3A.2–3

[Source](main.tex#L11922). [Defs/SelfRE](HarmonicMap/Defs/SelfRE.lean) defines the diagonal multiplier, skew array and two fields. The first index of the skew array is the input index. The diagonal shift in Ξ₀ is retained in (3A.2).

- [SelfREIntegral](HarmonicMap/SixSphere/SelfREIntegral.lean) gives the integrated identity. [SelfRESeries](HarmonicMap/SixSphere/SelfRESeries.lean) and [SelfREOne](HarmonicMap/SixSphere/SelfREOne.lean) identify the signed adjacent pairings. [SelfRETwo](HarmonicMap/SixSphere/SelfRETwo.lean) combines them with (DE). The frame hypotheses and quadratic splitting are explicit.
- [SelfSNOne](HarmonicMap/SixSphere/SelfSNOne.lean) proves (SN1) with each individual column cost. [SelfRERadius](HarmonicMap/SixSphere/SelfRERadius.lean) retains the full strong radius squared, including at the poles.
- [SelfREWeak](HarmonicMap/SixSphere/SelfREWeak.lean) and [SelfREStrong](HarmonicMap/SixSphere/SelfREStrong.lean) give the projected cubics in (RE3). [SelfREMass](HarmonicMap/SixSphere/SelfREMass.lean) realizes all six centered rows and their exact total (RE13). [SelfREMatched](HarmonicMap/SixSphere/SelfREMatched.lean) gives the weak mass, the strong expansion and both numerical bounds on √v, using r = ‖S₀‖ in the normalization of [(SM)](main.tex#L9971). The total remainder estimate covers v = 0.

Independent review confirmed the signs, constants, projection conventions and frame premises. The integral and sharp radius factor identified in the first review were checked in the second. Two references to (SM) were corrected. No formal seal was issued. Round degree three and the angular moment formulas are proved separately. The angular slice identification and the consumer that assembles these results in the contradiction remain open.

The four new definition probes covered `selfREWeight`, `selfREArray`, `selfRESkew`, `selfREField`. The 9,136-job build passed with only the three pre-existing warnings. All 1,543 axiom probes matched. The frozen signature sweep, definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **13,395** project constants in **1,317** modules with zero unsafe or partial skips. The traversal of **72,966** constants found only the three standard axioms.

### Odd round degrees · III.3B

[Source](main.tex#L12139). [Defs/SelfOdd](HarmonicMap/Defs/SelfOdd.lean) records the target and reflection splits and the signed series. Indices begin at round degree three. [SelfOddApplied](HarmonicMap/SixSphere/SelfOddApplied.lean) applies the three estimates to the same source and target bases. The smooth-link, frame, energy, branch and quadratic splitting assumptions are explicit.

- [SelfOddThreeB](HarmonicMap/SixSphere/SelfOddThreeB.lean) identifies the odd contribution, splits its series and applies (RE4). [SelfREFive](HarmonicMap/SixSphere/SelfREFive.lean) keeps the improved projected bound. [SelfOddReflection](HarmonicMap/SixSphere/SelfOddReflection.lean) realizes the reflection as pullback.
- [SelfRESevenMatched](HarmonicMap/SixSphere/SelfRESevenMatched.lean) supplies (RE7), including the normalized zonal coefficient and the signed weak cost. [SelfOddWeakApplied](HarmonicMap/SixSphere/SelfOddWeakApplied.lean) applies it after (RE4).
- [SelfRESix](HarmonicMap/SixSphere/SelfRESix.lean), [SelfOddStrongComplete](HarmonicMap/SixSphere/SelfOddStrongComplete.lean) and [SelfRETwelveMatched](HarmonicMap/SixSphere/SelfRETwelveMatched.lean) give the shifted comparison for the remaining target. The smooth-link form uses the mass formula (RE13) and retains the norm of the degree-five projection onto the lowering kernel. [SelfOddAngularPrice](HarmonicMap/SixSphere/SelfOddAngularPrice.lean) proves that this controls the angular-one and angular-five terms, using Bessel's inequality and the cutoff for the orthogonal complement. [SelfOddProfiles](HarmonicMap/SixSphere/SelfOddProfiles.lean) gives the scalar (DE5) identities.

Independent review found no sign or coefficient error. The cubic source cost and the weak correction each occur once. Two descriptive comments were corrected. The angular terms still require assembly with the reflection parities, weak weights and radial coefficients. Keep the stronger cubic remainder before the relaxation for the [later estimate](main.tex#L13234). The [derivative application](main.tex#L16844) also needs the scaled (RE11) and the even estimates. No seal was issued.

The six new definition probes covered `selfWeakTarget`, `selfStrongTarget`, `selfRadialEven`, `selfRadialOdd`, `selfOddMass`, `selfOddCost`. The 9,318-job build passed with only the three pre-existing warnings. All 1,666 axiom probes matched. The frozen signature sweep, definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **14,258** project constants in **1,408** modules with zero unsafe or partial skips. The traversal of **73,837** constants found only the three standard axioms.

### Even tail and fourth projection · III.3C.1–2

[Source](main.tex#L12429). The same integration includes [SelfOddAngularRows](HarmonicMap/SixSphere/SelfOddAngularRows.lean), which sums the degree-five angular estimate of (RE12) over all seven target components in the common chart.

- [SelfREEight](HarmonicMap/SixSphere/SelfREEight.lean) retains `(1 - m)` times the full even energy starting at four, as well as `K n₄`. The proof uses 9.86 for 69/7, handles the initial pairs separately, and controls every finite remainder before passing to the limit.
- [SelfEvenPairing](HarmonicMap/SixSphere/SelfEvenPairing.lean) combines the scalar weights before completing the square. [SelfEvenProjectionBound](HarmonicMap/SixSphere/SelfEvenProjectionBound.lean) bounds the squared projection by 293 times the input mass. [SelfEvenThreeCOne](HarmonicMap/SixSphere/SelfEvenThreeCOne.lean) proves (3C.1) at the upper height endpoint while retaining the interaction with the mean. [SelfEvenApplied](HarmonicMap/SixSphere/SelfEvenApplied.lean) supplies the height interval on the stable-link branch.
- [Defs/SelfEven](HarmonicMap/Defs/SelfEven.lean) defines the normalized second moments. [SelfEvenMiddle](HarmonicMap/SixSphere/SelfEvenMiddle.lean) computes the quadratic projection entry by entry. The three-degree energy identity gives [SelfEvenFourth](HarmonicMap/SixSphere/SelfEvenFourth.lean), the exact scalar projection (3C.2) for an arbitrary trace-free diagonal multiplier.

Independent review confirmed the signs, indices, normalization and constants. The off-diagonal formula in the common target frame and the specialization to the rows of the link need the same splitting as `self_odd_applied`. The upper bound in `self_even_weight` assumes the actual spread. It does not cover the artificial endpoint m = .243. Use separate scalar bounds if that endpoint is needed. The mixed angular estimate (RE9), the other two angular degrees (RE10), and assembly with the odd comparison remain open. No seal was issued.

The new definition probe covered `selfEvenEntry`. The 9,374-job build passed with only the three pre-existing warnings. All 1,709 axiom probes matched. The frozen signature sweep, definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **14,487** project constants in **1,436** modules with zero unsafe or partial skips. The traversal of **74,070** constants found only the three standard axioms.

### The angular-linear block · III.3C.3

[Source](main.tex#L12527). [SelfEvenMatched](HarmonicMap/SixSphere/SelfEvenMatched.lean) uses the shared quadratic split from the odd comparison. It rewrites the full weight, off-diagonal weight and diagonal scalar integral using the same normalized matrix. The mean interaction stays separate. [Defs/SelfEvenForm](HarmonicMap/Defs/SelfEvenForm.lean) collects the degree-two contribution at the height endpoint.

- [SelfEvenSkewBound](HarmonicMap/SixSphere/SelfEvenSkewBound.lean) bounds the squared raising norm by `84 v / 143` per squared input norm. The summed mixed pairing reverses sign between degrees four and two by [SelfEvenSkewCancel](HarmonicMap/SixSphere/SelfEvenSkewCancel.lean). [SelfEvenSkewCost](HarmonicMap/SixSphere/SelfEvenSkewCost.lean) includes the factor two and the coefficient of the skew field in the `430 v` bound.
- [SelfEvenNineScalar](HarmonicMap/SixSphere/SelfEvenNineScalar.lean) proves the column coefficient uniformly on the parameter interval. This avoids evaluating a spread bound at an artificial endpoint. [SelfRENine](HarmonicMap/SixSphere/SelfRENine.lean) sums the normalized columns and seven target rows.
- [SelfEvenRadialNine](HarmonicMap/SixSphere/SelfEvenRadialNine.lean) isolates the angular-linear component by reflection, including additivity of the base and fourth projection and a vanishing pairing with the mean. [SelfEvenNineApplied](HarmonicMap/SixSphere/SelfEvenNineApplied.lean) applies this to the projected smooth link. [SelfG18OddMass](HarmonicMap/SixSphere/SelfG18OddMass.lean) gives the six mixed coordinate products with the same normalization.

Independent review first confirmed the row estimates and highlighted the need to separate the reflection-odd input. A second review found the assembly resolved, with the full form on the reflection-even input retained. The latter still requires (RE10) in both target blocks before (RE11). No seal was issued.

The new definition probe covered `selfEvenBase`, `selfEvenForm`. The 9,444-job build passed with only the three pre-existing warnings. All 1,756 axiom probes matched. The frozen signature sweep, definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **14,799** project constants in **1,471** modules with zero unsafe or partial skips. The traversal of **74,384** constants found only the three standard axioms.

### The two moment costs and the spherical comparison · III.3C.4–5

[Source](main.tex#L12599). The closure of [SelfREEleven](HarmonicMap/SixSphere/SelfREEleven.lean) proves the signed comparison with the stronger projected odd costs. One smooth link supplies the common quadratic split. The reflection and cubic basis are chosen before the two scale parameters. The mean is measured in the same target frame as the odd comparison.

- [SelfEvenTenForm](HarmonicMap/SixSphere/SelfEvenTenForm.lean) combines the scalar, commutator and skew bounds for the reflection-even quadratic. The linear and quadratic bounds hold throughout the range of the spread. The commutator pairing has the opposite sign to the convention for I in the manuscript. The mixed estimate uses 0.46 uniformly, which still gives the required 12.4.
- [SelfEvenMoment](HarmonicMap/SixSphere/SelfEvenMoment.lean) recovers the mean and normalized zonal entry directly from the link. [SelfEvenMeanBound](HarmonicMap/SixSphere/SelfEvenMeanBound.lean) gives the signed pairing and zonal mass. [SelfRETen](HarmonicMap/SixSphere/SelfRETen.lean) proves (RE10) for either block. [SelfEvenTenApplied](HarmonicMap/SixSphere/SelfEvenTenApplied.lean) retains the (RE9) term and both target costs.
- [SelfEvenElevenApplied](HarmonicMap/SixSphere/SelfEvenElevenApplied.lean) completes the two squares after splitting the mean mass once. [SelfREElevenCollect](HarmonicMap/SixSphere/SelfREElevenCollect.lean) handles signs and scaling. [SelfREEleven](HarmonicMap/SixSphere/SelfREEleven.lean) uses the same reflection as [SelfOddApplied](HarmonicMap/SixSphere/SelfOddApplied.lean) and retains the linear term in the shifted cubic.

Independent review confirmed the normalization, the two prices, the positive denominators, both scale factors, the sign of the two penalties and the single subtraction of 0.0165 t l. The unrelaxed result holds for every positive scale a. To pass to the paper's angular costs use the projection identities, the shift coefficients and 10σ/t ≤ 6(1−m). Retain the extra cubic remainder needed in [III.3D](main.tex#L13234). Combining with (2B.3) and closing the nonisometric branch remain open. No seal was issued.

The new definition probe covered `selfEvenPrice`, `selfEvenScalar`, `selfEvenAxis`, `selfEvenCore`, `selfEvenDiagSq`, `selfEvenOffSq`, `selfEvenComm`, `selfEvenTraceRow`, `selfStrongMoment`, `selfWeakMoment`, `selfEvenAngularMass`, `selfRETenCost`, `selfREPenalty`. The 9,582-job build passed with only the three pre-existing warnings. All 1,857 axiom probes matched. The frozen signature sweep, definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **15,320** project constants in **1,540** modules with zero unsafe or partial skips. The traversal of **74,906** constants found only the three standard axioms.

### The cubic term · III.3D

[Source](main.tex#L12894). [SelfFIThree](HarmonicMap/SixSphere/SelfFIThree.lean) proves all three estimates of (FI3) in the strong coordinates of the link and retains (RE14). The trace-free norm and direction error are stated as sums of squares. [SelfRESpreadCenter](HarmonicMap/SixSphere/SelfRESpreadCenter.lean) and [SelfREProduct](HarmonicMap/SixSphere/SelfREProduct.lean) expose the centered identities and mixed fourth moment previously private to the proofs of (RE14) and ε.

- [SelfFITrace](HarmonicMap/SixSphere/SelfFITrace.lean) uses the first and second weighted moments in the same six amplitudes. [SelfFINorm](HarmonicMap/SixSphere/SelfFINorm.lean) retains the signed cubic moment. [SelfFIAlignment](HarmonicMap/SixSphere/SelfFIAlignment.lean) gives 8.4 < k < 9 and an error at most 0.44 p². The estimates also hold at zero spread.
- [SelfFIFour](HarmonicMap/SixSphere/SelfFIFour.lean) combines the norm bound with the signed numerator using the same constants as [SelfREEleven](HarmonicMap/SixSphere/SelfREEleven.lean). [SelfFITwentySix](HarmonicMap/SixSphere/SelfFITwentySix.lean) scales this by a/(1−m) for 0 ≤ w ≤ 0.025 and allows both choices at a common endpoint.
- [SelfFIBernstein](HarmonicMap/SixSphere/SelfFIBernstein.lean) proves the quartic test in m. The low, middle and high intervals use 165 exact degree-ten coefficients in p. Each certificate subtracts the stated margin before proving nonnegativity by ring identities with integer coefficients.

Independent source review found the signed coefficients, normalization and endpoint coverage consistent. Recomputing the coefficients gave minimum values above 0.008825, 0.000889 and 0.000889 respectively. The later applications still require the matrix norm and pairing identifications, weight selection and the link to the other terms of the comparison. No seal was issued.

The 9,654-job build passed with only the three pre-existing warnings. All 1,903 axiom probes matched. The frozen signature sweep, definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **15,390** project constants in **1,576** modules with zero unsafe or partial skips. The traversal of **74,976** constants found only the three standard axioms.

### Parity and normalization · III.3E.1–2

[Source](main.tex#L13081). [SelfMomentOne](HarmonicMap/SixSphere/SelfMomentOne.lean) proves (M.1) as a convergent series, one adjacent pair for each lower index. The skew multiplier uses the eigenvalue difference, the scalar multiplier uses the sum, and reversing the pair preserves the total. Each term acquires the same factor β when the even input is contracted.

- [SelfMomentTwoApplied](HarmonicMap/SixSphere/SelfMomentTwoApplied.lean) proves (M.2) for a smooth stable link on the given singular frame, with a common quadratic split and reflection. It retains the 6.72 mixed cost, 17.5 + 6m on degree four, .757 times the higher even energy, and the two target reserves 2Q² + .038|b|². [SelfMomentTwoTail](HarmonicMap/SixSphere/SelfMomentTwoTail.lean) charges the projection at K(H)/θ before taking the height endpoint. [SelfMomentTwoRow](HarmonicMap/SixSphere/SelfMomentTwoRow.lean) uses the coordinate estimate for the trace-free spread to give the same uncharged constants.
- [SelfMomentTwoSigned](HarmonicMap/SixSphere/SelfMomentTwoSigned.lean) identifies the core, its norm, and the signed mean interaction. [SelfMomentWeak](HarmonicMap/SixSphere/SelfMomentWeak.lean) gives the exact weak diagonal interaction. [SelfMomentNormalized](HarmonicMap/SixSphere/SelfMomentNormalized.lean) uses (G19) and (VS) in the original frame to prove the normalized strong budget, m < .232, p² ≤ 17m² and D_* > 10 for g ≥ 5/3.
- Independent source and consumer review confirmed the coefficients, signs and the equality case at g = 5/3. The skew array uses input and output indices in that order. The factor −2 therefore gives +224/9, and the zonal term is −23/14. The proof records the part of (G19) used in (M.3). Combining (M.1) with the centered comparison, identifying the actual block pairings and excluding g ≥ 5/3 remain open. No seal was issued.

New definition probes cover `selfMomentEdge`, `selfMomentForm`, `selfMomentCost` and `selfMomentTail`.

The 9,714-job build passed with only the three pre-existing warnings. All 1,940 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **15,628** project constants in **1,606** modules with zero unsafe or partial skips. The traversal of **75,214** constants found only the three standard axioms.

### Cubic centering and leading pairings · III.3E.3–4

[Source](main.tex#L13223). The 46 theorem names and their modules are in the ledger under SelfMomentCentered, Comparison, Four, Five, Six, PairSeries and Seven. The two new definition probes are `selfMomentLift` and `selfMomentPair` in [Defs/SelfMomentPair](HarmonicMap/Defs/SelfMomentPair.lean).

- [SelfMomentFour](HarmonicMap/SixSphere/SelfMomentFour.lean) retains the two completed squares with coefficients 11.68 and D_* using the same quadratic split and reflection as (M.2). [SelfMomentFive](HarmonicMap/SixSphere/SelfMomentFive.lean) bounds the resulting constant using (FI4) at 1/46.72. [SelfMomentSix](HarmonicMap/SixSphere/SelfMomentSix.lean) proves the diagonal translation, Frobenius and coordinate bounds, slope and squared error, and source bound. At zero spread the source norm vanishes by its squared norm identity.
- [SelfMomentCentered](HarmonicMap/SixSphere/SelfMomentCentered.lean) gives witnesses for (M.4) with the properties needed later, including the full residual mass. The explicit identification of F and formulas for o and B are in Four and Six. The coefficients are 10 on the strong residual, 6(1−m) on the weak cubic, 18.8 at degree five and .60 times the energy at odd degrees from seven on. [SelfMomentComparison](HarmonicMap/SixSphere/SelfMomentComparison.lean) supplies its 23 derived inputs from the same (G19) branch for the smooth stable nonconstant link. Assuming g ≥ 5/3 in that branch yields the rescaled parity identity for all strong directions and the centered bound for every contraction, including γ = β.
- [SelfMomentSevenApplied](HarmonicMap/SixSphere/SelfMomentSevenApplied.lean) takes the strong zonal quadratic from the same G as the signed cost. The degree pairs (0,1), (2,1), (2,3) have gaps −6, 8, −10 and scalar coefficients −7, 0, 9. The degree-one part of the lifted zonal coordinate has coefficient −1/12. Orthogonality of F to the normalized cubic profiles eliminates its contribution. [SelfMomentSevenScaled](HarmonicMap/SixSphere/SelfMomentSevenScaled.lean) transfers normalization to coordinates and proves the direction bounds.
- Independent review closed the common-frame and zonal-input findings after checking the new callers, including the single β on the even input and the 21/8 zonal amplitude. To continue, combine β² times the unscaled cost with (M.7), take γ = β and separate the other edges from the parity series. The contradiction to g ≥ 5/3 is open. No formal seal was issued.

The 9,796-job build passed with only the three pre-existing warnings. All 1,988 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **15,907** project constants in **1,647** modules with zero unsafe or partial skips. The traversal of **75,495** constants found only the three standard axioms.

### Leading lower bound and adjacent-degree estimates · III.3E.4–5

[Source](main.tex#L13341). All 38 new theorem names are in the ledger under SelfMomentEight and SelfMomentNine. The new multiplier `selfMomentAction` is in [Defs/SelfMomentAction](HarmonicMap/Defs/SelfMomentAction.lean).

- [SelfMomentEightScaled](HarmonicMap/SixSphere/SelfMomentEightScaled.lean) proves (M.8) for the exact β²-scaled polynomial from (M.7). It bounds the aligned error after substituting B = k′M + E′. The final mean square uses the reverse triangle inequality.
- [SelfMomentNine](HarmonicMap/SixSphere/SelfMomentNine.lean) proves (M.9) for adjacent harmonic arrays in either order. The skew term stays together with 8t before taking norms. The other multiplier uses the sharp half-coordinate bound, including at zero by homogeneity. [SelfMomentNineDirections](HarmonicMap/SixSphere/SelfMomentNineDirections.lean) uses the triangle inequality before the four low-degree bounds.
- [SelfMomentNineFour](HarmonicMap/SixSphere/SelfMomentNineFour.lean) takes a smooth harmonic link, orthonormal frames and normalized directions. It derives the signed series from (M.1) and summability from Parseval. The even masses are multiplied by β² and the odd ones left unchanged. The four terms with coefficient −β have (gap, scalar) pairs (−6, −7), (8, 0), (−10, 9), (12, 20). The lower bound is (16.1 + 6m)β²n₄.
- Independent review confirmed the sharp factor X/4, degree-six reserve, both weak couplings and the parity argument after checking the callers. Four section references were corrected. The first review verified NineFour alone and missed the sign needed for the next cost calculation. The calculation exposed that subtracting the low terms on the cost side requires **adding** them on the upper-bound side in NineFour. [SelfMomentPairReverse](HarmonicMap/SixSphere/SelfMomentPairReverse.lean) derives this other direction by negating both input vectors. It builds locally, together with PairTail and PairCollect, and the reviewer confirmed the corrected application. These three modules are outside the replay for this checkpoint. At this checkpoint the weak scalar estimates and strong even-angular square completion are proved separately. The low pairings still need to be split and the charges applied to the same reflected rows in the centered branch. No seal was issued.

The 9,860-job build passed with only the three pre-existing warnings. All 2,027 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **16,091** project constants in **1,679** modules with zero unsafe or partial skips. The traversal of **75,679** constants found only the three standard axioms.

### Weak block and cubic and fourth sources · III.3E.5–6

[SelfMomentPairRetain](HarmonicMap/SixSphere/SelfMomentPairRetain.lean) uses the negative sign of the subtracted identity for all four low pairs. It pays at most .023 times the last squared singular value, keeps the full strong quadratic cost, and bounds the strong cubic and fourth in the same reflection-even frame. [SelfMomentElevenCubic](HarmonicMap/SixSphere/SelfMomentElevenCubic.lean) and [SelfMomentElevenFourth](HarmonicMap/SixSphere/SelfMomentElevenFourth.lean) supply the .367 and .268 + 8.21m√(.264² + h²) bounds in [(M.11)](main.tex#L13443). The latter uses the projected zonal component and the complementary angular variance.

Independent reviews found no mismatches in the retained signs or the two source estimates. The cubic estimate contains the outer β and takes the unscaled zonal source. The fourth estimate takes the scaled b and raw fourth projection, and its caller multiplies once by β. Keep the centered cubic membership, profiles and orthogonality in that caller. The remaining quadratic source, (M.10) assembly and revised scalar argument are outside this integration. The [ledger](#consolidated-axiom-probe-ledger) names each checked declaration in the 37 added modules.

The 9,934-job build passed with only the three pre-existing warnings. All 2,070 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **16,366** project constants in **1,716** modules with zero unsafe or partial skips. The traversal of **75,954** constants found only the three standard axioms.

### Strict strong moment bound · III.3E.6–7

[SelfMomentElevenQuadratic](HarmonicMap/SixSphere/SelfMomentElevenQuadratic.lean) combines the projected mean and first harmonic before taking norms. [SelfMomentTenLink](HarmonicMap/SixSphere/SelfMomentTenLink.lean) uses the same strong projection and centered cubic as the retained upper estimate. [SelfMomentTwelve](HarmonicMap/SixSphere/SelfMomentTwelve.lean) and [SelfMomentThirteenLeading](HarmonicMap/SixSphere/SelfMomentThirteenLeading.lean) prove the simplified scalar argument of [III.3E.7](main.tex#L13564). [SelfMomentExclude](HarmonicMap/SixSphere/SelfMomentExclude.lean) compares (M.13) with (M.5) using the bound on the final squared singular value. [SelfMomentGlobal](HarmonicMap/SixSphere/SelfMomentGlobal.lean) gives the strict inequality g < 5/3 together with all the (G19) data in the same frame. See the [ledger](#consolidated-axiom-probe-ledger) for all 38 additional theorems in 36 modules.

An independent review flagged that the earlier comparison interface gave only .938 as the lower bound for the first mass. [SelfMomentBound](HarmonicMap/SixSphere/SelfMomentBound.lean) derives 1/1.044 directly from (G19) in that branch. The follow-up review confirmed the resulting interface, the signed pairings, the two scaling powers and the use of the weak charge. It also caught a cross-reference to (M.6) where the upper estimate is (M.5). The comment is corrected.

The 10,006-job build passed with only the three pre-existing warnings. All 2,108 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **16,561** project constants in **1,752** modules with zero unsafe or partial skips. The traversal of **76,149** constants found only the three standard axioms.

### Weak radial estimate · III.4A.1–3

[SelfWRPotential](HarmonicMap/SixSphere/SelfWRPotential.lean) proves (4A.1). [SelfWREvenForm](HarmonicMap/SixSphere/SelfWREvenForm.lean) reserves 28.9 times the squared remainder and .7015 times the squared second moment in the same elimination. [SelfWROddForm](HarmonicMap/SixSphere/SelfWROddForm.lean) keeps the full interval of parameters. [SelfWRWeight](HarmonicMap/SixSphere/SelfWRWeight.lean) proves the shifted weight estimate by the moment recurrence. [SelfWRBound](HarmonicMap/SixSphere/SelfWRBound.lean) combines both parities with the linear term. [SelfWRApplied](HarmonicMap/SixSphere/SelfWRApplied.lean#L30) obtains the estimate on the actual angular average in the matched frame. The [ledger](#consolidated-axiom-probe-ledger) lists all 43 additional theorems in 36 modules.

Independent review confirmed the revised elimination and its subsequent use in III.4B.1, the direct moment calculation and the Lean estimate with its mixed sign. A further review checked the endpoint continuity, interior derivative and all three moments in the same frame. These reviews cover (WR). The conformal term and its interactions in (GP2) require the rest of III.4A.

The 10,088-job build passed with only the three pre-existing warnings. All 2,172 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **17,032** project constants in **1,793** modules with zero unsafe or partial skips. The traversal of **76,644** constants found only the three standard axioms.

### Conformal and trace terms · III.4A.4–6

[SelfWHIdentity](HarmonicMap/SixSphere/SelfWHIdentity.lean) and [SelfWHRound](HarmonicMap/SixSphere/SelfWHRound.lean) cover the conformal identity and the normalized height projections. [SelfGPCost](HarmonicMap/SixSphere/SelfGPCost.lean) and [SelfGPRadial](HarmonicMap/SixSphere/SelfGPRadial.lean) give [the combined estimate (GP2)](HarmonicMap/SixSphere/SelfGPTwo.lean#L36). [SelfGPMatched](HarmonicMap/SixSphere/SelfGPMatched.lean#L125) recovers both (FL4) and the width conditions in the singular frame used for (G19). [SelfGPAllocation](HarmonicMap/SixSphere/SelfGPAllocation.lean#L39) extracts the odd term from (RE7) in the form of (RE11) and keeps the zonal and transverse remainders. All 58 new theorem names in the 55 additional modules are listed in the [ledger](#consolidated-axiom-probe-ledger).

Independent review checked the projected identity, the shared parameter in the radial estimate, the sign of the fourth projection, the (G19) inputs, and the cubic, reflection and summability data from (RE11). No outstanding mismatch was found. The estimate and the allocation will still need to be used together in the final comparison.

The 10,198-job build passed with only the three pre-existing warnings. All 2,230 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **17,674** project constants in **1,848** modules with zero unsafe or partial skips. The traversal of **77,303** constants found only the three standard axioms.

### Even weak rotation · III.4B.1–3

[SelfWRSixPoint](HarmonicMap/SixSphere/SelfWRSixPoint.lean#L67), [SelfWRSixNorm](HarmonicMap/SixSphere/SelfWRSixNorm.lean#L29) and [SelfWRSixWeighted](HarmonicMap/SixSphere/SelfWRSixWeighted.lean) prove the three bounds in (WR6). The projected estimate uses the two endpoint sextics and the weighted estimate uses the low quartic from [the revised proof](main.tex#L14255). The coefficients were generated using exact fractions and verified in Lean by ring identities. [SelfWRFive](HarmonicMap/SixSphere/SelfWRFive.lean#L28) proves (WR5) for the two low moments computed from the input, including when both vanish. [SelfWRFiveApplied](HarmonicMap/SixSphere/SelfWRFiveApplied.lean#L31) identifies the moments of the smooth link and uses the same centered even trace as in (GP2). The [ledger](#consolidated-axiom-probe-ledger) lists the 44 new theorems in 31 modules.

Independent review checked the two moment projections, all endpoint coefficients, the twelve Bernstein rows, the two uses of the weighted mean, the signs in (AE) and the zero-budget case. The reviewer identified an inaccurate reference to a derivative in a comment. It now describes the centered even trace. The proof of the projected norm for the entire parameter interval applies the universal pairing bound to its own orthogonal remainder.

The 10,262-job build passed with only the three pre-existing warnings. All 2,282 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. The local replay driver now checks the same 745 explicit names in smaller batches after the earlier single function hit its elaboration limit. Kernel replay accepted **17,981** project constants in **1,880** modules with zero unsafe or partial skips. The traversal of **77,610** constants found only the three standard axioms.

### III.4B.4–6 · Odd weak interaction and the combined estimate · 2026-12-29 UTC

[SelfWRFourBlock](HarmonicMap/SixSphere/SelfWRFourBlock.lean) proves (W4b) using the revised two-interval Bernstein estimate. [SelfWRFourProjected](HarmonicMap/SixSphere/SelfWRFourProjected.lean) controls the six linear terms of (4B.2), including the two height projections and the low polynomial terms of (4B.3). [SelfWRFourBound](HarmonicMap/SixSphere/SelfWRFourBound.lean) integrates the pointwise inequality. [SelfWRFourApplied](HarmonicMap/SixSphere/SelfWRFourApplied.lean#L31) proves (WR4) on the actual smooth link with the stronger of two bounds for its weak quadratic.

The ten `_with_charge` theorems retain the weak quadratic Q from (4A.3) through (GP2). The original statements are the other specialization. [SelfWRFourMatched](HarmonicMap/SixSphere/SelfWRFourMatched.lean#L52) combines Q with the upper bound min(88 v², 70 v² − Q) on the odd cost, yielding [the combined coefficient 70](main.tex#L14531). The argument never divides by R or assumes Q is nonnegative. The [ledger](#consolidated-axiom-probe-ledger) lists all exports. This integration added 29 theorems in 24 new modules, ten strengthened variants in existing modules and six definitions.

Two independent review passes checked the projection identities, coefficient bounds, smooth profiles and the matched branch. The first caught the strict zero-trace edge case in the manuscript and the need for Q in (GP2). Both were resolved. The second confirmed that all inputs are available on the same branch of [SelfMomentGlobal](HarmonicMap/SixSphere/SelfMomentGlobal.lean#L25). For III.4C the trace residual Δ still needs to be identified with the angular displacement pairing and split into weak and strong components.

The 10,314-job build passed with only the three pre-existing warnings. All 2,327 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **18,193** project constants in **1,906** modules with zero unsafe or partial skips. The traversal of **77,822** constants found only the three standard axioms.

### III.4C.1 · Displacement and angular multiplier · 2026-12-29 UTC

[SelfGPTrace](HarmonicMap/SixSphere/SelfGPTrace.lean#L95) now exports the weighted radius moment used in the cap estimate. [SelfXYCylinder](HarmonicMap/SixSphere/SelfXYCylinder.lean#L30) proves both the identity and the strict estimate in [(4C.1)](main.tex#L14595) for the actual cylinder. Its hypotheses on ε and the energy excess follow from [SelfMomentGlobal](HarmonicMap/SixSphere/SelfMomentGlobal.lean#L40) and the bound on first harmonic mass.

[SelfXYTwo](HarmonicMap/SixSphere/SelfXYTwo.lean#L49) proves [(XY2)](main.tex#L14603) by weighted Cauchy and orthogonality of the raising and lowering contractions. [SelfXYTwoFirst](HarmonicMap/SixSphere/SelfXYTwoFirst.lean#L33) isolates the angular mean estimate via the first projection. This gives the factor 5/432 directly. [SelfXYTwoScaled](HarmonicMap/SixSphere/SelfXYTwoScaled.lean#L25) allows a general strong direction, including zero. Independent review confirmed the estimates, constants and availability of the smooth input. The [ledger](#consolidated-axiom-probe-ledger) records 29 theorems in 24 added proof modules and `self_gp_trace_weighted`. There are five new weight definitions. The application to the actual bracket in (XY1) remains separate.

The 10,364-job build passed with only the three pre-existing warnings. All 2,362 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three.  Kernel replay accepted **18,454** project constants in **1,931** modules with zero unsafe or partial skips. The traversal of **78,090** constants found only the three standard axioms.

### III.4C.1–2 · The last term of (XY) and the displacement pairing · 2026-12-29 UTC

[SelfXYOne](HarmonicMap/SixSphere/SelfXYOne.lean#L31) proves (XY1) by estimating the two parity columns, separating the angular mean and completing the square. [SelfXYOneMatched](HarmonicMap/SixSphere/SelfXYOneMatched.lean#L33) takes the bounds on energy and ε from (G19), allows a zero direction and uses the centered angular mass of (4B.4). It includes the factor 2 · 0.10 in the integrand. Independent review checked the constants, variance conversion and use of the frame.

[SelfDeltaSplit](HarmonicMap/SixSphere/SelfDeltaSplit.lean#L29) and [SelfDeltaApplied](HarmonicMap/SixSphere/SelfDeltaApplied.lean#L32) give the signed displacement term at each height as a strong trace-free pairing plus the sum over positive weak angular degrees. Review confirmed the antipodal sign, cancellation of the trace and validity at both poles. Combining the weighted height integrals and treating the other angular terms of [(4C.2)–(4C.5)](main.tex#L14687) remain separate. The [ledger](#consolidated-axiom-probe-ledger) adds 47 theorems in 40 proof files plus [self_wr_dual](HarmonicMap/SixSphere/SelfWRFourDual.lean#L21), the existing quadratic bound now exported for reuse in (AW2).

The 10,444-job build passed with only the three pre-existing warnings. All 2,410 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three.  Kernel replay accepted **18,931** project constants in **1,971** modules with zero unsafe or partial skips. The traversal of **78,578** constants found only the three standard axioms.

### III.4C.2–4 · Rotation, angular degree two and (XY3a) · 2026-12-29 UTC

[SelfDeltaWeighted](HarmonicMap/SixSphere/SelfDeltaWeighted.lean#L33) proves the positive shift from B to C in [(4C.2)](main.tex#L14687) on the smooth link. The difference of opposite angular variances divided by four is exactly the weak part of the displacement. This gives a continuous representative for the weighted integral.

[SelfAWTwoLink](HarmonicMap/SixSphere/SelfAWTwoLink.lean#L35) proves the degree-two bound of [(AW2)–(4C.7)](main.tex#L14740) using the actual projected profiles. [SelfAWTwoAxis](HarmonicMap/SixSphere/SelfAWTwoAxis.lean), [SelfAWTwoLinear](HarmonicMap/SixSphere/SelfAWTwoLinear.lean), [SelfAWTwoCubic](HarmonicMap/SixSphere/SelfAWTwoCubic.lean) and [SelfAWTwoMatrix](HarmonicMap/SixSphere/SelfAWTwoMatrix.lean) identify the normalized angular coordinates and the centered matrix norm, including zero spread. The two integrated radial sources satisfy (4C.6) by [SelfAWTwoApplied](HarmonicMap/SixSphere/SelfAWTwoApplied.lean).

[SelfXYThreeMatched](HarmonicMap/SixSphere/SelfXYThreeMatched.lean#L37) gives all five lines of [(XY3a)](main.tex#L14838) retaining those two squared sources. [SelfAWTwoMatched](HarmonicMap/SixSphere/SelfAWTwoMatched.lean#L39) combines the bounds, cancels both sources and leaves the strong signed pairing and shifted weak rotation. Independent review checked the factors on both contracted projections, the height parities, constants, signs and availability of the smooth hypotheses in the same frame. The full decomposition from the original trial into (4C.2)–(4C.5) is still open.

The [ledger](#consolidated-axiom-probe-ledger) adds 39 theorems in 34 proof files plus [self_wr_four_budget](HarmonicMap/SixSphere/SelfWRFourMatched.lean#L39), now exported for reuse. The two definitions in [Defs/SelfAW](HarmonicMap/Defs/SelfAW.lean) give the mixed coefficients as functions of the rotation eigenvalue.

The 10,518-job build passed with only the three pre-existing warnings. All 2,452 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three.  Kernel replay accepted **19,259** project constants in **2,006** modules with zero unsafe or partial skips. The traversal of **78,919** constants found only the three standard axioms.

### III.4C.2 · Positive angular degrees · 2026-12-29 UTC

[SelfAWDiagonalRadial](HarmonicMap/SixSphere/SelfAWDiagonalRadial.lean#L39) proves [(4C.2)](main.tex#L14687) as a sum of signed-height integrals. [SelfAWDiagonalMatched](HarmonicMap/SixSphere/SelfAWDiagonalMatched.lean#L41) first computes the integral of the series. Independent review identified the need to exchange the two operations. [SelfAWDiagonalParity](HarmonicMap/SixSphere/SelfAWDiagonalParity.lean) writes each parity product as one quarter of the difference of opposite masses. The correction N from [SelfAWDiagonalBound](HarmonicMap/SixSphere/SelfAWDiagonalBound.lean) has an integrable sum by [SelfAWDiagonalMass](HarmonicMap/SixSphere/SelfAWDiagonalMass.lean). The series of T + 2N dominates the absolute values, so [SelfAWDiagonalExchange](HarmonicMap/SixSphere/SelfAWDiagonalExchange.lean) proves individual integrability and the interchange. The reviewer confirmed this closes the gap.

[SelfAWThreeLink](HarmonicMap/SixSphere/SelfAWThreeLink.lean#L68) gives the spread term of (4C.3), including zero spread. [SelfAWThreeMatched](HarmonicMap/SixSphere/SelfAWThreeMatched.lean#L31) sums the weak adjacent products with the prescribed J of (2B.2), starting at degree zero with no radial multiplier. [SelfAWFourMatched](HarmonicMap/SixSphere/SelfAWFourMatched.lean#L40) proves (4C.4) with both rotation factors and the series inside the integral. [SelfAWFourParity](HarmonicMap/SixSphere/SelfAWFourParity.lean#L31) separates the angular mean by height parity. [SelfAWTwoExtraction](HarmonicMap/SixSphere/SelfAWTwoExtraction.lean#L30) isolates the degree-two term and the pairing with the weak mean, leaving degree one and the tail from degree three. [SelfAWFiveMatched](HarmonicMap/SixSphere/SelfAWFiveMatched.lean#L32) splits (XY) into the weak mean, both terms of (4C.5), and the (XY1) error.

The [ledger](#consolidated-axiom-probe-ledger) adds 50 theorems in 43 proof files plus [self_jc_angular_energy](HarmonicMap/SixSphere/SelfJCAngular.lean#L66), extracted from the earlier proof of the angular gap. Reviews checked signs, indices, normalization and coverage of the poles. The combined bound from all four original trial terms and the integrated use of the degree-two extraction still require assembly.

The 10,604-job build passed with only the three pre-existing warnings. All 2,503 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **19,927** project constants in **2,049** modules with zero unsafe or partial skips. The traversal of **79,596** constants found only the three standard axioms.

### III.4D.1–4 · The even tail and the interaction costs · 2026-12-29 UTC

[SelfXOFourTwo](HarmonicMap/SixSphere/SelfXOFourTwo.lean#L29) proves [(4D.2)](main.tex#L15025) for the actual six-coordinate average. [SelfXOAtZero](HarmonicMap/SixSphere/SelfXOAtZero.lean) specializes (RE11) with weight one and zero strong penalty. [SelfXOFourTwoEnergy](HarmonicMap/SixSphere/SelfXOFourTwoEnergy.lean#L29) uses (FI3) and (FI26) on the same cubic matrix to bound the entire even tail. [SelfXORemainder](HarmonicMap/SixSphere/SelfXORemainder.lean) removes the first two even modes and compares the six radial sums to the full mass. This use leaves the positive terms in the main comparison available.

[SelfXOBudget](HarmonicMap/SixSphere/SelfXOBudget.lean) and [SelfXOOdd](HarmonicMap/SixSphere/SelfXOOdd.lean#L25) give the coefficient gap and [(4D.3)](main.tex#L15077). [SelfXOWeak](HarmonicMap/SixSphere/SelfXOWeak.lean#L33) proves the two-row estimate, including the case of zero weak budget. [SelfXOProductBound](HarmonicMap/SixSphere/SelfXOProductBound.lean#L30) retains the signed projection and controls the weighted residual via [SelfXOQuartic](HarmonicMap/SixSphere/SelfXOQuartic.lean). [SelfXOLow](HarmonicMap/SixSphere/SelfXOLow.lean#L26) estimates (4D.1), spending 8 and 6 units of the weak moment separately. Independent review confirmed the normalization of the cubic. [SelfXOOddLinear](HarmonicMap/SixSphere/SelfXOOddLinear.lean) supplies the vanishing first moment used in [SelfXOCubicMoment](HarmonicMap/SixSphere/SelfXOCubicMoment.lean) before taking the squared norm.

The [ledger](#consolidated-axiom-probe-ledger) adds 52 public results in 43 proof files and [the odd coefficient profile](HarmonicMap/Defs/SelfXO.lean). The integral assembly of (XO), its matched application and the combined Chapter 4 bound remain open at this checkpoint.

The 10,692-job build passed with only the three pre-existing warnings. All 2,556 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **20,288** project constants in **2,093** modules with zero unsafe or partial skips. The traversal of **79,961** constants found only the three standard axioms.

### III.4D–4E.1 · Matched averages and angular coefficients · 2026-12-29 UTC

[SelfXOMatched](HarmonicMap/SixSphere/SelfXOMatched.lean#L37) applies [(XO)](main.tex#L14926) and (4D.3) to the actual spherical averages. [SelfXOProfiles](HarmonicMap/SixSphere/SelfXOProfiles.lean) combines the parity split, signed pairings, weak budget and the bound for the strong even remainder. The matched proof uses the same last-axis coefficient in (MB3) and the linear pairing.

[SelfWJLink](HarmonicMap/SixSphere/SelfWJLink.lean#L30) estimates the angular gradient, potential and centered multiplier together at an interior height. [SelfWJSlice](HarmonicMap/SixSphere/SelfWJSlice.lean#L63) restores the unnormalized coefficient of (AX5), including the zero-spread case. The proof retains degrees one through three and sums the tail from four by Parseval. [SelfWJOddLink](HarmonicMap/SixSphere/SelfWJOddLink.lean#L49) integrates the gain of 36 on the odd part of degree two. Its proof applies the kinetic tangent and the equatorial gap to each component of an orthonormal basis.

[SelfWJExpansion](HarmonicMap/SixSphere/SelfWJExpansion.lean) expands the adjacent multiplier with the signed displacement. [SelfWJDual](HarmonicMap/SixSphere/SelfWJDual.lean) bounds both dual norms in (WJ). [SelfWJTwo](HarmonicMap/SixSphere/SelfWJTwo.lean#L22) proves (WJ2) and the [seven finer bounds](HarmonicMap/SixSphere/SelfWJTwo.lean#L62) for (WH12) and (WH14). Every one of the 17 polynomial certificates uses an exact ring identity and a positive common denominator.

Independent review confirmed the low pairings, height intervals, inverse-radius condition, zero-spread normalization and odd projection sign. In [III.4E.2](main.tex#L15225) the scalar bounds [SelfWHQ](HarmonicMap/SixSphere/SelfWHQ.lean), [SelfWHStart](HarmonicMap/SixSphere/SelfWHStart.lean), [SelfWHCosts](HarmonicMap/SixSphere/SelfWHCosts.lean) and [SelfWHAdjacent](HarmonicMap/SixSphere/SelfWHAdjacent.lean) passed review. The interaction series still need to be combined. In (AW3) the two norms belong to different receiving spaces and the index in (4C.4) is one less than the weak degree. The adjacent series uses the unshifted index without a radius factor. The costs on degree two use 7.5 for even and 29.5 for odd.

The 10,784-job build passed with only the three pre-existing warnings. All 2,628 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **20,753** project constants in **2,139** modules with zero unsafe or partial skips. The traversal of **80,427** constants found only the three standard axioms.

### III.4E.1–3 · Weak interactions and the seven diagonal bounds · 2026-12-29 UTC

[SelfWJRadial](HarmonicMap/SixSphere/SelfWJRadial.lean#L39) integrates the angular comparison and uses the radial degree-two term once for the gain of 36 on the odd projection. The two integrated series are summable. [SelfWHMixedLink](HarmonicMap/SixSphere/SelfWHMixedLink.lean#L29) bounds the signed remainder of (4C.4) after its first two summands on the actual link. [SelfWHVectorSeries](HarmonicMap/SixSphere/SelfWHVectorSeries.lean) subtracts the full first harmonic of the strong component before using displacement modes for the higher degrees in (4C.5). [SelfWHRotationIntegral](HarmonicMap/SixSphere/SelfWHRotationIntegral.lean) pairs the two heights with the correct quarter difference of their masses.

[SelfWDTable](HarmonicMap/SixSphere/SelfWDTable.lean#L29) proves the fourteen bounds in [(WJ3)](main.tex#L15391). The signed term is retained in the odd diagonal and the charge for the mixed term is Q²/8. The proof keeps both rows valid at every shared endpoint. The small-radius proof is strict away from the null poles. Independent review checked all 84 interval polynomials against their integer certificates, the two small-radius tests, the shift of the mixed series and the reflection factor. The later applications still need the matched budget, the sharper rotation estimate at degree two and the (RE11) coefficients. The entries below record proof evidence separately from the source outline.

The 10,866-job build passed with only the three pre-existing warnings. All 2,685 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **21,100** project constants in **2,180** modules with zero unsafe or partial skips. The traversal of **80,781** constants found only the three standard axioms.

### III.4E.2–4 · Adjacent interactions on smooth slices · 2026-12-29 UTC

[SelfWDPrice](HarmonicMap/SixSphere/SelfWDPrice.lean#L24) proves [the two inequalities (4E.1)](main.tex#L15495) on all seven intervals in (WH12). The first three (WJ3) rows use six cubics, with positive coefficients proved by ring identities. The last five (WH12) rows use ten quadratic discriminants. The Lean proofs show the inequalities needed in the application. Independent rational arithmetic also verified the stronger margins in the manuscript. The selected prices use the row ending at a shared endpoint. The functions of height are measurable.

[SelfWDLink](HarmonicMap/SixSphere/SelfWDLink.lean#L51) specializes the multiplier and combines the two reflected slices, the weak terms of (4C.7), the sharper signed rotation and the charge Q²/8. All adjacent pairs starting at one are included. Degree one in even parity pays hO. Odd parity pays hE. The zero-to-one term remains separate and there is no extra factor of the radius. [SelfWHVectorLink](HarmonicMap/SixSphere/SelfWHVectorLink.lean#L29) applies the cost of the first line of (4C.5) to the same angular slices.

[SelfWDSixLink](HarmonicMap/SixSphere/SelfWDSixLink.lean#L42) gives the gap six for the ordinary radial derivative of the odd degree-two projection. Independent review confirmed the equator, the derivative of the odd difference, the singular height weight and the null poles. This term belongs to the round-gradient estimate from (RE11). The separate weighted kinetic term already paid for the bonus of 36. The integrated comparison still needs to be applied with the matched frame parameters.

The 10,926-job build passed with only the three pre-existing warnings. All 2,726 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **21,289** project constants in **2,210** modules with zero unsafe or partial skips. The traversal of **80,970** constants found only the three standard axioms.

### III.4E.2–4 · Matched frame and round energies · 2026-12-29 UTC

[SelfWDRadial](HarmonicMap/SixSphere/SelfWDRadial.lean#L40) integrates the reflected estimate and keeps the interaction starting at degree zero separate. [SelfWDMatched](HarmonicMap/SixSphere/SelfWDMatched.lean#L33) uses the actual frame, strong vectors, last component and spread parameters. Its joint constraint is (MB4), already available from the frame comparison. Independent review caught a reference to the wrong numbered estimate in the description, which was corrected.

[SelfCylPreserve](HarmonicMap/SixSphere/SelfCylPreserve.lean) proves that the latitude projection to angular degree i preserves round degree j. Restriction and extension use finite sums of products of height powers, radius powers and angular harmonics. Self-adjointness removes the lower round degrees. This gives [simultaneous orthogonal rows](HarmonicMap/SixSphere/SelfCylBlocks.lean), including vanishing above degree j.

[SelfCylResolve](HarmonicMap/SixSphere/SelfCylResolve.lean) gives the exact mass and a bound on ordinary energy for each angular mode of a smooth scalar field. The proof removes finitely many complementary round components before taking a scalar limit. It uses both complementary Bessel inequalities for the mass identity. No derivative of an infinite series is required. The same array gives the zonal mass and the axial reflection sign (−1)^(j+i). [SelfCylLow](HarmonicMap/SixSphere/SelfCylLow.lean) evaluates the quadratic and cubic rows. Independent inspection confirmed the signs, the two eigenvalue conventions, the interior derivative and the complementary mass calculation.

It remains to specialize to the antipodal parts of the smooth link and combine these costs with (RE11). The mixed and same-degree charges and the signed low interactions still require assembly.

The 11,018-job build passed with only the three pre-existing warnings. All 2,794 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **22,212** project constants in **2,256** modules with zero unsafe or partial skips. The traversal of **81,908** constants found only the three standard axioms.

### III.4E.2–4 · Weak components of (RE11) and higher interactions · 2026-12-29 UTC

[SelfCylResolve](HarmonicMap/SixSphere/SelfCylResolve.lean) now proves the stronger `self_cyl_resolve_profiles` and derives the original helper with its type unchanged. The degree-one parts of the quadratic and cubic projections retain the same profiles as the full projected functions. [SelfCylEvenAllocation](HarmonicMap/SixSphere/SelfCylEvenAllocation.lean) gives the even contribution with the radial residual η. [SelfCylOddAllocation](HarmonicMap/SixSphere/SelfCylOddAllocation.lean) deducts the zonal odd tail of (GP2) once. The branch uses both matched frame identities and the actual seventh component.

[SelfCylPair](HarmonicMap/SixSphere/SelfCylPair.lean) combines these inequalities, including the two supplements 32.35σ and 5.25σ of III.4F.4. [SelfCylSeparate](HarmonicMap/SixSphere/SelfCylSeparate.lean) separates the same contributions in the integrals on the right of (WH12). The two parity tails from angular degree four have the correct combined mass. [SelfWHHighLink](HarmonicMap/SixSphere/SelfWHHighLink.lean) estimates (AW3) and the equal-degree terms in (4C.5) on one latitude. It keeps the height-dependent charge on degree two and uses orthogonality to bound the combined charge on the strong tail by 15.3.

Independent inspection confirmed the signs, shifts, tail subtraction, opposite-parity costs and the match to III.5B.2. A reference to the degree-one supplements was corrected to III.4F.4. The integrated interaction still needs the rotation bound and the conversion of the degree-two cost to its two parities. The signed low terms are open.

The 11,110-job build passed with only the three pre-existing warnings. All 2,849 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **22,892** project constants in **2,302** modules with zero unsafe or partial skips. The traversal of **82,590** constants found only the three standard axioms.

### III.4E.4 and III.4F.1 · Integrated higher interactions and both bounds in (WH4) · 2026-12-29 UTC

[SelfWHHighTotal](HarmonicMap/SixSphere/SelfWHHighTotal.lean) includes the absolute integrals of both higher interactions, the signed rotation contribution from degree three, and the degree-two parity correction. It leaves the signed terms of degrees zero and one for III.4F. [SelfWHFour](HarmonicMap/SixSphere/SelfWHFour.lean) gives both (WH4) estimates on the seventh component in the matched frame and the identity with the unsplit integral. Its cubic profile is the one retained by [SelfCylPair](HarmonicMap/SixSphere/SelfCylPair.lean).

For the even antipodal part, [SelfWHOneBoundary](HarmonicMap/SixSphere/SelfWHOneBoundary.lean) uses the derivative of the squared norm at zero. [SelfWHOneComparison](HarmonicMap/SixSphere/SelfWHOneComparison.lean) applies a one-sided fundamental theorem on the two half intervals. [SelfWHOnePhi](HarmonicMap/SixSphere/SelfWHOnePhi.lean) verifies the gain and four cap bounds by polynomial expansions in the distances to the endpoints. For the odd part [SelfCylOrdinary](HarmonicMap/SixSphere/SelfCylOrdinary.lean) upgrades the energy bound to equality by matching both total Dirichlet sums. [SelfWHOneShift](HarmonicMap/SixSphere/SelfWHOneShift.lean) uses the nonzonal raising and lowering estimates. [SelfWHOneMatrix](HarmonicMap/SixSphere/SelfWHOneMatrix.lean) accounts for the first output separately and retains the extra mass above the cubic.

The first independent review flagged the direction of the input energy estimate and the singular boundary term. A second inspection confirmed both were resolved, checked derivative parity, and found no discrepancy in the weights or the cubic witness. The moment sources (WH6) and the remaining costs from III.4F.2 onward are separate obligations.

The 11,190-job build passed with only the three pre-existing warnings. All 2,905 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **23,438** project constants in **2,342** modules with zero unsafe or partial skips. The traversal of **83,141** constants found only the three standard axioms.

### III.4F.2 · The expanded low sources in (WH6) through (WH8) · 2026-12-29 UTC

[SelfWHSixLinkEven](HarmonicMap/SixSphere/SelfWHSixLinkEven.lean) and [SelfWHSixLinkOdd](HarmonicMap/SixSphere/SelfWHSixLinkOdd.lean) give the signed integral bounds for the two expanded sources of a smooth link in the matched frame. The even bound charges just the quadratic mass in the first term of (WH7). The odd bound keeps the cubic used in (WH4). Both use the witnesses already returned by [SelfCylPair](HarmonicMap/SixSphere/SelfCylPair.lean).

[SelfWHOneLow](HarmonicMap/SixSphere/SelfWHOneLow.lean) proves that the first surviving profiles have exactly the two radial factors used in the manuscript. [SelfWHOneCut](HarmonicMap/SixSphere/SelfWHOneCut.lean) matches their masses and proves the two residual tests. [SelfWHSixLift](HarmonicMap/SixSphere/SelfWHSixLift.lean) supplies the factor 1/√6. The tables in [III.4F.2](main.tex#L15687) use the six squares and ten projections through the six `SelfWHSixCap` files. The proof splits the pairing before taking absolute values and applies the moment and tail costs separately.

Independent review checked all 16 polynomials by exact arithmetic at both endpoints and the 41 Lean modules by inspection. No discrepancy remained in the parity, normalization, weights, zero case or witness. When applying the wrappers, `m` denotes the shifted strong mean, `β` and `γ` are the weak quadratic moment and shifted weak mean (`Y / 10`), and `s` is the strong moment budget σ. Identifying these sources within the signed (4C.3–5) expansion and assembling the budget are separate obligations.

The 11,274-job build passed with only the three pre-existing warnings. All 2,955 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **24,361** project constants in **2,384** modules with zero unsafe or partial skips. The traversal of **84,066** constants found only the three standard axioms.

### III.4F.2–4 and III.4G.1 · Low interaction and the integrated remainder · 2026-12-29 UTC

[SelfWHLowLink](HarmonicMap/SixSphere/SelfWHLowLink.lean) applies the revised (WH10) to the smooth-link degree steps at angular degrees zero and two. [SelfWHLowSplit](HarmonicMap/SixSphere/SelfWHLowSplit.lean) keeps the shift with opposite signs in the two strong contractions. [SelfWHLowRadial](HarmonicMap/SixSphere/SelfWHLowRadial.lean) restores the signed integral at opposite heights, proves all five integrability statements and leaves the two shifts from (WH6). [SelfWHTen](HarmonicMap/SixSphere/SelfWHTen.lean) uses the four completed squares, the first diagonal and determinant of each of four forms, the two axial quartics and the degree-twelve mixed coefficient. The original row and weight estimates were superseded during this revision. Their three focused proof files were kept locally in `.lake/part3-revision/older-wh10` outside the import closure.

[SelfWHRemaining](HarmonicMap/SixSphere/SelfWHRemaining.lean) puts the two source estimates and (WH4) in a single frame with the two (RE11) witnesses. The first-mode allowance splits into the fees from (WH12) and the integral of both lines of (4F.1), with the full even gain. [SelfWGStrong](HarmonicMap/SixSphere/SelfWGStrong.lean) bounds σ and the displacement. [SelfWGMean](HarmonicMap/SixSphere/SelfWGMean.lean) gives the two scalar charges on the weak means including σ = 0.

Independent review found no outstanding mismatch in the coefficients, parity assignments, signs, integrability, zero cases or witnesses. In the two smooth-link lemmas above, `m` is the shifted strong mean. [SelfWHHighTotal](HarmonicMap/SixSphere/SelfWHHighTotal.lean) and [SelfWGStrong](HarmonicMap/SixSphere/SelfWGStrong.lean) take the unshifted mean. The adjacent fees still have to be used with the full (WH12) estimate. The additional 6σ on the odd mean must come from the retained zonal series, and Chapter 5 still has to provide (WH9). No draft classification or seal is inferred from these intermediate results.

For this integration, the local replay driver reached the default compiler heartbeat limit in its long conjunction of name checks. The driver now checks the full axiom-probe list in arrays of at most 60 names each. The kernel traversal, draft exclusion and axiom policy are unchanged.

The 11,344-job build passed with only the three pre-existing warnings. All 2,994 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **24,643** project constants in **2,419** modules with zero unsafe or partial skips. The traversal of **84,353** constants found only the three standard axioms.

### III.4G.1–3 · First harmonic of the strong field and both mean residuals · 2026-12-29 UTC

[SelfWGThirteen](HarmonicMap/SixSphere/SelfWGThirteen.lean) proves the two comparisons with a common pair of splitting parameters. [SelfWGApply](HarmonicMap/SixSphere/SelfWGApply.lean) uses the actual odd charge, including σ = 0. The numerical row proofs clear (WH16) before bounding the determinant on the entire interval. [SelfWGTests](HarmonicMap/SixSphere/SelfWGTests.lean) checks the cubic and quartic of the revised (WH17) against the three coefficient rows. Here the parameter j in the [two comparison statements](HarmonicMap/Defs/SelfWGThirteen.lean) means the scaled square Pⱼ, while the operator lemmas take the norm. [SelfWGOperator](HarmonicMap/SixSphere/SelfWGOperator.lean) uses (FI27) with denominators cleared, including Q = 0.

[SelfWGPoint](HarmonicMap/SixSphere/SelfWGPoint.lean) eliminates both splitting parameters before integration. [SelfWGRadial](HarmonicMap/SixSphere/SelfWGRadial.lean) pairs opposite heights, using the pole exception only almost everywhere. Independent review found that its upper bound on the two signed interactions would have the wrong sign when used as a lower bound in the Chapter 4 sum. [SelfWGLower](HarmonicMap/SixSphere/SelfWGLower.lean) reverses the first strong mode and both weak mean residuals while fixing every moment and squared charge. The [smooth-link application](HarmonicMap/SixSphere/SelfWGLink.lean) now subtracts both signed interactions on the left. The reviewer rechecked these signs, the parity projections, model subtraction and scaling. Separate rational checks covered all thirteen rows including shared endpoints.

The argument m of `self_wg_link` is **unshifted**. In `self_wh_low_link` and `self_wh_remaining` pass v = m + .2b. The application of `self_wg_link` still needs the frame budget and the matching of the degree-zero J and degree-one model terms in (4C.3,5). The 6σ reserve on the odd mean must be extracted from the retained zonal series. No statement or dependency seal is claimed.

The 11,434-job build passed with only the three pre-existing warnings. All 3,065 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **24,955** project constants in **2,464** modules with zero unsafe or partial skips. The traversal of **84,666** constants found only the three standard axioms.

### III.4G.4 · Positive weak angular degrees · 2026-12-29 UTC

The new [comparison](HarmonicMap/SixSphere/SelfWZTotal.lean) joins 43 theorems in 41 modules and uses five [cost definitions](HarmonicMap/Defs/SelfWS.lean). The exact names are the SelfWZ rows in the ledger and `selfWSSphere`, `selfWSHigh`, `selfWSTwo`, `selfWSOne`, `selfWSOneMass`. All are intermediate results.

- [Allocation](HarmonicMap/SixSphere/SelfWZAllocation.lean) uses the reflection and the weak spherical contribution from (RE11), including the zonal cubic reserve. [Mass](HarmonicMap/SixSphere/SelfWZMass.lean) and [kinetic energy](HarmonicMap/SixSphere/SelfWZKinetic.lean) give the angular diagonal, retaining the positive kinetic terms at one and two.
- The [first degree](HarmonicMap/SixSphere/SelfWZFirst.lean) and [higher degrees](HarmonicMap/SixSphere/SelfWZHigher.lean) use the same signed coordinates in the [joint estimate](HarmonicMap/SixSphere/SelfWZJoint.lean). [Restoring the products](HarmonicMap/SixSphere/SelfWZSigned.lean) recovers the signed first-mode correction and the adjacent pairing. The degree-two terms on the left of `self_wz_total` are those needed in [the average comparison](HarmonicMap/SixSphere/SelfAWTwoMatched.lean).
- Independent review confirmed the signs, the weak spherical term, and the retained tail rate 15.3 used in Chapter 5. Corrected the source references and the scope of the equal-degree charge in the documentation. The component lemmas retain integrability. The final comparison states only the inequality.

The 11,518-job build passed with only the three pre-existing warnings. All 3,113 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **25,727** project constants in **2,506** modules with zero unsafe or partial skips. The traversal of **85,438** constants found only the three standard axioms.

### III.4G.4 · All five terms of the strong comparison · 2026-12-29 UTC

[The Chapter 4 alternative](HarmonicMap/SixSphere/SelfWSAlternative.lean) preserves the full (G19) constraints and the same singular frame. Its second branch proves that the sum of all five items in [III.4G.4](main.tex#L16225) is nonpositive. This is an intermediate result. The isometry still requires the contradiction in the subsequent chapters.

- [The matched comparison](HarmonicMap/SixSphere/SelfWSMatched.lean) combines (XY3a), (XO) and all positive angular degrees. The variance and centered strong rotation give the sign of (4G.1). The coefficients in (4G.2) include 31 − 14 = 17 and 1.47 − 0.13 − 0.20 = 1.14.
- [The radial identity](HarmonicMap/SixSphere/SelfWSRestore.lean) restores (W7) and (AE) from the same weak moments. [The fixed-frame version of (2B.3)](HarmonicMap/SixSphere/SelfWSInitial.lean) applies the corrected variation without losing the frame bounds. [The strong comparison](HarmonicMap/SixSphere/SelfWSFrame.lean) subtracts the original trace contribution once. [The final combination](HarmonicMap/SixSphere/SelfWSFourG.lean) splits (RE11) using one reflection and one orthonormal cubic family for every allowed ordinary quadratic weight.
- The SelfWS rows below list all new theorems. New definitions are [`selfWSRetained` and `selfWSMeanCost`](HarmonicMap/Defs/SelfWSBalance.lean), [`selfWSTrial`, `selfWSAdjacent`, `selfWSSpread` and `selfWSTrace`](HarmonicMap/Defs/SelfWSStrong.lean), and [`selfWSScale`, `selfWSBase` and `selfWSPenalty`](HarmonicMap/Defs/SelfWSPenalty.lean).
- Independent inspection confirmed the signs and terms, including the linear cubic term and both scalar mean penalties. Keep the precise reflected odd costs of (RE11) with the extra nonnegative angular-three mass at round degrees at least five. The combined tail cost 15.3 suffices in §5B. The centered remainder in (4G.1) is in integral form pending its decomposition into individual strong modes.

The 11,576-job build passed with only the three pre-existing warnings. All 3,152 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **26,355** project constants in **2,535** modules with zero unsafe or partial skips. The traversal of **86,066** constants found only the three standard axioms.

### III.5A.1–2 · The angular identities and the radially odd form on matrix profiles · 2026-12-29 UTC

[The integral comparison](HarmonicMap/SixSphere/SelfAKOne.lean) proves [AK1](main.tex#L16402) for continuous matrix profiles with the weighted derivative on the open interval, vanishing at the equator. The symmetric matrix is trace-free and the other matrix is skew. The scalar derivative term occurs unchanged on both sides. The diagonal input is the spread matrix multiplied by 54, with no division by its norm.

- [The degree-one projection](HarmonicMap/SixSphere/SelfAKLinearPart.lean) and [both angular identities](HarmonicMap/SixSphere/SelfAKAngular.lean) use right multiplication. Polarization of the [sixth moment](HarmonicMap/SixSphere/SelfAKSlice.lean) gives the factor 1.6. The [cubic mass](HarmonicMap/SixSphere/SelfAKCubic.lean) uses the pure lowering field and its norm. [Square completion](HarmonicMap/SixSphere/SelfAKShift.lean) preserves the shifted term separately.
- [The matrix estimate](HarmonicMap/SixSphere/SelfAKMatrix.lean) combines diagonal and pair bounds for both parities, including zero spread. The [radial integration by parts](HarmonicMap/SixSphere/SelfAKIBP.lean) replaces the singular product by its continuous divided difference at zero. The resulting [matrix identity](HarmonicMap/SixSphere/SelfAKIBPMatrix.lean) uses the full derivative weight. The exact [potential polynomial](HarmonicMap/SixSphere/SelfAKPotential.lean) and [sum of squares](HarmonicMap/SixSphere/SelfAKPhi.lean) match the revised manuscript.
- The SelfAK rows below list all new theorems. [The angular definitions](HarmonicMap/Defs/SelfAK.lean) are `selfAKTheta`, `selfAKLinear`, `selfAKLower`, `selfAKProduct`, `selfAKCubic` and `selfAKNet`. [The radial definitions](HarmonicMap/Defs/SelfAKOdd.lean) are `selfAKShift`, `selfAKGain`, `selfAKOddRaw` and `selfAKOddBound`.
- Independent review passed the normalization, signs, two end points, removal of the equatorial singularity, and the general-profile comparison. The link specialization still needs identification of the first-mode coefficients, the scalar trace and its derivative. Keep (5A.2) for later degrees. The moments, slopes and residuals for [AK2](main.tex#L16504) are supporting estimates only.

The 11,666-job build passed with only the three pre-existing warnings. All 3,239 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **26,851** project constants in **2,580** modules with zero unsafe or partial skips. The traversal of **86,586** constants found only the three standard axioms.

### III.5A.1–3 · The matched first mode and the shifted cubic · 2026-12-29 UTC

The [odd comparison](HarmonicMap/SixSphere/SelfAKMatched.lean) and [even comparison](HarmonicMap/SixSphere/SelfAKEvenMatched.lean) use the same axis, directions, diagonal scale and height law as [Chapter 4](HarmonicMap/SixSphere/SelfWSAlternative.lean). They assume no extension of the link across the origin. The second bound starts after the substitution of (5A.3).

- [The first angular matrix](HarmonicMap/SixSphere/SelfAKLinkMatrix.lean) has the factor six before normalization. Its weighted derivative uses the conformal field. The odd height projection differentiates to the even projection and the even one to the odd projection. [The scalar trace](HarmonicMap/SixSphere/SelfAKTraceMatched.lean) is nonnegative after even projection and gives exactly the term subtracted in [the Chapter 4 balance](HarmonicMap/Defs/SelfWSPenalty.lean#L63).
- The [three centered means](HarmonicMap/SixSphere/SelfAKProfileMean.lean) come from the frame equations. The [pointwise inequality](HarmonicMap/SixSphere/SelfAKEvenPoint.lean), [mixed integral](HarmonicMap/SixSphere/SelfAKMixedCost.lean) and [constant trace cost](HarmonicMap/SixSphere/SelfAKTraceCost.lean) give [the integrated potentials](HarmonicMap/SixSphere/SelfAKTwo.lean). [The even derivative terms](HarmonicMap/SixSphere/SelfAKEvenGaps.lean) give (AX6) separately on the two matrices and the trace.
- [Square completion](HarmonicMap/SixSphere/SelfAKCubicSquare.lean) and [the even angular comparison](HarmonicMap/SixSphere/SelfAKEvenSquare.lean) give (5A.3) with both squares in (5A.2) at each height. The excess is the unshifted lowering mass divided by 300. Independent review caught a missing identification of the projection in the exported result. Both complementary fields now have zero pairing with every lowering test for the same two witnesses. The reviewer confirmed this correction, the reflected signs, the three gaps, the factor 1/6 on the raw derivative and the trace cancellation.
- The SelfAK rows in the ledger give the theorem names. [Defs/SelfAKFrame](HarmonicMap/Defs/SelfAKFrame.lean) adds `selfAKTrace`, `selfAKSym`, `selfAKSkew`. [Defs/SelfAKEven](HarmonicMap/Defs/SelfAKEven.lean) adds `selfAKV`, `selfAKEvenTerms`, `selfAKEvenRaw`, `selfAKEvenBound`, `selfAKTraceTerm`, `selfAKMeanTerm`, `selfAKMixedTerm`, `selfAKCenteredTerm`.
- The cubic decomposition still needs integration in height. The combination with (W7), (AX5) and the higher angular degrees remains open. Neither first-mode bound alone excludes the singular-frame branch.

The 11,756-job build passed with only the three pre-existing warnings. All 3,302 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **27,372** project constants in **2,620** modules with zero unsafe or partial skips. The traversal of **87,278** constants found only the three standard axioms.

### III.5A–5B.3 · Integrated squares and the two transverse directions · 2026-12-29 UTC

[The odd height comparison](HarmonicMap/SixSphere/SelfAKOddComplete.lean) and [the even height comparison](HarmonicMap/SixSphere/SelfAKEvenComplete.lean) now include the full contribution of (5A.2) on the smooth link. Their conclusions keep the shifted squares in the same coordinates as the original comparison. The ledger below gives the exact theorem names for the 31 new modules and the new `self_block_pad_lower` in [SelfBlockPad](HarmonicMap/SixSphere/SelfBlockPad.lean). The previous padding statement remains available.

- The [angular family](HarmonicMap/Defs/SelfAngularL2.lean) `IsAngularL2Family` only identifies the components almost everywhere on each individual slice. [The displacement](HarmonicMap/SixSphere/SelfAKLinkFamily.lean) and [both height profiles](HarmonicMap/SixSphere/SelfAKLinkProfiles.lean) have the required continuity. [The same two projections](HarmonicMap/SixSphere/SelfAKSquareProfiles.lean) satisfy both tests. [The height argument](HarmonicMap/SixSphere/SelfAKSquareHeight.lean) uses the first radius moment.
- [The common coefficients](HarmonicMap/Defs/SelfAKDiagonal.lean) are `selfAKDiagonal` and `selfAKRatio`. [The cubic terms](HarmonicMap/Defs/SelfAKSquare.lean) are `selfAKCubicEnergy`, `selfAKLowerSquare` and `selfAKComplementSquare`. Independent review confirmed the derivative signs, the weight 155 for the radially odd mode, the weights 150 and 100 for the even mode, the extra lowering mass divided by 300, and the single occurrences of the mean term and trace term.
- In [§5B.3](main.tex#L16844) the proof of [HT5](HarmonicMap/SixSphere/SelfHTFive.lean) uses the signed entries and independent transverse indices for the two directions. The squared bounds and coefficient ceiling are [`selfHTBlock`, `selfHTBlockB`, `selfHTBlockV`, `selfHTCeiling`](HarmonicMap/Defs/SelfHTBlock.lean). The 24 identities in [odd B](HarmonicMap/SixSphere/SelfHTOddB.lean), [odd V](HarmonicMap/SixSphere/SelfHTOddV.lean), [even B](HarmonicMap/SixSphere/SelfHTEvenB.lean) and [even V](HarmonicMap/SixSphere/SelfHTEvenV.lean) imply all 72 ordered comparisons. Independent exact recomputation verified all 26 floors in the manuscript and both ceiling polynomials. The minimum differences exceed 19 on O and 729 on E. The reviewer also checked the scalar and vector estimates in §§5B.1–2.
- These estimates require a weighted lifting to angular harmonics. The positive cubic terms still have to be paid from degree three in the full (W7), (AX5) assembly. Later chapters and the three public drafts remain open.

The 11,826-job build passed with only the three pre-existing warnings. All 3,358 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **27,831** project constants in **2,655** modules with zero unsafe or partial skips. The traversal of **87,743** constants found only the three standard axioms.

### III.5B · Signed high angular bounds and radial transfer · 2026-12-29 UTC

Fifty new modules and `self_ht_full_profile` in [SelfPairProjection](HarmonicMap/SixSphere/SelfPairProjection.lean) enter the proof-only export. The complete names are in the [ledger](#consolidated-axiom-probe-ledger). No headline, hypothesis of a headline, or frozen definition changed.

- [The contraction estimate](HarmonicMap/SixSphere/SelfHTContract.lean) removes the constant trace once and retains the tangential masses at degrees one and two and the three coupled squares of (2C.1). [The angular multiplier](HarmonicMap/SixSphere/SelfHTAngular.lean) treats zero spread and preserves the degree-one diagonal and the two pairs (1,3) and (0,2) before scaling by the radius.
- [The trace test](HarmonicMap/SixSphere/SelfHTTraceTest.lean) and [the trace integral](HarmonicMap/SixSphere/SelfHTTrace.lean) apply the revised §5B.2 argument directly to the pairing, with squared cost 1.25 and coefficient 6.306. [The internal estimate](HarmonicMap/SixSphere/SelfHTInternal.lean) includes the case of zero angular mass. [The high tail](HarmonicMap/SixSphere/SelfHTTail.lean) uses the actual current and Dirichlet series and leaves the 100r, 160r and 12λ reserves.
- [The tail representative](HarmonicMap/SixSphere/SelfHTTailField.lean) is smooth on each latitude. [The profiles](HarmonicMap/SixSphere/SelfHTTailProfile.lean) are continuous in angular L² through both poles and have the scaled derivative on the interior. [The radial transfer on the smooth link](HarmonicMap/SixSphere/SelfHTLinkTransfer.lean) gives equal integrals for the two affected terms in (2B.2).
- [The signed pair](HarmonicMap/SixSphere/SelfHTPair.lean) and its [left derivative form](HarmonicMap/SixSphere/SelfHTPairLeft.lean) lift (HT5) through both actual directions, with the discount 0.625 on the lowering mass. The flag is true on the antipodally odd component. Its radial cubic is even. The other component uses the quotient correction.
- Independent review verified the angular indexing, the negative skew sign with field first, the trace contribution, the two independent transverse maxima, the retained squares, and the allocation of the cubic and quartic charges. The full integrated comparison still requires the parity specialization, integrability and derivative allocation from (RE11) and (2D.1), and the matching of the retained amounts with the same (5A.2) witnesses in (W7) and (AX5). Single-slice smooth representatives alone do not give joint measurability.

The 11,926-job build passed with only the three pre-existing warnings. All 3,421 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **28,316** project constants in **2,705** modules with zero unsafe or partial skips. The traversal of **88,228** constants found only the three standard axioms.

### III.5C, III.5D.1–2 and (5G.2) · Even current and angular degree two · 2026-12-29 UTC

The proof-only export adds 100 theorems in 86 modules and 22 auxiliary definitions. The [ledger](#consolidated-axiom-probe-ledger) records all names. No headline, headline hypothesis or frozen definition changed.

- [The two projections](HarmonicMap/SixSphere/SelfFEProjection.lean), [the finite inequality](HarmonicMap/SixSphere/SelfFEFinite.lean) and [the infinite series](HarmonicMap/SixSphere/SelfFESeries.lean) establish the nine-knot estimate, including the trailing minors and the negative pivots. [The link specialization](HarmonicMap/SixSphere/SelfFELink.lean) gives (FE2) with the original (W7) kinetic coefficient.
- [The affine test](HarmonicMap/SixSphere/SelfSCAffine.lean), [the exact residual integrals](HarmonicMap/SixSphere/SelfSCResidual.lean) and [the complete squares](HarmonicMap/SixSphere/SelfSCIntegrated.lean) spend 24 and six units of the weighted residual. [The strong estimate](HarmonicMap/SixSphere/SelfSCThree.lean) deducts the remaining six from (XO), removes the (WH9) charge and retains 14 and 5.5 on the two squares.
- [The first angular moment](HarmonicMap/SixSphere/SelfSCFirst.lean) and [the lowering projection](HarmonicMap/SixSphere/SelfSCLower.lean) include the pole limits and the reversed derivative under reflection. [The smooth-link theorem](HarmonicMap/SixSphere/SelfSCLink.lean) uses the first entry of `selfStrongTerms` with the same two frames. It permits either 6.3536 or the original coefficient. The mixed norm loss 0.006XV is unnecessary.
- [The four degree-two potentials](HarmonicMap/SixSphere/SelfHBInput.lean) and [the signed matrix](HarmonicMap/SixSphere/SelfOCBlock.lean) retain the two parities and the exceptional transverse orders of (5D.3). [The odd pairing](HarmonicMap/SixSphere/SelfOCOnePair.lean) gives (OC1) at one latitude, including zero moments. [The even pairing](HarmonicMap/SixSphere/SelfECTwo.lean) gives the dual form of (5G.2) against every cubic test. The common Cauchy bound costs 1225 in the even matrix estimate, below 1240.
- Independent audits confirmed the projection normalizations, the affine cost including the mixed product, the original strong linear functional, the derivative shift by −6xD, the ten printed Bernstein margins and the factor 100 between the cubic test mass and its diagonal. The estimates require matching (RE11), (2D.1), (HT3), (XO) and (WH9) on the original harmonic profiles. The pointwise pairings still need integration with the corresponding parity and the same witnesses as (5A.2).

The 12,114-job build passed with only the three pre-existing warnings. All 3,543 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **29,202** project constants in **2,799** modules with zero unsafe or partial skips. The traversal of **89,136** constants found only the three standard axioms.

### III.5D.2–4 and III.5G.2 · Strong quadratic pairings and odd average · 2026-12-29 UTC

The proof-only export adds 58 theorems across 42 modules and six definitions in [Defs/SelfFO](HarmonicMap/Defs/SelfFO.lean). The [ledger](#consolidated-axiom-probe-ledger) names each theorem. No frozen interface changed.

- [The even pointwise pairing](HarmonicMap/SixSphere/SelfECPoint.lean) keeps the signed shift from (EC1). [Its integrated version](HarmonicMap/SixSphere/SelfECLink.lean) uses the same cubic witnesses as (5A.2) on the original smooth link. The choice in [the parameter bound](HarmonicMap/SixSphere/SelfECParameter.lean) handles zero spread even when p is positive. [The residual rows](HarmonicMap/SixSphere/SelfECThree.lean) preserve the extra transverse term.
- [The odd radial comparison](HarmonicMap/SixSphere/SelfOCLink.lean) gives (OC1) for the original quadratic and cubic, including their weighted derivatives. [The allocation](HarmonicMap/SixSphere/SelfOCAllocation.lean) prices the excess over degree three and the cubic diagonal. [The variance](HarmonicMap/SixSphere/SelfOCVariance.lean) and [the centered estimate](HarmonicMap/SixSphere/SelfOCCentered.lean) give the cost 2.86/7 on the first radial projection. [The scalar inequality](HarmonicMap/SixSphere/SelfOCScalar.lean) and [the ratios](HarmonicMap/SixSphere/SelfOCWeights.lean) handle the coefficients in (OC2) and (OC3).
- [The seven knots](HarmonicMap/SixSphere/SelfFOKnots.lean) check both endpoint values of p² with the manuscript floors. [The infinite series](HarmonicMap/SixSphere/SelfFOSeries.lean) restores the tail. [The scalar estimate](HarmonicMap/SixSphere/SelfFOThree.lean) and [the six-coordinate estimate](HarmonicMap/SixSphere/SelfFOVector.lean) yield [(FO3) for the smooth link](HarmonicMap/SixSphere/SelfFOLink.lean), with the scale from (W7) and the positive cubic term counted once.
- Independent statement reviews confirmed the even shift and its sign, the odd derivative and zero height moment, the strong frame and scale, the centered projection cost, the cubic normalization and the parameter hypotheses. The coordinate identification with (XO) is checked separately in the next batch. (RE11) must be allocated across the same zonal and quadratic profiles. The derivative gaps and angular projections are required to complete (OC2).

The 12,200-job build passed with only the three pre-existing warnings. All 3,607 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **29,770** project constants in **2,842** modules with zero unsafe or partial skips. The traversal of **89,705** constants found only the three standard axioms.

### III.5D.3 and III.5E.1 · Odd modes through the quadratic · 2026-12-29 UTC

The proof-only export adds 52 theorems, 40 new modules and six definitions in [Defs/SelfOCThree](HarmonicMap/Defs/SelfOCThree.lean). The [ledger](#consolidated-axiom-probe-ledger) includes three additional exports of existing modules. The original statements and all frozen interfaces are unchanged.

- [The angular isometry](HarmonicMap/SixSphere/SelfOCIsometry.lean) realizes the lowering subspace and [the adjoint](HarmonicMap/SixSphere/SelfOCLowering.lean) fixes the normalization. [The projection and its complement](HarmonicMap/SixSphere/SelfOCSplit.lean) use the odd derivative and both gaps to prove the estimate on the full quadratic. [The signed smooth-link estimate](HarmonicMap/SixSphere/SelfOCTwoLink.lean) includes the two original mixed terms and leaves the separate costs 1.4 and 5.6 in (OC2).
- [The expansion](HarmonicMap/SixSphere/SelfHTExpansion.lean) keeps both outer masses. [The two directions](HarmonicMap/SixSphere/SelfOCThreeDirections.lean) use the uncombined estimate in [SelfModeDirections](HarmonicMap/SixSphere/SelfModeDirections.lean). The degree-20 checks for [b](HarmonicMap/SixSphere/SelfOCThreeB.lean), [v](HarmonicMap/SixSphere/SelfOCThreeV.lean) and [the common cost](HarmonicMap/SixSphere/SelfOCThreePrice.lean) prove the rounded surplus of three. [The pointwise comparison](HarmonicMap/SixSphere/SelfOCThree.lean) includes the tangential surplus once.
- [The radial identity](HarmonicMap/SixSphere/SelfOCFourModes.lean) and [the integrated comparison](HarmonicMap/SixSphere/SelfOCThreeLink.lean) retain (OC4) on the left, including the trace term. Independent reviews checked the signs, the normalization, the two arrays of 21 coefficients, the common profiles, the treatment at zero and the derivative shift. The application still needs the (RE11) allocation, the angular identification of the trace and the separate 8.88 mass, as well as (OC5) and the subsequent comparisons.

The 12,282-job build passed with only the three pre-existing warnings. All 3,665 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **30,343** project constants in **2,883** modules with zero unsafe or partial skips. The traversal of **90,283** constants found only the three standard axioms.

### III.5E.2–3 and III.5F · The signed first interaction and matrix comparisons · 2026-12-30 UTC

The proof-only export adds 68 theorems in 56 new modules and [SelfAKApply](HarmonicMap/SixSphere/SelfAKApply.lean), which now exports its existing entry derivative as `self_ak_entry_derivative`. The [ledger](#consolidated-axiom-probe-ledger) lists every theorem. Six definition files supply 42 auxiliary definitions.

- [The two signed rows](HarmonicMap/SixSphere/SelfOCFiveRight.lean) reconstruct the original zero-to-one pairing using the normalized matrix coordinates. [The correction](HarmonicMap/SixSphere/SelfOCFiveCorrection.lean) integrates to zero by the moment along height on the same frame. [The integrated comparison](HarmonicMap/SixSphere/SelfOCFivePrices.lean) subtracts it before the absolute-value estimate. [The smooth application](HarmonicMap/SixSphere/SelfOCFiveLink.lean) gives (5E.2) with both full matrix norms.
- [The trace estimate](HarmonicMap/SixSphere/SelfOHOne.lean) uses the odd height gaps, [the moment tests](HarmonicMap/SixSphere/SelfOHMoments.lean), [polarized integration by parts](HarmonicMap/SixSphere/SelfOHIBP.lean) and the four degree-24 checks for [zero](HarmonicMap/SixSphere/SelfOHZero.lean) and [three](HarmonicMap/SixSphere/SelfOHThree.lean). Both trace centers use the same coefficient of the height projection.
- [The shifted rows](HarmonicMap/SixSphere/SelfOSRows.lean) and [the change of derivative](HarmonicMap/SixSphere/SelfOSShift.lean) reduce (5F.2) to the [revised direct tests](HarmonicMap/SixSphere/SelfOSBernstein.lean). [The mean](HarmonicMap/SixSphere/SelfOSMean.lean) exceeds −.616 and [the centered second moment](HarmonicMap/SixSphere/SelfOSSquare.lean) is below .252 under the weight 4x/s. The [extra skew estimate](HarmonicMap/SixSphere/SelfONPhi.lean) uses one sum of squares for the same strict bound as the two Bernstein tests.
- [The first-mode comparison](HarmonicMap/SixSphere/SelfOSLink.lean) cancels both matrix charges using [the integrated estimate](HarmonicMap/SixSphere/SelfOSIntegral.lean) and bounds the average coefficient by [the function in (FO3)](HarmonicMap/SixSphere/SelfOSAverage.lean). The signed divergence and shift corrections have [zero integral](HarmonicMap/SixSphere/SelfOSZero.lean). The [final scalar inequality](HarmonicMap/SixSphere/SelfOSRemainder.lean) in III.5F.4 holds on the whole interval.
- Independent reviews confirmed the signs, common frame, height normalization, mixed coefficients, exact rational Bernstein bounds, moment bounds, projection loss and final scalar comparison. The proof of (OS) still needs the projected symmetric comparison, including the radial gap and (G18). For the application, match the angular masses to (OC4), supply the trace allowance and include the mixed costs of (FI25). The full (RE11) allocation and later sections remain open.

The 12,406-job build passed with only the three pre-existing warnings. All 3,775 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **31,166** project constants in **2,945** modules with zero unsafe or partial skips. The traversal of **91,119** constants found only the three standard axioms.

### III.5E.1–5F.5 · The odd first harmonic, including the mixed terms · 2026-12-30 UTC

The proof-only export adds 41 theorems in 39 modules. The [ledger](#consolidated-axiom-probe-ledger) lists every declaration.

- [The projection comparison](HarmonicMap/SixSphere/SelfOSProjection.lean) controls the mass by the mixed quadratic plus the even tail and the projection along height times radius by the mixed quadratic alone. [The global estimate](HarmonicMap/SixSphere/SelfOSGlobal.lean) uses the seven target coordinates. [The budget](HarmonicMap/SixSphere/SelfOSBudget.lean) uses the same (G18) for both. [The scalar comparison](HarmonicMap/SixSphere/SelfOSSymmetric.lean) and [the matrix projection](HarmonicMap/SixSphere/SelfOSSymmetricMatrix.lean) give [the symmetric bound](HarmonicMap/SixSphere/SelfOSPositive.lean), with the 0.34 allowance.
- [The trace mass](HarmonicMap/SixSphere/SelfOCFourTrace.lean) and [the radial shift](HarmonicMap/SixSphere/SelfOCFourMass.lean) convert (OC4) to [the matrix form](HarmonicMap/SixSphere/SelfOCFourSplit.lean). [The angular comparison](HarmonicMap/SixSphere/SelfOCFourLink.lean) keeps 0.60 on the whole first mode and gives the coefficient 5.72. [The mixed payments](HarmonicMap/SixSphere/SelfOSPayments.lean) include the vanishing case of both weak budgets. [The matched comparison](HarmonicMap/SixSphere/SelfOSMatched.lean) uses the negative multiplier to retain the positive sign in (4G.1). [The first mode of that pairing](HarmonicMap/SixSphere/SelfOSPolarLink.lean) removes exactly the trace product.
- [The trace comparison](HarmonicMap/SixSphere/SelfOHRelease.lean) uses the equality in (Ax) and the projection bound in (4B.1). [The matrix estimate](HarmonicMap/SixSphere/SelfOSRecover.lean) restores 5.12 with the same subtraction of the first-mode cost. [The combined result](HarmonicMap/SixSphere/SelfOSComplete.lean) uses the original frame and retains the odd cubic square with coefficient 155 from (5A.2), the two terms of (AW2) on the first mode and the three costs of (FI25).
- Independent reviews checked the height moments, mode overlap, signs of the signed terms, coefficients of (OC4), both uses of the trace and the cubic normalization. The matched reduction still needs the decomposition of the actual aggregate costs, the (RE11) allocation, (FO3) and the contributions in degrees two and above. Count the 5 on the symmetric residual once in (AW2).

The 12,484-job build passed with only the three pre-existing warnings. All 3,816 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **31,734** project constants in **2,984** modules with zero unsafe or partial skips. The traversal of **91,688** constants found only the three standard axioms.

### III.4G.4, III.5H and III.6A.2 · First-mode charges and the scalar terms · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) contains 34 additional public theorems. Thirty new proof modules give 32 results, and the proofs of [the angular trace](HarmonicMap/SixSphere/SelfAKTraceMatched.lean) and [continuity of the pairing](HarmonicMap/SixSphere/SelfOSPayments.lean) are now public for reuse. The five new definitions are [the potentials and integrand in (ET)](HarmonicMap/Defs/SelfET.lean) and [the scalar lower bound](HarmonicMap/Defs/SelfFL.lean).

- [The full first mass](HarmonicMap/SixSphere/SelfOSOneMass.lean), [the two parities of (AW2)](HarmonicMap/SixSphere/SelfOSTwo.lean) and [the two traces](HarmonicMap/SixSphere/SelfOSWeakTrace.lean) match the original frame. Keep both cubic costs with coefficient 11. [The series for (4G.1)](HarmonicMap/SixSphere/SelfOSPairLink.lean) removes the mean and exactly one trace product. [The integral estimate](HarmonicMap/SixSphere/SelfHBPairLink.lean) retains the signed linear pairing and charges 10.81 times squared height on the odd quadratic, 0.42 on the even quadratic and 2.13 on each parity at degree three and above.
- [The integral in (ET)](HarmonicMap/SixSphere/SelfETLink.lean) uses the shifted mass for both deductions. [The even comparison](HarmonicMap/SixSphere/SelfETComplete.lean) spends the first cost in (EC2), keeping the second cost, the signed (EC1) pairing and the original cubic witness. The trace shift is −h₀. The distinct shift in (RE12) remains.
- [The scalar bound (LP)](HarmonicMap/SixSphere/SelfLPCollect.lean) and [the weak estimate](HarmonicMap/SixSphere/SelfEVFifteen.lean) yield [the scalar terms at the frame](HarmonicMap/SixSphere/SelfFLFrame.lean). [The proof of (EV14)](HarmonicMap/SixSphere/SelfEVFourteenScalar.lean) uses four rational squares. [The strong penalty](HarmonicMap/SixSphere/SelfFLStrong.lean) retains the signed inner product. For `self_fl_frame` set C to K of [the spherical penalty](HarmonicMap/Defs/SelfWSPenalty.lean), using the full scale a and γ = 12.48 − max (40m − 6.72) 0. The three additions (FI25), (FL4) and (FI27) are included.
- Independent reviews checked the parities, trace shifts, matrix norm, coefficients, weak mean form, and four-square identity. The cross-references for the degree-two and higher charges were corrected to III.5D.1 and III.5B.1. The simultaneous use of (RE11), (W7) and (AX5) and the degree-two comparison still need to be matched in the full inequality.

The 12,548-job build passed with only the three pre-existing warnings. All 3,855 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **32,128** project constants in **3,016** modules with zero unsafe or partial skips. The traversal of **92,083** constants found only the three standard axioms.

### III.2D.1, III.5C–5H and III.6A.1 · Quadratic terms in both parities · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) adds 29 public theorems in 24 modules. The three [definitions](HarmonicMap/Defs/SelfHBForm.lean) give the two parities of (HB), the original angular cost with the degree-four reserve, and the full even form (EC3).

- [The Hilbert-space identity](HarmonicMap/SixSphere/SelfHBGap.lean) uses the primitive with factor s³ times the kinetic coefficient times the squared norm divided by height. The continuous divided difference identifies the primitive at zero. [The projected identity](HarmonicMap/SixSphere/SelfHBGapLink.lean) applies (2D.1) to each odd angular degree. Both sides are integrable including at the poles. [The pointwise allocation](HarmonicMap/SixSphere/SelfHBRows.lean) and [odd](HarmonicMap/SixSphere/SelfHBOddRow.lean) and [even](HarmonicMap/SixSphere/SelfHBEvenRow.lean) integrals use exactly the 10.81x and 0.42 charges in (4G.1).
- [The two lowering norms](HarmonicMap/SixSphere/SelfHBLowering.lean) agree on the closed interval. [The estimate (SC3)](HarmonicMap/SixSphere/SelfHBShift.lean) uses these equalities for the two charges and keeps the signed vector expressions inside the shifted squares. [The even comparison](HarmonicMap/SixSphere/SelfHBEvenComplete.lean) includes the second part of (EC2) and the spherical charge with coefficient g + δ₀. It retains the continuous cubic witness and the signed shift in (EC1). For III.6A.1 set δ₀ = 0.05 + 0.19p² and c = max (40m − 6.72) 0. The separate parameter δ in the matrix term is the signed multiplier in (4G.1).
- [Both odd pairings](HarmonicMap/SixSphere/SelfHBMatched.lean) use K = 54S₀. The 2.40 mass term pays for (OC1). [The odd comparison at zero and two](HarmonicMap/SixSphere/SelfHBOddTotal.lean) uses (FO3) once and cancels the weighted mean term from (OC2). [The full odd comparison](HarmonicMap/SixSphere/SelfHBOddComplete.lean) cancels the remaining quadratic potential and H(g) mean cost against the first mode. It retains the three absolute integrated adjacent pairings, the signed mean and matrix interactions, the zonal cubic charge and the shifted cubic square.
- Independent source reviews found no coefficient, parity, shift or witness mismatch. An inaccurate pointer in the odd potential proof was corrected to (OC3) and (OC4). The full FI25 term matches the even charge. The 5 times the squared norm on the left is reserved for (AW2). The hypotheses on the frame come from [the strong alternative](HarmonicMap/SixSphere/SelfWSAlternative.lean) with s₀ = D.s, w = spread x − (1 − x₇)²/6 and ℓ = x₇. Use [the frame calculation](HarmonicMap/SixSphere/SelfWSMatched.lean) for the bound on α₇² and the two moment inequalities.

The 12,598-job build passed with only the three pre-existing warnings. All 3,887 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **32,635** project constants in **3,041** modules with zero unsafe or partial skips. The traversal of **92,590** constants found only the three standard axioms.

### III.4F.3, III.5B–D and III.5H.1 · Spherical contributions in the strong target · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) adds 35 public theorems in 34 new modules and two newly exported helpers in [SelfModeVectorProjection](HarmonicMap/SixSphere/SelfModeVectorProjection.lean). Both proofs are unchanged.

- [The identity (WH9)](HarmonicMap/SixSphere/SelfHBOneSplit.lean) retains both shifts, the two mean terms and the lowering factors 12 and 15. [The odd correction](HarmonicMap/SixSphere/SelfHBOddCorrection.lean) identifies the remaining terms from (XO). [The reflected profiles](HarmonicMap/SixSphere/SelfHBRoundProfile.lean) and [their integrals](HarmonicMap/SixSphere/SelfHBColumnMatch.lean) match the projected displacement and scaled derivative on each angular column except degree one of the odd round sector. The subtracted position has a nonzero projection in that exceptional case.
- [The even round estimate](HarmonicMap/SixSphere/SelfHBEvenRound.lean) contains the first three angular columns, 36 times the cubic mass and the energy from angular degree four onward. Here a₀ is the full multiplier a, b is g + 0.05 + 0.19p² and δ is c = max (40m − 6.72) 0. [The spectral estimate](HarmonicMap/SixSphere/SelfHBEvenSpectrum.lean) proves the cubic bound directly on the round series before passing to angular energies. [The zero column](HarmonicMap/SixSphere/SelfHBZeroRound.lean) removes the quadratic contribution 14 · (3/16) |b|² to give the energy of the residual in (SC3). [The first column](HarmonicMap/SixSphere/SelfHBFirstRound.lean) identifies the 1/6 Frobenius normalization in the mass and kinetic terms of (OC4).
- [The odd round estimate](HarmonicMap/SixSphere/SelfHBOddRound.lean) pays for the zonal series in (FO3) and the quadratic charge in (OC1) while retaining the full energy on angular degrees 4, 6, … . The degree-five rate is 51 against eigenvalue 50. [The remaining series](HarmonicMap/SixSphere/SelfHBOddTail.lean) is summable by comparison with the same reflection mass.
- Independent review found the low odd inequality discarded the reserve needed by (HT). [The strengthened mass inequality](HarmonicMap/SixSphere/SelfHBTwoOddMass.lean) and [joint allocation](HarmonicMap/SixSphere/SelfHBTwoOddFull.lean) now keep the higher columns. The reviewer confirmed the repair in both six-coordinate statements, the projection signs and normalizations, and the direct cubic payment. A source pointer on the linear mode was corrected to (OC4). The odd round and odd angular contribution at degree five and above still requires (RE12).

The 12,666-job build passed with only the three pre-existing warnings. All 3,924 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **33,146** project constants in **3,075** modules with zero unsafe or partial skips. The traversal of **93,104** constants found only the three standard axioms.

### III.3B.3, III.5B–D and III.6A–B · The full spherical comparison · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) adds 49 public theorems in 46 modules and [seven definitions](HarmonicMap/Defs/SelfHR.lean). [The new alternative](HarmonicMap/SixSphere/SelfHRAlternative.lean) is a consequence of stability, smoothness and nonconstancy alone. In its second branch the same singular frame satisfies the bounds of (G19) and the latitude inequality `selfHRBalance`. This branch still needs to be excluded.

- [The highest angular mode in degree five](HarmonicMap/SixSphere/SelfHBTopFive.lean) lies in the kernel of the axial lowering operator. [The row estimate](HarmonicMap/SixSphere/SelfHRFive.lean) therefore pays 30 on that angular mode and retains 18.8 on degree one. [The odd target inequality](HarmonicMap/SixSphere/SelfHROdd.lean) keeps the odd angular tail and the full first column with the even round coefficients zero. [The joint estimate](HarmonicMap/SixSphere/SelfHRRound.lean) uses the three reserves for both latitude parities. [The integral identity](HarmonicMap/SixSphere/SelfHRIntegral.lean) also supplies almost-everywhere convergence.
- [Separation](HarmonicMap/SixSphere/SelfHRSeparate.lean) uses the leading polynomial and orthogonality to the lower terms. [The coefficient identification](HarmonicMap/SixSphere/SelfHRCoefficient.lean) and [the three low projections](HarmonicMap/SixSphere/SelfHRLow.lean) recover the first angular matrix of the original odd map. The factor is √6 on each unscaled angular moment. [Centering](HarmonicMap/SixSphere/SelfHRCenter.lean) proves T₁ = 0 and the three translations in (DE5). [The signed comparison](HarmonicMap/SixSphere/SelfHRSigned.lean) keeps the 11.68 square and signed diagonal, with the shifted fifth coefficient at 18.8 and the entire remaining shifted norm at 50.4. The latter step uses [the floor on the eigenvalues](HarmonicMap/SixSphere/SelfHRFloor.lean), so no explicit higher radial polynomials are needed.
- [The full comparison](HarmonicMap/SixSphere/SelfHRComparison.lean) preserves both mean penalties, −tK and a single −0.0165tl. [The frame specialization](HarmonicMap/SixSphere/SelfHRFrame.lean) uses a, g + 0.05 + 0.19p² and c as Lean’s a₀, b₀ and δ. The earlier [moment lemma](HarmonicMap/SixSphere/SelfMomentBound.lean) gives σ ≤ 0.60g < 1. [The cubic charge](HarmonicMap/SixSphere/SelfHRCubic.lean) can spend 36a on the height-odd angular cubic for (HT3) and (OC1). This is separate from the round cubic in angular degree one.
- Independent review checked the coefficient signs, the shift of the original link, both high series and the unchanged scalar constraints in the alternative. All 99/128 bindings now specify real division. A description of the weak spherical block was corrected. Only its scalar mean penalty remains. The new inequality still requires the angular estimates under the integral and the completions in (FL3).

The 12,760-job build passed with only the three pre-existing warnings. All 3,980 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **34,093** project constants in **3,122** modules with zero unsafe or partial skips. The traversal of **94,086** constants found only the three standard axioms.

### III.4G.4 and III.5B–H · Angular reduction in the original frame · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) adds 73 public theorems in 60 modules. The [nine angular definitions](HarmonicMap/Defs/SelfHD.lean) and [the low form](HarmonicMap/Defs/SelfHDLow.lean) use the original displacement and conformal field. The parity flag is true for a round odd cubic, which is even in height.

- [The latitude inequality](HarmonicMap/SixSphere/SelfHDEffective.lean) eliminates all degrees from four onward through (HT), (HT2) and (HT3). The derivative transfer contributes an integrable correction of integral zero. The high representatives disappear before integration. [The degree-three estimate](HarmonicMap/SixSphere/SelfHDCubicLink.lean) uses the height-odd 36a exactly once. The separate round cubic of angular degree one stays in (RE12).
- [Reflection](HarmonicMap/SixSphere/SelfHDPolar.lean) recovers the two original trial and adjacent integrals. The derivative has the opposite parity. [The spread](HarmonicMap/SixSphere/SelfHDSpread.lean), [the high cost](HarmonicMap/SixSphere/SelfHDHigh.lean) and [the lowering cost](HarmonicMap/SixSphere/SelfHDTwo.lean) supply the other integral identities. [The result](HarmonicMap/SixSphere/SelfHDComparison.lean) keeps the linear shift, both low forms, the 19 + 41σ charge on the odd cubic and 2.13 times the two angular tails starting at degree three.
- [First-mode coupling](HarmonicMap/SixSphere/SelfHDOne.lean) and [the mean identity](HarmonicMap/SixSphere/SelfHDMean.lean) identify the projected fields including the exact positive difference between the odd kinetic coefficients. [Expansion in the radius](HarmonicMap/SixSphere/SelfHDCoeffs.lean) preserves all three signed pairs. [The odd comparison](HarmonicMap/SixSphere/SelfHJOdd.lean) pays them by their absolute values. [The mixed term](HarmonicMap/SixSphere/SelfHJPair.lean) uses the actual multiplier, the 10.81 and 0.42 charges and the two 2.13 charges, and restores the original odd trace.
- [The even estimate](HarmonicMap/SixSphere/SelfHJEven.lean) removes the auxiliary cubic witness. It retains the signed (EC1) shift and the pairs starting at degrees zero and one. [The shifted mean](HarmonicMap/SixSphere/SelfHJShift.lean) uses the original two residuals of (XO), retaining the signed pairing of the mean and the quadratic. The scalar and integral cancellations between these three results and the latitude alternative still need to be formalized.
- Independent statement reviews checked the original integrals, both parity signs, projection witnesses, constants and all four remaining signed interactions against the source. Three comments were corrected to specify height parity and the locations of the odd trace and the mixed term. There were no outstanding mathematical findings in this group.

The 12,884-job build passed with only the three pre-existing warnings. All 4,063 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **35,399** project constants in **3,184** modules with zero unsafe or partial skips. The traversal of **95,394** constants found only the three standard axioms.

### III.5H and III.6A · The signed meridional terms · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) adds 81 public theorems in 53 modules. The eight files of auxiliary definitions add 39 entries.

- [The combined inequality](HarmonicMap/Defs/SelfHK.lean) retains the angular penalty, both adjacent pairs, the negative cubic shift, and the mean–quadratic interaction. [The cancellation](HarmonicMap/SixSphere/SelfHKJoin.lean) uses the same frame in all three estimates. [The scalar reduction](HarmonicMap/SixSphere/SelfHKFL.lean) and [the frame comparison](HarmonicMap/SixSphere/SelfHKFrame.lean) give [the alternative](HarmonicMap/SixSphere/SelfHKAlternative.lean) for a nonconstant stable smooth link. The nonisometric branch retains all the preceding frame estimates.
- [The coefficients](HarmonicMap/SixSphere/SelfLACoefficients.lean) include the radial divergence identity. [The first pair](HarmonicMap/SixSphere/SelfLAZeroLink.lean) proves the integral split of (EC6). Only the fixed linear field moves the derivative off the mean. The sign in the varying trace is h₀ minus the trace deficit.
- [Polarization](HarmonicMap/SixSphere/SelfLAEV.lean) proves (EV8) by the ladder identity in degrees one and two. [The diagonal cases](HarmonicMap/SixSphere/SelfLAEC.lean) give all of (EC4) with the Frobenius norm and the sum of the six squared component norms. [The lowering coordinates](HarmonicMap/SixSphere/SelfLACoordinates.lean) include the negative skew sign.
- [The cubic correction](HarmonicMap/SixSphere/SelfLBECFive.lean) is subtracted from the symmetric product in (EC5). [Both other inputs](HarmonicMap/SixSphere/SelfLBFull.lean) use the same moment matrix. [The signed integral](HarmonicMap/SixSphere/SelfLBLink.lean) identifies the fixed and varying [sources](HarmonicMap/Defs/SelfLBPair.lean). The fixed part uses the weighted derivative of Γ. The varying part places the derivative on the quadratic. The interaction with the mean and the shifted squares still have to be added in (EV9).
- Independent statement reviews accepted the combined inequality, both signed integrals, the normalization of all three products, the order of the two cross terms and the derivative placements through [the dual form](main.tex#L19062). The six rows with the derivative on the variable coefficients in (6A.3) remain to be derived.

The 13,006-job build passed with only the three pre-existing warnings. All 4,183 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **36,872** project constants in **3,245** modules with zero unsafe or partial skips. The traversal of **96,868** constants found only the three standard axioms.

### III.6A.5 and III.6B.1 · The six rows and the projected high mean · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) adds 71 public theorems in 51 modules. Six files of auxiliary definitions add 36 entries.

- [The fixed source](HarmonicMap/SixSphere/SelfLCLink.lean) identifies (EV9) for the actual smooth link and both lowering fields. The integrated derivative of the shift contributes the negative polynomial in y. [The two constant terms](HarmonicMap/SixSphere/SelfLCCollect.lean) use the exact mean square 0.2275‖b‖² − 0.4⟪b,v⟫ + ‖v‖² and moment 31/385.
- [The varying source](HarmonicMap/Defs/SelfLD.lean) separates all six rows in table (6A.3). [The common integral](HarmonicMap/SixSphere/SelfLDLink.lean) uses the weighted derivative of the cubic multiplier on the linear side. [The dual placement](HarmonicMap/SixSphere/SelfLDDeriv.lean) reverses the derivative column. [The revised bound](HarmonicMap/SixSphere/SelfLDBalance.lean) follows from `selfHKBalance` by equality of the even terms, with the scalar and first-mode terms unchanged.
- [The projected bound](HarmonicMap/SixSphere/SelfLEOne.lean) uses [the dual matrix estimate](HarmonicMap/SixSphere/SelfLEMatrix.lean) and the projection off 1 and x with coefficient 147/4. [The full application](HarmonicMap/SixSphere/SelfLFEV.lean) uses the frame and actual smooth-link moments. It transfers the derivative off the average, keeps the signed polynomial pairing, and subtracts the projected cost from the full two-column cost before multiplying by −g/(4C). The result includes g = 0.
- [The weighted bound](HarmonicMap/SixSphere/SelfLECommon.lean) proves (6B.1) for each even scalar entry orthogonal to r. The gap estimates follow from (AX6). [The scalar transfer](HarmonicMap/SixSphere/SelfLFTransfer.lean) and [squared norm](HarmonicMap/SixSphere/SelfLFSquare.lean) allow any derivative multiplier affine in squared height.

Independent source reviews passed for each group. Two comment references were corrected, and a new matrix continuity helper was renamed `self_le_mat_entry` to preserve the earlier `self_le_entry`. The projection term has yet to be used in (6B.6). The column expansion into the Wᵢ integrals, the polynomial comparisons in (EV2) and the subsequent eliminations are separate obligations.

The 13,120-job build passed with only the three pre-existing warnings. All 4,290 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **38,196** project constants in **3,302** modules with zero unsafe or partial skips. The traversal of **98,193** constants found only the three standard axioms.

### III.6B.1 and III.6C.1 · Eliminating the high mean · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) adds 50 public theorems in 46 modules and 20 auxiliary definitions in four files.

- [The three radial comparisons](HarmonicMap/Defs/SelfLG.lean) use the radius as polynomial variable. [The scalar identity](HarmonicMap/SixSphere/SelfLGSquare.lean) gives the potential of (6C.1), including the derivative of C. The [trace](HarmonicMap/SixSphere/SelfLGTrace.lean), [symmetric](HarmonicMap/SixSphere/SelfLGSym.lean) and [skew](HarmonicMap/SixSphere/SelfLGSkew.lean) inequalities use degree-24 Bernstein coefficients. [The application](HarmonicMap/SixSphere/SelfLGEV.lean) sums all entries with the dual weights and applies (6B.1). [The projected bound](HarmonicMap/SixSphere/SelfLGHigh.lean) multiplies by −g/(4C) and retains the signed contribution from the polynomial mean.
- [The angular quadratic](HarmonicMap/SixSphere/SelfLHLink.lean) gives (EV3). The scalar gap applies after multiplying by r and removing both low modes. Summing over the degree-two angular space and six target coordinates keeps the exact correction of 14 times the squared second moment. [The residual mean](HarmonicMap/SixSphere/SelfLHMean.lean) separately has gap 36.
- [The constant matrix](HarmonicMap/SixSphere/SelfLILink.lean) gives (EV4). The two affine approximations used for orthogonality are −1/33 + 6x/11 and 1.009 − 0.54x. The estimates use the trace bound 0.0203 and the operator bound 0.1203p.
- [The high-mean elimination](HarmonicMap/SixSphere/SelfLJBalance.lean) starts with the matched frame and the III.6A comparison. The result holds for every admissible choice in (6B.2). It retains both signed polynomial terms, both projection corrections, and the price in (6B.3). The scalar part and the first spherical mode are unchanged. The remaining even terms include the degree-two quadratic, its sources and the linear fields.

Independent reviews passed by source inspection. All 75 Bernstein coefficients were recomputed independently, with the least normalized coefficients at 16, 12 and 24. The four constants before rounding in (EV4) were 6.56184945, 35.587596, 10.85263005 and 3.075096. Three comment descriptions were clarified. The definition of the slice F was restored in the new even expression before integration. Choosing the weights and verifying (6B.2) remain downstream obligations.

The 13,224-job build passed with only the three pre-existing warnings. All 4,360 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **39,304** project constants in **3,352** modules with zero unsafe or partial skips. The traversal of **99,308** constants found only the three standard axioms.

### III.6B.2 and III.7B.1 · The second angular mode and (FI1) · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) adds 62 public theorems in 57 modules and 36 auxiliary definitions in eight files.

- [The scalar estimate](HarmonicMap/SixSphere/SelfLKFive.lean) gives (EV5). For the ordinary gradient, [the two tests for the singular term](HarmonicMap/SixSphere/SelfLKInverse.lean) and the radial gap give the same block as projection onto s. The first two transformed squares pay for the mixed terms with degrees four and six. The moment of rQ retains three quarters of the low square.
- [The Hilbert space estimate](HarmonicMap/SixSphere/SelfLLSubspace.lean) sums over a finite angular subspace. The [three-column estimate](HarmonicMap/SixSphere/SelfLMFive.lean) applies the same maps to the field, derivative and rQ moment. It uses h = 14 in the lowering column. [The full comparison](HarmonicMap/SixSphere/SelfLMBalance.lean) uses the budget (6B.2), 0 < τ < 6.1136 and positivity of W on Y. Positivity on A and N follows from the slopes. The tangent correction uses g + δ, with δ₁ kept in the original budget.
- [The inverse bound](HarmonicMap/SixSphere/SelfLOProfile.lean) gives (EV6) on a continuous profile in the finite angular subspace. [The block estimate](HarmonicMap/SixSphere/SelfLOBlock.lean) includes the high modes using L ≤ D. The profile may use any block meeting the stated inequalities.
- [The smaller forms](HarmonicMap/SixSphere/SelfLPTable.lean) give (FI1) at τ = 0.8 for 0 ≤ p ≤ 1, 0 ≤ g ≤ 8.6 and 0 ≤ δ ≤ 0.30. The [exact moments](HarmonicMap/SixSphere/SelfLNMoments.lean) give the coefficients −M√147/112 and 0.815625M. [The correction](HarmonicMap/SixSphere/SelfLNDeductionBound.lean) uses W ≥ 95. Both low diagonals reserve 0.015 to cover the error in the mixed entry.
- [The common-frame alternative](HarmonicMap/SixSphere/SelfLPAlternative.lean) retains the isometry branch and the earlier estimates. In the other branch it adds the comparison at (EV5), the one at (FI1), and the bound g < 5/3. Both sources remain signed.

Independent reviews by inspection passed the scalar and angular estimates, (EV6), the three rows of (FI1), the transfer of the weights and the preservation of the singular frame. A redundant condition on the second slope was removed from the full comparison and proved from the first. The reviewer checked W ≥ 95.0588 on the Y row. The specific parameters of (FI2) and the remaining weight budget require further proofs.

The 13,354-job build passed with only the three pre-existing warnings. All 4,458 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **40,154** project constants in **3,417** modules with zero unsafe or partial skips. The traversal of **100,158** constants found only the three standard axioms.

### III.6B.3 and III.7B.1 · The inverse costs and the angular part of (EV7) · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) adds 74 public theorems in 57 modules and 38 auxiliary definitions in seven files.

- [The inverse table](HarmonicMap/SixSphere/SelfLQTable.lean) proves (FI2) for 0 ≤ p < 1, 0 ≤ g < 5/3, m < 0.243 and the specified δ and c. The [two-source completion](HarmonicMap/SixSphere/SelfLRSources.lean) uses a general real Hilbert space. Project onto the normalized modes of degree zero, two and four. Split the higher modes with L on the varying source and the smaller reserves 2, 2, 8 on the fixed source.
- [The source identities](HarmonicMap/SixSphere/SelfLSIdentities.lean) and [the inverse calculation](HarmonicMap/SixSphere/SelfLTSources.lean) separate the lowering, raising and six tangential components. The signed term uses the shift with factor −1/2. Both costs occur with factor −1/4 in [the reduced comparison](HarmonicMap/Defs/SelfLTBalance.lean). [The alternative](HarmonicMap/SixSphere/SelfLTAlternative.lean) carries this comparison on the same singular frame, deriving the width restriction from the earlier spread bound.
- [The direction bounds](HarmonicMap/SixSphere/SelfLUPoint.lean) use the six squared weights of (6B.4). [The radial comparison](HarmonicMap/SixSphere/SelfLUBound.lean) applies them once pointwise and once after projection onto the constants. [The two columns](HarmonicMap/SixSphere/SelfLVBound.lean) recover the actual varying source (6A.3), including its height factor. This bounds the cost before multiplication by 1/4. The caller specializes g to 20‖b‖² + 280‖v‖².

Independent inspection passed the 34 modules through the reduced alternative and the 23 modules of the angular estimate. The reviewer checked the shift, reserves, unchanged frame, derivative coefficients, and the final skew weight 0.30 covering 1/4. The radial estimates (6B.5), transfer of the derivative onto the shift and numerical estimates for (EV10) are separate obligations.

The 13,482-job build passed with only the three pre-existing warnings. All 4,570 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **41,273** project constants in **3,481** modules with zero unsafe or partial skips. The traversal of **101,303** constants found only the three standard axioms.

### III.6B.3 and III.6C.2–3 · The varying quadratic cost · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) adds 72 public theorems in 61 modules and 31 auxiliary definitions in six files.

- [The scalar transfer](HarmonicMap/SixSphere/SelfLWRow.lean) handles the signed height, the radius and the derivative of the multiplier ν. [The projection test](HarmonicMap/SixSphere/SelfLXProjection.lean) uses the twelve shifts in [III.6C.2](main.tex#L19676). Exact moment estimates bound the norm after removing a multiple of the radius. The coefficient of the first moment is negative in each certificate, so its lower bound suffices.
- [The derivative bounds](HarmonicMap/SixSphere/SelfLYDerivative.lean) and four degree-24 tests give the potential comparisons. The [full integral](HarmonicMap/SixSphere/SelfLZMass.lean) and [squared mean](HarmonicMap/SixSphere/SelfLZMean.lean) give separate bounds, each with both input directions.
- [The six entries](HarmonicMap/SixSphere/SelfMCEntries.lean) agree on the entire height interval. Summation in the Frobenius norm gives [the full estimate](HarmonicMap/SixSphere/SelfMDMass.lean) and [the projected estimate](HarmonicMap/SixSphere/SelfMDMean.lean). [The link bound](HarmonicMap/SixSphere/SelfMDEV.lean) uses the orthogonality of all three linear profiles. [The alternative](HarmonicMap/SixSphere/SelfMDAlternative.lean) adds [the comparison after (EV7)](HarmonicMap/Defs/SelfMDBalance.lean), keeping both free weights independent.

Independent inspection confirmed the signs, projection shifts, dual weights and the four test constants 89, 34, 96 and 184. It also confirmed the two inverse costs and the three excess weights of (FI2), the single factor g/4 including g = 0, the signed shift and the unchanged frame. The targeted build through `isometry_or_md_self` passed 13,369 jobs.

### III.6B.4 · Removing fractions of the mean pairing · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) adds 19 public theorems in 17 modules and seven definitions in two files.

- [The two input directions](HarmonicMap/SixSphere/SelfMEColumn.lean) use the earlier completion with coefficient C divided by the corresponding angular weight. [The three rows](HarmonicMap/SixSphere/SelfMEPoint.lean) use the negative of the third fraction because the skew action is subtracted. No step divides by g.
- [Projected coefficients](HarmonicMap/SixSphere/SelfMEProjection.lean) have the original constant and centered quadratic moments, including after a continuous linear test. [The integrated bound](HarmonicMap/SixSphere/SelfMECredit.lean) applies (6B.6) before evaluating [the low polynomial norm](HarmonicMap/SixSphere/SelfMFNorm.lean) as ‖m₁‖² + 3‖b‖²/16.
- [The comparison](HarmonicMap/Defs/SelfMFBalance.lean) keeps the complementary fraction on both each profile and its weighted derivative. [The alternative](HarmonicMap/SixSphere/SelfMFAlternative.lean) carries the new comparison and all prior conditions on the same frame. Independent inspection confirmed the reciprocal weights, single use of the projection credit, exact norm, signs and retained costs. Only the first source of (FL2) is accounted for here, still paired in the derivative representation.

### III.6B.4 · Interaction of the third and fifth coefficients · 2026-12-30 UTC

The [ledger](#consolidated-axiom-probe-ledger) adds 14 public theorems in 12 modules and eight definitions in one file.

- [Integration by parts](HarmonicMap/SixSphere/SelfMGParts.lean) uses the weighted derivative of the third mode in the height measure. [The exact decomposition](HarmonicMap/SixSphere/SelfMGIdentity.lean) leaves the multiple −128r/891 before normalization. [The polarized row](HarmonicMap/SixSphere/SelfMGRow.lean) drops it by orthogonality.
- [The shifted profile](HarmonicMap/SixSphere/SelfMGShift.lean) stays centered and even. [The scalar bound](HarmonicMap/SixSphere/SelfMGET.lean) tests the basic form at the minimizing multiple of the third mode. [The matrix bound](HarmonicMap/SixSphere/SelfMGMatrix.lean) sums entrywise. [The smooth-link estimate](HarmonicMap/SixSphere/SelfMGLink.lean) applies this to each of the three profiles.

Independent inspection confirmed (ET2), the negative mixed coefficient, the normalization in (RE12), and the profile assumptions for the smooth link. The fifth coefficient here is centered. The offset +ψ₅D in [the earlier first-mode comparison](HarmonicMap/Defs/SelfHR.lean#L134) is still separate.

The 13,680-job build passed with only the three pre-existing warnings. All 4,721 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **43,280** project constants in **3,580** modules with zero unsafe or partial skips. The traversal of **103,311** constants found only the three standard axioms.

### III.7A.1 and III.7C.1 · Fixed costs and the three integrated rows · 2026-12-30 UTC

This group adds 44 public theorems in 44 modules and 16 definitions in six files. The [ledger](#consolidated-axiom-probe-ledger) gives the individual names.

- [Two-vector estimates](HarmonicMap/SixSphere/SelfMHVectors.lean) and the two moment inequalities imply (FR4). The [cost constraint](HarmonicMap/SixSphere/SelfMHBudget.lean) retains the stated margin over C + C₀. The [fixed comparison](HarmonicMap/SixSphere/SelfMHAlternative.lean) sets the weights to 1.5 and 2 and uses the fractions .16, 0, 0.
- [The parameters](HarmonicMap/SixSphere/SelfMIAlternative.lean) use the same singular values for t and the costs. The [joint correction](HarmonicMap/SixSphere/SelfMIMuCost.lean) is below .62. [The skew](HarmonicMap/SixSphere/SelfMIFI5.lean), [symmetric](HarmonicMap/SixSphere/SelfMIFI6.lean) and [trace](HarmonicMap/SixSphere/SelfMIFI7.lean) potentials are bounded at each radius.
- [The integrated shift](HarmonicMap/SixSphere/SelfMJIntegral.lean) keeps the signed trace and symmetric linear contributions and the constant offset. [The price identity](HarmonicMap/SixSphere/SelfMJCharge.lean) uses both inverse charges exactly once. [The resulting comparison](HarmonicMap/SixSphere/SelfMJAlternative.lean) holds for every lower bound on H in (FI7).

Independent inspection confirmed the frame, coefficients and signs, including the mixed term for the two symmetric matrices. The integral comments now distinguish the signed height law from the squared height in the potentials. The targeted builds passed 13,451 and 13,529 jobs.

### III.7C.2–4 · Positive coefficients for the final radial comparison · 2026-12-30 UTC

This group adds 58 public theorems in 43 modules and 11 definitions in five files.

- [The skew bound](HarmonicMap/SixSphere/SelfMKSkew.lean) gives 18.5 and [its Schur complement](HarmonicMap/SixSphere/SelfMKSkewBlock.lean) is at least 25. [Both Bernstein identities](HarmonicMap/SixSphere/SelfMLFI29.lean) use the same five polynomials. All 28 quadratic tests retain the .623 margin. [The choice of H](HarmonicMap/SixSphere/SelfMLBalance.lean) gives (FI28).
- [The symmetric minimum](HarmonicMap/SixSphere/SelfMMMin.lean) uses both endpoints of q and the reciprocal chord. [The four tests for (FR5)](HarmonicMap/SixSphere/SelfMNAffine.lean) follow the revised source. [The last quadratic](HarmonicMap/SixSphere/SelfMNQuadratic.lean) yields [the mass estimate](HarmonicMap/SixSphere/SelfMNFRThree.lean). [The strict Schur estimate](HarmonicMap/SixSphere/SelfMNSymBlock.lean) cancels the product of the mixed coefficients before bounding the remaining terms.
- [The resulting alternative](HarmonicMap/SixSphere/SelfMNAlternative.lean) keeps all the previous estimates. Its new conclusion includes the range of the trace coefficient, the symmetric mass bound and the strict inequality Q_R > 10t.

Independent review confirmed the common Bernstein coefficients, all endpoint checks, the two weak-moment charges and the use of the actual quotient. The targeted builds passed 13,575 and 13,629 jobs. This proves admissibility of the coefficients. The projected source terms and the final completion in (FL3) are still outstanding.

The 13,876-job build passed with only the three pre-existing warnings. All 4,850 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **44,039** project constants in **3,678** modules with zero unsafe or partial skips. The traversal of **104,070** constants found only the three standard axioms.

### III.6B.4 and III.7A.2 · Finite comparison and the mean terms · 2026-12-30 UTC

- [The diagonal cubic](HarmonicMap/SixSphere/SelfMOLink.lean) acts on the centered trace and symmetric trace-free matrix. [The radial completion](HarmonicMap/SixSphere/SelfMPLink.lean) retains the constant shift on degree five and the orthogonal complement. [The exact remainder](HarmonicMap/SixSphere/SelfMQTail.lean) is the unprojected mass of the constant after removing the two signed modes.
- [The weighted derivative](HarmonicMap/SixSphere/SelfMQStar.lean) and [the continuous source](HarmonicMap/SixSphere/SelfMRSource.lean) give the three profiles in (FL2). [The derivative transfer](HarmonicMap/SixSphere/SelfMSParts.lean) and [the signed pairing](HarmonicMap/SixSphere/SelfMTLink.lean) apply before [the fixed comparison](HarmonicMap/SixSphere/SelfMUBalance.lean). Independent inspection confirmed that the .84 multiplier occurs only on the low trace and its derivative, that the strong mean is unshifted, and that the fixed charges and the two signed corrections occur once.
- [The alternative](HarmonicMap/SixSphere/SelfMUAlternative.lean) supplies the comparison for the actual smooth link and preserves the prior frame data. [The strong estimate](HarmonicMap/SixSphere/SelfMVStrong.lean) has a signed parameter between 2.04 and 3.60. Multiplying by a gives the estimate for t times the strong penalty. [The weak estimate](HarmonicMap/SixSphere/SelfMWWeak.lean) covers all three ranges. Independent review confirmed the latitude contributions and the positive endpoint determinants for (FI11).

### III.7B.2–3 · Signed inputs and the fixed inverse · 2026-12-30 UTC

- [Ten radius polynomials](HarmonicMap/Defs/SelfMYProfiles.lean) represent the two inputs to each matrix row and both terms of the scalar lowering row. [The radius reduction](HarmonicMap/SixSphere/SelfMYExpand.lean) retains the differentiated contribution of the multiplier. [Integration](HarmonicMap/SixSphere/SelfMYIntegral.lean) uses the earlier exact moment recurrence and yields rational affine expressions in π. All six matrix remainder bounds in (7B.1) follow by subtracting the squared signed projections from the full mass. [The transfer lemma](HarmonicMap/SixSphere/SelfMYTransfer.lean) works in the actual height law.
- [The four vector sources](HarmonicMap/SixSphere/SelfMZData.lean) retain the same signed witnesses for the inverse cost and the minimizing shift. The scalar source subtracts the trace term, with tail bounds h₀ times .00128 and .00088. [The fixed inverse](HarmonicMap/SixSphere/SelfMXFixed.lean) can use q = min(g,.70) while the cross term retains g. [The signed gain](HarmonicMap/SixSphere/SelfMXGain.lean) gives the diagonal inequality for the first lowering row, including zero spread.
- Independent review matched the profiles to (EV9) and (7B.1), including 1 / √120, √5 / 6 and the sign of h₀. The six separately computed tail norms are approximately 1.8460, 1.2080, 4.3365, .3124, .7304 and .6813. The two unscaled trace tails have norms .0012694 and .00087545. The height hypothesis follows from the alternative by `self_angular_mean`. The cost and the signed gain still need to be applied to the three angular columns.

The integration above adds 113 public theorems across 86 modules and 44 definitions in ten files.

The 14,068-job build passed with only the three pre-existing warnings. All 5,007 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **46,299** project constants in **3,774** modules with zero unsafe or partial skips. The traversal of **106,332** constants found only the three standard axioms.

### III.7B.3–5 · Joint square, signed shift and projection tables · 2026-12-30 UTC

- [The clipped columns](HarmonicMap/SixSphere/SelfNAClip.lean) and [the full parameter intervals](HarmonicMap/SixSphere/SelfNAFull.lean) distinguish the fixed charge from the minimizing shift. [The fixed estimate](HarmonicMap/SixSphere/SelfNEFixed.lean) gives (FI12) and (FR26) with the joint completion (7B.2). The independent review recomputed the three chord decrements and checked the unshifted mean and the sign of the gain.
- The first summation used common coefficients. [The axis-dependent form](HarmonicMap/SixSphere/SelfNEAxes.lean) preserves the three terms on each axis for the square in III.7D.3. This version was reviewed separately.
- [The signed coefficients](HarmonicMap/SixSphere/SelfNGSigned.lean) use the actual g throughout (FI13) and have a common witness for the polynomial and weighted derivative. The independent review checked all 24 intervals, including the second elimination for the raising component.
- [The radial transfer](HarmonicMap/SixSphere/SelfNHTransfer.lean) applies the squared remainder identity to the [43 polynomials](HarmonicMap/Defs/SelfNHProfiles.lean) in (EV13), (7B.4) and (7B.5). Each `SelfNHRaw` module computes four unnormalized projections and the full square. Its `SelfNHBound` partner checks the signed intervals and the residual mass. Independent checks compared the polynomial inputs, derivative sign and every table entry.
- [The low trace](HarmonicMap/SixSphere/SelfNILowTrace.lean), [the low matrix rows](HarmonicMap/SixSphere/SelfNILowMatrix.lean) and [the six high rows](HarmonicMap/SixSphere/SelfNKHigh.lean) give the angular products. [The shifted columns](HarmonicMap/SixSphere/SelfNMRow.lean) retain degrees three, five and seven and a norm estimate on the rest.

### III.7B.6–8 · Sources in (FL2) · 2026-12-30 UTC

- [The scalar projection](HarmonicMap/SixSphere/SelfNPTrace.lean) gives (FI14) and (7B.7) for the trace after subtracting 2u h₀. It uses the actual g in the shift and 20‖b‖² + 280‖v‖² for the price. The calling argument must identify these values. The .017067 C charge remains separate. Independent inspection confirmed the .84 multiplier, the factor √5/6, and both orders of the mixed input.
- [The ordered products](HarmonicMap/Defs/SelfNR.lean) keep the two orders separate until [regrouping](HarmonicMap/SixSphere/SelfNTGroup.lean). Independent audit confirmed the 84 ordered dot product enclosures, the reversed indices in (EV8), and the lowering sign.
- [Projected units](HarmonicMap/SixSphere/SelfNTUnits.lean) give the 36 entries. [The radial sum](HarmonicMap/SixSphere/SelfNTJoin.lean) retains a matrix of upper bounds on individual norms. [Degree seven](HarmonicMap/SixSphere/SelfNUMode.lean) and [higher degrees](HarmonicMap/SixSphere/SelfNUHigher.lean) are [combined by orthogonality](HarmonicMap/SixSphere/SelfNUClose.lean). This controls the squared Frobenius mass on both orders of the off-diagonal pairs.
- [The matrix theorem](HarmonicMap/SixSphere/SelfNWMatrix.lean) gives (FI15–17) on F_R + 2uS and F_N, on the same pushforward measure as the scalar theorem. Its independent review confirmed the shift and all four low and ten product rows. For (FL3) the symmetric tail still needs the correction (100.8t − 2u)S.
- For III.7D.2, [orthogonal projection](HarmonicMap/SixSphere/SelfNVOrthogonal.lean) gives the sharper factor 1/2 in the revised argument for the diagonal terms. [The tail comparisons](HarmonicMap/SixSphere/SelfNVTails.lean) and [the two quadratic inequalities](HarmonicMap/SixSphere/SelfNVYoung.lean) are the numerical steps in (FI22–23). The two low skew norm estimates and denominator comparison are still required.

The 14,620-job build passed with only the three pre-existing warnings. All 5,452 axiom probes matched. The signature sweep found no changed or removed frozen headline. Historical intermediate changes remain visible in the sweep. The frozen definitions diff and whitespace checks were clean. Only the three existing drafts use `sorryAx` in the direct headline probes, and the proof-only import excludes all three. Kernel replay accepted **55,182** project constants in **4,050** modules with zero unsafe or partial skips. The traversal of **115,224** constants found only the three standard axioms.

### Pending integration · III.7D.1–3 · 2026-12-30 UTC

Targeted builds checked the [signed trace](HarmonicMap/SixSphere/SelfNYSigned.lean) and [cap on u](HarmonicMap/SixSphere/SelfNYJ.lean), the [skew cost](HarmonicMap/SixSphere/SelfNXSkew.lean) and [symmetric remainder](HarmonicMap/SixSphere/SelfNZCost.lean) in (FI21–23). The first review checked both constant shifts, the signs of all three costs and both orders of the matrix entries. The second checked the cubic trace interval, where the local variable m represents the spread, and confirmed the new uncentered mass estimate. [The alignment proof](HarmonicMap/SixSphere/SelfOAAlignment.lean) uses one rate for the norm and all six entries. [The frame specialization](HarmonicMap/SixSphere/SelfOAFrame.lean) identifies both normalizations and handles zero spread. [The parallel estimate](HarmonicMap/SixSphere/SelfOBParallel.lean), [exact projection bound](HarmonicMap/SixSphere/SelfOBNine.lean) and [mixed term](HarmonicMap/SixSphere/SelfOBTest.lean) passed a 6,929-job build. [The numerator decomposition](HarmonicMap/SixSphere/SelfOEFirst.lean) passed with the frame specialization in 7,093 jobs.

At the user pause, [the axis sum](HarmonicMap/SixSphere/SelfOEJoint.lean) passed 6,955 jobs, [the full (FI24) estimate](HarmonicMap/SixSphere/SelfOERow.lean) passed 6,989 and [the original sources](HarmonicMap/SixSphere/SelfOFInverse.lean) passed 7,789. [The balance](HarmonicMap/SixSphere/SelfOGBalance.lean) passed 8,159 jobs. The targeted build of [the smooth alternative](HarmonicMap/SixSphere/SelfOGAlternative.lean) and [the (FI26) conversion](HarmonicMap/SixSphere/SelfOFTwentySix.lean) passed 14,489 jobs. Independent reviews confirmed the reserve sign, both trace coordinates, common witnesses and the same frame. Keep the signed (FR26) contribution through (FS1). It can have either sign.

These local checks remain outside the consolidated axiom ledger below. At resumption integrate the 59 new Self modules (86 theorems) via SelfNYJ, SelfOFTwentySix and SelfOGAlternative and include the 33 new definitions of SelfNY, SelfOB, SelfOE, SelfOF and SelfOG in the local audit. Run full build, name and axiom checks, signature sweep and kernel replay. Continue from `isometry_or_og_self` with (FI10), (FI11) and (FI26) to collect (FS1), then III.8. No pilot freeze or graph changes.

### Consolidated axiom probe ledger

All names have prefix `HarmonicMap.`. The entry point has no theorem of its own. The twelve shared names additional to this table are `angular_inverse_estimates_wide`, `angular_inverse_estimates`, `isInverseMomentConstant_of_wide`, `isInverseMomentConstant_of`, `chi_row_wide`, `chi_row`, `nuDiag_row_wide`, `nuDiag_row`, `exterior_sum_le_nonneg`, `exterior_sum_le`, `oddReserve_ge_nonneg` and `oddReserve_ge`.

| Proof file | Checked declarations |
|---|---|
| [SelfAB](HarmonicMap/SixSphere/SelfAB.lean) | `self_spread_lt_0335`, `self_b_estimates`, `self_energy_lt_050`, `isometry_or_fifth_bounds_self` |
| [SelfABAdjacent](HarmonicMap/SixSphere/SelfABAdjacent.lean) | `self_a_adjacent`, `self_b_adjacent` |
| [SelfABBudget](HarmonicMap/SixSphere/SelfABBudget.lean) | `self_a_budget`, `self_b_budget` |
| [SelfABEven](HarmonicMap/SixSphere/SelfABEven.lean) | `self_a_even`, `self_b_even` |
| [SelfABHeight](HarmonicMap/SixSphere/SelfABHeight.lean) | `self_a_height`, `self_b_height`, `self_ma_height` |
| [SelfABMean](HarmonicMap/SixSphere/SelfABMean.lean) | `self_a_mean`, `self_b_mean` |
| [SelfABPayments](HarmonicMap/SixSphere/SelfABPayments.lean) | `self_a_payments`, `self_b_payments` |
| [SelfABReserve](HarmonicMap/SixSphere/SelfABReserve.lean) | `self_a_reserve`, `self_b_reserve` |
| [SelfAbsorbed](HarmonicMap/SixSphere/SelfAbsorbed.lean) | `self_absorbed_cost` |
| [SelfABTangent](HarmonicMap/SixSphere/SelfABTangent.lean) | `self_a_tangent`, `self_b_tangent` |
| [SelfAdjacent](HarmonicMap/SixSphere/SelfAdjacent.lean) | `self_adjacent` |
| [SelfAdjacentAlgebra](HarmonicMap/SixSphere/SelfAdjacentAlgebra.lean) | `self_adjacent_expand`, `self_adjacent_profiles`, `self_adjacent_constraint` |
| [SelfAdjacentAngular](HarmonicMap/SixSphere/SelfAdjacentAngular.lean) | `self_adjacent_angular` |
| [SelfAdjacentCollect](HarmonicMap/SixSphere/SelfAdjacentCollect.lean) | `self_adjacent_collect` |
| [SelfAdjacentCombine](HarmonicMap/SixSphere/SelfAdjacentCombine.lean) | `self_adjacent_combine` |
| [SelfAdjacentContinuous](HarmonicMap/SixSphere/SelfAdjacentContinuous.lean) | `self_adjacent_integrable`, `self_adjacent_continuous` |
| [SelfAdjacentData](HarmonicMap/SixSphere/SelfAdjacentData.lean) | `self_adjacent_data` |
| [SelfAdjacentIntegral](HarmonicMap/SixSphere/SelfAdjacentIntegral.lean) | `self_adjacent_integral` |
| [SelfAdjacentLength](HarmonicMap/SixSphere/SelfAdjacentLength.lean) | `self_adjacent_length` |
| [SelfAdjacentLinear](HarmonicMap/SixSphere/SelfAdjacentLinear.lean) | `self_adjacent_linear` |
| [SelfAdjacentLines](HarmonicMap/SixSphere/SelfAdjacentLines.lean) | `self_adjacent_lines` |
| [SelfAdjacentMatched](HarmonicMap/SixSphere/SelfAdjacentMatched.lean) | `self_adjacent_matched` |
| [SelfAdjacentMean](HarmonicMap/SixSphere/SelfAdjacentMean.lean) | `self_adjacent_mean` |
| [SelfAdjacentMeridian](HarmonicMap/SixSphere/SelfAdjacentMeridian.lean) | `self_adjacent_meridian` |
| [SelfAdjacentProfile](HarmonicMap/SixSphere/SelfAdjacentProfile.lean) | `self_adjacent_profile` |
| [SelfAdjacentProjected](HarmonicMap/SixSphere/SelfAdjacentProjected.lean) | `self_adjacent_projected` |
| [SelfAdjacentRadial](HarmonicMap/SixSphere/SelfAdjacentRadial.lean) | `self_adjacent_radial` |
| [SelfAdjacentSource](HarmonicMap/SixSphere/SelfAdjacentSource.lean) | `self_adjacent_source` |
| [SelfAdjacentSplit](HarmonicMap/SixSphere/SelfAdjacentSplit.lean) | `self_adjacent_split` |
| [SelfAdjacentSum](HarmonicMap/SixSphere/SelfAdjacentSum.lean) | `self_adjacent_general`, `self_adjacent_sum_of_bounds`, `self_adjacent_sum` |
| [SelfAdjacentTotals](HarmonicMap/SixSphere/SelfAdjacentTotals.lean) | `self_adjacent_totals` |
| [SelfAdjacentTransport](HarmonicMap/SixSphere/SelfAdjacentTransport.lean) | `self_adjacent_frame_inverse`, `self_adjacent_transport` |
| [SelfAdjacentZero](HarmonicMap/SixSphere/SelfAdjacentZero.lean) | `self_adjacent_zero` |
| [SelfAdjusted](HarmonicMap/SixSphere/SelfAdjusted.lean) | `self_adjusted_gc_reserve`, `self_adjusted_gc` |
| [SelfAE](HarmonicMap/SixSphere/SelfAE.lean) | `self_ae` |
| [SelfAFXY](HarmonicMap/SixSphere/SelfAFXY.lean) | `self_af_xy` |
| [SelfAKAngular](HarmonicMap/SixSphere/SelfAKAngular.lean) | `self_ak_angular` |
| [SelfAKApply](HarmonicMap/SixSphere/SelfAKApply.lean) | `self_ak_entry_derivative`, `self_ak_apply` |
| [SelfAKAverage](HarmonicMap/SixSphere/SelfAKAverage.lean) | `self_ak_average_potential`, `self_ak_average`, `self_ak_average_mixed`, `self_ak_average_square`, `self_ak_average_final` |
| [SelfAKBoundary](HarmonicMap/SixSphere/SelfAKBoundary.lean) | `self_ak_boundary` |
| [SelfAKCenter](HarmonicMap/SixSphere/SelfAKCenter.lean) | `self_ak_center_bound`, `self_ak_center_mixed` |
| [SelfAKCenterDerivative](HarmonicMap/SixSphere/SelfAKCenterDerivative.lean) | `self_ak_center_derivative`, `self_ak_gap_trace` |
| [SelfAKCentered](HarmonicMap/SixSphere/SelfAKCentered.lean) | `self_ak_centered` |
| [SelfAKCombine](HarmonicMap/SixSphere/SelfAKCombine.lean) | `self_ak_combine` |
| [SelfAKContinuous](HarmonicMap/SixSphere/SelfAKContinuous.lean) | `self_ak_projection_continuous` |
| [SelfAKCubic](HarmonicMap/SixSphere/SelfAKCubic.lean) | `self_ak_cubic` |
| [SelfAKCubicSquare](HarmonicMap/SixSphere/SelfAKCubicSquare.lean) | `self_ak_cubic_square` |
| [SelfAKDerivative](HarmonicMap/SixSphere/SelfAKDerivative.lean) | `self_ak_derivative` |
| [SelfAKDiagonal](HarmonicMap/SixSphere/SelfAKDiagonal.lean) | `self_ak_skew`, `self_ak_lowering` |
| [SelfAKDiagonalSplit](HarmonicMap/SixSphere/SelfAKDiagonalSplit.lean) | `self_ak_ratio`, `self_ak_diagonal_split`, `self_ak_diagonal_continuous` |
| [SelfAKDot](HarmonicMap/SixSphere/SelfAKDot.lean) | `self_ak_normal`, `self_ak_dot` |
| [SelfAKEigen](HarmonicMap/SixSphere/SelfAKEigen.lean) | `self_ak_eigen_pair`, `self_ak_eigen` |
| [SelfAKEntries](HarmonicMap/SixSphere/SelfAKEntries.lean) | `self_ak_columns`, `self_ak_skew_diag`, `self_ak_entries`, `self_ak_entries_odd`, `self_ak_entries_even` |
| [SelfAKEven](HarmonicMap/SixSphere/SelfAKEven.lean) | `self_ak_eigen_even` |
| [SelfAKEvenCoeff](HarmonicMap/SixSphere/SelfAKEvenCoeff.lean) | `self_ak_even_coeff` |
| [SelfAKEvenCollect](HarmonicMap/SixSphere/SelfAKEvenCollect.lean) | `self_ak_even_collect` |
| [SelfAKEvenComplete](HarmonicMap/SixSphere/SelfAKEvenComplete.lean) | `self_ak_even_complete` |
| [SelfAKEvenContinuous](HarmonicMap/SixSphere/SelfAKEvenContinuous.lean) | `self_ak_even_raw_continuous`, `self_ak_even_bound_continuous` |
| [SelfAKEvenCost](HarmonicMap/SixSphere/SelfAKEvenCost.lean) | `self_ak_even_cost` |
| [SelfAKEvenExpand](HarmonicMap/SixSphere/SelfAKEvenExpand.lean) | `self_ak_constant_pair`, `self_ak_restore`, `self_ak_even_expand` |
| [SelfAKEvenGaps](HarmonicMap/SixSphere/SelfAKEvenGaps.lean) | `self_ak_even_gaps` |
| [SelfAKEvenHeight](HarmonicMap/SixSphere/SelfAKEvenHeight.lean) | `self_ak_even_height` |
| [SelfAKEvenIntegrate](HarmonicMap/SixSphere/SelfAKEvenIntegrate.lean) | `self_ak_even_integrate` |
| [SelfAKEvenMatched](HarmonicMap/SixSphere/SelfAKEvenMatched.lean) | `self_ak_even_matched` |
| [SelfAKEvenMeridian](HarmonicMap/SixSphere/SelfAKEvenMeridian.lean) | `self_ak_even_meridian` |
| [SelfAKEvenPoint](HarmonicMap/SixSphere/SelfAKEvenPoint.lean) | `self_ak_even_point` |
| [SelfAKEvenRetain](HarmonicMap/SixSphere/SelfAKEvenRetain.lean) | `self_ak_even_retain` |
| [SelfAKEvenSlope](HarmonicMap/SixSphere/SelfAKEvenSlope.lean) | `self_ak_even_slope`, `self_ak_even_slope_bound` |
| [SelfAKEvenSquare](HarmonicMap/SixSphere/SelfAKEvenSquare.lean) | `self_ak_even_square` |
| [SelfAKExpand](HarmonicMap/SixSphere/SelfAKExpand.lean) | `self_ak_difference`, `self_ak_expand` |
| [SelfAKFirst](HarmonicMap/SixSphere/SelfAKFirst.lean) | `self_ak_swap`, `self_ak_skew_trace`, `self_ak_first` |
| [SelfAKFourth](HarmonicMap/SixSphere/SelfAKFourth.lean) | `self_ak_fourth` |
| [SelfAKFrame](HarmonicMap/SixSphere/SelfAKFrame.lean) | `self_ak_frame_maps`, `self_ak_frame` |
| [SelfAKGap](HarmonicMap/SixSphere/SelfAKGap.lean) | `self_ak_gap_matrix` |
| [SelfAKIBP](HarmonicMap/SixSphere/SelfAKIBP.lean) | `self_ak_ibp` |
| [SelfAKIBPMatrix](HarmonicMap/SixSphere/SelfAKIBPMatrix.lean) | `self_ak_ibp_matrix` |
| [SelfAKLinear](HarmonicMap/SixSphere/SelfAKLinear.lean) | `self_ak_linear` |
| [SelfAKLinearContinuous](HarmonicMap/SixSphere/SelfAKLinearContinuous.lean) | `self_ak_linear_continuous` |
| [SelfAKLinearPart](HarmonicMap/SixSphere/SelfAKLinearPart.lean) | `self_ak_linear_part` |
| [SelfAKLink](HarmonicMap/SixSphere/SelfAKLink.lean) | `self_ak_link` |
| [SelfAKLinkFamily](HarmonicMap/SixSphere/SelfAKLinkFamily.lean) | `self_ak_link_family` |
| [SelfAKLinkMatrix](HarmonicMap/SixSphere/SelfAKLinkMatrix.lean) | `self_ak_link_matrix` |
| [SelfAKLinkProfiles](HarmonicMap/SixSphere/SelfAKLinkProfiles.lean) | `self_ak_link_profiles` |
| [SelfAKLower](HarmonicMap/SixSphere/SelfAKLower.lean) | `self_ak_lower_integrable`, `self_ak_lower`, `self_ak_lower_square` |
| [SelfAKLowerContinuity](HarmonicMap/SixSphere/SelfAKLowerContinuity.lean) | `self_ak_lower_continuity` |
| [SelfAKLowerPair](HarmonicMap/SixSphere/SelfAKLowerPair.lean) | `self_ak_degree_mem`, `self_ak_lower_mem`, `self_ak_lower_add`, `self_ak_lower_pair` |
| [SelfAKLowerProfile](HarmonicMap/SixSphere/SelfAKLowerProfile.lean) | `self_ak_lower_profile`, `self_ak_product_field` |
| [SelfAKLowerRecover](HarmonicMap/SixSphere/SelfAKLowerRecover.lean) | `self_ak_lower_recover` |
| [SelfAKLowerSlice](HarmonicMap/SixSphere/SelfAKLowerSlice.lean) | `self_ak_lower_slice` |
| [SelfAKLowerSplit](HarmonicMap/SixSphere/SelfAKLowerSplit.lean) | `self_ak_inner_integrable`, `self_ak_lower_split` |
| [SelfAKMatched](HarmonicMap/SixSphere/SelfAKMatched.lean) | `self_ak_matched_scale`, `self_ak_matched` |
| [SelfAKMatrix](HarmonicMap/SixSphere/SelfAKMatrix.lean) | `self_ak_multiplier`, `self_ak_matrix` |
| [SelfAKMeanCost](HarmonicMap/SixSphere/SelfAKMeanCost.lean) | `self_ak_mean_cost` |
| [SelfAKMixed](HarmonicMap/SixSphere/SelfAKMixed.lean) | `self_ak_quadratic`, `self_ak_triple` |
| [SelfAKMixedCost](HarmonicMap/SixSphere/SelfAKMixedCost.lean) | `self_ak_mixed_cost` |
| [SelfAKMixedPrice](HarmonicMap/SixSphere/SelfAKMixedPrice.lean) | `self_ak_mixed_price` |
| [SelfAKMoments](HarmonicMap/SixSphere/SelfAKMoments.lean) | `self_ak_moments` |
| [SelfAKNet](HarmonicMap/SixSphere/SelfAKNet.lean) | `self_ak_net`, `self_ak_net_continuous` |
| [SelfAKOddComplete](HarmonicMap/SixSphere/SelfAKOddComplete.lean) | `self_ak_odd_complete` |
| [SelfAKOddCost](HarmonicMap/SixSphere/SelfAKOddCost.lean) | `self_ak_odd_cost` |
| [SelfAKOddHeight](HarmonicMap/SixSphere/SelfAKOddHeight.lean) | `self_ak_odd_height`, `self_ak_odd_continuous` |
| [SelfAKOddIntegral](HarmonicMap/SixSphere/SelfAKOddIntegral.lean) | `self_ak_odd_integral` |
| [SelfAKOddPoint](HarmonicMap/SixSphere/SelfAKOddPoint.lean) | `self_ak_odd_point` |
| [SelfAKOddSquare](HarmonicMap/SixSphere/SelfAKOddSquare.lean) | `self_ak_odd_square` |
| [SelfAKOff](HarmonicMap/SixSphere/SelfAKOff.lean) | `self_ak_off_determinant`, `self_ak_off` |
| [SelfAKOne](HarmonicMap/SixSphere/SelfAKOne.lean) | `self_ak_one` |
| [SelfAKPair](HarmonicMap/SixSphere/SelfAKPair.lean) | `self_ak_frobenius`, `self_ak_pair`, `self_ak_trace`, `self_ak_center`, `self_ak_pair_sq` |
| [SelfAKPhi](HarmonicMap/SixSphere/SelfAKPhi.lean) | `self_ak_phi` |
| [SelfAKPolynomial](HarmonicMap/SixSphere/SelfAKPolynomial.lean) | `self_ak_polynomial` |
| [SelfAKPotential](HarmonicMap/SixSphere/SelfAKPotential.lean) | `self_ak_potential` |
| [SelfAKPrimitive](HarmonicMap/SixSphere/SelfAKPrimitive.lean) | `self_ak_primitive` |
| [SelfAKProfileMean](HarmonicMap/SixSphere/SelfAKProfileMean.lean) | `self_ak_profile_mean` |
| [SelfAKProjection](HarmonicMap/SixSphere/SelfAKProjection.lean) | `self_ak_projection` |
| [SelfAKRate](HarmonicMap/SixSphere/SelfAKRate.lean) | `self_ak_multiplier_rates`, `self_ak_rate`, `self_ak_rates` |
| [SelfAKResidual](HarmonicMap/SixSphere/SelfAKResidual.lean) | `self_ak_residual` |
| [SelfAKShift](HarmonicMap/SixSphere/SelfAKShift.lean) | `self_ak_shift`, `self_ak_shift_split` |
| [SelfAKSize](HarmonicMap/SixSphere/SelfAKSize.lean) | `self_ak_size`, `self_ak_size_linear` |
| [SelfAKSlice](HarmonicMap/SixSphere/SelfAKSlice.lean) | `self_ak_slice` |
| [SelfAKSpend](HarmonicMap/SixSphere/SelfAKSpend.lean) | `self_ak_spend_odd`, `self_ak_spend_even`, `self_ak_diagonal_odd`, `self_ak_diagonal_even` |
| [SelfAKSplit](HarmonicMap/SixSphere/SelfAKSplit.lean) | `self_ak_diag_pair`, `self_ak_split`, `self_ak_trace_bound` |
| [SelfAKSplitCost](HarmonicMap/SixSphere/SelfAKSplitCost.lean) | `self_ak_perp_sq`, `self_ak_split_cost`, `self_ak_split_square` |
| [SelfAKSquareContinuous](HarmonicMap/SixSphere/SelfAKSquareContinuous.lean) | `self_ak_square_continuous` |
| [SelfAKSquareHeight](HarmonicMap/SixSphere/SelfAKSquareHeight.lean) | `self_ak_square_height` |
| [SelfAKSquareProfiles](HarmonicMap/SixSphere/SelfAKSquareProfiles.lean) | `self_ak_square_profiles` |
| [SelfAKSymmetric](HarmonicMap/SixSphere/SelfAKSymmetric.lean) | `self_ak_symmetric` |
| [SelfAKThree](HarmonicMap/SixSphere/SelfAKThree.lean) | `self_ak_three` |
| [SelfAKTraceCost](HarmonicMap/SixSphere/SelfAKTraceCost.lean) | `self_ak_trace_cost` |
| [SelfAKTraceLink](HarmonicMap/SixSphere/SelfAKTraceLink.lean) | `self_ak_trace_link` |
| [SelfAKTraceMatched](HarmonicMap/SixSphere/SelfAKTraceMatched.lean) | `self_ak_trace_angular`, `self_ak_trace_matched` |
| [SelfAKTwo](HarmonicMap/SixSphere/SelfAKTwo.lean) | `self_ak_two` |
| [SelfAKTwoApply](HarmonicMap/SixSphere/SelfAKTwoApply.lean) | `self_ak_two_apply` |
| [SelfAKTwoMatched](HarmonicMap/SixSphere/SelfAKTwoMatched.lean) | `self_ak_two_matched` |
| [SelfAngularAffine](HarmonicMap/SixSphere/SelfAngularAffine.lean) | `self_angular_zonal`, `self_angular_affine` |
| [SelfAngularBudget](HarmonicMap/SixSphere/SelfAngularBudget.lean) | `self_angular_mean`, `self_angular_budget` |
| [SelfAngularContinuous](HarmonicMap/SixSphere/SelfAngularContinuous.lean) | `self_angular_continuous` |
| [SelfAngularCoordinates](HarmonicMap/SixSphere/SelfAngularCoordinates.lean) | `self_angular_coordinates` |
| [SelfAngularCurrent](HarmonicMap/SixSphere/SelfAngularCurrent.lean) | `self_angular_current` |
| [SelfAngularCurrentShift](HarmonicMap/SixSphere/SelfAngularCurrentShift.lean) | `self_angular_current_shift` |
| [SelfAngularCurve](HarmonicMap/SixSphere/SelfAngularCurve.lean) | `self_angular_curve`, `self_angular_curve_link` |
| [SelfAngularDensity](HarmonicMap/SixSphere/SelfAngularDensity.lean) | `self_angular_density`, `self_angular_density_law` |
| [SelfAngularDisplacement](HarmonicMap/SixSphere/SelfAngularDisplacement.lean) | `self_angular_displacement` |
| [SelfAngularEntry](HarmonicMap/SixSphere/SelfAngularEntry.lean) | `self_angular_entry` |
| [SelfAngularFirst](HarmonicMap/SixSphere/SelfAngularFirst.lean) | `self_angular_first` |
| [SelfAngularFrame](HarmonicMap/SixSphere/SelfAngularFrame.lean) | `self_angular_frame`, `self_angular_norm` |
| [SelfAngularHaar](HarmonicMap/SixSphere/SelfAngularHaar.lean) | `self_angular_group_compact`, `self_angular_haar` |
| [SelfAngularIdentity](HarmonicMap/SixSphere/SelfAngularIdentity.lean) | `self_angular_identity`, `self_angular_current_sub` |
| [SelfAngularInput](HarmonicMap/SixSphere/SelfAngularInput.lean) | `self_angular_input` |
| [SelfAngularL2](HarmonicMap/SixSphere/SelfAngularL2.lean) | `self_angular_l2_add`, `self_angular_l2_sub`, `self_angular_l2_smul`, `self_angular_l2_projection` |
| [SelfAngularL2Joint](HarmonicMap/SixSphere/SelfAngularL2Joint.lean) | `self_angular_l2_joint` |
| [SelfAngularL2Mass](HarmonicMap/SixSphere/SelfAngularL2Mass.lean) | `self_angular_l2_mem`, `self_angular_l2_inner`, `self_angular_l2_sq` |
| [SelfAngularL2Matrix](HarmonicMap/SixSphere/SelfAngularL2Matrix.lean) | `self_angular_l2_lower`, `self_angular_l2_product` |
| [SelfAngularLaw](HarmonicMap/SixSphere/SelfAngularLaw.lean) | `self_angular_map_continuous`, `self_angular_law`, `self_angular_fubini` |
| [SelfAngularLinear](HarmonicMap/SixSphere/SelfAngularLinear.lean) | `self_angular_linear` |
| [SelfAngularMatched](HarmonicMap/SixSphere/SelfAngularMatched.lean) | `self_angular_matched` |
| [SelfAngularMatrix](HarmonicMap/SixSphere/SelfAngularMatrix.lean) | `self_angular_matrix` |
| [SelfAngularMatrixMean](HarmonicMap/SixSphere/SelfAngularMatrixMean.lean) | `self_angular_matrix_mean` |
| [SelfAngularMoments](HarmonicMap/SixSphere/SelfAngularMoments.lean) | `self_angular_moment_projection`, `self_angular_moments` |
| [SelfAngularOrbit](HarmonicMap/SixSphere/SelfAngularOrbit.lean) | `self_angular_orbit`, `self_angular_scaled` |
| [SelfAngularParity](HarmonicMap/SixSphere/SelfAngularParity.lean) | `self_angular_parity` |
| [SelfAngularPoles](HarmonicMap/SixSphere/SelfAngularPoles.lean) | `self_angular_poles` |
| [SelfAngularPowers](HarmonicMap/SixSphere/SelfAngularPowers.lean) | `self_angular_powers` |
| [SelfAngularProjection](HarmonicMap/SixSphere/SelfAngularProjection.lean) | `self_angular_projection` |
| [SelfAngularRecurrence](HarmonicMap/SixSphere/SelfAngularRecurrence.lean) | `self_angular_recurrence` |
| [SelfAngularReflect](HarmonicMap/SixSphere/SelfAngularReflect.lean) | `self_angular_reflect` |
| [SelfAngularResidual](HarmonicMap/SixSphere/SelfAngularResidual.lean) | `self_angular_residual` |
| [SelfAngularRotate](HarmonicMap/SixSphere/SelfAngularRotate.lean) | `self_angular_rotate` |
| [SelfAngularSmooth](HarmonicMap/SixSphere/SelfAngularSmooth.lean) | `self_angular_smooth` |
| [SelfAngularSplit](HarmonicMap/SixSphere/SelfAngularSplit.lean) | `self_angular_split` |
| [SelfAngularSplitBudget](HarmonicMap/SixSphere/SelfAngularSplitBudget.lean) | `self_angular_split_budget`, `isometry_or_angular_budget_self` |
| [SelfAngularWeak](HarmonicMap/SixSphere/SelfAngularWeak.lean) | `self_angular_weak` |
| [SelfAWCoordinates](HarmonicMap/SixSphere/SelfAWCoordinates.lean) | `self_aw_coordinates` |
| [SelfAWDiagonal](HarmonicMap/SixSphere/SelfAWDiagonal.lean) | `self_aw_diagonal` |
| [SelfAWDiagonalBound](HarmonicMap/SixSphere/SelfAWDiagonalBound.lean) | `self_aw_diagonal_bound` |
| [SelfAWDiagonalExchange](HarmonicMap/SixSphere/SelfAWDiagonalExchange.lean) | `self_aw_diagonal_exchange` |
| [SelfAWDiagonalIntegrable](HarmonicMap/SixSphere/SelfAWDiagonalIntegrable.lean) | `self_aw_diagonal_integrable` |
| [SelfAWDiagonalLink](HarmonicMap/SixSphere/SelfAWDiagonalLink.lean) | `self_aw_diagonal_link` |
| [SelfAWDiagonalMass](HarmonicMap/SixSphere/SelfAWDiagonalMass.lean) | `self_aw_diagonal_mass` |
| [SelfAWDiagonalMatched](HarmonicMap/SixSphere/SelfAWDiagonalMatched.lean) | `self_aw_diagonal_matched` |
| [SelfAWDiagonalMeasurable](HarmonicMap/SixSphere/SelfAWDiagonalMeasurable.lean) | `self_aw_diagonal_measurable` |
| [SelfAWDiagonalParity](HarmonicMap/SixSphere/SelfAWDiagonalParity.lean) | `self_aw_diagonal_parity` |
| [SelfAWDiagonalProfiles](HarmonicMap/SixSphere/SelfAWDiagonalProfiles.lean) | `self_aw_diagonal_profiles` |
| [SelfAWDiagonalRadial](HarmonicMap/SixSphere/SelfAWDiagonalRadial.lean) | `self_aw_diagonal_radial` |
| [SelfAWDiagonalRaw](HarmonicMap/SixSphere/SelfAWDiagonalRaw.lean) | `self_aw_diagonal_raw` |
| [SelfAWDiagonalSlice](HarmonicMap/SixSphere/SelfAWDiagonalSlice.lean) | `self_aw_diagonal_slice` |
| [SelfAWFiveLift](HarmonicMap/SixSphere/SelfAWFiveLift.lean) | `self_aw_five_lift` |
| [SelfAWFiveMatched](HarmonicMap/SixSphere/SelfAWFiveMatched.lean) | `self_aw_five_matched` |
| [SelfAWFiveMoments](HarmonicMap/SixSphere/SelfAWFiveMoments.lean) | `self_aw_five_moments`, `self_aw_five_average` |
| [SelfAWFiveProfiles](HarmonicMap/SixSphere/SelfAWFiveProfiles.lean) | `self_aw_five_profiles` |
| [SelfAWFiveSlice](HarmonicMap/SixSphere/SelfAWFiveSlice.lean) | `self_aw_five_first`, `self_aw_five_slice` |
| [SelfAWFourCenter](HarmonicMap/SixSphere/SelfAWFourCenter.lean) | `self_aw_four_center` |
| [SelfAWFourContinuous](HarmonicMap/SixSphere/SelfAWFourContinuous.lean) | `self_aw_four_continuous` |
| [SelfAWFourCurrent](HarmonicMap/SixSphere/SelfAWFourCurrent.lean) | `self_aw_four_current` |
| [SelfAWFourIntegrable](HarmonicMap/SixSphere/SelfAWFourIntegrable.lean) | `self_aw_four_integrable` |
| [SelfAWFourLink](HarmonicMap/SixSphere/SelfAWFourLink.lean) | `self_aw_four_link` |
| [SelfAWFourMatched](HarmonicMap/SixSphere/SelfAWFourMatched.lean) | `self_aw_four_weight`, `self_aw_four_matched` |
| [SelfAWFourParity](HarmonicMap/SixSphere/SelfAWFourParity.lean) | `self_aw_four_parity` |
| [SelfAWFourProfiles](HarmonicMap/SixSphere/SelfAWFourProfiles.lean) | `self_aw_four_profiles` |
| [SelfAWFourRaw](HarmonicMap/SixSphere/SelfAWFourRaw.lean) | `self_aw_four_raw` |
| [SelfAWFourSeries](HarmonicMap/SixSphere/SelfAWFourSeries.lean) | `self_aw_four_series` |
| [SelfAWFourSlice](HarmonicMap/SixSphere/SelfAWFourSlice.lean) | `self_aw_four_coefficient`, `self_aw_four_slice` |
| [SelfAWFourSteps](HarmonicMap/SixSphere/SelfAWFourSteps.lean) | `self_aw_four_steps` |
| [SelfAWFourTangent](HarmonicMap/SixSphere/SelfAWFourTangent.lean) | `self_aw_four_smooth`, `self_aw_four_tangent` |
| [SelfAWFourTrace](HarmonicMap/SixSphere/SelfAWFourTrace.lean) | `self_aw_four_trace` |
| [SelfAWMean](HarmonicMap/SixSphere/SelfAWMean.lean) | `self_aw_slice`, `self_aw_mean` |
| [SelfAWProjection](HarmonicMap/SixSphere/SelfAWProjection.lean) | `self_aw_projection` |
| [SelfAWThreeAdjacent](HarmonicMap/SixSphere/SelfAWThreeAdjacent.lean) | `self_aw_three_adjacent` |
| [SelfAWThreeBound](HarmonicMap/SixSphere/SelfAWThreeBound.lean) | `self_aw_three_bound` |
| [SelfAWThreeLink](HarmonicMap/SixSphere/SelfAWThreeLink.lean) | `self_aw_three_link` |
| [SelfAWThreeMatched](HarmonicMap/SixSphere/SelfAWThreeMatched.lean) | `self_aw_three_matched` |
| [SelfAWThreeProfiles](HarmonicMap/SixSphere/SelfAWThreeProfiles.lean) | `self_aw_three_profiles` |
| [SelfAWThreeRadial](HarmonicMap/SixSphere/SelfAWThreeRadial.lean) | `self_aw_three_radial` |
| [SelfAWThreeSeries](HarmonicMap/SixSphere/SelfAWThreeSeries.lean) | `self_aw_three_series` |
| [SelfAWThreeSlice](HarmonicMap/SixSphere/SelfAWThreeSlice.lean) | `self_aw_three_slice`, `self_aw_three_slice_scaled` |
| [SelfAWTwoApplied](HarmonicMap/SixSphere/SelfAWTwoApplied.lean) | `self_aw_two_applied` |
| [SelfAWTwoAxis](HarmonicMap/SixSphere/SelfAWTwoAxis.lean) | `self_aw_two_isometry`, `self_aw_two_axis` |
| [SelfAWTwoBilin](HarmonicMap/SixSphere/SelfAWTwoBilin.lean) | `self_aw_two_bilin` |
| [SelfAWTwoBound](HarmonicMap/SixSphere/SelfAWTwoBound.lean) | `self_aw_two_bound` |
| [SelfAWTwoCubic](HarmonicMap/SixSphere/SelfAWTwoCubic.lean) | `self_aw_two_cubic` |
| [SelfAWTwoDual](HarmonicMap/SixSphere/SelfAWTwoDual.lean) | `self_aw_two_dual`, `self_aw_two_axial` |
| [SelfAWTwoEven](HarmonicMap/SixSphere/SelfAWTwoEven.lean) | `self_aw_two_even` |
| [SelfAWTwoExtraction](HarmonicMap/SixSphere/SelfAWTwoExtraction.lean) | `self_aw_two_extraction` |
| [SelfAWTwoHeight](HarmonicMap/SixSphere/SelfAWTwoHeight.lean) | `self_aw_two_height` |
| [SelfAWTwoIntegral](HarmonicMap/SixSphere/SelfAWTwoIntegral.lean) | `self_aw_two_integral` |
| [SelfAWTwoIntegrated](HarmonicMap/SixSphere/SelfAWTwoIntegrated.lean) | `self_aw_two_integrated` |
| [SelfAWTwoLinear](HarmonicMap/SixSphere/SelfAWTwoLinear.lean) | `self_aw_two_linear` |
| [SelfAWTwoLink](HarmonicMap/SixSphere/SelfAWTwoLink.lean) | `self_aw_two_link` |
| [SelfAWTwoMatched](HarmonicMap/SixSphere/SelfAWTwoMatched.lean) | `self_aw_two_matched` |
| [SelfAWTwoMatrix](HarmonicMap/SixSphere/SelfAWTwoMatrix.lean) | `self_aw_two_matrix`, `self_aw_two_center` |
| [SelfAWTwoOdd](HarmonicMap/SixSphere/SelfAWTwoOdd.lean) | `self_aw_two_odd` |
| [SelfAWTwoPair](HarmonicMap/SixSphere/SelfAWTwoPair.lean) | `self_aw_two_pair` |
| [SelfAWTwoParity](HarmonicMap/SixSphere/SelfAWTwoParity.lean) | `self_aw_two_parity` |
| [SelfAWTwoPoint](HarmonicMap/SixSphere/SelfAWTwoPoint.lean) | `self_aw_two_point` |
| [SelfAWTwoPrice](HarmonicMap/SixSphere/SelfAWTwoPrice.lean) | `self_aw_two_price` |
| [SelfAWTwoProfiles](HarmonicMap/SixSphere/SelfAWTwoProfiles.lean) | `self_aw_two_profiles` |
| [SelfAWTwoSources](HarmonicMap/SixSphere/SelfAWTwoSources.lean) | `self_aw_two_sources` |
| [SelfAWTwoStrong](HarmonicMap/SixSphere/SelfAWTwoStrong.lean) | `self_aw_two_strong` |
| [SelfAWTwoSubstitution](HarmonicMap/SixSphere/SelfAWTwoSubstitution.lean) | `self_aw_two_substitution` |
| [SelfAWTwoTheta](HarmonicMap/SixSphere/SelfAWTwoTheta.lean) | `self_aw_two_theta`, `self_aw_two_reserve` |
| [SelfAWTwoYoung](HarmonicMap/SixSphere/SelfAWTwoYoung.lean) | `self_aw_two_young` |
| [SelfAxes](HarmonicMap/SixSphere/SelfAxes.lean) | `self_axes` |
| [SelfAxesCoordinate](HarmonicMap/SixSphere/SelfAxesCoordinate.lean) | `self_axes_tests_continuous`, `self_axes_coordinate` |
| [SelfAxesCubic](HarmonicMap/SixSphere/SelfAxesCubic.lean) | `self_axes_cubic` |
| [SelfAxesDual](HarmonicMap/SixSphere/SelfAxesDual.lean) | `self_axes_dual` |
| [SelfAxesIntegral](HarmonicMap/SixSphere/SelfAxesIntegral.lean) | `self_axes_integral` |
| [SelfAxesIsometry](HarmonicMap/SixSphere/SelfAxesIsometry.lean) | `self_axes_isometry` |
| [SelfAxesJoint](HarmonicMap/SixSphere/SelfAxesJoint.lean) | `self_axes_joint` |
| [SelfAxesMatched](HarmonicMap/SixSphere/SelfAxesMatched.lean) | `self_axes_matched` |
| [SelfAxesMean](HarmonicMap/SixSphere/SelfAxesMean.lean) | `self_axes_mean` |
| [SelfAxesPairing](HarmonicMap/SixSphere/SelfAxesPairing.lean) | `self_axes_pairing` |
| [SelfAxesQuadratic](HarmonicMap/SixSphere/SelfAxesQuadratic.lean) | `self_axes_quadratic` |
| [SelfAxesSlice](HarmonicMap/SixSphere/SelfAxesSlice.lean) | `self_axes_slice` |
| [SelfAxis](HarmonicMap/SixSphere/SelfAxis.lean) | `self_axis_bound` |
| [SelfAxisCubic](HarmonicMap/SixSphere/SelfAxisCubic.lean) | `self_axis_cubic` |
| [SelfAxisFlip](HarmonicMap/SixSphere/SelfAxisFlip.lean) | `self_axis_flip`, `self_axis_pullback` |
| [SelfAxisIntegral](HarmonicMap/SixSphere/SelfAxisIntegral.lean) | `self_axis_integral` |
| [SelfAxisLinear](HarmonicMap/SixSphere/SelfAxisLinear.lean) | `self_axis_linear` |
| [SelfAxisLower](HarmonicMap/SixSphere/SelfAxisLower.lean) | `self_axis_identity`, `self_axis_lower` |
| [SelfAxisPayment](HarmonicMap/SixSphere/SelfAxisPayment.lean) | `self_axis_payment` |
| [SelfAxisProducts](HarmonicMap/SixSphere/SelfAxisProducts.lean) | `self_axis_products` |
| [SelfAxisProjection](HarmonicMap/SixSphere/SelfAxisProjection.lean) | `self_axis_projection` |
| [SelfAxisScalar](HarmonicMap/SixSphere/SelfAxisScalar.lean) | `self_axis_scalar` |
| [SelfAxisSeries](HarmonicMap/SixSphere/SelfAxisSeries.lean) | `self_axis_squares`, `self_axis_constant`, `self_axis_series` |
| [SelfAxisUpper](HarmonicMap/SixSphere/SelfAxisUpper.lean) | `self_axis_upper_unit`, `self_axis_upper` |
| [SelfBlockBound](HarmonicMap/SixSphere/SelfBlockBound.lean) | `self_block_bound` |
| [SelfBlockComplement](HarmonicMap/SixSphere/SelfBlockComplement.lean) | `self_block_complement_left`, `self_block_complement_right` |
| [SelfBlockEstimate](HarmonicMap/SixSphere/SelfBlockEstimate.lean) | `self_block_estimate` |
| [SelfBlockExpansion](HarmonicMap/SixSphere/SelfBlockExpansion.lean) | `self_block_expansion` |
| [SelfBlockGram](HarmonicMap/SixSphere/SelfBlockGram.lean) | `self_block_gram` |
| [SelfBlockLift](HarmonicMap/SixSphere/SelfBlockLift.lean) | `self_block_mass_nonneg`, `self_block_lift` |
| [SelfBlockLower](HarmonicMap/SixSphere/SelfBlockLower.lean) | `self_block_nn`, `self_block_nl`, `self_block_ll` |
| [SelfBlockPad](HarmonicMap/SixSphere/SelfBlockPad.lean) | `self_block_pad_outer`, `self_block_pad_lower`, `self_block_pad` |
| [SelfBlockPair](HarmonicMap/SixSphere/SelfBlockPair.lean) | `self_block_pair` |
| [SelfBlockRaising](HarmonicMap/SixSphere/SelfBlockRaising.lean) | `self_block_aa`, `self_block_an`, `self_block_al` |
| [SelfBlockSum](HarmonicMap/SixSphere/SelfBlockSum.lean) | `self_block_sum` |
| [SelfBlockTriangle](HarmonicMap/SixSphere/SelfBlockTriangle.lean) | `self_block_na`, `self_block_la`, `self_block_ln` |
| [SelfBlockZero](HarmonicMap/SixSphere/SelfBlockZero.lean) | `self_chain_raise_zero`, `self_chain_lower_zero`, `self_chain_tangent_zero`, `self_block_absent` |
| [SelfBudgetChord](HarmonicMap/SixSphere/SelfBudgetChord.lean) | `self_budget_mono`, `self_budget_chord`, `self_budget_increment` |
| [SelfCenteredAbsorbed](HarmonicMap/SixSphere/SelfCenteredAbsorbed.lean) | `self_centered_absorbed` |
| [SelfCenteredAxis](HarmonicMap/SixSphere/SelfCenteredAxis.lean) | `self_centered_axis_mass`, `self_centered_axis` |
| [SelfCenteredBand](HarmonicMap/SixSphere/SelfCenteredBand.lean) | `self_centered_band` |
| [SelfCenteredChange](HarmonicMap/SixSphere/SelfCenteredChange.lean) | `self_centered_change` |
| [SelfCenteredComparison](HarmonicMap/SixSphere/SelfCenteredComparison.lean) | `self_centered_comparison` |
| [SelfCenteredCost](HarmonicMap/SixSphere/SelfCenteredCost.lean) | `self_centered_cost` |
| [SelfCenteredDiagonal](HarmonicMap/SixSphere/SelfCenteredDiagonal.lean) | `self_centered_diagonal`, `self_centered_cross` |
| [SelfCenteredEven](HarmonicMap/SixSphere/SelfCenteredEven.lean) | `self_centered_high_bound`, `self_centered_high` |
| [SelfCenteredEvenSum](HarmonicMap/SixSphere/SelfCenteredEvenSum.lean) | `self_centered_even_sum` |
| [SelfCenteredFirst](HarmonicMap/SixSphere/SelfCenteredFirst.lean) | `self_centered_first_projection_cost` |
| [SelfCenteredFourth](HarmonicMap/SixSphere/SelfCenteredFourth.lean) | `self_centered_fourth` |
| [SelfCenteredFrameSum](HarmonicMap/SixSphere/SelfCenteredFrameSum.lean) | `self_centered_restrict`, `self_centered_frame_sum` |
| [SelfCenteredGain](HarmonicMap/SixSphere/SelfCenteredGain.lean) | `self_centered_gain` |
| [SelfCenteredJW](HarmonicMap/SixSphere/SelfCenteredJW.lean) | `self_centered_jw` |
| [SelfCenteredMeanGain](HarmonicMap/SixSphere/SelfCenteredMeanGain.lean) | `self_centered_mixed`, `self_centered_mean_gain` |
| [SelfCenteredMoments](HarmonicMap/SixSphere/SelfCenteredMoments.lean) | `self_centered_moments` |
| [SelfCenteredNegative](HarmonicMap/SixSphere/SelfCenteredNegative.lean) | `self_centered_negative` |
| [SelfCenteredPair](HarmonicMap/SixSphere/SelfCenteredPair.lean) | `self_centered_baseline`, `self_centered_pair` |
| [SelfCenteredPairMoments](HarmonicMap/SixSphere/SelfCenteredPairMoments.lean) | `self_centered_pair_moments` |
| [SelfCenteredPairSum](HarmonicMap/SixSphere/SelfCenteredPairSum.lean) | `self_centered_pair_sum` |
| [SelfCenteredPayment](HarmonicMap/SixSphere/SelfCenteredPayment.lean) | `self_centered_payment` |
| [SelfCenteredPayments](HarmonicMap/SixSphere/SelfCenteredPayments.lean) | `self_centered_payments` |
| [SelfCenteredPositive](HarmonicMap/SixSphere/SelfCenteredPositive.lean) | `self_centered_positive` |
| [SelfCenteredProducts](HarmonicMap/SixSphere/SelfCenteredProducts.lean) | `self_centered_products` |
| [SelfCenteredProjection](HarmonicMap/SixSphere/SelfCenteredProjection.lean) | `self_centered_projection` |
| [SelfCenteredQuadratic](HarmonicMap/SixSphere/SelfCenteredQuadratic.lean) | `self_centered_quadratic` |
| [SelfCenteredReserve](HarmonicMap/SixSphere/SelfCenteredReserve.lean) | `self_centered_reserve` |
| [SelfCenteredRow](HarmonicMap/SixSphere/SelfCenteredRow.lean) | `self_centered_row` |
| [SelfCenteredRows](HarmonicMap/SixSphere/SelfCenteredRows.lean) | `self_centered_axis_residual`, `self_centered_rows` |
| [SelfCenteredScalar](HarmonicMap/SixSphere/SelfCenteredScalar.lean) | `self_centered_scalar` |
| [SelfCenteredSigns](HarmonicMap/SixSphere/SelfCenteredSigns.lean) | `self_centered_signs` |
| [SelfCenteredWeighted](HarmonicMap/SixSphere/SelfCenteredWeighted.lean) | `self_centered_weighted` |
| [SelfCenteredWeights](HarmonicMap/SixSphere/SelfCenteredWeights.lean) | `self_centered_weights` |
| [SelfCenteredZB](HarmonicMap/SixSphere/SelfCenteredZB.lean) | `self_centered_zb` |
| [SelfCenteredZero](HarmonicMap/SixSphere/SelfCenteredZero.lean) | `self_centered_zero` |
| [SelfChainDown](HarmonicMap/SixSphere/SelfChainDown.lean) | `self_chain_boundary`, `self_chain_eigen`, `self_chain_up`, `self_chain_down` |
| [SelfChainInner](HarmonicMap/SixSphere/SelfChainInner.lean) | `self_chain_inner` |
| [SelfChainLift](HarmonicMap/SixSphere/SelfChainLift.lean) | `self_chain_base`, `self_chain_start`, `self_chain_lift`, `self_chain_mem` |
| [SelfChainNorm](HarmonicMap/SixSphere/SelfChainNorm.lean) | `self_chain_parseval`, `self_chain_norm` |
| [SelfChainOperator](HarmonicMap/SixSphere/SelfChainOperator.lean) | `self_chain_adjoint`, `self_chain_operator_zero`, `self_chain_operator` |
| [SelfChainSpan](HarmonicMap/SixSphere/SelfChainSpan.lean) | `self_chain_span` |
| [SelfChainSplit](HarmonicMap/SixSphere/SelfChainSplit.lean) | `self_chain_split` |
| [SelfChainWeight](HarmonicMap/SixSphere/SelfChainWeight.lean) | `self_chain_pos`, `self_chain_recurrence`, `self_chain_zero`, `self_chain_max` |
| [SelfCollection](HarmonicMap/SixSphere/SelfCollection.lean) | `self_even_collection` |
| [SelfComparison](HarmonicMap/SixSphere/SelfComparison.lean) | `self_slot_weights`, `self_first_comparison`, `self_second_comparison`, `self_weighted_mass` |
| [SelfConcentration](HarmonicMap/SixSphere/SelfConcentration.lean) | `self_quadratic_concentration` |
| [SelfCubicMass](HarmonicMap/SixSphere/SelfCubicMass.lean) | `self_cubic_raw`, `self_cubic_mass` |
| [SelfCubicPair](HarmonicMap/SixSphere/SelfCubicPair.lean) | `integral_lengthDefect_inner_firstHarmonic`, `firstHarmonicMass_sub_normSq_eq`, `integral_weighted_residual_sq`, `self_cubic_pair` |
| [SelfCylBase](HarmonicMap/SixSphere/SelfCylBase.lean) | `self_cyl_base` |
| [SelfCylBessel](HarmonicMap/SixSphere/SelfCylBessel.lean) | `self_cyl_parseval`, `self_cyl_bessel` |
| [SelfCylBlocks](HarmonicMap/SixSphere/SelfCylBlocks.lean) | `self_cyl_congr`, `self_cyl_blocks` |
| [SelfCylBudget](HarmonicMap/SixSphere/SelfCylBudget.lean) | `self_cyl_budget` |
| [SelfCylCharges](HarmonicMap/SixSphere/SelfCylCharges.lean) | `self_cyl_charges` |
| [SelfCylColumns](HarmonicMap/SixSphere/SelfCylColumns.lean) | `self_cyl_columns` |
| [SelfCylConstant](HarmonicMap/SixSphere/SelfCylConstant.lean) | `self_cyl_zero_out`, `self_cyl_zero_in` |
| [SelfCylCore](HarmonicMap/SixSphere/SelfCylCore.lean) | `self_cyl_core` |
| [SelfCylCut](HarmonicMap/SixSphere/SelfCylCut.lean) | `self_cyl_cut`, `self_cyl_cut_orthogonal` |
| [SelfCylDecompose](HarmonicMap/SixSphere/SelfCylDecompose.lean) | `self_cyl_decompose` |
| [SelfCylDifference](HarmonicMap/SixSphere/SelfCylDifference.lean) | `self_cyl_difference` |
| [SelfCylEnergy](HarmonicMap/SixSphere/SelfCylEnergy.lean) | `self_cyl_smooth`, `self_cyl_energy` |
| [SelfCylEquator](HarmonicMap/SixSphere/SelfCylEquator.lean) | `self_cyl_equator` |
| [SelfCylEta](HarmonicMap/SixSphere/SelfCylEta.lean) | `self_cyl_eta` |
| [SelfCylEven](HarmonicMap/SixSphere/SelfCylEven.lean) | `self_cyl_even` |
| [SelfCylEvenAllocation](HarmonicMap/SixSphere/SelfCylEvenAllocation.lean) | `self_cyl_even_allocation` |
| [SelfCylEvenCharge](HarmonicMap/SixSphere/SelfCylEvenCharge.lean) | `self_cyl_even_charge` |
| [SelfCylEvenComponent](HarmonicMap/SixSphere/SelfCylEvenComponent.lean) | `self_cyl_even_component` |
| [SelfCylEvenRate](HarmonicMap/SixSphere/SelfCylEvenRate.lean) | `self_cyl_even_rate`, `self_cyl_odd_rate` |
| [SelfCylExtend](HarmonicMap/SixSphere/SelfCylExtend.lean) | `self_cyl_extend_atom`, `self_cyl_extend` |
| [SelfCylField](HarmonicMap/SixSphere/SelfCylField.lean) | `self_cyl_field` |
| [SelfCylFirst](HarmonicMap/SixSphere/SelfCylFirst.lean) | `self_cyl_first`, `self_cyl_linear` |
| [SelfCylHighRate](HarmonicMap/SixSphere/SelfCylHighRate.lean) | `self_cyl_high_even`, `self_cyl_high_odd`, `self_cyl_high_coeff` |
| [SelfCylHorizontal](HarmonicMap/SixSphere/SelfCylHorizontal.lean) | `self_cyl_horizontal` |
| [SelfCylinder](HarmonicMap/SixSphere/SelfCylinder.lean) | `self_cylinder` |
| [SelfCylinderDerivative](HarmonicMap/SixSphere/SelfCylinderDerivative.lean) | `self_cylinder_derivative` |
| [SelfCylinderEnergy](HarmonicMap/SixSphere/SelfCylinderEnergy.lean) | `self_cylinder_energy` |
| [SelfCylinderMatched](HarmonicMap/SixSphere/SelfCylinderMatched.lean) | `self_cylinder_matched` |
| [SelfCylinderShift](HarmonicMap/SixSphere/SelfCylinderShift.lean) | `self_cylinder_shift` |
| [SelfCylinderStress](HarmonicMap/SixSphere/SelfCylinderStress.lean) | `self_cylinder_stress` |
| [SelfCylinderTrace](HarmonicMap/SixSphere/SelfCylinderTrace.lean) | `self_cylinder_trace` |
| [SelfCylinderTransfer](HarmonicMap/SixSphere/SelfCylinderTransfer.lean) | `self_cylinder_transfer` |
| [SelfCylinderVariation](HarmonicMap/SixSphere/SelfCylinderVariation.lean) | `self_cylinder_variation` |
| [SelfCylinderWeighted](HarmonicMap/SixSphere/SelfCylinderWeighted.lean) | `self_cylinder_weighted` |
| [SelfCylInner](HarmonicMap/SixSphere/SelfCylInner.lean) | `self_cyl_profile_inner` |
| [SelfCylIsolate](HarmonicMap/SixSphere/SelfCylIsolate.lean) | `self_cyl_isolate` |
| [SelfCylLift](HarmonicMap/SixSphere/SelfCylLift.lean) | `self_cyl_lift` |
| [SelfCylLinear](HarmonicMap/SixSphere/SelfCylLinear.lean) | `self_cyl_profile_zero`, `self_cyl_profile_add`, `self_cyl_profile_smul`, `self_cyl_profile_sum` |
| [SelfCylLow](HarmonicMap/SixSphere/SelfCylLow.lean) | `self_cyl_quadratic`, `self_cyl_cubic` |
| [SelfCylMass](HarmonicMap/SixSphere/SelfCylMass.lean) | `self_cyl_mass`, `self_cyl_contract` |
| [SelfCylMean](HarmonicMap/SixSphere/SelfCylMean.lean) | `self_cyl_mean` |
| [SelfCylMeanParity](HarmonicMap/SixSphere/SelfCylMeanParity.lean) | `self_cyl_mean_parity` |
| [SelfCylMerge](HarmonicMap/SixSphere/SelfCylMerge.lean) | `self_cyl_merge` |
| [SelfCylMeridian](HarmonicMap/SixSphere/SelfCylMeridian.lean) | `self_cyl_meridian` |
| [SelfCylOdd](HarmonicMap/SixSphere/SelfCylOdd.lean) | `self_cyl_odd` |
| [SelfCylOddAllocation](HarmonicMap/SixSphere/SelfCylOddAllocation.lean) | `self_cyl_odd_allocation` |
| [SelfCylOddCharge](HarmonicMap/SixSphere/SelfCylOddCharge.lean) | `self_cyl_odd_charge` |
| [SelfCylOddComponent](HarmonicMap/SixSphere/SelfCylOddComponent.lean) | `self_cyl_odd_component` |
| [SelfCylOrdinary](HarmonicMap/SixSphere/SelfCylOrdinary.lean) | `self_cyl_ordinary` |
| [SelfCylPair](HarmonicMap/SixSphere/SelfCylPair.lean) | `self_cyl_pair` |
| [SelfCylParity](HarmonicMap/SixSphere/SelfCylParity.lean) | `self_cyl_parity` |
| [SelfCylParityIntegral](HarmonicMap/SixSphere/SelfCylParityIntegral.lean) | `self_cyl_parity_integral` |
| [SelfCylPreserve](HarmonicMap/SixSphere/SelfCylPreserve.lean) | `self_cyl_adjoint`, `self_cyl_preserve` |
| [SelfCylPrices](HarmonicMap/SixSphere/SelfCylPrices.lean) | `self_cyl_prices` |
| [SelfCylProfileMul](HarmonicMap/SixSphere/SelfCylProfileMul.lean) | `self_cyl_profile_last`, `self_cyl_profile_succ` |
| [SelfCylReconstruct](HarmonicMap/SixSphere/SelfCylReconstruct.lean) | `self_cyl_reconstruct` |
| [SelfCylReflect](HarmonicMap/SixSphere/SelfCylReflect.lean) | `self_cyl_reflect` |
| [SelfCylReindex](HarmonicMap/SixSphere/SelfCylReindex.lean) | `self_cyl_reindex_even`, `self_cyl_reindex_odd` |
| [SelfCylResolve](HarmonicMap/SixSphere/SelfCylResolve.lean) | `self_cyl_resolve_profiles`, `self_cyl_resolve` |
| [SelfCylRestrict](HarmonicMap/SixSphere/SelfCylRestrict.lean) | `self_cyl_restrict` |
| [SelfCylRound](HarmonicMap/SixSphere/SelfCylRound.lean) | `self_cyl_round_mem`, `self_cyl_round_mono`, `self_cyl_round_mul`, `self_cyl_round_exact` |
| [SelfCylRow](HarmonicMap/SixSphere/SelfCylRow.lean) | `self_cyl_row` |
| [SelfCylSelectedEnergy](HarmonicMap/SixSphere/SelfCylSelectedEnergy.lean) | `self_cyl_selected_energy` |
| [SelfCylSelectedMass](HarmonicMap/SixSphere/SelfCylSelectedMass.lean) | `self_cyl_selected_mass` |
| [SelfCylSeparate](HarmonicMap/SixSphere/SelfCylSeparate.lean) | `self_cyl_separate` |
| [SelfCylSlice](HarmonicMap/SixSphere/SelfCylSlice.lean) | `self_cyl_slice` |
| [SelfCylSlices](HarmonicMap/SixSphere/SelfCylSlices.lean) | `self_cyl_slices` |
| [SelfCylSliceSeries](HarmonicMap/SixSphere/SelfCylSliceSeries.lean) | `self_cyl_slice_series` |
| [SelfCylSpan](HarmonicMap/SixSphere/SelfCylSpan.lean) | `self_cyl_span_atom`, `self_cyl_vertical`, `self_cyl_project` |
| [SelfCylSplit](HarmonicMap/SixSphere/SelfCylSplit.lean) | `self_cyl_profile_sub`, `self_cyl_split` |
| [SelfCylStartRate](HarmonicMap/SixSphere/SelfCylStartRate.lean) | `self_cyl_start_even`, `self_cyl_start_odd`, `self_cyl_lambda_even`, `self_cyl_lambda_odd` |
| [SelfCylStrip](HarmonicMap/SixSphere/SelfCylStrip.lean) | `self_cyl_strip` |
| [SelfCylSubtract](HarmonicMap/SixSphere/SelfCylSubtract.lean) | `self_cyl_subtract` |
| [SelfCylSubtractSum](HarmonicMap/SixSphere/SelfCylSubtractSum.lean) | `self_cyl_subtract_sum` |
| [SelfCylSummable](HarmonicMap/SixSphere/SelfCylSummable.lean) | `self_cyl_summable` |
| [SelfCylTable](HarmonicMap/SixSphere/SelfCylTable.lean) | `self_cyl_table` |
| [SelfCylTail](HarmonicMap/SixSphere/SelfCylTail.lean) | `self_cyl_tail` |
| [SelfCylTailFour](HarmonicMap/SixSphere/SelfCylTailFour.lean) | `self_cyl_tail_four` |
| [SelfCylTailMass](HarmonicMap/SixSphere/SelfCylTailMass.lean) | `self_cyl_tail_mass` |
| [SelfCylTailParity](HarmonicMap/SixSphere/SelfCylTailParity.lean) | `self_cyl_tail_parity` |
| [SelfCylTarget](HarmonicMap/SixSphere/SelfCylTarget.lean) | `self_cyl_target` |
| [SelfCylUnique](HarmonicMap/SixSphere/SelfCylUnique.lean) | `self_cyl_unique` |
| [SelfCylZonal](HarmonicMap/SixSphere/SelfCylZonal.lean) | `self_cyl_zonal` |
| [SelfCylZonalFlip](HarmonicMap/SixSphere/SelfCylZonalFlip.lean) | `self_cyl_zonal_flip` |
| [SelfCylZonalLow](HarmonicMap/SixSphere/SelfCylZonalLow.lean) | `self_cyl_zonal_low` |
| [SelfCylZonalParity](HarmonicMap/SixSphere/SelfCylZonalParity.lean) | `self_cyl_zonal_parity` |
| [SelfDE](HarmonicMap/SixSphere/SelfDE.lean) | `self_de_budget`, `self_de` |
| [SelfDEAbsorbed](HarmonicMap/SixSphere/SelfDEAbsorbed.lean) | `self_de_absorbed` |
| [SelfDEAdjacent](HarmonicMap/SixSphere/SelfDEAdjacent.lean) | `self_de_adjacent` |
| [SelfDECollect](HarmonicMap/SixSphere/SelfDECollect.lean) | `self_de_collect` |
| [SelfDEColumn](HarmonicMap/SixSphere/SelfDEColumn.lean) | `self_de_column` |
| [SelfDECurve](HarmonicMap/SixSphere/SelfDECurve.lean) | `self_de_curve` |
| [SelfDEDiagonal](HarmonicMap/SixSphere/SelfDEDiagonal.lean) | `self_de_zero_diagonal` |
| [SelfDEElimination](HarmonicMap/SixSphere/SelfDEElimination.lean) | `self_de_constants`, `self_de_elimination` |
| [SelfDEEM](HarmonicMap/SixSphere/SelfDEEM.lean) | `self_de_em` |
| [SelfDEEMOff](HarmonicMap/SixSphere/SelfDEEMOff.lean) | `self_de_em_off` |
| [SelfDEEven](HarmonicMap/SixSphere/SelfDEEven.lean) | `self_de_even` |
| [SelfDEFLFour](HarmonicMap/SixSphere/SelfDEFLFour.lean) | `self_de_c_g`, `self_de_fl_four` |
| [SelfDEHeight](HarmonicMap/SixSphere/SelfDEHeight.lean) | `self_de_height` |
| [SelfDEHigh](HarmonicMap/SixSphere/SelfDEHigh.lean) | `self_de_high` |
| [SelfDEJNine](HarmonicMap/SixSphere/SelfDEJNine.lean) | `self_de_j_nine` |
| [SelfDELower](HarmonicMap/SixSphere/SelfDELower.lean) | `self_de_lower` |
| [SelfDeltaApplied](HarmonicMap/SixSphere/SelfDeltaApplied.lean) | `self_delta_applied` |
| [SelfDeltaPair](HarmonicMap/SixSphere/SelfDeltaPair.lean) | `self_delta_pair` |
| [SelfDeltaProduct](HarmonicMap/SixSphere/SelfDeltaProduct.lean) | `self_delta_product` |
| [SelfDeltaRotation](HarmonicMap/SixSphere/SelfDeltaRotation.lean) | `self_delta_rotation` |
| [SelfDeltaSplit](HarmonicMap/SixSphere/SelfDeltaSplit.lean) | `self_delta_split` |
| [SelfDeltaTrace](HarmonicMap/SixSphere/SelfDeltaTrace.lean) | `self_delta_trace` |
| [SelfDeltaVariance](HarmonicMap/SixSphere/SelfDeltaVariance.lean) | `self_delta_variance` |
| [SelfDeltaWeak](HarmonicMap/SixSphere/SelfDeltaWeak.lean) | `self_delta_weak` |
| [SelfDeltaWeighted](HarmonicMap/SixSphere/SelfDeltaWeighted.lean) | `self_delta_weighted` |
| [SelfDEMatched](HarmonicMap/SixSphere/SelfDEMatched.lean) | `isometry_or_de_self` |
| [SelfDEMean](HarmonicMap/SixSphere/SelfDEMean.lean) | `self_de_mean_coeff` |
| [SelfDEOff](HarmonicMap/SixSphere/SelfDEOff.lean) | `self_de_off` |
| [SelfDEOperator](HarmonicMap/SixSphere/SelfDEOperator.lean) | `self_de_operator` |
| [SelfDEPair](HarmonicMap/SixSphere/SelfDEPair.lean) | `self_de_pair` |
| [SelfDEParity](HarmonicMap/SixSphere/SelfDEParity.lean) | `self_de_parity` |
| [SelfDEScalar](HarmonicMap/SixSphere/SelfDEScalar.lean) | `self_de_scalar_comparison` |
| [SelfDEScale](HarmonicMap/SixSphere/SelfDEScale.lean) | `self_de_scale` |
| [SelfDETail](HarmonicMap/SixSphere/SelfDETail.lean) | `self_de_tail` |
| [SelfDETangent](HarmonicMap/SixSphere/SelfDETangent.lean) | `self_de_tangent` |
| [SelfDEThreeAOne](HarmonicMap/SixSphere/SelfDEThreeAOne.lean) | `self_de_three_a_one` |
| [SelfDEWeighted](HarmonicMap/SixSphere/SelfDEWeighted.lean) | `self_de_weighted` |
| [SelfDiagonal](HarmonicMap/SixSphere/SelfDiagonal.lean) | `self_axis_sq`, `self_diagonal_inequality` |
| [SelfDiagonalCurrent](HarmonicMap/SixSphere/SelfDiagonalCurrent.lean) | `self_diagonal_current_le` |
| [SelfDiagonalScalar](HarmonicMap/SixSphere/SelfDiagonalScalar.lean) | `self_diagonal_scalar` |
| [SelfDiagonalTrace](HarmonicMap/SixSphere/SelfDiagonalTrace.lean) | `self_shift_trace`, `self_diag_adjoint`, `self_diagonal_trace` |
| [SelfEA](HarmonicMap/SixSphere/SelfEA.lean) | `self_ea`, `self_ea_six` |
| [SelfEAMoments](HarmonicMap/SixSphere/SelfEAMoments.lean) | `self_ea_moments` |
| [SelfEAPairs](HarmonicMap/SixSphere/SelfEAPairs.lean) | `self_ea_reciprocal`, `self_ea_cauchy` |
| [SelfEASplit](HarmonicMap/SixSphere/SelfEASplit.lean) | `self_ea_split` |
| [SelfECDerivative](HarmonicMap/SixSphere/SelfECDerivative.lean) | `self_ec_coefficient`, `self_ec_derivative` |
| [SelfECExpand](HarmonicMap/SixSphere/SelfECExpand.lean) | `self_ec_expand` |
| [SelfECGamma](HarmonicMap/SixSphere/SelfECGamma.lean) | `self_ec_gamma` |
| [SelfECIntegrate](HarmonicMap/SixSphere/SelfECIntegrate.lean) | `self_ec_integrate` |
| [SelfECLeft](HarmonicMap/SixSphere/SelfECLeft.lean) | `self_ec_left` |
| [SelfECLift](HarmonicMap/SixSphere/SelfECLift.lean) | `self_ec_lift` |
| [SelfECLink](HarmonicMap/SixSphere/SelfECLink.lean) | `self_ec_link` |
| [SelfECLoss](HarmonicMap/SixSphere/SelfECLoss.lean) | `self_ec_loss` |
| [SelfECLowerMass](HarmonicMap/SixSphere/SelfECLowerMass.lean) | `self_ec_lower_mass` |
| [SelfECMatrix](HarmonicMap/SixSphere/SelfECMatrix.lean) | `self_ec_matrix` |
| [SelfECPairIntegrable](HarmonicMap/SixSphere/SelfECPairIntegrable.lean) | `self_ec_pair_integrable` |
| [SelfECParameter](HarmonicMap/SixSphere/SelfECParameter.lean) | `self_ec_parameter` |
| [SelfECPoint](HarmonicMap/SixSphere/SelfECPoint.lean) | `self_ec_point` |
| [SelfECPrice](HarmonicMap/SixSphere/SelfECPrice.lean) | `self_ec_price` |
| [SelfECProduct](HarmonicMap/SixSphere/SelfECProduct.lean) | `self_ec_product` |
| [SelfECProfile](HarmonicMap/SixSphere/SelfECProfile.lean) | `self_ec_profile` |
| [SelfECRadial](HarmonicMap/SixSphere/SelfECRadial.lean) | `self_ec_radial`, `self_ec_quadratic` |
| [SelfECRaw](HarmonicMap/SixSphere/SelfECRaw.lean) | `self_ec_raw` |
| [SelfECRecover](HarmonicMap/SixSphere/SelfECRecover.lean) | `self_ec_recover` |
| [SelfECShift](HarmonicMap/SixSphere/SelfECShift.lean) | `self_ec_shift` |
| [SelfECSpend](HarmonicMap/SixSphere/SelfECSpend.lean) | `self_ec_spend` |
| [SelfECThree](HarmonicMap/SixSphere/SelfECThree.lean) | `self_ec_three` |
| [SelfECTranslate](HarmonicMap/SixSphere/SelfECTranslate.lean) | `self_ec_lower_smul`, `self_ec_translate` |
| [SelfECTwo](HarmonicMap/SixSphere/SelfECTwo.lean) | `self_ec_two` |
| [SelfEnergy](HarmonicMap/SixSphere/SelfEnergy.lean) | `energy_quadratic_le_self`, `isometry_or_energy_bounds_self` |
| [SelfETComplete](HarmonicMap/SixSphere/SelfETComplete.lean) | `self_et_complete` |
| [SelfETIntegral](HarmonicMap/SixSphere/SelfETIntegral.lean) | `self_et_integral` |
| [SelfETLink](HarmonicMap/SixSphere/SelfETLink.lean) | `self_et_link` |
| [SelfETPoint](HarmonicMap/SixSphere/SelfETPoint.lean) | `self_et_point` |
| [SelfEvenAffine](HarmonicMap/SixSphere/SelfEvenAffine.lean) | `self_even_affine`, `self_even_error_bound` |
| [SelfEvenAmbient](HarmonicMap/SixSphere/SelfEvenAmbient.lean) | `self_even_ambient` |
| [SelfEvenApplied](HarmonicMap/SixSphere/SelfEvenApplied.lean) | `self_even_applied` |
| [SelfEvenBaseFlip](HarmonicMap/SixSphere/SelfEvenBaseFlip.lean) | `self_even_entry_add_lp`, `self_even_entry_smul`, `self_even_base_flip` |
| [SelfEvenBound](HarmonicMap/SixSphere/SelfEvenBound.lean) | `self_even_bound` |
| [SelfEvenBudget](HarmonicMap/SixSphere/SelfEvenBudget.lean) | `self_even_budget` |
| [SelfEvenCoeffs](HarmonicMap/SixSphere/SelfEvenCoeffs.lean) | `self_quadratic_coeff`, `self_high_coeff` |
| [SelfEvenCollect](HarmonicMap/SixSphere/SelfEvenCollect.lean) | `self_even_one_term`, `self_even_two_terms`, `self_even_affine_sum`, `self_even_collect` |
| [SelfEvenCommApplied](HarmonicMap/SixSphere/SelfEvenCommApplied.lean) | `self_even_deviations`, `self_even_comm_applied` |
| [SelfEvenCommBound](HarmonicMap/SixSphere/SelfEvenCommBound.lean) | `self_even_comm_bound`, `self_even_trace_bound` |
| [SelfEvenCommCore](HarmonicMap/SixSphere/SelfEvenCommCore.lean) | `self_even_comm_core`, `self_even_trace_row` |
| [SelfEvenCommCost](HarmonicMap/SixSphere/SelfEvenCommCost.lean) | `self_even_comm_cost` |
| [SelfEvenCommEdges](HarmonicMap/SixSphere/SelfEvenCommEdges.lean) | `self_even_comm_edges`, `self_even_comm_edges_zero` |
| [SelfEvenCommMixed](HarmonicMap/SixSphere/SelfEvenCommMixed.lean) | `self_even_comm_mixed` |
| [SelfEvenCommOff](HarmonicMap/SixSphere/SelfEvenCommOff.lean) | `self_even_comm_off` |
| [SelfEvenCommPair](HarmonicMap/SixSphere/SelfEvenCommPair.lean) | `self_even_comm_pair` |
| [SelfEvenCommRestrict](HarmonicMap/SixSphere/SelfEvenCommRestrict.lean) | `self_even_comm_restrict` |
| [SelfEvenCommSplit](HarmonicMap/SixSphere/SelfEvenCommSplit.lean) | `self_even_comm_split` |
| [SelfEvenCommute](HarmonicMap/SixSphere/SelfEvenCommute.lean) | `self_even_commute` |
| [SelfEvenConstant](HarmonicMap/SixSphere/SelfEvenConstant.lean) | `self_even_constant` |
| [SelfEvenCoreRows](HarmonicMap/SixSphere/SelfEvenCoreRows.lean) | `self_even_core` |
| [SelfEvenCoreSplit](HarmonicMap/SixSphere/SelfEvenCoreSplit.lean) | `self_even_core_split` |
| [SelfEvenCross](HarmonicMap/SixSphere/SelfEvenCross.lean) | `self_even_entry_cross`, `self_even_cross` |
| [SelfEvenDiagonal](HarmonicMap/SixSphere/SelfEvenDiagonal.lean) | `self_even_diagonal` |
| [SelfEvenDiagonalMass](HarmonicMap/SixSphere/SelfEvenDiagonalMass.lean) | `self_even_diagonal_mass` |
| [SelfEvenDual](HarmonicMap/SixSphere/SelfEvenDual.lean) | `self_even_dual` |
| [SelfEvenEightScalar](HarmonicMap/SixSphere/SelfEvenEightScalar.lean) | `self_even_eight_scalar` |
| [SelfEvenElevenApplied](HarmonicMap/SixSphere/SelfEvenElevenApplied.lean) | `self_even_eleven_applied` |
| [SelfEvenElevenBlock](HarmonicMap/SixSphere/SelfEvenElevenBlock.lean) | `self_even_eleven_block` |
| [SelfEvenElevenPair](HarmonicMap/SixSphere/SelfEvenElevenPair.lean) | `self_even_eleven_pair` |
| [SelfEvenElevenSquare](HarmonicMap/SixSphere/SelfEvenElevenSquare.lean) | `self_even_eleven_denominators`, `self_even_eleven_square` |
| [SelfEvenEntry](HarmonicMap/SixSphere/SelfEvenEntry.lean) | `self_even_entry`, `self_even_entry_symm`, `self_even_entry_trace` |
| [SelfEvenEntryFlip](HarmonicMap/SixSphere/SelfEvenEntryFlip.lean) | `self_even_entry_flip`, `self_even_entry_odd`, `self_even_entry_even` |
| [SelfEvenEntryMass](HarmonicMap/SixSphere/SelfEvenEntryMass.lean) | `self_even_entry_row`, `self_even_entry_mass`, `self_even_expectation`, `self_even_multiplier` |
| [SelfEvenFieldFlip](HarmonicMap/SixSphere/SelfEvenFieldFlip.lean) | `self_even_field_flip`, `self_even_field_norm_add` |
| [SelfEvenFormEq](HarmonicMap/SixSphere/SelfEvenFormEq.lean) | `self_even_form_eq` |
| [SelfEvenFourth](HarmonicMap/SixSphere/SelfEvenFourth.lean) | `self_even_middle_norm`, `self_even_fourth` |
| [SelfEvenFourthSpread](HarmonicMap/SixSphere/SelfEvenFourthSpread.lean) | `self_even_fourth_spread` |
| [SelfEvenFull](HarmonicMap/SixSphere/SelfEvenFull.lean) | `self_even_full` |
| [SelfEvenGram](HarmonicMap/SixSphere/SelfEvenGram.lean) | `self_even_gram`, `self_even_gram_error` |
| [SelfEvenHead](HarmonicMap/SixSphere/SelfEvenHead.lean) | `self_even_head` |
| [SelfEvenLift](HarmonicMap/SixSphere/SelfEvenLift.lean) | `self_even_lift`, `self_even_unlift` |
| [SelfEvenLimit](HarmonicMap/SixSphere/SelfEvenLimit.lean) | `self_even_root`, `self_even_limit` |
| [SelfEvenMatched](HarmonicMap/SixSphere/SelfEvenMatched.lean) | `self_even_matched` |
| [SelfEvenMean](HarmonicMap/SixSphere/SelfEvenMean.lean) | `self_lengthVariance_one_le_small`, `self_even_mean_le`, `self_even_mean_le_small` |
| [SelfEvenMeanBound](HarmonicMap/SixSphere/SelfEvenMeanBound.lean) | `self_even_axis_mass`, `self_even_mean_bound` |
| [SelfEvenMeanCS](HarmonicMap/SixSphere/SelfEvenMeanCS.lean) | `self_even_constant_mass`, `self_even_mean_cs` |
| [SelfEvenMeanFlip](HarmonicMap/SixSphere/SelfEvenMeanFlip.lean) | `self_even_mean_flip` |
| [SelfEvenMeanMass](HarmonicMap/SixSphere/SelfEvenMeanMass.lean) | `self_even_mean_mass` |
| [SelfEvenMeanPair](HarmonicMap/SixSphere/SelfEvenMeanPair.lean) | `self_even_mean_pair` |
| [SelfEvenMeanPrice](HarmonicMap/SixSphere/SelfEvenMeanPrice.lean) | `self_even_mean_price` |
| [SelfEvenMeanSplit](HarmonicMap/SixSphere/SelfEvenMeanSplit.lean) | `self_even_target_mem`, `self_even_target_support`, `self_even_mean_split` |
| [SelfEvenMiddle](HarmonicMap/SixSphere/SelfEvenMiddle.lean) | `self_even_entry_add`, `self_even_multiplier_pair`, `self_even_multiplier_entry` |
| [SelfEvenMiddleSquare](HarmonicMap/SixSphere/SelfEvenMiddleSquare.lean) | `self_even_middle_square` |
| [SelfEvenMixedCross](HarmonicMap/SixSphere/SelfEvenMixedCross.lean) | `self_even_mixed_cross`, `self_even_mixed_cubic` |
| [SelfEvenMixedLower](HarmonicMap/SixSphere/SelfEvenMixedLower.lean) | `self_even_mixed_lower` |
| [SelfEvenMixedMass](HarmonicMap/SixSphere/SelfEvenMixedMass.lean) | `self_even_mixed_mass`, `self_even_mixed_bound` |
| [SelfEvenMixedOff](HarmonicMap/SixSphere/SelfEvenMixedOff.lean) | `self_even_mixed_off` |
| [SelfEvenMixedPair](HarmonicMap/SixSphere/SelfEvenMixedPair.lean) | `self_even_mixed_pair` |
| [SelfEvenMixedRaise](HarmonicMap/SixSphere/SelfEvenMixedRaise.lean) | `self_even_mixed_raise` |
| [SelfEvenMixedRows](HarmonicMap/SixSphere/SelfEvenMixedRows.lean) | `self_even_mixed_rows`, `self_even_mixed_base` |
| [SelfEvenMixedScalar](HarmonicMap/SixSphere/SelfEvenMixedScalar.lean) | `self_even_mixed_scalar` |
| [SelfEvenMoment](HarmonicMap/SixSphere/SelfEvenMoment.lean) | `self_even_moment` |
| [SelfEvenMoments](HarmonicMap/SixSphere/SelfEvenMoments.lean) | `self_even_moments` |
| [SelfEvenMomentSplit](HarmonicMap/SixSphere/SelfEvenMomentSplit.lean) | `self_even_moment_split` |
| [SelfEvenMonotone](HarmonicMap/SixSphere/SelfEvenMonotone.lean) | `self_even_gamma`, `self_even_monotone` |
| [SelfEvenNineApplied](HarmonicMap/SixSphere/SelfEvenNineApplied.lean) | `self_even_nine_applied` |
| [SelfEvenNineColumn](HarmonicMap/SixSphere/SelfEvenNineColumn.lean) | `self_even_weight_sum`, `self_even_nine_column` |
| [SelfEvenNineRow](HarmonicMap/SixSphere/SelfEvenNineRow.lean) | `self_even_nine_row` |
| [SelfEvenNineScalar](HarmonicMap/SixSphere/SelfEvenNineScalar.lean) | `self_even_nine_scalar` |
| [SelfEvenPairing](HarmonicMap/SixSphere/SelfEvenPairing.lean) | `self_even_pairing`, `self_even_square` |
| [SelfEvenPrice](HarmonicMap/SixSphere/SelfEvenPrice.lean) | `self_even_entry_price` |
| [SelfEvenPriceDiag](HarmonicMap/SixSphere/SelfEvenPriceDiag.lean) | `self_even_price_diag` |
| [SelfEvenPriceDiagonal](HarmonicMap/SixSphere/SelfEvenPriceDiagonal.lean) | `self_even_price_trace`, `self_even_price_diagonal` |
| [SelfEvenPriceExpand](HarmonicMap/SixSphere/SelfEvenPriceExpand.lean) | `self_even_price_expand`, `self_even_price_zonal`, `self_even_price_cross` |
| [SelfEvenPriceMatrix](HarmonicMap/SixSphere/SelfEvenPriceMatrix.lean) | `self_even_price_matrix` |
| [SelfEvenPriceOff](HarmonicMap/SixSphere/SelfEvenPriceOff.lean) | `self_even_price_diagonal_sum`, `self_even_price_off` |
| [SelfEvenPricePay](HarmonicMap/SixSphere/SelfEvenPricePay.lean) | `self_even_price_pay` |
| [SelfEvenPriceSum](HarmonicMap/SixSphere/SelfEvenPriceSum.lean) | `self_even_price_sum` |
| [SelfEvenProjection](HarmonicMap/SixSphere/SelfEvenProjection.lean) | `self_even_projection` |
| [SelfEvenProjectionBound](HarmonicMap/SixSphere/SelfEvenProjectionBound.lean) | `self_even_projection_bound` |
| [SelfEvenRadial](HarmonicMap/SixSphere/SelfEvenRadial.lean) | `self_even_radial`, `self_even_form_flip` |
| [SelfEvenRadialNine](HarmonicMap/SixSphere/SelfEvenRadialNine.lean) | `self_even_radial_nine` |
| [SelfEvenRadius](HarmonicMap/SixSphere/SelfEvenRadius.lean) | `self_even_radius` |
| [SelfEvenRaise](HarmonicMap/SixSphere/SelfEvenRaise.lean) | `self_even_raise` |
| [SelfEvenRates](HarmonicMap/SixSphere/SelfEvenRates.lean) | `self_even_rates`, `self_even_price` |
| [SelfEvenReduction](HarmonicMap/SixSphere/SelfEvenReduction.lean) | `self_even_reduction` |
| [SelfEvenRows](HarmonicMap/SixSphere/SelfEvenRows.lean) | `self_even_rows` |
| [SelfEvenScalarBlock](HarmonicMap/SixSphere/SelfEvenScalarBlock.lean) | `self_even_scalar_block` |
| [SelfEvenScalarRow](HarmonicMap/SixSphere/SelfEvenScalarRow.lean) | `self_even_scalar_row` |
| [SelfEvenSkewBound](HarmonicMap/SixSphere/SelfEvenSkewBound.lean) | `self_even_skew_bound` |
| [SelfEvenSkewCancel](HarmonicMap/SixSphere/SelfEvenSkewCancel.lean) | `self_even_skew_full`, `self_even_skew_cancel` |
| [SelfEvenSkewCost](HarmonicMap/SixSphere/SelfEvenSkewCost.lean) | `self_even_skew_cost` |
| [SelfEvenSkewMixed](HarmonicMap/SixSphere/SelfEvenSkewMixed.lean) | `self_even_skew_mixed` |
| [SelfEvenSkewProjection](HarmonicMap/SixSphere/SelfEvenSkewProjection.lean) | `self_even_skew_expand`, `self_even_skew_projection` |
| [SelfEvenSkewScalar](HarmonicMap/SixSphere/SelfEvenSkewScalar.lean) | `self_even_skew_scalar` |
| [SelfEvenSkewTrace](HarmonicMap/SixSphere/SelfEvenSkewTrace.lean) | `self_even_skew_trace` |
| [SelfEvenStrongAction](HarmonicMap/SixSphere/SelfEvenStrongAction.lean) | `self_even_strong_action` |
| [SelfEvenStrongBound](HarmonicMap/SixSphere/SelfEvenStrongBound.lean) | `self_even_strong_bound` |
| [SelfEvenStrongCost](HarmonicMap/SixSphere/SelfEvenStrongCost.lean) | `self_even_strong_cost` |
| [SelfEvenStrongFourth](HarmonicMap/SixSphere/SelfEvenStrongFourth.lean) | `self_even_strong_fourth` |
| [SelfEvenStrongInner](HarmonicMap/SixSphere/SelfEvenStrongInner.lean) | `self_even_strong_inner` |
| [SelfEvenStrongLift](HarmonicMap/SixSphere/SelfEvenStrongLift.lean) | `self_even_strong_lift` |
| [SelfEvenStrongMean](HarmonicMap/SixSphere/SelfEvenStrongMean.lean) | `self_even_strong_mean` |
| [SelfEvenStrongPair](HarmonicMap/SixSphere/SelfEvenStrongPair.lean) | `self_even_strong_pair` |
| [SelfEvenStrongProduct](HarmonicMap/SixSphere/SelfEvenStrongProduct.lean) | `self_even_strong_product`, `self_even_strong_product_cs` |
| [SelfEvenStrongSkew](HarmonicMap/SixSphere/SelfEvenStrongSkew.lean) | `self_even_strong_skew` |
| [SelfEvenStrongSpread](HarmonicMap/SixSphere/SelfEvenStrongSpread.lean) | `self_even_strong_spread` |
| [SelfEvenStrongSquare](HarmonicMap/SixSphere/SelfEvenStrongSquare.lean) | `self_even_strong_square` |
| [SelfEvenSum](HarmonicMap/SixSphere/SelfEvenSum.lean) | `self_cubic_even_le`, `self_odd_mass_eq`, `self_q_three_le_odd_mass` |
| [SelfEvenTarget](HarmonicMap/SixSphere/SelfEvenTarget.lean) | `self_even_target` |
| [SelfEvenTargetSplit](HarmonicMap/SixSphere/SelfEvenTargetSplit.lean) | `self_even_field_target`, `self_even_target_split` |
| [SelfEvenTenApplied](HarmonicMap/SixSphere/SelfEvenTenApplied.lean) | `self_even_ten_applied` |
| [SelfEvenTenCombine](HarmonicMap/SixSphere/SelfEvenTenCombine.lean) | `self_even_ten_combine` |
| [SelfEvenTenCross](HarmonicMap/SixSphere/SelfEvenTenCross.lean) | `self_even_ten_cross` |
| [SelfEvenTenDeviation](HarmonicMap/SixSphere/SelfEvenTenDeviation.lean) | `self_even_ten_deviation`, `self_even_ten_deviation_pair` |
| [SelfEvenTenDiagonal](HarmonicMap/SixSphere/SelfEvenTenDiagonal.lean) | `self_even_ten_diagonal` |
| [SelfEvenTenFinish](HarmonicMap/SixSphere/SelfEvenTenFinish.lean) | `self_even_ten_finish` |
| [SelfEvenTenForm](HarmonicMap/SixSphere/SelfEvenTenForm.lean) | `self_even_form_split`, `self_even_ten_form` |
| [SelfEvenTenOff](HarmonicMap/SixSphere/SelfEvenTenOff.lean) | `self_even_ten_off` |
| [SelfEvenTenRates](HarmonicMap/SixSphere/SelfEvenTenRates.lean) | `self_even_ten_rates`, `self_even_ten_trace_rate`, `self_even_ten_skew_rate` |
| [SelfEvenTenSkew](HarmonicMap/SixSphere/SelfEvenTenSkew.lean) | `self_even_ten_skew`, `self_even_ten_skew_zero` |
| [SelfEvenTenSplit](HarmonicMap/SixSphere/SelfEvenTenSplit.lean) | `self_even_ten_split` |
| [SelfEvenTenZonal](HarmonicMap/SixSphere/SelfEvenTenZonal.lean) | `self_even_ten_zonal` |
| [SelfEvenTest](HarmonicMap/SixSphere/SelfEvenTest.lean) | `self_even_test` |
| [SelfEvenTheta](HarmonicMap/SixSphere/SelfEvenTheta.lean) | `self_even_theta` |
| [SelfEvenThreeCOne](HarmonicMap/SixSphere/SelfEvenThreeCOne.lean) | `self_even_three_c_one` |
| [SelfEvenTracePair](HarmonicMap/SixSphere/SelfEvenTracePair.lean) | `self_even_trace_pair` |
| [SelfEvenTraceSpread](HarmonicMap/SixSphere/SelfEvenTraceSpread.lean) | `self_even_trace_spread`, `self_even_trace_estimate` |
| [SelfEvenWeight](HarmonicMap/SixSphere/SelfEvenWeight.lean) | `self_even_weight` |
| [SelfEvenZero](HarmonicMap/SixSphere/SelfEvenZero.lean) | `self_even_zero` |
| [SelfEvenZonalEntry](HarmonicMap/SixSphere/SelfEvenZonalEntry.lean) | `self_even_zonal_entry` |
| [SelfEVFifteen](HarmonicMap/SixSphere/SelfEVFifteen.lean) | `self_ev_fifteen` |
| [SelfEVFourteen](HarmonicMap/SixSphere/SelfEVFourteen.lean) | `self_ev_fourteen` |
| [SelfEVFourteenScalar](HarmonicMap/SixSphere/SelfEVFourteenScalar.lean) | `self_ev_fourteen_scalar` |
| [SelfEVLoss](HarmonicMap/SixSphere/SelfEVLoss.lean) | `self_ev_loss`, `self_ev_round` |
| [SelfEVMean](HarmonicMap/SixSphere/SelfEVMean.lean) | `self_ev_mean` |
| [SelfEVWeak](HarmonicMap/SixSphere/SelfEVWeak.lean) | `self_ev_weak` |
| [SelfFEAffine](HarmonicMap/SixSphere/SelfFEAffine.lean) | `self_fe_affine` |
| [SelfFEAlgebra](HarmonicMap/SixSphere/SelfFEAlgebra.lean) | `self_fe_algebra` |
| [SelfFEApplied](HarmonicMap/SixSphere/SelfFEApplied.lean) | `self_fe_applied` |
| [SelfFEBound](HarmonicMap/SixSphere/SelfFEBound.lean) | `self_fe_bound` |
| [SelfFECollect](HarmonicMap/SixSphere/SelfFECollect.lean) | `self_fe_difference`, `self_fe_collect` |
| [SelfFEDelta](HarmonicMap/SixSphere/SelfFEDelta.lean) | `self_fe_delta` |
| [SelfFEFactors](HarmonicMap/SixSphere/SelfFEFactors.lean) | `self_fe_factors` |
| [SelfFEFinite](HarmonicMap/SixSphere/SelfFEFinite.lean) | `self_fe_finite` |
| [SelfFEForm](HarmonicMap/SixSphere/SelfFEForm.lean) | `self_fe_integrable`, `self_fe_form` |
| [SelfFEIntegrals](HarmonicMap/SixSphere/SelfFEIntegrals.lean) | `self_fe_integrals` |
| [SelfFEInterpolate](HarmonicMap/SixSphere/SelfFEInterpolate.lean) | `self_fe_interpolate` |
| [SelfFELink](HarmonicMap/SixSphere/SelfFELink.lean) | `self_fe_link` |
| [SelfFELow](HarmonicMap/SixSphere/SelfFELow.lean) | `self_fe_low` |
| [SelfFEMass](HarmonicMap/SixSphere/SelfFEMass.lean) | `self_fe_mass` |
| [SelfFEMatrix](HarmonicMap/SixSphere/SelfFEMatrix.lean) | `self_fe_matrix` |
| [SelfFEMean](HarmonicMap/SixSphere/SelfFEMean.lean) | `self_fe_mean` |
| [SelfFEMinors](HarmonicMap/SixSphere/SelfFEMinors.lean) | `self_fe_minors` |
| [SelfFENumeric](HarmonicMap/SixSphere/SelfFENumeric.lean) | `self_fe_numeric` |
| [SelfFEPivot](HarmonicMap/SixSphere/SelfFEPivot.lean) | `self_fe_pivot` |
| [SelfFEPotential](HarmonicMap/SixSphere/SelfFEPotential.lean) | `self_fe_potential` |
| [SelfFEProfiles](HarmonicMap/SixSphere/SelfFEProfiles.lean) | `self_fe_profiles` |
| [SelfFEProjection](HarmonicMap/SixSphere/SelfFEProjection.lean) | `self_fe_projection` |
| [SelfFERows](HarmonicMap/SixSphere/SelfFERows.lean) | `self_fe_rows` |
| [SelfFEScalar](HarmonicMap/SixSphere/SelfFEScalar.lean) | `self_fe_scalar` |
| [SelfFESeries](HarmonicMap/SixSphere/SelfFESeries.lean) | `self_fe_series` |
| [SelfFESquares](HarmonicMap/SixSphere/SelfFESquares.lean) | `self_fe_squares` |
| [SelfFETail](HarmonicMap/SixSphere/SelfFETail.lean) | `self_fe_tail`, `self_fe_split` |
| [SelfFEValue](HarmonicMap/SixSphere/SelfFEValue.lean) | `self_fe_monotone`, `self_fe_concave`, `self_fe_knots` |
| [SelfFEVector](HarmonicMap/SixSphere/SelfFEVector.lean) | `self_fe_vector` |
| [SelfFIAlignment](HarmonicMap/SixSphere/SelfFIAlignment.lean) | `self_fi_alignment` |
| [SelfFIAlignmentIdentity](HarmonicMap/SixSphere/SelfFIAlignmentIdentity.lean) | `self_fi_alignment_identity`, `self_fi_alignment_center` |
| [SelfFIAlignmentRate](HarmonicMap/SixSphere/SelfFIAlignmentRate.lean) | `self_fi_alignment_rate` |
| [SelfFIAlignmentScale](HarmonicMap/SixSphere/SelfFIAlignmentScale.lean) | `self_fi_alignment_scale` |
| [SelfFIAlignmentSum](HarmonicMap/SixSphere/SelfFIAlignmentSum.lean) | `self_fi_alignment_sum` |
| [SelfFIAlignmentTerms](HarmonicMap/SixSphere/SelfFIAlignmentTerms.lean) | `self_fi_alignment_first`, `self_fi_alignment_middle`, `self_fi_alignment_last` |
| [SelfFIBernstein](HarmonicMap/SixSphere/SelfFIBernstein.lean) | `self_fi_bernstein` |
| [SelfFICertificateHigh](HarmonicMap/SixSphere/SelfFICertificateHigh.lean) | `self_fi_certificate_high` |
| [SelfFICertificateLow](HarmonicMap/SixSphere/SelfFICertificateLow.lean) | `self_fi_certificate_low` |
| [SelfFICertificateMiddle](HarmonicMap/SixSphere/SelfFICertificateMiddle.lean) | `self_fi_certificate_middle` |
| [SelfFIFour](HarmonicMap/SixSphere/SelfFIFour.lean) | `self_fi_four` |
| [SelfFIFourRates](HarmonicMap/SixSphere/SelfFIFourRates.lean) | `self_fi_four_rates` |
| [SelfFIFourSum](HarmonicMap/SixSphere/SelfFIFourSum.lean) | `self_fi_denominator`, `self_fi_four_sum` |
| [SelfFifth](HarmonicMap/SixSphere/SelfFifth.lean) | `self_energy_lt_0665`, `isometry_or_third_bounds_self` |
| [SelfFifthLinear](HarmonicMap/SixSphere/SelfFifthLinear.lean) | `isLinearBound_self_68` |
| [SelfFifthTangent](HarmonicMap/SixSphere/SelfFifthTangent.lean) | `self_fifth_tangent` |
| [SelfFINorm](HarmonicMap/SixSphere/SelfFINorm.lean) | `self_fi_norm` |
| [SelfFINormBound](HarmonicMap/SixSphere/SelfFINormBound.lean) | `self_fi_norm_bound` |
| [SelfFINormRates](HarmonicMap/SixSphere/SelfFINormRates.lean) | `self_fi_norm_rates` |
| [SelfFIQuadratic](HarmonicMap/SixSphere/SelfFIQuadratic.lean) | `self_fi_quadratic` |
| [SelfFIRatio](HarmonicMap/SixSphere/SelfFIRatio.lean) | `self_fi_ratio` |
| [SelfFIResidual](HarmonicMap/SixSphere/SelfFIResidual.lean) | `self_fi_residual` |
| [SelfFIResidualIdentity](HarmonicMap/SixSphere/SelfFIResidualIdentity.lean) | `self_fi_residual_identity` |
| [SelfFIResidualRates](HarmonicMap/SixSphere/SelfFIResidualRates.lean) | `self_fi_residual_rates` |
| [SelfFIResidualSmall](HarmonicMap/SixSphere/SelfFIResidualSmall.lean) | `self_fi_residual_small` |
| [SelfFIRows](HarmonicMap/SixSphere/SelfFIRows.lean) | `self_fi_pair`, `self_fi_add`, `self_fi_mul`, `self_fi_center` |
| [SelfFirstCost](HarmonicMap/SixSphere/SelfFirstCost.lean) | `self_first_projection_cost` |
| [SelfFIThree](HarmonicMap/SixSphere/SelfFIThree.lean) | `self_fi_three` |
| [SelfFITrace](HarmonicMap/SixSphere/SelfFITrace.lean) | `self_fi_trace_mean`, `self_fi_trace` |
| [SelfFITraceIdentity](HarmonicMap/SixSphere/SelfFITraceIdentity.lean) | `self_fi_trace_point`, `self_fi_trace_identity` |
| [SelfFITraceMoment](HarmonicMap/SixSphere/SelfFITraceMoment.lean) | `self_fi_trace_moment` |
| [SelfFITraceRates](HarmonicMap/SixSphere/SelfFITraceRates.lean) | `self_fi_trace_rates` |
| [SelfFITraceT](HarmonicMap/SixSphere/SelfFITraceT.lean) | `self_fi_trace_t` |
| [SelfFITwentySix](HarmonicMap/SixSphere/SelfFITwentySix.lean) | `self_fi_twenty_six` |
| [SelfFITwentySixPrice](HarmonicMap/SixSphere/SelfFITwentySixPrice.lean) | `self_fi_twenty_six_price` |
| [SelfFITwentySixStrong](HarmonicMap/SixSphere/SelfFITwentySixStrong.lean) | `self_fi_twenty_six_strong` |
| [SelfFITwentySixSum](HarmonicMap/SixSphere/SelfFITwentySixSum.lean) | `self_fi_twenty_six_width`, `self_fi_twenty_six_sum` |
| [SelfFITwentySixWeak](HarmonicMap/SixSphere/SelfFITwentySixWeak.lean) | `self_fi_twenty_six_weak` |
| [SelfFLBound](HarmonicMap/SixSphere/SelfFLBound.lean) | `self_fl_bound` |
| [SelfFLFrame](HarmonicMap/SixSphere/SelfFLFrame.lean) | `self_fl_frame` |
| [SelfFlipDegree](HarmonicMap/SixSphere/SelfFlipDegree.lean) | `self_flip_degree` |
| [SelfFLParameters](HarmonicMap/SixSphere/SelfFLParameters.lean) | `self_fl_parameters` |
| [SelfFLScalar](HarmonicMap/SixSphere/SelfFLScalar.lean) | `self_fl_scalar` |
| [SelfFLStrong](HarmonicMap/SixSphere/SelfFLStrong.lean) | `self_fl_strong` |
| [SelfFM](HarmonicMap/SixSphere/SelfFM.lean) | `self_mean_linear` |
| [SelfFOAffine](HarmonicMap/SixSphere/SelfFOAffine.lean) | `self_fo_affine` |
| [SelfFOAx](HarmonicMap/SixSphere/SelfFOAx.lean) | `self_fo_ax` |
| [SelfFOCharge](HarmonicMap/SixSphere/SelfFOCharge.lean) | `self_fo_charge` |
| [SelfFOData](HarmonicMap/SixSphere/SelfFOData.lean) | `self_fo_weight`, `self_fo_data` |
| [SelfFOFinite](HarmonicMap/SixSphere/SelfFOFinite.lean) | `self_fo_finite`, `self_fo_tail` |
| [SelfFOInterpolate](HarmonicMap/SixSphere/SelfFOInterpolate.lean) | `self_fo_interpolate` |
| [SelfFOKnots](HarmonicMap/SixSphere/SelfFOKnots.lean) | `self_fo_knot_0`, `self_fo_knot_1`, `self_fo_knot_2`, `self_fo_knot_3`, `self_fo_knot_4`, `self_fo_knot_5`, `self_fo_knot_6` |
| [SelfFOLink](HarmonicMap/SixSphere/SelfFOLink.lean) | `self_fo_link` |
| [SelfFOMoments](HarmonicMap/SixSphere/SelfFOMoments.lean) | `self_fo_moments` |
| [SelfFOPivot](HarmonicMap/SixSphere/SelfFOPivot.lean) | `self_fo_certificate` |
| [SelfFOPotential](HarmonicMap/SixSphere/SelfFOPotential.lean) | `self_fo_potential`, `self_fo_potential_height` |
| [SelfFOProfiles](HarmonicMap/SixSphere/SelfFOProfiles.lean) | `self_fo_profiles` |
| [SelfFOSeries](HarmonicMap/SixSphere/SelfFOSeries.lean) | `self_fo_series` |
| [SelfFOThree](HarmonicMap/SixSphere/SelfFOThree.lean) | `self_fo_three` |
| [SelfFourth](HarmonicMap/SixSphere/SelfFourth.lean) | `self_mean_lt_023` |
| [SelfFourthBudget](HarmonicMap/SixSphere/SelfFourthBudget.lean) | `self_fourth_budget`, `self_fifth_budget` |
| [SelfFourthMoment](HarmonicMap/SixSphere/SelfFourthMoment.lean) | `self_fourth_power` |
| [SelfFourthSlope](HarmonicMap/SixSphere/SelfFourthSlope.lean) | `self_fourth_mean` |
| [SelfFOVector](HarmonicMap/SixSphere/SelfFOVector.lean) | `self_fo_vector` |
| [SelfFrameReflection](HarmonicMap/SixSphere/SelfFrameReflection.lean) | `self_reflection_constants`, `self_reflection_slice`, `self_reflection_mixed` |
| [SelfG10](HarmonicMap/SixSphere/SelfG10.lean) | `self_g_ten`, `isometry_or_g_ten_self` |
| [SelfG10Axes](HarmonicMap/SixSphere/SelfG10Axes.lean) | `self_g_ten_axes` |
| [SelfG10Exclusion](HarmonicMap/SixSphere/SelfG10Exclusion.lean) | `self_g_ten_tangent`, `self_g_ten_exclusion` |
| [SelfG10Lower](HarmonicMap/SixSphere/SelfG10Lower.lean) | `self_g_ten_lower` |
| [SelfG10Ratio](HarmonicMap/SixSphere/SelfG10Ratio.lean) | `self_g_ten_ratio` |
| [SelfG10Test](HarmonicMap/SixSphere/SelfG10Test.lean) | `self_g_ten_test` |
| [SelfG10Upper](HarmonicMap/SixSphere/SelfG10Upper.lean) | `self_g_ten_upper` |
| [SelfG11](HarmonicMap/SixSphere/SelfG11.lean) | `self_g_eleven`, `isometry_or_g_eleven_self` |
| [SelfG11Choice](HarmonicMap/SixSphere/SelfG11Choice.lean) | `self_g_eleven_choice` |
| [SelfG11Lower](HarmonicMap/SixSphere/SelfG11Lower.lean) | `self_g_eleven_lower` |
| [SelfG11Ratio](HarmonicMap/SixSphere/SelfG11Ratio.lean) | `self_g_eleven_ratio` |
| [SelfG11Scalar](HarmonicMap/SixSphere/SelfG11Scalar.lean) | `self_g_eleven_scalar` |
| [SelfG11Square](HarmonicMap/SixSphere/SelfG11Square.lean) | `self_g_eleven_square` |
| [SelfG11Trial](HarmonicMap/SixSphere/SelfG11Trial.lean) | `self_g_eleven_trial`, `self_g_eleven_entry` |
| [SelfG11Upper](HarmonicMap/SixSphere/SelfG11Upper.lean) | `self_g_eleven_upper` |
| [SelfG12](HarmonicMap/SixSphere/SelfG12.lean) | `self_g_twelve`, `isometry_or_g_twelve_self` |
| [SelfG12Absorbed](HarmonicMap/SixSphere/SelfG12Absorbed.lean) | `self_g_twelve_absorbed` |
| [SelfG12Adjacent](HarmonicMap/SixSphere/SelfG12Adjacent.lean) | `self_g_twelve_adjacent` |
| [SelfG12Adjusted](HarmonicMap/SixSphere/SelfG12Adjusted.lean) | `self_g_twelve_adjusted` |
| [SelfG12Collect](HarmonicMap/SixSphere/SelfG12Collect.lean) | `self_g_twelve_collect` |
| [SelfG12Comparison](HarmonicMap/SixSphere/SelfG12Comparison.lean) | `self_g_twelve_comparison` |
| [SelfG12DegreeTwo](HarmonicMap/SixSphere/SelfG12DegreeTwo.lean) | `self_g_twelve_degree_two` |
| [SelfG12Diagonal](HarmonicMap/SixSphere/SelfG12Diagonal.lean) | `self_g_twelve_diagonal` |
| [SelfG12DiagonalCost](HarmonicMap/SixSphere/SelfG12DiagonalCost.lean) | `self_g_twelve_diagonal_cost` |
| [SelfG12EvenSum](HarmonicMap/SixSphere/SelfG12EvenSum.lean) | `self_g_twelve_even_sum` |
| [SelfG12Finish](HarmonicMap/SixSphere/SelfG12Finish.lean) | `self_g_twelve_finish` |
| [SelfG12First](HarmonicMap/SixSphere/SelfG12First.lean) | `self_g_twelve_first_projection_cost` |
| [SelfG12GC](HarmonicMap/SixSphere/SelfG12GC.lean) | `self_g_twelve_gc` |
| [SelfG12Height](HarmonicMap/SixSphere/SelfG12Height.lean) | `self_g_twelve_height`, `self_g_twelve_mean_coeff` |
| [SelfG12High](HarmonicMap/SixSphere/SelfG12High.lean) | `self_g_twelve_high` |
| [SelfG12HighAdjacent](HarmonicMap/SixSphere/SelfG12HighAdjacent.lean) | `self_g_twelve_high_adjacent` |
| [SelfG12HighPair](HarmonicMap/SixSphere/SelfG12HighPair.lean) | `self_g_twelve_high_pair` |
| [SelfG12HighSum](HarmonicMap/SixSphere/SelfG12HighSum.lean) | `self_g_twelve_high_sum` |
| [SelfG12Incident](HarmonicMap/SixSphere/SelfG12Incident.lean) | `self_g_twelve_incident` |
| [SelfG12Inverse](HarmonicMap/SixSphere/SelfG12Inverse.lean) | `self_g_twelve_inverse` |
| [SelfG12Leading](HarmonicMap/SixSphere/SelfG12Leading.lean) | `self_g_twelve_leading` |
| [SelfG12Loss](HarmonicMap/SixSphere/SelfG12Loss.lean) | `self_g_twelve_loss` |
| [SelfG12MeanAbsorption](HarmonicMap/SixSphere/SelfG12MeanAbsorption.lean) | `self_g_twelve_mean_absorption` |
| [SelfG12MeanBound](HarmonicMap/SixSphere/SelfG12MeanBound.lean) | `self_g_twelve_mean_bound` |
| [SelfG12MeanGain](HarmonicMap/SixSphere/SelfG12MeanGain.lean) | `self_g_twelve_mean_gain` |
| [SelfG12MeanSix](HarmonicMap/SixSphere/SelfG12MeanSix.lean) | `self_g_twelve_mean_six` |
| [SelfG12MeanWeight](HarmonicMap/SixSphere/SelfG12MeanWeight.lean) | `self_g_twelve_mean_weight_invariant`, `self_g_twelve_mean_weight` |
| [SelfG12Moments](HarmonicMap/SixSphere/SelfG12Moments.lean) | `self_g_twelve_moments` |
| [SelfG12OddCost](HarmonicMap/SixSphere/SelfG12OddCost.lean) | `self_g_twelve_odd_cost`, `self_g_twelve_odd_weight` |
| [SelfG12OddDegree](HarmonicMap/SixSphere/SelfG12OddDegree.lean) | `self_g_twelve_odd_degree` |
| [SelfG12OddMixed](HarmonicMap/SixSphere/SelfG12OddMixed.lean) | `self_g_twelve_odd_mixed` |
| [SelfG12OddSum](HarmonicMap/SixSphere/SelfG12OddSum.lean) | `self_g_twelve_odd_sum` |
| [SelfG12OffBound](HarmonicMap/SixSphere/SelfG12OffBound.lean) | `self_g_twelve_off_bound` |
| [SelfG12OffDiag](HarmonicMap/SixSphere/SelfG12OffDiag.lean) | `self_g_twelve_off_inner`, `self_g_twelve_off_diag` |
| [SelfG12OffPair](HarmonicMap/SixSphere/SelfG12OffPair.lean) | `self_g_twelve_off_pair` |
| [SelfG12Pairs](HarmonicMap/SixSphere/SelfG12Pairs.lean) | `self_g_twelve_pairs` |
| [SelfG12Parity](HarmonicMap/SixSphere/SelfG12Parity.lean) | `self_g_twelve_parity`, `self_g_twelve_sum` |
| [SelfG12Product](HarmonicMap/SixSphere/SelfG12Product.lean) | `self_g_twelve_product` |
| [SelfG12Projection](HarmonicMap/SixSphere/SelfG12Projection.lean) | `self_g_twelve_projection` |
| [SelfG12QFour](HarmonicMap/SixSphere/SelfG12QFour.lean) | `self_g_twelve_q_four` |
| [SelfG12Ratio](HarmonicMap/SixSphere/SelfG12Ratio.lean) | `self_g_twelve_ratio` |
| [SelfG12Reserve](HarmonicMap/SixSphere/SelfG12Reserve.lean) | `self_g_twelve_cost`, `self_g_twelve_reserve` |
| [SelfG12Rotation](HarmonicMap/SixSphere/SelfG12Rotation.lean) | `self_g_twelve_rotation` |
| [SelfG12Rows](HarmonicMap/SixSphere/SelfG12Rows.lean) | `self_g_twelve_rows` |
| [SelfG12Scalar](HarmonicMap/SixSphere/SelfG12Scalar.lean) | `self_g_twelve_scalar` |
| [SelfG12Slice](HarmonicMap/SixSphere/SelfG12Slice.lean) | `self_polarized_slice`, `self_g_twelve_slice`, `self_g_twelve_slice_two` |
| [SelfG12Spectral](HarmonicMap/SixSphere/SelfG12Spectral.lean) | `self_g_twelve_spectral` |
| [SelfG12Split](HarmonicMap/SixSphere/SelfG12Split.lean) | `self_g_twelve_split` |
| [SelfG12Trial](HarmonicMap/SixSphere/SelfG12Trial.lean) | `self_g_twelve_trial` |
| [SelfG12Variance](HarmonicMap/SixSphere/SelfG12Variance.lean) | `self_g_twelve_variance` |
| [SelfG12Wedge](HarmonicMap/SixSphere/SelfG12Wedge.lean) | `self_g_twelve_wedge` |
| [SelfG12Weights](HarmonicMap/SixSphere/SelfG12Weights.lean) | `self_g_twelve_weights` |
| [SelfG12Width](HarmonicMap/SixSphere/SelfG12Width.lean) | `self_polarized_width`, `self_g_twelve_width` |
| [SelfG12ZC](HarmonicMap/SixSphere/SelfG12ZC.lean) | `self_g_twelve_zc` |
| [SelfG12Zero](HarmonicMap/SixSphere/SelfG12Zero.lean) | `self_g_twelve_zero` |
| [SelfG13](HarmonicMap/SixSphere/SelfG13.lean) | `self_g_thirteen`, `isometry_or_g_thirteen_self` |
| [SelfG13Absorbed](HarmonicMap/SixSphere/SelfG13Absorbed.lean) | `self_g_thirteen_absorbed` |
| [SelfG13Adjacent](HarmonicMap/SixSphere/SelfG13Adjacent.lean) | `self_g_thirteen_adjacent` |
| [SelfG13Comparison](HarmonicMap/SixSphere/SelfG13Comparison.lean) | `self_g_thirteen_comparison` |
| [SelfG13Diagonal](HarmonicMap/SixSphere/SelfG13Diagonal.lean) | `self_g_thirteen_diagonal` |
| [SelfG13Even](HarmonicMap/SixSphere/SelfG13Even.lean) | `self_g_thirteen_even` |
| [SelfG13EvenSum](HarmonicMap/SixSphere/SelfG13EvenSum.lean) | `self_g_thirteen_even_sum` |
| [SelfG13Finish](HarmonicMap/SixSphere/SelfG13Finish.lean) | `self_g_thirteen_finish` |
| [SelfG13Frame](HarmonicMap/SixSphere/SelfG13Frame.lean) | `self_g_thirteen_frame` |
| [SelfG13Inverse](HarmonicMap/SixSphere/SelfG13Inverse.lean) | `self_g_thirteen_inverse` |
| [SelfG13Jensen](HarmonicMap/SixSphere/SelfG13Jensen.lean) | `self_g_thirteen_jensen` |
| [SelfG13JW](HarmonicMap/SixSphere/SelfG13JW.lean) | `self_g_thirteen_jw` |
| [SelfG13Leading](HarmonicMap/SixSphere/SelfG13Leading.lean) | `self_g_thirteen_leading` |
| [SelfG13Mass](HarmonicMap/SixSphere/SelfG13Mass.lean) | `self_g_thirteen_mass` |
| [SelfG13MeanGain](HarmonicMap/SixSphere/SelfG13MeanGain.lean) | `self_g_thirteen_mean_gain` |
| [SelfG13Mixed](HarmonicMap/SixSphere/SelfG13Mixed.lean) | `self_g_thirteen_mixed` |
| [SelfG13Pair](HarmonicMap/SixSphere/SelfG13Pair.lean) | `self_g_thirteen_pair` |
| [SelfG13Payments](HarmonicMap/SixSphere/SelfG13Payments.lean) | `self_g_thirteen_payments` |
| [SelfG13Projection](HarmonicMap/SixSphere/SelfG13Projection.lean) | `self_g_thirteen_projection` |
| [SelfG13ProjectionFour](HarmonicMap/SixSphere/SelfG13ProjectionFour.lean) | `self_g_thirteen_q_four` |
| [SelfG13Scalar](HarmonicMap/SixSphere/SelfG13Scalar.lean) | `self_g_thirteen_scalar` |
| [SelfG13Theta](HarmonicMap/SixSphere/SelfG13Theta.lean) | `self_g_thirteen_theta` |
| [SelfG13Variance](HarmonicMap/SixSphere/SelfG13Variance.lean) | `self_g_thirteen_variance` |
| [SelfG13Wedge](HarmonicMap/SixSphere/SelfG13Wedge.lean) | `self_g_thirteen_wedge` |
| [SelfG14](HarmonicMap/SixSphere/SelfG14.lean) | `self_g_fourteen`, `isometry_or_g_fourteen_self` |
| [SelfG14Adjacent](HarmonicMap/SixSphere/SelfG14Adjacent.lean) | `self_g_fourteen_adjacent` |
| [SelfG14Collect](HarmonicMap/SixSphere/SelfG14Collect.lean) | `self_g_fourteen_collect` |
| [SelfG14EvenSum](HarmonicMap/SixSphere/SelfG14EvenSum.lean) | `self_g_fourteen_even_sum` |
| [SelfG14Frame](HarmonicMap/SixSphere/SelfG14Frame.lean) | `self_g_fourteen_frame` |
| [SelfG14Height](HarmonicMap/SixSphere/SelfG14Height.lean) | `self_g_fourteen_height`, `self_g_fourteen_mean_coeff` |
| [SelfG14High](HarmonicMap/SixSphere/SelfG14High.lean) | `self_g_fourteen_high` |
| [SelfG14Leading](HarmonicMap/SixSphere/SelfG14Leading.lean) | `self_g_fourteen_leading` |
| [SelfG14Payments](HarmonicMap/SixSphere/SelfG14Payments.lean) | `self_g_fourteen_payments` |
| [SelfG14Ratio](HarmonicMap/SixSphere/SelfG14Ratio.lean) | `self_g_fourteen_ratio` |
| [SelfG14Reserve](HarmonicMap/SixSphere/SelfG14Reserve.lean) | `self_g_fourteen_reserve` |
| [SelfG14Scalar](HarmonicMap/SixSphere/SelfG14Scalar.lean) | `self_g_fourteen_scalar` |
| [SelfG14Variance](HarmonicMap/SixSphere/SelfG14Variance.lean) | `self_g_fourteen_variance` |
| [SelfG15](HarmonicMap/SixSphere/SelfG15.lean) | `self_g_fifteen`, `isometry_or_g_fifteen_self` |
| [SelfG15Absorbed](HarmonicMap/SixSphere/SelfG15Absorbed.lean) | `self_g_fifteen_absorbed` |
| [SelfG15Adjacent](HarmonicMap/SixSphere/SelfG15Adjacent.lean) | `self_g_fifteen_adjacent` |
| [SelfG15Adjusted](HarmonicMap/SixSphere/SelfG15Adjusted.lean) | `self_g_fifteen_adjusted` |
| [SelfG15Collect](HarmonicMap/SixSphere/SelfG15Collect.lean) | `self_g_fifteen_collect` |
| [SelfG15Comparison](HarmonicMap/SixSphere/SelfG15Comparison.lean) | `self_g_fifteen_comparison` |
| [SelfG15DegreeTwo](HarmonicMap/SixSphere/SelfG15DegreeTwo.lean) | `self_g_nineteen_degree_two_scalar`, `self_g_fifteen_degree_two_scalar`, `self_g_fifteen_degree_two` |
| [SelfG15Diagonal](HarmonicMap/SixSphere/SelfG15Diagonal.lean) | `self_g_nineteen_diagonal_gain`, `self_g_fifteen_diagonal` |
| [SelfG15DiagonalCost](HarmonicMap/SixSphere/SelfG15DiagonalCost.lean) | `self_g_fifteen_diagonal_cost` |
| [SelfG15EvenSum](HarmonicMap/SixSphere/SelfG15EvenSum.lean) | `self_g_fifteen_even_collect`, `self_g_nineteen_even_sum`, `self_g_fifteen_even_sum` |
| [SelfG15Finish](HarmonicMap/SixSphere/SelfG15Finish.lean) | `self_g_fifteen_finish` |
| [SelfG15First](HarmonicMap/SixSphere/SelfG15First.lean) | `self_g_fifteen_first_projection_cost` |
| [SelfG15Frame](HarmonicMap/SixSphere/SelfG15Frame.lean) | `self_g_fifteen_frame` |
| [SelfG15GC](HarmonicMap/SixSphere/SelfG15GC.lean) | `self_g_fifteen_gc` |
| [SelfG15Height](HarmonicMap/SixSphere/SelfG15Height.lean) | `self_g_fifteen_height`, `self_g_fifteen_mean_coeff` |
| [SelfG15High](HarmonicMap/SixSphere/SelfG15High.lean) | `self_g_fifteen_high` |
| [SelfG15HighAdjacent](HarmonicMap/SixSphere/SelfG15HighAdjacent.lean) | `self_g_fifteen_high_adjacent` |
| [SelfG15HighPair](HarmonicMap/SixSphere/SelfG15HighPair.lean) | `self_g_fifteen_high_pair` |
| [SelfG15HighSum](HarmonicMap/SixSphere/SelfG15HighSum.lean) | `self_g_fifteen_high_sum` |
| [SelfG15Incident](HarmonicMap/SixSphere/SelfG15Incident.lean) | `self_g_fifteen_incident` |
| [SelfG15Leading](HarmonicMap/SixSphere/SelfG15Leading.lean) | `self_g_fifteen_leading` |
| [SelfG15Loss](HarmonicMap/SixSphere/SelfG15Loss.lean) | `self_g_fifteen_loss` |
| [SelfG15MeanAbsorption](HarmonicMap/SixSphere/SelfG15MeanAbsorption.lean) | `self_g_fifteen_mean_absorption` |
| [SelfG15MeanBound](HarmonicMap/SixSphere/SelfG15MeanBound.lean) | `self_g_fifteen_two_weights`, `self_g_fifteen_mean_bound` |
| [SelfG15MeanGain](HarmonicMap/SixSphere/SelfG15MeanGain.lean) | `self_g_fifteen_mean_gain` |
| [SelfG15OddMixed](HarmonicMap/SixSphere/SelfG15OddMixed.lean) | `self_g_fifteen_odd_mixed` |
| [SelfG15OddSum](HarmonicMap/SixSphere/SelfG15OddSum.lean) | `self_g_fifteen_odd_sum` |
| [SelfG15Pairs](HarmonicMap/SixSphere/SelfG15Pairs.lean) | `self_g_fifteen_pairs` |
| [SelfG15Projection](HarmonicMap/SixSphere/SelfG15Projection.lean) | `self_g_fifteen_projection` |
| [SelfG15QFour](HarmonicMap/SixSphere/SelfG15QFour.lean) | `self_g_fifteen_q_four_axes`, `self_g_fifteen_q_four_ladder`, `self_g_fifteen_q_four_pair`, `self_g_fifteen_q_four` |
| [SelfG15Range](HarmonicMap/SixSphere/SelfG15Range.lean) | `self_g_fifteen_range` |
| [SelfG15Ratio](HarmonicMap/SixSphere/SelfG15Ratio.lean) | `self_g_fifteen_ratio` |
| [SelfG15Reserve](HarmonicMap/SixSphere/SelfG15Reserve.lean) | `self_g_fifteen_cost`, `self_g_fifteen_reserve` |
| [SelfG15Rotation](HarmonicMap/SixSphere/SelfG15Rotation.lean) | `self_g_fifteen_odd_cost`, `self_g_fifteen_rotation` |
| [SelfG15Rows](HarmonicMap/SixSphere/SelfG15Rows.lean) | `self_g_fifteen_rows` |
| [SelfG15Scalar](HarmonicMap/SixSphere/SelfG15Scalar.lean) | `self_g_fifteen_a`, `self_g_fifteen_b`, `self_g_fifteen_c` |
| [SelfG15SharpRatio](HarmonicMap/SixSphere/SelfG15SharpRatio.lean) | `self_g_fifteen_sharp_ratio` |
| [SelfG15Slice](HarmonicMap/SixSphere/SelfG15Slice.lean) | `self_g_fifteen_slice` |
| [SelfG15Spectral](HarmonicMap/SixSphere/SelfG15Spectral.lean) | `self_g_fifteen_spectral` |
| [SelfG15Split](HarmonicMap/SixSphere/SelfG15Split.lean) | `self_g_fifteen_split` |
| [SelfG15Theta](HarmonicMap/SixSphere/SelfG15Theta.lean) | `self_g_fifteen_theta` |
| [SelfG15ThetaTwo](HarmonicMap/SixSphere/SelfG15ThetaTwo.lean) | `self_g_fifteen_theta_two_reciprocal`, `self_g_fifteen_theta_two` |
| [SelfG15Trial](HarmonicMap/SixSphere/SelfG15Trial.lean) | `self_g_fifteen_trial` |
| [SelfG15Variance](HarmonicMap/SixSphere/SelfG15Variance.lean) | `self_g_fifteen_variance` |
| [SelfG15Wedge](HarmonicMap/SixSphere/SelfG15Wedge.lean) | `self_g_fifteen_wedge` |
| [SelfG15Weights](HarmonicMap/SixSphere/SelfG15Weights.lean) | `self_g_fifteen_weights` |
| [SelfG15Width](HarmonicMap/SixSphere/SelfG15Width.lean) | `self_g_fifteen_width` |
| [SelfG15ZC](HarmonicMap/SixSphere/SelfG15ZC.lean) | `self_g_fifteen_zc` |
| [SelfG16](HarmonicMap/SixSphere/SelfG16.lean) | `isometry_or_g_sixteen_self` |
| [SelfG16Displacement](HarmonicMap/SixSphere/SelfG16Displacement.lean) | `self_g_sixteen_energy`, `self_g_sixteen_displacement` |
| [SelfG16Moment](HarmonicMap/SixSphere/SelfG16Moment.lean) | `self_radial_reference_bounds`, `self_g_sixteen_moment_sq`, `self_g_sixteen_epsilon` |
| [SelfG16Polynomial](HarmonicMap/SixSphere/SelfG16Polynomial.lean) | `self_g_sixteen_polynomial` |
| [SelfG16Variance](HarmonicMap/SixSphere/SelfG16Variance.lean) | `self_g_sixteen_vs`, `self_g_sixteen_variance` |
| [SelfG17](HarmonicMap/SixSphere/SelfG17.lean) | `isometry_or_g_seventeen_self` |
| [SelfG17Bounds](HarmonicMap/SixSphere/SelfG17Bounds.lean) | `self_g_seventeen_bounds`, `self_g_seventeen_a_bound` |
| [SelfG17Scalar](HarmonicMap/SixSphere/SelfG17Scalar.lean) | `self_g_seventeen_scalar` |
| [SelfG17Size](HarmonicMap/SixSphere/SelfG17Size.lean) | `self_g_seventeen_sm` |
| [SelfG17Zonal](HarmonicMap/SixSphere/SelfG17Zonal.lean) | `self_zonal_norm`, `self_g_seventeen_zonal` |
| [SelfG18](HarmonicMap/SixSphere/SelfG18.lean) | `isometry_or_g_eighteen_self` |
| [SelfG18Absorbed](HarmonicMap/SixSphere/SelfG18Absorbed.lean) | `self_g_eighteen_absorbed` |
| [SelfG18Adjacent](HarmonicMap/SixSphere/SelfG18Adjacent.lean) | `self_g_eighteen_adjacent` |
| [SelfG18Average](HarmonicMap/SixSphere/SelfG18Average.lean) | `self_g_eighteen_average` |
| [SelfG18Bessel](HarmonicMap/SixSphere/SelfG18Bessel.lean) | `self_g_eighteen_bessel` |
| [SelfG18Centered](HarmonicMap/SixSphere/SelfG18Centered.lean) | `self_g_eighteen_centered` |
| [SelfG18Chord](HarmonicMap/SixSphere/SelfG18Chord.lean) | `self_g_eighteen_chord` |
| [SelfG18Collect](HarmonicMap/SixSphere/SelfG18Collect.lean) | `self_g_eighteen_collect` |
| [SelfG18Collection](HarmonicMap/SixSphere/SelfG18Collection.lean) | `self_g_eighteen_collection` |
| [SelfG18Comparison](HarmonicMap/SixSphere/SelfG18Comparison.lean) | `self_g_eighteen_comparison` |
| [SelfG18Complement](HarmonicMap/SixSphere/SelfG18Complement.lean) | `self_g_eighteen_complement`, `self_g_eighteen_complement_q_four` |
| [SelfG18Decomposition](HarmonicMap/SixSphere/SelfG18Decomposition.lean) | `self_g_eighteen_decomposition` |
| [SelfG18DegreeTwo](HarmonicMap/SixSphere/SelfG18DegreeTwo.lean) | `self_g_eighteen_degree_two` |
| [SelfG18Diagonal](HarmonicMap/SixSphere/SelfG18Diagonal.lean) | `self_g_eighteen_diagonal`, `self_g_eighteen_mixed_diagonal`, `self_g_eighteen_diagonal_le` |
| [SelfG18DiagonalFrame](HarmonicMap/SixSphere/SelfG18DiagonalFrame.lean) | `self_g_eighteen_diagonal_frame` |
| [SelfG18Edge](HarmonicMap/SixSphere/SelfG18Edge.lean) | `self_g_eighteen_edge` |
| [SelfG18EdgeSupport](HarmonicMap/SixSphere/SelfG18EdgeSupport.lean) | `self_g_eighteen_edge_support` |
| [SelfG18EMFrame](HarmonicMap/SixSphere/SelfG18EMFrame.lean) | `self_g_eighteen_em_frame` |
| [SelfG18EMOdd](HarmonicMap/SixSphere/SelfG18EMOdd.lean) | `self_g_eighteen_weight`, `self_g_eighteen_em_odd` |
| [SelfG18EMTwo](HarmonicMap/SixSphere/SelfG18EMTwo.lean) | `self_g_eighteen_em_two` |
| [SelfG18EvenMean](HarmonicMap/SixSphere/SelfG18EvenMean.lean) | `self_g_eighteen_even_mean` |
| [SelfG18EvenSum](HarmonicMap/SixSphere/SelfG18EvenSum.lean) | `self_g_eighteen_even_sum` |
| [SelfG18Frame](HarmonicMap/SixSphere/SelfG18Frame.lean) | `self_g_eighteen_frame` |
| [SelfG18J](HarmonicMap/SixSphere/SelfG18J.lean) | `self_g_eighteen_j` |
| [SelfG18Length](HarmonicMap/SixSphere/SelfG18Length.lean) | `self_g_eighteen_length`, `self_g_eighteen_length_pair` |
| [SelfG18Loss](HarmonicMap/SixSphere/SelfG18Loss.lean) | `self_g_eighteen_loss` |
| [SelfG18MeanAbsorption](HarmonicMap/SixSphere/SelfG18MeanAbsorption.lean) | `self_g_eighteen_mean_absorption` |
| [SelfG18MeanBound](HarmonicMap/SixSphere/SelfG18MeanBound.lean) | `self_g_eighteen_mean_bound` |
| [SelfG18MeanCost](HarmonicMap/SixSphere/SelfG18MeanCost.lean) | `self_g_eighteen_mean_cost` |
| [SelfG18MixedLoss](HarmonicMap/SixSphere/SelfG18MixedLoss.lean) | `self_g_eighteen_mixed_loss` |
| [SelfG18MixedPair](HarmonicMap/SixSphere/SelfG18MixedPair.lean) | `self_g_eighteen_mixed_pair` |
| [SelfG18Normalize](HarmonicMap/SixSphere/SelfG18Normalize.lean) | `self_g_eighteen_normalize` |
| [SelfG18OddMass](HarmonicMap/SixSphere/SelfG18OddMass.lean) | `self_g_eighteen_odd_mass` |
| [SelfG18Orthogonal](HarmonicMap/SixSphere/SelfG18Orthogonal.lean) | `self_reflection_quadratic`, `self_g_eighteen_orthogonal` |
| [SelfG18OtherPair](HarmonicMap/SixSphere/SelfG18OtherPair.lean) | `self_g_eighteen_other_pair` |
| [SelfG18Parity](HarmonicMap/SixSphere/SelfG18Parity.lean) | `self_g_eighteen_parity_mass`, `self_g_eighteen_parity_weight`, `self_g_eighteen_parity_pair` |
| [SelfG18Product](HarmonicMap/SixSphere/SelfG18Product.lean) | `self_g_eighteen_product` |
| [SelfG18Raising](HarmonicMap/SixSphere/SelfG18Raising.lean) | `self_g_eighteen_raising` |
| [SelfG18RaisingSum](HarmonicMap/SixSphere/SelfG18RaisingSum.lean) | `self_g_eighteen_raising_sum` |
| [SelfG18Rotation](HarmonicMap/SixSphere/SelfG18Rotation.lean) | `self_g_eighteen_rotation`, `self_g_eighteen_rotation_weighted` |
| [SelfG18Scalar](HarmonicMap/SixSphere/SelfG18Scalar.lean) | `self_g_eighteen_scalar`, `self_g_eighteen_unscale` |
| [SelfG18Skew](HarmonicMap/SixSphere/SelfG18Skew.lean) | `self_g_eighteen_skew` |
| [SelfG18Slice](HarmonicMap/SixSphere/SelfG18Slice.lean) | `self_g_eighteen_slice` |
| [SelfG18Split](HarmonicMap/SixSphere/SelfG18Split.lean) | `self_quadratic_ext`, `self_g_eighteen_split` |
| [SelfG18Target](HarmonicMap/SixSphere/SelfG18Target.lean) | `self_g_eighteen_target_mass`, `self_g_eighteen_target_pair` |
| [SelfG18Weighted](HarmonicMap/SixSphere/SelfG18Weighted.lean) | `self_g_eighteen_weighted` |
| [SelfG18Zonal](HarmonicMap/SixSphere/SelfG18Zonal.lean) | `self_g_eighteen_zonal` |
| [SelfG19](HarmonicMap/SixSphere/SelfG19.lean) | `isometry_or_g_nineteen_self` |
| [SelfG19Adjusted](HarmonicMap/SixSphere/SelfG19Adjusted.lean) | `self_g_nineteen_adjusted` |
| [SelfG19Block](HarmonicMap/SixSphere/SelfG19Block.lean) | `self_g_nineteen_fourth`, `self_g_nineteen_block` |
| [SelfG19Coefficients](HarmonicMap/SixSphere/SelfG19Coefficients.lean) | `self_g_nineteen_coefficients`, `self_g_nineteen_young` |
| [SelfG19Collect](HarmonicMap/SixSphere/SelfG19Collect.lean) | `self_g_nineteen_collect` |
| [SelfG19Combined](HarmonicMap/SixSphere/SelfG19Combined.lean) | `self_g_nineteen_combined` |
| [SelfG19Comparison](HarmonicMap/SixSphere/SelfG19Comparison.lean) | `self_g_nineteen_comparison` |
| [SelfG19Diagonal](HarmonicMap/SixSphere/SelfG19Diagonal.lean) | `self_g_nineteen_diagonal` |
| [SelfG19Finish](HarmonicMap/SixSphere/SelfG19Finish.lean) | `self_g_nineteen_finish` |
| [SelfG19Frame](HarmonicMap/SixSphere/SelfG19Frame.lean) | `self_g_nineteen_frame` |
| [SelfG19GC](HarmonicMap/SixSphere/SelfG19GC.lean) | `self_g_nineteen_gc` |
| [SelfG19Leading](HarmonicMap/SixSphere/SelfG19Leading.lean) | `self_g_nineteen_leading` |
| [SelfG19MeanCoeff](HarmonicMap/SixSphere/SelfG19MeanCoeff.lean) | `self_g_nineteen_mean_coeff` |
| [SelfG19Pairs](HarmonicMap/SixSphere/SelfG19Pairs.lean) | `self_g_nineteen_ratio`, `self_g_nineteen_pairs` |
| [SelfG19Reduction](HarmonicMap/SixSphere/SelfG19Reduction.lean) | `self_g_nineteen_reduction` |
| [SelfG19Reserve](HarmonicMap/SixSphere/SelfG19Reserve.lean) | `self_g_nineteen_reserve_cubic`, `self_g_nineteen_reserve_split`, `self_g_nineteen_reserve`, `self_g_nineteen_projection` |
| [SelfG19Rotation](HarmonicMap/SixSphere/SelfG19Rotation.lean) | `self_g_nineteen_odd_cost`, `self_g_nineteen_rotation` |
| [SelfG19Scalar](HarmonicMap/SixSphere/SelfG19Scalar.lean) | `self_g_nineteen_scalar` |
| [SelfG19Spectral](HarmonicMap/SixSphere/SelfG19Spectral.lean) | `self_g_nineteen_spectral` |
| [SelfG19Tangent](HarmonicMap/SixSphere/SelfG19Tangent.lean) | `self_g_nineteen_rhs`, `self_g_nineteen_tangent`, `self_g_nineteen_tangent_rounded` |
| [SelfG19Theta](HarmonicMap/SixSphere/SelfG19Theta.lean) | `self_g_nineteen_theta` |
| [SelfG19Trace](HarmonicMap/SixSphere/SelfG19Trace.lean) | `self_g_nineteen_trace` |
| [SelfG19Trial](HarmonicMap/SixSphere/SelfG19Trial.lean) | `self_g_nineteen_trial` |
| [SelfG19Zonal](HarmonicMap/SixSphere/SelfG19Zonal.lean) | `self_g_nineteen_zonal` |
| [SelfG8](HarmonicMap/SixSphere/SelfG8.lean) | `self_g_eight`, `isometry_or_g_eight_self` |
| [SelfG8Choice](HarmonicMap/SixSphere/SelfG8Choice.lean) | `self_g_eight_choice` |
| [SelfG8Lower](HarmonicMap/SixSphere/SelfG8Lower.lean) | `self_g_eight_lower` |
| [SelfG8Moments](HarmonicMap/SixSphere/SelfG8Moments.lean) | `self_g_eight_moments` |
| [SelfG8Scalar](HarmonicMap/SixSphere/SelfG8Scalar.lean) | `self_g_eight_scalar` |
| [SelfG8Square](HarmonicMap/SixSphere/SelfG8Square.lean) | `self_g_eight_square` |
| [SelfG8Trial](HarmonicMap/SixSphere/SelfG8Trial.lean) | `self_g_eight_trial`, `self_g_eight_entry` |
| [SelfG8Upper](HarmonicMap/SixSphere/SelfG8Upper.lean) | `self_g_eight_upper` |
| [SelfG9](HarmonicMap/SixSphere/SelfG9.lean) | `self_g_nine`, `isometry_or_g_nine_self` |
| [SelfGapAXSix](HarmonicMap/SixSphere/SelfGapAXSix.lean) | `self_gap_ax_six` |
| [SelfGapCenters](HarmonicMap/SixSphere/SelfGapCenters.lean) | `self_gap_centers` |
| [SelfGapDerivative](HarmonicMap/SixSphere/SelfGapDerivative.lean) | `self_gap_derivative` |
| [SelfGapEndpoint](HarmonicMap/SixSphere/SelfGapEndpoint.lean) | `self_gap_endpoint` |
| [SelfGapEven](HarmonicMap/SixSphere/SelfGapEven.lean) | `self_gap_even_centered` |
| [SelfGapEvenMean](HarmonicMap/SixSphere/SelfGapEvenMean.lean) | `self_gap_even_mean`, `self_gap_even` |
| [SelfGapGeneral](HarmonicMap/SixSphere/SelfGapGeneral.lean) | `self_gap_center`, `self_gap_general` |
| [SelfGapHeight](HarmonicMap/SixSphere/SelfGapHeight.lean) | `self_gap_height_weight`, `self_gap_height` |
| [SelfGapLift](HarmonicMap/SixSphere/SelfGapLift.lean) | `self_gap_lift`, `self_gap_affine` |
| [SelfGapMean](HarmonicMap/SixSphere/SelfGapMean.lean) | `self_gap_mean` |
| [SelfGapMoments](HarmonicMap/SixSphere/SelfGapMoments.lean) | `self_gap_moments` |
| [SelfGapOdd](HarmonicMap/SixSphere/SelfGapOdd.lean) | `self_gap_odd_first`, `self_gap_odd_second` |
| [SelfGapOddBounds](HarmonicMap/SixSphere/SelfGapOddBounds.lean) | `self_gap_odd_bounds`, `self_gap_odd` |
| [SelfGapOddHeight](HarmonicMap/SixSphere/SelfGapOddHeight.lean) | `self_gap_odd_height` |
| [SelfGapPrimitive](HarmonicMap/SixSphere/SelfGapPrimitive.lean) | `self_gap_primitive` |
| [SelfGapProjection](HarmonicMap/SixSphere/SelfGapProjection.lean) | `self_gap_projection` |
| [SelfGapQuotient](HarmonicMap/SixSphere/SelfGapQuotient.lean) | `self_gap_quotient_zero`, `self_gap_quotient`, `self_gap_quotient_energy` |
| [SelfGapRadius](HarmonicMap/SixSphere/SelfGapRadius.lean) | `self_gap_mem`, `self_gap_radius` |
| [SelfGapTransfer](HarmonicMap/SixSphere/SelfGapTransfer.lean) | `self_gap_transfer` |
| [SelfGapTwin](HarmonicMap/SixSphere/SelfGapTwin.lean) | `self_gap_twin_first`, `self_gap_twin_second` |
| [SelfGapVariance](HarmonicMap/SixSphere/SelfGapVariance.lean) | `self_gap_weighted`, `self_gap_variance` |
| [SelfGC](HarmonicMap/SixSphere/SelfGC.lean) | `self_gc_of_gd_reserve`, `self_gc_of_gd`, `self_gc` |
| [SelfGCScalar](HarmonicMap/SixSphere/SelfGCScalar.lean) | `self_gc_scalar`, `self_kE_split`, `self_gc_even_sum` |
| [SelfGD](HarmonicMap/SixSphere/SelfGD.lean) | `self_gd`, `self_gd_eq` |
| [SelfGPAllocation](HarmonicMap/SixSphere/SelfGPAllocation.lean) | `self_gp_allocation` |
| [SelfGPArc](HarmonicMap/SixSphere/SelfGPArc.lean) | `self_gp_arc` |
| [SelfGPCharge](HarmonicMap/SixSphere/SelfGPCharge.lean) | `self_gp_charge` |
| [SelfGPCost](HarmonicMap/SixSphere/SelfGPCost.lean) | `self_gp_cost_with_charge`, `self_gp_cost` |
| [SelfGPCross](HarmonicMap/SixSphere/SelfGPCross.lean) | `self_gp_cross` |
| [SelfGPCubic](HarmonicMap/SixSphere/SelfGPCubic.lean) | `self_gp_projected`, `self_gp_cubic` |
| [SelfGPDual](HarmonicMap/SixSphere/SelfGPDual.lean) | `self_gp_dual` |
| [SelfGPFloor](HarmonicMap/SixSphere/SelfGPFloor.lean) | `self_gp_floor` |
| [SelfGPGain](HarmonicMap/SixSphere/SelfGPGain.lean) | `self_gp_gain` |
| [SelfGPGram](HarmonicMap/SixSphere/SelfGPGram.lean) | `self_gp_gram` |
| [SelfGPHeight](HarmonicMap/SixSphere/SelfGPHeight.lean) | `self_gp_height` |
| [SelfGPLoss](HarmonicMap/SixSphere/SelfGPLoss.lean) | `self_gp_loss` |
| [SelfGPMatched](HarmonicMap/SixSphere/SelfGPMatched.lean) | `self_gp_matched_with_charge`, `self_gp_matched` |
| [SelfGPMixed](HarmonicMap/SixSphere/SelfGPMixed.lean) | `self_gp_mixed` |
| [SelfGPMoments](HarmonicMap/SixSphere/SelfGPMoments.lean) | `self_gp_moments` |
| [SelfGPOdd](HarmonicMap/SixSphere/SelfGPOdd.lean) | `self_gp_odd` |
| [SelfGPParameters](HarmonicMap/SixSphere/SelfGPParameters.lean) | `self_gp_parameters` |
| [SelfGPPotential](HarmonicMap/SixSphere/SelfGPPotential.lean) | `self_gp_potential` |
| [SelfGPProfile](HarmonicMap/SixSphere/SelfGPProfile.lean) | `self_gp_profile` |
| [SelfGPRadial](HarmonicMap/SixSphere/SelfGPRadial.lean) | `self_gp_radial` |
| [SelfGPRatio](HarmonicMap/SixSphere/SelfGPRatio.lean) | `self_gp_ratio` |
| [SelfGPReserve](HarmonicMap/SixSphere/SelfGPReserve.lean) | `self_gp_reserve` |
| [SelfGPScalar](HarmonicMap/SixSphere/SelfGPScalar.lean) | `self_gp_subtraction`, `self_gp_scalar` |
| [SelfGPSigned](HarmonicMap/SixSphere/SelfGPSigned.lean) | `self_gp_signed` |
| [SelfGPSplit](HarmonicMap/SixSphere/SelfGPSplit.lean) | `self_gp_split` |
| [SelfGPTail](HarmonicMap/SixSphere/SelfGPTail.lean) | `self_gp_tail` |
| [SelfGPTrace](HarmonicMap/SixSphere/SelfGPTrace.lean) | `self_gp_trace_weighted`, `self_gp_trace` |
| [SelfGPTwo](HarmonicMap/SixSphere/SelfGPTwo.lean) | `self_gp_two_with_charge`, `self_gp_two` |
| [SelfGPVariance](HarmonicMap/SixSphere/SelfGPVariance.lean) | `self_gp_variance` |
| [SelfGPWeak](HarmonicMap/SixSphere/SelfGPWeak.lean) | `self_gp_weak` |
| [SelfGPWeakTail](HarmonicMap/SixSphere/SelfGPWeakTail.lean) | `self_gp_weak_tail` |
| [SelfHBAdjusted](HarmonicMap/SixSphere/SelfHBAdjusted.lean) | `self_hb_adjusted` |
| [SelfHBColumnMatch](HarmonicMap/SixSphere/SelfHBColumnMatch.lean) | `self_hb_column_match` |
| [SelfHBColumnSum](HarmonicMap/SixSphere/SelfHBColumnSum.lean) | `self_hb_column_sum` |
| [SelfHBContinuous](HarmonicMap/SixSphere/SelfHBContinuous.lean) | `self_hb_step_continuous`, `self_hb_mass_continuous`, `self_hb_continuous`, `self_hb_angular_continuous` |
| [SelfHBEven](HarmonicMap/SixSphere/SelfHBEven.lean) | `self_hb_even` |
| [SelfHBEvenComplete](HarmonicMap/SixSphere/SelfHBEvenComplete.lean) | `self_hb_even_complete` |
| [SelfHBEvenDerivative](HarmonicMap/SixSphere/SelfHBEvenDerivative.lean) | `self_hb_even_derivative` |
| [SelfHBEvenLink](HarmonicMap/SixSphere/SelfHBEvenLink.lean) | `self_hb_even_link` |
| [SelfHBEvenRound](HarmonicMap/SixSphere/SelfHBEvenRound.lean) | `self_hb_even_round` |
| [SelfHBEvenRow](HarmonicMap/SixSphere/SelfHBEvenRow.lean) | `self_hb_even_row` |
| [SelfHBEvenSpectrum](HarmonicMap/SixSphere/SelfHBEvenSpectrum.lean) | `self_hb_even_spectrum` |
| [SelfHBEvenTarget](HarmonicMap/SixSphere/SelfHBEvenTarget.lean) | `self_hb_strong_mass`, `self_hb_even_target` |
| [SelfHBFirstMass](HarmonicMap/SixSphere/SelfHBFirstMass.lean) | `self_hb_first_mass` |
| [SelfHBFirstRound](HarmonicMap/SixSphere/SelfHBFirstRound.lean) | `self_hb_first_round` |
| [SelfHBGap](HarmonicMap/SixSphere/SelfHBGap.lean) | `self_hb_gap` |
| [SelfHBGapLink](HarmonicMap/SixSphere/SelfHBGapLink.lean) | `self_hb_equator`, `self_hb_gap_link` |
| [SelfHBGapModes](HarmonicMap/SixSphere/SelfHBGapModes.lean) | `self_hb_gap_modes` |
| [SelfHBInput](HarmonicMap/SixSphere/SelfHBInput.lean) | `self_hb_input`, `self_hb_odd` |
| [SelfHBLowering](HarmonicMap/SixSphere/SelfHBLowering.lean) | `self_hb_lowering` |
| [SelfHBMatched](HarmonicMap/SixSphere/SelfHBMatched.lean) | `self_hb_matched` |
| [SelfHBOddCoeff](HarmonicMap/SixSphere/SelfHBOddCoeff.lean) | `self_hb_odd_coeff` |
| [SelfHBOddComplete](HarmonicMap/SixSphere/SelfHBOddComplete.lean) | `self_hb_odd_complete` |
| [SelfHBOddCoordinate](HarmonicMap/SixSphere/SelfHBOddCoordinate.lean) | `self_hb_odd_coordinate` |
| [SelfHBOddCorrection](HarmonicMap/SixSphere/SelfHBOddCorrection.lean) | `self_hb_odd_correction` |
| [SelfHBOddLift](HarmonicMap/SixSphere/SelfHBOddLift.lean) | `self_hb_odd_lift` |
| [SelfHBOddLink](HarmonicMap/SixSphere/SelfHBOddLink.lean) | `self_hb_odd_link` |
| [SelfHBOddMean](HarmonicMap/SixSphere/SelfHBOddMean.lean) | `self_hb_odd_mean` |
| [SelfHBOddMode](HarmonicMap/SixSphere/SelfHBOddMode.lean) | `self_hb_odd_mode` |
| [SelfHBOddRound](HarmonicMap/SixSphere/SelfHBOddRound.lean) | `self_hb_odd_round` |
| [SelfHBOddRow](HarmonicMap/SixSphere/SelfHBOddRow.lean) | `self_hb_odd_row` |
| [SelfHBOddTail](HarmonicMap/SixSphere/SelfHBOddTail.lean) | `self_hb_odd_tail` |
| [SelfHBOddTotal](HarmonicMap/SixSphere/SelfHBOddTotal.lean) | `self_hb_odd_total` |
| [SelfHBOddWeights](HarmonicMap/SixSphere/SelfHBOddWeights.lean) | `self_hb_odd_weights` |
| [SelfHBOneCoordinates](HarmonicMap/SixSphere/SelfHBOneCoordinates.lean) | `self_hb_one_coordinates` |
| [SelfHBOneLowering](HarmonicMap/SixSphere/SelfHBOneLowering.lean) | `self_hb_odd_lowering` |
| [SelfHBOneNorms](HarmonicMap/SixSphere/SelfHBOneNorms.lean) | `self_hb_one_norms` |
| [SelfHBOnePoint](HarmonicMap/SixSphere/SelfHBOnePoint.lean) | `self_hb_one_point` |
| [SelfHBOnePrice](HarmonicMap/SixSphere/SelfHBOnePrice.lean) | `self_hb_one_price` |
| [SelfHBOneSplit](HarmonicMap/SixSphere/SelfHBOneSplit.lean) | `self_hb_one_split` |
| [SelfHBPair](HarmonicMap/SixSphere/SelfHBPair.lean) | `self_hb_pair` |
| [SelfHBPairLink](HarmonicMap/SixSphere/SelfHBPairLink.lean) | `self_hb_pair_link` |
| [SelfHBProfiles](HarmonicMap/SixSphere/SelfHBProfiles.lean) | `self_hb_profiles` |
| [SelfHBRegular](HarmonicMap/SixSphere/SelfHBRegular.lean) | `self_hb_regular` |
| [SelfHBRotation](HarmonicMap/SixSphere/SelfHBRotation.lean) | `self_hb_rotation` |
| [SelfHBRoundProfile](HarmonicMap/SixSphere/SelfHBRoundProfile.lean) | `self_hb_round_profile` |
| [SelfHBRows](HarmonicMap/SixSphere/SelfHBRows.lean) | `self_hb_rows` |
| [SelfHBShift](HarmonicMap/SixSphere/SelfHBShift.lean) | `self_hb_shift` |
| [SelfHBTopFive](HarmonicMap/SixSphere/SelfHBTopFive.lean) | `self_hb_top_five` |
| [SelfHBTwoColumn](HarmonicMap/SixSphere/SelfHBTwoColumn.lean) | `self_hb_two_column` |
| [SelfHBTwoCost](HarmonicMap/SixSphere/SelfHBTwoCost.lean) | `self_hb_two_cost` |
| [SelfHBTwoEven](HarmonicMap/SixSphere/SelfHBTwoEven.lean) | `self_hb_two_even` |
| [SelfHBTwoEvenPrice](HarmonicMap/SixSphere/SelfHBTwoEvenPrice.lean) | `self_hb_two_even_price` |
| [SelfHBTwoOdd](HarmonicMap/SixSphere/SelfHBTwoOdd.lean) | `self_hb_two_odd` |
| [SelfHBTwoOddFull](HarmonicMap/SixSphere/SelfHBTwoOddFull.lean) | `self_hb_two_odd_full` |
| [SelfHBTwoOddJoin](HarmonicMap/SixSphere/SelfHBTwoOddJoin.lean) | `self_hb_two_odd_join` |
| [SelfHBTwoOddMass](HarmonicMap/SixSphere/SelfHBTwoOddMass.lean) | `self_hb_two_odd_mass` |
| [SelfHBTwoOddPrice](HarmonicMap/SixSphere/SelfHBTwoOddPrice.lean) | `self_hb_two_odd_price` |
| [SelfHBTwoOddSummable](HarmonicMap/SixSphere/SelfHBTwoOddSummable.lean) | `self_hb_two_odd_summable` |
| [SelfHBTwoProfile](HarmonicMap/SixSphere/SelfHBTwoProfile.lean) | `self_hb_two_profile` |
| [SelfHBZero](HarmonicMap/SixSphere/SelfHBZero.lean) | `self_hb_zero`, `self_hb_one` |
| [SelfHBZeroKinetic](HarmonicMap/SixSphere/SelfHBZeroKinetic.lean) | `self_hb_zero_kinetic` |
| [SelfHBZeroRound](HarmonicMap/SixSphere/SelfHBZeroRound.lean) | `self_hb_zero_round` |
| [SelfHDAdjacent](HarmonicMap/SixSphere/SelfHDAdjacent.lean) | `self_hd_adjacent` |
| [SelfHDAdjSeries](HarmonicMap/SixSphere/SelfHDAdjSeries.lean) | `self_hd_adj_axis`, `self_hd_adj_product` |
| [SelfHDAdjTrace](HarmonicMap/SixSphere/SelfHDAdjTrace.lean) | `self_hd_adj_series` |
| [SelfHDAngular](HarmonicMap/SixSphere/SelfHDAngular.lean) | `self_hd_angular` |
| [SelfHDBound](HarmonicMap/SixSphere/SelfHDBound.lean) | `self_hd_bound` |
| [SelfHDCoeffs](HarmonicMap/SixSphere/SelfHDCoeffs.lean) | `self_hd_coeffs` |
| [SelfHDCollect](HarmonicMap/SixSphere/SelfHDCollect.lean) | `self_hd_collect` |
| [SelfHDComparison](HarmonicMap/SixSphere/SelfHDComparison.lean) | `self_hd_comparison` |
| [SelfHDContinuous](HarmonicMap/SixSphere/SelfHDContinuous.lean) | `self_hd_continuous` |
| [SelfHDCoupling](HarmonicMap/SixSphere/SelfHDCoupling.lean) | `self_hd_coupling_even`, `self_hd_coupling_odd` |
| [SelfHDCouplingPair](HarmonicMap/SixSphere/SelfHDCouplingPair.lean) | `self_hd_coupling_pair` |
| [SelfHDCubic](HarmonicMap/SixSphere/SelfHDCubic.lean) | `self_hd_cubic` |
| [SelfHDCubicLink](HarmonicMap/SixSphere/SelfHDCubicLink.lean) | `self_hd_cubic_link` |
| [SelfHDCurrent](HarmonicMap/SixSphere/SelfHDCurrent.lean) | `self_hd_current` |
| [SelfHDEffective](HarmonicMap/SixSphere/SelfHDEffective.lean) | `self_hd_effective` |
| [SelfHDEnergy](HarmonicMap/SixSphere/SelfHDEnergy.lean) | `self_hd_energy` |
| [SelfHDFirst](HarmonicMap/SixSphere/SelfHDFirst.lean) | `self_hd_first_mass`, `self_hd_first` |
| [SelfHDFull](HarmonicMap/SixSphere/SelfHDFull.lean) | `self_hd_full` |
| [SelfHDHigh](HarmonicMap/SixSphere/SelfHDHigh.lean) | `self_hd_high` |
| [SelfHDInstall](HarmonicMap/SixSphere/SelfHDInstall.lean) | `self_hd_install` |
| [SelfHDIntegrable](HarmonicMap/SixSphere/SelfHDIntegrable.lean) | `self_hd_two_integrable`, `self_hd_integrable` |
| [SelfHDIntegrate](HarmonicMap/SixSphere/SelfHDIntegrate.lean) | `self_hd_both`, `self_hd_integrate`, `self_hd_reassemble` |
| [SelfHDInteraction](HarmonicMap/SixSphere/SelfHDInteraction.lean) | `self_hd_interaction` |
| [SelfHDInteractionLink](HarmonicMap/SixSphere/SelfHDInteractionLink.lean) | `self_hd_interaction_link` |
| [SelfHDKinetic](HarmonicMap/SixSphere/SelfHDKinetic.lean) | `self_hd_kinetic` |
| [SelfHDLink](HarmonicMap/SixSphere/SelfHDLink.lean) | `self_hd_link` |
| [SelfHDLow](HarmonicMap/SixSphere/SelfHDLow.lean) | `self_hd_low` |
| [SelfHDMatrix](HarmonicMap/SixSphere/SelfHDMatrix.lean) | `self_hd_matrix_linear`, `self_hd_matrix` |
| [SelfHDMean](HarmonicMap/SixSphere/SelfHDMean.lean) | `self_hd_mean_even`, `self_hd_mean_odd` |
| [SelfHDMeanData](HarmonicMap/SixSphere/SelfHDMeanData.lean) | `self_hd_mean_data` |
| [SelfHDMeanRegular](HarmonicMap/SixSphere/SelfHDMeanRegular.lean) | `self_hd_mean_regular` |
| [SelfHDMoments](HarmonicMap/SixSphere/SelfHDMoments.lean) | `self_hd_linear`, `self_hd_mixed` |
| [SelfHDOne](HarmonicMap/SixSphere/SelfHDOne.lean) | `self_hd_one_even`, `self_hd_one_odd` |
| [SelfHDOriginal](HarmonicMap/SixSphere/SelfHDOriginal.lean) | `self_hd_original` |
| [SelfHDPair](HarmonicMap/SixSphere/SelfHDPair.lean) | `self_hd_pair` |
| [SelfHDParity](HarmonicMap/SixSphere/SelfHDParity.lean) | `self_hd_parity` |
| [SelfHDPoint](HarmonicMap/SixSphere/SelfHDPoint.lean) | `self_hd_point` |
| [SelfHDPolar](HarmonicMap/SixSphere/SelfHDPolar.lean) | `self_hd_polar` |
| [SelfHDPrice](HarmonicMap/SixSphere/SelfHDPrice.lean) | `self_hd_price` |
| [SelfHDProfile](HarmonicMap/SixSphere/SelfHDProfile.lean) | `self_hd_profile` |
| [SelfHDReduce](HarmonicMap/SixSphere/SelfHDReduce.lean) | `self_hd_reduce` |
| [SelfHDReflect](HarmonicMap/SixSphere/SelfHDReflect.lean) | `self_hd_reflect` |
| [SelfHDReflectPolar](HarmonicMap/SixSphere/SelfHDReflectPolar.lean) | `self_hd_reflect_product`, `self_hd_reflect_norm` |
| [SelfHDSeries](HarmonicMap/SixSphere/SelfHDSeries.lean) | `self_hd_series`, `self_hd_integrals` |
| [SelfHDSplit](HarmonicMap/SixSphere/SelfHDSplit.lean) | `self_hd_mass`, `self_hd_gradient` |
| [SelfHDSpread](HarmonicMap/SixSphere/SelfHDSpread.lean) | `self_hd_spread` |
| [SelfHDSpreadPolar](HarmonicMap/SixSphere/SelfHDSpreadPolar.lean) | `self_hd_spread_polar` |
| [SelfHDTangent](HarmonicMap/SixSphere/SelfHDTangent.lean) | `self_hd_tangent` |
| [SelfHDTransfer](HarmonicMap/SixSphere/SelfHDTransfer.lean) | `self_hd_transfer` |
| [SelfHDTrial](HarmonicMap/SixSphere/SelfHDTrial.lean) | `self_hd_trial` |
| [SelfHDTrialLink](HarmonicMap/SixSphere/SelfHDTrialLink.lean) | `self_hd_trial_link` |
| [SelfHDTwo](HarmonicMap/SixSphere/SelfHDTwo.lean) | `self_hd_two` |
| [SelfHDZero](HarmonicMap/SixSphere/SelfHDZero.lean) | `self_hd_zero` |
| [SelfHeightChord](HarmonicMap/SixSphere/SelfHeightChord.lean) | `self_height_chord`, `self_height_lower` |
| [SelfHeightMoments](HarmonicMap/SixSphere/SelfHeightMoments.lean) | `self_height_moments` |
| [SelfHeightTransfer](HarmonicMap/SixSphere/SelfHeightTransfer.lean) | `self_height_transfer` |
| [SelfHighBound](HarmonicMap/SixSphere/SelfHighBound.lean) | `self_high_bound` |
| [SelfHighRows](HarmonicMap/SixSphere/SelfHighRows.lean) | `self_high_rows`, `self_short_high_rows` |
| [SelfHighSum](HarmonicMap/SixSphere/SelfHighSum.lean) | `self_high_summable`, `self_adjacent_summable` |
| [SelfHJEven](HarmonicMap/SixSphere/SelfHJEven.lean) | `self_hj_even` |
| [SelfHJMean](HarmonicMap/SixSphere/SelfHJMean.lean) | `self_hj_mean_even` |
| [SelfHJOdd](HarmonicMap/SixSphere/SelfHJOdd.lean) | `self_hj_odd` |
| [SelfHJOddMerge](HarmonicMap/SixSphere/SelfHJOddMerge.lean) | `self_hj_odd_merge` |
| [SelfHJPair](HarmonicMap/SixSphere/SelfHJPair.lean) | `self_hj_pair` |
| [SelfHJPairMerge](HarmonicMap/SixSphere/SelfHJPairMerge.lean) | `self_hj_pair_merge` |
| [SelfHJShift](HarmonicMap/SixSphere/SelfHJShift.lean) | `self_hj_shift` |
| [SelfHKAlternative](HarmonicMap/SixSphere/SelfHKAlternative.lean) | `isometry_or_hk_self` |
| [SelfHKCollect](HarmonicMap/SixSphere/SelfHKCollect.lean) | `self_hk_symmetric`, `self_hk_parities`, `self_hk_collect` |
| [SelfHKCosts](HarmonicMap/SixSphere/SelfHKCosts.lean) | `self_hk_costs` |
| [SelfHKFL](HarmonicMap/SixSphere/SelfHKFL.lean) | `self_hk_scalar` |
| [SelfHKFrame](HarmonicMap/SixSphere/SelfHKFrame.lean) | `self_hk_frame` |
| [SelfHKJoin](HarmonicMap/SixSphere/SelfHKJoin.lean) | `self_hk_join` |
| [SelfHRAlternative](HarmonicMap/SixSphere/SelfHRAlternative.lean) | `isometry_or_hr_self` |
| [SelfHRCenter](HarmonicMap/SixSphere/SelfHRCenter.lean) | `self_hr_center` |
| [SelfHRCoefficient](HarmonicMap/SixSphere/SelfHRCoefficient.lean) | `self_hr_coefficient` |
| [SelfHRCollect](HarmonicMap/SixSphere/SelfHRCollect.lean) | `self_hr_collect` |
| [SelfHRColumn](HarmonicMap/SixSphere/SelfHRColumn.lean) | `self_hr_column` |
| [SelfHRComparison](HarmonicMap/SixSphere/SelfHRComparison.lean) | `self_hr_comparison` |
| [SelfHRContinuous](HarmonicMap/SixSphere/SelfHRContinuous.lean) | `self_hr_continuous` |
| [SelfHRCoordinate](HarmonicMap/SixSphere/SelfHRCoordinate.lean) | `self_hr_coordinate` |
| [SelfHRCubic](HarmonicMap/SixSphere/SelfHRCubic.lean) | `self_hr_cubic` |
| [SelfHRCubicEntry](HarmonicMap/SixSphere/SelfHRCubicEntry.lean) | `self_hr_cubic_entry` |
| [SelfHRCubicProfile](HarmonicMap/SixSphere/SelfHRCubicProfile.lean) | `self_hr_cubic_profile` |
| [SelfHREntry](HarmonicMap/SixSphere/SelfHREntry.lean) | `self_hr_entry` |
| [SelfHREven](HarmonicMap/SixSphere/SelfHREven.lean) | `self_hr_even` |
| [SelfHRFactors](HarmonicMap/SixSphere/SelfHRFactors.lean) | `self_hr_factor_one`, `self_hr_factor_three`, `self_hr_factor_five` |
| [SelfHRFirstEntry](HarmonicMap/SixSphere/SelfHRFirstEntry.lean) | `self_hr_first_entry` |
| [SelfHRFive](HarmonicMap/SixSphere/SelfHRFive.lean) | `self_hr_five` |
| [SelfHRFloor](HarmonicMap/SixSphere/SelfHRFloor.lean) | `self_hr_floor` |
| [SelfHRFrame](HarmonicMap/SixSphere/SelfHRFrame.lean) | `self_hr_frame` |
| [SelfHRFullMass](HarmonicMap/SixSphere/SelfHRFullMass.lean) | `self_hr_full_mass` |
| [SelfHRInner](HarmonicMap/SixSphere/SelfHRInner.lean) | `self_hr_inner`, `self_hr_inner_column` |
| [SelfHRIntegral](HarmonicMap/SixSphere/SelfHRIntegral.lean) | `self_hr_integral` |
| [SelfHRLeading](HarmonicMap/SixSphere/SelfHRLeading.lean) | `self_hr_leading` |
| [SelfHRLinear](HarmonicMap/SixSphere/SelfHRLinear.lean) | `self_hr_linear` |
| [SelfHRLow](HarmonicMap/SixSphere/SelfHRLow.lean) | `self_hr_low` |
| [SelfHRLower](HarmonicMap/SixSphere/SelfHRLower.lean) | `self_hr_lower` |
| [SelfHRMatrix](HarmonicMap/SixSphere/SelfHRMatrix.lean) | `self_hr_matrix` |
| [SelfHRMatrixRow](HarmonicMap/SixSphere/SelfHRMatrixRow.lean) | `self_hr_matrix_row` |
| [SelfHRMoments](HarmonicMap/SixSphere/SelfHRMoments.lean) | `self_hr_moments` |
| [SelfHROdd](HarmonicMap/SixSphere/SelfHROdd.lean) | `self_hr_odd` |
| [SelfHRPack](HarmonicMap/SixSphere/SelfHRPack.lean) | `self_hr_pack` |
| [SelfHRParameters](HarmonicMap/SixSphere/SelfHRParameters.lean) | `self_hr_parameters` |
| [SelfHRPrice](HarmonicMap/SixSphere/SelfHRPrice.lean) | `self_hr_price` |
| [SelfHRRadialFive](HarmonicMap/SixSphere/SelfHRRadialFive.lean) | `self_hr_radial_five` |
| [SelfHRRadialOne](HarmonicMap/SixSphere/SelfHRRadialOne.lean) | `self_hr_radial_one` |
| [SelfHRRadialThree](HarmonicMap/SixSphere/SelfHRRadialThree.lean) | `self_hr_radial_three` |
| [SelfHRRound](HarmonicMap/SixSphere/SelfHRRound.lean) | `self_hr_round` |
| [SelfHRRow](HarmonicMap/SixSphere/SelfHRRow.lean) | `self_hr_row` |
| [SelfHRSeparate](HarmonicMap/SixSphere/SelfHRSeparate.lean) | `self_hr_separate` |
| [SelfHRShift](HarmonicMap/SixSphere/SelfHRShift.lean) | `self_hr_shift` |
| [SelfHRSigned](HarmonicMap/SixSphere/SelfHRSigned.lean) | `self_hr_signed` |
| [SelfHRSummable](HarmonicMap/SixSphere/SelfHRSummable.lean) | `self_hr_summable` |
| [SelfHRTail](HarmonicMap/SixSphere/SelfHRTail.lean) | `self_hr_tail` |
| [SelfHRTails](HarmonicMap/SixSphere/SelfHRTails.lean) | `self_hr_tails` |
| [SelfHRTest](HarmonicMap/SixSphere/SelfHRTest.lean) | `self_hr_test` |
| [SelfHRTranslate](HarmonicMap/SixSphere/SelfHRTranslate.lean) | `self_hr_translate` |
| [SelfHTAbsorb](HarmonicMap/SixSphere/SelfHTAbsorb.lean) | `self_ht_absorb` |
| [SelfHTAngular](HarmonicMap/SixSphere/SelfHTAngular.lean) | `self_ht_theta_pair`, `self_ht_angular` |
| [SelfHTArguments](HarmonicMap/SixSphere/SelfHTArguments.lean) | `self_ht_arguments`, `self_ht_cost_four` |
| [SelfHTBlock](HarmonicMap/SixSphere/SelfHTBlock.lean) | `self_ht_block` |
| [SelfHTBound](HarmonicMap/SixSphere/SelfHTBound.lean) | `self_ht_bound` |
| [SelfHTCoefficient](HarmonicMap/SixSphere/SelfHTCoefficient.lean) | `self_ht_coefficient` |
| [SelfHTCombined](HarmonicMap/SixSphere/SelfHTCombined.lean) | `self_ht_combined` |
| [SelfHTContract](HarmonicMap/SixSphere/SelfHTContract.lean) | `self_ht_contract` |
| [SelfHTContraction](HarmonicMap/SixSphere/SelfHTContraction.lean) | `self_ht_contraction`, `self_ht_contraction_two` |
| [SelfHTContractionMean](HarmonicMap/SixSphere/SelfHTContractionMean.lean) | `self_ht_contraction_mean` |
| [SelfHTContractionSum](HarmonicMap/SixSphere/SelfHTContractionSum.lean) | `self_ht_contraction_sum` |
| [SelfHTCubic](HarmonicMap/SixSphere/SelfHTCubic.lean) | `self_ht_cubic`, `self_ht_cubic_cost` |
| [SelfHTCubicInput](HarmonicMap/SixSphere/SelfHTCubicInput.lean) | `self_ht_cubic_coefficients`, `self_ht_cubic_input` |
| [SelfHTDirections](HarmonicMap/SixSphere/SelfHTDirections.lean) | `self_ht_directions` |
| [SelfHTDual](HarmonicMap/SixSphere/SelfHTDual.lean) | `self_ht_dual`, `self_ht_dual_mass` |
| [SelfHTEvenB](HarmonicMap/SixSphere/SelfHTEvenB.lean) | `self_ht_even_b` |
| [SelfHTEvenV](HarmonicMap/SixSphere/SelfHTEvenV.lean) | `self_ht_even_v` |
| [SelfHTExpansion](HarmonicMap/SixSphere/SelfHTExpansion.lean) | `self_ht_expansion_outer`, `self_ht_expansion` |
| [SelfHTFactors](HarmonicMap/SixSphere/SelfHTFactors.lean) | `self_ht_factors` |
| [SelfHTFive](HarmonicMap/SixSphere/SelfHTFive.lean) | `self_ht_five` |
| [SelfHTFour](HarmonicMap/SixSphere/SelfHTFour.lean) | `self_ht_four` |
| [SelfHTFourMatrix](HarmonicMap/SixSphere/SelfHTFourMatrix.lean) | `self_ht_four_matrix` |
| [SelfHTFourPay](HarmonicMap/SixSphere/SelfHTFourPay.lean) | `self_ht_four_pay` |
| [SelfHTFrobenius](HarmonicMap/SixSphere/SelfHTFrobenius.lean) | `self_ht_frobenius` |
| [SelfHTGap](HarmonicMap/SixSphere/SelfHTGap.lean) | `self_ht_gap` |
| [SelfHTHigh](HarmonicMap/SixSphere/SelfHTHigh.lean) | `self_ht_high` |
| [SelfHTHighCurrent](HarmonicMap/SixSphere/SelfHTHighCurrent.lean) | `self_ht_high_current` |
| [SelfHTHighMass](HarmonicMap/SixSphere/SelfHTHighMass.lean) | `self_ht_high_mass` |
| [SelfHTHighRow](HarmonicMap/SixSphere/SelfHTHighRow.lean) | `self_ht_high_row` |
| [SelfHTHighSum](HarmonicMap/SixSphere/SelfHTHighSum.lean) | `self_ht_high_sum` |
| [SelfHTInteraction](HarmonicMap/SixSphere/SelfHTInteraction.lean) | `self_ht_interaction_rates`, `self_ht_interaction` |
| [SelfHTInternal](HarmonicMap/SixSphere/SelfHTInternal.lean) | `self_ht_internal` |
| [SelfHTLeft](HarmonicMap/SixSphere/SelfHTLeft.lean) | `self_ht_left` |
| [SelfHTLinkProfile](HarmonicMap/SixSphere/SelfHTLinkProfile.lean) | `self_ht_link_profile` |
| [SelfHTLinkTransfer](HarmonicMap/SixSphere/SelfHTLinkTransfer.lean) | `self_ht_link_transfer` |
| [SelfHTLowerMass](HarmonicMap/SixSphere/SelfHTLowerMass.lean) | `self_ht_lower_mass` |
| [SelfHTLowPairs](HarmonicMap/SixSphere/SelfHTLowPairs.lean) | `self_ht_low_pairs` |
| [SelfHTModeRotation](HarmonicMap/SixSphere/SelfHTModeRotation.lean) | `self_ht_mode_mass`, `self_ht_mode_rotation` |
| [SelfHTOddB](HarmonicMap/SixSphere/SelfHTOddB.lean) | `self_ht_odd_b` |
| [SelfHTOddV](HarmonicMap/SixSphere/SelfHTOddV.lean) | `self_ht_odd_v` |
| [SelfHTPair](HarmonicMap/SixSphere/SelfHTPair.lean) | `self_ht_pair` |
| [SelfHTPairLeft](HarmonicMap/SixSphere/SelfHTPairLeft.lean) | `self_ht_pair_left` |
| [SelfHTPotential](HarmonicMap/SixSphere/SelfHTPotential.lean) | `self_ht_diagonal`, `self_ht_potential` |
| [SelfHTQuadratic](HarmonicMap/SixSphere/SelfHTQuadratic.lean) | `self_ht_quadratic` |
| [SelfHTRotation](HarmonicMap/SixSphere/SelfHTRotation.lean) | `self_ht_rotation` |
| [SelfHTScaled](HarmonicMap/SixSphere/SelfHTScaled.lean) | `self_ht_scaled` |
| [SelfHTSkewMode](HarmonicMap/SixSphere/SelfHTSkewMode.lean) | `self_ht_field`, `self_ht_contract_mem`, `self_ht_skew_mode` |
| [SelfHTSkewPay](HarmonicMap/SixSphere/SelfHTSkewPay.lean) | `self_ht_skew_pay` |
| [SelfHTSpread](HarmonicMap/SixSphere/SelfHTSpread.lean) | `self_ht_spread`, `self_ht_rates` |
| [SelfHTSymmetric](HarmonicMap/SixSphere/SelfHTSymmetric.lean) | `self_ht_symmetric`, `self_ht_skew` |
| [SelfHTSymmetricMode](HarmonicMap/SixSphere/SelfHTSymmetricMode.lean) | `self_ht_symmetric_mode` |
| [SelfHTTail](HarmonicMap/SixSphere/SelfHTTail.lean) | `self_ht_tail` |
| [SelfHTTailField](HarmonicMap/SixSphere/SelfHTTailField.lean) | `self_ht_tail_field` |
| [SelfHTTailProfile](HarmonicMap/SixSphere/SelfHTTailProfile.lean) | `self_ht_tail_profile` |
| [SelfHTTheta](HarmonicMap/SixSphere/SelfHTTheta.lean) | `self_ht_theta`, `self_ht_theta_zero` |
| [SelfHTThree](HarmonicMap/SixSphere/SelfHTThree.lean) | `self_ht_three` |
| [SelfHTTrace](HarmonicMap/SixSphere/SelfHTTrace.lean) | `self_ht_axis_norm`, `self_ht_mass`, `self_ht_trace` |
| [SelfHTTraceInputs](HarmonicMap/SixSphere/SelfHTTraceInputs.lean) | `self_ht_trace_inputs`, `self_ht_trace_rates` |
| [SelfHTTracePair](HarmonicMap/SixSphere/SelfHTTracePair.lean) | `self_ht_trace_pair` |
| [SelfHTTraceTest](HarmonicMap/SixSphere/SelfHTTraceTest.lean) | `self_ht_trace_test` |
| [SelfHTTransfer](HarmonicMap/SixSphere/SelfHTTransfer.lean) | `self_ht_transfer` |
| [SelfHTVectors](HarmonicMap/SixSphere/SelfHTVectors.lean) | `self_ht_vectors` |
| [SelfImprovedBounds](HarmonicMap/SixSphere/SelfImprovedBounds.lean) | `self_improved_prefix`, `self_improved_bounds` |
| [SelfInitialBounds](HarmonicMap/SixSphere/SelfInitialBounds.lean) | `self_spread_lt`, `isometry_or_matched_bounds_self`, `isometry_or_initial_bounds_self` |
| [SelfInitialScalar](HarmonicMap/SixSphere/SelfInitialScalar.lean) | `self_normalized_bounds` |
| [SelfInterpolation](HarmonicMap/SixSphere/SelfInterpolation.lean) | `self_row_chords` |
| [SelfInverseMoments](HarmonicMap/SixSphere/SelfInverseMoments.lean) | `self_inverse_moment_table` |
| [SelfJ6Axis](HarmonicMap/SixSphere/SelfJ6Axis.lean) | `self_j_six_factor`, `self_j_six_axis` |
| [SelfJAdjacent](HarmonicMap/SixSphere/SelfJAdjacent.lean) | `self_j_one_adjacent`, `self_j_two_adjacent` |
| [SelfJBounds](HarmonicMap/SixSphere/SelfJBounds.lean) | `isometry_or_j_bounds_self` |
| [SelfJBudget](HarmonicMap/SixSphere/SelfJBudget.lean) | `self_j_one_budget`, `self_j_two_budget` |
| [SelfJC](HarmonicMap/SixSphere/SelfJC.lean) | `self_jc` |
| [SelfJCAngular](HarmonicMap/SixSphere/SelfJCAngular.lean) | `self_jc_angular_energy`, `self_jc_angular` |
| [SelfJCAxis](HarmonicMap/SixSphere/SelfJCAxis.lean) | `self_jc_axis` |
| [SelfJCColumn](HarmonicMap/SixSphere/SelfJCColumn.lean) | `self_jc_column` |
| [SelfJCColumnForm](HarmonicMap/SixSphere/SelfJCColumnForm.lean) | `self_jc_column_form` |
| [SelfJCColumnWeight](HarmonicMap/SixSphere/SelfJCColumnWeight.lean) | `self_jc_column_gradient`, `self_jc_column_weight` |
| [SelfJCDiagonal](HarmonicMap/SixSphere/SelfJCDiagonal.lean) | `self_jc_diagonal` |
| [SelfJCEnergy](HarmonicMap/SixSphere/SelfJCEnergy.lean) | `self_jc_energy` |
| [SelfJCEntries](HarmonicMap/SixSphere/SelfJCEntries.lean) | `self_jc_entries` |
| [SelfJCGap](HarmonicMap/SixSphere/SelfJCGap.lean) | `self_jc_gap_weighted` |
| [SelfJCInterval](HarmonicMap/SixSphere/SelfJCInterval.lean) | `self_jc_interval` |
| [SelfJCLoss](HarmonicMap/SixSphere/SelfJCLoss.lean) | `self_jc_difference`, `self_jc_loss` |
| [SelfJCMatched](HarmonicMap/SixSphere/SelfJCMatched.lean) | `isometry_or_jc_self` |
| [SelfJCMeridian](HarmonicMap/SixSphere/SelfJCMeridian.lean) | `self_jc_meridian` |
| [SelfJComparison](HarmonicMap/SixSphere/SelfJComparison.lean) | `self_j_one`, `self_j_two` |
| [SelfJCProduct](HarmonicMap/SixSphere/SelfJCProduct.lean) | `self_jc_product` |
| [SelfJCProjection](HarmonicMap/SixSphere/SelfJCProjection.lean) | `self_jc_projection` |
| [SelfJCRadial](HarmonicMap/SixSphere/SelfJCRadial.lean) | `self_jc_radial` |
| [SelfJCRemainder](HarmonicMap/SixSphere/SelfJCRemainder.lean) | `self_jc_remainder` |
| [SelfJCRotation](HarmonicMap/SixSphere/SelfJCRotation.lean) | `self_jc_rotation` |
| [SelfJCScalar](HarmonicMap/SixSphere/SelfJCScalar.lean) | `self_jc_scalar` |
| [SelfJCScaled](HarmonicMap/SixSphere/SelfJCScaled.lean) | `self_jc_scaled` |
| [SelfJCVariance](HarmonicMap/SixSphere/SelfJCVariance.lean) | `self_jc_variance`, `self_jc_slice` |
| [SelfJCWeighted](HarmonicMap/SixSphere/SelfJCWeighted.lean) | `self_jc_weighted` |
| [SelfJEight](HarmonicMap/SixSphere/SelfJEight.lean) | `self_j_eight` |
| [SelfJEightMaximum](HarmonicMap/SixSphere/SelfJEightMaximum.lean) | `self_stress_maximum`, `self_j_eight_maximum` |
| [SelfJEven](HarmonicMap/SixSphere/SelfJEven.lean) | `self_j_one_even`, `self_j_two_even` |
| [SelfJExclusion](HarmonicMap/SixSphere/SelfJExclusion.lean) | `self_pair_ratio_nonneg`, `self_j_pair_ratio`, `self_g6_of_j_one`, `self_g7_of_j_two` |
| [SelfJFive](HarmonicMap/SixSphere/SelfJFive.lean) | `self_j_five`, `self_j_five_small` |
| [SelfJFour](HarmonicMap/SixSphere/SelfJFour.lean) | `self_j_four` |
| [SelfJHeight](HarmonicMap/SixSphere/SelfJHeight.lean) | `self_j_one_height`, `self_j_two_height` |
| [SelfJLeading](HarmonicMap/SixSphere/SelfJLeading.lean) | `self_j_one_radius`, `self_j_one_leading`, `self_j_two_radius`, `self_j_two_leading` |
| [SelfJLinear](HarmonicMap/SixSphere/SelfJLinear.lean) | `self_j_linear` |
| [SelfJMean](HarmonicMap/SixSphere/SelfJMean.lean) | `self_j_one_mean`, `self_j_two_mean` |
| [SelfJMinimum](HarmonicMap/SixSphere/SelfJMinimum.lean) | `self_j_one_minimum`, `self_j_two_minimum` |
| [SelfJNine](HarmonicMap/SixSphere/SelfJNine.lean) | `self_j_nine` |
| [SelfJPairTable](HarmonicMap/SixSphere/SelfJPairTable.lean) | `self_j_pair_table` |
| [SelfJPairWeight](HarmonicMap/SixSphere/SelfJPairWeight.lean) | `self_j_pair_weight` |
| [SelfJPayments](HarmonicMap/SixSphere/SelfJPayments.lean) | `self_j_one_payments`, `self_j_two_payments` |
| [SelfJReserve](HarmonicMap/SixSphere/SelfJReserve.lean) | `self_j_one_reserve`, `self_j_two_reserve` |
| [SelfJSeven](HarmonicMap/SixSphere/SelfJSeven.lean) | `self_j_seven` |
| [SelfJTen](HarmonicMap/SixSphere/SelfJTen.lean) | `self_j_ten` |
| [SelfJThree](HarmonicMap/SixSphere/SelfJThree.lean) | `self_j_three_refined`, `self_j_three` |
| [SelfJW](HarmonicMap/SixSphere/SelfJW.lean) | `self_jw` |
| [SelfJWPair](HarmonicMap/SixSphere/SelfJWPair.lean) | `self_jw_pair` |
| [SelfJWRaw](HarmonicMap/SixSphere/SelfJWRaw.lean) | `self_odd_cubic_ge` |
| [SelfJWScaled](HarmonicMap/SixSphere/SelfJWScaled.lean) | `self_jw_scaled` |
| [SelfJWZero](HarmonicMap/SixSphere/SelfJWZero.lean) | `self_jw_zero` |
| [SelfJWZeroPair](HarmonicMap/SixSphere/SelfJWZeroPair.lean) | `self_jw_zero_pair` |
| [SelfLACoefficients](HarmonicMap/SixSphere/SelfLACoefficients.lean) | `self_la_coefficients`, `self_la_divergence` |
| [SelfLACoordinates](HarmonicMap/SixSphere/SelfLACoordinates.lean) | `self_la_symmetric`, `self_la_skew` |
| [SelfLAEC](HarmonicMap/SixSphere/SelfLAEC.lean) | `self_la_ec` |
| [SelfLAEV](HarmonicMap/SixSphere/SelfLAEV.lean) | `self_la_ev_symmetric`, `self_la_ev_skew`, `self_la_ev_double_skew` |
| [SelfLALadder](HarmonicMap/SixSphere/SelfLALadder.lean) | `self_la_ladder` |
| [SelfLAPlace](HarmonicMap/SixSphere/SelfLAPlace.lean) | `self_la_place` |
| [SelfLAProductContract](HarmonicMap/SixSphere/SelfLAProductContract.lean) | `self_la_product_coordinate`, `self_la_product_contract` |
| [SelfLAProductLinear](HarmonicMap/SixSphere/SelfLAProductLinear.lean) | `self_la_product_linear` |
| [SelfLAProductPair](HarmonicMap/SixSphere/SelfLAProductPair.lean) | `self_la_linear_pair`, `self_la_product_pair` |
| [SelfLAProductSplit](HarmonicMap/SixSphere/SelfLAProductSplit.lean) | `self_la_product_mem`, `self_la_tangent_split`, `self_la_product_split` |
| [SelfLAProfile](HarmonicMap/SixSphere/SelfLAProfile.lean) | `self_la_profile` |
| [SelfLAQuadratic](HarmonicMap/SixSphere/SelfLAQuadratic.lean) | `self_la_quadratic_step`, `self_la_quadratic_pair` |
| [SelfLARaisePair](HarmonicMap/SixSphere/SelfLARaisePair.lean) | `self_la_cubic_pair` |
| [SelfLASteps](HarmonicMap/SixSphere/SelfLASteps.lean) | `self_la_steps` |
| [SelfLAZeroForm](HarmonicMap/SixSphere/SelfLAZeroForm.lean) | `self_la_zero_form` |
| [SelfLAZeroIntegral](HarmonicMap/SixSphere/SelfLAZeroIntegral.lean) | `self_la_zero_integral` |
| [SelfLAZeroLeft](HarmonicMap/SixSphere/SelfLAZeroLeft.lean) | `self_la_zero_left`, `self_la_zero_sub` |
| [SelfLAZeroLink](HarmonicMap/SixSphere/SelfLAZeroLink.lean) | `self_la_zero_link` |
| [SelfLAZeroRight](HarmonicMap/SixSphere/SelfLAZeroRight.lean) | `self_la_zero_frame`, `self_la_zero_right` |
| [SelfLBAxial](HarmonicMap/SixSphere/SelfLBAxial.lean) | `self_lb_axial` |
| [SelfLBConstant](HarmonicMap/SixSphere/SelfLBConstant.lean) | `self_lb_constant` |
| [SelfLBCross](HarmonicMap/SixSphere/SelfLBCross.lean) | `self_lb_cubic_product`, `self_lb_cubic_axis` |
| [SelfLBCubic](HarmonicMap/SixSphere/SelfLBCubic.lean) | `self_lb_cubic` |
| [SelfLBCubicMap](HarmonicMap/SixSphere/SelfLBCubicMap.lean) | `self_lb_cubic_map` |
| [SelfLBCubicRows](HarmonicMap/SixSphere/SelfLBCubicRows.lean) | `self_lb_cubic_normal`, `self_lb_cubic_rows` |
| [SelfLBECFive](HarmonicMap/SixSphere/SelfLBECFive.lean) | `self_lb_ec_five` |
| [SelfLBField](HarmonicMap/SixSphere/SelfLBField.lean) | `self_lb_field`, `self_lb_field_normal`, `self_lb_field_axis` |
| [SelfLBFrame](HarmonicMap/SixSphere/SelfLBFrame.lean) | `self_lb_frame` |
| [SelfLBFull](HarmonicMap/SixSphere/SelfLBFull.lean) | `self_lb_skew_source`, `self_lb_full` |
| [SelfLBGamma](HarmonicMap/SixSphere/SelfLBGamma.lean) | `self_lb_gamma` |
| [SelfLBIntegral](HarmonicMap/SixSphere/SelfLBIntegral.lean) | `self_lb_integral` |
| [SelfLBLift](HarmonicMap/SixSphere/SelfLBLift.lean) | `self_lb_lift_sym`, `self_lb_lift_skew` |
| [SelfLBLink](HarmonicMap/SixSphere/SelfLBLink.lean) | `self_lb_link` |
| [SelfLBLower](HarmonicMap/SixSphere/SelfLBLower.lean) | `self_lb_y`, `self_lb_upper`, `self_lb_lower` |
| [SelfLBMaps](HarmonicMap/SixSphere/SelfLBMaps.lean) | `self_lb_maps` |
| [SelfLBMean](HarmonicMap/SixSphere/SelfLBMean.lean) | `self_lb_mean` |
| [SelfLBPlace](HarmonicMap/SixSphere/SelfLBPlace.lean) | `self_lb_place` |
| [SelfLBProduct](HarmonicMap/SixSphere/SelfLBProduct.lean) | `self_lb_contract`, `self_lb_product` |
| [SelfLBRows](HarmonicMap/SixSphere/SelfLBRows.lean) | `self_lb_first`, `self_lb_second`, `self_lb_rows` |
| [SelfLBScale](HarmonicMap/SixSphere/SelfLBScale.lean) | `self_lb_scale`, `self_lb_correct`, `self_lb_skew_scale` |
| [SelfLBSeparate](HarmonicMap/SixSphere/SelfLBSeparate.lean) | `self_lb_represent`, `self_lb_separate` |
| [SelfLBShift](HarmonicMap/SixSphere/SelfLBShift.lean) | `self_lb_shift` |
| [SelfLBSkew](HarmonicMap/SixSphere/SelfLBSkew.lean) | `self_lb_skew` |
| [SelfLBSym](HarmonicMap/SixSphere/SelfLBSym.lean) | `self_lb_sym`, `self_lb_sym_product` |
| [SelfLBTrace](HarmonicMap/SixSphere/SelfLBTrace.lean) | `self_lb_trace` |
| [SelfLBTransfer](HarmonicMap/SixSphere/SelfLBTransfer.lean) | `self_lb_transfer` |
| [SelfLBVariable](HarmonicMap/SixSphere/SelfLBVariable.lean) | `self_lb_variable` |
| [SelfLCCoefficients](HarmonicMap/SixSphere/SelfLCCoefficients.lean) | `self_lc_coefficients` |
| [SelfLCCollect](HarmonicMap/SixSphere/SelfLCCollect.lean) | `self_lc_cost`, `self_lc_collect` |
| [SelfLCCross](HarmonicMap/SixSphere/SelfLCCross.lean) | `self_lc_cross`, `self_lc_cross_sub` |
| [SelfLCFixed](HarmonicMap/SixSphere/SelfLCFixed.lean) | `self_lc_fixed` |
| [SelfLCIntegral](HarmonicMap/SixSphere/SelfLCIntegral.lean) | `self_lc_integral` |
| [SelfLCLink](HarmonicMap/SixSphere/SelfLCLink.lean) | `self_lc_link` |
| [SelfLCLowering](HarmonicMap/SixSphere/SelfLCLowering.lean) | `self_lc_lowering` |
| [SelfLCMoments](HarmonicMap/SixSphere/SelfLCMoments.lean) | `self_lc_moments` |
| [SelfLCPoint](HarmonicMap/SixSphere/SelfLCPoint.lean) | `self_lc_point` |
| [SelfLCShift](HarmonicMap/SixSphere/SelfLCShift.lean) | `self_lc_y_map`, `self_lc_shift` |
| [SelfLCSquares](HarmonicMap/SixSphere/SelfLCSquares.lean) | `self_lc_mean`, `self_lc_squares` |
| [SelfLCWeight](HarmonicMap/SixSphere/SelfLCWeight.lean) | `self_lc_weight`, `self_lc_weight_deriv`, `self_lc_three` |
| [SelfLDBalance](HarmonicMap/SixSphere/SelfLDBalance.lean) | `self_ld_even`, `self_ld_balance` |
| [SelfLDChange](HarmonicMap/SixSphere/SelfLDChange.lean) | `self_ld_change` |
| [SelfLDCubic](HarmonicMap/SixSphere/SelfLDCubic.lean) | `self_ld_cubic` |
| [SelfLDDeriv](HarmonicMap/SixSphere/SelfLDDeriv.lean) | `self_ld_deriv`, `self_ld_dual` |
| [SelfLDForward](HarmonicMap/SixSphere/SelfLDForward.lean) | `self_ld_forward` |
| [SelfLDIntegral](HarmonicMap/SixSphere/SelfLDIntegral.lean) | `self_ld_integral` |
| [SelfLDLink](HarmonicMap/SixSphere/SelfLDLink.lean) | `self_ld_link` |
| [SelfLDPoint](HarmonicMap/SixSphere/SelfLDPoint.lean) | `self_ld_point` |
| [SelfLDProfile](HarmonicMap/SixSphere/SelfLDProfile.lean) | `self_ld_profile` |
| [SelfLDRows](HarmonicMap/SixSphere/SelfLDRows.lean) | `self_ld_rows` |
| [SelfLEAct](HarmonicMap/SixSphere/SelfLEAct.lean) | `self_le_act_continuous`, `self_le_act_proj` |
| [SelfLEChange](HarmonicMap/SixSphere/SelfLEChange.lean) | `self_le_change` |
| [SelfLEColumns](HarmonicMap/SixSphere/SelfLEColumns.lean) | `self_le_columns_sq`, `self_le_columns` |
| [SelfLECommon](HarmonicMap/SixSphere/SelfLECommon.lean) | `self_le_common` |
| [SelfLEEnergy](HarmonicMap/SixSphere/SelfLEEnergy.lean) | `self_le_d`, `self_le_energy` |
| [SelfLEEntry](HarmonicMap/SixSphere/SelfLEEntry.lean) | `self_le_entry`, `self_le_scale` |
| [SelfLEHigh](HarmonicMap/SixSphere/SelfLEHigh.lean) | `self_le_high` |
| [SelfLEMat](HarmonicMap/SixSphere/SelfLEMat.lean) | `self_le_mat_entry`, `self_le_mat_continuous`, `self_le_frobenius`, `self_le_mat` |
| [SelfLEMatrix](HarmonicMap/SixSphere/SelfLEMatrix.lean) | `self_le_matrix` |
| [SelfLEMean](HarmonicMap/SixSphere/SelfLEMean.lean) | `self_le_mean` |
| [SelfLengthBeta](HarmonicMap/SixSphere/SelfLengthBeta.lean) | `lapB_four_eq`, `self_chiRatioBound_four`, `self_chiRatioBound_wide` |
| [SelfLengthVariance](HarmonicMap/SixSphere/SelfLengthVariance.lean) | `self_lengthVariance_le` |
| [SelfLengthVarianceCertificates](HarmonicMap/SixSphere/SelfLengthVarianceCertificates.lean) | `self_variance_cert_low`, `self_variance_cert_one_first`, `self_variance_cert_one_second` |
| [SelfLEOne](HarmonicMap/SixSphere/SelfLEOne.lean) | `self_le_one` |
| [SelfLEPair](HarmonicMap/SixSphere/SelfLEPair.lean) | `self_le_pair` |
| [SelfLEPoint](HarmonicMap/SixSphere/SelfLEPoint.lean) | `self_le_price_nonneg`, `self_le_point` |
| [SelfLEPrice](HarmonicMap/SixSphere/SelfLEPrice.lean) | `self_le_price`, `self_le_price_residual` |
| [SelfLEProj](HarmonicMap/SixSphere/SelfLEProj.lean) | `self_le_proj_continuous`, `self_le_proj`, `self_le_residual` |
| [SelfLEShape](HarmonicMap/SixSphere/SelfLEShape.lean) | `self_le_trace`, `self_le_shape` |
| [SelfLESquare](HarmonicMap/SixSphere/SelfLESquare.lean) | `self_le_square` |
| [SelfLETest](HarmonicMap/SixSphere/SelfLETest.lean) | `self_le_test` |
| [SelfLEWeighted](HarmonicMap/SixSphere/SelfLEWeighted.lean) | `self_le_weighted` |
| [SelfLFColumns](HarmonicMap/SixSphere/SelfLFColumns.lean) | `self_lf_columns` |
| [SelfLFEV](HarmonicMap/SixSphere/SelfLFEV.lean) | `self_lf_ev` |
| [SelfLFFields](HarmonicMap/SixSphere/SelfLFFields.lean) | `self_lf_fields` |
| [SelfLFIntegral](HarmonicMap/SixSphere/SelfLFIntegral.lean) | `self_lf_integral` |
| [SelfLFLink](HarmonicMap/SixSphere/SelfLFLink.lean) | `self_lf_link` |
| [SelfLFOne](HarmonicMap/SixSphere/SelfLFOne.lean) | `self_lf_one` |
| [SelfLFProfiles](HarmonicMap/SixSphere/SelfLFProfiles.lean) | `self_lf_profiles` |
| [SelfLFRight](HarmonicMap/SixSphere/SelfLFRight.lean) | `self_lf_split`, `self_lf_right` |
| [SelfLFRow](HarmonicMap/SixSphere/SelfLFRow.lean) | `self_lf_row` |
| [SelfLFSplit](HarmonicMap/SixSphere/SelfLFSplit.lean) | `self_lf_mean` |
| [SelfLFSquare](HarmonicMap/SixSphere/SelfLFSquare.lean) | `self_lf_square` |
| [SelfLFTransfer](HarmonicMap/SixSphere/SelfLFTransfer.lean) | `self_lf_transfer` |
| [SelfLGBound](HarmonicMap/SixSphere/SelfLGBound.lean) | `self_lg_bound` |
| [SelfLGContinuous](HarmonicMap/SixSphere/SelfLGContinuous.lean) | `self_lg_continuous` |
| [SelfLGDerivative](HarmonicMap/SixSphere/SelfLGDerivative.lean) | `self_lg_derivative` |
| [SelfLGEntries](HarmonicMap/SixSphere/SelfLGEntries.lean) | `self_lg_h`, `self_lg_s`, `self_lg_n` |
| [SelfLGEV](HarmonicMap/SixSphere/SelfLGEV.lean) | `self_lg_ev` |
| [SelfLGHigh](HarmonicMap/SixSphere/SelfLGHigh.lean) | `self_lg_high` |
| [SelfLGMatrix](HarmonicMap/SixSphere/SelfLGMatrix.lean) | `self_lg_matrix` |
| [SelfLGPair](HarmonicMap/SixSphere/SelfLGPair.lean) | `self_lg_pair` |
| [SelfLGPoint](HarmonicMap/SixSphere/SelfLGPoint.lean) | `self_lg_point` |
| [SelfLGProfiles](HarmonicMap/SixSphere/SelfLGProfiles.lean) | `self_lg_profiles` |
| [SelfLGScalar](HarmonicMap/SixSphere/SelfLGScalar.lean) | `self_lg_scalar` |
| [SelfLGSkew](HarmonicMap/SixSphere/SelfLGSkew.lean) | `self_lg_skew` |
| [SelfLGSkewRow](HarmonicMap/SixSphere/SelfLGSkewRow.lean) | `self_lg_skew_row` |
| [SelfLGSquare](HarmonicMap/SixSphere/SelfLGSquare.lean) | `self_lg_coefficient`, `self_lg_square` |
| [SelfLGSym](HarmonicMap/SixSphere/SelfLGSym.lean) | `self_lg_sym` |
| [SelfLGSymRow](HarmonicMap/SixSphere/SelfLGSymRow.lean) | `self_lg_sym_row` |
| [SelfLGTrace](HarmonicMap/SixSphere/SelfLGTrace.lean) | `self_lg_trace` |
| [SelfLGTraceRow](HarmonicMap/SixSphere/SelfLGTraceRow.lean) | `self_lg_trace_row` |
| [SelfLHCoordinate](HarmonicMap/SixSphere/SelfLHCoordinate.lean) | `self_lh_coordinate` |
| [SelfLHCost](HarmonicMap/SixSphere/SelfLHCost.lean) | `self_lh_cost` |
| [SelfLHDifference](HarmonicMap/SixSphere/SelfLHDifference.lean) | `self_lh_difference` |
| [SelfLHGap](HarmonicMap/SixSphere/SelfLHGap.lean) | `self_lh_gap` |
| [SelfLHInner](HarmonicMap/SixSphere/SelfLHInner.lean) | `self_lh_inner`, `self_lh_continuous` |
| [SelfLHLink](HarmonicMap/SixSphere/SelfLHLink.lean) | `self_lh_link` |
| [SelfLHMean](HarmonicMap/SixSphere/SelfLHMean.lean) | `self_lh_mean` |
| [SelfLHMem](HarmonicMap/SixSphere/SelfLHMem.lean) | `self_lh_mem` |
| [SelfLHNorm](HarmonicMap/SixSphere/SelfLHNorm.lean) | `self_lh_norm` |
| [SelfLHRadius](HarmonicMap/SixSphere/SelfLHRadius.lean) | `self_lh_radius` |
| [SelfLHRemove](HarmonicMap/SixSphere/SelfLHRemove.lean) | `self_lh_remove` |
| [SelfLHSubspace](HarmonicMap/SixSphere/SelfLHSubspace.lean) | `self_lh_subspace` |
| [SelfLHThree](HarmonicMap/SixSphere/SelfLHThree.lean) | `self_lh_three` |
| [SelfLHYoung](HarmonicMap/SixSphere/SelfLHYoung.lean) | `self_lh_young` |
| [SelfLICauchy](HarmonicMap/SixSphere/SelfLICauchy.lean) | `self_li_cauchy` |
| [SelfLIData](HarmonicMap/SixSphere/SelfLIData.lean) | `self_li_data` |
| [SelfLIFour](HarmonicMap/SixSphere/SelfLIFour.lean) | `self_li_four` |
| [SelfLILink](HarmonicMap/SixSphere/SelfLILink.lean) | `self_li_link` |
| [SelfLinearBound](HarmonicMap/SixSphere/SelfLinearBound.lean) | `isLinearBound_self` |
| [SelfLIOperator](HarmonicMap/SixSphere/SelfLIOperator.lean) | `self_li_operator` |
| [SelfLIPoly](HarmonicMap/SixSphere/SelfLIPoly.lean) | `self_li_poly` |
| [SelfLIPrice](HarmonicMap/SixSphere/SelfLIPrice.lean) | `self_li_price` |
| [SelfLIRadius](HarmonicMap/SixSphere/SelfLIRadius.lean) | `self_li_radius` |
| [SelfLIRows](HarmonicMap/SixSphere/SelfLIRows.lean) | `self_li_rows` |
| [SelfLISplit](HarmonicMap/SixSphere/SelfLISplit.lean) | `self_li_split` |
| [SelfLIWeight](HarmonicMap/SixSphere/SelfLIWeight.lean) | `self_li_weight` |
| [SelfLJBalance](HarmonicMap/SixSphere/SelfLJBalance.lean) | `self_lj_balance` |
| [SelfLJEven](HarmonicMap/SixSphere/SelfLJEven.lean) | `self_lj_even` |
| [SelfLJPayment](HarmonicMap/SixSphere/SelfLJPayment.lean) | `self_lj_payment` |
| [SelfLKAbsorb](HarmonicMap/SixSphere/SelfLKAbsorb.lean) | `self_lk_absorb` |
| [SelfLKBlock](HarmonicMap/SixSphere/SelfLKBlock.lean) | `self_lk_block` |
| [SelfLKCoeff](HarmonicMap/SixSphere/SelfLKCoeff.lean) | `self_lk_coeff` |
| [SelfLKCollect](HarmonicMap/SixSphere/SelfLKCollect.lean) | `self_lk_collect` |
| [SelfLKER](HarmonicMap/SixSphere/SelfLKER.lean) | `self_lk_er` |
| [SelfLKFirst](HarmonicMap/SixSphere/SelfLKFirst.lean) | `self_lk_first` |
| [SelfLKFive](HarmonicMap/SixSphere/SelfLKFive.lean) | `self_lk_five` |
| [SelfLKGradient](HarmonicMap/SixSphere/SelfLKGradient.lean) | `self_lk_gradient` |
| [SelfLKInverse](HarmonicMap/SixSphere/SelfLKInverse.lean) | `self_lk_inverse` |
| [SelfLKMix](HarmonicMap/SixSphere/SelfLKMix.lean) | `self_lk_mix` |
| [SelfLKMoment](HarmonicMap/SixSphere/SelfLKMoment.lean) | `self_lk_moment` |
| [SelfLKProjection](HarmonicMap/SixSphere/SelfLKProjection.lean) | `self_lk_proj`, `self_lk_mass`, `self_lk_rq` |
| [SelfLKResidual](HarmonicMap/SixSphere/SelfLKResidual.lean) | `self_lk_residual` |
| [SelfLKRow](HarmonicMap/SixSphere/SelfLKRow.lean) | `self_lk_row` |
| [SelfLKSquares](HarmonicMap/SixSphere/SelfLKSquares.lean) | `self_lk_squares` |
| [SelfLKTest](HarmonicMap/SixSphere/SelfLKTest.lean) | `self_lk_c`, `self_lk_test` |
| [SelfLKWeighted](HarmonicMap/SixSphere/SelfLKWeighted.lean) | `self_lk_weighted` |
| [SelfLLCoeff](HarmonicMap/SixSphere/SelfLLCoeff.lean) | `self_ll_coeff`, `self_ll_mem` |
| [SelfLLCoordinate](HarmonicMap/SixSphere/SelfLLCoordinate.lean) | `self_ll_coordinate` |
| [SelfLLIntegral](HarmonicMap/SixSphere/SelfLLIntegral.lean) | `self_ll_integral` |
| [SelfLLSubspace](HarmonicMap/SixSphere/SelfLLSubspace.lean) | `self_ll_subspace` |
| [SelfLLSum](HarmonicMap/SixSphere/SelfLLSum.lean) | `self_ll_sum` |
| [SelfLLTangent](HarmonicMap/SixSphere/SelfLLTangent.lean) | `self_ll_tangent` |
| [SelfLMBalance](HarmonicMap/SixSphere/SelfLMBalance.lean) | `self_lm_balance` |
| [SelfLMColumn](HarmonicMap/SixSphere/SelfLMColumn.lean) | `self_lm_column` |
| [SelfLMColumns](HarmonicMap/SixSphere/SelfLMColumns.lean) | `self_lm_columns` |
| [SelfLMCompare](HarmonicMap/SixSphere/SelfLMCompare.lean) | `self_lm_compare` |
| [SelfLMCost](HarmonicMap/SixSphere/SelfLMCost.lean) | `self_lm_cost` |
| [SelfLMEven](HarmonicMap/SixSphere/SelfLMEven.lean) | `self_lm_even` |
| [SelfLMFive](HarmonicMap/SixSphere/SelfLMFive.lean) | `self_lm_five` |
| [SelfLMIntegrable](HarmonicMap/SixSphere/SelfLMIntegrable.lean) | `self_lm_integrable` |
| [SelfLMJoin](HarmonicMap/SixSphere/SelfLMJoin.lean) | `self_lm_join` |
| [SelfLMLink](HarmonicMap/SixSphere/SelfLMLink.lean) | `self_lm_link` |
| [SelfLMMaps](HarmonicMap/SixSphere/SelfLMMaps.lean) | `self_lm_maps` |
| [SelfLMMoment](HarmonicMap/SixSphere/SelfLMMoment.lean) | `self_lm_moment` |
| [SelfLMPoint](HarmonicMap/SixSphere/SelfLMPoint.lean) | `self_lm_point` |
| [SelfLMSplit](HarmonicMap/SixSphere/SelfLMSplit.lean) | `self_lm_split` |
| [SelfLNDeduction](HarmonicMap/SixSphere/SelfLNDeduction.lean) | `self_ln_deduction` |
| [SelfLNDeductionBound](HarmonicMap/SixSphere/SelfLNDeductionBound.lean) | `self_ln_deduction_bound` |
| [SelfLNMixed](HarmonicMap/SixSphere/SelfLNMixed.lean) | `self_ln_mixed` |
| [SelfLNMoments](HarmonicMap/SixSphere/SelfLNMoments.lean) | `self_ln_moments` |
| [SelfLNRound](HarmonicMap/SixSphere/SelfLNRound.lean) | `self_ln_round` |
| [SelfLOBessel](HarmonicMap/SixSphere/SelfLOBessel.lean) | `self_lo_bessel` |
| [SelfLOBlock](HarmonicMap/SixSphere/SelfLOBlock.lean) | `self_lo_block` |
| [SelfLOProfile](HarmonicMap/SixSphere/SelfLOProfile.lean) | `self_lo_form`, `self_lo_profile` |
| [SelfLPAlternative](HarmonicMap/SixSphere/SelfLPAlternative.lean) | `isometry_or_lp_self` |
| [SelfLPBalance](HarmonicMap/SixSphere/SelfLPBalance.lean) | `self_lp_balance` |
| [SelfLPBound](HarmonicMap/SixSphere/SelfLPBound.lean) | `self_lp_bound` |
| [SelfLPCollect](HarmonicMap/SixSphere/SelfLPCollect.lean) | `self_lp_collect` |
| [SelfLPColumn](HarmonicMap/SixSphere/SelfLPColumn.lean) | `self_lp_column` |
| [SelfLPDiag](HarmonicMap/SixSphere/SelfLPDiag.lean) | `self_lp_diag` |
| [SelfLPEven](HarmonicMap/SixSphere/SelfLPEven.lean) | `self_lp_even` |
| [SelfLPHigh](HarmonicMap/SixSphere/SelfLPHigh.lean) | `self_lp_high` |
| [SelfLPLink](HarmonicMap/SixSphere/SelfLPLink.lean) | `self_lp_link` |
| [SelfLPLowering](HarmonicMap/SixSphere/SelfLPLowering.lean) | `self_lp_lowering` |
| [SelfLPRaising](HarmonicMap/SixSphere/SelfLPRaising.lean) | `self_lp_raising` |
| [SelfLPScalar](HarmonicMap/SixSphere/SelfLPScalar.lean) | `self_lp_scalar` |
| [SelfLPTable](HarmonicMap/SixSphere/SelfLPTable.lean) | `self_lp_table` |
| [SelfLPTangential](HarmonicMap/SixSphere/SelfLPTangential.lean) | `self_lp_tangential` |
| [SelfLPWeaken](HarmonicMap/SixSphere/SelfLPWeaken.lean) | `self_lp_weaken` |
| [SelfLQBlock](HarmonicMap/SixSphere/SelfLQBlock.lean) | `self_lq_block` |
| [SelfLQChord](HarmonicMap/SixSphere/SelfLQChord.lean) | `self_lq_chord` |
| [SelfLQInverse](HarmonicMap/SixSphere/SelfLQInverse.lean) | `self_lq_inverse` |
| [SelfLQLowering](HarmonicMap/SixSphere/SelfLQLowering.lean) | `self_lq_lowering` |
| [SelfLQRaising](HarmonicMap/SixSphere/SelfLQRaising.lean) | `self_lq_raising` |
| [SelfLQRange](HarmonicMap/SixSphere/SelfLQRange.lean) | `self_lq_range` |
| [SelfLQTable](HarmonicMap/SixSphere/SelfLQTable.lean) | `self_lq_table` |
| [SelfLQTangential](HarmonicMap/SixSphere/SelfLQTangential.lean) | `self_lq_tangential` |
| [SelfLRAverage](HarmonicMap/SixSphere/SelfLRAverage.lean) | `self_lr_average` |
| [SelfLRBase](HarmonicMap/SixSphere/SelfLRBase.lean) | `self_lr_base` |
| [SelfLRCompletion](HarmonicMap/SixSphere/SelfLRCompletion.lean) | `self_lr_completion` |
| [SelfLRCost](HarmonicMap/SixSphere/SelfLRCost.lean) | `self_lr_cost` |
| [SelfLRCubic](HarmonicMap/SixSphere/SelfLRCubic.lean) | `self_lr_cubic` |
| [SelfLRFloor](HarmonicMap/SixSphere/SelfLRFloor.lean) | `self_lr_floor`, `self_lr_shift` |
| [SelfLRIncident](HarmonicMap/SixSphere/SelfLRIncident.lean) | `self_lr_split`, `self_lr_incident` |
| [SelfLRJoin](HarmonicMap/SixSphere/SelfLRJoin.lean) | `self_lr_join` |
| [SelfLRLow](HarmonicMap/SixSphere/SelfLRLow.lean) | `self_lr_low` |
| [SelfLRMass](HarmonicMap/SixSphere/SelfLRMass.lean) | `self_lr_mass`, `self_lr_form` |
| [SelfLRMultiplier](HarmonicMap/SixSphere/SelfLRMultiplier.lean) | `self_lr_multiplier`, `self_lr_linear` |
| [SelfLRPair](HarmonicMap/SixSphere/SelfLRPair.lean) | `self_lr_seventh`, `self_lr_pair` |
| [SelfLRPoly](HarmonicMap/SixSphere/SelfLRPoly.lean) | `self_lr_poly` |
| [SelfLRPrice](HarmonicMap/SixSphere/SelfLRPrice.lean) | `self_lr_price`, `self_lr_four` |
| [SelfLRRadialPair](HarmonicMap/SixSphere/SelfLRRadialPair.lean) | `self_lr_radial_pair` |
| [SelfLRSources](HarmonicMap/SixSphere/SelfLRSources.lean) | `self_lr_sources` |
| [SelfLRSquare](HarmonicMap/SixSphere/SelfLRSquare.lean) | `self_lr_square`, `self_lr_young` |
| [SelfLRTail](HarmonicMap/SixSphere/SelfLRTail.lean) | `self_lr_tail_continuous`, `self_lr_tail` |
| [SelfLRTailCoeff](HarmonicMap/SixSphere/SelfLRTailCoeff.lean) | `self_lr_tail_coeff` |
| [SelfLSAngular](HarmonicMap/SixSphere/SelfLSAngular.lean) | `self_ls_angular`, `self_ls_continuous` |
| [SelfLSCancel](HarmonicMap/SixSphere/SelfLSCancel.lean) | `self_ls_cancel` |
| [SelfLSContinuous](HarmonicMap/SixSphere/SelfLSContinuous.lean) | `self_ls_fixed_continuous`, `self_ls_source_continuous`, `self_ls_components` |
| [SelfLSIdentities](HarmonicMap/SixSphere/SelfLSIdentities.lean) | `self_ls_fixed`, `self_ls_six`, `self_ls_source` |
| [SelfLSLine](HarmonicMap/SixSphere/SelfLSLine.lean) | `self_ls_line`, `self_ls_pair` |
| [SelfLSMixed](HarmonicMap/SixSphere/SelfLSMixed.lean) | `self_ls_mixed` |
| [SelfLSOrthogonal](HarmonicMap/SixSphere/SelfLSOrthogonal.lean) | `self_ls_orthogonal` |
| [SelfLSProfiles](HarmonicMap/SixSphere/SelfLSProfiles.lean) | `self_ls_profiles` |
| [SelfLSRows](HarmonicMap/SixSphere/SelfLSRows.lean) | `self_ls_rows` |
| [SelfLSSeries](HarmonicMap/SixSphere/SelfLSSeries.lean) | `self_ls_sums`, `self_ls_series` |
| [SelfLTAlternative](HarmonicMap/SixSphere/SelfLTAlternative.lean) | `isometry_or_lt_self` |
| [SelfLTBalance](HarmonicMap/SixSphere/SelfLTBalance.lean) | `self_lt_balance` |
| [SelfLTEliminate](HarmonicMap/SixSphere/SelfLTEliminate.lean) | `self_lt_eliminate` |
| [SelfLTEven](HarmonicMap/SixSphere/SelfLTEven.lean) | `self_lt_even` |
| [SelfLThree](HarmonicMap/SixSphere/SelfLThree.lean) | `self_l_three` |
| [SelfLThreeAxes](HarmonicMap/SixSphere/SelfLThreeAxes.lean) | `self_l_three_axes` |
| [SelfLThreeLast](HarmonicMap/SixSphere/SelfLThreeLast.lean) | `self_l_three_last` |
| [SelfLThreePairs](HarmonicMap/SixSphere/SelfLThreePairs.lean) | `self_l_three_small_pair`, `self_l_three_pairs` |
| [SelfLThreeTrial](HarmonicMap/SixSphere/SelfLThreeTrial.lean) | `self_l_three_trial` |
| [SelfLThreeTwo](HarmonicMap/SixSphere/SelfLThreeTwo.lean) | `self_l_three_two` |
| [SelfLTJoin](HarmonicMap/SixSphere/SelfLTJoin.lean) | `self_lt_join` |
| [SelfLTLink](HarmonicMap/SixSphere/SelfLTLink.lean) | `self_lt_link` |
| [SelfLTPair](HarmonicMap/SixSphere/SelfLTPair.lean) | `self_lt_pair` |
| [SelfLTSources](HarmonicMap/SixSphere/SelfLTSources.lean) | `self_lt_sources` |
| [SelfLTStar](HarmonicMap/SixSphere/SelfLTStar.lean) | `self_lt_poly`, `self_lt_star` |
| [SelfLUApply](HarmonicMap/SixSphere/SelfLUApply.lean) | `self_lu_apply` |
| [SelfLUBound](HarmonicMap/SixSphere/SelfLUBound.lean) | `self_lu_bound` |
| [SelfLUCharge](HarmonicMap/SixSphere/SelfLUCharge.lean) | `self_lu_charge`, `self_lu_mix` |
| [SelfLUColumns](HarmonicMap/SixSphere/SelfLUColumns.lean) | `self_lu_columns`, `self_lu_sum` |
| [SelfLUContinuous](HarmonicMap/SixSphere/SelfLUContinuous.lean) | `self_lu_price_continuous`, `self_lu_pair_continuous` |
| [SelfLUCost](HarmonicMap/SixSphere/SelfLUCost.lean) | `self_lu_cost` |
| [SelfLUIntegral](HarmonicMap/SixSphere/SelfLUIntegral.lean) | `self_lu_integral` |
| [SelfLULinear](HarmonicMap/SixSphere/SelfLULinear.lean) | `self_lu_linear` |
| [SelfLULower](HarmonicMap/SixSphere/SelfLULower.lean) | `self_lu_lower` |
| [SelfLUMean](HarmonicMap/SixSphere/SelfLUMean.lean) | `self_lu_entry`, `self_lu_mean` |
| [SelfLUPoint](HarmonicMap/SixSphere/SelfLUPoint.lean) | `self_lu_point` |
| [SelfLUPrices](HarmonicMap/SixSphere/SelfLUPrices.lean) | `self_lu_prices`, `self_lu_uv` |
| [SelfLURaise](HarmonicMap/SixSphere/SelfLURaise.lean) | `self_lu_raise` |
| [SelfLUShape](HarmonicMap/SixSphere/SelfLUShape.lean) | `self_lu_shape` |
| [SelfLUTangent](HarmonicMap/SixSphere/SelfLUTangent.lean) | `self_lu_tangent` |
| [SelfLUVariable](HarmonicMap/SixSphere/SelfLUVariable.lean) | `self_lu_variable` |
| [SelfLUWeights](HarmonicMap/SixSphere/SelfLUWeights.lean) | `self_lu_weights` |
| [SelfLVBound](HarmonicMap/SixSphere/SelfLVBound.lean) | `self_lv_bound` |
| [SelfLVColumns](HarmonicMap/SixSphere/SelfLVColumns.lean) | `self_lv_columns` |
| [SelfLVContinuous](HarmonicMap/SixSphere/SelfLVContinuous.lean) | `self_lv_continuous` |
| [SelfLVRows](HarmonicMap/SixSphere/SelfLVRows.lean) | `self_lv_rows` |
| [SelfLVShape](HarmonicMap/SixSphere/SelfLVShape.lean) | `self_lv_shape` |
| [SelfLVVectors](HarmonicMap/SixSphere/SelfLVVectors.lean) | `self_lv_vectors` |
| [SelfLWDerivatives](HarmonicMap/SixSphere/SelfLWDerivatives.lean) | `self_lw_derivatives`, `self_lw_d`, `self_lw_height` |
| [SelfLWProfile](HarmonicMap/SixSphere/SelfLWProfile.lean) | `self_lw_c`, `self_lw_multiplier` |
| [SelfLWRow](HarmonicMap/SixSphere/SelfLWRow.lean) | `self_lw_identity`, `self_lw_mean`, `self_lw_row` |
| [SelfLWSquare](HarmonicMap/SixSphere/SelfLWSquare.lean) | `self_lw_square` |
| [SelfLWTransfer](HarmonicMap/SixSphere/SelfLWTransfer.lean) | `self_lw_transfer` |
| [SelfLXHYB](HarmonicMap/SixSphere/SelfLXHYB.lean) | `self_lx_hy_b` |
| [SelfLXHYV](HarmonicMap/SixSphere/SelfLXHYV.lean) | `self_lx_hy_v` |
| [SelfLXNNB](HarmonicMap/SixSphere/SelfLXNNB.lean) | `self_lx_nn_b` |
| [SelfLXNNV](HarmonicMap/SixSphere/SelfLXNNV.lean) | `self_lx_nn_v` |
| [SelfLXNYB](HarmonicMap/SixSphere/SelfLXNYB.lean) | `self_lx_ny_b` |
| [SelfLXNYV](HarmonicMap/SixSphere/SelfLXNYV.lean) | `self_lx_ny_v` |
| [SelfLXProjection](HarmonicMap/SixSphere/SelfLXProjection.lean) | `self_lx_projection`, `self_lx_entry` |
| [SelfLXRAB](HarmonicMap/SixSphere/SelfLXRAB.lean) | `self_lx_ra_b` |
| [SelfLXRAV](HarmonicMap/SixSphere/SelfLXRAV.lean) | `self_lx_ra_v` |
| [SelfLXRNB](HarmonicMap/SixSphere/SelfLXRNB.lean) | `self_lx_rn_b` |
| [SelfLXRNV](HarmonicMap/SixSphere/SelfLXRNV.lean) | `self_lx_rn_v` |
| [SelfLXRYB](HarmonicMap/SixSphere/SelfLXRYB.lean) | `self_lx_ry_b` |
| [SelfLXRYV](HarmonicMap/SixSphere/SelfLXRYV.lean) | `self_lx_ry_v` |
| [SelfLYDerivative](HarmonicMap/SixSphere/SelfLYDerivative.lean) | `self_ly_nu`, `self_ly_derivative` |
| [SelfLYLower](HarmonicMap/SixSphere/SelfLYLower.lean) | `self_ly_lower` |
| [SelfLYSkew](HarmonicMap/SixSphere/SelfLYSkew.lean) | `self_ly_skew` |
| [SelfLYTrace](HarmonicMap/SixSphere/SelfLYTrace.lean) | `self_ly_trace` |
| [SelfLYUpper](HarmonicMap/SixSphere/SelfLYUpper.lean) | `self_ly_upper` |
| [SelfLZBound](HarmonicMap/SixSphere/SelfLZBound.lean) | `self_lz_bound` |
| [SelfLZContinuous](HarmonicMap/SixSphere/SelfLZContinuous.lean) | `self_lz_continuous`, `self_lz_price` |
| [SelfLZLinear](HarmonicMap/SixSphere/SelfLZLinear.lean) | `self_lz_scale`, `self_lz_linear` |
| [SelfLZMass](HarmonicMap/SixSphere/SelfLZMass.lean) | `self_lz_mass` |
| [SelfLZMassLower](HarmonicMap/SixSphere/SelfLZMassLower.lean) | `self_lz_mass_lower` |
| [SelfLZMassSkew](HarmonicMap/SixSphere/SelfLZMassSkew.lean) | `self_lz_mass_skew` |
| [SelfLZMassTrace](HarmonicMap/SixSphere/SelfLZMassTrace.lean) | `self_lz_mass_trace` |
| [SelfLZMassUpper](HarmonicMap/SixSphere/SelfLZMassUpper.lean) | `self_lz_mass_upper` |
| [SelfLZMatrix](HarmonicMap/SixSphere/SelfLZMatrix.lean) | `self_lz_matrix`, `self_lz_frobenius` |
| [SelfLZMean](HarmonicMap/SixSphere/SelfLZMean.lean) | `self_lz_mean` |
| [SelfLZMeanLower](HarmonicMap/SixSphere/SelfLZMeanLower.lean) | `self_lz_mean_lower` |
| [SelfLZMeanSkew](HarmonicMap/SixSphere/SelfLZMeanSkew.lean) | `self_lz_mean_skew` |
| [SelfLZMeanTrace](HarmonicMap/SixSphere/SelfLZMeanTrace.lean) | `self_lz_mean_trace` |
| [SelfLZMeanUpper](HarmonicMap/SixSphere/SelfLZMeanUpper.lean) | `self_lz_mean_upper` |
| [SelfLZRadius](HarmonicMap/SixSphere/SelfLZRadius.lean) | `self_lz_radius` |
| [SelfMA](HarmonicMap/SixSphere/SelfMA.lean) | `self_ma_bounds` |
| [SelfMACost](HarmonicMap/SixSphere/SelfMACost.lean) | `self_ma_collect`, `self_ma_cost` |
| [SelfMAEven](HarmonicMap/SixSphere/SelfMAEven.lean) | `self_ma_budget`, `self_ma_even` |
| [SelfMAMean](HarmonicMap/SixSphere/SelfMAMean.lean) | `self_ma_mean` |
| [SelfMB](HarmonicMap/SixSphere/SelfMB.lean) | `isometry_or_joint_mean_bounds_self` |
| [SelfMBCollect](HarmonicMap/SixSphere/SelfMBCollect.lean) | `self_mb_collect` |
| [SelfMBCombined](HarmonicMap/SixSphere/SelfMBCombined.lean) | `self_mb_combined` |
| [SelfMBComparison](HarmonicMap/SixSphere/SelfMBComparison.lean) | `self_mb_comparison` |
| [SelfMBFinish](HarmonicMap/SixSphere/SelfMBFinish.lean) | `self_mb_finish` |
| [SelfMBMeanCoeff](HarmonicMap/SixSphere/SelfMBMeanCoeff.lean) | `self_mb_mean_coeff` |
| [SelfMBMixed](HarmonicMap/SixSphere/SelfMBMixed.lean) | `self_mb_first`, `self_mb_mixed` |
| [SelfMBOne](HarmonicMap/SixSphere/SelfMBOne.lean) | `self_mb_one` |
| [SelfMBOneScalar](HarmonicMap/SixSphere/SelfMBOneScalar.lean) | `self_mb_one_scalar` |
| [SelfMBProjection](HarmonicMap/SixSphere/SelfMBProjection.lean) | `self_mb_projection` |
| [SelfMBReserve](HarmonicMap/SixSphere/SelfMBReserve.lean) | `self_mb_reserve` |
| [SelfMBThreeFour](HarmonicMap/SixSphere/SelfMBThreeFour.lean) | `self_mb_three_four` |
| [SelfMBTrial](HarmonicMap/SixSphere/SelfMBTrial.lean) | `self_mb_trial` |
| [SelfMBTwo](HarmonicMap/SixSphere/SelfMBTwo.lean) | `self_mb_two` |
| [SelfMCCoefficients](HarmonicMap/SixSphere/SelfMCCoefficients.lean) | `self_mc_coefficients` |
| [SelfMCCongr](HarmonicMap/SixSphere/SelfMCCongr.lean) | `self_mc_congr` |
| [SelfMCEntries](HarmonicMap/SixSphere/SelfMCEntries.lean) | `self_mc_entries` |
| [SelfMCMass](HarmonicMap/SixSphere/SelfMCMass.lean) | `self_mc_mass` |
| [SelfMCMatrix](HarmonicMap/SixSphere/SelfMCMatrix.lean) | `self_mc_matrix_mean`, `self_mc_matrix_mass` |
| [SelfMCMean](HarmonicMap/SixSphere/SelfMCMean.lean) | `self_mc_mean` |
| [SelfMCPrice](HarmonicMap/SixSphere/SelfMCPrice.lean) | `self_mc_price` |
| [SelfMCRows](HarmonicMap/SixSphere/SelfMCRows.lean) | `self_mc_rows` |
| [SelfMDAlternative](HarmonicMap/SixSphere/SelfMDAlternative.lean) | `isometry_or_md_self` |
| [SelfMDBalance](HarmonicMap/SixSphere/SelfMDBalance.lean) | `self_md_balance` |
| [SelfMDBound](HarmonicMap/SixSphere/SelfMDBound.lean) | `self_md_bound` |
| [SelfMDEV](HarmonicMap/SixSphere/SelfMDEV.lean) | `self_md_ev` |
| [SelfMDEven](HarmonicMap/SixSphere/SelfMDEven.lean) | `self_md_even` |
| [SelfMDMass](HarmonicMap/SixSphere/SelfMDMass.lean) | `self_md_mass` |
| [SelfMDMassLower](HarmonicMap/SixSphere/SelfMDMassLower.lean) | `self_md_mass_lower` |
| [SelfMDMassSkew](HarmonicMap/SixSphere/SelfMDMassSkew.lean) | `self_md_mass_skew` |
| [SelfMDMassUpper](HarmonicMap/SixSphere/SelfMDMassUpper.lean) | `self_md_mass_upper` |
| [SelfMDMatrix](HarmonicMap/SixSphere/SelfMDMatrix.lean) | `self_md_matrix` |
| [SelfMDMean](HarmonicMap/SixSphere/SelfMDMean.lean) | `self_md_mean` |
| [SelfMDMeanLower](HarmonicMap/SixSphere/SelfMDMeanLower.lean) | `self_md_mean_lower` |
| [SelfMDMeanSkew](HarmonicMap/SixSphere/SelfMDMeanSkew.lean) | `self_md_mean_skew` |
| [SelfMDMeanUpper](HarmonicMap/SixSphere/SelfMDMeanUpper.lean) | `self_md_mean_upper` |
| [SelfMDPrice](HarmonicMap/SixSphere/SelfMDPrice.lean) | `self_md_price` |
| [SelfMEAction](HarmonicMap/SixSphere/SelfMEAction.lean) | `self_me_action` |
| [SelfMeanAbsorption](HarmonicMap/SixSphere/SelfMeanAbsorption.lean) | `self_mean_harmonic_pairing`, `self_mean_absorption` |
| [SelfMeanArray](HarmonicMap/SixSphere/SelfMeanArray.lean) | `self_mean_array_cross`, `self_mean_array` |
| [SelfMeanAxial](HarmonicMap/SixSphere/SelfMeanAxial.lean) | `self_mean_axial` |
| [SelfMeanBilin](HarmonicMap/SixSphere/SelfMeanBilin.lean) | `self_mean_bilin`, `self_mean_bilin_projection` |
| [SelfMeanBounds](HarmonicMap/SixSphere/SelfMeanBounds.lean) | `isometry_or_mean_bounds_self` |
| [SelfMeanChange](HarmonicMap/SixSphere/SelfMeanChange.lean) | `self_mean_change` |
| [SelfMeanCoeff](HarmonicMap/SixSphere/SelfMeanCoeff.lean) | `self_mean_coeff` |
| [SelfMeanCost](HarmonicMap/SixSphere/SelfMeanCost.lean) | `self_mean_cost` |
| [SelfMeanCurrent](HarmonicMap/SixSphere/SelfMeanCurrent.lean) | `self_mean_current` |
| [SelfMeanDeriv](HarmonicMap/SixSphere/SelfMeanDeriv.lean) | `self_mean_deriv` |
| [SelfMeanEndpoint](HarmonicMap/SixSphere/SelfMeanEndpoint.lean) | `self_mean_endpoint` |
| [SelfMeanGradient](HarmonicMap/SixSphere/SelfMeanGradient.lean) | `self_mean_gradient` |
| [SelfMeanGreen](HarmonicMap/SixSphere/SelfMeanGreen.lean) | `self_mean_green` |
| [SelfMeanHeight](HarmonicMap/SixSphere/SelfMeanHeight.lean) | `self_mean_height` |
| [SelfMeanMixed](HarmonicMap/SixSphere/SelfMeanMixed.lean) | `self_mean_mixed` |
| [SelfMeanMonotone](HarmonicMap/SixSphere/SelfMeanMonotone.lean) | `self_mean_monotone` |
| [SelfMeanOptimum](HarmonicMap/SixSphere/SelfMeanOptimum.lean) | `self_mean_optimum` |
| [SelfMeanPolynomial](HarmonicMap/SixSphere/SelfMeanPolynomial.lean) | `self_mean_polynomial` |
| [SelfMeanProjection](HarmonicMap/SixSphere/SelfMeanProjection.lean) | `self_mean_projection_laplacian`, `self_mean_projection` |
| [SelfMeanRotation](HarmonicMap/SixSphere/SelfMeanRotation.lean) | `self_mean_rotation` |
| [SelfMeanRows](HarmonicMap/SixSphere/SelfMeanRows.lean) | `self_mean_rows` |
| [SelfMeanTransfer](HarmonicMap/SixSphere/SelfMeanTransfer.lean) | `self_mean_transfer` |
| [SelfMeanVariance](HarmonicMap/SixSphere/SelfMeanVariance.lean) | `self_mean_variance` |
| [SelfMeanWeighted](HarmonicMap/SixSphere/SelfMeanWeighted.lean) | `self_mean_weighted` |
| [SelfMEColumn](HarmonicMap/SixSphere/SelfMEColumn.lean) | `self_me_column` |
| [SelfMECredit](HarmonicMap/SixSphere/SelfMECredit.lean) | `self_me_credit` |
| [SelfMEDrop](HarmonicMap/SixSphere/SelfMEDrop.lean) | `self_me_drop` |
| [SelfMEForm](HarmonicMap/SixSphere/SelfMEForm.lean) | `self_me_form` |
| [SelfMELow](HarmonicMap/SixSphere/SelfMELow.lean) | `self_me_continuous`, `self_me_low` |
| [SelfMEOne](HarmonicMap/SixSphere/SelfMEOne.lean) | `self_me_one` |
| [SelfMEPoint](HarmonicMap/SixSphere/SelfMEPoint.lean) | `self_me_point` |
| [SelfMEProjection](HarmonicMap/SixSphere/SelfMEProjection.lean) | `self_me_projection_entry`, `self_me_projection` |
| [SelfMESplit](HarmonicMap/SixSphere/SelfMESplit.lean) | `self_me_split` |
| [SelfMEWeighted](HarmonicMap/SixSphere/SelfMEWeighted.lean) | `self_me_weighted` |
| [SelfMFAlternative](HarmonicMap/SixSphere/SelfMFAlternative.lean) | `isometry_or_mf_self` |
| [SelfMFBalance](HarmonicMap/SixSphere/SelfMFBalance.lean) | `self_mf_balance` |
| [SelfMFDrop](HarmonicMap/SixSphere/SelfMFDrop.lean) | `self_mf_drop` |
| [SelfMFEven](HarmonicMap/SixSphere/SelfMFEven.lean) | `self_mf_even` |
| [SelfMFMean](HarmonicMap/SixSphere/SelfMFMean.lean) | `self_mf_mean` |
| [SelfMFNorm](HarmonicMap/SixSphere/SelfMFNorm.lean) | `self_mf_norm` |
| [SelfMGDiagonal](HarmonicMap/SixSphere/SelfMGDiagonal.lean) | `self_mg_five`, `self_mg_diagonal` |
| [SelfMGET](HarmonicMap/SixSphere/SelfMGET.lean) | `self_mg_et` |
| [SelfMGExpand](HarmonicMap/SixSphere/SelfMGExpand.lean) | `self_mg_expand` |
| [SelfMGGap](HarmonicMap/SixSphere/SelfMGGap.lean) | `self_mg_gap` |
| [SelfMGIdentity](HarmonicMap/SixSphere/SelfMGIdentity.lean) | `self_mg_identity`, `self_mg_positive` |
| [SelfMGLink](HarmonicMap/SixSphere/SelfMGLink.lean) | `self_mg_link` |
| [SelfMGMatrix](HarmonicMap/SixSphere/SelfMGMatrix.lean) | `self_mg_matrix` |
| [SelfMGMode](HarmonicMap/SixSphere/SelfMGMode.lean) | `self_mg_mode` |
| [SelfMGOrthogonal](HarmonicMap/SixSphere/SelfMGOrthogonal.lean) | `self_mg_orthogonal` |
| [SelfMGParts](HarmonicMap/SixSphere/SelfMGParts.lean) | `self_mg_parts` |
| [SelfMGRow](HarmonicMap/SixSphere/SelfMGRow.lean) | `self_mg_row` |
| [SelfMGShift](HarmonicMap/SixSphere/SelfMGShift.lean) | `self_mg_shift` |
| [SelfMHAlternative](HarmonicMap/SixSphere/SelfMHAlternative.lean) | `isometry_or_mh_self` |
| [SelfMHBalance](HarmonicMap/SixSphere/SelfMHBalance.lean) | `self_mh_balance` |
| [SelfMHBounds](HarmonicMap/SixSphere/SelfMHBounds.lean) | `self_mh_bounds` |
| [SelfMHBudget](HarmonicMap/SixSphere/SelfMHBudget.lean) | `self_mh_budget` |
| [SelfMHChi](HarmonicMap/SixSphere/SelfMHChi.lean) | `self_mh_chi` |
| [SelfMHGram](HarmonicMap/SixSphere/SelfMHGram.lean) | `self_mh_gram` |
| [SelfMHRatios](HarmonicMap/SixSphere/SelfMHRatios.lean) | `self_mh_ratios` |
| [SelfMHVectors](HarmonicMap/SixSphere/SelfMHVectors.lean) | `self_mh_vectors` |
| [SelfMHWidth](HarmonicMap/SixSphere/SelfMHWidth.lean) | `self_mh_width` |
| [SelfMIAlternative](HarmonicMap/SixSphere/SelfMIAlternative.lean) | `isometry_or_mi_self` |
| [SelfMIChord](HarmonicMap/SixSphere/SelfMIChord.lean) | `self_mi_chord` |
| [SelfMIEta](HarmonicMap/SixSphere/SelfMIEta.lean) | `self_mi_eta` |
| [SelfMIFI5](HarmonicMap/SixSphere/SelfMIFI5.lean) | `self_mi_fi5` |
| [SelfMIFI6](HarmonicMap/SixSphere/SelfMIFI6.lean) | `self_mi_fi6` |
| [SelfMIFI7](HarmonicMap/SixSphere/SelfMIFI7.lean) | `self_mi_fi7` |
| [SelfMIFloors](HarmonicMap/SixSphere/SelfMIFloors.lean) | `self_mi_floors` |
| [SelfMILeft](HarmonicMap/SixSphere/SelfMILeft.lean) | `self_mi_left` |
| [SelfMILines](HarmonicMap/SixSphere/SelfMILines.lean) | `self_mi_lines` |
| [SelfMIMu](HarmonicMap/SixSphere/SelfMIMu.lean) | `self_mi_mu` |
| [SelfMIMuCost](HarmonicMap/SixSphere/SelfMIMuCost.lean) | `self_mi_mu_cost` |
| [SelfMIParameters](HarmonicMap/SixSphere/SelfMIParameters.lean) | `self_mi_parameters` |
| [SelfMIRight](HarmonicMap/SixSphere/SelfMIRight.lean) | `self_mi_right` |
| [SelfMISkew](HarmonicMap/SixSphere/SelfMISkew.lean) | `self_mi_skew` |
| [SelfMISlope](HarmonicMap/SixSphere/SelfMISlope.lean) | `self_mi_slope` |
| [SelfMITrace](HarmonicMap/SixSphere/SelfMITrace.lean) | `self_mi_trace` |
| [SelfMIWeak](HarmonicMap/SixSphere/SelfMIWeak.lean) | `self_mi_weak` |
| [SelfMIWeights](HarmonicMap/SixSphere/SelfMIWeights.lean) | `self_mi_weights` |
| [SelfMixedOdd](HarmonicMap/SixSphere/SelfMixedOdd.lean) | `self_odd_slices`, `self_mixed_odd`, `self_mixed_odd_retained` |
| [SelfMJAlternative](HarmonicMap/SixSphere/SelfMJAlternative.lean) | `isometry_or_mj_self` |
| [SelfMJBalance](HarmonicMap/SixSphere/SelfMJBalance.lean) | `self_mj_balance` |
| [SelfMJCharge](HarmonicMap/SixSphere/SelfMJCharge.lean) | `self_mj_charge` |
| [SelfMJCombine](HarmonicMap/SixSphere/SelfMJCombine.lean) | `self_mj_combine` |
| [SelfMJCompare](HarmonicMap/SixSphere/SelfMJCompare.lean) | `self_mj_compare` |
| [SelfMJEntry](HarmonicMap/SixSphere/SelfMJEntry.lean) | `self_mj_continuous`, `self_mj_entry` |
| [SelfMJEven](HarmonicMap/SixSphere/SelfMJEven.lean) | `self_mj_even` |
| [SelfMJIntegral](HarmonicMap/SixSphere/SelfMJIntegral.lean) | `self_mj_integral` |
| [SelfMJPrice](HarmonicMap/SixSphere/SelfMJPrice.lean) | `self_mj_price` |
| [SelfMJRadius](HarmonicMap/SixSphere/SelfMJRadius.lean) | `self_mj_radius` |
| [SelfMJRow](HarmonicMap/SixSphere/SelfMJRow.lean) | `self_mj_row` |
| [SelfMJShift](HarmonicMap/SixSphere/SelfMJShift.lean) | `self_mj_shift` |
| [SelfMJSkew](HarmonicMap/SixSphere/SelfMJSkew.lean) | `self_mj_skew` |
| [SelfMJSym](HarmonicMap/SixSphere/SelfMJSym.lean) | `self_mj_sym` |
| [SelfMJTotal](HarmonicMap/SixSphere/SelfMJTotal.lean) | `self_mj_total` |
| [SelfMJTrace](HarmonicMap/SixSphere/SelfMJTrace.lean) | `self_mj_trace` |
| [SelfMKConstants](HarmonicMap/SixSphere/SelfMKConstants.lean) | `self_mk_constants` |
| [SelfMKSkew](HarmonicMap/SixSphere/SelfMKSkew.lean) | `self_mk_skew` |
| [SelfMKSkewBlock](HarmonicMap/SixSphere/SelfMKSkewBlock.lean) | `self_mk_skew_block` |
| [SelfMLAlternative](HarmonicMap/SixSphere/SelfMLAlternative.lean) | `isometry_or_ml_self` |
| [SelfMLBalance](HarmonicMap/SixSphere/SelfMLBalance.lean) | `self_ml_balance` |
| [SelfMLBound](HarmonicMap/SixSphere/SelfMLBound.lean) | `self_ml_bound` |
| [SelfMLBounds](HarmonicMap/SixSphere/SelfMLBounds.lean) | `self_ml_bounds` |
| [SelfMLFI29](HarmonicMap/SixSphere/SelfMLFI29.lean) | `self_ml_fi29` |
| [SelfMLFraction](HarmonicMap/SixSphere/SelfMLFraction.lean) | `self_ml_xi`, `self_ml_nu` |
| [SelfMLInterp](HarmonicMap/SixSphere/SelfMLInterp.lean) | `self_ml_interp` |
| [SelfMLLower](HarmonicMap/SixSphere/SelfMLLower.lean) | `self_ml_lower_0`, `self_ml_lower_1`, `self_ml_lower_2`, `self_ml_lower_3`, `self_ml_lower_4`, `self_ml_lower_5`, `self_ml_lower_6` |
| [SelfMLPolyLower](HarmonicMap/SixSphere/SelfMLPolyLower.lean) | `self_ml_poly_lower` |
| [SelfMLPolyUpper](HarmonicMap/SixSphere/SelfMLPolyUpper.lean) | `self_ml_poly_upper` |
| [SelfMLRangeLower](HarmonicMap/SixSphere/SelfMLRangeLower.lean) | `self_ml_range_lower` |
| [SelfMLRangeUpper](HarmonicMap/SixSphere/SelfMLRangeUpper.lean) | `self_ml_range_upper` |
| [SelfMLRow](HarmonicMap/SixSphere/SelfMLRow.lean) | `self_ml_row` |
| [SelfMLTest](HarmonicMap/SixSphere/SelfMLTest.lean) | `self_ml_test` |
| [SelfMLTrace](HarmonicMap/SixSphere/SelfMLTrace.lean) | `self_ml_trace` |
| [SelfMLUpper](HarmonicMap/SixSphere/SelfMLUpper.lean) | `self_ml_upper_0`, `self_ml_upper_1`, `self_ml_upper_2`, `self_ml_upper_3`, `self_ml_upper_4`, `self_ml_upper_5`, `self_ml_upper_6` |
| [SelfMMB](HarmonicMap/SixSphere/SelfMMB.lean) | `self_mm_b` |
| [SelfMMChord](HarmonicMap/SixSphere/SelfMMChord.lean) | `self_mm_chord` |
| [SelfMMFROne](HarmonicMap/SixSphere/SelfMMFROne.lean) | `self_mm_fr_one` |
| [SelfMMFRTwo](HarmonicMap/SixSphere/SelfMMFRTwo.lean) | `self_mm_fr_two` |
| [SelfMMHigh](HarmonicMap/SixSphere/SelfMMHigh.lean) | `self_mm_high` |
| [SelfMMLow](HarmonicMap/SixSphere/SelfMMLow.lean) | `self_mm_low` |
| [SelfMMMin](HarmonicMap/SixSphere/SelfMMMin.lean) | `self_mm_min` |
| [SelfMMMove](HarmonicMap/SixSphere/SelfMMMove.lean) | `self_mm_move` |
| [SelfMMRange](HarmonicMap/SixSphere/SelfMMRange.lean) | `self_mm_range` |
| [SelfMMWeight](HarmonicMap/SixSphere/SelfMMWeight.lean) | `self_mm_weight` |
| [SelfMNAffine](HarmonicMap/SixSphere/SelfMNAffine.lean) | `self_mn_affine` |
| [SelfMNAlternative](HarmonicMap/SixSphere/SelfMNAlternative.lean) | `isometry_or_mn_self` |
| [SelfMNBalance](HarmonicMap/SixSphere/SelfMNBalance.lean) | `self_mn_balance` |
| [SelfMNBounds](HarmonicMap/SixSphere/SelfMNBounds.lean) | `self_mn_bounds` |
| [SelfMNCoeff](HarmonicMap/SixSphere/SelfMNCoeff.lean) | `self_mn_coeff` |
| [SelfMNExpand](HarmonicMap/SixSphere/SelfMNExpand.lean) | `self_mn_expand` |
| [SelfMNFactor](HarmonicMap/SixSphere/SelfMNFactor.lean) | `self_mn_factor` |
| [SelfMNFinish](HarmonicMap/SixSphere/SelfMNFinish.lean) | `self_mn_finish` |
| [SelfMNFRThree](HarmonicMap/SixSphere/SelfMNFRThree.lean) | `self_mn_fr_three` |
| [SelfMNHigh](HarmonicMap/SixSphere/SelfMNHigh.lean) | `self_mn_high` |
| [SelfMNLow](HarmonicMap/SixSphere/SelfMNLow.lean) | `self_mn_low` |
| [SelfMNQuadratic](HarmonicMap/SixSphere/SelfMNQuadratic.lean) | `self_mn_quadratic` |
| [SelfMNSymBlock](HarmonicMap/SixSphere/SelfMNSymBlock.lean) | `self_mn_sym_block` |
| [SelfMNTraceRange](HarmonicMap/SixSphere/SelfMNTraceRange.lean) | `self_mn_trace_range` |
| [SelfMNWeak](HarmonicMap/SixSphere/SelfMNWeak.lean) | `self_mn_positive`, `self_mn_weak` |
| [SelfMOBlock](HarmonicMap/SixSphere/SelfMOBlock.lean) | `self_mo_diagonal`, `self_mo_block` |
| [SelfModeAdd](HarmonicMap/SixSphere/SelfModeAdd.lean) | `self_mode_zero_left`, `self_mode_zero_right`, `self_mode_add_left`, `self_mode_add_right`, `self_mode_sum_left`, `self_mode_sum_right` |
| [SelfModeAngular](HarmonicMap/SixSphere/SelfModeAngular.lean) | `self_mode_angular` |
| [SelfModeAxis](HarmonicMap/SixSphere/SelfModeAxis.lean) | `self_mode_axis_embed`, `self_mode_contract_axial`, `self_mode_axis_axial` |
| [SelfModeCoefficients](HarmonicMap/SixSphere/SelfModeCoefficients.lean) | `self_mode_coefficients` |
| [SelfModeCommutator](HarmonicMap/SixSphere/SelfModeCommutator.lean) | `self_mode_commutator` |
| [SelfModeComplementBound](HarmonicMap/SixSphere/SelfModeComplementBound.lean) | `self_mode_complement_bound` |
| [SelfModeComponents](HarmonicMap/SixSphere/SelfModeComponents.lean) | `self_mode_raise_component`, `self_mode_lower_component` |
| [SelfModeCross](HarmonicMap/SixSphere/SelfModeCross.lean) | `self_mode_cross` |
| [SelfModeCubicPair](HarmonicMap/SixSphere/SelfModeCubicPair.lean) | `self_mode_cubic_pair` |
| [SelfModeCubicProjection](HarmonicMap/SixSphere/SelfModeCubicProjection.lean) | `self_mode_cubic_projection` |
| [SelfModeCubicStep](HarmonicMap/SixSphere/SelfModeCubicStep.lean) | `self_mode_cubic_step` |
| [SelfModeCurrent](HarmonicMap/SixSphere/SelfModeCurrent.lean) | `self_mode_current` |
| [SelfModeDirectional](HarmonicMap/SixSphere/SelfModeDirectional.lean) | `self_mode_signed_pair`, `self_mode_product_sum`, `self_mode_directional` |
| [SelfModeDirections](HarmonicMap/SixSphere/SelfModeDirections.lean) | `self_mode_directions_raw`, `self_mode_directions` |
| [SelfModeDivergence](HarmonicMap/SixSphere/SelfModeDivergence.lean) | `self_mode_divergence`, `self_mode_divergence_eigen` |
| [SelfModeEigenfield](HarmonicMap/SixSphere/SelfModeEigenfield.lean) | `self_mode_eigenfield` |
| [SelfModeFields](HarmonicMap/SixSphere/SelfModeFields.lean) | `self_mode_raise_field`, `self_mode_lower_field`, `self_mode_tangent_field` |
| [SelfModeFirst](HarmonicMap/SixSphere/SelfModeFirst.lean) | `self_mode_first` |
| [SelfModeForm](HarmonicMap/SixSphere/SelfModeForm.lean) | `self_mode_adjoint`, `self_mode_norm`, `self_mode_isometry` |
| [SelfModeFormIntegral](HarmonicMap/SixSphere/SelfModeFormIntegral.lean) | `self_mode_axis_pair`, `self_mode_form_integral` |
| [SelfModeLine](HarmonicMap/SixSphere/SelfModeLine.lean) | `self_mode_axis_smul`, `self_mode_line` |
| [SelfModeLinear](HarmonicMap/SixSphere/SelfModeLinear.lean) | `self_mode_linear`, `self_mode_linear_constant`, `self_mode_linear_step` |
| [SelfModeLowering](HarmonicMap/SixSphere/SelfModeLowering.lean) | `self_mode_lowering` |
| [SelfModeLowerRow](HarmonicMap/SixSphere/SelfModeLowerRow.lean) | `self_mode_nl`, `self_mode_ll` |
| [SelfModeMatrix](HarmonicMap/SixSphere/SelfModeMatrix.lean) | `self_mode_matrix`, `self_mode_matrix_test`, `self_mode_matrix_compare` |
| [SelfModeNormalized](HarmonicMap/SixSphere/SelfModeNormalized.lean) | `self_mode_normalized` |
| [SelfModeOrthogonal](HarmonicMap/SixSphere/SelfModeOrthogonal.lean) | `self_mode_pair`, `self_mode_pythagoras`, `self_mode_tangent` |
| [SelfModeOrthogonality](HarmonicMap/SixSphere/SelfModeOrthogonality.lean) | `self_mode_axial_pair`, `self_mode_embed_pair`, `self_transverse_residual_pair` |
| [SelfModeParseval](HarmonicMap/SixSphere/SelfModeParseval.lean) | `self_mode_mean`, `self_mode_contraction_proj`, `self_mode_parseval` |
| [SelfModeProduct](HarmonicMap/SixSphere/SelfModeProduct.lean) | `self_mode_product`, `self_mode_product_contract` |
| [SelfModeProductAxial](HarmonicMap/SixSphere/SelfModeProductAxial.lean) | `self_mode_only_product`, `self_mode_swap`, `self_mode_product_axial`, `self_mode_product_three` |
| [SelfModeProjection](HarmonicMap/SixSphere/SelfModeProjection.lean) | `self_mode_project`, `self_mode_neighbours` |
| [SelfModeRaising](HarmonicMap/SixSphere/SelfModeRaising.lean) | `self_mode_raising` |
| [SelfModeRaisingColumn](HarmonicMap/SixSphere/SelfModeRaisingColumn.lean) | `self_mode_aa`, `self_mode_an`, `self_mode_al` |
| [SelfModeRealize](HarmonicMap/SixSphere/SelfModeRealize.lean) | `self_mode_realize` |
| [SelfModeReverse](HarmonicMap/SixSphere/SelfModeReverse.lean) | `self_mode_reverse` |
| [SelfModeRotation](HarmonicMap/SixSphere/SelfModeRotation.lean) | `self_mode_rotation_zero`, `self_mode_rotation` |
| [SelfModeScalar](HarmonicMap/SixSphere/SelfModeScalar.lean) | `self_mode_scalar` |
| [SelfModeSecond](HarmonicMap/SixSphere/SelfModeSecond.lean) | `self_mode_second` |
| [SelfModeSecondCoordinate](HarmonicMap/SixSphere/SelfModeSecondCoordinate.lean) | `self_mode_second_coordinate` |
| [SelfModeSelection](HarmonicMap/SixSphere/SelfModeSelection.lean) | `self_mode_axis_mem`, `self_mode_selection`, `self_mode_project_pair` |
| [SelfModeSpectrum](HarmonicMap/SixSphere/SelfModeSpectrum.lean) | `self_mode_spectrum` |
| [SelfModeSplit](HarmonicMap/SixSphere/SelfModeSplit.lean) | `self_mode_split` |
| [SelfModeSymmetric](HarmonicMap/SixSphere/SelfModeSymmetric.lean) | `self_mode_symmetric`, `self_mode_signed` |
| [SelfModeTangent](HarmonicMap/SixSphere/SelfModeTangent.lean) | `self_mode_tangent_component` |
| [SelfModeTensor](HarmonicMap/SixSphere/SelfModeTensor.lean) | `self_mode_tensor` |
| [SelfModeTrace](HarmonicMap/SixSphere/SelfModeTrace.lean) | `self_mode_trace`, `self_mode_divergence_current` |
| [SelfModeTriangle](HarmonicMap/SixSphere/SelfModeTriangle.lean) | `self_mode_na`, `self_mode_la`, `self_mode_ln` |
| [SelfModeVector](HarmonicMap/SixSphere/SelfModeVector.lean) | `self_mode_vector`, `self_mode_vector_dual` |
| [SelfModeVectorProjection](HarmonicMap/SixSphere/SelfModeVectorProjection.lean) | `self_mode_vector_mean`, `self_mode_vector_q`, `self_mode_vector_projection` |
| [SelfModeWeights](HarmonicMap/SixSphere/SelfModeWeights.lean) | `self_mode_weights`, `self_mode_middle` |
| [SelfModeZero](HarmonicMap/SixSphere/SelfModeZero.lean) | `self_mode_zero` |
| [SelfMOEntry](HarmonicMap/SixSphere/SelfMOEntry.lean) | `self_mo_entry` |
| [SelfMOJoin](HarmonicMap/SixSphere/SelfMOJoin.lean) | `self_mo_join`, `self_mo_pair`, `self_mo_frame` |
| [SelfMOLink](HarmonicMap/SixSphere/SelfMOLink.lean) | `self_mo_link` |
| [SelfMomentBound](HarmonicMap/SixSphere/SelfMomentBound.lean) | `self_moment_bound` |
| [SelfMomentBudget](HarmonicMap/SixSphere/SelfMomentBudget.lean) | `self_moment_budget` |
| [SelfMomentCentered](HarmonicMap/SixSphere/SelfMomentCentered.lean) | `self_moment_centered` |
| [SelfMomentCenteredCost](HarmonicMap/SixSphere/SelfMomentCenteredCost.lean) | `self_moment_centered_cost` |
| [SelfMomentComparison](HarmonicMap/SixSphere/SelfMomentComparison.lean) | `isometry_or_moment_centered_self` |
| [SelfMomentEight](HarmonicMap/SixSphere/SelfMomentEight.lean) | `self_moment_eight` |
| [SelfMomentEightExpand](HarmonicMap/SixSphere/SelfMomentEightExpand.lean) | `self_moment_eight_expand` |
| [SelfMomentEightMean](HarmonicMap/SixSphere/SelfMomentEightMean.lean) | `self_moment_eight_mean` |
| [SelfMomentEightRates](HarmonicMap/SixSphere/SelfMomentEightRates.lean) | `self_moment_eight_rates`, `self_moment_eight_errors` |
| [SelfMomentEightRow](HarmonicMap/SixSphere/SelfMomentEightRow.lean) | `self_moment_eight_row` |
| [SelfMomentEightScale](HarmonicMap/SixSphere/SelfMomentEightScale.lean) | `self_moment_eight_scale` |
| [SelfMomentEightScaled](HarmonicMap/SixSphere/SelfMomentEightScaled.lean) | `self_moment_eight_scaled` |
| [SelfMomentEightSpread](HarmonicMap/SixSphere/SelfMomentEightSpread.lean) | `self_moment_eight_spread` |
| [SelfMomentElevenAngular](HarmonicMap/SixSphere/SelfMomentElevenAngular.lean) | `self_moment_eleven_angular` |
| [SelfMomentElevenAxial](HarmonicMap/SixSphere/SelfMomentElevenAxial.lean) | `self_moment_eleven_axial`, `self_moment_eleven_axial_inner` |
| [SelfMomentElevenCoeff](HarmonicMap/SixSphere/SelfMomentElevenCoeff.lean) | `self_moment_eleven_coeff` |
| [SelfMomentElevenCubic](HarmonicMap/SixSphere/SelfMomentElevenCubic.lean) | `self_moment_eleven_cubic` |
| [SelfMomentElevenCubicNorm](HarmonicMap/SixSphere/SelfMomentElevenCubicNorm.lean) | `self_moment_eleven_cubic_norm` |
| [SelfMomentElevenCubicRate](HarmonicMap/SixSphere/SelfMomentElevenCubicRate.lean) | `self_moment_eleven_cubic_rate` |
| [SelfMomentElevenDiag](HarmonicMap/SixSphere/SelfMomentElevenDiag.lean) | `self_moment_eleven_diag` |
| [SelfMomentElevenDiagTest](HarmonicMap/SixSphere/SelfMomentElevenDiagTest.lean) | `self_moment_eleven_diag_test` |
| [SelfMomentElevenDistribution](HarmonicMap/SixSphere/SelfMomentElevenDistribution.lean) | `self_moment_eleven_distribution` |
| [SelfMomentElevenDual](HarmonicMap/SixSphere/SelfMomentElevenDual.lean) | `self_moment_eleven_dual`, `self_moment_eleven_column` |
| [SelfMomentElevenEntries](HarmonicMap/SixSphere/SelfMomentElevenEntries.lean) | `self_moment_eleven_entry`, `self_moment_eleven_entries` |
| [SelfMomentElevenError](HarmonicMap/SixSphere/SelfMomentElevenError.lean) | `self_moment_eleven_error` |
| [SelfMomentElevenFourth](HarmonicMap/SixSphere/SelfMomentElevenFourth.lean) | `self_moment_eleven_fourth` |
| [SelfMomentElevenFourthRate](HarmonicMap/SixSphere/SelfMomentElevenFourthRate.lean) | `self_moment_eleven_fourth_rate` |
| [SelfMomentElevenFourthTrace](HarmonicMap/SixSphere/SelfMomentElevenFourthTrace.lean) | `self_moment_eleven_fourth_trace` |
| [SelfMomentElevenGram](HarmonicMap/SixSphere/SelfMomentElevenGram.lean) | `self_moment_eleven_gram` |
| [SelfMomentElevenIsotropic](HarmonicMap/SixSphere/SelfMomentElevenIsotropic.lean) | `self_moment_eleven_isotropic` |
| [SelfMomentElevenLinear](HarmonicMap/SixSphere/SelfMomentElevenLinear.lean) | `self_moment_eleven_linear` |
| [SelfMomentElevenLower](HarmonicMap/SixSphere/SelfMomentElevenLower.lean) | `self_moment_eleven_lower` |
| [SelfMomentElevenMatrix](HarmonicMap/SixSphere/SelfMomentElevenMatrix.lean) | `self_moment_eleven_matrix` |
| [SelfMomentElevenMean](HarmonicMap/SixSphere/SelfMomentElevenMean.lean) | `self_moment_eleven_mean` |
| [SelfMomentElevenMerge](HarmonicMap/SixSphere/SelfMomentElevenMerge.lean) | `self_moment_eleven_merge` |
| [SelfMomentElevenMixed](HarmonicMap/SixSphere/SelfMomentElevenMixed.lean) | `self_moment_eleven_mixed` |
| [SelfMomentElevenOff](HarmonicMap/SixSphere/SelfMomentElevenOff.lean) | `self_moment_eleven_off` |
| [SelfMomentElevenOther](HarmonicMap/SixSphere/SelfMomentElevenOther.lean) | `self_moment_eleven_other` |
| [SelfMomentElevenProfiles](HarmonicMap/SixSphere/SelfMomentElevenProfiles.lean) | `self_moment_eleven_profiles` |
| [SelfMomentElevenProjection](HarmonicMap/SixSphere/SelfMomentElevenProjection.lean) | `self_moment_eleven_projection` |
| [SelfMomentElevenQuadratic](HarmonicMap/SixSphere/SelfMomentElevenQuadratic.lean) | `self_moment_eleven_quadratic` |
| [SelfMomentElevenQuadraticRate](HarmonicMap/SixSphere/SelfMomentElevenQuadraticRate.lean) | `self_moment_eleven_quadratic_rate` |
| [SelfMomentElevenRatio](HarmonicMap/SixSphere/SelfMomentElevenRatio.lean) | `self_moment_eleven_ratio` |
| [SelfMomentElevenRemove](HarmonicMap/SixSphere/SelfMomentElevenRemove.lean) | `self_moment_eleven_remove` |
| [SelfMomentElevenShift](HarmonicMap/SixSphere/SelfMomentElevenShift.lean) | `self_moment_eleven_shift` |
| [SelfMomentElevenShiftCost](HarmonicMap/SixSphere/SelfMomentElevenShiftCost.lean) | `self_moment_eleven_shift_cost` |
| [SelfMomentElevenShiftTest](HarmonicMap/SixSphere/SelfMomentElevenShiftTest.lean) | `self_moment_eleven_shift_test` |
| [SelfMomentElevenSource](HarmonicMap/SixSphere/SelfMomentElevenSource.lean) | `self_moment_eleven_source` |
| [SelfMomentElevenSourceRate](HarmonicMap/SixSphere/SelfMomentElevenSourceRate.lean) | `self_moment_eleven_source_rate` |
| [SelfMomentElevenSym](HarmonicMap/SixSphere/SelfMomentElevenSym.lean) | `self_moment_eleven_sym` |
| [SelfMomentElevenTail](HarmonicMap/SixSphere/SelfMomentElevenTail.lean) | `self_moment_eleven_tail` |
| [SelfMomentElevenTensor](HarmonicMap/SixSphere/SelfMomentElevenTensor.lean) | `self_moment_eleven_tensor` |
| [SelfMomentElevenTest](HarmonicMap/SixSphere/SelfMomentElevenTest.lean) | `self_moment_eleven_test` |
| [SelfMomentElevenTrace](HarmonicMap/SixSphere/SelfMomentElevenTrace.lean) | `self_moment_eleven_symmetric`, `self_moment_eleven_trace` |
| [SelfMomentElevenTriangle](HarmonicMap/SixSphere/SelfMomentElevenTriangle.lean) | `self_moment_eleven_triangle` |
| [SelfMomentElevenZonal](HarmonicMap/SixSphere/SelfMomentElevenZonal.lean) | `self_moment_eleven_zonal` |
| [SelfMomentExclude](HarmonicMap/SixSphere/SelfMomentExclude.lean) | `self_moment_exclude` |
| [SelfMomentFive](HarmonicMap/SixSphere/SelfMomentFive.lean) | `self_moment_five` |
| [SelfMomentFiveBound](HarmonicMap/SixSphere/SelfMomentFiveBound.lean) | `self_moment_five_bound` |
| [SelfMomentFiveRates](HarmonicMap/SixSphere/SelfMomentFiveRates.lean) | `self_moment_five_rate`, `self_moment_five_trace` |
| [SelfMomentFour](HarmonicMap/SixSphere/SelfMomentFour.lean) | `self_moment_four` |
| [SelfMomentFourAxis](HarmonicMap/SixSphere/SelfMomentFourAxis.lean) | `self_moment_four_axis` |
| [SelfMomentFourCenter](HarmonicMap/SixSphere/SelfMomentFourCenter.lean) | `self_moment_four_center` |
| [SelfMomentFourCollect](HarmonicMap/SixSphere/SelfMomentFourCollect.lean) | `self_moment_four_collect` |
| [SelfMomentFourComplete](HarmonicMap/SixSphere/SelfMomentFourComplete.lean) | `self_moment_four_complete` |
| [SelfMomentFourCubic](HarmonicMap/SixSphere/SelfMomentFourCubic.lean) | `self_moment_four_cubic` |
| [SelfMomentFourEnergy](HarmonicMap/SixSphere/SelfMomentFourEnergy.lean) | `self_moment_four_energy` |
| [SelfMomentFourMatched](HarmonicMap/SixSphere/SelfMomentFourMatched.lean) | `self_moment_four_matched` |
| [SelfMomentFourOdd](HarmonicMap/SixSphere/SelfMomentFourOdd.lean) | `self_moment_four_odd` |
| [SelfMomentFourPrice](HarmonicMap/SixSphere/SelfMomentFourPrice.lean) | `self_moment_four_price` |
| [SelfMomentFourProfile](HarmonicMap/SixSphere/SelfMomentFourProfile.lean) | `self_moment_four_profile` |
| [SelfMomentFourRetain](HarmonicMap/SixSphere/SelfMomentFourRetain.lean) | `self_moment_four_retain` |
| [SelfMomentFourSource](HarmonicMap/SixSphere/SelfMomentFourSource.lean) | `self_moment_four_source` |
| [SelfMomentFourSquare](HarmonicMap/SixSphere/SelfMomentFourSquare.lean) | `self_moment_four_square`, `self_moment_four_trace` |
| [SelfMomentFourTail](HarmonicMap/SixSphere/SelfMomentFourTail.lean) | `self_moment_four_tail` |
| [SelfMomentGlobal](HarmonicMap/SixSphere/SelfMomentGlobal.lean) | `isometry_or_moment_bound_self` |
| [SelfMomentNine](HarmonicMap/SixSphere/SelfMomentNine.lean) | `self_moment_nine` |
| [SelfMomentNineAbsorb](HarmonicMap/SixSphere/SelfMomentNineAbsorb.lean) | `self_moment_nine_absorb` |
| [SelfMomentNineAction](HarmonicMap/SixSphere/SelfMomentNineAction.lean) | `self_moment_lift_norm`, `self_moment_lift_mul`, `self_moment_nine_action` |
| [SelfMomentNineApply](HarmonicMap/SixSphere/SelfMomentNineApply.lean) | `self_moment_nine_apply` |
| [SelfMomentNineBound](HarmonicMap/SixSphere/SelfMomentNineBound.lean) | `self_moment_nine_bound` |
| [SelfMomentNineCharge](HarmonicMap/SixSphere/SelfMomentNineCharge.lean) | `self_moment_nine_charge` |
| [SelfMomentNineContract](HarmonicMap/SixSphere/SelfMomentNineContract.lean) | `self_moment_nine_contract` |
| [SelfMomentNineDirections](HarmonicMap/SixSphere/SelfMomentNineDirections.lean) | `self_moment_nine_directions` |
| [SelfMomentNineEdge](HarmonicMap/SixSphere/SelfMomentNineEdge.lean) | `self_moment_nine_edge` |
| [SelfMomentNineFour](HarmonicMap/SixSphere/SelfMomentNineFour.lean) | `self_moment_nine_four` |
| [SelfMomentNineGap](HarmonicMap/SixSphere/SelfMomentNineGap.lean) | `self_moment_nine_gap` |
| [SelfMomentNineHalf](HarmonicMap/SixSphere/SelfMomentNineHalf.lean) | `self_moment_nine_half` |
| [SelfMomentNineHigh](HarmonicMap/SixSphere/SelfMomentNineHigh.lean) | `self_moment_nine_energy`, `self_moment_nine_six`, `self_moment_nine_high` |
| [SelfMomentNineLinear](HarmonicMap/SixSphere/SelfMomentNineLinear.lean) | `self_moment_nine_linear` |
| [SelfMomentNineMass](HarmonicMap/SixSphere/SelfMomentNineMass.lean) | `self_moment_nine_mass` |
| [SelfMomentNineMul](HarmonicMap/SixSphere/SelfMomentNineMul.lean) | `self_moment_nine_mul` |
| [SelfMomentNineRates](HarmonicMap/SixSphere/SelfMomentNineRates.lean) | `self_moment_nine_rates` |
| [SelfMomentNineScalar](HarmonicMap/SixSphere/SelfMomentNineScalar.lean) | `self_moment_nine_scalar` |
| [SelfMomentNineSkew](HarmonicMap/SixSphere/SelfMomentNineSkew.lean) | `self_moment_nine_skew` |
| [SelfMomentNineSum](HarmonicMap/SixSphere/SelfMomentNineSum.lean) | `self_moment_nine_sum`, `self_moment_nine_inner` |
| [SelfMomentNineTail](HarmonicMap/SixSphere/SelfMomentNineTail.lean) | `self_moment_nine_tail` |
| [SelfMomentNineWeak](HarmonicMap/SixSphere/SelfMomentNineWeak.lean) | `self_moment_nine_weak`, `self_moment_nine_even` |
| [SelfMomentNineZonal](HarmonicMap/SixSphere/SelfMomentNineZonal.lean) | `self_moment_nine_zonal` |
| [SelfMomentNormalized](HarmonicMap/SixSphere/SelfMomentNormalized.lean) | `self_moment_normalized` |
| [SelfMomentOne](HarmonicMap/SixSphere/SelfMomentOne.lean) | `self_moment_edge_symm`, `self_moment_one_series`, `self_moment_one` |
| [SelfMomentOneBand](HarmonicMap/SixSphere/SelfMomentOneBand.lean) | `self_moment_one_band` |
| [SelfMomentOneEquation](HarmonicMap/SixSphere/SelfMomentOneEquation.lean) | `self_moment_one_equation` |
| [SelfMomentOnePair](HarmonicMap/SixSphere/SelfMomentOnePair.lean) | `self_moment_one_pair` |
| [SelfMomentOneScalar](HarmonicMap/SixSphere/SelfMomentOneScalar.lean) | `self_moment_one_scalar` |
| [SelfMomentOneSkew](HarmonicMap/SixSphere/SelfMomentOneSkew.lean) | `self_moment_one_skew` |
| [SelfMomentOneTrace](HarmonicMap/SixSphere/SelfMomentOneTrace.lean) | `self_moment_one_trace` |
| [SelfMomentPairCenter](HarmonicMap/SixSphere/SelfMomentPairCenter.lean) | `self_moment_pair_center` |
| [SelfMomentPairCollect](HarmonicMap/SixSphere/SelfMomentPairCollect.lean) | `self_moment_pair_collect` |
| [SelfMomentPairDegree](HarmonicMap/SixSphere/SelfMomentPairDegree.lean) | `self_moment_pair_mass`, `self_moment_pair_degree` |
| [SelfMomentPairEven](HarmonicMap/SixSphere/SelfMomentPairEven.lean) | `self_moment_pair_even` |
| [SelfMomentPairFirst](HarmonicMap/SixSphere/SelfMomentPairFirst.lean) | `self_moment_pair_first` |
| [SelfMomentPairLinear](HarmonicMap/SixSphere/SelfMomentPairLinear.lean) | `self_moment_pair_linear` |
| [SelfMomentPairLow](HarmonicMap/SixSphere/SelfMomentPairLow.lean) | `self_moment_pair_low` |
| [SelfMomentPairRadial](HarmonicMap/SixSphere/SelfMomentPairRadial.lean) | `self_moment_pair_radial` |
| [SelfMomentPairRetain](HarmonicMap/SixSphere/SelfMomentPairRetain.lean) | `self_moment_pair_retain` |
| [SelfMomentPairReverse](HarmonicMap/SixSphere/SelfMomentPairReverse.lean) | `self_moment_pair_neg`, `self_moment_pair_reverse` |
| [SelfMomentPairRows](HarmonicMap/SixSphere/SelfMomentPairRows.lean) | `self_moment_pair_rows` |
| [SelfMomentPairSeries](HarmonicMap/SixSphere/SelfMomentPairSeries.lean) | `self_moment_lift_inner`, `self_moment_lift_proj`, `self_moment_pair_eq`, `self_moment_pair_series` |
| [SelfMomentPairSplit](HarmonicMap/SixSphere/SelfMomentPairSplit.lean) | `self_moment_pair_add_left`, `self_moment_pair_add_right`, `self_moment_pair_target` |
| [SelfMomentPairTail](HarmonicMap/SixSphere/SelfMomentPairTail.lean) | `self_moment_pair_tail` |
| [SelfMomentScale](HarmonicMap/SixSphere/SelfMomentScale.lean) | `self_moment_scale` |
| [SelfMomentSeven](HarmonicMap/SixSphere/SelfMomentSeven.lean) | `self_moment_seven` |
| [SelfMomentSevenApplied](HarmonicMap/SixSphere/SelfMomentSevenApplied.lean) | `self_moment_seven_applied` |
| [SelfMomentSevenAxes](HarmonicMap/SixSphere/SelfMomentSevenAxes.lean) | `self_moment_seven_axes` |
| [SelfMomentSevenCollect](HarmonicMap/SixSphere/SelfMomentSevenCollect.lean) | `self_moment_seven_collect` |
| [SelfMomentSevenCubic](HarmonicMap/SixSphere/SelfMomentSevenCubic.lean) | `self_moment_seven_cubic` |
| [SelfMomentSevenDirection](HarmonicMap/SixSphere/SelfMomentSevenDirection.lean) | `self_moment_seven_combination`, `self_moment_seven_direction` |
| [SelfMomentSevenLift](HarmonicMap/SixSphere/SelfMomentSevenLift.lean) | `self_moment_seven_lift` |
| [SelfMomentSevenLinear](HarmonicMap/SixSphere/SelfMomentSevenLinear.lean) | `self_moment_seven_linear` |
| [SelfMomentSevenMean](HarmonicMap/SixSphere/SelfMomentSevenMean.lean) | `self_moment_seven_mean` |
| [SelfMomentSevenRow](HarmonicMap/SixSphere/SelfMomentSevenRow.lean) | `self_moment_seven_row` |
| [SelfMomentSevenScaled](HarmonicMap/SixSphere/SelfMomentSevenScaled.lean) | `self_moment_seven_scaled` |
| [SelfMomentSevenZonal](HarmonicMap/SixSphere/SelfMomentSevenZonal.lean) | `self_moment_seven_zonal` |
| [SelfMomentSix](HarmonicMap/SixSphere/SelfMomentSix.lean) | `self_moment_six` |
| [SelfMomentSixAxis](HarmonicMap/SixSphere/SelfMomentSixAxis.lean) | `self_moment_six_axis` |
| [SelfMomentSixDiagonal](HarmonicMap/SixSphere/SelfMomentSixDiagonal.lean) | `self_moment_six_diagonal` |
| [SelfMomentSixError](HarmonicMap/SixSphere/SelfMomentSixError.lean) | `self_moment_six_error` |
| [SelfMomentSixNorm](HarmonicMap/SixSphere/SelfMomentSixNorm.lean) | `self_moment_six_norm` |
| [SelfMomentSixSource](HarmonicMap/SixSphere/SelfMomentSixSource.lean) | `self_moment_six_source` |
| [SelfMomentTen](HarmonicMap/SixSphere/SelfMomentTen.lean) | `self_moment_ten` |
| [SelfMomentTenCollect](HarmonicMap/SixSphere/SelfMomentTenCollect.lean) | `self_moment_ten_collect` |
| [SelfMomentTenLink](HarmonicMap/SixSphere/SelfMomentTenLink.lean) | `self_moment_ten_link` |
| [SelfMomentTenSplit](HarmonicMap/SixSphere/SelfMomentTenSplit.lean) | `self_moment_ten_split` |
| [SelfMomentThirteen](HarmonicMap/SixSphere/SelfMomentThirteen.lean) | `self_moment_thirteen` |
| [SelfMomentThirteenLeading](HarmonicMap/SixSphere/SelfMomentThirteenLeading.lean) | `self_moment_thirteen_leading` |
| [SelfMomentThirteenScaled](HarmonicMap/SixSphere/SelfMomentThirteenScaled.lean) | `self_moment_thirteen_scaled` |
| [SelfMomentThree](HarmonicMap/SixSphere/SelfMomentThree.lean) | `self_moment_three_determinant`, `self_moment_three` |
| [SelfMomentTwelve](HarmonicMap/SixSphere/SelfMomentTwelve.lean) | `self_moment_twelve` |
| [SelfMomentTwelveCost](HarmonicMap/SixSphere/SelfMomentTwelveCost.lean) | `self_moment_twelve_cost` |
| [SelfMomentTwelveRate](HarmonicMap/SixSphere/SelfMomentTwelveRate.lean) | `self_moment_twelve_rate` |
| [SelfMomentTwoApplied](HarmonicMap/SixSphere/SelfMomentTwoApplied.lean) | `self_moment_two_applied` |
| [SelfMomentTwoBase](HarmonicMap/SixSphere/SelfMomentTwoBase.lean) | `self_moment_two_base` |
| [SelfMomentTwoBlock](HarmonicMap/SixSphere/SelfMomentTwoBlock.lean) | `self_moment_two_block` |
| [SelfMomentTwoDiagonal](HarmonicMap/SixSphere/SelfMomentTwoDiagonal.lean) | `self_moment_two_diagonal` |
| [SelfMomentTwoFormEq](HarmonicMap/SixSphere/SelfMomentTwoFormEq.lean) | `self_moment_two_form_eq` |
| [SelfMomentTwoMatched](HarmonicMap/SixSphere/SelfMomentTwoMatched.lean) | `self_moment_two_matched` |
| [SelfMomentTwoNonneg](HarmonicMap/SixSphere/SelfMomentTwoNonneg.lean) | `self_moment_two_nonneg` |
| [SelfMomentTwoRadial](HarmonicMap/SixSphere/SelfMomentTwoRadial.lean) | `self_moment_two_radial` |
| [SelfMomentTwoRates](HarmonicMap/SixSphere/SelfMomentTwoRates.lean) | `self_moment_two_rates`, `self_moment_two_mix` |
| [SelfMomentTwoReduction](HarmonicMap/SixSphere/SelfMomentTwoReduction.lean) | `self_moment_two_reduction` |
| [SelfMomentTwoReserve](HarmonicMap/SixSphere/SelfMomentTwoReserve.lean) | `self_moment_two_reserve` |
| [SelfMomentTwoRow](HarmonicMap/SixSphere/SelfMomentTwoRow.lean) | `self_moment_two_row` |
| [SelfMomentTwoSeries](HarmonicMap/SixSphere/SelfMomentTwoSeries.lean) | `self_moment_two_series` |
| [SelfMomentTwoSigned](HarmonicMap/SixSphere/SelfMomentTwoSigned.lean) | `self_moment_two_signed` |
| [SelfMomentTwoSplit](HarmonicMap/SixSphere/SelfMomentTwoSplit.lean) | `self_moment_two_split` |
| [SelfMomentTwoTail](HarmonicMap/SixSphere/SelfMomentTwoTail.lean) | `self_moment_two_tail`, `self_moment_two_price` |
| [SelfMomentWeak](HarmonicMap/SixSphere/SelfMomentWeak.lean) | `self_moment_weak` |
| [SelfMomentWeakApplied](HarmonicMap/SixSphere/SelfMomentWeakApplied.lean) | `self_moment_weak_applied` |
| [SelfMomentWeakBlock](HarmonicMap/SixSphere/SelfMomentWeakBlock.lean) | `self_moment_weak_block` |
| [SelfMomentWeakPrice](HarmonicMap/SixSphere/SelfMomentWeakPrice.lean) | `self_moment_weak_price` |
| [SelfMomentWeakZonal](HarmonicMap/SixSphere/SelfMomentWeakZonal.lean) | `self_moment_weak_zonal` |
| [SelfMOMode](HarmonicMap/SixSphere/SelfMOMode.lean) | `self_mo_mode` |
| [SelfMOSplit](HarmonicMap/SixSphere/SelfMOSplit.lean) | `self_mo_squared`, `self_mo_cubic`, `self_mo_split` |
| [SelfMPCharge](HarmonicMap/SixSphere/SelfMPCharge.lean) | `self_mp_complete`, `self_mp_charge` |
| [SelfMPLink](HarmonicMap/SixSphere/SelfMPLink.lean) | `self_mp_link` |
| [SelfMPMatrix](HarmonicMap/SixSphere/SelfMPMatrix.lean) | `self_mp_trace`, `self_mp_integral`, `self_mp_matrix` |
| [SelfMPModes](HarmonicMap/SixSphere/SelfMPModes.lean) | `self_mp_modes`, `self_mp_five` |
| [SelfMPPair](HarmonicMap/SixSphere/SelfMPPair.lean) | `self_mp_diagonal`, `self_mp_swap`, `self_mp_line`, `self_mp_pair`, `self_mp_shift` |
| [SelfMPScalar](HarmonicMap/SixSphere/SelfMPScalar.lean) | `self_mp_scalar` |
| [SelfMPSchur](HarmonicMap/SixSphere/SelfMPSchur.lean) | `self_mp_schur`, `self_mp_positive` |
| [SelfMPTail](HarmonicMap/SixSphere/SelfMPTail.lean) | `self_mp_one`, `self_mp_tail` |
| [SelfMQConstant](HarmonicMap/SixSphere/SelfMQConstant.lean) | `self_mq_constant` |
| [SelfMQEntries](HarmonicMap/SixSphere/SelfMQEntries.lean) | `self_mq_entries` |
| [SelfMQPoly](HarmonicMap/SixSphere/SelfMQPoly.lean) | `self_mq_poly` |
| [SelfMQProject](HarmonicMap/SixSphere/SelfMQProject.lean) | `self_mq_project` |
| [SelfMQStar](HarmonicMap/SixSphere/SelfMQStar.lean) | `self_mq_star` |
| [SelfMQTail](HarmonicMap/SixSphere/SelfMQTail.lean) | `self_mq_tail` |
| [SelfMRIntegral](HarmonicMap/SixSphere/SelfMRIntegral.lean) | `self_mr_integral` |
| [SelfMRMean](HarmonicMap/SixSphere/SelfMRMean.lean) | `self_mr_mean`, `self_mr_zero` |
| [SelfMRPair](HarmonicMap/SixSphere/SelfMRPair.lean) | `self_mr_pair`, `self_mr_pair_continuous` |
| [SelfMRRows](HarmonicMap/SixSphere/SelfMRRows.lean) | `self_mr_rows`, `self_mr_flux` |
| [SelfMRSource](HarmonicMap/SixSphere/SelfMRSource.lean) | `self_mr_shape`, `self_mr_continuous`, `self_mr_eval` |
| [SelfMSContinuous](HarmonicMap/SixSphere/SelfMSContinuous.lean) | `self_ms_continuous` |
| [SelfMSForm](HarmonicMap/SixSphere/SelfMSForm.lean) | `self_ms_form` |
| [SelfMSForward](HarmonicMap/SixSphere/SelfMSForward.lean) | `self_ms_forward`, `self_ms_backward` |
| [SelfMSHigh](HarmonicMap/SixSphere/SelfMSHigh.lean) | `self_ms_high` |
| [SelfMSLinear](HarmonicMap/SixSphere/SelfMSLinear.lean) | `self_ms_linear` |
| [SelfMSLow](HarmonicMap/SixSphere/SelfMSLow.lean) | `self_ms_low` |
| [SelfMSParts](HarmonicMap/SixSphere/SelfMSParts.lean) | `self_ms_column`, `self_ms_parts` |
| [SelfMSSplit](HarmonicMap/SixSphere/SelfMSSplit.lean) | `self_ms_mean`, `self_ms_rows`, `self_ms_pair` |
| [SelfMSWeights](HarmonicMap/SixSphere/SelfMSWeights.lean) | `self_ms_dt`, `self_ms_low_d`, `self_ms_high_d`, `self_ms_high_dual` |
| [SelfMTIntegral](HarmonicMap/SixSphere/SelfMTIntegral.lean) | `self_mt_integral` |
| [SelfMTLink](HarmonicMap/SixSphere/SelfMTLink.lean) | `self_mt_link` |
| [SelfMTLow](HarmonicMap/SixSphere/SelfMTLow.lean) | `self_mt_low` |
| [SelfMTProfiles](HarmonicMap/SixSphere/SelfMTProfiles.lean) | `self_mt_profiles` |
| [SelfMUAlternative](HarmonicMap/SixSphere/SelfMUAlternative.lean) | `isometry_or_mu_self` |
| [SelfMUApply](HarmonicMap/SixSphere/SelfMUApply.lean) | `self_mu_apply` |
| [SelfMUBalance](HarmonicMap/SixSphere/SelfMUBalance.lean) | `self_mu_balance` |
| [SelfMultiplierBounds](HarmonicMap/SixSphere/SelfMultiplierBounds.lean) | `self_multiplier_gap`, `self_multiplier_bounds` |
| [SelfMultiplierCubic](HarmonicMap/SixSphere/SelfMultiplierCubic.lean) | `self_multiplier_cubic` |
| [SelfMultiplierDiagonal](HarmonicMap/SixSphere/SelfMultiplierDiagonal.lean) | `self_multiplier_diagonal`, `self_multiplier_slices` |
| [SelfMultiplierEqual](HarmonicMap/SixSphere/SelfMultiplierEqual.lean) | `self_multiplier_equal` |
| [SelfMultiplierFourth](HarmonicMap/SixSphere/SelfMultiplierFourth.lean) | `self_multiplier_fourth` |
| [SelfMultiplierFrame](HarmonicMap/SixSphere/SelfMultiplierFrame.lean) | `self_multiplier_frame`, `self_multiplier_frame_zero` |
| [SelfMultiplierJump](HarmonicMap/SixSphere/SelfMultiplierJump.lean) | `self_multiplier_one`, `self_multiplier_jump` |
| [SelfMultiplierLinear](HarmonicMap/SixSphere/SelfMultiplierLinear.lean) | `self_multiplier_linear` |
| [SelfMultiplierMoment](HarmonicMap/SixSphere/SelfMultiplierMoment.lean) | `self_multiplier_three_quarters`, `self_multiplier_moment` |
| [SelfMultiplierNorm](HarmonicMap/SixSphere/SelfMultiplierNorm.lean) | `self_multiplier_memLp`, `self_multiplier_norm` |
| [SelfMultiplierOperator](HarmonicMap/SixSphere/SelfMultiplierOperator.lean) | `self_multiplier_basis`, `self_multiplier_operator` |
| [SelfMultiplierPair](HarmonicMap/SixSphere/SelfMultiplierPair.lean) | `self_multiplier_pair`, `self_multiplier_pair_gap`, `self_multiplier_pair_one` |
| [SelfMultiplierProjection](HarmonicMap/SixSphere/SelfMultiplierProjection.lean) | `self_multiplier_projection` |
| [SelfMultiplierQuadratic](HarmonicMap/SixSphere/SelfMultiplierQuadratic.lean) | `self_multiplier_quadratic` |
| [SelfMultiplierRows](HarmonicMap/SixSphere/SelfMultiplierRows.lean) | `self_multiplier_rows` |
| [SelfMultiplierSlices](HarmonicMap/SixSphere/SelfMultiplierSlices.lean) | `self_multiplier_fractions` |
| [SelfMultiplierSquare](HarmonicMap/SixSphere/SelfMultiplierSquare.lean) | `self_multiplier_square` |
| [SelfMultiplierUp](HarmonicMap/SixSphere/SelfMultiplierUp.lean) | `self_multiplier_up` |
| [SelfMVBounds](HarmonicMap/SixSphere/SelfMVBounds.lean) | `self_mv_bounds` |
| [SelfMVShift](HarmonicMap/SixSphere/SelfMVShift.lean) | `self_mv_shift` |
| [SelfMVStrong](HarmonicMap/SixSphere/SelfMVStrong.lean) | `self_mv_strong` |
| [SelfMWForm](HarmonicMap/SixSphere/SelfMWForm.lean) | `self_mw_form` |
| [SelfMWWeak](HarmonicMap/SixSphere/SelfMWWeak.lean) | `self_mw_weak` |
| [SelfMXFixed](HarmonicMap/SixSphere/SelfMXFixed.lean) | `self_mx_fixed` |
| [SelfMXGain](HarmonicMap/SixSphere/SelfMXGain.lean) | `self_mx_gain` |
| [SelfMXMono](HarmonicMap/SixSphere/SelfMXMono.lean) | `self_mx_mono` |
| [SelfMXSlope](HarmonicMap/SixSphere/SelfMXSlope.lean) | `self_mx_slope` |
| [SelfMYBoundAB](HarmonicMap/SixSphere/SelfMYBoundAB.lean) | `self_my_ab` |
| [SelfMYBoundAV](HarmonicMap/SixSphere/SelfMYBoundAV.lean) | `self_my_av` |
| [SelfMYBoundDB](HarmonicMap/SixSphere/SelfMYBoundDB.lean) | `self_my_db` |
| [SelfMYBoundDV](HarmonicMap/SixSphere/SelfMYBoundDV.lean) | `self_my_dv` |
| [SelfMYBoundHB](HarmonicMap/SixSphere/SelfMYBoundHB.lean) | `self_my_hb` |
| [SelfMYBoundHV](HarmonicMap/SixSphere/SelfMYBoundHV.lean) | `self_my_hv` |
| [SelfMYBoundNB](HarmonicMap/SixSphere/SelfMYBoundNB.lean) | `self_my_nb` |
| [SelfMYBoundNV](HarmonicMap/SixSphere/SelfMYBoundNV.lean) | `self_my_nv` |
| [SelfMYBoundYB](HarmonicMap/SixSphere/SelfMYBoundYB.lean) | `self_my_yb` |
| [SelfMYBoundYV](HarmonicMap/SixSphere/SelfMYBoundYV.lean) | `self_my_yv` |
| [SelfMYBox](HarmonicMap/SixSphere/SelfMYBox.lean) | `self_my_box` |
| [SelfMYExpand](HarmonicMap/SixSphere/SelfMYExpand.lean) | `self_my_expand` |
| [SelfMYIntegral](HarmonicMap/SixSphere/SelfMYIntegral.lean) | `self_my_integral` |
| [SelfMYLower](HarmonicMap/SixSphere/SelfMYLower.lean) | `self_my_lower` |
| [SelfMYRaise](HarmonicMap/SixSphere/SelfMYRaise.lean) | `self_my_raise` |
| [SelfMYRawAB](HarmonicMap/SixSphere/SelfMYRawAB.lean) | `self_my_raw_ab` |
| [SelfMYRawAV](HarmonicMap/SixSphere/SelfMYRawAV.lean) | `self_my_raw_av` |
| [SelfMYRawDB](HarmonicMap/SixSphere/SelfMYRawDB.lean) | `self_my_raw_db` |
| [SelfMYRawDV](HarmonicMap/SixSphere/SelfMYRawDV.lean) | `self_my_raw_dv` |
| [SelfMYRawHB](HarmonicMap/SixSphere/SelfMYRawHB.lean) | `self_my_raw_hb` |
| [SelfMYRawHV](HarmonicMap/SixSphere/SelfMYRawHV.lean) | `self_my_raw_hv` |
| [SelfMYRawNB](HarmonicMap/SixSphere/SelfMYRawNB.lean) | `self_my_raw_nb` |
| [SelfMYRawNV](HarmonicMap/SixSphere/SelfMYRawNV.lean) | `self_my_raw_nv` |
| [SelfMYRawYB](HarmonicMap/SixSphere/SelfMYRawYB.lean) | `self_my_raw_yb` |
| [SelfMYRawYV](HarmonicMap/SixSphere/SelfMYRawYV.lean) | `self_my_raw_yv` |
| [SelfMYTangent](HarmonicMap/SixSphere/SelfMYTangent.lean) | `self_my_tangent` |
| [SelfMYTransfer](HarmonicMap/SixSphere/SelfMYTransfer.lean) | `self_my_transfer` |
| [SelfMYVector](HarmonicMap/SixSphere/SelfMYVector.lean) | `self_my_vector` |
| [SelfMYZonal](HarmonicMap/SixSphere/SelfMYZonal.lean) | `self_my_zonal` |
| [SelfMZData](HarmonicMap/SixSphere/SelfMZData.lean) | `self_mz_data` |
| [SelfMZNorm](HarmonicMap/SixSphere/SelfMZNorm.lean) | `self_mz_norm` |
| [SelfMZPair](HarmonicMap/SixSphere/SelfMZPair.lean) | `self_mz_pair` |
| [SelfMZRow](HarmonicMap/SixSphere/SelfMZRow.lean) | `self_mz_row` |
| [SelfMZSubtract](HarmonicMap/SixSphere/SelfMZSubtract.lean) | `self_mz_subtract` |
| [SelfMZYB](HarmonicMap/SixSphere/SelfMZYB.lean) | `self_mz_yb` |
| [SelfMZYV](HarmonicMap/SixSphere/SelfMZYV.lean) | `self_mz_yv` |
| [SelfNAClip](HarmonicMap/SixSphere/SelfNAClip.lean) | `self_na_clip` |
| [SelfNAFull](HarmonicMap/SixSphere/SelfNAFull.lean) | `self_na_full` |
| [SelfNBAdd](HarmonicMap/SixSphere/SelfNBAdd.lean) | `self_nb_add` |
| [SelfNBColumns](HarmonicMap/SixSphere/SelfNBColumns.lean) | `self_nb_line`, `self_nb_raise`, `self_nb_tangent` |
| [SelfNBFamily](HarmonicMap/SixSphere/SelfNBFamily.lean) | `self_nb_family` |
| [SelfNBMap](HarmonicMap/SixSphere/SelfNBMap.lean) | `self_nb_map` |
| [SelfNBReduce](HarmonicMap/SixSphere/SelfNBReduce.lean) | `self_nb_reduce` |
| [SelfNCBounds](HarmonicMap/SixSphere/SelfNCBounds.lean) | `self_nc_bounds` |
| [SelfNCColumn](HarmonicMap/SixSphere/SelfNCColumn.lean) | `self_nc_column` |
| [SelfNCDiagonal](HarmonicMap/SixSphere/SelfNCDiagonal.lean) | `self_nc_diagonal`, `self_nc_operator` |
| [SelfNCGain](HarmonicMap/SixSphere/SelfNCGain.lean) | `self_nc_error`, `self_nc_gain` |
| [SelfNCImprove](HarmonicMap/SixSphere/SelfNCImprove.lean) | `self_nc_improve`, `self_nc_join` |
| [SelfNCLower](HarmonicMap/SixSphere/SelfNCLower.lean) | `self_nc_lower` |
| [SelfNCNorm](HarmonicMap/SixSphere/SelfNCNorm.lean) | `self_nc_norm`, `self_nc_signed`, `self_nc_combine` |
| [SelfNCRaise](HarmonicMap/SixSphere/SelfNCRaise.lean) | `self_nc_raise` |
| [SelfNCTable](HarmonicMap/SixSphere/SelfNCTable.lean) | `self_nc_table` |
| [SelfNCTail](HarmonicMap/SixSphere/SelfNCTail.lean) | `self_nc_tail` |
| [SelfNCTangent](HarmonicMap/SixSphere/SelfNCTangent.lean) | `self_nc_tangent` |
| [SelfNDA](HarmonicMap/SixSphere/SelfNDA.lean) | `self_nd_a` |
| [SelfNDChord](HarmonicMap/SixSphere/SelfNDChord.lean) | `self_nd_chord` |
| [SelfNDN](HarmonicMap/SixSphere/SelfNDN.lean) | `self_nd_n` |
| [SelfNDSum](HarmonicMap/SixSphere/SelfNDSum.lean) | `self_nd_sum` |
| [SelfNDY](HarmonicMap/SixSphere/SelfNDY.lean) | `self_nd_y` |
| [SelfNEAxes](HarmonicMap/SixSphere/SelfNEAxes.lean) | `self_ne_axes` |
| [SelfNEBase](HarmonicMap/SixSphere/SelfNEBase.lean) | `self_ne_base` |
| [SelfNecessary](HarmonicMap/SixSphere/SelfNecessary.lean) | `self_cubic_multiplier`, `self_row_one_necessary` |
| [SelfNECombined](HarmonicMap/SixSphere/SelfNECombined.lean) | `self_ne_combined`, `self_ne_reserve` |
| [SelfNEExact](HarmonicMap/SixSphere/SelfNEExact.lean) | `self_ne_exact` |
| [SelfNEFinish](HarmonicMap/SixSphere/SelfNEFinish.lean) | `self_ne_finish` |
| [SelfNEFixed](HarmonicMap/SixSphere/SelfNEFixed.lean) | `self_ne_fixed` |
| [SelfNEFrame](HarmonicMap/SixSphere/SelfNEFrame.lean) | `self_ne_frame` |
| [SelfNEJoint](HarmonicMap/SixSphere/SelfNEJoint.lean) | `self_ne_joint`, `self_ne_joint_range` |
| [SelfNEPoint](HarmonicMap/SixSphere/SelfNEPoint.lean) | `self_ne_point` |
| [SelfNEPure](HarmonicMap/SixSphere/SelfNEPure.lean) | `self_ne_pure` |
| [SelfNERound](HarmonicMap/SixSphere/SelfNERound.lean) | `self_ne_round` |
| [SelfNEScalar](HarmonicMap/SixSphere/SelfNEScalar.lean) | `self_ne_scalar` |
| [SelfNESym](HarmonicMap/SixSphere/SelfNESym.lean) | `self_ne_sym` |
| [SelfNETrace](HarmonicMap/SixSphere/SelfNETrace.lean) | `self_ne_trace` |
| [SelfNFAB](HarmonicMap/SixSphere/SelfNFAB.lean) | `self_nf_ab` |
| [SelfNFAV](HarmonicMap/SixSphere/SelfNFAV.lean) | `self_nf_av` |
| [SelfNFCorners](HarmonicMap/SixSphere/SelfNFCorners.lean) | `self_nf_product`, `self_nf_div` |
| [SelfNFDB](HarmonicMap/SixSphere/SelfNFDB.lean) | `self_nf_db` |
| [SelfNFDV](HarmonicMap/SixSphere/SelfNFDV.lean) | `self_nf_dv` |
| [SelfNFNB](HarmonicMap/SixSphere/SelfNFNB.lean) | `self_nf_nb` |
| [SelfNFNV](HarmonicMap/SixSphere/SelfNFNV.lean) | `self_nf_nv` |
| [SelfNFUpper](HarmonicMap/SixSphere/SelfNFUpper.lean) | `self_nf_upper` |
| [SelfNFYB](HarmonicMap/SixSphere/SelfNFYB.lean) | `self_nf_yb` |
| [SelfNFYV](HarmonicMap/SixSphere/SelfNFYV.lean) | `self_nf_yv` |
| [SelfNGColumns](HarmonicMap/SixSphere/SelfNGColumns.lean) | `self_ng_columns`, `self_ng_deriv_columns` |
| [SelfNGMap](HarmonicMap/SixSphere/SelfNGMap.lean) | `self_ng_map`, `self_ng_add`, `self_ng_deriv_map`, `self_ng_deriv_add` |
| [SelfNGRow](HarmonicMap/SixSphere/SelfNGRow.lean) | `self_ng_row` |
| [SelfNGSigned](HarmonicMap/SixSphere/SelfNGSigned.lean) | `self_ng_signed` |
| [SelfNHBoundHBB](HarmonicMap/SixSphere/SelfNHBoundHBB.lean) | `self_nh_hbb` |
| [SelfNHBoundHBV](HarmonicMap/SixSphere/SelfNHBoundHBV.lean) | `self_nh_hbv` |
| [SelfNHBoundHVV](HarmonicMap/SixSphere/SelfNHBoundHVV.lean) | `self_nh_hvv` |
| [SelfNHBoundHYB0](HarmonicMap/SixSphere/SelfNHBoundHYB0.lean) | `self_nh_hyb0` |
| [SelfNHBoundHYB2](HarmonicMap/SixSphere/SelfNHBoundHYB2.lean) | `self_nh_hyb2` |
| [SelfNHBoundHYB4](HarmonicMap/SixSphere/SelfNHBoundHYB4.lean) | `self_nh_hyb4` |
| [SelfNHBoundHYV0](HarmonicMap/SixSphere/SelfNHBoundHYV0.lean) | `self_nh_hyv0` |
| [SelfNHBoundHYV2](HarmonicMap/SixSphere/SelfNHBoundHYV2.lean) | `self_nh_hyv2` |
| [SelfNHBoundHYV4](HarmonicMap/SixSphere/SelfNHBoundHYV4.lean) | `self_nh_hyv4` |
| [SelfNHBoundNBV](HarmonicMap/SixSphere/SelfNHBoundNBV.lean) | `self_nh_nbv` |
| [SelfNHBoundNNB0](HarmonicMap/SixSphere/SelfNHBoundNNB0.lean) | `self_nh_nnb0` |
| [SelfNHBoundNNB2](HarmonicMap/SixSphere/SelfNHBoundNNB2.lean) | `self_nh_nnb2` |
| [SelfNHBoundNNB4](HarmonicMap/SixSphere/SelfNHBoundNNB4.lean) | `self_nh_nnb4` |
| [SelfNHBoundNNV0](HarmonicMap/SixSphere/SelfNHBoundNNV0.lean) | `self_nh_nnv0` |
| [SelfNHBoundNNV2](HarmonicMap/SixSphere/SelfNHBoundNNV2.lean) | `self_nh_nnv2` |
| [SelfNHBoundNNV4](HarmonicMap/SixSphere/SelfNHBoundNNV4.lean) | `self_nh_nnv4` |
| [SelfNHBoundNYB0](HarmonicMap/SixSphere/SelfNHBoundNYB0.lean) | `self_nh_nyb0` |
| [SelfNHBoundNYB2](HarmonicMap/SixSphere/SelfNHBoundNYB2.lean) | `self_nh_nyb2` |
| [SelfNHBoundNYB4](HarmonicMap/SixSphere/SelfNHBoundNYB4.lean) | `self_nh_nyb4` |
| [SelfNHBoundNYV0](HarmonicMap/SixSphere/SelfNHBoundNYV0.lean) | `self_nh_nyv0` |
| [SelfNHBoundNYV2](HarmonicMap/SixSphere/SelfNHBoundNYV2.lean) | `self_nh_nyv2` |
| [SelfNHBoundNYV4](HarmonicMap/SixSphere/SelfNHBoundNYV4.lean) | `self_nh_nyv4` |
| [SelfNHBoundRAB0](HarmonicMap/SixSphere/SelfNHBoundRAB0.lean) | `self_nh_rab0` |
| [SelfNHBoundRAB2](HarmonicMap/SixSphere/SelfNHBoundRAB2.lean) | `self_nh_rab2` |
| [SelfNHBoundRAB4](HarmonicMap/SixSphere/SelfNHBoundRAB4.lean) | `self_nh_rab4` |
| [SelfNHBoundRAV0](HarmonicMap/SixSphere/SelfNHBoundRAV0.lean) | `self_nh_rav0` |
| [SelfNHBoundRAV2](HarmonicMap/SixSphere/SelfNHBoundRAV2.lean) | `self_nh_rav2` |
| [SelfNHBoundRAV4](HarmonicMap/SixSphere/SelfNHBoundRAV4.lean) | `self_nh_rav4` |
| [SelfNHBoundRBB](HarmonicMap/SixSphere/SelfNHBoundRBB.lean) | `self_nh_rbb` |
| [SelfNHBoundRBV](HarmonicMap/SixSphere/SelfNHBoundRBV.lean) | `self_nh_rbv` |
| [SelfNHBoundRNB0](HarmonicMap/SixSphere/SelfNHBoundRNB0.lean) | `self_nh_rnb0` |
| [SelfNHBoundRNB2](HarmonicMap/SixSphere/SelfNHBoundRNB2.lean) | `self_nh_rnb2` |
| [SelfNHBoundRNB4](HarmonicMap/SixSphere/SelfNHBoundRNB4.lean) | `self_nh_rnb4` |
| [SelfNHBoundRNV0](HarmonicMap/SixSphere/SelfNHBoundRNV0.lean) | `self_nh_rnv0` |
| [SelfNHBoundRNV2](HarmonicMap/SixSphere/SelfNHBoundRNV2.lean) | `self_nh_rnv2` |
| [SelfNHBoundRNV4](HarmonicMap/SixSphere/SelfNHBoundRNV4.lean) | `self_nh_rnv4` |
| [SelfNHBoundRVV](HarmonicMap/SixSphere/SelfNHBoundRVV.lean) | `self_nh_rvv` |
| [SelfNHBoundRYB0](HarmonicMap/SixSphere/SelfNHBoundRYB0.lean) | `self_nh_ryb0` |
| [SelfNHBoundRYB2](HarmonicMap/SixSphere/SelfNHBoundRYB2.lean) | `self_nh_ryb2` |
| [SelfNHBoundRYB4](HarmonicMap/SixSphere/SelfNHBoundRYB4.lean) | `self_nh_ryb4` |
| [SelfNHBoundRYV0](HarmonicMap/SixSphere/SelfNHBoundRYV0.lean) | `self_nh_ryv0` |
| [SelfNHBoundRYV2](HarmonicMap/SixSphere/SelfNHBoundRYV2.lean) | `self_nh_ryv2` |
| [SelfNHBoundRYV4](HarmonicMap/SixSphere/SelfNHBoundRYV4.lean) | `self_nh_ryv4` |
| [SelfNHRawHBB](HarmonicMap/SixSphere/SelfNHRawHBB.lean) | `self_nh_raw_hbb` |
| [SelfNHRawHBV](HarmonicMap/SixSphere/SelfNHRawHBV.lean) | `self_nh_raw_hbv` |
| [SelfNHRawHVV](HarmonicMap/SixSphere/SelfNHRawHVV.lean) | `self_nh_raw_hvv` |
| [SelfNHRawHYB0](HarmonicMap/SixSphere/SelfNHRawHYB0.lean) | `self_nh_raw_hyb0` |
| [SelfNHRawHYB2](HarmonicMap/SixSphere/SelfNHRawHYB2.lean) | `self_nh_raw_hyb2` |
| [SelfNHRawHYB4](HarmonicMap/SixSphere/SelfNHRawHYB4.lean) | `self_nh_raw_hyb4` |
| [SelfNHRawHYV0](HarmonicMap/SixSphere/SelfNHRawHYV0.lean) | `self_nh_raw_hyv0` |
| [SelfNHRawHYV2](HarmonicMap/SixSphere/SelfNHRawHYV2.lean) | `self_nh_raw_hyv2` |
| [SelfNHRawHYV4](HarmonicMap/SixSphere/SelfNHRawHYV4.lean) | `self_nh_raw_hyv4` |
| [SelfNHRawNBV](HarmonicMap/SixSphere/SelfNHRawNBV.lean) | `self_nh_raw_nbv` |
| [SelfNHRawNNB0](HarmonicMap/SixSphere/SelfNHRawNNB0.lean) | `self_nh_raw_nnb0` |
| [SelfNHRawNNB2](HarmonicMap/SixSphere/SelfNHRawNNB2.lean) | `self_nh_raw_nnb2` |
| [SelfNHRawNNB4](HarmonicMap/SixSphere/SelfNHRawNNB4.lean) | `self_nh_raw_nnb4` |
| [SelfNHRawNNV0](HarmonicMap/SixSphere/SelfNHRawNNV0.lean) | `self_nh_raw_nnv0` |
| [SelfNHRawNNV2](HarmonicMap/SixSphere/SelfNHRawNNV2.lean) | `self_nh_raw_nnv2` |
| [SelfNHRawNNV4](HarmonicMap/SixSphere/SelfNHRawNNV4.lean) | `self_nh_raw_nnv4` |
| [SelfNHRawNYB0](HarmonicMap/SixSphere/SelfNHRawNYB0.lean) | `self_nh_raw_nyb0` |
| [SelfNHRawNYB2](HarmonicMap/SixSphere/SelfNHRawNYB2.lean) | `self_nh_raw_nyb2` |
| [SelfNHRawNYB4](HarmonicMap/SixSphere/SelfNHRawNYB4.lean) | `self_nh_raw_nyb4` |
| [SelfNHRawNYV0](HarmonicMap/SixSphere/SelfNHRawNYV0.lean) | `self_nh_raw_nyv0` |
| [SelfNHRawNYV2](HarmonicMap/SixSphere/SelfNHRawNYV2.lean) | `self_nh_raw_nyv2` |
| [SelfNHRawNYV4](HarmonicMap/SixSphere/SelfNHRawNYV4.lean) | `self_nh_raw_nyv4` |
| [SelfNHRawRAB0](HarmonicMap/SixSphere/SelfNHRawRAB0.lean) | `self_nh_raw_rab0` |
| [SelfNHRawRAB2](HarmonicMap/SixSphere/SelfNHRawRAB2.lean) | `self_nh_raw_rab2` |
| [SelfNHRawRAB4](HarmonicMap/SixSphere/SelfNHRawRAB4.lean) | `self_nh_raw_rab4` |
| [SelfNHRawRAV0](HarmonicMap/SixSphere/SelfNHRawRAV0.lean) | `self_nh_raw_rav0` |
| [SelfNHRawRAV2](HarmonicMap/SixSphere/SelfNHRawRAV2.lean) | `self_nh_raw_rav2` |
| [SelfNHRawRAV4](HarmonicMap/SixSphere/SelfNHRawRAV4.lean) | `self_nh_raw_rav4` |
| [SelfNHRawRBB](HarmonicMap/SixSphere/SelfNHRawRBB.lean) | `self_nh_raw_rbb` |
| [SelfNHRawRBV](HarmonicMap/SixSphere/SelfNHRawRBV.lean) | `self_nh_raw_rbv` |
| [SelfNHRawRNB0](HarmonicMap/SixSphere/SelfNHRawRNB0.lean) | `self_nh_raw_rnb0` |
| [SelfNHRawRNB2](HarmonicMap/SixSphere/SelfNHRawRNB2.lean) | `self_nh_raw_rnb2` |
| [SelfNHRawRNB4](HarmonicMap/SixSphere/SelfNHRawRNB4.lean) | `self_nh_raw_rnb4` |
| [SelfNHRawRNV0](HarmonicMap/SixSphere/SelfNHRawRNV0.lean) | `self_nh_raw_rnv0` |
| [SelfNHRawRNV2](HarmonicMap/SixSphere/SelfNHRawRNV2.lean) | `self_nh_raw_rnv2` |
| [SelfNHRawRNV4](HarmonicMap/SixSphere/SelfNHRawRNV4.lean) | `self_nh_raw_rnv4` |
| [SelfNHRawRVV](HarmonicMap/SixSphere/SelfNHRawRVV.lean) | `self_nh_raw_rvv` |
| [SelfNHRawRYB0](HarmonicMap/SixSphere/SelfNHRawRYB0.lean) | `self_nh_raw_ryb0` |
| [SelfNHRawRYB2](HarmonicMap/SixSphere/SelfNHRawRYB2.lean) | `self_nh_raw_ryb2` |
| [SelfNHRawRYB4](HarmonicMap/SixSphere/SelfNHRawRYB4.lean) | `self_nh_raw_ryb4` |
| [SelfNHRawRYV0](HarmonicMap/SixSphere/SelfNHRawRYV0.lean) | `self_nh_raw_ryv0` |
| [SelfNHRawRYV2](HarmonicMap/SixSphere/SelfNHRawRYV2.lean) | `self_nh_raw_ryv2` |
| [SelfNHRawRYV4](HarmonicMap/SixSphere/SelfNHRawRYV4.lean) | `self_nh_raw_ryv4` |
| [SelfNHSeven](HarmonicMap/SixSphere/SelfNHSeven.lean) | `self_nh_seven` |
| [SelfNHTail](HarmonicMap/SixSphere/SelfNHTail.lean) | `self_nh_tail`, `self_nh_shift` |
| [SelfNHTransfer](HarmonicMap/SixSphere/SelfNHTransfer.lean) | `self_nh_transfer` |
| [SelfNHTriangle](HarmonicMap/SixSphere/SelfNHTriangle.lean) | `self_nh_triangle` |
| [SelfNHZonal](HarmonicMap/SixSphere/SelfNHZonal.lean) | `self_nh_zonal` |
| [SelfNIEval](HarmonicMap/SixSphere/SelfNIEval.lean) | `self_ni_eval` |
| [SelfNILowMatrix](HarmonicMap/SixSphere/SelfNILowMatrix.lean) | `self_ni_low_matrix` |
| [SelfNILowTrace](HarmonicMap/SixSphere/SelfNILowTrace.lean) | `self_ni_low_trace` |
| [SelfNJHY](HarmonicMap/SixSphere/SelfNJHY.lean) | `self_nj_hyb`, `self_nj_hyv` |
| [SelfNJNN](HarmonicMap/SixSphere/SelfNJNN.lean) | `self_nj_nnb`, `self_nj_nnv` |
| [SelfNJNY](HarmonicMap/SixSphere/SelfNJNY.lean) | `self_nj_nyb`, `self_nj_nyv` |
| [SelfNJRA](HarmonicMap/SixSphere/SelfNJRA.lean) | `self_nj_rab`, `self_nj_rav` |
| [SelfNJRN](HarmonicMap/SixSphere/SelfNJRN.lean) | `self_nj_rnb`, `self_nj_rnv` |
| [SelfNJRY](HarmonicMap/SixSphere/SelfNJRY.lean) | `self_nj_ryb`, `self_nj_ryv` |
| [SelfNJWeights](HarmonicMap/SixSphere/SelfNJWeights.lean) | `self_nj_weights` |
| [SelfNKDual](HarmonicMap/SixSphere/SelfNKDual.lean) | `self_nk_dual` |
| [SelfNKHigh](HarmonicMap/SixSphere/SelfNKHigh.lean) | `self_nk_high` |
| [SelfNKInputs](HarmonicMap/SixSphere/SelfNKInputs.lean) | `self_nk_values`, `self_nk_flux` |
| [SelfNKLine](HarmonicMap/SixSphere/SelfNKLine.lean) | `self_nk_line` |
| [SelfNKMix](HarmonicMap/SixSphere/SelfNKMix.lean) | `self_nk_mix` |
| [SelfNKRaise](HarmonicMap/SixSphere/SelfNKRaise.lean) | `self_nk_raise` |
| [SelfNKSkew](HarmonicMap/SixSphere/SelfNKSkew.lean) | `self_nk_skew` |
| [SelfNKTangent](HarmonicMap/SixSphere/SelfNKTangent.lean) | `self_nk_tangent` |
| [SelfNLCongr](HarmonicMap/SixSphere/SelfNLCongr.lean) | `self_nl_congr` |
| [SelfNLJoin](HarmonicMap/SixSphere/SelfNLJoin.lean) | `self_nl_scale`, `self_nl_add`, `self_nl_mul` |
| [SelfNLLine](HarmonicMap/SixSphere/SelfNLLine.lean) | `self_nl_proj_line`, `self_nl_proj_scale`, `self_nl_tail_scale` |
| [SelfNMHYB](HarmonicMap/SixSphere/SelfNMHYB.lean) | `self_nm_hyb` |
| [SelfNMHYV](HarmonicMap/SixSphere/SelfNMHYV.lean) | `self_nm_hyv` |
| [SelfNMLow](HarmonicMap/SixSphere/SelfNMLow.lean) | `self_nm_hbb`, `self_nm_hbv`, `self_nm_hvv`, `self_nm_nbv`, `self_nm_rbb`, `self_nm_rbv`, `self_nm_rvv` |
| [SelfNMNNB](HarmonicMap/SixSphere/SelfNMNNB.lean) | `self_nm_nnb` |
| [SelfNMNNV](HarmonicMap/SixSphere/SelfNMNNV.lean) | `self_nm_nnv` |
| [SelfNMNYB](HarmonicMap/SixSphere/SelfNMNYB.lean) | `self_nm_nyb` |
| [SelfNMNYV](HarmonicMap/SixSphere/SelfNMNYV.lean) | `self_nm_nyv` |
| [SelfNMRAB](HarmonicMap/SixSphere/SelfNMRAB.lean) | `self_nm_rab` |
| [SelfNMRAV](HarmonicMap/SixSphere/SelfNMRAV.lean) | `self_nm_rav` |
| [SelfNMRNB](HarmonicMap/SixSphere/SelfNMRNB.lean) | `self_nm_rnb` |
| [SelfNMRNV](HarmonicMap/SixSphere/SelfNMRNV.lean) | `self_nm_rnv` |
| [SelfNMRow](HarmonicMap/SixSphere/SelfNMRow.lean) | `self_nm_row` |
| [SelfNMRYB](HarmonicMap/SixSphere/SelfNMRYB.lean) | `self_nm_ryb` |
| [SelfNMRYV](HarmonicMap/SixSphere/SelfNMRYV.lean) | `self_nm_ryv` |
| [SelfNNClose](HarmonicMap/SixSphere/SelfNNClose.lean) | `self_nn_close` |
| [SelfNNDot](HarmonicMap/SixSphere/SelfNNDot.lean) | `self_nn_dot`, `self_nn_scale` |
| [SelfNNError](HarmonicMap/SixSphere/SelfNNError.lean) | `self_nn_error` |
| [SelfNNFive](HarmonicMap/SixSphere/SelfNNFive.lean) | `self_nn_five` |
| [SelfNNFiveDots](HarmonicMap/SixSphere/SelfNNFiveDots.lean) | `self_nn_five_dots` |
| [SelfNNSeven](HarmonicMap/SixSphere/SelfNNSeven.lean) | `self_nn_seven` |
| [SelfNNSevenClose](HarmonicMap/SixSphere/SelfNNSevenClose.lean) | `self_nn_seven_close` |
| [SelfNNSevenDots](HarmonicMap/SixSphere/SelfNNSevenDots.lean) | `self_nn_seven_dots` |
| [SelfNNThree](HarmonicMap/SixSphere/SelfNNThree.lean) | `self_nn_three` |
| [SelfNNThreeDots](HarmonicMap/SixSphere/SelfNNThreeDots.lean) | `self_nn_three_dots` |
| [SelfNOClose](HarmonicMap/SixSphere/SelfNOClose.lean) | `self_no_close` |
| [SelfNOFive](HarmonicMap/SixSphere/SelfNOFive.lean) | `self_no_five` |
| [SelfNOInputs](HarmonicMap/SixSphere/SelfNOInputs.lean) | `self_no_inputs` |
| [SelfNOPrice](HarmonicMap/SixSphere/SelfNOPrice.lean) | `self_no_price` |
| [SelfNormalization](HarmonicMap/SixSphere/SelfNormalization.lean) | `self_bounds_of_tests` |
| [SelfNOTail](HarmonicMap/SixSphere/SelfNOTail.lean) | `self_no_tail` |
| [SelfNPParts](HarmonicMap/SixSphere/SelfNPParts.lean) | `self_np_add`, `self_np_block`, `self_np_low` |
| [SelfNPPoint](HarmonicMap/SixSphere/SelfNPPoint.lean) | `self_np_point` |
| [SelfNPProj](HarmonicMap/SixSphere/SelfNPProj.lean) | `self_np_proj` |
| [SelfNPTrace](HarmonicMap/SixSphere/SelfNPTrace.lean) | `self_np_trace` |
| [SelfNQFiveAJ](HarmonicMap/SixSphere/SelfNQFiveAJ.lean) | `self_nq_five_aj` |
| [SelfNQFiveBK](HarmonicMap/SixSphere/SelfNQFiveBK.lean) | `self_nq_five_bk` |
| [SelfNQFiveDK](HarmonicMap/SixSphere/SelfNQFiveDK.lean) | `self_nq_five_dk` |
| [SelfNQFiveNU](HarmonicMap/SixSphere/SelfNQFiveNU.lean) | `self_nq_five_nu` |
| [SelfNQFiveNV](HarmonicMap/SixSphere/SelfNQFiveNV.lean) | `self_nq_five_nv` |
| [SelfNQFiveRU](HarmonicMap/SixSphere/SelfNQFiveRU.lean) | `self_nq_five_ru` |
| [SelfNQFiveRV](HarmonicMap/SixSphere/SelfNQFiveRV.lean) | `self_nq_five_rv` |
| [SelfNQScale](HarmonicMap/SixSphere/SelfNQScale.lean) | `self_nq_sym_scale`, `self_nq_skew_scale`, `self_nq_dot` |
| [SelfNQSevenAJ](HarmonicMap/SixSphere/SelfNQSevenAJ.lean) | `self_nq_seven_aj` |
| [SelfNQSevenBK](HarmonicMap/SixSphere/SelfNQSevenBK.lean) | `self_nq_seven_bk` |
| [SelfNQSevenDK](HarmonicMap/SixSphere/SelfNQSevenDK.lean) | `self_nq_seven_dk` |
| [SelfNQSevenNU](HarmonicMap/SixSphere/SelfNQSevenNU.lean) | `self_nq_seven_nu` |
| [SelfNQSevenNV](HarmonicMap/SixSphere/SelfNQSevenNV.lean) | `self_nq_seven_nv` |
| [SelfNQSevenRU](HarmonicMap/SixSphere/SelfNQSevenRU.lean) | `self_nq_seven_ru` |
| [SelfNQSevenRV](HarmonicMap/SixSphere/SelfNQSevenRV.lean) | `self_nq_seven_rv` |
| [SelfNQThreeAJ](HarmonicMap/SixSphere/SelfNQThreeAJ.lean) | `self_nq_three_aj` |
| [SelfNQThreeBK](HarmonicMap/SixSphere/SelfNQThreeBK.lean) | `self_nq_three_bk` |
| [SelfNQThreeDK](HarmonicMap/SixSphere/SelfNQThreeDK.lean) | `self_nq_three_dk` |
| [SelfNQThreeNU](HarmonicMap/SixSphere/SelfNQThreeNU.lean) | `self_nq_three_nu` |
| [SelfNQThreeNV](HarmonicMap/SixSphere/SelfNQThreeNV.lean) | `self_nq_three_nv` |
| [SelfNQThreeRU](HarmonicMap/SixSphere/SelfNQThreeRU.lean) | `self_nq_three_ru` |
| [SelfNQThreeRV](HarmonicMap/SixSphere/SelfNQThreeRV.lean) | `self_nq_three_rv` |
| [SelfNRFive](HarmonicMap/SixSphere/SelfNRFive.lean) | `self_nr_five` |
| [SelfNRFiveInputs](HarmonicMap/SixSphere/SelfNRFiveInputs.lean) | `self_nr_five_inputs` |
| [SelfNRSeven](HarmonicMap/SixSphere/SelfNRSeven.lean) | `self_nr_seven` |
| [SelfNRSevenInputs](HarmonicMap/SixSphere/SelfNRSevenInputs.lean) | `self_nr_seven_inputs` |
| [SelfNRThree](HarmonicMap/SixSphere/SelfNRThree.lean) | `self_nr_three` |
| [SelfNRThreeInputs](HarmonicMap/SixSphere/SelfNRThreeInputs.lean) | `self_nr_three_inputs` |
| [SelfNSAbs](HarmonicMap/SixSphere/SelfNSAbs.lean) | `self_ns_abs` |
| [SelfNSSkew](HarmonicMap/SixSphere/SelfNSSkew.lean) | `self_ns_skew`, `self_ns_d` |
| [SelfNSSym](HarmonicMap/SixSphere/SelfNSSym.lean) | `self_ns_sym`, `self_ns_raise`, `self_ns_tangent` |
| [SelfNTBlock](HarmonicMap/SixSphere/SelfNTBlock.lean) | `self_nt_block` |
| [SelfNTGroup](HarmonicMap/SixSphere/SelfNTGroup.lean) | `self_nt_group_r`, `self_nt_group_n` |
| [SelfNTJoin](HarmonicMap/SixSphere/SelfNTJoin.lean) | `self_nt_mul`, `self_nt_add`, `self_nt_sub`, `self_nt_le` |
| [SelfNTPointN](HarmonicMap/SixSphere/SelfNTPointN.lean) | `self_nt_point_n` |
| [SelfNTPointR](HarmonicMap/SixSphere/SelfNTPointR.lean) | `self_nt_point_r` |
| [SelfNTUnits](HarmonicMap/SixSphere/SelfNTUnits.lean) | `self_nt_shape`, `self_nt_entry`, `self_nt_read`, `self_nt_sym`, `self_nt_skew` |
| [SelfNUAnglesN](HarmonicMap/SixSphere/SelfNUAnglesN.lean) | `self_nu_direct_n`, `self_nu_shift_n`, `self_nu_d` |
| [SelfNUAnglesR](HarmonicMap/SixSphere/SelfNUAnglesR.lean) | `self_nu_direct_r`, `self_nu_shift_r`, `self_nu_raise`, `self_nu_tangent` |
| [SelfNUClose](HarmonicMap/SixSphere/SelfNUClose.lean) | `self_nu_close` |
| [SelfNUFirst](HarmonicMap/SixSphere/SelfNUFirst.lean) | `self_nu_inner_r`, `self_nu_inner_n`, `self_nu_low` |
| [SelfNUFold](HarmonicMap/SixSphere/SelfNUFold.lean) | `self_nu_fold_r`, `self_nu_fold_n` |
| [SelfNUHigher](HarmonicMap/SixSphere/SelfNUHigher.lean) | `self_nu_higher` |
| [SelfNUJK](HarmonicMap/SixSphere/SelfNUJK.lean) | `self_nu_cost_a`, `self_nu_cost_b`, `self_nu_cost_d` |
| [SelfNUMode](HarmonicMap/SixSphere/SelfNUMode.lean) | `self_nu_mode` |
| [SelfNUNorm](HarmonicMap/SixSphere/SelfNUNorm.lean) | `self_nu_add`, `self_nu_sub`, `self_nu_scale`, `self_nu_block` |
| [SelfNUQuartic](HarmonicMap/SixSphere/SelfNUQuartic.lean) | `self_nu_quartic` |
| [SelfNUSeven](HarmonicMap/SixSphere/SelfNUSeven.lean) | `self_nu_seven` |
| [SelfNUY](HarmonicMap/SixSphere/SelfNUY.lean) | `self_nu_y_r`, `self_nu_y_n` |
| [SelfNVOrthogonal](HarmonicMap/SixSphere/SelfNVOrthogonal.lean) | `self_nv_orthogonal`, `self_nv_skew_sq`, `self_nv_pure` |
| [SelfNVTails](HarmonicMap/SixSphere/SelfNVTails.lean) | `self_nv_tails` |
| [SelfNVYoung](HarmonicMap/SixSphere/SelfNVYoung.lean) | `self_nv_young`, `self_nv_young_cost` |
| [SelfNWEntryN](HarmonicMap/SixSphere/SelfNWEntryN.lean) | `self_nw_entry_n` |
| [SelfNWEntryR](HarmonicMap/SixSphere/SelfNWEntryR.lean) | `self_nw_entry_r` |
| [SelfNWFive](HarmonicMap/SixSphere/SelfNWFive.lean) | `self_nw_five` |
| [SelfNWMatrix](HarmonicMap/SixSphere/SelfNWMatrix.lean) | `self_nw_matrix` |
| [SelfNWPack](HarmonicMap/SixSphere/SelfNWPack.lean) | `self_nw_pack` |
| [SelfNWProjN](HarmonicMap/SixSphere/SelfNWProjN.lean) | `self_nw_proj_n` |
| [SelfNWProjR](HarmonicMap/SixSphere/SelfNWProjR.lean) | `self_nw_proj_r` |
| [SelfNWSeven](HarmonicMap/SixSphere/SelfNWSeven.lean) | `self_nw_seven` |
| [SelfNWThree](HarmonicMap/SixSphere/SelfNWThree.lean) | `self_nw_three` |
| [SelfOCAdjoint](HarmonicMap/SixSphere/SelfOCAdjoint.lean) | `self_oc_adjoint`, `self_oc_vector`, `self_oc_coordinate` |
| [SelfOCAllocation](HarmonicMap/SixSphere/SelfOCAllocation.lean) | `self_oc_allocation`, `self_oc_allocation_cubic` |
| [SelfOCAngular](HarmonicMap/SixSphere/SelfOCAngular.lean) | `self_oc_multiplier`, `self_oc_angular` |
| [SelfOCArguments](HarmonicMap/SixSphere/SelfOCArguments.lean) | `self_oc_arguments` |
| [SelfOCBlock](HarmonicMap/SixSphere/SelfOCBlock.lean) | `self_oc_block` |
| [SelfOCBound](HarmonicMap/SixSphere/SelfOCBound.lean) | `self_oc_bound` |
| [SelfOCCentered](HarmonicMap/SixSphere/SelfOCCentered.lean) | `self_oc_centered` |
| [SelfOCComplement](HarmonicMap/SixSphere/SelfOCComplement.lean) | `self_oc_complement` |
| [SelfOCDerivative](HarmonicMap/SixSphere/SelfOCDerivative.lean) | `self_oc_derivative` |
| [SelfOCDirections](HarmonicMap/SixSphere/SelfOCDirections.lean) | `self_oc_directions` |
| [SelfOCEntries](HarmonicMap/SixSphere/SelfOCEntries.lean) | `self_oc_entries` |
| [SelfOCEvenB](HarmonicMap/SixSphere/SelfOCEvenB.lean) | `self_oc_even_b` |
| [SelfOCEvenV](HarmonicMap/SixSphere/SelfOCEvenV.lean) | `self_oc_even_v` |
| [SelfOCFactors](HarmonicMap/SixSphere/SelfOCFactors.lean) | `self_oc_factors` |
| [SelfOCField](HarmonicMap/SixSphere/SelfOCField.lean) | `self_oc_field` |
| [SelfOCFiveContinuous](HarmonicMap/SixSphere/SelfOCFiveContinuous.lean) | `self_oc_five_continuous` |
| [SelfOCFiveCorrection](HarmonicMap/SixSphere/SelfOCFiveCorrection.lean) | `self_oc_five_correction` |
| [SelfOCFiveCost](HarmonicMap/SixSphere/SelfOCFiveCost.lean) | `self_oc_five_cost` |
| [SelfOCFiveFormHeight](HarmonicMap/SixSphere/SelfOCFiveFormHeight.lean) | `self_oc_five_form_height` |
| [SelfOCFiveFrame](HarmonicMap/SixSphere/SelfOCFiveFrame.lean) | `self_oc_five_frame` |
| [SelfOCFiveIntegral](HarmonicMap/SixSphere/SelfOCFiveIntegral.lean) | `self_oc_five_integral` |
| [SelfOCFiveLinear](HarmonicMap/SixSphere/SelfOCFiveLinear.lean) | `self_oc_five_linear` |
| [SelfOCFiveLink](HarmonicMap/SixSphere/SelfOCFiveLink.lean) | `self_oc_five_link` |
| [SelfOCFiveMean](HarmonicMap/SixSphere/SelfOCFiveMean.lean) | `self_oc_five_mean` |
| [SelfOCFiveMode](HarmonicMap/SixSphere/SelfOCFiveMode.lean) | `self_oc_five_mode` |
| [SelfOCFiveOperator](HarmonicMap/SixSphere/SelfOCFiveOperator.lean) | `self_oc_five_inner`, `self_oc_five_symm`, `self_oc_five_skew` |
| [SelfOCFivePay](HarmonicMap/SixSphere/SelfOCFivePay.lean) | `self_oc_five_pay` |
| [SelfOCFivePoint](HarmonicMap/SixSphere/SelfOCFivePoint.lean) | `self_oc_five_point` |
| [SelfOCFivePrices](HarmonicMap/SixSphere/SelfOCFivePrices.lean) | `self_oc_five_integrate`, `self_oc_five_prices` |
| [SelfOCFiveRaw](HarmonicMap/SixSphere/SelfOCFiveRaw.lean) | `self_oc_five_raw` |
| [SelfOCFiveRight](HarmonicMap/SixSphere/SelfOCFiveRight.lean) | `self_oc_five_right` |
| [SelfOCFiveRow](HarmonicMap/SixSphere/SelfOCFiveRow.lean) | `self_oc_five_row`, `self_oc_five_rows` |
| [SelfOCFiveTrace](HarmonicMap/SixSphere/SelfOCFiveTrace.lean) | `self_oc_five_trace` |
| [SelfOCFour](HarmonicMap/SixSphere/SelfOCFour.lean) | `self_oc_four` |
| [SelfOCFourIdentity](HarmonicMap/SixSphere/SelfOCFourIdentity.lean) | `self_oc_four_identity` |
| [SelfOCFourLink](HarmonicMap/SixSphere/SelfOCFourLink.lean) | `self_oc_four_link` |
| [SelfOCFourMass](HarmonicMap/SixSphere/SelfOCFourMass.lean) | `self_oc_four_mass`, `self_oc_four_shift` |
| [SelfOCFourModes](HarmonicMap/SixSphere/SelfOCFourModes.lean) | `self_oc_four_modes` |
| [SelfOCFourSplit](HarmonicMap/SixSphere/SelfOCFourSplit.lean) | `self_oc_four_split` |
| [SelfOCFourTrace](HarmonicMap/SixSphere/SelfOCFourTrace.lean) | `self_oc_four_trace` |
| [SelfOCFrobenius](HarmonicMap/SixSphere/SelfOCFrobenius.lean) | `self_oc_frobenius` |
| [SelfOCGap](HarmonicMap/SixSphere/SelfOCGap.lean) | `self_oc_gap` |
| [SelfOCGround](HarmonicMap/SixSphere/SelfOCGround.lean) | `self_oc_ground` |
| [SelfOCHeight](HarmonicMap/SixSphere/SelfOCHeight.lean) | `self_oc_inverse`, `self_oc_density`, `self_oc_height` |
| [SelfOCInner](HarmonicMap/SixSphere/SelfOCInner.lean) | `self_oc_inner`, `self_oc_test`, `self_oc_zero_mean` |
| [SelfOCInteraction](HarmonicMap/SixSphere/SelfOCInteraction.lean) | `self_oc_interaction` |
| [SelfOCIsometry](HarmonicMap/SixSphere/SelfOCIsometry.lean) | `self_oc_isometry` |
| [SelfOCLeft](HarmonicMap/SixSphere/SelfOCLeft.lean) | `self_oc_left` |
| [SelfOCLink](HarmonicMap/SixSphere/SelfOCLink.lean) | `self_oc_link` |
| [SelfOCLowering](HarmonicMap/SixSphere/SelfOCLowering.lean) | `self_oc_lowering` |
| [SelfOCMatrix](HarmonicMap/SixSphere/SelfOCMatrix.lean) | `self_oc_matrix` |
| [SelfOCOdd](HarmonicMap/SixSphere/SelfOCOdd.lean) | `self_oc_odd` |
| [SelfOCOddB](HarmonicMap/SixSphere/SelfOCOddB.lean) | `self_oc_odd_b` |
| [SelfOCOddV](HarmonicMap/SixSphere/SelfOCOddV.lean) | `self_oc_odd_v` |
| [SelfOCOnePair](HarmonicMap/SixSphere/SelfOCOnePair.lean) | `self_oc_one_pair` |
| [SelfOCOrthogonal](HarmonicMap/SixSphere/SelfOCOrthogonal.lean) | `self_oc_orthogonal` |
| [SelfOCPayment](HarmonicMap/SixSphere/SelfOCPayment.lean) | `self_oc_payment` |
| [SelfOCPrice](HarmonicMap/SixSphere/SelfOCPrice.lean) | `self_oc_price` |
| [SelfOCProjection](HarmonicMap/SixSphere/SelfOCProjection.lean) | `self_oc_projection` |
| [SelfOCRow](HarmonicMap/SixSphere/SelfOCRow.lean) | `self_oc_row` |
| [SelfOCScalar](HarmonicMap/SixSphere/SelfOCScalar.lean) | `self_oc_scalar_multiplier`, `self_oc_scalar` |
| [SelfOCSharp](HarmonicMap/SixSphere/SelfOCSharp.lean) | `self_oc_one`, `self_oc_zero` |
| [SelfOCSplit](HarmonicMap/SixSphere/SelfOCSplit.lean) | `self_oc_split` |
| [SelfOCSum](HarmonicMap/SixSphere/SelfOCSum.lean) | `self_oc_sum` |
| [SelfOCTheta](HarmonicMap/SixSphere/SelfOCTheta.lean) | `self_oc_theta`, `self_oc_theta_operator`, `self_oc_theta_bound` |
| [SelfOCThetaMap](HarmonicMap/SixSphere/SelfOCThetaMap.lean) | `self_oc_theta_map` |
| [SelfOCThree](HarmonicMap/SixSphere/SelfOCThree.lean) | `self_oc_three` |
| [SelfOCThreeArguments](HarmonicMap/SixSphere/SelfOCThreeArguments.lean) | `self_oc_three_arguments` |
| [SelfOCThreeB](HarmonicMap/SixSphere/SelfOCThreeB.lean) | `self_oc_three_b` |
| [SelfOCThreeBlock](HarmonicMap/SixSphere/SelfOCThreeBlock.lean) | `self_oc_three_block` |
| [SelfOCThreeBound](HarmonicMap/SixSphere/SelfOCThreeBound.lean) | `self_oc_three_bound` |
| [SelfOCThreeDirections](HarmonicMap/SixSphere/SelfOCThreeDirections.lean) | `self_oc_three_directions` |
| [SelfOCThreeEntries](HarmonicMap/SixSphere/SelfOCThreeEntries.lean) | `self_oc_three_entries` |
| [SelfOCThreeFrobenius](HarmonicMap/SixSphere/SelfOCThreeFrobenius.lean) | `self_oc_three_frobenius` |
| [SelfOCThreeIntegral](HarmonicMap/SixSphere/SelfOCThreeIntegral.lean) | `self_oc_three_integral` |
| [SelfOCThreeLeft](HarmonicMap/SixSphere/SelfOCThreeLeft.lean) | `self_oc_three_left` |
| [SelfOCThreeLink](HarmonicMap/SixSphere/SelfOCThreeLink.lean) | `self_oc_three_link` |
| [SelfOCThreeMass](HarmonicMap/SixSphere/SelfOCThreeMass.lean) | `self_oc_three_mass` |
| [SelfOCThreeMatrix](HarmonicMap/SixSphere/SelfOCThreeMatrix.lean) | `self_oc_three_matrix` |
| [SelfOCThreePayment](HarmonicMap/SixSphere/SelfOCThreePayment.lean) | `self_oc_three_payment` |
| [SelfOCThreePrice](HarmonicMap/SixSphere/SelfOCThreePrice.lean) | `self_oc_three_price`, `self_oc_three_caps` |
| [SelfOCThreeScalar](HarmonicMap/SixSphere/SelfOCThreeScalar.lean) | `self_oc_three_column`, `self_oc_three_scalar` |
| [SelfOCThreeUnit](HarmonicMap/SixSphere/SelfOCThreeUnit.lean) | `self_oc_three_unit` |
| [SelfOCThreeV](HarmonicMap/SixSphere/SelfOCThreeV.lean) | `self_oc_three_v` |
| [SelfOCThreeWeights](HarmonicMap/SixSphere/SelfOCThreeWeights.lean) | `self_oc_three_weights` |
| [SelfOCTwoLink](HarmonicMap/SixSphere/SelfOCTwoLink.lean) | `self_oc_two_link` |
| [SelfOCVariance](HarmonicMap/SixSphere/SelfOCVariance.lean) | `self_oc_moments`, `self_oc_variance` |
| [SelfOCWeighted](HarmonicMap/SixSphere/SelfOCWeighted.lean) | `self_oc_weighted` |
| [SelfOCWeights](HarmonicMap/SixSphere/SelfOCWeights.lean) | `self_oc_weights` |
| [SelfOCYoung](HarmonicMap/SixSphere/SelfOCYoung.lean) | `self_oc_young` |
| [SelfOddAdd](HarmonicMap/SixSphere/SelfOddAdd.lean) | `self_odd_add` |
| [SelfOddAngular](HarmonicMap/SixSphere/SelfOddAngular.lean) | `self_odd_angular` |
| [SelfOddAngularCutoff](HarmonicMap/SixSphere/SelfOddAngularCutoff.lean) | `self_odd_angular_cutoff` |
| [SelfOddAngularMass](HarmonicMap/SixSphere/SelfOddAngularMass.lean) | `self_odd_angular_mass` |
| [SelfOddAngularPair](HarmonicMap/SixSphere/SelfOddAngularPair.lean) | `self_odd_angular_pair` |
| [SelfOddAngularPrice](HarmonicMap/SixSphere/SelfOddAngularPrice.lean) | `self_odd_angular_norm`, `self_odd_angular_price` |
| [SelfOddAngularRows](HarmonicMap/SixSphere/SelfOddAngularRows.lean) | `self_odd_angular_rows` |
| [SelfOddApplied](HarmonicMap/SixSphere/SelfOddApplied.lean) | `self_odd_applied` |
| [SelfOddBand](HarmonicMap/SixSphere/SelfOddBand.lean) | `self_odd_band`, `self_odd_weight` |
| [SelfOddBlock](HarmonicMap/SixSphere/SelfOddBlock.lean) | `self_odd_weights`, `self_odd_block` |
| [SelfOddBlocks](HarmonicMap/SixSphere/SelfOddBlocks.lean) | `self_odd_blocks`, `self_odd_mem` |
| [SelfOddContract](HarmonicMap/SixSphere/SelfOddContract.lean) | `self_odd_contract` |
| [SelfOddConvex](HarmonicMap/SixSphere/SelfOddConvex.lean) | `self_odd_convex` |
| [SelfOddCosts](HarmonicMap/SixSphere/SelfOddCosts.lean) | `self_odd_mixed`, `self_odd_costs` |
| [SelfOddCross](HarmonicMap/SixSphere/SelfOddCross.lean) | `self_odd_cross` |
| [SelfOddCubicBasis](HarmonicMap/SixSphere/SelfOddCubicBasis.lean) | `self_odd_cubic_basis` |
| [SelfOddCubicMoment](HarmonicMap/SixSphere/SelfOddCubicMoment.lean) | `self_odd_cubic_moment` |
| [SelfOddEnergy](HarmonicMap/SixSphere/SelfOddEnergy.lean) | `self_odd_energy`, `self_odd_compare` |
| [SelfOddEvenBlock](HarmonicMap/SixSphere/SelfOddEvenBlock.lean) | `self_odd_even_block` |
| [SelfOddEvenCross](HarmonicMap/SixSphere/SelfOddEvenCross.lean) | `self_odd_even_cross` |
| [SelfOddEvenMatrix](HarmonicMap/SixSphere/SelfOddEvenMatrix.lean) | `self_odd_even_matrix` |
| [SelfOddEvenScalar](HarmonicMap/SixSphere/SelfOddEvenScalar.lean) | `self_odd_even_scalar` |
| [SelfOddFactors](HarmonicMap/SixSphere/SelfOddFactors.lean) | `self_odd_factors`, `self_odd_profile_moments`, `self_odd_overlaps` |
| [SelfOddFlip](HarmonicMap/SixSphere/SelfOddFlip.lean) | `self_odd_flip`, `self_odd_raise`, `self_odd_shift` |
| [SelfOddFull](HarmonicMap/SixSphere/SelfOddFull.lean) | `self_odd_separate`, `self_odd_full` |
| [SelfOddHead](HarmonicMap/SixSphere/SelfOddHead.lean) | `self_odd_diagonal`, `self_odd_head` |
| [SelfOddInsert](HarmonicMap/SixSphere/SelfOddInsert.lean) | `self_odd_insert` |
| [SelfOddInsertCross](HarmonicMap/SixSphere/SelfOddInsertCross.lean) | `self_odd_insert_cross` |
| [SelfOddLimit](HarmonicMap/SixSphere/SelfOddLimit.lean) | `self_odd_limit` |
| [SelfOddLower](HarmonicMap/SixSphere/SelfOddLower.lean) | `self_odd_lower` |
| [SelfOddMatched](HarmonicMap/SixSphere/SelfOddMatched.lean) | `self_odd_matched` |
| [SelfOddMatrix](HarmonicMap/SixSphere/SelfOddMatrix.lean) | `self_odd_matrix_data`, `self_odd_matrix` |
| [SelfOddPair](HarmonicMap/SixSphere/SelfOddPair.lean) | `self_odd_pair_sq`, `self_odd_young`, `self_odd_charge` |
| [SelfOddPrice](HarmonicMap/SixSphere/SelfOddPrice.lean) | `self_odd_price_sum` |
| [SelfOddProfiles](HarmonicMap/SixSphere/SelfOddProfiles.lean) | `self_odd_profiles` |
| [SelfOddProject](HarmonicMap/SixSphere/SelfOddProject.lean) | `self_odd_project` |
| [SelfOddRaised](HarmonicMap/SixSphere/SelfOddRaised.lean) | `self_odd_raised` |
| [SelfOddRaisedCutoff](HarmonicMap/SixSphere/SelfOddRaisedCutoff.lean) | `self_odd_raised_cutoff` |
| [SelfOddRates](HarmonicMap/SixSphere/SelfOddRates.lean) | `self_odd_rates`, `self_odd_price` |
| [SelfOddReflection](HarmonicMap/SixSphere/SelfOddReflection.lean) | `self_odd_reflection` |
| [SelfOddScalar](HarmonicMap/SixSphere/SelfOddScalar.lean) | `self_odd_scalar_data`, `self_odd_scalar` |
| [SelfOddSeries](HarmonicMap/SixSphere/SelfOddSeries.lean) | `self_odd_series` |
| [SelfOddSkew](HarmonicMap/SixSphere/SelfOddSkew.lean) | `self_odd_skew_sq` |
| [SelfOddSkewSum](HarmonicMap/SixSphere/SelfOddSkewSum.lean) | `self_odd_sum`, `self_odd_skew_sum` |
| [SelfOddSlice](HarmonicMap/SixSphere/SelfOddSlice.lean) | `self_odd_symmetry`, `self_odd_slice` |
| [SelfOddSource](HarmonicMap/SixSphere/SelfOddSource.lean) | `self_odd_source`, `self_odd_source_zero` |
| [SelfOddSplitParity](HarmonicMap/SixSphere/SelfOddSplitParity.lean) | `self_odd_split_parity` |
| [SelfOddSplitTarget](HarmonicMap/SixSphere/SelfOddSplitTarget.lean) | `self_odd_split_target` |
| [SelfOddStrongBasis](HarmonicMap/SixSphere/SelfOddStrongBasis.lean) | `self_odd_strong_basis` |
| [SelfOddStrongComplete](HarmonicMap/SixSphere/SelfOddStrongComplete.lean) | `self_odd_strong_complete` |
| [SelfOddStrongData](HarmonicMap/SixSphere/SelfOddStrongData.lean) | `self_odd_strong_data` |
| [SelfOddStrongDiagonal](HarmonicMap/SixSphere/SelfOddStrongDiagonal.lean) | `self_odd_strong_diagonal` |
| [SelfOddStrongField](HarmonicMap/SixSphere/SelfOddStrongField.lean) | `self_odd_strong_field` |
| [SelfOddStrongFull](HarmonicMap/SixSphere/SelfOddStrongFull.lean) | `self_odd_strong_full` |
| [SelfOddStrongLimit](HarmonicMap/SixSphere/SelfOddStrongLimit.lean) | `self_odd_strong_limit` |
| [SelfOddStrongOrthogonal](HarmonicMap/SixSphere/SelfOddStrongOrthogonal.lean) | `self_odd_strong_orthogonal` |
| [SelfOddStrongPair](HarmonicMap/SixSphere/SelfOddStrongPair.lean) | `self_odd_strong_pair` |
| [SelfOddStrongPrice](HarmonicMap/SixSphere/SelfOddStrongPrice.lean) | `self_odd_strong_price` |
| [SelfOddStrongRaise](HarmonicMap/SixSphere/SelfOddStrongRaise.lean) | `self_odd_strong_raise` |
| [SelfOddStrongScalar](HarmonicMap/SixSphere/SelfOddStrongScalar.lean) | `self_odd_strong_scalar` |
| [SelfOddStrongShift](HarmonicMap/SixSphere/SelfOddStrongShift.lean) | `self_odd_strong_shift` |
| [SelfOddStrongSource](HarmonicMap/SixSphere/SelfOddStrongSource.lean) | `self_odd_strong_source` |
| [SelfOddStrongSums](HarmonicMap/SixSphere/SelfOddStrongSums.lean) | `self_odd_strong_sums` |
| [SelfOddStrongTail](HarmonicMap/SixSphere/SelfOddStrongTail.lean) | `self_odd_strong_tail` |
| [SelfOddStrongYoung](HarmonicMap/SixSphere/SelfOddStrongYoung.lean) | `self_odd_strong_young` |
| [SelfOddStrongZero](HarmonicMap/SixSphere/SelfOddStrongZero.lean) | `self_odd_strong_zero` |
| [SelfOddSum](HarmonicMap/SixSphere/SelfOddSum.lean) | `self_odd_sum_le`, `self_spectral_even_le_reserve`, `self_spectral_even_le` |
| [SelfOddSymTrace](HarmonicMap/SixSphere/SelfOddSymTrace.lean) | `self_odd_sym_trace` |
| [SelfOddTail](HarmonicMap/SixSphere/SelfOddTail.lean) | `self_odd_xi`, `self_odd_skew`, `self_odd_tail`, `self_odd_seven` |
| [SelfOddTensor](HarmonicMap/SixSphere/SelfOddTensor.lean) | `self_odd_tensor` |
| [SelfOddTest](HarmonicMap/SixSphere/SelfOddTest.lean) | `self_odd_test` |
| [SelfOddThreeB](HarmonicMap/SixSphere/SelfOddThreeB.lean) | `self_odd_three_b` |
| [SelfOddTrace](HarmonicMap/SixSphere/SelfOddTrace.lean) | `self_odd_trace` |
| [SelfOddTriple](HarmonicMap/SixSphere/SelfOddTriple.lean) | `self_odd_linear_zero`, `self_odd_triple` |
| [SelfOddVanish](HarmonicMap/SixSphere/SelfOddVanish.lean) | `self_odd_vanish`, `self_odd_vanish_even` |
| [SelfOddWeakApplied](HarmonicMap/SixSphere/SelfOddWeakApplied.lean) | `self_odd_weak_applied` |
| [SelfOddWeakCost](HarmonicMap/SixSphere/SelfOddWeakCost.lean) | `self_odd_weak_cost` |
| [SelfOddWeakCubic](HarmonicMap/SixSphere/SelfOddWeakCubic.lean) | `self_odd_weak_odd`, `self_odd_weak_even` |
| [SelfOddWeakDiagonal](HarmonicMap/SixSphere/SelfOddWeakDiagonal.lean) | `self_odd_weak_diagonal` |
| [SelfOddWeakHead](HarmonicMap/SixSphere/SelfOddWeakHead.lean) | `self_odd_weak_head` |
| [SelfOddWeakLimit](HarmonicMap/SixSphere/SelfOddWeakLimit.lean) | `self_odd_weak_limit` |
| [SelfOddWeakLinear](HarmonicMap/SixSphere/SelfOddWeakLinear.lean) | `self_odd_weak_linear` |
| [SelfOddWeakPair](HarmonicMap/SixSphere/SelfOddWeakPair.lean) | `self_odd_weak_pair` |
| [SelfOddWeakTail](HarmonicMap/SixSphere/SelfOddWeakTail.lean) | `self_odd_weak_mass`, `self_odd_weak_tail` |
| [SelfOddWeakZonal](HarmonicMap/SixSphere/SelfOddWeakZonal.lean) | `self_odd_weak_zonal` |
| [SelfOddWedge](HarmonicMap/SixSphere/SelfOddWedge.lean) | `self_odd_reserve_eq` |
| [SelfOHAx](HarmonicMap/SixSphere/SelfOHAx.lean) | `self_oh_ax` |
| [SelfOHCentered](HarmonicMap/SixSphere/SelfOHCentered.lean) | `self_oh_centered` |
| [SelfOHCompare](HarmonicMap/SixSphere/SelfOHCompare.lean) | `self_oh_compare` |
| [SelfOHEighteen](HarmonicMap/SixSphere/SelfOHEighteen.lean) | `self_oh_eighteen` |
| [SelfOHExpand](HarmonicMap/SixSphere/SelfOHExpand.lean) | `self_oh_expand` |
| [SelfOHGap](HarmonicMap/SixSphere/SelfOHGap.lean) | `self_oh_gap` |
| [SelfOHHeight](HarmonicMap/SixSphere/SelfOHHeight.lean) | `self_oh_height` |
| [SelfOHIBP](HarmonicMap/SixSphere/SelfOHIBP.lean) | `self_oh_ibp` |
| [SelfOHMoments](HarmonicMap/SixSphere/SelfOHMoments.lean) | `self_oh_moments` |
| [SelfOHNull](HarmonicMap/SixSphere/SelfOHNull.lean) | `self_oh_null` |
| [SelfOHOne](HarmonicMap/SixSphere/SelfOHOne.lean) | `self_oh_one` |
| [SelfOHPoint](HarmonicMap/SixSphere/SelfOHPoint.lean) | `self_oh_point` |
| [SelfOHRelease](HarmonicMap/SixSphere/SelfOHRelease.lean) | `self_oh_release` |
| [SelfOHThree](HarmonicMap/SixSphere/SelfOHThree.lean) | `self_oh_three` |
| [SelfOHWeights](HarmonicMap/SixSphere/SelfOHWeights.lean) | `self_oh_weights` |
| [SelfOHZero](HarmonicMap/SixSphere/SelfOHZero.lean) | `self_oh_zero` |
| [SelfONPhi](HarmonicMap/SixSphere/SelfONPhi.lean) | `self_on_phi` |
| [SelfOSAngular](HarmonicMap/SixSphere/SelfOSAngular.lean) | `self_os_angular` |
| [SelfOSAverage](HarmonicMap/SixSphere/SelfOSAverage.lean) | `self_os_average` |
| [SelfOSBernstein](HarmonicMap/SixSphere/SelfOSBernstein.lean) | `self_on`, `self_os_lower` |
| [SelfOSBudget](HarmonicMap/SixSphere/SelfOSBudget.lean) | `self_os_budget` |
| [SelfOSCenter](HarmonicMap/SixSphere/SelfOSCenter.lean) | `self_os_center` |
| [SelfOSCenterPair](HarmonicMap/SixSphere/SelfOSCenterPair.lean) | `self_os_center_pair` |
| [SelfOSCharges](HarmonicMap/SixSphere/SelfOSCharges.lean) | `self_os_charges` |
| [SelfOSCoeff](HarmonicMap/SixSphere/SelfOSCoeff.lean) | `self_os_coeff` |
| [SelfOSCollect](HarmonicMap/SixSphere/SelfOSCollect.lean) | `self_os_collect` |
| [SelfOSColumn](HarmonicMap/SixSphere/SelfOSColumn.lean) | `self_os_column` |
| [SelfOSComplete](HarmonicMap/SixSphere/SelfOSComplete.lean) | `self_os_complete` |
| [SelfOSComponent](HarmonicMap/SixSphere/SelfOSComponent.lean) | `self_os_component` |
| [SelfOSCorrection](HarmonicMap/SixSphere/SelfOSCorrection.lean) | `self_os_correction` |
| [SelfOSCross](HarmonicMap/SixSphere/SelfOSCross.lean) | `self_os_cross` |
| [SelfOSDecompose](HarmonicMap/SixSphere/SelfOSDecompose.lean) | `self_os_decompose` |
| [SelfOSEntry](HarmonicMap/SixSphere/SelfOSEntry.lean) | `self_on_entry`, `self_os_entry` |
| [SelfOSExtra](HarmonicMap/SixSphere/SelfOSExtra.lean) | `self_os_extra` |
| [SelfOSExtraMatrix](HarmonicMap/SixSphere/SelfOSExtraMatrix.lean) | `self_os_extra_matrix` |
| [SelfOSFrame](HarmonicMap/SixSphere/SelfOSFrame.lean) | `self_os_frame` |
| [SelfOSGap](HarmonicMap/SixSphere/SelfOSGap.lean) | `self_os_gap` |
| [SelfOSGlobal](HarmonicMap/SixSphere/SelfOSGlobal.lean) | `self_os_global` |
| [SelfOSIBP](HarmonicMap/SixSphere/SelfOSIBP.lean) | `self_os_ibp` |
| [SelfOSInputs](HarmonicMap/SixSphere/SelfOSInputs.lean) | `self_os_inputs` |
| [SelfOSIntegral](HarmonicMap/SixSphere/SelfOSIntegral.lean) | `self_os_integral` |
| [SelfOSInteraction](HarmonicMap/SixSphere/SelfOSInteraction.lean) | `self_os_interaction` |
| [SelfOSLink](HarmonicMap/SixSphere/SelfOSLink.lean) | `self_os_link` |
| [SelfOSMatched](HarmonicMap/SixSphere/SelfOSMatched.lean) | `self_os_matched` |
| [SelfOSMatrix](HarmonicMap/SixSphere/SelfOSMatrix.lean) | `self_on_matrix`, `self_os_matrix` |
| [SelfOSMean](HarmonicMap/SixSphere/SelfOSMean.lean) | `self_os_mean` |
| [SelfOSMixed](HarmonicMap/SixSphere/SelfOSMixed.lean) | `self_os_mixed` |
| [SelfOSMoments](HarmonicMap/SixSphere/SelfOSMoments.lean) | `self_os_moments` |
| [SelfOSMove](HarmonicMap/SixSphere/SelfOSMove.lean) | `self_os_move` |
| [SelfOSOneMass](HarmonicMap/SixSphere/SelfOSOneMass.lean) | `self_os_one_mass` |
| [SelfOSPairIntegral](HarmonicMap/SixSphere/SelfOSPairIntegral.lean) | `self_os_pair_integral` |
| [SelfOSPairLink](HarmonicMap/SixSphere/SelfOSPairLink.lean) | `self_os_pair_link` |
| [SelfOSPairMass](HarmonicMap/SixSphere/SelfOSPairMass.lean) | `self_os_pair_mass` |
| [SelfOSPairTail](HarmonicMap/SixSphere/SelfOSPairTail.lean) | `self_os_pair_tail` |
| [SelfOSParseval](HarmonicMap/SixSphere/SelfOSParseval.lean) | `self_os_parseval` |
| [SelfOSPay](HarmonicMap/SixSphere/SelfOSPay.lean) | `self_os_pay` |
| [SelfOSPayments](HarmonicMap/SixSphere/SelfOSPayments.lean) | `self_os_pair_continuous`, `self_os_payments` |
| [SelfOSPoint](HarmonicMap/SixSphere/SelfOSPoint.lean) | `self_on_point`, `self_os_point` |
| [SelfOSPolar](HarmonicMap/SixSphere/SelfOSPolar.lean) | `self_os_polar` |
| [SelfOSPolarLink](HarmonicMap/SixSphere/SelfOSPolarLink.lean) | `self_os_polar_link` |
| [SelfOSPositive](HarmonicMap/SixSphere/SelfOSPositive.lean) | `self_os_positive` |
| [SelfOSProjection](HarmonicMap/SixSphere/SelfOSProjection.lean) | `self_os_projection` |
| [SelfOSRatio](HarmonicMap/SixSphere/SelfOSRatio.lean) | `self_os_ratio` |
| [SelfOSRecover](HarmonicMap/SixSphere/SelfOSRecover.lean) | `self_os_recover` |
| [SelfOSRecoverPoint](HarmonicMap/SixSphere/SelfOSRecoverPoint.lean) | `self_os_recover_point` |
| [SelfOSRecoverSum](HarmonicMap/SixSphere/SelfOSRecoverSum.lean) | `self_os_recover_sum` |
| [SelfOSRegular](HarmonicMap/SixSphere/SelfOSRegular.lean) | `self_os_regular` |
| [SelfOSRemainder](HarmonicMap/SixSphere/SelfOSRemainder.lean) | `self_os_remainder` |
| [SelfOSRows](HarmonicMap/SixSphere/SelfOSRows.lean) | `self_os_rows`, `self_on_rows` |
| [SelfOSShift](HarmonicMap/SixSphere/SelfOSShift.lean) | `self_os_leading`, `self_os_shift` |
| [SelfOSSplit](HarmonicMap/SixSphere/SelfOSSplit.lean) | `self_os_round`, `self_os_split` |
| [SelfOSSquare](HarmonicMap/SixSphere/SelfOSSquare.lean) | `self_os_square` |
| [SelfOSSymmetric](HarmonicMap/SixSphere/SelfOSSymmetric.lean) | `self_os_symmetric` |
| [SelfOSSymmetricMatrix](HarmonicMap/SixSphere/SelfOSSymmetricMatrix.lean) | `self_os_symmetric_matrix` |
| [SelfOSTwo](HarmonicMap/SixSphere/SelfOSTwo.lean) | `self_os_two` |
| [SelfOSTwoModes](HarmonicMap/SixSphere/SelfOSTwoModes.lean) | `self_os_two_modes` |
| [SelfOSTwoPoint](HarmonicMap/SixSphere/SelfOSTwoPoint.lean) | `self_os_two_point` |
| [SelfOSVectorBound](HarmonicMap/SixSphere/SelfOSVectorBound.lean) | `self_os_vector_bound` |
| [SelfOSVectorEntry](HarmonicMap/SixSphere/SelfOSVectorEntry.lean) | `self_os_vector_entry` |
| [SelfOSWeakTrace](HarmonicMap/SixSphere/SelfOSWeakTrace.lean) | `self_os_weak_trace`, `self_os_weak_term` |
| [SelfOSWeighted](HarmonicMap/SixSphere/SelfOSWeighted.lean) | `self_os_weighted` |
| [SelfOSWeights](HarmonicMap/SixSphere/SelfOSWeights.lean) | `self_on_z`, `self_os_u` |
| [SelfOSZero](HarmonicMap/SixSphere/SelfOSZero.lean) | `self_os_zero` |
| [SelfPairAlgebra](HarmonicMap/SixSphere/SelfPairAlgebra.lean) | `self_pair_add`, `self_pair_sub`, `self_pair_smul`, `self_pair_form`, `self_pair_skew`, `self_pair_shift_left`, `self_pair_shift_right` |
| [SelfPairContinuous](HarmonicMap/SixSphere/SelfPairContinuous.lean) | `self_pair_raw_continuous` |
| [SelfPairCurrent](HarmonicMap/SixSphere/SelfPairCurrent.lean) | `self_pair_current` |
| [SelfPairDerivative](HarmonicMap/SixSphere/SelfPairDerivative.lean) | `self_pair_continuous`, `self_pair_derivative` |
| [SelfPairDivergence](HarmonicMap/SixSphere/SelfPairDivergence.lean) | `self_pair_divergence` |
| [SelfPairHTTwo](HarmonicMap/SixSphere/SelfPairHTTwo.lean) | `self_pair_ht_two` |
| [SelfPairIntegral](HarmonicMap/SixSphere/SelfPairIntegral.lean) | `self_pair_ae`, `self_pair_integrable`, `self_pair_transfer`, `self_pair_mean` |
| [SelfPairLink](HarmonicMap/SixSphere/SelfPairLink.lean) | `self_pair_link` |
| [SelfPairProjection](HarmonicMap/SixSphere/SelfPairProjection.lean) | `self_pair_projection`, `self_ht_full_profile` |
| [SelfPairRawAngular](HarmonicMap/SixSphere/SelfPairRawAngular.lean) | `self_pair_raw_angular` |
| [SelfPairShift](HarmonicMap/SixSphere/SelfPairShift.lean) | `self_pair_left`, `self_pair_right`, `self_pair_average` |
| [SelfPairSmooth](HarmonicMap/SixSphere/SelfPairSmooth.lean) | `self_pair_smooth` |
| [SelfPairSum](HarmonicMap/SixSphere/SelfPairSum.lean) | `self_pair_sum`, `self_pair_average_mul` |
| [SelfPairSymmetric](HarmonicMap/SixSphere/SelfPairSymmetric.lean) | `self_pair_symmetric` |
| [SelfPairTrace](HarmonicMap/SixSphere/SelfPairTrace.lean) | `self_pair_traces` |
| [SelfParity](HarmonicMap/SixSphere/SelfParity.lean) | `harmonicProj_one_evenContraction_sub_mean` |
| [SelfPlainTrace](HarmonicMap/SixSphere/SelfPlainTrace.lean) | `self_plain_trace`, `self_plain_trace_eq` |
| [SelfPolarized](HarmonicMap/SixSphere/SelfPolarized.lean) | `polarized_raw_identities`, `polarized_raw_Ra`, `polarized_raw_Rb`, `polarized_mass_one`, `polarized_spectral_summable`, `polarized_spectral_identities`, `polarized_spectral_cubic`, `polarized_cubic_pair`, `polarized_cross_moment`, `polarized_stress`, `polarized_odd_estimate`, `self_six_axis_cubic` |
| [SelfProjection](HarmonicMap/SixSphere/SelfProjection.lean) | `self_quadratic_moment`, `self_quadratic_projection` |
| [SelfQuadraticMoment](HarmonicMap/SixSphere/SelfQuadraticMoment.lean) | `self_frame_moment_le`, `self_pair_le` |
| [SelfRadialCompare](HarmonicMap/SixSphere/SelfRadialCompare.lean) | `self_radial_compare` |
| [SelfRadialFive](HarmonicMap/SixSphere/SelfRadialFive.lean) | `self_radial_five` |
| [SelfRadialIntegral](HarmonicMap/SixSphere/SelfRadialIntegral.lean) | `self_radial_integral` |
| [SelfRadialMoment](HarmonicMap/SixSphere/SelfRadialMoment.lean) | `self_radial_norm`, `self_radial_moment` |
| [SelfRadialReference](HarmonicMap/SixSphere/SelfRadialReference.lean) | `self_radial_reference`, `self_radial_displacement` |
| [SelfRadius](HarmonicMap/SixSphere/SelfRadius.lean) | `self_radius_bounds`, `self_radius_variance` |
| [SelfREBounds](HarmonicMap/SixSphere/SelfREBounds.lean) | `self_re_bounds` |
| [SelfRECenter](HarmonicMap/SixSphere/SelfRECenter.lean) | `self_re_center`, `self_re_center_row` |
| [SelfReciprocal](HarmonicMap/SixSphere/SelfReciprocal.lean) | `self_reciprocal_bound` |
| [SelfReciprocalRows](HarmonicMap/SixSphere/SelfReciprocalRows.lean) | `self_reciprocal_rows` |
| [SelfRECubic](HarmonicMap/SixSphere/SelfRECubic.lean) | `self_re_cubic` |
| [SelfRECubicMoment](HarmonicMap/SixSphere/SelfRECubicMoment.lean) | `self_re_cubic_moment` |
| [SelfREDiagonal](HarmonicMap/SixSphere/SelfREDiagonal.lean) | `self_re_diagonal` |
| [SelfReduction](HarmonicMap/SixSphere/SelfReduction.lean) | `isometry_or_adjusted_comparison_self` |
| [SelfREEight](HarmonicMap/SixSphere/SelfREEight.lean) | `self_re_eight` |
| [SelfREEleven](HarmonicMap/SixSphere/SelfREEleven.lean) | `self_re_eleven` |
| [SelfREElevenCollect](HarmonicMap/SixSphere/SelfREElevenCollect.lean) | `self_re_eleven_collect` |
| [SelfREEpsilon](HarmonicMap/SixSphere/SelfREEpsilon.lean) | `self_re_epsilon` |
| [SelfREError](HarmonicMap/SixSphere/SelfREError.lean) | `self_re_n_bounds`, `self_re_error` |
| [SelfREEta](HarmonicMap/SixSphere/SelfREEta.lean) | `self_re_eta` |
| [SelfREFive](HarmonicMap/SixSphere/SelfREFive.lean) | `self_re_five` |
| [SelfREFour](HarmonicMap/SixSphere/SelfREFour.lean) | `self_re_four` |
| [SelfREFourteen](HarmonicMap/SixSphere/SelfREFourteen.lean) | `self_re_fourteen` |
| [SelfREFrame](HarmonicMap/SixSphere/SelfREFrame.lean) | `self_re_scale_p`, `self_re_frame` |
| [SelfREIntegral](HarmonicMap/SixSphere/SelfREIntegral.lean) | `self_re_integral` |
| [SelfRELambda](HarmonicMap/SixSphere/SelfRELambda.lean) | `self_re_lambda` |
| [SelfRELinear](HarmonicMap/SixSphere/SelfRELinear.lean) | `self_re_linear` |
| [SelfREMass](HarmonicMap/SixSphere/SelfREMass.lean) | `self_re_mass` |
| [SelfREMatched](HarmonicMap/SixSphere/SelfREMatched.lean) | `self_re_matched` |
| [SelfRENine](HarmonicMap/SixSphere/SelfRENine.lean) | `self_re_nine` |
| [SelfRENorm](HarmonicMap/SixSphere/SelfRENorm.lean) | `self_re_norm` |
| [SelfREOne](HarmonicMap/SixSphere/SelfREOne.lean) | `self_re_one` |
| [SelfREOperator](HarmonicMap/SixSphere/SelfREOperator.lean) | `self_re_operator` |
| [SelfREPairing](HarmonicMap/SixSphere/SelfREPairing.lean) | `self_re_field_diagonal`, `self_re_pairing` |
| [SelfREParity](HarmonicMap/SixSphere/SelfREParity.lean) | `self_re_parity` |
| [SelfREProduct](HarmonicMap/SixSphere/SelfREProduct.lean) | `self_re_epsilon_product` |
| [SelfREQDiag](HarmonicMap/SixSphere/SelfREQDiag.lean) | `self_re_q_diag` |
| [SelfREQTotal](HarmonicMap/SixSphere/SelfREQTotal.lean) | `self_re_q_total` |
| [SelfRERadius](HarmonicMap/SixSphere/SelfRERadius.lean) | `self_re_radius` |
| [SelfRERho](HarmonicMap/SixSphere/SelfRERho.lean) | `self_re_rho`, `self_re_t` |
| [SelfRERow](HarmonicMap/SixSphere/SelfRERow.lean) | `self_re_row` |
| [SelfRESeries](HarmonicMap/SixSphere/SelfRESeries.lean) | `self_re_series` |
| [SelfReserve](HarmonicMap/SixSphere/SelfReserve.lean) | `self_reserve_le`, `self_projection_reserve` |
| [SelfRESeven](HarmonicMap/SixSphere/SelfRESeven.lean) | `self_re_seven` |
| [SelfRESevenMatched](HarmonicMap/SixSphere/SelfRESevenMatched.lean) | `self_re_seven_matched` |
| [SelfRESix](HarmonicMap/SixSphere/SelfRESix.lean) | `self_re_six` |
| [SelfRESpread](HarmonicMap/SixSphere/SelfRESpread.lean) | `self_re_spread` |
| [SelfRESpreadCenter](HarmonicMap/SixSphere/SelfRESpreadCenter.lean) | `self_re_spread_center` |
| [SelfREStrong](HarmonicMap/SixSphere/SelfREStrong.lean) | `self_re_strong` |
| [SelfRETen](HarmonicMap/SixSphere/SelfRETen.lean) | `self_re_ten` |
| [SelfREThird](HarmonicMap/SixSphere/SelfREThird.lean) | `self_re_third` |
| [SelfREThirteen](HarmonicMap/SixSphere/SelfREThirteen.lean) | `self_re_thirteen` |
| [SelfRETwelve](HarmonicMap/SixSphere/SelfRETwelve.lean) | `self_re_twelve` |
| [SelfRETwelveMatched](HarmonicMap/SixSphere/SelfRETwelveMatched.lean) | `self_re_twelve_matched` |
| [SelfRETwo](HarmonicMap/SixSphere/SelfRETwo.lean) | `self_re_two` |
| [SelfREWeak](HarmonicMap/SixSphere/SelfREWeak.lean) | `self_re_weak` |
| [SelfREWeight](HarmonicMap/SixSphere/SelfREWeight.lean) | `self_re_weight` |
| [SelfRotationArray](HarmonicMap/SixSphere/SelfRotationArray.lean) | `self_rotation_array` |
| [SelfRotationBand](HarmonicMap/SixSphere/SelfRotationBand.lean) | `self_rotation_symm`, `self_rotation_band` |
| [SelfRotationBudget](HarmonicMap/SixSphere/SelfRotationBudget.lean) | `self_rotation_budget` |
| [SelfRotationCauchy](HarmonicMap/SixSphere/SelfRotationCauchy.lean) | `self_rotation_cauchy` |
| [SelfRotationCoeff](HarmonicMap/SixSphere/SelfRotationCoeff.lean) | `self_rotation_coeff` |
| [SelfRotationColumn](HarmonicMap/SixSphere/SelfRotationColumn.lean) | `self_rotation_column` |
| [SelfRotationCost](HarmonicMap/SixSphere/SelfRotationCost.lean) | `self_rotation_cost` |
| [SelfRotationDouble](HarmonicMap/SixSphere/SelfRotationDouble.lean) | `self_rotation_double` |
| [SelfRotationEdgeBound](HarmonicMap/SixSphere/SelfRotationEdgeBound.lean) | `self_rotation_edge_bound` |
| [SelfRotationEdges](HarmonicMap/SixSphere/SelfRotationEdges.lean) | `self_rotation_edges`, `self_rotation_edge_cost` |
| [SelfRotationEigen](HarmonicMap/SixSphere/SelfRotationEigen.lean) | `self_rotation_adjoint`, `self_rotation_eigen` |
| [SelfRotationEstimates](HarmonicMap/SixSphere/SelfRotationEstimates.lean) | `self_rotation_estimates` |
| [SelfRotationFourth](HarmonicMap/SixSphere/SelfRotationFourth.lean) | `self_rotation_fourth` |
| [SelfRotationIdentity](HarmonicMap/SixSphere/SelfRotationIdentity.lean) | `self_rotation_identity` |
| [SelfRotationLinear](HarmonicMap/SixSphere/SelfRotationLinear.lean) | `self_rotation_linear` |
| [SelfRotationMass](HarmonicMap/SixSphere/SelfRotationMass.lean) | `self_rotation_lower_pair`, `self_rotation_mass`, `self_rotation_adjacent` |
| [SelfRotationNEOne](HarmonicMap/SixSphere/SelfRotationNEOne.lean) | `self_rotation_ne_one` |
| [SelfRotationNETwo](HarmonicMap/SixSphere/SelfRotationNETwo.lean) | `self_rotation_ne_two` |
| [SelfRotationNorm](HarmonicMap/SixSphere/SelfRotationNorm.lean) | `self_rotation_six_mass`, `self_rotation_first_six`, `self_rotation_norm` |
| [SelfRotationOdd](HarmonicMap/SixSphere/SelfRotationOdd.lean) | `self_rotation_odd` |
| [SelfRotationPairing](HarmonicMap/SixSphere/SelfRotationPairing.lean) | `self_rotation_pairing` |
| [SelfRotationPartial](HarmonicMap/SixSphere/SelfRotationPartial.lean) | `self_rotation_partial` |
| [SelfRotationPlace](HarmonicMap/SixSphere/SelfRotationPlace.lean) | `self_rotation_place` |
| [SelfRotationPolynomial](HarmonicMap/SixSphere/SelfRotationPolynomial.lean) | `self_rotation_polynomial` |
| [SelfRotationRaw](HarmonicMap/SixSphere/SelfRotationRaw.lean) | `self_rotation_raw` |
| [SelfRotationSeries](HarmonicMap/SixSphere/SelfRotationSeries.lean) | `self_rotation_series`, `self_rotation_ne` |
| [SelfRotationSlice](HarmonicMap/SixSphere/SelfRotationSlice.lean) | `self_rotation_slice` |
| [SelfRotationSNThree](HarmonicMap/SixSphere/SelfRotationSNThree.lean) | `self_rotation_sn_three` |
| [SelfRotationSpectral](HarmonicMap/SixSphere/SelfRotationSpectral.lean) | `self_rotation_spectral` |
| [SelfRotationSym](HarmonicMap/SixSphere/SelfRotationSym.lean) | `self_rotation_sym` |
| [SelfRotationTensors](HarmonicMap/SixSphere/SelfRotationTensors.lean) | `self_rotation_tensors` |
| [SelfRotationTheta](HarmonicMap/SixSphere/SelfRotationTheta.lean) | `self_rotation_theta` |
| [SelfRotationWeight](HarmonicMap/SixSphere/SelfRotationWeight.lean) | `self_rotation_weight` |
| [SelfRotationWeighted](HarmonicMap/SixSphere/SelfRotationWeighted.lean) | `self_rotation_weighted` |
| [SelfRotationZero](HarmonicMap/SixSphere/SelfRotationZero.lean) | `self_rotation_quadratic`, `self_rotation_zero` |
| [SelfRowConstants](HarmonicMap/SixSphere/SelfRowConstants.lean) | `self_row_constants`, `self_row_projection_cost`, `self_row_odd_coefficient` |
| [SelfRowEnvelope](HarmonicMap/SixSphere/SelfRowEnvelope.lean) | `self_row_envelope`, `self_row_envelope_mono`, `self_row_envelope_lipschitz`, `self_row_envelope_convex` |
| [SelfRowExclusion](HarmonicMap/SixSphere/SelfRowExclusion.lean) | `self_row_exclusion` |
| [SelfRowLower](HarmonicMap/SixSphere/SelfRowLower.lean) | `self_row_lower` |
| [SelfRows](HarmonicMap/SixSphere/SelfRows.lean) | `self_row_data`, `self_comparison_one`, `self_comparison_two` |
| [SelfRowTangents](HarmonicMap/SixSphere/SelfRowTangents.lean) | `self_row_tangents` |
| [SelfSCAbsorb](HarmonicMap/SixSphere/SelfSCAbsorb.lean) | `self_sc_absorb`, `self_sc_test` |
| [SelfSCAffine](HarmonicMap/SixSphere/SelfSCAffine.lean) | `self_sc_affine` |
| [SelfScalarComparison](HarmonicMap/SixSphere/SelfScalarComparison.lean) | `self_scalar_comparison_jw`, `self_scalar_comparison` |
| [SelfSCBalance](HarmonicMap/SixSphere/SelfSCBalance.lean) | `self_sc_balance` |
| [SelfSCCoefficients](HarmonicMap/SixSphere/SelfSCCoefficients.lean) | `self_sc_coefficients`, `self_sc_positive` |
| [SelfSCCollect](HarmonicMap/SixSphere/SelfSCCollect.lean) | `self_sc_collect` |
| [SelfSCConstant](HarmonicMap/SixSphere/SelfSCConstant.lean) | `self_sc_constant` |
| [SelfSCCost](HarmonicMap/SixSphere/SelfSCCost.lean) | `self_sc_cost` |
| [SelfSCCurrent](HarmonicMap/SixSphere/SelfSCCurrent.lean) | `self_sc_weight`, `self_sc_current` |
| [SelfSCDelta](HarmonicMap/SixSphere/SelfSCDelta.lean) | `self_sc_delta` |
| [SelfSCDeviation](HarmonicMap/SixSphere/SelfSCDeviation.lean) | `self_sc_deviation` |
| [SelfSCEven](HarmonicMap/SixSphere/SelfSCEven.lean) | `self_sc_even` |
| [SelfSCFirst](HarmonicMap/SixSphere/SelfSCFirst.lean) | `self_sc_first` |
| [SelfSCIBP](HarmonicMap/SixSphere/SelfSCIBP.lean) | `self_sc_ibp` |
| [SelfSCIdentity](HarmonicMap/SixSphere/SelfSCIdentity.lean) | `self_sc_identity` |
| [SelfSCIntegral](HarmonicMap/SixSphere/SelfSCIntegral.lean) | `self_sc_integral` |
| [SelfSCIntegrate](HarmonicMap/SixSphere/SelfSCIntegrate.lean) | `self_sc_integrate` |
| [SelfSCIntegrated](HarmonicMap/SixSphere/SelfSCIntegrated.lean) | `self_sc_integrated` |
| [SelfSCLink](HarmonicMap/SixSphere/SelfSCLink.lean) | `self_sc_link` |
| [SelfSCLow](HarmonicMap/SixSphere/SelfSCLow.lean) | `self_sc_low` |
| [SelfSCLower](HarmonicMap/SixSphere/SelfSCLower.lean) | `self_sc_lower` |
| [SelfSCMoments](HarmonicMap/SixSphere/SelfSCMoments.lean) | `self_sc_moments`, `self_sc_linear` |
| [SelfSCPoint](HarmonicMap/SixSphere/SelfSCPoint.lean) | `self_sc_point` |
| [SelfSCProducts](HarmonicMap/SixSphere/SelfSCProducts.lean) | `self_sc_bb`, `self_sc_bv`, `self_sc_vv` |
| [SelfSCProfiles](HarmonicMap/SixSphere/SelfSCProfiles.lean) | `self_sc_profiles` |
| [SelfSCRegular](HarmonicMap/SixSphere/SelfSCRegular.lean) | `self_sc_regular` |
| [SelfSCResidual](HarmonicMap/SixSphere/SelfSCResidual.lean) | `self_sc_residual` |
| [SelfSCSlice](HarmonicMap/SixSphere/SelfSCSlice.lean) | `self_sc_slice` |
| [SelfSCSplit](HarmonicMap/SixSphere/SelfSCSplit.lean) | `self_sc_split` |
| [SelfSCSquares](HarmonicMap/SixSphere/SelfSCSquares.lean) | `self_sc_squares` |
| [SelfSCStrong](HarmonicMap/SixSphere/SelfSCStrong.lean) | `self_sc_strong` |
| [SelfSCThree](HarmonicMap/SixSphere/SelfSCThree.lean) | `self_sc_three` |
| [SelfSecondBounds](HarmonicMap/SixSphere/SelfSecondBounds.lean) | `self_second_bounds`, `isometry_or_second_bounds_self` |
| [SelfSecondBudget](HarmonicMap/SixSphere/SelfSecondBudget.lean) | `self_second_budget_mono`, `self_second_budget_chord`, `self_second_budget_spread`, `self_second_budget_low` |
| [SelfSecondData](HarmonicMap/SixSphere/SelfSecondData.lean) | `self_second_data` |
| [SelfSecondEndpoint](HarmonicMap/SixSphere/SelfSecondEndpoint.lean) | `self_second_endpoint` |
| [SelfSecondEnergy](HarmonicMap/SixSphere/SelfSecondEnergy.lean) | `self_second_energy` |
| [SelfSecondEnvelope](HarmonicMap/SixSphere/SelfSecondEnvelope.lean) | `self_second_envelope` |
| [SelfSecondHeight](HarmonicMap/SixSphere/SelfSecondHeight.lean) | `self_second_height_chord`, `self_second_height_low` |
| [SelfSecondLow](HarmonicMap/SixSphere/SelfSecondLow.lean) | `self_comparison_two_low` |
| [SelfSecondMean](HarmonicMap/SixSphere/SelfSecondMean.lean) | `self_second_mean` |
| [SelfSecondSlope](HarmonicMap/SixSphere/SelfSecondSlope.lean) | `self_second_slope` |
| [SelfSecondTangents](HarmonicMap/SixSphere/SelfSecondTangents.lean) | `self_second_tangents` |
| [SelfSeries](HarmonicMap/SixSphere/SelfSeries.lean) | `self_even_series` |
| [SelfSeventh](HarmonicMap/SixSphere/SelfSeventh.lean) | `self_energy_lt_056`, `isometry_or_fourth_bounds_self` |
| [SelfSeventhAdjacent](HarmonicMap/SixSphere/SelfSeventhAdjacent.lean) | `self_seventh_adjacent` |
| [SelfSeventhEven](HarmonicMap/SixSphere/SelfSeventhEven.lean) | `self_seventh_even` |
| [SelfSeventhPayments](HarmonicMap/SixSphere/SelfSeventhPayments.lean) | `self_seventh_payments` |
| [SelfSeventhReserve](HarmonicMap/SixSphere/SelfSeventhReserve.lean) | `self_seventh_reserve` |
| [SelfSeventhTangent](HarmonicMap/SixSphere/SelfSeventhTangent.lean) | `self_seventh_tangent` |
| [SelfSeventhVariance](HarmonicMap/SixSphere/SelfSeventhVariance.lean) | `self_seventh_variance` |
| [SelfShortAdjacent](HarmonicMap/SixSphere/SelfShortAdjacent.lean) | `self_short_adjacent` |
| [SelfShortCollect](HarmonicMap/SixSphere/SelfShortCollect.lean) | `self_short_collect`, `self_even_mass_cost`, `self_third_collect` |
| [SelfShortEven](HarmonicMap/SixSphere/SelfShortEven.lean) | `self_short_even` |
| [SelfShortInputs](HarmonicMap/SixSphere/SelfShortInputs.lean) | `self_short_inputs` |
| [SelfShortInverse](HarmonicMap/SixSphere/SelfShortInverse.lean) | `self_chiRatioBound_short`, `self_short_inverse` |
| [SelfShortLeading](HarmonicMap/SixSphere/SelfShortLeading.lean) | `self_short_leading` |
| [SelfShortMean](HarmonicMap/SixSphere/SelfShortMean.lean) | `self_short_mean_endpoint`, `self_short_mean_rows` |
| [SelfShortPayments](HarmonicMap/SixSphere/SelfShortPayments.lean) | `self_short_payments` |
| [SelfShortRange](HarmonicMap/SixSphere/SelfShortRange.lean) | `self_short_range` |
| [SelfShortReserve](HarmonicMap/SixSphere/SelfShortReserve.lean) | `self_short_reserve` |
| [SelfShortVariance](HarmonicMap/SixSphere/SelfShortVariance.lean) | `self_short_variance` |
| [SelfSignedHeight](HarmonicMap/SixSphere/SelfSignedHeight.lean) | `self_signed_height` |
| [SelfSignedLaw](HarmonicMap/SixSphere/SelfSignedLaw.lean) | `self_signed_density`, `self_signed_law`, `self_signed_height_measurable` |
| [SelfSixth](HarmonicMap/SixSphere/SelfSixth.lean) | `self_spread_lt_036`, `isometry_or_sixth_bounds_self` |
| [SelfSixthAdjacent](HarmonicMap/SixSphere/SelfSixthAdjacent.lean) | `self_sixth_adjacent` |
| [SelfSixthBudget](HarmonicMap/SixSphere/SelfSixthBudget.lean) | `self_sixth_budget` |
| [SelfSixthEven](HarmonicMap/SixSphere/SelfSixthEven.lean) | `self_sixth_even` |
| [SelfSixthHeight](HarmonicMap/SixSphere/SelfSixthHeight.lean) | `self_sixth_height` |
| [SelfSixthInverse](HarmonicMap/SixSphere/SelfSixthInverse.lean) | `self_sixth_inverse`, `self_j_inverse` |
| [SelfSixthPayments](HarmonicMap/SixSphere/SelfSixthPayments.lean) | `self_sixth_payments` |
| [SelfSixthRange](HarmonicMap/SixSphere/SelfSixthRange.lean) | `self_sixth_range` |
| [SelfSixthReserve](HarmonicMap/SixSphere/SelfSixthReserve.lean) | `self_sixth_reserve` |
| [SelfSlope](HarmonicMap/SixSphere/SelfSlope.lean) | `self_mixed_slope` |
| [SelfSNField](HarmonicMap/SixSphere/SelfSNField.lean) | `self_sn_field` |
| [SelfSNGeneral](HarmonicMap/SixSphere/SelfSNGeneral.lean) | `self_sn_general` |
| [SelfSNOne](HarmonicMap/SixSphere/SelfSNOne.lean) | `self_sn_columns`, `self_sn_one` |
| [SelfSNProject](HarmonicMap/SixSphere/SelfSNProject.lean) | `self_sn_project` |
| [SelfSNTensor](HarmonicMap/SixSphere/SelfSNTensor.lean) | `self_sn_tensor` |
| [SelfSpectral](HarmonicMap/SixSphere/SelfSpectral.lean) | `self_spectral_parseval`, `self_spectral_summable`, `self_spectral_identities`, `self_spectral_cubic`, `self_spectral_odd_tail` |
| [SelfSpread](HarmonicMap/SixSphere/SelfSpread.lean) | `self_spread_lt_three_quarters`, `isometry_or_small_spread_self` |
| [SelfStressAbsorbed](HarmonicMap/SixSphere/SelfStressAbsorbed.lean) | `self_stress_absorbed` |
| [SelfStressAdjacent](HarmonicMap/SixSphere/SelfStressAdjacent.lean) | `self_stress_adjacent` |
| [SelfStressAxis](HarmonicMap/SixSphere/SelfStressAxis.lean) | `self_stress_axis_scalar`, `self_stress_axis` |
| [SelfStressChord](HarmonicMap/SixSphere/SelfStressChord.lean) | `self_stress_chord` |
| [SelfStressComparison](HarmonicMap/SixSphere/SelfStressComparison.lean) | `self_stress_comparison` |
| [SelfStressCost](HarmonicMap/SixSphere/SelfStressCost.lean) | `self_stress_cost` |
| [SelfStressDiagonal](HarmonicMap/SixSphere/SelfStressDiagonal.lean) | `self_stress_diagonal` |
| [SelfStressDiagonalCost](HarmonicMap/SixSphere/SelfStressDiagonalCost.lean) | `self_stress_diagonal_cost` |
| [SelfStressEven](HarmonicMap/SixSphere/SelfStressEven.lean) | `self_stress_even` |
| [SelfStressEvenSum](HarmonicMap/SixSphere/SelfStressEvenSum.lean) | `self_stress_even_sum` |
| [SelfStressExclusion](HarmonicMap/SixSphere/SelfStressExclusion.lean) | `self_stress_exclusion` |
| [SelfStressExterior](HarmonicMap/SixSphere/SelfStressExterior.lean) | `self_stress_exterior` |
| [SelfStressFinish](HarmonicMap/SixSphere/SelfStressFinish.lean) | `self_stress_finish` |
| [SelfStressFirst](HarmonicMap/SixSphere/SelfStressFirst.lean) | `self_stress_first_projection_cost` |
| [SelfStressHeight](HarmonicMap/SixSphere/SelfStressHeight.lean) | `self_stress_height`, `self_stress_mean_coeff` |
| [SelfStressHigh](HarmonicMap/SixSphere/SelfStressHigh.lean) | `self_stress_high` |
| [SelfStressInverse](HarmonicMap/SixSphere/SelfStressInverse.lean) | `self_stress_inverse_one`, `self_stress_inverse_two` |
| [SelfStressJensen](HarmonicMap/SixSphere/SelfStressJensen.lean) | `self_stress_jensen` |
| [SelfStressJW](HarmonicMap/SixSphere/SelfStressJW.lean) | `self_stress_jw` |
| [SelfStressLarge](HarmonicMap/SixSphere/SelfStressLarge.lean) | `self_stress_ratio_endpoint`, `self_stress_large` |
| [SelfStressLeading](HarmonicMap/SixSphere/SelfStressLeading.lean) | `self_stress_leading` |
| [SelfStressLinear](HarmonicMap/SixSphere/SelfStressLinear.lean) | `self_stress_moments`, `self_stress_linear` |
| [SelfStressMeanGain](HarmonicMap/SixSphere/SelfStressMeanGain.lean) | `self_stress_mean_gain` |
| [SelfStressMixed](HarmonicMap/SixSphere/SelfStressMixed.lean) | `self_stress_mixed` |
| [SelfStressOdd](HarmonicMap/SixSphere/SelfStressOdd.lean) | `self_stress_odd` |
| [SelfStressPair](HarmonicMap/SixSphere/SelfStressPair.lean) | `self_stress_pair` |
| [SelfStressPairMoments](HarmonicMap/SixSphere/SelfStressPairMoments.lean) | `self_stress_pair_moments` |
| [SelfStressPayments](HarmonicMap/SixSphere/SelfStressPayments.lean) | `self_stress_payments` |
| [SelfStressProjection](HarmonicMap/SixSphere/SelfStressProjection.lean) | `self_stress_projection` |
| [SelfStressQuadratic](HarmonicMap/SixSphere/SelfStressQuadratic.lean) | `self_stress_quadratic` |
| [SelfStressRatio](HarmonicMap/SixSphere/SelfStressRatio.lean) | `self_stress_ratio` |
| [SelfStressReserve](HarmonicMap/SixSphere/SelfStressReserve.lean) | `self_stress_reserve` |
| [SelfStressRow](HarmonicMap/SixSphere/SelfStressRow.lean) | `self_stress_row` |
| [SelfStressScalar](HarmonicMap/SixSphere/SelfStressScalar.lean) | `self_stress_scalar` |
| [SelfStressSecond](HarmonicMap/SixSphere/SelfStressSecond.lean) | `self_stress_second` |
| [SelfStressShift](HarmonicMap/SixSphere/SelfStressShift.lean) | `self_stress_shift` |
| [SelfStressSmall](HarmonicMap/SixSphere/SelfStressSmall.lean) | `self_stress_small`, `self_stress_small_two` |
| [SelfStressSquare](HarmonicMap/SixSphere/SelfStressSquare.lean) | `self_stress_square` |
| [SelfStressTheta](HarmonicMap/SixSphere/SelfStressTheta.lean) | `self_stress_theta` |
| [SelfStressVariance](HarmonicMap/SixSphere/SelfStressVariance.lean) | `self_stress_weight_bounds`, `self_stress_variance` |
| [SelfStressWedge](HarmonicMap/SixSphere/SelfStressWedge.lean) | `self_stress_wedge` |
| [SelfStressWeighted](HarmonicMap/SixSphere/SelfStressWeighted.lean) | `self_stress_weighted` |
| [SelfStressZC](HarmonicMap/SixSphere/SelfStressZC.lean) | `self_stress_zc` |
| [SelfStrongArray](HarmonicMap/SixSphere/SelfStrongArray.lean) | `self_strong_array` |
| [SelfStrongBasis](HarmonicMap/SixSphere/SelfStrongBasis.lean) | `self_strong_basis` |
| [SelfStrongCollect](HarmonicMap/SixSphere/SelfStrongCollect.lean) | `self_strong_coefficients`, `self_strong_collect` |
| [SelfStrongColumn](HarmonicMap/SixSphere/SelfStrongColumn.lean) | `self_strong_column` |
| [SelfStrongColumnSplit](HarmonicMap/SixSphere/SelfStrongColumnSplit.lean) | `self_strong_column_split` |
| [SelfStrongConstant](HarmonicMap/SixSphere/SelfStrongConstant.lean) | `self_strong_inner`, `self_strong_constant` |
| [SelfStrongCross](HarmonicMap/SixSphere/SelfStrongCross.lean) | `self_strong_cross` |
| [SelfStrongCurrent](HarmonicMap/SixSphere/SelfStrongCurrent.lean) | `self_strong_current` |
| [SelfStrongFrame](HarmonicMap/SixSphere/SelfStrongFrame.lean) | `self_strong_frame` |
| [SelfStrongGreen](HarmonicMap/SixSphere/SelfStrongGreen.lean) | `self_strong_green` |
| [SelfStrongLinear](HarmonicMap/SixSphere/SelfStrongLinear.lean) | `self_strong_linear` |
| [SelfStrongMixed](HarmonicMap/SixSphere/SelfStrongMixed.lean) | `self_strong_mixed` |
| [SelfStrongProduct](HarmonicMap/SixSphere/SelfStrongProduct.lean) | `self_strong_product`, `self_strong_direction` |
| [SelfStrongProjection](HarmonicMap/SixSphere/SelfStrongProjection.lean) | `self_strong_projection` |
| [SelfStrongRotation](HarmonicMap/SixSphere/SelfStrongRotation.lean) | `self_strong_rotation` |
| [SelfStrongSum](HarmonicMap/SixSphere/SelfStrongSum.lean) | `self_strong_sum` |
| [SelfStrongWeak](HarmonicMap/SixSphere/SelfStrongWeak.lean) | `self_strong_weak` |
| [SelfTargetAngular](HarmonicMap/SixSphere/SelfTargetAngular.lean) | `self_target_angular` |
| [SelfTargetContinuous](HarmonicMap/SixSphere/SelfTargetContinuous.lean) | `self_target_continuous` |
| [SelfTargetConvergence](HarmonicMap/SixSphere/SelfTargetConvergence.lean) | `self_target_convergence` |
| [SelfTargetCurrent](HarmonicMap/SixSphere/SelfTargetCurrent.lean) | `self_target_current` |
| [SelfTargetGreen](HarmonicMap/SixSphere/SelfTargetGreen.lean) | `self_target_green` |
| [SelfTargetIntegral](HarmonicMap/SixSphere/SelfTargetIntegral.lean) | `self_target_integral` |
| [SelfTargetMajorant](HarmonicMap/SixSphere/SelfTargetMajorant.lean) | `self_target_majorant`, `self_target_limit` |
| [SelfTargetMatched](HarmonicMap/SixSphere/SelfTargetMatched.lean) | `self_target_matched` |
| [SelfTargetMoments](HarmonicMap/SixSphere/SelfTargetMoments.lean) | `self_target_moments` |
| [SelfTargetProduct](HarmonicMap/SixSphere/SelfTargetProduct.lean) | `self_target_product` |
| [SelfTargetProfile](HarmonicMap/SixSphere/SelfTargetProfile.lean) | `self_target_profile` |
| [SelfTargetQuadratic](HarmonicMap/SixSphere/SelfTargetQuadratic.lean) | `self_target_quadratic` |
| [SelfTargetRegularize](HarmonicMap/SixSphere/SelfTargetRegularize.lean) | `self_target_regularize`, `self_target_regularize_bound` |
| [SelfTargetSlice](HarmonicMap/SixSphere/SelfTargetSlice.lean) | `self_target_slice` |
| [SelfTargetTransfer](HarmonicMap/SixSphere/SelfTargetTransfer.lean) | `self_target_transfer` |
| [SelfTargetWedge](HarmonicMap/SixSphere/SelfTargetWedge.lean) | `self_target_wedge` |
| [SelfThird](HarmonicMap/SixSphere/SelfThird.lean) | `self_third_estimates` |
| [SelfThirdEnvelope](HarmonicMap/SixSphere/SelfThirdEnvelope.lean) | `self_third_envelope` |
| [SelfThirdSpread](HarmonicMap/SixSphere/SelfThirdSpread.lean) | `self_spread_lt_047` |
| [SelfThirdTangents](HarmonicMap/SixSphere/SelfThirdTangents.lean) | `self_third_tangents` |
| [SelfTieAverage](HarmonicMap/SixSphere/SelfTieAverage.lean) | `self_tie_average` |
| [SelfTieSingle](HarmonicMap/SixSphere/SelfTieSingle.lean) | `self_tie_single` |
| [SelfTieThree](HarmonicMap/SixSphere/SelfTieThree.lean) | `self_j_three_ties` |
| [SelfTrace](HarmonicMap/SixSphere/SelfTrace.lean) | `self_trace_rayleigh` |
| [SelfTraceMass](HarmonicMap/SixSphere/SelfTraceMass.lean) | `self_trace_mass` |
| [SelfTransverseAxis](HarmonicMap/SixSphere/SelfTransverseAxis.lean) | `self_transverse_lower_weight`, `self_transverse_lower_boundary`, `self_transverse_raise`, `self_transverse_lower` |
| [SelfTransverseComplement](HarmonicMap/SixSphere/SelfTransverseComplement.lean) | `self_transverse_coordinate`, `self_transverse_orthogonal`, `self_transverse_complement` |
| [SelfTransverseContract](HarmonicMap/SixSphere/SelfTransverseContract.lean) | `self_transverse_contract` |
| [SelfTransverseLower](HarmonicMap/SixSphere/SelfTransverseLower.lean) | `self_transverse_nl`, `self_transverse_ll` |
| [SelfTransverseMem](HarmonicMap/SixSphere/SelfTransverseMem.lean) | `self_transverse_raise_mem`, `self_transverse_lower_mem`, `self_transverse_residual_mem`, `self_transverse_tangent_mem`, `self_transverse_axis_residual` |
| [SelfTransverseMiddle](HarmonicMap/SixSphere/SelfTransverseMiddle.lean) | `self_transverse_nn` |
| [SelfTransverseModes](HarmonicMap/SixSphere/SelfTransverseModes.lean) | `self_transverse_modes` |
| [SelfTransverseNext](HarmonicMap/SixSphere/SelfTransverseNext.lean) | `self_transverse_next` |
| [SelfTransverseOuter](HarmonicMap/SixSphere/SelfTransverseOuter.lean) | `self_transverse_raise_span`, `self_transverse_lower_span` |
| [SelfTransverseParseval](HarmonicMap/SixSphere/SelfTransverseParseval.lean) | `self_transverse_parseval` |
| [SelfTransverseRaising](HarmonicMap/SixSphere/SelfTransverseRaising.lean) | `self_transverse_aa`, `self_transverse_an`, `self_transverse_al` |
| [SelfTransverseSplit](HarmonicMap/SixSphere/SelfTransverseSplit.lean) | `self_transverse_span_axis`, `self_transverse_split` |
| [SelfTransverseTangent](HarmonicMap/SixSphere/SelfTransverseTangent.lean) | `self_transverse_pos`, `self_transverse_tangent`, `self_transverse_axis_tangent`, `self_transverse_mass`, `self_transverse_expansion`, `self_transverse_inner` |
| [SelfTrialAngular](HarmonicMap/SixSphere/SelfTrialAngular.lean) | `self_trial_angular` |
| [SelfTrialArray](HarmonicMap/SixSphere/SelfTrialArray.lean) | `self_trial_array` |
| [SelfTrialAverage](HarmonicMap/SixSphere/SelfTrialAverage.lean) | `self_trial_average` |
| [SelfTrialAxial](HarmonicMap/SixSphere/SelfTrialAxial.lean) | `self_trial_axial_pair`, `self_trial_axial` |
| [SelfTrialCollect](HarmonicMap/SixSphere/SelfTrialCollect.lean) | `self_trial_term`, `self_trial_plus`, `self_trial_minus`, `self_trial_scale`, `self_trial_collect` |
| [SelfTrialColumn](HarmonicMap/SixSphere/SelfTrialColumn.lean) | `self_trial_column` |
| [SelfTrialComparison](HarmonicMap/SixSphere/SelfTrialComparison.lean) | `self_trial_comparison_entries`, `self_trial_comparison_sum` |
| [SelfTrialConstants](HarmonicMap/SixSphere/SelfTrialConstants.lean) | `self_trial_constants`, `self_trial_comparison` |
| [SelfTrialContinuous](HarmonicMap/SixSphere/SelfTrialContinuous.lean) | `self_trial_continuous`, `self_trial_gradient_continuous` |
| [SelfTrialCoordinates](HarmonicMap/SixSphere/SelfTrialCoordinates.lean) | `self_trial_coordinates` |
| [SelfTrialCross](HarmonicMap/SixSphere/SelfTrialCross.lean) | `self_trial_cross` |
| [SelfTrialCurrent](HarmonicMap/SixSphere/SelfTrialCurrent.lean) | `self_trial_current` |
| [SelfTrialCylinder](HarmonicMap/SixSphere/SelfTrialCylinder.lean) | `self_trial_cylinder` |
| [SelfTrialDensity](HarmonicMap/SixSphere/SelfTrialDensity.lean) | `self_trial_density` |
| [SelfTrialEnergy](HarmonicMap/SixSphere/SelfTrialEnergy.lean) | `self_trial_energy` |
| [SelfTrialEvaluated](HarmonicMap/SixSphere/SelfTrialEvaluated.lean) | `self_trial_evaluated` |
| [SelfTrialForms](HarmonicMap/SixSphere/SelfTrialForms.lean) | `self_trial_forms` |
| [SelfTrialFrame](HarmonicMap/SixSphere/SelfTrialFrame.lean) | `self_trial_frame` |
| [SelfTrialGradient](HarmonicMap/SixSphere/SelfTrialGradient.lean) | `self_trial_gradient` |
| [SelfTrialHeight](HarmonicMap/SixSphere/SelfTrialHeight.lean) | `self_trial_height` |
| [SelfTrialLaplacian](HarmonicMap/SixSphere/SelfTrialLaplacian.lean) | `self_trial_laplacian` |
| [SelfTrialLinear](HarmonicMap/SixSphere/SelfTrialLinear.lean) | `self_trial_linear` |
| [SelfTrialMatched](HarmonicMap/SixSphere/SelfTrialMatched.lean) | `self_trial_matched` |
| [SelfTrialMixed](HarmonicMap/SixSphere/SelfTrialMixed.lean) | `self_trial_mixed` |
| [SelfTrialPoint](HarmonicMap/SixSphere/SelfTrialPoint.lean) | `self_trial_point` |
| [SelfTrialPower](HarmonicMap/SixSphere/SelfTrialPower.lean) | `self_trial_power_derivative`, `self_trial_power` |
| [SelfTrialProjection](HarmonicMap/SixSphere/SelfTrialProjection.lean) | `self_trial_projection` |
| [SelfTrialProjector](HarmonicMap/SixSphere/SelfTrialProjector.lean) | `self_trial_projector` |
| [SelfTrialRadial](HarmonicMap/SixSphere/SelfTrialRadial.lean) | `self_trial_radial`, `self_trial_radial_polynomial` |
| [SelfTrialReference](HarmonicMap/SixSphere/SelfTrialReference.lean) | `self_trial_reference` |
| [SelfTrialReplace](HarmonicMap/SixSphere/SelfTrialReplace.lean) | `self_trial_replace` |
| [SelfTrialRotation](HarmonicMap/SixSphere/SelfTrialRotation.lean) | `self_trial_rotation` |
| [SelfTrialScalar](HarmonicMap/SixSphere/SelfTrialScalar.lean) | `self_trial_scalar` |
| [SelfTrialScalarCurrent](HarmonicMap/SixSphere/SelfTrialScalarCurrent.lean) | `self_trial_scalar_current` |
| [SelfTrialShift](HarmonicMap/SixSphere/SelfTrialShift.lean) | `self_trial_shift` |
| [SelfTrialSlice](HarmonicMap/SixSphere/SelfTrialSlice.lean) | `self_trial_slice` |
| [SelfTrialSplit](HarmonicMap/SixSphere/SelfTrialSplit.lean) | `self_trial_split` |
| [SelfTrialStress](HarmonicMap/SixSphere/SelfTrialStress.lean) | `self_trial_stress_split`, `self_trial_stress` |
| [SelfTrialTrace](HarmonicMap/SixSphere/SelfTrialTrace.lean) | `self_trial_trace` |
| [SelfTrialTransfer](HarmonicMap/SixSphere/SelfTrialTransfer.lean) | `self_trial_transfer` |
| [SelfTrialTransverse](HarmonicMap/SixSphere/SelfTrialTransverse.lean) | `self_trial_transverse` |
| [SelfTrialWeightedTrace](HarmonicMap/SixSphere/SelfTrialWeightedTrace.lean) | `self_trial_weighted_trace` |
| [SelfTwoBThree](HarmonicMap/SixSphere/SelfTwoBThree.lean) | `isometry_or_two_b_three_self` |
| [SelfTwoBThreeScalar](HarmonicMap/SixSphere/SelfTwoBThreeScalar.lean) | `self_axes_multiplier`, `self_two_b_three_scalar` |
| [SelfUpperH](HarmonicMap/SixSphere/SelfUpperH.lean) | `self_upper_h` |
| [SelfVariation](HarmonicMap/SixSphere/SelfVariation.lean) | `self_variation_trace` |
| [SelfWDApply](HarmonicMap/SixSphere/SelfWDApply.lean) | `self_wd_cleared`, `self_wd_apply` |
| [SelfWDBudget](HarmonicMap/SixSphere/SelfWDBudget.lean) | `self_wd_budget` |
| [SelfWDCharge](HarmonicMap/SixSphere/SelfWDCharge.lean) | `self_wd_charge` |
| [SelfWDCostIntegral](HarmonicMap/SixSphere/SelfWDCostIntegral.lean) | `self_wd_cost_integral` |
| [SelfWDCubics](HarmonicMap/SixSphere/SelfWDCubics.lean) | `self_wd_cubic_first`, `self_wd_cubic_second`, `self_wd_cubic_third` |
| [SelfWDDiagonal](HarmonicMap/SixSphere/SelfWDDiagonal.lean) | `self_wd_diagonal` |
| [SelfWDEarly](HarmonicMap/SixSphere/SelfWDEarly.lean) | `self_wd_early` |
| [SelfWDFeeBounds](HarmonicMap/SixSphere/SelfWDFeeBounds.lean) | `self_wd_fee_bounds`, `self_wd_fee_measurable` |
| [SelfWDFeeIntegral](HarmonicMap/SixSphere/SelfWDFeeIntegral.lean) | `self_wd_fee_integral` |
| [SelfWDFifth](HarmonicMap/SixSphere/SelfWDFifth.lean) | `self_wd_fifth_even`, `self_wd_fifth_odd` |
| [SelfWDFirst](HarmonicMap/SixSphere/SelfWDFirst.lean) | `self_wd_first_even`, `self_wd_first_odd` |
| [SelfWDFourth](HarmonicMap/SixSphere/SelfWDFourth.lean) | `self_wd_fourth_even`, `self_wd_fourth_odd` |
| [SelfWDFrame](HarmonicMap/SixSphere/SelfWDFrame.lean) | `self_wd_frame` |
| [SelfWDGradient](HarmonicMap/SixSphere/SelfWDGradient.lean) | `self_wd_gradient` |
| [SelfWDInteraction](HarmonicMap/SixSphere/SelfWDInteraction.lean) | `self_wd_interaction` |
| [SelfWDIntersection](HarmonicMap/SixSphere/SelfWDIntersection.lean) | `self_wd_intersection` |
| [SelfWDLate](HarmonicMap/SixSphere/SelfWDLate.lean) | `self_wd_late_even`, `self_wd_late_odd` |
| [SelfWDLinear](HarmonicMap/SixSphere/SelfWDLinear.lean) | `self_wd_linear` |
| [SelfWDLink](HarmonicMap/SixSphere/SelfWDLink.lean) | `self_wd_link` |
| [SelfWDMatched](HarmonicMap/SixSphere/SelfWDMatched.lean) | `self_wd_matched` |
| [SelfWDMeridian](HarmonicMap/SixSphere/SelfWDMeridian.lean) | `self_wd_meridian` |
| [SelfWDParityContinuous](HarmonicMap/SixSphere/SelfWDParityContinuous.lean) | `self_wd_parity_continuous` |
| [SelfWDPrice](HarmonicMap/SixSphere/SelfWDPrice.lean) | `self_wd_price` |
| [SelfWDQuadratics](HarmonicMap/SixSphere/SelfWDQuadratics.lean) | `self_wd_quadratic_third`, `self_wd_quadratic_fourth`, `self_wd_quadratic_fifth`, `self_wd_quadratic_sixth`, `self_wd_quadratic_seventh` |
| [SelfWDRadial](HarmonicMap/SixSphere/SelfWDRadial.lean) | `self_wd_radial` |
| [SelfWDRadialSix](HarmonicMap/SixSphere/SelfWDRadialSix.lean) | `self_wd_radial_six`, `self_wd_radial_six_height` |
| [SelfWDReflectIntegral](HarmonicMap/SixSphere/SelfWDReflectIntegral.lean) | `self_wd_reflect_integral` |
| [SelfWDRotation](HarmonicMap/SixSphere/SelfWDRotation.lean) | `self_wd_rotation` |
| [SelfWDSecond](HarmonicMap/SixSphere/SelfWDSecond.lean) | `self_wd_second_even`, `self_wd_second_odd` |
| [SelfWDSelect](HarmonicMap/SixSphere/SelfWDSelect.lean) | `self_wd_select` |
| [SelfWDSeriesIntegral](HarmonicMap/SixSphere/SelfWDSeriesIntegral.lean) | `self_wd_series_integral` |
| [SelfWDSeventh](HarmonicMap/SixSphere/SelfWDSeventh.lean) | `self_wd_seventh_even`, `self_wd_seventh_odd` |
| [SelfWDSixCoordinates](HarmonicMap/SixSphere/SelfWDSixCoordinates.lean) | `self_wd_six_coordinates` |
| [SelfWDSixLink](HarmonicMap/SixSphere/SelfWDSixLink.lean) | `self_wd_six_link` |
| [SelfWDSixth](HarmonicMap/SixSphere/SelfWDSixth.lean) | `self_wd_sixth_even`, `self_wd_sixth_odd` |
| [SelfWDSlice](HarmonicMap/SixSphere/SelfWDSlice.lean) | `self_wd_slice` |
| [SelfWDSup](HarmonicMap/SixSphere/SelfWDSup.lean) | `self_wd_sup` |
| [SelfWDTable](HarmonicMap/SixSphere/SelfWDTable.lean) | `self_wd_table` |
| [SelfWDTailContinuous](HarmonicMap/SixSphere/SelfWDTailContinuous.lean) | `self_wd_tail_continuous` |
| [SelfWDThird](HarmonicMap/SixSphere/SelfWDThird.lean) | `self_wd_third_even`, `self_wd_third_odd` |
| [SelfWDTiny](HarmonicMap/SixSphere/SelfWDTiny.lean) | `self_wd_tiny_even`, `self_wd_tiny_odd` |
| [SelfWDTinyBound](HarmonicMap/SixSphere/SelfWDTinyBound.lean) | `self_wd_tiny_bound` |
| [SelfWDWeightedIntegral](HarmonicMap/SixSphere/SelfWDWeightedIntegral.lean) | `self_wd_weighted_integral` |
| [SelfWDWindow](HarmonicMap/SixSphere/SelfWDWindow.lean) | `self_wd_window` |
| [SelfWGApply](HarmonicMap/SixSphere/SelfWGApply.lean) | `self_wg_apply` |
| [SelfWGContinuous](HarmonicMap/SixSphere/SelfWGContinuous.lean) | `self_wg_continuous` |
| [SelfWGCorners](HarmonicMap/SixSphere/SelfWGCorners.lean) | `self_wg_corners` |
| [SelfWGCost](HarmonicMap/SixSphere/SelfWGCost.lean) | `self_wg_reserve`, `self_wg_cost` |
| [SelfWGEnvelope](HarmonicMap/SixSphere/SelfWGEnvelope.lean) | `self_wg_envelope` |
| [SelfWGEven](HarmonicMap/SixSphere/SelfWGEven.lean) | `self_wg_even` |
| [SelfWGFifteen](HarmonicMap/SixSphere/SelfWGFifteen.lean) | `self_wg_fifteen` |
| [SelfWGFirst](HarmonicMap/SixSphere/SelfWGFirst.lean) | `self_wg_first` |
| [SelfWGImprove](HarmonicMap/SixSphere/SelfWGImprove.lean) | `self_wg_inverse_clear`, `self_wg_improve` |
| [SelfWGIntegrable](HarmonicMap/SixSphere/SelfWGIntegrable.lean) | `self_wg_integrable` |
| [SelfWGInverse](HarmonicMap/SixSphere/SelfWGInverse.lean) | `self_wg_inverse` |
| [SelfWGLinear](HarmonicMap/SixSphere/SelfWGLinear.lean) | `self_wg_linear`, `self_wg_linear_add` |
| [SelfWGLink](HarmonicMap/SixSphere/SelfWGLink.lean) | `self_wg_link` |
| [SelfWGLower](HarmonicMap/SixSphere/SelfWGLower.lean) | `self_wg_lower` |
| [SelfWGMean](HarmonicMap/SixSphere/SelfWGMean.lean) | `self_wg_mean`, `self_wg_remainder` |
| [SelfWGNorm](HarmonicMap/SixSphere/SelfWGNorm.lean) | `self_wg_norm` |
| [SelfWGOdd](HarmonicMap/SixSphere/SelfWGOdd.lean) | `self_wg_odd` |
| [SelfWGOperator](HarmonicMap/SixSphere/SelfWGOperator.lean) | `self_wg_initial`, `self_wg_operator` |
| [SelfWGPair](HarmonicMap/SixSphere/SelfWGPair.lean) | `self_wg_pair` |
| [SelfWGParity](HarmonicMap/SixSphere/SelfWGParity.lean) | `self_wg_split`, `self_wg_parity` |
| [SelfWGPoint](HarmonicMap/SixSphere/SelfWGPoint.lean) | `self_wg_point` |
| [SelfWGQ](HarmonicMap/SixSphere/SelfWGQ.lean) | `self_wg_q` |
| [SelfWGRadial](HarmonicMap/SixSphere/SelfWGRadial.lean) | `self_wg_radial` |
| [SelfWGRange](HarmonicMap/SixSphere/SelfWGRange.lean) | `self_wg_range` |
| [SelfWGReflect](HarmonicMap/SixSphere/SelfWGReflect.lean) | `self_wg_reflect` |
| [SelfWGRow1](HarmonicMap/SixSphere/SelfWGRow1.lean) | `self_wg_row_1` |
| [SelfWGRow10](HarmonicMap/SixSphere/SelfWGRow10.lean) | `self_wg_row_10` |
| [SelfWGRow11](HarmonicMap/SixSphere/SelfWGRow11.lean) | `self_wg_row_11` |
| [SelfWGRow12](HarmonicMap/SixSphere/SelfWGRow12.lean) | `self_wg_row_12` |
| [SelfWGRow13](HarmonicMap/SixSphere/SelfWGRow13.lean) | `self_wg_row_13` |
| [SelfWGRow2](HarmonicMap/SixSphere/SelfWGRow2.lean) | `self_wg_row_2` |
| [SelfWGRow3](HarmonicMap/SixSphere/SelfWGRow3.lean) | `self_wg_row_3` |
| [SelfWGRow4](HarmonicMap/SixSphere/SelfWGRow4.lean) | `self_wg_row_4` |
| [SelfWGRow5](HarmonicMap/SixSphere/SelfWGRow5.lean) | `self_wg_row_5` |
| [SelfWGRow6](HarmonicMap/SixSphere/SelfWGRow6.lean) | `self_wg_row_6` |
| [SelfWGRow7](HarmonicMap/SixSphere/SelfWGRow7.lean) | `self_wg_row_7` |
| [SelfWGRow8](HarmonicMap/SixSphere/SelfWGRow8.lean) | `self_wg_row_8` |
| [SelfWGRow9](HarmonicMap/SixSphere/SelfWGRow9.lean) | `self_wg_row_9` |
| [SelfWGSlice](HarmonicMap/SixSphere/SelfWGSlice.lean) | `self_wg_slice` |
| [SelfWGSmall](HarmonicMap/SixSphere/SelfWGSmall.lean) | `self_wg_small`, `self_wg_gain` |
| [SelfWGSpreadIntegral](HarmonicMap/SixSphere/SelfWGSpreadIntegral.lean) | `self_wg_spread_integral` |
| [SelfWGSquares](HarmonicMap/SixSphere/SelfWGSquares.lean) | `self_wg_spread`, `self_wg_cross`, `self_wg_diagonal`, `self_wg_height` |
| [SelfWGStrong](HarmonicMap/SixSphere/SelfWGStrong.lean) | `self_wg_strong` |
| [SelfWGTests](HarmonicMap/SixSphere/SelfWGTests.lean) | `self_wg_tests_1`, `self_wg_tests_2`, `self_wg_tests_3`, `self_wg_tests_4`, `self_wg_tests_5`, `self_wg_tests_6`, `self_wg_tests_7`, `self_wg_tests_8`, `self_wg_tests_9`, `self_wg_tests_10`, `self_wg_tests_11`, `self_wg_tests_12`, `self_wg_tests_13` |
| [SelfWGThirteen](HarmonicMap/SixSphere/SelfWGThirteen.lean) | `self_wg_thirteen` |
| [SelfWGWeights](HarmonicMap/SixSphere/SelfWGWeights.lean) | `self_wg_weights` |
| [SelfWHAdjacent](HarmonicMap/SixSphere/SelfWHAdjacent.lean) | `self_wh_adjacent`, `self_wh_adjacent_budget`, `self_wh_adjacent_three`, `self_wh_adjacent_two` |
| [SelfWHAllPairs](HarmonicMap/SixSphere/SelfWHAllPairs.lean) | `self_wh_all_pairs` |
| [SelfWHAmplitude](HarmonicMap/SixSphere/SelfWHAmplitude.lean) | `self_wh_amplitude`, `self_wh_vector` |
| [SelfWHAvailable](HarmonicMap/SixSphere/SelfWHAvailable.lean) | `self_wh_available` |
| [SelfWHAW](HarmonicMap/SixSphere/SelfWHAW.lean) | `self_wh_aw` |
| [SelfWHBalance](HarmonicMap/SixSphere/SelfWHBalance.lean) | `self_wh_balance` |
| [SelfWHCenter](HarmonicMap/SixSphere/SelfWHCenter.lean) | `self_wh_center` |
| [SelfWHComponent](HarmonicMap/SixSphere/SelfWHComponent.lean) | `self_wh_component_with_charge`, `self_wh_component` |
| [SelfWHConformal](HarmonicMap/SixSphere/SelfWHConformal.lean) | `self_wh_conformal_with_charge`, `self_wh_conformal` |
| [SelfWHCosts](HarmonicMap/SixSphere/SelfWHCosts.lean) | `self_wh_costs` |
| [SelfWHCross](HarmonicMap/SixSphere/SelfWHCross.lean) | `self_wh_cross` |
| [SelfWHDeviation](HarmonicMap/SixSphere/SelfWHDeviation.lean) | `self_wh_deviation` |
| [SelfWHEight](HarmonicMap/SixSphere/SelfWHEight.lean) | `self_wh_eight` |
| [SelfWHEightMatrix](HarmonicMap/SixSphere/SelfWHEightMatrix.lean) | `self_wh_eight_matrix` |
| [SelfWHFees](HarmonicMap/SixSphere/SelfWHFees.lean) | `self_wh_fees` |
| [SelfWHFive](HarmonicMap/SixSphere/SelfWHFive.lean) | `self_wh_five` |
| [SelfWHFiveCost](HarmonicMap/SixSphere/SelfWHFiveCost.lean) | `self_wh_five_cost` |
| [SelfWHFour](HarmonicMap/SixSphere/SelfWHFour.lean) | `self_wh_four` |
| [SelfWHFourth](HarmonicMap/SixSphere/SelfWHFourth.lean) | `self_wh_fourth` |
| [SelfWHFourthNorm](HarmonicMap/SixSphere/SelfWHFourthNorm.lean) | `self_wh_fourth_norm` |
| [SelfWHFrame](HarmonicMap/SixSphere/SelfWHFrame.lean) | `self_wh_frame_with_charge`, `self_wh_frame` |
| [SelfWHHigh](HarmonicMap/SixSphere/SelfWHHigh.lean) | `self_wh_high` |
| [SelfWHHighContinuous](HarmonicMap/SixSphere/SelfWHHighContinuous.lean) | `self_wh_high_continuous` |
| [SelfWHHighIntegrate](HarmonicMap/SixSphere/SelfWHHighIntegrate.lean) | `self_wh_high_integrate` |
| [SelfWHHighLink](HarmonicMap/SixSphere/SelfWHHighLink.lean) | `self_wh_high_link` |
| [SelfWHHighRadial](HarmonicMap/SixSphere/SelfWHHighRadial.lean) | `self_wh_high_radial` |
| [SelfWHHighStrong](HarmonicMap/SixSphere/SelfWHHighStrong.lean) | `self_wh_high_strong` |
| [SelfWHHighTotal](HarmonicMap/SixSphere/SelfWHHighTotal.lean) | `self_wh_high_total` |
| [SelfWHHighUpper](HarmonicMap/SixSphere/SelfWHHighUpper.lean) | `self_wh_high_upper` |
| [SelfWHHighWeak](HarmonicMap/SixSphere/SelfWHHighWeak.lean) | `self_wh_high_weak` |
| [SelfWHIdentity](HarmonicMap/SixSphere/SelfWHIdentity.lean) | `self_wh_identity` |
| [SelfWHInitial](HarmonicMap/SixSphere/SelfWHInitial.lean) | `self_wh_initial` |
| [SelfWHLow](HarmonicMap/SixSphere/SelfWHLow.lean) | `self_wh_low_with_charge`, `self_wh_low` |
| [SelfWHLowContinuous](HarmonicMap/SixSphere/SelfWHLowContinuous.lean) | `self_wh_low_continuous` |
| [SelfWHLowIntegrable](HarmonicMap/SixSphere/SelfWHLowIntegrable.lean) | `self_wh_low_integrable` |
| [SelfWHLowLink](HarmonicMap/SixSphere/SelfWHLowLink.lean) | `self_wh_low_link` |
| [SelfWHLowPairs](HarmonicMap/SixSphere/SelfWHLowPairs.lean) | `self_wh_low_pairs` |
| [SelfWHLowPoint](HarmonicMap/SixSphere/SelfWHLowPoint.lean) | `self_wh_low_point` |
| [SelfWHLowRadial](HarmonicMap/SixSphere/SelfWHLowRadial.lean) | `self_wh_low_radial` |
| [SelfWHLowReflect](HarmonicMap/SixSphere/SelfWHLowReflect.lean) | `self_wh_low_reflect` |
| [SelfWHLowSplit](HarmonicMap/SixSphere/SelfWHLowSplit.lean) | `self_wh_low_split` |
| [SelfWHMasses](HarmonicMap/SixSphere/SelfWHMasses.lean) | `self_wh_masses` |
| [SelfWHMixedLink](HarmonicMap/SixSphere/SelfWHMixedLink.lean) | `self_wh_mixed_link` |
| [SelfWHMixedSeries](HarmonicMap/SixSphere/SelfWHMixedSeries.lean) | `self_wh_mixed_series` |
| [SelfWHMixedTail](HarmonicMap/SixSphere/SelfWHMixedTail.lean) | `self_wh_mixed_tail` |
| [SelfWHModes](HarmonicMap/SixSphere/SelfWHModes.lean) | `self_wh_modes` |
| [SelfWHMoments](HarmonicMap/SixSphere/SelfWHMoments.lean) | `self_wh_moments` |
| [SelfWHMultiplier](HarmonicMap/SixSphere/SelfWHMultiplier.lean) | `self_wh_multiplier` |
| [SelfWHNeighbor](HarmonicMap/SixSphere/SelfWHNeighbor.lean) | `self_wh_neighbor` |
| [SelfWHNeighborSeries](HarmonicMap/SixSphere/SelfWHNeighborSeries.lean) | `self_wh_neighbor_series` |
| [SelfWHOff](HarmonicMap/SixSphere/SelfWHOff.lean) | `self_wh_off` |
| [SelfWHOneBound](HarmonicMap/SixSphere/SelfWHOneBound.lean) | `self_wh_one_bound` |
| [SelfWHOneBoundary](HarmonicMap/SixSphere/SelfWHOneBoundary.lean) | `self_wh_one_boundary` |
| [SelfWHOneComparison](HarmonicMap/SixSphere/SelfWHOneComparison.lean) | `self_wh_one_comparison` |
| [SelfWHOneCostSeries](HarmonicMap/SixSphere/SelfWHOneCostSeries.lean) | `self_wh_one_cost_series` |
| [SelfWHOneCut](HarmonicMap/SixSphere/SelfWHOneCut.lean) | `self_wh_one_cut` |
| [SelfWHOneDiff](HarmonicMap/SixSphere/SelfWHOneDiff.lean) | `self_wh_one_diff` |
| [SelfWHOneEliminate](HarmonicMap/SixSphere/SelfWHOneEliminate.lean) | `self_wh_one_schur`, `self_wh_one_eliminate`, `self_wh_one_infinite` |
| [SelfWHOneEnergy](HarmonicMap/SixSphere/SelfWHOneEnergy.lean) | `self_wh_one_energy` |
| [SelfWHOneEntries](HarmonicMap/SixSphere/SelfWHOneEntries.lean) | `self_wh_one_cost_nonneg`, `self_wh_one_entries` |
| [SelfWHOneEven](HarmonicMap/SixSphere/SelfWHOneEven.lean) | `self_wh_one_even` |
| [SelfWHOneGram](HarmonicMap/SixSphere/SelfWHOneGram.lean) | `self_wh_one_gram` |
| [SelfWHOneHeight](HarmonicMap/SixSphere/SelfWHOneHeight.lean) | `self_wh_one_height` |
| [SelfWHOneIntegrable](HarmonicMap/SixSphere/SelfWHOneIntegrable.lean) | `self_wh_one_integrable` |
| [SelfWHOneLow](HarmonicMap/SixSphere/SelfWHOneLow.lean) | `self_wh_one_low` |
| [SelfWHOneMatrix](HarmonicMap/SixSphere/SelfWHOneMatrix.lean) | `self_wh_one_matrix` |
| [SelfWHOneModes](HarmonicMap/SixSphere/SelfWHOneModes.lean) | `self_wh_one_modes` |
| [SelfWHOneMultiply](HarmonicMap/SixSphere/SelfWHOneMultiply.lean) | `self_wh_one_multiply` |
| [SelfWHOneOdd](HarmonicMap/SixSphere/SelfWHOneOdd.lean) | `self_wh_one_odd` |
| [SelfWHOneOddCompare](HarmonicMap/SixSphere/SelfWHOneOddCompare.lean) | `self_wh_one_odd_compare` |
| [SelfWHOnePairings](HarmonicMap/SixSphere/SelfWHOnePairings.lean) | `self_wh_one_pairings` |
| [SelfWHOneParity](HarmonicMap/SixSphere/SelfWHOneParity.lean) | `self_wh_one_parity`, `self_wh_one_equator` |
| [SelfWHOnePerp](HarmonicMap/SixSphere/SelfWHOnePerp.lean) | `self_wh_one_perp`, `self_wh_one_steps` |
| [SelfWHOnePhi](HarmonicMap/SixSphere/SelfWHOnePhi.lean) | `self_wh_one_phi` |
| [SelfWHOnePivots](HarmonicMap/SixSphere/SelfWHOnePivots.lean) | `self_wh_one_coupling`, `self_wh_one_pivots` |
| [SelfWHOnePotential](HarmonicMap/SixSphere/SelfWHOnePotential.lean) | `self_wh_one_potential` |
| [SelfWHOneRaise](HarmonicMap/SixSphere/SelfWHOneRaise.lean) | `self_wh_one_raise`, `self_wh_one_lower` |
| [SelfWHOneReflect](HarmonicMap/SixSphere/SelfWHOneReflect.lean) | `self_wh_one_reflect` |
| [SelfWHOneReindex](HarmonicMap/SixSphere/SelfWHOneReindex.lean) | `self_wh_one_reindex_odd`, `self_wh_one_reindex_even` |
| [SelfWHOneResidual](HarmonicMap/SixSphere/SelfWHOneResidual.lean) | `self_wh_one_residual` |
| [SelfWHOneSeries](HarmonicMap/SixSphere/SelfWHOneSeries.lean) | `self_wh_one_series` |
| [SelfWHOneShift](HarmonicMap/SixSphere/SelfWHOneShift.lean) | `self_wh_one_shift` |
| [SelfWHOneSpan](HarmonicMap/SixSphere/SelfWHOneSpan.lean) | `self_wh_one_span` |
| [SelfWHOneSpectral](HarmonicMap/SixSphere/SelfWHOneSpectral.lean) | `self_wh_one_spectral` |
| [SelfWHOneSplit](HarmonicMap/SixSphere/SelfWHOneSplit.lean) | `self_wh_one_split` |
| [SelfWHOneSquare](HarmonicMap/SixSphere/SelfWHOneSquare.lean) | `self_wh_one_derivative`, `self_wh_one_square` |
| [SelfWHOneStart](HarmonicMap/SixSphere/SelfWHOneStart.lean) | `self_wh_one_start` |
| [SelfWHOneTail](HarmonicMap/SixSphere/SelfWHOneTail.lean) | `self_wh_one_step`, `self_wh_one_tail` |
| [SelfWHOneTest](HarmonicMap/SixSphere/SelfWHOneTest.lean) | `self_wh_one_test` |
| [SelfWHPair](HarmonicMap/SixSphere/SelfWHPair.lean) | `self_wh_pair` |
| [SelfWHPenalty](HarmonicMap/SixSphere/SelfWHPenalty.lean) | `self_wh_penalty` |
| [SelfWHPrice](HarmonicMap/SixSphere/SelfWHPrice.lean) | `self_wh_price` |
| [SelfWHProduct](HarmonicMap/SixSphere/SelfWHProduct.lean) | `self_wh_product` |
| [SelfWHProfile](HarmonicMap/SixSphere/SelfWHProfile.lean) | `self_wh_profile` |
| [SelfWHProjection](HarmonicMap/SixSphere/SelfWHProjection.lean) | `self_wh_projection_with_charge`, `self_wh_projection` |
| [SelfWHQ](HarmonicMap/SixSphere/SelfWHQ.lean) | `self_wh_q`, `self_wh_q_young` |
| [SelfWHRaise](HarmonicMap/SixSphere/SelfWHRaise.lean) | `self_wh_raise`, `self_wh_lower` |
| [SelfWHRaising](HarmonicMap/SixSphere/SelfWHRaising.lean) | `self_wh_raising`, `self_wh_weights` |
| [SelfWHReflect](HarmonicMap/SixSphere/SelfWHReflect.lean) | `self_wh_reflect` |
| [SelfWHRemaining](HarmonicMap/SixSphere/SelfWHRemaining.lean) | `self_wh_remaining` |
| [SelfWHRotation](HarmonicMap/SixSphere/SelfWHRotation.lean) | `self_wh_rotation` |
| [SelfWHRotationIntegral](HarmonicMap/SixSphere/SelfWHRotationIntegral.lean) | `self_wh_rotation_integral` |
| [SelfWHRound](HarmonicMap/SixSphere/SelfWHRound.lean) | `self_wh_round` |
| [SelfWHScalar](HarmonicMap/SixSphere/SelfWHScalar.lean) | `self_wh_scalar_with_charge`, `self_wh_scalar` |
| [SelfWHSeven](HarmonicMap/SixSphere/SelfWHSeven.lean) | `self_wh_seven` |
| [SelfWHShift](HarmonicMap/SixSphere/SelfWHShift.lean) | `self_wh_shift` |
| [SelfWHSixCapEB](HarmonicMap/SixSphere/SelfWHSixCapEB.lean) | `self_wh_six_cap_eb` |
| [SelfWHSixCapEV](HarmonicMap/SixSphere/SelfWHSixCapEV.lean) | `self_wh_six_cap_ev` |
| [SelfWHSixCapOBB](HarmonicMap/SixSphere/SelfWHSixCapOBB.lean) | `self_wh_six_cap_obb` |
| [SelfWHSixCapOBV](HarmonicMap/SixSphere/SelfWHSixCapOBV.lean) | `self_wh_six_cap_obv` |
| [SelfWHSixCapOVB](HarmonicMap/SixSphere/SelfWHSixCapOVB.lean) | `self_wh_six_cap_ovb` |
| [SelfWHSixCapOVV](HarmonicMap/SixSphere/SelfWHSixCapOVV.lean) | `self_wh_six_cap_ovv` |
| [SelfWHSixCauchy](HarmonicMap/SixSphere/SelfWHSixCauchy.lean) | `self_wh_six_cauchy` |
| [SelfWHSixContinuous](HarmonicMap/SixSphere/SelfWHSixContinuous.lean) | `self_wh_six_continuous` |
| [SelfWHSixCost](HarmonicMap/SixSphere/SelfWHSixCost.lean) | `self_wh_six_cost_even`, `self_wh_six_cost_odd` |
| [SelfWHSixEB](HarmonicMap/SixSphere/SelfWHSixEB.lean) | `self_wh_six_eb` |
| [SelfWHSixEntryEven](HarmonicMap/SixSphere/SelfWHSixEntryEven.lean) | `self_wh_six_entry_even` |
| [SelfWHSixEntryOdd](HarmonicMap/SixSphere/SelfWHSixEntryOdd.lean) | `self_wh_six_entry_odd` |
| [SelfWHSixEV](HarmonicMap/SixSphere/SelfWHSixEV.lean) | `self_wh_six_ev` |
| [SelfWHSixEval](HarmonicMap/SixSphere/SelfWHSixEval.lean) | `self_wh_six_eval` |
| [SelfWHSixEven](HarmonicMap/SixSphere/SelfWHSixEven.lean) | `self_wh_six_even` |
| [SelfWHSixExpandEven](HarmonicMap/SixSphere/SelfWHSixExpandEven.lean) | `self_wh_six_expand_even` |
| [SelfWHSixExpandOdd](HarmonicMap/SixSphere/SelfWHSixExpandOdd.lean) | `self_wh_six_expand_odd` |
| [SelfWHSixLift](HarmonicMap/SixSphere/SelfWHSixLift.lean) | `self_wh_six_lift`, `self_wh_six_lift_inner` |
| [SelfWHSixLinkEven](HarmonicMap/SixSphere/SelfWHSixLinkEven.lean) | `self_wh_six_link_even` |
| [SelfWHSixLinkOdd](HarmonicMap/SixSphere/SelfWHSixLinkOdd.lean) | `self_wh_six_link_odd` |
| [SelfWHSixMain](HarmonicMap/SixSphere/SelfWHSixMain.lean) | `self_wh_six_main` |
| [SelfWHSixOBB](HarmonicMap/SixSphere/SelfWHSixOBB.lean) | `self_wh_six_obb` |
| [SelfWHSixOBV](HarmonicMap/SixSphere/SelfWHSixOBV.lean) | `self_wh_six_obv` |
| [SelfWHSixOdd](HarmonicMap/SixSphere/SelfWHSixOdd.lean) | `self_wh_six_odd` |
| [SelfWHSixOVB](HarmonicMap/SixSphere/SelfWHSixOVB.lean) | `self_wh_six_ovb` |
| [SelfWHSixOVV](HarmonicMap/SixSphere/SelfWHSixOVV.lean) | `self_wh_six_ovv` |
| [SelfWHSixPair](HarmonicMap/SixSphere/SelfWHSixPair.lean) | `self_wh_six_pair` |
| [SelfWHSixRemove](HarmonicMap/SixSphere/SelfWHSixRemove.lean) | `self_wh_six_remove` |
| [SelfWHSixSourceEven](HarmonicMap/SixSphere/SelfWHSixSourceEven.lean) | `self_wh_six_source_even` |
| [SelfWHSixSourceOdd](HarmonicMap/SixSphere/SelfWHSixSourceOdd.lean) | `self_wh_six_source_odd` |
| [SelfWHSixSplit](HarmonicMap/SixSphere/SelfWHSixSplit.lean) | `self_wh_six_split` |
| [SelfWHSixSumEven](HarmonicMap/SixSphere/SelfWHSixSumEven.lean) | `self_wh_six_sum_even` |
| [SelfWHSixSumOdd](HarmonicMap/SixSphere/SelfWHSixSumOdd.lean) | `self_wh_six_sum_odd` |
| [SelfWHSixTail](HarmonicMap/SixSphere/SelfWHSixTail.lean) | `self_wh_six_tail` |
| [SelfWHSmall](HarmonicMap/SixSphere/SelfWHSmall.lean) | `self_wh_small` |
| [SelfWHStart](HarmonicMap/SixSphere/SelfWHStart.lean) | `self_wh_start`, `self_wh_radius` |
| [SelfWHStep](HarmonicMap/SixSphere/SelfWHStep.lean) | `self_wh_step` |
| [SelfWHStrongIntegral](HarmonicMap/SixSphere/SelfWHStrongIntegral.lean) | `self_wh_strong_integral` |
| [SelfWHStrongTail](HarmonicMap/SixSphere/SelfWHStrongTail.lean) | `self_wh_strong_tail` |
| [SelfWHSum](HarmonicMap/SixSphere/SelfWHSum.lean) | `self_wh_sum_with_charge`, `self_wh_sum` |
| [SelfWHTail](HarmonicMap/SixSphere/SelfWHTail.lean) | `self_wh_tail` |
| [SelfWHTailSum](HarmonicMap/SixSphere/SelfWHTailSum.lean) | `self_wh_tail_sum` |
| [SelfWHTen](HarmonicMap/SixSphere/SelfWHTen.lean) | `self_wh_ten` |
| [SelfWHTenAxial](HarmonicMap/SixSphere/SelfWHTenAxial.lean) | `self_wh_ten_axial` |
| [SelfWHTenCoefficients](HarmonicMap/SixSphere/SelfWHTenCoefficients.lean) | `self_wh_ten_coefficients` |
| [SelfWHTenCoordinates](HarmonicMap/SixSphere/SelfWHTenCoordinates.lean) | `self_wh_ten_coordinates`, `self_wh_ten_dual`, `self_wh_ten_rho` |
| [SelfWHTenDiagonal](HarmonicMap/SixSphere/SelfWHTenDiagonal.lean) | `self_wh_ten_diagonal` |
| [SelfWHTenExpand](HarmonicMap/SixSphere/SelfWHTenExpand.lean) | `self_wh_ten_expand` |
| [SelfWHTenForm](HarmonicMap/SixSphere/SelfWHTenForm.lean) | `self_wh_ten_form` |
| [SelfWHTenMinorsEven](HarmonicMap/SixSphere/SelfWHTenMinorsEven.lean) | `self_wh_ten_minors_even` |
| [SelfWHTenMinorsFirst](HarmonicMap/SixSphere/SelfWHTenMinorsFirst.lean) | `self_wh_ten_minors_first` |
| [SelfWHTenMinorsOdd](HarmonicMap/SixSphere/SelfWHTenMinorsOdd.lean) | `self_wh_ten_minors_odd` |
| [SelfWHTenMinorsSecond](HarmonicMap/SixSphere/SelfWHTenMinorsSecond.lean) | `self_wh_ten_minors_second` |
| [SelfWHTenMixed](HarmonicMap/SixSphere/SelfWHTenMixed.lean) | `self_wh_ten_mixed` |
| [SelfWHTenSquares](HarmonicMap/SixSphere/SelfWHTenSquares.lean) | `self_wh_ten_squares` |
| [SelfWHTenStar](HarmonicMap/SixSphere/SelfWHTenStar.lean) | `self_wh_ten_star` |
| [SelfWHTenWeak](HarmonicMap/SixSphere/SelfWHTenWeak.lean) | `self_wh_ten_weak` |
| [SelfWHTest](HarmonicMap/SixSphere/SelfWHTest.lean) | `self_wh_test` |
| [SelfWHTrace](HarmonicMap/SixSphere/SelfWHTrace.lean) | `self_wh_trace` |
| [SelfWHVectorIntegral](HarmonicMap/SixSphere/SelfWHVectorIntegral.lean) | `self_wh_vector_integral` |
| [SelfWHVectorLink](HarmonicMap/SixSphere/SelfWHVectorLink.lean) | `self_wh_vector_link` |
| [SelfWHVectorSeries](HarmonicMap/SixSphere/SelfWHVectorSeries.lean) | `self_wh_vector_series` |
| [SelfWHWeak](HarmonicMap/SixSphere/SelfWHWeak.lean) | `self_wh_weak` |
| [SelfWHZonal](HarmonicMap/SixSphere/SelfWHZonal.lean) | `self_wh_zonal` |
| [SelfWJAngular](HarmonicMap/SixSphere/SelfWJAngular.lean) | `self_wj_angular` |
| [SelfWJBalance](HarmonicMap/SixSphere/SelfWJBalance.lean) | `self_wj_balance` |
| [SelfWJBand](HarmonicMap/SixSphere/SelfWJBand.lean) | `self_wj_band` |
| [SelfWJBase](HarmonicMap/SixSphere/SelfWJBase.lean) | `self_wj_base` |
| [SelfWJCentered](HarmonicMap/SixSphere/SelfWJCentered.lean) | `self_wj_centered` |
| [SelfWJCharges](HarmonicMap/SixSphere/SelfWJCharges.lean) | `self_wj_charges` |
| [SelfWJCoordinates](HarmonicMap/SixSphere/SelfWJCoordinates.lean) | `self_wj_coordinates` |
| [SelfWJDecomposition](HarmonicMap/SixSphere/SelfWJDecomposition.lean) | `self_wj_decomposition` |
| [SelfWJDual](HarmonicMap/SixSphere/SelfWJDual.lean) | `self_wj_dual` |
| [SelfWJEarly](HarmonicMap/SixSphere/SelfWJEarly.lean) | `self_wj_b_first`, `self_wj_a_second`, `self_wj_b_second`, `self_wj_a_third`, `self_wj_b_third` |
| [SelfWJEnergy](HarmonicMap/SixSphere/SelfWJEnergy.lean) | `self_wj_energy` |
| [SelfWJEquator](HarmonicMap/SixSphere/SelfWJEquator.lean) | `self_wj_equator` |
| [SelfWJExchange](HarmonicMap/SixSphere/SelfWJExchange.lean) | `self_wj_exchange` |
| [SelfWJExpansion](HarmonicMap/SixSphere/SelfWJExpansion.lean) | `self_wj_expansion` |
| [SelfWJHigh](HarmonicMap/SixSphere/SelfWJHigh.lean) | `self_wj_high`, `self_wj_three` |
| [SelfWJIntegrable](HarmonicMap/SixSphere/SelfWJIntegrable.lean) | `self_wj_integrable` |
| [SelfWJLate](HarmonicMap/SixSphere/SelfWJLate.lean) | `self_wj_at_seventy`, `self_wj_at_seventy_five`, `self_wj_at_eighty`, `self_wj_at_eighty_five`, `self_wj_at_ninety` |
| [SelfWJLink](HarmonicMap/SixSphere/SelfWJLink.lean) | `self_wj_link` |
| [SelfWJLow](HarmonicMap/SixSphere/SelfWJLow.lean) | `self_wj_low` |
| [SelfWJLowPairs](HarmonicMap/SixSphere/SelfWJLowPairs.lean) | `self_wj_low_pairs` |
| [SelfWJMiddle](HarmonicMap/SixSphere/SelfWJMiddle.lean) | `self_wj_a_fourth`, `self_wj_a_fifth`, `self_wj_at_sixty`, `self_wj_at_sixty_five` |
| [SelfWJNormalize](HarmonicMap/SixSphere/SelfWJNormalize.lean) | `self_wj_normalize` |
| [SelfWJOdd](HarmonicMap/SixSphere/SelfWJOdd.lean) | `self_wj_odd` |
| [SelfWJOddLink](HarmonicMap/SixSphere/SelfWJOddLink.lean) | `self_wj_odd_link` |
| [SelfWJParseval](HarmonicMap/SixSphere/SelfWJParseval.lean) | `self_wj_residual`, `self_wj_parseval` |
| [SelfWJQuadratic](HarmonicMap/SixSphere/SelfWJQuadratic.lean) | `self_wj_quadratic` |
| [SelfWJRadial](HarmonicMap/SixSphere/SelfWJRadial.lean) | `self_wj_radial` |
| [SelfWJSeries](HarmonicMap/SixSphere/SelfWJSeries.lean) | `self_wj_series` |
| [SelfWJSlice](HarmonicMap/SixSphere/SelfWJSlice.lean) | `self_wj_slice` |
| [SelfWJTail](HarmonicMap/SixSphere/SelfWJTail.lean) | `self_wj_tail` |
| [SelfWJTwo](HarmonicMap/SixSphere/SelfWJTwo.lean) | `self_wj_two`, `self_wj_refined` |
| [SelfWJUniform](HarmonicMap/SixSphere/SelfWJUniform.lean) | `self_wj_global`, `self_wj_weight`, `self_wj_a_first` |
| [SelfWJUpper](HarmonicMap/SixSphere/SelfWJUpper.lean) | `self_wj_upper` |
| [SelfWRApplied](HarmonicMap/SixSphere/SelfWRApplied.lean) | `self_wr_applied` |
| [SelfWRBessel](HarmonicMap/SixSphere/SelfWRBessel.lean) | `self_wr_energy_integrable`, `self_wr_bessel` |
| [SelfWRBound](HarmonicMap/SixSphere/SelfWRBound.lean) | `self_wr_bound` |
| [SelfWRChain](HarmonicMap/SixSphere/SelfWRChain.lean) | `self_wr_chain` |
| [SelfWRCost](HarmonicMap/SixSphere/SelfWRCost.lean) | `self_wr_cost`, `self_wr_cost_zero` |
| [SelfWRDerivative](HarmonicMap/SixSphere/SelfWRDerivative.lean) | `self_wr_derivative` |
| [SelfWREven](HarmonicMap/SixSphere/SelfWREven.lean) | `self_wr_even` |
| [SelfWREvenBand](HarmonicMap/SixSphere/SelfWREvenBand.lean) | `self_wr_even_band` |
| [SelfWREvenForm](HarmonicMap/SixSphere/SelfWREvenForm.lean) | `self_wr_even_form` |
| [SelfWREvenPivot](HarmonicMap/SixSphere/SelfWREvenPivot.lean) | `self_wr_even_low`, `self_wr_even_pivot` |
| [SelfWREvenRows](HarmonicMap/SixSphere/SelfWREvenRows.lean) | `self_wr_even_rows` |
| [SelfWRFive](HarmonicMap/SixSphere/SelfWRFive.lean) | `self_wr_five` |
| [SelfWRFiveApplied](HarmonicMap/SixSphere/SelfWRFiveApplied.lean) | `self_wr_five_applied` |
| [SelfWRFiveBase](HarmonicMap/SixSphere/SelfWRFiveBase.lean) | `self_wr_five_base` |
| [SelfWRFiveCharge](HarmonicMap/SixSphere/SelfWRFiveCharge.lean) | `self_wr_five_charge` |
| [SelfWRFiveCost](HarmonicMap/SixSphere/SelfWRFiveCost.lean) | `self_wr_five_cost` |
| [SelfWRFiveGram](HarmonicMap/SixSphere/SelfWRFiveGram.lean) | `self_wr_five_gram` |
| [SelfWRFiveIntegral](HarmonicMap/SixSphere/SelfWRFiveIntegral.lean) | `self_wr_five_integral` |
| [SelfWRFiveLow](HarmonicMap/SixSphere/SelfWRFiveLow.lean) | `self_wr_five_low` |
| [SelfWRFiveMixed](HarmonicMap/SixSphere/SelfWRFiveMixed.lean) | `self_wr_five_projected`, `self_wr_five_mixed` |
| [SelfWRFivePair](HarmonicMap/SixSphere/SelfWRFivePair.lean) | `self_wr_five_pair` |
| [SelfWRFivePositive](HarmonicMap/SixSphere/SelfWRFivePositive.lean) | `self_wr_five_positive` |
| [SelfWRFivePrice](HarmonicMap/SixSphere/SelfWRFivePrice.lean) | `self_wr_five_price` |
| [SelfWRFiveRearrange](HarmonicMap/SixSphere/SelfWRFiveRearrange.lean) | `self_wr_five_rearrange` |
| [SelfWRFiveResidual](HarmonicMap/SixSphere/SelfWRFiveResidual.lean) | `self_wr_five_residual` |
| [SelfWRFlux](HarmonicMap/SixSphere/SelfWRFlux.lean) | `self_wr_flux` |
| [SelfWRFourApplied](HarmonicMap/SixSphere/SelfWRFourApplied.lean) | `self_wr_four_applied` |
| [SelfWRFourBernstein](HarmonicMap/SixSphere/SelfWRFourBernstein.lean) | `self_wr_four_bernstein` |
| [SelfWRFourBlock](HarmonicMap/SixSphere/SelfWRFourBlock.lean) | `self_wr_four_block` |
| [SelfWRFourBound](HarmonicMap/SixSphere/SelfWRFourBound.lean) | `self_wr_four_bound` |
| [SelfWRFourCentered](HarmonicMap/SixSphere/SelfWRFourCentered.lean) | `self_wr_four_centered` |
| [SelfWRFourCollect](HarmonicMap/SixSphere/SelfWRFourCollect.lean) | `self_wr_four_collect` |
| [SelfWRFourD](HarmonicMap/SixSphere/SelfWRFourD.lean) | `self_wr_four_d` |
| [SelfWRFourDual](HarmonicMap/SixSphere/SelfWRFourDual.lean) | `self_wr_dual`, `self_wr_four_dual` |
| [SelfWRFourEven](HarmonicMap/SixSphere/SelfWRFourEven.lean) | `self_wr_four_even` |
| [SelfWRFourIntegral](HarmonicMap/SixSphere/SelfWRFourIntegral.lean) | `self_wr_four_integral` |
| [SelfWRFourLow](HarmonicMap/SixSphere/SelfWRFourLow.lean) | `self_wr_four_losses`, `self_wr_four_low` |
| [SelfWRFourMatched](HarmonicMap/SixSphere/SelfWRFourMatched.lean) | `self_wr_four_budget`, `self_wr_four_matched` |
| [SelfWRFourMatrix](HarmonicMap/SixSphere/SelfWRFourMatrix.lean) | `self_wr_four_matrix` |
| [SelfWRFourOdd](HarmonicMap/SixSphere/SelfWRFourOdd.lean) | `self_wr_four_odd` |
| [SelfWRFourPay](HarmonicMap/SixSphere/SelfWRFourPay.lean) | `self_wr_four_axial`, `self_wr_four_transverse` |
| [SelfWRFourPoint](HarmonicMap/SixSphere/SelfWRFourPoint.lean) | `self_wr_four_point` |
| [SelfWRFourPolynomial](HarmonicMap/SixSphere/SelfWRFourPolynomial.lean) | `self_wr_four_polynomial` |
| [SelfWRFourProfiles](HarmonicMap/SixSphere/SelfWRFourProfiles.lean) | `self_wr_four_profiles` |
| [SelfWRFourProjected](HarmonicMap/SixSphere/SelfWRFourProjected.lean) | `self_wr_four_projected` |
| [SelfWRFourProjection](HarmonicMap/SixSphere/SelfWRFourProjection.lean) | `self_wr_four_projection`, `self_wr_four_radius` |
| [SelfWRFourSchur](HarmonicMap/SixSphere/SelfWRFourSchur.lean) | `self_wr_four_schur` |
| [SelfWRFourSquare](HarmonicMap/SixSphere/SelfWRFourSquare.lean) | `self_wr_four_linear`, `self_wr_four_moment`, `self_wr_four_square` |
| [SelfWRFourTerms](HarmonicMap/SixSphere/SelfWRFourTerms.lean) | `self_wr_four_terms` |
| [SelfWRFourTrace](HarmonicMap/SixSphere/SelfWRFourTrace.lean) | `self_wr_four_trace` |
| [SelfWRIntegrable](HarmonicMap/SixSphere/SelfWRIntegrable.lean) | `self_wr_integrable` |
| [SelfWRIntegral](HarmonicMap/SixSphere/SelfWRIntegral.lean) | `self_wr_moment`, `self_wr_polynomial_integral` |
| [SelfWRLimit](HarmonicMap/SixSphere/SelfWRLimit.lean) | `self_wr_limit` |
| [SelfWRLinear](HarmonicMap/SixSphere/SelfWRLinear.lean) | `self_wr_linear` |
| [SelfWRLow](HarmonicMap/SixSphere/SelfWRLow.lean) | `self_wr_low` |
| [SelfWRMean](HarmonicMap/SixSphere/SelfWRMean.lean) | `self_wr_mean` |
| [SelfWROdd](HarmonicMap/SixSphere/SelfWROdd.lean) | `self_wr_odd` |
| [SelfWROddBand](HarmonicMap/SixSphere/SelfWROddBand.lean) | `self_wr_odd_band` |
| [SelfWROddForm](HarmonicMap/SixSphere/SelfWROddForm.lean) | `self_wr_odd_form` |
| [SelfWROddPivot](HarmonicMap/SixSphere/SelfWROddPivot.lean) | `self_wr_odd_pivot` |
| [SelfWROddRows](HarmonicMap/SixSphere/SelfWROddRows.lean) | `self_wr_odd_rows` |
| [SelfWRODE](HarmonicMap/SixSphere/SelfWRODE.lean) | `self_wr_smooth`, `self_wr_ode` |
| [SelfWRParity](HarmonicMap/SixSphere/SelfWRParity.lean) | `self_wr_even_mass`, `self_wr_odd_mass` |
| [SelfWRPoint](HarmonicMap/SixSphere/SelfWRPoint.lean) | `self_wr_point`, `self_wr_tangent`, `self_wr_odd_point` |
| [SelfWRPolynomial](HarmonicMap/SixSphere/SelfWRPolynomial.lean) | `self_wr_polynomial` |
| [SelfWRPotential](HarmonicMap/SixSphere/SelfWRPotential.lean) | `self_wr_potential` |
| [SelfWRProfiles](HarmonicMap/SixSphere/SelfWRProfiles.lean) | `self_wr_profiles` |
| [SelfWRProjection](HarmonicMap/SixSphere/SelfWRProjection.lean) | `self_wr_projection` |
| [SelfWRRadius](HarmonicMap/SixSphere/SelfWRRadius.lean) | `self_wr_radius` |
| [SelfWRRegular](HarmonicMap/SixSphere/SelfWRRegular.lean) | `self_wr_regular` |
| [SelfWRRow](HarmonicMap/SixSphere/SelfWRRow.lean) | `self_wr_row` |
| [SelfWRSixEndpoints](HarmonicMap/SixSphere/SelfWRSixEndpoints.lean) | `self_wr_six_endpoints` |
| [SelfWRSixEval](HarmonicMap/SixSphere/SelfWRSixEval.lean) | `self_wr_six_eval_4`, `self_wr_six_eval_7`, `self_wr_six_eval_12` |
| [SelfWRSixInterpolate](HarmonicMap/SixSphere/SelfWRSixInterpolate.lean) | `self_wr_six_b_continuous`, `self_wr_six_interpolate` |
| [SelfWRSixLow](HarmonicMap/SixSphere/SelfWRSixLow.lean) | `self_wr_six_low` |
| [SelfWRSixLower](HarmonicMap/SixSphere/SelfWRSixLower.lean) | `self_wr_six_mean_zero`, `self_wr_six_moment_zero` |
| [SelfWRSixMoments](HarmonicMap/SixSphere/SelfWRSixMoments.lean) | `self_wr_six_average`, `self_wr_six_four` |
| [SelfWRSixNorm](HarmonicMap/SixSphere/SelfWRSixNorm.lean) | `self_wr_six_norm` |
| [SelfWRSixPairings](HarmonicMap/SixSphere/SelfWRSixPairings.lean) | `self_wr_six_pairings` |
| [SelfWRSixPivots](HarmonicMap/SixSphere/SelfWRSixPivots.lean) | `self_wr_six_quartic`, `self_wr_six_sextic_zero`, `self_wr_six_sextic_one` |
| [SelfWRSixPoint](HarmonicMap/SixSphere/SelfWRSixPoint.lean) | `self_wr_six_dual`, `self_wr_six_rows`, `self_wr_six_point` |
| [SelfWRSixProjection](HarmonicMap/SixSphere/SelfWRSixProjection.lean) | `self_wr_six_projection` |
| [SelfWRSixSquareEval](HarmonicMap/SixSphere/SelfWRSixSquareEval.lean) | `self_wr_six_square_eval` |
| [SelfWRSixSquareOne](HarmonicMap/SixSphere/SelfWRSixSquareOne.lean) | `self_wr_six_square_one` |
| [SelfWRSixSquareZero](HarmonicMap/SixSphere/SelfWRSixSquareZero.lean) | `self_wr_six_square_zero` |
| [SelfWRSixUpper](HarmonicMap/SixSphere/SelfWRSixUpper.lean) | `self_wr_six_mean_one`, `self_wr_six_moment_one` |
| [SelfWRSixWeighted](HarmonicMap/SixSphere/SelfWRSixWeighted.lean) | `self_wr_six_weight`, `self_wr_six_weighted` |
| [SelfWRSplit](HarmonicMap/SixSphere/SelfWRSplit.lean) | `self_wr_split` |
| [SelfWRTail](HarmonicMap/SixSphere/SelfWRTail.lean) | `self_wr_tail` |
| [SelfWRUpper](HarmonicMap/SixSphere/SelfWRUpper.lean) | `self_wr_upper` |
| [SelfWRWeight](HarmonicMap/SixSphere/SelfWRWeight.lean) | `self_wr_weight` |
| [SelfWSAdjacent](HarmonicMap/SixSphere/SelfWSAdjacent.lean) | `self_ws_adjacent` |
| [SelfWSAlternative](HarmonicMap/SixSphere/SelfWSAlternative.lean) | `isometry_or_four_g_self` |
| [SelfWSCollect](HarmonicMap/SixSphere/SelfWSCollect.lean) | `self_ws_collect`, `self_ws_center`, `self_ws_odd` |
| [SelfWSDensity](HarmonicMap/SixSphere/SelfWSDensity.lean) | `self_ws_density` |
| [SelfWSeven](HarmonicMap/SixSphere/SelfWSeven.lean) | `self_w_seven` |
| [SelfWSFiveTerms](HarmonicMap/SixSphere/SelfWSFiveTerms.lean) | `self_ws_five_terms` |
| [SelfWSFourG](HarmonicMap/SixSphere/SelfWSFourG.lean) | `self_ws_scale_pos`, `self_ws_four_g` |
| [SelfWSFrame](HarmonicMap/SixSphere/SelfWSFrame.lean) | `self_ws_frame` |
| [SelfWSFrameSum](HarmonicMap/SixSphere/SelfWSFrameSum.lean) | `self_ws_frame_sum` |
| [SelfWSInitial](HarmonicMap/SixSphere/SelfWSInitial.lean) | `self_ws_initial` |
| [SelfWSMatched](HarmonicMap/SixSphere/SelfWSMatched.lean) | `self_ws_matched` |
| [SelfWSMean](HarmonicMap/SixSphere/SelfWSMean.lean) | `self_ws_mean` |
| [SelfWSMixed](HarmonicMap/SixSphere/SelfWSMixed.lean) | `self_ws_mixed` |
| [SelfWSRadial](HarmonicMap/SixSphere/SelfWSRadial.lean) | `self_ws_radial` |
| [SelfWSRadialLink](HarmonicMap/SixSphere/SelfWSRadialLink.lean) | `self_ws_radial_link` |
| [SelfWSRemainder](HarmonicMap/SixSphere/SelfWSRemainder.lean) | `self_ws_remainder` |
| [SelfWSRestore](HarmonicMap/SixSphere/SelfWSRestore.lean) | `self_ws_restore` |
| [SelfWSRestoreSum](HarmonicMap/SixSphere/SelfWSRestoreSum.lean) | `self_ws_restore_sum` |
| [SelfWSRotation](HarmonicMap/SixSphere/SelfWSRotation.lean) | `self_ws_rotation` |
| [SelfWSSphereSplit](HarmonicMap/SixSphere/SelfWSSphereSplit.lean) | `self_ws_sphere_split` |
| [SelfWSSquare](HarmonicMap/SixSphere/SelfWSSquare.lean) | `self_ws_square` |
| [SelfWSSquareLink](HarmonicMap/SixSphere/SelfWSSquareLink.lean) | `self_ws_square_link` |
| [SelfWSTrial](HarmonicMap/SixSphere/SelfWSTrial.lean) | `self_ws_trial` |
| [SelfWSTrialSplit](HarmonicMap/SixSphere/SelfWSTrialSplit.lean) | `self_ws_trial_split`, `self_ws_trial_moment` |
| [SelfWSTrialStrong](HarmonicMap/SixSphere/SelfWSTrialStrong.lean) | `self_ws_trial_strong` |
| [SelfWSVariance](HarmonicMap/SixSphere/SelfWSVariance.lean) | `self_ws_variance` |
| [SelfWSWeak](HarmonicMap/SixSphere/SelfWSWeak.lean) | `self_ws_weak` |
| [SelfWZAdjacent](HarmonicMap/SixSphere/SelfWZAdjacent.lean) | `self_wz_adjacent` |
| [SelfWZAlgebra](HarmonicMap/SixSphere/SelfWZAlgebra.lean) | `self_wz_algebra` |
| [SelfWZAllocation](HarmonicMap/SixSphere/SelfWZAllocation.lean) | `self_wz_allocation` |
| [SelfWZAngular](HarmonicMap/SixSphere/SelfWZAngular.lean) | `self_wz_angular` |
| [SelfWZBalance](HarmonicMap/SixSphere/SelfWZBalance.lean) | `self_wz_balance` |
| [SelfWZCost](HarmonicMap/SixSphere/SelfWZCost.lean) | `self_wz_cost` |
| [SelfWZDiagonal](HarmonicMap/SixSphere/SelfWZDiagonal.lean) | `self_wz_diagonal` |
| [SelfWZDiagonalLink](HarmonicMap/SixSphere/SelfWZDiagonalLink.lean) | `self_wz_diagonal_link` |
| [SelfWZFirst](HarmonicMap/SixSphere/SelfWZFirst.lean) | `self_wz_first` |
| [SelfWZFive](HarmonicMap/SixSphere/SelfWZFive.lean) | `self_wz_five` |
| [SelfWZFour](HarmonicMap/SixSphere/SelfWZFour.lean) | `self_wz_four` |
| [SelfWZFrame](HarmonicMap/SixSphere/SelfWZFrame.lean) | `self_wz_frame` |
| [SelfWZHigher](HarmonicMap/SixSphere/SelfWZHigher.lean) | `self_wz_higher` |
| [SelfWZIntegrable](HarmonicMap/SixSphere/SelfWZIntegrable.lean) | `self_wz_integrable` |
| [SelfWZIntegral](HarmonicMap/SixSphere/SelfWZIntegral.lean) | `self_wz_integral` |
| [SelfWZJoint](HarmonicMap/SixSphere/SelfWZJoint.lean) | `self_wz_joint` |
| [SelfWZKinetic](HarmonicMap/SixSphere/SelfWZKinetic.lean) | `self_wz_kinetic` |
| [SelfWZLink](HarmonicMap/SixSphere/SelfWZLink.lean) | `self_wz_link` |
| [SelfWZMass](HarmonicMap/SixSphere/SelfWZMass.lean) | `self_wz_mass` |
| [SelfWZMatched](HarmonicMap/SixSphere/SelfWZMatched.lean) | `self_wz_matched` |
| [SelfWZMean](HarmonicMap/SixSphere/SelfWZMean.lean) | `self_wz_mean` |
| [SelfWZMeanCost](HarmonicMap/SixSphere/SelfWZMeanCost.lean) | `self_wz_mean_cost` |
| [SelfWZModel](HarmonicMap/SixSphere/SelfWZModel.lean) | `self_wz_model`, `self_wz_model_sum` |
| [SelfWZParity](HarmonicMap/SixSphere/SelfWZParity.lean) | `self_wz_parity` |
| [SelfWZPoint](HarmonicMap/SixSphere/SelfWZPoint.lean) | `self_wz_point` |
| [SelfWZRadial](HarmonicMap/SixSphere/SelfWZRadial.lean) | `self_wz_radial` |
| [SelfWZRaw](HarmonicMap/SixSphere/SelfWZRaw.lean) | `self_wz_raw` |
| [SelfWZRawIntegral](HarmonicMap/SixSphere/SelfWZRawIntegral.lean) | `self_wz_raw_integral` |
| [SelfWZRawLink](HarmonicMap/SixSphere/SelfWZRawLink.lean) | `self_wz_raw_link` |
| [SelfWZRemaining](HarmonicMap/SixSphere/SelfWZRemaining.lean) | `self_wz_remaining` |
| [SelfWZRestore](HarmonicMap/SixSphere/SelfWZRestore.lean) | `self_wz_restore` |
| [SelfWZRestoreSum](HarmonicMap/SixSphere/SelfWZRestoreSum.lean) | `self_wz_restore_sum` |
| [SelfWZSigned](HarmonicMap/SixSphere/SelfWZSigned.lean) | `self_wz_signed` |
| [SelfWZSources](HarmonicMap/SixSphere/SelfWZSources.lean) | `self_wz_sources` |
| [SelfWZSplit](HarmonicMap/SixSphere/SelfWZSplit.lean) | `self_wz_split` |
| [SelfWZSpread](HarmonicMap/SixSphere/SelfWZSpread.lean) | `self_wz_spread` |
| [SelfWZSum](HarmonicMap/SixSphere/SelfWZSum.lean) | `self_wz_sum`, `self_wz_merge` |
| [SelfWZTotal](HarmonicMap/SixSphere/SelfWZTotal.lean) | `self_wz_total` |
| [SelfWZTwoFee](HarmonicMap/SixSphere/SelfWZTwoFee.lean) | `self_wz_two_fee` |
| [SelfWZTwoStrong](HarmonicMap/SixSphere/SelfWZTwoStrong.lean) | `self_wz_two_strong` |
| [SelfWZZonal](HarmonicMap/SixSphere/SelfWZZonal.lean) | `self_wz_zonal` |
| [SelfXOAmount](HarmonicMap/SixSphere/SelfXOAmount.lean) | `self_xo_trace`, `self_xo_amount` |
| [SelfXOAtZero](HarmonicMap/SixSphere/SelfXOAtZero.lean) | `self_xo_at_zero` |
| [SelfXOBoundedPair](HarmonicMap/SixSphere/SelfXOBoundedPair.lean) | `self_xo_scalar_pair`, `self_xo_bounded_pair` |
| [SelfXOBudget](HarmonicMap/SixSphere/SelfXOBudget.lean) | `self_xo_budget`, `self_xo_chi` |
| [SelfXOCauchy](HarmonicMap/SixSphere/SelfXOCauchy.lean) | `self_xo_young`, `self_xo_cauchy` |
| [SelfXOCertificate](HarmonicMap/SixSphere/SelfXOCertificate.lean) | `self_xo_certificate` |
| [SelfXOCoefficients](HarmonicMap/SixSphere/SelfXOCoefficients.lean) | `self_xo_coefficients` |
| [SelfXOComparison](HarmonicMap/SixSphere/SelfXOComparison.lean) | `self_xo_comparison` |
| [SelfXOCross](HarmonicMap/SixSphere/SelfXOCross.lean) | `self_xo_cross` |
| [SelfXOCubic](HarmonicMap/SixSphere/SelfXOCubic.lean) | `self_xo_cubic` |
| [SelfXOCubicMoment](HarmonicMap/SixSphere/SelfXOCubicMoment.lean) | `self_xo_zonal_three`, `self_xo_cubic_moment` |
| [SelfXOCubicPrice](HarmonicMap/SixSphere/SelfXOCubicPrice.lean) | `self_xo_cubic_reserve`, `self_xo_cubic_rest` |
| [SelfXODual](HarmonicMap/SixSphere/SelfXODual.lean) | `self_xo_dual` |
| [SelfXOEven](HarmonicMap/SixSphere/SelfXOEven.lean) | `self_xo_even` |
| [SelfXOFourTwo](HarmonicMap/SixSphere/SelfXOFourTwo.lean) | `self_xo_four_two` |
| [SelfXOFourTwoEnergy](HarmonicMap/SixSphere/SelfXOFourTwoEnergy.lean) | `self_xo_four_two_energy` |
| [SelfXOGram](HarmonicMap/SixSphere/SelfXOGram.lean) | `self_xo_gram` |
| [SelfXOGramCross](HarmonicMap/SixSphere/SelfXOGramCross.lean) | `self_xo_gram_cross` |
| [SelfXOGramRows](HarmonicMap/SixSphere/SelfXOGramRows.lean) | `self_xo_gram_rows` |
| [SelfXOHeight](HarmonicMap/SixSphere/SelfXOHeight.lean) | `self_xo_height` |
| [SelfXOHq](HarmonicMap/SixSphere/SelfXOHq.lean) | `self_xo_hq` |
| [SelfXOIntegrable](HarmonicMap/SixSphere/SelfXOIntegrable.lean) | `self_xo_integrable` |
| [SelfXOLow](HarmonicMap/SixSphere/SelfXOLow.lean) | `self_xo_low` |
| [SelfXOLowBracket](HarmonicMap/SixSphere/SelfXOLowBracket.lean) | `self_xo_low_bracket` |
| [SelfXOLowCost](HarmonicMap/SixSphere/SelfXOLowCost.lean) | `self_xo_low_cost` |
| [SelfXOLowMixed](HarmonicMap/SixSphere/SelfXOLowMixed.lean) | `self_xo_low_mixed` |
| [SelfXOMatched](HarmonicMap/SixSphere/SelfXOMatched.lean) | `self_xo_matched` |
| [SelfXOMatchedGap](HarmonicMap/SixSphere/SelfXOMatchedGap.lean) | `self_xo_matched_gap` |
| [SelfXOMixedMass](HarmonicMap/SixSphere/SelfXOMixedMass.lean) | `self_xo_mixed_mass` |
| [SelfXOMoments](HarmonicMap/SixSphere/SelfXOMoments.lean) | `self_xo_moments` |
| [SelfXOOdd](HarmonicMap/SixSphere/SelfXOOdd.lean) | `self_xo_nodes`, `self_xo_odd` |
| [SelfXOOddLinear](HarmonicMap/SixSphere/SelfXOOddLinear.lean) | `self_xo_odd_linear` |
| [SelfXOOddPairing](HarmonicMap/SixSphere/SelfXOOddPairing.lean) | `self_xo_odd_pairing` |
| [SelfXOPairPrice](HarmonicMap/SixSphere/SelfXOPairPrice.lean) | `self_xo_pair_price` |
| [SelfXOPairs](HarmonicMap/SixSphere/SelfXOPairs.lean) | `self_xo_pairs` |
| [SelfXOPairSplit](HarmonicMap/SixSphere/SelfXOPairSplit.lean) | `self_xo_pair_split` |
| [SelfXOParity](HarmonicMap/SixSphere/SelfXOParity.lean) | `self_xo_parity` |
| [SelfXOPenalty](HarmonicMap/SixSphere/SelfXOPenalty.lean) | `self_xo_penalty` |
| [SelfXOPrices](HarmonicMap/SixSphere/SelfXOPrices.lean) | `self_xo_prices`, `self_xo_complete` |
| [SelfXOProduct](HarmonicMap/SixSphere/SelfXOProduct.lean) | `self_xo_product` |
| [SelfXOProductBound](HarmonicMap/SixSphere/SelfXOProductBound.lean) | `self_xo_product_bound` |
| [SelfXOProductSplit](HarmonicMap/SixSphere/SelfXOProductSplit.lean) | `self_xo_product_split` |
| [SelfXOProfiles](HarmonicMap/SixSphere/SelfXOProfiles.lean) | `self_xo_profiles` |
| [SelfXOProjected](HarmonicMap/SixSphere/SelfXOProjected.lean) | `self_xo_projected` |
| [SelfXOProjectionNorm](HarmonicMap/SixSphere/SelfXOProjectionNorm.lean) | `self_xo_projection_norm`, `self_xo_projection_constants` |
| [SelfXOProjectionPair](HarmonicMap/SixSphere/SelfXOProjectionPair.lean) | `self_xo_projection_pair` |
| [SelfXOQuartic](HarmonicMap/SixSphere/SelfXOQuartic.lean) | `self_xo_quartic` |
| [SelfXOReduce](HarmonicMap/SixSphere/SelfXOReduce.lean) | `self_xo_reduce` |
| [SelfXORemainder](HarmonicMap/SixSphere/SelfXORemainder.lean) | `self_xo_remainder` |
| [SelfXORetained](HarmonicMap/SixSphere/SelfXORetained.lean) | `self_xo_retained` |
| [SelfXOSecond](HarmonicMap/SixSphere/SelfXOSecond.lean) | `self_xo_second` |
| [SelfXOStrongMoments](HarmonicMap/SixSphere/SelfXOStrongMoments.lean) | `self_xo_strong_moments` |
| [SelfXOTail](HarmonicMap/SixSphere/SelfXOTail.lean) | `self_xo_tail`, `self_xo_tail_mass` |
| [SelfXOThreeTerms](HarmonicMap/SixSphere/SelfXOThreeTerms.lean) | `self_xo_three_terms` |
| [SelfXOWeak](HarmonicMap/SixSphere/SelfXOWeak.lean) | `self_xo_weak` |
| [SelfXOWeighted](HarmonicMap/SixSphere/SelfXOWeighted.lean) | `self_xo_weighted` |
| [SelfXOWeightedCharge](HarmonicMap/SixSphere/SelfXOWeightedCharge.lean) | `self_xo_weighted_charge` |
| [SelfXYCap](HarmonicMap/SixSphere/SelfXYCap.lean) | `self_xy_cap` |
| [SelfXYCapHeight](HarmonicMap/SixSphere/SelfXYCapHeight.lean) | `self_xy_cap_height` |
| [SelfXYCapIntegral](HarmonicMap/SixSphere/SelfXYCapIntegral.lean) | `self_xy_cap_integral` |
| [SelfXYCylinder](HarmonicMap/SixSphere/SelfXYCylinder.lean) | `self_xy_cylinder` |
| [SelfXYCylinderIntegrable](HarmonicMap/SixSphere/SelfXYCylinderIntegrable.lean) | `self_xy_cylinder_integrable` |
| [SelfXYDeficit](HarmonicMap/SixSphere/SelfXYDeficit.lean) | `self_xy_deficit` |
| [SelfXYOne](HarmonicMap/SixSphere/SelfXYOne.lean) | `self_xy_one` |
| [SelfXYOneAlgebra](HarmonicMap/SixSphere/SelfXYOneAlgebra.lean) | `self_xy_one_algebra` |
| [SelfXYOneAmbient](HarmonicMap/SixSphere/SelfXYOneAmbient.lean) | `self_xy_one_ambient` |
| [SelfXYOneBase](HarmonicMap/SixSphere/SelfXYOneBase.lean) | `self_xy_one_base` |
| [SelfXYOneBracket](HarmonicMap/SixSphere/SelfXYOneBracket.lean) | `self_xy_one_bracket` |
| [SelfXYOneCentered](HarmonicMap/SixSphere/SelfXYOneCentered.lean) | `self_xy_one_centered` |
| [SelfXYOneContinuous](HarmonicMap/SixSphere/SelfXYOneContinuous.lean) | `self_xy_one_continuous` |
| [SelfXYOneCost](HarmonicMap/SixSphere/SelfXYOneCost.lean) | `self_xy_one_cost` |
| [SelfXYOneCosts](HarmonicMap/SixSphere/SelfXYOneCosts.lean) | `self_xy_one_norm`, `self_xy_one_average` |
| [SelfXYOneCovariance](HarmonicMap/SixSphere/SelfXYOneCovariance.lean) | `self_xy_one_covariance`, `self_xy_one_covariance_radial` |
| [SelfXYOneDensity](HarmonicMap/SixSphere/SelfXYOneDensity.lean) | `self_xy_one_density` |
| [SelfXYOneDerivative](HarmonicMap/SixSphere/SelfXYOneDerivative.lean) | `self_xy_one_derivative` |
| [SelfXYOneHigh](HarmonicMap/SixSphere/SelfXYOneHigh.lean) | `self_xy_one_high` |
| [SelfXYOneIntegrable](HarmonicMap/SixSphere/SelfXYOneIntegrable.lean) | `self_xy_one_integrable` |
| [SelfXYOneLast](HarmonicMap/SixSphere/SelfXYOneLast.lean) | `self_xy_one_last` |
| [SelfXYOneLow](HarmonicMap/SixSphere/SelfXYOneLow.lean) | `self_xy_one_low` |
| [SelfXYOneMatched](HarmonicMap/SixSphere/SelfXYOneMatched.lean) | `self_xy_one_matched` |
| [SelfXYOneMean](HarmonicMap/SixSphere/SelfXYOneMean.lean) | `self_xy_one_parameters`, `self_xy_one_mean` |
| [SelfXYOneNorms](HarmonicMap/SixSphere/SelfXYOneNorms.lean) | `self_xy_one_norms` |
| [SelfXYOnePairing](HarmonicMap/SixSphere/SelfXYOnePairing.lean) | `self_xy_one_pairing` |
| [SelfXYOneParity](HarmonicMap/SixSphere/SelfXYOneParity.lean) | `self_xy_one_parity` |
| [SelfXYOneProfile](HarmonicMap/SixSphere/SelfXYOneProfile.lean) | `self_xy_one_profile` |
| [SelfXYOneProject](HarmonicMap/SixSphere/SelfXYOneProject.lean) | `self_xy_one_project_norm`, `self_xy_one_project` |
| [SelfXYOneRadial](HarmonicMap/SixSphere/SelfXYOneRadial.lean) | `self_xy_one_radial` |
| [SelfXYOneSlice](HarmonicMap/SixSphere/SelfXYOneSlice.lean) | `self_xy_one_slice` |
| [SelfXYOneSliceCost](HarmonicMap/SixSphere/SelfXYOneSliceCost.lean) | `self_xy_one_slice_cost`, `self_xy_one_slice_avg` |
| [SelfXYOneSquare](HarmonicMap/SixSphere/SelfXYOneSquare.lean) | `self_xy_one_pair`, `self_xy_one_square` |
| [SelfXYOneTrace](HarmonicMap/SixSphere/SelfXYOneTrace.lean) | `self_xy_one_trace` |
| [SelfXYOneTraceBasis](HarmonicMap/SixSphere/SelfXYOneTraceBasis.lean) | `self_xy_one_trace_basis` |
| [SelfXYOneTraceShift](HarmonicMap/SixSphere/SelfXYOneTraceShift.lean) | `self_xy_one_trace_shift` |
| [SelfXYOneTransfer](HarmonicMap/SixSphere/SelfXYOneTransfer.lean) | `self_xy_one_transfer` |
| [SelfXYOneTriangle](HarmonicMap/SixSphere/SelfXYOneTriangle.lean) | `self_xy_one_triangle` |
| [SelfXYOneVariance](HarmonicMap/SixSphere/SelfXYOneVariance.lean) | `self_xy_one_variance`, `self_xy_one_variance_sq` |
| [SelfXYOneVector](HarmonicMap/SixSphere/SelfXYOneVector.lean) | `self_xy_one_vector` |
| [SelfXYThreeJoin](HarmonicMap/SixSphere/SelfXYThreeJoin.lean) | `self_xy_three_join` |
| [SelfXYThreeMass](HarmonicMap/SixSphere/SelfXYThreeMass.lean) | `self_xy_three_mass` |
| [SelfXYThreeMatched](HarmonicMap/SixSphere/SelfXYThreeMatched.lean) | `self_xy_three_matched` |
| [SelfXYThreePrice](HarmonicMap/SixSphere/SelfXYThreePrice.lean) | `self_xy_three_ratio`, `self_xy_three_price` |
| [SelfXYThreeRadial](HarmonicMap/SixSphere/SelfXYThreeRadial.lean) | `self_xy_three_radial` |
| [SelfXYTwo](HarmonicMap/SixSphere/SelfXYTwo.lean) | `self_xy_two_unit` |
| [SelfXYTwoContract](HarmonicMap/SixSphere/SelfXYTwoContract.lean) | `self_xy_two_contract` |
| [SelfXYTwoEnergy](HarmonicMap/SixSphere/SelfXYTwoEnergy.lean) | `self_xy_two_energy` |
| [SelfXYTwoField](HarmonicMap/SixSphere/SelfXYTwoField.lean) | `self_xy_two_field` |
| [SelfXYTwoFirst](HarmonicMap/SixSphere/SelfXYTwoFirst.lean) | `self_xy_two_first`, `self_xy_two_linear` |
| [SelfXYTwoInputs](HarmonicMap/SixSphere/SelfXYTwoInputs.lean) | `self_xy_two_inputs` |
| [SelfXYTwoMass](HarmonicMap/SixSphere/SelfXYTwoMass.lean) | `self_xy_two_mass` |
| [SelfXYTwoPair](HarmonicMap/SixSphere/SelfXYTwoPair.lean) | `self_xy_two_pair` |
| [SelfXYTwoPrice](HarmonicMap/SixSphere/SelfXYTwoPrice.lean) | `self_xy_two_nonneg`, `self_xy_two_price` |
| [SelfXYTwoProduct](HarmonicMap/SixSphere/SelfXYTwoProduct.lean) | `self_xy_two_product` |
| [SelfXYTwoProject](HarmonicMap/SixSphere/SelfXYTwoProject.lean) | `self_xy_two_project` |
| [SelfXYTwoReindex](HarmonicMap/SixSphere/SelfXYTwoReindex.lean) | `self_xy_two_reindex` |
| [SelfXYTwoRotation](HarmonicMap/SixSphere/SelfXYTwoRotation.lean) | `self_xy_two_rotation` |
| [SelfXYTwoScalar](HarmonicMap/SixSphere/SelfXYTwoScalar.lean) | `self_xy_two_scalar` |
| [SelfXYTwoScaled](HarmonicMap/SixSphere/SelfXYTwoScaled.lean) | `self_xy_two` |
| [SelfXYTwoSteps](HarmonicMap/SixSphere/SelfXYTwoSteps.lean) | `self_xy_two_steps`, `self_xy_two_lower`, `self_xy_two_zero`, `self_xy_two_succ` |
| [SelfXYTwoSum](HarmonicMap/SixSphere/SelfXYTwoSum.lean) | `self_xy_two_sum` |
| [SelfXYTwoWeighted](HarmonicMap/SixSphere/SelfXYTwoWeighted.lean) | `self_xy_two_weighted` |
| [SelfZA](HarmonicMap/SixSphere/SelfZA.lean) | `self_za` |
| [SelfZAbsorbed](HarmonicMap/SixSphere/SelfZAbsorbed.lean) | `self_z_absorbed` |
| [SelfZAdjacent](HarmonicMap/SixSphere/SelfZAdjacent.lean) | `self_z_adjacent` |
| [SelfZAdjusted](HarmonicMap/SixSphere/SelfZAdjusted.lean) | `self_z_adjusted_gc` |
| [SelfZARow](HarmonicMap/SixSphere/SelfZARow.lean) | `self_z_factor`, `self_za_row` |
| [SelfZAxis](HarmonicMap/SixSphere/SelfZAxis.lean) | `self_z_axis` |
| [SelfZB](HarmonicMap/SixSphere/SelfZB.lean) | `self_zb` |
| [SelfZC](HarmonicMap/SixSphere/SelfZC.lean) | `self_zc_complete`, `self_zc_monotone`, `self_zc` |
| [SelfZComparison](HarmonicMap/SixSphere/SelfZComparison.lean) | `self_z_comparison` |
| [SelfZCost](HarmonicMap/SixSphere/SelfZCost.lean) | `self_z_centered_bound`, `self_z_cost`, `self_z_cost_first` |
| [SelfZCurrent](HarmonicMap/SixSphere/SelfZCurrent.lean) | `self_z_current`, `self_z_current_single` |
| [SelfZDHigh](HarmonicMap/SixSphere/SelfZDHigh.lean) | `self_zd_high_bound` |
| [SelfZE](HarmonicMap/SixSphere/SelfZE.lean) | `self_ze` |
| [SelfZEMoments](HarmonicMap/SixSphere/SelfZEMoments.lean) | `self_ze_moments` |
| [SelfZEPair](HarmonicMap/SixSphere/SelfZEPair.lean) | `self_ze_pair` |
| [SelfZEven](HarmonicMap/SixSphere/SelfZEven.lean) | `z_even_bessel`, `self_z_even` |
| [SelfZEvenSum](HarmonicMap/SixSphere/SelfZEvenSum.lean) | `self_z_even_sum` |
| [SelfZFirst](HarmonicMap/SixSphere/SelfZFirst.lean) | `self_z_first_projection_cost` |
| [SelfZFM](HarmonicMap/SixSphere/SelfZFM.lean) | `self_z_mean_linear` |
| [SelfZGain](HarmonicMap/SixSphere/SelfZGain.lean) | `self_z_gain` |
| [SelfZHeight](HarmonicMap/SixSphere/SelfZHeight.lean) | `self_z_height`, `self_z_mean_coeff` |
| [SelfZHigh](HarmonicMap/SixSphere/SelfZHigh.lean) | `self_z_high` |
| [SelfZLeading](HarmonicMap/SixSphere/SelfZLeading.lean) | `self_z_radius`, `self_z_leading` |
| [SelfZLinear](HarmonicMap/SixSphere/SelfZLinear.lean) | `self_z_linear` |
| [SelfZMean](HarmonicMap/SixSphere/SelfZMean.lean) | `self_z_mean` |
| [SelfZMeanGain](HarmonicMap/SixSphere/SelfZMeanGain.lean) | `self_z_mean_gain` |
| [SelfZonalApprox](HarmonicMap/SixSphere/SelfZonalApprox.lean) | `self_zonal_approx` |
| [SelfZonalBasic](HarmonicMap/SixSphere/SelfZonalBasic.lean) | `self_zonal_c_pos`, `self_zonal_c_sq`, `self_zonal_step`, `self_zonal_continuous` |
| [SelfZonalByParts](HarmonicMap/SixSphere/SelfZonalByParts.lean) | `self_zonal_by_parts` |
| [SelfZonalClosed](HarmonicMap/SixSphere/SelfZonalClosed.lean) | `self_zonal_closed` |
| [SelfZonalCoeff](HarmonicMap/SixSphere/SelfZonalCoeff.lean) | `self_zonal_integrable`, `self_zonal_linear`, `self_zonal_mul`, `self_zonal_symm` |
| [SelfZonalDense](HarmonicMap/SixSphere/SelfZonalDense.lean) | `self_zonal_dense` |
| [SelfZonalDerivative](HarmonicMap/SixSphere/SelfZonalDerivative.lean) | `self_zonal_derivative` |
| [SelfZonalER](HarmonicMap/SixSphere/SelfZonalER.lean) | `self_zonal_er`, `self_zonal_odd_remainder` |
| [SelfZonalFactor](HarmonicMap/SixSphere/SelfZonalFactor.lean) | `self_zonal_factor` |
| [SelfZonalFirst](HarmonicMap/SixSphere/SelfZonalFirst.lean) | `self_zonal_first` |
| [SelfZonalIBP](HarmonicMap/SixSphere/SelfZonalIBP.lean) | `self_zonal_ibp` |
| [SelfZonalLow](HarmonicMap/SixSphere/SelfZonalLow.lean) | `self_zonal_low`, `self_zonal_projected`, `self_zonal_perp` |
| [SelfZonalMass](HarmonicMap/SixSphere/SelfZonalMass.lean) | `self_zonal_a_sq`, `self_zonal_d_sq`, `self_zonal_mass` |
| [SelfZonalOrtho](HarmonicMap/SixSphere/SelfZonalOrtho.lean) | `self_zonal_mean`, `self_zonal_ortho` |
| [SelfZonalParity](HarmonicMap/SixSphere/SelfZonalParity.lean) | `self_zonal_parity`, `self_zonal_even`, `self_zonal_odd` |
| [SelfZonalParseval](HarmonicMap/SixSphere/SelfZonalParseval.lean) | `self_zonal_parseval`, `self_zonal_difference` |
| [SelfZonalRow](HarmonicMap/SixSphere/SelfZonalRow.lean) | `self_zonal_row`, `self_zonal_table` |
| [SelfZonalSecond](HarmonicMap/SixSphere/SelfZonalSecond.lean) | `self_zonal_second` |
| [SelfZonalSecondMass](HarmonicMap/SixSphere/SelfZonalSecondMass.lean) | `self_zonal_second_mass` |
| [SelfZonalSeries](HarmonicMap/SixSphere/SelfZonalSeries.lean) | `self_zonal_series` |
| [SelfZonalSquare](HarmonicMap/SixSphere/SelfZonalSquare.lean) | `self_zonal_square` |
| [SelfZonalTail](HarmonicMap/SixSphere/SelfZonalTail.lean) | `self_zonal_even_tail`, `self_zonal_odd_tail` |
| [SelfZParity](HarmonicMap/SixSphere/SelfZParity.lean) | `self_z_parity` |
| [SelfZPayments](HarmonicMap/SixSphere/SelfZPayments.lean) | `self_z_payments` |
| [SelfZProducts](HarmonicMap/SixSphere/SelfZProducts.lean) | `self_z_products` |
| [SelfZProjection](HarmonicMap/SixSphere/SelfZProjection.lean) | `self_z_projection` |
| [SelfZReserve](HarmonicMap/SixSphere/SelfZReserve.lean) | `self_z_reserve` |
| [SelfZScalar](HarmonicMap/SixSphere/SelfZScalar.lean) | `self_z_scalar` |
| [SelfZShift](HarmonicMap/SixSphere/SelfZShift.lean) | `self_z_shift` |
| [SelfZSlope](HarmonicMap/SixSphere/SelfZSlope.lean) | `self_z_centered`, `self_z_slope` |
| [SelfZTrace](HarmonicMap/SixSphere/SelfZTrace.lean) | `self_z_trace_change` |
| [SelfZVariance](HarmonicMap/SixSphere/SelfZVariance.lean) | `self_z_variance` |

## Resume

1. Check the live checkout and preserve the user's three unregistered drafts. The [direct L² statement](PART3_PILOT.md#b-direct-projection-on-l²), the [three isolated commands](PART3_PILOT.md#three-headline-drafts) and the [ordinary export change](PART3_PILOT.md#statementlean-diff) await specific authorization. Recheck the pilot on the current tree and resolve the [definition ownership and checker issues](PART3_PILOT.md#checker-and-definition-issues) before a freeze. Review the source dependency graph independently after the statement seal. Keep that topology separate from this evidence ledger.
2. Continue from [the alternative](HarmonicMap/SixSphere/SelfMUAlternative.lean) and [the finite inequality](HarmonicMap/Defs/SelfMU.lean). The two mean estimates are [FI10](HarmonicMap/SixSphere/SelfMVStrong.lean) and [FI11](HarmonicMap/SixSphere/SelfMWWeak.lean). Apply [the four vector bounds](HarmonicMap/SixSphere/SelfMZData.lean) with the height estimate from [the angular budget](HarmonicMap/SixSphere/SelfAngularBudget.lean). Use [the fixed gain](HarmonicMap/SixSphere/SelfNEFixed.lean) with [the axis completion](HarmonicMap/SixSphere/SelfNEAxes.lean). For [the trace](HarmonicMap/SixSphere/SelfNPTrace.lean) and [the matrices](HarmonicMap/SixSphere/SelfNWMatrix.lean) specialize g to the two squared lengths. Complete the three source costs in III.7D, including the constant shifts in (FL3), and the scalar tests in III.8. For [III.5G.2](main.tex#L18351) use the signed shift from [the even pairing](HarmonicMap/SixSphere/SelfECLink.lean) on the same cubic witnesses.
3. The remaining chapters and the three public classification statements remain open. The general (TH) formula and the broader (IS) estimate are separate from the proved numerical applications. For the later use at [III.2B.2](main.tex#L10993), `self_axis_upper_unit` applies in any unit direction. The unscaled `self_axis_cubic` retains the fourth mass before the relaxation to U. Preserve the smooth-link scope.
4. Rebuild affected targets, review consumers and repeat axiom, isolation and kernel checks. Preserve other sessions' work and dependency caches.
