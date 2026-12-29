# Cutoff audit and Lean 4.19 verification

## Verdict

Lean proves the first two cutoff coefficients and the leading even–odd contrast from the finite Bellman equations. The numerical limits for the first negative order are still conditional in Lean. The [latest theorem signatures](continuation-axioms.log) record the remaining analytic and coefficient hypotheses.

Write pₙ for EvenProof.cutoff n and Rₙ = n(1/2 − pₙ) − √n C. With φ and Φ the standard normal density and distribution function, the positive constant C satisfies φ(2C) = C(10 − 2Φ(2C)). The new unconditional results are

- √n(1/2 − pₙ) → C.
- Rₙ → 416 C³ / φ(2C).
- √(2m)(R₂ₘ − R₂ₘ₊₁) → 725 C / 182.

The contrast determines the difference of the third coefficients if the separate expansions exist. It does not require their existence. The same scaled root supplies C in all three proofs.

| Result | Evidence | Remaining input |
|---|---|---|
| A stopped walk is optimal at drawdown one iff p ≤ cutoff n for n ≥ 4 | EvenProof.Walk, optimal and iff_cutoff | None |
| Record even cutoff for m ≥ 50 | Seed, Bridge, Result.record | None. No assertion of pairwise order below m=50 is needed |
| All baseline premiums vanish through 2m−16 at the even root | Localize.localized | None |
| p₂ₘ < p₂ₘ₊₁ and Bₘ(p₂ₘ₊₁)=0 for m ≥ 50 | Odd.oddExact | None |
| Both cutoffs converge to 1/2 | Drift, Fair.fair and oddFair | None |
| Eventual signs Bₘ₋₄>0>Bₘ₋₅ and exact three-return equation | Blocks, Returns, Sandwich, Ratios, Increments, Parity.window, Closure.threeReturns | None. No explicit onset |
| Closed gains and exact integral equations | Signed.gains, majority, exactOdd, exactEven | None. Even equation is eventual |
| First two terms for the entire horizon sequence | [cutoffFirst](Extension/Leading.lean), [cutoffSecond](Extension/Horizon.lean) | None |
| Matched parity difference | [gainRatio](Extension/GainRatio.lean), [parityGap](Extension/Pair.lean), [parityContrast](Extension/ParityContrast.lean) | None |
| Laplace correction and all fixed orders for that correction | Signed.correction_identity, watson | None |
| Absolute exchange, signed representation and all fixed orders for twice the cutoff deficit | Signed.absolute, exchange, stoppingLap, estimate, anyOrder | Small and Expansion for the cutoff conclusions |
| Real scaled residual, including all three return corrections | [Scaled.fixedFormula](Extension/RealMap.lean) | None |
| Unique simple root, joint analyticity and double series | [simpleFixed](Extension/Simple.lean), [Control.joint](Extension/UniformDisk.lean), [rootSeries](Extension/Branch.lean) | Holomorphic extension of the real map with a boundary bound |
| Polynomial signs on intervals and at bracket endpoints | [oddBoxes and evenBoxes](Extension/Checks.lean) | For any coefficients in the specified integer boxes |
| First simple crossing | regularTaylor, fromBoxes, certified | Holomorphic density extension, majorant and coefficient enclosures |
| Both numerical growth rates, nonnegativity before failure and strict rounding | [bothRates](Extension/Transfer.lean), [growth](Extension/Integrated.lean) | Continuation and Fits for each parity |

The [original audit](axioms.log), [extension](extension-axioms.log) and [continuation audit](continuation-axioms.log) use only propext, Classical.choice and Quot.sound or fewer. Axiom checks alone do not discharge explicit hypotheses. The seed uses kernel evaluation. Central.lean and Extension/Wallis.lean retain their upstream Mathlib 4.19 copyright notices.

## Reproduction

With Lean 4.19.0 and a Python environment, from the extracted folder run

    python -m pip install -r requirements.txt
    lake update
    lake exe cache get
    lake env python -B replay.py

The script uses the ordered modules.txt list, recompiles into replay/, checks warnings and prints axioms, then runs the independent programs with assertions. For an existing matching mathlib environment set LEAN_PATH and optionally LEAN to the binary and run python -B replay.py. The [first build log](extension-build.log) covers 91 modules. The [continuation log](continuation-build.log) covers 28 additional modules recompiled against those dependencies. Extension/ContinuationAudit.lean prints the updated assumptions, theorem signatures and dependencies. The three independent Python programs run separately from Lean. The Lake bootstrap is a convenience for new installations. No prebuilt objects are shipped.

## How the stopping proof closes

At p=494619/1000000 a single integer dynamic program compares forced waiting with stopping at n=100 and all even horizons 4 through 98. Bridge proves equality after scaling by 1000000^n throughout the reachable triangle. Thus the cutoff at 100 exceeds all those earlier cutoffs and .49. The stepAtCutoff induction only needs the current record. At a record, continuation is optimal at every earlier even decision down to four. The localization barrier forces B at m−9 and earlier to be nonpositive. The premium above the three-step baseline there vanishes.

For fixed a in [.49,.5), p≤a, set r=2a and t=1/2+2a(1−a)<1. The inequality p+(1−p)r²≤tr gives survival at state 1 at least 1−r² and baseline F(k,i)≤2t^k r^i. At j=m−9 this would make Bⱼ positive eventually, a contradiction. The odd root lies above the even one because the odd gain strictly dominates the bounded continuation premium. At the odd root any strictly positive gain would again dominate continuation, hence it is zero.

At the even root write Dₘ=C(p,m) for the scaled Catalan mass. The increments theorem gives (Bₘ₋ⱼ−Aₘ)/Dₘ→1−j/4. Two-step Bellman blocks propagate the value of each odd decision. Evaluating four blocks with constant initial premium z gives z+Σ wᵢ(Bₘ₋ᵢ−z) for i=2,3,4 when the indicated gains are inserted. Monotonicity yields the lower and upper comparisons at z=Bₘ₋₄ and Bₘ₋₅ respectively under the contrary signs. After subtracting Aₘ and dividing by Dₘ the comparisons tend to 11/128 and −47/512. This forces the strict window and leaves exactly the terms at times 3,5,7.

## Analytic bridge from the equations

**Independent algebra.** Write Lₘ=binom(2m,m)(pq)^m, Vₘ for the negative majority probability under p with a half tie. Binomial differentiation gives Vₘ=1/2+m βₘ ∫₀ᶻ(1−v²)^(m−1)dv, βₘ=binom(2m,m)/4^m, z=1−2p. Differentiation or adding two trials gives Vₘ₊₁−Vₘ=zLₘ/2. The stop payoff at both 2m and 2m+1 is, with e=Lₘ(q/p)m/(m+1),

    Lₘ+e+(1−p²/q²)(Vₘ−Lₘ/2−e).

This follows by reflecting at +2, which is first reached only at even times. For the baseline put cᵣ(k)=Pʳ(1,k). Reversing and negating increments from initial state zero gives the maximum under q. For N=2j its zero probability is Lⱼ+(1−q/p)(1−Vⱼ−Lⱼ/2), by reflection at +1. Starting at 1 removes the nonpositive bridges of mass Lⱼ/(j+1). For N=2j−1 use the same zero probability without subtracting bridges, since the first hit of +1 has odd parity. Recover successive columns by

    cᵣ(1)=(cᵣ₊₁(0)−p cᵣ(0))/p,
    cᵣ(k)=(cᵣ₊₁(k−1)−q cᵣ(k−2))/p,  k≥2.

gain.py substitutes these expressions in the two baseline payoffs and checks the identities as rational functions with symbolic m,p,V,L. It checks the first odd returns by propagating the drawdown law and killing at 1 only on odd steps. It also verifies regular joint limits (Bₘ−Aₘ)/dₘ→1 and ΔBₘ/dₘ→1/4 at (1/m,p)=(0,1/2), dₘ=Lₘ/(m+1).

Here q=1−p. In gain.py the symbols a=1/q², b=5−8/p+4/p² and O,J denote the rational odd and even corrections. Write B₀=(a−b)/2, R=z[aVₘ+b(1−Vₘ)]/Lₘ and Pᵢ=Lₘ₋ᵢ/Lₘ. The odd residual divided by Lₘ is R+O(m). The even one is

    R+J − Σᵢ wᵢ[R−B₀z²Σ_{j=1}^i Pⱼ + PᵢO(m−i)].

This follows from the majority difference above. Both corrections tend to −1/2, Pᵢ→1 and 1−Σwᵢ→91/128. Consequently R→1/2. Since Lₘ≤βₘ and √m βₘ→1/√π, y=√m z has limsup at most 1/(8√π). This places the actual roots inside the analytic branch.

Put t=1/√m, h=t², g=−log(√(πm)βₘ), U=1−hy², G=√π exp(g) U^(−1/h), I=U^(−1/h)∫₀ʸ(1−hv²)^(1/h−1)dv. Substitution gives R=y[a(G/2+I)+b(G/2−I)]. At t=g=0 put P=Φ(√2 y). The common residual after dividing the even equation by 1−Σwᵢ is yG(5−P)−1/2. Its derivative at a root is 1/(2y), and it has a unique positive zero since the derivative is G(5−P)(1+2y²)−y>0 for y≥0. Thus C=y/√2 solves φ(2C)=C(10−2Φ(2C)). In particular √n(1/2−pₙ)→C for both parities.

### Independent parity calculation

In this paragraph y denotes the leading root and G=√π exp(y²). The coefficient of t at fixed y in either normalized residual is y²G(16−24P)−12y. Here g=O(t²). At order t² the difference J−O contributes −1. Each shifted odd residual differs from its unshifted version by −i t²/4 to leading order, since Pᵢ=1+i(1/2+y²)t²+O(t⁴) and the majority correction cancels the y² part. The normalized even-minus-odd residual thus has coefficient (−1+Σiwᵢ/4)/(1−Σwᵢ)=−102/91 at fairness. Common terms, including the gamma correction, cancel. Write the root as y+D t+Uε t²+O(t³). Failure.jets checks the resulting equations and normalization. They give D=416 C³/φ(2C), U₀−U₁=204y/91 and, for the deficit in n=2m+ε, the third-coefficient difference √2(U₀−U₁)−C/2=725C/182. Fixed-order expansions follow from the implicit analytic branch and finite Taylor expansions of g via its Laplace kernel. Convergence of an infinite Stirling series is unnecessary.

### Signed transform and first zero

Use |t|≤.2, h=t², |y|≤.26 and independent |g|≤.035. The principal logarithm for 1−hy² is analytic throughout the stated polydisk, and the apparent h=0 singularities cancel. All denominators stay away from zero. bounds.py majorizes the tails of a±b starting at degree two by (9+6r+5r²)/(1−r)²−9−24r at r=.052. The resulting bounds give |a+b|≥8.45 and |a−b|≤2.38. The I recurrence has coefficient modulus at most one there. The program checks the other four majorants and the final strict Rouché inequalities on |y|=.26. For the even remainder regroup the rational part as B₀+(J−B₀)+Σwᵢ(J−PᵢO(m−i)−shiftᵢ)/(1−Σwᵢ), where shiftᵢ=−B₀z²Σ_{j≤i}Pⱼ. The leading term y(a+b)G/2 has modulus above 1.75 on the circle, while the remainder has modulus below 1.67. This leading term has exactly one simple zero. Counting multiplicities gives one simple root throughout, so local implicit functions glue. Writing the analytic solution as Y(t,g)=Σ cᵢⱼ tⁱgʲ, Cauchy gives |cᵢⱼ|≤.26·5ⁱ·.035^(−j).

For m>0 the digamma difference, obtained by integrating its convergent difference series, gives g′(m)=∫e^(−ms)[1/(e^(s/2)+1)−1/2]ds. Both primitives vanish at infinity by the gamma ratio asymptotic and domination. Hence g is the Laplace transform of L(s)=tanh(s/4)/(2s). For α>0 put kα(s)=s^(α−1)/Γ(α). Define ρ=Σ cᵢⱼ (k_{(i+1)/2} * L^{*j}) with convolution on the positive axis, omitting convolution for j=0. Its Laplace transform is tY(t,g)=1−2pₙ. For m>25, t<.2 and g≤1/(8m)<.035. The sum of the absolute Laplace integrals is bounded by .26 t/[(1−5t)(1−g/.035)]. Positive convolution kernels and Tonelli followed by absolute Fubini justify every product and sum. This proves the exact representation for all integers where the tail equations and small-root selection already hold. It does not assert a stopping threshold of 26.

On |s|≤4 the tan majorant gives |L|<.2. On the ray use 1/8. Rescaling each convolution to the unit simplex gives the bound |w(k_{(i+1)/2} * L^{*j})(w²)| ≤ .2ʲ |w|^(i+2j)/Γ((i+1)/2+j) via the Dirichlet integral, including the j=0 case. The majorant converges locally uniformly, even on a slightly larger w disk since the closest poles in s are at ±2πi. Grouping by n=i+2j gives geometric factor 1/(1−.2/(25·.035)). At radius 2 the remaining bound is (201/√π+10)e¹⁰⁰, times .26 and the geometric factor, below 10⁴⁶. On the real ray the same proof gives O((1+w²)e^(25w²)). Thus the Taylor tails used below are valid. Expanding L at zero and convolving powers yields the normalized formal coefficient rule by the beta integral. Only finitely many indices enter any one coefficient. No convergent Stirling series is assumed.

### Independent interval certificate

density.py uses python-flint 0.9.0 (Arb), 1200-bit precision and degree 352 in X=12t. It does not import growth.py. It obtains the gamma series from (exp(s/2)−1)/(exp(s/2)+1), multiplying its jth coefficient by (j−1)!/2. It evaluates the implicit residual in p,q variables. It uses the logarithm series for the exponential and the integrated binomial series before multiplication for I. The latter's jth term after factoring out y is

    (−y²)^j ∏ᵢ₌₁ʲ(1−ih) / [j! (2j+1)].

At each Newton input the coefficient norm is verified below .1. Since (1+i/144)/i≤1 for i≥2 and is ≤1.007 for i=1, the 145-term tail is bounded by 1.007·.01^145/.99 < 10⁻²⁸⁹. The logarithm remainder is smaller. This error is inserted in each coefficient before exponentiating. The exact derivative identities are applied to the enclosed functions. Newton doubles the number of valid formal coefficients because the constant derivative is invertible. The nonzero initial derivative also follows from simplicity. The final unscaled coefficients use 12ⁿ/Γ((n+1)/2).

Cauchy's bound for each differentiated tail is the geometric bound in Growth with N=352. Direct interval evaluation over width .01 boxes including the endpoints yields the following conservative strict lower bounds after tail subtraction.

| Parity | H on [0,A] | −H′ on [A,B] | (A,B) |
|---|---:|---:|---|
| Even | .03550 | 2.374 | (1.15,1.18) |
| Odd | .00115 | .1404 | (.70,.74) |

Bisection uses strict signs outside the entire truncation error. The logs enclose both first positive zeros. At s*=w², ρ′(s*)=H′(w)/(2w²)<0, so f′(x*)=−ρ′(s*)/x*>0. This establishes nondegeneracy and the correct direction of failure. H(0)>0 excludes a root at the origin.

### Instantiating the growth theorem on paper

Take s>0 with Lebesgue measure, X=exp(−s), W=1−X^d. The transform describes z=twice the deficit, so the Lean function f is ρ/2. Write H(w)=wρ(w²) and s*=w*². The new density.py reruns the root certificate with explicit endpoint signs and slope assertions. It stops before the old higher correction calculation. The enclosures for d=1 are

    even  2.87355253388328754631 < R < 2.87355253388328754633
    odd   0.66950844895986887255 < R < 0.66950844895986887257

These depend on the analytic remainder bounds and Arb. The zero is transversal. The slopes are per m, or half as large per horizon. For each fixed positive integer d use R=(exp(d s*)−1)/d and horizon stride 2d.

Set c=W(s*) and E=f before s*, min(f,0) afterwards. All transformed kernels are absolutely integrable once m exceeds 26 and the tail equations apply. For r close to R the phase −s+r log W has a unique maximum at sᵣ=log(1+dr)/d, by direct differentiation. Below R take F=E. Above R take F=−f. In both cases F is positive on an open interval around sᵣ. Choose a closed subinterval containing the peak in its interior within this positive interval. Let b be the larger phase at its two ends and choose a strictly between b and the peak value. A positive constant on a smaller interval around the peak, zero elsewhere, supplies the function L in LocalSign by continuity. For each point with F<0 choose y=exp(−endpoint) at the nearer endpoint of the larger interval. The point lies outside and the endpoint lies on the same side of the peak, giving exactly the product inequality in LocalSign. This provides the lower and upper rays arbitrarily close to R without postulating a sign for any integral.

The Lean proof bounds integer-ray kernels above and below by phase exponentials, absorbing the floor error into a fixed integrable power. On the lower ray the envelope controls every smaller order because c^(k−j) times the order-j integrand dominates the order-k envelope on both sides of c. The upper ray guarantees a negative order. K is the least negative order by Nat.find, with zero as a fallback only when no order exists. The bound includes j=0, which is strictly positive for actual sufficiently large horizons. This proves the same eventual result if the definition starts at j=1.

### Real interpolation and rounding

For fixed positive integer d, the signed difference operator is I minus the shift by d. Its kth power multiplies each Laplace kernel by (1−e^(−ds))ᵏ. All shifted indices remain in the exact tail. Taking x=e^(−ds) gives the positive factor B(m/d,k+1)/d and the beta expectation of f_d(x)=ρ(−log(x)/d). These formulas apply to twice the deficit. Write M=m/d and r=k/M. Then x_r=1/(1+r) and r*=exp(ds*)−1. For d=1 this is the slope in m. In general K/m→r*/d. The case d=2 gives about 7.00220461638 even and .89362923057 odd. No uniformity in d is required.

The endpoint bounds for f_d are O_d(x^(−26/d)) and O_d((1−x)^(−1/2)). On a compact r interval inside (0,∞) put φ=log x+r log(1−x). Its interior maximum stays away from both endpoints, φ″≤−1, and φ″ is bounded near the peaks. The normalizer with amplitude 1/x is bounded below by a constant times exp(Mφ_max)/√M. Off any fixed peak neighborhood there is a uniform gap. Splitting off M₀>26/d+2 powers of exp φ absorbs both endpoint singularities, 1/x and one log(1−x). The remaining exponential retains the gap. Local Gaussian domination gives absolute moments about x_r of order O(M^(−j/2)). Taylor expansion is only used on this local compact set.

For U the beta expectation, differentiation under the integral gives M Cov(f_d(X),log(1−X)). The endpoint bounds justify differentiation on a slightly larger compact interval. The leading covariance is −f_d′(x_r)Var(X)/(1−x_r); second-order Taylor remainders cost O(M^(−3/2)) before multiplication. Therefore U=f_d(x_r)+O(1/M) and ∂ᵣU=−x_r² f_d′(x_r)+O(M^(−1/2)), uniformly. This gives opposite signs and a unique decreasing crossing in a fixed neighborhood of r*. It does not claim global uniqueness.

For a direct proof covering **every smaller order**, take k₀=M(r*−δ) for small fixed δ>0. Choose D strictly between x* and x_{r*−δ}. A lower envelope for f_d is a positive constant on [D,1) and −C x^(−26/d) below D. Its unnormalized integral at k₀ is positive for large M by the same endpoint estimates. For k≤k₀ the multiplier (1−x)^(k−k₀) is increasing. The new envelope integrand is at least the old one times the positive constant (1−D)^(k−k₀) on both sides of D. This proves positivity down to k=0 without a lower bound on k/M. The decreasing neighborhood contains the first integer strictly above the real zero for large M, since its width in k grows linearly. At an integral zero the signed difference is zero and does not fail. Hence K=⌊κ⌋+1 exactly. No finite Taylor truncation is licensed as an unconditional rounding algorithm.

## What the new Lean proofs use

The closed formulas follow by induction on the original gain recurrences and integration by parts. For y = √m(1−2p), the compactness argument and Gaussian integral limit identify every subsequential limit x. The limiting equation has derivative 5−P(x). The error estimates for the central binomial factor, the power and its integral yield √m(y−x) → 104x²/(5−P(x)). This proves the second term with C=x/√2.

At the even cutoff the short odd gain divided by the central mass C(pe m,m) tends to 102/91 by the three-return identity. At the odd cutoff this gain vanishes. The mean-value theorem applied to the two finite-m kernels gives a divided difference for the normalized gain tending to 5−P(x). It follows that m(y₀−y₁) → 204x/91. The shift from 2m to 2m+1 contributes −C/2 to the horizon contrast.

The correction identity uses positive shifts, Frullani integrals and the Wallis limit at integer m. The convolution proof constructs the signed series on the positive axis. The real interpolation proof divides the integrand by W(s*) raised to the order. A secant inequality and a positive interval to the left of the crossing imply strict decrease of this normalized integral up to an upper ray. Continuity and opposite signs then give a unique zero on that interval. If the zero is an integer the signed difference there vanishes, so failure is at the following integer. This argument avoids requiring a uniform differentiated saddle expansion.

## What changed in the continuation proof

The proof starts from the [scaled mass and vote integral](Extension/Parameters.lean). [Recede](Extension/Recede.lean) reconstructs shifted masses and votes exactly. For t=1/√m and x=√m(1−2p), the resulting fixed-point expression equals x minus the original Bellman residual divided by its normalization. The actual roots eventually satisfy |x|<0.26.

For a holomorphic map taking the boundary of the root disk strictly inside, [Existence](Extension/Existence.lean) proves existence by applying the maximum modulus principle to a quotient that would be holomorphic if there were no fixed point. A second quotient based on the disk automorphism gives uniqueness and derivative norm below one. The [implicit-function proof](Extension/Implicit.lean) inverts the triangular map (p,x) ↦ (p,x−F(p,x)). Compactness extends the strict boundary control to nearby parameters. [Cauchy estimates](Extension/Cauchy.lean) in both variables then yield the series and its coefficient bound. This avoids a separate invocation of Rouché’s theorem.

For the density, [scaledKernel](Extension/ScaledKernel.lean) proves a real positive-axis convolution majorant with factor (1/4)ʲ. [regularTaylor](Extension/RegularDensity.lean) and [Values.taylor](Extension/Differentiate.lean) derive the coefficient bounds, continuity and differentiated series from the complex extension hypotheses. The scalar estimates in [Majorants](Extension/Majorants.lean) are kernel checked. Applying those estimates to the specific complex functions remains open.

The [integer Horner proof](Extension/Horner.lean) allows an error of 10⁻⁶⁵ in each of 353 coefficients per parity. It bounds the polynomial or its negative, and uses −w times the derivative for the decreasing intervals. The 12 [integer inequalities](Extension/Numerals.lean) use kernel evaluation. They cover all intermediate real arguments, including the two narrow brackets. The [Arb replay](density.py) independently regenerates both tables and checks all 706 coefficient enclosures against its series computation.

## Remaining formal work

The [transfer theorem](Extension/Transfer.lean) still requires witnesses F and G for each parity. Its assumptions are explicit in [Continuation and Fits](continuation-axioms.log). Three steps remain.

1. Construct F extending the concrete [Scaled.fixed](Extension/RealMap.lean) on the real parameter range. Prove joint analyticity on the specified closed polydisk, including the removable singularity at t=0, and the stated boundary inequality for |x|=0.26.
2. Construct G extending the regularized signed density H, prove the real trace identity on 0<w<1.5, complex differentiability on the closed disk of radius 2 and the boundary majorant. The positive-axis kernel estimate alone does not imply the complex bound.
3. Prove that the first 353 real Cauchy coefficients of each G lie within 10⁻⁶⁵ of the corresponding scaled integers. This includes the formal link between the implicit-series calculation and the convolution coefficients. The external Arb run checks its computed enclosures. The kernel checks the subsequent polynomial inequalities.

No missing-library impossibility is asserted. Neither the rate theorem nor the rounding theorem is unconditional yet. No explicit onset or eventual jump theorem is inferred from these bounds.
