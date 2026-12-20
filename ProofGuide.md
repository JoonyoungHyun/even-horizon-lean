# Guide to the formal argument

All names below are in the namespace `EvenProof`. Module names identify the files to inspect.

## Model and the threshold

- **Walk** defines the path payoff and proves `optimal`, both a universal upper bound and existence of an attaining rule. Its proof uses the Bellman alternative at drawdown one. At drawdown zero it proves that continuation is at least as good as stopping. At higher drawdowns an immediate stop pays zero. The last theorem connects the actual decision predicate to the ordering result.
- **Bellman** defines the real recursion V, the forced continuation value W, and the baseline F that waits until three steps remain. The generic payoff parameter U becomes `pay p` in Gradient. **Survival** identifies it with survival below the upper barrier, and **Walk** identifies survival with the weighted path event.
- **Threshold** uses a direct comparison. Write S(n,i) for the probability that the next n steps stay at or below i, and q for 1−p. At time n+1 the continuation advantage decomposes as X(n)+Z(n,0), where X(n)=pV(n,0)−S(n,0) and Z(n,i)=q^(i+1)[V(n,i+2)−S(n,i+2)+S(n,i)]. The comparison for two probabilities a<b≤1/2 uses the fact that p(1−p) increases on this interval. The key input `sdiff` says the difference S_a(n,0)−S_b(n,0) is nonnegative and grows with n. The coupled induction proves strict increase of the continuation advantage.
- **High** gives strict preference for continuing for p≥1/2 and n≥4. The dual reflected process and comparison lemmas prove this directly. **Result** uses continuity and the intermediate value theorem to select a root. The theorem `threshold` relates the sign of W−U to the cutoff.

## Exact brackets

**Grid** evaluates rational Bellman values using shrinking dependence on the reachable spatial indices. It retains a fixed vector of size N+2, and proves agreement on i+n≤N+1. Thus out-of-range default values cannot affect the claimed comparisons. `certified` checks both strict signs, pairwise separation of adjacent brackets, domain bounds and the last lower bound. `bracketReal` uses the proved cast identities and threshold theorem.

## Deriving the gains

1. **Killed** proves the ballot formula for the walk killed below zero by the binomial recursion. It yields the central Catalan term at even times and zero at odd times.
2. **Gradient** proves the three-step vector and represents its propagated discrete derivative as a linear combination of five time shifts of the killed kernel. The coefficients in `mix` are checked by the base case and propagation.
3. **Differences** derives the three rational identities at every index j≥2. **Polys** proves their inequalities on the full parameter range using real polynomial identities with nonnegative factors. **Small** proves the first six odd signs directly from exact polynomial formulas. These steps use algebraic proofs in Lean, independently of the original coefficient code.
4. **Gains** uses the ratio of consecutive Catalan terms to turn the resulting inequalities into uniform bounds relative to the old scale. In the window of interest C(j)≤(26/25)^(m−j) C(m). Here C(j) denotes the weighted Catalan term, including (pq)^j.

## Replacing the first odd return calculation

Let c=C(m)/1,000,000. For fixed p equal to the old cutoff, let Y be the optimal value in excess of the three-step baseline. Continue at the old tie and force continuation at the new horizon. By induction all intermediate even choices permit continuation. At odd horizons the maximum at drawdown one is between the gain B(j) and continuing. The other states propagate by expectation. This is `bellmanWindow`.

The two integer tables in **Barrier** give supersolutions over the final 18 recurrence updates from index 2m−18 to index 2m. They use a local inequality at each entry, so their correctness is independent of the algorithm used to generate them. For predecessor values a and b at drawdowns (i−1)⁺ and i+1, each next entry dominates both (50a+50b)/100 and (49a+51b)/100. It therefore dominates the expectation at every p between 0.49 and 0.50.

- **Localization.** Suppose B(m−9)>0. Before the 18 updates the premium is bounded above by M=B(m)−1,620,000c. At odd update t=19−2l, the excess of the immediate gain over M is at most 180,000(9−l)c. The false table dominates these opportunities and ends at 409,037 units of c. Indifference would then force B(m)−A(m)≥1,210,963c, contradicting the bound 1,100,000c. Lean uses the looser table bound 520,000 to obtain the strict contradiction.
- **Increment.** Now the earlier premium vanishes. Compare Y(n+2)−Y(n) over the same updates. The difference between two maxima is bounded by the maximum of component differences. The true table covers an odd immediate gain increment up to 380,000(26/25)^l units. Its final entry 219,339 is below the guaranteed 220,000 increase of A. Thus stopping is strictly preferable at 2m+2 at the old cutoff.

**Window** proves both comparisons. **Bellman** converts the latter into a strict stopping preference. **Small** supplies the verified estimates in `stepAtCutoff`. **Result** closes the induction with the 49 rational brackets. The final theorem needs neither a first-return distribution nor a convergence theorem for cutoffs.
