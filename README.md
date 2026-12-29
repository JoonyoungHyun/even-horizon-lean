# Convergence and even monotonicity for stopping near a random walk's maximum

**Joonyoung Hyun** · December 2026 · Lean 4.19.0 · Mathlib v4.19.0

At drawdown one in a Bernoulli random walk, the optimal stopping cutoffs satisfy two conjectures from [Allaart (2010), page 37](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1682-05.pdf).

## Conjecture 2.1 — convergence

The full sequence satisfies $p_n\to 1/2$. [Islas (2026)](https://arxiv.org/abs/2610.26670) previously proved this limit. Our alternative proof bounds the continuation advantage for each fixed $0<p<1/2$ by a geometric sequence minus a positive constant. It does not require even monotonicity. The result gives no uniform rate or higher-order expansion.

[Convergence paper](paper/Convergence.pdf) · [TeX source](paper/Convergence.tex) · [Lean proof](EvenProof/Convergence.lean) · [Verification log](convergence.log)

```lean
theorem allaart_convergence :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (1/2 : ℝ)) ∧
      ∀ n : ℕ, 4 ≤ n → ∀ p : ℝ, 0 < p → p < 1 → (BestStop p n ↔ p ≤ f n)
```

## Conjecture 2.2 — strict even ordering

The cutoffs satisfy $p_{2m}<p_{2m+2}$ for every integer $m\ge 2$.

[Research paper](paper/Even_Horizon.pdf) · [TeX source](paper/Even_Horizon.tex) · [Formal theorem](EvenProof/Walk.lean) · [Proof guide](ProofGuide.md)

The revised paper links the main Lean theorem and explains how the proofs differ. The [Python checks](paper/verify.py) accompany the first-return argument. Lean uses two finite comparison tables instead. See the [AI disclosure](AI_DISCLOSURE.txt).

The final theorem is `EvenProof.allaart` in [EvenProof/Walk.lean](EvenProof/Walk.lean). It concerns the decision at drawdown one in the finite Bernoulli walk. It strengthens the weak ordering in [Allaart, Conjecture 2.2](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1682-05.pdf), also [Islas, Conjecture 2.4](https://arxiv.org/abs/1711.08857). This repository makes no priority claim.

```lean
theorem allaart :
    ∃ f : ℕ → ℝ, ∀ m, 2 ≤ m →
      (0 < f (2*m) ∧ f (2*m) < 1/2) ∧
      f (2*m) < f (2*m+2) ∧
      ∀ p : ℝ, 0 < p → p < 1 → (BestStop p (2*m) ↔ p ≤ f (2*m))
```

The witness is `cutoff`. The parameter of this function is the **actual number of remaining steps**. For example, the first strict inequality is between 4 and 6.

## Cutoff asymptotics and the first negative difference

The [asymptotics project](asymptotics/README.md) starts from the finite stopping rules. For every $m\ge 50$, [oddExact](asymptotics/Odd.lean) proves $p_{2m}<p_{2m+1}$ and the exact odd cutoff equation. For all sufficiently large $m$, [threeReturns](asymptotics/Closure.lean) proves that only odd returns at times 3, 5 and 7 contribute to the even cutoff equation. These proofs use only standard Lean axioms. See the [axiom report](asymptotics/axioms.log).

Lean now proves the [first](asymptotics/Extension/Leading.lean) and [second](asymptotics/Extension/Horizon.lean) terms directly from the stopping problem. For a positive $C$ satisfying $\phi(2C)=C(10-2\Phi(2C))$, define $R_n=n(1/2-p_n)-C\sqrt n$. Then

$$R_n\longrightarrow \frac{416C^3}{\phi(2C)},\qquad \sqrt{2m}(R_{2m}-R_{2m+1})\longrightarrow \frac{725C}{182}.$$

The [parity contrast](asymptotics/Extension/ParityContrast.lean) holds without assuming separate third-order expansions. See the [theorem signatures and axiom checks](asymptotics/extension-axioms.log).

For each parity $\varepsilon$, set $a_m=1/2-p_{2m+\varepsilon}$ and let $K(m)$ be the first order $k$ for which $(-1)^k\Delta^k a_m<0$. The analytic argument and [interval checks](asymptotics/density.log) give the following limits per index $m$.

| Horizon | Limit of $K(m)/m$, rounded |
|---|---:|
| $2m$ | 2.8735525338832875 |
| $2m+1$ | 0.6695084489598689 |

**The numerical limits and exact rounding remain conditional in Lean.** The [new proofs](asymptotics/Extension/Integrated.lean) establish the first negative order and strict rounding for every fixed positive stride under explicit hypotheses. Lean now checks the polynomial signs over whole intervals. The [remaining work](asymptotics/README.md#remaining-formal-work) is to construct the analytic extensions and certify that the true density coefficients lie in the checked intervals.

Run the [separate reproduction steps](asymptotics/README.md#reproduction) from `asymptotics/`. The root build below covers the original convergence and ordering proofs.

## What the statement means

In [Walk.lean](EvenProof/Walk.lean), a path is a list of Boolean steps, with true contributing +1 and false contributing −1. `mass` sums a function over length-n paths with the product weights p and 1−p. The current position is zero and the prior maximum is the drawdown i. The final maximum is the larger of i and the maximum future prefix sum, including the empty prefix. A rule either stops now or chooses a subtree according to the observed step. An exhausted path forces a stop. The payoff is one exactly when the final maximum minus the selected position is at most one.

`BestStop p n` compares an immediate stop at i = 1 against **every finite decision tree**. The model directly encodes deterministic nonanticipating stopping policies over a finite binary tree. A usual finite stopping time can be represented by branching on each observed prefix until its stopping event holds. The project does not define a separate filtered probability space or prove an equivalence theorem to a measure-theoretic API. This distinction is relevant to independent statement review.

## Reproduction

Use Lean 4.19.0 and mathlib v4.19.0. With elan, Lake, Git and access to the dependency repositories, run from this directory.

```sh
lake update
lake exe cache get
lake build
lake env lean EvenProof.lean
```

For an independent rebuild of these modules into a fresh temporary directory after dependency setup, run

```sh
lake env bash check.sh
```

The original [check.log](check.log) records the even proof. For the [convergence check](convergence.log), the project modules were rebuilt in dependency order with Lean 4.19.0 for Windows and the Mathlib v4.19.0 cache on LEAN_PATH. The log shows the final module and the combined root file. No project oleans are shipped.

## Trust and scope of the original proofs

The convergence theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The even ordering theorem also uses `Lean.ofReduceBool`. There are four uses of `native_decide`, three in Barrier and one in Grid. These trust native evaluation through the Lean compiler. No custom axioms or unfinished proof terms are used.

The formalization verifies 49 proposed lower endpoints using rational Bellman values and proves that the rational calculations agree with the real recursion. See [ProofGuide.md](ProofGuide.md) for the correspondence. In particular the result does not certify every auxiliary formula in the earlier manuscript.

## Review order

1. Audit `mass`, `peak`, `selected`, `reward`, `win`, `BestStop` and `allaart` in Walk.
2. Check the dependency reports printed by the root module and inspect the finite statements `node`, `obs`, `last` and `certified`.
3. Read `EvenProof.strict_even` in Result and `EvenProof.stepAtCutoff` in Small alongside the proof guide.
4. Compare the stopping problem and cutoff indexing with the original papers. Independent review is welcome.

## Citation

Use [CITATION.cff](CITATION.cff) for the software. For the research note, use the following BibTeX entry.

```bibtex
@misc{Hyun2026EvenHorizon,
  author = {Joonyoung Hyun},
  title  = {Strict monotonicity of the even cutoffs for stopping near a random walk's maximum},
  year   = {2026},
  note   = {Research note},
  url    = {https://github.com/JoonyoungHyun/even-horizon-lean/blob/main/paper/Even_Horizon.pdf}
}
```

For the [convergence note](paper/Convergence.pdf), cite Joonyoung Hyun (2026), *Convergence of the critical probabilities for stopping near a random walk's maximum*. When citing a specific proof, include the commit hash and the theorem name, [`EvenProof.allaart_convergence`](EvenProof/Convergence.lean) or [`EvenProof.allaart`](EvenProof/Walk.lean).

## License

Copyright © 2026 Joonyoung Hyun.

The Lean proofs, scripts, and repository documentation are licensed under [Apache 2.0](LICENSE). Both papers and their LaTeX sources are licensed under [CC BY 4.0](PAPER-LICENSE.txt). Give appropriate credit, link to the [license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes.

## Related research

[Nested optimal cutoffs for the last success](https://github.com/JoonyoungHyun/nested-cutoffs-lean)
