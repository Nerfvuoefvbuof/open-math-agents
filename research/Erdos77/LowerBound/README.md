# A lower bound for diagonal Ramsey numbers

[VerifiedLower.lean](VerifiedLower.lean) proves the following inequality for all sufficiently large integers $k$, with natural logarithms.

$$
R(k,k) > \frac{\sqrt2}{e}\,(\sqrt2)^k
 \left(k+\frac12\log k+\frac12\log(2\pi)-\frac{2967}{1000}\right).
$$

The theorem is called **`Erdos77Bounds.verified_lower`**. It takes no hypotheses. [Audit.lean](Audit.lean) checks the same statement with the rational constant and the definition using two complete graphs. [Audit.txt](Audit.txt) records the types and axiom reports.

Compared with the expression with constant $-3-\varepsilon$ for every fixed $\varepsilon>0$ in [Gu's Section 4](https://doi.org/10.5281/zenodo.25218092), the gain over the limiting constant is $33/1000$ inside the parentheses. The proof gives no explicit threshold for $k$. It preserves the leading coefficient $\sqrt2/e$ and the exponential base $\sqrt2$. [Erdős problem 77](https://www.erdosproblems.com/77) asks for the limiting exponential growth rate and remains unresolved by this result. No priority claim is made.

## Following the proof

1. [Rare.lean](Rare.lean) bounds the total cost of heavy cliques, overlapping pairs and short cycles by $m^{-4}$ times the surviving mass after deleting one variable, where $m=\binom k2$.
2. [Canonical.lean](Canonical.lean) and [PriorityCharge.lean](PriorityCharge.lean) choose one explanation for each eligible leaf using a random priority order. Each fixed realization pays the reciprocal of the number of successful explanations at each such leaf.
3. [GridStrict.lean](GridStrict.lean) transfers this calculation to independent finite scores and removes ties in the limit. [GridNodes.lean](GridNodes.lean) and [GridIntegral.lean](GridIntegral.lean) average the costs of the blocks of a tree.
4. [AverageProof.lean](AverageProof.lean) controls the effect of planting one competing explanation. [CandidatePrice.lean](CandidatePrice.lean) bounds the average contribution from failures meeting the changed block once by $15/m$. [HazardTotal.lean](HazardTotal.lean) bounds multiple intersections and newly successful competitors by $5/m$. [TransitionCover.lean](TransitionCover.lean) proves these cases cover every loss.
5. [PlantAverage.lean](PlantAverage.lean) and [PlantSuppression.lean](PlantSuppression.lean) turn the $20/m$ estimate into a bound on the probability of missing all marked competitors. [Suppression.lean](Suppression.lean) transfers it back to the order experiment. [MainBound.lean](MainBound.lean) and [PlacementBound.lean](PlacementBound.lean) sum the resulting costs over realizations.
6. [VerifiedLower.lean](VerifiedLower.lean) combines the estimates. The two hypotheses introduced in [Proposed.lean](Proposed.lean) are intermediate proof obligations. The status note at the top of that intermediate file describes the proof at that stage. The later modules discharge both estimates. The final theorem has no probability or asymptotic assumptions.

The [research draft](Leaf-bound-draft.md) gives the motivation and an informal argument. The Lean proof uses finite scores, explicit constants and a logarithmic estimate for resampling risk. Its details differ from the draft. The draft itself has not been peer reviewed.

## Reproduction

The checked dependencies are Lean 4.33.1, formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The local check invoked Lean directly on the project sources with the pinned dependency artifacts, both implicit-argument options disabled and a 65536 KiB stack. The archive includes a Lake configuration for reproducing the build with elan and Git.

```sh
lake update
lake exe cache get
lake build
lake env lean -s65536 Audit.lean
```

For a separate kernel replay of the proof declarations after building, use the command below in PowerShell.

```powershell
$modules = Get-Content -LiteralPath Modules.txt
lake env lean -s65536 --run ReplayProof.lean @modules
```

The replay utility imports only the external dependencies as its starting environment, then checks the compiled project declarations with Lean's kernel. It is separate from the proof. The axiom list for the final theorem contains only propositional extensionality, classical choice and quotient soundness. The archive includes a SHA-256 manifest.

## Credits

The preliminary graph-counting code in [Lower.lean](Lower.lean) adapts [@TheWaler's contribution](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos78.erdos_78.variants.nonconstructive.lean) under Apache 2.0. See [the notice](NOTICE-LTS) and [license](LICENSE-Apache-2.0). The proof strategy for the improvement builds on the random recolouring method of Kozik and Shabanov as applied by [Qiyuan (Alex) Gu, version 5, Section 4](https://doi.org/10.5281/zenodo.25218092). Prepared with Codex. This is separate from the [formal problem statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/77.lean).

