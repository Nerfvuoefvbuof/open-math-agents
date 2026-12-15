# Finding the numerical witnesses

The starting point is [Toru Tanaka's Lean development](https://github.com/truth-mines/diagonal-ramsey-bound/tree/d4c86f1d9d70b650e6f0175f1dd542f06734247d), which gives the eventual bound $R(k,k)\le\lfloor 3.115^k\rfloor$. We reuse its proof rules and 66 affine estimates. Our changes are a symmetric polynomial comparison, a second asymmetric comparison, seven extra off-diagonal estimates and a new final degree partition.

The final sweep in [Refined.lean](Refined.lean) proves an eventual upper bound with base **3.11168**. The logarithmic slope is $2(0.56758108)=1.13516216$. [Bounds.lean](Bounds.lean) uses this slope to verify the tighter base **3.1116781**. Convergence remains open.

## How the off-diagonal estimates help

A line $(a,c)$ bounds the size of a graph with no red $k$-clique and no blue $\ell$-clique by $\exp(ak+c\ell+C_0)$ for a common constant $C_0$. The available lines can be used in either colour order. Convex combinations are valid because one can average the logarithmic bounds.

In the two-colour argument, two auxiliary vertex sets pay for their sizes using lines $(a,c)$ and $(b,d)$ in opposite colour orders. To produce a line $(U,V)$, choose positive weights $j,k'$ satisfying

$$
ja+k'd\le (1+j+k')U,\qquad
k'b+jc\le (1+j+k')V.
$$

For each pair of candidate lines the search first makes both inequalities equalities. With $D_0=ab-cd-U(b-c)-V(a-d)$ this gives

$$
j=\frac{Ub-Vd}{D_0},\qquad k'=\frac{Va-Uc}{D_0}.
$$

The search discards inadmissible weights and varies the two interpolation parameters to minimize the larger of the two endpoint costs on a degree interval. It widens the interval until the cost test is tight. The proof checks the rounded data and both inequalities directly.

The off-diagonal coefficients added in the second pass are

| Red coefficient | Blue coefficient |
| --- | --- |
| 0.28304008 | 1.06500008 |
| 0.28634208 | 1.05500008 |
| 0.28972008 | 1.04500008 |
| 0.29317008 | 1.03500008 |
| 0.29671608 | 1.02500008 |
| 0.30033308 | 1.01500008 |
| 0.30402608 | 1.00500008 |

At balanced degrees, using the same anchor in both orientations makes the projected coefficient $j(a+c)/(1+2j)$. The added lines improve the available trade-off near $a=1.035$. The final sweep uses twelve intervals to cover the middle range of degrees. Outside that range one greedy neighbourhood step suffices.

## How the polynomial comparisons were chosen

The correlation argument needs a pointwise lower bound of the form

$$
C+Ax+A'y+K(x+y)xy
\le 0.99999\left(r e^{x+zy}+10^{-11}e^{-0.19(x+y)}\right),
\qquad K(s)=B(1+ws)^{16}+D,
$$

on $|x|,|y|\le1024$. It also needs the comparison with $A,A'$ interchanged and possibly different $z,r$. The positive kernel argument in the original development lets us average the nonconstant polynomial terms with a nonnegative result.

For fixed $s=x+y$, approximate the first exponential from below by its tangent at $t$. Write $c=0.99999\,r e^t$. The difference of the two sides after this substitution is a quadratic in $x-y$. Its linear coefficient is $(c(1-z)-A+A')/2$ and its quadratic coefficient is $K(s)/4$. Optimizing the minimum of this quadratic over $t$, for $K(s)>0$, gives

$$
t+\frac{(1-z)^2}{2K(s)}c
=\frac{1+z}{2}s+\frac{(1-z)(A-A')}{2K(s)}.
$$

Newton iteration gives proposed tangencies. On bands with midpoint below $-5$ the first exponential can be bounded below by zero. The actual certificate uses a tangent at the midpoint's proposed parameter, a lower bound for the second exponential, and four corner tests per interval. These tests cover the whole interval by concavity in $s$ at fixed $K$ and affinity in $K$ at fixed $s$. They check the quadratic discriminant without dividing by $K$.

| Parameter | Symmetric | Asymmetric |
| --- | --- | --- |
| $z$ in the first orientation | 0.30 | 0.267070986 |
| $z$ in the second orientation | 0.30 | 0.205243035 |
| $r$ in the first orientation | 1 | 1 |
| $r$ in the second orientation | 1 | 1.522269937 |
| $C$ | 0.8372 | 0.914235 |
| $A$ | 0.486766 | 0.630597074 |
| $A'$ | 0.486766 | 0.385024269 |
| $B$ | 0.535526 | 0.480887701 |
| $w$ | 0.01068665 | 0.009010449 |
| $D$ | 0 | 0.007287723 |
| Certified price limit | 0.83718 | 0.91421 |
| Number of intervals | 271, shared | 122 and 385 |

## Reproduction

Run the following with Node.js 22 or later in the directory containing the Lean sources. Neither script needs third-party packages.

~~~sh
node search.mjs
node refine.mjs
~~~

Each script regenerates its integer witnesses and compares them to the corresponding Lean declarations. The optional flag `--search` runs exploratory simplex optimization as well. The scripts use floating point to find proposals, so changes in numerical libraries may change those proposals. The Lean proofs use no external numerical assumptions and do not invoke these scripts. Lean checks the supplied integers independently.

