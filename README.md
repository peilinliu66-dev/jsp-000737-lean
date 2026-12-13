# Short intervals between divisors and sums of powerful numbers

Peilin Liu · 13 December 2026 · Lean 4.34.1

[Divisors in intervals of small relative length](https://github.com/peilinliu66-dev/number-theory-notes/blob/dce003841dc79c101c60f68a4664398a731421d0/JSP-000737.md)

[ShortDivisors.short_interval](JSP737/Divisors.lean) gives a single bound for all positive integers n and all positive real X, for every fixed positive δ. It counts divisors in the closed interval from X to X(1 + n^(-δ)). The argument applies the joint radical theorem over the rationals to a tuple of divisor ratios. The product formula bounds the cost of the primes of n just once. The Schwartz–Zippel bound supplies a tuple outside the exceptional hypersurface.

* [JSP-000737 / Erdős 886](https://www.erdosproblems.com/886) · [JSP737.lean](JSP737.lean) proves `Erdos886.erdos_886` with a bound depending only on ε. [Verify886.lean](Verify886.lean) expands the interval and checks the axioms.
* [JSP-000738 / Erdős 887](https://www.erdosproblems.com/887) · [JSP738.lean](JSP738.lean) proves `Erdos887.uniform_bound` for all positive C and n ≥ max(1,C^8), then both formulations `erdos_887.parts.i` and `erdos_887.parts.ii`. [Verify887.lean](Verify887.lean) checks the real interval and the axioms.
* [JSP-000724 / Erdős 873](https://www.erdosproblems.com/873) · [JSP724.lean](JSP724.lean) proves `Erdos873.uniform` and `Erdos873.erdos_873`. [Verify873.lean](Verify873.lean) expands the count and prints both axiom lists. The direct argument sums increments of a truncated logarithm over a fixed shift. It proves the all-threshold counting assertion from [Corollary 2](https://github.com/peilinliu66-dev/number-theory-notes/blob/1dde1bf6063fa2469b7d0dcd6ddba22127ff6957/JSP-000724.md), with k independent of the sequence.
* [JSP-000784 / Erdős 943](https://www.erdosproblems.com/943) · [JSP784.lean](JSP784.lean) proves `Erdos943.subpower` and `Erdos943.erdos_943`. [Verify943.lean](Verify943.lean) expands both the ordered representation count and the prime-square condition. This proves the pointwise conclusion in [Corollary 2 of the note](https://github.com/peilinliu66-dev/number-theory-notes/blob/0e04ff68b4b7857485c1eb0e4cf837f4778b5969/JSP-000784.md) by a variant of the argument. In the formal proof, group by the gcd, extract the square of the radical supported away from n, and apply the joint bound to control large residual factors for each gcd. For fixed residual factors, [Roots](JSP784/Roots.lean) and [Count](JSP784/Count.lean) use elementary modular arithmetic. [Tau](JSP784/Tau.lean) deduces a divisor bound from the short-interval result. [Total](JSP784/Total.lean) includes both endpoints because the prime-square predicate holds vacuously at zero.
* [JSP-000777 / Erdős 935](https://www.erdosproblems.com/935) · [JSP777.lean](JSP777.lean) proves all three parts. [Verify935.lean](Verify935.lean) expands the powerful part and checks each theorem. [Frame](JSP777/Frame.lean), [Local](JSP777/Local.lean) and [Bound](JSP777/Bound.lean) specialize OpenAI's [linear forms bound](OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean) to fixed consecutive shifts. [Parts](JSP777/Parts.lean) and [Upper](JSP777/Upper.lean) pass to powerful parts. [Recurrence](JSP777/Recurrence.lean) starts at x=5 and iterates the fifth Chebyshev polynomial, preserving x−1 as a square and x+1 as six times a square. Each step gains another factor of 5 in x. This is a different sequence from the one in the [mathematical note](https://github.com/peilinliu66-dev/number-theory-notes/blob/4cb58e7851bf3262696d54c3daea908f8d9c63c4/JSP-000777.md). See §4 there for the prior work on the individual lower bounds. All three Lean proofs use the fixed-block formulation.
* [JSP-000303 / Erdős 367](https://www.erdosproblems.com/367) · [JSP303.lean](JSP303.lean) proves the subpower correction to the quadratic bound, the exact threshold for the quadratic bound, and the higher-full-parts limsup with an exponent depending on r. It also gives a counterexample to the universal-exponent reading. [Verify367.lean](Verify367.lean) expands the main statement and checks six declarations. The lower bound for quadratic growth uses the same new [recurrence](JSP777/Recurrence.lean) as the 935 proof. See the [mathematical note](https://github.com/peilinliu66-dev/number-theory-notes/blob/617e245a954e99ba74f8f9cf05a6016af8895687/JSP-000303.md) for prior results and additional quantitative bounds.

## Build

From the root on Linux or WSL with elan installed, run

```bash
export LEAN_NUM_THREADS=5
lake exe cache get $(cat mathlib-imports.txt)
lake build JSP737
lake env lean Verify886.lean
lake build JSP738
lake env lean Verify887.lean
lake build JSP724
lake env lean Verify873.lean
lake build JSP784
lake env lean Verify943.lean
lake build JSP777
lake env lean Verify935.lean
lake build JSP303
lake env lean Verify367.lean
```

The local axiom checks for the short-interval bound and main theorem returned only `propext`, `Classical.choice` and `Quot.sound`. Mathlib is pinned in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json).

## Credits

Peilin Liu developed the application and formalized it with OpenAI Codex. The [joint radical bound](OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean) and its dependencies in OAI are from [OpenAI Math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI). The files preserve their original sources. We use Mathlib for the polynomial grid bound and standard results. The indicator, convolution, sumRep, Full and Powerful definitions for 943 follow the FormalConjecturesForMathlib files credited in [Factors](JSP784/Factors.lean) and [Total](JSP784/Total.lean). The target definitions and statements are adapted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/80b5e122847483703fb0590189ef3d101a9f1f76/FormalConjectures/ErdosProblems). The proofs in the JSP files are supplied here. See [LICENSE](LICENSE).


## Square sums and Erdős 885

[JSP736.lean](JSP736.lean) proves `Erdos885.erdos_885`, the negation of the [original question](https://www.erdosproblems.com/885). For some absolute K, every set of at least K distinct positive integers has fewer than K common factor differences. The two-integer version in the short prize description has a different answer. The [mathematical note](https://github.com/peilinliu66-dev/number-theory-notes/blob/fdc57710bf96fc8580b889d2f22027fa7c308edb/JSP-000736.md) uses genus-two curves. The formal proof instead applies [the square rectangle theorem](SquareGrid.lean) to the sets of 4N and d², since 4ab + (a − b)² = (a + b)².

In a four-by-four rectangle of nonzero rational squares xᵢⱼ = aᵢ + bⱼ, a column and one entry from each remaining column give seven integral basis coordinates. [Frames](SquareGrid/Frames.lean) also includes transposed bases. At a place v put wᵢⱼ = log max |x|ᵥ − log |xᵢⱼ|ᵥ and write S for the sum of the weights. [Weights](SquareGrid/Weights.lean) and [Select](SquareGrid/Select.lean) show that a basis can collect at least 4S/9 plus the local radical. At a finite place with nonzero radical, every positive weight is at least twice the prime step. A full positive row and a full positive column would force every weight to be positive. [Local](SquareGrid/Local.lean) sums the bound to obtain 64H/9 plus the radical, with H the logarithmic projective height.

[Height](SquareGrid/Height.lean) uses OpenAI's [uniformFormsBound](OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean) with coefficient 7 + 1/18. The radical cancels, leaving H bounded off one hypersurface. Northcott gives finitely many ratios there. Multiplying the exceptional equation by the corresponding linear forms gives a nonzero polynomial vanishing on every such rectangle. [Avoid](SquareGrid/Avoid.lean) pulls it back to eight independent summands, includes factors excluding zero sums, and applies Schwartz–Zippel on a product of finite sets. This bounds the smaller side even when zero sums are allowed.

The definitions and question follow [Formal Conjectures, 885](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/885.lean). The application and proof are by Peilin Liu with the assistance of OpenAI Codex. The upstream credits above apply.

```bash
export LEAN_NUM_THREADS=5
lake exe cache get $(cat mathlib-imports.txt)
lake build JSP736
lake env lean Verify885.lean
```

## Erdős 782, both questions

[JSP642.lean](JSP642.lean) uses the same [square rectangle theorem](SquareGrid.lean) to settle both parts of [Erdős 782](https://www.erdosproblems.com/782). The definitions and questions follow [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/782.lean). See also the [mathematical note](https://github.com/peilinliu66-dev/number-theory-notes/blob/550a62e60cbfd12c7ab0c0f00f410b7700b7febb/JSP-000642.md) for an argument via curves.

1. For each fixed C, color a starting position by the next K step errors in {0,…,C}, where K is the constant from the rectangle theorem. A sufficiently long sequence supplies K starts with the same color. Their starting values and the first K offsets form two sets of K distinct integers whose sums are all squares, a contradiction.
2. Split 2K nonzero directions into two groups of K. Adding a positive direction increases the maximum subset sum and adding a negative direction decreases the minimum. Each group thus supplies at least K+1 distinct subset sums. Add the base point to the first set. Every cross sum belongs to the cube, again a contradiction. Neither positivity nor uniqueness of subset sums is required.

Peilin Liu developed the proofs with OpenAI Codex. Both parts use the above linear forms argument. For prior work on part (i) see [KitaKen1's separate formalization](https://github.com/KitaKen1/erdos782-square-quasiprogressions). The proofs here do not import or adapt that code.

```bash
export LEAN_NUM_THREADS=5
lake exe cache get $(cat mathlib-imports.txt)
lake build JSP642
lake env lean Verify782.lean
```

## Erdős 145, moments of squarefree gaps

[JSP146.lean](JSP146.lean) proves `Erdos145.erdos_145` for every real exponent α ≥ 0. The sum includes precisely the gaps whose left endpoints satisfy sₙ ≤ x, with x real. The [original question](https://www.erdosproblems.com/145) asks for existence of the limit. This is the single-gap existence conclusion in [Corollary 2 of the mathematical note](https://github.com/peilinliu66-dev/number-theory-notes/blob/061b9de394ecaa1720b819c1e736705a63142a00/JSP-000146.md). The Lean statement does not assert the short-interval, joint-moment or complex-analytic extensions.

* [Basic](JSP146/Basic.lean) enumerates squarefree numbers using Nat.nth and bounds each gap by its left endpoint via Bertrand. [Sieve](JSP146/Sieve.lean) bounds the number of positions covered by small squares.
* [Blocks](JSP146/Blocks.lean) finds a fixed-length window in each long gap of size d. For every positive integer k and sufficiently large d, at least k positions in that window admit primes p > d/16 with p² dividing the position and (p²)ᵏ ≤ 2X. This uses [Consecutive.upper](JSP777/Upper.lean) for length 64k and the product bound on powerful parts. Distinct gaps give distinct windows.
* [Tuples](JSP146/Tuples.lean) bounds the number of compatible starts by spacing modulo a product of coprime prime squares. [Tail](JSP146/Tail.lean) sums over offset and prime tuples, giving a frequency bound Cₖ/dᵏ, uniform in X.
* [Pattern](JSP146/Pattern.lean) approximates each prescribed gap by a periodic finite sieve with a quantified error. [Density](JSP146/Density.lean) proves convergence of its frequency. Grouping the moment by gap size and applying Tannery's theorem with k > α+1 gives the limit, then the floor ratio transfers it to real cutoffs.

Peilin Liu developed the application with OpenAI Codex. The statement and definitions follow [Formal Conjectures, 145](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/145.lean). The OpenAI Math dependencies for the earlier fixed-block result are credited above.

```bash
export LEAN_NUM_THREADS=5
lake exe cache get $(cat mathlib-imports.txt)
lake build JSP146
lake env lean Verify145.lean
```
