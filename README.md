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

