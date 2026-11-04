# s-Numbers in Lean 4 / Mathlib

A Lean 4 / Mathlib formalisation of the **Pietsch axiomatic theory of s-numbers**
for bounded linear operators between Banach spaces: the five classical s-number
sequences, the inequalities between them, the singular value decomposition of
compact operators on Hilbert spaces, John's ellipsoid, and entropy numbers. The
project builds without `sorry`, and every theorem uses only the three axioms
Mathlib relies on throughout (`propext`, `Classical.choice`, `Quot.sound`).

* **Blueprint** (the mathematics, with the Lean name at every statement):
  <https://mario-ullrich.github.io/Lean-SNumbers/>
* **Blueprint as PDF**: <https://mario-ullrich.github.io/Lean-SNumbers/blueprint.pdf>
* **Dependency graph**:
  <https://mario-ullrich.github.io/Lean-SNumbers/dep_graph_document.html>

## What are s-numbers?

**s-numbers are a generalisation of singular values** to bounded linear operators
`T : X → Y` between arbitrary Banach (or normed) spaces, while singular values are
only defined for operators between Hilbert spaces.

Following Pietsch's axiomatic approach, an **s-number sequence** is a rule `s`
assigning to each operator `T` a non-increasing sequence of non-negative reals
`s₀(T) ≥ s₁(T) ≥ ⋯ ≥ 0` (indexing starts at `0`) satisfying

* **(S1) norm + monotonicity:** `s₀(T) = ‖T‖` and `s₀(T) ≥ s₁(T) ≥ ⋯ ≥ 0`;
* **(S2) subadditivity:** `sₙ(S + T) ≤ sₙ(S) + ‖T‖`;
* **(S3) ideal property:** `sₙ(B ∘ T ∘ A) ≤ ‖B‖ · sₙ(T) · ‖A‖`;
* **(S4) rank:** `sₙ(T) = 0` whenever `rank T ≤ n`;
* **(S5) norming:** `sₙ(id : ℓ₂ⁿ⁺¹ → ℓ₂ⁿ⁺¹) = 1`.

A *strict* s-number sequence strengthens (S5) to **(S5')** `sₙ(id_X) = 1` for
every space `X` with `dim X > n`, not just `ℓ₂ⁿ⁺¹`. An *additive* one strengthens
(S2) to `s_{n+m}(S + T) ≤ sₙ(S) + s_m(T)`, and a *multiplicative* one strengthens
(S3) to `s_{n+m}(S ∘ T) ≤ sₙ(S) · s_m(T)`. The classical examples are
the **approximation** `aₙ`, **Gelfand** `cₙ`, **Kolmogorov** `dₙ`, **Bernstein**
`bₙ`, and **Hilbert** `hₙ` numbers. In Lean, `SNumbers.IsSNumberSequence` and
`SNumbers.IsStrictSNumberSequence` state the axioms, and each classical example
is proved to satisfy them.

## Main results

Throughout, `T : X → Y` is a bounded operator between normed spaces over `ℝ` or
`ℂ`, and `s`, `t` are s-number sequences.

* **Sandwich theorem.** `hₙ(T) ≤ sₙ(T) ≤ aₙ(T)`: the Hilbert numbers are the
  smallest and the approximation numbers the largest s-numbers
  (`SNumbers.hilbertNumber_le_sn_le_approximationNumber`).
* **Uniqueness on Hilbert spaces.** If `X` and `Y` are Hilbert spaces, then
  `sₙ(T) = aₙ(T)` for every s-number sequence `s` and every bounded `T`
  (`SNumbers.allSNumbers_eq_on_HilbertSpace`). In finite dimension these are
  Mathlib's singular values, `sₙ(T) = σₙ(T)`
  (`SNumbers.sn_eq_singularValues_of_finiteDimensional`).
* **Additivity and multiplicativity.** The approximation, Gelfand and Kolmogorov
  numbers satisfy `s_{n+m}(S + T) ≤ sₙ(S) + s_m(T)` and
  `s_{n+m}(S ∘ T) ≤ sₙ(S) · s_m(T)` (`SNumbers.approximationNumber_additive`,
  `SNumbers.approximationNumber_multiplicative`, and likewise for `gelfandNumber` and
  `kolmogorovNumber`), and the Hilbert numbers satisfy the first
  (`SNumbers.hilbertNumber_additive`). The Bernstein numbers satisfy neither: explicit
  operators built from the identities between `ℓ₂ᴺ` and `ℓ∞ᴺ` violate both
  (`SNumbers.not_additive_bernsteinNumber`, `SNumbers.not_multiplicative_bernsteinNumber`).
* **Gelfand and Kolmogorov numbers against approximation numbers.** The classical
  bound `aₙ(T) ≤ (1 + √n) · min(cₙ(T), dₙ(T))`, via the Kadets–Snobar and
  Garling–Gordon projection theorems
  (`SNumbers.approximationNumber_le_sqrt_mul_min`).
* **Maximal difference theorem.**
  `aₙ(T) ≤ ((n+1)^{n+1} / nⁿ) · hₙ(T) ≤ e · (n+1) · hₙ(T)`
  (`SNumbers.approximationNumber_le_mul_hilbertNumber`,
  `SNumbers.approximationNumber_le_e_mul_hilbertNumber`). Hence
  `sₙ(T) ≤ e · (n+1) · tₙ(T)` for any two s-number sequences `s`, `t`
  (`SNumbers.sn_le_e_mul_tn`), the conjecture of Carl and Pietsch up to the
  constant `e`; in particular `max(cₙ(T), dₙ(T)) ≤ e · (n+1) · bₙ(T)`, the
  Mityagin–Henkin conjecture up to `e`
  (`SNumbers.max_gelfandNumber_kolmogorovNumber_le_e_mul_bernsteinNumber`).
* **The factor `n+1` is order-optimal.** For the inclusion `I : ℓ₁ → ℓ_∞`,
  `hₙ(I) = 1/(n+1)` and `((n+1)/2) · hₙ(I) ≤ cₙ(I)`
  (`SNumbers.L1Linf.hilbertNumber_eq_one_div`,
  `SNumbers.L1Linf.mul_hilbertNumber_le_gelfandNumber`).
* **Schmidt representation.** A compact operator `S : H₁ → H₂` between Hilbert
  spaces is `S = ∑ₖ σₖ · ⟨uₖ, ·⟩ vₖ` with `σₖ = aₖ(S)` decreasing to `0` and
  systems `(uₖ)`, `(vₖ)` that are orthonormal after their zero terms are removed
  (`SVD.IsCompactOperator.SVD`, `SVD.svd_sigma_eq_approx`).
* **John's ellipsoid.** In John position, `id = ∑ᵢ cᵢ · ⟨uᵢ, ·⟩ uᵢ` over contact
  points `uᵢ` with `cᵢ ≥ 0` and `∑ᵢ cᵢ = dim` (`John.john_decomposition`). Hence
  the Kadets–Snobar theorem: every `n`-dimensional subspace of a normed space is
  the range of a projection `P` with `‖P‖ ≤ √n` (`John.exists_projection`).
* **Entropy numbers.** Over `ℝ` and `ℂ` the entropy numbers are a pseudo-s-number
  sequence in Pietsch's sense: they satisfy (S1)–(S3)
  (`SNumbers.isPseudoSNumberSequence_entropyNumber`), and `eₙ(S) > 0` for every
  `S ≠ 0`, so the rank axiom (S4) fails (`SNumbers.entropyNumber_pos`).
  `max(cₙ(S), dₙ(S)) ≤ (n+1) · eₙ(S)`
  (`SNumbers.max_gelfandNumber_kolmogorovNumber_le_succ_mul_entropyNumber`), every
  s-number sequence satisfies `sₙ(S) ≤ 2e · (n+1) · eₙ(S)`
  (`SNumbers.sn_le_two_e_mul_entropyNumber`), and for complete `Y` the operator `S`
  is compact if and only if `eₙ(S) → 0`
  (`SNumbers.isCompactOperator_iff_tendsto_entropyNumber`).

Everything else, including the s-numbers of diagonal operators between `ℓ^p_m`
spaces and the characterisations of compactness by `cₙ`, `dₙ` and, on Hilbert
spaces, by every s-number sequence, is in the blueprint with its Lean name at
every statement.

## Palomar registry

The [Palomar registry](https://palomar-registry.org) re-checks a registered proof at a
fixed commit. The maximal difference theorem is registered as
[PALOMAR-2026-09-07-000008](https://palomar-registry.org/entry?id=PALOMAR-2026-09-07-000008&version=1),
checked at commit
[`085b299`](https://github.com/mario-ullrich/Lean-SNumbers/tree/085b29905f46bc4e61e19be642699153bdb99c2d).

## Organisation

Three libraries. `SNumbers` holds the theory: the axioms, the five classical
sequences, the inequalities between them, entropy numbers, and the examples.
`BasicResults` holds general functional analysis that Mathlib lacks: the SVD of compact operators, determinant identities, John's ellipsoid,
Auerbach's lemma, and a spectral toolkit; [MathlibCandidates.md](MathlibCandidates.md)
lists what could be upstreamed. `AddOns` measures compactness by s-numbers.

`Palomar/` holds the registry submissions, one directory per entry: a `Challenge` module
states the registered theorems on Mathlib alone, with `sorry` in place of the proofs as
the registry format requires, and a `Solution` module proves them from the development.
Build it separately with `lake build Palomar`.

## Building

Requires [`elan`](https://github.com/leanprover/elan). The Lean version is pinned
in `lean-toolchain` and Mathlib in `lake-manifest.json`, so a clone builds against
Lean / Mathlib `v4.35.0`:

```bash
lake exe cache get   # downloads the prebuilt Mathlib oleans
lake build           # builds the project
```

Run `lake` from inside this folder, since `elan` reads `lean-toolchain` from the
working directory, and do not run `lake update`: it re-resolves the dependencies and
makes the build non-reproducible.

The blueprint follows the
[leanblueprint](https://github.com/PatrickMassot/leanblueprint) convention and needs a
TeX installation, `graphviz` for the dependency graph, and the `leanblueprint` package:

```bash
leanblueprint pdf          # blueprint/print/print.pdf
leanblueprint web          # blueprint/web/index.html and the dependency graph
python blueprint/scripts/check_lean_decls.py   # checks that every \lean{Decl} resolves
```

On Windows, set `PYTHONUTF8=1` before `leanblueprint web` (in PowerShell
`$env:PYTHONUTF8 = 1`): without it plasTeX writes some characters of the pages, the
proof arrows among them, through the system code page, and the browser shows them
garbled. The GitHub Actions build runs on Linux, where UTF-8 is the default.

GitHub Actions builds the project and the blueprint on every push to `main`, and deploys
the blueprint to GitHub Pages. Neither output is committed. To read a local build, or the
workflow artifact `blueprint-YYYYMMDD` of a run, serve its folder (for instance with
`python -m http.server` inside it) rather than opening `index.html` from disk: the
dependency graph is drawn in the browser, and its files do not load under `file://`.

At a Mathlib version bump, check that every Lean name in backticks in this README, in
`MathlibCandidates.md` and in the doc comments still exists, since the compiler never
resolves them, and re-read `MathlibCandidates.md`: a claim that Mathlib lacks a result
cannot fail a build once the result is upstreamed.

## AI assistance

This project started out written by hand, and as it grew I used AI assistance
more and more. By now, most of the Lean proofs were produced this way. What I did
throughout: design the structure of the development, and check and revise the
statements of all definitions and results. The proofs themselves are guaranteed
by the Lean kernel. The proof script of the John decomposition
(`John.john_decomposition`) I have not reviewed line by line; it follows the
classical variational argument and is checked by the kernel like everything else.

## License

Apache 2.0, the same as Mathlib. See [LICENSE](LICENSE).

## References

* D. Krieg, E. Novak, M. Ullrich, *On the power of adaption and randomization*,
  Forum of Mathematics, Sigma **13** (2025), e152,
  [doi](https://doi.org/10.1017/fms.2025.10101),
  [arxiv](https://arxiv.org/abs/2406.07108). Source of the Bernstein–Gelfand
  bound `cₙ ≤ √(n+1) · bₙ`.
* A. Pietsch, *s-Numbers of operators in Banach spaces*, Studia Math. **51**
  (1974), 201–223, [doi](https://doi.org/10.4064/sm-51-3-201-223).
* A. Pietsch, *Operator ideals*, North-Holland Mathematical Library 20,
  North-Holland, 1980,
  [doi](<https://doi.org/10.1016/S0924-6509(09)X7001-7>).
* A. Pietsch, *Eigenvalues and s-numbers*, Cambridge Studies in Advanced
  Mathematics 13, Cambridge University Press, 1987,
  [link](https://zbmath.org/3996455).
* M. Ullrich, *Inequalities between s-numbers*, Advances in Operator Theory **9**
  (2024), no. 4, article no. 82,
  [doi](https://doi.org/10.1007/s43036-024-00386-x),
  [arxiv](https://arxiv.org/abs/2405.05509). A simple proof and a slight
  improvement of Pietsch's bound `max(cₙ, dₙ) ≤ (n+1) · (h₀ ⋯ hₙ)^{1/(n+1)}`,
  which the maximal difference theorem sharpens.
* M. Ullrich, *On bounds between all s-numbers and widths of convex sets*,
  preprint, 2026, [arxiv](https://arxiv.org/abs/2608.05024). Source of the
  maximal difference theorem `aₙ ≤ e · (n+1) · hₙ`.
