# Hua's sixth-moment bound for cubic Weyl sums, in Lean 4

A self-contained formalisation of

```math
\int_0^1 \Big|\sum_{n\le N} e(\alpha n^3)\Big|^6\,d\alpha \;\ll_\varepsilon\; N^{7/2+\varepsilon},
```

i.e. the $k=3$ case of Hua's lemma (Hua, 1938), equivalently the count of solutions of the additively cubic equation is

```math
\bigl|\{(x,y,z,x',y',z')\in[1,N]^6 : x^3+y^3+z^3 = x'^3+y'^3+z'^3\}\bigr| \;\ll_\varepsilon\; N^{7/2+\varepsilon}.
```

The formal statement (`HuaCubicSixthMoment.SixthMoment.sixth_moment_le`):

```lean
theorem sixth_moment_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ θ in (0:ℝ)..1, ‖goldbachSum (fun n : ℤ => n^3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 6
        ≤ C * (N : ℝ) ^ ((7 : ℝ) / 2 + ε)
```

## Status

* Lean `v4.36.0`, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
* 18 files, ≈8,980 lines, **no `sorry`/`admit`/`axiom`/`opaque`/`native_decide`**.
* `#print axioms` on every top-level theorem gives exactly
  `[propext, Classical.choice, Quot.sound]`.
* The whole library builds with `lake build` (18 targets, `Build completed
  successfully (18286 jobs)`), and each file also compiles on its own; see
  *Building*.

**Scope.** This is the unconditional $N^{7/2+\varepsilon}$ bound. It is **not** the
critical exponent $N^{3+\varepsilon}$ (Henriot–Hughes, *Math. Ann.* 372 (2018),
Conjecture (1.3) at $p=2k$; equivalently Hooley's sixth-moment conjecture /
Hypothesis $K^*$ for $k=3$), and it is **not** the Vinogradov mean value
theorem ($I_{12}\ll N^{6+\varepsilon}$). No new mathematics is claimed and no
priority is claimed.

## Proof route (as formalised)

| # | file | main content |
|---|---|---|
| 1 | `WeylDifferencing.lean` | `‖S‖² = Σ_h T_h`, `(x+h)³−x³ = h(3x²+3xh+h²)`, reindexing `A×A` by the difference `h` |
| 2 | `WeylGeometric.lean` | `‖Σ_{n<N} e(nt)‖ ≤ 2/‖e(t)−1‖` (uniform in `N`, also for `N=0`), `‖e(t)−1‖ ≤ 2π‖t‖` |
| 3 | `WeylPhaseEquiv.lean` | `h(3m²+3mh+h²) = h(3m'²+3m'h+h²) ↔ m = m' ∨ m+m' = −h`; the off-diagonal pairs are exactly those symmetric about `−h/2` (counterexample for `h=2, S={−1}`) |
| 4 | `WeylLowerBound.lean` | `4‖t‖ ≤ ‖e(t)−1‖` for `‖t‖ ≤ 1/2` (via `2|sin πt|` and `sin x ≥ 2x/π`) |
| 5 | `WeylSecondDiff.lean` | `(m+h+k)³−(m+h)³−(m+k)³+m³ = 3hk(2m+h+k)`; geometric sum with a linear phase |
| 6 | `WeylShiftBound.lean` | second differencing: `‖Σ_{m≤N} e(t m³)‖² ≤ Σ_{|h|≤N} (N + Σ_{0<|k|<N} min(N, 2/‖e(6hkt)‖))` |
| 7 | `DirichletGrouping.lean` | `distInt`, `Σ_{h≤H} min(M, 1/distInt(ht)) ≤ 2qH` for `|t−a/q| ≤ 1/q²`, `H ≤ q/2` |
| 8 | `WeylFourthMoment.lean` | `‖Σ_{m∈Icc 1 N} e(t m³)‖⁴ ≤ (2N+1)·Σ_h (N + Σ_k min(N, 2/‖e(6hkt)‖))` |
| 9 | `QuadraticGaussSum.lean` | odd complete quadratic Gauss sums: `‖Σ_{x<q} e(a x²/q)‖² = q` (parity change of variables, `u ↦ u−v`, `v ↦ u+v`) |
| 10 | `FourthMomentAssembly.lean` | `‖S‖⁴ ≤ |A−A| · Σ_h ‖T_h‖²` |
| 11 | `MomentIdentity.lean` | orthogonality: `∫‖S‖^{2m} = #{((u_i),(v_i)) : Σ f(u_i) = Σ f(v_i)}` for any `m ≥ 1` |
| 12 | `CubicDifferenceDivisor.lean` | `u³−v³ = D ≠ 0` has at most `τ(|D|)` solutions with `1 ≤ u,v ≤ N` (at most `2τ(|D|)` in a symmetric box; the factor 2 is sharp, `D=1` witnesses `(1,0),(0,−1)`) |
| 13 | `DivisorBound.lean` | subpower divisor bound: `∀ η>0 ∃ C>0 ∀ n≥1, τ(n) ≤ C·n^η` |
| 14 | `FourthMomentBound.lean` | `I₄ := ∫‖S_A‖⁴ ≤ C_η N^η |A|²` |
| 15 | `EighthMomentCos.lean` | `‖S‖⁴ ≤ Σ_v c_v cos(vθ)` with `c_v = #{(h,l,x) : v = 3hl(2x+h+l)}` |
| 16 | `CountBounds.lean` | `c_0 ≤ 3(2N+1)²`, and `c_v ≤ C N^η` for `v ≠ 0` (quadrant injection into `{(h,l) : hl ∣ v/3}`) |
| 17 | `EighthMomentBound.lean` | `I₈ ≪ N^{5+η}` (Hua 1938: `r(v) ≥ 0`, `r(0) = I₄`, `Σ_v r(v) ≤ N⁴`) |
| 18 | `SixthMoment.lean` | Hölder `I₆ ≤ (I₄I₈)^{1/2}` and the final `C·N^{7/2+ε}` |

Files are independent (no cross-imports): each `import Mathlib` and re-derives the
few definitions it needs, so every row of the table can be read on its own.

## Building

```bash
lake exe cache get    # once: prebuilt Mathlib oleans
lake build            # builds all 18 files as library targets
```

The whole library has been built from scratch with this sequence on
Ubuntu 24.04 (WSL 2) with Lean `v4.36.0` and the pinned Mathlib
(`Build completed successfully (18286 jobs)`).

The files are also independent of each other (no cross-imports): each does
`import Mathlib` and re-derives the few definitions it needs, so a single file
can be checked alone:

```bash
lake env lean HuaCubicSixthMoment/SixthMoment.lean   # final theorem, ~35 s
```

If your Mathlib oleans were built outside this project and are reused through a
junction/symlink (a common Windows trick to avoid downloading them twice),
Lake's library target may fail while reading `Mathlib/…/*.olean.private`.
That is an environment artefact, not a source error: fall back to compiling the
files one by one with

```bash
bash verify.sh        # Linux / macOS / WSL
pwsh -File verify.ps1 # Windows
```

## Prior art and attribution

* `waring-lean4` (Apache-2.0) contains the generic differencing skeleton
  (`normSq_expSum_le`, `sum_diff_fiber`); the step-1 reindexing here follows the
  same idea. It was checked to run unmodified against exactly this toolchain.
* Atlas, `MathlibExt/NumberTheory/HilbertWaring.lean` (arXiv:2605.29955), has a
  Hilbert–Waring development.
* Mathlib has no Weyl sums, no circle-method infrastructure and no zero-free
  region machinery; everything here is built from Mathlib's analysis,
  `Finset` and number-theory basics.

If you know of an existing formalisation of this bound, please open an issue —
we could not find one, but absence of evidence is not evidence of absence.

## Honesty note

This library was written with AI assistance (LLM agents under human
direction). Every file was compiled and audited by the maintainer, the
statements were checked line by line against the mathematical source, and
`#print axioms` was checked on each top-level theorem. Review and corrections
are welcome.

## License

Apache-2.0, see `LICENSE`.
