# Non-Existence of Universal Sphere-Bounded Cubic Polynomials and a Low-Dimensional Dichotomy (MathOverflow 370517)

Unconditional Lean 4 resolution of
[MathOverflow question 370517](https://mathoverflow.net/questions/370517) (*"\"Universal\"
polynomial of bounded norm on the sphere"*, posed by Hans on August 31, 2020 and revised on
September 3, 2020), establishing non-existence of isometrically universal sphere-bounded
homogeneous cubic polynomials in every dimension $n \ge 6$ alongside an affirmative companion
theorem for every dimension $n \le 2$, together with a standalone AMS LaTeX paper.

## Main Results

For integers $d, n \ge 0$, write $B_{d,n}$ (`IsBoundedHomog d n`) for the set of real homogeneous
degree-$d$ polynomials $f \in \mathbb{R}[x_1, \dots, x_n]_d$ satisfying $|f(x)| \le 1$ for every
unit vector $x \in S^{n-1} \subset \mathbb{R}^n$. Elementary universal polynomials exist for
$d = 1$ ($N = n + 1$) and $d = 2$ ($N = 2n$, or $N = 3n$ with silent variables); Hans asked whether
for $d = 3$ and every $n$ there exist $N$ and $F \in B_{3,N}$ such that every $f \in B_{3,n}$ has
the form $f = F \circ U$ for some Euclidean linear isometry $U : \mathbb{R}^n \to \mathbb{R}^N$.

1. **`Mathoverflow370517.not_exists_universal_cubic`**: For every $n \ge 6$, there do not exist
   $N \in \mathbb{N}$ and $F \in B_{3,N}$ representing every $f \in B_{3,n}$ as $f = F \circ U$
   for a linear isometry $U : \mathbb{R}^n \to \mathbb{R}^N$. Identifying
   $\mathbb{R}^6 \cong \mathbb{C}^3$, the normalized complex Hesse pencil
   $$f_t(z_0, z_1, z_2) = \frac{3\sqrt{3}}{\sqrt{t^2 + 3t + 9}}\,\mathrm{Re}(z_0^3 + z_1^3 + z_2^3 - t z_0 z_1 z_2)$$
   lies in $B_{3,6}$ for all $t \ge 30$ and attains $+1$ on an $18$-point orbit on $S^5$ whose
   real quadratic vanishing ideal is purely Hermitian; first-order contact and $O(6)$-invariant
   apolar orthogonality force every squared apolar norm
   $\|f_t\|_{\mathrm{ap}}^2 = 648(18 + t^2)/(t^2 + 3t + 9)$ ($t \in [30, 39]$) to be a critical
   value of a single smooth functional on linearly independent $6$-frames in $\mathbb{R}^N$,
   contradicting a self-contained real-valued $C^\infty$ Morse–Sard theorem.
2. **`Mathoverflow370517.mathoverflow_370517`**: Resolves MathOverflow question 370517 in the
   negative by specializing to $n = 6$.
3. **`Mathoverflow370517.exists_universal_cubic_le_two`**: For every $n \le 2$, there exists an
   explicit polynomial $F \in B_{3,7}$ — Cartan's isoparametric cubic $\sqrt{6}\,\mathrm{tr}(X^3)$
   on $\mathrm{Sym}_3^0(\mathbb{R}) \oplus \mathbb{R}^2$ — representing every $f \in B_{3,n}$ via a
   linear isometry $U : \mathbb{R}^n \to \mathbb{R}^7$. Determining the sharp dimensional threshold
   $n_*(3) \in \{3, 4, 5, 6\}$ remains open.

All theorems use strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`,
zero custom axioms, zero `decide` tactic or `native_decide`, zero `maxHeartbeats` overrides) and
only four fine-grained Mathlib imports.

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (56 lines).
- `Solution.lean` — re-exports `Mathoverflow370517` for mechanical verification by `lake comparator`.
- `Mathoverflow370517.lean` — complete self-contained Lean 4 formalization (5,153 lines).
- `paper/mathoverflow_370517.tex`, `paper/mathoverflow_370517.pdf` — standalone 13-page AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification (3 exported theorems).
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
