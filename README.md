# Erdős Problem 12 — Schoen's Pairwise-Coprime $O(N^{2/3})$ Upper Bound in Lean 4

## 1. Overview

This repository provides a complete, self-contained Lean 4 formalization of Schoen's upper bound for Erdős Problem 12 (`Erdos12.erdos_12.variants.schoen` from `google-deepmind/formal-conjectures`): if an infinite set $A \subseteq \mathbb{N}$ of pairwise coprime integers has no distinct elements $a, b, c \in A$ with $a \mid (b + c)$ and $b, c > a$, then

$$|A \cap \{1, \dots, N\}| \le C \cdot N^{2/3}$$

holds for an absolute constant $C > 0$ (explicitly $C = 100$) and infinitely many $N \in \mathbb{N}$.

## 2. Target Statement & Upstream Alignment

- **Upstream source**: [`FormalConjectures/ErdosProblems/12.lean`](https://github.com/google-deepmind/formal-conjectures/blob/53841f2d323f80ce0df7791e2462271084acc89e/FormalConjectures/ErdosProblems/12.lean) at commit `53841f2d323f80ce0df7791e2462271084acc89e`.
- **Target theorem**: `Erdos12.erdos_12.variants.schoen`
- **Alignment status**: `EXACT` — `Challenge.lean` reproduces `Erdos12.IsGood` and `Erdos12.erdos_12.variants.schoen` verbatim from upstream.

```lean
abbrev IsGood (A : Set ℕ) : Prop := A.Infinite ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ∣ b + c → a < b →
  a < c → b = c

theorem erdos_12.variants.schoen (A : Set ℕ) (hA : IsGood A) (hA' : A.Pairwise Nat.Coprime) :
    ∃ C > (0 : ℝ), {N : ℕ | (A ∩ Icc 1 N).ncard ≤ C * (N : ℝ) ^ (2 / 3 : ℝ)}.Infinite
```

## 3. Mathematical Proof Outline

The formal proof in `Solution.lean` is completely self-contained and proceeds in five stages:

1. **Modular residue avoidance (`good_coprime_residues_le_half`)**: For any $a \in A$ with $a \ge 2$ and any finite subset $S \subseteq A \cap (a, \infty)$, pairwise coprimality excludes $0 \bmod a$, and the `IsGood` condition ensures that opposite residue classes $\{h, a - h\}$ cannot both appear in $S \bmod a$ (except at most one self-opposite class $h = a/2$ when $a$ is even). Hence $S$ occupies at most $\lfloor a/2 \rfloor$ residue classes modulo $a$.
2. **Discrete Parseval & Cauchy–Schwarz (`discrete_parseval_mod`, `nonzero_harmonics_ge_sq`)**: For $S \subseteq \mathbb{N}$ and $q \ge 2$, orthogonality of $q$-th roots of unity gives $\sum_{r=0}^{q-1} |S(r/q)|^2 = q \sum_{h=0}^{q-1} |\{n \in S : n \equiv h \pmod q\}|^2$. When $S$ uses at most $q/2$ residues, Cauchy–Schwarz yields $\sum_{r=1}^{q-1} |S(r/q)|^2 \ge |S|^2$.
3. **Farey separation for pairwise coprime moduli (`coprime_farey_sep`)**: For pairwise coprime moduli $q \in \mathcal{Q} \subseteq [2, Q]$, the fractions $\{r/q : q \in \mathcal{Q},\; 1 \le r < q\} \subset [0, 1)$ are pairwise distinct and $1/Q^2$-well-spaced modulo $1$.
4. **Gallagher's 1D Sobolev Large Sieve (`gallagher_point_bound`, `parseval_unit_interval`, `large_sieve_inequality`)**: Centering the exponential sum at integer shift $M = \lfloor N/2 \rfloor$ preserves $1$-periodicity. Applying the Fundamental Theorem of Calculus and pointwise AM-GM with $\lambda = 2\pi N$, summing over sorted non-overlapping intervals of width $\delta = 1/Q^2$, and evaluating the unit-interval integrals via Parseval gives $\sum_{q \in \mathcal{Q}} \sum_{r=1}^{q-1} |S(r/q)|^2 \le (Q^2 + 4\pi N)|S|$.
5. **Contradiction at $N = Q^2$ (`erdos_12.variants.schoen`)**: Assuming $|A \cap [1, X]| > 100 X^{2/3}$ for all $X > M_0$, setting $Q = \max(M_0 + 1, 1000)$, $N = Q^2$, $\mathcal{Q} = A \cap [2, Q]$, and $S = A \cap (Q, N]$ yields $|\mathcal{Q}| \ge 90 Q^{2/3}$ and $|S| \ge 90 Q^{4/3}$, so $8100 Q^2 \le |\mathcal{Q}| |S| \le (1 + 4\pi) Q^2 < 14 Q^2$, a contradiction.

## 4. Repository Structure

| File | Role |
|---|---|
| `Challenge.lean` | Exact upstream statement (`IsGood` and `erdos_12.variants.schoen`, retaining `sorry` for comparator verification). |
| `Solution.lean` | Complete, zero-`sorry` Lean 4 proof using only standard axioms. |
| `comparator.json` | Palomar comparator configuration (`Challenge` vs `Solution`, 3 permitted standard axioms). |
| `formalization.yaml` | Palomar Registry v0.4 metadata. |
| `.github/workflows/palomar-preflight.yml` | Official Palomar Preflight verification workflow. |
| `lakefile.toml` / `lean-toolchain` | Lake project manifest and Lean 4.36.0 toolchain pin. |

## 5. Toolchain & Dependencies

- **Lean**: `leanprover/lean4:v4.36.0`
- **Mathlib**: commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## 6. Build & Verification Instructions

```bash
lake build Challenge Solution
```

To verify axioms locally:

```bash
lake env lean -c /dev/null --stdin << 'EOF'
import Solution
#print axioms Erdos12.erdos_12.variants.schoen
EOF
```

## 7. Axiom & Soundness Audit

- **Axioms used**: `[propext, Classical.choice, Quot.sound]` only.
- **Forbidden constructs**: zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms in `Solution.lean`.
- **Comparator check**: `Challenge.lean` and `Solution.lean` are built independently with no `import Challenge` in `Solution.lean`.

## 8. Scope & Limitations

- This formalization proves `Erdos12.erdos_12.variants.schoen` with explicit constant $C = 100$.
- It does not formalize Baier's logarithmic improvement (`erdos_12.variants.baier`) or the open reciprocal-sum conjecture (`erdos_12.parts.iii`).
- Review status is `agent-reviewed`; no independent human peer review of the Lean proof is claimed.

## 9. Literature References

1. T. Schoen, *On a problem of Erdős and Sárközy*, Journal of Combinatorial Theory, Series A **94** (2001), no. 1, 191–195. DOI: `10.1006/jcta.2000.3142`.
2. P. Erdős and A. Sárközy, *On the divisibility properties of sequences of integers*, Proc. London Math. Soc. (3) **21** (1970), 97–101.
3. P. X. Gallagher, *The large sieve*, Mathematika **14** (1967), 14–20.
4. `google-deepmind/formal-conjectures`, [`FormalConjectures/ErdosProblems/12.lean`](https://github.com/google-deepmind/formal-conjectures/blob/53841f2d323f80ce0df7791e2462271084acc89e/FormalConjectures/ErdosProblems/12.lean).

## 10. Authorship & AI Assistance Disclosure

- **Author & Maintainer**: 洪浩淼 (Hong Haomiao) / `dumbjack`
- **AI Assistance**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. License

Licensed under the Apache License, Version 2.0. See `LICENSE` for details.
