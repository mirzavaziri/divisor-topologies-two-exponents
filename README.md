# Divisor topologies on p^α q^β and p^α q^β r: code and data

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25581900.svg)](https://doi.org/10.5281/zenodo.25581900)

Ancillary files for the paper

> M. Mirzavaziri and D. Yaqubi, *Divisor topologies on p^α q^β and p^α q^β r*, preprint, 2026.

A divisor topology on m is a set of divisors of m that contains 1 and m and is closed under gcd and lcm.
The paper counts the divisor topologies on p^α q^β and on p^α q^β r for all exponents, and studies the
diagonal p^n q^n. Theorem, lemma and section numbers below refer to the paper.

## Notation

| symbol | meaning |
|---|---|
| T(α,β,γ) | number of divisor topologies on p^α q^β r^γ |
| M(m,n,k) | mergings of three chains of sizes m, n, k (no two elements of one chain equivalent) |
| F(m,n,k) | partial orders extending the three chains |
| a, b | the series with a(1−b) = X and b(1−a) = Y |

## Verification scripts

| file | what it checks | time |
|---|---|---|
| `check_third_prime.py` | closed forms for p^α q^β and p^α q^β r, the residues in the proof of Theorem 7.1, Corollary 8.2, transcription of the conjectured formulas | about 30 s |
| `check_diagonal.py` | differential equation, recurrence and asymptotic constant for p^n q^n (Section 5) | about 10 s |
| `check_tables.py` | the tables in `data/` against Theorems 7.1 and 8.1 and Conjectures 9.2 and 9.3; comparison of the independent programs | a few seconds |
| `search_denominator.py` | search for a denominator of Φ₂ with no assumption on its shape (Section 9) | a few seconds |

`closed_forms.py` holds the numerators N₁, K₁, N₂, K₂, N₃. The scripts need Python 3 with `sympy`, `numpy` and
`mpmath`. `make check` runs the first three.

The formulas for k = 2 and k = 3 (Conjectures 9.2 and 9.3) are **conjectures**: they were fitted to the tables in
`data/` and are not proved.

## Programs

`make` builds four C programs (gcc, 128-bit integers).

| file | usage | output |
|---|---|---|
| `m3.c` | `./m3 n k mmax` or `./m3 n k mmax p` | M(m,n,k), or F(m,n,k) with `p`, for m = 0..mmax |
| `f3.c` | `./f3 n k mmax` | F(m,n,k); an earlier version of the same algorithm |
| `transfer.c` | `./transfer beta gamma` | transfer-matrix numbers for T(α,β,γ), by an unrelated method |
| `enum3.c` | `./enum3 s1 s2 s3` | brute-force counts for small chains |

## Data

| file | content |
|---|---|
| `F_k1.txt`, `F_k2.txt`, `F_k3.txt` | F(m,n,k) for m,n ≤ 16, 26, 21 |
| `M_k1.txt`, …, `M_k5.txt` | M(m,n,k) for m,n ≤ 16, 24, 6, 5, 5 |
| `transfer.txt` | output of `transfer.c` for 45 pairs (β,γ) |
| `brute_force.txt` | output of `enum3.c` |

Every file begins with a comment line that explains its format.

## How to cite

M. Mirzavaziri and D. Yaqubi, *Code and data for "Divisor topologies on p^α q^β and p^α q^β r"*, version 1.0.0,
Zenodo, 2026, https://doi.org/10.5281/zenodo.25581900

## License

MIT, see `LICENSE`.
