# Upper Bound for Erdős Problem 148 (Elsholtz–Planitzer 2021) in Lean 4

A complete, `sorry`-free Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of the **Elsholtz–Planitzer (2021)** upper bound for **Erdős Problem 148** on Egyptian fractions:

$$F(k) \le c_0^{(1/5 + o(1)) 2^k}$$

where $F(k)$ counts $k$-element sets of positive integers whose reciprocals sum to $1$, $u_0 = 1$, $u_{n+1} = u_n(u_n + 1)$, and $c_0 = \sup_n u_n^{1/2^n} \approx 1.5979102\dots$.

Matches `Erdos148.F`, `Erdos148.u`, `Erdos148.c₀`, and `Erdos148.erdos_148.variants.upper_bound` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/148.lean) verbatim.

## Proof Overview

`Erdos148Upper/Proof.lean` (2,200 lines) proves explicit finiteness of the solution sets and establishes the sharper eventual bound $F(k) \le c_0^{(1/5) 2^k}$ (with $o \equiv 0$):

1. **Sylvester sequence & constant $c_0$:** Proves $u_n \le c_0^{2^n}$, $1 < c_0$, and $\prod_{i < r} u_i \le u_r$.
2. **Curtiss's theorem:** Proves $1 - \sum_{i < r} 1/x_i \ge 1/u_r$ via Abel summation and AM-GM.
3. **Elementary divisor bound:** Proves $\tau(N) \ll_\delta N^\delta$ for every $\delta > 0$.
4. **3-term & 4-term Egyptian fraction bounds:** Parametrizes 3-term solutions to obtain $\ll_\delta (n/m)^{2/3} n^{13\delta}$ and sums over the first denominator to obtain an explicit finite cover of size $\le C_4 n^{11/6}$ for 4-term solutions.
5. **Prefix split at $r = k - 4$:** Bounds both prefix count and prefix denominator by $k^r u_r$, yielding $F(k) \le C_4 (k^k)^{17/6} c_0^{(17/96) 2^k} \le c_0^{(1/5) 2^k}$ eventually (since $17/96 < 1/5$).

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.

## References

- Christian Elsholtz and Stefan Planitzer, *Sums of four and more unit fractions and approximate parametrizations*, Bull. Lond. Math. Soc. 53 (2021), 695–709, doi:10.1112/blms.12451.
- D. R. Curtiss, *On Kellogg's Diophantine problem*, Amer. Math. Monthly 29 (1922), 380–387, doi:10.2307/2299023.
