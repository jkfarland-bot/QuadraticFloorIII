# QuadraticFloorIII

Lean 4 / Mathlib formalization accompanying J. S. Farland, *Quadratic floor sums III: the fibre coordinates at every
odd prime, and a sextic coordinate at ℓ = 7, formalized in Lean* (preprint, Zenodo, 2026,
[doi:10.5281/zenodo.24805520](https://doi.org/10.5281/zenodo.24805520)). It is the sequel of
[QuadraticFloorII](https://github.com/jkfarland-bot/QuadraticFloorII) (software
[doi:10.5281/zenodo.23794942](https://doi.org/10.5281/zenodo.23794942); companion paper
[doi:10.5281/zenodo.23797605](https://doi.org/10.5281/zenodo.23797605)), on which it depends (pinned at commit
`c05910e`).

Software DOI (all versions): [10.5281/zenodo.24802427](https://doi.org/10.5281/zenodo.24802427); v1.0.0:
[10.5281/zenodo.24802428](https://doi.org/10.5281/zenodo.24802428); v1.0.1:
[10.5281/zenodo.24884889](https://doi.org/10.5281/zenodo.24884889).

For an odd prime `p`, `𝒮_{A,B,C}(p) = ∑_{n<p} (-1)^⌊(An² + Bn + C)/p⌋`, `η_p = χ_{-8p}`, `ϑ_{p,ψ} = η_p χ_{-4}^{δ_ψ} ψ`,
and `B_{1,f}^{(q)} = (1/q) ∑_{x≤q} x f(x)` for a period `q > 0`. For an odd prime `ℓ`, `Q_ℓ` is the group of squares,
`(B_s, C_s)` an admissible pair with `B_s² ≡ s (mod ℓ)` for each `s ∈ Q_ℓ`, and for a character `ψ` modulo `ℓ`
`F_ψ(p) = B_{1,ϑ_{p,ψ}}^{(8ℓp)} + B_{1,ϑ_{p,ψ(·/ℓ)}}^{(8ℓp)}` (the two extensions of `ψ|_{Q_ℓ}`).

## What is formalized

- `char_sq_eq_one_iff`, `fibre_prime`, `ne_mul_legChar`: for an odd prime `ℓ`, the characters of order dividing `2`
  modulo `ℓ` are `1` and
  `(·/ℓ)`, so the fibre of `ψ` under squaring is `{ψ, ψ (·/ℓ)}`, and these two characters are distinct.
- `fibre_coordinates`: for odd primes `ℓ` and `p ≠ ℓ`, every character `ψ` modulo `ℓ`, and representatives
  `(B_s, C_s)` of the square classes `s ∈ Q_ℓ` that are admissible (as in QuadraticFloorII) with `B_s² ≡ s (mod ℓ)`,
  `∑_{s ∈ Q_ℓ} ψ(s) (𝒮_{ℓ,B_s,C_s}(p) - (-1)^{C_s}) = -F_ψ(p)/2`.
- `F_inv`, `fibre_inversion`: `F_{ψ⁻¹} = conj F_ψ` for odd `ℓ` and `p > 0`; and, under the hypotheses of
  `fibre_coordinates`, the floor sums from the `F_ψ`: `𝒮_{ℓ,B_s,C_s}(p) - (-1)^{C_s} = -(1/(2(ℓ-1))) ∑_ψ ψ(s⁻¹) F_ψ(p)`
  for each `s ∈ Q_ℓ`.
- `F_real`: for odd `ℓ` and `p > 0`, `F_ψ(p)` is real when `ψ⁴ = 1`.
- `F_one`: for an odd prime `p`, `F_1(p) = (1 - η_p(ℓ)) B_{1,η_p}^{(8p)} + B_{1,ϑ_{p,(·/ℓ)}}^{(8ℓp)}`.
- `F_three_mod_four`: for `ℓ ≡ 3 (mod 4)`, `p > 0` and even `ψ`,
  `F_ψ = B_{1,η_p ψ}^{(8ℓp)} + B_{1,η_p χ_{-4} (·/ℓ) ψ}^{(8ℓp)}`.
- `omega7_two`, `omega7_neg_one`, `omega7_cube`, `omega7_ne_one`: the even cubic character `ω` modulo `7` with
  `ω(2) = ζ = (-1 + √-3)/2`.
- `seven_characters`, `seven_sextic`, `seven_even`: with `S_B = 𝒮_{7,B,0}(p)`,
  `F_ω(p) = B_{1,η_p ω}^{(56p)} + B_{1,η_p χ_{-4}(·/7) ω}^{(56p)}` for `p > 0`, and for an odd prime `p ≠ 7` this equals
  `(S₃ + S₅ - 2S₁) + (S₅ - S₃)√-3`, with both coordinates even.
- `floorSum_odd`: `𝒮_{A,B,C}(p)` is odd for every odd `p` and all integers `A`, `B`, `C`.
- `seven_quadratic`: for an odd prime `p ≠ 7`, `S₁ + S₃ + S₅ - 3 = -((1 + (p/7)) B_{1,η_p}^{(8p)} + B_{1,η_p χ_{-4}(·/7)}^{(56p)})/2`.

`QuadraticFloorIII/Challenge.lean` restates the definitions and the statements; `QuadraticFloorIII/Solution.lean` imports the proofs in
`QuadraticFloorIII/`. Lean's comparator checks the statements against the proofs, which are replayed in the Lean, nanoda
and con-ron kernels (`scripts/verify-comparator.sh`). No `sorry`, no `native_decide`; standard axioms only.

Not formalized:
- Dirichlet's class number formula `B_{1,χ_D} = -h(D)`, which is quoted and not checked here;
- the conductor statements of the note, which are outside the formalization and outside the recorded checks;
- the observation that every fibre with `λ² ≠ 1` has a non-real coordinate for `ℓ ≤ 31`, which `numerics/nonreal.py`
  tests for primes `p < 400` (a finite floating-point test: `Im F_λ(p)` counts as nonzero when `|Im F_λ(p)| > 1e-6`);
- the determinant certificate of Theorem 4.3 at `ℓ = 7`, which `numerics/cert7.py` computes exactly.

[`numerics/`](numerics/) also checks the formalized Theorems 3.1(1) and 4.1 over finite ranges, in floating point.

## Build

```
lake exe cache get
lake build
./scripts/verify-comparator.sh   # needs bubblewrap
```

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

## AI assistance

The Lean code and the numerical scripts were drafted and repaired by Claude (Anthropic), an AI model, and compiled with
lake; every proof is checked by the Lean kernel and the statements by Lean's comparator. The author, Joseph S. Farland,
chose the questions, directed the work, and is responsible for the contents.

## License

Apache-2.0.
