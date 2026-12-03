_Independent review by Claude Sonnet (Anthropic), 3 December 2026, of Challenge.lean against the companion note. Written before the changes it prompted; the review notes in formalization.yaml say what was changed in response._

# Review of QuadraticFloorIII (Challenge.lean vs paper/quadratic_floor_iii.tex)

Note: the companion note is `paper/quadratic_floor_iii.tex` (there is no `paper/NOTE.tex`). Proofs were not checked. As an independent sanity check of conventions I recomputed, in Python from the Challenge definitions (Jacobi symbol for eta, chi_4 values, floor division, bern with x=1..q, omega via the lg7 table), the identities of seven_sextic, seven_quadratic, seven_characters and the F_1 relation for p in {3,5,11,13,17,19,23,29,31}: all agree to 1e-9.

## Results table

| Note result | Challenge theorem(s) | Verdict | Comment |
|---|---|---|---|
| Lemma 2.1 (eta^2=1 iff eta=1 or leg) | `char_sq_eq_one_iff` | MATCH | Hypothesis `ℓ ≠ 2` is "odd prime". |
| Lemma 2.2 (fibre = {psi, psi leg}, "and these two are distinct") | `fibre_prime` | DISCREPANCY (minor) | Lean states only `fibre ψ = {ψ, ψ * legChar ℓ}`. The note's "these two characters are distinct" is not stated anywhere in Challenge (no `legChar ℓ ≠ 1`, no `ψ ≠ ψ * legChar ℓ`). Settled by adding a conjunct `ψ ≠ ψ * legChar ℓ` or a theorem `legChar ℓ ≠ 1`. |
| Thm 3.1(1) main identity | `fibre_coordinates` | MATCH | Sum over `sqClasses ℓ`, `ψ s`, `floorSum ℓ (Bq s) (Cq s) p - (-1)^(Cq s)`, RHS `-(1/2) F p ℓ ψ`. Hypotheses p, ℓ odd primes, p≠ℓ, arbitrary admissible lifts with `Bq s ^2 = s` in ZMod ℓ, any ψ: same as note. Choice functions are universally quantified, so "depends only on s" is not assumed. |
| Thm 3.1(1) conjugation | `F_inv` | MATCH WITH A HARMLESS DIFFERENCE | `F p ℓ ψ⁻¹ = conj (F p ℓ ψ)`; psi bar = psi⁻¹ for finite-order characters. p is unrestricted (not even prime): strictly stronger than the note. |
| Thm 3.1(1) inversion | `fibre_inversion` | MATCH | `-(1/(2(ℓ-1))) * ∑ ψ, ψ s⁻¹ * F p ℓ ψ` over all characters mod ℓ, for s in sqClasses; matches note, including the factor and ψ(s^{-1}). |
| Thm 3.1(2) F_1 in Bernoulli form | `F_one` | MATCH WITH A HARMLESS DIFFERENCE | `F p ℓ 1 = (1 - eta p ℓ) * bern (8p) eta + bern (8ℓp) (vartheta p legChar)`. Lean does not assume ℓ odd or p≠ℓ (stronger). The class-number sentence "by Dirichlet's formula ..." is not formalized, and the yaml says so. |
| Thm 3.1(3) realness for psi^4=1 | `F_real` | MATCH WITH A HARMLESS DIFFERENCE | Hypothesis `ψ ^ 4 = 1` is the note's primary form; p unrestricted (stronger). |
| Thm 3.1(4) ℓ≡3 mod 4, psi even | `F_three_mod_four` | MATCH WITH A HARMLESS DIFFERENCE | Bernoulli identity matches (`eta * psi` and `eta * χ₄ * legendreSym ℓ x * psi`); p unrestricted. The conductor sentence is explicitly excluded in the yaml and note. |
| Sec. 4: omega(-1)=1, omega(2)=zeta, cubic, nontrivial (omega(4)=zeta^2, omega(3)=zeta^2) | `omega7_neg_one`, `omega7_two`, `omega7_cube`, `omega7_ne_one` | MATCH WITH A HARMLESS DIFFERENCE | omega(3)=zeta^2 holds by unfolding the definition (lg7 3 = 1); omega(4)=zeta^2 follows from omega(2)=zeta and multiplicativity; neither is a separate theorem. "Even" is `omega7 (-1) = 1`. |
| Thm 4.1(1) F_omega = a + b sqrt(-3), a=S3+S5-2S1, b=S5-S3 | `seven_sextic` | MATCH | Same a, b, with S_B = `floorSum 7 B 0 p`, sqrt(-3) = `√3 * I`; p odd prime, p≠7. |
| Thm 4.1(1) the two Bernoulli characters | `seven_characters` | MATCH WITH A HARMLESS DIFFERENCE | p unrestricted (stronger). |
| Thm 4.1(1) a, b even integers | `seven_even`, `floorSum_odd` | MATCH | `floorSum_odd` for all A,B,C and odd p is the note's "sum of p signs"; `seven_even` gives evenness of a and b. Integrality is by type. |
| Thm 4.1(2) S1+S3+S5-3 = ... | `seven_quadratic` | MATCH | `(1 + legendreSym 7 p) * bern (8p) eta + bern (56p) (eta * χ₄ * legendreSym 7 x)` with prefactor `-1/2`; p odd prime ≠7. The Dirichlet class-number form is not formalized (stated as such). |

Challenge theorems with no counterpart in the note: none. Results the yaml lists as formalized with no Challenge theorem: none (every `alignment` entry maps to a theorem), apart from the two "By Dirichlet's formula" class-number sentences in 3.1(2) and 4.1(2), which the yaml's own note lists as not formalized.

## Definitions checked

- `floorSum`: sum over range p of (-1)^(floor((An^2+Bn+C)/p)), integer division by positive p is floor division. MATCH.
- `Admissible`: B odd, gcd(B,A)=1, 1 ≤ B^2-4AC < 4A. MATCH.
- `eta p x`: Jacobi symbol (-8p / x) for odd x, 0 for even x (x=1 gives 1). MATCH with chi_{-8p} (verified numerically as periodic with the expected values).
- `bern q f`: (1/q) sum_{x=1}^q x f(x), in ℂ. MATCH.
- `vartheta`: eta * chi_4 if psi(-1)=-1, else eta * chi_4^2 (principal mod 4), times psi(x). MATCH.
- `fibre`: filter of characters with psi^2 = psi0^2. MATCH.
- `sqClasses`: squares of nonzero residues mod ℓ, i.e. Q_ℓ. MATCH.
- `legChar`: quadratic character as a complex Dirichlet character (value 0 at 0). MATCH.
- `F p ℓ ψ`: bern(8ℓp)(vartheta p ψ) + bern(8ℓp)(vartheta p (ψ * legChar ℓ)). MATCH (extension of psi|Q by psi·leg).
- `zeta3`: (-1 + √3 i)/2. MATCH.
- `lg7`: discrete log base 3 mod 7 (3,2,6,4,5,1 -> 1..5, and 1 -> 0). Table is correct (3^2=2, 3^3=6, 3^4=4, 3^5=5).
- `omegaFun`, `omega7`: omega(x)=zeta^(2 lg x), a genuine Dirichlet character (multiplicativity proved inside the definition). omega(3)=zeta^2, omega(2)=zeta, omega(4)=zeta^2, omega(-1)=1. MATCH.

## Notes

1. The only substantive gap: Lemma 2.2's distinctness claim is not in Challenge. It is not used by any other Challenge statement, so nothing downstream is affected, but the yaml says Lemma 2.2 is formalized.
2. Several Lean statements drop the primality or oddness of p (F_inv, F_real, F_three_mod_four, seven_characters) or of ℓ (F_one). These only strengthen the claims.
3. The yaml `note` says Theorem 3.1 and 4.1 are formalized; their class-number-formula sentences are not, which the same note and `status.scope` disclose. Not an overstatement.

Discrepancies: 1 (minor).

SIGN-OFF: APPROVED WITH NOTES
The statements match the note, every definition checks out numerically and by reading, and the only gap is that Lemma 2.2's distinctness assertion is not in Challenge.lean.
