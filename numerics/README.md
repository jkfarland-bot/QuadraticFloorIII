# Numerical checks

These scripts check the statements of the paper independently of the Lean development. They are checks over a finite
range, not proofs. `fib.py` and `nonreal.py` build the characters from complex exponentials and compare in floating
point; `cert7.py` computes its determinants exactly, with class numbers counted exactly in `hcl.c`.

- `fib.py` (Python 3, standard library). Output: `fib_out.txt`. Theorem 3.1(1) in 924 cases (`ℓ ∈ {7, 11, 13, 17, 19,
  23}`, primes `3 ≤ p < 90`, every fibre) against Bernoulli numbers of explicitly built characters (largest error
  `2.6e-13`), and Theorem 4.1 on the 44 odd primes `p < 200`, `p ≠ 7` (the first rows give the table), with tolerance
  `1e-8`.
- `nonreal.py` (imports `fib.py`, whose checks it reruns first). Output: `nonreal_out.txt`. For every `ℓ ≤ 31` and every
  character `λ` of the squares with `λ² ≠ 1`, the first prime `p < 400` with `Im F_λ(p) ≠ 0` (Observation 3.2). The test
  for `Im F_λ(p) ≠ 0` is a floating-point threshold, `|Im F_λ(p)| > 1e-6`.
- `cert7.py` with `hcl.c` (C; `gcc -O2 -o hcl hcl.c` first). Output: `cert7_out.txt`. The determinants of Theorem 4.3,
  class numbers counted from reduced forms.

Result: 0 mismatches.

```
python3 fib.py > fib_out.txt
python3 nonreal.py > nonreal_out.txt
gcc -O2 -o hcl hcl.c && python3 cert7.py > cert7_out.txt
```
