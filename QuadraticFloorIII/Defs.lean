module

public import QuadraticFloorII

@[expose] public section

/-!
# Definitions

We work with the objects of `QuadraticFloorII`: the floor sum `floorSum A B C p = 𝒮_{A,B,C}(p)`,
admissible pairs, `η_p = eta p`, the first Bernoulli number `bern q f`, the twisted characters
`vartheta p ψ = ϑ_{p,ψ} = η_p χ_{-4}^{δ_ψ} ψ`, the Legendre character `legChar ℓ` and the square classes
`sqClasses ℓ`.

* `F p ℓ ψ = B_{1,ϑ_{p,ψ}}^{(8ℓp)} + B_{1,ϑ_{p,ψ·(·/ℓ)}}^{(8ℓp)}`: the sum over the two extensions `ψ` and
  `ψ (·/ℓ)` of the character `ψ|_{Q_ℓ}` of the squares modulo `ℓ`.
* `zeta3 = (-1 + √3 i)/2`, a primitive cube root of unity.
* `omega7`: the cubic character modulo `7` with `ω(3) = ζ²`, so that `ω(2) = ζ`.
-/

namespace QuadraticFloorIII

open Finset QuadraticFloorII

/-- `F_ψ(p) = B_{1,ϑ_{p,ψ}}^{(8ℓp)} + B_{1,ϑ_{p,ψ(·/ℓ)}}^{(8ℓp)}`, meant for `p > 0`: at `p = 0` the period `8ℓp` is
`0` and `F_ψ(0) = 0` (see `bern`). Every statement about `F` assumes `p > 0` or that `p` is prime. -/
noncomputable def F (p ℓ : ℕ) [Fact ℓ.Prime] (ψ : DirichletCharacter ℂ ℓ) : ℂ :=
  bern (8 * ℓ * p) (vartheta p ψ) + bern (8 * ℓ * p) (vartheta p (ψ * legChar ℓ))

/-- `ζ = (-1 + √3 i)/2`. -/
noncomputable def zeta3 : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

/-- The index to the base `3` (a primitive root) of a nonzero residue modulo `7`. -/
def lg7 (x : ZMod 7) : ℕ :=
  if x = 3 then 1 else if x = 2 then 2 else if x = 6 then 3 else if x = 4 then 4 else if x = 5 then 5 else 0

/-- `ω(x) = ζ^{2 lg x}` for `x ≠ 0`. -/
noncomputable def omegaFun (x : ZMod 7) : ℂ := if x = 0 then 0 else zeta3 ^ (2 * lg7 x)

lemma sqrt3_sq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma zeta3_sq : zeta3 ^ 2 = (-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
  unfold zeta3
  linear_combination (1 / 4 * Complex.I ^ 2) * sqrt3_sq + (3 / 4 : ℂ) * Complex.I_sq

lemma zeta3_cube : zeta3 ^ 3 = 1 := by
  rw [pow_succ, zeta3_sq]; unfold zeta3
  linear_combination (-1 / 4 * Complex.I ^ 2) * sqrt3_sq - (3 / 4 : ℂ) * Complex.I_sq

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

lemma zeta3_pow_mod (n : ℕ) : zeta3 ^ n = zeta3 ^ (n % 3) := by
  conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, zeta3_cube, one_pow, mul_one]

/-- **The cubic character `ω` modulo `7`**, `ω(3^k) = ζ^{2k}`: `ω(2) = ζ`, `ω(4) = ζ²`, `ω(-1) = 1`. -/
noncomputable def omega7 : DirichletCharacter ℂ 7 where
  toFun := omegaFun
  map_one' := by
    show omegaFun 1 = 1
    rw [omegaFun, ite_eq_right (by decide), show lg7 1 = 0 by decide]; simp
  map_mul' := by
    intro a b
    by_cases ha : a = 0
    · simp [omegaFun, ha]
    by_cases hb : b = 0
    · simp [omegaFun, hb]
    have hab : a * b ≠ 0 := by revert a b; decide
    have hlg : (2 * lg7 (a * b)) % 3 = (2 * lg7 a + 2 * lg7 b) % 3 := by revert a b; decide
    simp only [omegaFun, ha, hb, hab, ite_false]
    rw [← pow_add, zeta3_pow_mod, hlg, ← zeta3_pow_mod]
  map_nonunit' := by
    intro a ha
    by_cases h0 : a = 0
    · simp [omegaFun, h0]
    · exfalso
      apply ha
      obtain ⟨b, hb⟩ : ∃ b : ZMod 7, a * b = 1 := by revert a; decide
      exact IsUnit.of_mul_eq_one b hb

end QuadraticFloorIII
