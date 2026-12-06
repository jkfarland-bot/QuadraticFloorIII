module

public import Mathlib

@[expose] public section

/-!
# Quadratic floor sums III: every odd prime `ℓ` (statements)

This file is the statement surface for Lean's comparator. It restates the definitions of
`QuadraticFloorIII/Defs.lean` (proofs inside definitions included) and states each result with `sorry`;
`QuadraticFloorIII/Solution.lean` proves every statement with the same name and type, using the development in
`QuadraticFloorIII/`. `QuadraticFloorII` supplies the floor sum `floorSum`, admissible pairs, `η_p = eta p`,
the first Bernoulli number `bern`, the twisted characters `vartheta`, the fibres `fibre`, the Legendre
character `legChar` and the square classes `sqClasses`; their definitions are restated below.
-/

/-!
## Definitions of the dependency QuadraticFloorII

Restated verbatim from QuadraticFloorII (`QuadraticFloorII/Defs.lean` and `Quartic.lean`, commit c05910e), so that this
file imports only Mathlib; Comparator compares them with QuadraticFloorII's own definitions through the theorems listed
in comparator.json whose statements use them.
-/

namespace QuadraticFloorII

open Finset

/-- **The quadratic floor sum** `𝒮_{A,B,C}(p) = ∑_{n=0}^{p-1} (-1)^{⌊(A n² + B n + C)/p⌋}`.
Integer division `/` by the positive integer `p` rounds down. -/
def floorSum (A B C : ℤ) (p : ℕ) : ℤ :=
  ∑ n ∈ range p, (((A * n ^ 2 + B * n + C) / (p : ℤ)).negOnePow : ℤ)

/-- **Admissibility** (Definition 2.2): `B` is odd, `gcd(B, A) = 1`, and
`1 ≤ B² - 4AC < 4A`. -/
def Admissible (A : ℕ) (B C : ℤ) : Prop :=
  Odd B ∧ Int.gcd B A = 1 ∧ 1 ≤ B ^ 2 - 4 * A * C ∧ B ^ 2 - 4 * A * C < 4 * A

/-- `η_p = χ_{-8p}`: the Jacobi symbol `(-8p / x)` for odd `x`, and `0` for even `x`. -/
def eta (p x : ℕ) : ℤ := if Even x then 0 else jacobiSym (-8 * p) x

/-- The first Bernoulli number `B_{1,f}^{(q)} = (1/q) ∑_{x=1}^{q} x f(x)` of a function of period `q > 0`. At `q = 0`
the sum is empty and Lean's `1/0 = 0`, so `bern 0 f = 0`; no statement here uses that value. -/
noncomputable def bern (q : ℕ) (f : ℕ → ℂ) : ℂ :=
  (1 / (q : ℂ)) * ∑ x ∈ Icc 1 q, (x : ℂ) * f x

open Classical in
/-- `ϑ_{p,ψ} = η_p χ_{-4}^{δ_ψ} ψ`, where `ψ(-1) = (-1)^{δ_ψ}`; here `χ_{-4}^1 = χ_{-4}` and
`χ_{-4}^0 = χ_{-4}²` is the principal character modulo `4`. -/
noncomputable def vartheta {A : ℕ} (p : ℕ) (ψ : DirichletCharacter ℂ A) (x : ℕ) : ℂ :=
  (eta p x : ℂ) *
    (if ψ (-1) = -1 then (ZMod.χ₄ (x : ZMod 4) : ℂ) else (ZMod.χ₄ (x : ZMod 4) : ℂ) ^ 2) *
    ψ (x : ZMod A)

open Classical in
/-- The fibre `𝓕(ψ₀) = {ψ : ψ² = ψ₀²}` of the squaring map on characters modulo `A`. -/
noncomputable def fibre {A : ℕ} [NeZero A] (ψ₀ : DirichletCharacter ℂ A) : Finset (DirichletCharacter ℂ A) :=
  Finset.univ.filter fun ψ => ψ ^ 2 = ψ₀ ^ 2

/-- The square classes of nonzero residues modulo `ℓ`: `Q_ℓ = {b² : b ≠ 0}` (for a prime `ℓ` the
nonzero residues are the units). -/
noncomputable def sqClasses (ℓ : ℕ) [NeZero ℓ] : Finset (ZMod ℓ) :=
  (Finset.univ.filter fun b : ZMod ℓ => b ≠ 0).image fun b => b ^ 2

/-- The Legendre symbol modulo `ℓ` as a complex multiplicative character. -/
noncomputable def legChar (ℓ : ℕ) [Fact ℓ.Prime] : DirichletCharacter ℂ ℓ :=
  (quadraticChar (ZMod ℓ)).ringHomComp (Int.castRingHom ℂ)

end QuadraticFloorII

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


/-! ## Every odd prime `ℓ` -/

theorem char_sq_eq_one_iff {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (η : DirichletCharacter ℂ ℓ) :
    η ^ 2 = 1 ↔ η = 1 ∨ η = legChar ℓ := by
  sorry

theorem fibre_prime {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (ψ : DirichletCharacter ℂ ℓ) :
    fibre ψ = {ψ, ψ * legChar ℓ} := by
  sorry

/-- **Lemma 2.2**, second part: the two characters of the fibre are distinct. -/
theorem ne_mul_legChar {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (ψ : DirichletCharacter ℂ ℓ) : ψ ≠ ψ * legChar ℓ := by
  sorry

theorem fibre_coordinates {p : ℕ} [hp : Fact p.Prime] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hp2 : p ≠ 2) (hℓ2 : ℓ ≠ 2)
    (hpℓ : p ≠ ℓ) (ψ : DirichletCharacter ℂ ℓ) (Bq Cq : ZMod ℓ → ℤ)
    (hq : ∀ s ∈ sqClasses ℓ, Admissible ℓ (Bq s) (Cq s) ∧ ((Bq s : ℤ) : ZMod ℓ) ^ 2 = s) :
    ∑ s ∈ sqClasses ℓ, ψ s * ((floorSum ℓ (Bq s) (Cq s) p : ℂ) - (((Cq s).negOnePow : ℤ) : ℂ)) =
      -(1 / 2) * F p ℓ ψ := by
  sorry

theorem F_inv {p ℓ : ℕ} [hℓ : Fact ℓ.Prime] (_hp0 : 0 < p) (hℓ2 : ℓ ≠ 2) (ψ : DirichletCharacter ℂ ℓ) :
    F p ℓ ψ⁻¹ = starRingEnd ℂ (F p ℓ ψ) := by
  sorry

theorem fibre_inversion {p : ℕ} [hp : Fact p.Prime] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hp2 : p ≠ 2) (hℓ2 : ℓ ≠ 2)
    (hpℓ : p ≠ ℓ) (Bq Cq : ZMod ℓ → ℤ)
    (hq : ∀ s ∈ sqClasses ℓ, Admissible ℓ (Bq s) (Cq s) ∧ ((Bq s : ℤ) : ZMod ℓ) ^ 2 = s)
    {s : ZMod ℓ} (hs : s ∈ sqClasses ℓ) :
    (floorSum ℓ (Bq s) (Cq s) p : ℂ) - (((Cq s).negOnePow : ℤ) : ℂ) =
      -(1 / (2 * ((ℓ : ℂ) - 1))) * ∑ ψ : DirichletCharacter ℂ ℓ, ψ s⁻¹ * F p ℓ ψ := by
  sorry

theorem F_real {p ℓ : ℕ} [hℓ : Fact ℓ.Prime] (_hp0 : 0 < p) (hℓ2 : ℓ ≠ 2) (ψ : DirichletCharacter ℂ ℓ)
    (h4 : ψ ^ 4 = 1) :
    (F p ℓ ψ).im = 0 := by
  sorry

theorem F_three_mod_four {p ℓ : ℕ} [hℓ : Fact ℓ.Prime] (_hp0 : 0 < p) (h3 : ℓ % 4 = 3) (ψ : DirichletCharacter ℂ ℓ)
    (he : ψ (-1) = 1) :
    F p ℓ ψ = bern (8 * ℓ * p) (fun x => (eta p x : ℂ) * ψ (x : ZMod ℓ)) +
      bern (8 * ℓ * p) (fun x => (eta p x : ℂ) * (ZMod.χ₄ (x : ZMod 4) : ℂ) * (legendreSym ℓ x : ℂ) *
        ψ (x : ZMod ℓ)) := by
  sorry

theorem F_one {p : ℕ} [hp : Fact p.Prime] {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hp2 : p ≠ 2) :
    F p ℓ 1 = (1 - (eta p ℓ : ℂ)) * bern (8 * p) (fun x => (eta p x : ℂ)) +
      bern (8 * ℓ * p) (vartheta p (legChar ℓ)) := by
  sorry

/-! ## `ℓ = 7` -/

theorem omega7_neg_one : omega7 (-1) = 1 := by
  sorry

theorem omega7_two : omega7 2 = zeta3 := by
  sorry

theorem omega7_cube : omega7 ^ 3 = 1 := by
  sorry

theorem omega7_ne_one : omega7 ≠ 1 := by
  sorry

theorem floorSum_odd (A B C : ℤ) {p : ℕ} (hp : Odd p) : Odd (floorSum A B C p) := by
  sorry

theorem seven_sextic {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    F p 7 omega7 = (((floorSum 7 3 0 p + floorSum 7 5 0 p - 2 * floorSum 7 1 0 p) : ℤ) : ℂ) +
      (((floorSum 7 5 0 p - floorSum 7 3 0 p) : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I) := by
  sorry

theorem seven_quadratic {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    ((floorSum 7 1 0 p + floorSum 7 3 0 p + floorSum 7 5 0 p - 3 : ℤ) : ℂ) =
      -(1 / 2) * ((1 + (legendreSym 7 p : ℂ)) * bern (8 * p) (fun x => (eta p x : ℂ)) +
        bern (8 * 7 * p) (fun x => (eta p x : ℂ) * (ZMod.χ₄ (x : ZMod 4) : ℂ) * (legendreSym 7 x : ℂ))) := by
  sorry

theorem seven_characters {p : ℕ} (_hp0 : 0 < p) :
    F p 7 omega7 = bern (8 * 7 * p) (fun x => (eta p x : ℂ) * omega7 (x : ZMod 7)) +
      bern (8 * 7 * p) (fun x => (eta p x : ℂ) * (ZMod.χ₄ (x : ZMod 4) : ℂ) * (legendreSym 7 x : ℂ) *
        omega7 (x : ZMod 7)) := by
  sorry

theorem seven_even {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Even (floorSum 7 3 0 p + floorSum 7 5 0 p - 2 * floorSum 7 1 0 p) ∧
      Even (floorSum 7 5 0 p - floorSum 7 3 0 p) := by
  sorry

end QuadraticFloorIII
