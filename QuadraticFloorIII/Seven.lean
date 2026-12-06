module

public import QuadraticFloorIII.AllEll

@[expose] public section

/-! # The case `ℓ = 7`: a sextic coordinate as a difference of floor sums -/

namespace QuadraticFloorIII

open Finset QuadraticFloorII

lemma omega7_apply (x : ZMod 7) : omega7 x = omegaFun x := rfl

lemma omega7_one : omega7 1 = 1 := map_one _

lemma omega7_two : omega7 2 = zeta3 := by
  rw [omega7_apply, omegaFun, ite_eq_right (by decide), show lg7 2 = 2 by decide, zeta3_pow_mod]; simp

lemma omega7_four : omega7 4 = zeta3 ^ 2 := by
  rw [omega7_apply, omegaFun, ite_eq_right (by decide), show lg7 4 = 4 by decide, zeta3_pow_mod]

/-- `ω` is even. -/
lemma omega7_neg_one : omega7 (-1) = 1 := by
  rw [omega7_apply, omegaFun, ite_eq_right (by decide), show lg7 (-1) = 3 by decide, zeta3_pow_mod]; simp

/-- `ω` has order `3`. -/
lemma omega7_cube : omega7 ^ 3 = 1 := by
  ext a
  rw [MulChar.pow_apply' _ (by norm_num), MulChar.one_apply a.isUnit, omega7_apply, omegaFun,
    ite_eq_right a.ne_zero, ← pow_mul, zeta3_pow_mod, show 2 * lg7 a * 3 % 3 = 0 by omega, pow_zero]

lemma omega7_ne_one : omega7 ≠ 1 := by
  intro h
  have := omega7_two
  rw [h, MulChar.one_apply (by decide)] at this
  have h2 := congrArg Complex.re this
  simp [zeta3] at h2
  norm_num at h2

lemma sqClasses_seven : sqClasses 7 = {1, 2, 4} := by
  unfold sqClasses; decide

/-- The square-class representatives `1 ↦ 1`, `2 ↦ 3`, `4 ↦ 5`, all with `C = 0`. -/
def B7 (s : ZMod 7) : ℤ := if s = 1 then 1 else if s = 2 then 3 else 5

lemma admissible_seven : ∀ s ∈ sqClasses 7,
    Admissible 7 (B7 s) 0 ∧ ((B7 s : ℤ) : ZMod 7) ^ 2 = s := by
  rw [sqClasses_seven]
  intro s hs
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;> refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [B7] <;> decide

lemma floorSum_odd (A B C : ℤ) {p : ℕ} (hp : Odd p) : Odd (floorSum A B C p) := by
  unfold floorSum
  have hd : (2 : ℤ) ∣ ∑ n ∈ range p, ((((A * n ^ 2 + B * n + C) / (p : ℤ)).negOnePow : ℤ) - 1) := by
    refine dvd_sum fun n _ => ?_
    rcases Int.isUnit_iff.1 (((A * n ^ 2 + B * n + C) / (p : ℤ)).negOnePow).isUnit with h | h <;>
      rw [h] <;> norm_num
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hd
  obtain ⟨c, hc⟩ := hd
  obtain ⟨k, hk⟩ := hp
  refine ⟨c + k, ?_⟩
  push_cast [hk] at hc ⊢
  linarith

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
lemma eta_seven : eta p 7 = -legendreSym 7 p := by
  rw [eta_odd_prime (by norm_num), show (-8 * (p : ℤ)) = (-8) * p by ring, legendreSym.mul,
    show legendreSym 7 (-8) = -1 by
      rw [legendreSym.mod, show (-8 : ℤ) % ((7 : ℕ) : ℤ) = 6 by decide]
      rw [jacobiSym.legendreSym.to_jacobiSym]; norm_num]
  ring

/-- **Theorem `A = 7`.** For an odd prime `p ≠ 7`, with `S_B = 𝒮_{7,B,0}(p)` and
`F_ω(p) = B_{1,ϑ_{p,ω}}^{(56p)} + B_{1,ϑ_{p,ω(·/7)}}^{(56p)}`:
`F_ω(p) = (S₃ + S₅ - 2S₁) + (S₅ - S₃) √-3`, so the `√-3`-coordinate of a sum of two sextic Bernoulli numbers
is a difference of two floor sums. -/
theorem seven_sextic (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    F p 7 omega7 = (((floorSum 7 3 0 p + floorSum 7 5 0 p - 2 * floorSum 7 1 0 p) : ℤ) : ℂ) +
      (((floorSum 7 5 0 p - floorSum 7 3 0 p) : ℤ) : ℂ) * ((Real.sqrt 3 : ℂ) * Complex.I) := by
  have h := fibre_coordinates hp2 (by norm_num) hp7 omega7 B7 (fun _ => 0) admissible_seven
  rw [sqClasses_seven, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    omega7_one, omega7_two, omega7_four, zeta3_sq] at h
  simp only [B7, ite_true, show (2 : ZMod 7) ≠ 1 by decide,
    show (4 : ZMod 7) ≠ 1 by decide, show (4 : ZMod 7) ≠ 2 by decide, ite_false, Int.negOnePow_zero,
    Units.val_one, Int.cast_one] at h
  unfold zeta3 at h
  push_cast
  linear_combination (2 : ℂ) * h

/-- **Theorem `A = 7`, the quadratic part.** `S₁ + S₃ + S₅ - 3 = -F_1(p)/2`, with
`F_1(p) = (1 + (p/7)) B_{1,η_p}^{(8p)} + B_{1,ϑ_{p,(·/7)}}^{(56p)}`; by Dirichlet's formula
`S₁ + S₃ + S₅ - 3 = ((1 + (p/7)) h(-8p) + h(-56p))/2`. -/
theorem seven_quadratic (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    ((floorSum 7 1 0 p + floorSum 7 3 0 p + floorSum 7 5 0 p - 3 : ℤ) : ℂ) =
      -(1 / 2) * ((1 + (legendreSym 7 p : ℂ)) * bern (8 * p) (fun x => (eta p x : ℂ)) +
        bern (8 * 7 * p) (fun x => (eta p x : ℂ) * (ZMod.χ₄ (x : ZMod 4) : ℂ) * (legendreSym 7 x : ℂ))) := by
  have h := fibre_coordinates hp2 (by norm_num) hp7 (1 : DirichletCharacter ℂ 7) B7 (fun _ => 0)
    admissible_seven
  rw [F_one hp2, eta_seven] at h
  have hv : vartheta p (legChar 7) =
      fun x => (eta p x : ℂ) * (ZMod.χ₄ (x : ZMod 4) : ℂ) * (legendreSym 7 x : ℂ) := by
    have := vartheta_mul_legChar (p := p) (ℓ := 7) (by norm_num) 1 (MulChar.one_apply (by decide))
    rw [one_mul] at this
    rw [this]; funext x
    by_cases h7 : 7 ∣ x
    · have : (x : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff x 7).2 h7
      have hl : legendreSym 7 (x : ℤ) = 0 := by
        rw [legendreSym.eq_zero_iff]; exact_mod_cast this
      rw [hl]; simp
    · rw [MulChar.one_apply]; · ring
      rw [ZMod.isUnit_iff_coprime]; exact ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h7).symm
  rw [hv] at h
  rw [sqClasses_seven, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h
  simp only [MulChar.one_apply (show IsUnit (1 : ZMod 7) by decide), MulChar.one_apply (show IsUnit (2 : ZMod 7) by decide),
    MulChar.one_apply (show IsUnit (4 : ZMod 7) by decide), one_mul, B7, ite_true,
    show (2 : ZMod 7) ≠ 1 by decide, show (4 : ZMod 7) ≠ 1 by decide, show (4 : ZMod 7) ≠ 2 by decide,
    ite_false, Int.negOnePow_zero, Units.val_one, Int.cast_one] at h
  push_cast [Int.cast_neg] at h ⊢
  linear_combination h

omit hp in
/-- **The two sextic characters.** `ω` is even, so
`F_ω(p) = B_{1,η_p ω}^{(56p)} + B_{1,η_p χ_{-4} (·/7) ω}^{(56p)}`, that is `B_{1,χ_{-8p}ω} + B_{1,χ_{-56p}ω}`. -/
theorem seven_characters (hp0 : 0 < p) :
    F p 7 omega7 = bern (8 * 7 * p) (fun x => (eta p x : ℂ) * omega7 (x : ZMod 7)) +
      bern (8 * 7 * p) (fun x => (eta p x : ℂ) * (ZMod.χ₄ (x : ZMod 4) : ℂ) * (legendreSym 7 x : ℂ) *
        omega7 (x : ZMod 7)) :=
  F_three_mod_four hp0 (by norm_num) omega7 omega7_neg_one

/-- **The coordinates are even.** `S₃ + S₅ - 2S₁` and `S₅ - S₃` are even integers. -/
theorem seven_even (hp2 : p ≠ 2) :
    Even (floorSum 7 3 0 p + floorSum 7 5 0 p - 2 * floorSum 7 1 0 p) ∧
      Even (floorSum 7 5 0 p - floorSum 7 3 0 p) := by
  have hpo : Odd p := hp.out.odd_of_ne_two hp2
  obtain ⟨a, ha⟩ := floorSum_odd 7 1 0 hpo
  obtain ⟨b, hb⟩ := floorSum_odd 7 3 0 hpo
  obtain ⟨c, hc⟩ := floorSum_odd 7 5 0 hpo
  exact ⟨⟨b + c - 2 * a, by rw [ha, hb, hc]; ring⟩, ⟨c - b, by rw [hb, hc]; ring⟩⟩

end QuadraticFloorIII
