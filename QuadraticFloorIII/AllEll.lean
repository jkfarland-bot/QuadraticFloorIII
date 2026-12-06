module

public import QuadraticFloorIII.Defs

public section

/-! # The fibre coordinates at `A = ℓ` for every odd prime `ℓ` -/

namespace QuadraticFloorIII

open Finset QuadraticFloorII

variable {p : ℕ} [hp : Fact p.Prime] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- The characters of order dividing `2` modulo an odd prime `ℓ` are `1` and `(·/ℓ)`. -/
theorem char_sq_eq_one_iff (hℓ2 : ℓ ≠ 2) (η : DirichletCharacter ℂ ℓ) : η ^ 2 = 1 ↔ η = 1 ∨ η = legChar ℓ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  have hl := legChar_generator hg hℓ2
  constructor
  · intro h
    have hw : η (g : ZMod ℓ) ^ 2 = 1 := by
      rw [← MulChar.pow_apply' _ (by norm_num), h, MulChar.one_apply g.isUnit]
    have : (η (g : ZMod ℓ) - 1) * (η (g : ZMod ℓ) + 1) = 0 := by linear_combination hw
    rcases mul_eq_zero.1 this with h1 | h1
    · left; rw [MulChar.eq_iff hg, MulChar.one_apply g.isUnit]; exact sub_eq_zero.1 h1
    · right; rw [MulChar.eq_iff hg, hl]; linear_combination h1
  · rintro (rfl | rfl)
    · exact one_pow 2
    · rw [MulChar.eq_iff hg, MulChar.pow_apply' _ (by norm_num), hl, MulChar.one_apply g.isUnit]; norm_num

lemma legChar_ne_one (hℓ2 : ℓ ≠ 2) : legChar ℓ ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  intro h
  have := legChar_generator hg hℓ2
  rw [h, MulChar.one_apply g.isUnit] at this
  norm_num at this

lemma legChar_sq (hℓ2 : ℓ ≠ 2) : legChar ℓ ^ 2 = 1 := (char_sq_eq_one_iff hℓ2 _).2 (Or.inr rfl)

lemma legChar_inv (hℓ2 : ℓ ≠ 2) : (legChar ℓ)⁻¹ = legChar ℓ := by
  have h := legChar_sq (ℓ := ℓ) hℓ2
  rw [sq] at h
  exact inv_eq_of_mul_eq_one_right h

/-- **The fibre of `ψ` under squaring is `{ψ, ψ (·/ℓ)}`.** -/
theorem fibre_prime (hℓ2 : ℓ ≠ 2) (ψ : DirichletCharacter ℂ ℓ) : fibre ψ = {ψ, ψ * legChar ℓ} := by
  ext φ
  unfold fibre
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  have key : φ ^ 2 = ψ ^ 2 ↔ (φ * ψ⁻¹) ^ 2 = 1 := by
    rw [mul_pow, inv_pow, mul_inv_eq_one]
  rw [key, char_sq_eq_one_iff hℓ2, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, mul_comm (legChar ℓ)]

lemma ne_mul_legChar (hℓ2 : ℓ ≠ 2) (ψ : DirichletCharacter ℂ ℓ) : ψ ≠ ψ * legChar ℓ := by
  intro h
  apply legChar_ne_one hℓ2
  have := congrArg (fun φ => ψ⁻¹ * φ) h
  simpa [← mul_assoc] using this.symm

omit hp in
/-- The fibre sum of `ψ` is `F_ψ`. -/
lemma fibre_sum_eq_F (hℓ2 : ℓ ≠ 2) (ψ : DirichletCharacter ℂ ℓ) :
    ∑ φ ∈ fibre ψ, bern (8 * ℓ * p) (vartheta p φ) = F p ℓ ψ := by
  rw [fibre_prime hℓ2, sum_pair (ne_mul_legChar hℓ2 ψ)]; rfl

/-- **Theorem (1): the fibre coordinates.** For an odd prime `ℓ`, an odd prime `p ≠ ℓ`, a character `ψ`
modulo `ℓ` and admissible pairs `(B_s, C_s)` with `B_s² ≡ s` for the square classes `s`:
`∑_{s ∈ Q_ℓ} ψ(s) (𝒮_{ℓ,B_s,C_s}(p) - (-1)^{C_s}) = -F_ψ(p)/2`. -/
theorem fibre_coordinates (hp2 : p ≠ 2) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (ψ : DirichletCharacter ℂ ℓ)
    (Bq Cq : ZMod ℓ → ℤ)
    (hq : ∀ s ∈ sqClasses ℓ, Admissible ℓ (Bq s) (Cq s) ∧ ((Bq s : ℤ) : ZMod ℓ) ^ 2 = s) :
    ∑ s ∈ sqClasses ℓ, ψ s * ((floorSum ℓ (Bq s) (Cq s) p : ℂ) - (((Cq s).negOnePow : ℤ) : ℂ)) =
      -(1 / 2) * F p ℓ ψ := by
  have hodd : Odd ℓ := hℓ.out.odd_of_ne_two hℓ2
  have hpA : ¬ p ∣ ℓ := fun h => hpℓ ((Nat.prime_dvd_prime_iff_eq hp.out hℓ.out).1 h)
  obtain ⟨Bs, Cs, hBC⟩ := exists_lifts hodd
  have hU := fibre_sum' hp2 hodd hpA ψ Bs Cs hBC
  rw [fibre_sum_eq_F hℓ2] at hU
  set H : ZMod ℓ → ℂ := fun s => ψ s * ((floorSum ℓ (Bq s) (Cq s) p : ℂ) - (((Cq s).negOnePow : ℤ) : ℂ))
    with hH
  have hsplit : ∑ b : ZMod ℓ, ψ b ^ 2 *
      ((floorSum ℓ (Bs b) (Cs b) p : ℂ) - (((Cs b).negOnePow : ℤ) : ℂ)) =
      ∑ b ∈ univ.filter (fun b : ZMod ℓ => b ≠ 0), H (b ^ 2) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro b _
    by_cases hb : b = 0
    · rw [ite_of_neg (not_not.2 hb), hb, MulChar.map_nonunit _ not_isUnit_zero]; simp
    · obtain ⟨hS, hC⟩ := floor_term hp2 hℓ2 hpℓ Bs Cs hBC Bq Cq hq hb
      rw [ite_of_pos hb, hS, hC, hH]; simp only [map_pow]
  rw [hsplit, sum_sq_classes hℓ2 H] at hU
  linear_combination (1 / 2 : ℂ) * hU

omit hp in
/-- `F_{ψ⁻¹} = conj F_ψ`. -/
theorem F_inv (_hp0 : 0 < p) (hℓ2 : ℓ ≠ 2) (ψ : DirichletCharacter ℂ ℓ) : F p ℓ ψ⁻¹ = starRingEnd ℂ (F p ℓ ψ) := by
  unfold F
  rw [map_add, ← bern_vartheta_inv, ← bern_vartheta_inv, mul_inv, legChar_inv hℓ2]

/-- **Theorem (1), inversion.** For `s ∈ Q_ℓ`,
`𝒮_{ℓ,B_s,C_s}(p) - (-1)^{C_s} = -(1/(2(ℓ-1))) ∑_ψ ψ(s⁻¹) F_ψ(p)`. -/
theorem fibre_inversion (hp2 : p ≠ 2) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (Bq Cq : ZMod ℓ → ℤ)
    (hq : ∀ s ∈ sqClasses ℓ, Admissible ℓ (Bq s) (Cq s) ∧ ((Bq s : ℤ) : ZMod ℓ) ^ 2 = s)
    {s : ZMod ℓ} (hs : s ∈ sqClasses ℓ) :
    (floorSum ℓ (Bq s) (Cq s) p : ℂ) - (((Cq s).negOnePow : ℤ) : ℂ) =
      -(1 / (2 * ((ℓ : ℂ) - 1))) * ∑ ψ : DirichletCharacter ℂ ℓ, ψ s⁻¹ * F p ℓ ψ := by
  set T : ZMod ℓ → ℂ := fun t => (floorSum ℓ (Bq t) (Cq t) p : ℂ) - (((Cq t).negOnePow : ℤ) : ℂ) with hT
  have hs0 : s ≠ 0 := by
    unfold sqClasses at hs; obtain ⟨c, hc, rfl⟩ := mem_image.1 hs
    exact pow_ne_zero 2 (mem_filter.1 hc).2
  have hsu : IsUnit s := isUnit_iff_ne_zero.2 hs0
  have hF : ∀ ψ : DirichletCharacter ℂ ℓ, F p ℓ ψ = -2 * ∑ t ∈ sqClasses ℓ, ψ t * T t := by
    intro ψ
    have := fibre_coordinates hp2 hℓ2 hpℓ ψ Bq Cq hq
    simp only [hT]
    linear_combination 2 * this
  have hℓ1 : ((ℓ : ℂ) - 1) ≠ 0 := by
    have : (1 : ℝ) < ℓ := by exact_mod_cast hℓ.out.one_lt
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have horth : ∑ ψ : DirichletCharacter ℂ ℓ, ψ s⁻¹ * F p ℓ ψ = -2 * (((ℓ : ℂ) - 1) * T s) := by
    have e1 : ∀ ψ : DirichletCharacter ℂ ℓ, ψ s⁻¹ * F p ℓ ψ =
        ∑ t ∈ sqClasses ℓ, -2 * T t * (ψ s⁻¹ * ψ t) := by
      intro ψ; rw [hF, mul_sum, mul_sum]; exact sum_congr rfl (fun t _ => by ring)
    rw [sum_congr rfl (fun ψ _ => e1 ψ), sum_comm]
    simp_rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hsu, Nat.totient_prime hℓ.out]
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq _ s, ite_eq_left hs]
    push_cast [Nat.cast_sub hℓ.out.one_le]; ring
  rw [horth]
  field_simp
  ring

omit hp in
/-- **Theorem (3).** If `ψ⁴ = 1` (that is, `ψ|_{Q_ℓ}` has order dividing `2`), `F_ψ(p)` is real. -/
theorem F_real (_hp0 : 0 < p) (hℓ2 : ℓ ≠ 2) (ψ : DirichletCharacter ℂ ℓ) (h4 : ψ ^ 4 = 1) : (F p ℓ ψ).im = 0 := by
  have h := fibre_sum_real' (p := p) ψ h4
  rw [fibre_sum_eq_F hℓ2] at h
  rw [h]; simp

omit hp in
/-- `ϑ_{p,ψ} = η_p ψ` for an even character `ψ`. -/
lemma vartheta_even (ψ : DirichletCharacter ℂ ℓ) (he : ψ (-1) = 1) :
    vartheta p ψ = fun x => (eta p x : ℂ) * ψ (x : ZMod ℓ) := by
  funext x
  unfold vartheta
  rw [ite_of_neg (by rw [he]; norm_num), eta_mul_chi4_sq]

omit hp in
lemma legChar_neg_one_three (h3 : ℓ % 4 = 3) : legChar ℓ (-1) = -1 := by
  rw [show (-1 : ZMod ℓ) = ((-1 : ℤ) : ZMod ℓ) by simp, legChar_apply,
    legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_three_mod_four h3]
  simp

omit hp in
/-- For `ℓ ≡ 3 (mod 4)` and an even `ψ`: `ϑ_{p,ψ(·/ℓ)} = η_p χ_{-4} (·/ℓ) ψ`. -/
lemma vartheta_mul_legChar (h3 : ℓ % 4 = 3) (ψ : DirichletCharacter ℂ ℓ) (he : ψ (-1) = 1) :
    vartheta p (ψ * legChar ℓ) =
      fun x => (eta p x : ℂ) * (ZMod.χ₄ (x : ZMod 4) : ℂ) * (legendreSym ℓ x : ℂ) * ψ (x : ZMod ℓ) := by
  funext x
  unfold vartheta
  have hodd : (ψ * legChar ℓ) (-1) = -1 := by
    rw [MulChar.mul_apply, he, legChar_neg_one_three h3, one_mul]
  rw [ite_of_pos hodd, MulChar.mul_apply, legChar_apply_nat]; ring

omit hp in
/-- **Theorem (4), `ℓ ≡ 3 (mod 4)`.** For an even `ψ`,
`F_ψ(p) = B_{1,η_p ψ}^{(8ℓp)} + B_{1,η_p χ_{-4} (·/ℓ) ψ}^{(8ℓp)}`; by Dirichlet's formula and for `ψ ≠ 1`
these are `B_{1,χ_{-8p}ψ}` and `B_{1,χ_{-8ℓp}ψ}`. -/
theorem F_three_mod_four (_hp0 : 0 < p) (h3 : ℓ % 4 = 3) (ψ : DirichletCharacter ℂ ℓ) (he : ψ (-1) = 1) :
    F p ℓ ψ = bern (8 * ℓ * p) (fun x => (eta p x : ℂ) * ψ (x : ZMod ℓ)) +
      bern (8 * ℓ * p) (fun x => (eta p x : ℂ) * (ZMod.χ₄ (x : ZMod 4) : ℂ) * (legendreSym ℓ x : ℂ) *
        ψ (x : ZMod ℓ)) := by
  unfold F; rw [vartheta_even ψ he, vartheta_mul_legChar h3 ψ he]

/-- **Theorem (2), Bernoulli form.** `F_1(p) = (1 - η_p(ℓ)) B_{1,η_p}^{(8p)} + B_{1,ϑ_{p,(·/ℓ)}}^{(8ℓp)}`; by
Dirichlet's formula this is `-(1 - (-8p/ℓ)) h(-8p) - h(-8ℓp)`. -/
theorem F_one (hp2 : p ≠ 2) :
    F p ℓ 1 = (1 - (eta p ℓ : ℂ)) * bern (8 * p) (fun x => (eta p x : ℂ)) +
      bern (8 * ℓ * p) (vartheta p (legChar ℓ)) := by
  unfold F
  rw [one_mul, vartheta_one_ell, bern_eta_euler hp2 hℓ.out.pos]

end QuadraticFloorIII
