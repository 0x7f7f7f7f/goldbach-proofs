import Mathlib

/- The quadratic field and the unit d+1 come from section 4 of
Bhargava and Burungale, arXiv 2611.16130v2. The principal ideal proof
uses direct rounding in the integral basis 1,d. -/

namespace HqqField

open QuadraticAlgebra

abbrev A := QuadraticAlgebra ℤ 3 1
abbrev K := QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) ((1 : ℤ) : ℚ)

instance nonSquareZ : Fact (¬ IsSquare (discr (3 : ℤ) 1)) := by
  constructor
  rintro ⟨n, hn⟩
  norm_num [discr_def] at hn
  rcases le_or_gt n (-4) with h | h
  · nlinarith
  rcases le_or_gt 4 n with he | he
  · nlinarith
  have hn₀ : -3 ≤ n := by omega
  have hn₁ : n ≤ 3 := by omega
  nlinarith

instance nonSquareQ : Fact (¬ IsSquare (discr ((3 : ℤ) : ℚ) ((1 : ℤ) : ℚ))) :=
  ⟨by rw [discr_intCast, Rat.isSquare_intCast_iff]; exact nonSquareZ.out⟩

noncomputable section

instance numberField : NumberField K := by constructor

abbrev emb : A →+* K := algebraMap A K

theorem inj : Function.Injective emb := IsFractionRing.injective A K

abbrev d : A := omega
abbrev D : K := omega

theorem d_sq : d^2 = 3 + d := by
  change (omega : A)^2 = _
  rw [omega_pow_two_eq_add]
  norm_num

theorem D_sq : D^2 = 3 + D := by
  change (omega : K)^2 = _
  rw [omega_pow_two_eq_add]
  norm_num

theorem norm_difference (x y : ℚ) (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    |x*x + x*y - 3*y*y| < 1 := by
  have hx' : x^2 ≤ (1/2 : ℚ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy' : y^2 ≤ (1/2 : ℚ)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [abs_lt]
  constructor
  · nlinarith [sq_nonneg (2*x+y)]
  · nlinarith [sq_nonneg (x-y), sq_nonneg y]

theorem approximate (z : K) : ∃ k : A, |norm (z - emb k)| < 1 := by
  let k : A := ⟨round z.re, round z.im⟩
  refine ⟨k, ?_⟩
  rw [norm_def, re_sub, im_sub, QuadraticAlgebra.Int.re_algebraMap,
    QuadraticAlgebra.Int.im_algebraMap]
  push_cast
  rw [one_mul]
  exact norm_difference _ _ (abs_sub_round z.re) (abs_sub_round z.im)

theorem qnorm (x : A) : norm (emb x) = ((norm x : ℤ) : ℚ) :=
  QuadraticAlgebra.Int.norm_algebraMap_eq x

theorem division (x y : A) (hy : y ≠ 0) :
    ∃ k : A, (norm (x - y*k)).natAbs < (norm y).natAbs := by
  have hn : emb y ≠ 0 := (map_ne_zero_iff emb inj).mpr hy
  obtain ⟨k, hk⟩ := approximate (emb x / emb y)
  refine ⟨k, ?_⟩
  have he : emb (x - y*k) = emb y * (emb x / emb y - emb k) := by
    rw [map_sub, map_mul, mul_sub, mul_div_cancel₀ _ hn]
  have hp : 0 < |norm (emb y)| := abs_pos.mpr (mt norm_eq_zero_iff_eq_zero.mp hn)
  have h : |norm (emb (x-y*k))| < |norm (emb y)| := by
    rw [he, map_mul, abs_mul]
    exact mul_lt_of_lt_one_right hp hk
  rw [qnorm, qnorm] at h
  apply Int.ofNat_lt.mp
  rw [Int.natCast_natAbs, Int.natCast_natAbs]
  exact_mod_cast h

instance principal : IsPrincipalIdealRing A where
  principal I := by
    by_cases hi : {u : A | u ∈ I ∧ u ≠ 0}.Nonempty
    · obtain ⟨y, ⟨hy, hn⟩, hmin⟩ :=
        (measure fun x : A => (norm x).natAbs).wf.has_min _ hi
      use y
      ext x
      rw [← Ideal.span, Ideal.mem_span_singleton]
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := division x y hn
        refine ⟨k, sub_eq_zero.mp ?_⟩
        by_contra h
        exact hmin (x-y*k) ⟨I.sub_mem hx (I.mul_mem_right _ hy), h⟩ hk
      · rintro ⟨k, rfl⟩
        exact I.mul_mem_right _ hy
    · use 0
      rw [Submodule.span_zero_singleton, Submodule.eq_bot_iff]
      exact fun x hx => Classical.byContradiction fun h => hi ⟨x, hx, h⟩

end

end HqqField

namespace HqqField

open QuadraticAlgebra

abbrev root : A := 2*d - 1
abbrev unitD : A := 1 + d

theorem root_squared : root^2 = 13 := by
  unfold root
  linear_combination 4*d_sq

theorem norm_root : norm root = -13 := by
  rfl

theorem norm_unit : norm unitD = -1 := by
  rfl

theorem norm_d : norm d = -3 := by
  rfl

theorem norm_as_product (z : A) : (↑(norm z : ℤ) : A) = z * star z := by
  rw [← algebraMap_norm_eq_mul_star, Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one]

/-- Divide out the content of a solution to the norm-one equation. -/
theorem primitive_solution (u : A) (h : norm u = 1) (hu : u ≠ -1) :
    ∃ z : A, z = u * star z ∧ IsCoprime z.re z.im := by
  let v := u + 1
  have hv : v ≠ 0 := fun e => hu (eq_neg_of_add_eq_zero_left e)
  have he : v = u * star v := by
    have ht : u * star u = 1 := by rw [← norm_as_product, h, Int.cast_one]
    simp [v, mul_add, ht, add_comm]
  have hg : 0 < Int.gcd v.re v.im := by
    by_contra! hle
    have hz := Nat.eq_zero_of_le_zero hle
    obtain ⟨hx,hy⟩ := Int.gcd_eq_zero_iff.mp hz
    exact hv (QuadraticAlgebra.ext hx hy)
  obtain ⟨g,a,b,hg,hc,ha,hb⟩ := Int.exists_gcd_one' hg
  let z := (⟨a,b⟩ : A)
  have hscale : v = z * (g : A) := by
    ext <;> simp [z, ha, hb]
  refine ⟨z, mul_right_cancel₀ (Nat.cast_ne_zero.mpr hg.ne' : (g : A) ≠ 0) ?_,
    Int.isCoprime_iff_gcd_eq_one.mpr hc⟩
  rw [hscale, star_mul, star_natCast] at he
  rw [he]
  ring

theorem primitive_dvd (u z : A) (h : z = u * star z) (hc : IsCoprime z.re z.im) :
    z ∣ root := by
  have hb : z ∣ star z := by
    have e : star z = z * star u := by
      simpa [mul_comm] using congrArg star h
    exact ⟨_, e⟩
  have h₁ : z ∣ root * (z.re : A) := by
    have e : root * (z.re : A) = d * star z - star d * z := by
      ext <;> simp [root, d]
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hb d) (dvd_mul_left _ _)
  have h₂ : z ∣ root * (z.im : A) := by
    have e : root * (z.im : A) = z - star z := by
      ext <;> simp [root, d]
      ring
    rw [e]
    exact dvd_sub (dvd_refl z) hb
  obtain ⟨a,b,hab⟩ := hc
  have e : (a : A)*z.re + (b : A)*z.im = 1 := by exact_mod_cast hab
  calc
    z ∣ (a : A)*(root*z.re) + (b : A)*(root*z.im) :=
      dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
    _ = root * ((a : A)*z.re + (b : A)*z.im) := by ring
    _ = root := by rw [e, mul_one]

/-- If z divides the square root of 13, its signed norm is restricted to
one or thirteen. In either case the original unit is a signed square. -/
theorem signed_square (u : A) (h : norm u = 1) : ∃ y : A, u = y^2 ∨ u = -(y^2) := by
  by_cases hu : u = -1
  · exact ⟨1, Or.inr (by rw [hu, one_pow])⟩
  obtain ⟨z, hz, hc⟩ := primitive_solution u h hu
  obtain ⟨w, hw⟩ := primitive_dvd u z hz hc
  have hnorm : (norm z).natAbs ∣ 13 := by
    refine ⟨(norm w).natAbs, ?_⟩
    rw [← Int.natAbs_mul, ← map_mul, ← hw, norm_root]
    rfl
  have he : z^2 = u * (↑(norm z : ℤ) : A) := by
    rw [norm_as_product]
    calc
      z^2 = (u * star z)*z := by rw [← hz, sq]
      _ = _ := by ring
  have hnz : z ≠ 0 := by
    intro h₀
    simp [h₀] at hnorm
  rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hnorm with hn | hn
  · refine ⟨z, ?_⟩
    rcases Int.natAbs_eq_iff.mp hn with hn | hn
    · left
      simpa [hn] using he.symm
    · right
      rw [he, hn]
      norm_num
  · refine ⟨u*w, ?_⟩
    have hr : (13 : A) = z^2 * w^2 := by rw [← mul_pow, ← hw, root_squared]
    rcases Int.natAbs_eq_iff.mp hn with hn | hn
    · have h' : z^2 = u * (13 : A) := by simpa [hn] using he
      rw [hr] at h'
      have one : 1 = u * w^2 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hnz)
        linear_combination h'
      left
      linear_combination u * one
    · have h' : z^2 = -(u * (13 : A)) := by simpa [hn] using he
      rw [hr] at h'
      have one : 1 = -(u * w^2) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hnz)
        linear_combination h'
      right
      linear_combination u * one

theorem unit_classes (u : A) (h : IsUnit u) :
    ∃ y : A, u = y^2 ∨ u = -(y^2) ∨ u = unitD*y^2 ∨ u = -(unitD*y^2) := by
  rcases Int.isUnit_iff.mp (h.map (norm : A →* ℤ)) with h₁ | h₁
  · obtain ⟨y, hy⟩ := signed_square u h₁
    exact ⟨y, hy.imp_right Or.inl⟩
  let t := d - 2
  have hi : unitD*t = 1 := by
    unfold unitD t
    linear_combination d_sq
  have ht : norm t = -1 := by rfl
  obtain ⟨y, hy⟩ := signed_square (u*t) (by rw [map_mul, ht, h₁]; norm_num)
  refine ⟨y, Or.inr (Or.inr ?_)⟩
  have he : u = unitD * (u*t) := by rw [mul_left_comm, hi, mul_one]
  rcases hy with h | h
  · exact Or.inl (by simpa only [h] using he)
  · exact Or.inr (by simpa only [h, mul_neg] using he)

end HqqField

namespace HqqField

open QuadraticAlgebra

/-- The reduction at d sends the integral basis to 1 and 0. -/
def rho : A →+* ZMod 3 where
  toFun z := z.re
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    simp only [re_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    simp [show (3 : ZMod 3) = 0 by decide]

theorem rho_d : rho d = 0 := by rfl
theorem rho_unit : rho unitD = 1 := by rfl

theorem rho_iff (z : A) : rho z = 0 ↔ d ∣ z := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 3).mp h
    refine ⟨⟨z.im-t,t⟩, ?_⟩
    ext <;> simp [d, ht]
  · rintro ⟨t,rfl⟩
    rw [map_mul, rho_d, zero_mul]

theorem prime_d : Prime d := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hh := congrArg (QuadraticAlgebra.norm : A →* ℤ) h
    rw [QuadraticAlgebra.norm_zero, norm_d] at hh
    norm_num at hh
  · intro h
    have hh := h.map rho
    rw [rho_d] at hh
    exact not_isUnit_zero hh
  · intro x y h
    simpa only [← rho_iff, map_mul, mul_eq_zero] using (show d ∣ x*y from h)

theorem divides_two (x : A) : (2 : A) ∣ x ↔ (2 : ℤ) ∣ norm x := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_mul, show norm (2 : A) = 4 by rfl]
    exact dvd_mul_of_dvd_left (by decide) _
  intro h
  have hn : (x.re : ZMod 2) * x.re + (x.re : ZMod 2) * x.im - 3 * (x.im : ZMod 2) * x.im = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (norm x) 2).mpr h
    simpa only [norm_def, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, one_mul]
      using this
  have parity : ∀ a b : ZMod 2, a*a + a*b - 3*b*b = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨ha,hb⟩ := parity _ _ hn
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  obtain ⟨n,hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  refine ⟨⟨m,n⟩, ?_⟩
  ext <;> simp [two_mul, hm, hn]

theorem prime_two_A : Prime (2 : A) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro h
    have hh := h.map (norm : A →* ℤ)
    rw [show norm (2 : A) = 4 by rfl, Int.isUnit_iff] at hh
    omega
  · intro x y h
    rw [divides_two, map_mul] at h
    rw [divides_two, divides_two]
    exact (show Prime (2 : ℤ) by norm_num).dvd_or_dvd h

theorem divides_sum_squares {x y : A} (h : d ∣ x^2 + y^2) : d ∣ y := by
  rw [← rho_iff, map_add, map_pow, map_pow] at h
  rw [← rho_iff]
  exact (show ∀ a b : ZMod 3, a^2 + b^2 = 0 → b = 0 by decide) _ _ h

theorem unit_or_multiple {s p : A} (hp : Prime p) (h : s ∣ p) :
    IsUnit s ∨ ∃ u : A, IsUnit u ∧ s = p*u := by
  obtain ⟨t, ht⟩ := h
  rcases hp.irreducible.isUnit_or_isUnit ht with hu | hu
  · exact Or.inl hu
  · obtain ⟨v, rfl⟩ := hu
    refine Or.inr ⟨↑(v⁻¹), (v⁻¹).isUnit, ?_⟩
    rw [ht, mul_assoc, Units.mul_inv, mul_one]

end HqqField

namespace HqqField

theorem square_integral {x : A} {w : K} (h : emb x = w^2) : IsSquare x := by
  have hi : IsIntegral A (w^2) := h ▸ (show IsIntegral A (emb x) from isIntegral_algebraMap)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide) hi
  refine ⟨z, inj ?_⟩
  rw [map_mul, h, sq, show emb z = w from hz]

theorem square_cancel {x t : A} (ht : t ≠ 0) (h : IsSquare (t^2 * x)) :
    IsSquare x := by
  obtain ⟨w, hw⟩ := h
  apply square_integral (w := emb w / emb t)
  rw [div_pow, eq_div_iff (pow_ne_zero 2 ((map_ne_zero_iff emb inj).mpr ht))]
  rw [mul_comm, ← map_pow, ← map_mul, hw, map_mul, sq]

theorem support {s a b : A} (B : A) (hab : IsCoprime a b)
    (hs : Squarefree s) (hd : s ∣ a*b)
    (hq : IsSquare (s*(a^2 + B*b^2))) : s ∣ a ∧ IsCoprime s b ∧ s ∣ B := by
  have h₁ := hs.dvd_of_isSquare_mul hq
  have h₂ : IsCoprime (a^2 + B*b^2) b := by
    obtain ⟨u,v,hu⟩ := hab.pow_left (m := 2)
    refine ⟨u, v-u*B*b, ?_⟩
    linear_combination hu
  have hc := h₂.of_isCoprime_of_dvd_left h₁
  have ha := hc.dvd_of_dvd_mul_right hd
  refine ⟨ha, hc, hc.pow_right.dvd_of_dvd_mul_right (z := b^2) ?_⟩
  simpa only [add_sub_cancel_left] using dvd_sub h₁ (dvd_pow ha two_ne_zero)

/-- A reduced fraction for the abscissa simultaneously records the
squareclass of its numerator and denominator and a square in the order. -/
theorem squareclass {x y : K} (B : A) (hx : x ≠ 0)
    (hy : y^2 = x * (x^2 + emb B)) :
    ∃ s a b r : A, Squarefree s ∧ s ∣ B ∧ s ∣ a ∧ IsCoprime s b ∧ IsCoprime a b ∧
      b ≠ 0 ∧ a*b = r^2*s ∧ IsSquare (s*(a^2 + B*b^2)) ∧ x = emb s * (emb r / emb b)^2 := by
  let a := IsFractionRing.num A x
  let b : A := IsFractionRing.den A x
  have hq : emb a / emb b = x := IsFractionRing.mk'_num_den' A x
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den A x).property
  have hb' : emb b ≠ 0 := (map_ne_zero_iff emb inj).mpr hb
  have ha : a ≠ 0 := by
    intro h
    rw [h, map_zero, zero_div] at hq
    exact hx hq.symm
  have hab : IsCoprime a b := (IsFractionRing.num_den_reduced A x).isCoprime
  obtain ⟨r,s,hrs,hs⟩ := exists_sq_mul_squarefree (a*b)
  have hr : r ≠ 0 := fun e => (mul_ne_zero ha hb) (by rw [← hrs, e]; simp)
  have hrel : IsSquare (s*(a^2 + B*b^2)) := by
    apply square_cancel hr
    apply square_integral (w := y * (emb b)^2)
    rw [← mul_assoc, hrs, mul_pow, hy, ← hq]
    simp only [map_mul, map_pow, map_add]
    field_simp
  obtain ⟨hsa, hsb, hsB⟩ := support B hab hs (by rw [← hrs]; exact dvd_mul_left _ _) hrel
  refine ⟨s,a,b,r,hs,hsB,hsa,hsb,hab,hb,hrs.symm,hrel,?_⟩
  have he : emb r ^ 2 * emb s = emb a * emb b := by rw [← map_pow, ← map_mul, hrs, map_mul]
  rw [← hq]
  field_simp
  linear_combination -he

end HqqField

namespace HqqField

open QuadraticAlgebra

theorem rho_nonzero {x : A} (h : ¬d ∣ x) : rho x ≠ 0 :=
  mt (rho_iff x).mp h

theorem coprime_d {x : A} (h : ¬d ∣ x) : IsCoprime d x :=
  prime_d.coprime_iff_not_dvd.mpr h

theorem no_common {a b : A} (hc : IsCoprime a b) (ha : d ∣ a) : ¬d ∣ b :=
  fun hb => prime_d.not_isUnit (hc.isUnit_of_dvd' ha hb)

theorem d_not_two : ¬ d ∣ (2 : A) := by
  rw [← rho_iff, map_ofNat]
  decide

/-- The support at d vanishes for the two-isogenous curve. -/
theorem dual_two {s a b : A} (hs : Squarefree s) (hd : s ∣ 4*d^2)
    (ha : s ∣ a) (hc : IsCoprime s b) (h : IsSquare (s*(a^2 + (2*d*b)^2))) :
    s ∣ 2 := by
  have hn : ¬ d ∣ s := by
    intro he
    obtain ⟨t, ht⟩ := he.trans ha
    have h' : IsSquare (s*(t^2+(2*b)^2)) := by
      apply square_cancel prime_d.ne_zero
      rw [show d^2 * (s*(t^2+(2*b)^2)) = s*(a^2+(2*d*b)^2) by rw [ht]; ring]
      exact h
    have hb := divides_sum_squares (he.trans (hs.dvd_of_isSquare_mul h'))
    exact no_common hc he ((prime_d.dvd_or_dvd hb).resolve_left d_not_two)
  have hsd : s ∣ (2*d)^2 :=
    (show (2*d)^2 = 4*d^2 by ring).symm ▸ hd
  exact (coprime_d hn).symm.dvd_of_dvd_mul_right ((hs.dvd_pow_iff_dvd two_ne_zero).mp hsd)

/-- For a squareclass prime to d the valuation of the reduced numerator
at d cannot be one. -/
theorem dual_reduce {s a b r : A} (h₂ : s ∣ 2) (hab : IsCoprime a b)
    (hr : a*b = r^2*s) (h : IsSquare (s*(a^2 + (2*d*b)^2))) :
    ∃ X Y : A, ¬d ∣ X ∧ d ∣ Y ∧ IsSquare (s*(X^2+Y^2)) := by
  by_cases ha : d ∣ a
  · have hb := no_common hab ha
    have ht : d ∣ r^2*s := hr ▸ dvd_mul_of_dvd_left ha b
    have hdr : d ∣ r := prime_d.dvd_of_dvd_pow
      ((prime_d.dvd_or_dvd ht).resolve_right (fun he => d_not_two (he.trans h₂)))
    have hda : d^2 ∣ a :=
      (coprime_d hb).pow_left.dvd_of_dvd_mul_right (z := b)
        (by rw [hr]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hdr 2) _)
    obtain ⟨v,hv⟩ := hda
    refine ⟨2*b, d*v, fun he => hb ((prime_d.dvd_or_dvd he).resolve_left d_not_two),
      dvd_mul_right _ _, ?_⟩
    apply square_cancel prime_d.ne_zero
    rw [show d^2 * (s*((2*b)^2+(d*v)^2)) = s*(a^2+(2*d*b)^2) by rw [hv]; ring]
    exact h
  exact ⟨a, 2*d*b, ha, dvd_mul_of_dvd_left (dvd_mul_left _ _) _, h⟩

theorem real_sq (z : A) : (z^2).re = z.re^2 + 3*z.im^2 := by
  rw [sq, re_mul]
  ring

theorem real_sq_pos {z : A} (hz : z ≠ 0) : 0 < (z^2).re := by
  rw [real_sq]
  have h : z.re ≠ 0 ∨ z.im ≠ 0 :=
    not_and_or.mp (fun he => hz (QuadraticAlgebra.ext he.1 he.2))
  rcases h with h | h <;> nlinarith [sq_pos_of_ne_zero h]

theorem lower_norm (x y : A) : 0 ≤ norm (x^2+y^2) := by
  have eq : norm (x^2+y^2) = (norm x + norm y)^2 +
      13 * (x.re*y.im - x.im*y.re)^2 := by
    simp only [norm_def, re_add, im_add, sq, re_mul, im_mul]
    ring
  rw [eq]
  positivity

theorem dual_norm {s x y : A} (hn : ¬d ∣ x)
    (h : IsSquare (s*(x^2+y^2))) : 0 ≤ norm s := by
  have he : x ≠ 0 := fun e => hn (e.symm ▸ dvd_zero _)
  have hne : x^2+y^2 ≠ 0 := by
    intro hz
    have ht := congrArg QuadraticAlgebra.re hz
    rw [re_add, re_zero, real_sq y] at ht
    nlinarith [real_sq_pos he]
  have hp : 0 < norm (x^2+y^2) := by
    refine lt_of_le_of_ne (lower_norm x y) ?_
    intro ht
    have hv : (x^2+y^2) * star (x^2+y^2) = 0 := by rw [← norm_as_product, ← ht, Int.cast_zero]
    exact (star_ne_zero.mpr hne) ((mul_eq_zero.mp hv).resolve_left hne)
  obtain ⟨w, hw⟩ := h
  apply nonneg_of_mul_nonneg_left _ hp
  rw [← map_mul, hw, map_mul]
  exact mul_self_nonneg _

theorem dual_rho {s x y : A} (h₂ : s ∣ 2) (hx : ¬d ∣ x) (hy : d ∣ y)
    (h : IsSquare (s*(x^2+y^2))) : rho s = 1 := by
  obtain ⟨w, hw⟩ := h
  have he := congrArg rho hw
  rw [map_mul, map_add, map_pow, map_pow, map_mul, (rho_iff _).mpr hy] at he
  have hs := rho_nonzero (show ¬d ∣ s from fun e => d_not_two (e.trans h₂))
  exact (show ∀ u v t : ZMod 3, u ≠ 0 → v ≠ 0 → u*(v^2+0^2) = t*t → u = 1 by decide)
    _ _ _ hs (rho_nonzero hx) he

theorem dual_residue_square {s x y : A} (h₂ : s ∣ 2) (hx : ¬d ∣ x) (hy : d ∣ y)
    (h : IsSquare (s*(x^2+y^2))) : IsSquare s := by
  have hp := dual_norm hx h
  have hv := dual_rho h₂ hx hy h
  rcases unit_or_multiple prime_two_A h₂ with hs | ⟨u, hu, rfl⟩
  · have hn : norm s = 1 := by
      rcases Int.isUnit_iff.mp (hs.map (norm : A →* ℤ)) with hn | hn <;> omega
    obtain ⟨z,hz | hz⟩ := signed_square s hn
    · exact ⟨z, by rw [hz, sq]⟩
    rw [hz, map_neg, map_pow] at hv
    exact False.elim ((show ∀ v : ZMod 3, -(v^2) ≠ 1 by decide) _ hv)
  rw [map_mul, show norm (2 : A) = 4 by rfl] at hp
  have hn : norm u = 1 := by
    rcases Int.isUnit_iff.mp (hu.map (norm : A →* ℤ)) with hn | hn <;> omega
  obtain ⟨z,hz | hz⟩ := signed_square u hn
  · rw [hz, map_mul, map_ofNat, map_pow] at hv
    exact False.elim ((show ∀ v : ZMod 3, 2*v^2 ≠ 1 by decide) _ hv)
  have hx₀ : x ≠ 0 := fun e => hx (e.symm ▸ dvd_zero _)
  have hz₀ : z ≠ 0 := by
    intro he
    simp [he, hz] at hu
  obtain ⟨w, hw⟩ := h
  have he : -(2*((z*x)^2+(z*y)^2)) = w^2 := by rw [sq w, ← hw, hz]; ring
  have ht := congrArg QuadraticAlgebra.re he
  rw [re_neg, two_mul, re_add, re_add, real_sq w, real_sq (z*y)] at ht
  exfalso
  nlinarith [real_sq_pos (mul_ne_zero hz₀ hx₀)]

theorem dual {x y : K} (hx : x ≠ 0) (h : y^2 = x*(x^2+4*D^2)) : IsSquare x := by
  obtain ⟨s,a,b,r,hs,hd,ha,hc,hab,_,hr,hq,he⟩ := squareclass (4*d^2) hx
    (by simpa [emb,d,D,map_ofNat] using h : y^2 = x*(x^2+emb (4*d^2)))
  rw [show 4*d^2*b^2 = (2*d*b)^2 by ring] at hq
  have h₂ := dual_two hs hd ha hc hq
  obtain ⟨X,Y,hX,hY,hXY⟩ := dual_reduce h₂ hab hr hq
  obtain ⟨z,hz⟩ := dual_residue_square h₂ hX hY hXY
  refine ⟨emb z * (emb r / emb b), ?_⟩
  rw [he, hz, map_mul]
  ring

end HqqField
