import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.FormalParameter
import Conjectures.CenterManuscripts.HqqDenominatorGuard.QuadraticBase
import Conjectures.CenterManuscripts.HqqDenominatorGuard.RationalPoints

namespace HqqGate

section Valuation

variable {p : ℕ}

lemma val_nat_unit {n : ℕ} (hn : ¬ p ∣ n) : padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, Nat.multiplicity_eq_zero_iff.mpr (.inr (.inr hn)), Nat.cast_zero]

variable [Fact p.Prime]

lemma val_sq (x : ℚ) : padicValRat p (x^2) = 2 * padicValRat p x := by
  rw [padicValRat.pow]
  norm_num

end Valuation
end HqqGate

namespace HqqSplit

open HqqField QuadraticAlgebra

def Split (r : ℚ) : Prop :=
  (∃ a b : ℚ, r = a^2 + b^2) ∧
  (∃ a b : ℚ, r = a^2 - 13 * b^2 ∨ -r = a^2 - 13 * b^2)

private lemma square_thirteen {p : ℕ} [Fact p.Prime] (hm : p % 156 = 17) :
    IsSquare (13 : ZMod p) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hp : (p : ZMod 13) = 4 := by
    rw [← ZMod.natCast_mod p 13, show p % 13 = 4 by omega]
    norm_num
  have hs : IsSquare (p : ZMod 13) := ⟨2, by rw [hp]; norm_num⟩
  simpa using (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (p := p) (q := 13) (by omega) (by decide)).mpr hs

private lemma dvd_im {p : ℕ} {x : A} (h : (p : A) ∣ x) : (p : ℤ) ∣ x.im := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨y.im, by simp [im_mul]⟩

/-- For t² ≡ 13 mod p, the element t - 1 + 2d has norm t² - 13.
Neither it nor its conjugate is divisible by p. -/
private lemma not_prime_in_A {p : ℕ} [Fact p.Prime] (h25 : 25 < p)
    (hs : IsSquare (13 : ZMod p)) : ¬ Prime (p : A) := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective s
  let u : A := ⟨t - 1, 2⟩
  have hu : norm u = t^2 - 13 := by
    simp only [norm_def, u]
    ring
  have hd : (p : ℤ) ∣ norm u := by
    rw [hu, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ht, sq, ← hs, sub_self]
  have hm : (p : A) ∣ u * star u := by
    rw [← algebraMap_norm_eq_mul_star]
    simpa using map_dvd (algebraMap ℤ A) hd
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
  intro h
  rcases h.dvd_or_dvd hm with hleft | hright
  · exact h2 (dvd_im hleft)
  · exact h2 (by simpa only [im_star, dvd_neg] using dvd_im hright)

private lemma norm_nonunit {x : A} (h : ¬ IsUnit x) : (norm x).natAbs ≠ 1 := by
  rwa [isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq] at h

/-- Since the ring is principal, a non-prime nonunit factors. The absolute
norms of both nonunits must then be p. -/
private lemma exists_norm {p : ℕ} (hp : p.Prime) (hn : ¬ Prime (p : A)) :
    ∃ x : A, (norm x).natAbs = p := by
  have hu : ¬ IsUnit (p : A) := by
    rw [isUnit_iff_norm_isUnit, QuadraticAlgebra.norm_natCast, Int.isUnit_iff_natAbs_eq, sq,
      Int.natAbs_mul, Int.natAbs_natCast]
    exact fun h => hp.not_dvd_one (h ▸ dvd_mul_right p p)
  obtain ⟨x, y, hx, hy, hxy⟩ := (irreducible_or_factor hu).resolve_left
    (fun hi => hn (irreducible_iff_prime.mp hi))
  have hprod : (norm x).natAbs * (norm y).natAbs = p^2 := by
    rw [← Int.natAbs_mul, ← map_mul, ← hxy, QuadraticAlgebra.norm_natCast, sq, Int.natAbs_mul,
      Int.natAbs_natCast, sq]
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp
    (show (norm x).natAbs ∣ p^2 from ⟨_, hprod.symm⟩)
  refine ⟨x, ?_⟩
  interval_cases k
  · exact (norm_nonunit hx (by simpa using he)).elim
  · simpa using he
  · have he' : (norm y).natAbs = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
      rw [mul_one, ← he]
      exact hprod.trans he.symm
    exact (norm_nonunit hy he').elim

theorem split_prime {p : ℕ} (hp : p.Prime) (h25 : 25 < p) (hm : p % 156 = 17) :
    Split (p : ℚ) := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    exact ⟨a, b, by exact_mod_cast hab.symm⟩
  obtain ⟨x, hx⟩ := exists_norm hp (not_prime_in_A h25 (square_thirteen hm))
  have hn : ((norm x : ℤ) : ℚ) =
      ((x.re : ℚ) + x.im / 2)^2 - 13 * ((x.im : ℚ) / 2)^2 := by
    rw [norm_def]
    push_cast
    ring
  refine ⟨(x.re : ℚ) + x.im / 2, (x.im : ℚ) / 2, ?_⟩
  rw [← hn]
  have hor : (p : ℤ) = norm x ∨ -(p : ℤ) = norm x := by omega
  exact_mod_cast hor

/-- A square root of -3 would give a nontrivial cube root of unity.
For p ≡ 2 mod 3, Fermat's exponent p-1 acts as the first power on it. -/
theorem neg_three {p : ℕ} [Fact p.Prime] (h25 : 25 < p) (hm : p % 156 = 17) :
    ¬ IsSquare (-3 : ZMod p) := by
  rintro ⟨x, hx⟩
  have hsmall (n : ℕ) (hn : 0 < n) (hlt : n ≤ 25) : (n : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff n p).mp (Nat.not_dvd_of_pos_of_lt hn (hlt.trans_lt h25))
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using hsmall 2 (by decide) (by decide)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using hsmall 3 (by decide) (by decide)
  let y := (x - 1) / 2
  have hy : y^2 + y + 1 = 0 := by
    unfold y
    field_simp
    linear_combination -hx
  have hcube : y^3 = 1 := by linear_combination (y - 1) * hy
  have hy0 : y ≠ 0 := by
    intro he
    simp [he] at hcube
  have hy1 := ZMod.pow_card_sub_one_eq_one hy0
  rw [show p - 1 = 3 * (p / 3) + 1 by omega, pow_add, pow_mul, hcube, one_pow,
      one_mul, pow_one] at hy1
  rw [hy1] at hy
  exact h3 (by linear_combination hy)


end HqqSplit

namespace HqqSplit

open Polynomial

variable {p : ℕ} [Fact p.Prime]

private lemma val_sq (a : ℚ) : padicValRat p (a^2) = 2 * padicValRat p a := by
  rw [padicValRat.pow]
  norm_num

/-- Dividing by b² preserves odd valuation. Since d is a unit, the two
terms x² and d must have the same valuation, and their difference must
have positive valuation. -/
private lemma unit_approximation {a b d : ℚ} (hd : d ≠ 0) (hv : padicValRat p d = 0)
    (ho : Odd (padicValRat p (a^2 - d * b^2))) :
    ∃ x : ℚ, x ≠ 0 ∧ padicValRat p x = 0 ∧ 0 < padicValRat p (x^2 - d) := by
  obtain ⟨k, hk⟩ := ho
  have hn : a^2 - d * b^2 ≠ 0 := by
    intro he
    rw [he, padicValRat.zero] at hk
    omega
  have hb : b ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, val_sq] at hk
    omega
  let x := a / b
  have he : x^2 - d = (a^2 - d * b^2) / b^2 := by
    unfold x
    rw [div_pow, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hb)]
  have hne : x^2 + -d ≠ 0 := by
    rw [← sub_eq_add_neg, he]
    exact div_ne_zero hn (pow_ne_zero 2 hb)
  have hval : padicValRat p (x^2 + -d) = 2 * (k - padicValRat p b) + 1 := by
    rw [← sub_eq_add_neg, he, padicValRat.div hn (pow_ne_zero 2 hb), hk, val_sq]
    ring
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by decide : 2 ≠ 0), zero_add, padicValRat.neg, hv] at hval
    omega
  have hxv : padicValRat p x = 0 := by
    by_contra h
    have hdiff : padicValRat p (x^2) ≠ padicValRat p (-d) := by
      rw [val_sq, padicValRat.neg, hv]
      omega
    rw [padicValRat.add_eq_min hne (pow_ne_zero 2 hx) (neg_ne_zero.mpr hd) hdiff,
      val_sq, padicValRat.neg, hv] at hval
    rcases min_cases (2 * padicValRat p x) 0 with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> omega
  refine ⟨x, hx, hxv, ?_⟩
  have hle := padicValRat.min_le_padicValRat_add (p := p) hne
  rw [val_sq, hxv, padicValRat.neg, hv] at hle
  rw [sub_eq_add_neg]
  omega

private lemma hensel_square (h25 : 25 < p) {d : ℤ} {u : ℤ_[p]} (hu : ‖u‖ = 1)
    (he : ‖u^2 - (d : ℤ_[p])‖ < 1) : ∃ z : ℚ_[p], z^2 = d := by
  have hp : p.Prime := Fact.out
  have htwo : ‖(2 : ℤ_[p])‖ = 1 := by
    have hc := Nat.coprime_of_lt_prime (by decide : 2 ≠ 0) (by omega : 2 < p) hp
    simpa only [Nat.cast_ofNat] using (PadicInt.norm_natCast_eq_one_iff.mpr hc)
  let F : Polynomial ℤ := X^2 - C d
  have heval (z : ℤ_[p]) : F.aeval z = z^2 - (d : ℤ_[p]) := by
    simp [F]
  have hder : F.derivative.aeval u = 2 * u := by
    unfold F
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, aeval_C,
      map_pow, aeval_X]
    norm_num
  have hsmall : ‖F.aeval u‖ < ‖F.derivative.aeval u‖^2 := by
    rw [heval, hder, norm_mul, htwo, hu, mul_one, one_pow]
    exact he
  obtain ⟨z, hz, _⟩ := hensels_lemma hsmall
  rw [heval, sub_eq_zero] at hz
  exact ⟨z, by rw [← PadicInt.coe_pow, hz, PadicInt.coe_intCast]⟩

private lemma root_of_odd_norm (h25 : 25 < p) {d : ℤ} (hd : d ≠ 0)
    (hv : padicValRat p (d : ℚ) = 0) {a b : ℚ}
    (ho : Odd (padicValRat p (a^2 - (d : ℚ) * b^2))) : ∃ z : ℚ_[p], z^2 = d := by
  obtain ⟨x, hx, hxv, he⟩ := unit_approximation (Int.cast_ne_zero.mpr hd) hv ho
  have hxnorm : ‖(x : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hx), Padic.valuation_ratCast,
        hxv, neg_zero, zpow_zero]
  let u : ℤ_[p] := ⟨(x : ℚ_[p]), hxnorm.le⟩
  apply hensel_square h25 (u := u) (show ‖u‖ = 1 from hxnorm)
  have hne : x^2 - (d : ℚ) ≠ 0 := by
    intro hz
    rw [hz, padicValRat.zero] at he
    exact lt_irrefl _ he
  have hcast : ((u^2 - (d : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
      ((x^2 - (d : ℚ) : ℚ) : ℚ_[p]) := by
    rw [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_intCast]
    push_cast
    rfl
  rw [PadicInt.norm_def, hcast, Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hne),
      Padic.valuation_ratCast]
  have hp : p.Prime := Fact.out
  exact zpow_lt_one_of_neg₀ (by exact_mod_cast hp.one_lt) (by omega)

theorem roots (h25 : 25 < p) {r : ℚ} (h : Split r) (ho : Odd (padicValRat p r)) :
    (∃ x : ℚ_[p], x^2 = 13) ∧ (∃ i : ℚ_[p], i^2 = -1) := by
  obtain ⟨⟨a, b, hab⟩, ⟨u, v, huv⟩⟩ := h
  constructor
  · have hd : padicValRat p ((13 : ℤ) : ℚ) = 0 := by
      have hnd : ¬ (p : ℤ) ∣ 13 := by
        exact_mod_cast (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 13) (by omega : 13 < p))
      rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hnd, Nat.cast_zero]
    have hn : Odd (padicValRat p (u^2 - ((13 : ℤ) : ℚ) * v^2)) := by
      push_cast
      rcases huv with he | he
      · rwa [← he]
      · rwa [← he, padicValRat.neg]
    simpa using root_of_odd_norm h25 (by decide : (13 : ℤ) ≠ 0) hd hn
  · have hd : padicValRat p ((-1 : ℤ) : ℚ) = 0 := by simp
    have hn : Odd (padicValRat p (a^2 - ((-1 : ℤ) : ℚ) * b^2)) := by
      simpa [hab] using ho
    simpa using root_of_odd_norm h25 (by decide : (-1 : ℤ) ≠ 0) hd hn


end HqqSplit

namespace HqqFilter
noncomputable section

open HqqShort

variable {p : ℕ} [Fact p.Prime] {r R W : ℚ}

/-- Each factor is bounded at any place of odd valuation. -/
def weight {F : Type} [Field F] (R x : F) := R/(R+x^2)

lemma val_scaled (h25 : 25 < p) (hr : r ≠ 0) :
    padicValRat p (56*r) = padicValRat p r := by
  have hp : p.Prime := Fact.out
  have hn : ¬p ∣ 56 := by
    rw [show 56 = 7*2^3 by decide]
    rintro h
    rcases hp.dvd_mul.mp h with he | he
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) he
    · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow he)
  have h : padicValRat p 56 = 0 := by simpa using HqqGate.val_nat_unit hn
  rw [padicValRat.mul (by norm_num) hr, h, zero_add]

lemma norm_cmp (hr : R ≠ 0) (hw : W ≠ 0) (h : padicValRat p W < padicValRat p R) :
    ‖(R : ℚ_[p])‖ < ‖(W : ℚ_[p])‖ := by
  have hp : p.Prime := Fact.out
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hr),
    Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hw),
    Padic.valuation_ratCast, Padic.valuation_ratCast]
  exact (zpow_lt_zpow_iff_right₀ (by exact_mod_cast hp.one_lt : (1:ℝ) < p)).mpr (neg_lt_neg h)

lemma norm_unit (hw : ‖(W : ℚ_[p])‖ = 1) : W ≠ 0 ∧ padicValRat p W = 0 := by
  have hp : p.Prime := Fact.out
  have hne : W ≠ 0 := by intro h; simp [h] at hw
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hne),
    Padic.valuation_ratCast, ← zpow_zero (p:ℝ), zpow_right_inj₀
      (by exact_mod_cast hp.pos) (by exact_mod_cast hp.ne_one)] at hw
  exact ⟨hne, neg_eq_zero.mp hw⟩

lemma nonsquare_norm (hr : R ≠ 0) (ho : Odd (padicValRat p R)) (x : ℚ_[p]) :
    ‖(R : ℚ_[p])‖ ≠ ‖x^2‖ := by
  have hp : p.Prime := Fact.out
  by_cases hx : x = 0
  · rw [hx, zero_pow two_ne_zero, norm_zero]
    exact norm_ne_zero_iff.mpr (Rat.cast_ne_zero.mpr hr)
  intro e
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hr),
    Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 2 hx), Padic.valuation_ratCast,
    sq x, Padic.valuation_mul hx hx, zpow_right_inj₀
      (by exact_mod_cast hp.pos) (by exact_mod_cast hp.ne_one)] at e
  obtain ⟨n,hn⟩ := ho
  omega

lemma weight_le (hr : R ≠ 0) (ho : Odd (padicValRat p R)) (x : ℚ_[p]) :
    ‖weight (R : ℚ_[p]) x‖ ≤ 1 := by
  rw [weight, norm_div, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (nonsquare_norm hr ho x)]
  have h := norm_pos_iff.mpr (Rat.cast_ne_zero.mpr hr : (R : ℚ_[p]) ≠ 0)
  exact (div_le_one (lt_max_of_lt_left h)).mpr (le_max_left _ _)

lemma weight_bad (hr : R ≠ 0) (ho : Odd (padicValRat p R))
    {x : ℚ_[p]} (hx : 1 ≤ ‖x‖) : ‖weight (R : ℚ_[p]) x‖ ≤ ‖(R : ℚ_[p])‖ := by
  rw [weight, norm_div, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (nonsquare_norm hr ho x)]
  exact div_le_self (norm_nonneg _) (le_max_of_le_right (by rw [norm_pow]; exact one_le_pow₀ hx))

lemma weight_good (hr : R ≠ 0) (ho : padicValRat p R = 1)
    {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖1 - weight (R : ℚ_[p]) x‖ < 1 := by
  have hp : p.Prime := Fact.out
  have h₀ : 0 < ‖(R : ℚ_[p])‖ := norm_pos_iff.mpr (Rat.cast_ne_zero.mpr hr)
  have h : ‖x^2‖ < ‖(R : ℚ_[p])‖ := by
    by_cases he : x=0
    · simpa [he] using h₀
    rw [Padic.norm_eq_zpow_neg_valuation he, ← zpow_zero (p : ℝ),
      zpow_lt_zpow_iff_right₀ (by exact_mod_cast hp.one_lt : (1:ℝ) < p)] at hx
    rw [Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 2 he),
      Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hr), Padic.valuation_ratCast,
      sq x, Padic.valuation_mul he he, ho,
      zpow_lt_zpow_iff_right₀ (by exact_mod_cast hp.one_lt : (1:ℝ) < p)]
    omega
  have ha := norm_plus h
  have hn : (R : ℚ_[p])+x^2 ≠ 0 := norm_pos_iff.mp (ha ▸ h₀)
  rw [weight, one_sub_div hn, add_sub_cancel_left, norm_div, ha, div_lt_one h₀]
  exact h

section
variable {F : Type} [NormedField F] [IsUltrametricDist F] {x y : F} {a : ℝ}

lemma close_mul (hu : ‖x‖ ≤ 1) (hx : ‖1-x‖ ≤ a) (hy : ‖1-y‖ ≤ a) :
    ‖1-x*y‖ ≤ a := by
  rw [show 1-x*y=(1-x)+x*(1-y) by ring]
  exact plus hx (unit_mul hu hy)

lemma close_prod {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ j ∈ s, ‖1-f j‖ < 1) :
    ‖1-∏ j ∈ s, f j‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have h₁ := h j (Finset.mem_insert_self _ _)
    have hu : ‖f j‖ ≤ 1 := by
      simpa using minus (le_refl ‖(1:F)‖) (show ‖1-f j‖ ≤ ‖(1:F)‖ by simpa using h₁.le)
    rw [Finset.prod_insert hj, show 1-f j * ∏ i ∈ s, f i =
      (1-f j)+f j*(1-∏ i ∈ s, f i) by ring]
    exact smaller h₁ (unit_lt hu (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

end
end
end HqqFilter

namespace HqqFilter
noncomputable section

open HqqShort HqqExtension HqqGate HqqSplit

def product (R : ℚ) (X : Fin 6 → L) : L := ∏ j, weight (R : L) (X j)
def W (R : ℚ) (X : Fin 6 → L) : ℚ := 1 - normQ (1 - product R X)

abbrev Test := ℚ → ℚ → Prop

def Safe (T : Test) : Prop :=
  ∀ {r w : ℚ}, r ≠ 0 → T r w → ∀ {p : ℕ}, p.Prime → 25 < p →
    Odd (padicValRat p r) → 0 ≤ padicValRat p w →
      w ≠ 0 ∧ padicValRat p w < padicValRat p r

def Sufficient (T : Test) (c : ℕ) : Prop :=
  ∀ {p : ℕ}, p.Prime → 25 < p → p % 312 = c →
    ∀ {w : ℚ}, w ≠ 0 → padicValRat p w = 0 → T p w

def accepts (T : Test) (r : ℚ) (X : Fin 6 → L) : Prop :=
  r ≠ 0 ∧ Split r ∧ T r (W (56*r) X)

variable {p : ℕ} [Fact p.Prime] {R r : ℚ} {X : Fin 6 → L}

abbrev Place (p : ℕ) [Fact p.Prime] := L →+* ℚ_[p]

lemma exists_place (h25 : 25 < p) (hs : Split r) (ho : Odd (padicValRat p r)) :
    Nonempty (Place p) := by
  obtain ⟨⟨x,hx⟩,⟨i,hi⟩⟩ := roots h25 hs ho
  exact places hx hi

lemma show_product (R : ℚ) (f : Place p) (X : Fin 6 → L) :
    f (product R X) = ∏ j, weight (R : ℚ_[p]) (f (X j)) := by
  simp only [product, weight, map_prod, map_div₀, map_pow, map_add, map_ratCast]

lemma prod_le (hr : R ≠ 0) (ho : Odd (padicValRat p R)) (X : Fin 6 → L) (f : Place p) :
    ‖f (product R X)‖ ≤ 1 := by
  rw [show_product, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => weight_le hr ho _)

lemma prod_bad (hr : R ≠ 0) (ho : Odd (padicValRat p R)) (f : Place p)
    (h : ¬ ∀ j, ‖f (X j)‖ < 1) : ‖f (product R X)‖ ≤ ‖(R : ℚ_[p])‖ := by
  classical
  push Not at h
  obtain ⟨j,hj⟩ := h
  rw [show_product, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  apply (mul_le_of_le_one_right (norm_nonneg _) _).trans (weight_bad hr ho hj)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => weight_le hr ho _)

lemma conjugate (f : Place p) (Z : L) :
    (normQ Z : ℚ_[p]) = f Z * (f.comp bar) Z *
      ((f.comp sigma) Z * ((f.comp sigma).comp bar) Z) := by
  have e := congrArg f (total_norm Z)
  simpa only [map_ratCast,map_mul,RingHom.comp_apply] using e

lemma integral (hr : R ≠ 0) (ho : Odd (padicValRat p R)) (X : Fin 6 → L) :
    ∀ g : Place p, ‖g (1-product R X)‖ ≤ 1 := by
  intro g
  rw [map_sub,map_one]
  exact minus norm_one.le (prod_le hr ho X g)

lemma W_le (hr : R ≠ 0) (ho : Odd (padicValRat p R)) (X : Fin 6 → L) (f : Place p) :
    ‖(W R X : ℚ_[p])‖ ≤ 1 := by
  have h := integral hr ho X
  rw [W, Rat.cast_sub, Rat.cast_one, conjugate f]
  exact minus norm_one.le (unit_mul (unit_mul (h _) (h _)) (unit_mul (h _) (h _)))

lemma W_bad (hr : R ≠ 0) (ho : Odd (padicValRat p R)) (X : Fin 6 → L) (f : Place p)
    (h : ¬∃ g : Place p, ∀ j, ‖g (X j)‖ < 1) :
    ‖(W R X : ℚ_[p])‖ ≤ ‖(R : ℚ_[p])‖ := by
  have ha := integral hr ho X
  have hb (g : Place p) : ‖1-g (1-product R X)‖ ≤ ‖(R : ℚ_[p])‖ := by
    rw [map_sub,map_one,sub_sub_cancel]
    exact prod_bad hr ho g (fun ht => h ⟨g,ht⟩)
  rw [W, Rat.cast_sub, Rat.cast_one, conjugate f]
  exact close_mul (unit_mul (ha _) (ha _)) (close_mul (ha _) (hb _) (hb _))
    (close_mul (ha _) (hb _) (hb _))

theorem detect {T : Test} (safe : Safe T) (h25 : 25 < p) (h : accepts T r X)
    (ho : Odd (padicValRat p r)) :
    ∃ f : Place p, ∀ j, ‖f (X j)‖ < 1 := by
  obtain ⟨hr,hs,hg⟩ := h
  obtain ⟨f⟩ := exists_place h25 hs ho
  have hn : 56*r ≠ 0 := mul_ne_zero (by norm_num) hr
  have hv : Odd (padicValRat p (56*r)) := by rwa [val_scaled h25 hr]
  have hw : 0 ≤ padicValRat p (W (56*r) X) := by
    rw [← Padic.valuation_ratCast, ← Padic.norm_le_one_iff_val_nonneg]
    exact W_le hn hv X f
  obtain ⟨hw₀,hlt⟩ := safe hr hg Fact.out h25 ho hw
  rw [← val_scaled h25 hr] at hlt
  exact Classical.byContradiction fun h' =>
    (norm_cmp hn hw₀ hlt).not_ge (W_bad hn hv X f h')

lemma W_good (hr : R ≠ 0) (hv : padicValRat p R = 1)
    (f : Place p) (h : ∀ j, ‖f (X j)‖ < 1) : ‖(W R X : ℚ_[p])‖ = 1 := by
  have ho : Odd (padicValRat p R) := by rw [hv]; exact odd_one
  have h₁ : ‖f (1 - product R X)‖ < 1 := by
    rw [map_sub, map_one, show_product]
    exact close_prod _ _ fun j _ => weight_good hr hv (h j)
  have ha := integral hr ho X
  have hn : ‖(normQ (1-product R X) : ℚ_[p])‖ < 1 := by
    rw [conjugate f]
    exact small_mul (small_mul h₁ (ha _) zero_lt_one) (unit_mul (ha _) (ha _)) zero_lt_one
  rw [W, Rat.cast_sub, Rat.cast_one, norm_minus (by rwa [norm_one]), norm_one]

theorem accept_prime {T : Test} {c : ℕ} (H : Sufficient T c) (h25 : 25 < p)
    (hbase : p % 156 = 17)
    (hm : p % 312 = c) (f : Place p)
    (h : ∀ j, ‖f (X j)‖ < 1) : accepts T (p : ℚ) X := by
  have hp : p.Prime := Fact.out
  have hp₀ : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hv : padicValRat p (56*p) = 1 := by
    rw [val_scaled h25 hp₀, padicValRat.self hp.one_lt]
  have hr : 56*(p:ℚ) ≠ 0 := mul_ne_zero (by norm_num) hp₀
  obtain ⟨hn,hu⟩ := norm_unit (W_good hr hv f h)
  exact ⟨hp₀, split_prime hp h25 hbase, H hp h25 hm hn hu⟩

end
end HqqFilter
