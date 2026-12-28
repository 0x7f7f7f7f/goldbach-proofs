import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Selection
import Mathlib
import Conjectures.CenterManuscripts.HqqSeventeen.Twists.Descent
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Patterns
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Poles
import Conjectures.CenterManuscripts.HqqDenominatorGuard.OddPrimes
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Cutoff
import Mathlib.NumberTheory.Padics.Complex
import Conjectures.Goldbach.Lagrange1770FourSquaresAndLegendreThreeSquares

-- Rational.Probe.Stripe
section

/-!
A sign class supported away from the contact primes. Write A=orderTag τ.
On nonnegative integral input the two integral values A and H=dye τ
satisfy 63 H + A = (4(A+1))². This supplies the two directions of
quadratic reciprocity needed for the joint square tests. It permits a
linear prime progression with a common prescribed residue.
-/

namespace Hqq17.Probe
noncomputable section

def first : ℕ := 1 + 8 * Nat.factorial 32

def step : ℕ := 8 * Nat.factorial 37

def orderTag (τ : ℚ) : ℚ := first + (step:ℚ)*τ

def dye (τ : ℚ) : ℚ := ((16*orderTag τ + 31)*orderTag τ + 16)/63

def signClass (τ : ℚ) : ℚ := orderTag τ / 121

theorem dye_pos (τ : ℚ) : 0 < dye τ := by
  unfold dye
  apply div_pos _ (by norm_num)
  nlinarith only [sq_nonneg (32*orderTag τ+31)]

theorem tag_identity (τ : ℚ) :
    63 * dye τ + orderTag τ = (4*(orderTag τ + 1))^2 := by
  unfold dye
  ring

theorem positive_sign {τ : ℚ} (h : 0 < signClass τ) : -1 < τ := by
  have hm : (first:ℚ) ≤ step := by
    exact_mod_cast (by decide +kernel : first ≤ step)
  have hn : (0:ℚ) ≤ step := by positivity
  by_contra! ht
  unfold signClass orderTag at h
  linarith only [mul_le_mul_of_nonneg_left ht hn,hm,h]

end
end Hqq17.Probe

end

-- Rational.TwoLabels.Tags
section

/-!
Integral form of the progression in Probe.Stripe. Both factorials contain
63 times 25!, so the quadratic formula for the dye loses no congruences
after division by 63. The same expansion proves integrality and positivity.
-/

namespace Hqq17.Probe

def origin (l : ℕ) : ℕ := first + step*l

def shade (l : ℕ) : ℕ := (16*(origin l+1)^2 - origin l)/63

theorem origin_cast (l : ℕ) : (origin l : ℚ) = orderTag l := by
  simp only [orderTag, origin, Nat.cast_add, Nat.cast_mul]

private def stride : ℕ := 8 * Nat.factorial 25

private theorem shapes (l : ℕ) :
    ∃ a h : ℕ, origin l = 1 + stride*a ∧ shade l = 1 + stride*h ∧
      63 * shade l + origin l = 16*(origin l+1)^2 := by
  have hd : 63 * stride ∣ 8 * Nat.factorial 32 + step*l := by
    apply dvd_add
    · decide +kernel
    · exact dvd_mul_of_dvd_left (by decide +kernel : 63 * stride ∣ step) l
  obtain ⟨n, hn⟩ := hd
  have ha : origin l = 1 + 63 * stride * n := by
    rw [origin, first, Nat.add_assoc, hn]
  let h := n * (63 + 16 * (63 * stride * n))
  have he : 16*(origin l+1)^2 = 63 * (1 + stride*h) + origin l := by
    rw [ha]
    unfold h
    ring
  have hh : shade l = 1 + stride*h := by
    rw [shade, he, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 63)]
  exact ⟨63*n, h, by rw [ha]; ring, hh, by rw [hh, he]⟩

theorem shade_identity (l : ℕ) :
    63 * shade l + origin l = 16*(origin l+1)^2 := by
  obtain ⟨_, _, _, _, he⟩ := shapes l
  exact he

theorem shade_cast (l : ℕ) : (shade l : ℚ) = dye l := by
  have he : 63 * (shade l : ℚ) + origin l = 16 * ((origin l : ℚ) + 1)^2 := by
    exact_mod_cast shade_identity l
  rw [origin_cast] at he
  unfold dye
  linarith only [he]

theorem origin_pos (l : ℕ) : 0 < origin l := by
  unfold origin first
  positivity

theorem shade_pos (l : ℕ) : 0 < shade l := by
  obtain ⟨_, h, _, hh, _⟩ := shapes l
  rw [hh]
  positivity

private theorem stride_dvd {p : ℕ} (hp : p.Prime) (h : p ≤ 25) : p ∣ stride :=
  dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) 8

theorem origin_free (l : ℕ) {p : ℕ} (hp : p.Prime) (h : p ≤ 25) : ¬ p ∣ origin l := by
  obtain ⟨a, _, ha, _, _⟩ := shapes l
  rw [ha, Nat.dvd_add_left (dvd_mul_of_dvd_left (stride_dvd hp h) a)]
  exact hp.not_dvd_one

theorem shade_free (l : ℕ) {p : ℕ} (hp : p.Prime) (h : p ≤ 25) : ¬ p ∣ shade l := by
  obtain ⟨_, a, _, ha, _⟩ := shapes l
  rw [ha, Nat.dvd_add_left (dvd_mul_of_dvd_left (stride_dvd hp h) a)]
  exact hp.not_dvd_one

theorem origin_eight (l : ℕ) : origin l % 8 = 1 := by
  obtain ⟨a, _, ha, _, _⟩ := shapes l
  rw [ha, stride, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem shade_eight (l : ℕ) : shade l % 8 = 1 := by
  obtain ⟨_, a, _, ha, _⟩ := shapes l
  rw [ha, stride, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem origin_mod37 (l : ℕ) : origin l % 37 = 13 := by
  have h : 37 ∣ step := dvd_mul_of_dvd_right (Nat.dvd_factorial (by decide) le_rfl) 8
  rw [origin, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h l), add_zero,
    Nat.mod_mod]
  decide +kernel

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem shade_close (l : ℕ) : ‖(shade l : ℚ_[11]) - 1‖ < 1 := by
  obtain ⟨_, a, _, ha, _⟩ := shapes l
  rw [ha, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, Padic.norm_natCast_lt_one_iff]
  exact dvd_mul_of_dvd_left (stride_dvd (by decide) (by decide)) a

end Hqq17.Probe

end

-- Rational.TwoLabels.Parts
section

/-! Elementary properties of the positive squarefree representative of
an integer square class. The decomposition also records the square factor
so that residues at primes outside the support can be transported. -/

namespace Hqq17.Probe

structure SquarePart (n d : ℕ) : Prop where
  pos : 0 < d
  free : Squarefree d
  rep : ∃ u : ℕ, 0 < u ∧ u^2 * d = n

namespace SquarePart

variable {n d p : ℕ}

theorem exists_of_pos (hn : 0 < n) : ∃ d, SquarePart n d := by
  obtain ⟨d,u,hd,hu,he,hf⟩ := Nat.sq_mul_squarefree_of_pos hn
  exact ⟨d,hd,hf,u,hu,he⟩

theorem dvd (h : SquarePart n d) : d ∣ n := by
  obtain ⟨u, _, he⟩ := h.rep
  exact ⟨u^2, by rw [← he, mul_comm]⟩

theorem odd (h : SquarePart n d) (hp : p.Prime) (hd : p ∣ d) :
    Odd (padicValNat p n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu,he⟩ := h.rep
  rw [Nat.padicValNat_def, ← he, Nat.multiplicity_mul (by positivity) h.pos.ne',
    Nat.multiplicity_pow, ← Nat.factorization_def d hp,
    Nat.factorization_eq_one_of_squarefree h.free hp hd]
  exact ⟨multiplicity p u, rfl⟩

theorem odd_sq_eight {u : ℕ} (hu : Odd u) : u^2 % 8 = 1 := by
  obtain ⟨x, hx⟩ := hu
  rw [hx, show (2*x+1)^2 = 4*(x*(x+1))+1 by ring]
  obtain ⟨v,hv⟩ := Nat.even_mul_succ_self x
  rw [hv]
  omega

theorem eight (h : SquarePart n d) (ho : Odd n) : d % 8 = n % 8 := by
  obtain ⟨u,_,he⟩ := h.rep
  have hu : Odd u := by
    apply Nat.odd_iff.mpr
    have h2 : ¬ 2 ∣ u := fun h2 => ho.not_two_dvd_nat
      (he ▸ dvd_mul_of_dvd_left (dvd_pow h2 (by decide : 2 ≠ 0)) d)
    omega
  rw [← he, Nat.mul_mod, odd_sq_eight hu, one_mul, Nat.mod_mod]

theorem ratio (h : SquarePart n d) : IsSquare ((n : ℚ) / d) := by
  obtain ⟨u, _, he⟩ := h.rep
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  rw [← he, Nat.cast_mul, Nat.cast_pow, mul_div_cancel_right₀ _ hd]
  exact IsSquare.sq _

theorem residue (h : SquarePart n d) (hp : p.Prime) (hn : ¬ p ∣ n)
    (hs : IsSquare (n : ZMod p)) : IsSquare (d : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,_,he⟩ := h.rep
  have h0 : (n : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hn
  rw [← he, Nat.cast_mul, Nat.cast_pow] at h0 hs
  have hd := hs.div (IsSquare.sq (u : ZMod p))
  rwa [mul_div_cancel_left₀ _ (left_ne_zero_of_mul h0)] at hd

theorem gt_one (h : SquarePart n d) (hn : ¬ IsSquare n) : 1 < d := by
  have hne : d ≠ 1 := by
    rintro rfl
    obtain ⟨u,_,he⟩ := h.rep
    rw [mul_one] at he
    exact hn (he ▸ IsSquare.sq u)
  exact lt_of_le_of_ne h.pos hne.symm

end SquarePart
end Hqq17.Probe

end

-- Rational.TwoLabels.Pigment
section

/-!
The identity 63 H + A = 16 (A+1)² provides both residue directions for
the squarefree representatives of 7 H ∏ pᵢ and A. At primes of A the
whole grid product reduces to one. In the other direction reciprocity
is only needed for the grid primes, all of which are 1 modulo four.
-/

namespace Hqq17.Probe

theorem origin_nonsquare (l : ℕ) : ¬ IsSquare (origin l) := by
  rintro ⟨u,hu⟩
  have he := origin_mod37 l
  rw [hu, Nat.mul_mod] at he
  have hn : ∀ i : Fin 37, i.val * i.val % 37 ≠ 13 := by decide +kernel
  exact hn ⟨u % 37, Nat.mod_lt _ (by decide)⟩ he

private theorem identity_mod (l p : ℕ) :
    (63 : ZMod p) * shade l + origin l = (4 * ((origin l : ZMod p) + 1))^2 := by
  have he := congrArg (Nat.cast : ℕ → ZMod p) (shade_identity l)
  push_cast at he
  rw [he]
  ring

private theorem origin_seven (l : ℕ) : (origin l : ZMod 7) = 1 := by
  have hd : 7 ∣ 8 * Nat.factorial 32 + step*l := dvd_add
    (dvd_mul_of_dvd_right (Nat.dvd_factorial (by decide) (by decide)) 8)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Nat.dvd_factorial (by decide) (by decide)) 8) l)
  rw [origin, first, Nat.add_assoc, Nat.cast_add, Nat.cast_one,
    (ZMod.natCast_eq_zero_iff _ _).mpr hd, add_zero]

variable {t : Fin 2 → ℚ} {l j r p : ℕ}

namespace Grid

def baseProduct (g : Grid t) (l : ℕ) : ℕ := 7 * shade l * ∏ i, g.p i

theorem base_eight (g : Grid t) (l : ℕ) : g.baseProduct l % 8 = 7 := by
  have hp (i : Index) : (g.p i : ZMod 8) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact g.eight i
  have hs : (shade l : ZMod 8) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact shade_eight l
  change g.baseProduct l % 8 = 7 % 8
  rw [← ZMod.natCast_eq_natCast_iff', baseProduct, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod]
  simp [hp, hs]

private theorem cell_one (g : Grid t) (hgrid : ∀ i, g.p i % origin l = 1)
    (ha : p ∣ origin l) (i : Index) : (g.p i : ZMod p) = 1 := by
  have ha1 : 1 < origin l := by have := origin_mod37 l; omega
  have hc : g.p i ≡ 1 [MOD origin l] :=
    (hgrid i).trans (Nat.mod_eq_of_lt ha1).symm
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  exact hc.of_dvd ha

/-- At p dividing A, 9 times the base product is 16. This gives both
coprimality and an explicit square root 4/3. -/
theorem at_origin (g : Grid t) (hgrid : ∀ i, g.p i % origin l = 1)
    (hp : p.Prime) (ha : p ∣ origin l) :
    ¬ p ∣ g.baseProduct l ∧ IsSquare (g.baseProduct l : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    have h := mt (ZMod.natCast_eq_zero_iff 3 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (show 3 < p by
        by_contra! hle
        exact origin_free l hp (by omega) ha))
    simpa using h
  have h16 : (16 : ZMod p) ≠ 0 := by
    have h := mt (ZMod.natCast_eq_zero_iff 16 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (show 16 < p by
        by_contra! hle
        exact origin_free l hp (by omega) ha))
    simpa using h
  have h := identity_mod l p
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr ha, add_zero, zero_add, mul_one] at h
  have he : (g.baseProduct l : ZMod p) * 3^2 = 16 := by
    rw [baseProduct, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod]
    simp only [g.cell_one hgrid ha, Finset.prod_const_one, mul_one, Nat.cast_ofNat]
    linear_combination h
  constructor
  · intro hd
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul] at he
    exact h16 he.symm
  · rw [isSquare_iff_exists_sq]
    refine ⟨4 / 3, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero _ h3), he]
    ring

theorem cop_origin (g : Grid t) (hgrid : ∀ i, g.p i % origin l = 1) :
    (g.baseProduct l).Coprime (origin l) :=
  Nat.coprime_of_dvd fun _ hp hd ha => (g.at_origin hgrid hp ha).1 hd

/-- The only reciprocity step. A grid prime is one modulo every prime
dividing r, and is itself one modulo four. -/
private theorem at_cell (g : Grid t) (hgrid : ∀ i, g.p i % origin l = 1)
    (hr : SquarePart (origin l) r) (i : Index) : IsSquare (r : ZMod (g.p i)) := by
  let _ : Fact (g.p i).Prime := ⟨g.prime i⟩
  have h4 : g.p i % 4 = 1 := by have := g.eight i; omega
  rw [← Nat.prod_primeFactors_of_squarefree hr.free, Nat.cast_prod]
  apply Finset.isSquare_prod
  intro q hq
  have hq' := Nat.prime_of_mem_primeFactors hq
  let _ : Fact q.Prime := ⟨hq'⟩
  have hqa := (Nat.dvd_of_mem_primeFactors hq).trans hr.dvd
  have hq2 : q ≠ 2 := by
    intro he
    exact origin_free l hq' (by omega) hqa
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 hq2, g.cell_one hgrid hqa i]
  exact IsSquare.one

theorem at_base (g : Grid t) (hgrid : ∀ i, g.p i % origin l = 1)
    (hr : SquarePart (origin l) r) (hp : p.Prime) (hb : p ∣ g.baseProduct l) :
    IsSquare (r : ZMod p) := by
  have hn : ¬ p ∣ origin l := fun ha => (g.at_origin hgrid hp ha).1 hb
  rcases hp.dvd_mul.mp hb with h | h
  · apply hr.residue hp hn
    rcases hp.dvd_mul.mp h with h7 | hH
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7
      subst p
      rw [origin_seven]
      exact IsSquare.one
    · have he := identity_mod l p
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hH, mul_zero, zero_add] at he
      exact (isSquare_iff_exists_sq _).mpr ⟨_, he⟩
  · obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff g.p).mp h
    have he := (Nat.prime_dvd_prime_iff_eq hp (g.prime i)).mp hi
    subst p
    exact g.at_cell hgrid hr i

end Grid
end Hqq17.Probe

end

-- Rational.TwoLabels.Complement
section

/-!
For b = B/D in lowest terms, take the squarefree part of (D-B)D.
At a zero of b this integer reduces to D². We keep the trivial square
class as well, so there is no restriction at the prime 11.
-/

namespace Hqq17.Probe

/-- Construct k and record all local conditions at the positive valuations of b,
including the ones coming from the independent sign class. -/
theorem complement_class {b : ℚ} (hb : 0 < b) (hb' : b < 1)
    (h2 : 3 ≤ padicValRat 2 b) :
    ∃ k : ℕ, 0 < k ∧ Squarefree k ∧ k % 8 = 1 ∧ IsSquare ((1-b)/k) ∧
      ∀ p : ℕ, p.Prime → 0 < padicValRat p b → ¬ p ∣ k ∧ IsSquare (k : ZMod p) := by
  let B := b.num.natAbs
  let D := b.den
  have hD : 0 < D := b.den_pos
  have hDq : 0 < (D : ℚ) := by positivity
  have hc : B.Coprime D := b.reduced
  have he : b * D = B := by
    unfold D
    rw [Rat.mul_den_eq_num, ← Int.cast_natCast]
    exact congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hb).le).symm
  have hB : 0 < B := by
    have h := mul_pos hb hDq
    rw [he] at h
    exact_mod_cast h
  have hBD : B < D := by
    have h : (B : ℚ) < D := by rw [← he]; exact mul_lt_of_lt_one_left hDq hb'
    exact_mod_cast h
  have hv (p : ℕ) [Fact p.Prime] :
      padicValRat p b + multiplicity p D = (multiplicity p B : ℤ) := by
    have e := congrArg (padicValRat p) he
    rwa [padicValRat.mul hb.ne' hDq.ne', padicValRat.of_nat, padicValRat.of_nat] at e
  have h8B : 8 ∣ B := by
    apply (Nat.pow_dvd_iff_le_multiplicity (p := 2) (k := 3) (by decide) hB.ne').mpr
    have := hv 2
    omega
  have hodd : Odd D := by
    have hnd : ¬ 2 ∣ D := (Nat.prime_two.coprime_iff_not_dvd.mp
      (hc.of_dvd_left ((by decide : 2 ∣ 8).trans h8B)))
    exact Nat.odd_iff.mpr (by omega)
  let N := (D-B)*D
  have h8 : N % 8 = 1 := by
    have eq : N + B*D = D^2 := by
      rw [show N = (D-B)*D from rfl, ← add_mul, Nat.sub_add_cancel hBD.le, sq]
    have h := SquarePart.odd_sq_eight hodd
    rw [← eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h8B D), add_zero, Nat.mod_mod] at h
    exact h
  obtain ⟨k,hk⟩ := SquarePart.exists_of_pos (show 0 < N from Nat.mul_pos (by omega) hD)
  refine ⟨k, hk.pos, hk.free,
    (hk.eight (Nat.odd_iff.mpr (by omega))).trans h8, ?_, ?_⟩
  · have hN : (N : ℚ) = (1-b) * (D : ℚ)^2 := by
      unfold N
      rw [Nat.cast_mul, Nat.cast_sub hBD.le, ← he]
      ring
    have h := hk.ratio.div (IsSquare.sq (D : ℚ))
    rw [hN, mul_div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hDq.ne')] at h
    exact h
  · intro p hp hpos
    let _ : Fact p.Prime := ⟨hp⟩
    have hpB : p ∣ B := (dvd_iff_multiplicity_ne_zero hB.ne').mpr (by have := hv p; omega)
    have hd : (D : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
      (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hpB))
    have hN : (N : ZMod p) = (D : ZMod p)^2 := by
      unfold N
      rw [Nat.cast_mul, Nat.cast_sub hBD.le, (ZMod.natCast_eq_zero_iff _ _).mpr hpB, sub_zero, sq]
    have hn : ¬ p ∣ N := mt (ZMod.natCast_eq_zero_iff _ _).mpr
      (ne_of_eq_of_ne hN (pow_ne_zero _ hd))
    exact ⟨fun h => hn (h.trans hk.dvd), hk.residue hp hn (by rw [hN]; exact IsSquare.sq _)⟩

end Hqq17.Probe

end

-- Rational.TwoLabels.Residues
section

/-!
Local compatibility of the two rational square classes in Sun, 2612.05565v1,
Appendix B. Clearing only the denominator of the first root gives a binary
congruence. Squarefreeness removes the other root's denominator at once.
-/

namespace Hqq17

/-- If b = j u² and 1-b = k v² with k squarefree, then j is a square
modulo every prime of k. This also covers 2 and the case p divides j. -/
theorem residue_of_split {b : ℚ} {j k : ℕ} (hk : Squarefree k)
    (hJ : IsSquare (b/j)) (hK : IsSquare ((1-b)/k)) :
    ∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p) := by
  intro p hp hpk
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hj : j = 0
  · simp [hj]
  obtain ⟨u, hu⟩ := (isSquare_iff_exists_sq _).mp hJ
  obtain ⟨v, hv⟩ := (isSquare_iff_exists_sq _).mp hK
  have hbu := (div_eq_iff (Nat.cast_ne_zero.mpr hj : (j : ℚ) ≠ 0)).mp hu
  have hkv := (div_eq_iff (Nat.cast_ne_zero.mpr hk.ne_zero : (k : ℚ) ≠ 0)).mp hv
  -- k(D² - jN²) = (kvD)² for the reduced fraction u = N/D.
  have hsq : IsSquare ((k : ℤ) * ((u.den : ℤ)^2 - j * u.num^2)) := by
    rw [← Rat.isSquare_intCast_iff, isSquare_iff_exists_sq]
    refine ⟨(k : ℚ) * v * u.den, ?_⟩
    push_cast
    have he : (u.den : ℚ)^2 - j * (u.num : ℚ)^2 = (1-b) * (u.den : ℚ)^2 := by
      rw [hbu, ← Rat.mul_den_eq_num u]
      ring
    rw [he, hkv]
    ring
  have hdiv := (Int.squarefree_natCast.mpr hk).dvd_of_isSquare_mul hsq
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    ((Int.natCast_dvd_natCast.mpr hpk).trans hdiv)
  push_cast at hz
  have he := sub_eq_zero.mp hz
  have hn : (u.num : ZMod p) ≠ 0 := by
    intro h
    have hd : (u.den : ZMod p) = 0 := by
      apply sq_eq_zero_iff.mp
      rw [he, h, zero_pow (by decide : 2 ≠ 0), mul_zero]
    have hc := (Rat.isCoprime_num_den u).map (Int.castRingHom (ZMod p))
    simp [h, hd] at hc
  rw [isSquare_iff_exists_sq]
  refine ⟨(u.den : ZMod p) / u.num, ?_⟩
  rw [div_pow, he, mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)]

/-- Both character conditions for the two prime supports. -/
theorem split_residues {b : ℚ} {j k : ℕ} (hj : Squarefree j) (hk : Squarefree k)
    (hJ : IsSquare (b/j)) (hK : IsSquare ((1-b)/k)) :
    (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)) := by
  refine ⟨residue_of_split hj hK ?_, residue_of_split hk hJ hK⟩
  rwa [sub_sub_cancel]

end Hqq17

end

-- Rational.TwoLabels.Classes
section

/-!
Square classes for the modified local tests of Probe.Stripe. The square
branch for 1-b is returned separately, so all three supports are nonempty
in the network branch. The conditions on individual primes of r are kept
separate from the congruence r ≡ 1 modulo 8.
-/

namespace Hqq17.Probe

open HqqPT

/-- Arithmetic data for the three initial blocks. The last field retains
the squarefree representative used to transfer the local conditions. -/
structure Classes (l : ℕ) (b : ℚ) (j k r : ℕ) : Prop where
  input : Input j k
  hk : 1 < k
  hr : 1 < r
  rsq : Squarefree r
  r8 : r % 8 = 1
  jr : j.Coprime r
  kr : k.Coprime r
  hrj : ∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (r : ZMod p)
  hkr : ∀ p : ℕ, Nat.Prime p → p ∣ r → IsSquare (k : ZMod p)
  hjr : ∀ p : ℕ, Nat.Prime p → p ∣ r → IsSquare (j : ZMod p)
  hJ : IsSquare (b/j)
  hK : IsSquare ((1-b)/k)
  hR : IsSquare ((r : ℚ)/signClass l)
  part : SquarePart (origin l) r

namespace Classes

variable {l j k r : ℕ} {b : ℚ}

theorem old (h : Classes l b j k r) : Hexagon.Old j.primeFactors r.primeFactors k.primeFactors := by
  refine ⟨(Nat.disjoint_primeFactors h.input.jsq.ne_zero h.rsq.ne_zero).mpr h.jr,
    h.input.disj, (Nat.disjoint_primeFactors h.rsq.ne_zero h.input.ksq.ne_zero).mpr h.kr.symm, ?_⟩
  intro p hp
  simp only [Finset.mem_union] at hp
  rcases hp with (hj | hr) | hk
  · exact h.input.old p (Finset.mem_union_left _ hj)
  · have hpr := Nat.prime_of_mem_primeFactors hr
    exact ⟨hpr, fun he => origin_free l hpr (by omega)
      ((Nat.dvd_of_mem_primeFactors hr).trans h.part.dvd)⟩
  · exact h.input.old p (Finset.mem_union_right _ hk)

theorem nonempty (h : Classes l b j k r) :
    j.primeFactors.Nonempty ∧ r.primeFactors.Nonempty ∧ k.primeFactors.Nonempty := by
  have hj8 := h.input.j8
  exact ⟨Nat.nonempty_primeFactors.mpr (by omega), Nat.nonempty_primeFactors.mpr h.hr,
    Nat.nonempty_primeFactors.mpr h.hk⟩

end Classes

/-- The contact and tag estimates are needed only on primes which remain
after removing the square factors. -/
theorem classes {t : Fin 2 → ℚ} (g : Grid t) (l : ℕ) {b : ℚ}
    (hb : 0 < b) (hb' : b < 1)
    (hs : IsSquare (b / ((7 * shade l * ∏ i, g.p i : ℕ) : ℚ)))
    (h2 : 3 ≤ padicValRat 2 b)
    (hv : ∀ p : ℕ, ∀ hp : p.Prime, letI := Fact.mk hp;
      (p ∣ 7 * shade l * ∏ i, g.p i ∨ p ∣ origin l) →
      Odd (padicValNat p (7 * shade l * ∏ i, g.p i)) ∨ Odd (padicValNat p (origin l)) →
      0 < padicValRat p b)
    (_hD : origin l * shade l ∣ g.D) (hgrid : ∀ i, g.p i % origin l = 1) :
    IsSquare (1-b) ∨ ∃ j k r : ℕ, Classes l b j k r := by
  obtain ⟨k,hk,ksq,k8,hK,hlocal⟩ := complement_class hb hb' h2
  by_cases he : k = 1
  · exact Or.inl (by simpa [he] using hK)
  have hk1 : 1 < k := by omega
  have hbase : 0 < g.baseProduct l := by
    unfold Grid.baseProduct
    exact Nat.mul_pos (Nat.mul_pos (by decide) (shade_pos l))
      (Finset.prod_pos fun i _ => (g.prime i).pos)
  obtain ⟨j,hj⟩ := SquarePart.exists_of_pos hbase
  obtain ⟨r,hr⟩ := SquarePart.exists_of_pos (origin_pos l)
  have h8j := g.base_eight l
  have h8r := origin_eight l
  have j8 := (hj.eight (Nat.odd_iff.mpr (by omega))).trans h8j
  have r8 := (hr.eight (Nat.odd_iff.mpr (by omega))).trans h8r
  have hJ : IsSquare (b/j) := by
    change IsSquare (b / (g.baseProduct l : ℚ)) at hs
    have h := hs.mul hj.ratio
    rwa [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hbase.ne')] at h
  have hR : IsSquare ((r : ℚ) / signClass l) := by
    rw [signClass, ← origin_cast]
    convert hr.ratio.inv.mul (IsSquare.sq (11 : ℚ)) using 1
    rw [inv_div]
    ring
  have vj (p : ℕ) (hp : p.Prime) (hd : p ∣ j) : 0 < padicValRat p b :=
    hv p hp (.inl (hd.trans hj.dvd)) (.inl (hj.odd hp hd))
  have vr (p : ℕ) (hp : p.Prime) (hd : p ∣ r) : 0 < padicValRat p b :=
    hv p hp (.inr (hd.trans hr.dvd)) (.inr (hr.odd hp hd))
  have jk : j.Coprime k :=
    Nat.coprime_of_dvd fun p hp hd => (hlocal p hp (vj p hp hd)).1
  have kr : k.Coprime r := by
    apply Nat.coprime_of_dvd
    exact fun p hp hpk hpr => (hlocal p hp (vr p hp hpr)).1 hpk
  have hjr := g.cop_origin hgrid
  have hi : Input j k :=
    ⟨hj.pos, hk, hj.free, ksq, jk, j8, k8,
      (split_residues hj.free ksq hJ hK).1, (split_residues hj.free ksq hJ hK).2⟩
  refine Or.inr ⟨j,k,r,hi,hk1,hr.gt_one (origin_nonsquare l),hr.free,r8,
    (hjr.of_dvd_left hj.dvd).of_dvd_right hr.dvd,kr,?_,?_,?_,hJ,hK,hR,hr⟩
  · exact fun p hp hd => g.at_base hgrid hr hp (hd.trans hj.dvd)
  · exact fun p hp hd => (hlocal p hp (vr p hp hd)).2
  · intro p hp hd
    obtain ⟨hn,hsq⟩ := g.at_origin hgrid hp (hd.trans hr.dvd)
    exact hj.residue hp hn hsq

end Hqq17.Probe

end

-- Rational.Probe.Fourth
section

/-!
Arrange for one fixed prime 43 in the additional sign block. The first
quartic has an extra factor B in its base. At a prime of the sign class
B reduces to minus one, and at a prime of the shade it reduces to one.
This changes the first descent class in the row where the second one
must change, including at primes congruent to three modulo four.
-/

namespace Hqq17.Probe
noncomputable section

def largeIndex (l : ℕ) : ℕ := 1709 + 1849*l

def shift (τ : ℚ) : ℚ := 1709 + 1849*τ

theorem shift_nat (l : ℕ) : (largeIndex l : ℚ) = shift l := by
  simp [largeIndex,shift]

def mix (τ : ℚ) : ℚ := 1 + 63*dye τ*((orderTag τ)^2-1)/8

def damp (B J q : ℚ) : ℚ := q / (1 + B*J*q^2)

theorem mix_of_neg {τ : ℚ} (h : τ ≤ -1) :
    0 < mix (shift τ) ∧ signClass (shift τ) < 0 := by
  have hs : shift τ ≤ -2 := by unfold shift; linarith only [h]
  have hn : (1:ℚ) ≤ step := by
    exact_mod_cast (by decide +kernel : 1 ≤ step)
  have hm : (first:ℚ) ≤ step := by
    exact_mod_cast (by decide +kernel : first ≤ step)
  have ht : orderTag (shift τ) ≤ -1 := by
    unfold orderTag
    linarith only [mul_le_mul_of_nonneg_left hs (zero_le_one.trans hn),hm,hn]
  constructor
  · have hv : 0 ≤ (orderTag (shift τ))^2-1 := by nlinarith only [ht]
    have hd := dye_pos (shift τ)
    unfold mix
    positivity
  · unfold signClass
    linarith only [ht]

end
end Hqq17.Probe

end

-- Rational.TwoLabels.Double
section

/-!
The fourth square class for the modified Appendix B network.
The index l in batch is the actual argument of the progression. At a
shifted input the prime 43 separates the two parts of the sign support.
The factors of the new class need not be prime or distinct in batch.
-/

namespace Hqq17.Probe

def batch (l : ℕ) : ℕ := 1 + 63*shade l*((origin l)^2-1)/8

private def blockStep : ℕ := 8 * Nat.factorial 25

/-- The increment of the tag is divisible by 8 times blockStep. This
leaves a multiple of blockStep after the division by 8 in batch. -/
private theorem batch_shape (l : ℕ) :
    ∃ u : ℕ, (origin l)^2 = 8 * (blockStep*u) + 1 ∧
      batch l = 1 + 63 * shade l * (blockStep*u) := by
  have hd : 8 * blockStep ∣ 8 * Nat.factorial 32 + step*l := by
    apply dvd_add
    · decide +kernel
    · exact dvd_mul_of_dvd_left (by decide +kernel : 8 * blockStep ∣ step) l
  obtain ⟨a, ha⟩ := hd
  have hA : origin l = 1 + 8 * blockStep * a := by
    rw [origin, first, Nat.add_assoc, ha]
  let u := a * (origin l + 1)
  have he : (origin l)^2 = 8 * (blockStep*u) + 1 := by
    unfold u
    rw [hA]
    ring
  refine ⟨u, he, ?_⟩
  rw [batch, he, Nat.add_sub_cancel, ← Nat.mul_assoc (63 * shade l),
    Nat.mul_right_comm (63 * shade l) 8, Nat.mul_div_cancel _ (by decide : 0 < 8)]

theorem batch_cast (l : ℕ) : (batch l : ℚ) = mix l := by
  obtain ⟨u,he,hb⟩ := batch_shape l
  have ha : (origin l : ℚ)^2 = 8 * ((blockStep : ℚ)*u) + 1 := by exact_mod_cast he
  rw [mix, ← shade_cast, ← origin_cast, hb, ha]
  push_cast
  ring

theorem batch_pos (l : ℕ) : 0 < batch l := by unfold batch; positivity

theorem batch_eight (l : ℕ) : batch l % 8 = 1 := by
  obtain ⟨u,_,hb⟩ := batch_shape l
  have hd : 8 ∣ blockStep := dvd_mul_right _ _
  rw [hb, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd u) (63*shade l))]

theorem batch_free (l : ℕ) {p : ℕ} (hp : p.Prime) (h : p ≤ 25) : ¬ p ∣ batch l := by
  obtain ⟨u,_,hb⟩ := batch_shape l
  have hd : p ∣ blockStep := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) 8
  rw [hb, Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd u) (63*shade l))]
  exact hp.not_dvd_one

theorem batch_shade (l : ℕ) {p : ℕ} (h : p ∣ 7 * shade l) :
    (batch l : ZMod p) = 1 := by
  obtain ⟨u,_,hb⟩ := batch_shape l
  have hd : p ∣ 63 * shade l := h.trans (mul_dvd_mul_right (by decide : 7 ∣ 63) (shade l))
  rw [hb, Nat.cast_add, Nat.cast_one,
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_left hd (blockStep*u)), add_zero]

/-- Modulo a prime of A, the identity for H gives 63H = 16.
Consequently 8(batch - 1) = -16 and batch is -1. -/
theorem batch_origin (l : ℕ) {p : ℕ} (hp : p.Prime) (ha : p ∣ origin l) :
    (batch l : ZMod p) = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hlarge : 25 < p := lt_of_not_ge (fun h => origin_free l hp h ha)
  have h8 : (8 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 8 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (show 8 < p by omega))
  have he : 8 * batch l + 63 * shade l = 8 + 63 * shade l * (origin l)^2 := by
    obtain ⟨u,he,hb⟩ := batch_shape l
    rw [hb, he]
    ring
  have h := congrArg (Nat.cast : ℕ → ZMod p) he
  have hH := congrArg (Nat.cast : ℕ → ZMod p) (shade_identity l)
  push_cast at h hH
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr ha] at h hH
  apply mul_left_cancel₀ h8
  linear_combination h - hH

theorem origin_43 (l : ℕ) : origin (largeIndex l) % 1849 = 43 := by
  rw [show origin (largeIndex l) = origin 1709 + 1849*(step*l) by
    unfold origin largeIndex
    ring, Nat.add_mul_mod_self_left]
  decide +kernel

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

/-- Removing square factors leaves a single 43, and its complementary
factor is a square modulo 43 because A/43 is one modulo 43. -/
theorem origin_part_43 (l : ℕ) {r : ℕ} (h : SquarePart (origin (largeIndex l)) r) :
    43 ∣ r ∧ IsSquare ((r / 43 : ℕ) : ZMod 43) := by
  obtain ⟨u,_,hu⟩ := h.rep
  have hm := origin_43 l
  have hd : 43 ∣ origin (largeIndex l) := by omega
  have hn : ¬ 43^2 ∣ origin (largeIndex l) := by
    change ¬ 1849 ∣ origin (largeIndex l)
    omega
  have hr : 43 ∣ r := by
    rw [← hu] at hd hn
    rcases (show Nat.Prime 43 by decide).dvd_mul.mp hd with hx | hx
    · exact (hn (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd
        ((show Nat.Prime 43 by decide).dvd_of_dvd_pow hx) 2) r)).elim
    · exact hx
  refine ⟨hr, ?_⟩
  have he : u^2 * (r / 43) = origin (largeIndex l) / 43 := by
    rw [← Nat.mul_div_assoc _ hr, hu]
  have hz : (u : ZMod 43)^2 * ((r / 43 : ℕ) : ZMod 43) = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, he, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    omega
  have hu0 := left_ne_zero_of_mul (ne_of_eq_of_ne hz one_ne_zero)
  have hs : IsSquare ((1 : ZMod 43) / (u : ZMod 43)^2) := IsSquare.one.div (IsSquare.sq _)
  rwa [← hz, mul_div_cancel_left₀ _ hu0] at hs

/-- Arithmetic inputs for the extra block P and the split at 43. -/
structure DoubleData (ℓ j k r w : ℕ) : Prop where
  part : SquarePart (batch ℓ) w
  hw : 1 < w
  w8 : w % 8 = 1
  jw : j.Coprime w
  kw : k.Coprime w
  rw : r.Coprime w
  wj : ∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (w : ZMod p)
  wr : ∀ p : ℕ, Nat.Prime p → p ∣ r → IsSquare (-(w : ZMod p))
  div43 : 43 ∣ r
  sq43 : IsSquare ((r / 43 : ℕ) : ZMod 43)

variable {t : Fin 2 → ℚ} {ℓ j k r w p : ℕ} {b : ℚ}

theorem DoubleData.ratio (h : DoubleData ℓ j k r w) : IsSquare (mix ℓ / w) := by
  rw [← batch_cast]
  exact h.part.ratio

/-- Both quotient tests refer to the same nonzero b. Hence j divides any
integral representative of its square class. -/
theorem Classes.j_dvd (h : Classes ℓ b j k r) {N : ℕ} (hs : IsSquare (b/N)) : j ∣ N := by
  have hb : b ≠ 0 := by
    intro h0
    have ht := h.hK
    rw [h0, sub_zero, one_div] at ht
    have hsq : IsSquare k := Rat.isSquare_natCast_iff.mp (by simpa using ht.inv)
    have hd : k ∣ 1 := h.input.ksq.dvd_of_isSquare_mul (by simpa using hsq)
    exact (ne_of_gt h.hk) (Nat.eq_one_of_dvd_one hd)
  apply h.input.jsq.dvd_of_isSquare_mul
  rw [← Rat.isSquare_natCast_iff, Nat.cast_mul]
  have ht := (h.hJ.mul hs).inv.mul (IsSquare.sq b)
  rwa [div_mul_div_comm, ← sq b, inv_div, div_mul_cancel₀ _ (pow_ne_zero 2 hb)] at ht

private theorem cell_mod (g : Grid t)
    (hgrid : ∀ i, g.p i % (origin ℓ * batch ℓ) = 1) (i : Index) (hp : p ∣ batch ℓ) :
    (g.p i : ZMod p) = 1 := by
  have hA : 1 < origin ℓ := by have := origin_mod37 ℓ; omega
  have hm := hA.trans_le (Nat.le_mul_of_pos_right (origin ℓ) (batch_pos ℓ))
  have he : g.p i ≡ 1 [MOD origin ℓ * batch ℓ] :=
    (hgrid i).trans (Nat.mod_eq_of_lt hm).symm
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  exact he.of_dvd (dvd_mul_of_dvd_right hp _)

/-- For a cell prime use reciprocity with each prime divisor of w.
The congruence on the whole batch supplies all the reverse symbols. -/
private theorem cell_batch (g : Grid t)
    (hgrid : ∀ i, g.p i % (origin ℓ * batch ℓ) = 1)
    (hw : SquarePart (batch ℓ) w) (i : Index) : IsSquare (w : ZMod (g.p i)) := by
  let _ : Fact (g.p i).Prime := ⟨g.prime i⟩
  have h4 : g.p i % 4 = 1 := by have := g.eight i; omega
  rw [← Nat.prod_primeFactors_of_squarefree hw.free, Nat.cast_prod]
  apply Finset.isSquare_prod
  intro q hq
  have hq' := Nat.prime_of_mem_primeFactors hq
  let _ : Fact q.Prime := ⟨hq'⟩
  have hd := (Nat.dvd_of_mem_primeFactors hq).trans hw.dvd
  have hn : q ≠ 2 := fun he => batch_free ℓ hq' (by omega) hd
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 hn, cell_mod g hgrid i hd]
  exact IsSquare.one

private theorem at_j (g : Grid t)
    (hgrid : ∀ i, g.p i % (origin ℓ * batch ℓ) = 1)
    (hw : SquarePart (batch ℓ) w) (hp : p.Prime) (hd : p ∣ g.baseProduct ℓ) :
    ¬ p ∣ w ∧ IsSquare (w : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  unfold Grid.baseProduct at hd
  rcases hp.dvd_mul.mp hd with h | h
  · have he := batch_shade ℓ h
    have hn : ¬ p ∣ batch ℓ := mt (ZMod.natCast_eq_zero_iff _ _).mpr
      (ne_of_eq_of_ne he one_ne_zero)
    exact ⟨fun h' => hn (h'.trans hw.dvd), hw.residue hp hn (by rw [he]; exact IsSquare.one)⟩
  · obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff g.p).mp h
    have he := (Nat.prime_dvd_prime_iff_eq hp (g.prime i)).mp hi
    refine ⟨?_, he.symm ▸ cell_batch g hgrid hw i⟩
    intro h'
    have hmod := cell_mod g hgrid i (h'.trans hw.dvd)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hi] at hmod
    exact zero_ne_one hmod

private theorem at_r (hw : SquarePart (batch ℓ) w) (hp : p.Prime) (ha : p ∣ origin ℓ) :
    ¬ p ∣ w ∧ IsSquare (-(w : ZMod p)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he := batch_origin ℓ hp ha
  have hn : ¬ p ∣ batch ℓ := mt (ZMod.natCast_eq_zero_iff _ _).mpr
    (ne_of_eq_of_ne he (neg_ne_zero.mpr one_ne_zero))
  refine ⟨fun h => hn (h.trans hw.dvd), ?_⟩
  obtain ⟨u,_,hu⟩ := hw.rep
  rw [← hu, Nat.cast_mul, Nat.cast_pow] at he
  have hz : (u : ZMod p)^2 * (-(w : ZMod p)) = 1 := by rw [mul_neg, he, neg_neg]
  have h0 := left_ne_zero_of_mul (ne_of_eq_of_ne hz one_ne_zero)
  have hs : IsSquare ((1 : ZMod p) / (u : ZMod p)^2) := IsSquare.one.div (IsSquare.sq _)
  rwa [← hz, mul_div_cancel_left₀ _ h0] at hs

theorem double_data (g : Grid t) (l : ℕ)
    (hgrid : ∀ i, g.p i % (origin (largeIndex l) * batch (largeIndex l)) = 1)
    (h : Classes (largeIndex l) b j k r)
    (hs : IsSquare (b / (g.baseProduct (largeIndex l) : ℚ)))
    (hkP : ∀ p : ℕ, p.Prime → Odd (padicValNat p (batch (largeIndex l))) → ¬ p ∣ k) :
    ∃ w : ℕ, DoubleData (largeIndex l) j k r w := by
  obtain ⟨w, hw⟩ := SquarePart.exists_of_pos (batch_pos (largeIndex l))
  obtain ⟨hd,hsq⟩ := origin_part_43 l h.part
  have hj (p : ℕ) (hp : p.Prime) (hpj : p ∣ j) :=
    at_j g hgrid hw hp (hpj.trans (h.j_dvd hs))
  have hr (p : ℕ) (hp : p.Prime) (hpr : p ∣ r) := at_r hw hp (hpr.trans h.part.dvd)
  have hw1 : 1 < w := by
    have hne : w ≠ 1 := by
      intro he
      have hn := (hr 43 (by decide) hd).2
      rw [he, Nat.cast_one] at hn
      exact (by decide : ¬ IsSquare (-1 : ZMod 43)) hn
    exact lt_of_le_of_ne hw.pos hne.symm
  have he := batch_eight (largeIndex l)
  refine ⟨w, hw, hw1, (hw.eight (Nat.odd_iff.mpr (by omega))).trans he, ?_, ?_, ?_,
    fun p hp hpj => (hj p hp hpj).2, fun p hp hpr => (hr p hp hpr).2, hd, hsq⟩
  · exact Nat.coprime_of_dvd fun p hp hpj => (hj p hp hpj).1
  · exact Nat.coprime_of_dvd fun p hp hpk hpw => hkP p hp (hw.odd hp hpw) hpk
  · exact Nat.coprime_of_dvd fun p hp hpr => (hr p hp hpr).1

end Hqq17.Probe

end

-- Rational.Probe.Costs
section

/-!
At a contact prime we only need the tag to have nonpositive valuation
and the additional scaling factor to be a unit. Their excluded supports
cost at most fourteen times the height of the fourth coordinate, independently
of the slope. This permits arbitrary (possibly nonsquarefree) sign tags.
-/

namespace Hqq17.Probe
open Height Finset MvPolynomial
noncomputable section

def baseTag (τ : ℚ) : ℕ :=
  (signClass τ).num.natAbs * ((dye τ).num.natAbs * (dye τ).den)

def maskTag (τ : ℚ) : ℕ :=
  baseTag τ * ((mix τ).num.natAbs * (mix τ).den)

def Masked (c : ℤ) (u : Fin 3 → ℚ) (n : Fin 3 → ℤ) (τ : ℚ) (t : Fin 2 → ℚ) : Prop :=
  ∀ p ∈ contacts t ∅, ¬ (p : ℤ) ∣ c → ¬ p ∣ maskTag τ →
    ∃ a, touched t a p ∧ (p : ℤ) ∣ discrepancies u n a

private theorem quotient_cost (a b : ℚ) :
    logHeight₁ (a/b) ≤ logHeight₁ a + logHeight₁ b := by
  rw [div_eq_mul_inv]
  simpa only [logHeight₁_inv] using logHeight₁_mul_le a b⁻¹

private theorem cost_label :
    ∃ B : ℝ, ∀ τ : ℚ, logHeight₁ (signClass τ) + 2*logHeight₁ (dye τ) ≤
      B + 5 * logHeight₁ τ := by
  let E := (totalWeight ℚ : ℝ) * Real.log 2
  let D := logHeight₁ (first:ℚ) + logHeight₁ (step:ℚ) + E
  refine ⟨5 * D + logHeight₁ (121:ℚ) + 2 * (2*E + 2*logHeight₁ (16:ℚ) +
    logHeight₁ (31:ℚ) + logHeight₁ (63:ℚ)),?_⟩
  intro τ
  have htag : logHeight₁ (orderTag τ) ≤ D + logHeight₁ τ := by
    unfold orderTag D E
    linarith only [logHeight₁_add_le (first:ℚ) ((step:ℚ)*τ),logHeight₁_mul_le (step:ℚ) τ]
  have hs := quotient_cost (orderTag τ) 121
  have hf := quotient_cost ((16*orderTag τ + 31)*orderTag τ + 16) 63
  unfold signClass dye E
  linarith only [htag,hs,hf,logHeight₁_add_le ((16*orderTag τ+31)*orderTag τ) 16,
    logHeight₁_mul_le (16*orderTag τ+31) (orderTag τ),logHeight₁_add_le (16*orderTag τ) 31,
    logHeight₁_mul_le 16 (orderTag τ)]

private theorem cost_mix :
    ∃ B : ℝ, ∀ τ : ℚ, logHeight₁ (signClass τ) + 2*logHeight₁ (dye τ) +
        2*logHeight₁ (mix τ) ≤ B + 14*logHeight₁ τ := by
  obtain ⟨C,hc⟩ := cost_label
  let E := (totalWeight ℚ : ℝ) * Real.log 2
  let D := logHeight₁ (first:ℚ) + logHeight₁ (step:ℚ) + E
  refine ⟨2*C + 2*(2*E + 2*D + logHeight₁ (63:ℚ) + 2*logHeight₁ (1:ℚ) +
    logHeight₁ (8:ℚ)),fun τ => ?_⟩
  have htag : logHeight₁ (orderTag τ) ≤ D + logHeight₁ τ := by
    unfold orderTag D E
    linarith only [logHeight₁_add_le (first:ℚ) ((step:ℚ)*τ),logHeight₁_mul_le (step:ℚ) τ]
  have hs := logHeight₁_sub_le ((orderTag τ)^2) 1
  rw [logHeight₁_pow,Nat.cast_ofNat] at hs
  let x := 63*dye τ*((orderTag τ)^2-1)
  have hx : logHeight₁ x ≤ logHeight₁ (63:ℚ) + logHeight₁ (dye τ) +
      logHeight₁ ((orderTag τ)^2-1) :=
    (logHeight₁_mul_le _ _).trans (add_le_add (logHeight₁_mul_le _ _) le_rfl)
  change _ + 2*logHeight₁ (1+x/8) ≤ _
  unfold E
  linarith only [hc τ,zero_le_logHeight₁ (signClass τ),htag,hs,hx,
    quotient_cost x 8,logHeight₁_add_le 1 (x/8)]

private theorem masked_sum {s : Finset ℕ} {c : ℤ} (hc : c ≠ 0) {τ : ℚ}
    (hl : signClass τ ≠ 0) (hm : mix τ ≠ 0) (hp : ∀ p ∈ s, p.Prime)
    (hd : ∀ p ∈ s, p ∣ c.natAbs * maskTag τ) :
    ∑ p ∈ s, Real.log p ≤
      Real.log c.natAbs + logHeight₁ (signClass τ) + 2*logHeight₁ (dye τ) +
        2*logHeight₁ (mix τ) := by
  have hm₁ := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hm)
  have hm₂ := (mix τ).den_pos
  have hn := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hl)
  have hu := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (dye_pos τ).ne')
  have hv := (dye τ).den_pos
  have h0 := Int.natAbs_pos.mpr hc
  have hlt : 0 < ∏ p ∈ s, p := prod_pos fun p h => (hp p h).pos
  have hprod : (∏ p ∈ s, p) ∣ c.natAbs * maskTag τ :=
    Finset.prod_primes_dvd _ (fun p h => Nat.prime_iff.mp (hp p h)) hd
  have h := Real.log_le_log (Nat.cast_pos.mpr hlt) (Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.mul_pos h0 (Nat.mul_pos (Nat.mul_pos hn (Nat.mul_pos hu hv)) (Nat.mul_pos hm₁ hm₂))) hprod))
  rw [Nat.cast_prod, Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero),
    Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  rw [Rat.logHeight₁_eq_log_max,Rat.logHeight₁_eq_log_max,Rat.logHeight₁_eq_log_max]
  linarith only [h,Real.log_le_log (Nat.cast_pos.mpr hn)
    (Nat.cast_le.mpr (le_max_left _ (signClass τ).den)),Real.log_le_log (Nat.cast_pos.mpr hu)
    (Nat.cast_le.mpr (le_max_left _ (dye τ).den)),Real.log_le_log (Nat.cast_pos.mpr hv)
    (Nat.cast_le.mpr (le_max_right (dye τ).num.natAbs _)),Real.log_le_log (Nat.cast_pos.mpr hm₁)
    (Nat.cast_le.mpr (le_max_left _ (mix τ).den)),Real.log_le_log (Nat.cast_pos.mpr hm₂)
    (Nat.cast_le.mpr (le_max_right (mix τ).num.natAbs _))]

private theorem cost_contacts {c : ℤ} (hc : c ≠ 0) :
    ∃ B : ℝ, ∀ (u : Fin 3 → ℚ) (n : Fin 3 → ℤ) (τ : ℚ) (t : Fin 2 → ℚ),
    signClass τ ≠ 0 → mix τ ≠ 0 → Masked c u n τ t →
    (∑ p ∈ contacts t (exactMarks u n), Real.log p) ≤
      B + 14*logHeight₁ τ + 12 * (∑ i, logHeight₁ (u i)) +
        1452 * (∑ i, ((n i).natAbs : ℝ)) := by
  classical
  obtain ⟨B,hB⟩ := cost_mix
  obtain ⟨A,hA⟩ := contact_discrepancy
  refine ⟨Real.log c.natAbs + B + A,?_⟩
  intro u n τ t hl hbval ht
  let s := contacts t (exactMarks u n)
  let skip := fun p : ℕ => p ∣ c.natAbs * maskTag τ
  have hp : ∀ p ∈ s, p.Prime := by
    intro p h
    obtain ⟨i,_,h'⟩ := mem_biUnion.mp (mem_filter.mp h).1
    obtain ⟨a,_,h''⟩ := mem_biUnion.mp h'
    exact Nat.prime_of_mem_primeFactors h''
  have hx := masked_sum (s := s.filter skip) hc hl hbval
    (fun p h => hp p (mem_filter.mp h).1) (fun p h => (mem_filter.mp h).2)
  have hy := hA u n (s.filter fun p => ¬ skip p) (by
    intro p h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    refine ⟨hp p ha,?_⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := mem_filter.mp ha
    have ha' : p ∈ contacts t ∅ := mem_filter.mpr ⟨h₁,h₂,h₃,h₄,by simp⟩
    have hpc : ¬ (p:ℤ) ∣ c := by
      intro he
      apply hb
      exact dvd_mul_of_dvd_left (by simpa using Int.natAbs_dvd_natAbs.mpr he) _
    obtain ⟨a,ha,hdiv⟩ := ht p ha' hpc (fun he => hb (dvd_mul_of_dvd_right he _))
    exact ⟨a,fun he => h₅ a (mem_filter.mpr ⟨mem_univ _,he⟩) ha,hdiv⟩)
  rw [← sum_filter_add_sum_filter_not s skip]
  linarith only [hx,hy,hB τ]

theorem force {P : MvPolynomial (Fin 3) ℚ} {C : ℝ} (h : RadicalEstimate P C)
    {c : ℤ} (hc : c ≠ 0) :
    ∃ B : ℝ, ∀ (u : Fin 3 → ℚ) (n : Fin 3 → ℤ) (τ : ℚ) (t : Fin 2 → ℚ),
      clearMarks t → eval ![t 0,t 1,1] P ≠ 0 → signClass τ ≠ 0 → mix τ ≠ 0 → Masked c u n τ t →
      B + 7*logHeight₁ τ + 6 * (∑ i, logHeight₁ (u i)) + (∑ i, ((n i).natAbs : ℝ)^2) ≤
        2 * (logHeight₁ (t 0) + logHeight₁ (t 1)) → ∀ i, u i = (n i : ℚ) := by
  obtain ⟨A,hs⟩ := simple_contacts
  obtain ⟨D,hd⟩ := cost_contacts hc
  refine ⟨|2*C + A + D| + 1000000,?_⟩
  intro u n τ t ht he hl hbval hm hh
  by_contra hn
  have hb := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (((n i).natAbs:ℝ)-363))
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  rw [Nat.cast_ofNat] at hb
  linarith only [h t ht he,hs t _ ht (exact_card hn),hd u n τ t hl hbval hm,hh,hb,
    zero_le_logHeight₁ (t 1),zero_le_logHeight₁ τ,le_abs_self (2*C+A+D),abs_nonneg (2*C+A+D)]

end
end Hqq17.Probe

end

-- Rational.Probe.Gap
section

/-!
An eighth power makes the height of the gap absorb the sign class,
the two scaling factors and all coordinate discrepancies. The grid
denominator can include arbitrary fixed prime powers.
-/

namespace Hqq17.Probe
open Height HqqGlobal MvPolynomial
noncomputable section

def stretch (z : ℚ) : ℚ := 13 + z^8

def gap (R : GapPolynomial) (u : Fin 3 → ℚ) (N : Fin 3 → G) (τ : ℚ) : ℚ :=
  stretch ((offset R u N)^24 + τ^24)

theorem gap_size (R : GapPolynomial) (u : Fin 3 → ℚ) (N : Fin 3 → G) (τ : ℚ) :
    12 < gap R u N τ := by
  unfold gap stretch
  linarith only [show 0 ≤ ((offset R u N)^24 + τ^24)^8 by positivity]

private theorem height_stretch :
    ∃ D : ℝ, ∀ a y : ℚ, 8*(logHeight₁ a + logHeight₁ y) ≤
      D + logHeight₁ (stretch (a^24 + y^24)) := by
  obtain ⟨C,h⟩ := Amplifier.pair_height
  let E := (totalWeight ℚ : ℝ)*Real.log 2
  refine ⟨8*C + E + logHeight₁ (13:ℚ),fun a y => ?_⟩
  let z := a^24 + y^24
  have h₁ := logHeight₁_sub_le (stretch z) 13
  rw [show stretch z - 13 = z^8 from add_sub_cancel_left _ _,logHeight₁_pow,Nat.cast_ofNat] at h₁
  unfold E
  linarith only [h a y,h₁]

structure Calibration (c : ℤ) where
  R : GapPolynomial
  P : MvPolynomial (Fin 3) ℚ
  avoid : ∀ u N τ,
    Set.Finite {η : ℚ | eval ![η,η + gap R u N τ,1] P = 0}
  sound : ∀ (b : Base) (u : Fin 3 → ℚ) (n : Fin 3 → ℤ) (τ η : ℚ),
    let A := gap R u (fun i => n i • b.Q) τ
    outside P η A → signClass τ ≠ 0 → mix τ ≠ 0 → Masked c u n τ (lines η A) →
    ∀ i, u i = (n i : ℚ)

theorem calibrate {P : MvPolynomial (Fin 3) ℚ} {d : ℕ} {C : ℝ}
    (hp : P ≠ 0) (hh : P.IsHomogeneous d) (h : RadicalEstimate P C)
    (c : ℤ) (hc : c ≠ 0) : Nonempty (Calibration c) := by
  obtain ⟨B,hB⟩ := exception_bound hp hh
  obtain ⟨D,hD⟩ := force h hc
  obtain ⟨A,hA⟩ := height_stretch
  let E := (totalWeight ℚ : ℝ)*Real.log 2
  let L := |A| + |E| + |B| + |D|
  obtain ⟨R,hR⟩ := large_gap L
  have hg (u : Fin 3 → ℚ) (N : Fin 3 → G) (τ : ℚ) :
      B ≤ logHeight₁ (gap R u N τ) := by
    have hx := (hR u N).2.1
    unfold gap offset
    unfold L at hx
    linarith only [hx,hA (aeval (allCoords u N) R) τ, zero_le_logHeight₁ τ,
      abs_nonneg E, abs_nonneg D, abs_nonneg A, le_abs_self A, le_abs_self B, abs_nonneg B]
  refine ⟨⟨R,P,fun u N τ => hB _ (hg u N τ),?_⟩⟩
  intro b u n τ η a hout hl hbval hm
  let N : Fin 3 → G := fun i => n i • b.Q
  refine hD u n τ _ hout.1 hout.2 hl hbval hm ?_
  have hx := (hR u N).2.2 ![0,offset R u N] (by simp [offset])
  change L + 3 * (∑ i, logHeight₁ (u i)) + ∑ i, (N i).naiveHeight ≤
    logHeight₁ (0:ℚ) + logHeight₁ (offset R u N) at hx
  rw [logHeight₁_zero,zero_add] at hx
  have hn : ∑ i, ((n i).natAbs:ℝ)^2 ≤ ∑ i, (N i).naiveHeight :=
    Finset.sum_le_sum fun i _ => b.growth (n i)
  have hnn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg ((n i).natAbs:ℝ))
  have hy := logHeight₁_sub_le (η + a) η
  rw [add_sub_cancel_left] at hy
  have hz : 8*(logHeight₁ (offset R u N) + logHeight₁ τ) ≤ A + logHeight₁ a :=
    hA _ _
  change _ ≤ 2 * (logHeight₁ η + logHeight₁ (η+a))
  unfold L E at hx
  have hu := Finset.sum_nonneg (s := Finset.univ) (fun i _ => zero_le_logHeight₁ (u i))
  linarith only [hx,hn,hnn,hu,hy,hz,zero_le_logHeight₁ τ,abs_nonneg A,le_abs_self A,
    abs_nonneg D,le_abs_self D,abs_nonneg ((totalWeight ℚ:ℝ)*Real.log 2),
    le_abs_self ((totalWeight ℚ:ℝ)*Real.log 2),abs_nonneg B]

end
end Hqq17.Probe

end

-- Rational.Probe.ChooseGrid
section

/-!
Keep the common divisor bound independent of the integer input, and
avoid the exceptional slopes by increasing the grid's prime threshold.
-/

namespace Hqq17.Probe

variable {t : Fin 2 → ℚ}

def modulus (l : ℕ) : ℕ := 14 * origin l * shade l * batch l

private theorem progression_unit (l : ℕ) : Nat.Coprime 312 (origin l * batch l) := by
  apply Nat.coprime_of_dvd
  intro p hp hd h
  have bound : p ≤ 25 := by
    rw [show 312 = 24 * 13 by decide] at hd
    rcases hp.dvd_mul.mp hd with hx | hx
    · exact (Nat.le_of_dvd (by decide : 0 < 24) hx).trans (by decide)
    · exact (Nat.le_of_dvd (by decide : 0 < 13) hx).trans (by decide)
  exact (hp.dvd_mul.mp h).elim (origin_free l hp bound) (batch_free l hp bound)

private theorem grid_prime_bound (g : Grid t) :
    g.p (0,0) ≤ (t 0).num.natAbs := by
  let p := g.p (0,0)
  have he : t 0 * g.D = (p:ℚ) := by
    simpa only [Fin.val_zero,Nat.cast_zero,sub_zero] using g.shape (0,0)
  have hz : t 0 ≠ 0 := fun h =>
    (Nat.cast_ne_zero.mpr (g.prime (0,0)).ne_zero : (p : ℚ) ≠ 0)
      (by rw [← he,h,zero_mul])
  have ha : ((t 0).num:ℚ) * g.D = (p:ℚ)*(t 0).den := by
    rw [← Rat.mul_den_eq_num, ← he]
    ring
  have hi : (t 0).num * (g.D:ℤ) = (p:ℤ) * (t 0).den := by exact_mod_cast ha
  have hv : p ∣ (t 0).num.natAbs * g.D := by
    have h := congrArg Int.natAbs hi
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
    exact Dvd.intro (t 0).den h.symm
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hz))
    (((g.prime (0,0)).dvd_mul.mp hv).resolve_right (g.free (0,0)))

def Available (C : ℕ) : Prop :=
  ∀ (δ : ℚ), 11 < δ → ∀ Q A : ℕ, 0 < Q → Nat.Coprime A 312 → 1 < A → ∀ B : ℕ,
    ∃ (η : ℚ) (g : Grid (lines η δ)), 24 + δ < η ∧ Q ∣ g.D ∧
      (∀ i, B < g.p i ∧ Align.StripePrime A (g.p i)) ∧ Align.Separated C g.p

theorem choose_grid {C : ℕ} (avail : Available C) {c : ℤ} (cal : Calibration c)
    (u : Fin 3 → ℚ) (N : Fin 3 → HqqGlobal.G) (l : ℕ) :
    let δ := gap cal.R u N l
    ∃ (η : ℚ) (g : Grid (lines η δ)), outside cal.P η δ ∧
      (∀ i, 12 < lines η δ i) ∧ modulus l ∣ g.D ∧
      (∀ i, g.p i % 156 = 17) ∧ (∀ i, g.p i % (origin l * batch l) = 1) ∧
      Align.Separated C g.p := by
  intro δ
  have hd : 12 < δ := gap_size cal.R u N l
  obtain ⟨B,hB⟩ := ((cal.avoid u N l).image (fun x : ℚ => x.num.natAbs)).bddAbove
  have hm : 0 < modulus l := by
    unfold modulus
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (origin_pos l)) (shade_pos l))
      (batch_pos l)
  have hl : 1 < origin l := by have := origin_mod37 l; omega
  obtain ⟨η,g,hr,hD,hp,hs⟩ := avail δ (by linarith only [hd]) _ _ hm
    (progression_unit l).symm (hl.trans_le (Nat.le_mul_of_pos_right _ (batch_pos l))) B
  refine ⟨η,g,⟨g.clear,?_⟩,?_,hD,?_,fun i => (hp i).2.2.2,hs⟩
  · intro h
    have hlu : η.num.natAbs ≤ B := hB ⟨η,h,rfl⟩
    have hl : g.p (0,0) ≤ η.num.natAbs := grid_prime_bound g
    exact (hp (0,0)).1.not_ge (hl.trans hlu)
  · intro i
    fin_cases i
    · change 12 < η
      linarith only [hd,hr]
    · change 12 < η+δ
      linarith only [hd,hr]
  · intro i
    have h := (hp i).2.2.1
    omega

end Hqq17.Probe

end

-- Rational.Probe.Bottom
section

/-!
Local estimates for the modified denominator in Probe.Defs. At a contact the
correction has higher order than J. At 2, 7 and the primes of the additional
square class its order is lower and cannot tie the order of a fourth power.
-/

namespace Hqq17.Probe

variable {p : ℕ} [Fact p.Prime] {J L q : ℚ}

omit [Fact p.Prime] in
private theorem small_unit (hp : 25 < p) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 25) :
    padicValRat p (n : ℚ) = 0 :=
  HqqGate.val_nat_unit (Nat.not_dvd_of_pos_of_lt hn (hn'.trans_lt hp))

omit [Fact p.Prime] in
theorem val14 (hp : 25 < p) : padicValRat p 14 = 0 := by
  simpa using small_unit hp (n := 14) (by decide) (by decide)

private theorem val112 (hp : 25 < p) : padicValRat p 112 = 0 := by
  have h8 : padicValRat p 8 = 0 := by
    simpa using small_unit hp (n := 8) (by decide) (by decide)
  rw [show (112 : ℚ) = 8 * 14 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
    h8, val14 hp, zero_add]

private theorem strict_sum {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : padicValRat p x < padicValRat p y) :
    x + y ≠ 0 ∧ padicValRat p (x + y) = padicValRat p x := by
  have hn : x + y ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he, padicValRat.neg] at h
    exact lt_irrefl _ h
  exact ⟨hn, padicValRat.add_eq_of_lt hn hx hy h⟩

private theorem correction (p : ℕ) [Fact p.Prime] (hj : J ≠ 0) (hl : L ≠ 0) :
    14 * J^9 / L^2 ≠ 0 ∧ padicValRat p (14 * J^9 / L^2) =
      padicValRat p 14 + 9 * padicValRat p J - 2 * padicValRat p L := by
  refine ⟨by positivity, ?_⟩
  rw [padicValRat.div (by positivity) (by positivity),
    padicValRat.mul (by norm_num) (by positivity), padicValRat.pow, padicValRat.pow]
  norm_num

theorem test_val (p : ℕ) [Fact p.Prime] (hj : J ≠ 0) (hn : bottom J L q ≠ 0) :
    padicValRat p (testValue J L q) =
      padicValRat p 112 + padicValRat p J - 2 * padicValRat p (bottom J L q) := by
  rw [testValue, padicValRat.div (by positivity) (by positivity),
    padicValRat.mul (by norm_num) hj, HqqGate.val_sq]

private theorem contact_base (hp : 25 < p) (hJ : padicValRat p J = 1)
    (hl : L ≠ 0) (hL : padicValRat p L ≤ 0) :
    J + 14 * J^9 / L^2 ≠ 0 ∧ padicValRat p (J + 14 * J^9 / L^2) = 1 := by
  have hj : J ≠ 0 := by intro h; simp [h] at hJ
  obtain ⟨hc, hv⟩ := correction p hj hl
  rw [val14 hp, hJ] at hv
  obtain ⟨hn, he⟩ := strict_sum hj hc (p := p) (by omega)
  exact ⟨hn, he.trans hJ⟩

/-- If q vanishes at a contact then the bottom has valuation one and
the test value has valuation -1, contradicting the first square test. -/
theorem no_bad_signal {p : ℕ} [Fact p.Prime] (hp : 25 < p) {J L q : ℚ}
    (hJ : padicValRat p J = 1) (hL : padicValRat p L ≤ 0)
    (hl : L ≠ 0) (h : padicValRat p (testValue J L q) ≠ -1) (hn : bottom J L q ≠ 0) :
    ¬ ‖(q : ℚ_[p])‖ < 1 := by
  intro hq
  have hj : J ≠ 0 := by intro he; simp [he] at hJ
  obtain ⟨hb, hv⟩ := contact_base hp hJ hl hL
  have hd : padicValRat p (bottom J L q) = 1 := by
    rw [bottom, add_assoc, add_comm]
    by_cases hz : q = 0
    · simpa [hz] using hv
    have hpos : 0 < padicValRat p q := by
      have hpr : p.Prime := Fact.out
      rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hz), Padic.valuation_ratCast,
        ← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ (by exact_mod_cast hpr.one_lt)] at hq
      omega
    exact (strict_sum hb (pow_ne_zero 4 hz) (p := p) (by
      rw [padicValRat.pow, hv]
      norm_num
      omega)).2.trans hv
  have ht : padicValRat p (testValue J L q) = -1 := by
    rw [test_val p hj hn, val112 hp, hJ, hd]
    norm_num
  exact h ht

theorem testValue_contact (hp : 25 < p) (hJ : padicValRat p J = 1)
    (hl : L ≠ 0) (hL : padicValRat p L = 0) (hq : ‖(q : ℚ_[p])‖ = 1) :
    padicValRat p (testValue J L q) = 1 := by
  have hj : J ≠ 0 := by intro he; simp [he] at hJ
  obtain ⟨hb, hv⟩ := contact_base hp hJ hl hL.le
  obtain ⟨hq0, hqv⟩ := HqqFilter.norm_unit hq
  have h4 : padicValRat p (q^4) = 0 := by rw [padicValRat.pow, hqv, mul_zero]
  have hd : bottom J L q ≠ 0 ∧ padicValRat p (bottom J L q) = 0 := by
    rw [bottom, add_assoc]
    obtain ⟨hn, he⟩ := strict_sum (pow_ne_zero 4 hq0) hb (p := p) (by rw [h4, hv]; decide)
    exact ⟨hn, he.trans h4⟩
  rw [test_val p hj hd.1, val112 hp, hJ, hd.2]
  norm_num

theorem testValue_real (hJ : 112 < J) (L q : ℚ) :
    bottom J L q ≠ 0 ∧ 0 < testValue J L q ∧ testValue J L q < 1 := by
  have hj : 0 < J := by linarith
  have hle : J ≤ bottom J L q := by
    unfold bottom
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hd := hj.trans_le hle
  refine ⟨hd.ne', by unfold testValue; positivity, ?_⟩
  rw [testValue, div_lt_one (by positivity)]
  exact (mul_lt_mul_of_pos_right hJ hj).trans_le (by
    rw [sq]
    exact mul_self_le_mul_self hj.le hle)

/-- The base has order m strictly below v(J). If m is incongruent to
zero modulo four, adding the signal cannot raise this order, even for q = 0. -/
theorem bottom_le {m : ℤ} (hj : J ≠ 0) (hl : L ≠ 0)
    (hm : padicValRat p 14 + 9 * padicValRat p J - 2 * padicValRat p L = m)
    (hlt : m < padicValRat p J) (hne : m ≠ 4 * padicValRat p q) :
    bottom J L q ≠ 0 ∧ padicValRat p (bottom J L q) ≤ m := by
  obtain ⟨hc, hv⟩ := correction p hj hl
  have hcm := hv.trans hm
  obtain ⟨hb, he⟩ := strict_sum hc hj (hcm.trans_lt hlt)
  have hvb := he.trans hcm
  rw [bottom, add_assoc, add_comm J]
  by_cases hz : q = 0
  · simpa [hz] using And.intro hb hvb.le
  have h4 : padicValRat p (q^4) = 4 * padicValRat p q := by simp
  rcases lt_or_gt_of_ne hne with h | h
  · rw [add_comm]
    obtain ⟨hn, hd⟩ := strict_sum hb (pow_ne_zero 4 hz) (p := p) (by rwa [hvb, h4])
    exact ⟨hn, (hd.trans hvb).le⟩
  · obtain ⟨hn, hd⟩ := strict_sum (pow_ne_zero 4 hz) hb (p := p) (by rwa [hvb, h4])
    exact ⟨hn, (hd.trans h4).le.trans h.le⟩

theorem val14_small (hp : p = 2 ∨ p = 7) : padicValRat p 14 = 1 := by
  rw [show (14 : ℚ) = 2 * 7 by norm_num, padicValRat.mul (by norm_num) (by norm_num)]
  rcases hp with rfl | rfl
  · have h : padicValRat 2 7 = 0 := by
      simpa using HqqGate.val_nat_unit (p := 2) (n := 7) (by decide)
    rw [h, add_zero]
    simpa using padicValRat.self (p := 2) (by decide)
  · have h : padicValRat 7 2 = 0 := by
      simpa using HqqGate.val_nat_unit (p := 7) (n := 2) (by decide)
    rw [h, zero_add]
    simpa using padicValRat.self (p := 7) (by decide)

theorem testValue_small (hp : p = 2 ∨ p = 7) {d : ℤ} (hd : 1 ≤ d)
    (hJ : padicValRat p J = -24 * d) (hL : padicValRat p L = -2 * d) (q : ℚ) :
    3 ≤ padicValRat p (testValue J L q) := by
  have hj : J ≠ 0 := by intro h; rw [h, padicValRat.zero] at hJ; omega
  have hl : L ≠ 0 := by intro h; rw [h, padicValRat.zero] at hL; omega
  obtain ⟨hn, hv⟩ := bottom_le (p := p) (q := q) (m := 1 - 212*d) hj hl
    (by rw [val14_small hp, hJ, hL]; ring) (by omega) (by omega)
  have hpos : 0 ≤ padicValRat p 112 := by simpa using zero_le_padicValRat_of_nat (p := p) 112
  rw [test_val p hj hn, hJ]
  omega

theorem testValue_label (hp : 25 < p) (hj : J ≠ 0) (hJ : padicValRat p J = 0)
    (hL : padicValRat p L = 1) (q : ℚ) :
    2 ≤ padicValRat p (testValue J L q) := by
  have hl : L ≠ 0 := by intro h; simp [h] at hL
  obtain ⟨hn, hv⟩ := bottom_le (p := p) (q := q) (m := -2) hj hl
    (by rw [val14 hp, hJ, hL]; norm_num) (by omega) (by omega)
  rw [test_val p hj hn, val112 hp, hJ]
  omega

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem close_one_norm {x : ℚ_[11]} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h₁ := Padic.nonarchimedean (x - 1) 1
  rw [sub_add_cancel, norm_one, max_eq_right h.le] at h₁
  have h₂ := Padic.nonarchimedean (1 - x) x
  rw [sub_add_cancel, norm_one, norm_sub_rev] at h₂
  exact le_antisymm h₁ ((le_max_iff.mp h₂).resolve_left h.not_ge)

private theorem add_small {x y : ℚ_[11]} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x + y‖ < 1 :=
  (Padic.nonarchimedean x y).trans_lt (max_lt hx hy)

private theorem mul_small {x y : ℚ_[11]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) :
    ‖x * y‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt hy

/-- At 11 the denominator is congruent to one. Reduction of the numerator
therefore leaves 112, which is congruent to two. -/
theorem testValue_eleven (hJ : ‖(J : ℚ_[11]) - 1‖ < 1)
    (hL : padicValRat 11 L = -2) (hq : ‖(q : ℚ_[11])‖ < 1) :
    ‖(testValue J L q : ℚ_[11]) - 2‖ < 1 := by
  have hj := close_one_norm hJ
  have hl : L ≠ 0 := by intro he; norm_num [he] at hL
  have hL' : 1 < ‖(L : ℚ_[11])‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hl), Padic.valuation_ratCast, hL]
    norm_num
  have h14 : ‖(14 : ℚ_[11])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := 11) 14
  have hc : ‖14 * (J : ℚ_[11])^9 / (L : ℚ_[11])^2‖ < 1 := by
    rw [norm_div, norm_mul, norm_pow, norm_pow, hj, one_pow, mul_one,
      div_lt_one (by positivity)]
    exact h14.trans_lt (one_lt_pow₀ hL' (by decide))
  let D := (bottom J L q : ℚ_[11])
  have hd : ‖D - 1‖ < 1 := by
    have h4 : ‖(q : ℚ_[11])^4‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
    rw [show D - 1 = (q : ℚ_[11])^4 + ((J : ℚ_[11]) - 1) +
        14 * (J : ℚ_[11])^9 / (L : ℚ_[11])^2 by
      unfold D bottom
      push_cast
      ring]
    exact add_small (add_small h4 hJ) hc
  have hd1 := close_one_norm hd
  have hd0 : D ≠ 0 := norm_ne_zero_iff.mp (ne_of_eq_of_ne hd1 one_ne_zero)
  have h2 : ‖(2 : ℚ_[11])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := 11) 2
  have h112 : ‖(112 : ℚ_[11])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := 11) 112
  have h110 : ‖(110 : ℚ_[11])‖ < 1 := by
    simpa using (Padic.norm_natCast_lt_one_iff (p := 11) (n := 110)).mpr (by decide)
  have hsum : ‖D + 1‖ ≤ 1 :=
    (Padic.nonarchimedean D 1).trans (max_le hd1.le norm_one.le)
  have hcoef : ‖-(2 * (D + 1))‖ ≤ 1 := by
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans hsum
  have hs := mul_small hcoef hd
  rw [testValue, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
  change ‖112 * (J : ℚ_[11]) / D^2 - 2‖ < 1
  rw [div_sub' (pow_ne_zero 2 hd0), norm_div, norm_pow, hd1, one_pow, div_one,
    show 112 * (J : ℚ_[11]) - D^2 * 2 =
      112 * ((J : ℚ_[11]) - 1) + 110 + -(2 * (D + 1)) * (D - 1) by ring]
  exact add_small (add_small (mul_small h112 hJ) h110) hs

end Hqq17.Probe

end

-- Rational.Gauge.Stripe
section

/-!
Forward local estimates for the sign class in `Probe.Stripe`. We use the
denominator comparison of `Probe.Bottom` with the integral identities of
`TwoLabels.Tags`. All primes in the two auxiliary integers divide the grid
denominator, so they occur in none of the 24 grid numerators. Their number
and multiplicities need no bound.
-/

namespace Hqq17.Probe

open Finset

variable {t : Fin 2 → ℚ} {p : ℕ} [Fact p.Prime]

/-- At a prime of D other than 11 the grid contributes exactly -24 v(D).
The factor H contributes its full valuation v(H). -/
private theorem grid_order (g : Grid t) (l : ℕ) (hD : p ∣ g.D) (h11 : ¬ p ∣ 11) :
    padicValRat p (dye l * marked t) =
      (multiplicity p (shade l) : ℤ) - 24 * (multiplicity p g.D : ℤ) := by
  have hp : p.Prime := Fact.out
  have hn (i : Index) : (g.p i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g.prime i).ne_zero
  have hu (i : Index) : padicValRat p (g.p i : ℚ) = 0 := by
    apply HqqGate.val_nat_unit
    intro hi
    have he := (Nat.prime_dvd_prime_iff_eq hp (g.prime i)).mp hi
    exact g.free i (he ▸ hD)
  have hv : padicValRat p 11 = 0 := by simpa using HqqGate.val_nat_unit h11
  have hd : (g.D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr g.pos.ne'
  rw [padicValRat.mul (dye_pos _).ne' (marked_ne g.clear), ← shade_cast,
    padicValRat.of_nat, g.factor,
    padicValRat.mul (prod_ne_zero_iff.mpr fun i _ => hn i) (by positivity),
    valuation_prod _ _ hn, sum_eq_zero (fun i _ => hu i), HqqGate.val_sq, padicValRat.pow,
    padicValRat.div (by norm_num) hd, hv, padicValRat.of_nat, Nat.cast_ofNat]
  ring

private theorem stripe_ne (l : ℕ) : signClass l ≠ 0 := by
  rw [signClass, ← origin_cast]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (origin_pos l).ne') (by norm_num)

private theorem stripe_order (p : ℕ) [Fact p.Prime] (l : ℕ) :
    padicValRat p (signClass l) =
      (multiplicity p (origin l) : ℤ) - 2 * padicValRat p 11 := by
  rw [signClass, ← origin_cast, show (121 : ℚ) = 11^2 by norm_num,
    padicValRat.div (Nat.cast_ne_zero.mpr (origin_pos l).ne') (by norm_num),
    padicValRat.of_nat, HqqGate.val_sq]

/-- In all the cases away from 11 the correction has strictly smaller
order than J. If the fourth power cannot tie it, the bottom has order
at most that of the correction, even when the signal is zero. -/
private theorem correction_bound {J L : ℚ} (q : ℚ) (hl : L ≠ 0)
    (hJ : padicValRat p J ≤ -1) (hL : 0 ≤ padicValRat p L)
    (h14 : padicValRat p 14 ≤ 1)
    (hne : padicValRat p 14 + 9 * padicValRat p J - 2 * padicValRat p L ≠
      4 * padicValRat p q) : 3 ≤ padicValRat p (testValue J L q) := by
  have hj : J ≠ 0 := by intro he; rw [he, padicValRat.zero] at hJ; omega
  obtain ⟨hn, hv⟩ := bottom_le (p := p) (q := q) hj hl rfl (by omega) hne
  have h112 : 0 ≤ padicValRat p 112 := by simpa using zero_le_padicValRat_of_nat (p := p) 112
  rw [test_val p hj hn]
  omega

private theorem small_order (g : Grid t) (l : ℕ) (hD : 14 * origin l * shade l ∣ g.D)
    (q : ℚ) (h : p = 2 ∨ p = 7) :
    3 ≤ padicValRat p (testValue (dye l * marked t) (signClass l) q) := by
  have hp : p.Prime := Fact.out
  have hp14 : p ∣ 14 := by rcases h with rfl | rfl <;> decide
  have hpD := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp14 (origin l)) (shade l)).trans hD
  have hp11 : ¬ p ∣ 11 := by rcases h with rfl | rfl <;> decide
  have hu : padicValRat p 11 = 0 := by simpa using HqqGate.val_nat_unit hp11
  have hd := one_le_multiplicity_of_dvd g.pos.ne' hpD
  have ha := multiplicity_eq_zero_of_not_dvd (origin_free l hp (by omega))
  have hb := multiplicity_eq_zero_of_not_dvd (shade_free l hp (by omega))
  have hJ := grid_order g l hpD hp11
  have hL := stripe_order p l
  rw [hb, Nat.cast_zero] at hJ
  rw [ha, Nat.cast_zero, hu] at hL
  have h14 := val14_small h
  exact correction_bound (p := p) (J := dye l * marked t) q (stripe_ne l)
    (by omega) (by omega) h14.le (by omega)

theorem new_small (g : Grid t) (l : ℕ) (hD : 14 * origin l * shade l ∣ g.D) (q : ℚ) :
    3 ≤ padicValRat 2 (testValue (dye l * marked t) (signClass l) q) ∧
    0 < padicValRat 7 (testValue (dye l * marked t) (signClass l) q) := by
  let _ : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact ⟨small_order g l hD q (.inl rfl),
    lt_of_lt_of_le (by decide : (0 : ℤ) < 3) (small_order g l hD q (.inr rfl))⟩

/-- A common prime of A and H would divide 16(A+1)^2. For p > 25
this would force p to divide both A and A+1. -/
private theorem separate_tags (l : ℕ) (h : 25 < p) (ha : p ∣ origin l) :
    ¬ p ∣ shade l := by
  intro hb
  have hp : p.Prime := Fact.out
  have he : p ∣ 16 * (origin l + 1)^2 := by
    rw [← shade_identity]
    exact dvd_add (dvd_mul_of_dvd_right hb 63) ha
  have hn : ¬ p ∣ 16 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hs := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp he).resolve_left hn)
  exact hp.not_dvd_one ((Nat.dvd_add_right ha).mp hs)

/-- An odd exponent in H gives odd correction order. An odd exponent in
A forces v(H) = 0 and gives order two modulo four. -/
private theorem avoid_fourth {a b d : ℕ} (h : (Odd a ∧ b = 0) ∨ Odd b) (v : ℤ) :
    9 * ((b : ℤ) - 24 * (d : ℤ)) - 2 * (a : ℤ) ≠ 4 * v := by
  rcases h with ⟨⟨k, hk⟩, hb⟩ | ⟨k, hk⟩ <;> omega

theorem new_extra (g : Grid t) (l : ℕ) (hD : 14 * origin l * shade l ∣ g.D) (q : ℚ)
    {p : ℕ} [Fact p.Prime]
    (h : Odd (padicValNat p (origin l)) ∨ Odd (padicValNat p (shade l))) :
    0 < padicValRat p (testValue (dye l * marked t) (signClass l) q) := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def] at h
  have hp : p.Prime := Fact.out
  have hos : p ∣ origin l ∨ p ∣ shade l := by
    rcases h with ha | hb
    · exact .inl (Nat.multiplicity_dvd_of_ne_zero ha.pos.ne')
    · exact .inr (Nat.multiplicity_dvd_of_ne_zero hb.pos.ne')
  have h25 : 25 < p := by
    by_contra! hle
    exact hos.elim (origin_free l hp hle) (shade_free l hp hle)
  have hbD : shade l ∣ g.D := (dvd_mul_left _ _).trans hD
  have hpD : p ∣ g.D := by
    rcases hos with ha | hb
    · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 14) (shade l)).trans hD
    · exact hb.trans hbD
  have hd := one_le_multiplicity_of_dvd g.pos.ne' hpD
  have hb : multiplicity p (shade l) ≤ multiplicity p g.D :=
    (multiplicity_dvd_iff_le g.pos.ne').mp ((pow_multiplicity_dvd p (shade l)).trans hbD)
  have hp11 : ¬ p ∣ 11 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hu : padicValRat p 11 = 0 := by simpa using HqqGate.val_nat_unit hp11
  have hJ := grid_order g l hpD hp11
  have hL := stripe_order p l
  rw [hu, mul_zero, sub_zero] at hL
  have h14 := val14 h25
  refine lt_of_lt_of_le (by decide : (0 : ℤ) < 3)
    (correction_bound (p := p) (J := dye l * marked t) q (stripe_ne l)
      (by omega) (by omega) (by omega) ?_)
  rw [h14, zero_add, hJ, hL]
  apply avoid_fourth
  rcases h with ha | hs
  · exact .inl ⟨ha, multiplicity_eq_zero_of_not_dvd
      (separate_tags l h25 (Nat.multiplicity_dvd_of_ne_zero ha.pos.ne'))⟩
  · exact .inr hs

end Hqq17.Probe

end

-- Rational.Gauge.Mix
section

/-!
Local estimates for the extra first-stage factor of `Probe.Fourth`.
The multiplier in the damping denominator is B times the original
marked product. The argument of the test itself includes the dye.
We use the factorization of `Grid.factor` and the comparison in
`Probe.bottom_le`, as in the forward estimates of `Gauge.Stripe`.
-/

namespace Hqq17.Probe

open Finset

variable {t : Fin 2 → ℚ}

/-- At a contact, B is integral and J has positive valuation. Thus the
damping denominator reduces to one for every unit input, even for B = 0. -/
theorem damp_unit {p : ℕ} [Fact p.Prime] (B : ℕ) {J q : ℚ}
    (hJ : padicValRat p J = 1) (hq : ‖(q : ℚ_[p])‖ = 1) :
    ‖(damp B J q : ℚ_[p])‖ = 1 := by
  have hj : J ≠ 0 := by intro he; rw [he, padicValRat.zero] at hJ; contradiction
  have hs : ‖(J : ℚ_[p])‖ < 1 := by
    have h := HqqFilter.norm_cmp (p := p) hj (one_ne_zero : (1 : ℚ) ≠ 0)
      (by rw [hJ, padicValRat.one]; exact zero_lt_one)
    simpa only [Rat.cast_one, norm_one] using h
  have hm : ‖(B : ℚ_[p]) * (J : ℚ_[p]) * (q : ℚ_[p])^2‖ < 1 := by
    rw [norm_mul, norm_pow, hq, one_pow, mul_one]
    exact HqqShort.unit_lt (IsUltrametricDist.norm_natCast_le_one ℚ_[p] B) hs
  rw [damp, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_pow, norm_div, hq,
    HqqShort.norm_plus (a := (1 : ℚ_[p])) (hm.trans_eq norm_one.symm), norm_one, div_one]

variable {p : ℕ} [Fact p.Prime]

/-- If v(BJ) is negative and odd, the two summands in 1 + BJ q²
have distinct valuations for q nonzero. Subtracting their minimum
from v(q) gives a nonnegative valuation in either case. -/
private theorem damp_integral {B J : ℚ} (q : ℚ)
    (hneg : padicValRat p (B*J) < 0) (hodd : Odd (padicValRat p (B*J))) :
    0 ≤ padicValRat p (damp B J q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [damp]
  have hj : B*J ≠ 0 := by
    intro he
    rw [he, padicValRat.zero] at hneg
    exact lt_irrefl _ hneg
  have hn := mul_ne_zero hj (pow_ne_zero 2 hq)
  have hv : padicValRat p (B*J*q^2) = padicValRat p (B*J) + 2*padicValRat p q := by
    rw [padicValRat.mul hj (pow_ne_zero 2 hq), HqqGate.val_sq]
  have hne : padicValRat p 1 ≠ padicValRat p (B*J*q^2) := by
    obtain ⟨k, hk⟩ := hodd
    rw [padicValRat.one]
    omega
  have hd : 1 + B*J*q^2 ≠ 0 := by
    intro he
    apply hne
    exact (congrArg (padicValRat p) (eq_neg_of_add_eq_zero_left he)).trans (padicValRat.neg _)
  rw [damp, padicValRat.div hq hd, padicValRat.add_eq_min hd one_ne_zero hn hne,
    padicValRat.one, hv]
  omega

/-- At a prime of D above 25 all the grid primes are units. This leaves
only the denominator to the 24th power in the marked product. -/
private theorem grid_den_order (g : Grid t) (hp : 25 < p) (hd : p ∣ g.D) :
    padicValRat p (marked t) = -24 * (multiplicity p g.D : ℤ) := by
  have hprime : p.Prime := Fact.out
  have hn (i : Index) : (g.p i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g.prime i).ne_zero
  have hu (i : Index) : padicValRat p (g.p i : ℚ) = 0 := by
    apply HqqGate.val_nat_unit
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hprime (g.prime i)).mp h
    exact g.free i (he ▸ hd)
  have h11 : padicValRat p 11 = 0 := by
    have h : ¬ p ∣ 11 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using HqqGate.val_nat_unit h
  have hD : (g.D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr g.pos.ne'
  rw [g.factor, padicValRat.mul (prod_ne_zero_iff.mpr fun i _ => hn i) (by positivity),
    valuation_prod _ _ hn, sum_eq_zero (fun i _ => hu i), HqqGate.val_sq, padicValRat.pow,
    padicValRat.div (by norm_num) hD, h11, padicValRat.of_nat, Nat.cast_ofNat]
  ring

/-- Every prime in the squarefree part of B has positive test valuation.
The odd exponent of B prevents cancellation in the damping denominator.
The resulting integral signal cannot cancel the correction of order 9 v(J). -/
theorem new_mix (g : Grid t) (l B : ℕ) (hb : 0 < B)
    (hD : 14 * origin l * shade l * B ∣ g.D) (q : ℚ) {p : ℕ} [Fact p.Prime]
    (hp : 25 < p) (h : Odd (padicValNat p B)) (ha : ¬ p ∣ origin l)
    (hs : ¬ p ∣ shade l) :
    0 < padicValRat p (testValue (dye l * marked t) (signClass l) (damp B (marked t) q)) := by
  rw [Nat.padicValNat_def] at h
  have hBD : B ∣ g.D := (dvd_mul_left _ _).trans hD
  have hpD := (Nat.multiplicity_dvd_of_ne_zero h.pos.ne').trans hBD
  have hle : multiplicity p B ≤ multiplicity p g.D :=
    (multiplicity_dvd_iff_le g.pos.ne').mp ((pow_multiplicity_dvd p B).trans hBD)
  have hd := one_le_multiplicity_of_dvd g.pos.ne' hpD
  have hm := grid_den_order g hp hpD
  have hv : padicValRat p ((B : ℚ) * marked t) =
      (multiplicity p B : ℤ) - 24 * (multiplicity p g.D : ℤ) := by
    rw [padicValRat.mul (Nat.cast_ne_zero.mpr hb.ne') (marked_ne g.clear),
      padicValRat.of_nat, hm]
    ring
  have hodd : Odd (padicValRat p ((B : ℚ) * marked t)) := by
    obtain ⟨k, hk⟩ := h
    refine ⟨(k : ℤ) - 12 * (multiplicity p g.D : ℤ), ?_⟩
    omega
  have hq := damp_integral (p := p) (B := B) (J := marked t) q (by omega) hodd
  have hj := mul_ne_zero (dye_pos (l : ℚ)).ne' (marked_ne g.clear)
  have hJ : padicValRat p (dye l * marked t) = -24 * (multiplicity p g.D : ℤ) := by
    rw [padicValRat.mul (dye_pos _).ne' (marked_ne g.clear), ← shade_cast,
      HqqGate.val_nat_unit hs, zero_add, hm]
  have hn : (origin l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (origin_pos l).ne'
  have hl : signClass l ≠ 0 := by
    rw [signClass, ← origin_cast]
    exact div_ne_zero hn (by norm_num)
  have h11 : padicValRat p 11 = 0 := by
    have hnd : ¬ p ∣ 11 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using HqqGate.val_nat_unit hnd
  have hL : padicValRat p (signClass l) = 0 := by
    rw [signClass, ← origin_cast, show (121 : ℚ) = 11^2 by norm_num,
      padicValRat.div hn (by norm_num), HqqGate.val_nat_unit ha, HqqGate.val_sq, h11]
    norm_num
  obtain ⟨hne, hbot⟩ := bottom_le (p := p) (q := damp B (marked t) q)
    (m := 9 * padicValRat p (dye l * marked t)) hj hl
    (by rw [val14 hp, hL]; ring) (by omega) (by omega)
  have h112 : 0 ≤ padicValRat p 112 := by simpa using zero_le_padicValRat_of_nat (p := p) 112
  rw [test_val p hj hne]
  omega

end Hqq17.Probe

end

-- Rational.TwoLabels.Splitting
section

/-! Passage from the fourth square class to the signs in the extended
network. At every prime of r the class of w equals that of -1. -/

namespace Hqq17.Probe.DoubleData

open HqqPT

variable {ℓ j k r w : ℕ} {b : ℚ}

/-- The square root of -w interchanges the two tests for quadratic
residuosity. Coprimality ensures that the reverse division is valid. -/
theorem hbr (d : DoubleData ℓ j k r w) (p : ℕ) (hp : p.Prime) (hd : p ∣ r) :
    bit p w = negBit p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hw : (w : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (hp.coprime_iff_not_dvd.mp (d.rw.of_dvd_left hd))
  have hn := d.wr p hp hd
  have he : IsSquare (w : ZMod p) ↔ IsSquare (-1 : ZMod p) := by
    constructor
    · intro hs
      simpa only [neg_div, div_self hw] using hn.div hs
    · intro hs
      simpa only [neg_mul_neg, one_mul] using hs.mul hn
  unfold bit negBit
  by_cases h : IsSquare (-1 : ZMod p)
  · rw [ite_eq_left (he.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt he.mp h), ite_eq_right h]

theorem inputs (d : DoubleData ℓ j k r w) (h : Classes ℓ b j k r) :
    Hexagon.Inputs j k r w :=
  ⟨h.input, h.hk, h.rsq, h.r8, h.jr, h.kr, h.hrj, h.hkr, h.hjr,
    d.div43, d.sq43, d.hw, d.part.free, d.w8, d.jw, d.kw, d.rw, d.wj, d.hbr⟩

end Hqq17.Probe.DoubleData

end

-- Rational.Probe.GridTest
section

/-!
On the positive grid the two new factors are units at every marked
prime. The first square class is the product of those primes times
the fixed factor 7 and the integral value of the auxiliary quadratic.
-/

namespace Hqq17.Probe
open Finset

variable {t : Fin 2 → ℚ}

def value (t : Fin 2 → ℚ) (l : ℕ) (q : ℚ) : ℚ :=
  testValue (dye l * marked t) (signClass l) q

theorem Grid.cell (g : Grid t) (l : ℕ) (hD : 14 * origin l * shade l ∣ g.D)
    (i : Index) [Fact (g.p i).Prime] {q : ℚ} (hq : ‖(q : ℚ_[g.p i])‖ = 1) :
    padicValRat (g.p i) (value t l q) = 1 := by
  have hu : ¬ g.p i ∣ shade l :=
    fun h => g.free i ((dvd_mul_of_dvd_right h _).trans hD)
  have ho : ¬ g.p i ∣ origin l :=
    fun h => g.free i ((dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _).trans hD)
  have hm : padicValRat (g.p i) (dye l * marked t) = 1 := by
    rw [padicValRat.mul (dye_pos _).ne' (marked_ne g.clear), ← shade_cast,
      HqqGate.val_nat_unit hu, (g.mark i).1, zero_add]
  have h11 : padicValRat (g.p i) 11 = 0 := by
    have hnd : ¬ g.p i ∣ 11 := Nat.not_dvd_of_pos_of_lt (by decide)
      (lt_trans (by decide : 11 < 25) (g.large i))
    simpa using HqqGate.val_nat_unit hnd
  have hnat := (Nat.cast_ne_zero.mpr (origin_pos l).ne' : (origin l : ℚ) ≠ 0)
  refine testValue_contact (g.large i) hm ?_ ?_ hq
  · rw [signClass,← origin_cast]
    exact div_ne_zero hnat (by norm_num)
  · rw [signClass,← origin_cast,show (121:ℚ) = 11^2 by norm_num,
      padicValRat.div hnat (by norm_num), HqqGate.val_nat_unit ho,
      HqqGate.val_sq, h11, mul_zero, sub_zero]

theorem Grid.bounds (g : Grid t) (ht : ∀ i, 12 < t i) (l : ℕ) (q : ℚ) :
    bottom (dye l * marked t) (signClass l) q ≠ 0 ∧
      0 < value t l q ∧ value t l q < 1 := by
  have hs : (1:ℚ) ≤ dye l := by rw [← shade_cast]; exact_mod_cast (shade_pos l)
  have hv := g.size ht
  exact testValue_real (hv.trans_le (le_mul_of_one_le_left
    (by linarith only [hv] : 0 ≤ marked t) hs)) _ _

theorem Grid.square_value (g : Grid t) (l : ℕ) (q : ℚ) :
    IsSquare (value t l q / ((7 * shade l * ∏ i, g.p i : ℕ) : ℚ)) := by
  have hp : (∏ i, (g.p i : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (g.prime i).ne_zero
  have hh : (shade l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (shade_pos l).ne'
  let d := bottom (dye l * marked t) (signClass l) q
  refine (isSquare_iff_exists_sq _).mpr ⟨4 * (11/(g.D:ℚ))^12 / d,?_⟩
  change 112 * (dye l * marked t) / d^2 / _ = _
  rw [div_right_comm, div_pow, ← shade_cast, g.factor]
  push_cast
  congr 1
  field_simp
  ring

end Hqq17.Probe

end

-- Rational.Probe.Support
section

/-!
Pass from valuations of the single test value to the prime supports
entering the two descent matrices. In particular the primes of the
extra coefficient occur in neither the complementary class nor the
base class.
-/

namespace Hqq17.Probe
open Finset HqqPT

variable {t : Fin 2 → ℚ} {ℓ j k r w p : ℕ} {b : ℚ}

private theorem avoids_k (hp : p.Prime) (h : Classes ℓ b j k r)
    (hb : b < 1) (hv : 0 < padicValRat p b) : ¬ p ∣ k := by
  let _ := Fact.mk hp
  intro hd
  have hn : b ≠ 0 := by intro h0; simp [h0] at hv
  have hk := (Nat.cast_ne_zero.mpr h.input.kpos.ne' : (k:ℚ) ≠ 0)
  have h1 := (sub_pos.mpr hb).ne'
  have hz : padicValRat p (1-b) = 0 := by
    rw [sub_eq_add_neg] at h1 ⊢
    rw [padicValRat.add_eq_of_lt h1 one_ne_zero (neg_ne_zero.mpr hn) (by
      rw [padicValRat.one,padicValRat.neg]; exact hv),padicValRat.one]
  obtain ⟨z,he⟩ := (isSquare_iff_exists_sq _).mp h.hK
  have heq := congrArg (padicValRat p) he
  rw [padicValRat.div h1 hk,hz,padicValRat.of_nat,← Nat.factorization_def k hp,
    Nat.factorization_eq_one_of_squarefree h.input.ksq hp hd,padicValRat.pow] at heq
  norm_num at heq
  omega

private theorem batch_good (g : Grid t) (l : ℕ)
    (hD : 14*origin l*shade l*batch l ∣ g.D) (q : ℚ)
    (hp : p.Prime) (ho : Odd (padicValNat p (batch l))) :
    0 < padicValRat p (value t l (damp (batch l) (marked t) q)) := by
  let _ := Fact.mk hp
  have h := ho.pos
  rw [Nat.padicValNat_def] at h
  have hd := Nat.multiplicity_dvd_of_ne_zero h.ne'
  have hz := (ZMod.natCast_eq_zero_iff (batch l) p).mpr hd
  have hl : 25 < p := lt_of_not_ge fun he => batch_free l hp he hd
  apply new_mix g l (batch l) (batch_pos l) hD q hl ho
  · intro ha
    exact neg_ne_zero.mpr one_ne_zero ((batch_origin l hp ha).symm.trans hz)
  · intro hs
    exact one_ne_zero ((batch_shade l (dvd_mul_of_dvd_right hs 7)).symm.trans hz)

private theorem support (g : Grid t) (l : ℕ) (hD : 14*origin l*shade l ∣ g.D) (q : ℚ)
    (hu : ∀ i, letI := Fact.mk (g.prime i); ‖(q : ℚ_[g.p i])‖ = 1)
    (hp : p.Prime) (ho : Odd (padicValNat p (7 * shade l * ∏ i, g.p i)) ∨
      Odd (padicValNat p (origin l))) :
    0 < padicValRat p (value t l q) := by
  let _ := Fact.mk hp
  by_cases h7 : p = 7
  · subst p
    exact (new_small g l hD q).2
  by_cases he : ∃ i, p = g.p i
  · obtain ⟨i,rfl⟩ := he
    rw [g.cell l hD i (hu i)]
    exact zero_lt_one
  have hs := shade_pos l
  have hn : (∏ i, g.p i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (g.prime i).ne_zero
  have hnp : ¬ p ∣ ∏ i, g.p i := by
    apply mt (ZMod.natCast_eq_zero_iff _ _).mpr
    rw [Nat.cast_prod]
    refine prod_ne_zero_iff.mpr fun i _ => ?_
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp
      (fun h => he ⟨i,(Nat.prime_dvd_prime_iff_eq hp (g.prime i)).mp h⟩)
  have hseven : ¬ p ∣ 7 := fun h =>
    h7 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp h)
  apply new_extra g l hD q
  rcases ho with ho|ho
  · right
    rw [Nat.padicValNat_def,Nat.multiplicity_mul (by positivity) hn,
      Nat.multiplicity_mul (by decide) hs.ne',multiplicity_eq_zero_of_not_dvd hseven,
      multiplicity_eq_zero_of_not_dvd hnp,zero_add,add_zero] at ho
    rwa [Nat.padicValNat_def]
  exact Or.inl ho

theorem Grid.branches (g : Grid t) (l : ℕ) (q : ℚ)
    (hD : 14*origin (largeIndex l)*shade (largeIndex l)*batch (largeIndex l) ∣ g.D)
    (hgrid : ∀ i, g.p i % (origin (largeIndex l) * batch (largeIndex l)) = 1)
    (hu : ∀ i, letI := Fact.mk (g.prime i); ‖(q : ℚ_[g.p i])‖ = 1) :
    let n := largeIndex l
    let b := value t n (damp (batch n) (marked t) q)
    0 < b → b < 1 → IsSquare (1-b) ∨
      ∃ j k r w : ℕ, Classes n b j k r ∧ DoubleData n j k r w := by
  intro n b hb hb'
  have hd : 14*origin n*shade n ∣ g.D := (dvd_mul_right _ _).trans hD
  have hpart : origin n*shade n ∣ g.D := by
    rw [Nat.mul_assoc] at hd
    exact (dvd_mul_left _ _).trans hd
  have ht : 1 < origin n := by
    have hn := origin_mod37 n
    omega
  have hgrid' (i : Index) : g.p i % origin n = 1 := by
    have hei : g.p i ≡ 1 [MOD origin n * batch n] :=
      (hgrid i).trans (Nat.mod_eq_of_lt (ht.trans_le
        (Nat.le_mul_of_pos_right _ (batch_pos n)))).symm
    exact Eq.trans (hei.of_dvd (dvd_mul_right _ _)) (Nat.mod_eq_of_lt ht)
  let Q := damp (batch n) (marked t) q
  have hq (i : Index) : letI := Fact.mk (g.prime i); ‖(Q : ℚ_[g.p i])‖ = 1 := by
    let _ := Fact.mk (g.prime i)
    exact damp_unit (batch n) (g.mark i).1 (hu i)
  rcases classes g n hb hb' (g.square_value n Q) (new_small g n hd Q).1
      (fun p hp _ ho => support g n hd Q hq hp ho) hpart hgrid' with h | ⟨j,k,r,h⟩
  · exact Or.inl h
  obtain ⟨w,hw⟩ := double_data g l hgrid h (g.square_value n Q)
    (fun p hp ho => avoids_k hp h hb' (batch_good g n hD q hp ho))
  exact Or.inr ⟨j,k,r,w,h,hw⟩

end Hqq17.Probe

end

-- Rational.Probe.Branch
section

/-!
A pair of quartic factors whose bases have the same sign but different
square classes. When 1-b is a square, both free parameters can instead
be used in a three-square certificate for the sign class.
-/

namespace Hqq17.Probe

def crossTest (b B L s r : ℚ) : Prop :=
  IsSquare ((1-b)*(s^4-(B*b)^2)*(r^4-b^2)) ∧
  (1-b)*(s^4-(B*b)^2)*(r^4-b^2) ≠ 0 ∧
  IsSquare (((s^2+B*b)*(r^2+b))/L) ∧ (s^2+B*b)*(r^2+b) ≠ 0

def pass (b B L s r : ℚ) : Prop :=
  B ≠ 0 ∧ L ≠ 0 ∧
    (crossTest b B L s r ∨ (IsSquare (1-b) ∧ IsSquare (L-s^2-r^2)))

variable {b B L s r : ℚ}

theorem pass.sign (h : pass b B L s r) (hB : 0 < B) : 0 < L := by
  obtain ⟨_,hl,h | ⟨_,hf⟩⟩ := h
  · obtain ⟨h₁,_,h₂,hn⟩ := h
    have hp : 0 < (s^2+B*b)*(r^2+b) := by
      rcases le_or_gt 0 b with hb|hb
      · exact lt_of_le_of_ne (by positivity) hn.symm
      have hc := mul_neg_of_pos_of_neg hB hb
      have hm : 0 < (1-b)*(s^2-B*b)*(r^2-b) :=
        mul_pos (mul_pos (by linarith) (sub_pos.mpr (hc.trans_le (sq_nonneg _))))
          (sub_pos.mpr (hb.trans_le (sq_nonneg _)))
      have hg := h₁.nonneg
      rw [show (1-b)*(s^4-(B*b)^2)*(r^4-b^2) =
        (1-b)*(s^2-B*b)*(r^2-b)*((s^2+B*b)*(r^2+b)) by ring] at hg
      exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_left hm).mp hg) hn.symm
    have hd := lt_of_le_of_ne h₂.nonneg (div_ne_zero hn hl).symm
    exact (div_pos_iff.mp hd).elim And.right (fun u => (hp.not_gt u.1).elim)
  · exact lt_of_le_of_ne (by linarith only [hf.nonneg,sq_nonneg s,sq_nonneg r]) hl.symm

theorem pass.bound {τ : ℚ} (h : pass b (mix (shift τ)) (signClass (shift τ)) s r) :
    -1 < τ := by
  by_contra! hn
  obtain ⟨hB,hl⟩ := mix_of_neg hn
  exact hl.not_ge (h.sign hB).le

theorem pass.avoid {p : ℕ} [Fact p.Prime] (h : pass b B L s r)
    (hB : padicValRat p B = 0) : padicValRat p b ≠ -1 := by
  intro he
  have hb : b ≠ 0 := by intro e; simp [e] at he
  have hn : 1-b ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,padicValRat.one] at he
    norm_num at he
  have hv : padicValRat p (1-b) = -1 := by
    rw [sub_eq_add_neg] at hn ⊢
    rw [padicValRat.add_eq_min hn one_ne_zero (neg_ne_zero.mpr hb) (by
      rw [padicValRat.one,padicValRat.neg,he]; decide),padicValRat.one,padicValRat.neg,he]
    decide
  obtain ⟨hB0,_,⟨⟨x,hx⟩,ht,_⟩ | ⟨⟨x,hx⟩,_⟩⟩ := h
  · have hs := left_ne_zero_of_mul ht
    have e : Odd (padicValRat p (B*b)) := by
      rw [padicValRat.mul hB0 hb,hB,he]; exact ⟨-1,by norm_num⟩
    have e' : Odd (padicValRat p b) := by rw [he]; exact ⟨-1,by norm_num⟩
    obtain ⟨i,hi⟩ := SquareTest.fourth_even (mul_ne_zero hB0 hb) e (right_ne_zero_of_mul hs)
    obtain ⟨j,hj⟩ := SquareTest.fourth_even hb e' (right_ne_zero_of_mul ht)
    have hval := congrArg (padicValRat p) hx
    rw [padicValRat.mul hs (right_ne_zero_of_mul ht),
      padicValRat.mul hn (right_ne_zero_of_mul hs),hv,hi,hj,← sq x,padicValRat.pow] at hval
    norm_num at hval
    omega
  · rw [hx,← sq x,padicValRat.pow] at hv
    norm_num at hv
    omega

end Hqq17.Probe

end

-- Rational.Probe.Model
section

/-!
The guard has exactly three rational parameters and five points. Three
of the points are samples for the proposed integer triple. The other
two are shared for every mark and both fibres.
-/

namespace Hqq17.Probe

open HqqGlobal HqqField
noncomputable section

abbrev Points := Fin 3 → G

def sample (N : Points) (a : Fin 12) : G :=
  N 0 + (a.val:ℤ) • N 1 + (a.val:ℤ)^2 • N 2

def data (b : Base) (c : ℤ) (u : Triple) (N : Points) (H U : G) : Data :=
  fun a => entries (ratSample u a) H U (H - c • b.Q) (U - c • sample N a)

def regular (b : Base) (c : ℤ) (N : Points) (H U : G) : Prop :=
  ∀ a, Anchor.regular H U (H - c • b.Q) (U - c • sample N a)

def check (t : Fin 2 → ℚ) (τ s r : ℚ) (x : Data) : Prop :=
  let J := dye τ * marked t
  let L := signClass τ
  let q := damp (mix τ) (marked t) (signal t x)
  bottom J L q ≠ 0 ∧ pass (testValue J L q) (mix τ) L s r

def accept {c : ℤ} (g : Calibration c) (b : Base) (u : Triple) (τ : ℚ)
    (r : Params) (N : Points) (H U : G) : Prop :=
  let A := gap g.R u N τ
  outside g.P r.1 A ∧ regular b c N H U ∧
    check (lines r.1 A) τ r.2.1 r.2.2 (data b c u N H U)

def indices (b : Base) (v : EPoints) : Points := ![b.m • v 0,b.m • v 1,b.m • v 2]

def test {c : ℤ} (g : Calibration c) (b : Base) (u : Triple) (τ : ℚ)
    (r : Params) (v : EPoints) : Prop :=
  accept g b u (shift τ) r (indices b v) (b.m • v 3) (b.m • v 4)

def samples (b : Base) (n : Fin 3 → ℤ) : Points := fun i => n i • b.Q

private theorem sample_smul {A : Type} [AddCommGroup A] (x : A) (n : Fin 3 → ℤ)
    (a : Fin 12) :
    n 0 • x + (a.val:ℤ) • n 1 • x + (a.val:ℤ)^2 • n 2 • x = intSample n a • x := by
  rw [intSample,add_smul,add_smul,mul_smul,mul_smul]

theorem sample_eq (b : Base) (n : Fin 3 → ℤ) (a : Fin 12) :
    sample (samples b n) a = intSample n a • b.Q := by
  exact sample_smul b.Q n a

theorem sample_rat (n : Fin 3 → ℤ) (a : Fin 12) :
    ratSample (integerTriple n) a = (intSample n a : ℚ) := by
  simp [ratSample,intSample,integerTriple]

theorem as_indices (b : Base) (v : EPoints) : ∃ (n : Fin 3 → ℤ) (h z : ℤ),
    indices b v = samples b n ∧ b.m • v 3 = h • b.Q ∧ b.m • v 4 = z • b.Q := by
  choose a ha using fun i => (b.generated _).mp ⟨v i,rfl⟩
  refine ⟨![a 0,a 1,a 2],a 3,a 4,?_,(ha 3).symm,(ha 4).symm⟩
  funext i
  fin_cases i
  · exact (ha 0).symm
  · exact (ha 1).symm
  · exact (ha 2).symm

theorem to_indices (b : Base) (n : Fin 3 → ℤ) (h z : ℤ) :
    ∃ v : EPoints, indices b v = samples b n ∧
      b.m • v 3 = h • b.Q ∧ b.m • v 4 = z • b.Q := by
  choose v hv using fun m : ℤ => (b.generated _).mpr ⟨m,rfl⟩
  refine ⟨![v (n 0),v (n 1),v (n 2),v h,v z],?_,hv h,hv z⟩
  funext i
  fin_cases i
  · exact hv (n 0)
  · exact hv (n 1)
  · exact hv (n 2)

/-- The forward input is required only on integer triples and natural
values of the sign coordinate. -/
def Complete {c : ℤ} (g : Calibration c) (b : Base) : Prop :=
  ∀ (n : Fin 3 → ℤ) (l : ℕ), ∃ (r : Params) (h z : ℤ),
    accept g b (integerTriple n) (largeIndex l) r (samples b n) (h • b.Q) (z • b.Q)

theorem full {c : ℤ} {g : Calibration c} {b : Base} (h : Complete g b)
    (n : Fin 3 → ℤ) (l : ℕ) : ∃ r v, test g b (integerTriple n) l r v := by
  obtain ⟨r,a,d,hpass⟩ := h n l
  obtain ⟨v,hv,ha,hd⟩ := to_indices b n a d
  exact ⟨r,v,by rw [test,hv,ha,hd,← shift_nat]; exact hpass⟩

end
end Hqq17.Probe

end

-- Rational.Probe.Norm
section

/-!
At a rational place the square of the norm of an element in a quadratic
extension belongs to the rational value group. This argument, using only
trace and norm, includes primes that do not split. The fourth power in
the weight then separates valuations. Compare HqqFilter.nonsquare_norm
in the verified HqqDenominatorGuard.OddPrimes.
-/

namespace Hqq17.Probe
open HqqField HqqShort

variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [NormedField F] [CharZero F] [IsUltrametricDist F]

private theorem to_field (q : ℚ) : (q : K) = algebraMap ℚ K q := by
  simpa only [Rat.cast_id] using (map_ratCast (algebraMap ℚ K) q).symm

theorem rat_trace (f : K →+* F) (z : K) :
    (trace z : F) = f z + f (star z) := by
  have h : trace z = QuadraticAlgebra.trace z := by
    simp [trace,QuadraticAlgebra.trace_def]
  rw [h, ← map_ratCast f, to_field, QuadraticAlgebra.algebraMap_trace_eq_add_star,
    map_add]

theorem rat_norm (f : K →+* F) (z : K) :
    ((QuadraticAlgebra.norm z : ℚ) : F) = f z * f (star z) := by
  rw [← map_ratCast f, to_field, QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    map_mul]

theorem norm_square (f : K →+* F) (z : K) : ∃ q : ℚ, ‖f z‖^2 = ‖(q : F)‖ := by
  rcases lt_trichotomy ‖f z‖ ‖f (star z)‖ with h|h|h
  · refine ⟨(QuadraticAlgebra.norm z / trace z)^2,?_⟩
    rw [Rat.cast_pow,norm_pow,Rat.cast_div,rat_norm f,rat_trace f,norm_div,
      norm_mul,add_comm,norm_plus h,mul_div_cancel_right₀]
    exact (lt_of_le_of_lt (norm_nonneg _) h).ne'
  · exact ⟨QuadraticAlgebra.norm z, by rw [rat_norm f,norm_mul,← h,sq]⟩
  · exact ⟨trace z ^ 2, by rw [Rat.cast_pow,norm_pow,rat_trace f,norm_plus h]⟩

theorem rat_local (p : ℕ) [Fact p.Prime] (F : Type) [NormedField F] [CharZero F]
    [NormedAlgebra ℚ_[p] F] (q : ℚ) : ‖(q : F)‖ = ‖(q : ℚ_[p])‖ := by
  rw [← map_ratCast (algebraMap ℚ_[p] F), norm_algebraMap']

theorem int_local (p : ℕ) [Fact p.Prime] (F : Type) [NormedField F] [CharZero F]
    [NormedAlgebra ℚ_[p] F] (n : ℤ) : ‖(n : F)‖ < 1 ↔ (p : ℤ) ∣ n := by
  rw [← map_intCast (algebraMap ℚ_[p] F),norm_algebraMap']
  exact Padic.norm_intCast_lt_one_iff

theorem fourth_order (f : K →+* F) (z : K) (hz : f z ≠ 0) [NormedAlgebra ℚ_[p] F] :
    ∃ m : ℤ, ‖(f z)^4‖ = (p : ℝ) ^ (2*m) := by
  obtain ⟨q,hq⟩ := norm_square f z
  have hn : q ≠ 0 := by
    intro h
    simp only [h,Rat.cast_zero,norm_zero] at hq
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz) hq
  refine ⟨-padicValRat p q,?_⟩
  rw [norm_pow,show 4 = 2*2 from rfl,pow_mul,hq,rat_local p,
    Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hn),Padic.valuation_ratCast,
    mul_comm (2:ℤ),zpow_mul,zpow_ofNat]

theorem separation {R : ℚ} (hR : padicValRat p R = 1) (f : K →+* F) (z : K)
    [NormedAlgebra ℚ_[p] F] :
    0 < ‖(R : F)‖ ∧ ‖(R : F)‖ < 1 ∧
    ((‖f z‖ < 1 ∧ ‖f z ^ 4‖ < ‖(R : F)‖) ∨
     (1 ≤ ‖f z‖ ∧ 1 ≤ ‖f z ^ 4‖)) := by
  have hp : p.Prime := Fact.out
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hn : R ≠ 0 := by intro h; simp [h] at hR
  have hv : ‖(R : F)‖ = (p : ℝ)^(-(1:ℤ)) := by
    rw [rat_local p,Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hn),
      Padic.valuation_ratCast,hR]
  have hpos := norm_pos_iff.mpr (Rat.cast_ne_zero.mpr hn : (R : F) ≠ 0)
  refine ⟨hpos,by rw [hv,← zpow_zero (p:ℝ),zpow_lt_zpow_iff_right₀ hp']; decide,?_⟩
  rcases lt_or_ge ‖f z‖ 1 with h|h
  · refine Or.inl ⟨h,?_⟩
    by_cases hz : f z = 0
    · simpa only [hz,zero_pow (by decide : 4 ≠ 0),norm_zero] using hpos
    obtain ⟨m,hm⟩ := fourth_order (p := p) f z hz
    have hlt : ‖f z^4‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) h (by decide)
    rw [hm,← zpow_zero (p:ℝ),zpow_lt_zpow_iff_right₀ hp'] at hlt
    rw [hm,hv,zpow_lt_zpow_iff_right₀ hp']
    omega
  · exact Or.inr ⟨h,by rw [norm_pow]; exact one_le_pow₀ h⟩

end Hqq17.Probe

end

-- Rational.Probe.Values
section

/-! Each factor is integral. Its residue is the indicator that its argument
belongs to the maximal ideal. Products implement all six tests at one place. -/
namespace Hqq17.Probe

open HqqField HqqShort
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [NormedField F] [CharZero F] [IsUltrametricDist F]
variable {J : ℚ} {t : Fin 2 → ℚ}

private theorem expansion (J : ℚ) (f : K →+* F) (z : K) :
    f (weight J z) = ((11 * J : ℚ) : F) / (((11 * J : ℚ) : F) + (f z)^4) := by
  simp [weight,map_div₀,map_ofNat]

theorem weight_value [NormedAlgebra ℚ_[p] F] (hv : padicValRat p (11*J) = 1)
    (f : K →+* F) (z : K) :
    ‖f (weight J z)‖ ≤ 1 ∧
    (‖f z‖ < 1 → ‖1 - f (weight J z)‖ < 1) ∧
    (¬ ‖f z‖ < 1 → ‖f (weight J z)‖ < 1) := by
  rw [expansion]
  obtain ⟨hpos,hsmall,⟨hz,hle⟩|⟨hz,hle⟩⟩ := separation hv f z
  · have he := norm_plus hle
    have hn := norm_pos_iff.mp (hpos.trans_eq he.symm)
    refine ⟨by rw [norm_div,he,div_self hpos.ne'],fun _ => ?_,fun h => (h hz).elim⟩
    rw [one_sub_div hn,add_sub_cancel_left,norm_div,he,div_lt_one hpos]
    exact hle
  · have he := norm_plus (hsmall.trans_le hle)
    have hlt := (div_le_self hpos.le hle).trans_lt hsmall
    rw [norm_div,add_comm,he]
    exact ⟨hlt.le,fun h => (hz.not_gt h).elim,fun _ => hlt⟩

omit [CharZero F] [IsUltrametricDist F] in
private theorem prod_unit {α : Type} (s : Finset α) (v : α → F)
    (h : ∀ i, ‖v i‖ ≤ 1) : ‖∏ i ∈ s, v i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact unit_mul (h i) ih

def passes (f : K →+* F) (t : Fin 2 → ℚ) (x : Data) (a : Fin 12) : Prop :=
  ‖(group t a : F)‖ < 1 ∧ ∀ i, ‖f (x a i)‖ < 1

variable [NormedAlgebra ℚ_[p] F]

theorem term_yes (hv : padicValRat p (11 * marked t) = 1)
    (f : K →+* F) (x : Data) (a : Fin 12) (h : passes f t x a) :
    ‖1 - f (term t x a)‖ < 1 := by
  have hg := weight_value hv f (group t a)
  have hh := hg.2.1 (by rw [map_ratCast]; exact h.1)
  have hp := HqqFilter.close_prod Finset.univ (fun i => f (weight (marked t) (x a i)))
    (fun i _ => (weight_value hv f _).2.1 (h.2 i))
  rw [term,map_mul,map_prod,show ∀ u v : F, 1-u*v=(1-u)+u*(1-v) from fun u v => by ring]
  exact smaller hh (unit_lt hg.1 hp)

theorem term_no (hv : padicValRat p (11 * marked t) = 1)
    (f : K →+* F) (x : Data) (a : Fin 12) (h : ¬ passes f t x a) :
    ‖f (term t x a)‖ < 1 := by
  let v := fun i => f (weight (marked t) (x a i))
  have hle : ∀ i, ‖v i‖ ≤ 1 := fun i => (weight_value hv f _).1
  have hg := weight_value hv f (group t a)
  rw [term,map_mul,map_prod]
  by_cases ha : ‖(group t a : F)‖ < 1
  · have hh : ¬ ∀ i, ‖f (x a i)‖ < 1 := fun he => h ⟨ha,he⟩
    obtain ⟨i,hi⟩ := not_forall.mp hh
    apply unit_lt hg.1
    change ‖∏ j, v j‖ < 1
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact unit_lt (prod_unit _ _ hle) ((weight_value hv f (x a i)).2.2 hi)
  · rw [mul_comm]
    exact unit_lt (prod_unit _ _ hle) (hg.2.2 (by rwa [map_ratCast]))

omit [CharZero F] in
theorem sum_small {α : Type} (v : α → F) (s : Finset α)
    (h : ∀ i ∈ s, ‖v i‖ < 1) : ‖∑ i ∈ s, v i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact smaller (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end
end Hqq17.Probe

end

-- Rational.Probe.Signal
section

/-! Recover a common place for the entries of one marked fibre. In the
forward direction it is enough to have one such place. The two residues
of the sum are each either zero or one. -/

namespace Hqq17.Probe

open HqqField HqqShort
noncomputable section

variable {p : ℕ} [Fact p.Prime] {t : Fin 2 → ℚ} {x : Data}
variable {F : Type} [NormedField F] [CharZero F] [IsUltrametricDist F]

def conjugate (f : K →+* F) : K →+* F := f.comp QuadraticAlgebra.starAlgEquiv.toRingHom

theorem signal_eq (f : K →+* F) (t : Fin 2 → ℚ) (x : Data) :
    (signal t x : F) =
      (∑ a, f (term t x a)) + ∑ a, conjugate f (term t x a) := by
  rw [signal,rat_trace f,← map_sum,← map_sum]
  rfl

theorem no_signal [NormedAlgebra ℚ_[p] F] (hv : padicValRat p (11 * marked t) = 1)
    (f : K →+* F) (h : ∀ a, ¬ passes f t x a) :
    ‖∑ a, f (term t x a)‖ < 1 :=
  sum_small _ _ fun a _ => term_no hv f x a (h a)

theorem recover (hv : padicValRat p (11 * marked t) = 1)
    (h : ¬ ‖(signal t x : ℚ_[p])‖ < 1) :
    ∃ (f : K →+* PadicAlgCl p) (a : Fin 12), passes f t x a := by
  let f : K →+* PadicAlgCl p := (IsAlgClosed.lift : K →ₐ[ℚ] PadicAlgCl p).toRingHom
  by_contra! hn
  apply h
  rw [← rat_local p (PadicAlgCl p),signal_eq f]
  exact smaller (no_signal hv f (hn _)) (no_signal hv _ (hn _))

theorem active_sum (hv : padicValRat p (11 * marked t) = 1)
    (f : K →+* ℚ_[p]) (a : Fin 12) (ha : ∀ i, i ≠ a → ¬ ‖(group t i : ℚ_[p])‖ < 1)
    (h : passes f t x a) :
    ‖1 - ∑ i, f (term t x i)‖ < 1 := by
  have hz := sum_small (fun i => f (term t x i)) (Finset.univ.erase a)
    (fun i hi => term_no hv f x i (fun he => ha i (Finset.mem_erase.mp hi).1 he.1))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),← sub_sub]
  exact diff_lt (term_yes hv f x a h) hz

theorem signal_unit (hp : 2 < p) (hv : padicValRat p (11 * marked t) = 1)
    (f : K →+* ℚ_[p]) (a : Fin 12) (ha : ∀ i, i ≠ a → ¬ ‖(group t i : ℚ_[p])‖ < 1)
    (h : passes f t x a) :
    ‖(signal t x : ℚ_[p])‖ = 1 := by
  rw [signal_eq f]
  have h₁ := active_sum hv f a ha h
  by_cases he : passes (conjugate f) t x a
  · have h₂ := active_sum hv _ a ha he
    have htwo : ‖(2 : ℚ_[p])‖ = 1 := by
      have hcop := (show p.Prime from Fact.out).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) hp)
      simpa using (Padic.norm_natCast_eq_one_iff (p := p)).mpr hcop
    have hc := smaller h₁ h₂
    rw [sub_add_sub_comm,one_add_one_eq_two] at hc
    have eq := norm_minus (a := (2 : ℚ_[p])) (hc.trans_eq htwo.symm)
    rwa [sub_sub_cancel,htwo] at eq
  · have h₂ := no_signal (x := x) hv (conjugate f) (fun i hi => by
      by_cases heq : i = a
      · exact he (heq ▸ hi)
      · exact ha i heq hi.1)
    have hc := diff_lt h₁ h₂
    rw [sub_sub] at hc
    have eq := norm_minus (a := (1 : ℚ_[p])) (hc.trans_eq (norm_one : ‖(1:ℚ_[p])‖ = 1).symm)
    rwa [sub_sub_cancel,norm_one] at eq

end
end Hqq17.Probe

end

-- Rational.Align
section

/-!
Simultaneous anchor indices for Sun, hexagon:2612.05565v1, Lemma 5.1.
Strip a common bound from each order before taking products. The plus orders
may overlap arbitrarily: their entire product goes into t, and the two
indices are h = C t and z = h y. Thus y only has to interpolate on the
stripped minus orders and the requested powers of the support primes.
-/

namespace Hqq17.Align

open Finset

private def strip (c d : ℕ) := d / d.gcd c

private theorem strip_mul (c d : ℕ) : d.gcd c * strip c d = d :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left d c)

private theorem strip_pos (c : ℕ) {d : ℕ} (hd : 0 < d) : 0 < strip c d :=
  Nat.div_pos (Nat.gcd_le_left c hd) (Nat.gcd_pos_of_pos_left c hd)

private theorem strip_dvd (c d : ℕ) : strip c d ∣ d :=
  ⟨d.gcd c, by rw [mul_comm, strip_mul]⟩

private theorem strip_mono {x c g : ℕ} (hx : 0 < x) (hg : g ∣ x) (hc : g ∣ c) :
    strip c x ∣ x / g := by
  apply (Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_left c hx)).mp
  rw [strip_mul]
  exact (Nat.mul_div_cancel' hg).symm.dvd.trans
    (mul_dvd_mul (Nat.dvd_gcd hg hc) (dvd_refl _))

private theorem strip_coprime {x y c : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x.gcd y ∣ c) : (strip c x).Coprime (strip c y) :=
  ((Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left y hx)).of_dvd_left
    (strip_mono hx (Nat.gcd_dvd_left x y) h)).of_dvd_right
    (strip_mono hy (Nat.gcd_dvd_right x y) h)

/-- Return a positive integer satisfying both congruences, away from 0 and 1. -/
private theorem split_products {A B : ℕ} (ha : 0 < A) (hb : 0 < B) (h : A.Coprime B) :
    ∃ t : ℤ, 1 < t ∧ (A : ℤ) ∣ t ∧ (B : ℤ) ∣ t - 1 := by
  obtain ⟨r, hr, hs⟩ := Nat.chineseRemainder h 0 1
  have ha' : (A : ℤ) ∣ r := by
    simpa using Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hr.symm)
  have hb' : (B : ℤ) ∣ (r : ℤ) - 1 := by
    simpa using Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hs.symm)
  have hp : 0 < (A : ℤ) * B := by positivity
  refine ⟨(r : ℤ) + A * (B : ℤ) * 2, by omega, dvd_add ha' ?_, ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · rw [add_sub_right_comm]
    exact dvd_add hb' (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

variable {ι : Type} [Fintype ι]

/-- Shift the signed residues into ℕ and add enough periods to exceed every target. -/
private theorem interpolate (d : ι → ℕ) (n : ι → ℤ) (hd : ∀ i, 0 < d i)
    (hc : ∀ i j, i ≠ j → (d i).Coprime (d j)) :
    ∃ y : ℤ, 0 < y ∧ ∀ i, n i < y ∧ (d i : ℤ) ∣ y - n i := by
  classical
  let L := ∑ i, (n i).natAbs
  let M := ∏ i, d i
  have hM : 0 < M := prod_pos fun i _ => hd i
  let r := fun i => (n i + L).toNat
  obtain ⟨s, hs⟩ := Nat.chineseRemainderOfFinset r d univ (fun i _ => (hd i).ne')
    (fun i _ j _ hij => hc i j hij)
  let k : ℤ := 2 * (L : ℤ) + 1
  have hstep : k ≤ (M : ℤ) * k :=
    le_mul_of_one_le_left (by unfold k; omega) (by omega)
  refine ⟨(s : ℤ) + M * k - L, by unfold k at hstep ⊢; omega, ?_⟩
  intro i
  have hi : (n i).natAbs ≤ L :=
    single_le_sum (f := fun j => (n j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hr : (r i : ℤ) = n i + L := Int.toNat_of_nonneg (by omega)
  refine ⟨by unfold k at hstep ⊢; omega, ?_⟩
  have he := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hs i (mem_univ i)).symm)
  have hm : (d i : ℤ) ∣ M := Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem d (mem_univ i))
  rw [show (s : ℤ) + M * k - L - n i = (s - (r i : ℤ)) + M * k by rw [hr]; ring]
  exact dvd_add he (dvd_mul_of_dvd_left hm _)

theorem align (p a b : ι → ℕ) (n : ι → ℤ) {C0 : ℕ} (hc : 0 < C0)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hab : ∀ i j, Nat.gcd (a i) (b j) ∣ C0)
    (hbb : ∀ i j, i ≠ j → Nat.gcd (b i) (b j) ∣ C0)
    (hfree : ∀ i j, ¬ p i ∣ a j*b j) :
    let C : ℤ := (C0:ℤ)^4
    ∃ h : ℤ, h ≠ 0 ∧ h ≠ C ∧ (∀ i, (a i:ℤ) ∣ h) ∧ (∀ i, (b i:ℤ) ∣ h-C) ∧
      ∀ B : ι → ℕ, ∃ z : ℤ, z ≠ 0 ∧ (∀ i, z ≠ C*n i) ∧ ∀ i,
        (a i:ℤ)*b i*(p i:ℤ)^(B i) ∣ z-h*n i := by
  classical
  intro C
  have hC : 0 < C := by unfold C; positivity
  let A := fun i => strip C0 (a i)
  let D := fun i => strip C0 (b i)
  have hAD : (∏ i, A i).Coprime (∏ i, D i) :=
    Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun j _ =>
      strip_coprime (ha i) (hb j) (hab i j)
  obtain ⟨t, ht, hat, hdt⟩ := split_products
    (prod_pos fun i _ => strip_pos C0 (ha i)) (prod_pos fun i _ => strip_pos C0 (hb i)) hAD
  have hA (i : ι) : (A i : ℤ) ∣ t :=
    (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem A (mem_univ i))).trans hat
  have hD (i : ι) : (D i : ℤ) ∣ t - 1 :=
    (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem D (mem_univ i))).trans hdt
  have restore (d : ℕ) : (d : ℤ) ∣ (C0 : ℤ) * strip C0 d := by
    have hd : d ∣ C0 * strip C0 d :=
      (strip_mul C0 d).symm.dvd.trans (mul_dvd_mul (Nat.gcd_dvd_right d C0) (dvd_refl _))
    exact_mod_cast hd
  have h₁ : (C0 : ℤ) ∣ C := dvd_pow (dvd_refl _) (by decide : 4 ≠ 0)
  have h₂ : (C0 : ℤ) * C0 ∣ C := by
    unfold C
    rw [← sq]
    exact pow_dvd_pow _ (by decide : 2 ≤ 4)
  have hlt : C < C * t := lt_mul_of_one_lt_right hC ht
  refine ⟨C*t, (hC.trans hlt).ne', hlt.ne', fun i => (restore _).trans (mul_dvd_mul h₁ (hA i)),
    fun i => ?_, ?_⟩
  · rw [show C * t - C = C * (t - 1) by ring]
    exact (restore _).trans (mul_dvd_mul h₁ (hD i))
  intro B
  let d := fun i => D i * p i ^ B i
  have hdp (i j : ι) : (D i).Coprime (p j ^ B j) := by
    have hn := (hp j).coprime_iff_not_dvd.mpr (hfree j i)
    exact (hn.symm.of_dvd_left ((strip_dvd C0 (b i)).trans (dvd_mul_left _ _))).pow_right _
  have hd (i j : ι) (hne : i ≠ j) : (d i).Coprime (d j) :=
    ((strip_coprime (hb i) (hb j) (hbb i j hne)).mul_right (hdp i j)).mul_left
      ((hdp j i).symm.mul_right
        ((((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hne)).pow_left _).pow_right _))
  obtain ⟨y, hy, hyi⟩ := interpolate d n
    (fun i => Nat.mul_pos (strip_pos C0 (hb i)) (pow_pos (hp i).pos _)) hd
  refine ⟨C*t*y, (mul_pos (hC.trans hlt) hy).ne', ?_, ?_⟩
  · intro i
    have hty : y < t * y := lt_mul_of_one_lt_left hy ht
    rw [mul_assoc]
    exact (mul_lt_mul_of_pos_left ((hyi i).1.trans hty) hC).ne'
  intro i
  have hy' : (D i : ℤ) * (p i : ℤ) ^ B i ∣ y - n i := by
    simpa only [d, Nat.cast_mul, Nat.cast_pow] using (hyi i).2
  rw [← mul_sub, mul_assoc (a i : ℤ)]
  refine (mul_dvd_mul (restore (a i)) (mul_dvd_mul (restore (b i)) (dvd_refl _))).trans ?_
  change (C0 : ℤ) * A i * (C0 * (D i : ℤ) * (p i : ℤ) ^ B i) ∣ _
  rw [show (C0 : ℤ) * A i * (C0 * (D i : ℤ) * (p i : ℤ) ^ B i) =
      (C0 : ℤ) * C0 * A i * (D i * (p i : ℤ) ^ B i) by ring]
  exact mul_dvd_mul (mul_dvd_mul h₂ (hA i)) hy'

end Hqq17.Align

end

-- Rational.Probe.Alignment
section

/-!
Formal interpolation on both fibres using the two points H and U. The
list of congruence moduli and the two integer indices occur only in the
forward proof. The exponent of p may vary freely with the mark.
-/

namespace Hqq17.Probe
open HqqField HqqGlobal
noncomputable section

variable {t : Fin 2 → ℚ}

def fixed (C : ℕ) : ℤ := (C : ℤ)^4

def active (g : Grid t) (x : Data) (i : Index) : Prop :=
  letI := Fact.mk (g.prime i)
  ‖(signal t x : ℚ_[g.p i])‖ = 1

theorem selected_index (g : Grid t) (b : Base) (c : ℤ) (n : Fin 3 → ℤ) (i : Index)
    (hmod : g.p i % 156 = 17) :
    ∃ a d : ℕ, Align.Fits (g.p i) a d ∧ 0 < a ∧ 0 < d ∧ ¬ 8 ∣ d ∧
      ∀ h : ℤ, h ≠ 0 → h ≠ c → (a:ℤ) ∣ h → (d:ℤ) ∣ h-c →
      ∃ B : ℕ, ∀ z : ℤ, z ≠ 0 → z ≠ c * intSample n i.2 →
        (a:ℤ) * d * (g.p i:ℤ)^B ∣ z - h * intSample n i.2 →
        Anchor.regular (h • b.Q) (z • b.Q) (h • b.Q - c • b.Q)
          (z • b.Q - c • sample (samples b n) i.2) ∧
        active g (data b c (integerTriple n) (samples b n) (h • b.Q) (z • b.Q)) i := by
  letI := Fact.mk (g.prime i)
  obtain ⟨x,y,a,d,hxy,ea,ed,ha,hd,h8,f,hf,hf'⟩ :=
    Align.oriented (g.large i) hmod b.infinite
  refine ⟨a,d,⟨x,y,hxy,ea,ed⟩,ha,hd,h8,?_⟩
  intro h hh hc hi hj
  obtain ⟨B,hB⟩ := Anchor.complete f b h c (intSample n i.2) a d ha hd hh hc hi hj hf hf'
  refine ⟨B,fun z hz hz' hv => ?_⟩
  obtain ⟨hr,hw⟩ := hB z hz hz' hv
  rw [sample_eq]
  refine ⟨hr,?_⟩
  obtain ⟨h₁,h₂⟩ := g.select i
  change ‖(signal t (data b c (integerTriple n) (samples b n) (h • b.Q) (z • b.Q)) : ℚ_[g.p i])‖ = 1
  apply signal_unit ((show 2 < 25 by decide).trans (g.large i)) (g.mark i).2 f i.2 h₂
  exact ⟨h₁,by simp only [data,sample_eq,sample_rat]; exact hw⟩

theorem aligned (g : Grid t) (b : Base) {C : ℕ} (hc : 0 < C)
    (hmod : ∀ i, g.p i % 156 = 17) (hsep : Align.Separated C g.p) (n : Fin 3 → ℤ) :
    ∃ h z : ℤ, regular b (fixed C) (samples b n) (h • b.Q) (z • b.Q) ∧
      ∀ i, active g (data b (fixed C) (integerTriple n) (samples b n) (h • b.Q) (z • b.Q)) i := by
  choose a d had ha hd h8 hu using fun i => selected_index g b (fixed C) n i (hmod i)
  obtain ⟨hab,hbb,hfree⟩ := hsep a d had h8
  obtain ⟨h,hh,hc',h₁,h₂,hz⟩ :=
    Align.align g.p a d (fun i => intSample n i.2) hc g.prime g.inj ha hd hab hbb hfree
  choose B hB using fun i => hu i h hh hc' (h₁ i) (h₂ i)
  obtain ⟨z,hz0,hzn,hdiv⟩ := hz B
  have H i := hB i z hz0 (hzn i) (hdiv i)
  exact ⟨h,z,fun a => (H (0,a)).1,fun i => (H i).2⟩

end
end Hqq17.Probe

end

-- Rational.Probe.Fallback
section

/-!
The complementary class may be trivial. In that case the single square
1-b suffices to test the poles, leaving both parameters available to
certify the sign by the classical three-square theorem.
-/

namespace Hqq17.Probe

theorem tag_pos (l : ℕ) : 0 < signClass l := by
  rw [signClass,← origin_cast]
  exact div_pos (Nat.cast_pos.mpr (origin_pos l)) (by norm_num)

theorem free_sign (l : ℕ) :
    ∃ s r : ℚ, IsSquare (signClass l - s^2 - r^2) := by
  have ht := origin_eight l
  obtain ⟨x,y,z,h⟩ :=
    (Conjectures.Goldbach.Lagrange1770FourSquaresAndLegendreThreeSquares.2 (origin l)).mpr (by
      rintro ⟨k,m,h⟩
      cases k with
      | zero => simp only [pow_zero,one_mul] at h; omega
      | succ k =>
        have hd : 4 ∣ origin l := by
          rw [h,pow_succ]
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        omega)
  refine ⟨x/11,y/11,(isSquare_iff_exists_sq _).mpr ⟨z/11,?_⟩⟩
  rw [signClass,← origin_cast,← h]
  push_cast
  ring

theorem fallback {b B : ℚ} (l : ℕ) (h : IsSquare (1-b)) (hB : B ≠ 0) :
    ∃ s r : ℚ, pass b B (signClass l) s r := by
  obtain ⟨s,r,hr⟩ := free_sign l
  exact ⟨s,r,hB,(tag_pos l).ne',Or.inr ⟨h,hr⟩⟩

end Hqq17.Probe

end
