import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.PrimePairs

section
namespace HqqTwin
namespace RowProof

private lemma mul_nonsquares {l : ℕ} [Fact l.Prime] {x y : ZMod l}
    (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) : IsSquare (x * y) := by
  by_contra h
  have he := quadraticChar_neg_one_iff_not_isSquare.mpr h
  rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hx,
    quadraticChar_neg_one_iff_not_isSquare.mpr hy] at he
  norm_num at he

private lemma box_roots {p q : ℕ} (h : Pair p q) :
    (∃ s : ZMod q, s^2 = -(p : ZMod q)) ∧ (∃ t : ZMod p, t^2 = 2 * (q : ZMod p)) := by
  let : Fact p.Prime := ⟨h.pp⟩
  let : Fact q.Prime := ⟨h.qp⟩
  have hp8 := h.p8
  have hq8 := h.q8
  have hn : ¬ IsSquare (p : ZMod q) := fun e => h.nonsq
    ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := q)
      (by omega) (by omega)).mpr e)
  have hneg : ¬ IsSquare (-1 : ZMod q) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have htwo : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  obtain ⟨s, hs⟩ := mul_nonsquares hneg hn
  obtain ⟨t, ht⟩ := mul_nonsquares htwo h.nonsq
  exact ⟨⟨s, by simpa only [sq, neg_one_mul] using hs.symm⟩, ⟨t, by rw [sq, ← ht]⟩⟩

private abbrev Edge (n : ℕ) := Fin (n.sqrt + 1)

private lemma diff_bound {n : ℕ} (x y : Edge n) :
    ((x.val : ℤ) - y.val)^2 ≤ (n : ℤ) := by
  have hx := x.isLt
  have hy := y.isLt
  have h1 : (x.val : ℤ) - y.val ≤ n.sqrt := by omega
  have h2 : -(n.sqrt : ℤ) ≤ (x.val : ℤ) - y.val := by omega
  have h3 : (n.sqrt : ℤ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  nlinarith only [h3, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

private lemma box_size {p q : ℕ} (h : Pair p q) :
    2 * (q * p) <
    ((2*p*q).sqrt + 1) * (((2*q).sqrt + 1) * (p.sqrt + 1)) := by
  have hp := h.pp.pos
  have hq := h.qp.pos
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  calc
    (2 * (q*p))^2 = 2*p*q * (2*q * p) := by ring
    _ < _ := by
      rw [mul_pow ((2*p*q).sqrt + 1), mul_pow ((2*q).sqrt + 1)]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_sqrt' _)
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_sqrt' _) (Nat.lt_succ_sqrt' _))

private lemma combine_dvd {p q : ℕ} (h : Pair p q) {v : ℤ}
    (h2 : (v : ZMod 2) = 0) (hq : (v : ZMod q) = 0) (hp : (v : ZMod p) = 0) :
    (2 * (p : ℤ) * q) ∣ v := by
  have hp8 := h.p8
  have hq8 := h.q8
  have hc : (2 * p).Coprime q := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes Nat.prime_two h.qp).mpr (by omega),
      (Nat.coprime_primes h.pp h.qp).mpr (by omega)⟩
  have hc' := (Nat.coprime_primes Nat.prime_two h.pp).mpr (by omega)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2 hp hq
  have hd : 2 * p * q ∣ v.natAbs := hc.mul_dvd_of_dvd_of_dvd
    (hc'.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h2) (Int.natCast_dvd.mp hp))
    (Int.natCast_dvd.mp hq)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using Int.natCast_dvd.mpr hd

private lemma collision {p q : ℕ} (h : Pair p q) :
    ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ a^2 ≤ 2*(p : ℤ)*q ∧ b^2 ≤ 2*(q : ℤ) ∧
      c^2 ≤ p ∧ (2 * (p : ℤ) * q) ∣ a^2 + p*b^2 - 2*q*c^2 := by
  let : Fact p.Prime := ⟨h.pp⟩
  let : Fact q.Prime := ⟨h.qp⟩
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := box_roots h
  let f : Edge (2*p*q) × Edge (2*q) × Edge p → ZMod 2 × ZMod q × ZMod p :=
    fun ⟨x,y,z⟩ => ((x.val : ZMod 2) - (p : ZMod 2)*y.val,
      (x.val : ZMod q) - s*y.val, (x.val : ZMod p) - t*z.val)
  have hc : Fintype.card (ZMod 2 × ZMod q × ZMod p) <
      Fintype.card (Edge (2*p*q) × Edge (2*q) × Edge p) := by
    simpa only [Fintype.card_prod, ZMod.card, Fintype.card_fin, Edge] using box_size h
  obtain ⟨⟨x,y,z⟩, ⟨x',y',z'⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  simp only [f, Prod.mk.injEq] at he
  let a : ℤ := (x.val : ℤ) - x'.val
  let b : ℤ := (y.val : ℤ) - y'.val
  let c : ℤ := (z.val : ℤ) - z'.val
  refine ⟨a,b,c, ?_, ?_, ?_, diff_bound z z', combine_dvd h ?_ ?_ ?_⟩
  · by_contra! heq
    unfold a b c at heq
    apply hne
    exact Prod.ext (Fin.ext (by dsimp; omega))
      (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using diff_bound x x'
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using diff_bound y y'
  · have h2 : (a : ZMod 2) = (p : ZMod 2) * b := by
      unfold a b
      push_cast
      linear_combination he.1
    have hp2 : (p : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod p 2, show p % 2 = 1 by have := h.p8; omega, Nat.cast_one]
    push_cast
    rw [h2, hp2, one_mul, one_mul, show (2 : ZMod 2) = 0 by decide, zero_mul,
      zero_mul, sub_zero, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · have ha : (a : ZMod q) = s*b := by
      unfold a b
      push_cast
      linear_combination he.2.1
    push_cast
    rw [ha, mul_pow, hs, ZMod.natCast_self]
    ring
  · have ha : (a : ZMod p) = t*c := by
      unfold a c
      push_cast
      linear_combination he.2.2
    push_cast
    rw [ha, mul_pow, ht, ZMod.natCast_self]
    ring

private lemma odd_not_twice_square {p q : ℕ} (h : Pair p q) {x y : ℕ} (hy : 0 < y) :
    p * x^2 ≠ 2 * q * y^2 := by
  intro he
  have hp := h.pp.pos
  have hq := h.qp.pos
  have hx : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
    exact (by positivity : 0 < 2*q*y^2).ne he
  have ep : ¬ 2 ∣ p := by rw [Nat.dvd_iff_mod_eq_zero]; have := h.p8; omega
  have eq : ¬ 2 ∣ q := by rw [Nat.dvd_iff_mod_eq_zero]; have := h.q8; omega
  have hf := congrArg (fun n : ℕ => n.factorization 2) he
  rw [Nat.factorization_mul hp.ne' (pow_ne_zero 2 hx),
    Nat.factorization_mul (by positivity : 2*q ≠ 0) (by positivity),
    Nat.factorization_mul (by decide : 2 ≠ 0) hq.ne', Nat.factorization_pow,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd ep,
    Nat.factorization_eq_zero_of_not_dvd eq, Nat.Prime.factorization_self Nat.prime_two,
    smul_eq_mul, smul_eq_mul] at hf
  omega

private lemma strict_bounds {p q : ℕ} (h : Pair p q) {b c : ℤ}
    (hb : b^2 ≤ 2*(q : ℤ)) (hc : c^2 ≤ (p : ℤ)) :
    b^2 < 2*(q : ℤ) ∧ c^2 < (p : ℤ) := by
  have hq := h.q8
  constructor
  · refine lt_of_le_of_ne hb fun he => ?_
    have hmod : b^2 % 4 = 0 ∨ b^2 % 4 = 1 := by
      rw [sq, Int.mul_emod]
      have hr : 0 ≤ b % 4 := by omega
      have hl : b % 4 ≤ 3 := by omega
      interval_cases b % 4 <;> norm_num
    omega
  · refine lt_of_le_of_ne hc fun he => ?_
    have hs : IsSquare (p : ℤ) := ⟨c, by rw [← sq, he]⟩
    exact (Nat.prime_iff_prime_int.mp h.pp).irreducible.not_isSquare hs

private lemma small_repr_int {p q : ℕ} (h : Pair p q) :
    ∃ a b m : ℤ, m ≠ 0 ∧ m^2 ≤ (2*(p : ℤ))^2 ∧ a^2 + p*b^2 = 2*q*m^2 := by
  obtain ⟨a,b,c, hn, ha, hb, hc, hd⟩ := collision h
  obtain ⟨hb', hc'⟩ := strict_bounds h hb hc
  have hp : (0 : ℤ) < p := by exact_mod_cast h.pp.pos
  have hq : (0 : ℤ) < q := by exact_mod_cast h.qp.pos
  let d : ℤ := 2*(p : ℤ)*q
  have hpos : 0 < d := by unfold d; positivity
  have hlo : -d < a^2 + p*b^2 - 2*q*c^2 := by
    unfold d
    linarith only [mul_lt_mul_of_pos_left hc' hq, sq_nonneg a,
      mul_nonneg hp.le (sq_nonneg b)]
  have hhi : a^2 + p*b^2 - 2*q*c^2 < 2*d := by
    unfold d
    linarith only [ha, mul_lt_mul_of_pos_left hb' hp, mul_nonneg hq.le (sq_nonneg c)]
  obtain ⟨k, hk⟩ := hd
  change _ = d*k at hk
  have hk1 : -1 < k := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith only [hlo, hk]
  have hk2 : k < 2 := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith only [hhi, hk]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · refine ⟨a,b,c, ?_, by nlinarith, by linarith only [hk]⟩
    intro hz
    rw [hz] at hk
    have ha0 : a = 0 := sq_eq_zero_iff.mp (by
      linarith only [hk, sq_nonneg a, mul_nonneg hp.le (sq_nonneg b)])
    have hb0 : b = 0 := sq_eq_zero_iff.mp (by
      apply (mul_eq_zero.mp (show (p : ℤ)*b^2 = 0 by rw [ha0] at hk; linarith only [hk])).resolve_left hp.ne')
    exact hn.elim (fun h' => h' ha0) (fun h' => h'.elim (fun h'' => h'' hb0) (fun h'' => h'' hz))
  · refine ⟨a*c + p*b, b*c-a, c^2+p, by positivity, ?_, ?_⟩
    · exact pow_le_pow_left₀ (by positivity) (by linarith) _
    · unfold d at hk
      linear_combination (c^2+(p : ℤ)) * hk

theorem small_repr {p q : ℕ} (h : Pair p q) :
    ∃ a b m : ℕ, 0 < a ∧ 0 < m ∧ m ≤ 2*p ∧ a^2 + p*b^2 = 2*q*m^2 := by
  obtain ⟨a,b,m, hm, hle, he⟩ := small_repr_int h
  have hpos := Int.natAbs_pos.mpr hm
  have hn : a.natAbs^2 + p*b.natAbs^2 = 2*q*m.natAbs^2 := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [sq_abs, sq_abs, sq_abs]
    exact he
  refine ⟨a.natAbs, b.natAbs, m.natAbs, Nat.pos_of_ne_zero ?_, hpos, ?_, hn⟩
  · intro hz
    simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_add] at hn
    exact odd_not_twice_square h hpos hn
  · have hle' : (m.natAbs : ℤ)^2 ≤ (2*(p : ℤ))^2 := by rw [Int.natCast_natAbs, sq_abs]; exact hle
    have : m.natAbs^2 ≤ (2*p)^2 := by exact_mod_cast hle'
    exact le_of_not_gt fun hgt => (not_lt_of_ge this) (Nat.pow_lt_pow_left hgt (by decide))

theorem slope_of_repr {p q a b m : ℕ} (h : Joint p q) (hp : 0 < p)
    (ha : 0 < a) (hm : 0 < m) (he : a^2 + p*b^2 = 2*q*m^2) :
    Slopes (p : ℚ) ((b : ℚ) / a) := by
  obtain ⟨t,z,y,hy,ht,ht'⟩ := h
  have he' : (a : ℚ)^2 + p*(b : ℚ)^2 = 2*q*(m : ℚ)^2 := by exact_mod_cast he
  refine ⟨by positivity, t, z, (a : ℚ)*y/m, by positivity, ht, ?_⟩
  rw [ht']
  field_simp
  linear_combination - he'

end RowProof
end HqqTwin
end

section
noncomputable section
namespace HqqTwin.RowProof

open Finset Filter
open scoped Topology

/-- A common progression suffices for all the auxiliary primes. -/
private lemma progression {p : ℕ} (hp : p.Prime) (hl : 25 < p) (hm : p % 8 = 5) :
    ∃ r : ℕ, r.Coprime (8*p) ∧ ∀ q : ℕ, q.Prime → 25 < q →
      q ≡ r [MOD 8*p] → Pair p q := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : Nat.Coprime 8 p := (Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm
  obtain ⟨r, hr8, hrp⟩ := Nat.chineseRemainder hc 3 2
  refine ⟨r, Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr8,
        ZMod.isUnit_iff_coprime]
    decide
  · rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hrp,
        ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm
  · intro q hq h25 he
    have he8 := (he.of_dvd (dvd_mul_right 8 p)).trans hr8
    have hep := (he.of_dvd (dvd_mul_left p 8)).trans hrp
    refine ⟨hp,hq,hl,h25,hm, he8, ?_⟩
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hep, Nat.cast_ofNat,
      ZMod.exists_sq_eq_two_iff (by omega)]
    omega

private def primesUpTo (d r x : ℕ) : Finset ℕ :=
  (Ioc 0 x).filter fun q => q.Prime ∧ q ≡ r [MOD d]

private lemma prime_interval_count {d r : ℕ} [NeZero d] (hr : r.Coprime d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c * (x : ℝ)^2 ≤
        ((primesUpTo d r (4*x^2) \ primesUpTo d r (x^2)).card : ℝ) * Real.log (4*x^2) := by
  let c : ℝ := (d.totient : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast d.totient.pos_of_neZero)
  have ht := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbounds : ∀ᶠ n : ℕ in atTop,
      (c/2)*(n : ℝ) ≤ ∑ q ∈ primesUpTo d r n, Real.log q ∧
      (∑ q ∈ primesUpTo d r n, Real.log q) ≤ (3*c/2)*(n : ℝ) := by
    filter_upwards [ht.eventually (Ioo_mem_nhds (show c/2 < c by linarith)
      (show c < 3*c/2 by linarith)), eventually_gt_atTop 0] with n hn hn0
    simp only [Function.comp_apply, Nat.floor_natCast] at hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    exact ⟨((lt_div_iff₀ hn').mp hn.1).le, ((div_lt_iff₀ hn').mp hn.2).le⟩
  obtain ⟨m, hm⟩ := eventually_atTop.1 hbounds
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (m+1)] with x hx
  have hxm : m ≤ x^2 := by nlinarith
  have hlarge := (hm (4*x^2) (by omega)).1
  have hsmall := (hm (x^2) hxm).2
  have hsub : primesUpTo d r (x^2) ⊆ primesUpTo d r (4*x^2) := by
    exact filter_subset_filter _ (Ioc_subset_Ioc le_rfl (by omega))
  let Q := primesUpTo d r (4*x^2) \ primesUpTo d r (x^2)
  have hs : (∑ q ∈ Q, Real.log q) +
      (∑ q ∈ primesUpTo d r (x^2), Real.log q) =
      ∑ q ∈ primesUpTo d r (4*x^2), Real.log q := sum_sdiff hsub
  push_cast at hlarge hsmall
  calc
    _ ≤ ∑ q ∈ Q, Real.log q := by linarith only [hs, hlarge, hsmall]
    _ ≤ ∑ _q ∈ Q, Real.log (4*(x : ℝ)^2) := by
      apply sum_le_sum
      intro q hq
      have hmem := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hq).1).1
      exact Real.log_le_log (by exact_mod_cast hmem.1) (by exact_mod_cast hmem.2)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The full rows are indexed by a, and a row may use any multiplier m ≤ 2p. -/
def size (p x : ℕ) := 6*p*x+1

def Entry (p x a b : ℕ) : Prop :=
  ∃ q m : ℕ, Pair p q ∧ x^2 < q ∧ 0 < m ∧ m ≤ 2*p ∧ a^2 + p*b^2 = 2*q*m^2

open Classical in
def row (p x a : ℕ) : Finset ℕ :=
  (range (size p x)).filter fun b => 0 < a ∧ Entry p x a b

lemma mem_row {p x a b : ℕ} :
    b ∈ row p x a ↔ b < size p x ∧ 0 < a ∧ Entry p x a b := by
  simp only [row, mem_filter, mem_range]

private lemma repr_bound {p x a b q m : ℕ} (hp : 0 < p) (hq : q ≤ 4*x^2)
    (hm : m ≤ 2*p) (he : a^2 + p*b^2 = 2*q*m^2) :
    a < size p x ∧ b < size p x := by
  have hle : 2*q*m^2 ≤ 2*(4*x^2)*(2*p)^2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) (Nat.pow_le_pow_left hm 2)
  have hb : b^2 ≤ p*b^2 := Nat.le_mul_of_pos_left _ hp
  have hsum : a^2 + p*b^2 ≤ (6*p*x)^2 := by
    rw [he]
    exact hle.trans (by nlinarith only [Nat.zero_le (p^2*x^2)])
  unfold size
  constructor <;> apply Nat.lt_succ_of_le <;> by_contra! h <;>
    have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0) <;> omega

private lemma many_entries {p x : ℕ} (hp : p.Prime) (Q : Finset ℕ)
    (hq : ∀ q ∈ Q, Pair p q ∧ x^2 < q ∧ q ≤ 4*x^2) :
    Q.card ≤ (2*p+1) * ∑ a ∈ range (size p x), (row p x a).card := by
  let R := (range (size p x)).sigma (row p x)
  let f := fun z : ℕ × (Σ _ : ℕ, ℕ) => (z.2.1^2 + p*z.2.2^2) / (2*z.1^2)
  have hs : Set.SurjOn f (↑(range (2*p+1) ×ˢ R)) (↑Q) := by
    intro q hmem
    obtain ⟨hh,hl,hu⟩ := hq q hmem
    obtain ⟨a,b,m,ha,hm,hm',he⟩ := small_repr hh
    obtain ⟨ha',hb'⟩ := repr_bound hp.pos hu hm' he
    refine ⟨(m,⟨a,b⟩), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega), mem_sigma.mpr
        ⟨mem_range.mpr ha', mem_row.mpr ⟨hb',ha,q,m,hh,hl,hm,hm',he⟩⟩⟩
    · change (a^2+p*b^2)/(2*m^2) = q
      rw [he, show 2*q*m^2 = q*(2*m^2) by ring, Nat.mul_div_cancel _ (by positivity)]
  simpa only [R, card_product, card_sigma, card_range] using card_le_card_of_surjOn f hs

/-- PNT in one fixed progression gives a first moment on every sufficiently large box. -/
theorem row_lower {p : ℕ} (hp : p.Prime) (hl : 25 < p) (hm : p % 8 = 5) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c * (x : ℝ)^2 ≤
        (∑ a ∈ range (size p x), ((row p x a).card : ℝ)) * Real.log (4*x^2) := by
  obtain ⟨r,hr,hpair⟩ := progression hp hl hm
  let : NeZero (8*p) := ⟨by positivity⟩
  obtain ⟨c,hc,hfreq⟩ := prime_interval_count hr
  refine ⟨c/(2*p+1), by positivity, ?_⟩
  filter_upwards [hfreq, eventually_ge_atTop 6] with x hx hx6
  let Q := primesUpTo (8*p) r (4*x^2) \ primesUpTo (8*p) r (x^2)
  have hcnt : Q.card ≤ (2*p+1) * ∑ a ∈ range (size p x), (row p x a).card := by
    apply many_entries hp Q
    intro q hq
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hq
    obtain ⟨hi,hprime,hmod⟩ := mem_filter.mp hu
    have hlo : x^2 < q := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos,h⟩,hprime,hmod⟩)
    exact ⟨hpair q hprime (by nlinarith) hmod, hlo, (mem_Ioc.mp hi).2⟩
  have hc' := (Nat.cast_le (α := ℝ)).mpr hcnt
  push_cast at hc'
  have hlog : 0 ≤ Real.log (4*(x : ℝ)^2) := by
    have : (6 : ℝ) ≤ x := by exact_mod_cast hx6
    exact Real.log_nonneg (by nlinarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact hx.trans ((mul_le_mul_of_nonneg_right hc' hlog).trans_eq (by ring))

end HqqTwin.RowProof
end
end
