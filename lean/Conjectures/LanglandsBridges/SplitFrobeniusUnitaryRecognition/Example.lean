import Mathlib

noncomputable section
open scoped Classical
open Polynomial

namespace SFR
namespace CubicExample

private theorem conjugate {F L : Type} [Field F] [Field L] [Algebra F L] [Normal F L]
    {p : F[X]} (hi : Irreducible p) (hm : p.Monic) {a b : L}
    (ha : aeval a p = 0) (hb : aeval b p = 0) : ∃ g : L ≃ₐ[F] L, g a = b := by
  apply minpoly.exists_algEquiv_of_root' (show IsAlgebraic F a from ⟨p, hm.ne_zero, ha⟩)
  rwa [← minpoly.eq_of_irreducible_of_monic hi ha hm]

private theorem sum_zero {L : Type} [Field L] {z : L} (hz : z ^ 3 = 1) (hne : z ≠ 1) :
    z ^ 2 + (z + 1) = 0 := by
  apply (mul_eq_zero.mp (show (z - 1) * (z ^ 2 + (z + 1)) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hne)
  linear_combination hz

private theorem not_fix {L : Type} [Field L] {z : L} (hz : IsPrimitiveRoot z 3) :
    z ^ 2 ≠ z := by
  intro h
  have : 2 = 1 := hz.pow_inj (by decide) (by decide) (h.trans (pow_one _).symm)
  contradiction

private theorem act_root {F L : Type} [Field F] [Field L] [Algebra F L] {z : L}
    (hz : IsPrimitiveRoot z 3) (g : L ≃ₐ[F] L) : g z = z ∨ g z = z ^ 2 := by
  obtain ⟨i, hi, e⟩ := hz.eq_pow_of_pow_eq_one (show g z ^ 3 = 1 by
    rw [← map_pow, hz.pow_eq_one, map_one])
  interval_cases i
  · simp only [pow_zero] at e
    exact False.elim (hz.ne_one (by decide) (g.injective (e.symm.trans (map_one g).symm)))
  · exact Or.inl (by simpa using e.symm)
  · exact Or.inr e.symm

private theorem motion {F L : Type} [Field F] [Field L] [Algebra F L] {z x : L} {t : F}
    (hz : IsPrimitiveRoot z 3) (hx : x ^ 3 = algebraMap F L t) (hx0 : x ≠ 0)
    (g : L ≃ₐ[F] L) : ∃ i : ℕ, g x = z ^ i * x := by
  have h : (g x / x) ^ 3 = 1 := by
    rw [div_pow, ← map_pow, hx, g.commutes, ← hx, div_self (pow_ne_zero _ hx0)]
  obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one h
  exact ⟨i, (eq_div_iff hx0 |>.mp hi).symm⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev Base := RatFunc (ZMod 5)
private abbrev Ext := AlgebraicClosure Base

-- A root algebraic over the constant field in a rational function field is constant.
private theorem quad_irred : Irreducible (X ^ 2 + (X + 1) : Base[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (X + 1 : Base[X]).natDegree = 1 := by
      simp
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [h, natDegree_X_pow]; decide),
      natDegree_X_pow]
    decide
  intro b hb
  have he : b ^ 2 + (b + 1) = 0 := by simpa [IsRoot] using hb
  have halg : IsAlgebraic (ZMod 5) b := by
    refine ⟨X ^ 2 + (X + 1), ?_, by simpa using he⟩
    exact (monic_X_pow_add (by
      have h : (X + 1 : (ZMod 5)[X]).degree = 1 := by
        simpa using (degree_X_add_C (1 : ZMod 5))
      rw [h]; norm_num)).ne_zero
  have hc : ∃ c, b = RatFunc.C c := by
    by_contra hn
    exact b.transcendental_of_ne_C hn halg
  obtain ⟨c, rfl⟩ := hc
  have h : c ^ 2 + (c + 1) = 0 := by
    apply (RatFunc.C : ZMod 5 →+* Base).injective
    simpa using he
  exact (show ∀ c : ZMod 5, c ^ 2 + (c + 1) ≠ 0 by decide) c h

private theorem cube_irred : Irreducible (X ^ 3 - C (RatFunc.X : Base)) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro b hb
  have bn : b ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using hb.symm)
  have e := congrArg RatFunc.intDegree hb
  rw [pow_succ, pow_two, RatFunc.intDegree_mul (mul_ne_zero bn bn) bn,
    RatFunc.intDegree_mul bn bn, RatFunc.intDegree_X] at e
  omega

private theorem generators :
    ∃ (z x : Ext) (s h : Ext ≃ₐ[Base] Ext),
      IsPrimitiveRoot z 3 ∧ x ≠ 0 ∧ x ^ 3 = algebraMap Base Ext (RatFunc.X : Base) ∧
      s z = z ^ 2 ∧ s x = x ∧ h z = z ∧ h x = z * x := by
  let : NeZero ((3 : ℕ) : Ext) := ⟨by
    exact fun e => (by decide : ¬ 5 ∣ 3) ((CharP.cast_eq_zero_iff Ext 5 3).mp e)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ext 3
  have h1 := sum_zero hz.pow_eq_one (hz.ne_one (by decide))
  have h2 : (z ^ 2) ^ 2 + (z ^ 2 + 1) = 0 := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hz.pow_eq_one]
    linear_combination h1
  have hm : (X ^ 2 + (X + 1) : Base[X]).Monic := by
    apply monic_X_pow_add
    have h : (X + 1 : Base[X]).degree = 1 := by simpa using (degree_X_add_C (1 : Base))
    rw [h]; norm_num
  obtain ⟨s, hs⟩ := conjugate quad_irred hm (a := z) (b := z ^ 2)
    (by simpa using h1) (by simpa using h2)
  let t := algebraMap Base Ext (RatFunc.X : Base)
  have ht : t ≠ 0 := by
    intro e
    exact RatFunc.X_ne_zero ((algebraMap Base Ext).injective (e.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t (show 0 < 3 by decide)
  have hy0 : y ≠ 0 := fun h => ht (by rw [← hy, h]; simp)
  obtain ⟨i, hi⟩ := motion hz hy hy0 s
  -- For s(y) = r y and s(r) = r², the cube root r² y is fixed by s.
  let x := (z ^ i) ^ 2 * y
  have hp : (z ^ i) ^ 3 = 1 := by rw [← pow_mul, mul_comm i, pow_mul, hz.pow_eq_one, one_pow]
  have hx : x ^ 3 = t := by
    dsimp only [x]
    rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hp, one_pow, one_mul, hy]
  have hx0 : x ≠ 0 := fun h => ht (by rw [← hx, h]; simp)
  have hsx : s x = x := by
    dsimp only [x]
    rw [map_mul, map_pow, map_pow, hs, hi, ← pow_mul z 2 i, mul_comm 2 i, pow_mul z i 2,
      ← mul_assoc, ← pow_mul, ← pow_succ, show 2 * 2 + 1 = 3 + 2 from rfl, pow_add, hp, one_mul]
  obtain ⟨u, hu⟩ := conjugate cube_irred (monic_X_pow_sub_C _ (by decide))
    (a := x) (b := z * x) (by simp [hx, t]) (by simp [mul_pow, hz.pow_eq_one, hx, t])
  refine ⟨z, x, s, ?_⟩
  -- Composing on the right with s changes the action on z and preserves the image of x.
  rcases act_root hz u with e | e
  · exact ⟨u, hz, hx0, hx, hs, hsx, e, hu⟩
  · refine ⟨u * s, hz, hx0, hx, hs, hsx, ?_, ?_⟩
    · rw [AlgEquiv.mul_apply, hs, map_pow, e, ← pow_mul,
        show 2 * 2 = 3 + 1 from rfl, pow_succ, hz.pow_eq_one, one_mul]
    · rw [AlgEquiv.mul_apply, hsx, hu]

-- Relations among the powers depend only on exponents modulo three.
private theorem transfer {k L : Type} [Field k] [Field L] {z : L} {w : k}
    (hz : IsPrimitiveRoot z 3) (hw : IsPrimitiveRoot w 3) {i j : ℕ}
    (h : z ^ i = z ^ j) : w ^ i = w ^ j := by
  rw [(hz.isOfFinOrder (by decide)).pow_inj_mod, ← hz.eq_orderOf] at h
  rwa [(hw.isOfFinOrder (by decide)).pow_inj_mod, ← hw.eq_orderOf]

private theorem center {k G : Type} [Field k] (s : G) (act : G → k → k)
    (ha : ∀ a, act s a = a⁻¹) (R : G → k) (hs : R s = 1) :
    Set.Finite {a : k | a ≠ 0 ∧ ∀ g, a * R g = R g * act g a} := by
  refine ((Set.finite_singleton (-1 : k)).insert 1).subset ?_
  rintro a ⟨ha0, h⟩
  have he := h s
  rw [hs, ha, one_mul, mul_one] at he
  have e : a ^ 2 = 1 := by
    rw [pow_two]
    conv_lhs => rhs; rw [he]
    exact mul_inv_cancel₀ ha0
  exact sq_eq_one_iff.mp e

private theorem square_inv {k : Type} [Field k] {w : k} (h : w ^ 3 = 1) : w ^ 2 = w⁻¹ := by
  have hw : w ≠ 0 := fun e => by simp [e] at h
  apply mul_right_cancel₀ hw
  rw [← pow_succ, h, inv_mul_cancel₀ hw]

private theorem cocycle {F L k : Type} [Field F] [Field L] [Algebra F L] [Field k]
    {z x : L} {w : k} (hz : IsPrimitiveRoot z 3) (hw : IsPrimitiveRoot w 3)
    (hx0 : x ≠ 0) (i : (L ≃ₐ[F] L) → ℕ) (hi : ∀ g : L ≃ₐ[F] L, g x = z ^ i g * x)
    (g j : L ≃ₐ[F] L) :
    w ^ i (g * j) = w ^ i g * (if g z = z then w ^ i j else (w ^ i j)⁻¹) := by
  have e : z ^ i (g * j) = z ^ i g * (g z) ^ i j := by
    apply mul_right_cancel₀ hx0
    rw [← hi, AlgEquiv.mul_apply, hi j, map_mul, map_pow, hi g]
    ac_rfl
  rcases act_root hz g with h | h
  · rw [h, ← pow_add] at e
    rw [ite_eq_left h, ← pow_add]
    exact transfer hz hw e
  · have hne : g z ≠ z := h.trans_ne (not_fix hz)
    rw [h, ← pow_mul, ← pow_add] at e
    rw [ite_eq_right hne, ← inv_pow, ← square_inv hw.pow_eq_one, ← pow_mul, ← pow_add]
    exact transfer hz hw e

end CubicExample

open CubicExample in
theorem examplePart (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    (letI : Fact (Nat.Prime 5) := ⟨by decide⟩
     let F := RatFunc (ZMod 5)
     let L := AlgebraicClosure F
     let G := L ≃ₐ[F] L
     ∃ (ζ x : L) (s h : G) (P Q : G → k),
       ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧ x ≠ 0 ∧
       x ^ 3 = algebraMap F L (RatFunc.X : F) ∧
       s ζ = ζ ^ 2 ∧ s x = x ∧ h ζ = ζ ∧ h x = ζ * x ∧
       let act : G → k → k := fun g a => if g ζ = ζ then a else a⁻¹
       let good : (G → k) → Prop := fun R =>
         (∀ g, R g ^ 3 = 1 ∧ (g x = x → R g = 1)) ∧
         (∀ g j, R (g * j) = R g * act g (R j)) ∧
         Set.Finite {a : k | a ≠ 0 ∧ ∀ g, a * R g = R g * act g a}
       good P ∧ good Q ∧ P h ≠ Q h ∧
       (¬ ∃ a : k, a ≠ 0 ∧ ∀ g, a * P g = Q g * act g a) ∧
       ∀ g : G, g ζ = ζ →
         P g = Q (s * g * s⁻¹) ∧ Q g = P (s * g * s⁻¹)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro F L G
  obtain ⟨z, x, s, h, hz, hx0, hx, hsz, hsx, hhz, hhx⟩ := generators
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 3
  -- Encode g(x)/x = z^i in the coefficient field by the corresponding power of w.
  choose i hi using motion hz hx hx0
  let P : G → k := fun g => w ^ i g
  let Q : G → k := fun g => (P g)⁻¹
  refine ⟨z, x, s, h, P, Q, hz.pow_eq_one, hz.ne_one (by decide), hx0, hx,
    hsz, hsx, hhz, hhx, ?_⟩
  intro act good
  have hP3 (g : G) : P g ^ 3 = 1 := by
    dsimp only [P]
    rw [← pow_mul, mul_comm (i g), pow_mul, hw.pow_eq_one, one_pow]
  have hP1 (g : G) (fix : g x = x) : P g = 1 := by
    have e : z ^ i g = z ^ 0 := by
      apply mul_right_cancel₀ hx0
      rw [← hi, fix, pow_zero, one_mul]
    simpa only [pow_zero] using transfer hz hw e
  have ha (a : k) : act s a = a⁻¹ := ite_eq_right (hsz.trans_ne (not_fix hz))
  have hPmul (g j : G) : P (g * j) = P g * act g (P j) := cocycle hz hw hx0 i hi g j
  have hPh : P h = w := by
    have e : z ^ i h = z ^ 1 := by
      apply mul_right_cancel₀ hx0
      rw [← hi, hhx, pow_one]
    simpa only [pow_one] using transfer hz hw e
  have hne : P h ≠ Q h := by
    dsimp only [Q]
    rw [hPh, ← square_inv hw.pow_eq_one]
    exact (not_fix hw).symm
  refine ⟨⟨fun g => ⟨hP3 g, hP1 g⟩, hPmul, center s act ha P (hP1 s hsx)⟩,
    ⟨?_, ?_, center s act ha Q (by simp [Q, hP1 s hsx])⟩, hne, ?_, ?_⟩
  · intro g
    exact ⟨by simp [Q, inv_pow, hP3], fun e => by simp [Q, hP1 g e]⟩
  · intro g j
    dsimp only [Q]
    rw [hPmul, mul_inv]
    dsimp only [act]
    split <;> rfl
  · rintro ⟨a, ha0, e⟩
    have he := e h
    have hh : act h a = a := ite_eq_left hhz
    rw [hh, mul_comm (Q h)] at he
    exact hne (mul_left_cancel₀ ha0 he)
  · intro g _
    have hsi : (s⁻¹) x = x := by
      change s.symm x = x
      exact (s.symm_apply_eq.mpr hsx.symm)
    have einv : P (s * g * s⁻¹) = (P g)⁻¹ := by
      rw [hPmul, hP1 _ hsi]
      have hact : act (s * g) 1 = 1 := by simp [act]
      rw [hact, mul_one, hPmul, hP1 _ hsx, one_mul, ha]
    simp [Q, einv]

end SFR
