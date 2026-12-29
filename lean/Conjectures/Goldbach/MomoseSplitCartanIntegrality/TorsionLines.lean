import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M032
import Conjectures.CenterManuscripts.PlaneMazurBound.Coordinates

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.TorsionLines in the Goldbach archive (Apache-2.0).

section StableLine

/-!
A generator is marked only up to a unit modulo its order. The character records
that ambiguity and does not require a choice of a rational generator.
-/

open WeierstrassCurve.Affine
open scoped Classical

namespace MazurLine

abbrev L := AlgebraicClosure ℚ
abbrev G := L ≃ₐ[ℚ] L
abbrev Geom (E : WeierstrassCurve ℚ) := (E.toAffine.baseChange L).Point

variable {E : WeierstrassCurve ℚ}

noncomputable def act (E : WeierstrassCurve ℚ) (σ : G) : Geom E →+ Geom E :=
  Point.map (W' := E.toAffine) σ.toAlgHom

theorem act_one (Q : Geom E) : act E 1 Q = Q := by
  cases Q <;> rfl

theorem act_mul (σ τ : G) (Q : Geom E) :
    act E (σ * τ) Q = act E σ (act E τ Q) := by
  cases Q <;> rfl

def Stable (E : WeierstrassCurve ℚ) (Q : Geom E) : Prop :=
  ∀ σ : G, ∃ k : ℕ, act E σ Q = k • Q

noncomputable def lift (E : WeierstrassCurve ℚ) : E.toAffine.Point →+ Geom E :=
  Point.map (W' := E.toAffine) (Algebra.ofId ℚ L)

theorem lift_order (P : E.toAffine.Point) : addOrderOf (lift E P) = addOrderOf P :=
  addOrderOf_injective _ (Point.map_injective (W' := E.toAffine) (Algebra.ofId ℚ L)) P

theorem lift_fixed (P : E.toAffine.Point) (σ : G) :
    act E σ (lift E P) = lift E P :=
  Point.map_baseChange (W' := E.toAffine) σ.toAlgHom P

theorem lift_stable (P : E.toAffine.Point) : Stable E (lift E P) :=
  fun σ => ⟨1, (lift_fixed P σ).trans (one_smul ℕ _).symm⟩

theorem stable_iff_character (Q : Geom E) (hQ : 0 < addOrderOf Q) :
    Stable E Q ↔ ∃ χ : G →* (ZMod (addOrderOf Q))ˣ,
      ∀ σ : G, act E σ Q = (χ σ).val.val • Q := by
  have : NeZero (addOrderOf Q) := ⟨hQ.ne'⟩
  constructor
  · intro h
    choose k hk using h
    let f : G →* ZMod (addOrderOf Q) :=
      { toFun := fun σ => (k σ : ZMod (addOrderOf Q))
        map_one' := by
          rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, ← nsmul_eq_nsmul_iff_modEq,
            ← hk, act_one, one_smul]
        map_mul' := by
          intro σ τ
          rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, ← nsmul_eq_nsmul_iff_modEq,
            ← hk, act_mul, hk τ, map_nsmul, hk σ, Nat.mul_comm, mul_smul] }
    refine ⟨f.toHomUnits, fun σ => ?_⟩
    change act E σ Q = (k σ : ZMod (addOrderOf Q)).val • Q
    rw [ZMod.val_natCast, mod_addOrderOf_nsmul, hk]
  · rintro ⟨χ, hχ⟩ σ
    exact ⟨_, hχ σ⟩

theorem character_unique (Q : Geom E) (hQ : 0 < addOrderOf Q)
    (χ ψ : G →* (ZMod (addOrderOf Q))ˣ)
    (hχ : ∀ σ : G, act E σ Q = (χ σ).val.val • Q)
    (hψ : ∀ σ : G, act E σ Q = (ψ σ).val.val • Q) : χ = ψ := by
  have : NeZero (addOrderOf Q) := ⟨hQ.ne'⟩
  ext σ
  have h := (hχ σ).symm.trans (hψ σ)
  rw [nsmul_eq_nsmul_iff_modEq, ← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  exact h

theorem fixed_scalar {x : L} (h : ∀ σ : G, σ x = x) :
    ∃ b : ℚ, algebraMap ℚ L b = x := by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_bot]
  exact fun σ => h σ

theorem fixed_iff_lift (Q : Geom E) :
    (∀ σ : G, act E σ Q = Q) ↔ ∃ P : E.toAffine.Point, lift E P = Q := by
  constructor
  · intro h
    cases Q with
    | zero => exact ⟨0, map_zero _⟩
    | some x y hp =>
      have hxy (σ : G) : σ x = x ∧ σ y = y := Point.some.inj (h σ)
      obtain ⟨a, rfl⟩ := fixed_scalar (fun σ => (hxy σ).1)
      obtain ⟨b, rfl⟩ := fixed_scalar (fun σ => (hxy σ).2)
      have hh : E.toAffine.Nonsingular a b :=
        (E.toAffine.baseChange_nonsingular (Algebra.ofId ℚ L).injective a b).mp hp
      exact ⟨.some a b hh, rfl⟩
  · rintro ⟨P, rfl⟩ σ
    exact lift_fixed P σ

end MazurLine

end StableLine

section TraceCycle

/-!
A trace over a cyclic subgroup is independent of the choice of
generator. A pair of dual maps of odd degree preserves a frame of
nonzero two-torsion points.
-/

open scoped Classical
noncomputable section
namespace MazurQuotient

variable {M N K : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup K]
    {P Q : M} {m : ℕ}

def cycle (m : ℕ) (P : M) (f : M → K) (A : M) : K :=
  ∑ i : Fin m, f (A + i.val • P)

theorem cycle_eq_subgroup (h : addOrderOf P = m)
    (hpos : 0 < m) [Fintype (AddSubgroup.zmultiples P)] (f : M → K) (A : M) :
    cycle m P f A = ∑ z : AddSubgroup.zmultiples P, f (A+z.val) := by
  subst m
  let e := finEquivZMultiples (addOrderOf_pos_iff.mp hpos)
  exact Equiv.sum_comp e (fun z : AddSubgroup.zmultiples P => f (A+z.val))

theorem cycle_eq (hp : addOrderOf P = m) (hq : addOrderOf Q = m) (hm : 0 < m)
    (h : Q ∈ AddSubgroup.zmultiples P) (f : M → K) (A : M) :
    cycle m Q f A = cycle m P f A := by
  have fp : Finite (AddSubgroup.zmultiples P) :=
    (addOrderOf_pos_iff.mp (hp.symm ▸ hm)).finite_zmultiples
  have e : AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P := by
    apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr h)
    rw [Nat.card_zmultiples,Nat.card_zmultiples,hp,hq]
  let := Fintype.ofFinite (AddSubgroup.zmultiples P)
  have fq : Finite (AddSubgroup.zmultiples Q) := e.symm ▸ fp
  let := Fintype.ofFinite (AddSubgroup.zmultiples Q)
  rw [cycle_eq_subgroup hq hm,cycle_eq_subgroup hp hm]
  exact Equiv.sum_comp (Set.equivOfEq (congrArg SetLike.coe e))
    (fun z : AddSubgroup.zmultiples P => f (A+z.val))

structure Frame (A B C : M) : Prop where
  a : A ≠ 0
  b : B ≠ 0
  c : C ≠ 0
  ha : 2 • A = 0
  hb : 2 • B = 0
  hc : 2 • C = 0
  ab : A ≠ B
  ac : A ≠ C
  bc : B ≠ C

namespace Frame

variable {A B C : M} (h : Frame A B C)
include h

theorem map (f : M →+ N) (hi : Function.Injective f) : Frame (f A) (f B) (f C) where
  a := (map_ne_zero_iff f hi).mpr h.a
  b := (map_ne_zero_iff f hi).mpr h.b
  c := (map_ne_zero_iff f hi).mpr h.c
  ha := by rw [←map_nsmul,h.ha,map_zero]
  hb := by rw [←map_nsmul,h.hb,map_zero]
  hc := by rw [←map_nsmul,h.hc,map_zero]
  ab := hi.ne h.ab
  ac := hi.ne h.ac
  bc := hi.ne h.bc

theorem map_odd (f : M →+ N) (g : N →+ M) (hgf : ∀ x, g (f x) = m • x)
    (hm : Odd m) : Frame (f A) (f B) (f C) := by
  have ret (x : M) (hx : 2 • x = 0) : g (f x) = x := by
    obtain ⟨k,hk⟩ := hm
    rw [hgf,hk,add_smul,mul_comm 2,mul_smul,hx,smul_zero,one_smul,zero_add]
  have ra := ret _ h.ha
  have rb := ret _ h.hb
  have rc := ret _ h.hc
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro he
    exact h.a (by rw [←ra,he,map_zero])
  · intro he
    exact h.b (by rw [←rb,he,map_zero])
  · intro he
    exact h.c (by rw [←rc,he,map_zero])
  · rw [←map_nsmul,h.ha,map_zero]
  · rw [←map_nsmul,h.hb,map_zero]
  · rw [←map_nsmul,h.hc,map_zero]
  · exact fun e => h.ab (ra.symm.trans ((congrArg g e).trans rb))
  · exact fun e => h.ac (ra.symm.trans ((congrArg g e).trans rc))
  · exact fun e => h.bc (rb.symm.trans ((congrArg g e).trans rc))

end Frame

end MazurQuotient

end
end TraceCycle

section ThreeRoots

namespace MazurQuotient

open WeierstrassCurve.Affine
open scoped Classical

variable {K : Type} [Field K]

/-- The affine abscissa, extended by zero at the point at infinity. -/
def x {E : WeierstrassCurve K} : E.toAffine.Point → K
  | .zero => 0
  | .some a _ _ => a

def triple (a b c : K) : K :=
  256 * ((a - b) ^ 2 - (a - b) * (a - c) + (a - c) ^ 2) ^ 3 /
    ((a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 2)

/-- Both numerator and denominator scale by the sixth power of the slope. -/
theorem triple_affine (a b c s r : K) (hs : s ≠ 0) :
    triple (s * a + r) (s * b + r) (s * c + r) = triple a b c := by
  have hdiff (u v : K) : s * u + r - (s * v + r) = s * (u - v) := by ring
  have hnum (u v : K) :
      256 * ((s * u) ^ 2 - s * u * (s * v) + (s * v) ^ 2) ^ 3 =
        s ^ 6 * (256 * (u ^ 2 - u * v + v ^ 2) ^ 3) := by ring
  have hden (u v w : K) :
      (s * u) ^ 2 * (s * v) ^ 2 * (s * w) ^ 2 =
        s ^ 6 * (u ^ 2 * v ^ 2 * w ^ 2) := by ring
  unfold triple
  rw [hdiff a b, hdiff a c, hdiff b c, hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 6 hs)]

lemma x_isRoot_of_two_torsion {E : WeierstrassCurve K} {P : E.toAffine.Point}
    (hP : P ≠ 0) (h2P : (2 : ℕ) • P = 0) :
    E.twoTorsionPolynomial.toPoly.IsRoot (x P) := by
  cases P with
  | zero => exact (hP rfl).elim
  | some a y h =>
    rw [two_nsmul] at h2P
    exact Point.isRoot_twoTorsionPolynomial_of_add_self h h2P

/-- A nonzero point with the same abscissa as a nonzero two-torsion point equals it. -/
lemma x_ne_of_two_torsion {E : WeierstrassCurve K} {P Q : E.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h2Q : (2 : ℕ) • Q = 0) (hPQ : P ≠ Q) :
    x P ≠ x Q := by
  rw [two_nsmul] at h2Q
  have hneg : -Q = Q := neg_eq_iff_add_eq_zero.mpr h2Q
  cases P with
  | zero => exact (hP rfl).elim
  | some a y ha =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some b z hb =>
      intro he
      change a = b at he
      rcases (Point.X_eq_iff (h₁ := ha) (h₂ := hb)).mp he with e | e
      · exact hPQ e
      · exact hPQ (e.trans hneg)

variable [CharZero K]

open Polynomial in
/-- Split off the first two roots by a divided difference, then use the third root
to identify the remaining linear factor. -/
lemma twoTorsion_factor (E : WeierstrassCurve K) {a b c : K}
    (ha : E.twoTorsionPolynomial.toPoly.IsRoot a)
    (hb : E.twoTorsionPolynomial.toPoly.IsRoot b)
    (hc : E.twoTorsionPolynomial.toPoly.IsRoot c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    E.twoTorsionPolynomial.toPoly = C (4 : K) * (X - C a) * (X - C b) * (X - C c) := by
  rw [IsRoot.def, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial] at ha hb hc
  have hq : 4 * (a ^ 2 + a * b + b ^ 2) + E.b₂ * (a + b) + 2 * E.b₄ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination ha - hb
  have hpair (t : K) :
      4 * t ^ 3 + E.b₂ * t ^ 2 + 2 * E.b₄ * t + E.b₆ =
        (t - a) * (t - b) * (4 * (t + a + b) + E.b₂) := by
    linear_combination ha + (t - a) * hq
  rw [hpair] at hc
  have hlin := (mul_eq_zero.mp hc).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm))
  apply Polynomial.funext
  intro t
  rw [WeierstrassCurve.eval_toPoly_twoTorsionPolynomial, hpair]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  linear_combination (t - a) * (t - b) * hlin

set_option maxHeartbeats 600000 in
open Polynomial in
lemma j_eq_triple_of_factor (E : WeierstrassCurve K) [E.IsElliptic] {a b c : K}
    (h : E.twoTorsionPolynomial.toPoly = C (4 : K) * (X - C a) * (X - C b) * (X - C c)) :
    E.j = triple a b c := by
  rw [Cubic.C_mul_prod_X_sub_C_eq] at h
  have h₂ : E.b₂ = 4 * -(a + b + c) := Cubic.b_of_eq h
  have h₄ : E.b₄ = 2 * (a * b + a * c + b * c) := by
    have hcoeff : 2 * E.b₄ = 4 * (a * b + a * c + b * c) := Cubic.c_of_eq h
    apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
    linear_combination hcoeff
  have h₆ : E.b₆ = 4 * -(a * b * c) := Cubic.d_of_eq h
  have h₈ : E.b₈ = 4 * (a + b + c) * (a * b * c) - (a * b + a * c + b * c) ^ 2 := by
    apply mul_left_cancel₀ (show (4 : K) ≠ 0 by norm_num)
    rw [E.b_relation, h₂, h₆, h₄]
    ring
  have hc₄ : E.c₄ = 16 * ((a - b) ^ 2 - (a - b) * (a - c) + (a - c) ^ 2) := by
    rw [WeierstrassCurve.c₄, h₂, h₄]
    ring
  have hΔ : E.Δ = 16 * ((a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 2) := by
    rw [WeierstrassCurve.Δ, h₂, h₈, h₄, h₆]
    ring
  rw [E.j_eq, inv_mul_eq_div, hc₄, hΔ, triple, mul_pow (16 : K) _ 3,
    show (16 : K) ^ 3 = 16 * 256 by norm_num, mul_assoc (16 : K) 256,
    mul_div_mul_left _ _ (show (16 : K) ≠ 0 by norm_num)]

/-- The three distinct nonzero two-torsion points determine the j-invariant. -/
theorem j_eq_triple (E : WeierstrassCurve K) [E.IsElliptic] (P Q R : E.toAffine.Point)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0)
    (h2P : (2 : ℕ) • P = 0) (h2Q : (2 : ℕ) • Q = 0) (h2R : (2 : ℕ) • R = 0)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    E.j = triple (x P) (x Q) (x R) := by
  apply j_eq_triple_of_factor E
  exact twoTorsion_factor E
    (x_isRoot_of_two_torsion hP h2P) (x_isRoot_of_two_torsion hQ h2Q)
    (x_isRoot_of_two_torsion hR h2R)
    (x_ne_of_two_torsion hP hQ h2Q hPQ) (x_ne_of_two_torsion hP hR h2R hPR)
    (x_ne_of_two_torsion hQ hR h2R hQR)

end MazurQuotient

end ThreeRoots

section TraceDescent

/-!
A formula for the quotient j using the orbit traces on the three
points of order two. Only the subgroup needs to descend. The frame
and its ordering may change under every field automorphism.
-/

open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine MazurLine
noncomputable section
namespace MazurQuotient

variable {F K M N : Type} [Field F] [Field K] [AddCommGroup M] [AddCommGroup N]

theorem map_triple (ι : F →+* K) (a b c : F) :
    ι (triple a b c) = triple (ι a) (ι b) (ι c) := by
  simp only [triple,map_ofNat,map_div₀,map_add,map_mul,map_pow,map_sub]

theorem triple_gaps {a b c d e f s : K} (hs : s ≠ 0)
    (he : a-b = s * (d-e)) (hf : a-c = s * (d-f)) :
    triple a b c = triple d e f := by
  have ha : a = s*d+(a-s*d) := by ring
  have hb : b = s*e+(a-s*d) := by linear_combination -he
  have hc : c = s*f+(a-s*d) := by linear_combination -hf
  rw [hb,hc]
  exact (congrArg (fun z => triple z (s*e+(a-s*d)) (s*f+(a-s*d))) ha).trans
    (triple_affine d e f s _ hs)

def HasTrace (m : ℕ) (P : M) (f : M →+ N) (a : M → K) (b : N → K) : Prop :=
  ∃ s : K, s ≠ 0 ∧ ∀ A B : M, f A ≠ 0 → f B ≠ 0 →
    cycle m P a A - cycle m P a B = s * (b (f A) - b (f B))

variable {W : Type} [AddCommGroup W] {m : ℕ}

theorem HasTrace.reindex {P Q : M} {f : M →+ N} {a : M → K} {b : N → K}
    (h : HasTrace m P f a b) (hp : addOrderOf P = m) (hq : addOrderOf Q = m)
    (hm : 0 < m) (hQ : Q ∈ AddSubgroup.zmultiples P) : HasTrace m Q f a b := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,hs,fun A B ha hb => by
    rw [cycle_eq hp hq hm hQ,cycle_eq hp hq hm hQ]
    exact he A B ha hb⟩

theorem HasTrace.pullback {f : M →+ N} {b : N → K} {a : M → K} {a' : W → F}
    {g : W →+ M} {P : W} (h : HasTrace m (g P) f a b) (hk : f (g P) = 0)
    (ι : F →+* K) {u v : K} (hu : u ≠ 0)
    (ha : ∀ X : W, X ≠ 0 → a (g X) = u * ι (a' X) + v) :
    HasTrace m P (f.comp g) (ι ∘ a') b := by
  obtain ⟨s,hs,he⟩ := h
  have hist (A : W) (hA : f (g A) ≠ 0) :
      cycle m (g P) a (g A) = u * cycle m P (ι ∘ a') A + m * v := by
    have heq (i : Fin m) : a (g A + i.val • g P) = u * ι (a' (A + i.val • P)) + v := by
      rw [←map_nsmul,←map_add]
      apply ha
      intro hz
      apply hA
      have hzero := congrArg (fun X => f (g X)) hz
      simpa only [map_add,map_nsmul,hk,smul_zero,add_zero,map_zero] using hzero
    simp only [cycle,heq,Function.comp_apply,Finset.sum_add_distrib,←Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine ⟨s/u,div_ne_zero hs hu,?_⟩
  intro A B hA hB
  have e := he _ _ hA hB
  rw [hist A hA,hist B hB,add_sub_add_right_eq_sub,←mul_sub] at e
  rw [div_mul_eq_mul_div,eq_div_iff hu,mul_comm _ u]
  exact e

theorem HasTrace.value [CharZero K] {E : WeierstrassCurve K} [E.IsElliptic]
    {P A B C : M} {f : M →+ E.toAffine.Point} {a : M → K}
    (h : HasTrace m P f a x) (hF : Frame (f A) (f B) (f C)) :
    triple (cycle m P a A) (cycle m P a B) (cycle m P a C) = E.j := by
  obtain ⟨s,hs,he⟩ := h
  rw [j_eq_triple E _ _ _ hF.a hF.b hF.c hF.ha hF.hb hF.hc hF.ab hF.ac hF.bc]
  exact triple_gaps hs (he A B hF.a hF.b) (he A C hF.a hF.c)

variable {E : WeierstrassCurve ℚ}

def gx (E : WeierstrassCurve ℚ) : Geom E → L := x (E := E.map (algebraMap ℚ L))

theorem gx_act (σ : G) (P : Geom E) : σ (gx E P) = gx E (act E σ P) := by
  cases P with
  | zero => exact map_zero σ
  | some => rfl

theorem act_injective (E : WeierstrassCurve ℚ) (σ : G) :
    Function.Injective (act E σ) := Point.map_injective (W' := E.toAffine) σ.toAlgHom

theorem gx_cycle {P : Geom E} (hs : Stable E P) (hp : addOrderOf P = m) (hm : 0 < m)
    (σ : G) (A : Geom E) :
    σ (cycle m P (gx E) A) = cycle m P (gx E) (act E σ A) := by
  have hq : addOrderOf (act E σ P) = m :=
    (addOrderOf_injective _ (act_injective E σ) P).trans hp
  obtain ⟨i,hi⟩ := hs σ
  have hmem : act E σ P ∈ AddSubgroup.zmultiples P :=
    hi.symm ▸ AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) i
  rw [←cycle_eq hp hq hm hmem (gx E) (act E σ A)]
  simp only [cycle,map_sum,gx_act,map_add,map_nsmul]

theorem rational_trace [CharZero K] (ι : L →ₐ[ℚ] K) {P A B C : Geom E}
    (hs : Stable E P) (hp : addOrderOf P = m) (hm : 0 < m) (hf : Frame A B C)
    (z : K) (hz : ∀ X Y Z : Geom E, Frame X Y Z →
      triple (cycle m P (ι ∘ gx E) X) (cycle m P (ι ∘ gx E) Y)
        (cycle m P (ι ∘ gx E) Z) = z) :
    ∃ a : ℚ, algebraMap ℚ K a = z := by
  let r (X Y Z : Geom E) := triple (cycle m P (gx E) X) (cycle m P (gx E) Y)
    (cycle m P (gx E) Z)
  have hr (X Y Z : Geom E) (h : Frame X Y Z) : ι (r X Y Z) = z := by
    simpa only [r,triple,cycle,Function.comp_apply,map_sum,map_ofNat,map_div₀,map_add,
      map_mul,map_pow,map_sub] using hz X Y Z h
  have fixed (σ : G) : σ (r A B C) = r A B C := by
    have he : σ (r A B C) = r (act E σ A) (act E σ B) (act E σ C) := by
      simp only [r,triple,map_ofNat,map_div₀,map_add,map_mul,map_pow,map_sub,gx_cycle hs hp hm]
    rw [he]
    exact ι.injective ((hr _ _ _ (hf.map _ (act_injective E σ))).trans (hr _ _ _ hf).symm)
  obtain ⟨a,ha⟩ := fixed_scalar fixed
  exact ⟨a,by rw [←ι.commutes,ha,hr _ _ _ hf]⟩

end MazurQuotient

end
end TraceDescent

section CyclicCover

/-!
An abstract cyclic covering with period of infinite order.
We write the covering group additively, even for the multiplicative
group of a nonarchimedean field. This avoids choosing a logarithm.
-/

namespace MazurTate

structure Cover {U G : Type*} [AddCommGroup U] [AddCommGroup G] (q : U) (π : U →+ G) : Prop where
  period : Function.Injective fun i : ℤ => i • q
  surj : Function.Surjective π
  ker : ∀ u, π u = 0 ↔ ∃ i : ℤ, i • q = u

namespace Cover
variable {U G : Type*} [AddCommGroup U] [AddCommGroup G] {q : U} {π : U →+ G}
    (c : Cover q π) {m : ℕ} {u v : U} {a : G}

include c

theorem at_period : π q = 0 := (c.ker _).mpr ⟨1,one_smul _ _⟩

theorem kills (h : m • u = q) : m • π u = 0 := by
  rw [←map_nsmul, h, c.at_period]

theorem compare (hu : m • u = q) (hv : m • v = q) {i : ℤ}
    (he : i • π u = π v) : (m : ℤ) ∣ i - 1 := by
  obtain ⟨k,hk⟩ := (c.ker (i • u-v)).mp (by rw [map_sub,map_zsmul,he,sub_self])
  refine ⟨k,?_⟩
  apply c.period
  change (i - 1) • q = ((m : ℤ) * k) • q
  rw [sub_smul,one_smul,mul_smul,natCast_zsmul,hk,smul_sub,smul_comm m i,hu,hv]

theorem normalized (hu : m • u = q) (hv : m • v = q)
    (h : π v ∈ AddSubgroup.zmultiples (π u)) : u = v := by
  obtain ⟨i,he⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  obtain ⟨k,hk⟩ := (c.ker (i • u-v)).mp (by rw [map_sub,map_zsmul,he,sub_self])
  have hki : (m : ℤ)*k = i - 1 := by
    apply c.period
    change ((m : ℤ)*k) • q = (i-1) • q
    rw [mul_smul,natCast_zsmul,hk,smul_sub,smul_comm m i,hu,hv,sub_smul,one_smul]
  rw [← hu,← natCast_zsmul,← mul_smul,mul_comm k,hki,sub_smul,one_smul] at hk
  simp only [sub_eq_add_neg,add_right_inj,neg_inj] at hk
  exact hk

theorem div_degree (hu : m • u = q) {i : ℤ} (h : i • π u = 0) : (m : ℤ) ∣ i := by
  have d := c.compare hu hu (i := i + 1) (by rw [add_smul,h,one_smul,zero_add])
  simpa using d

theorem order (hu : m • u = q) : addOrderOf (π u) = m := by
  apply Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero (c.kills hu))
  exact Int.natCast_dvd_natCast.mp (c.div_degree hu (by rw [natCast_zsmul,
    addOrderOf_nsmul_eq_zero]))

theorem injective_torsion (hm : 0 < m) (hu : m • u = 0) (hv : m • v = 0)
    (h : π u = π v) : u = v := by
  obtain ⟨k,hk⟩ := (c.ker (u-v)).mp (by rw [map_sub,h,sub_self])
  have hkm : (m : ℤ)*k = 0 := by
    apply c.period
    change ((m : ℤ)*k) • q = (0 : ℤ) • q
    rw [mul_smul,natCast_zsmul,hk,smul_sub,hu,hv,sub_self,zero_smul]
  rw [(mul_eq_zero.mp hkm).resolve_left (by omega),zero_smul] at hk
  exact sub_eq_zero.mp hk.symm

theorem preimage_killed (ha : m • a = 0) : ∃ w : U, π w = a ∧ ∃ i : ℤ, i • q = m • w := by
  obtain ⟨w,rfl⟩ := c.surj a
  exact ⟨w,rfl,(c.ker _).mp (by rw [map_nsmul,ha])⟩

theorem decompose (hu : m • u = q) (ha : m • a = 0) :
    ∃ (i : ℤ) (v : U), m • v = 0 ∧ a = i • π u + π v := by
  obtain ⟨w,rfl,i,hi⟩ := c.preimage_killed ha
  refine ⟨i,w-i • u,?_,?_⟩
  · rw [smul_sub,smul_comm m i,hu,hi,sub_self]
  · rw [map_sub,map_zsmul]
    abel

theorem span (hu : m • u = q) (hv : ∀ w : U, m • w = 0 → w ∈ AddSubgroup.zmultiples v)
    (ha : m • a = 0) : ∃ i j : ℤ, a = i • π u + j • π v := by
  obtain ⟨i,w,hw,he⟩ := c.decompose hu ha
  obtain ⟨j,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hv w hw)
  exact ⟨i,j,he.trans (by rw [map_zsmul])⟩

theorem finite_torsion (hm : 0 < m) (hu : m • u = q) (hv : m • v = 0)
    (gen : ∀ w : U, m • w = 0 → w ∈ AddSubgroup.zmultiples v) :
    {x : G | m • x = 0}.Finite := by
  have h1 : IsOfFinAddOrder (π u) := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm,c.kills hu⟩
  have h2 : IsOfFinAddOrder (π v) := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨m,hm,by rw [←map_nsmul,hv,map_zero]⟩
  have a1 : (AddSubgroup.zmultiples (π u) : Set G).Finite :=
    Set.finite_coe_iff.mp h1.finite_zmultiples
  have a2 : (AddSubgroup.zmultiples (π v) : Set G).Finite :=
    Set.finite_coe_iff.mp h2.finite_zmultiples
  refine ((a1.prod a2).image (fun z : G × G => z.1+z.2)).subset ?_
  intro x hx
  obtain ⟨i,j,he⟩ := c.span hu gen (a := x) hx
  exact ⟨(i • π u,j • π v),⟨AddSubgroup.mem_zmultiples_iff.mpr ⟨i,rfl⟩,
    AddSubgroup.mem_zmultiples_iff.mpr ⟨j,rfl⟩⟩,he.symm⟩

end Cover
end MazurTate

end CyclicCover

section FieldCover

/-! The two cyclic directions in a multiplicative uniformization. -/

open scoped Classical

namespace MazurTate

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {G : Type} [AddCommGroup G] {q : Additive Kˣ}
    {π : Additive Kˣ →+ G} {m : ℕ}

omit [CharZero K] in
theorem root_exists (q : Additive Kˣ) (hm : 0 < m) :
    ∃ u : Additive Kˣ, m • u = q := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (q.toMul : K) hm
  have nz : z ≠ 0 := by
    intro h
    exact q.toMul.ne_zero (by rw [← hz,h,zero_pow hm.ne'])
  refine ⟨Additive.ofMul (Units.mk0 z nz), ?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  exact hz

omit [CharZero K] [IsAlgClosed K] in
theorem root_on_circle (z : K) (hz : IsPrimitiveRoot z m) (hm : 0 < m) :
    ∃ v : Additive Kˣ, (v.toMul : K) = z ∧ m • v = 0 ∧
      ∀ w : Additive Kˣ, m • w = 0 → w ∈ AddSubgroup.zmultiples v := by
  have : NeZero m := ⟨hm.ne'⟩
  let v := Additive.ofMul (hz.isUnit hm.ne').unit
  refine ⟨v,rfl,?_,?_⟩
  · apply Additive.toMul.injective
    apply Units.ext
    exact hz.pow_eq_one
  · intro w hw
    have he : (w.toMul : K)^m = 1 := congrArg (fun a : Additive Kˣ => (a.toMul : K)) hw
    obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one he
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨i,?_⟩
    rw [natCast_zsmul]
    apply Additive.toMul.injective
    apply Units.ext
    exact hi

theorem finite_on_cover (c : Cover q π) (hm : 0 < m) : {x : G | m • x = 0}.Finite := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u,hu⟩ := root_exists q hm
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m
  obtain ⟨v,_,hv,hgen⟩ := root_on_circle z hz hm
  exact c.finite_torsion hm hu hv hgen

end MazurTate

end FieldCover

section CoverFrame

/-! A frame on the analytic torus, and descent along an embedding. -/

open scoped Classical
namespace MazurQuotient

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem Frame.reflect (f : M →+ N) (hi : Function.Injective f) {A B C : M}
    (h : Frame (f A) (f B) (f C)) : Frame A B C where
  a := (map_ne_zero_iff _ hi).mp h.a
  b := (map_ne_zero_iff _ hi).mp h.b
  c := (map_ne_zero_iff _ hi).mp h.c
  ha := hi (by rw [map_nsmul,h.ha,map_zero])
  hb := hi (by rw [map_nsmul,h.hb,map_zero])
  hc := hi (by rw [map_nsmul,h.hc,map_zero])
  ab := fun e => h.ab (congrArg f e)
  ac := fun e => h.ac (congrArg f e)
  bc := fun e => h.bc (congrArg f e)

theorem frame_of_pair {A B : M} (ha : A ≠ 0) (hb : B ≠ 0) (hab : A ≠ B)
    (h2a : 2 • A = 0) (h2b : 2 • B = 0) : Frame A B (A+B) := by
  have he : -B = B := neg_eq_of_add_eq_zero_right (by rwa [← two_nsmul])
  refine ⟨ha,hb,?_,h2a,h2b,?_,hab,?_,?_⟩
  · exact fun h => hab ((add_eq_zero_iff_eq_neg.mp h).trans he)
  · rw [smul_add,h2a,h2b,zero_add]
  · exact fun h => hb (add_left_cancel (h.symm.trans (add_zero A).symm))
  · exact fun h => ha (add_right_cancel (h.symm.trans (zero_add B).symm))

open MazurTate

theorem frame_on_cover {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {q : Additive Kˣ} {π : Additive Kˣ →+ M} (c : Cover q π) :
    ∃ A B C : M, Frame A B C := by
  obtain ⟨u,hu⟩ := root_exists q (show 0 < 2 by decide)
  let v : Additive Kˣ := Additive.ofMul (-1)
  have hv : (2:ℕ) • v = 0 := by
    change (-1 : Kˣ)^2 = 1
    simp
  have hn : v ≠ 0 := by
    intro h
    have hh := congrArg (fun a : Additive Kˣ => (a.toMul : K)) h
    change (-1:K) = 1 at hh
    norm_num at hh
  have hb : π v ≠ 0 := fun h => hn (c.injective_torsion (by decide : 0 < 2) hv
    (smul_zero _) (h.trans (map_zero π).symm))
  have ha : π u ≠ 0 := by
    intro h
    have e := c.order hu
    rw [h,addOrderOf_zero] at e
    omega
  have hab : π u ≠ π v := by
    intro h
    obtain ⟨i,hi⟩ := (c.ker (u-v)).mp (by rw [map_sub,h,sub_self])
    have eq : (2 : ℤ)*i = 1 := by
      apply c.period
      change ((2 : ℤ)*i) • q = (1 : ℤ) • q
      rw [mul_smul,hi,show (2 : ℤ) = ((2:ℕ):ℤ) by rfl,natCast_zsmul,
        nsmul_sub u v,hu,hv,sub_zero,one_zsmul]
    omega
  exact ⟨_,_,_,frame_of_pair ha hb hab (c.kills hu) (by rw [←map_nsmul,hv,map_zero])⟩

theorem frame_lift (f : M →+ N) (hi : Function.Injective f)
    (hl : ∀ Y, 2 • Y = 0 → ∃ X, f X = Y)
    (h : ∃ A B C : N, Frame A B C) : ∃ A B C : M, Frame A B C := by
  obtain ⟨A,B,C,h⟩ := h
  obtain ⟨a,rfl⟩ := hl _ h.ha
  obtain ⟨b,rfl⟩ := hl _ h.hb
  obtain ⟨c,rfl⟩ := hl _ h.hc
  exact ⟨_,_,_,Frame.reflect f hi h⟩

end MazurQuotient

end CoverFrame

section TorsionDescent

/-!
Finite torsion descends along embeddings over any base field contained in the algebraic closure of ℚ.
The translation lemma for transcendental elements is from MerelAllDimensions.M010
in CGandGameEngineLearner/goldbach-proofs at 4f710180e80aae76664b7ab61c5b2c8e1b351503.
-/

open WeierstrassCurve.Affine
open scoped Classical

namespace MazurLine

variable {F : Type} [Field F] [Algebra F L]

private theorem preimage_of_finite_orbit {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra F K]
    (ι : L →ₐ[F] K) (z : K) (horbit : (Set.range fun σ : K ≃ₐ[F] K => σ z).Finite) :
    ∃ a : L, ι a = z := by
  have hz : IsAlgebraic F z := by
    by_contra ht
    have hinj : Function.Injective (fun k : ℕ => z + (k : K)) := by
      intro i j hij
      exact Nat.cast_injective (R := K) (add_left_cancel hij)
    refine Set.infinite_range_of_injective hinj (horbit.subset ?_)
    apply Set.range_subset_iff.mpr
    intro k
    exact Transcendental.exists_algEquiv_apply_eq_add ht (isAlgebraic_natCast k)
  letI : Algebra L K := ι.toRingHom.toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algHom ι
  have hint : IsIntegral L z := hz.isIntegral.tower_top
  exact minpoly.mem_range_of_degree_eq_one L z
    (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hint))

/-- Every point killed by `n` lifts to a geometric point if the `n`-torsion is finite. -/
theorem torsion_descent (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra F K]
    (E : WeierstrassCurve F) [E.IsElliptic] (n : ℕ)
    (h : {P : (E.toAffine.baseChange K).Point | n • P = 0}.Finite)
    (ι : L →ₐ[F] K)
    (P : (E.toAffine.baseChange K).Point) (hP : n • P = 0) :
    ∃ Q : (E.toAffine.baseChange L).Point, Point.map (W' := E.toAffine) ι Q = P := by
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y hp =>
    let coords : (E.toAffine.baseChange K).Point → K × K
      | .zero => (0, 0)
      | .some u v _ => (u, v)
    have hxy : (Set.range fun σ : K ≃ₐ[F] K => (σ x, σ y)).Finite := by
      apply (h.image coords).subset
      apply Set.range_subset_iff.mpr
      intro σ
      let f := Point.map (W' := E.toAffine) σ.toAlgHom
      refine ⟨f (.some x y hp), ?_, rfl⟩
      change n • f (.some x y hp) = 0
      rw [← map_nsmul, hP, map_zero]
    have hx := hxy.image Prod.fst
    have hy := hxy.image Prod.snd
    rw [← Set.range_comp'] at hx hy
    obtain ⟨a, rfl⟩ := preimage_of_finite_orbit ι x hx
    obtain ⟨b, rfl⟩ := preimage_of_finite_orbit ι y hy
    have hab := (E.toAffine.baseChange_nonsingular ι.injective a b).mp hp
    exact ⟨.some a b hab, rfl⟩

end MazurLine

end TorsionDescent

section TraceEmbedding

/-! Passing the trace to a local model via an affine change of abscissae. -/

open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine MazurLine
noncomputable section
namespace MazurQuotient

variable {K : Type} [Field K] [CharZero K]
    {E : WeierstrassCurve ℚ} {W V : WeierstrassCurve K}
    {ι : L →ₐ[ℚ] K} {m : ℕ}

section GroundField
variable {F : Type} [Field F] [Algebra F L] [Algebra F K]

structure Model (E : WeierstrassCurve F) (W : WeierstrassCurve K) (ι : L →ₐ[F] K) where
  f : (E.toAffine.baseChange L).Point →+ W.toAffine.Point
  inj : Function.Injective f
  coords : ∃ u v : K, u ≠ 0 ∧ ∀ P : (E.toAffine.baseChange L).Point, P ≠ 0 →
    x (f P) = u * ι (x P) + v
  lift : ∀ (m : ℕ), {P : W.toAffine.Point | m • P = 0}.Finite →
    ∀ P, m • P = 0 → ∃ Q, f Q = P

variable [IsAlgClosed K]

omit [CharZero K] in
private theorem same_j [DecidableEq K] (A W : WeierstrassCurve K)
    [A.IsElliptic] [W.IsElliptic] (hj : W.j = A.j) :
    ∃ e : A.toAffine.Point ≃+ W.toAffine.Point, ∃ u v : K, u ≠ 0 ∧
      ∀ P : A.toAffine.Point, P ≠ 0 → x (e P) = u * x P + v := by
  obtain ⟨C,hC⟩ := exists_variableChange_of_j_eq W A hj
  subst A
  refine ⟨Point.equivVariableChange W C,(C.u:K)^2,C.r,pow_ne_zero _ C.u.ne_zero,?_⟩
  intro P hp
  cases P with
  | zero => exact (hp rfl).elim
  | some => rfl

theorem model_exists (E : WeierstrassCurve F) [E.IsElliptic] (W : WeierstrassCurve K)
    [W.IsElliptic] (ι : L →ₐ[F] K) (hj : W.j = algebraMap F K E.j) :
    Nonempty (Model E W ι) := by
  obtain ⟨e,u,v,hu,hx⟩ := same_j (E.map (algebraMap F K)) W (by rw [map_j,hj])
  let g := Point.map (W' := E.toAffine) ι
  have hi := Point.map_injective (W' := E.toAffine) ι
  refine ⟨⟨e.toAddMonoidHom.comp g,e.injective.comp hi,⟨u,v,hu,?_⟩,?_⟩⟩
  · intro P hP
    have hxp : x (g P) = ι (x P) := by
      cases P with
      | zero => exact (map_zero ι).symm
      | some => rfl
    exact (hx (g P) ((map_ne_zero_iff _ hi).mpr hP)).trans
      (congrArg (fun z => u*z+v) hxp)
  · intro n hn P hp
    have hfin : {X : (E.toAffine.baseChange K).Point | n • X = 0}.Finite := by
      apply (hn.preimage e.injective.injOn).subset
      intro X hX
      change n • e X = 0
      change n • X = 0 at hX
      rw [← map_nsmul,hX,map_zero]
    have hz : n • e.symm P = 0 := by rw [←map_nsmul,hp,map_zero]
    obtain ⟨Q,hQ⟩ := torsion_descent K E n hfin ι (e.symm P) hz
    exact ⟨Q,(congrArg e hQ).trans (e.apply_symm_apply P)⟩

omit [IsAlgClosed K] in
theorem Model.equation {A : WeierstrassCurve F} {σ : L →ₐ[F] K}
    [V.IsElliptic] (a : Model A W σ) {P : (A.toAffine.baseChange L).Point}
    (ho : addOrderOf P = m) (hm : 0 < m) (hod : Odd m)
    (φ : W.toAffine.Point →+ V.toAffine.Point) (ψ : V.toAffine.Point →+ W.toAffine.Point)
    (hψ : ∀ X, ψ (φ X) = m • X) {Q : W.toAffine.Point} (hk : φ Q = 0)
    (he : AddSubgroup.zmultiples (a.f P) = AddSubgroup.zmultiples Q)
    (ht : HasTrace m Q φ x x) :
    ∀ X Y Z : (A.toAffine.baseChange L).Point, Frame X Y Z →
      triple (cycle m P (σ ∘ x) X) (cycle m P (σ ∘ x) Y) (cycle m P (σ ∘ x) Z) = V.j := by
  have hfp : addOrderOf (a.f P) = m := (addOrderOf_injective _ a.inj P).trans ho
  have hq : addOrderOf Q = m := by
    rw [←Nat.card_zmultiples,←he,Nat.card_zmultiples,hfp]
  have hmem : a.f P ∈ AddSubgroup.zmultiples Q := by
    rw [←he]
    exact AddSubgroup.mem_zmultiples _
  have hker : φ (a.f P) = 0 := by
    obtain ⟨k,hk'⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    rw [←hk',map_zsmul,hk,smul_zero]
  obtain ⟨u,v,hu,hx⟩ := a.coords
  have trace := (ht.reindex hq hfp hm hmem).pullback (g := a.f) (P := P)
    (a' := x) hker σ.toRingHom hu hx
  intro X Y Z hXYZ
  exact trace.value ((hXYZ.map _ a.inj).map_odd φ ψ hψ hod)

end GroundField

theorem Model.rational [V.IsElliptic] (a : Model E W ι) {P : Geom E}
    (hs : Stable E P) (ho : addOrderOf P = m) (hm : 0 < m) (hod : Odd m)
    (hF : ∃ A B C : W.toAffine.Point, Frame A B C)
    (hf : {P : W.toAffine.Point | 2 • P = 0}.Finite)
    (φ : W.toAffine.Point →+ V.toAffine.Point) (ψ : V.toAffine.Point →+ W.toAffine.Point)
    (hψ : ∀ X, ψ (φ X) = m • X) {Q : W.toAffine.Point} (hk : φ Q = 0)
    (he : AddSubgroup.zmultiples (a.f P) = AddSubgroup.zmultiples Q)
    (ht : HasTrace m Q φ x x) : ∃ r : ℚ, algebraMap ℚ K r = V.j := by
  obtain ⟨A,B,C,hABC⟩ := frame_lift a.f a.inj (a.lift 2 hf) hF
  exact rational_trace ι hs ho hm hABC V.j (a.equation ho hm hod φ ψ hψ hk he ht)

end MazurQuotient

end
end TraceEmbedding
