import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ComplexPeriods
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TorsionLines
import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ModularPolynomial

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.CMPeriods in the Goldbach archive (Apache-2.0).

section CMPeriodDescent

/-!
Descent of the period multiplier to the algebraic closure of the rationals.
For a point over the smaller field, the square of each automorphism fixes
its image under the multiplier. A transcendental coordinate could be
translated by one, so it cannot have this property.

The translation lemma is from Conjectures.Erdos.MerelAllDimensions.M010.
The base change and modular j calculation use the interfaces in TorsionDescent
and ComplexCurve, following the calculation in SerreTorsionUniform.S32Isogeny
in CGandGameEngineLearner/goldbach-proofs at c5da554a9fe50e81035c99b22e0c75c63a87eb54.
-/

open MazurLine UpperHalfPlane WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace CMPeriod

private theorem card_of_lift {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hi : Function.Injective f) (n : ℕ)
    (lift : ∀ Q : H, n • Q = 0 → ∃ P : G, f P = Q) :
    Nat.card (AddSubgroup.torsionBy G (n : ℤ)) =
      Nat.card (AddSubgroup.torsionBy H (n : ℤ)) := by
  let g : AddSubgroup.torsionBy G (n : ℤ) → AddSubgroup.torsionBy H (n : ℤ) := fun P =>
    ⟨f P.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero])⟩
  have hg : Function.Injective g :=
    fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  have hs : Function.Surjective g := by
    intro Q
    have hz := AddSubgroup.torsionBy.nsmul_iff.mp Q.property
    obtain ⟨P, hP⟩ := lift Q.val hz
    have hp : n • P = 0 := hi (by rw [map_nsmul, hP, hz, map_zero])
    exact ⟨⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hp⟩, Subtype.ext hP⟩
  exact Nat.card_congr (Equiv.ofBijective g ⟨hg, hs⟩)

section Descent

variable [Algebra L ℂ] {W : WeierstrassCurve L} {d : ℕ}

private theorem preimage_of_square_fixed (z : ℂ)
    (h : ∀ σ : ℂ ≃ₐ[L] ℂ, σ (σ z) = z) :
    ∃ a : L, algebraMap L ℂ a = z := by
  have ha : IsAlgebraic L z := by
    by_contra ht
    obtain ⟨σ, he⟩ : ∃ σ : ℂ ≃ₐ[L] ℂ, σ z = z + 1 :=
      Transcendental.exists_algEquiv_apply_eq_add ht isAlgebraic_one
    have hs := h σ
    rw [he, map_add, he, map_one, add_assoc] at hs
    have hz : (1 : ℂ) + 1 = 0 := add_left_cancel (hs.trans (add_zero z).symm)
    norm_num at hz
  exact minpoly.mem_range_of_degree_eq_one L z
    (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible ha.isIntegral))

/-- The chosen embedding of the coefficient field on points. -/
abbrev embed (W : WeierstrassCurve L) :
    W.toAffine.Point →+ (W.toAffine.baseChange ℂ).Point :=
  Point.map (W' := W.toAffine) (Algebra.ofId L ℂ)

private theorem preimage_point (P : (W.toAffine.baseChange ℂ).Point)
    (h : ∀ σ : ℂ ≃ₐ[L] ℂ,
      let A := Point.map (W' := W.toAffine) σ.toAlgHom
      A (A P) = P) : ∃ Q : W.toAffine.Point, embed W Q = P := by
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y hp =>
    have hxy (σ : ℂ ≃ₐ[L] ℂ) : σ (σ x) = x ∧ σ (σ y) = y := by
      simpa only [Point.map_some, Point.some.injEq, AlgEquiv.toAlgHom_apply] using h σ
    obtain ⟨a, rfl⟩ := preimage_of_square_fixed x (fun σ => (hxy σ).1)
    obtain ⟨b, rfl⟩ := preimage_of_square_fixed y (fun σ => (hxy σ).2)
    have hab := (W.toAffine.baseChange_nonsingular (Algebra.ofId L ℂ).injective a b).mp hp
    exact ⟨.some a b hab, rfl⟩

variable [W.IsElliptic]

private theorem lift_torsion (c : Certificate (W.baseChange ℂ) d)
    (n : ℕ) (hn : 0 < n) (P : (W.toAffine.baseChange ℂ).Point) (hp : n • P = 0) :
    ∃ Q : W.toAffine.Point, embed W Q = P :=
  torsion_descent ℂ W n (c.finite n hn) (Algebra.ofId L ℂ) P hp

private theorem preimage_mul (c : Certificate (W.baseChange ℂ) d) (P : W.toAffine.Point) :
    ∃ Q : W.toAffine.Point, embed W Q = c.U (embed W P) := by
  apply preimage_point
  intro σ
  let A := Point.map (W' := W.toAffine) σ.toAlgHom
  have fixed (Q : W.toAffine.Point) : A (embed W Q) = embed W Q :=
    Point.map_baseChange (W' := W.toAffine) σ.toAlgHom Q
  have fixD (Q : (W.toAffine.baseChange ℂ).Point) (hQ : d • Q = 0) : A Q = Q := by
    obtain ⟨R, rfl⟩ := lift_torsion c d c.positive Q hQ
    exact fixed R
  have h : A (c.U (embed W P)) = c.U (embed W P) ∨
      A (c.U (embed W P)) = -c.U (embed W P) := by
    rcases c.sign_map σ fixD with he | he
    · exact Or.inl ((he _).trans (congrArg c.U (fixed P)))
    · exact Or.inr ((he _).trans (congrArg (fun Q => -c.U Q) (fixed P)))
  change A (A (c.U (embed W P))) = c.U (embed W P)
  rcases h with he | he
  · exact (congrArg A he).trans he
  · rw [he, map_neg, he, neg_neg]

/-- The same multiplier on every geometric point, including nontorsion points. -/
theorem Certificate.descend (c : Certificate (W.baseChange ℂ) d) :
    ∃ b : Certificate W d, ∀ P, embed W (b.U P) = c.U (embed W P) := by
  let f := embed W
  have hi : Function.Injective f := Point.map_injective (W' := W.toAffine) (Algebra.ofId L ℂ)
  choose g hg using preimage_mul c
  let U : W.toAffine.Point →+ W.toAffine.Point := .mk' g (by
    intro P Q
    apply hi
    change embed W (g (P + Q)) = embed W (g P + g Q)
    rw [hg, map_add, map_add, map_add, hg, hg])
  have hu (P : W.toAffine.Point) : f (U P) = c.U (f P) := hg P
  have hs (P : W.toAffine.Point) : U (U P) + d • P = 0 := by
    apply hi
    rw [map_add, hu, hu, map_nsmul, c.sq, map_zero]
  have fin (n : ℕ) (hn : 0 < n) : {P : W.toAffine.Point | n • P = 0}.Finite := by
    refine ((c.finite n hn).preimage hi.injOn).subset ?_
    intro P hP
    change n • P = 0 at hP
    change n • f P = 0
    rw [← map_nsmul, hP, map_zero]
  have hker : {Q : W.toAffine.Point | U Q = 0}.Finite := by
    apply (fin d c.positive).subset
    intro Q hQ
    have h := hs Q
    change U Q = 0 at hQ
    rw [hQ, map_zero, zero_add] at h
    exact h
  let S := hker.toFinset
  have mem (Q : W.toAffine.Point) : Q ∈ S ↔ U Q = 0 := hker.mem_toFinset
  have matchK (Q : W.toAffine.Point) : Q ∈ S ↔ f Q ∈ c.kernel := by
    rw [mem, c.mem, ← hu]
    exact ⟨fun h => by rw [h, map_zero], fun h => hi (h.trans (map_zero f).symm)⟩
  have onto : Set.SurjOn f (S : Set W.toAffine.Point) c.kernel := by
    intro Q hQ
    obtain ⟨P, rfl⟩ := lift_torsion c d c.positive Q (c.killed hQ)
    exact ⟨P, (matchK P).mpr hQ, rfl⟩
  have hx (P : W.toAffine.Point) :
      X (W.baseChange ℂ) (f P) = algebraMap L ℂ (X W P) :=
    X_map (E := W) (Algebra.ofId L ℂ) P
  refine ⟨⟨U, c.positive, hs, S, mem, ?_, fin, ?_⟩, hu⟩
  · intro P
    apply (algebraMap L ℂ).injective
    rw [map_sum, map_mul, map_neg, map_natCast, ← hx, hu]
    refine Eq.trans ?_ (c.trace (f P))
    refine Finset.sum_nbij f (fun Q hQ => (matchK Q).mp hQ) hi.injOn onto ?_
    intro Q _
    rw [map_sub, ← hx, ← hx, map_add]
  · intro n hn
    exact (card_of_lift f hi n (lift_torsion c n hn)).trans (c.card n hn)

end Descent

/-- Choose the embedding in the statement, so no algebra instance on ℂ over L is required. -/
theorem exists_certificate_L (W : WeierstrassCurve L) [W.IsElliptic]
    (ι : L →ₐ[ℚ] ℂ) (τ : ℍ) (hj : ι W.j = Modular.jInvariant τ)
    (α : ℂ) (hα : α ≠ 0) (d : ℕ) (hd : 0 < d) (hsq : α ^ 2 = -(d : ℂ))
    (stable : ∀ z ∈ (Modular.periodPair τ).lattice, α * z ∈ (Modular.periodPair τ).lattice) :
    Nonempty (Certificate W d) := by
  letI : Algebra L ℂ := ι.toRingHom.toAlgebra
  have : (W.baseChange ℂ).IsElliptic := inferInstanceAs (W.map (algebraMap L ℂ)).IsElliptic
  have he : (Modular.weierstrassCurve τ).j = (W.baseChange ℂ).j := by
    have ht : (Modular.weierstrassCurve τ).j = Modular.jInvariant τ := by
      simp [WeierstrassCurve.j, Modular.jInvariant, div_eq_inv_mul]
    exact ht.trans (hj.symm.trans (W.map_j (algebraMap L ℂ)).symm)
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq _ _ he
  obtain ⟨c⟩ := exists_certificate τ (W.baseChange ℂ) C hC α hα d hd hsq stable
  obtain ⟨b, _⟩ := c.descend
  exact ⟨b⟩

theorem exists_certificate_ofJ (j : L) (ι : L →ₐ[ℚ] ℂ) (τ : ℍ)
    (hj : ι j = Modular.jInvariant τ)
    (α : ℂ) (hα : α ≠ 0) (d : ℕ) (hd : 0 < d) (hsq : α ^ 2 = -(d : ℂ))
    (stable : ∀ z ∈ (Modular.periodPair τ).lattice, α * z ∈ (Modular.periodPair τ).lattice) :
    Nonempty (Certificate (ofJ j) d) :=
  exists_certificate_L (ofJ j) ι τ (by rw [ofJ_j, hj]) α hα d hd hsq stable

end CMPeriod
end

end CMPeriodDescent

section CMSelection

/-!
Choosing a quadratic multiplier. For large p the least positive
nonsquare is prime and its square is at most p when -1 is a square.
For the small range a kernel-checked modular computation suffices.
The three exceptional discriminants use degree-two self-correspondences.
-/

open scoped Classical
namespace CMSelection

variable {p : ℕ} [hp : Fact p.Prime]

private theorem least (h : 2 < p) (hm : IsSquare (-1 : ZMod p)) :
    ∃ q : ℕ, q.Prime ∧ ¬IsSquare (-(q : ZMod p)) ∧ q^2 ≤ p := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ringChar.eq (ZMod p) p];omega
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare hc
  have he : ∃ i : ℕ, ¬IsSquare (i : ZMod p) :=
    ⟨a.val,by rwa [ZMod.natCast_zmod_val]⟩
  let q := Nat.find he
  have hq : ¬IsSquare (q : ZMod p) := Nat.find_spec he
  have hmin (n : ℕ) (hn : n < q) : IsSquare (n : ZMod p) :=
    not_not.mp (Nat.find_min he hn)
  have hqp : q < p := lt_of_le_of_lt (Nat.find_min' he
    (show ¬IsSquare (a.val : ZMod p) by rwa [ZMod.natCast_zmod_val])) a.val_lt
  have h₂ : 2 ≤ q := by
    by_contra! ht
    interval_cases q <;> simp at hq
  have hprime : q.Prime := by
    refine Nat.prime_def_lt'.mpr ⟨h₂,?_⟩
    intro m hm' hmq hd
    have e := (hmin m hmq).mul (hmin (q/m) (Nat.div_lt_self (by omega) hm'))
    rw [←Nat.cast_mul,Nat.mul_div_cancel' hd] at e
    exact hq e
  refine ⟨q,hprime,fun hu => hq (by simpa using hm.mul hu),?_⟩
  by_contra! hlt
  have hk : p/q < q := (Nat.div_lt_iff_lt_mul hprime.pos).mpr (by rwa [←sq])
  have hkp : 0 < p/q := Nat.div_pos hqp.le hprime.pos
  have hne : ((p/q : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun hd => (Nat.div_lt_self hp.out.pos h₂).not_ge (Nat.le_of_dvd hkp hd)
  have e : (q:ZMod p) * ((p/q:ℕ):ZMod p) + ((p % q:ℕ):ZMod p) = 0 := by
    rw [←Nat.cast_mul,←Nat.cast_add,Nat.div_add_mod,ZMod.natCast_self]
  have hf := (hm.mul (hmin (p % q) (Nat.mod_lt p hprime.pos))).div (hmin (p/q) hk)
  rw [neg_one_mul,←eq_neg_of_add_eq_zero_left e,mul_div_cancel_right₀ _ hne] at hf
  exact hq hf

private def misses (n a : ℕ) : Prop := (n-a)^(n/2) % n ≠ 1

private instance (n a : ℕ) : Decidable (misses n a) := by unfold misses;infer_instance

private theorem small_table :
    ∀ i j : Fin 25, let n := 25*i.val+j.val
    23 ≤ n → misses n 1 ∨ misses n 2 ∨ misses n 7 ∨
      (24*3+1 < n ∧ misses n 3) ∨ (24*5+1 < n ∧ misses n 5) := by
  decide +kernel

private theorem misses_nonsquare {a : ℕ} (ha : 0 < a) (hlt : a < p)
    (h : misses p a) : ¬IsSquare (-(a:ZMod p)) := by
  intro hs
  have hn : (-(a:ZMod p)) ≠ 0 :=
    neg_ne_zero.mpr ((mt (ZMod.natCast_eq_zero_iff a p).mp)
      fun hd => hlt.not_ge (Nat.le_of_dvd ha hd))
  have he := (ZMod.euler_criterion p hn).mp hs
  have hcast : ((p-a:ℕ):ZMod p) = -(a:ZMod p) := by
    rw [Nat.cast_sub hlt.le,ZMod.natCast_self,zero_sub]
  rw [←hcast,←Nat.cast_pow] at he
  apply h
  simpa only [ZMod.val_natCast,ZMod.val_one] using congrArg ZMod.val he

theorem select (hl : 23 ≤ p) :
    ¬IsSquare (-1 : ZMod p) ∨ ¬IsSquare (-(2:ZMod p)) ∨ ¬IsSquare (-(7:ZMod p)) ∨
      ∃ q : ℕ, q.Prime ∧ ¬IsSquare (-(q:ZMod p)) ∧ 24*q+1 < p := by
  by_cases ht : p < 625
  · have h := small_table ⟨p/25,by omega⟩ ⟨p % 25,by omega⟩
    dsimp only at h
    rw [Nat.div_add_mod] at h
    rcases h hl with h|h|h|⟨h₁,h⟩|⟨h₁,h⟩
    · exact .inl (by simpa using misses_nonsquare (by decide) (by omega) h)
    · exact .inr (.inl (by simpa using misses_nonsquare (by decide) (by omega) h))
    · exact .inr (.inr (.inl (by simpa using misses_nonsquare (by decide) (by omega) h)))
    · exact .inr (.inr (.inr ⟨3,by decide,misses_nonsquare (by decide) (by omega) h,h₁⟩))
    · exact .inr (.inr (.inr ⟨5,by decide,misses_nonsquare (by decide) (by omega) h,h₁⟩))
  by_cases hm : IsSquare (-1 : ZMod p)
  · obtain ⟨q,hq,hns,hb⟩ := least (by omega) hm
    refine .inr (.inr (.inr ⟨q,hq,hns,?_⟩))
    by_contra! hq'
    have hq₁ : 26 ≤ q := by omega
    nlinarith
  exact .inl hm

end CMSelection

end CMSelection

section CMPeriodLattice

/-!
Integral imaginary multipliers on the standard lattice. A Hecke
correspondence of degree q transfers α to qα. The three initial
self-neighbours are exhibited by integral determinant-one matrices.
-/

open UpperHalfPlane Modular PhiPrime Polynomial
open scoped MatrixGroups Classical
noncomputable section
namespace CMPeriod

def Admissible (p : ℕ) (τ : ℍ) : Prop :=
  ∃ (α : ℂ) (d : ℕ), α ≠ 0 ∧ 0 < d ∧ α ^ 2 = -(d : ℂ) ∧
    ¬ IsSquare (-(d : ZMod p)) ∧
    ∀ z ∈ (periodPair τ).lattice, α * z ∈ (periodPair τ).lattice

variable {p q : ℕ} {τ : ℍ}

private theorem mem_lattice {z : ℂ} :
    z ∈ (periodPair τ).lattice ↔ ∃ i j : ℤ, i * (τ : ℂ) + j = z := by
  rw [PeriodPair.mem_lattice]
  simp only [periodPair, mul_one]

/-- For ν = (aτ+b)/d, multiplication by d goes from Λν to Λτ and
multiplication by a goes in the other direction. -/
private theorem lattice_maps (τ ν : ℍ) (a b d : ℕ)
    (h : (d : ℂ) * ν = (a : ℂ) * τ + b) :
    (∀ z ∈ (periodPair ν).lattice, (d : ℂ) * z ∈ (periodPair τ).lattice) ∧
    (∀ z ∈ (periodPair τ).lattice, (a : ℂ) * z ∈ (periodPair ν).lattice) := by
  constructor
  · intro z hz
    obtain ⟨i, j, rfl⟩ := mem_lattice.mp hz
    refine mem_lattice.mpr ⟨i * a, i * b + j * d, ?_⟩
    push_cast
    linear_combination -(i : ℂ) * h
  · intro z hz
    obtain ⟨i, j, rfl⟩ := mem_lattice.mp hz
    refine mem_lattice.mpr ⟨i * d, j * a - i * b, ?_⟩
    push_cast
    linear_combination (i : ℂ) * h

private theorem nonsquare_scaled [Fact p.Prime] {d : ℕ}
    (hq : (q : ZMod p) ≠ 0) (h : ¬ IsSquare (-(d : ZMod p))) :
    ¬ IsSquare (-((q ^ 2 * d : ℕ) : ZMod p)) := by
  rintro ⟨x, hx⟩
  apply h
  refine ⟨x / (q : ZMod p), ?_⟩
  rw [div_mul_div_comm, ← hx, eq_div_iff (mul_ne_zero hq hq)]
  push_cast
  ring

/-- Transport along any triangular Hecke representative of degree prime to p. -/
theorem Admissible.hecke [Fact p.Prime] (h : Admissible p τ) (hq : ¬ p ∣ q)
    {Z : MatInt} (hZ : Z ∈ heckeReps q) : Admissible p (moebiusAct Z τ) := by
  obtain ⟨α, m, hα, hm, hs, hn, stable⟩ := h
  have hpos := pos_of_mem_heckeReps hZ
  have hq' : (q : ZMod p) ≠ 0 := fun hz => hq ((ZMod.natCast_eq_zero_iff q p).mp hz)
  refine ⟨(q : ℂ) * α, q ^ 2 * m, mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hα,
    mul_pos (pow_pos hpos 2) hm, ?_, nonsquare_scaled hq' hn, ?_⟩
  · rw [mul_pow, hs, mul_neg, Nat.cast_mul, Nat.cast_pow]
  obtain ⟨a, b, d, _, hb, had, rfl⟩ := mem_heckeReps.mp hZ
  let ν := moebiusAct !![(a : ℤ), (b : ℤ); 0, (d : ℤ)] τ
  have hν : (ν : ℂ) = ((a : ℂ) * τ + b) / d := by
    dsimp only [ν]
    rw [coe_moebiusAct (det_pos_of_mem_heckeReps hZ)]
    simp
  have he : (d : ℂ) * ν = (a : ℂ) * τ + b := by
    rw [hν, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.pos.ne')]
  obtain ⟨down, up⟩ := lattice_maps τ ν a b d he
  intro z hz
  have hz' := up _ (stable _ (down z hz))
  rw [show (q : ℂ) * α * z = (a : ℂ) * (α * ((d : ℂ) * z)) by
    rw [← had, Nat.cast_mul]
    ring]
  exact hz'

/-- All q+1 branches, including the exceptional branch with argument qτ. -/
theorem Admissible.neighbor [hp : Fact p.Prime] [hq : Fact q.Prime]
    (h : Admissible p τ) (hne : q ≠ p) (i : Option (ZMod q)) :
    Admissible p (moebiusAct (primeRep q i) τ) :=
  h.hecke (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp hd).symm)
    (primeRep_mem q i)

/-- A root of the specialised modular polynomial with its branch label. -/
theorem root_iff_branch (q : ℕ) [Fact q.Prime] (τ : ℍ) (y : ℂ) :
    ((Φ q).map (intEval (jInvariant τ))).eval y = 0 ↔
      ∃ i : Option (ZMod q), y = branch q i τ := by
  have hf : (Φ q).map (intEval (jInvariant τ)) =
      ∏ i : Option (ZMod q), (Polynomial.X - C (branch q i τ)) := by
    rw [Φ_value]
    exact (prod_primeRep q (fun Z => Polynomial.X - C (jInvariant (moebiusAct Z τ)))).symm
  rw [hf, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero]

theorem Admissible.of_root [Fact p.Prime] [Fact q.Prime]
    (h : Admissible p τ) (hne : q ≠ p) {y : ℂ}
    (hy : ((Φ q).map (intEval (jInvariant τ))).eval y = 0) :
    ∃ ν : ℍ, Admissible p ν ∧ jInvariant ν = y := by
  obtain ⟨i, e⟩ := (root_iff_branch q τ y).mp hy
  exact ⟨_, h.neighbor hne i, e.symm⟩

/-- The small branch b is a self-neighbour if (τ+b)(τ+c) = -q.
The matrix has rows (0,-1) and (1,c). -/
private theorem self_branch (q : ℕ) [NeZero q] (τ : ℍ) (b : ZMod q) (c : ℤ)
    (h : ((τ : ℂ) + b.val) * ((τ : ℂ) + c) = -(q : ℂ)) :
    jInvariant τ = branch q (some b) τ := by
  let g : SL(2, ℤ) := ⟨!![0, -1; 1, c], by simp [Matrix.det_fin_two]⟩
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hc : (τ : ℂ) + c ≠ 0 := by
    intro e
    rw [e, mul_zero] at h
    exact (neg_ne_zero.mpr hq) h.symm
  have he : g • τ = moebiusAct (primeRep q (some b)) τ := by
    apply UpperHalfPlane.ext
    have hg : ((g • τ : ℍ) : ℂ) = -1 / ((τ : ℂ) + c) := by
      rw [← moebiusAct_coe g, coe_moebiusAct (by simp)]
      simp [g]
    have hb : (moebiusAct (primeRep q (some b)) τ : ℂ) = ((τ : ℂ) + b.val) / q := by
      rw [coe_moebiusAct (det_pos_of_mem_heckeReps (primeRep_mem q (some b)))]
      simp [primeRep]
    rw [hg, hb, div_eq_div_iff hc hq, h, neg_one_mul]
  rw [branch_apply, ← he, jInvariant_smul]

private theorem admissible_of_sq {d : ℕ} (hd : 0 < d)
    (hs : (τ : ℂ) ^ 2 = -(d : ℂ)) (hn : ¬ IsSquare (-(d : ZMod p))) :
    Admissible p τ := by
  refine ⟨τ, d, τ.ne_zero, hd, hs, hn, ?_⟩
  intro z hz
  obtain ⟨i, j, rfl⟩ := mem_lattice.mp hz
  refine mem_lattice.mpr ⟨j, -(i * d), ?_⟩
  push_cast
  linear_combination -(i : ℂ) * hs

/-- The purely imaginary square root with positive imaginary part. -/
def sqrtSeed (q : ℕ) [NeZero q] : ℍ :=
  ⟨(Real.sqrt q : ℂ) * Complex.I, by
    rw [Complex.mul_I_im, Complex.ofReal_re]
    exact Real.sqrt_pos.2 (Nat.cast_pos.mpr (NeZero.pos q))⟩

theorem sqrtSeed_sq (q : ℕ) [NeZero q] : (sqrtSeed q : ℂ) ^ 2 = -(q : ℂ) := by
  change ((Real.sqrt q : ℂ) * Complex.I) ^ 2 = _
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast,
    Complex.I_sq, mul_neg_one]

theorem seed_prime (q : ℕ) [Fact q.Prime] (hn : ¬ IsSquare (-(q : ZMod p))) :
    Admissible p (sqrtSeed q) ∧
      jInvariant (sqrtSeed q) = branch q (some 0) (sqrtSeed q) := by
  refine ⟨admissible_of_sq (NeZero.pos q) (sqrtSeed_sq q) hn, self_branch q _ 0 0 ?_⟩
  simpa [sq] using sqrtSeed_sq q

/-- The generator (1 + √(-7))/2 satisfies τ² - τ + 2 = 0. -/
def sevenSeed : ℍ :=
  ⟨(1 + (sqrtSeed 7 : ℂ)) / 2, by
    rw [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, zero_add]
    exact div_pos (sqrtSeed 7).im_pos (by norm_num)⟩

theorem sevenSeed_equation : (sevenSeed : ℂ) ^ 2 - sevenSeed + 2 = 0 := by
  have h : (sqrtSeed 7 : ℂ) ^ 2 = -7 := by simpa using sqrtSeed_sq 7
  change ((1 + (sqrtSeed 7 : ℂ)) / 2) ^ 2 - (1 + (sqrtSeed 7 : ℂ)) / 2 + 2 = 0
  linear_combination h / 4

theorem seed_seven (hn : ¬ IsSquare (-7 : ZMod p)) :
    Admissible p sevenSeed ∧ jInvariant sevenSeed = branch 2 (some 0) sevenSeed := by
  refine ⟨⟨sqrtSeed 7, 7, (sqrtSeed 7).ne_zero, by decide, sqrtSeed_sq 7,
    by simpa using hn, ?_⟩, self_branch 2 _ 0 (-1) ?_⟩
  · intro z hz
    obtain ⟨i, j, rfl⟩ := mem_lattice.mp hz
    refine mem_lattice.mpr ⟨i + 2 * j, -4 * i - j, ?_⟩
    have he : (sqrtSeed 7 : ℂ) = 2 * (sevenSeed : ℂ) - 1 := by
      change (sqrtSeed 7 : ℂ) = 2 * ((1 + (sqrtSeed 7 : ℂ)) / 2) - 1
      ring
    rw [he]
    push_cast
    linear_combination -2 * (i : ℂ) * sevenSeed_equation
  · norm_num
    linear_combination sevenSeed_equation

theorem seed_i (hn : ¬ IsSquare (-1 : ZMod p)) :
    Admissible p UpperHalfPlane.I ∧
      jInvariant UpperHalfPlane.I = branch 2 (some 1) UpperHalfPlane.I := by
  refine ⟨admissible_of_sq (d := 1) (by decide) (by simp [Complex.I_sq])
    (by simpa using hn), self_branch 2 _ 1 (-1) ?_⟩
  have hval : (1 : ZMod 2).val = 1 := by decide
  rw [hval, UpperHalfPlane.coe_I]
  push_cast
  linear_combination Complex.I_sq

/-- Evaluate the integral diagonal polynomial at a self-neighbour. -/
theorem diagonal_of_branch (q : ℕ) [Fact q.Prime] {i : Option (ZMod q)}
    (h : jInvariant τ = branch q i τ) :
    intEval (jInvariant τ) ((Φ q).eval (Polynomial.X : ℤ[X])) = 0 := by
  have he : intEval (jInvariant τ) (Polynomial.X : ℤ[X]) = jInvariant τ := by simp [intEval]
  rw [← Polynomial.eval_map_apply, he]
  exact (root_iff_branch q τ _).mpr ⟨i, h⟩

theorem diagonal_prime (q : ℕ) [Fact q.Prime] (hn : ¬ IsSquare (-(q : ZMod p))) :
    ∃ τ : ℍ, Admissible p τ ∧ intEval (jInvariant τ) ((Φ q).eval (Polynomial.X : ℤ[X])) = 0 :=
  let h := seed_prime q hn
  ⟨_, h.1, diagonal_of_branch q h.2⟩

/-- The three small discriminants all use the same degree-two correspondence. -/
theorem diagonal_two (hn : ¬ IsSquare (-1 : ZMod p) ∨ ¬ IsSquare (-2 : ZMod p) ∨
    ¬ IsSquare (-7 : ZMod p)) :
    ∃ τ : ℍ, Admissible p τ ∧ intEval (jInvariant τ) ((Φ 2).eval (Polynomial.X : ℤ[X])) = 0 := by
  rcases hn with h | h | h
  · exact ⟨_, (seed_i h).1, diagonal_of_branch 2 (seed_i h).2⟩
  · exact diagonal_prime 2 (by simpa only [Nat.cast_ofNat] using h)
  · exact ⟨_, (seed_seven h).1, diagonal_of_branch 2 (seed_seven h).2⟩

end CMPeriod
end

end CMPeriodLattice
