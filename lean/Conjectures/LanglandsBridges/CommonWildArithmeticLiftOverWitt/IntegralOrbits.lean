import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.GaussLifting
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ProfiniteGroups
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.RationalLifting

section WLDiscResultant

/-! For an integral orbit separated by reduction, all root differences
have norm one. The derivative product then gives a unit resultant. -/

namespace WL

open Polynomial

private theorem unit_multiset {L Ω : Type} [Field L] [NontriviallyNormedField Ω]
    (j : L →+* Ω) (s : Multiset L) (f : L → L)
    (h : ∀ x ∈ s, ‖j (f x)‖ = 1) : ‖j (s.map f).prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, norm_mul,
      h _ (Multiset.mem_cons_self _ _), one_mul]
    exact ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem coeff_bound_of_roots {L Ω : Type} [Field L] [NontriviallyNormedField Ω]
    (j : L →+* Ω) (hu : ∀ x y : Ω, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    {Q : L[X]} (hm : Q.Monic) (hs : Q.Splits) (h : ∀ x ∈ Q.roots, ‖j x‖ ≤ 1)
    (n : ℕ) : ‖j (Q.coeff n)‖ ≤ 1 := by
  let := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hu
  let A := (NormedField.valuation (K := Ω)).valuationSubring
  have hl : Q.map j ∈ lifts (algebraMap A Ω) := by
    apply (hs.map j).mem_lift_of_roots_mem_range (hm.map j)
    rw [hs.roots_map_of_injective j.injective]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact ⟨⟨_, h z hz⟩, rfl⟩
  obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts (Q.map j)).mp hl n
  rw [← coeff_map, ← ha]
  exact a.property

private theorem unit_resultant_of_roots {L Ω : Type} [Field L] [NontriviallyNormedField Ω]
    (j : L →+* Ω) {Q : L[X]} (hm : Q.Monic) (hs : Q.Splits) (hsep : Q.Separable)
    (hd : ∀ x ∈ Q.roots, ∀ y ∈ Q.roots, x ≠ y → ‖j (x-y)‖ = 1) :
    ‖j (Q.resultant Q.derivative)‖ = 1 := by
  classical
  rw [resultant_eq_prod_eval _ _ _ le_rfl hs, hm.leadingCoeff, one_pow, one_mul]
  apply unit_multiset
  intro x hx
  rw [hs.eval_root_derivative hm hx]
  apply unit_multiset
  intro y hy
  exact hd x hx y (Multiset.mem_of_mem_erase hy)
    (fun h => (nodup_roots hsep).notMem_erase (h ▸ hy))

theorem GaussData.resultant_unit {M k V Ω : Type} [NontriviallyNormedField M] [CharZero M]
    [Field k] {r : M → k} [NontriviallyNormedField V] [CompleteSpace V]
    [NontriviallyNormedField Ω] [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)
    (x : AlgebraicClosure (RatFunc M)) (hb : ∀ g : AG (RatFunc M), ‖D.j (g x)‖ ≤ 1)
    (hi : ∀ g g' : AG (RatFunc M), D.res (D.j (g x)) = D.res (D.j (g' x)) → g x = g' x) :
    (∀ n, ‖D.b ((minpoly (RatFunc M) x).coeff n)‖ ≤ 1) ∧
      ‖D.b ((minpoly (RatFunc M) x).resultant (minpoly (RatFunc M) x).derivative)‖ = 1 := by
  let P := minpoly (RatFunc M) x
  let Q := P.map inc
  have hx := Algebra.IsAlgebraic.isAlgebraic (R := RatFunc M) x
  have hmP : P.Monic := minpoly.monic hx.isIntegral
  have hm : Q.Monic := hmP.map _
  have hs := IsAlgClosed.splits Q
  have hsep : Q.Separable := Separable.map (minpoly.irreducible hx.isIntegral).separable
  have hroot (y) (hy : y ∈ Q.roots) : ∃ g : AG (RatFunc M), g x = y :=
    minpoly.exists_algEquiv_of_root' hx ((mem_aroots'.mp hy).2)
  constructor
  · intro n
    change ‖D.b (P.coeff n)‖ ≤ 1
    rw [← D.norm_j, ← coeff_map]
    apply coeff_bound_of_roots D.j D.laws.ultrametric hm hs _ n
    intro y hy
    obtain ⟨g, rfl⟩ := hroot _ hy
    exact hb g
  · change ‖D.b (P.resultant P.derivative)‖ = 1
    rw [← D.norm_j, ← resultant_map_map, ← derivative_map]
    have he : Q.derivative.natDegree = P.derivative.natDegree := by
      rw [show Q = P.map inc from rfl, derivative_map, natDegree_map]
    rw [← hmP.natDegree_map inc, ← he]
    apply unit_resultant_of_roots D.j hm hs hsep
    intro y hy z hz hne
    obtain ⟨g, rfl⟩ := hroot _ hy
    obtain ⟨t, rfl⟩ := hroot _ hz
    rw [map_sub]
    have hle : ‖D.j (g x) - D.j (t x)‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact D.laws.bounded_add (hb g) (by rw [norm_neg]; exact hb t)
    exact hle.antisymm (not_lt.mp fun h => hne (hi g t ((D.laws.equal_iff (hb g) (hb t)).mpr h)))

end WL

end WLDiscResultant

section WLDiscBounded

/-! Interpolation on a separated orbit. If a polynomial of degree less
than the orbit size takes integral values there, all coefficients are integral.
A coefficient of excessive norm would give a nonzero polynomial of too
small a degree vanishing on the entire reduced orbit. -/

namespace WL

open Polynomial IntermediateField

variable {Ω R F : Type} [NontriviallyNormedField Ω] [Field R] [Field F] {res : Ω → R}

theorem ResidueLaws.eval_reduced (hs : ResidueLaws res) (P : Polynomial Ω)
    {x : Ω} (hx : ‖x‖ ≤ 1) (hb : ∀ n, ‖P.coeff n‖ ≤ 1) :
    ‖P.eval x‖ ≤ 1 ∧ res (P.eval x) = (coeffMap res P).eval (res x) :=
  hs.eval_res (RingHom.id Ω) (RingHom.id R) res P hx hb (fun _ => rfl)

theorem ResidueLaws.bounded_coeffs (hs : ResidueLaws res) {I : Type} [Fintype I]
    (u : I → Ω) (hu : ∀ i, ‖u i‖ ≤ 1) (hi : Function.Injective (fun i => res (u i)))
    (P : Polynomial Ω) (hd : P.natDegree < Fintype.card I) (hv : ∀ i, ‖P.eval (u i)‖ ≤ 1)
    (n : ℕ) : ‖P.coeff n‖ ≤ 1 := by
  by_contra! h
  have hp : P ≠ 0 := by
    rintro rfl
    rw [coeff_zero, norm_zero] at h
    exact (not_lt_of_ge zero_le_one) h
  obtain ⟨m, _, hm, hb, t, ht⟩ := scale_gauss hp
  have hgt : 1 < ‖m‖ := hm.symm ▸ h.trans_le (gauss_bound P n)
  let Q := C m⁻¹ * P
  have hq : coeffMap res Q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro i
      rw [← (hs.eval_reduced Q (hu i) hb).2]
      apply (hs.zero_iff _ (hs.eval_reduced Q (hu i) hb).1).mpr
      rw [show Q = C m⁻¹ * P from rfl, eval_mul, eval_C, norm_mul, norm_inv]
      exact (mul_le_of_le_one_right (by positivity) (hv i)).trans_lt (inv_lt_one_of_one_lt₀ hgt)
    · have hle : (coeffMap res Q).natDegree ≤ Q.natDegree := by
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro l hl
        rw [coeff_coeffMap hs.res_zero, coeff_eq_zero_of_natDegree_lt hl, hs.res_zero]
      exact (hle.trans (natDegree_C_mul_le _ _)).trans_lt hd
  have he := congrArg (fun S : R[X] => S.coeff t) hq
  rw [coeff_coeffMap hs.res_zero, ht, hs.res_one, coeff_zero] at he
  exact one_ne_zero he

private theorem orbit_representative [CharZero F] (x : AlgebraicClosure F)
    (hx : ∀ g : AG F, g x = x → ∀ a : AG F, g (a x) = a x) (a : AG F) :
    ∃ P : F[X], P.natDegree < (minpoly F x).natDegree ∧ P.aeval x = a x := by
  let J := adjoin F ({x} : Set (AlgebraicClosure F))
  have hz : a x ∈ J := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup J, IntermediateField.mem_fixedField_iff]
    intro g hg
    exact hx g ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x
      (mem_adjoin_simple_self F x)) a
  change a x ∈ (adjoin F ({x} : Set _)).toSubalgebra at hz
  rw [adjoin_toSubalgebra, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hz
  obtain ⟨P, hP⟩ := hz
  exact ⟨P %ₘ minpoly F x, natDegree_modByMonic_lt _ (minpoly.monic
    (Algebra.IsIntegral.isIntegral x)) (minpoly.ne_one F x),
    (minpoly.aeval_modByMonic_minpoly P x).trans hP⟩

theorem bounded_orbit_representative [CharZero F] (hs : ResidueLaws res)
    (j : AlgebraicClosure F →+* Ω) (x : AlgebraicClosure F)
    (hx : ∀ g : AG F, g x = x → ∀ a : AG F, g (a x) = a x) (hb : ∀ g : AG F, ‖j (g x)‖ ≤ 1)
    (hi : ∀ g g' : AG F, res (j (g x)) = res (j (g' x)) → g x = g' x) (a : AG F) :
    ∃ P : F[X], P.aeval x = a x ∧ ∀ n, ‖j (inc (P.coeff n))‖ ≤ 1 := by
  classical
  obtain ⟨P, hd, he⟩ := orbit_representative x hx a
  let Q := (minpoly F x).map inc
  let T := Q.roots.toFinset
  have hsep : Q.Separable :=
    Separable.map (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).separable
  have hT : Fintype.card T = (minpoly F x).natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      ← (IsAlgClosed.splits Q).natDegree_eq_card_roots, show Q = _ from rfl, natDegree_map]
  have horb (z : T) : ∃ g : AG F, g x = z.val :=
    minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x)
      (mem_aroots'.mp (Multiset.mem_toFinset.mp z.property)).2
  choose g hg using horb
  let u := fun z : T => j (g z x)
  have hin : Function.Injective (fun z => res (u z)) := by
    intro z w h
    exact Subtype.ext ((hg _).symm.trans ((hi _ _ h).trans (hg _)))
  let W := (P.map inc).map j
  have hdeg : W.natDegree < Fintype.card T := by
    rw [show W = (P.map inc).map j from rfl, natDegree_map, natDegree_map, hT]
    exact hd
  have hval (z : T) : ‖W.eval (u z)‖ ≤ 1 := by
    dsimp only [W, u]
    rw [eval_map_apply, eval_map_algebraMap, aeval_algHom_apply, he]
    exact hb (g z * a)
  refine ⟨P, he, fun n => ?_⟩
  have h := hs.bounded_coeffs u (fun z => hb (g z)) hin W hdeg hval n
  simpa only [W, coeff_map] using h

end WL

end WLDiscBounded

section WLDiscMatch

/-! Lifting a specified residue root and comparing evaluation under two
embeddings that agree after reduction on finitely many coefficients. -/

namespace WL

open Polynomial

variable {Ω R Ω' R' L : Type} [NontriviallyNormedField Ω] [Field R]
variable [NontriviallyNormedField Ω'] [Field R'] [Field L] {res : Ω → R} {res' : Ω' → R'}

theorem ResidueLaws.match_root (hs : ResidueLaws res)
    (j : L →+* Ω) {P : L[X]} (hm : P.Monic) (hP : P.Splits)
    (hb : ∀ n, ‖(P.map j).coeff n‖ ≤ 1) {z : R} (hz : (coeffMap res (P.map j)).eval z = 0) :
    ∃ y ∈ P.roots, ‖j y‖ ≤ 1 ∧ res (j y) = z := by
  let := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hs.ultrametric
  let A := (NormedField.valuation (K := Ω)).valuationSubring
  let i := algebraMap A Ω
  let q : A →+* R := {
    toFun := fun y => res y
    map_zero' := hs.res_zero
    map_one' := hs.res_one
    map_add' := fun a b => (hs.operations _ _ a.property b.property).1
    map_mul' := fun a b => (hs.operations _ _ a.property b.property).2 }
  have hl : P.map j ∈ lifts i :=
    (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hb n⟩, rfl⟩
  obtain ⟨Q, hQ, _, hmQ⟩ := lifts_and_degree_eq_and_monic hl (hm.map j)
  have hin : Function.Injective i := IsFractionRing.injective A Ω
  have hsQ : Q.Splits := by
    have ht : (Q.map i).Splits := hQ.symm ▸ hP.map j
    refine Splits.of_splits_map_of_injective hin ht ?_
    intro a ha
    have hi : IsIntegral A a := ⟨Q, hmQ, (mem_aroots'.mp ha).2⟩
    exact (isIntegrallyClosed_iff Ω).mp (inferInstance : IsIntegrallyClosed A) hi
  have hq : coeffMap res (P.map j) = Q.map q := by
    ext n
    rw [← hQ, coeff_coeffMap hs.res_zero, coeff_map, coeff_map]
    rfl
  rw [hq] at hz
  have hz' : z ∈ (Q.map q).roots := (mem_roots (hmQ.map q).ne_zero).mpr hz
  rw [hsQ.roots_map_of_ne_zero (hmQ.map q).ne_zero] at hz'
  obtain ⟨a, ha, he⟩ := Multiset.mem_map.mp hz'
  have hy : i a ∈ (P.map j).roots := by
    rw [← hQ, hsQ.roots_map_of_injective hin]
    exact Multiset.mem_map.mpr ⟨a, ha, rfl⟩
  rw [hP.roots_map_of_injective j.injective] at hy
  obtain ⟨y, hy, hy'⟩ := Multiset.mem_map.mp hy
  exact ⟨y, hy, by rw [hy']; exact a.property, by rw [hy']; exact he⟩

variable (hs : ResidueLaws res) (hs' : ResidueLaws res')
variable (j : L →+* Ω) (j' : L →+* Ω') (q : R →+* R')

include hs hs'

private theorem match_coeff_map (P : L[X])
    (he : ∀ n, res' (j' (P.coeff n)) = q (res (j (P.coeff n)))) :
    coeffMap res' (P.map j') = (coeffMap res (P.map j)).map q := by
  ext n
  rw [coeff_coeffMap hs'.res_zero, coeff_map, coeff_map, coeff_coeffMap hs.res_zero,
    coeff_map, he]

theorem match_eval (P : L[X]) (hb : ∀ n, ‖j (P.coeff n)‖ ≤ 1)
    (hb' : ∀ n, ‖j' (P.coeff n)‖ ≤ 1)
    (he : ∀ n, res' (j' (P.coeff n)) = q (res (j (P.coeff n))))
    {x y : L} (hx : ‖j x‖ ≤ 1) (hy : ‖j' y‖ ≤ 1) (hxy : res' (j' y) = q (res (j x))) :
    ‖j' (P.eval y)‖ ≤ 1 ∧ res' (j' (P.eval y)) = q (res (j (P.eval x))) := by
  obtain ⟨_, h⟩ := hs.eval_reduced (P.map j) hx (fun n => by rw [coeff_map]; exact hb n)
  obtain ⟨hn, hr⟩ := hs'.eval_reduced (P.map j') hy (fun n => by rw [coeff_map]; exact hb' n)
  rw [eval_map_apply] at h hn hr
  rw [match_coeff_map hs hs' j j' q P he, hxy, eval_map_apply, ← h] at hr
  exact ⟨hn, hr⟩

theorem match_eval_root (P : L[X]) (hm : P.Monic) (hP : P.Splits)
    (hb : ∀ n, ‖j (P.coeff n)‖ ≤ 1) (hb' : ∀ n, ‖j' (P.coeff n)‖ ≤ 1)
    (he : ∀ n, res' (j' (P.coeff n)) = q (res (j (P.coeff n))))
    {x : L} (hx : ‖j x‖ ≤ 1) (h : P.eval x = 0) :
    ∃ y ∈ P.roots, ‖j' y‖ ≤ 1 ∧ res' (j' y) = q (res (j x)) := by
  apply hs'.match_root j' hm hP (fun n => by rw [coeff_map]; exact hb' n)
  have hr := (hs.eval_reduced (P.map j) hx (fun n => by rw [coeff_map]; exact hb n)).2
  rw [match_coeff_map hs hs' j j' q P he, eval_map_apply, ← hr,
    eval_map_apply, h, map_zero, hs.res_zero, map_zero]

end WL

end WLDiscMatch

section WLDiscAlignment

/-! One conjugation aligns all the conjugates of a generator, for every
second embedding satisfying a fixed finite set of residue comparisons. -/

namespace WL

open Polynomial

theorem orbit_alignment {F Ω R : Type} [Field F] [CharZero F]
    [NontriviallyNormedField Ω] [Field R] {res : Ω → R} (hs : ResidueLaws res)
    (j : AlgebraicClosure F →+* Ω) (x : AlgebraicClosure F)
    (hx : ∀ g : AG F, g x = x → ∀ a : AG F, g (a x) = a x)
    (hb : ∀ g : AG F, ‖j (g x)‖ ≤ 1)
    (hi : ∀ g g' : AG F, res (j (g x)) = res (j (g' x)) → g x = g' x) :
    ∃ B : Finset F, (∀ b ∈ B, ‖j (inc b)‖ ≤ 1) ∧
      ∀ {Ω' R' : Type} [NontriviallyNormedField Ω'] [Field R'] {res' : Ω' → R'},
        ResidueLaws res' → ∀ (j' : AlgebraicClosure F →+* Ω') (q : R →+* R'),
        (∀ b ∈ B, ‖j' (inc b)‖ ≤ 1 ∧ res' (j' (inc b)) = q (res (j (inc b)))) →
        ∃ γ : AG F, ∀ g : AG F, ‖j' (γ (g x))‖ ≤ 1 ∧ res' (j' (γ (g x))) = q (res (j (g x))) := by
  classical
  let P := minpoly F x
  let Q := P.map inc
  let T := Q.roots.toFinset
  have halg := Algebra.IsAlgebraic.isAlgebraic (R := F) x
  have hm : Q.Monic := (minpoly.monic halg.isIntegral).map _
  have hroot (y) (hy : y ∈ Q.roots) : ∃ a : AG F, a x = y :=
    minpoly.exists_algEquiv_of_root' halg (mem_aroots'.mp hy).2
  have hT (a : AG F) : a x ∈ T := by
    apply Multiset.mem_toFinset.mpr
    exact mem_aroots'.mpr ⟨hm.ne_zero, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have hP : ∀ n, ‖j (Q.coeff n)‖ ≤ 1 := by
    apply coeff_bound_of_roots j hs.ultrametric hm (IsAlgClosed.splits Q)
    intro z hz
    obtain ⟨a, rfl⟩ := hroot z hz
    exact hb a
  have he (z : T) : ∃ U : F[X], U.aeval x = z.val ∧ ∀ n, ‖j (inc (U.coeff n))‖ ≤ 1 := by
    obtain ⟨a, ha⟩ := hroot _ (Multiset.mem_toFinset.mp z.property)
    rw [← ha]
    exact bounded_orbit_representative hs j x hx hb hi a
  choose U hU hUb using he
  let S := insert P (Finset.univ.image U)
  let B := insert 0 (S.biUnion fun p => p.support.image p.coeff)
  have hmem (p : F[X]) (hp : p ∈ S) (n : ℕ) : p.coeff n ∈ B := by
    by_cases hn : n ∈ p.support
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨p, hp, Finset.mem_image_of_mem p.coeff hn⟩)
    · rw [notMem_support_iff.mp hn]
      exact Finset.mem_insert_self _ _
  refine ⟨B, ?_, ?_⟩
  · intro b h
    rcases Finset.mem_insert.mp h with rfl | h
    · simp
    obtain ⟨p, hp, hcoeff⟩ := Finset.mem_biUnion.mp h
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hcoeff
    rcases Finset.mem_insert.mp hp with rfl | h
    · simpa only [Q, coeff_map] using hP n
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
      exact hUb z n
  intro Ω' R' _ _ res' hs' j' q hj
  have hcoeff (p : F[X]) (hp : p ∈ S) (n : ℕ) :
      ‖j' ((p.map inc).coeff n)‖ ≤ 1 ∧
        res' (j' ((p.map inc).coeff n)) = q (res (j ((p.map inc).coeff n))) := by
    rw [coeff_map]
    exact hj _ (hmem _ hp n)
  have hc := hcoeff P (Finset.mem_insert_self _ _)
  have heval : Q.eval x = 0 := by
    rw [show Q = P.map inc from rfl, eval_map_algebraMap]
    exact minpoly.aeval F x
  obtain ⟨y, hy, hyb, hye⟩ := match_eval_root hs hs' j j' q Q hm (IsAlgClosed.splits Q) hP
    (fun n => (hc n).1) (fun n => (hc n).2) (hb 1) heval
  obtain ⟨γ, rfl⟩ := hroot _ hy
  refine ⟨γ, fun a => ?_⟩
  let z : T := ⟨a x, hT a⟩
  have hcu := hcoeff (U z) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem U (Finset.mem_univ z)))
  have h := match_eval hs hs' j j' q ((U z).map inc)
    (fun n => by rw [coeff_map]; exact hUb z n)
    (fun n => (hcu n).1) (fun n => (hcu n).2) (hb 1) hyb hye
  change ‖j' (((U z).map inc).eval (γ x))‖ ≤ 1 ∧
    res' (j' (((U z).map inc).eval (γ x))) = q (res (j (((U z).map inc).eval x))) at h
  rw [eval_map_algebraMap, eval_map_algebraMap, aeval_algHom_apply, hU] at h
  exact h

end WL

end WLDiscAlignment

section WLDiscDescent

/-! Descending a finite amount of Galois data. The finite set of coefficients
is chosen before the receiving field and the embedding. -/

namespace WL

open IntermediateField Polynomial

variable {F : Type} [Field F]

private theorem finite_support_simple {u z : AlgebraicClosure F}
    (hz : z ∈ adjoin F ({u} : Set (AlgebraicClosure F))) :
    ∃ B : Finset F, ∀ {T : Type} [Field T] (i j : AlgebraicClosure F →+* T), i u = j u →
      (∀ b ∈ B, i (inc b) = j (inc b)) → i z = j z := by
  classical
  refine adjoin_induction F (motive := fun z _ => ∃ B : Finset F,
    ∀ {T : Type} [Field T] (i j : AlgebraicClosure F →+* T), i u = j u →
      (∀ b ∈ B, i (inc b) = j (inc b)) → i z = j z) ?_ ?_ ?_ ?_ ?_ hz
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨∅, fun _ _ hu _ => hu⟩
  · intro a
    exact ⟨{a}, fun _ _ _ h => h a (Finset.mem_singleton_self _)⟩
  · rintro x y _ _ ⟨B, hB⟩ ⟨C, hC⟩
    refine ⟨B ∪ C, ?_⟩
    intro T _ i j hu h
    rw [map_add, map_add, hB i j hu (fun b hb => h _ (Finset.mem_union_left _ hb)),
      hC i j hu (fun b hb => h _ (Finset.mem_union_right _ hb))]
  · rintro x _ ⟨B, hB⟩
    refine ⟨B, ?_⟩
    intro T _ i j hu h
    rw [map_inv₀, map_inv₀, hB i j hu h]
  · rintro x y _ _ ⟨B, hB⟩ ⟨C, hC⟩
    refine ⟨B ∪ C, ?_⟩
    intro T _ i j hu h
    rw [map_mul, map_mul, hB i j hu (fun b hb => h _ (Finset.mem_union_left _ hb)),
      hC i j hu (fun b hb => h _ (Finset.mem_union_right _ hb))]

private theorem finite_root_test (u : AlgebraicClosure F) :
    ∃ B : Finset F, ∀ {T : Type} [Field T] (i j : AlgebraicClosure F →+* T),
      (∀ b ∈ B, j (inc b) = i (inc b)) → ∃ a : AG F, j u = i (a u) := by
  classical
  let P := minpoly F u
  let Q := P.map inc
  refine ⟨P.support.image P.coeff, ?_⟩
  intro T _ i j h
  have he : Q.map i = Q.map j := by
    ext n
    simp only [Q, coeff_map]
    by_cases hn : n ∈ P.support
    · exact (h _ (Finset.mem_image_of_mem P.coeff hn)).symm
    · rw [notMem_support_iff.mp hn, map_zero, map_zero, map_zero]
  have hu := Algebra.IsAlgebraic.isAlgebraic (R := F) u
  have hm : Q.Monic := (minpoly.monic hu.isIntegral).map _
  have hr : j u ∈ (Q.map i).roots := by
    rw [he, mem_roots (hm.map j).ne_zero, IsRoot.def, eval_map_apply,
      show Q = P.map inc from rfl, eval_map_algebraMap, show P = minpoly F u from rfl,
      minpoly.aeval, map_zero]
  rw [(IsAlgClosed.splits Q).roots_map_of_injective i.injective] at hr
  obtain ⟨y, hy, heq⟩ := Multiset.mem_map.mp hr
  obtain ⟨a, rfl⟩ := minpoly.exists_algEquiv_of_root' hu (mem_aroots'.mp hy).2
  exact ⟨a, heq.symm⟩

theorem finite_match [CharZero F] (S : Finset (AlgebraicClosure F)) :
    ∃ B : Finset F, ∀ {T : Type} [Field T] (i j : AlgebraicClosure F →+* T),
      (∀ b ∈ B, j (inc b) = i (inc b)) → ∃ a : AG F, ∀ z ∈ S, j z = i (a z) := by
  classical
  let J := adjoin F (S : Set (AlgebraicClosure F))
  obtain ⟨u, hu⟩ := Field.exists_primitive_element F J
  have he : adjoin F ({(u : AlgebraicClosure F)} : Set _) = J := by
    rw [← lift_adjoin_simple F J u, hu, lift_top]
  have hz (z : S) : z.val ∈ adjoin F ({(u : AlgebraicClosure F)} : Set _) :=
    he.ge (subset_adjoin _ _ z.property)
  choose C hC using fun z : S => finite_support_simple (hz z)
  obtain ⟨B, hB⟩ := finite_root_test (u : AlgebraicClosure F)
  refine ⟨B ∪ Finset.univ.biUnion C, ?_⟩
  intro T _ i j h
  obtain ⟨a, ha⟩ := hB i j (fun b hb => h b (Finset.mem_union_left _ hb))
  refine ⟨a, fun z hs => hC ⟨z, hs⟩ j (i.comp a.toRingEquiv.toRingHom) ha ?_⟩
  intro b hb
  change j (inc b) = i (a (inc b))
  rw [a.commutes]
  exact h b (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨z, hs⟩, Finset.mem_univ _, hb⟩))

theorem finite_descent [CharZero F] {H : Type} [Group H] (h : AG F →* H)
    (x : AlgebraicClosure F) (hx : ∀ g, h g = 1 → g x = x)
    (hsep : ∀ g : AG F, g x = x → h g = 1) (S : Finset (AlgebraicClosure F)) :
    ∃ B : Finset F, ∀ {K : Type} [Field K] (i : AlgebraicClosure F →+* AlgebraicClosure K),
      (∀ b ∈ B, i (inc b) ∈ Set.range inc) →
      ∃ f : AG K →* H, IsLocallyConstant f ∧ ∀ g, ∃ a : AG F, h a = f g ∧
        (∀ z ∈ S, g (i z) = i (a z)) ∧ (∀ b : AG F, g (i (b x)) = i (a (b x))) := by
  classical
  let T := ((minpoly F x).aroots (AlgebraicClosure F)).toFinset
  have hT (b : AG F) : b x ∈ T := by
    apply Multiset.mem_toFinset.mpr
    rw [mem_aroots, aeval_algHom_apply, minpoly.aeval, map_zero]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), rfl⟩
  obtain ⟨B, hB⟩ := finite_match (S ∪ T)
  refine ⟨B, ?_⟩
  intro K _ i hi
  have he (g : AG K) : ∃ a : AG F, ∀ z ∈ S ∪ T, g (i z) = i (a z) := by
    apply hB i (g.toRingEquiv.toRingHom.comp i)
    intro b hb
    obtain ⟨c, hc⟩ := hi b hb
    change g (i (inc b)) = i (inc b)
    rw [← hc, g.commutes]
  choose a ha using he
  have horb (g : AG K) (b : AG F) : g (i (b x)) = i (a g (b x)) :=
    ha g _ (Finset.mem_union_right _ (hT b))
  have h0 (g : AG K) : g (i x) = i (a g x) := horb g 1
  have hm (g g' : AG K) : h (a (g * g')) = h (a g) * h (a g') := by
    rw [← map_mul]
    apply (orbit_eq_iff_kernel (fun b => ⟨hsep b, hx b⟩) _ _).mp
    apply i.injective
    rw [← h0, AlgEquiv.mul_apply, h0, horb, AlgEquiv.mul_apply]
  let f := MonoidHom.mk' (fun g => h (a g)) hm
  refine ⟨f, (locally_constant_iff_open_ker f).mpr ?_, fun g =>
    ⟨a g, rfl, fun z hz => ha g z (Finset.mem_union_left _ hz), horb g⟩⟩
  refine Subgroup.isOpen_mono ?_ (stabilizer_isOpen_of_isIntegral (K := K) (i x))
  intro g hg
  exact hsep _ (i.injective ((h0 g).symm.trans hg))

end WL

end WLDiscDescent

section WLDiscRealizeData

/-! Assemble finite tests for descent, identification of the orbit under
reduction, and a common open subset for the resulting finite cover. -/

namespace WL.GoodReduction

open Polynomial

variable {p : ℕ} {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {red : M → k}
variable [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
variable [Algebra V Ω] [IsAlgClosure V Ω] {D : GaussData red V Ω}
variable {E H Z : Type} [Field E] [Algebra (PowerSeries k) E] [Group H] [Group Z]
variable {θ : AG E →* H} {q : H →* Z} (G : GoodReduction p D θ q)

structure Tests (B A : Finset (RatFunc M)) : Prop where
  bounded : ∀ b ∈ B, ‖D.b b‖ ≤ 1
  coeff : ∀ n, (minpoly (RatFunc M) G.x).coeff n ∈ B
  unit : let P := minpoly (RatFunc M) G.x
         let δ := P.resultant P.derivative
         δ ≠ 0 ∧ δ ∈ B ∧ δ⁻¹ ∈ B
  align : ∀ {Ω' : Type} [NontriviallyNormedField Ω'] {res : Ω' → AlgebraicClosure E},
    ResidueLaws res → ∀ j' : RL M →+* Ω',
    (∀ b ∈ B, ‖j' (inc b)‖ ≤ 1 ∧ res (j' (inc b)) = G.j (D.res (D.j (inc b)))) →
    ∃ γ : AG (RatFunc M), ∀ g : AG (RatFunc M),
      ‖j' (γ (g G.x))‖ ≤ 1 ∧ res (j' (γ (g G.x))) = G.j (D.res (D.j (g G.x)))
  descend : ∀ {K : Type} [Field K] (i : RL M →+* AlgebraicClosure K),
    (∀ a ∈ A, i (inc a) ∈ Set.range inc) →
    ∃ f : AG K →* H, ∀ g, ∃ a : AG (RatFunc M), G.h a = f g ∧
      (∀ z ∈ tameCoordinates G.y G.e, g (i z) = i (a z)) ∧
      ∀ b : AG (RatFunc M), g (i (b G.x)) = i (a (b G.x))

theorem tests [CharZero M] : ∃ B A, G.Tests B A := by
  classical
  have hsep (g : AG (RatFunc M)) (hg : g G.x = G.x) : G.h g = 1 := by
    rw [← map_one G.h, ← G.separate]
    exact congrArg (fun x => D.res (D.j x)) hg
  have hnorm (g : AG (RatFunc M)) (hg : g G.x = G.x) (a : AG (RatFunc M)) :
      g (a G.x) = a G.x :=
    orbit_eq_of_kernel G.fixed (g := g * a) (by rw [map_mul, hsep _ hg, one_mul])
  have hi (g t : AG (RatFunc M))
      (he : D.res (D.j (g G.x)) = D.res (D.j (t G.x))) : g G.x = t G.x :=
    orbit_eq_of_kernel G.fixed ((G.separate _ _).mp he)
  obtain ⟨A, ha⟩ := finite_descent G.h G.x G.fixed hsep (tameCoordinates G.y G.e)
  obtain ⟨S, hb, hs⟩ := orbit_alignment D.laws D.j G.x hnorm G.bounded hi
  obtain ⟨hc, hu⟩ := D.resultant_unit G.x G.bounded hi
  let P := minpoly (RatFunc M) G.x
  let δ := P.resultant P.derivative
  let B := insert δ (insert δ⁻¹ (insert 0 ((P.support.image P.coeff) ∪ S)))
  have hsub : S ⊆ B := fun b h =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ h)))
  have hδ : ‖D.b δ‖ = 1 := hu
  have hne : δ ≠ 0 := by
    intro h
    rw [h, map_zero, norm_zero] at hδ
    exact zero_ne_one hδ
  refine ⟨B, A, ?_, ?_, ⟨hne, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, ?_, ?_⟩
  · intro b h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hδ.le
    rcases Finset.mem_insert.mp h with rfl | h
    · rw [map_inv₀, norm_inv, hδ, inv_one]
    rcases Finset.mem_insert.mp h with rfl | h
    · simp
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h
      exact hc n
    · rw [← D.norm_j]
      exact hb _ h
  · intro n
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    by_cases h : n ∈ P.support
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem P.coeff h))
    · exact Finset.mem_insert.mpr (Or.inl (notMem_support_iff.mp h))
  · intro Ω' _ res hl j' h
    exact hs hl j' G.j (fun b hb => h b (hsub hb))
  · intro K _ i h
    obtain ⟨f, _, hf⟩ := ha i h
    exact ⟨f, hf⟩

end WL.GoodReduction

end WLDiscRealizeData
