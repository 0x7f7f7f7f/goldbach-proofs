import Mathlib
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.RationalApproximation

section WLActResidue

/-! Automorphisms preserve the equivalence relation defining the residue field. -/
namespace WL

structure ResidueLaws {Ω L : Type} [NontriviallyNormedField Ω] [Field L] (res : Ω → L) : Prop where
  ultrametric : ∀ x y : Ω, ‖x+y‖ ≤ max ‖x‖ ‖y‖
  zero_iff : ∀ x : Ω, ‖x‖ ≤ 1 → (res x = 0 ↔ ‖x‖ < 1)
  operations : ∀ x y : Ω, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    res (x+y) = res x + res y ∧ res (x*y) = res x * res y
  onto : ∀ a : L, ∃ x : Ω, ‖x‖ ≤ 1 ∧ res x = a

namespace ResidueLaws

variable {V Ω L : Type} [NontriviallyNormedField V] [CompleteSpace V]
    [NontriviallyNormedField Ω] [Algebra V Ω] [IsAlgClosure V Ω]
    [Field L] {res : Ω → L} (R : ResidueLaws res)

include R

theorem bounded_add {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x+y‖ ≤ 1 :=
  (R.ultrametric _ _).trans (max_le hx hy)

theorem res_zero : res 0 = 0 :=
  (R.zero_iff _ (by simp)).mpr (by simp)

theorem res_one : res 1 = 1 := by
  obtain ⟨x,hx,he⟩ := R.onto 1
  have h := (R.operations 1 x (by simp) hx).2
  rw [one_mul, he, mul_one] at h
  exact h.symm

theorem equal_iff {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    res x = res y ↔ ‖x-y‖ < 1 := by
  have hb : ‖x-y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact R.bounded_add hx (by rwa [norm_neg])
  have ha := (R.operations (x-y) y hb hy).1
  rw [sub_add_cancel] at ha
  rw [← R.zero_iff _ hb, ← sub_eq_zero, ← eq_sub_of_add_eq ha.symm]

theorem induce_hom (hV : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖) (t : Ω ≃ₐ[V] Ω) :
    ∃ f : L →+* L, ∀ x : Ω, ‖x‖ ≤ 1 → res (t x) = f (res x) := by
  choose rep hr he using R.onto
  let ψ : L → L := fun a => res (t (rep a))
  have hb (a) : ‖t (rep a)‖ ≤ 1 := by rw [aut_norm hV]; exact hr a
  have hψ (x : Ω) (hx : ‖x‖ ≤ 1) : res (t x) = ψ (res x) := by
    apply (R.equal_iff (by rwa [aut_norm hV t x]) (hb (res x))).mpr
    rw [← map_sub, aut_norm hV]
    exact (R.equal_iff hx (hr _)).mp (he _).symm
  have hψ0 : ψ 0 = 0 := by
    have h := hψ 0 (by simp)
    rw [map_zero, R.res_zero] at h
    exact h.symm
  have hψ1 : ψ 1 = 1 := by
    have h := hψ 1 (by simp)
    rw [map_one, R.res_one] at h
    exact h.symm
  have hψa (a b : L) : ψ (a+b) = ψ a + ψ b := by
    have h := hψ (rep a + rep b) (R.bounded_add (hr a) (hr b))
    rw [map_add, (R.operations _ _ (hb a) (hb b)).1,
      (R.operations _ _ (hr a) (hr b)).1, he, he] at h
    exact h.symm
  have hψm (a b : L) : ψ (a*b) = ψ a * ψ b := by
    have h := hψ (rep a * rep b) (by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hr a)).trans (hr b))
    rw [map_mul, (R.operations _ _ (hb a) (hb b)).2,
      (R.operations _ _ (hr a) (hr b)).2, he, he] at h
    exact h.symm
  let f : L →+* L :=
    { toFun := ψ
      map_zero' := hψ0
      map_one' := hψ1
      map_add' := hψa
      map_mul' := hψm }
  exact ⟨f,hψ⟩

theorem induce_group {E : Type} [Field E] [Algebra E L]
    (hV : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖)
    (hfix : ∀ f : L →+* L, (∀ x : V, ‖algebraMap V Ω x‖ ≤ 1 →
      f (res (algebraMap V Ω x)) = res (algebraMap V Ω x)) →
        ∀ a : E, f (algebraMap E L a) = algebraMap E L a) :
    ∃ ν : (Ω ≃ₐ[V] Ω) →* (L ≃ₐ[E] L), ∀ t x, ‖x‖ ≤ 1 → res (t x) = ν t (res x) := by
  have h (t : Ω ≃ₐ[V] Ω) : ∃ u : L ≃ₐ[E] L, ∀ x, ‖x‖ ≤ 1 → res (t x) = u (res x) := by
    obtain ⟨f,hf⟩ := R.induce_hom hV t
    have hc : ∀ a : E, f (algebraMap E L a) = algebraMap E L a := by
      apply hfix f
      intro x hx
      rw [← hf _ hx, t.commutes]
    let u : L →ₐ[E] L := { f with commutes' := hc }
    have hs : Function.Surjective f := by
      intro a
      obtain ⟨x,hx,rfl⟩ := R.onto a
      have hy : ‖t.symm x‖ ≤ 1 := by rwa [aut_norm hV]
      exact ⟨res (t.symm x), by rw [← hf _ hy, t.apply_symm_apply]⟩
    exact ⟨AlgEquiv.ofBijective u ⟨f.injective,hs⟩,hf⟩
  choose u hu using h
  have hm (a b : Ω ≃ₐ[V] Ω) : u (a*b) = u a * u b := by
    apply AlgEquiv.ext
    intro y
    obtain ⟨x,hx,rfl⟩ := R.onto y
    have hb : ‖b x‖ ≤ 1 := by rwa [aut_norm hV]
    rw [AlgEquiv.mul_apply, ← hu _ _ hx, ← hu _ _ hx, ← hu _ _ hb]
    rfl
  exact ⟨MonoidHom.mk' u hm,hu⟩

end ResidueLaws
end WL

end WLActResidue

section WLActUnit

/-! Reduction separates roots with the same prime-to-characteristic power. -/
namespace WL.ResidueLaws

variable {Ω L : Type} [NontriviallyNormedField Ω] [Field L]
    {res : Ω → L} (R : ResidueLaws res)

include R

theorem unit_ne {x : Ω} (hx : ‖x‖ = 1) : res x ≠ 0 :=
  fun h => hx.not_lt ((R.zero_iff x hx.le).mp h)

theorem power {x : Ω} (hx : ‖x‖ = 1) (n : ℕ) : res (x^n) = res x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, R.res_one]
  | succ n ih =>
    have hb : ‖x ^ n‖ ≤ 1 := by simp [norm_pow,hx]
    rw [pow_succ, pow_succ, (R.operations _ _ hb hx.le).2, ih]

private theorem geom_eval {x : Ω} (hx : ‖x‖ = 1) (hr : res x = 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, x ^ i‖ ≤ 1 ∧ res (∑ i ∈ Finset.range n, x ^ i) = (n : L) := by
  induction n with
  | zero => simp [R.res_zero]
  | succ n ih =>
    have hb : ‖x ^ n‖ ≤ 1 := by simp [norm_pow,hx]
    rw [Finset.sum_range_succ]
    refine ⟨R.bounded_add ih.1 hb, ?_⟩
    rw [(R.operations _ _ ih.1 hb).1, ih.2, R.power hx, hr, one_pow, Nat.cast_succ]

theorem res_nat (n : ℕ) : res (n : Ω) = (n : L) := by
  simpa using (R.geom_eval norm_one R.res_one n).2

theorem unity_eq {n : ℕ} (hn : (n : L) ≠ 0) {x : Ω} (hx : ‖x‖ = 1)
    (hr : res x = 1) (he : x ^ n = 1) : x = 1 := by
  by_contra h
  have hm : (∑ i ∈ Finset.range n, x ^ i) * (x - 1) = 0 := by
    rw [geom_sum_mul, he, sub_self]
  have hz := (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr h)
  have hu := (R.geom_eval hx hr n).2
  rw [hz, R.res_zero] at hu
  exact hn hu.symm

theorem power_inj {n : ℕ} (hn : (n : L) ≠ 0) {x y : Ω} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : x^n = y^n) (hr : res x = res y) : x = y := by
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
  have hb : ‖x/y‖ = 1 := by rw [norm_div,hx,hy,div_one]
  have hu : res (x/y) = 1 := by
    apply mul_right_cancel₀ (R.unit_ne hy)
    rw [one_mul, ← (R.operations _ _ hb.le hy.le).2, div_mul_cancel₀ _ hy0, hr]
  have hm : (x/y)^n = 1 := by rw [div_pow, he, div_self (pow_ne_zero n hy0)]
  exact (div_eq_one_iff_eq hy0).mp (R.unity_eq hn hb hu hm)

end WL.ResidueLaws

end WLActUnit

section WLActFibre

/-! Reduction on a fibre of a prime-to-characteristic power map. -/
namespace WL

theorem norm_of_power {Ω : Type} [NontriviallyNormedField Ω] {n : ℕ} (hn : 0 < n)
    {x : Ω} (h : ‖x^n‖ = 1) : ‖x‖ = 1 := by
  rw [norm_pow] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn.ne').mp h

namespace ResidueLaws

open Polynomial

private theorem count_roots {F : Type} [Field F] [IsAlgClosed F]
    {n : ℕ} (hn : (n : F) ≠ 0) {a : F} (ha : a ≠ 0) :
    (nthRootsFinset n a).card = n := by
  classical
  have hsep := separable_X_pow_sub_C a hn ha
  rw [nthRootsFinset_def, nthRoots, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]

theorem lift_power {Ω L F : Type} [NontriviallyNormedField Ω] [Field L] [Field F]
    [IsAlgClosed F] [IsAlgClosed L] {res : Ω → L} (R : ResidueLaws res) (j : F →+* Ω)
    {n : ℕ} (hn : 0 < n) (hnL : (n : L) ≠ 0) {a : F} (ha : ‖j a‖ = 1)
    {y : L} (hy : y ^ n = res (j a)) :
    ∃ x : F, x^n = a ∧ res (j x) = y := by
  classical
  have hnF : (n : F) ≠ 0 := by
    intro he
    have h := congrArg (fun x => res (j x)) he
    change res (j (n : F)) = res (j 0) at h
    rw [map_natCast, R.res_nat, map_zero, R.res_zero] at h
    exact hnL h
  have haF : a ≠ 0 := by
    intro h
    rw [h,map_zero,norm_zero] at ha
    exact zero_ne_one ha
  let f : F → L := fun x => res (j x)
  let s := nthRootsFinset n a
  let t := nthRootsFinset n (f a)
  have hroot (x : F) (hx : x ∈ s) : j x ^ n = j a := by
    rw [← map_pow, (mem_nthRootsFinset hn a).mp hx]
  have hnorm (x : F) (hx : x ∈ s) : ‖j x‖ = 1 :=
    norm_of_power hn (by rw [hroot x hx, ha])
  have hfinj : Set.InjOn f ↑s := by
    intro x hx z hz he
    exact j.injective (R.power_inj hnL (hnorm x hx) (hnorm z hz)
      ((hroot x hx).trans (hroot z hz).symm) he)
  have hsub : s.image f ⊆ t := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    apply (mem_nthRootsFinset hn (f a)).mpr
    change (res (j x)) ^ n = res (j a)
    rw [← R.power (hnorm x hx), hroot x hx]
  have he : s.image f = t := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hfinj]
    exact le_of_eq ((count_roots hnL (R.unit_ne ha)).trans (count_roots hnF haF).symm)
  have hy' : y ∈ s.image f := by
    rw [he]
    exact (mem_nthRootsFinset hn (f a)).mpr hy
  obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp hy'
  exact ⟨x,(mem_nthRootsFinset hn a).mp hx,hxy⟩

end ResidueLaws
end WL

end WLActFibre

section WLSeriesComplete

/-! Completeness for finite modules and for an ideal whose power is an ideal
of definition. A separated local ring with principal maximal ideal generated
by a non-nilpotent element is a domain. -/

namespace WL

open AdicCompletion

theorem complete_finite {B : Type} [CommRing B] [IsNoetherianRing B]
    (I : Ideal B) [IsAdicComplete I B] (M : Type) [AddCommGroup M] [Module B M]
    [Module.Finite B M] : IsAdicComplete I M := by
  let e := (TensorProduct.lid B M).symm.trans
    (TensorProduct.congr (ofLinearEquiv I B) (LinearEquiv.refl B M))
  have h : ⇑(of I M) = (ofTensorProduct I M) ∘ e := by
    funext x
    have h1 : of I B 1 = 1 := by
      have hh := map_one (algebraMap B (AdicCompletion I B))
      rw [AdicCompletion.algebraMap_apply,map_one] at hh
      exact hh
    simp [e,ofTensorProduct_tmul,h1]
  apply of_bijective_iff.mp
  rw [h]
  exact (ofTensorProduct_bijective_of_finite_of_isNoetherian I M).comp e.bijective

theorem complete_span_nat {B : Type} [CommRing B] [IsNoetherianRing B] (p : ℕ)
    [IsAdicComplete (Ideal.span {(p : B)}) B] (T : Type) [CommRing T] [Algebra B T]
    [Module.Finite B T] : IsAdicComplete (Ideal.span {(p : T)}) T := by
  have h := (IsAdicComplete.map_algebraMap_iff (Ideal.span {(p : B)}) T (S := T)).mpr
    (complete_finite _ T)
  simpa only [Ideal.map_span,Set.image_singleton,map_natCast] using h

open Submodule in
theorem complete_of_power {T : Type} [CommRing T] (I : Ideal T) {a : ℕ} (ha : 0 < a)
    (hc : IsAdicComplete (I ^ a) T) : IsAdicComplete I T := by
  rw [isAdicComplete_iff,isHausdorff_iff,isPrecomplete_iff] at hc ⊢
  simp only [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,sub_zero,← pow_mul] at hc ⊢
  constructor
  · exact fun x hx => hc.1 x fun n => hx (a*n)
  · intro f hf
    obtain ⟨x,hx⟩ := hc.2 (fun n => f (a*n)) (fun h => hf (Nat.mul_le_mul_left _ h))
    refine ⟨x,fun n => ?_⟩
    have hna := Nat.le_mul_of_pos_left n ha
    rw [← sub_add_sub_cancel _ (f (a*n)) _]
    exact (I ^ n).add_mem (hf hna) (Ideal.pow_le_pow_right hna (hx n))

open Submodule in
theorem principal_domain {T : Type} [CommRing T] [IsLocalRing T] (a : T)
    (ha : IsLocalRing.maximalIdeal T = Ideal.span {a})
    (hs : IsHausdorff (Ideal.span {a}) T) (hn : ∀ n : ℕ, a ^ n ≠ 0) : IsDomain T := by
  classical
  rw [isHausdorff_iff] at hs
  simp only [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,sub_zero,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hs
  have factor (x : T) (hx : x ≠ 0) : ∃ (n : ℕ) (u : T), IsUnit u ∧ x = a ^ n * u := by
    have hf : ∃ n : ℕ, ¬ a ^ n ∣ x := by
      by_contra! h
      exact hx (hs x h)
    have h0 : Nat.find hf ≠ 0 := by
      intro h
      have hh := Nat.find_spec hf
      simp [h] at hh
    let n := Nat.find hf - 1
    have he : Nat.find hf = n + 1 := by unfold n; omega
    have hd : a ^ n ∣ x := by
      by_contra h
      exact (Nat.find_min hf (show n < Nat.find hf by omega)) h
    obtain ⟨u,hu⟩ := hd
    refine ⟨n,u,?_,hu⟩
    rw [← IsLocalRing.notMem_maximalIdeal,ha,Ideal.mem_span_singleton]
    rintro ⟨b,hb⟩
    apply Nat.find_spec hf
    exact ⟨b,hu.trans (by rw [hb,he,pow_succ,mul_assoc])⟩
  have : NoZeroDivisors T := by
    constructor
    intro x y h
    by_contra! hne
    obtain ⟨i,u,hu,rfl⟩ := factor x hne.1
    obtain ⟨j,v,hv,rfl⟩ := factor y hne.2
    rw [mul_mul_mul_comm,← pow_add] at h
    exact hn _ ((hu.mul hv).mul_left_eq_zero.mp h)
  exact NoZeroDivisors.to_isDomain T

end WL

end WLSeriesComplete

section WLSeriesLocal

/-! An integral domain integral over a complete noetherian local ring
with finite residue field is local. For a finite algebra we lift the
idempotents of its finite special fibre. The general case follows by
applying the finite case to one element at a time. -/

namespace WL
open Polynomial

private theorem idempotent_power {M : Type} [Monoid M] [Finite M] (x : M) :
    ∃ k : ℕ, 0 < k ∧ (x ^ k) ^ 2 = x ^ k := by
  obtain ⟨m,n,hmn,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => x ^ n) fun _ => Set.mem_univ _
  let d := n-m
  have hd : 0 < d := Nat.sub_pos_of_lt hmn
  have h : x^m * x^d = x^m := by rw [← pow_add,Nat.add_sub_of_le hmn.le]; exact he.symm
  have hp (a : ℕ) : x^m * (x^d)^a = x^m := by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ,← mul_assoc,ih,h]
  let k := d * (m+1)
  have hk : m+1 ≤ k := Nat.le_mul_of_pos_left _ hd
  have hx : x^m * x^k = x^m := by rw [show k = d * (m+1) from rfl,pow_mul,hp]
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
  refine ⟨k,by omega,?_⟩
  have ha' : x^k = x^a * x^m := by rw [← pow_add,add_comm,← ha]
  rw [sq,ha',mul_assoc,← ha',hx]
  exact ha'.symm

private theorem lift_idempotent {A : Type} [CommRing A] [IsDomain A] (I : Ideal A)
    [IsAdicComplete I A] (a : A)
    (ha : (Ideal.Quotient.mk I a)^2 = Ideal.Quotient.mk I a) :
    Ideal.Quotient.mk I a = 0 ∨ Ideal.Quotient.mk I a = 1 := by
  let f : A[X] := X^2 - X
  have hf : f.Monic := monic_X_pow_sub (by rw [degree_X]; norm_num)
  have he : f.eval a ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [f,eval_sub,eval_pow,eval_X,map_sub,map_pow,ha,sub_self]
  have hd : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a)) := by
    have hid : (2 * Ideal.Quotient.mk I a - 1)^2 = 1 := by
      linear_combination 4 * ha
    unfold f
    rw [derivative_sub,derivative_X_pow,derivative_X,show 2 - 1 = (1 : ℕ) from rfl,pow_one,eval_sub,
      eval_mul,eval_C,eval_X,eval_one,map_sub,map_mul,map_natCast,map_one]
    exact IsUnit.of_mul_eq_one _ (by rw [← sq]; exact hid)
  obtain ⟨b,hb,hab⟩ := HenselianRing.is_henselian f hf a he hd
  rw [← Ideal.Quotient.eq] at hab
  rw [← hab]
  have h : b * (b-1) = 0 := by
    unfold f at hb
    rw [IsRoot.def,eval_sub,eval_pow,eval_X,sq] at hb
    rw [mul_sub,mul_one,hb]
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (by rw [h,map_zero])
  · exact Or.inr (by rw [sub_eq_zero.mp h,map_one])

theorem local_of_finite_reduction {A : Type} [CommRing A] [IsDomain A] (I : Ideal A)
    [IsAdicComplete I A] [Finite (A ⧸ I)] : IsLocalRing A := by
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson I)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  obtain ⟨n,hn,he⟩ := idempotent_power (Ideal.Quotient.mk I a)
  rw [← map_pow] at he
  rcases lift_idempotent I (a^n) he with h|h
  · rw [map_pow] at h
    right
    rw [← isUnit_map_iff (Ideal.Quotient.mk I),map_sub,map_one]
    exact (show IsNilpotent (Ideal.Quotient.mk I a) from ⟨n,h⟩).isUnit_one_sub
  · have hu : IsUnit (a^n) := by rw [← isUnit_map_iff (Ideal.Quotient.mk I),h]; exact isUnit_one
    exact Or.inl (isUnit_of_dvd_unit (dvd_pow_self _ hn.ne') hu)

theorem finite_special_fibre {W : Type} [CommRing W] (I : Ideal W) [Finite (W ⧸ I)]
    (A : Type) [CommRing A] [Algebra W A] [Module.Finite W A] :
    Finite (A ⧸ I.map (algebraMap W A)) := by
  let J := I.map (algebraMap W A)
  have h : I ≤ J.under W := Ideal.le_comap_map
  have : Finite (W ⧸ J.under W) := Finite.of_surjective _ (Ideal.Quotient.factor_surjective h)
  exact Module.finite_of_finite (W ⧸ J.under W)

theorem local_finite {W : Type} [CommRing W] [IsNoetherianRing W] (I : Ideal W)
    [IsAdicComplete I W] [Finite (W ⧸ I)]
    (A : Type) [CommRing A] [IsDomain A] [Algebra W A] [Module.Finite W A] :
    IsLocalRing A := by
  have := finite_special_fibre I A
  have := (IsAdicComplete.map_algebraMap_iff I A (S := A)).mpr (complete_finite I A)
  exact local_of_finite_reduction (I.map (algebraMap W A))

theorem local_integral {W : Type} [CommRing W] [IsNoetherianRing W] (I : Ideal W)
    [IsAdicComplete I W] [Finite (W ⧸ I)]
    (A : Type) [CommRing A] [IsDomain A] [Algebra W A] [Algebra.IsIntegral W A] :
    IsLocalRing A := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  let S := Algebra.adjoin W ({a} : Set A)
  have : IsLocalRing S := local_finite I S
  let x : S := ⟨a,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with h|h
  · exact Or.inl (h.map S.val)
  · exact Or.inr (h.map S.val)

end WL

end WLSeriesLocal

section WLActMixed

/-! Matching finitely many reduced roots of unity, together with a parameter root.
The finite ring generated by these roots over the complete coefficient ring
is local. Thus its two reductions factor through a common residue field. -/
namespace WL

section Residue

open IsLocalRing

variable {B A k M : Type} [CommRing B] [CommRing A] [IsLocalRing A]
    [Algebra B A] [Algebra.IsIntegral B A] [Field k] [Field M]

private theorem common_kernel (r : B →+* k) (hr : Function.Surjective r)
    (i : k →+* M) (f : A →+* M) (hf : ∀ b, f (algebraMap B A b) = i (r b)) :
    RingHom.ker f = maximalIdeal A ∧ (maximalIdeal A).under B = RingHom.ker r := by
  have he : (RingHom.ker f).under B = RingHom.ker r := by
    ext b
    change f (algebraMap B A b) = 0 ↔ r b = 0
    rw [hf,map_eq_zero_iff i i.injective]
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have h : RingHom.ker f = maximalIdeal A := by
    apply eq_maximalIdeal
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := B)
    rw [he]
    exact RingHom.ker_isMaximal_of_surjective r hr
  exact ⟨h,h ▸ he⟩

private theorem common_residue (r : B →+* k) (hr : Function.Surjective r)
    (i : k →+* M) (f f' : A →+* M)
    (hf : ∀ b, f (algebraMap B A b) = i (r b))
    (hf' : ∀ b, f' (algebraMap B A b) = i (r b)) :
    ∃ (a : k →+* ResidueField A) (j j' : ResidueField A →+* M),
      (∀ x, j (residue A x) = f x) ∧ (∀ x, j' (residue A x) = f' x) ∧
      (∀ b, j (a b) = i b) ∧ ∀ b, j' (a b) = i b := by
  obtain ⟨h,he⟩ := common_kernel r hr i f hf
  have h' := (common_kernel r hr i f' hf').1
  let j : ResidueField A →+* M := Ideal.Quotient.lift _ f fun _ hx => h.symm.le hx
  let j' : ResidueField A →+* M := Ideal.Quotient.lift _ f' fun _ hx => h'.symm.le hx
  let a₀ : (B ⧸ RingHom.ker r) →+* ResidueField A :=
    Ideal.Quotient.lift _ ((residue A).comp (algebraMap B A)) fun _ hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (he.symm.le hx)
  let a := a₀.comp (RingHom.quotientKerEquivOfSurjective hr).symm.toRingHom
  have ha (b : B) : a (r b) = residue A (algebraMap B A b) := by
    change a₀ ((RingHom.quotientKerEquivOfSurjective hr).symm (r b)) = _
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨a,j,j',fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro b
    obtain ⟨b,rfl⟩ := hr b
    rw [ha]
    exact hf b
  · intro b
    obtain ⟨b,rfl⟩ := hr b
    rw [ha]
    exact hf' b

end Residue

section Matching

variable {B k A E : Type} [CommRing B] [Field k] [Finite k] [Field E]
    [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]

private theorem simultaneous {L : Type} [Field L] [Algebra k L]
    (j j' : L →+* AlgebraicClosure E)
    (hj : ∀ b : k, j (algebraMap k L b) = inc (algebraMap (PowerSeries k) E (PowerSeries.C b)))
    (hj' : ∀ b : k, j' (algebraMap k L b) = inc (algebraMap (PowerSeries k) E (PowerSeries.C b)))
    {n : ℕ} (hn : n ≠ 0) {u v : AlgebraicClosure E}
    (hu : u ^ n = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (hv : v ^ n = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    {I : Type} [Finite I] (c : I → L) (hc : ∀ i, IsIntegral k (c i)) :
    ∃ g : AG E, g u = v ∧ ∀ i, g (j (c i)) = j' (c i) := by
  obtain ⟨b,hb,hgen⟩ := finite_constants k c hc
  obtain ⟨g,hgu,hgb⟩ := match_pair j j' hj hj' hn hu hv b hb
  refine ⟨g,hgu,fun i => ?_⟩
  rcases hgen i with hi|⟨m,hm⟩
  · rw [hi,map_zero,map_zero,map_zero]
  · rw [← hm,map_pow,map_pow,map_pow,hgb]

private theorem simultaneous_reduction [CommRing A] [IsLocalRing A] [Algebra B A]
    [Algebra.IsIntegral B A] (r : B →+* k) (hr : Function.Surjective r)
    (f f' : A →+* AlgebraicClosure E)
    (hf : ∀ b, f (algebraMap B A b) = inc (algebraMap (PowerSeries k) E (PowerSeries.C (r b))))
    (hf' : ∀ b, f' (algebraMap B A b) = inc (algebraMap (PowerSeries k) E (PowerSeries.C (r b))))
    {n : ℕ} (hn : n ≠ 0) {u v : AlgebraicClosure E}
    (hu : u ^ n = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (hv : v ^ n = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    {I : Type} [Finite I] (c : I → A) (hc : ∀ i, ∃ m : ℕ, 0 < m ∧ c i^m = 1) :
    ∃ g : AG E, g u = v ∧ ∀ i, g (f (c i)) = f' (c i) := by
  let i := inc.comp ((algebraMap (PowerSeries k) E).comp PowerSeries.C)
  obtain ⟨a,j,j',hj,hj',ha,ha'⟩ := common_residue r hr i f f' hf hf'
  let _ : Algebra k (IsLocalRing.ResidueField A) := a.toAlgebra
  let c₀ := fun i => IsLocalRing.residue A (c i)
  have hc₀ (i : I) : IsIntegral k (c₀ i) := by
    obtain ⟨m,hm,he⟩ := hc i
    apply IsIntegral.of_pow hm
    unfold c₀
    rw [← map_pow,he,map_one]
    exact isIntegral_one
  obtain ⟨g,hg,hc'⟩ := simultaneous (k := k) j j' ha ha' hn hu hv c₀ hc₀
  refine ⟨g,hg,fun i => ?_⟩
  rw [← hj,← hj']
  exact hc' i

end Matching

section Constants

variable {B k L E Ω M : Type} [CommRing B] [IsNoetherianRing B] [Field k] [Finite k] [Field L]
    [Algebra B L] [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    [NontriviallyNormedField Ω] [Field M] {res : Ω → M}
    {I : Type} [Finite I]

omit [IsNoetherianRing B] [Finite I] in
private theorem unity_reduction (R : ResidueLaws res) (q : M →+* AlgebraicClosure E)
    (j : L →+* Ω) (hb : ∀ b, ‖j (algebraMap B L b)‖ ≤ 1)
    (c : I → L) (hc : ∀ i, ∃ m : ℕ, 0 < m ∧ c i^m = 1) :
    ∃ f : Algebra.adjoin B (Set.range c) →+* AlgebraicClosure E,
      ∀ x, f x = q (res (j x)) := by
  let A := Algebra.adjoin B (Set.range c)
  have ht (x : L) (hx : x ∈ A) : ‖j x‖ ≤ 1 := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨m,hm,he⟩ := hc i
      exact (norm_of_power hm (x := j (c i)) (by rw [← map_pow,he,map_one,norm_one])).le
    | algebraMap b => exact hb b
    | add x y _ _ hx hy =>
      rw [map_add]
      exact R.bounded_add hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul,norm_mul]
      exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (by rw [one_mul]; exact hy)
  let f : A →+* M := {
    toFun := fun x => res (j x)
    map_one' := by change res (j 1) = _; rw [map_one,R.res_one]
    map_zero' := by change res (j 0) = _; rw [map_zero,R.res_zero]
    map_add' := fun x y => by
      change res (j (x.val+y.val)) = _
      rw [map_add,(R.operations _ _ (ht _ x.property) (ht _ y.property)).1]
    map_mul' := fun x y => by
      change res (j (x.val*y.val)) = _
      rw [map_mul,(R.operations _ _ (ht _ x.property) (ht _ y.property)).2]
  }
  exact ⟨q.comp f, fun _ => rfl⟩

private theorem match_unity (r : B →+* k) (hr : Function.Surjective r)
    [IsAdicComplete (RingHom.ker r) B] (R : ResidueLaws res) (q : M →+* AlgebraicClosure E)
    (j j' : L →+* Ω)
    (hb : ∀ b, ‖j (algebraMap B L b)‖ ≤ 1 ∧
      q (res (j (algebraMap B L b))) = inc (algebraMap (PowerSeries k) E (PowerSeries.C (r b))))
    (hb' : ∀ b, j' (algebraMap B L b) = j (algebraMap B L b))
    {n : ℕ} (hn : n ≠ 0) {u v : AlgebraicClosure E}
    (hu : u ^ n = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (hv : v ^ n = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (c : I → L) (hc : ∀ i, ∃ m : ℕ, 0 < m ∧ c i^m = 1) :
    ∃ g : AG E, g u = v ∧ ∀ i, g (q (res (j (c i)))) = q (res (j' (c i))) := by
  let A := Algebra.adjoin B (Set.range c)
  let d : I → A := fun i => ⟨c i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have hd (i : I) : ∃ m : ℕ, 0 < m ∧ d i^m = 1 := by
    obtain ⟨m,hm,he⟩ := hc i
    exact ⟨m,hm,Subtype.ext he⟩
  have : Module.Finite B A := by
    apply Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range c)
    rintro _ ⟨i,rfl⟩
    obtain ⟨m,hm,he⟩ := hc i
    apply IsIntegral.of_pow hm
    rw [he]
    exact isIntegral_one
  have : Finite (B ⧸ RingHom.ker r) :=
    Finite.of_injective _ (RingHom.quotientKerEquivOfSurjective hr).injective
  have : IsLocalRing A := local_finite (RingHom.ker r) A
  obtain ⟨f,hf⟩ := unity_reduction R q j (fun b => (hb b).1) c hc
  obtain ⟨f',hf'⟩ := unity_reduction R q j' (B := B)
    (fun b => by rw [hb']; exact (hb b).1) c hc
  have he (b) : f (algebraMap B A b) =
      inc (algebraMap (PowerSeries k) E (PowerSeries.C (r b))) :=
    (hf _).trans (hb b).2
  have he' (b) : f' (algebraMap B A b) =
      inc (algebraMap (PowerSeries k) E (PowerSeries.C (r b))) := by
    rw [hf']
    change q (res (j' (algebraMap B L b))) = _
    rw [hb']
    exact (hb b).2
  obtain ⟨g,hg,hg'⟩ := simultaneous_reduction r hr f f' he he' hn hu hv d hd
  refine ⟨g,hg,fun i => ?_⟩
  have h := hg' i
  rw [hf,hf'] at h
  exact h

end Constants

theorem root_coordinates {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
    {I : Type} [Finite I] {z : L} (hz : z ≠ 0)
    (x : I → L) (hx : ∀ i, IsRootData p z (x i)) :
    ∃ n : ℕ, 0 < n ∧ ¬p ∣ n ∧ ∀ u : L, u^n = z →
      ∃ (c : I → L) (a : I → ℕ), (∀ i, c i^n = 1) ∧ ∀ i, c i * u^(a i) = x i := by
  let := Fintype.ofFinite I
  choose d hd hdp h using hx
  let n := ∏ i, d i
  have hp : Nat.Prime p := Fact.out
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hd i).ne'
  have hpn : Nat.Coprime p n :=
    Nat.Coprime.prod_right fun i _ => hp.coprime_iff_not_dvd.mpr (hdp i)
  refine ⟨n,Nat.pos_of_ne_zero hn,hp.coprime_iff_not_dvd.mp hpn,?_⟩
  intro u hu
  have hu0 : u ≠ 0 := by
    intro h
    rw [h,zero_pow hn] at hu
    exact hz hu.symm
  have aux (i : I) : ∃ b : L, ∃ a : ℕ, b^n = 1 ∧ b * u^a = x i := by
    have hdiv : d i ∣ n := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    obtain ⟨a,ha⟩ := hdiv
    rcases h i with hi|hi
    · exact ⟨x i,0,by rw [ha,pow_mul,hi,one_pow],by rw [pow_zero,mul_one]⟩
    have hpow : (x i/u^a)^(d i) = 1 := by
      rw [div_pow,hi,← pow_mul,mul_comm,← ha,hu,div_self hz]
    exact ⟨x i/u^a,a,by rw [ha,pow_mul,hpow,one_pow],div_mul_cancel₀ _ (pow_ne_zero _ hu0)⟩
  choose b a hb he using aux
  exact ⟨b,a,hb,he⟩

section Finite

variable {B k L E Ω M : Type} [CommRing B] [IsNoetherianRing B] [Field k] [Finite k] [Field L]
    [Algebra B L] [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    [NontriviallyNormedField Ω] [Field M] {res : Ω → M}

private theorem mixed_family {p : ℕ} [Fact p.Prime] [IsAlgClosed L]
    (r : B →+* k) (hr : Function.Surjective r) [IsAdicComplete (RingHom.ker r) B]
    (R : ResidueLaws res) (q : M →+* AlgebraicClosure E) (j j' : L →+* Ω)
    (hb : ∀ b, ‖j (algebraMap B L b)‖ ≤ 1 ∧
      q (res (j (algebraMap B L b))) = inc (algebraMap (PowerSeries k) E (PowerSeries.C (r b))))
    (hb' : ∀ b, j' (algebraMap B L b) = j (algebraMap B L b))
    {z : L} (hz : ‖j z‖ = 1)
    (hzw : q (res (j z)) = inc (algebraMap (PowerSeries k) E PowerSeries.X)) (hz' : j' z = j z)
    {I : Type} [Finite I] (x : I → L) (hx : ∀ i, IsRootData p z (x i)) :
    ∃ g : AG E, ∀ i, g (q (res (j (x i)))) = q (res (j' (x i))) := by
  have hz0 : z ≠ 0 := by
    intro he
    rw [he,map_zero,norm_zero] at hz
    exact zero_ne_one hz
  obtain ⟨n,hn,_,h⟩ := root_coordinates hz0 x hx
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z hn
  obtain ⟨c,a,hc,ha⟩ := h u hu
  have hj (t : L →+* Ω) (ht : t z = j z) :
      ‖t u‖ = 1 ∧ (q (res (t u))) ^ n = inc (algebraMap (PowerSeries k) E PowerSeries.X) := by
    have hunit := norm_of_power hn (x := t u) (by rw [← map_pow,hu,ht,hz])
    exact ⟨hunit,by rw [← map_pow,← R.power hunit,← map_pow,hu,ht,hzw]⟩
  have he (t : L →+* Ω) (ht : t z = j z) (i : I) :
      q (res (t (x i))) = q (res (t (c i))) * q (res (t u)) ^ a i := by
    have hunit := (hj t ht).1
    have hc' := norm_of_power hn (x := t (c i)) (by rw [← map_pow,hc,map_one,norm_one])
    have hb' : ‖t u ^ a i‖ ≤ 1 := by simp [norm_pow,hunit]
    rw [← ha i,map_mul,map_pow,(R.operations _ _ hc'.le hb').2,R.power hunit,map_mul,map_pow]
  obtain ⟨g,hgu,hgc⟩ := match_unity r hr R q j j' hb hb' hn.ne'
    (hj j rfl).2 (hj j' hz').2 c (fun i => ⟨n,hn,hc i⟩)
  refine ⟨g,fun i => ?_⟩
  rw [he j rfl,he j' hz',map_mul,map_pow,hgu,hgc]

end Finite

private theorem mixed_transport {p : ℕ} [Fact p.Prime] {B k K E T Ω : Type}
    [CommRing B] [IsNoetherianRing B] [IsAdicComplete (Ideal.span {(p : B)}) B]
    [Field k] [Finite k] [Field K] [Field T] [NontriviallyNormedField Ω]
    [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (r : B →+* k) (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p : B)})
    (ι : B →+* K) (z : K) (j : AlgebraicClosure K →+* Ω) (res : Ω → AlgebraicClosure T)
    (R : ResidueLaws res) (q : AlgebraicClosure T →+* AlgebraicClosure E)
    (π : AG E →* AG T) (hπ : ∀ g x, g (q x) = q (π g x))
    (hB : ∀ b, ‖j (inc (ι b))‖ ≤ 1 ∧
      q (res (j (inc (ι b)))) = inc (algebraMap (PowerSeries k) E (PowerSeries.C (r b))))
    (hz : ‖j (inc z)‖ = 1) (hzw : q (res (j (inc z))) = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (h : AG K) : ∃ g : AG T, RootAgree p z (res ∘ j) h g := by
  let L := AlgebraicClosure K
  let _ : Algebra B L := (inc.comp ι).toAlgebra
  have : IsAdicComplete (RingHom.ker r) B := by rw [hk]; infer_instance
  let j' := j.comp h.toRingEquiv.toRingHom
  have hj' (x : K) : j' (inc x) = j (inc x) := congrArg j (h.commutes x)
  let U := {x : L // IsRootData p (inc z) x}
  let C (x : U) : Set (AG E) := {g | g (q (res (j x))) = q (res (j' x))}
  have hclosed (x : U) : IsClosed (C x) := by
    apply isOpen_compl_iff.mp
    exact (GaloisCohomology.isLocallyConstant_galois_apply (K := E) (q (res (j x))))
      {y | y ≠ q (res (j' x))}
  have := compact_gal E (AlgebraicClosure E)
  have hfin (s : Finset U) : (⋂ x ∈ s, C x).Nonempty := by
    obtain ⟨g,hg⟩ := mixed_family r hr R q j j' hB (fun b => hj' (ι b)) hz hzw
      (hj' z) (fun x : s => x.val.val) (fun x => x.val.property)
    exact ⟨g,Set.mem_iInter₂.mpr (fun i hi => hg ⟨i,hi⟩)⟩
  obtain ⟨g,hg⟩ := CompactSpace.iInter_nonempty hclosed hfin
  refine ⟨π g,fun x hx => q.injective ?_⟩
  rw [← hπ]
  exact Set.mem_iInter.mp hg (⟨x,hx⟩ : U)

theorem mixed_series (p : ℕ) [Fact p.Prime] (B k K E Ω : Type)
    [CommRing B] [IsNoetherianRing B] [IsAdicComplete (Ideal.span {(p : B)}) B]
    [Field k] [Finite k] [Field K] [NontriviallyNormedField Ω]
    [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (r : B →+* k) (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p : B)})
    (ι : B →+* K) (z : K) (j : AlgebraicClosure K →+* Ω) (res : Ω → AlgebraicClosure E)
    (R : ResidueLaws res)
    (hB : ∀ b, ‖j (inc (ι b))‖ ≤ 1 ∧
      res (j (inc (ι b))) = inc (algebraMap (PowerSeries k) E (PowerSeries.C (r b))))
    (hz : ‖j (inc z)‖ = 1) (hzw : res (j (inc z)) = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (h : AG K) : ∃ g : AG E, RootAgree p z (res ∘ j) h g :=
  mixed_transport r hr hk ι z j res R (RingHom.id _) (MonoidHom.id _) (fun _ _ => rfl) hB hz hzw h

theorem mixed_rat (p : ℕ) [Fact p.Prime] (B k K Ω : Type)
    [CommRing B] [IsNoetherianRing B] [IsAdicComplete (Ideal.span {(p : B)}) B]
    [Field k] [Finite k] [Field K] [NontriviallyNormedField Ω]
    (r : B →+* k) (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p : B)})
    (ι : B →+* K) (z : K) (j : AlgebraicClosure K →+* Ω) (res : Ω → AlgebraicClosure (RatFunc k))
    (R : ResidueLaws res)
    (hB : ∀ b, ‖j (inc (ι b))‖ ≤ 1 ∧ res (j (inc (ι b))) = inc (RatFunc.C (r b)))
    (hz : ‖j (inc z)‖ = 1) (hzw : res (j (inc z)) = inc (RatFunc.X : RatFunc k))
    (h : AG K) : ∃ g : AG (RatFunc k), RootAgree p z (res ∘ j) h g := by
  obtain ⟨q,hqC,hqX,π,hπ⟩ := rational_pair k (FractionRing (PowerSeries k))
  exact mixed_transport r hr hk ι z j res R q π hπ
    (fun b => ⟨(hB b).1,(congrArg q (hB b).2).trans (hqC (r b))⟩)
    hz ((congrArg q hzw).trans hqX) h

end WL

end WLActMixed

section WLActTests

/-! Finite tame tests and independent choices of the parameter and constant conjugates. -/
namespace WL

section Tests

variable {p : ℕ} [Fact p.Prime] {F E H Z : Type} [Field F] [Field E] [Group H] [Group Z]

theorem tame_tests {z : F} (hz : z ≠ 0) (f : AG F →* Z) (hf : IsLocallyConstant f)
    (hk : wild p z ≤ f.ker) :
    ∃ S : Finset (AlgebraicClosure F), (∀ x ∈ S, IsRootData p (inc z) x) ∧
      ∀ g h : AG F, (∀ x ∈ S, g x = h x) → f g = f h := by
  classical
  let T := {x : AlgebraicClosure F // IsRootData p (inc z) x}
  let C (x : T) : Set (AG F) := {g | g x.val ≠ x.val}
  have ho (x : T) : IsOpen (C x) :=
    (GaloisCohomology.isLocallyConstant_galois_apply (K := F) x.val) {y | y ≠ x.val}
  have hc : (f.ker : Set (AG F))ᶜ ⊆ ⋃ x, C x := by
    intro g hg
    by_contra h
    apply hg
    apply hk
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0,map_zero]
    by_contra hne
    have ht := (isRootData_iff ((map_ne_zero inc).mpr hz)).mpr ⟨hx,hx0⟩
    exact h (Set.mem_iUnion.mpr ⟨⟨x,ht⟩,hne⟩)
  have := compact_gal F (AlgebraicClosure F)
  have hcpt := ((locally_constant_iff_open_ker f).mp hf).isClosed_compl.isCompact
  obtain ⟨s,hs⟩ := hcpt.elim_finite_subcover C ho hc
  refine ⟨s.image Subtype.val,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact i.property
  · intro g h he
    have hm : h⁻¹ * g ∈ f.ker := by
      by_contra hne
      obtain ⟨x,hx,hne'⟩ := Set.mem_iUnion₂.mp (hs hne)
      apply hne'
      change h.symm (g x.val) = x.val
      rw [he _ (Finset.mem_image_of_mem _ hx),h.symm_apply_apply]
    symm
    simpa only [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] using hm

theorem rational_tests {k : Type} [Field k] [Algebra (PowerSeries k) E]
    (j : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E)
    (hjX : j (inc (RatFunc.X : RatFunc k)) = inc (algebraMap (PowerSeries k) E PowerSeries.X))
    (π : AG E →* AG (RatFunc k)) (θ : AG E →* H) (honto : Function.Surjective θ)
    (θ₀ : AG (RatFunc k) →* H) (hθ₀ : IsLocallyConstant θ₀)
    (hθπ : ∀ g, θ₀ (π g) = θ g)
    (ht : ∀ h, ∃ g : AG E, θ g = θ₀ h ∧
      ∀ x, SpecialRoot p (inc (RatFunc.X : RatFunc k)) x → g (j x) = j (h x))
    (q : H →* Z) (hq : Function.Surjective q)
    (hk : wild p (algebraMap (PowerSeries k) E PowerSeries.X) ≤ (q.comp θ).ker) :
    Function.Surjective (q.comp θ₀) ∧ IsLocallyConstant (q.comp θ₀) ∧
    ∃ S : Finset (AlgebraicClosure (RatFunc k)),
      (∀ x ∈ S, IsRootData p (inc (RatFunc.X : RatFunc k)) x) ∧
      ∀ g h : AG (RatFunc k), (∀ x ∈ S, g x = h x) → q (θ₀ g) = q (θ₀ h) := by
  have hsur : Function.Surjective θ₀ := by
    intro x
    obtain ⟨g,rfl⟩ := honto x
    exact ⟨π g,hθπ g⟩
  refine ⟨hq.comp hsur,hθ₀.comp q,?_⟩
  apply tame_tests RatFunc.X_ne_zero (q.comp θ₀) (hθ₀.comp q)
  intro h hh
  obtain ⟨g,hg,hg'⟩ := ht h
  change q (θ₀ h) = 1
  rw [← hg]
  apply hk
  intro y hy
  obtain ⟨x,hx,rfl⟩ := special_surj hjX y hy
  rw [hg' x hx,hh x hx]

end Tests

theorem rational_transitive {k L : Type} [Field k] [Field L] [Algebra k L]
    (j j' : L →+* AlgebraicClosure (RatFunc k))
    (hj : ∀ b : k, j (algebraMap k L b) = inc (RatFunc.C b))
    (hj' : ∀ b : k, j' (algebraMap k L b) = inc (RatFunc.C b))
    {e : ℕ} (he : e ≠ 0) {y y' : AlgebraicClosure (RatFunc k)}
    (hy : y^e = inc (RatFunc.X : RatFunc k)) (hy' : y'^e = inc (RatFunc.X : RatFunc k))
    (η : L) (hη : IsIntegral k η) :
    ∃ g : AG (RatFunc k), g y = y' ∧ g (j η) = j' η := by
  obtain ⟨q,hqC,hqX,π,hπ⟩ := rational_pair k (FractionRing (PowerSeries k))
  obtain ⟨g,hg,hg'⟩ := match_pair (k := k) (q.comp j) (q.comp j')
    (fun b => (congrArg q (hj b)).trans (hqC b)) (fun b => (congrArg q (hj' b)).trans (hqC b))
    he (u := q y) (v := q y') (by rw [← map_pow,hy,hqX]) (by rw [← map_pow,hy',hqX]) η hη
  refine ⟨π g,q.injective ?_,q.injective ?_⟩
  · rw [← hπ,hg]
  · rw [← hπ]
    exact hg'

theorem card_frobenius {k L : Type} [Field k] [Finite k] [Field L] [Algebra k L]
    (i : ℕ) : ∃ j : L →+* L, (∀ x, j x = x^(Nat.card k ^ i)) ∧
      ∀ b, j (algebraMap k L b) = algebraMap k L b := by
  let := Fintype.ofFinite k
  let j := FiniteField.frobeniusAlgHom k L ^ i
  refine ⟨j.toRingHom,?_,j.commutes⟩
  intro x
  change ⇑(FiniteField.frobeniusAlgHom k L ^ i) x = _
  rw [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,Nat.card_eq_fintype_card]

open Polynomial in
theorem rational_frobenius {k : Type} [Field k] [Finite k]
    {e : ℕ} (he : e ≠ 0) {y y' : AlgebraicClosure (RatFunc k)}
    (hy : y^e = inc (RatFunc.X : RatFunc k)) (hy' : y'^e = inc (RatFunc.X : RatFunc k))
    {d : ℕ} (hd : 0 < d) (η : AlgebraicClosure (RatFunc k))
    (hη : η^(Nat.card k ^ d) = η) (i : ℕ) :
    ∃ g : AG (RatFunc k), g y = y' ∧ g η = η^(Nat.card k ^ i) := by
  let L := AlgebraicClosure (RatFunc k)
  let _ : Algebra k L := (inc.comp (RatFunc.C : k →+* RatFunc k)).toAlgebra
  obtain ⟨j,hj,hj'⟩ := card_frobenius (k := k) (L := L) i
  have hdeg := one_lt_pow₀ (Finite.one_lt_card (α := k)) hd.ne'
  have hi : IsIntegral k η := by
    refine ⟨X^(Nat.card k ^ d)-X,monic_X_pow_sub ?_,?_⟩
    · rw [degree_X]
      exact_mod_cast hdeg
    · rw [eval₂_sub,eval₂_pow,eval₂_X,hη,sub_self]
  rw [← hj η]
  exact rational_transitive (k := k) (RingHom.id _) j (fun _ => rfl) hj' he hy hy' η hi


section Period

open Polynomial

/-- An automorphism fixing the fixed field of a power map acts on each
finite orbit of that power map by a cyclic shift. -/
theorem fixed_power_shift {F L : Type} [Field F] [Field L] [Algebra F L]
    (φ : L →+* L) (q : ℕ) (hφ : ∀ x, φ x = x^q) (g : Gal(L/F))
    (hg : ∀ x, x^q = x → g x = x) {N : ℕ} (hN : 0 < N) {x : L} (hx : x^(q^N) = x) :
    ∃ i < N, g x = x^(q^i) := by
  let f := fun i : ℕ => X - C (x^(q^i))
  let P := ∏ i ∈ Finset.range N, f i
  have hshift : f N = f 0 := by simp only [f,hx,pow_zero,pow_one]
  have hmap : P.map φ = P := by
    have ht (i) : (f i).map φ = f (i+1) := by
      simp only [f,Polynomial.map_sub,map_X,map_C,hφ,pow_succ,← pow_mul]
    unfold P
    simp only [Polynomial.map_prod,ht]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [Finset.prod_range_succ,Finset.prod_range_succ' f,hshift]
  have hfix : P.map g.toRingEquiv.toRingHom = P := by
    ext i
    rw [coeff_map]
    apply hg
    rw [← hφ,← coeff_map,hmap]
  have hroot : P.eval x = 0 := by
    unfold P
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hN) (by simp [f])
  have hgx : P.eval (g x) = 0 := by
    have h := congrArg g.toRingEquiv.toRingHom hroot
    rw [map_zero, ← eval_map_apply, hfix] at h
    exact h
  unfold P at hgx
  rw [eval_prod,Finset.prod_eq_zero_iff] at hgx
  obtain ⟨i,hiN,hi⟩ := hgx
  simp only [f,eval_sub,eval_X,eval_C,sub_eq_zero] at hi
  exact ⟨i,Finset.mem_range.mp hiN,hi⟩

theorem fixed_power_orbit {F L : Type} [Field F] [Field L] [Algebra F L]
    (φ : L →+* L) (q : ℕ) (hφ : ∀ x, φ x = x^q) (g : Gal(L/F))
    (hg : ∀ x, x^q = x → g x = x) {N : ℕ} (hN : 0 < N) {x : L} (hx : x^(q^N) = x) :
    (g ^ N) x = x := by
  obtain ⟨i,_,hi⟩ := fixed_power_shift φ q hφ g hg hN hx
  have hit (n : ℕ) : (g^n) x = x^(q^(n*i)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_pow,hi,← pow_mul,Nat.succ_mul,add_comm,pow_add]
  rw [hit,pow_mul]
  have hpow (m : ℕ) : x^((q^N)^m) = x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,pow_mul,ih,hx]
  exact hpow _

end Period
section Bound

variable {k : Type} [Field k]

def tameFixer (d : ℕ) (y : AlgebraicClosure (RatFunc k)) : Subgroup (AG (RatFunc k)) where
  carrier := {g | g y = y ∧ ∀ b, b^(Nat.card k ^ d) = b → g b = b}
  one_mem' := ⟨rfl,fun _ _ => rfl⟩
  mul_mem' hg hh := ⟨by rw [AlgEquiv.mul_apply,hh.1,hg.1],fun b hb => by
    rw [AlgEquiv.mul_apply,hh.2 b hb,hg.2 b hb]⟩
  inv_mem' {g} hg := by
    constructor
    · apply g.injective
      rw [← AlgEquiv.mul_apply,mul_inv_cancel,AlgEquiv.one_apply,hg.1]
    · intro b hb
      apply g.injective
      rw [← AlgEquiv.mul_apply,mul_inv_cancel,AlgEquiv.one_apply,hg.2 b hb]

private theorem unity_period {p : ℕ} [Fact p.Prime] [Finite k] [CharP k p]
    {e : ℕ} (he : ¬p ∣ e) {d m : ℕ} (hd : d * p^m = Nat.totient e)
    {g : AG (RatFunc k)} (hg : ∀ b, b^(Nat.card k ^ d) = b → g b = b)
    (x : AlgebraicClosure (RatFunc k)) (hx : x^e = 1) :
    (g^(p^m)) x = x := by
  let L := AlgebraicClosure (RatFunc k)
  let _ : Algebra k L := (inc.comp (RatFunc.C : k →+* RatFunc k)).toAlgebra
  obtain ⟨φ,hφ,_⟩ := card_frobenius (k := k) (L := L) d
  have hp : Nat.Prime p := Fact.out
  apply fixed_power_orbit φ _ hφ g hg (pow_pos hp.pos m)
  rw [← pow_mul,hd]
  have hc : (Nat.card k).Coprime e := by
    let := Fintype.ofFinite k
    obtain ⟨s,_,hs⟩ := FiniteField.card k p
    rw [Nat.card_eq_fintype_card,hs]
    exact (hp.coprime_iff_not_dvd.mpr he).pow_left _
  simpa only [pow_one] using pow_eq_pow_of_modEq (Nat.ModEq.pow_totient hc) hx

theorem rational_p_bound {p : ℕ} [Fact p.Prime] [Finite k] [CharP k p]
    {Z : Type} [Group Z] (f : AG (RatFunc k) →* Z)
    (S : Finset (AlgebraicClosure (RatFunc k)))
    (hs : ∀ x ∈ S, IsRootData p (inc (RatFunc.X : RatFunc k)) x)
    (hf : ∀ g h : AG (RatFunc k), (∀ x ∈ S, g x = h x) → f g = f h) :
    ∃ e d : ℕ, 0 < e ∧ ¬p ∣ e ∧ 0 < d ∧ ¬p ∣ d ∧
      (∀ y : AlgebraicClosure (RatFunc k), y^e = inc (RatFunc.X : RatFunc k) →
        ∀ g h : AG (RatFunc k), g y = h y → (∀ c, c^e = 1 → g c = h c) → f g = f h) ∧
      ∀ y : AlgebraicClosure (RatFunc k), y^e = inc (RatFunc.X : RatFunc k) →
      ∃ U : Subgroup Z, IsPGroup p U ∧ ∀ g : AG (RatFunc k), g y = y →
        (∀ b, b^(Nat.card k ^ d) = b → g b = b) → f g ∈ U := by
  have hz : inc (RatFunc.X : RatFunc k) ≠ 0 := (map_ne_zero inc).mpr RatFunc.X_ne_zero
  obtain ⟨e,he,hpe,h⟩ := root_coordinates hz (fun i : S => i.val) (fun i => hs _ i.property)
  let d := ordCompl[p] (Nat.totient e)
  let m := (Nat.totient e).factorization p
  have ht := (Nat.totient_pos.mpr he).ne'
  have hd : d * p ^ m = Nat.totient e := (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self _ _)
  refine ⟨e,d,he,hpe,Nat.ordCompl_pos p ht,Nat.not_dvd_ordCompl Fact.out ht,?_,?_⟩
  · intro y hy g t hgy hgc
    obtain ⟨c,a,hc,ha⟩ := h y hy
    apply hf
    intro x hx
    let i : S := ⟨x,hx⟩
    change g i.val = t i.val
    rw [← ha i,map_mul,map_mul,map_pow,map_pow,hgy,hgc _ (hc i)]
  intro y hy
  obtain ⟨c,a,hc,ha⟩ := h y hy
  refine ⟨(tameFixer d y).map f,?_,fun g hy' hg => ⟨g,⟨hy',hg⟩,rfl⟩⟩
  apply isPGroup_iff_pow_pow_eq_one.mpr
  rintro ⟨_,g,hg,rfl⟩
  refine ⟨m,Subtype.ext ?_⟩
  change f g ^ (p^m) = 1
  rw [← map_pow,← map_one f]
  apply hf
  intro x hx
  let i : S := ⟨x,hx⟩
  have hcy := unity_period hpe hd (g := g) hg.2 (c i) (hc i)
  have hgy : (g ^ (p ^ m)) y = y := ((tameFixer d y).pow_mem hg _).1
  change (g ^ (p ^ m)) i.val = i.val
  rw [← ha i,map_mul,map_pow,hgy,hcy]

end Bound
end WL

end WLActTests
