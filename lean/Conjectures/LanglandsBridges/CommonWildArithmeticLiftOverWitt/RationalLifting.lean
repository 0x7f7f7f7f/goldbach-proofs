import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.GaussCompletion
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.GaussLifting
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ParameterChanges
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ProfiniteGroups
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.TameTests
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.VerticalAction

section WLActQuotient

/-! Transfer of a finite tame quotient and the two coordinates of a stabilizer. -/
namespace WL

section Descent

variable {p : ℕ} [Fact p.Prime] {K k Ω Z : Type} [Field K] [Field k] [NontriviallyNormedField Ω]
    [Group Z] {z : K} {j : AlgebraicClosure K →+* Ω} {res : Ω → AlgebraicClosure (RatFunc k)}

theorem mixed_quotient (R : RootReduction p z (RatFunc.X : RatFunc k) j res)
    (mix : ∀ h : AG K, ∃ g : AG (RatFunc k), RootAgree p z (res ∘ j) h g)
    (f₀ : AG (RatFunc k) →* Z) (S : Finset (AlgebraicClosure (RatFunc k)))
    (hs : ∀ x ∈ S, IsRootData p (inc (RatFunc.X : RatFunc k)) x)
    (hf₀ : ∀ g h : AG (RatFunc k), (∀ x ∈ S, g x = h x) → f₀ g = f₀ h) :
    ∃ f : AG K →* Z, IsLocallyConstant f ∧
      ∀ h g, RootAgree p z (res ∘ j) h g → f h = f₀ g := by
  choose G hG using mix
  have hz : inc (RatFunc.X : RatFunc k) ≠ 0 := (map_ne_zero inc).mpr RatFunc.X_ne_zero
  have ht (x : S) : ∃ a, IsRootData p (inc z) a ∧ res (j a) = x.val :=
    R.bij.2.2 ((isRootData_iff hz).mp (hs _ x.property))
  choose a ha he using ht
  have heq (h t : AG K) (g g' : AG (RatFunc k))
      (hh : RootAgree p z (res ∘ j) h g) (ht : RootAgree p z (res ∘ j) t g')
      (ha' : ∀ x, h (a x) = t (a x)) : f₀ g = f₀ g' := by
    apply hf₀
    intro x hx
    let i : S := ⟨x,hx⟩
    have eq : (res ∘ j) (a i) = x := he i
    rw [← eq,hh _ (ha i),ht _ (ha i),ha']
  let f : AG K →* Z := MonoidHom.mk' (fun h => f₀ (G h)) (by
    intro h t
    rw [← map_mul]
    apply heq (h*t) (h*t) _ _ (hG _) _ (fun _ => rfl)
    intro x hx
    rw [AlgEquiv.mul_apply,hG t _ hx,hG h _ (hx.gal t),AlgEquiv.mul_apply])
  refine ⟨f,?_,fun h g hg => heq h h _ _ (hG h) hg (fun _ => rfl)⟩
  intro A
  apply isOpen_iff_mem_nhds.mpr
  intro h hh
  let C (x : S) : Set (AG K) := {t | t (a x) = h (a x)}
  have ho (x : S) : IsOpen (C x) :=
    (GaloisCohomology.isLocallyConstant_galois_apply (K := K) (a x)) {b | b = h (a x)}
  refine Filter.mem_of_superset ((isOpen_iInter_of_finite ho).mem_nhds
    (show h ∈ ⋂ x, C x from Set.mem_iInter.mpr fun _ => rfl)) ?_
  intro t ht
  have hef : f t = f h := heq t h _ _ (hG t) (hG h) (fun x => Set.mem_iInter.mp ht x)
  exact Set.mem_preimage.mpr (hef.symm ▸ (Set.mem_preimage.mp hh))

omit [Fact p.Prime] in
theorem primitive_reduction (R : RootReduction p z (RatFunc.X : RatFunc k) j res)
    (hR : ResidueLaws res) {e : ℕ} (he : 0 < e) (hpe : ¬p ∣ e)
    {η : AlgebraicClosure K} (hη : IsPrimitiveRoot η e) : IsPrimitiveRoot (res (j η)) e := by
  have hη' : IsRootData p (inc z) η := ⟨e,he,hpe,Or.inl hη.pow_eq_one⟩
  have hu := R.unit η hη'
  constructor
  · rw [← hR.power hu,← map_pow,hη.pow_eq_one,map_one,hR.res_one]
  · intro m hm
    apply hη.dvd_of_pow_eq_one m
    have h : (η^m)^e = 1 := by rw [← pow_mul,mul_comm,pow_mul,hη.pow_eq_one,one_pow]
    apply R.bij.2.1
    · exact ⟨e,he,hpe,Or.inl h⟩
    · exact ⟨e,he,hpe,Or.inl (one_pow _)⟩
    · change res (j (η^m)) = res (j 1)
      rw [map_pow,hR.power hu,map_one,hR.res_one,hm]

end Descent

section Frobenius

open Polynomial

variable {k : Type} [Field k] [Finite k]

private theorem rat_card_fixed (g : AG (RatFunc k)) (b : AlgebraicClosure (RatFunc k))
    (hb : b ^ Nat.card k = b) : g b = b := by
  let := Fintype.ofFinite k
  let P : Polynomial k := X ^ Fintype.card k - X
  let i := inc.comp (RatFunc.C : k →+* RatFunc k)
  have hs : P.Splits := by
    rw [splits_iff_card_roots]
    unfold P
    rw [natDegree_X_pow_sub_X Fintype.one_lt_card,FiniteField.roots_X_pow_card_sub_X,
      ← Finset.card_def,Finset.card_univ]
  have he : (P.map i).IsRoot b := by
    rw [Nat.card_eq_fintype_card] at hb
    simp [IsRoot.def,P,hb]
  obtain ⟨x,rfl⟩ := hs.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card) he
  exact g.commutes _

theorem rational_shift (g : AG (RatFunc k)) {d : ℕ} (hd : 0 < d)
    (b : AlgebraicClosure (RatFunc k)) (hb : b ^ (Nat.card k ^ d) = b) :
    ∃ i < d, g b = b ^ (Nat.card k ^ i) := by
  let L := AlgebraicClosure (RatFunc k)
  let _ : Algebra k L := (inc.comp (RatFunc.C : k →+* RatFunc k)).toAlgebra
  obtain ⟨φ,hφ,_⟩ := card_frobenius (k := k) (L := L) 1
  simp only [pow_one] at hφ
  exact fixed_power_shift φ _ hφ g (rat_card_fixed g) hd hb

theorem primitive_pow_card {L : Type} [Field L] {q : ℕ} (hq : 1 < q) {d : ℕ} (hd : 0 < d)
    {b : L} (hb : IsPrimitiveRoot b (q ^ d - 1)) : b^(q^d) = b := by
  have hq' := (one_lt_pow₀ hq hd.ne').le
  calc
    b^(q^d) = b^(q^d-1+1) := by rw [Nat.sub_add_cancel hq']
    _ = b := by rw [pow_succ,hb.pow_eq_one,one_mul]

theorem primitive_fixed {F L : Type} [Field F] [Field L] [Algebra F L] {q : ℕ} (hq : 1 < q)
    {d n : ℕ} (hd : 0 < d) (hn : n ∣ d) {b : L} (hb : IsPrimitiveRoot b (q ^ d - 1))
    {g : Gal(L/F)} (hg : g b = b) (x : L) (hx : x ^ (q^n) = x) : g x = x := by
  by_cases h : x = 0
  · rw [h,map_zero]
  have hpow (m : ℕ) : x^((q^n)^m) = x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,pow_mul,ih,hx]
  have hd' := one_lt_pow₀ hq hd.ne'
  have : NeZero (q^d - 1) := ⟨by omega⟩
  have hx' : x ^ (q^d - 1) = 1 := by
    apply mul_right_cancel₀ h
    rw [one_mul,← pow_succ,Nat.sub_add_cancel hd'.le]
    obtain ⟨m,rfl⟩ := hn
    rw [pow_mul,hpow]
  obtain ⟨i,_,rfl⟩ := hb.eq_pow_of_pow_eq_one hx'
  rw [map_pow,hg]

theorem primitive_frobenius_inj {L : Type} [Field L] {q : ℕ} (hq : 1 < q)
    {d : ℕ} {b : L} (hb : IsPrimitiveRoot b (q^d - 1)) :
    Function.Injective (fun i : Fin d => b ^ (q^i.val)) := by
  intro i j h
  have h1 := Nat.pow_lt_pow_right hq i.isLt
  have h2 := Nat.pow_lt_pow_right hq j.isLt
  have h3 := pow_pos (Nat.zero_lt_of_lt hq) i.val
  have h4 := pow_pos (Nat.zero_lt_of_lt hq) j.val
  have hb0 : b ≠ 0 := (hb.isUnit (by omega)).ne_zero
  have h' : b^(q^i.val-1) = b^(q^j.val-1) := by
    apply mul_right_cancel₀ hb0
    rw [← pow_succ,← pow_succ,Nat.sub_add_cancel h3,Nat.sub_add_cancel h4]
    exact h
  have h'' := hb.pow_inj (by omega) (by omega) h'
  apply Fin.ext
  apply Nat.pow_right_injective hq
  change q ^ i.val = q ^ j.val
  omega

end Frobenius

section Coordinates

open Polynomial

variable {K L : Type} [Field K] [Field L] [IsAlgClosed L]

private theorem coordinate_count {e : ℕ} (he : 0 < e) (heL : (e : L) ≠ 0)
    {x : L} (hx : x ≠ 0) : Nat.card {u : L // u^e = x} = e := by
  classical
  let s := nthRootsFinset e x
  have hs : {u : L | u^e = x} = ↑s := by
    ext u
    exact (mem_nthRootsFinset he x).symm
  change Nat.card ↥{u : L | u^e = x} = e
  rw [hs,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  have hsep := separable_X_pow_sub_C x heL hx
  unfold s
  rw [nthRootsFinset_def,nthRoots,Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_X_pow_sub_C]

omit [IsAlgClosed L] [Field L] in
theorem pair_coset_iff (y η : AlgebraicClosure K) (r : AlgebraicClosure K → L)
    {T : Set (AlgebraicClosure K)} (hr : Set.InjOn r T)
    (hy : ∀ g : AG K, g y ∈ T) (hη : ∀ g : AG K, g η ∈ T)
    (U : Subgroup (AG K)) (hU : ∀ g : AG K, g ∈ U ↔ g y = y ∧ g η = η)
    (g h : AG K) :
    (g : AG K ⧸ U) = h ↔ r (g y) = r (h y) ∧ r (g η) = r (h η) := by
  rw [QuotientGroup.eq,hU]
  have a (x) (hx : ∀ g : AG K, g x ∈ T) :
      (g⁻¹ * h) x = x ↔ r (g x) = r (h x) := by
    constructor
    · intro he
      have hw := congrArg g he
      rw [← AlgEquiv.mul_apply,mul_inv_cancel_left] at hw
      exact congrArg r hw.symm
    · intro he
      change g.symm (h x) = x
      rw [← hr (hx g) (hx h) he,g.symm_apply_apply]
  rw [a _ hy,a _ hη]

private theorem pair_index {e d q : ℕ} (he : 0 < e) (heL : (e : L) ≠ 0) (hq : 1 < q)
    {x b : L} (hx : x ≠ 0) (hb : IsPrimitiveRoot b (q^d-1))
    (U : Subgroup (AG K)) (Y A : AG K → L)
    (heq : ∀ g h : AG K, (g : AG K ⧸ U) = h ↔ Y g = Y h ∧ A g = A h)
    (horbit : ∀ g, Y g ^ e = x ∧ ∃ i < d, A g = b^(q^i))
    (hall : ∀ y, y^e = x → ∀ i : ℕ, ∃ g, Y g = y ∧ A g = b^(q^i)) : U.index = e*d := by
  let T := {u : L // u^e = x} × Fin d
  choose G hG hA using fun t : T => hall t.1.val t.1.property t.2.val
  let a : T → AG K ⧸ U := fun t => G t
  have hinj : Function.Injective a := by
    intro i j h
    obtain ⟨hy,ha⟩ := (heq _ _).mp h
    rw [hG,hG] at hy
    rw [hA,hA] at ha
    exact Prod.ext (Subtype.ext hy) (primitive_frobenius_inj hq hb ha)
  have hsur : Function.Surjective a := by
    intro c
    refine QuotientGroup.induction_on c ?_
    intro g
    obtain ⟨hy,i,hi,hb'⟩ := horbit g
    let t : T := (⟨Y g,hy⟩,⟨i,hi⟩)
    exact ⟨t,(heq _ _).mpr ⟨hG t,(hA t).trans hb'.symm⟩⟩
  rw [Subgroup.index_eq_card,← Nat.card_congr (Equiv.ofBijective a ⟨hinj,hsur⟩)]
  unfold T
  rw [Nat.card_prod,Nat.card_fin,coordinate_count he heL hx]

end Coordinates

section Stabilizer

variable {p : ℕ} [Fact p.Prime] {k K Ω Δ Z : Type} [Field k] [Finite k] [CharP k p]
    [Field K] [NontriviallyNormedField Ω] [Group Δ] [Group Z]
    {z : K} {j : AlgebraicClosure K →+* Ω} {res : Ω → AlgebraicClosure (RatFunc k)}

theorem cardinal_prime_to (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k]
    [CharP k p] {d : ℕ} (hd : 0 < d) : ¬p ∣ Nat.card k ^ d - 1 := by
  let := Fintype.ofFinite k
  have h : p ∣ Nat.card k := by
    obtain ⟨n,_,hn⟩ := FiniteField.card k p
    rw [Nat.card_eq_fintype_card,hn]
    exact dvd_pow_self _ n.property.ne'
  intro he
  have hi := one_lt_pow₀ (Finite.one_lt_card (α := k)) hd.ne'
  have h1 := Nat.dvd_sub (h.trans (dvd_pow_self _ hd.ne')) he
  rw [Nat.sub_sub_self hi.le] at h1
  exact (Fact.out : Nat.Prime p).not_dvd_one h1

omit [Fact p.Prime] in
private theorem pair_transfer (R : RootReduction p z (RatFunc.X : RatFunc k) j res)
    (mix : ∀ h : AG K, ∃ g : AG (RatFunc k), RootAgree p z (res ∘ j) h g)
    (φ : Δ →* AG K) (ν : Δ →* AG (RatFunc k)) (hν : Function.Surjective ν)
    (hagree : ∀ δ, RootAgree p z (res ∘ j) (φ δ) (ν δ))
    {e d : ℕ} (he : 0 < e) (hpe : ¬p ∣ e) (hd : 0 < d)
    (y η : AlgebraicClosure K) (hy : IsRootData p (inc z) y) (hη : IsRootData p (inc z) η)
    (hy' : (res (j y))^e = inc (RatFunc.X : RatFunc k))
    (hη' : IsPrimitiveRoot (res (j η)) (Nat.card k ^ d - 1))
    (U : Subgroup (AG K)) (hU : ∀ g : AG K, g ∈ U ↔ g y = y ∧ g η = η) :
    U.index = e*d ∧ Function.Surjective (fun δ => (φ δ : AG K ⧸ U)) := by
  let Y := fun g : AG K => (res ∘ j) (g y)
  let A := fun g : AG K => (res ∘ j) (g η)
  let x := inc (RatFunc.X : RatFunc k)
  let b := (res ∘ j) η
  have heq := pair_coset_iff y η (res ∘ j) R.bij.2.1 hy.gal hη.gal U hU
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hb : b ^ (Nat.card k ^ d) = b := primitive_pow_card hq hd hη'
  constructor
  · have : CharP (RatFunc k) p := charP_of_injective_ringHom
      (RatFunc.C : k →+* RatFunc k).injective p
    have hne : (e : AlgebraicClosure (RatFunc k)) ≠ 0 := mt (CharP.cast_eq_zero_iff _ p e).mp hpe
    have hx : x ≠ 0 := (map_ne_zero inc).mpr RatFunc.X_ne_zero
    apply pair_index he hne hq hx hη' U Y A heq
    · intro g
      obtain ⟨h,hh⟩ := mix g
      unfold Y A
      rw [← hh y hy,← hh η hη,← map_pow]
      refine ⟨?_,rational_shift h hd b hb⟩
      change h (res (j y) ^ e) = x
      rw [hy',h.commutes]
    · intro a ha i
      obtain ⟨g,hg,hg'⟩ := rational_frobenius he.ne' hy' ha hd b hb i
      obtain ⟨δ,rfl⟩ := hν g
      exact ⟨φ δ,((hagree δ) y hy).symm.trans hg,((hagree δ) η hη).symm.trans hg'⟩
  · intro c
    refine QuotientGroup.induction_on c ?_
    intro g
    obtain ⟨h,hh⟩ := mix g
    obtain ⟨δ,rfl⟩ := hν h
    exact ⟨δ,(heq _ _).mpr ⟨((hagree δ) y hy).symm.trans (hh y hy),
      ((hagree δ) η hη).symm.trans (hh η hη)⟩⟩


omit [Fact p.Prime] [Finite k] in
private theorem mixed_control (R : RootReduction p z (RatFunc.X : RatFunc k) j res)
    (mix : ∀ h : AG K, ∃ g : AG (RatFunc k), RootAgree p z (res ∘ j) h g)
    (hR : ResidueLaws res) (hz : res (j (inc z)) = inc (RatFunc.X : RatFunc k))
    (f₀ : AG (RatFunc k) →* Z) (f : AG K →* Z)
    (hff : ∀ h g, RootAgree p z (res ∘ j) h g → f h = f₀ g)
    {e : ℕ} (he : 0 < e) (hpe : ¬p ∣ e)
    (hc : ∀ y : AlgebraicClosure (RatFunc k), y^e = inc (RatFunc.X : RatFunc k) →
      ∀ g h : AG (RatFunc k), g y = h y → (∀ c, c^e = 1 → g c = h c) → f₀ g = f₀ h)
    (y : AlgebraicClosure K) (hy : y ^ e = inc z) (g h : AG K) (hgy : g y = h y)
    (hgc : ∀ c, c ^ e = 1 → g c = h c) : f g = f h := by
  obtain ⟨G,hG⟩ := mix g
  obtain ⟨H,hH⟩ := mix h
  have te (x : AlgebraicClosure K) (hx : IsRootData p (inc z) x) (heq : g x = h x) :
      G (res (j x)) = H (res (j x)) :=
    (hG x hx).trans ((congrArg (res ∘ j) heq).trans (hH x hx).symm)
  have ty : IsRootData p (inc z) y := ⟨e,he,hpe,Or.inr hy⟩
  have hy' : res (j y)^e = inc (RatFunc.X : RatFunc k) := by
    rw [← hR.power (R.unit y ty),← map_pow,hy,hz]
  rw [hff _ _ hG,hff _ _ hH]
  apply hc _ hy' _ _ (te y ty hgy)
  intro c hc
  have : CharP (RatFunc k) p := charP_of_injective_ringHom
    (RatFunc.C : k →+* RatFunc k).injective p
  have hne : (e : AlgebraicClosure (RatFunc k)) ≠ 0 := mt (CharP.cast_eq_zero_iff _ p e).mp hpe
  obtain ⟨x,hx,rfl⟩ := hR.lift_power j he hne (a := 1) (by rw [map_one,norm_one])
    (y := c) (by rw [hc,map_one,hR.res_one])
  exact te x ⟨e,he,hpe,Or.inl hx⟩ (hgc _ hx)

theorem mixed_subgroups (R : RootReduction p z (RatFunc.X : RatFunc k) j res)
    (mix : ∀ h : AG K, ∃ g : AG (RatFunc k), RootAgree p z (res ∘ j) h g)
    (hR : ResidueLaws res) (hz : res (j (inc z)) = inc (RatFunc.X : RatFunc k))
    (f₀ : AG (RatFunc k) →* Z) (S : Finset (AlgebraicClosure (RatFunc k)))
    (hs : ∀ x ∈ S, IsRootData p (inc (RatFunc.X : RatFunc k)) x)
    (hf₀ : ∀ g h : AG (RatFunc k), (∀ x ∈ S, g x = h x) → f₀ g = f₀ h)
    (f : AG K →* Z) (hff : ∀ h g, RootAgree p z (res ∘ j) h g → f h = f₀ g)
    (φ : Δ →* AG K) (ν : Δ →* AG (RatFunc k)) (hν : Function.Surjective ν)
    (hagree : ∀ δ, RootAgree p z (res ∘ j) (φ δ) (ν δ)) :
    ∃ e d : ℕ, 0 < e ∧ ¬p ∣ e ∧ 0 < d ∧ ¬p ∣ d ∧ (p - 1) ∣ d ∧
      (∀ y : AlgebraicClosure K, y^e = inc z → ∀ g h : AG K, g y = h y →
        (∀ c, c^e = 1 → g c = h c) → f g = f h) ∧
      ∀ y η : AlgebraicClosure K, y^e = inc z → IsPrimitiveRoot η (Nat.card k ^ d - 1) →
      ∀ U : Subgroup (AG K), (∀ g : AG K, g ∈ U ↔ g y = y ∧ g η = η) →
      IsOpen (U : Set (AG K)) ∧ p.Coprime U.index ∧
      Function.Surjective (fun δ => (φ δ : AG K ⧸ U)) ∧ IsPGroup p (f.comp U.subtype).range := by
  obtain ⟨e,n,he,hpe,hn,hpn,hcontrol,ht⟩ := rational_p_bound f₀ S hs hf₀
  let d := n * (p-1)
  have hp : Nat.Prime p := Fact.out
  have hd : 0 < d := Nat.mul_pos hn (Nat.sub_pos_of_lt hp.one_lt)
  have hpd : Nat.Coprime p d := Nat.coprime_mul_iff_right.mpr
    ⟨hp.coprime_iff_not_dvd.mpr hpn,(Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right _)⟩
  refine ⟨e,d,he,hpe,hd,hp.coprime_iff_not_dvd.mp hpd,dvd_mul_left _ _,
    mixed_control R mix hR hz f₀ f hff he hpe hcontrol,?_⟩
  intro y η hy hη U hU
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hm : 0 < Nat.card k ^ d - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq hd.ne')
  have hpm := cardinal_prime_to p k hd
  have ty : IsRootData p (inc z) y := ⟨e,he,hpe,Or.inr hy⟩
  have tη : IsRootData p (inc z) η := ⟨_,hm,hpm,Or.inl hη.pow_eq_one⟩
  have hy' : res (j y)^e = inc (RatFunc.X : RatFunc k) := by
    rw [← hR.power (R.unit y ty),← map_pow,hy,hz]
  have hη' := primitive_reduction R hR hm hpm hη
  obtain ⟨hi,hcos⟩ := pair_transfer R mix φ ν hν hagree he hpe hd y η ty tη hy' hη' U hU
  refine ⟨?_,?_,hcos,?_⟩
  · have hset : (U : Set (AG K)) = {g | g y = y} ∩ {g | g η = η} := Set.ext hU
    rw [hset]
    exact ((GaloisCohomology.isLocallyConstant_galois_apply (K := K) y) {a | a = y}).inter
      ((GaloisCohomology.isLocallyConstant_galois_apply (K := K) η) {a | a = η})
  · rw [hi]
    exact Nat.coprime_mul_iff_right.mpr ⟨hp.coprime_iff_not_dvd.mpr hpe,hpd⟩
  · obtain ⟨V,hV,hv⟩ := ht _ hy'
    have hle : (f.comp U.subtype).range ≤ V := by
      rintro _ ⟨⟨g,hg⟩,rfl⟩
      obtain ⟨t,ha⟩ := mix g
      obtain ⟨gy,gη⟩ := (hU g).mp hg
      change f g ∈ V
      rw [hff _ _ ha]
      have hty : t (res (j y)) = res (j y) := (ha _ ty).trans (congrArg (res ∘ j) gy)
      have htη : t (res (j η)) = res (j η) := (ha _ tη).trans (congrArg (res ∘ j) gη)
      exact hv _ hty (primitive_fixed hq hd (dvd_mul_right _ _) hη' htη)
    exact hV.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

end Stabilizer
end WL

end WLActQuotient

section WLActGauss

/-! Initial tame quotient over the rational function field of the
characteristic-zero coefficient field, with its two stabilizer coordinates. -/
namespace WL.GaussData

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {red : M → k}
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData red V Ω)

theorem variable_reduction (p : ℕ) [Fact p.Prime] [CharP k p] :
    RootReduction p (RatFunc.X : RatFunc M) (RatFunc.X : RatFunc k) D.j D.res := by
  have : CharP (RatFunc k) p := charP_of_injective_ringHom
    (RatFunc.C : k →+* RatFunc k).injective p
  apply root_reduction p _ _ D.j D.res D.laws ((D.norm_j _).trans D.norm_X)
    (by rw [D.comm,D.var]) RatFunc.X_ne_zero
  intro n hn he
  have ht : Transcendental k ((RatFunc.X : RatFunc k)^n) := RatFunc.transcendental_X.pow hn
  rw [he] at ht
  exact ht isIntegral_one.isAlgebraic

theorem initial_tame (p : ℕ) [Fact p.Prime] [Finite k] [CharP k p]
    {B : Type} [CommRing B] [IsNoetherianRing B] [IsAdicComplete (Ideal.span {(p : B)}) B]
    (r : B →+* k) (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p : B)})
    (ι : B →+* M) (hι : ∀ b, ‖ι b‖ ≤ 1 ∧ red (ι b) = r b)
    (φ : Gal(Ω/V) →* AG (RatFunc M)) (hφ : ∀ g x, D.j (φ g x) = g (D.j x))
    (ν : Gal(Ω/V) →* AG (RatFunc k)) (hν : ∀ g x, ‖x‖ ≤ 1 → D.res (g x) = ν g (D.res x))
    (hνs : Function.Surjective ν) {Z : Type} [Group Z]
    (f₀ : AG (RatFunc k) →* Z) (S : Finset (AlgebraicClosure (RatFunc k)))
    (hs : ∀ x ∈ S, IsRootData p (inc (RatFunc.X : RatFunc k)) x)
    (hf₀ : ∀ g h : AG (RatFunc k), (∀ x ∈ S, g x = h x) → f₀ g = f₀ h) :
    ∃ f : AG (RatFunc M) →* Z, IsLocallyConstant f ∧ (∀ δ, f (φ δ) = f₀ (ν δ)) ∧
      ∃ e d : ℕ, 0 < e ∧ ¬p ∣ e ∧ 0 < d ∧ ¬p ∣ d ∧ (p - 1) ∣ d ∧
        (∀ y : AlgebraicClosure (RatFunc M), y^e = inc RatFunc.X →
          ∀ g h : AG (RatFunc M), g y = h y → (∀ c, c^e = 1 → g c = h c) → f g = f h) ∧
        ∀ y η : AlgebraicClosure (RatFunc M), y^e = inc RatFunc.X →
        IsPrimitiveRoot η (Nat.card k ^ d - 1) →
        ∀ U : Subgroup (AG (RatFunc M)),
          (∀ g : AG (RatFunc M), g ∈ U ↔ g y = y ∧ g η = η) →
          IsOpen (U : Set (AG (RatFunc M))) ∧ p.Coprime U.index ∧
          Function.Surjective (fun δ => (φ δ : AG (RatFunc M) ⧸ U)) ∧
          IsPGroup p (f.comp U.subtype).range := by
  have hB (b : B) : ‖D.j (inc (RatFunc.C (ι b)))‖ ≤ 1 ∧
      D.res (D.j (inc (RatFunc.C (ι b)))) = inc (RatFunc.C (r b)) := by
    obtain ⟨hb,he⟩ := hι b
    refine ⟨(D.norm_j _).le.trans ((D.norm_C _).le.trans hb),?_⟩
    rw [D.comm,D.const _ hb,he]
  have hX : D.res (D.j (inc RatFunc.X)) = inc (RatFunc.X : RatFunc k) := by
    rw [D.comm,D.var]
  have R := D.variable_reduction p
  have mix := mixed_rat p B k (RatFunc M) Ω r hr hk (RatFunc.C.comp ι)
    RatFunc.X D.j D.res D.laws hB ((D.norm_j _).trans D.norm_X) hX
  have hagree (δ) : RootAgree p RatFunc.X (D.res ∘ D.j) (φ δ) (ν δ) := by
    intro x hx
    simp only [Function.comp_apply,hφ]
    exact (hν δ _ (R.unit _ hx).le).symm
  obtain ⟨f,hf,hff⟩ := mixed_quotient R mix f₀ S hs hf₀
  exact ⟨f,hf,fun δ => hff _ _ (hagree δ),
    mixed_subgroups R mix D.laws hX f₀ S hs hf₀ f hff φ ν hνs hagree⟩

end WL.GaussData

end WLActGauss

section WLGoodReduction

noncomputable section
open scoped Classical
namespace WL

/-! Rational data with good reduction, including the auxiliary tame
test and the exact comparison needed at the chosen place. -/

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω]
variable {E H Z : Type} [Field E] [Algebra (PowerSeries k) E] [Group H] [Group Z]

structure GoodReduction (p : ℕ) (D : GaussData r V Ω) (θ : AG E →* H)
    (q : H →* Z) where
  kernel : ∀ h, q h = 1 → ∃ w ∈ wild p (par k E), θ w = h
  h : AG (RatFunc M) →* H
  e : ℕ
  pos : 0 < e
  prime : ¬p ∣ e
  y : RL M
  root : y ^ e = inc RatFunc.X
  control : ∀ g g' : AG (RatFunc M), g y = g' y →
    (∀ c : RL M, c^e = 1 → g c = g' c) → q (h g) = q (h g')
  x : RL M
  fixed : ∀ g : AG (RatFunc M), h g = 1 → g x = x
  bounded : ∀ g : AG (RatFunc M), ‖D.j (g x)‖ ≤ 1
  separate : ∀ g g' : AG (RatFunc M),
    D.res (D.j (g x)) = D.res (D.j (g' x)) ↔ h g = h g'
  u : PowerSeries k
  parameter : Parameter u
  j : RL k →+* AlgebraicClosure E
  coeff : ∀ a : k, j (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a))
  variable_image : j (inc RatFunc.X) = inc (algebraMap (PowerSeries k) E u)
  w : H
  compare : ∀ (g : AG E) (a : AG (RatFunc M)),
    g (j (D.res (D.j x))) = j (D.res (D.j (a x))) → w⁻¹ * h a * w = θ g

end WL

end

end WLGoodReduction

section WLActInput

/-! The rational representation and its finite tame quotient, with the
coordinate test and the original vertical comparison. -/
namespace WL

variable {E H : Type} [Field E] [Group H]

structure RationalSystem (p : ℕ) (k : Type) [Field k] [Algebra (PowerSeries k) E]
    (θ : AG E →* H) where
  Z : Type
  [grp : Group Z]
  [fin : Finite Z]
  q : H →* Z
  onto : Function.Surjective q
  pg : IsPGroup p q.ker
  kernel : ∀ h, q h = 1 → ∃ w ∈ wild p (par k E), θ w = h
  j : AlgebraicClosure (RatFunc k) →+* AlgebraicClosure E
  hjC : ∀ a : k, j (inc (RatFunc.C a)) = inc (algebraMap (PowerSeries k) E (PowerSeries.C a))
  hjX : j (inc (RatFunc.X : RatFunc k)) = inc (par k E)
  π : AG E →* AG (RatFunc k)
  hπ : ∀ g x, g (j x) = j (π g x)
  θ₀ : AG (RatFunc k) →* H
  lc : IsLocallyConstant θ₀
  hθπ : ∀ g, θ₀ (π g) = θ g
  S : Finset (AlgebraicClosure (RatFunc k))
  roots : ∀ x ∈ S, IsRootData p (inc (RatFunc.X : RatFunc k)) x
  test : ∀ g h : AG (RatFunc k), (∀ x ∈ S, g x = h x) → q (θ₀ g) = q (θ₀ h)

theorem lc_of_finite_test (θ : AG E →* H)
    (htest : ∃ S : Finset (AlgebraicClosure E), ∀ g : AG E, (∀ x ∈ S, g x = x) → θ g = 1) :
    IsLocallyConstant θ := by
  obtain ⟨S,hS⟩ := htest
  let T (i : S) : Set (AG E) := {g | g i.val = i.val}
  have ho (i : S) : IsOpen (T i) := stabilizer_isOpen_of_isIntegral (K := E) i.val
  apply (locally_constant_iff_open_ker θ).mpr
  apply θ.ker.isOpen_of_mem_nhds (g := 1)
  refine Filter.mem_of_superset ((isOpen_iInter_of_finite ho).mem_nhds
    (show (1 : AG E) ∈ ⋂ i, T i from Set.mem_iInter.mpr fun _ => rfl)) ?_
  exact fun g hg => hS g (fun x hx => Set.mem_iInter.mp hg ⟨x,hx⟩)

theorem rational_system (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
    [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    [Finite H] (θ : AG E →* H) (honto : Function.Surjective θ)
    (htest : ∃ S : Finset (AlgebraicClosure E), ∀ g : AG E, (∀ x ∈ S, g x = x) → θ g = 1) :
    Nonempty (RationalSystem p k θ) := by
  obtain ⟨j,hjC,hjX,π,hπ⟩ := rational_pair k E
  obtain ⟨θ₀,lc,hθπ,ht⟩ := rational_lift p k E j hjC hjX π hπ θ (lc_of_finite_test θ htest)
  let P := (wild p (par k E)).map θ
  have : P.Normal := (wild_normal p _).map θ honto
  let q := QuotientGroup.mk' P
  have hq := QuotientGroup.mk'_surjective P
  have hp : IsPGroup p q.ker := by
    rw [QuotientGroup.ker_mk']
    exact wild_image p k E θ htest
  have hk : wild p (par k E) ≤ (q.comp θ).ker :=
    fun w hw => (QuotientGroup.eq_one_iff _).mpr ⟨w,hw,rfl⟩
  obtain ⟨_,_,S,roots,test⟩ := rational_tests j hjX π θ honto θ₀ lc hθπ ht q hq hk
  exact ⟨{
    Z := H ⧸ P
    grp := inferInstance
    fin := inferInstance
    q := q
    onto := hq
    pg := hp
    kernel := fun h hh => (QuotientGroup.eq_one_iff _).mp hh
    j := j
    hjC := hjC
    hjX := hjX
    π := π
    hπ := hπ
    θ₀ := θ₀
    lc := lc
    hθπ := hθπ
    S := S
    roots := roots
    test := test
  }⟩

end WL

end WLActInput

section WLAfterMotion

noncomputable section
open scoped Classical
namespace WL

/-! Transfer the tame test through the coordinate change, and identify
the special representation at a local parameter by conjugation. -/

section Test
variable {M C k E Δ : Type} [Field M] [Field C] [Field k] [Field E]
    [Algebra (PowerSeries k) E] [Algebra C (RL M)] [Group Δ] [TopologicalSpace Δ]
    {φ : Δ →* AG (RatFunc M)} {ν : Δ →* AG (RatFunc k)} {y : RL M}
    {S T : RL M ≃+* RL M} {a a' : AG (RatFunc M) →* AG (RatFunc M)} {b b' : Δ →* Δ}

theorem Motion.test [IsAlgClosed C] {e : ℕ} (he : 0 < e) (t : Motion C E φ ν y S a b)
    {g h : AG (RatFunc M)} (hy : g y = h y)
    (hc : ∀ c : RL M, c^e = 1 → g c = h c) :
    a g y = a h y ∧ ∀ c : RL M, c^e = 1 → a g c = a h c := by
  constructor
  · obtain ⟨r,hr⟩ := t.param
    apply S.injective
    rw [t.pull,t.pull,hr,map_mul,map_mul,hy,g.commutes,h.commutes]
  · intro c hec
    apply S.injective
    rw [t.pull,t.pull]
    obtain ⟨z,hz⟩ := const_of_power (C := C) he hec
    rw [← hz,t.coeff,hz,hc _ hec]

end Test

namespace GaussData

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)
variable {E H C : Type} [Field E] [Group H] [Field C] [Algebra (PowerSeries k) E]
    [IsFractionRing (PowerSeries k) E] [Finite k] [CharZero M] [Algebra C (RL M)]
    [IsAlgClosed C] {p e : ℕ} {θ : AG E →* H}
    {φ : Gal(Ω/V) →* AG (RatFunc M)} {ν : Gal(Ω/V) →* AG (RatFunc k)}
    {y : RL M} {S : RL M ≃+* RL M} {a : AG (RatFunc M) →* AG (RatFunc M)}
    {b : Gal(Ω/V) →* Gal(Ω/V)}

theorem after_motion (hr : ResidueLaws r) (hφ : ∀ g x, D.j (φ g x) = g (D.j x))
    (hν : ∀ g x, ‖x‖ ≤ 1 → D.res (g x) = ν g (D.res x)) (hνs : Function.Surjective ν)
    (hθ : Function.Surjective θ) (R : RationalSystem p k θ)
    (f : AG (RatFunc M) → R.Z) (he : 0 < e) (hpe : ¬p ∣ e) (hy : y^e = inc RatFunc.X)
    (hcontrol : ∀ g g' : AG (RatFunc M), g y = g' y →
      (∀ c : RL M, c^e = 1 → g c = g' c) → f g = f g')
    (t : Motion C E φ ν y S a b)
    (h : AG (RatFunc M) →* H) (hl : IsLocallyConstant h)
    (hf : ∀ g, R.q (h g) = f (a g)) (hh : ∀ δ, h (φ δ) = R.θ₀ (ν (b δ))) :
    ∃ (Z : Type) (_ : Group Z) (q : H →* Z), Nonempty (GoodReduction p D θ q) := by
  let := R.grp
  obtain ⟨Y,hY,ht⟩ := t.special
  obtain ⟨u,hu,hu'⟩ := hY.pullback
  have heq (δ) : ν (b δ) = u (ν δ) := by
    apply AlgEquiv.ext
    intro x
    apply Y.injective
    rw [ht,hu']
  have hsur := hY.surjective u hu' R.j R.hjC R.hjX R.π R.hπ R.θ₀ θ R.hθπ hθ
  have hlink (δ) : h (φ δ) = (R.θ₀.comp u) (ν δ) := by
    rw [hh,heq,MonoidHom.comp_apply]
  obtain ⟨x,hx,hb,hs⟩ := D.generator hr φ hφ ν hν hνs h hl (R.θ₀.comp u)
    (R.lc.comp_continuous hu) hsur hlink
  obtain ⟨w,j,π,o,hw,hc,hX,hπ,hθπ⟩ :=
    hY.lift u hu' R.j R.hjC R.hjX R.π R.hπ R.θ₀ θ R.hθπ
  refine ⟨R.Z,R.grp,R.q,⟨⟨R.kernel,h,e,he,hpe,y,hy,?_,x,hx,hb,hs,w,hw,j,hc,hX,o,?_⟩⟩⟩
  · intro g g' hgy hgc
    obtain ⟨hg,hg'⟩ := t.test he hgy hgc
    rw [hf,hf,hcontrol _ _ hg hg']
  · intro g v hv
    obtain ⟨δ,hδ⟩ := hνs (π g)
    have hn : ‖D.j x‖ ≤ 1 := hb 1
    have hi : h (φ δ) = h v := by
      apply (hs _ _).mp
      apply j.injective
      rw [hφ,hν _ _ hn,hδ,← hπ,hv]
    rw [← hi,hlink,hδ,MonoidHom.comp_apply,hθπ]
    group

end GaussData

end WL

end

end WLAfterMotion

section WLArithmeticLift

noncomputable section
open scoped Classical
namespace WL

/-! Solve the rational lifting problem at a Gauss point. The stabilizer
has index prime to the residue characteristic, and its image in the
tame quotient is a p-group. The nonabelian kernel is treated by the
successive central lifting argument of kernel_lift. -/

namespace GaussData

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)
variable {C : Type} [Field C] [Algebra M C] [IsAlgClosed C] [Algebra.IsAlgebraic M C]
variable {J Γ κ : Type} [Field J] [Algebra J C] [Algebra.IsAlgebraic J C]
    [LinearOrderedCommGroupWithZero Γ] [Field κ] {p q m d : ℕ} [Fact p.Prime]
    {σ : Gal(C/J)} {v : Valuation C Γ}
variable [CharZero M] [Finite k] [CharP κ p] [CharP k p]
  {B E H : Type} [CommRing B] [IsNoetherianRing B] [IsAdicComplete (Ideal.span {(p : B)}) B]
  [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
  [Group H] [Finite H] {θ : AG E →* H}

set_option maxHeartbeats 1200000 in
theorem arithmetic_lift (hr : ResidueLaws r) (rB : B →+* k)
    (hB : Function.Surjective rB) (hker : RingHom.ker rB = Ideal.span {(p : B)})
    (ι : B →+* M) (hι : ∀ b, ‖ι b‖ ≤ 1 ∧ r (ι b) = rB b)
    (hθ : Function.Surjective θ) (R : RationalSystem p k θ)
    (cycles : FullCycles σ) (hm : 0 < m) (hmq : q^m = Nat.card k) (sc : Scale p q σ v κ)
    (hrep : ∀ b : C, σ b = b → v b ≤ 1 → ∃ a : M, algebraMap M C a = b ∧
      ‖a‖ ≤ 1 ∧ (v b < 1 → ‖a‖ < 1))
    (htower : ∀ d : ℕ, 0 < d → ∃ η : C, IsPrimitiveRoot η (Nat.card k ^ d - 1) ∧
      ∀ a : C, a ∈ IntermediateField.adjoin M {η} ↔ (σ^(m*d)) a = a) :
    ∃ (Z : Type) (_ : Group Z) (t : H →* Z), Nonempty (GoodReduction p D θ t) := by
  let := R.grp
  obtain ⟨φ,cφ,hφ⟩ := D.restriction
  obtain ⟨ν,cν,hνs,hν⟩ := D.reduction hr
  obtain ⟨f,hf,hcomp,e,d,he,hpe,hd,_,hp,hcontrol,hsub⟩ :=
    D.initial_tame p rB hB hker ι hι φ hφ ν hν hνs (R.q.comp R.θ₀) R.S R.roots R.test
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (inc (RatFunc.X : RatFunc M)) he
  obtain ⟨η,hη,hbase⟩ := htower d hd
  obtain ⟨i,hi⟩ := rat_constants M C
  let : Algebra C (RL M) := i.toAlgebra
  have hprim : IsPrimitiveRoot (i η) (Nat.card k ^ d - 1) := hη.map_of_injective i.injective
  let U := (lineField y η).fixingSubgroup
  obtain ⟨ho,hindex,honto,hpg⟩ := hsub y (i η) hy hprim U (lineField_subgroup y η)
  have hsol := D.solver E hr hi hφ hν he hy hm hmq sc hrep hd hpe hp cycles hbase ho
  obtain ⟨a,b,h,⟨S,hS⟩,hl,hf',hh⟩ := kernel_lift cφ (Motion.steps C E φ ν y)
    R.q R.onto R.pg f hf (R.θ₀.comp ν) (R.lc.comp_continuous cν) (fun δ => (hcomp δ).symm)
    U ho hindex honto hpg hsol
  exact D.after_motion hr hφ hν hνs hθ R f he hpe hy (hcontrol _ hy) hS h hl hf' hh

end GaussData

end WL

end

end WLArithmeticLift
