import Mathlib

section
namespace Jet55

noncomputable def dim {k J : Type} [Field k] (Y : Set (J → k)) :=
  ringKrullDim (MvPolynomial J k ⧸ (⨅ x : ↥Y, RingHom.ker (MvPolynomial.eval x.val)))

variable {k J : Type} [Field k] {Y Z : Set (J → k)}

private noncomputable def van (Y : Set (J → k)) : Ideal (MvPolynomial J k) :=
  ⨅ x : Y, RingHom.ker (MvPolynomial.eval x.val)

private lemma van_anti (h : Y ⊆ Z) : van Z ≤ van Y :=
  le_iInf fun x => iInf_le (fun z : Z => RingHom.ker (MvPolynomial.eval z.val)) ⟨x.val,h x.property⟩

private lemma van_union (Y Z : Set (J → k)) : van (Y ∪ Z) = van Y ⊓ van Z := by
  refine le_antisymm (le_inf (van_anti Set.subset_union_left) (van_anti Set.subset_union_right)) ?_
  apply le_iInf
  rintro ⟨x, hx | hx⟩
  · exact inf_le_of_left_le (iInf_le (fun y : Y => RingHom.ker (MvPolynomial.eval y.val)) ⟨x,hx⟩)
  · exact inf_le_of_right_le (iInf_le (fun z : Z => RingHom.ker (MvPolynomial.eval z.val)) ⟨x,hx⟩)

private lemma dim_eq (Y : Set (J → k)) :
    dim Y = Order.krullDim (PrimeSpectrum.zeroLocus (R := MvPolynomial J k) (van Y)) :=
  ringKrullDim_quotient (van Y)

theorem dim_mono (h : Y ⊆ Z) : dim Y ≤ dim Z := by
  rw [dim_eq, dim_eq]
  exact Order.krullDim_le_of_strictMono
    (Set.inclusion (PrimeSpectrum.zeroLocus_anti_mono_ideal (van_anti h))) (fun _ _ h => h)

theorem dim_empty : dim (∅ : Set (J → k)) = ⊥ := by
  have he : van (∅ : Set (J → k)) = ⊤ := by simp [van]
  rw [dim_eq, PrimeSpectrum.zeroLocus_empty_iff_eq_top.mpr he]
  exact Order.krullDim_eq_bot

private lemma coheight_bound {R : Type} [CommRing R] {I : Ideal R}
    {s : Set (PrimeSpectrum R)} (p : s) (hp : p.val ∈ PrimeSpectrum.zeroLocus (R := R) I) :
    (Order.coheight p : WithBot ENat) ≤ Order.krullDim (PrimeSpectrum.zeroLocus (R := R) I) := by
  rw [Order.coheight_eq_krullDim_Ici]
  refine Order.krullDim_le_of_strictMono
    (fun q : Set.Ici p => ⟨q.val.val, ?_⟩) (fun _ _ h => h)
  exact le_trans (show I ≤ p.val.asIdeal from hp)
    (show p.val.asIdeal ≤ q.val.val.asIdeal from q.property)

theorem dim_union (Y Z : Set (J → k)) : dim (Y ∪ Z) = max (dim Y) (dim Z) := by
  refine le_antisymm ?_ (max_le (dim_mono Set.subset_union_left) (dim_mono Set.subset_union_right))
  rw [dim_eq, dim_eq, dim_eq, van_union, PrimeSpectrum.zeroLocus_inf,
    Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro p
  rcases p.property with hp | hp
  · exact le_max_of_le_left (coheight_bound p hp)
  · exact le_max_of_le_right (coheight_bound p hp)

theorem dim_biUnion_le {ι : Type} {s : Set ι} (hs : s.Finite) (f : ι → Set (J → k))
    {z : WithBot ENat} (h : ∀ i ∈ s, dim (f i) ≤ z) : dim (⋃ i ∈ s, f i) ≤ z := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp [dim_empty]
  | @insert i s _ _ ih =>
    rw [Set.biUnion_insert, dim_union]
    exact max_le (h i (Set.mem_insert _ _)) (ih fun j hj => h j (Set.mem_insert_of_mem _ hj))


end Jet55
end

section
namespace Jet55
open MvPolynomial

variable {k J : Type} [Field k]

def eqs (P : Finset (MvPolynomial J k)) (x : J → k) : Prop :=
  ∀ f ∈ P, eval x f = 0

def con (Y : Set (J → k)) : Prop :=
  ∃ A : Finset (Finset (MvPolynomial J k) × Finset (MvPolynomial J k)),
    ∀ x, (x ∈ Y ↔ ∃ C ∈ A, eqs C.1 x ∧ ¬ eqs C.2 x)

theorem con_fix {Y : Set (J → k)} (hc : con Y) (i : J) (c : k) :
    con {x | x ∈ Y ∧ x i = c} := by
  classical
  obtain ⟨A,hA⟩ := hc
  refine ⟨A.image (fun p ↦ (insert (X i - C c) p.1, p.2)), ?_⟩
  intro x
  have h (p : Finset (MvPolynomial J k)) :
      eqs (insert (X i - C c) p) x ↔ x i = c ∧ eqs p x := by
    simp [eqs, sub_eq_zero]
  rw [Set.mem_ofPred_eq, hA]
  constructor
  · rintro ⟨⟨p,hp,h₁,h₂⟩,he⟩
    exact ⟨_, Finset.mem_image_of_mem _ hp, (h _).mpr ⟨he,h₁⟩, h₂⟩
  · rintro ⟨_, hp,h₁,h₂⟩
    obtain ⟨p,hAp,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨he, h₃⟩ := (h _).mp h₁
    exact ⟨⟨p,hAp,h₃,h₂⟩,he⟩

end Jet55
end

section
namespace Jet55

open Algebra

private theorem eqdim {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (hg : Function.Injective g) (hi : g.IsIntegral) : ringKrullDim R = ringKrullDim S := by
  let := g.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hi⟩
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hg
  apply le_antisymm
  · refine iSup_le fun l : LTSeries (PrimeSpectrum R) => ?_
    obtain ⟨P,hP,hpo⟩ := (inferInstance : Nonempty (Ideal.primesOver l.head.asIdeal S)).some
    obtain ⟨L,hL,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact Order.le_krullDim_iff.mpr ⟨L,hL⟩
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap g)
    intro p q hp
    exact Ideal.IsIntegral.under_lt_under (R := R) (I := p.asIdeal) (J := q.asIdeal) hp

private theorem poly_ineq {k D : Type} [Field k] [CommRing D] [IsDomain D]
    [Algebra k D] [Algebra.FiniteType k D] {n : ℕ}
    (g : MvPolynomial (Fin n) k →ₐ[k] D) (hg : Function.Injective g) :
    ringKrullDim (MvPolynomial (Fin n) k) ≤ ringKrullDim D := by
  obtain ⟨m,t,ht,hi⟩ := exists_integral_inj_algHom_of_fg k D
  let := t.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin m) k) D :=
    IsScalarTower.of_algebraMap_eq' t.comp_algebraMap.symm
  have : Algebra.IsIntegral (MvPolynomial (Fin m) k) D := ⟨hi⟩
  have : FaithfulSMul (MvPolynomial (Fin m) k) D :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr ht
  have h := trdeg_le_of_injective g hg
  rw [← trdeg_add_eq k (MvPolynomial (Fin m) k) (A := D), trdeg_eq_zero (R := MvPolynomial (Fin m) k), add_zero] at h
  have hnm : n ≤ m := by simpa using h
  rw [← eqdim t.toRingHom ht hi, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_fin, Nat.card_fin]
  exact add_le_add_right (Nat.cast_le.mpr hnm) _

theorem injdim {k A B : Type} [Field k] [IsAlgClosed k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (f : A →ₐ[k] B) (hf : Function.Injective f) : ringKrullDim A ≤ ringKrullDim B := by
  rcases subsingleton_or_nontrivial A with _ | _
  · rw [ringKrullDim_eq_bot_of_subsingleton]; exact bot_le
  obtain ⟨n,g,hg,hi⟩ := exists_integral_inj_algHom_of_fg k A
  let t := f.comp g
  have ht : Function.Injective t := hf.comp hg
  have hk : (⊥ : Ideal B).comap t ≤ ⊥ := by
    intro x hx
    exact Ideal.mem_bot.mpr (ht ((Ideal.mem_bot.mp hx).trans (map_zero t).symm))
  -- Choose a domain quotient on which the polynomial subring still embeds.
  obtain ⟨P,_,hP,hc⟩ := Ideal.exists_ideal_comap_le_prime (⊥ : Ideal (MvPolynomial (Fin n) k))
    (⊥ : Ideal B) hk
  let u := (Ideal.Quotient.mkₐ k P).comp t
  have hu : Function.Injective u := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply Ideal.mem_bot.mp
    apply hc
    rw [Ideal.mem_comap, map_sub]
    exact Ideal.Quotient.eq.mp hxy
  rw [← eqdim g.toRingHom hg hi]
  exact (poly_ineq u hu).trans (ringKrullDim_quotient_le P)

end Jet55
end

section
namespace Jet55

theorem generic {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (y : A) (d : ℕ)
    (hf : ∀ c : k, ringKrullDim (A ⧸ Ideal.span {y - algebraMap k A c}) ≤
      (↑(d : ENat) : WithBot ENat)) :
    ringKrullDim A ≤ (↑((d+1 : ℕ) : ENat) : WithBot ENat) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine (ringKrullDim_le_iff_isMaximal_height_le _).mpr fun M hM => ?_
  let _ := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
    (Ideal.Quotient.mk M y)
  have hy : y - algebraMap k A c ∈ M := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hc.symm
  refine (Ideal.height_le_ringKrullDim_quotient_add_one hy).trans ?_
  simpa using add_le_add_left (hf c) (1 : WithBot ENat)

end Jet55
end

section
namespace Jet55
open MvPolynomial

theorem dim_van {k J : Type} [Field k] (Y : Set (J → k)) :
    dim Y = ringKrullDim (MvPolynomial J k ⧸ vanishingIdeal k Y) := by
  have e : (⨅ x : ↥Y, RingHom.ker (eval x.val)) = vanishingIdeal k Y := by
    ext p
    simp only [Submodule.mem_iInf, RingHom.mem_ker, mem_vanishingIdeal_iff, Subtype.forall]
    rfl
  rw [dim, e]

theorem points_bound {k J A : Type} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (f : MvPolynomial J k →ₐ[k] A)
    (hr : ∀ I L : Ideal A, Ideal.comap f.toRingHom I ≤ Ideal.comap f.toRingHom L → I ≤ L)
    (H : Ideal A) (Z : Set (J → k))
    (hz : ∀ φ : A →ₐ[k] k, (∀ a ∈ H, φ a = 0) → (fun i ↦ φ (f (X i))) ∈ Z) :
    ringKrullDim (A ⧸ H) ≤ dim Z := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  rw [dim_van, ringKrullDim_quotient, ringKrullDim_quotient]
  have h (p : PrimeSpectrum A) (hp : H ≤ p.asIdeal) :
      vanishingIdeal k Z ≤ Ideal.comap f.toRingHom p.asIdeal := by
    intro q hq
    change f q ∈ p.asIdeal
    suffices f q ∈ p.asIdeal.jacobson by
      rwa [← Ideal.radical_eq_jacobson, p.isPrime.radical] at this
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro M ⟨hM,hmax⟩
    let _ := Ideal.Quotient.field M
    have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
    let e : (A ⧸ M) →ₐ[k] k := IsAlgClosed.lift
    let φ := e.comp (Ideal.Quotient.mkₐ k M)
    have hh := hz φ (by
      intro a ha
      change e (Ideal.Quotient.mk M a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hM (hp ha)),map_zero])
    have hq' := mem_vanishingIdeal_iff.mp hq _ hh
    have he : φ.comp f = aeval (fun i ↦ φ (f (X i))) := aeval_unique _
    rw [← he] at hq'
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.injective
    rw [map_zero]
    exact hq'
  refine Order.krullDim_le_of_strictMono
    (fun p : PrimeSpectrum.zeroLocus (H : Set A) =>
      ⟨PrimeSpectrum.comap f.toRingHom p.val, h p.val p.property⟩) ?_
  intro p q hp
  exact lt_of_le_not_ge (Ideal.comap_mono (f := f.toRingHom)
    (show p.val.asIdeal ≤ q.val.asIdeal from hp.le))
    (fun hg => hp.not_ge (hr _ _ hg))

end Jet55
end

section
namespace Jet55
open MvPolynomial

theorem basic {k J : Type} [Field k] [IsAlgClosed k] [Finite J]
    (F : Finset (MvPolynomial J k)) (g : MvPolynomial J k)
    (i : J) (d : ℕ)
    (hf : ∀ c : k, dim {x | (eqs F x ∧ eval x g ≠ 0) ∧ x i = c} ≤
      (↑(d : ENat) : WithBot ENat)) :
    dim {x | eqs F x ∧ eval x g ≠ 0} ≤ (↑((d+1 : ℕ) : ENat) : WithBot ENat) := by
  classical
  let Y : Set (J → k) := {x | eqs F x ∧ eval x g ≠ 0}
  let V := vanishingIdeal k Y
  let B := MvPolynomial J k ⧸ V
  let ρ := Ideal.Quotient.mkₐ k V
  let b : B := ρ g
  let A := Localization.Away b
  let l := IsScalarTower.toAlgHom k B A
  let f := l.comp ρ
  have hfin : Algebra.FiniteType k A :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k B)
      (inferInstance : Algebra.FiniteType B A)
  have hi : Function.Injective l := by
    intro x y hxy
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨_,m,rfl⟩, he⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers b) A).mp hxy
    change (Ideal.Quotient.mk V g)^m * Ideal.Quotient.mk V p =
      (Ideal.Quotient.mk V g)^m * Ideal.Quotient.mk V q at he
    rw [← map_pow, ← map_mul, ← map_mul, Ideal.Quotient.eq] at he
    rw [Ideal.Quotient.eq, mem_vanishingIdeal_iff]
    intro t ht
    have he' := mem_vanishingIdeal_iff.mp he t ht
    rw [map_sub,map_mul,map_mul,map_pow,sub_eq_zero] at he'
    rw [map_sub, sub_eq_zero]
    exact mul_left_cancel₀ (pow_ne_zero _ ht.2) he'
  have hr (I L : Ideal A) (h : Ideal.comap f.toRingHom I ≤ Ideal.comap f.toRingHom L) : I ≤ L := by
    have hh : I.under B ≤ L.under B :=
      (Ideal.comap_le_comap_iff_of_surjective (Ideal.Quotient.mk V)
        Ideal.Quotient.mk_surjective _ _).mp h
    simpa only [IsLocalization.map_under (Submonoid.powers b) A] using
      (Ideal.map_mono (f := algebraMap B A) hh)
  rw [dim_van]
  refine (injdim l hi).trans (generic (k := k) (f (X i)) d (fun c ↦ ?_))
  refine le_trans (points_bound f hr _ _ ?_) (hf c)
  intro φ hφ
  have he : φ.comp f = aeval (fun j ↦ φ (f (X j))) := aeval_unique _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    have hv : p ∈ V := mem_vanishingIdeal_iff.mpr (fun t ht ↦ ht.1 _ hp)
    have hp0 : ρ p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
    change (aeval (fun j ↦ φ (f (X j)))) p = 0
    rw [← he, AlgHom.comp_apply, show f p = l (ρ p) from rfl, hp0, map_zero, map_zero]
  · change (aeval (fun j ↦ φ (f (X j)))) g ≠ 0
    rw [← he]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := A) b).map φ).ne_zero
  · have hm := hφ _ (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at hm
    exact hm

end Jet55
end

section
namespace Jet55
open MvPolynomial

theorem upper {k J : Type} [Field k] [IsAlgClosed k] [Finite J]
    (Y : Set (J → k)) (i : J) (d : ℕ) (hc : con Y)
    (hf : ∀ c : k, dim {x | x ∈ Y ∧ x i = c} ≤ (↑(d : ENat) : WithBot ENat)) :
    dim Y ≤ (↑((d+1 : ℕ) : ENat) : WithBot ENat) := by
  classical
  obtain ⟨C,hC⟩ := hc
  let part (p : Finset (MvPolynomial J k) × Finset (MvPolynomial J k)) (g : MvPolynomial J k) :=
    {x | eqs p.1 x ∧ eval x g ≠ 0}
  have h : Y = ⋃ p ∈ (C : Set _), ⋃ g ∈ (p.2 : Set _), part p g := by
    ext x
    simp only [hC, Set.mem_iUnion, Finset.mem_coe, part, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p,hp,h₁,h₂⟩
      rw [eqs] at h₂
      push Not at h₂
      obtain ⟨g,hg,hg'⟩ := h₂
      exact ⟨p,hp,g,hg,h₁,hg'⟩
    · rintro ⟨p,hp,g,hg,h₁,h₂⟩
      exact ⟨p,hp,h₁,fun e ↦ h₂ (e g hg)⟩
  rw [h]
  refine dim_biUnion_le C.finite_toSet _ (fun p hp ↦ ?_)
  refine dim_biUnion_le p.2.finite_toSet _ (fun g hg ↦ ?_)
  refine basic p.1 g i d fun c ↦ le_trans (dim_mono ?_) (hf c)
  rintro x ⟨⟨hx,hg'⟩,hxi⟩
  exact ⟨(hC x).mpr ⟨p,hp,hx,fun e ↦ hg' (e g hg)⟩,hxi⟩

end Jet55
end

section
namespace Jet55

open MvPolynomial

private theorem regular_slice {k J : Type} [Field k] [Infinite k] [Finite J]
    (I : Ideal (MvPolynomial J k)) (hI : I.IsRadical) (i : J) :
    ∃ c : k, Ideal.Quotient.mk I (X i - C c) ∈ nonZeroDivisors (MvPolynomial J k ⧸ I) := by
  let bad (P : Ideal (MvPolynomial J k)) := {c : k | X i - C c ∈ P}
  have hbad (P : Ideal (MvPolynomial J k)) (hP : P ∈ I.minimalPrimes) : (bad P).Finite := by
    apply Set.Subsingleton.finite
    intro a ha b hb
    by_contra hne
    have hu : IsUnit (C (a - b) : MvPolynomial J k) := (sub_ne_zero.mpr hne).isUnit.map C
    apply hP.1.1.ne_top
    apply Ideal.eq_top_of_isUnit_mem P _ hu
    have hd : X i - C b - (X i - C a) ∈ P := P.sub_mem hb ha
    rw [sub_sub_sub_cancel_left] at hd
    rwa [map_sub]
  obtain ⟨c, hc⟩ := ((I.finite_minimalPrimes_of_isNoetherianRing _).biUnion hbad).exists_notMem
  refine ⟨c, mem_nonZeroDivisors_iff_left.mpr ?_⟩
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hp : p ∈ sInf I.minimalPrimes := by
    rw [Ideal.mem_sInf]
    intro P hP
    have hm : X i - C c ∉ P :=
      fun h => hc (Set.mem_iUnion₂.mpr ⟨P, hP, h⟩)
    exact (hP.1.1.mem_or_mem (hP.1.2 hx)).resolve_left hm
  rwa [Ideal.sInf_minimalPrimes, hI.radical] at hp

theorem lower {k J : Type} [Field k] [IsAlgClosed k] [Finite J]
    (Y : Set (J → k)) (i : J) (d : ℕ)
    (hf : ∀ c : k, (↑(d : ENat) : WithBot ENat) ≤ dim {x | x ∈ Y ∧ x i = c}) :
    (↑((d+1 : ℕ) : ENat) : WithBot ENat) ≤ dim Y := by
  let I (Z : Set (J → k)) : Ideal (MvPolynomial J k) :=
    ⨅ x : ↥Z, RingHom.ker (eval x.val)
  have hI : (I Y).IsRadical :=
    Ideal.isRadical_iInf _ (fun x => (RingHom.ker_isPrime (eval x.val)).isRadical)
  obtain ⟨c, hc⟩ := regular_slice (I Y) hI i
  let Z := {x : J → k | x ∈ Y ∧ x i = c}
  have hle : I Y ≤ I Z :=
    le_iInf fun x => iInf_le (fun y : ↥Y => RingHom.ker (eval y.val)) ⟨x.val,x.property.1⟩
  have hz : Ideal.Quotient.factor hle (Ideal.Quotient.mk (I Y) (X i - C c)) = 0 := by
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.mem_iInf.mpr
    intro x
    change eval x.val (X i - C c) = 0
    rw [map_sub, eval_X, eval_C, x.property.2, sub_self]
  have hdim : dim Z + 1 ≤ dim Y := ringKrullDim_succ_le_of_surjective
    (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle) hc hz
  rw [Nat.cast_add, Nat.cast_one, WithBot.coe_add, WithBot.coe_one]
  exact (add_le_add_left (hf c) 1).trans hdim

end Jet55
end

section
namespace Jet55

theorem stratum {k : Type} [Field k] [IsAlgClosed k] (n r : ℕ)
    (hupper : ∀ (Y : Set ((Fin n ⊕ Fin r) → k)) (i : Fin n ⊕ Fin r) (d : ℕ),
      con Y → (∀ c : k, dim {x | x ∈ Y ∧ x i = c} ≤ (↑(d : ENat) : WithBot ENat)) →
      dim Y ≤ (↑((d+1 : ℕ) : ENat) : WithBot ENat))
    (hlower : ∀ (Y : Set ((Fin n ⊕ Fin r) → k)) (i : Fin n ⊕ Fin r) (d : ℕ),
      (∀ c : k, (↑(d : ENat) : WithBot ENat) ≤ dim {x | x ∈ Y ∧ x i = c}) →
      (↑((d+1 : ℕ) : ENat) : WithBot ENat) ≤ dim Y)
    (j d : ℕ) (A : Set ((Fin n ⊕ Fin r) → k)) (P : Fin n → k) :
    let s := 2*j + 3*d
    let l := (j+d)/2
    let b := s-n
    let jet := fun (x : (Fin n ⊕ Fin r) → k) (i : Fin n) => x (Sum.inl i)
    let allowed := fun (v : Fin n → k) =>
      ∀ i, ((i.val = 0 ∨ i.val < l ∨ j ≤ i.val) → v i = 0)
    let S := {x | x ∈ A ∧ b ≤ j ∧ ∀ i : Fin n, i.val < b → jet x i = P i}
    let D := fun z : ℕ => (↑(z : ENat) : WithBot ENat)
    d ≤ 1 → j+2*d ≤ n → 1 ≤ j → con A → (∀ x ∈ A, allowed (jet x)) →
    (∀ v : Fin n → k, allowed v →
      let Y := {x | x ∈ A ∧ jet x = v}
      dim Y ≤ D (s-j+l) ∧ (d = 0 → 2 ≤ j → Y.Nonempty ∧ dim Y = D (s-j+l))) →
    dim S ≤ D (s-(b-l)) ∧ (d = 0 → 2 ≤ j → S.Nonempty → dim S = D (s-(b-l))) := by
  classical
  intro s l b jet allowed S D hd hok hj hA ha hf
  let cut := fun (t : ℕ) (v : Fin n → k) =>
    {x | x ∈ A ∧ ∀ i : Fin n, i.val < t → jet x i = v i}
  have step (i : Fin n) (v : Fin n → k) (c : k) :
      {x | x ∈ cut i.val v ∧ x (Sum.inl i) = c} =
        cut (i.val+1) (Function.update v i c) := by
    ext x
    constructor
    · rintro ⟨⟨hx, hv⟩, he⟩
      refine ⟨hx, fun u hu => ?_⟩
      by_cases hui : u = i
      · subst u
        rw [Function.update_self]
        exact he
      · rw [Function.update_of_ne hui]
        exact hv u (by omega)
    · rintro ⟨hx, hv⟩
      refine ⟨⟨hx, fun u hu => ?_⟩, ?_⟩
      · simpa [Function.update_of_ne (show u ≠ i by omega)] using hv u (by omega)
      · simpa [jet] using hv i (by omega)
  have cc (t : ℕ) (ht : t ≤ n) (v : Fin n → k) : con (cut t v) := by
    induction t with
    | zero => simpa [cut] using hA
    | succ t ih =>
      let i : Fin n := ⟨t, by omega⟩
      have h := con_fix (ih (by omega)) (Sum.inl i) (v i)
      change con {x | x ∈ cut i.val v ∧ x (Sum.inl i) = v i} at h
      rw [step, Function.update_eq_self] at h
      exact h
  have recut (m t : ℕ) (ht : t + m = j) (hlt : l ≤ t) (v : Fin n → k) :
      dim (cut t v) ≤ D (s-j+l+m) ∧
      (d = 0 → 2 ≤ j → allowed v → D (s-j+l+m) ≤ dim (cut t v)) := by
    induction m generalizing t v with
    | zero =>
      simp only [Nat.add_zero] at ht ⊢
      subst t
      constructor
      · by_cases he : (cut j v).Nonempty
        · obtain ⟨x, hx, hv⟩ := he
          refine le_trans (dim_mono ?_) (hf (jet x) (ha x hx)).1
          rintro y ⟨hy, hw⟩
          refine ⟨hy, ?_⟩
          funext i
          by_cases hi : i.val < j
          · exact (hw i hi).trans (hv i hi).symm
          · have ht' : i.val = 0 ∨ i.val < l ∨ j ≤ i.val := Or.inr (Or.inr (by omega))
            exact (ha y hy i ht').trans (ha x hx i ht').symm
        · rw [Set.not_nonempty_iff_eq_empty.mp he, dim_empty]
          exact bot_le
      · intro hd0 hj2 hv
        refine le_trans ((hf v hv).2 hd0 hj2).2.ge (dim_mono ?_)
        rintro x ⟨hx, he⟩
        exact ⟨hx, fun i _ => congrFun he i⟩
    | succ m ih =>
      let i : Fin n := ⟨t, by omega⟩
      have hnext (c : k) := ih (t+1) (by omega) (by omega) (Function.update v i c)
      rw [← Nat.add_assoc]
      constructor
      · refine hupper (cut t v) (Sum.inl i) (s-j+l+m) (cc t (by omega) v) fun c => ?_
        change dim {x | x ∈ cut i.val v ∧ x (Sum.inl i) = c} ≤ _
        rw [step]
        exact (hnext c).1
      · intro hd0 hj2 hv
        refine hlower (cut t v) (Sum.inl i) (s-j+l+m) fun c => ?_
        change _ ≤ dim {x | x ∈ cut i.val v ∧ x (Sum.inl i) = c}
        rw [step]
        refine (hnext c).2 hd0 hj2 fun u hu => ?_
        have hui : u ≠ i := by
          intro e
          subst u
          have hi : i.val = t := rfl
          have hl : 1 ≤ l := by unfold l; omega
          omega
        rw [Function.update_of_ne hui]
        exact hv u hu
  by_cases he : S.Nonempty
  · obtain ⟨x, hx, hb, hv⟩ := he
    have hl : l ≤ j := by unfold l; omega
    have hs : j ≤ s := by unfold s; omega
    have heq : S = cut (max b l) (jet x) := by
      ext y
      constructor
      · rintro ⟨hy, _, hw⟩
        refine ⟨hy, fun i hi => ?_⟩
        by_cases hi' : i.val < b
        · exact (hw i hi').trans (hv i hi').symm
        · have hi'' : i.val = 0 ∨ i.val < l ∨ j ≤ i.val := Or.inr (Or.inl (by omega))
          exact (ha y hy i hi'').trans (ha x hx i hi'').symm
      · rintro ⟨hy, hw⟩
        exact ⟨hy, hb, fun i hi => (hw i (by omega)).trans (hv i hi)⟩
    have h := recut (j-max b l) (max b l) (by omega) (by omega) (jet x)
    rw [show s-j+l+(j-max b l) = s-(b-l) by omega] at h
    rw [heq]
    exact ⟨h.1, fun hd0 hj2 _ => le_antisymm h.1 (h.2 hd0 hj2 (ha x hx))⟩
  · refine ⟨?_, fun _ _ h => (he h).elim⟩
    rw [Set.not_nonempty_iff_eq_empty.mp he, dim_empty]
    exact bot_le

end Jet55
end

section
namespace Jet55

theorem num_le {n h j d : ℕ} (hn : 2 ≤ n) (hh : h ≤ n) (hd : d ≤ 1)
    (hok : j + 2*d ≤ n) (hb : 2*j+3*d-n ≤ j)
    (hz : h < 2*j+3*d-n → h ≠ 0 ∧ (j+d)/2 ≤ h) :
    2*j+3*d - ((2*j+3*d-n) - (j+d)/2) ≤ n + min h (n/2) := by
  by_cases ht : h < 2*j+3*d-n
  · have hl := (hz ht).2
    omega
  · omega

theorem num_exists {n h : ℕ} (hn : 2 ≤ n) (hh : h ≤ n)
    (hc : n / 2 ≤ h ∨ (1 ≤ h ∧ h < n / 2 ∧ n ≤ 3*h + 2) ∨
      (h < n / 2 ∧ 3*h + 3 ≤ n ∧ Even (n+h) ∧ (h = 0 → 4 ≤ n))) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (2*j-n ≤ h ∨ (1 ≤ h ∧ j/2 ≤ h)) ∧
      2*j - (2*j-n - j/2) = n+min h (n/2) := by
  rcases hc with hlarge | ⟨hpos, hlt, hnear⟩ | ⟨hlt, hfar, ⟨j, hj⟩, hzero⟩
  · exact ⟨n, by omega⟩
  · exact ⟨2*h+1, by omega⟩
  · exact ⟨j, by omega⟩

end Jet55
end

theorem Conjectures.LanglandsBridges.SymmetricDivisorStationaryDimensions : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (n r : ℕ),
      (2 ≤ n →
      let J := Fin n ⊕ Fin r
      let X := J → k
      let I := Fin (n+1) × Fin 2
      let j := fun a : I => a.1.val
      let d := fun a : I => a.2.val
      let s := fun a => 2 * j a + 3 * d a
      let l := fun a => (j a + d a) / 2
      let b := fun a => s a - n
      let ok := fun a => j a + 2 * d a ≤ n
      let jet := fun (x : X) (i : Fin n) => x (Sum.inl i)
      let allowed := fun a (v : Fin n → k) =>
        ∀ i, ((i.val = 0 ∨ i.val < l a ∨ j a ≤ i.val) → v i = 0)
      let eqs := fun (P : Finset (MvPolynomial J k)) (x : X) =>
        ∀ f ∈ P, MvPolynomial.eval x f = 0
      let con := fun Y : Set X =>
        ∃ A : Finset (Finset (MvPolynomial J k) × Finset (MvPolynomial J k)),
          ∀ x, (x ∈ Y ↔ ∃ C ∈ A, eqs C.1 x ∧ ¬ eqs C.2 x)
      let dim := fun Y : Set X =>
        let L : Ideal (MvPolynomial J k) :=
          ⨅ x : ↥Y, RingHom.ker (MvPolynomial.eval x.val)
        ringKrullDim (MvPolynomial J k ⧸ L)
      let D := fun z : ℕ => (↑(z : ENat) : WithBot ENat)
      ∀ (A : I → Set X) (other : Set X),
        (dim other ≤ D 2 →
        (∀ a, (ok a → con (A a) ∧ dim (A a) ≤ D (s a) ∧
          ∀ x ∈ A a, allowed a (jet x))) →
        (∀ (a : I) (v : Fin n → k), (ok a → 1 ≤ j a → allowed a v →
          let Y := {x | x ∈ A a ∧ jet x = v}
          dim Y ≤ D (s a - j a + l a) ∧
          (d a = 0 → 2 ≤ j a → Y.Nonempty ∧ dim Y = D (s a - j a + l a)))) →
        ∀ P : Fin n → k,
          let h := sInf {z : ℕ | z = n ∨ ∃ i : Fin n, i.val = z ∧ P i ≠ 0}
          let S := fun a =>
            {x : X | x ∈ A a ∧ b a ≤ j a ∧
              ∀ i : Fin n, (i.val < b a → jet x i = P i)}
          let Y := other ∪ {x : X | ∃ a, ok a ∧ x ∈ S a}
          let M := n + min h (n / 2)
          (∀ a, (ok a → 1 ≤ j a →
            dim (S a) ≤ D (s a - (b a - l a)) ∧
            (d a = 0 → 2 ≤ j a → (S a).Nonempty →
              dim (S a) = D (s a - (b a - l a))))) ∧
          dim Y ≤ D M ∧
          ((n / 2 ≤ h ∨ (1 ≤ h ∧ h < n / 2 ∧ n ≤ 3*h + 2) ∨
            (h < n / 2 ∧ 3*h + 3 ≤ n ∧ Even (n+h) ∧ (h = 0 → 4 ≤ n))) →
            dim Y = D M) ∧
          (∀ Z : Set X, (Z ⊆ Y → dim Z ≤ D M ∧ (h = 1 → dim Z ≤ D (n+1))))))) := by
  classical
  intro k _ _ _ n r hn J X I j d s l b ok jet allowed eqs con dim D A other ho hA hf P h S Y M
  have hd (a : I) : d a ≤ 1 := Nat.le_of_lt_succ a.2.isLt
  have hS (a : I) (ha : ok a) (hj : 1 ≤ j a) :
      dim (S a) ≤ D (s a - (b a - l a)) ∧
      (d a = 0 → 2 ≤ j a → (S a).Nonempty → dim (S a) = D (s a - (b a - l a))) :=
    Jet55.stratum n r Jet55.upper Jet55.lower (j a) (d a) (A a) P (hd a) ha hj
      (hA a ha).1 (hA a ha).2.2 (fun v hv => hf a v ha hj hv)
  have dmono : Monotone D := by
    intro x y hxy
    exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hxy)
  let T := {z : ℕ | z = n ∨ ∃ i : Fin n, i.val = z ∧ P i ≠ 0}
  have hT : n ∈ T := Or.inl rfl
  have hmin : ∀ i : Fin n, P i ≠ 0 → h ≤ i.val :=
    fun i hi ↦ Nat.sInf_le (s := T) (Or.inr ⟨i,rfl,hi⟩)
  have hhn : h ≤ n := Nat.sInf_le hT
  have hmem : h ∈ T := Nat.sInf_mem ⟨n,hT⟩
  have hle (a : I) (ha : ok a) : dim (S a) ≤ D M := by
    by_cases hx : (S a).Nonempty
    · obtain ⟨x,hxA,hb,hxP⟩ := hx
      by_cases hj : 1 ≤ j a
      · apply (hS a ha hj).1.trans
        apply dmono
        apply Jet55.num_le hn hhn (hd a) ha hb
        intro e
        change h < b a at e
        have hjn : j a ≤ n := Nat.le_trans (Nat.le_add_right _ _) ha
        rcases hmem with he | ⟨i,hi,hip⟩
        · exact False.elim ((not_lt_of_ge (hb.trans (hjn.trans he.ge))) e)
        have hne : jet x i ≠ 0 := by rw [hxP i (hi ▸ e : i.val < b a)]; exact hip
        have hnz := mt ((hA a ha).2.2 x hxA i) hne
        change h ≠ 0 ∧ l a ≤ h
        rw [← hi]
        exact ⟨fun h0 => hnz (Or.inl h0), le_of_not_gt (fun hlt => hnz (Or.inr (Or.inl hlt)))⟩
      · refine (Jet55.dim_mono (show S a ⊆ A a from fun _ hx ↦ hx.1)).trans
          ((hA a ha).2.1.trans (dmono ?_))
        change s a - n ≤ j a at hb
        change s a ≤ n + min h (n/2)
        omega
    · rw [Set.not_nonempty_iff_eq_empty.mp hx]
      exact (Jet55.dim_empty.trans_le bot_le)
  have hu : dim Y ≤ D M := by
    have he : Y = other ∪ ⋃ a ∈ {a | ok a}, S a := by
      ext x
      simp [Y]
    rw [he]
    change Jet55.dim (_ ∪ _) ≤ _
    rw [Jet55.dim_union]
    exact max_le (ho.trans (dmono (hn.trans (Nat.le_add_right _ _))))
      (Jet55.dim_biUnion_le (Set.toFinite _) S hle)
  refine ⟨hS, hu, ?_, ?_⟩
  · intro hc
    obtain ⟨u,hu2,hun,hcond,heq⟩ := Jet55.num_exists hn hhn hc
    let a : I := (⟨u, Nat.lt_succ_of_le hun⟩,0)
    have ha : ok a := by change u + 2*0 ≤ n; omega
    have hj : j a = u := rfl
    have hda : d a = 0 := rfl
    have hb : b a = 2*u-n := by simp [b,s,hj,hda]
    have hl : l a = u/2 := by simp [l,hj,hda]
    let v : Fin n → k := fun i => if i.val < b a then P i else 0
    have hv : allowed a v := by
      intro i hi
      rw [hj,hl] at hi
      unfold v
      split
      · rename_i he
        rw [hb] at he
        by_contra hne
        have := hmin i hne
        omega
      · rfl
    obtain ⟨⟨x,hxA,hxv⟩,_⟩ := (hf a v ha (by omega) hv).2 hda (by omega)
    have hx : x ∈ S a := by
      refine ⟨hxA,by omega,?_⟩
      intro i hi
      rw [hxv]
      simp [v,hi]
    have he := (hS a ha (by omega)).2 hda (by omega) ⟨x,hx⟩
    have hm : s a - (b a - l a) = M := by simp [hb,hl,s,hda,hj,M,heq]
    rw [hm] at he
    exact le_antisymm hu (he.ge.trans (Jet55.dim_mono
      (show S a ⊆ Y from fun _ hx ↦ Or.inr ⟨a,ha,hx⟩)))
  · intro Z hZ
    have hz := (Jet55.dim_mono hZ).trans hu
    refine ⟨hz, fun hh ↦ hz.trans (dmono ?_)⟩
    unfold M
    omega
