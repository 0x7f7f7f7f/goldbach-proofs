import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Curves
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.OpenCell
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Flags
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.MatrixGroup
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Bruhat
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Reflections

/- 从轨道闭包到几何不稳定性，旗的下降与正权判据。 -/

namespace LiuWeyl

namespace WN

variable {k E A R : Type} [Field k] [Field E] [CommRing A] [CommRing R]

theorem finite_type_point [Algebra k A] [Algebra k E] [IsAlgClosed E]
    [Nontrivial A] [Algebra.FiniteType k A] : Nonempty (A →ₐ[k] E) := by
  obtain ⟨J,hJ⟩ := Ideal.exists_maximal A
  let _ : Field (A ⧸ J) := Ideal.Quotient.field J
  have hdim : Module.Finite k (A ⧸ J) := finite_of_finite_type_of_isJacobsonRing k _
  let e : (A ⧸ J) →ₐ[k] E := IsAlgClosed.lift
  exact ⟨e.comp (Ideal.Quotient.mkₐ k J)⟩

theorem generic_field [IsDomain A] (φ : A →+* R) (hφ : Function.Injective φ) :
    ∃ (L : Type) (_ : Field L) (q : R →+* L), Function.Injective (q.comp φ) := by
  let S := (⊥ : Ideal A).primeCompl.map φ
  have hs : Disjoint ((⊥ : Ideal R) : Set R) S := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨x,hx',rfl⟩
    exact hx' (Ideal.mem_bot.mpr (hφ ((Ideal.mem_bot.mp hx).trans (map_zero φ).symm)))
  obtain ⟨Q,hQ,_,hdis⟩ := Ideal.exists_le_prime_disjoint ⊥ S hs
  let _ := hQ
  let L := FractionRing (R ⧸ Q)
  let q := (algebraMap (R ⧸ Q) L).comp (Ideal.Quotient.mk Q)
  refine ⟨L,inferInstance,q,?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  have hm : φ x ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective (R ⧸ Q) L
    rw [map_zero]
    exact hx
  exact Set.disjoint_left.mp hdis hm ⟨x,fun h => hn (Ideal.mem_bot.mp h),rfl⟩

/-- An embedding of A in an algebraically closed field extends over
any specified finite collection of elements of an A-algebra in which
the structure map is injective. -/
theorem finite_lift [IsDomain A] [IsAlgClosed E]
    (φ : A →+* R) (hφ : Function.Injective φ) (e : A →+* E) (he : Function.Injective e)
    (S : Set R) (hS : S.Finite) :
    ∃ (B : Subring R) (ψ : B →+* E), S ⊆ B ∧
      ∃ j : A →+* B, (∀ a, (j a : R) = φ a) ∧ ∀ a, ψ (j a) = e a := by
  obtain ⟨L,_,q,hq⟩ := generic_field φ hφ
  let F := FractionRing A
  let u : F →+* E := IsFractionRing.lift he
  let v : F →+* L := IsFractionRing.lift hq
  let _ := u.toAlgebra
  let _ := v.toAlgebra
  let C := Algebra.adjoin F (q '' S)
  have hf : Algebra.FiniteType F C := Algebra.FiniteType.adjoin_of_finite (hS.image q)
  obtain ⟨r⟩ := finite_type_point (k := F) (A := C) (E := E)
  let B := C.toSubring.comap q
  let b : B →+* C := (q.comp B.subtype).codRestrict C.toSubring (fun x => x.property)
  have heq (x) : (algebraMap F C (algebraMap A F x) : L) = q (φ x) :=
    IsFractionRing.lift_algebraMap hq x
  have hB (x) : φ x ∈ B := by
    change q (φ x) ∈ C
    rw [← heq]
    exact Subtype.property _
  let j := φ.codRestrict B hB
  refine ⟨B,r.toRingHom.comp b,fun x hx => ?_,j,fun _ => rfl,fun x => ?_⟩
  · exact Algebra.subset_adjoin ⟨x,hx,rfl⟩
  · have eq : b (j x) = algebraMap F C (algebraMap A F x) := Subtype.ext (heq x).symm
    change r (b (j x)) = _
    rw [eq,r.commutes]
    exact IsFractionRing.lift_algebraMap he x

theorem finite_branch [IsAlgClosed k] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    {I : Type} [Fintype I] (P : I → (A →ₐ[k] k) → Prop)
    (h : ∀ s, ∃ i, P i s) :
    ∃ i, ∀ x : A, (∀ s, P i s → s x = 0) → x = 0 := by
  classical
  by_contra! he
  choose x hx hx' using he
  have hprod : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hx' i
  apply hprod
  refine IsNilpotent.eq_zero (WC.nil_of_points k _ ?_)
  intro e
  obtain ⟨i,hi⟩ := h e
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hx i e hi)

end WN

noncomputable section
namespace WN

open WY

variable {k R E A : Type} [Field k] [CommRing R] [Field E] [CommRing A] {n : ℕ}
    {G : Set (M k n)}

def entries (x : M R n) := Set.range (WG.coords x) ∪ Set.range (WG.coords x⁻¹)

theorem entries_finite (x : M R n) : (entries x).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

def inside (B : Subring R) (x : M R n) (h : Set.range (WG.coords x) ⊆ B) : M B n :=
  Matrix.of fun i j => ⟨x i j,h ⟨(i,j),rfl⟩⟩

theorem on_of_map (a : k →+* A) (f : A →+* R) (hf : Function.Injective f)
    (x : M A n) (hx : On G (f.comp a) (x.map f)) : On G a x := by
  intro p hp
  apply hf
  rw [MvPolynomial.eval₂_comp_left,map_zero]
  exact hx p hp

theorem matrix_map_inj (f : A →+* R) (hf : Function.Injective f) {x y : M A n}
    (he : x.map f = y.map f) : x = y := by
  ext i j
  exact hf (congrArg (fun z : M R n => z i j) he)

theorem inside_pts (B : Subring R) (a : k →+* B)
    (x : M R n) (hx : pts G (B.subtype.comp a) x) (hB : entries x ⊆ B) :
    ∃ y : M B n, y.map B.subtype = x ∧ pts G a y := by
  let y := inside B x (Set.Subset.trans Set.subset_union_left hB)
  let z := inside B x⁻¹ (Set.Subset.trans Set.subset_union_right hB)
  have hy : y.map B.subtype = x := rfl
  have hz : z.map B.subtype = x⁻¹ := rfl
  have hf : Function.Injective B.subtype := Subtype.val_injective
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hx.1
  refine ⟨y,hy,⟨⟨y,z,?_,?_⟩,rfl⟩,on_of_map _ _ hf _ hx.2⟩
  · apply matrix_map_inj _ hf
    rw [Matrix.map_mul,hy,hz,Matrix.mul_nonsing_inv _ hd,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · apply matrix_map_inj _ hf
    rw [Matrix.map_mul,hz,hy,Matrix.nonsing_inv_mul _ hd,
      Matrix.map_one _ (map_zero _) (map_one _)]

theorem model_pts [Algebra k E] (x : M E n) (hx : pts G (algebraMap k E) x) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A)
      (_ : Algebra.FiniteType k A) (e : A →ₐ[k] E) (_ : Function.Injective e)
      (y : M A n), pts G (algebraMap k A) y ∧ y.map e = x := by
  let B := Algebra.adjoin k (entries x)
  have hf : Algebra.FiniteType k B := Algebra.FiniteType.adjoin_of_finite (entries_finite x)
  obtain ⟨y,hy,hy'⟩ := inside_pts B.toSubring (algebraMap k B) x hx
    (fun _ h => Algebra.subset_adjoin h)
  exact ⟨B,inferInstance,inferInstance,inferInstance,hf,B.val,Subtype.val_injective,y,hy',hy⟩

theorem finite_factor [Algebra k E] [Algebra k A] [IsDomain A] [IsAlgClosed E]
    (e : A →ₐ[k] E) (he : Function.Injective e)
    (φ : A →+* R) (hφ : Function.Injective φ) (x : M A n) (z : M k n)
    (w : Fin n → ℤ) (p q : M R n) (hp : pts G (φ.comp (algebraMap k A)) p)
    (hq : pts G (φ.comp (algebraMap k A)) q)
    (hp' : ∀ i j, w i - w j < 0 → p i j = 0)
    (hq' : ∀ i j, w i - w j < 0 → q i j = 0)
    (h : x.map φ = p * z.map (φ.comp (algebraMap k A)) * q) :
    ∃ P Q : M E n, pts G (algebraMap k E) P ∧ pts G (algebraMap k E) Q ∧
      High w 0 P ∧ High w 0 Q ∧ x.map e = P * z.map (algebraMap k E) * Q := by
  obtain ⟨B,ψ,hB,j,hj,hψ⟩ := finite_lift φ hφ e.toRingHom he _
    ((entries_finite p).union (entries_finite q))
  let c := j.comp (algebraMap k A)
  have hc : B.subtype.comp c = φ.comp (algebraMap k A) := RingHom.ext fun t => hj _
  have hc' : ψ.comp c = algebraMap k E :=
    RingHom.ext fun t => (hψ _).trans (e.commutes t)
  rw [← hc] at hp hq
  obtain ⟨P,hP,hP'⟩ := inside_pts B c p hp (Set.Subset.trans Set.subset_union_left hB)
  obtain ⟨Q,hQ,hQ'⟩ := inside_pts B c q hq (Set.Subset.trans Set.subset_union_right hB)
  have heq : x.map j = P * z.map c * Q := by
    apply matrix_map_inj B.subtype Subtype.val_injective
    have hx : (x.map j).map B.subtype = x.map φ := Matrix.ext fun i l => hj _
    have hz : (z.map c).map B.subtype = z.map (φ.comp (algebraMap k A)) :=
      congrArg (fun a : k →+* R => z.map a) hc
    rw [Matrix.map_mul, Matrix.map_mul, hP,hQ,hx,hz,h]
  have transfer {Y : M B n} {y : M R n} (hY : Y.map B.subtype = y)
      (hy : ∀ i j, w i - w j < 0 → y i j = 0) : High w 0 (Y.map ψ) := by
    intro i j hij
    have he : Y i j = 0 := Subtype.ext
      ((congrArg (fun x : M R n => x i j) hY).trans (hy i j hij))
    rw [Matrix.map_apply, he,map_zero]
  have hPψ := hP'.map ψ
  have hQψ := hQ'.map ψ
  rw [hc'] at hPψ hQψ
  refine ⟨P.map ψ,Q.map ψ,hPψ,hQψ,transfer hP hp',transfer hQ hq',?_⟩
  have hx : (x.map j).map ψ = x.map e := Matrix.ext fun i l => hψ _
  have hz : (z.map c).map ψ = z.map (algebraMap k E) :=
    congrArg (fun a : k →+* E => z.map a) hc'
  rw [← hx,heq,Matrix.map_mul,Matrix.map_mul,hz]

end WN
end

namespace WN

open WY MvPolynomial

variable {k L ι : Type} [Field k] [Field L] [IsAlgClosed k] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ}

/-- Specialize an integral tuple into an algebraically closed constant
field, preserving every polynomial equality in the residue field. -/
theorem residue_tuple [Finite ι] (a : k →+* L) (V : ValuationSubring L)
    (hk : ∀ c : k, a c ∈ V) (x : ι → L) (hx : ∀ i, x i ∈ V) :
    ∃ y : ι → k, ∀ f g : MvPolynomial ι k,
      eval₂ a x f - eval₂ a x g ∈ V.nonunits → eval y f = eval y g := by
  let c : k →+* V := a.codRestrict V.toSubring hk
  let ψ := eval₂Hom c (fun i => (⟨x i,hx i⟩ : V))
  let I := RingHom.ker ((IsLocalRing.residue V).comp ψ)
  have hp : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨J,hJ,hIJ⟩ := I.exists_le_maximal hp.ne_top
  obtain ⟨y,rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hJ
  have he (p : MvPolynomial ι k) : (ψ p : L) = eval₂ a x p := by
    change V.toSubring.subtype (eval₂ c _ _) = _
    rw [eval₂_comp_left]
    rfl
  refine ⟨y,fun f g hfg => ?_⟩
  have hm : f-g ∈ I := by
    change IsLocalRing.residue V (ψ (f-g)) = 0
    rw [IsLocalRing.residue_eq_zero_iff, ← V.coe_mem_nonunits_iff,he]
    change eval₂Hom a x (f-g) ∈ V.nonunits
    rw [map_sub]
    exact hfg
  have h' := (mem_vanishingIdeal_singleton_iff y (f-g)).mp (hIJ hm)
  rwa [aeval_eq_eval,map_sub,sub_eq_zero] at h'

theorem nonunit_zero (V : ValuationSubring L) : (0 : L) ∈ V.nonunits := by
  rw [V.mem_nonunits_iff_or]
  exact Or.inl rfl

theorem residue_matrix (a : k →+* L) (V : ValuationSubring L)
    (hk : ∀ c : k, a c ∈ V) (u : M L n) (hu : ∀ i j, u i j ∈ V) :
    ∃ z : M k n, ∀ f g : WG.P k n,
      eval₂ a (WG.coords u) f - eval₂ a (WG.coords u) g ∈ V.nonunits →
      eval (WG.coords z) f = eval (WG.coords z) g := by
  obtain ⟨y,hy⟩ := residue_tuple a V hk (WG.coords u) (fun i => hu i.1 i.2)
  exact ⟨Matrix.of fun i j => y (i,j), hy⟩

omit [IsAlgClosed k] in
theorem transfer_minor (a : k →+* L) (w : Fin n → ℤ) (u : M L n) (s : M k n) :
    eval₂ a (WG.coords u) (minor w (WG.genericMatrix k n * s.map C)) =
    minor w (u * s.map a) := by
  let φ := eval₂Hom a (WG.coords u)
  have he : (WG.genericMatrix k n).map φ = u := by
    ext i j
    exact eval₂Hom_X' _ _ (i,j)
  have hc : (s.map (C : k →+* WG.P k n)).map φ = s.map a := by
    ext i j
    exact eval₂_C a _ _
  change φ (minor _ _) = _
  rw [map_minor,Matrix.map_mul,he,hc]

theorem residue_lower [Infinite k] [Algebra k L] (h : GroupData G)
    (hc : ∀ z : M k n, IsUnit z → WG.point G z → z ∈ G)
    (hw : co G w) (hb : Bruhat G w) (V : ValuationSubring L)
    (hk : ∀ c : k, algebraMap k L c ∈ V) (u : M L n) (hu : ∀ i j, u i j ∈ V)
    (hp : WG.point G u) (hl : Lower w u)
    (hf : ∀ s ∈ G, minor w (u*s.map (algebraMap k L)) -
      minor w (s.map (algebraMap k L)) ∈ V.nonunits)
    (i j : Fin n) (hij : w i < w j) : u i j ≠ 1 := by
  intro h1
  obtain ⟨z,hz⟩ := residue_matrix _ V hk u hu
  have hcoords (r s : Fin n) (c : k) (he : u r s = algebraMap k L c) : z r s = c := by
    have ht := hz (X (r,s)) (C c)
    rw [eval₂_X,eval₂_C,eval_X,eval_C] at ht
    apply ht
    change u r s - algebraMap k L c ∈ _
    rw [he,sub_self]
    exact nonunit_zero _
  have hl' : Lower w z := by
    intro r s hrs
    refine hcoords _ _ _ ?_
    rw [hl r s hrs]
    exact congrArg (fun a : M L n => a r s)
      (Matrix.map_one (algebraMap k L) (map_zero _) (map_one _)).symm
  have hp' : WG.point G z := by
    intro f h'
    rw [WG.ev_self]
    have ht := hz f 0
    rw [eval₂_zero,map_zero] at ht
    apply ht
    change WG.ev u f - 0 ∈ V.nonunits
    rw [hp _ h',sub_zero]
    exact nonunit_zero _
  have hf' (s : M k n) (hs : s ∈ G) : minor w (z*s) = minor w s := by
    have ht := hz (minor w (WG.genericMatrix k n * s.map C)) (C (minor w s))
    rw [transfer_minor,eval₂_C, map_minor,eval_C] at ht
    specialize ht (hf s hs)
    change eval₂ (RingHom.id k) _ _ = _ at ht
    rw [transfer_minor] at ht
    exact ht
  have e := minor_separates h hw hb (hc _ hl'.unit hp') hl' hf'
  have h' := hcoords i j 1 (h1.trans (map_one _).symm)
  rw [e,Matrix.one_apply_ne (fun he => (ne_of_lt hij) (congrArg w he))] at h'
  exact zero_ne_one h'

end WN

namespace WN

open WY

variable {L : Type} [Field L] {n : ℕ} {V : ValuationSubring L} {x y : M L n}

def Bdd (V : ValuationSubring L) (x : M L n) : Prop := ∀ i j, x i j ∈ V
def Tiny (V : ValuationSubring L) (x : M L n) : Prop := ∀ i j, x i j ∈ V.nonunits

theorem Bdd.adjugate (hx : Bdd V x) : Bdd V x.adjugate := by
  let u : M V n := Matrix.of fun i j => ⟨x i j,hx i j⟩
  have he : V.toSubring.subtype.mapMatrix u.adjugate = x.adjugate :=
    RingHom.map_adjugate _ u
  rw [← he]
  exact fun i j => (u.adjugate i j).property

theorem tiny_mul {a b : L} (ha : a ∈ V) (hb : b ∈ V.nonunits) :
    a*b ∈ V.nonunits :=
  V.mem_nonunits_iff.mpr (lt_of_le_of_lt
    ((V.valuation_le_iff _ _).mpr ⟨⟨a,ha⟩,rfl⟩) (V.mem_nonunits_iff.mp hb))

theorem Tiny.left (hy : Tiny V y) (hx : Bdd V x) : Tiny V (x*y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact V.nonunits.sum_mem fun t _ => tiny_mul (hx i t) (hy t j)

theorem Tiny.right (hx : Tiny V x) (hy : Bdd V y) : Tiny V (x*y) := by
  intro i j
  rw [Matrix.mul_apply]
  refine V.nonunits.sum_mem fun t _ => ?_
  rw [mul_comm]
  exact tiny_mul (hy t j) (hx i t)

theorem Tiny.conj {a b : M L n} (hx : Tiny V (x-y)) (ha : Bdd V a) (hb : Bdd V b) :
    Tiny V (a*x*b - a*y*b) := by
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  exact (hx.left ha).right hb

theorem High.adj {w : Fin n → ℤ} {c : ℤ} (hu : IsUnit x) (hy : High w c (x*y*x⁻¹)) :
    High w c (x*y*x.adjugate) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have he : x.adjugate = x.det • x⁻¹ := by
    rw [x.nonsing_inv_apply hd, smul_smul, mul_comm, hd.val_inv_mul, one_smul]
  intro i j hij
  rw [he, Matrix.mul_smul, Matrix.smul_apply,hy _ _ hij,smul_zero]

theorem High.of_adj {w : Fin n → ℤ} {c : ℤ} (hu : IsUnit x)
    (hy : High w c (x*y*x.adjugate)) : High w c (x*y*x⁻¹) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  intro i j hij
  rw [x.nonsing_inv_apply hd,Matrix.mul_smul, Matrix.smul_apply,hy _ _ hij,smul_zero]

end WN

namespace WN

open WY MvPolynomial

variable {k E L : Type} [Field k] [Field E] [Field L] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ} {c : ℤ}

theorem eval_adj_conj (a : E →+* L) (t : M L n) (x : M E n) (i j : Fin n) :
    eval₂ a (WG.coords t) ((WG.genericMatrix E n * x.map (C : E →+* WG.P E n) *
      (WG.genericMatrix E n).adjugate) i j) = (t*x.map a*t.adjugate) i j := by
  let φ := eval₂Hom a (WG.coords t)
  have h1 : (WG.genericMatrix E n).map φ = t := by
    ext r s
    exact eval₂Hom_X' _ _ (r,s)
  have h2 : (x.map (C : E →+* WG.P E n)).map φ = x.map a := by
    ext r s
    exact eval₂_C _ _ _
  have h3 : (WG.genericMatrix E n).adjugate.map φ = t.adjugate :=
    (RingHom.map_adjugate φ _).trans (congrArg Matrix.adjugate h1)
  change ((WG.genericMatrix E n * x.map (C : E →+* WG.P E n) * (WG.genericMatrix E n).adjugate).map φ) i j = _
  rw [Matrix.map_mul,Matrix.map_mul,h1,h2,h3]

theorem specialize_lower [IsAlgClosed E] (a : k →+* E) (b : E →+* L) (V : ValuationSubring L)
    (he : ∀ c : E, b c ∈ V) (x : M E n) (y u : M L n)
    (hxy : Tiny V (y-x.map b)) (hu : Bdd V u)
    (hp : On G (b.comp a) u) (hl : Lower w u) (hh : High w c (u*y*u⁻¹)) :
    ∃ t : M E n, pts G a t ∧ Lower w t ∧ High w c (t*x*t⁻¹) := by
  obtain ⟨t,ht⟩ := residue_matrix b V he u hu
  have hl' : Lower w t := by
    intro i j hij
    have he' := ht (X (i,j)) (C ((1 : M E n) i j))
    rw [eval₂_X,eval₂_C,eval_X,eval_C] at he'
    apply he'
    change u i j - b ((1 : M E n) i j) ∈ _
    have e : b ((1 : M E n) i j) = (1 : M L n) i j :=
      congrArg (fun z : M L n => z i j) (Matrix.map_one b (map_zero _) (map_one _))
    rw [hl _ _ hij,e,sub_self]
    exact nonunit_zero _
  refine ⟨t, ⟨hl'.unit, ?_⟩, hl', High.of_adj hl'.unit ?_⟩
  · intro p hzero
    have e := ht (MvPolynomial.map a p) 0
    rw [eval₂_map,eval₂_zero,eval_map,map_zero] at e
    apply e
    rw [hp p hzero,sub_zero]
    exact nonunit_zero _
  · intro i j hij
    have e := ht 0 ((WG.genericMatrix E n * x.map (C : E →+* WG.P E n) * (WG.genericMatrix E n).adjugate) i j)
    rw [eval₂_zero,eval_adj_conj,map_zero] at e
    have hm := hxy.conj hu hu.adjugate i j
    rw [Matrix.sub_apply, High.adj hl.unit hh i j hij] at hm
    specialize e hm
    change 0 = eval₂ (RingHom.id E) _ _ at e
    rw [eval_adj_conj] at e
    exact e.symm

end WN

namespace WN

open WY

variable {L : Type} [Field L] [IsAlgClosed L] {n : ℕ}
    {w : Fin n → ℤ} {u : M L n}

/-- Scale the negative coordinates until the first of them reaches the
boundary of the valuation ring. -/
theorem balance (V : ValuationSubring L) (hu : Lower w u)
    (hbad : ¬ ∀ i j, u i j ∈ V) :
    ∃ t : L, t ∈ V.nonunits ∧ (∀ i j, scaled w u t i j ∈ V) ∧
      ∃ i j, w i < w j ∧ scaled w u t i j = 1 := by
  classical
  let S := Finset.univ.filter (fun a : Fin n × Fin n => u a.1 a.2 ∉ V)
  have hs (a : Fin n × Fin n) : a ∈ S ↔ u a.1 a.2 ∉ V := by simp [S]
  have hne : S.Nonempty := by
    push Not at hbad
    obtain ⟨i,j,hij⟩ := hbad
    exact ⟨(i,j),(hs _).mpr hij⟩
  have hlt (a) (ha : a ∈ S) : w a.1 < w a.2 := by
    by_contra! h
    apply (hs a).mp ha
    rw [hu _ _ h, Matrix.one_apply]
    split
    · exact V.one_mem
    · exact V.zero_mem
  have hroots (a) (ha : a ∈ S) : ∃ t : L, t ∈ V.nonunits ∧ scaled w u t a.1 a.2 = 1 := by
    have hx := (hs a).mp ha
    have hx' : u a.1 a.2 ≠ 0 := fun e => hx (e.symm ▸ V.zero_mem)
    let d := (w a.2 - w a.1).toNat
    have hd : 0 < d := by
      have he := hlt a ha
      dsimp only [d]
      omega
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (u a.1 a.2) hd
    refine ⟨c⁻¹,V.inv_mem_nonunits_iff.mpr (Or.inr ?_),?_⟩
    · exact fun h => hx (hc ▸ V.toSubring.pow_mem h d)
    · change u a.1 a.2 * c⁻¹ ^ d = 1
      rw [inv_pow,hc,mul_inv_cancel₀ hx']
  choose! r hr using hroots
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image S (fun i => V.valuation (r i)) hne
  refine ⟨r a,(hr a ha).1,?_,a.1,a.2,hlt a ha,(hr a ha).2⟩
  intro i j
  by_cases hij : u i j ∈ V
  · exact V.toSubring.mul_mem hij (V.toSubring.pow_mem (V.nonunits_subset (hr a ha).1) _)
  have h' := (hs (i,j)).mpr hij
  obtain ⟨d,hd⟩ := (V.valuation_le_iff _ _).mp (hm (i,j) h')
  have h1 : u i j * (r (i,j)) ^ (w j - w i).toNat = 1 := (hr _ h').2
  change u i j * (r a) ^ (w j - w i).toNat ∈ V
  rw [← hd, mul_pow, mul_left_comm, h1, mul_one]
  exact V.toSubring.pow_mem d.property _

end WN

namespace WN

open WY

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [IsAlgClosed L]
    [Infinite k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}

theorem integral_lower (h : GroupData G)
    (hc : ∀ z : M k n, IsUnit z → WG.point G z → z ∈ G)
    (hw : co G w) (hb : Bruhat G w) (V : ValuationSubring L)
    (hk : ∀ c : k, algebraMap k L c ∈ V) (u : M L n)
    (hp : WG.point G u) (hl : Lower w u)
    (hf : ∀ s ∈ G, minor w (u*s.map (algebraMap k L)) ∈ V) :
    ∀ i j, u i j ∈ V := by
  by_contra hbad
  obtain ⟨t,ht,hu,i,j,hij,h1⟩ := balance V hl hbad
  exact residue_lower h hc hw hb V hk _ hu (scaled_point h hw hl hp t)
    (scaled_lower hl t) (scaled_minor h hw V hk hl hf t ht) i j hij h1

theorem bounded_factor (h : GroupData G)
    (hc : ∀ z : M k n, IsUnit z → WG.point G z → z ∈ G)
    (hw : co G w) (hb : Bruhat G w) (V : ValuationSubring L)
    (hk : ∀ c : k, algebraMap k L c ∈ V)
    (g : M L n) (hg : WG.point G g) (hg' : IsUnit g) :
    ∃ z ∈ G, ∃ q u : M L n, High w 0 q ∧ Lower w u ∧
      q * (g*z.map (algebraMap k L)) = u ∧ IsUnit q ∧ WG.point G u ∧
      ∀ i j, u i j ∈ V := by
  obtain ⟨z,hz,q,u,hq,hu,he,hq',hu',hh⟩ := integral_minors h hw V hk g hg hg'
  exact ⟨z,hz,q,u,hq,hu,he,hq',hu',integral_lower h hc hw hb V hk u hu' hu hh⟩

end WN

namespace WN

open WY

variable {k E L : Type} [Field k] [Field E] [Field L]
    [IsAlgClosed k] [IsAlgClosed E] [IsAlgClosed L] [Infinite k] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ} {c : ℤ}

/-- A geometric weight filtration survives specialization. The Bruhat
decomposition is used over the constant field only. -/
theorem specialize_moves (h : GroupData G)
    (hc : ∀ z : M k n, IsUnit z → WG.point G z → z ∈ G)
    (hw : co G w) (hb : Bruhat G w)
    (a : k →+* E) (b : E →+* L) (V : ValuationSubring L)
    (he : ∀ c : E, b c ∈ V) (x : M E n) (y g : M L n)
    (hxy : Tiny V (y-x.map b)) (hm : Moves G (b.comp a) y w c g) :
    ∃ t : M E n, Moves G a x w c t := by
  let r := b.comp a
  let _ := r.toAlgebra
  obtain ⟨z,hz,q,u,hq,hl,eq,hq',hp,hu⟩ :=
    bounded_factor h hc hw hb V (fun t => he (a t)) g hm.1.2 hm.1.1
  let v := z⁻¹.map a
  let s := v.map b
  have hv : pts G a v := pts.base h (h.group _ hz).2.1 a
  have es : z.map r * s = 1 := by
    change z.map r * z⁻¹.map r = 1
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (h.det hz),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hs : Bdd V s := fun _ _ => he _
  have hs' : Bdd V s⁻¹ := by
    rw [Matrix.inv_eq_left_inv es]
    exact fun _ _ => he _
  have hh : High w c (u*(s*y*s⁻¹)*u⁻¹) := by
    rw [← conj_mul, ← eq, Matrix.mul_assoc q, Matrix.mul_assoc g,
      show z.map (algebraMap k L) * s = 1 from es, Matrix.mul_one,conj_mul]
    exact hm.2.conj hq hq'
  have hxy' : Tiny V (s*y*s⁻¹ - (v*x*v⁻¹).map b) := by
    rw [Matrix.map_mul,Matrix.map_mul,matrix_map_inv hv.1]
    exact hxy.conj hs hs'
  obtain ⟨t,ht,_,hh'⟩ := specialize_lower a b V he _ _ _ hxy' hu hp hl hh
  refine ⟨t*v,pts.mul h ht hv,?_⟩
  rw [conj_mul]
  exact hh'

end WN

namespace WN

variable {R E ι σ : Type} [CommRing R] [Field E]

/-- A specialization of R-valued coordinates can be realized inside a
valuation ring of an algebraically closed overfield. -/
theorem valuative_specialization {A : Type} [CommRing A]
    (φ : A →+* R) (e : A →+* E) (h : ∀ x, φ x = 0 → e x = 0) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (q : R →+* L)
      (V : ValuationSubring L), (∀ x, q (φ x) ∈ V) ∧
      ∀ x, e x = 0 → q (φ x) ∈ V.nonunits := by
  let P := RingHom.ker e
  let _ : P.IsPrime := RingHom.ker_isPrime e
  let S := P.primeCompl.map φ
  have hs : Disjoint ((⊥ : Ideal R) : Set R) S := by
    rw [Set.disjoint_left]
    rintro _ hzero ⟨a,ha,rfl⟩
    exact ha (h a (Ideal.mem_bot.mp hzero))
  obtain ⟨Q,hQ,_,hdis⟩ := Ideal.exists_le_prime_disjoint ⊥ S hs
  let _ := hQ
  let F := FractionRing (R ⧸ Q)
  let L := AlgebraicClosure F
  let j := (algebraMap F L).comp (algebraMap (R ⧸ Q) F)
  have hj : Function.Injective j :=
    (algebraMap F L).injective.comp (IsFractionRing.injective (R ⧸ Q) F)
  let q := j.comp (Ideal.Quotient.mk Q)
  let ψ := q.comp φ
  have hk (x) (hx : ψ x = 0) : e x = 0 := by
    by_contra he
    have hm : φ x ∈ Q := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply hj
      rw [map_zero]
      exact hx
    exact Set.disjoint_left.mp hdis hm ⟨x,he,rfl⟩
  let I := P.map ψ.rangeRestrict
  have hi : I ≠ ⊤ := by
    intro ht
    have h1 : (1 : ψ.range) ∈ I := ht.symm ▸ Submodule.mem_top
    obtain ⟨x,hx,hx'⟩ := (Ideal.mem_map_iff_of_surjective _
      ψ.rangeRestrict_surjective).mp h1
    have hx1 : ψ x = 1 := congrArg Subtype.val hx'
    have hh := hk (x-1) (by rw [map_sub,hx1,map_one,sub_self])
    rw [map_sub, RingHom.mem_ker.mp hx, map_one, sub_eq_zero] at hh
    exact zero_ne_one hh
  obtain ⟨V,hV,hI⟩ := I.image_subset_nonunits_valuationSubring hi
  refine ⟨L,inferInstance,inferInstance,q,V,fun x => hV ⟨x,rfl⟩,fun x hx => ?_⟩
  exact hI ⟨ψ.rangeRestrict x,Ideal.mem_map_of_mem _ hx,rfl⟩

open MvPolynomial

theorem limit_points (y : σ → ι → E) (x : ι → E)
    (h : ∀ p : MvPolynomial ι E, (∀ t, eval (y t) p = 0) → eval x p = 0) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (q : (σ → E) →+* L)
      (V : ValuationSubring L), (∀ c : E, q (fun _ => c) ∈ V) ∧
      ∀ i, q (fun t => y t i) - q (fun _ => x i) ∈ V.nonunits := by
  let φ : MvPolynomial ι E →+* (σ → E) := RingHom.pi fun t => eval (y t)
  obtain ⟨L,_,_,q,V,hV,hq⟩ :=
    valuative_specialization φ (eval x) (fun p hp => h p (fun t => congrFun hp t))
  have hc (c : E) : φ (C c) = (fun _ => c) := funext fun _ => eval_C _
  have hx (i : ι) : φ (X i) = (fun t => y t i) := funext fun _ => eval_X _
  refine ⟨L,inferInstance,inferInstance,q,V,fun c => ?_,fun i => ?_⟩
  · rw [← hc]
    exact hV _
  · have ht := hq (X i - C (x i)) (by rw [map_sub,eval_X,eval_C,sub_self])
    rwa [map_sub,hx,hc,map_sub] at ht

end WN

noncomputable section
namespace WN

open WY

variable {k E L σ : Type} [Field k] [Field E] [Field L] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ} {c : ℤ}

def family (u : σ → M E n) : M (σ → E) n := Matrix.of fun i j s => u s i j

theorem family_eval (u : σ → M E n) (s : σ) :
    (family u).map (Pi.evalRingHom (fun _ => E) s) = u s := rfl

theorem family_mul (u v : σ → M E n) :
    family (fun s => u s * v s) = family u * family v := by
  ext i j s
  let φ := Pi.evalRingHom (fun _ => E) s
  change (u s * v s) i j = ((family u * family v).map φ) i j
  rw [Matrix.map_mul]
  rfl

theorem family_one : family (fun _ : σ => (1 : M E n)) = 1 := by
  ext i j s
  simp [family,Matrix.one_apply]
  split <;> rfl

theorem family_pts (a : k →+* E) (u : σ → M E n) (h : ∀ s, pts G a (u s)) :
    pts G ((Pi.constRingHom σ E).comp a) (family u) := by
  have h₁ : family u * family (fun s => (u s)⁻¹) = 1 := by
    rw [← family_mul]
    have hmul (s) := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (h s).1)
    simp_rw [hmul,family_one]
  have h₂ : family (fun s => (u s)⁻¹) * family u = 1 := by
    rw [← family_mul]
    have hmul (s) := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (h s).1)
    simp_rw [hmul,family_one]
  refine ⟨⟨⟨_,_,h₁,h₂⟩,rfl⟩,?_⟩
  intro f hf
  funext s
  change (Pi.evalRingHom (fun _ => E) s) (MvPolynomial.eval₂ _ _ _) = 0
  rw [MvPolynomial.eval₂_comp_left]
  exact (h s).2 f hf

theorem family_inv (a : k →+* E) (u : σ → M E n) (h : ∀ s, pts G a (u s)) :
    (family u)⁻¹ = family (fun s => (u s)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← family_mul]
  have hmul (s) := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (h s).1)
  simp_rw [hmul,family_one]

theorem family_moves (a : k →+* E) (u y : σ → M E n) (h : ∀ s, Moves G a (y s) w c (u s))
    (q : (σ → E) →+* L) :
    Moves G (q.comp ((Pi.constRingHom σ E).comp a)) ((family y).map q)
      w c ((family u).map q) := by
  have hp (s) := (h s).1
  have hu := family_pts a u hp
  refine ⟨pts.map hu q,?_⟩
  rw [← matrix_map_inv hu.1, ← Matrix.map_mul, ← Matrix.map_mul, family_inv a u hp,
    ← family_mul, ← family_mul]
  intro i j hij
  rw [Matrix.map_apply]
  have he : (fun s => (u s * y s * (u s)⁻¹) i j) = 0 :=
    funext fun s => (h s).2 i j hij
  change q (fun s => (u s * y s * (u s)⁻¹) i j) = 0
  rw [he,map_zero]

/-- The locus with a fixed weight bound is Zariski closed. -/
theorem closed_moves [IsAlgClosed k] [IsAlgClosed E] [Infinite k] (h : GroupData G)
    (hc : ∀ z : M k n, IsUnit z → WG.point G z → z ∈ G)
    (hw : co G w) (hb : Bruhat G w)
    (a : k →+* E) (x : M E n) (y : σ → M E n)
    (hy : ∀ s, ∃ t : M E n, Moves G a (y s) w c t)
    (hx : ∀ f : WG.P E n, (∀ s, MvPolynomial.eval (WG.coords (y s)) f = 0) →
      MvPolynomial.eval (WG.coords x) f = 0) :
    ∃ t : M E n, Moves G a x w c t := by
  choose u hu using hy
  obtain ⟨L,_,_,q,V,hV,hq⟩ := limit_points (fun s => WG.coords (y s)) (WG.coords x) hx
  let b := q.comp (Pi.constRingHom σ E)
  have ht : Tiny V ((family y).map q - x.map b) := fun i j => hq (i,j)
  exact specialize_moves h hc hw hb a b V hV x _ _ ht (family_moves a u y hu q)

end WN
end

namespace WN

open WY

variable {k E A : Type} [Field k] [Field E] [CommRing A] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ}

def FactorAt (G : Set (M k n)) (w : Fin n → ℤ) (x z : M k n) : Prop :=
  ∃ p q : M k n, p ∈ G ∧ q ∈ G ∧ High w 0 p ∧ High w 0 q ∧ x = p*z*q

theorem Rel.product {v : Fin n → ℤ} {z t : M k n} (hz : Rel w v z) (ht : Rel v w t) :
    High w 0 (z*t) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h : z i r = 0
  · rw [h,zero_mul]
  have he : t r j = 0 := by
    by_contra h'
    exact (ne_of_lt (sub_neg.mp hij)) ((hz _ _ h).trans (ht _ _ h'))
  rw [he,mul_zero]

theorem factor_branch [IsAlgClosed k] [Infinite k] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A]
    (h : GroupData G) (hc : ∀ g : M k n, IsUnit g → WG.point G g → g ∈ G)
    (hw : co G w) (hb : Bruhat G w) (x : M A n) (hx : pts G (algebraMap k A) x) :
    ∃ z : M k n, normal G z ∧ ∀ r : A, (∀ e : A →ₐ[k] k, FactorAt G w (x.map e) z → e r = 0) →
      r = 0 := by
  let P (σ : Equiv.Perm (Fin n)) (e : A →ₐ[k] k) :=
    ∃ z : M k n, normal G z ∧ Rel w (w ∘ σ) z ∧ Rel (w ∘ σ) w z⁻¹ ∧
      FactorAt G w (x.map e) z
  have hP (e : A →ₐ[k] k) : ∃ σ, P σ e := by
    have he := hx.map e.toRingHom
    have heq : e.toRingHom.comp (algebraMap k A) = algebraMap k k := RingHom.ext e.commutes
    rw [heq] at he
    obtain ⟨p,q,z,hp,hq,hp',hq',hz,he'⟩ := hb (x.map e) (hc _ he.1 he.2)
    obtain ⟨σ,_,hr,hr'⟩ := change_weights h hw hz
    exact ⟨σ,z,hz,hr,hr',p,q,hp,hq,hp',hq',he'⟩
  obtain ⟨σ,hσ⟩ := finite_branch P hP
  have hn : ∃ e, P σ e := by
    by_contra! h'
    exact one_ne_zero (hσ 1 (fun e he => (h' e he).elim))
  obtain ⟨_,z,hz,_,hz',_⟩ := hn
  refine ⟨z,hz,fun r hr => hσ r ?_⟩
  rintro e ⟨t,ht,ht',_,p,q,hp,hq,hp',hq',he⟩
  have htz : t*z⁻¹ ∈ G := (h.group _ ht.1).2.2 _ (h.group _ hz.1).2.1
  refine hr e ⟨p*(t*z⁻¹),q,(h.group _ hp).2.2 _ htz,hq,
    hp'.mul (ht'.product hz'),hq',?_⟩
  rw [he, Matrix.mul_assoc p (t*z⁻¹), Matrix.mul_assoc t, Matrix.nonsing_inv_mul _
    (h.det hz.1), Matrix.mul_one]

theorem extend_factor [IsAlgClosed k] [Infinite k] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Algebra k E] [IsAlgClosed E]
    (h : GroupData G) (hc : ∀ g : M k n, IsUnit g → WG.point G g → g ∈ G)
    (hw : co G w) (hb : Bruhat G w) (e : A →ₐ[k] E) (he : Function.Injective e)
    (x : M A n) (hx : pts G (algebraMap k A) x) :
    ∃ p q : M E n, ∃ z : M k n, pts G (algebraMap k E) p ∧ pts G (algebraMap k E) q ∧
      High w 0 p ∧ High w 0 q ∧ normal G z ∧ x.map e = p*z.map (algebraMap k E)*q := by
  obtain ⟨z,hz,hr⟩ := factor_branch h hc hw hb x hx
  let S := {s : A →ₐ[k] k // FactorAt G w (x.map s) z}
  let φ : A →+* (S → k) := RingHom.pi fun s => s.val.toRingHom
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    exact fun r hr' => hr r (fun s hs => congrFun hr' ⟨s,hs⟩)
  choose p q hp hq hp' hq' heq using (fun s : S => s.property)
  have ha : φ.comp (algebraMap k A) = (Pi.constRingHom S k).comp (RingHom.id k) := by
    ext c s
    exact s.val.commutes c
  have hpq (t : S → M k n) (ht : ∀ s, t s ∈ G) :
      pts G (φ.comp (algebraMap k A)) (family t) := by
    rw [ha]
    exact family_pts _ t fun s => ⟨(h.group _ (ht s)).1,WG.rational_point (ht s)⟩
  have hhigh (t : S → M k n) (ht : ∀ s, High w 0 (t s)) (i j : Fin n)
      (hij : w i - w j < 0) : family t i j = 0 := funext fun s => ht s i j hij
  have hmap : x.map φ = family p * z.map (φ.comp (algebraMap k A)) * family q := by
    rw [ha, show z.map ((Pi.constRingHom S k).comp (RingHom.id k)) =
      family (fun _ : S => z) from rfl, ← family_mul, ← family_mul]
    ext i j s
    exact congrArg (fun t : M k n => t i j) (heq s)
  obtain ⟨u,v,hu,hv,hu',hv',hmap'⟩ :=
    finite_factor e he φ hφ x z w _ _ (hpq p hp) (hpq q hq) (hhigh _ hp') (hhigh _ hq') hmap
  exact ⟨u,v,z,hu,hv,hu',hv',hz,hmap'⟩

theorem split_of_bruhat [IsAlgClosed k] [Infinite k] [IsAlgClosed E]
    (h : GroupData G) (hc : ∀ g : M k n, IsUnit g → WG.point G g → g ∈ G)
    (hw : co G w) (hb : Bruhat G w) (a : k →+* E) : Split G a w := by
  let _ := a.toAlgebra
  intro g hg
  obtain ⟨A,_,_,_,_,e,he,x,hx,rfl⟩ := model_pts g hg
  exact extend_factor h hc hw hb e he x hx

end WN

namespace WN

open WY

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra K E]
    {n : ℕ}

theorem interpolate_line [Infinite k] (a : k →+* E) (p : WG.P E n) (x y : M E n)
    (h : ∀ c : k, MvPolynomial.eval (WG.coords (x + a c • y)) p = 0)
    (c : E) : MvPolynomial.eval (WG.coords (x + c • y)) p = 0 := by
  let z : M (Polynomial E) n := Matrix.of fun i j =>
    Polynomial.C (x i j) + Polynomial.X * Polynomial.C (y i j)
  let q := MvPolynomial.eval₂ Polynomial.C (WG.coords z) p
  have he (t : E) : q.eval t = MvPolynomial.eval (WG.coords (x+t • y)) p := by
    change Polynomial.evalRingHom t (MvPolynomial.eval₂ _ _ _) = _
    rw [MvPolynomial.eval₂_comp_left]
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id E := by
      ext
      simp
    have hx : (Polynomial.evalRingHom t) ∘ WG.coords z = WG.coords (x + t • y) := by
      funext i
      simp [z,WG.coords]
      exact mul_comm _ _
    rw [hC,hx,MvPolynomial.eval₂_id]
  have hq : q = 0 := by
    refine q.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective a.injective).mono ?_)
    rintro _ ⟨t,rfl⟩
    change q.eval (a t) = 0
    rw [he,h t]
  rw [← he,hq,Polynomial.eval_zero]

theorem eval_span [Infinite k] (V : Submodule k (M k n)) (p : WG.P E n) (x : M K n)
    (hx : x ∈ Submodule.span K ((fun y : M k n => y.map (algebraMap k K)) '' (V : Set (M k n))))
    (h : ∀ y ∈ V, MvPolynomial.eval
      (WG.coords (y.map ((algebraMap K E).comp (algebraMap k K)))) p = 0) :
    MvPolynomial.eval (WG.coords (x.map (algebraMap K E))) p = 0 := by
  let a := (algebraMap K E).comp (algebraMap k K)
  let b := algebraMap K E
  let ev (z : M E n) := MvPolynomial.eval (WG.coords z) p
  have aux : ∀ z : M E n, (∀ t ∈ V, ev (z + t.map a) = 0) →
      ∀ c : E, ev (z + c • x.map b) = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,hv,rfl⟩ := hy
      intro z hz c
      have hz' (t : k) : ev (z + a t • v.map a) = 0 := by
        have he : (t • v).map a = a t • v.map a := by ext; simp
        simpa only [he] using hz _ (V.smul_mem t hv)
      exact interpolate_line a p z (v.map a) hz' c
    | zero =>
      intro z hz c
      have he := hz _ V.zero_mem
      simpa [ev] using he
    | add x y _ _ hx hy =>
      intro z hz c
      have he : (x+y).map b = x.map b + y.map b := by ext; simp
      rw [he,smul_add,← add_assoc]
      refine hy _ (fun t ht => ?_) c
      rw [add_right_comm]
      refine hx _ (fun s hs => ?_) c
      rw [add_assoc]
      have et : (t+s).map a = t.map a + s.map a := by ext; simp
      simpa only [et] using hz _ (V.add_mem ht hs)
    | smul d x _ hx =>
      intro z hz c
      have he : (d • x).map b = b d • x.map b := by ext; simp
      rw [he,smul_smul]
      exact hx _ hz _
  have hv (t) (ht : t ∈ V) : ev (0 + t.map a) = 0 := by rw [zero_add]; exact h t ht
  have he := aux 0 hv 1
  rw [one_smul,zero_add] at he
  exact he

end WN

namespace WN

open WY

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra K E]
    [IsAlgClosed k] [IsAlgClosed E] [Infinite k] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ}

def SemisimpleDense (G : Set (M k n)) (V : Submodule k (M k n)) : Prop :=
  ∀ f : WG.P k n,
    (∀ g ∈ G, ∀ t ∈ V, diag t → WG.ev (g*t*g⁻¹) f = 0) →
    ∀ z ∈ V, WG.ev z f = 0

theorem nonnegative (h : GroupData G)
    (hc : ∀ z : M k n, IsUnit z → WG.point G z → z ∈ G)
    (hw : co G w) (hb : Bruhat G w)
    (V : Submodule k (M k n)) (hd : SemisimpleDense G V) (x : M K n)
    (hx : x ∈ Submodule.span K ((fun y : M k n => y.map (algebraMap k K)) '' (V : Set (M k n)))) :
    ∃ t : M E n, Moves G ((algebraMap K E).comp (algebraMap k K)) (x.map (algebraMap K E)) w 0 t := by
  let a := (algebraMap K E).comp (algebraMap k K)
  let _ := a.toAlgebra
  let S := {y : M k n | ∃ g ∈ G, ∃ t ∈ V, diag t ∧ y = g*t*g⁻¹}
  let F (s : S) := s.val.map a
  refine closed_moves h hc hw hb a _ F ?_ ?_
  · rintro ⟨_,g,hg,t,_,ht,rfl⟩
    let r := g.map a
    have hp : pts G a r := pts.base h hg a
    refine ⟨r⁻¹,pts.inv h hp,?_⟩
    have hd' := (Matrix.isUnit_iff_isUnit_det _).mp hp.1
    change High w 0 (r⁻¹ * (g*t*g⁻¹).map a * r⁻¹⁻¹)
    rw [Matrix.map_mul,Matrix.map_mul,matrix_map_inv (h.group _ hg).1]
    change High w 0 (r⁻¹ * (r*t.map a*r⁻¹) * r⁻¹⁻¹)
    rw [Matrix.nonsing_inv_nonsing_inv _ hd', ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hd', Matrix.one_mul,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hd', Matrix.mul_one]
    intro i j hij
    have hne : i ≠ j := fun e => (ne_of_lt (sub_neg.mp hij)) (congrArg w e)
    rw [Matrix.map_apply,ht i j hne,map_zero]
  · intro f hf
    refine eval_span V f x hx (fun y hy => ?_)
    have hs : WG.point S y := by
      intro p hp
      refine hd p (fun g hg t ht hdiag => ?_) y hy
      rw [WG.ev_self]
      exact hp _ ⟨g,hg,t,ht,hdiag,rfl⟩
    have he : WG.point S (y.map a) := WG.point_map hs (Algebra.ofId k E)
    exact extend_vanishing S (y.map a) he f (fun z hz => hf ⟨z,hz⟩)

end WN

namespace WN

open WY

variable {k E : Type} [Field k] [Field E] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ} {a : k →+* E}

def OrbitZero (G : Set (M k n)) (a : k →+* E) (x : M E n) : Prop :=
  ∀ f : WG.P E n, (∀ g, pts G a g →
    MvPolynomial.eval (WG.coords (g*x*g⁻¹)) f = 0) →
    MvPolynomial.eval (WG.coords (0 : M E n)) f = 0

def NoTies (w : Fin n → ℤ) (y : M E n) : Prop :=
  ∀ i j, i ≠ j → w i = w j → y i j = 0

theorem determinant_zero {y : M E n} (hh : High w 0 y) (hn : NoTies w y)
    (i : Fin n) (hz : y i i = 0) : y.det = 0 := by
  let b := fun j => -w j
  have htri : y.BlockTriangular b := fun {_ _} hij =>
    hh _ _ (sub_neg.mpr (neg_lt_neg_iff.mp hij))
  rw [htri.det]
  refine Finset.prod_eq_zero (Finset.mem_image_of_mem b (Finset.mem_univ i)) ?_
  let z := y.toSquareBlock b (b i)
  have he : z = Matrix.diagonal (fun r => z r r) := by
    ext r s
    by_cases hj : r = s
    · subst s
      simp
    rw [Matrix.diagonal_apply_ne _ hj]
    exact hn r.val s.val (fun e => hj (Subtype.ext e))
      (neg_injective (r.property.trans s.property.symm))
  change z.det = 0
  rw [he, Matrix.det_diagonal]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨i,rfl⟩ : {j // b j = b i})) hz

theorem det_conjugate (x g : M E n) (hg : IsUnit g) (d : E) :
    (g*x*g⁻¹ - d • (1 : M E n)).det = (x-d • (1 : M E n)).det := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hg
  have he : g*x*g⁻¹ - d • (1 : M E n) = g*(x - d • (1 : M E n))*g⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_nonsing_inv _ hd]
  rw [he,Matrix.det_mul_comm,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd,Matrix.one_mul]

theorem det_poly (d : E) (x : M E n) :
    MvPolynomial.eval (WG.coords x)
      (WG.genericMatrix E n - (d • (1 : M E n)).map MvPolynomial.C).det =
    (x-d • (1 : M E n)).det := by
  rw [RingHom.map_det, map_sub]
  congr 2
  · ext i j
    simp [WG.genericMatrix,WG.coords]
  · ext i j
    simp

theorem OrbitZero.positive {x g : M E n} (h : OrbitZero G a x) (hg : pts G a g)
    (hh : High w 0 (g*x*g⁻¹)) (hn : NoTies w (g*x*g⁻¹)) : High w 1 (g*x*g⁻¹) := by
  let y := g*x*g⁻¹
  intro i j hij
  by_cases hlt : w i - w j < 0
  · exact hh i j hlt
  by_cases hne : i ≠ j
  · exact hn i j hne (by omega)
  obtain rfl := not_ne_iff.mp hne
  let d := y i i
  have hz : (y-d • (1 : M E n)).det = 0 := by
    refine determinant_zero (w := w) ?_ ?_ i ?_
    · intro r s hrs
      have hne' : r ≠ s := fun e => (ne_of_lt (sub_neg.mp hrs)) (congrArg w e)
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne', smul_zero,sub_zero]
      exact hh r s hrs
    · intro r s hrs hwt
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hrs, smul_zero,sub_zero]
      exact hn r s hrs hwt
    · simp [d]
  have hex : (x-d • (1 : M E n)).det = 0 := (det_conjugate _ _ hg.1 _).symm.trans hz
  have he := h (WG.genericMatrix E n - (d • (1 : M E n)).map MvPolynomial.C).det
    (fun t ht => by rw [det_poly,det_conjugate _ _ ht.1,hex])
  rw [det_poly,zero_sub,Matrix.det_neg, Matrix.det_smul,Matrix.det_one,mul_one] at he
  change d = 0
  by_contra hd
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hd) he

end WN

namespace WN

open WY

variable {k K E : Type} [Field k] [Field K] [Field E] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ} {a : k →+* E}

theorem lift_no_ties (h : GroupData G) {x : M k n}
    (ht : ∀ g ∈ G, NoTies w (g*x*g⁻¹)) {t : M E n} (hp : pts G a t) :
    NoTies w (t*x.map a*t⁻¹) := by
  intro i j hij hwt
  let X := WG.genericMatrix k n
  let f := (X * x.map (MvPolynomial.C : k →+* WG.P k n) * X.adjugate) i j
  have hzero : WG.zero G f := by
    intro g hg
    change MvPolynomial.eval₂ (RingHom.id k) (WG.coords g) f = 0
    dsimp only [f,X]
    rw [eval_adj_conj]
    have hd := h.det hg
    have he : g.adjugate = g.det • g⁻¹ := by
      rw [g.nonsing_inv_apply hd, smul_smul, mul_comm, hd.val_inv_mul, one_smul]
    change (g*x*g.adjugate) i j = 0
    rw [he,Matrix.mul_smul,Matrix.smul_apply,ht g hg i j hij hwt,smul_zero]
  have he := hp.2 f hzero
  dsimp only [f,X] at he
  rw [eval_adj_conj] at he
  rw [t.nonsing_inv_apply ((Matrix.isUnit_iff_isUnit_det _).mp hp.1),
    Matrix.mul_smul, Matrix.smul_apply,he,smul_zero]

variable [Algebra k K] [Algebra K E]

theorem no_ties_span (h : GroupData G) (V : Submodule k (M k n))
    (ht : ∀ x ∈ V, ∀ g ∈ G, NoTies w (g*x*g⁻¹))
    (x : M K n)
    (hx : x ∈ Submodule.span K ((fun y : M k n => y.map (algebraMap k K)) '' (V : Set (M k n))))
    (t : M E n) (hp : pts G ((algebraMap K E).comp (algebraMap k K)) t) :
    NoTies w (t*x.map (algebraMap K E)*t⁻¹) := by
  let b := algebraMap K E
  change NoTies w (t*x.map b*t⁻¹)
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,hx,rfl⟩ := hz
    have e : (x.map (algebraMap k K)).map b = x.map ((algebraMap K E).comp (algebraMap k K)) := rfl
    dsimp only
    rw [e]
    exact lift_no_ties (a := (algebraMap K E).comp (algebraMap k K)) (t := t) h (ht x hx) hp
  | zero =>
    have e : (0 : M K n).map b = 0 := by ext; simp
    rw [e, Matrix.mul_zero,Matrix.zero_mul]
    exact fun _ _ _ _ => rfl
  | add x y _ _ hx hy =>
    have e : (x+y).map b = x.map b+y.map b := by ext; simp
    intro i j hij he
    rw [e, Matrix.mul_add, Matrix.add_mul,Matrix.add_apply,
      hx i j hij he,hy i j hij he,add_zero]
  | smul c x _ hx =>
    have e : (c • x).map b = b c • x.map b := by ext; simp
    intro i j hij he
    rw [e,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,hx i j hij he,smul_zero]

theorem geometric_unstable [IsAlgClosed k] [IsAlgClosed E] [Infinite k]
    (h : GroupData G) (hc : ∀ z : M k n, IsUnit z → WG.point G z → z ∈ G)
    (hw : co G w) (hb : Bruhat G w)
    (V : Submodule k (M k n)) (hd : SemisimpleDense G V)
    (ht : ∀ x ∈ V, ∀ g ∈ G, NoTies w (g*x*g⁻¹))
    (x : M K n)
    (hx : x ∈ Submodule.span K ((fun y : M k n => y.map (algebraMap k K)) '' (V : Set (M k n))))
    (hz : OrbitZero G ((algebraMap K E).comp (algebraMap k K)) (x.map (algebraMap K E))) :
    ∃ t : M E n, Moves G ((algebraMap K E).comp (algebraMap k K)) (x.map (algebraMap K E)) w 1 t := by
  obtain ⟨t,hp,hh⟩ := nonnegative (E := E) h hc hw hb V hd x hx
  exact ⟨t,hp,hz.positive hp hh (no_ties_span h V ht x hx t hp)⟩

end WN

namespace WN

open WY

variable {k K E : Type} [Field k] [Field K] [Field E] {n : ℕ} {G : Set (M k n)}

theorem map_tangent (a : k →+* E) {x : M k n} (hx : WG.lie G x) :
    TangentAt G a 1 (x.map a) := by
  intro f hf
  let φ := Polynomial.mapRingHom a
  have hem : φ.comp Polynomial.C = Polynomial.C.comp a := by
    ext
    simp [φ]
  have hxy : φ ∘ WG.coords (line 1 x) = WG.coords (line 1 (x.map a)) := by
    funext i
    simp [φ,WG.coords,line,Matrix.one_apply]
    split <;> simp
  let p := MvPolynomial.eval₂ Polynomial.C (WG.coords (line 1 x)) f
  have he : p.map a = MvPolynomial.eval₂ (Polynomial.C.comp a)
      (WG.coords (line 1 (x.map a))) f := by
    change φ (MvPolynomial.eval₂ _ _ _) = _
    rw [MvPolynomial.eval₂_comp_left,hem,hxy]
  rw [← he, Polynomial.coeff_map,show p.coeff 1 = 0 from hx f hf,map_zero]

variable [Algebra k K] [Algebra K E]

theorem span_tangent (h : GroupData G) (x : M K n)
    (hx : x ∈ Submodule.span K ((fun z : M k n => z.map (algebraMap k K)) '' {z | WG.lie G z})) :
    TangentAt G ((algebraMap K E).comp (algebraMap k K)) 1 (x.map (algebraMap K E)) := by
  let a := (algebraMap K E).comp (algebraMap k K)
  let b := algebraMap K E
  change x.map b ∈ tangents h a
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨v,hv,rfl⟩ := hy
    exact map_tangent a hv
  | zero =>
    rw [Matrix.map_zero _ (map_zero _)]
    exact (tangents h a).zero_mem
  | add x y _ _ hx hy =>
    have he : (x+y).map b = x.map b + y.map b := by ext; simp
    rw [he]
    exact (tangents h a).add_mem hx hy
  | smul c x _ hx =>
    have he : (c • x).map b = b c • x.map b := by ext; simp
    rw [he]
    exact (tangents h a).smul_mem _ hx

/-- Reduction to the split Bruhat decomposition, density of semisimple
elements, torus separation and the infinitesimal centralizer criterion. -/
theorem nil_criterion [IsAlgClosed k] [Infinite k] [IsAlgClosed E] (h : GroupData G)
    (hc : WG.closed G)
    (hb : ∀ w, co G w → Bruhat G w)
    (hd : SemisimpleDense G (WG.tangentSpace h))
    (hs : ∃ w, co G w ∧ ∀ z, WG.lie G z → NoTies w z)
    (hl : LiftCentral G ((algebraMap K E).comp (algebraMap k K)))
    (x : M K n)
    (hx : x ∈ Submodule.span K ((fun z : M k n => z.map (algebraMap k K)) '' {z | WG.lie G z}))
    (hz : OrbitZero G ((algebraMap K E).comp (algebraMap k K)) (x.map (algebraMap K E))) :
    ∃ (w : Fin n → ℤ) (g : M K n), co G w ∧ pts G (algebraMap k K) g ∧
      ∀ i j, w i ≤ w j → (g*x*g⁻¹) i j = 0 := by
  obtain ⟨w,hw,ht⟩ := hs
  have hnt (z) (hZ : z ∈ WG.tangentSpace h) (g) (hg : g ∈ G) :
      NoTies w (g*z*g⁻¹) := ht _ (WG.lie_conj h hZ hg)
  obtain ⟨t,hm⟩ := geometric_unstable h hc hw (hb _ hw) _ hd hnt x hx hz
  obtain ⟨v,c,u,hv,hc',hu,hbest⟩ := Opt.choose_best h hw (by decide) hm
  have hs' := split_of_bruhat h hc hv (hb _ hv) ((algebraMap K E).comp (algebraMap k K))
  exact nil_of_flag h hv hc' x (hbest.flag hv hc' hs' hl (span_tangent h x hx) hu)

end WN

noncomputable section
namespace WG
open WY WN WC Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w v : Fin n → ℤ}
    {u z : M k n} {f : P k n}

variable [IsAlgClosed k]

def ToralCenters (G : Set (M k n)) :=
  ∀ x, torLie G x → ∃ w, co G w ∧ (∀ g ∈ G, Commute g x ↔ block w g) ∧
    ∀ y, lie G y → (Commute y x ↔ block w y)

def Positive (G : Set (M k n)) :=
  ∀ (K E : Type) [Field K] [Field E] [IsAlgClosed E] [Algebra k K] [Algebra K E],
    ∀ x ∈ Submodule.span K ((fun z : M k n => z.map (algebraMap k K)) '' {z | lie G z}),
      OrbitZero G ((algebraMap K E).comp (algebraMap k K)) (x.map (algebraMap K E)) →
        ∃ (w : Fin n → ℤ) (g : M K n), co G w ∧ pts G (algebraMap k K) g ∧
          ∀ i j, w i ≤ w j → (g*x*g⁻¹) i j = 0

omit [IsAlgClosed k] in
theorem diag_of_lie (h : GroupData G) (ht : torusParam G) (hm : maxT G)
    (hreg : RegularCentral G) (hb : ∀ w, co G w → Bruhat G w)
    (hd : ∀ x, lie G x → diag x) : ∀ g ∈ G, diag g := by
  intro g hg
  have hh (v) (hv : co G v) : High v 0 g := by
    obtain ⟨p,q,z,_,_,hp,hq,hz,e⟩ := hb v hv _ hg
    have hd' := hreg 0 h.co_zero (fun x hx => hd x hx.1) z hz (fun _ _ ne => (ne rfl).elim)
    rw [e]
    exact (hp.mul (diag_high hd' v)).mul hq
  apply (fixed_co_iff_diag ht hm hg).mp
  intro w hw i j hne
  rcases lt_or_gt_of_ne hne with hij|hij
  · exact hh _ hw _ _ (sub_neg.mpr hij)
  exact hh _ (h.co_neg hw) _ _ (sub_neg.mpr (neg_lt_neg hij))

theorem positive_of_lift (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : GroupData G) (hc : closed G) (hd : RootNonzero G)
    (hb : ∀ w, co G w → Bruhat G w)
    (hl : ∀ {E : Type} [Field E] [IsAlgClosed E] (a : k →+* E), LiftCentral G a) :
    Positive G := by
  have hs : SemisimpleDense G (tangentSpace h) :=
    fun _ hf => dense_lie p h hc hd hf
  obtain ⟨w,hw⟩ := exists_general h
  have he : ∀ z, lie G z → NoTies w z := by
    intro z hz i j hij he
    by_contra hn
    obtain ⟨v,hv,hd⟩ := hd z hz i j hij hn
    exact hd (congrArg (fun a : ℤ => (a:k)) (hw.2 _ _ he _ hv))
  intro K E _ _ _ _ _
  exact nil_criterion (K:=K) (E:=E) h hc hb hs ⟨w,hw.1,he⟩ (hl _)

end WG
end

end LiuWeyl
