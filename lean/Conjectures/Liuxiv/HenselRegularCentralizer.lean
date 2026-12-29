import Mathlib

noncomputable section
namespace RegCenter
open Matrix Finset
open scoped Classical
variable {n : ℕ} {R : Type} [CommRing R]
abbrev Sq (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
def poly (A : Sq n R) (c : Fin n → R) : Sq n R := ∑ i, c i • A ^ i.val
def aux (A X : Sq n R) (i : Fin n) := Matrix.trace (X * A ^ i.val)
def sep (A : Sq n R) := ∀ (X : Sq n R) (c : Fin n → R),
  A * X - X * A + poly A c = 0 → (∀ i, aux A X i = 0) → X = 0 ∧ c = 0

abbrev IX (n : ℕ) := Fin n × Fin n ⊕ Fin n

def pack (X : Sq n R) (c : Fin n → R) : IX n → R :=
  Sum.elim (fun t => X t.1 t.2) c

def lin (A : Sq n R) : Matrix (IX n) (IX n) R := Matrix.of (fun p q =>
  match p, q with
  | .inl (i,j), .inl (r,s) => (if s = j then A i r else 0) - (if r = i then A s j else 0)
  | .inl (i,j), .inr k => (A ^ k.val) i j
  | .inr k, .inl (r,s) => (A ^ k.val) s r
  | .inr _, .inr _ => 0)

theorem lin_map (A : Sq n R) {S : Type} [CommRing S] (f : R →+* S) :
    (lin A).map f = lin (A.map f) := by
  ext i s
  rcases i with ⟨i,j⟩|i <;> rcases s with ⟨u,v⟩|v <;>
    simp only [lin, map_apply, of_apply, map_sub, apply_ite f, map_zero,
      ← Matrix.map_pow]

omit [CommRing R] in
theorem surj_pack (v : IX n → R) : ∃ (X : Sq n R) (c : Fin n → R), v = pack X c := by
  refine ⟨Matrix.of (fun i j => v (.inl (i,j))),fun i => v (.inr i),?_⟩
  funext p
  cases p <;> rfl

omit [CommRing R] in
theorem eq_pack (X Y : Sq n R) (c d : Fin n → R) :
    pack X c = pack Y d ↔ X = Y ∧ c = d := by
  constructor
  · intro h
    constructor
    · ext i j
      exact congrFun h (.inl (i,j))
    · exact funext fun i => congrFun h (.inr i)
  · rintro ⟨rfl,rfl⟩
    rfl

theorem run_lin (A X : Sq n R) (c : Fin n → R) :
    (lin A).mulVec (pack X c) = pack (A * X - X * A + poly A c) (aux A X) := by
  funext p
  rcases p with ⟨i,j⟩|k
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, lin,
      of_apply, pack, Sum.elim_inl, Sum.elim_inr, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, poly]
    simp [Finset.sum_ite_irrel, Matrix.mul_apply, mul_comm]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, lin,
      of_apply, pack, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero,
      aux, trace, diag_apply, Matrix.mul_apply]
    simp only [mul_comm]

theorem pack_zero : pack (0 : Sq n R) 0 = 0 := by
  funext p
  cases p <;> rfl

theorem linUnit {K : Type} [Field K] (A : Sq n K) (h : sep A) : IsUnit (lin A) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v he
  have h0 : (lin A).mulVec (u - v) = 0 := by rw [mulVec_sub, he, sub_self]
  obtain ⟨X,c,hc⟩ := surj_pack (u - v)
  rw [hc,run_lin,← pack_zero,eq_pack] at h0
  obtain ⟨rfl,rfl⟩ := h X c h0.1 (fun i => congrFun h0.2 i)
  exact sub_eq_zero.mp (hc.trans pack_zero)

theorem lin_map_unit (A : Sq n R) (h : IsUnit (lin A)) {S : Type} [CommRing S]
    (f : R →+* S) : IsUnit (lin (A.map f)) := by
  rw [← lin_map]
  exact h.map f.mapMatrix

theorem linLift [IsLocalRing R] (A : Sq n R)
    (hs : ((A.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))).charpoly).Separable)
    (field : ∀ {K : Type} [Field K] [IsAlgClosed K] (D : Sq n K), D.charpoly.Separable → sep D) :
    IsUnit (lin A) := by
  let k := IsLocalRing.ResidueField R
  let f := IsLocalRing.residue R
  let g := algebraMap k (AlgebraicClosure k)
  have hsep : ((A.map f).map g).charpoly.Separable := by
    rw [Matrix.charpoly_map]
    change (A.map f).charpoly.Separable at hs
    exact hs.map
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (linUnit _ (field _ hsep))
  rw [← lin_map, ← lin_map] at h
  rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.notMem_maximalIdeal]
  intro hx
  have h0 : f (lin A).det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have h1 := congrArg g h0
  rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    map_zero] at h1
  exact h.ne_zero h1

theorem kill (A : Sq n R) (hu : IsUnit (lin A)) (X : Sq n R) (c : Fin n → R)
    (h : A * X - X * A + poly A c = 0) (ht : aux A X = 0) : X = 0 ∧ c = 0 := by
  rw [← eq_pack,pack_zero]
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [run_lin,h,ht,pack_zero,mulVec_zero]

theorem polyComm (A : Sq n R) (c : Fin n → R) : Commute A (poly A c) :=
  Commute.sum_right _ _ _ (fun i _ => ((Commute.refl A).pow_right i.val).smul_right (c i))

theorem central (A : Sq n R) (hu : IsUnit (lin A)) (X : Sq n R) :
    Commute A X ↔ ∃! c : Fin n → R, X = poly A c := by
  constructor
  · intro hx
    obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (pack X 0)
    obtain ⟨Y,c,rfl⟩ := surj_pack v
    rw [run_lin,eq_pack] at hv
    let Z := A * Y - Y * A
    have hz : Z = X - poly A c := eq_sub_of_add_eq hv.1
    have hc : Commute A Z := hz.symm ▸ hx.sub_right (polyComm A c)
    have ht : aux A Z = 0 := by
      ext i
      simp only [aux,Z,sub_mul,trace_sub,Pi.zero_apply]
      rw [trace_mul_cycle A, ← pow_succ, Matrix.mul_assoc Y, ← pow_succ', trace_mul_comm]
      simp
    have z := (kill A hu Z 0 (by simp [hc.eq,poly]) ht).1
    have e : X = poly A c := sub_eq_zero.mp (hz.symm.trans z)
    refine ⟨c,e,?_⟩
    intro d hd
    have eq := (Matrix.mulVec_injective_of_isUnit hu :
      Function.Injective (lin A).mulVec)
    have hp : pack (0 : Sq n R) d = pack (0 : Sq n R) c := by
      apply eq
      rw [run_lin, run_lin, ← hd, ← e]
    exact ((eq_pack _ _ _ _).mp hp).2
  · rintro ⟨c,rfl,_⟩
    exact polyComm A c

theorem liftPoly (A : Sq n R) {S : Type} [CommRing S] (f : R →+* S) (b : Fin n → R) :
    (poly A b).map f = poly (A.map f) (fun i => f (b i)) := by
  ext i j
  simp [poly, Matrix.sum_apply, ← Matrix.map_pow]

theorem liftComm [IsLocalRing R] (A : Sq n R) (hu : IsUnit (lin A))
    (d : ℕ) (hd : 0 < d) :
    let m := IsLocalRing.maximalIdeal R
    let r := Ideal.Quotient.mk (m ^ d)
    ∀ X : Sq n (R ⧸ m ^ d), IsUnit X.det → Commute (A.map r) X →
      ∃ Y : Sq n R, IsUnit Y.det ∧ Commute A Y ∧ Y.map r = X := by
  intro m r X hx hc
  obtain ⟨c, e, _⟩ := (central _ (lin_map_unit A hu r) X).mp hc
  choose b hb using fun i => (Ideal.Quotient.mk_surjective (I := m^d) (c i))
  have eq : (poly A b).map r = X := by
    rw [liftPoly,show (fun i => r (b i)) = c from funext hb]
    exact e.symm
  refine ⟨poly A b, ?_, polyComm A b, eq⟩
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro h
  let g := Ideal.Quotient.factor (show m ^ d ≤ m from Ideal.pow_le_self hd.ne')
  have hz : g (r (poly A b).det) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [RingHom.map_det, RingHom.mapMatrix_apply, eq] at hz
  exact (hx.map g).ne_zero hz

section

theorem ocEigen {K : Type} [Field K] [IsAlgClosed K] (A : Sq n K)
    (ha : A.charpoly.Separable) :
    ∃ (a : Fin n → K) (U : (Sq n K)ˣ), Function.Injective a ∧
      A * U.val = U.val * diagonal a := by
  let S := A.charpoly.roots.toFinset
  have hc : S.card = n := by
    unfold S
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots ha),
      ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e : Fin n ≃ ↥S := (Finset.equivFinOfCardEq hc).symm
  let a (i : Fin n) := (e i).val
  have hi : Function.Injective a := Subtype.val_injective.comp e.injective
  have hval (i : Fin n) : Module.End.HasEigenvalue (Matrix.toLin' A) (a i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, A.charpoly_toLin',
      ← Polynomial.mem_roots A.charpoly_monic.ne_zero]
    exact Multiset.mem_toFinset.mp (e i).property
  choose v hv using fun i => (hval i).exists_hasEigenvector
  let U : Sq n K := Matrix.of fun i j => v j i
  have hu : IsUnit U := Matrix.linearIndependent_col_iff_isUnit.mp
    (Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) a hi v hv)
  refine ⟨a, hu.unit, hi, ?_⟩
  change A * U = U * diagonal a
  ext i j
  rw [Matrix.mul_diagonal, mul_comm]
  exact congrFun (hv j).apply_eq_smul i

theorem ocDiag {K : Type} [Field K] (a : Fin n → K) (hi : Function.Injective a) :
    sep (diagonal a) := by
  intro X c he ht
  have hc : c = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hi
    intro j
    have hj := congrArg (fun B : Sq n K => B j j) he
    simpa only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, mul_comm (a j) (X j j), sub_self, zero_add,
      poly, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_pow, Matrix.diagonal_apply_eq,
      Pi.pow_apply, smul_eq_mul, Matrix.zero_apply] using hj
  have hd : (fun i => X i i) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    intro j
    simpa only [aux, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_pow,
      Matrix.mul_diagonal, Pi.pow_apply] using ht j
  refine ⟨?_, hc⟩
  have hcomm : diagonal a * X = X * diagonal a := by
    simpa [hc, poly, sub_eq_zero] using he
  ext i j
  by_cases hij : i = j
  · subst j
    exact congrFun hd i
  · have h := congrArg (fun B : Sq n K => B i j) hcomm
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    exact (mul_eq_zero.mp (show (a i - a j) * X i j = 0 by
      rw [sub_mul, h, mul_comm, sub_self])).resolve_left (sub_ne_zero.mpr (hi.ne hij))

theorem ocSep {K : Type} [Field K] [IsAlgClosed K] (A : Sq n K)
    (ha : A.charpoly.Separable) : sep A := by
  obtain ⟨a,U,hi,he⟩ := ocEigen A ha
  let E : Sq n K ≃ₐ[K] Sq n K :=
    MulSemiringAction.toAlgAut (ConjAct (Sq n K)ˣ) K (Sq n K) (ConjAct.toConjAct U⁻¹)
  have hE (Y : Sq n K) : E Y = (U⁻¹).val * Y * U.val := by
    change (U⁻¹).val * Y * ((U⁻¹)⁻¹).val = _
    rw [inv_inv]
  have hd : E A = diagonal a := by
    rw [hE, mul_assoc, he, ← mul_assoc, Units.inv_mul, one_mul]
  have ht (Y : Sq n K) : (E Y).trace = Y.trace := by
    rw [hE, Matrix.trace_mul_cycle, Units.mul_inv, one_mul]
  intro X c h hc
  have h' : diagonal a * E X - E X * diagonal a + poly (diagonal a) c = 0 := by
    simpa only [poly, map_add, map_sub, map_mul, map_sum, map_smul, map_pow, hd, map_zero]
      using congrArg E h
  have hc' (i : Fin n) : aux (diagonal a) (E X) i = 0 := by
    unfold aux
    rw [← hd, ← map_pow, ← map_mul, ht]
    exact hc i
  obtain ⟨hx, h0⟩ := ocDiag a hi (E X) c h' hc'
  exact ⟨E.injective (hx.trans (map_zero E).symm), h0⟩

end

section avDiagonal
open Polynomial IsLocalRing

lemma avDelta {k : Type} [Field k] (a : Fin n → k) (ha : Function.Injective a) (i : Fin n) :
    ∏ j ∈ univ.erase i, (a i - a j) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
  exact fun h => (mem_erase.mp hj).1 (ha h).symm

lemma avRoots {S : Type} [CommRing S] [IsLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] (A : Sq n S)
    (a : Fin n → S ⧸ maximalIdeal S) (ha : Function.Injective a)
    (hA : A.map (Ideal.Quotient.mk (maximalIdeal S)) = diagonal a) (i : Fin n) :
    ∃ x : S, Ideal.Quotient.mk (maximalIdeal S) x = a i ∧
      (scalar (Fin n) x - A).det = 0 := by
  let : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field _
  let r := Ideal.Quotient.mk (maximalIdeal S)
  have he : A.charpoly.map r = (X - C (a i)) *
      ∏ j ∈ univ.erase i, (X - C (a j)) := by
    rw [← charpoly_map,show A.map r = diagonal a from hA, charpoly_diagonal]
    exact (mul_prod_erase _ (fun j => X - C (a j)) (mem_univ i)).symm
  obtain ⟨x,hx⟩ := (show Function.Surjective r from Ideal.Quotient.mk_surjective) (a i)
  have h0 : A.charpoly.eval x ∈ maximalIdeal S := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r _ = 0
    rw [← eval_map_apply, he, hx]
    simp
  have hd : IsUnit (r (A.charpoly.derivative.eval x)) := by
    rw [← eval_map_apply, ← derivative_map, he, hx,derivative_mul, derivative_X_sub_C]
    simpa [eval_prod] using (avDelta a ha i).isUnit
  obtain ⟨y,hy,hyx⟩ := HenselianRing.is_henselian A.charpoly A.charpoly_monic x h0 hd
  refine ⟨y,(Ideal.Quotient.eq.mpr hyx).trans hx, ?_⟩
  rw [← Matrix.eval_charpoly]
  exact hy

lemma avDiag {S : Type} [CommRing S] [IsLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] (A : Sq n S)
    (a : Fin n → S ⧸ maximalIdeal S) (ha : Function.Injective a)
    (hA : A.map (Ideal.Quotient.mk (maximalIdeal S)) = diagonal a) :
    ∃ (P : Sq n S) (b : Fin n → S), P.map (Ideal.Quotient.mk (maximalIdeal S)) = 1 ∧
      (∀ i, Ideal.Quotient.mk (maximalIdeal S) (b i) = a i) ∧ A * P = P * diagonal b := by
  let : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field _
  let r := Ideal.Quotient.mk (maximalIdeal S)
  choose b hb hz using avRoots A a ha hA
  let D := fun i => ∏ j ∈ univ.erase i, (a i - a j)
  have hc (i) : ∃ u : S, r u = (D i)⁻¹ :=
    Ideal.Quotient.mk_surjective _
  choose c hc using hc
  let M := fun i => scalar (Fin n) (b i) - A
  have hM (i) : r.mapMatrix (M i) = diagonal (fun j => a i - a j) := by
    dsimp only [M]
    rw [map_sub,scalar_apply,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
      diagonal_map (map_zero r),show A.map r = diagonal a from hA,diagonal_sub]
    simp only [r, hb]
  let P : Sq n S := Matrix.of fun i j => (M j).adjugate i j * c j
  refine ⟨P,b,?_,hb,?_⟩
  · ext i j
    have hh := r.map_adjugate (M j)
    rw [hM,adjugate_diagonal,RingHom.mapMatrix_apply] at hh
    change r ((M j).adjugate i j * c j) = _
    have hey := congrArg (fun X : Sq n (S ⧸ maximalIdeal S) => X i j) hh
    simp only [Matrix.map_apply,diagonal_apply] at hey
    rw [map_mul,hc,hey,Matrix.one_apply]
    split
    · subst i
      exact mul_inv_cancel₀ (avDelta a ha j)
    exact zero_mul _
  · have he (j) : A * (M j).adjugate = scalar (Fin n) (b j) * (M j).adjugate := by
      have he := Matrix.mul_adjugate (M j)
      rw [show (M j).det = 0 from hz j,zero_smul] at he
      exact (sub_eq_zero.mp ((sub_mul _ _ _).symm.trans he)).symm
    ext i j
    rw [Matrix.mul_diagonal]
    change (∑ k, A i k * ((M j).adjugate k j * c j)) = (M j).adjugate i j * c j * b j
    simp_rw [← mul_assoc]
    rw [← sum_mul,← Matrix.mul_apply, he, scalar_apply,diagonal_mul]
    ring

theorem avLift {S : Type} [CommRing S] [IsLocalRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S] (B : Sq n S) :
    let k := S ⧸ IsLocalRing.maximalIdeal S
    let r := Ideal.Quotient.mk (IsLocalRing.maximalIdeal S)
    ∀ (U : Matrix (Fin n) (Fin n) k) (a : Fin n → k), IsUnit U.det → Function.Injective a →
      B.map r * U = U * Matrix.diagonal a →
      ∃ (P : Matrix (Fin n) (Fin n) S) (b : Fin n → S), IsUnit P.det ∧ P.map r = U ∧
        (∀ i, r (b i) = a i) ∧ B * P = P * Matrix.diagonal b ∧
        (∀ i j, i ≠ j → IsUnit (b i - b j)) := by
  let : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field _
  let r := Ideal.Quotient.mk (maximalIdeal S)
  intro k _ U a hu ha hb
  have hs (i j) : ∃ z : S, r z = U i j := Ideal.Quotient.mk_surjective _
  choose g hg using hs
  let Y : Sq n S := Matrix.of g
  have hy : Y.map r = U := Matrix.ext fun i j => hg i j
  have hdet (P : Sq n S) (h : P.map r = U) : IsUnit P.det := by
    apply (residue_ne_zero_iff_isUnit _).mp
    change r _ ≠ 0
    rw [r.map_det,RingHom.mapMatrix_apply,h]
    exact hu.ne_zero
  have hY := hdet Y hy
  let A := Y⁻¹ * (B * Y)
  have ham : A.map r = diagonal a := by
    have hi : (Y⁻¹).map r * U = 1 := by
      rw [← hy,← Matrix.map_mul, nonsing_inv_mul _ hY, Matrix.map_one r (map_zero r) (map_one r)]
    dsimp only [A]
    rw [Matrix.map_mul, Matrix.map_mul,hy, show B.map r * U = U * diagonal a from hb,
      ← Matrix.mul_assoc,hi,one_mul]
  obtain ⟨P,b,hp,hb',hpb⟩ := avDiag A a ha ham
  have hpo : (Y * P).map r = U := by
    rw [Matrix.map_mul,hy,show P.map r = 1 from hp,mul_one]
  refine ⟨Y*P,b,hdet _ hpo,hpo,hb',?_,?_⟩
  · have hBA : Y * A = B * Y := Matrix.mul_nonsing_inv_cancel_left _ _ hY
    rw [← Matrix.mul_assoc,← hBA,Matrix.mul_assoc,hpb,Matrix.mul_assoc]
  · intro i j hij
    apply (residue_ne_zero_iff_isUnit _).mp
    change Ideal.Quotient.mk (maximalIdeal S) _ ≠ 0
    rw [map_sub,hb',hb']
    exact sub_ne_zero.mpr (fun h => hij (ha h))

end avDiagonal

section
open Polynomial

theorem wsLiftCoprime [IsLocalRing R] (f g : R[X]) (hf : f.Monic)
    (hs : IsCoprime (f.map (IsLocalRing.residue R)) (g.map (IsLocalRing.residue R))) :
    IsCoprime f g := by
  let r := IsLocalRing.residue R
  have hm := hf.map r
  have h : IsUnit ((f.map r).resultant (g.map r)) :=
    (Polynomial.isUnit_resultant_iff_isCoprime hm).mpr hs
  have hc : (f.map r).coeff (f.map r).natDegree = 1 := hm
  have he := Polynomial.resultant_add_right_deg (f.map r) (g.map r) (f.map r).natDegree
    (g.map r).natDegree (g.natDegree - (g.map r).natDegree) le_rfl
  rw [Nat.add_sub_of_le Polynomial.natDegree_map_le, hc, one_pow, one_mul,
    hf.natDegree_map, Polynomial.resultant_map_map] at he
  apply (Polynomial.isUnit_resultant_iff_isCoprime hf).mp
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  change r (f.resultant g) ≠ 0
  rw [he, ← hf.natDegree_map r]
  exact h.ne_zero

theorem wsEtaleOfCoprime (f : R[X]) (hf : f.Monic) (hs : IsCoprime f (derivative f)) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨u,v,h⟩ := hs
  let P : StandardEtalePair R := ⟨f,hf,1,v,u,0, by
    rw [pow_zero, mul_comm (derivative f),mul_comm f,add_comm]
    exact h⟩
  have hP : P.HasMap (AdjoinRoot.root f) := by
    refine ⟨?_,?_⟩
    · change aeval (AdjoinRoot.root f) f = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    · change IsUnit (aeval (AdjoinRoot.root f) (1 : R[X]))
      rw [map_one]
      exact isUnit_one
  let e := P.lift (AdjoinRoot.root f) hP
  have hQ : eval₂ (Algebra.ofId R P.Ring).toRingHom P.X f = 0 :=
    P.hasMap_X.1
  let g := AdjoinRoot.liftAlgHom f (Algebra.ofId R P.Ring) P.X hQ
  have he : e P.X = AdjoinRoot.root f := P.lift_X _ _
  have hg : g (AdjoinRoot.root f) = P.X :=
    AdjoinRoot.liftAlgHom_root f (Algebra.ofId R P.Ring) P.X hQ
  refine Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom e g ?_ ?_)
  · apply AdjoinRoot.algHom_ext
    exact (congrArg e hg).trans he
  · apply StandardEtalePair.hom_ext
    exact (congrArg g he).trans hg

theorem wsEtale [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (A : Sq n R)
    (hs : ((A.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))).charpoly).Separable) :
    Algebra.Etale R (AdjoinRoot A.charpoly) := by
  rw [Matrix.charpoly_map] at hs
  apply wsEtaleOfCoprime _ A.charpoly_monic
  apply wsLiftCoprime _ _ A.charpoly_monic
  rw [← Polynomial.derivative_map]
  exact hs

theorem wsUnique {S : Type} [CommRing S] [IsLocalRing S] (B : Sq n S) (P : Sq n S)
    (b : Fin n → S) (hP : IsUnit P.det) (hB : B * P = P * Matrix.diagonal b)
    (hu : ∀ i j, i ≠ j → IsUnit (b i - b j)) :
    let r := Ideal.Quotient.mk (IsLocalRing.maximalIdeal S)
    ∀ (Q : Sq n S) (c : Fin n → S), IsUnit Q.det → Q.map r = P.map r →
      (∀ i, r (c i) = r (b i)) → B * Q = Q * Matrix.diagonal c →
      c = b ∧ ∃! u : Fin n → Sˣ, (∀ i, r (u i) = 1) ∧
        Q = P * Matrix.diagonal (fun i => (u i : S)) := by
  intro r Q c _ hQP _ hC
  let X := P⁻¹ * Q
  have he : P * X = Q := Matrix.mul_nonsing_inv_cancel_left _ _ hP
  have hp : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr hP
  have hx : X.map r = 1 := by
    unfold X
    rw [Matrix.map_mul, hQP, ← Matrix.map_mul, Matrix.nonsing_inv_mul P hP,
      Matrix.map_one _ (map_zero r) (map_one r)]
  have hx1 (i : Fin n) : r (X i i) = 1 := by
    change X.map r i i = 1
    rw [hx, Matrix.one_apply_eq]
  have hunit (i : Fin n) : IsUnit (X i i) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [IsLocalRing.residue_def]
    change r (X i i) ≠ 0
    rw [hx1]
    exact one_ne_zero
  have hdiag : Matrix.diagonal b * X = X * Matrix.diagonal c := by
    apply hp.mul_left_cancel
    rw [← Matrix.mul_assoc, ← hB, Matrix.mul_assoc, he, hC, ← Matrix.mul_assoc, he]
  have hij (i j : Fin n) : b i * X i j = c j * X i j := by
    have h := congrArg (fun A : Sq n S => A i j) hdiag
    simpa only [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (X i j)] using h
  have hcb : c = b := funext fun i => (hunit i).mul_right_cancel (hij i i).symm
  let u := fun i => (hunit i).unit
  have hd : X = Matrix.diagonal (fun i => (u i : S)) := by
    ext i j
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact (hunit i).unit_spec.symm
    · rw [Matrix.diagonal_apply_ne _ h]
      apply (hu i j h).mul_left_cancel
      rw [mul_zero,sub_mul,hij,hcb,sub_self]
  refine ⟨hcb,u,⟨fun i => ?_,by rw [← hd,he]⟩,?_⟩
  · exact hx1 i
  · rintro v ⟨_,hv⟩
    have huv := Matrix.diagonal_injective (hp.mul_left_cancel (hv.symm.trans
      (show Q = P * Matrix.diagonal (fun i => (u i : S)) by rw [← hd,he])))
    exact funext fun i => Units.ext (congrFun huv i)

end

end RegCenter
end

theorem Conjectures.Liuxiv.HenselRegularCentralizer : (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (n : ℕ), 0 < n →
  let I := Fin n
  let m := IsLocalRing.maximalIdeal R
  ∀ (A : Matrix I I R), IsUnit A.det →
    ((A.map (Ideal.Quotient.mk m)).charpoly).Separable →
    Algebra.Etale R (AdjoinRoot A.charpoly) ∧
    (∀ (S : Type) [CommRing S] [Algebra R S],
      let B := A.map (algebraMap R S)
      ∀ X : Matrix I I S, Commute B X ↔
        ∃! c : I → S, X = ∑ i, c i • B ^ i.val) ∧
    (∀ (d : ℕ), 0 < d →
      let r := Ideal.Quotient.mk (m ^ d)
      ∀ X : Matrix I I (R ⧸ m ^ d), IsUnit X.det → Commute (A.map r) X →
        ∃ Y : Matrix I I R, IsUnit Y.det ∧ Commute A Y ∧ Y.map r = X) ∧
    ∀ (S : Type) [CommRing S] [IsLocalRing S] [Algebra R S]
      [IsLocalHom (algebraMap R S)] [IsAdicComplete (IsLocalRing.maximalIdeal S) S],
      let B := A.map (algebraMap R S)
      let k := S ⧸ IsLocalRing.maximalIdeal S
      let r := Ideal.Quotient.mk (IsLocalRing.maximalIdeal S)
      ∀ (U : Matrix I I k) (a : I → k), IsUnit U.det → Function.Injective a →
        B.map r * U = U * Matrix.diagonal a →
        ∃ (P : Matrix I I S) (b : I → S), IsUnit P.det ∧ P.map r = U ∧
          (∀ i, r (b i) = a i) ∧ B * P = P * Matrix.diagonal b ∧
          (∀ i j, i ≠ j → IsUnit (b i - b j)) ∧
          (∀ Q : Matrix I I S, ∀ c : I → S, IsUnit Q.det → Q.map r = U →
            (∀ i, r (c i) = a i) → B * Q = Q * Matrix.diagonal c →
            c = b ∧ ∃! u : I → Sˣ, (∀ i, r (u i) = 1) ∧
              Q = P * Matrix.diagonal (fun i => (u i : S)))) := by
  intro R _ _ _ _ n _ I m A _ hs
  have hu := RegCenter.linLift A hs (fun D h => RegCenter.ocSep D h)
  refine ⟨RegCenter.wsEtale A hs,?_,RegCenter.liftComm A hu,?_⟩
  · intro S _ _ B X
    exact RegCenter.central B (RegCenter.lin_map_unit A hu (algebraMap R S)) X
  · intro S _ _ _ _ _ B k r U a hU ha he
    obtain ⟨P,b,hP,hr,heq,hB,hd⟩ := RegCenter.avLift B U a hU ha he
    refine ⟨P,b,hP,hr,heq,hB,hd,?_⟩
    intro Q c hQ hrQ hc hC
    exact RegCenter.wsUnique B P b hP hB hd Q c hQ (hrQ.trans hr.symm)
      (fun i => (hc i).trans (heq i).symm) hC
