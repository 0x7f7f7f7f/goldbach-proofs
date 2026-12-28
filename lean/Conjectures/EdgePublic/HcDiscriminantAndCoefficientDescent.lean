import Mathlib

section
open scoped Classical in
private theorem hc30p0 : ((∀ (K : Type) [Field K] (p : ℕ) (v : K → ℝ) (r : Fin p → K)
      (D DH L : K) (group : Bool),
      (∀ a b, a ≠ 0 → b ≠ 0 → v (a*b)=v a+v b) →
      L ≠ 0 → DH ≠ 0 → Function.Injective r → (group=true → ∀ i, r i ≠ 0) →
      let disc := ∏ i, ∏ j ∈ Finset.univ.erase i, (r i-r j)
      let prod := ∏ i, ∏ j ∈ Finset.univ.erase i,
        if group then r i / r j - 1 else r i-r j
      D=L*DH*prod → D ≠ 0 ∧
      v D=v DH+v disc+(v L-if group then ((p-1:ℕ):ℝ)*v (∏ i,r i) else 0))) := by
  classical
  intro K _ p v r D DH L grp hv hL hH hr hg disc prod he
  have hd : disc ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (hr.ne (Finset.ne_of_mem_erase hj).symm)
  have hLH := mul_ne_zero hL hH
  rw [he]
  cases grp with
  | false =>
    have h : prod = disc := by simp [prod,disc]
    rw [h,hv _ _ hLH hd,hv _ _ hL hH]
    exact ⟨mul_ne_zero hLH hd,by simp; ring⟩
  | true =>
    have hr0 := hg rfl
    let z := ∏ i,r i
    have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hr0 i
    have hden : (∏ i, ∏ j ∈ Finset.univ.erase i, r j) = z^(p-1) := by
      rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.erase j)
        (by intro i j; simp [ne_comm])]
      simp [z,Finset.prod_pow]
    have h : prod = disc / z^(p-1) := by
      unfold prod disc
      simp only [ite_true]
      rw [← hden,← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [sub_div,div_self (hr0 j)]
    have hp : prod ≠ 0 := h.symm ▸ div_ne_zero hd (pow_ne_zero _ hz)
    have hv1 : v 1 = 0 := by
      have h1 := hv 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h1
      linarith
    have hvz (m : ℕ) : v (z^m)=(m:ℝ)*v z := by
      induction m with
      | zero => simp [hv1]
      | succ m ih =>
        rw [pow_succ,hv _ _ (pow_ne_zero m hz) hz,ih,Nat.cast_succ]
        ring
    have hval := hv prod (z^(p-1)) hp (pow_ne_zero _ hz)
    rw [show prod * z^(p-1) = disc by rw [h,div_mul_cancel₀ _ (pow_ne_zero _ hz)],
      hvz] at hval
    refine ⟨mul_ne_zero hLH hp,?_⟩
    rw [hv _ _ hLH hp,hv _ _ hL hH,ite_eq_left rfl]
    change v L + v DH + v prod = v DH + v disc + (v L-((p-1:ℕ):ℝ)*v z)
    linarith
end

section
open scoped Classical in
private theorem hc30p1 : ((∀ (L Y : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
      [TopologicalSpace Y] [Zero Y] (d e : Y → L),
      ContinuousAt d 0 → d 0 ≠ 0 → ContinuousAt e 0 → e 0 ≠ 0 →
      ∀ᶠ y in nhds (0:Y), ‖d y‖=‖d 0‖ ∧ ‖e y‖=‖e 0‖)) := by
  classical
  intro L Y _ _ _ _ d e hd hd0 he he0
  have stable (f : Y → L) (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0) :
      ∀ᶠ y in nhds (0:Y), ‖f y‖ = ‖f 0‖ := by
    filter_upwards [Metric.tendsto_nhds.mp hf ‖f 0‖ (norm_pos_iff.mpr h0)] with y hy
    have h : ‖f y + -(f 0)‖ < max ‖f y‖ ‖-(f 0)‖ := by
      rw [← sub_eq_add_neg,← dist_eq_norm,norm_neg]
      exact hy.trans_le (le_max_right _ _)
    simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max h
  exact (stable d hd hd0).and (stable e he he0)
end

section
namespace HC30Diff
open Matrix Polynomial
variable {L : Type} [NontriviallyNormedField L] {p : ℕ}

private lemma cay (A : Matrix (Fin p) (Fin p) L) (x : Fin p → L) :
    (∑ i : Fin p, A.charpoly.coeff i.val • (A^i.val).mulVec x) + (A^p).mulVec x = 0 := by
  have h := A.aeval_self_charpoly
  rw [aeval_eq_sum_range,Finset.sum_range_succ,A.charpoly_monic.coeff_natDegree,one_smul,
    A.charpoly_natDegree_eq_dim,Fintype.card_fin,← Fin.sum_univ_eq_sum_range] at h
  have hv := congrArg (fun M : Matrix (Fin p) (Fin p) L => M.mulVec x) h
  simpa only [Matrix.add_mulVec,Matrix.sum_mulVec,Matrix.smul_mulVec,Matrix.zero_mulVec] using hv

theorem cyclic (A : Matrix (Fin p) (Fin p) L) (x : Fin p → L) (hp : 0 < p)
    (hi : LinearIndependent L (fun i : Fin p => (A^i.val).mulVec x)) (a : Fin p → L) :
    ∃ B : Matrix (Fin p) (Fin p) L,
      (∀ t : L, ∀ i : Fin p, (A+t • B).charpoly.coeff i.val =
        A.charpoly.coeff i.val + t*a i) ∧
      ∀ i : Fin p, i.val+1 < p → B.mulVec ((A^i.val).mulVec x) = 0 := by
  classical
  let v := fun i : Fin p => (A^i.val).mulVec x
  let y := ∑ i : Fin p, a i • v i
  let w := fun i : Fin p => if i.val+1=p then -y else 0
  let e := basisOfLinearIndependentOfCardEqFinrank' v hi (Module.finrank_fintype_fun_eq_card L).symm
  let B := LinearMap.toMatrix' (e.constr L w)
  have hb (i : Fin p) : B.mulVec (v i) = w i := by
    have h := e.constr_basis L w i
    rw [show (e : Fin p → (Fin p → L)) = v from coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _] at h
    exact (LinearMap.toMatrix'_mulVec _ _).trans h
  have h0 (i : Fin p) (hi' : i.val+1 < p) : B.mulVec (v i) = 0 := by
    rw [hb,show w i=0 from ite_eq_right hi'.ne]
  refine ⟨B,?_,h0⟩
  intro t
  let U := A+t • B
  have hpow (k : ℕ) (hk : k < p) : (U^k).mulVec x = (A^k).mulVec x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ih (by omega)]
      change (A+t • B).mulVec (v ⟨k,by omega⟩) = _
      rw [Matrix.add_mulVec,Matrix.smul_mulVec,h0 _ hk,smul_zero,add_zero]
  have hlast : (U^p).mulVec x = (A^p).mulVec x - t • y := by
    let i : Fin p := ⟨p-1,by omega⟩
    have h : i.val+1=p := by unfold i; simp; omega
    have hs (M : Matrix (Fin p) (Fin p) L) : M^p = M*M^i.val := by rw [← pow_succ',h]
    rw [hs U,hs A,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hpow i.val i.isLt]
    change (A+t • B).mulVec (v i) = _
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,hb,show w i= -y from ite_eq_left h,smul_neg,sub_eq_add_neg]
  have hc := cay U x
  have ha := cay A x
  have hv : (∑ i : Fin p, U.charpoly.coeff i.val • v i) + ((A^p).mulVec x - t • y) = 0 := by
    rw [← hlast]
    refine Eq.trans ?_ hc
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hpow i.val i.isLt]
  have hrel : ∑ i : Fin p, (U.charpoly.coeff i.val - A.charpoly.coeff i.val - t*a i) • v i = 0 := by
    simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum]
    change (∑ i : Fin p, U.charpoly.coeff i.val • v i) -
      (∑ i : Fin p, A.charpoly.coeff i.val • v i) - t • y = 0
    rw [eq_neg_of_add_eq_zero_left hv,eq_neg_of_add_eq_zero_left ha]
    abel
  intro i
  have hi' := Fintype.linearIndependent_iff.mp hi _ hrel i
  exact (sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hi'))

noncomputable def cf (A : Fin p → Fin p → L) (i : Fin (p-1)) :=
  (Matrix.of A).charpoly.coeff (p-1-i.val)

private lemma univ_eval (A : Fin p → Fin p → L) (i : Fin (p-1)) :
    MvPolynomial.eval (Function.uncurry A)
      ((Matrix.charpoly.univ L (Fin p)).coeff (p-1-i.val)) = cf A i :=
  Matrix.charpoly.univ_coeff_eval₂Hom (Fin p) (RingHom.id L) (Function.uncurry A) (p-1-i.val)

theorem diff (A : Fin p → Fin p → L) : DifferentiableAt L cf A := by
  have h (P : MvPolynomial (Fin p × Fin p) L) :
      DifferentiableAt L (fun B : Fin p → Fin p → L =>
        MvPolynomial.eval (Function.uncurry B) P) A := by
    induction P using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.eval_C];exact differentiableAt_const _
    | add P Q hP hQ => simp only [map_add];exact hP.add hQ
    | mul_X P i hP =>
      simp only [map_mul,MvPolynomial.eval_X]
      apply hP.mul
      simp only [Function.uncurry]
      fun_prop
  apply differentiableAt_pi.mpr
  intro i
  simp_rw [← univ_eval]
  exact h _

theorem special [Fact p.Prime] [CharP L p] (A : Matrix (Fin p) (Fin p) L) (c : L)
    (ha : A.charpoly = (X : Polynomial L)^p-C c) :
    cf (fun i j => A i j)=0 ∧ ∀ (group : Bool) (t : L),
      cf (fun i j => (A+t • (if group then A else 1)) i j)=0 := by
  have h0 : cf (fun i j => A i j)=0 := by
    funext i
    change A.charpoly.coeff (p-1-i.val)=0
    rw [ha,coeff_sub,coeff_X_pow,coeff_C,ite_eq_right (by omega),ite_eq_right (by omega),sub_zero]
  refine ⟨h0,?_⟩
  intro group t
  funext i
  split_ifs
  · have he : A+t • A=(1+t) • A := by rw [add_smul,one_smul]
    rw [he,← univ_eval]
    have hhom := Matrix.charpoly.univ_coeff_isHomogeneous L (Fin p) (p-1-i.val) (i.val+1)
      (by rw [Fintype.card_fin]; omega)
    have hv := hhom.eval_smul (1+t) (Function.uncurry fun i j => A i j)
    rw [univ_eval,h0,Pi.zero_apply,mul_zero] at hv
    exact hv
  have he : A+t • (1:Matrix (Fin p) (Fin p) L)=A-Matrix.scalar (Fin p) (-t) := by
    rw [map_neg,sub_neg_eq_add,Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]
  change (A+t • 1).charpoly.coeff (p-1-i.val) = 0
  rw [he,Matrix.charpoly_sub_scalar,ha,sub_comp,pow_comp,X_comp,C_comp,add_pow_char,
    ← map_pow,coeff_sub,coeff_add,coeff_X_pow,coeff_C,coeff_C]
  simp [show p-1-i.val≠0 by omega,show p-1-i.val≠p by omega]

theorem dline (A B : Fin p → Fin p → L) (a : Fin (p-1) → L)
    (h : ∀ t : L, cf (A+t • B)=t • a) :
    fderiv L cf A B = a := by
  have hb : HasDerivAt (fun t : L => A+t • B) B 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:L)).smul_const B).const_add A)
  have hh := (diff A).hasFDerivAt.comp_hasDerivAt_of_eq 0 hb (by simp)
  rw [show cf ∘ (fun t : L => A+t • B) = (fun t : L => t • a) from funext h] at hh
  exact hh.unique (by simpa only [one_smul] using (hasDerivAt_id' (0:L)).smul_const a)
end HC30Diff

open HC30Diff in
open scoped Classical in
private theorem hc30p2 : ((∀ (L : Type) [NontriviallyNormedField L] (p n : ℕ)
      [Fact p.Prime] [CharP L p],
      let I := Fin p
      let M := Matrix I I L
      let coeff := fun X : I → I → L => fun i : Fin (p-1) => (Matrix.of X).charpoly.coeff (p-1-i.val)
      ∀ (A : M) (c : L) (x : I → L) (group : Bool)
        (lift : (Fin n → L) →ₗ[L] M),
      Matrix.charpoly A=(Polynomial.X : Polynomial L)^p-Polynomial.C c →
      LinearIndependent L (fun i : I => (A^i.val).mulVec x) →
      (group=true → IsUnit A) →
      let Z := if group then A else (1:M)
      (∀ B : M, ∃ y, ∃ t : L, B=lift y+t • Z) →
      let dc := fderiv L coeff (fun i j => A i j)
      coeff (fun i j => A i j)=0 ∧ DifferentiableAt L coeff (fun i j => A i j) ∧
      (∀ a : Fin (p-1) → L, ∃ B : M, dc (fun i j => B i j)=a ∧
        ∀ i : I, i.val+1<p → B.mulVec ((A^i.val).mulVec x)=0) ∧
      dc (fun i j => Z i j)=0 ∧ Function.Surjective (fun y => dc (fun i j => lift y i j)))) := by
  classical
  intro L _ p n _ _ I M coeff A c x group lift hA hlin _ Z hlift dc
  obtain ⟨h0,hZ⟩ := HC30Diff.special A c hA
  have hdc : dc (fun i j => Z i j) = 0 := by
    apply HC30Diff.dline (fun i j => A i j) (fun i j => Z i j)
    intro t
    rw [smul_zero]
    exact hZ group t
  have hs (a : Fin (p-1) → L) : ∃ B : M, dc (fun i j => B i j) = a ∧
      ∀ i : I, i.val+1<p → B.mulVec ((A^i.val).mulVec x)=0 := by
    let u (j : Fin p) := if hj : 0<j.val then a ⟨p-1-j.val, by omega⟩ else 0
    obtain ⟨B,hB,hBx⟩ := HC30Diff.cyclic A x (Fact.out : p.Prime).pos hlin u
    refine ⟨B,?_,hBx⟩
    apply HC30Diff.dline (fun i j => A i j) (fun i j => B i j)
    intro t
    funext i
    let j : Fin p := ⟨p-1-i.val,by omega⟩
    have hu : u j = a i := by
      have hj : 0 < j.val := by unfold j; simp
      unfold u
      rw [dite_eq_left hj]
      apply congrArg a
      apply Fin.ext
      unfold j
      simp only
      omega
    have hzero : A.charpoly.coeff j.val = 0 := congrFun h0 i
    change (A+t • B).charpoly.coeff j.val=t*a i
    rw [hB,hzero,hu,zero_add]
  refine ⟨h0,HC30Diff.diff _,hs,hdc,?_⟩
  intro a
  obtain ⟨B,hB,_⟩ := hs a
  obtain ⟨y,t,rfl⟩ := hlift B
  refine ⟨y,?_⟩
  change dc ((fun i j => lift y i j) + t • (fun i j => Z i j)) = a at hB
  rwa [map_add,map_smul,hdc,smul_zero,add_zero] at hB
end

section
open scoped Classical in
open Polynomial in
private theorem hc30p3 : ((∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
      let M := Matrix (Fin p) (Fin p) R
      let J := fun X : M => Ideal.span (Set.range (fun i : Fin (p-1) =>
        X.charpoly.coeff (p-1-i.val)))
      ∀ (A : M) (P B : Mˣ) (z : R) (u : Rˣ),
      J ((P:M)*A*(↑P⁻¹:M))=J A ∧ J (A+z • (1:M))=J A ∧
      J (-A.transpose)=J A ∧ J ((u:R) • A)=J A ∧
      J ((↑B⁻¹:M).transpose)=J (B:M))) := by
  classical
  intro R _ p _ _ M J A P B z u
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (R:=R) (Fact.out : p.Prime).ne_one
  have test (D : M) (I : Ideal R) :
      J D ≤ I ↔ ∀ m:ℕ, 0 < m → m < p → D.charpoly.coeff m ∈ I := by
    unfold J
    rw [Ideal.span_le]
    constructor
    · intro h m hm hmp
      exact h ⟨⟨p-1-m,by omega⟩,by dsimp only; rw [show p-1-(p-1-m)=m by omega]⟩
    · rintro h _ ⟨i,rfl⟩
      exact h _ (by omega) (by omega)
  have mem (D:M) := (test D (J D)).mp le_rfl
  have curve (D E:M) (he:D.charpoly=E.charpoly) : J D=J E := by
    unfold J
    rw [he]
  have shift (D:M) (t:R) : J (D-t • (1:M)) ≤ J D := by
    apply (test _ _).mpr
    intro m hm hmp
    have hscalar : t • (1:M) = Matrix.scalar (Fin p) t := by
      ext i j
      rw [Matrix.smul_apply,Matrix.one_apply,Matrix.scalar_apply,Matrix.diagonal_apply]
      split <;> simp
    rw [hscalar,Matrix.charpoly_sub_scalar]
    rw [D.charpoly.as_sum_range_C_mul_X_pow,Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin,Polynomial.sum_comp,Polynomial.finsetSum_coeff]
    apply Ideal.sum_mem
    intro k hk
    rw [Polynomial.mul_X_pow_comp,Polynomial.C_comp,Polynomial.coeff_C_mul]
    rw [Finset.mem_range] at hk
    by_cases hk0:k=0
    · subst k
      rw [pow_zero,Polynomial.coeff_one,ite_eq_right hm.ne',mul_zero]
      exact Ideal.zero_mem _
    by_cases hkp:k=p
    · subst k
      rw [add_pow_char X (C t) p,← map_pow]
      rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_C,ite_eq_right hmp.ne,
        ite_eq_right hm.ne',add_zero,mul_zero]
      exact Ideal.zero_mem _
    exact Ideal.mul_mem_right _ _ (mem D k (by omega) (by omega))
  have scale (D:M) (t:R) : J (t • D) ≤ J D := by
    apply (test _ _).mpr
    intro m hm hmp
    let k := p-m
    have hk : k ≤ Fintype.card (Fin p) := by simp [k]
    have he : Fintype.card (Fin p) - k = m := by rw [Fintype.card_fin]; unfold k; omega
    have hf : (t • D).charpoly.coeff m = t^k * D.charpoly.coeff m := by
      rw [← he,Matrix.charpoly_coeff_eq_sum_minors _ k hk,
        Matrix.charpoly_coeff_eq_sum_minors _ k hk,mul_left_comm (t^k),Finset.mul_sum _ _ (t^k)]
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      rw [Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,Matrix.det_smul,Fintype.card_coe,(Finset.mem_powersetCard.mp hs).2]
    rw [hf]
    exact Ideal.mul_mem_left _ _ (mem D m hm hmp)
  have inverse (D:Mˣ) : J (↑D⁻¹:M) ≤ J (D:M) := by
    apply (test _ _).mpr
    intro m hm hmp
    rw [Matrix.coe_units_inv,Matrix.charpoly_inv _ D.isUnit,← Matrix.reverse_charpoly,
      Fintype.card_fin,show (-1:R[X])^p = C ((-1:R)^p) by simp,
      mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_reverse,
      Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,Polynomial.revAt_le hmp.le]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (mem (D:M) _ (by omega) (by omega)))
  refine ⟨curve _ _ (by rw [Matrix.coe_units_inv,Matrix.charpoly_units_conj]),?_,?_,?_,?_⟩
  · exact le_antisymm (by simpa only [neg_smul,sub_neg_eq_add] using shift A (-z))
      (by simpa only [add_sub_cancel_right] using shift (A+z • (1:M)) z)
  · rw [← curve A.transpose A A.charpoly_transpose]
    exact le_antisymm (by simpa using scale A.transpose (-1))
      (by simpa using scale (-A.transpose) (-1))
  · exact le_antisymm (scale A u.val) (by
      simpa only [smul_smul,Units.inv_mul,one_smul] using scale (u.val • A) (u⁻¹).val)
  · rw [curve _ _ (Matrix.charpoly_transpose _)]
    exact le_antisymm (inverse B) (by simpa only [inv_inv] using inverse B⁻¹)
end

section
namespace HC30
open Matrix
variable {I J F L : Type} [Fintype I] [DecidableEq I] [Field F] [Field L]

omit [DecidableEq I] in
theorem proper {S : Submodule F (I → F)} (h : S ≠ ⊤) :
    ∃ x : I → F, x ≠ 0 ∧ ∀ y ∈ S, y ⬝ᵥ x = 0 := by
  obtain ⟨g,hg,hg'⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  let b := Pi.basisFun F I
  refine ⟨fun i => g (b i),?_,?_⟩
  · intro he
    apply hg
    exact b.ext fun i => congrFun he i
  · intro y hy
    have hh : g y = 0 := hg' hy
    have hh' := congrArg g (b.sum_repr y)
    rw [hh, map_sum] at hh'
    simpa only [dotProduct, b, Pi.basisFun_repr, map_smul, smul_eq_mul] using hh'

theorem rows (D : Matrix J I L) (h : ∀ x, D.mulVec x = 0 → x = 0) :
    ∃ k : I → J, Function.Injective k ∧ IsUnit (D.submatrix k id) := by
  classical
  have hsp : Submodule.span L (Set.range D.row) = ⊤ := by
    by_contra hn
    obtain ⟨x,hx,hax⟩ := proper hn
    exact hx (h x (funext fun i => hax (D.row i) (Submodule.subset_span ⟨i,rfl⟩)))
  obtain ⟨S,hs,he,hi⟩ := exists_linearIndependent L (Set.range D.row)
  have hb : ⊤ ≤ Submodule.span L (Set.range (Subtype.val : S → I → L)) := by
    rw [Subtype.range_coe, he, hsp]
  let e := (Pi.basisFun L I).indexEquiv (Module.Basis.mk hi hb)
  have hk (i : I) : ∃ j, D.row j = (e i).val := hs (e i).property
  choose k hk using hk
  refine ⟨k,?_,Matrix.linearIndependent_row_iff_isUnit.mp ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext (by rw [← hk, ← hk, hij]))
  · have ht : (D.submatrix k id).row = Subtype.val ∘ e := funext hk
    rw [ht]
    exact hi.comp e e.injective

theorem onto [Algebra F L] {E : Type} [AddCommGroup E] [Module F E]
    (a : E → I → L) (u : E →ₗ[F] I → F) (T : Matrix I I L)
    (ht : IsUnit T) (hsp : Submodule.span L (Set.range a) = ⊤)
    (hu : ∀ y i, algebraMap F L (u y i) = T.mulVec (a y) i) :
    Function.Surjective u := by
  rw [← LinearMap.range_eq_top]
  by_contra hn
  obtain ⟨x,hx,hax⟩ := proper hn
  let z : I → L := fun i => algebraMap F L (x i)
  have h (v : I → L) : T.mulVec v ⬝ᵥ z = 0 := by
    have hv : v ∈ Submodule.span L (Set.range a) := by rw [hsp]; trivial
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t,rfl⟩ := hy
      have hh := congrArg (algebraMap F L) (hax (u t) ⟨t,rfl⟩)
      simpa only [dotProduct, map_sum, map_zero, map_mul, hu, z] using hh
    | zero => simp
    | add x y _ _ hx hy => rw [mulVec_add, add_dotProduct, hx, hy, zero_add]
    | smul r x _ hx => rw [mulVec_smul, smul_dotProduct, hx, smul_zero]
  apply hx
  funext i
  obtain ⟨y,hy⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr ht) (Pi.single i 1)
  have h' := h y
  rw [hy, single_dotProduct, one_mul] at h'
  exact (algebraMap F L).injective (h'.trans (map_zero _).symm)

end HC30

namespace HC30
open Filter Matrix
variable {F L : Type} [NontriviallyNormedField F] [CompleteSpace F]
  [NontriviallyNormedField L] [NormedAlgebra F L] [FiniteDimensional F L]
  {I : Type} [Fintype I] {n : ℕ}
theorem descendDiff
    (a : (Fin n → F) → I → L) (T : (Fin n → F) → I → L)
    (g : (I → L) →ₗ[F] L)
    (ha : AnalyticAt F a 0) (hz : a 0 = 0)
    (ht : ∀ i, AnalyticAt F (fun y => T y i) 0)
    (h : ∀ᶠ y in nhds 0, g (a y) = T y ⬝ᵥ a y) (x : Fin n → F) :
    g (fderiv F a 0 x) = T 0 ⬝ᵥ fderiv F a 0 x := by
  let G := g.toContinuousLinearMap
  have hd := ha.differentiableAt
  have hd' (i : I) : DifferentiableAt F (fun y => a y i) 0 :=
    (analyticAt_pi_iff.mp ha i).differentiableAt
  have he : G ∘ a =ᶠ[nhds 0] fun y => ∑ i, T y i * a y i := h
  have H := congrArg (fun A : (Fin n → F) →L[F] L => A x) (he.fderiv_eq (𝕜 := F))
  rw [(G.hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv,
    fderiv_fun_sum (A := fun i y => T y i * a y i)
      (fun i _ => (ht i).differentiableAt.mul (hd' i)), sum_apply] at H
  refine H.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_mul (ht i).differentiableAt (hd' i), hz, Pi.zero_apply, add_apply, smul_apply, smul_apply, zero_smul, add_zero, smul_eq_mul]
  exact congrArg (T 0 i * ·) (congrArg (fun A : (Fin n → F) →L[F] I → L => A x i)
    (fderiv_pi (φ := fun i y => a y i) hd')).symm

omit [CompleteSpace F] [FiniteDimensional F L] in
theorem reconstruct {m : ℕ} (b : Module.Basis (Fin m) F L)
    (D : Matrix (I × Fin m) I L) (a : (Fin n → F) → I → L)
    (hsp : Submodule.span L (Set.range a)=⊤)
    (hd : ∀ y (i : I × Fin m), algebraMap F L (b.repr (a y i.1) i.2) = D.mulVec (a y) i) :
    ∀ x, D.mulVec x = 0 → x = 0 := by
  intro x hx
  funext i
  have h (v : I → L) : ∑ j, D.mulVec v (i,j) * b j = v i := by
    have hv : v ∈ Submodule.span L (Set.range a) := by rw [hsp]; trivial
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y,rfl⟩ := hy
      simp_rw [← hd]
      simpa only [Algebra.smul_def] using b.sum_repr (a y i)
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy]
    | smul r x _ hx =>
      simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx]
  simpa [hx] using (h x).symm

end HC30


namespace HC30

theorem dual {F L : Type} [NontriviallyNormedField F] [CompleteSpace F]
    [NontriviallyNormedField L] [NormedAlgebra F L] [FiniteDimensional F L]
    [IsGalois F L] [hfin : Fintype (L ≃ₐ[F] L)] {m : ℕ} (b : Module.Basis (Fin m) F L) :
    ∃ dual : Fin m → L, ∀ x j, algebraMap F L (b.repr x j)=
      ∑ s : L ≃ₐ[F] L, s (dual j*x) := by
  refine ⟨b.traceDual,?_⟩
  intro x j
  have h := b.traceDual.traceDual_repr_apply x j
  rw [b.traceDual_traceDual] at h
  change b.repr x j = Algebra.trace F L (x * b.traceDual j) at h
  rw [h,mul_comm x]
  rw [Subsingleton.elim hfin (AlgEquiv.fintype F L)]
  exact trace_eq_sum_automorphisms (K:=F) (b.traceDual j*x)
end HC30


namespace HC30

theorem inv {I : Type} [Fintype I] [DecidableEq I]
    {F L : Type} [NontriviallyNormedField F] [CompleteSpace F]
    [NontriviallyNormedField L] [NormedAlgebra F L] [FiniteDimensional F L]
    {n : ℕ} (T : (Fin n → F) → Matrix I I L)
    (ha : ∀ i j, AnalyticAt F (fun y => T y i j) 0)
    (hu : IsUnit (T 0)) :
    AnalyticAt F (fun y i j => (T y)⁻¹ i j) 0 ∧ ∀ᶠ y in nhds 0, IsUnit (T y) := by
  classical
  have : CompleteSpace L := FiniteDimensional.completeSpace F L
  have det (S : (Fin n → F) → Matrix I I L)
      (hs : ∀ i j, AnalyticAt F (fun y => S y i j) 0) :
      AnalyticAt F (fun y => (S y).det) 0 := by
    simp_rw [Matrix.det_apply']
    exact Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hs (σ i) i)
  have hd := det T ha
  have h0 := isUnit_iff_ne_zero.mp ((T 0).isUnit_iff_isUnit_det.mp hu)
  constructor
  · apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro j
    have had : AnalyticAt F (fun y => (T y).adjugate i j) 0 := by
      simp_rw [Matrix.adjugate_apply]
      apply det
      intro k l
      by_cases h : k=j
      · subst k
        simp only [Matrix.updateRow_self]
        exact analyticAt_const
      · simp only [Matrix.updateRow_ne h]
        exact ha k l
    simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact (hd.inv h0).mul had
  · filter_upwards [hd.continuousAt.eventually_ne h0] with y hy
    exact (T y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hy)

end HC30


namespace HC30

private theorem completeRows {F : Type} [Field F] {n d : ℕ}
    (L : (Fin n → F) →ₗ[F] (Fin d → F)) (hs : Function.Surjective L) :
    ∃ w : (Fin n → F) →ₗ[F] (Fin (n-d) → F), Function.Bijective (L.prod w) := by
  have hr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs] at hr
  simp only [finrank_top,Module.finrank_pi,Fintype.card_fin] at hr
  let A := LinearMap.ker L
  obtain ⟨r,h⟩ := LinearMap.exists_leftInverse_of_injective A.subtype
    (LinearMap.ker_eq_bot.mpr A.subtype_injective)
  have hd : Module.finrank F A = Module.finrank F (Fin (n-d) → F) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    unfold A
    omega
  let e := LinearEquiv.ofFinrankEq A (Fin (n-d) → F) hd
  let w := e.toLinearMap.comp r
  have hin : Function.Injective (L.prod w) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hx' : x ∈ A := congrArg Prod.fst hx
    have hrx : r x = (⟨x,hx'⟩ : A) := LinearMap.congr_fun h ⟨x,hx'⟩
    have hw : e (r x) = 0 := congrArg Prod.snd hx
    rw [hrx,← map_zero e] at hw
    exact congrArg Subtype.val (e.injective hw)
  have hdim : Module.finrank F (Fin n → F) =
      Module.finrank F ((Fin d → F) × (Fin (n-d) → F)) := by
    simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    omega
  exact ⟨w,hin,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hin⟩

theorem localSub {F : Type} [NontriviallyNormedField F] [CompleteSpace F] {n d : ℕ}
    (u : (Fin n → F) → Fin d → F) (P : (Fin n → F) → Prop) (hu : AnalyticAt F u 0)
    (hz : u 0=0) (hs : Function.Surjective (fderiv F u 0)) (hP : ∀ᶠ y in nhds 0, P y) :
    ∃ w : (Fin n → F) →ₗ[F] (Fin (n-d) → F), let f := fun y => (u y,w y)
    ∃ (U : Set (Fin n → F)) (V : Set ((Fin d → F) × (Fin (n-d) → F)))
    (g : ((Fin d → F) × (Fin (n-d) → F)) → (Fin n → F)),
    IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧ Set.BijOn f U V ∧ Set.InvOn g f U V ∧
    AnalyticOnNhd F f U ∧ AnalyticOnNhd F g V ∧ ∀ y ∈ U, P y := by
  let L := (fderiv F u 0).toLinearMap
  obtain ⟨w,hw⟩ := completeRows L hs
  let i := (LinearEquiv.ofBijective (L.prod w) hw).toContinuousLinearEquiv
  let f := fun y => (u y,w y)
  have ha : AnalyticAt F f 0 := hu.prod (w.toContinuousLinearMap.analyticAt 0)
  have hh : HasStrictFDerivAt f (i : _ →L[F] _) 0 :=
    hu.hasStrictFDerivAt.prodMk w.toContinuousLinearMap.hasStrictFDerivAt
  let e := hh.toOpenPartialHomeomorph f
  have he : (0 : Fin n → F) ∈ e.source := hh.mem_toOpenPartialHomeomorph_source
  have hi : AnalyticAt F e.symm (f 0) := e.analyticAt_symm' (i := i) he ha hh.hasFDerivAt.fderiv
  have hv : ∀ᶠ y in nhds (0 : Fin n → F), AnalyticAt F f y ∧ P y ∧ AnalyticAt F e.symm (f y) :=
    ((isOpen_analyticAt F f).eventually_mem ha).and
      (hP.and (ha.continuousAt.eventually ((isOpen_analyticAt F e.symm).eventually_mem hi)))
  obtain ⟨S,hS,hopen,h0⟩ := mem_nhds_iff.mp hv
  let g := e.restrOpen S hopen
  have hg : (0 : Fin n → F) ∈ g.source := ⟨he,h0⟩
  have hz' : g 0 = 0 := Prod.ext hz (map_zero w)
  refine ⟨w,g.source,g.target,g.symm,g.open_source,hg,g.open_target,?_,
    g.bijOn,g.invOn,?_,?_,?_⟩
  · exact hz' ▸ g.map_source hg
  · exact fun y hy => (hS hy.2).1
  · intro y hy
    have han : AnalyticAt F e.symm (g (g.symm y)) := (hS (g.map_target hy).2).2.2
    rw [g.right_inv hy] at han
    exact han
  · exact fun y hy => (hS hy.2).2.1
end HC30

open Matrix Filter

open scoped Classical in
private theorem hc30p4 : (∀ (F L : Type) [NontriviallyNormedField F] [CompleteSpace F]
      [NontriviallyNormedField L] [NormedAlgebra F L] [FiniteDimensional F L]
      [IsGalois F L] [Fintype (L ≃ₐ[F] L)] (p n m : ℕ),
    let I := Fin (p-1)
    let E := Fin n → F
    let W := Fin (n-(p-1)) → F
    let Mat := Matrix I I L
    ∀ (b : Module.Basis (Fin m) F L) (a : E → I → L)
      (M : (L ≃ₐ[F] L) → E → Mat),
    a 0=0 → AnalyticAt F a 0 →
    Submodule.span L (Set.range (fderiv F a 0))=⊤ →
    (∀ s, AnalyticAt F (fun y i j => M s y i j) 0 ∧ ∀ᶠ y in nhds (0:E),
      (fun i => s (a y i))=(M s y).mulVec (a y)) →
    (∃ dual : Fin m → L, ∀ x j, algebraMap F L (b.repr x j)=
      ∑ s : L ≃ₐ[F] L, s (dual j*x)) ∧
    ∃ (k : I → I × Fin m) (w : E →ₗ[F] W) (C : E → Mat),
      let u := fun y i => b.repr (a y (k i).1) (k i).2
      let f := fun y => (u y,w y)
      Function.Injective k ∧ Function.Surjective (fderiv F u 0) ∧
      AnalyticAt F (fun y i j => C y i j) 0 ∧ IsUnit (C 0) ∧
      ∃ (U : Set E) (V : Set ((I → F) × W)) (g : ((I → F) × W) → E),
        IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧
        Set.BijOn f U V ∧ Set.InvOn g f U V ∧
        AnalyticOnNhd F f U ∧ AnalyticOnNhd F g V ∧
        ∀ y ∈ U, IsUnit (C y) ∧ a y=(C y).mulVec (fun i => algebraMap F L (u y i))) := by
  classical
  intro F L _ _ _ _ _ _ _ p n m I E W Mat b a M hz ha hsp hM
  obtain ⟨d,hd⟩ := HC30.dual b
  refine ⟨⟨d,hd⟩,?_⟩
  let D : E → Matrix (I × Fin m) I L := fun y =>
    Matrix.of fun t j => ∑ s : L ≃ₐ[F] L, s (d t.2) * M s y t.1 j
  have hD (t : I × Fin m) (j : I) : AnalyticAt F (fun y => D y t j) 0 := by
    refine Finset.analyticAt_fun_sum _ (f := fun s y => s (d t.2) * M s y t.1 j) ?_
    intro s _
    exact analyticAt_const.mul (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hM s).1 t.1) j)
  have hrel : ∀ᶠ y in nhds 0, ∀ t : I × Fin m,
      algebraMap F L (b.repr (a y t.1) t.2) = (D y).mulVec (a y) t := by
    filter_upwards [Filter.eventually_all.mpr (fun s => (hM s).2)] with y hy t
    rw [hd]
    simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, show s (a y t.1) = (M s y).mulVec (a y) t.1 from congrFun (hy s) t.1]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hD0 (v : E) (t : I × Fin m) :
      algebraMap F L (b.repr (fderiv F a 0 v t.1) t.2) =
        (D 0).mulVec (fderiv F a 0 v) t := by
    let g := (Algebra.linearMap F L).comp ((b.coord t.2).comp (LinearMap.proj t.1 : (I → L) →ₗ[F] L))
    exact HC30.descendDiff a (fun y => D y t) g ha hz (hD t) (hrel.mono fun _ hy => hy t) v
  obtain ⟨k,hk,hunit⟩ := HC30.rows (D 0) (HC30.reconstruct b (D 0) (fderiv F a 0) hsp hD0)
  let T : E → Mat := fun y => (D y).submatrix k id
  let C : E → Mat := fun y => (T y)⁻¹
  let g : (I → L) →ₗ[F] I → F := LinearMap.pi fun i =>
    (b.coord (k i).2).comp (LinearMap.proj (k i).1)
  let u : E → I → F := fun y i => b.repr (a y (k i).1) (k i).2
  have hu : AnalyticAt F u 0 := (g.toContinuousLinearMap.analyticAt (a 0)).comp ha
  have hu0 : u 0 = 0 := by
    change g (a 0) = 0
    rw [hz,map_zero]
  have hsurj : Function.Surjective (fderiv F u 0) := by
    have he : fderiv F u 0 = g.toContinuousLinearMap.comp (fderiv F a 0) :=
      (g.toContinuousLinearMap.hasFDerivAt.comp 0 ha.differentiableAt.hasFDerivAt).fderiv
    rw [he]
    exact HC30.onto (fderiv F a 0) (g.toContinuousLinearMap.comp (fderiv F a 0)).toLinearMap
      (T 0) hunit hsp (fun y i => hD0 y (k i))
  obtain ⟨hc,he⟩ := HC30.inv T (fun i j => hD (k i) j) hunit
  let P : E → Prop := fun y => IsUnit (C y) ∧ a y=(C y).mulVec (fun i => algebraMap F L (u y i))
  have hP : ∀ᶠ y in nhds 0, P y := by
    filter_upwards [he,hrel] with y hy hr
    have e : (fun i => algebraMap F L (u y i)) = (T y).mulVec (a y) := funext fun i => hr (k i)
    refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr hy,?_⟩
    rw [e, Matrix.mulVec_mulVec, show C y * T y = 1 from
      Matrix.nonsing_inv_mul (T y) ((T y).isUnit_iff_isUnit_det.mp hy), Matrix.one_mulVec]
  obtain ⟨w,hw⟩ := HC30.localSub u P hu hu0 hsurj hP
  exact ⟨k,w,C,hk,hsurj,hc,Matrix.isUnit_nonsing_inv_iff.mpr hunit,hw⟩
end

theorem Conjectures.EdgePublic.HcDiscriminantAndCoefficientDescent : (by
  classical
  exact ((∀ (K : Type) [Field K] (p : ℕ) (v : K → ℝ) (r : Fin p → K)
      (D DH L : K) (group : Bool),
      (∀ a b, a ≠ 0 → b ≠ 0 → v (a*b)=v a+v b) →
      L ≠ 0 → DH ≠ 0 → Function.Injective r → (group=true → ∀ i, r i ≠ 0) →
      let disc := ∏ i, ∏ j ∈ Finset.univ.erase i, (r i-r j)
      let prod := ∏ i, ∏ j ∈ Finset.univ.erase i,
        if group then r i / r j - 1 else r i-r j
      D=L*DH*prod → D ≠ 0 ∧
      v D=v DH+v disc+(v L-if group then ((p-1:ℕ):ℝ)*v (∏ i,r i) else 0)) ∧
    (∀ (L Y : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
      [TopologicalSpace Y] [Zero Y] (d e : Y → L),
      ContinuousAt d 0 → d 0 ≠ 0 → ContinuousAt e 0 → e 0 ≠ 0 →
      ∀ᶠ y in nhds (0:Y), ‖d y‖=‖d 0‖ ∧ ‖e y‖=‖e 0‖) ∧
    (∀ (L : Type) [NontriviallyNormedField L] (p n : ℕ)
      [Fact p.Prime] [CharP L p],
      let I := Fin p
      let M := Matrix I I L
      let coeff := fun X : I → I → L => fun i : Fin (p-1) => (Matrix.of X).charpoly.coeff (p-1-i.val)
      ∀ (A : M) (c : L) (x : I → L) (group : Bool)
        (lift : (Fin n → L) →ₗ[L] M),
      Matrix.charpoly A=(Polynomial.X : Polynomial L)^p-Polynomial.C c →
      LinearIndependent L (fun i : I => (A^i.val).mulVec x) →
      (group=true → IsUnit A) →
      let Z := if group then A else (1:M)
      (∀ B : M, ∃ y, ∃ t : L, B=lift y+t • Z) →
      let dc := fderiv L coeff (fun i j => A i j)
      coeff (fun i j => A i j)=0 ∧ DifferentiableAt L coeff (fun i j => A i j) ∧
      (∀ a : Fin (p-1) → L, ∃ B : M, dc (fun i j => B i j)=a ∧
        ∀ i : I, i.val+1<p → B.mulVec ((A^i.val).mulVec x)=0) ∧
      dc (fun i j => Z i j)=0 ∧ Function.Surjective (fun y => dc (fun i j => lift y i j))) ∧
    (∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
      let M := Matrix (Fin p) (Fin p) R
      let J := fun X : M => Ideal.span (Set.range (fun i : Fin (p-1) =>
        X.charpoly.coeff (p-1-i.val)))
      ∀ (A : M) (P B : Mˣ) (z : R) (u : Rˣ),
      J ((P:M)*A*(↑P⁻¹:M))=J A ∧ J (A+z • (1:M))=J A ∧
      J (-A.transpose)=J A ∧ J ((u:R) • A)=J A ∧
      J ((↑B⁻¹:M).transpose)=J (B:M)) ∧
    ∀ (F L : Type) [NontriviallyNormedField F] [CompleteSpace F]
      [NontriviallyNormedField L] [NormedAlgebra F L] [FiniteDimensional F L]
      [IsGalois F L] [Fintype (L ≃ₐ[F] L)] (p n m : ℕ),
    let I := Fin (p-1)
    let E := Fin n → F
    let W := Fin (n-(p-1)) → F
    let Mat := Matrix I I L
    ∀ (b : Module.Basis (Fin m) F L) (a : E → I → L)
      (M : (L ≃ₐ[F] L) → E → Mat),
    a 0=0 → AnalyticAt F a 0 →
    Submodule.span L (Set.range (fderiv F a 0))=⊤ →
    (∀ s, AnalyticAt F (fun y i j => M s y i j) 0 ∧ ∀ᶠ y in nhds (0:E),
      (fun i => s (a y i))=(M s y).mulVec (a y)) →
    (∃ dual : Fin m → L, ∀ x j, algebraMap F L (b.repr x j)=
      ∑ s : L ≃ₐ[F] L, s (dual j*x)) ∧
    ∃ (k : I → I × Fin m) (w : E →ₗ[F] W) (C : E → Mat),
      let u := fun y i => b.repr (a y (k i).1) (k i).2
      let f := fun y => (u y,w y)
      Function.Injective k ∧ Function.Surjective (fderiv F u 0) ∧
      AnalyticAt F (fun y i j => C y i j) 0 ∧ IsUnit (C 0) ∧
      ∃ (U : Set E) (V : Set ((I → F) × W)) (g : ((I → F) × W) → E),
        IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧
        Set.BijOn f U V ∧ Set.InvOn g f U V ∧
        AnalyticOnNhd F f U ∧ AnalyticOnNhd F g V ∧
        ∀ y ∈ U, IsUnit (C y) ∧ a y=(C y).mulVec (fun i => algebraMap F L (u y i)))) := by
  exact ⟨hc30p0, hc30p1, hc30p2, hc30p3, hc30p4⟩
