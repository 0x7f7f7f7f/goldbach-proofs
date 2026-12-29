import Mathlib

namespace SN
open MvPolynomial Finset
noncomputable section
variable {k K J : Type} [Field k] [Field K] [Algebra k K]

lemma least_relation (β : J → K) (P : MvPolynomial J k) (hp : P ≠ 0) (hz : aeval β P = 0)
    (R : MvPolynomial J k → Prop) (hr : R P) :
    ∃ Q : MvPolynomial J k, Q ≠ 0 ∧ aeval β Q = 0 ∧ R Q ∧
      ∀ U : MvPolynomial J k, U ≠ 0 → aeval β U = 0 → R U → Q.totalDegree ≤ U.totalDegree := by
  classical
  have hm : ∃ n : ℕ, ∃ Q : MvPolynomial J k,
      Q ≠ 0 ∧ aeval β Q = 0 ∧ R Q ∧ Q.totalDegree = n := ⟨_,P,hp,hz,hr,rfl⟩
  obtain ⟨Q,hq,hQ,hR,he⟩ := Nat.find_spec hm
  exact ⟨Q,hq,hQ,hR,fun U hu hU hru => he.le.trans (Nat.find_min' hm ⟨U,hu,hU,hru,rfl⟩)⟩

lemma unit_zero_degree (Q : MvPolynomial J k) (hq : Q ≠ 0) (he : Q.totalDegree = 0) :
    IsUnit Q := by
  obtain ⟨c,rfl⟩ : ∃ c : k, Q = C c := ⟨_,totalDegree_eq_zero_iff_eq_C.mp he⟩
  have hc : c ≠ 0 := by intro e; rw [e,map_zero] at hq; exact hq rfl
  exact (isUnit_iff_ne_zero.mpr hc).map C

lemma least_irred (β : J → K) (P : MvPolynomial J k) (hp : P ≠ 0) (hz : aeval β P = 0)
    (hm : ∀ Q : MvPolynomial J k, Q ≠ 0 → aeval β Q = 0 → P.totalDegree ≤ Q.totalDegree) :
    0 < P.totalDegree ∧ Irreducible P := by
  have hn : ¬ IsUnit P := fun hu => (hu.map (aeval β)).ne_zero hz
  refine ⟨Nat.pos_of_ne_zero (fun e => hn (unit_zero_degree _ hp e)),hn,?_⟩
  intro A B e
  have hA : A ≠ 0 := by intro ha; rw [e,ha,zero_mul] at hp; exact hp rfl
  have hB : B ≠ 0 := by intro hb; rw [e,hb,mul_zero] at hp; exact hp rfl
  have he : P.totalDegree = A.totalDegree + B.totalDegree := by
    rw [e,totalDegree_mul_of_isDomain hA hB]
  rw [e,map_mul,mul_eq_zero] at hz
  rcases hz with ha|hb
  · have hv := hm A hA ha
    exact Or.inr (unit_zero_degree _ hB (by omega))
  · have hv := hm B hB hb
    exact Or.inl (unit_zero_degree _ hA (by omega))

lemma smallest (β : J → K) (h : ¬ AlgebraicIndependent k β) :
    ∃ P : MvPolynomial J k, P ≠ 0 ∧ aeval β P = 0 ∧
      (∀ Q : MvPolynomial J k, Q ≠ 0 → aeval β Q = 0 → P.totalDegree ≤ Q.totalDegree) ∧
      0 < P.totalDegree ∧ Irreducible P := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨Q,hz,hq⟩ := h
  obtain ⟨P,hp,hP,_,hm⟩ := least_relation β Q hq hz (fun _ => True) trivial
  have hr := fun U hu hU => hm U hu hU trivial
  exact ⟨P,hp,hP,hr,least_irred β P hp hP hr⟩

end
end SN

namespace SN
open MvPolynomial Finset
noncomputable section
variable {k K J : Type} [Field k] [Field K] [Algebra k K] [Fintype J] [DecidableEq J]

lemma derive (D : Derivation k K K) (β : J → K) (P : MvPolynomial J k) :
    D (aeval β P) = ∑ j, D (β j) * aeval β (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq,mul_add,sum_add_distrib]
  | mul_X p j hp =>
    have he : (∑ i, D (β i) * (aeval β p * aeval β (pderiv i (X j : MvPolynomial J k)))) =
        D (β j) * aeval β p := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [pderiv_X_of_ne (Ne.symm hb),map_zero,mul_zero,mul_zero]
      · simp
    simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,hp,map_add,
      mul_add,sum_add_distrib,he]
    rw [Finset.mul_sum]
    rw [mul_comm (aeval β p) (D (β j))]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

variable {I : Type} [Fintype I] [DecidableEq I]
def point (u : I → J → K) (c : I → K) (j : J) := ∑ i, c i * u i j

omit [Fintype J] [DecidableEq J] in
lemma derivatives (u v : I → J → K) (c : I → K) (D E : I → Derivation k K K)
    (hd : ∀ i j, D i (c j) = (if i = j then 1 else 0) ∧ E i (c j) = 0)
    (he : ∀ i j s, D i (u j s) = 0 ∧ E i (u j s) = (if i = j then v j s else 0))
    (i : I) (j : J) : D i (point u c j) = u i j ∧ E i (point u c j) = c i * v i j := by
  constructor
  · simp [point,Derivation.leibniz,fun t => (hd i t).1,fun t => (he i t j).1]
  · simp [point,Derivation.leibniz,fun t => (hd i t).2,fun t => (he i t j).2]

def dot (v w : J → K) := ∑ j, v j * w j

lemma tangent_span (u v : I → J → K) (c : I → K) (h : J → K) (D E : I → Derivation k K K)
    (hc : ∀ i, c i ≠ 0) (hs : ∀ x : J → K, ((∀ i, dot (u i) x = 0 ∧ dot (v i) x = 0) ↔
      ∃ t : K, x = t • h))
    (hd : ∀ i j, D i (c j) = (if i = j then 1 else 0) ∧ E i (c j) = 0)
    (he : ∀ i j s, D i (u j s) = 0 ∧ E i (u j s) = (if i = j then v j s else 0))
    (Q : MvPolynomial J k) (hz : aeval (point u c) Q = 0) :
    ∃ t : K, ∀ j, aeval (point u c) (pderiv j Q) = t * h j := by
  let g (j : J) := aeval (point u c) (pderiv j Q)
  have hm : ∀ i, dot (u i) g = 0 ∧ dot (v i) g = 0 := by
    intro i
    have hD := derive (D i) (point u c) Q
    have hE := derive (E i) (point u c) Q
    rw [hz,map_zero] at hD hE
    have eq := derivatives u v c D E hd he i
    simp_rw [fun j => (eq j).1] at hD
    simp_rw [fun j => (eq j).2,mul_assoc,← Finset.mul_sum] at hE
    exact ⟨hD.symm,(mul_eq_zero.mp hE.symm).resolve_left (hc i)⟩
  obtain ⟨t,ht⟩ := (hs g).mp hm
  exact ⟨t,fun j => congrFun ht j⟩

lemma point_not_zero [Nontrivial J] (u v : I → J → K) (c : I → K) (h : J → K)
    (D E : I → Derivation k K K) (s : J) (hₛ : h s ≠ 0)
    (hs : ∀ x : J → K, ((∀ i, dot (u i) x = 0 ∧ dot (v i) x = 0) ↔
      ∃ t : K, x = t • h))
    (hd : ∀ i j, D i (c j) = (if i = j then 1 else 0) ∧ E i (c j) = 0)
    (he : ∀ i j j', D i (u j j') = 0 ∧ E i (u j j') = (if i = j then v j j' else 0)) :
    point u c ≠ 0 := by
  intro hn
  have hu (i : I) (j : J) : u i j = 0 := by
    rw [← (derivatives u v c D E hd he i j).1,hn,Pi.zero_apply,map_zero]
  have hv (i : I) (j : J) : v i j = 0 := by
    have hh := (he i i j).2
    rw [hu,map_zero,ite_eq_left rfl] at hh
    exact hh.symm
  obtain ⟨j,hj⟩ := exists_ne s
  obtain ⟨t,ht⟩ := (hs (Pi.single j 1)).mp (by simp [dot,hu,hv])
  have hx : t * h s = 0 := by simpa [Ne.symm hj] using (congrFun ht s).symm
  rw [(mul_eq_zero.mp hx).resolve_right hₛ,zero_smul] at ht
  have e := congrFun ht j
  simp at e

omit [DecidableEq J] [DecidableEq I] in
lemma point_dot (u v : I → J → K) (c : I → K) (h : J → K)
    (hs : ∀ x : J → K, ((∀ i, dot (u i) x = 0 ∧ dot (v i) x = 0) ↔
      ∃ t : K, x = t • h)) : dot (point u c) h = 0 := by
  have ht := (hs h).mpr ⟨1,(one_smul _ _).symm⟩
  simp only [dot,point,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  exact sum_eq_zero fun i _ => by rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ (ht i).1

end
end SN

namespace SN
open MvPolynomial Finset
noncomputable section
variable {k K J : Type} [Field k] [Field K] [Algebra k K]

lemma scaled {I : Type} [Fintype I] (u : I → J → K) (c : I → K)
    (hs : ∀ z : k, (z ≠ 0 → ∃ T : K ≃ₐ[k] K, ∀ i,
      T (c i) = algebraMap k K z * c i ∧ ∀ j, T (u i j) = u i j))
    (P : MvPolynomial J k) (hz : aeval (point u c) P = 0) :
    ∀ t : k, t ≠ 0 → aeval (t • point u c) P = 0 := by
  intro t ht
  obtain ⟨T,hT⟩ := hs t ht
  have e : aeval (R := k) (t • point u c) = T.toAlgHom.comp (aeval (R := k) (point u c)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [aeval_X,Pi.smul_apply]
    simp only [aeval_X,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,Algebra.smul_def,
      point,map_sum,map_mul,fun i => (hT i).1,fun i => (hT i).2,mul_assoc,Finset.mul_sum]
  rw [e,AlgHom.comp_apply,hz,map_zero]

lemma scaled_homogeneous [Infinite k] (β : J → K) (P : MvPolynomial J k)
    (hs : ∀ t : k, t ≠ 0 → aeval (t • β) P = 0)
    (hm : ∀ Q : MvPolynomial J k, Q ≠ 0 → aeval β Q = 0 → P.totalDegree ≤ Q.totalDegree) :
    P.IsHomogeneous P.totalDegree := by
  let f (i : ℕ) := aeval β (homogeneousComponent i P)
  let q : Polynomial K := ∑ i ∈ range (P.totalDegree+1), Polynomial.C (f i) * Polynomial.X^i
  have he (t : k) : Polynomial.eval (algebraMap k K t) q = aeval (t • β) P := by
    conv => rhs; rw [← sum_homogeneousComponent P]
    rw [map_sum]
    unfold q
    rw [Polynomial.eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [(homogeneousComponent_isHomogeneous i P).aeval_smul]
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      Algebra.smul_def,map_pow,mul_comm]
  have hq : Polynomial.X * q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (algebraMap k K).injective).mono ?_
    rintro _ ⟨t,rfl⟩
    change Polynomial.eval _ _ = Polynomial.eval _ _
    rw [Polynomial.eval_mul,Polynomial.eval_X,he,Polynomial.eval_zero]
    by_cases ht : t = 0
    · rw [ht,map_zero,zero_mul]
    · rw [hs t ht,mul_zero]
  have hq' := (mul_eq_zero.mp hq).resolve_left Polynomial.X_ne_zero
  have hc (i : ℕ) (hi : i ∈ range (P.totalDegree+1)) : f i = 0 := by
    have ha := congrArg (fun p : Polynomial K => p.coeff i) hq'
    simpa [q,Polynomial.coeff_sum,Polynomial.coeff_C_mul_X_pow,hi] using ha
  have hh : homogeneousComponent P.totalDegree P = P := by
    conv => rhs; rw [← sum_homogeneousComponent P]
    rw [Finset.sum_eq_single P.totalDegree]
    · intro i hi hn
      by_contra hv
      have hd := hm _ hv (hc i hi)
      rw [(homogeneousComponent_isHomogeneous i P).totalDegree hv] at hd
      rw [mem_range] at hi
      omega
    · simp
  have hu := homogeneousComponent_isHomogeneous P.totalDegree P
  rw [hh] at hu
  exact hu

lemma support_eq [Fintype J] (P : MvPolynomial J k) (hf : P.IsHomogeneous P.totalDegree)
    (s : J →₀ ℕ) (hs : s ∈ P.support) : (∑ i, s i) = P.totalDegree := by
  rw [hf.degree_eq_sum_deg_support hs]
  exact (Finset.sum_subset (Finset.subset_univ s.support) (fun i _ hi =>
    Finsupp.notMem_support_iff.mp hi)).symm

end
end SN

namespace SN
section
open Polynomial

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S]

lemma reduce_relation (ψ : R[X] →+* S) (t : R[X]) (ht : t ≠ 0)
    (htp : 0 < t.natDegree) (htz : ψ t = 0)
    (hm : ∀ f : R[X], f ≠ 0 → ψ f = 0 → t.natDegree ≤ f.natDegree)
    (q : R[X]) (hq : ψ q = 0) : ∃ c : R, c ≠ 0 ∧ t ∣ C c * q := by
  by_cases hq0 : q = 0
  · exact ⟨1,one_ne_zero,by rw [hq0,mul_zero]; exact dvd_zero _⟩
  have hle := hm q hq0 hq
  have hrel : ψ (t.cancelLeads q) = 0 := by
    simp only [cancelLeads,map_sub,map_mul,hq,htz,mul_zero,sub_zero]
  obtain ⟨c,hc,hdiv⟩ := reduce_relation ψ t ht htp htz hm (t.cancelLeads q) hrel
  refine ⟨c*t.leadingCoeff,mul_ne_zero hc (leadingCoeff_ne_zero.mpr ht),?_⟩
  rw [cancelLeads,Nat.sub_eq_zero_of_le hle,pow_zero,mul_one,mul_sub] at hdiv
  rw [map_mul,mul_assoc]
  have hd := dvd_add hdiv
    (dvd_mul_of_dvd_right (dvd_mul_left t (C q.leadingCoeff * X^(q.natDegree-t.natDegree))) (C c))
  rw [sub_add_cancel] at hd
  exact hd
termination_by q.natDegree
decreasing_by
  exact natDegree_cancelLeads_lt_of_natDegree_le_natDegree hle (htp.trans_le hle)

lemma univariate (ψ : R[X] →+* S) (hC : ∀ c, ψ (C c) = 0 → c = 0)
    (p : R[X]) (hp : Prime p) (hpz : ψ p = 0)
    (q : R[X]) (hqz : ψ q = 0) : p ∣ q := by
  classical
  let rel := fun n : ℕ => ∃ f : R[X], f ≠ 0 ∧ ψ f = 0 ∧ f.natDegree = n
  have hex : ∃ n, rel n := ⟨p.natDegree,p,hp.ne_zero,hpz,rfl⟩
  obtain ⟨t,ht,htz,hdeg⟩ := Nat.find_spec hex
  have hm (f : R[X]) (hf : f ≠ 0) (hz : ψ f = 0) : t.natDegree ≤ f.natDegree :=
    hdeg.le.trans (Nat.find_min' hex ⟨f,hf,hz,rfl⟩)
  have htp : 0 < t.natDegree := by
    by_contra! hn
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
    rw [he] at htz
    exact ht (he.trans (by rw [hC _ htz,map_zero]))
  have red := reduce_relation ψ t ht htp htz hm
  have hpt : p ∣ t := by
    obtain ⟨c,hc,y,hy⟩ := red p hpz
    rcases hp.dvd_or_dvd (a:=t) (b:=y) (by rw [← hy]; exact dvd_mul_left _ _) with h|⟨w,rfl⟩
    · exact h
    · have he : C c = t*w := mul_right_cancel₀ hp.ne_zero (hy.trans (by ring))
      exact False.elim (hc (hC _ (by rw [he,map_mul,htz,zero_mul])))
  obtain ⟨c,hc,hd⟩ := red q hqz
  rcases hp.dvd_or_dvd (hpt.trans hd) with ⟨w,hw⟩|h
  · exact False.elim (hc (hC _ (by rw [hw,map_mul,hpz,zero_mul])))
  · exact h

end
end SN

namespace SN

lemma principal {k K J : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [Fintype J] [DecidableEq J] (β : J → K) (P : MvPolynomial J k)
    (hp : Irreducible P) (hz : MvPolynomial.aeval β P = 0) (s : J)
    (hs : ∀ Q : MvPolynomial J k, Q ≠ 0 → MvPolynomial.aeval β Q = 0 → s ∈ Q.vars) :
    ∀ Q : MvPolynomial J k, MvPolynomial.aeval β Q = 0 ↔ P ∣ Q := by
  let e := (MvPolynomial.optionEquivLeft k {j : J // j ≠ s}).symm.trans
    (MvPolynomial.renameEquiv k (Equiv.optionSubtypeNe s))
  let ψ := ((MvPolynomial.aeval β).comp e.toAlgHom).toRingHom
  have hren (c : MvPolynomial {j : J // j ≠ s} k) :
      e (Polynomial.C c) = MvPolynomial.rename (fun j => j.val) c := by
    induction c using MvPolynomial.induction_on with
    | C r => simp [e,MvPolynomial.optionEquivLeft_symm_C_C]
    | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]
    | mul_X f j hf =>
      rw [map_mul,map_mul,hf,map_mul]
      simp [e,MvPolynomial.optionEquivLeft_symm_C_X]
  have hC : ∀ c, ψ (Polynomial.C c) = 0 → c = 0 := by
    intro c hc
    by_contra h
    have hn : e (Polynomial.C c) ≠ 0 := by
      intro he
      apply h
      apply Polynomial.C_injective
      apply e.injective
      rw [he,map_zero,map_zero]
    have hmem := hs (e (Polynomial.C c)) hn hc
    rw [hren] at hmem
    obtain ⟨j,_,hj⟩ := MvPolynomial.mem_vars_rename _ _ hmem
    exact j.property hj
  have hpr : Prime (e.symm P) := (MulEquiv.prime_iff e.symm).mpr hp.prime
  have hψ (f : MvPolynomial J k) : ψ (e.symm f) = MvPolynomial.aeval β f := by
    change MvPolynomial.aeval β (e (e.symm f)) = _
    rw [e.apply_symm_apply]
  intro Q
  constructor
  · intro hQ
    obtain ⟨f,hf⟩ := univariate ψ hC (e.symm P) hpr ((hψ P).trans hz)
      (e.symm Q) ((hψ Q).trans hQ)
    refine ⟨e f,?_⟩
    simpa only [map_mul,e.apply_symm_apply] using congrArg e hf
  · rintro ⟨f,rfl⟩
    rw [map_mul,hz,zero_mul]

end SN

namespace SN
open MvPolynomial
variable {k K J : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  [Fintype J] [DecidableEq J]

set_option maxHeartbeats 750000 in
lemma grad (β : J → K) (P : MvPolynomial J k) (hp : P ≠ 0)
    (hz : MvPolynomial.aeval β P = 0)
    (hm : ∀ Q : MvPolynomial J k, Q ≠ 0 → MvPolynomial.aeval β Q = 0 →
      Q.vars ⊆ P.vars → P.totalDegree ≤ Q.totalDegree) :
    ∃ i, MvPolynomial.aeval β (MvPolynomial.pderiv i P) ≠ 0 := by
  classical
  have pos : 0 < P.totalDegree := by
    by_contra! h
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have h0 : P.coeff 0 = 0 := by
      rw [he,aeval_C] at hz
      exact (algebraMap k K).injective (hz.trans (map_zero _).symm)
    exact hp (he.trans (by rw [h0,map_zero]))
  have lower (Q : MvPolynomial J k) (hQ : aeval β Q = 0)
      (hs : ∀ d ∈ Q.support, ∃ e ∈ P.support, d.support ⊆ e.support ∧
        Finsupp.degree d < P.totalDegree) : Q = 0 := by
    by_contra hq
    have hv : Q.vars ⊆ P.vars := by
      intro i hi
      obtain ⟨d,hd,hdi⟩ := (mem_vars_iff_mem_support _).mp hi
      obtain ⟨e,he,hsub,_⟩ := hs d hd
      exact (mem_vars_iff_mem_support _).mpr ⟨e,he,hsub hdi⟩
    have ht : Q.totalDegree ≤ P.totalDegree - 1 := by
      refine Finset.sup_le fun d hd => ?_
      obtain ⟨_,_,_,hlt⟩ := hs d hd
      exact Nat.le_sub_one_of_lt hlt
    have := hm Q hq hQ hv
    omega
  by_contra! h
  have dz (i : J) : pderiv i P = 0 := by
    apply lower _ (h i)
    intro d hd
    have he : d + Finsupp.single i 1 ∈ P.support := by
      rw [mem_support_iff,coeff_pderiv] at hd
      exact mem_support_iff.mpr (left_ne_zero_of_mul hd)
    refine ⟨_,he, ?_, ?_⟩
    · intro j hj
      rw [Finsupp.mem_support_iff] at hj ⊢
      rw [Finsupp.add_apply]
      omega
    · have hle : Finsupp.degree (d + Finsupp.single i 1) ≤ P.totalDegree := le_totalDegree he
      rw [map_add,Finsupp.degree_single] at hle
      exact hle
  obtain ⟨p,cp⟩ := CharP.exists k
  have dvdexp (d : J →₀ ℕ) (hd : d ∈ P.support) (i : J) : p ∣ d i := by
    by_cases hi : d i = 0
    · rw [hi]; exact dvd_zero _
    have hi' : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    let m := d - Finsupp.single i 1
    have eq : m + Finsupp.single i 1 = d := tsub_add_cancel_of_le hi'
    have hd' : m i + 1 = d i := by simpa using DFunLike.congr_fun eq i
    have hv := coeff_pderiv (i := i) P m
    rw [dz,show (0 : MvPolynomial J k).coeff m = 0 by rfl,eq,← Nat.cast_one (R := k),← Nat.cast_add,hd'] at hv
    exact (CharP.cast_eq_zero_iff k p _).mp
      ((mul_eq_zero.mp hv.symm).resolve_left (mem_support_iff.mp hd))
  rcases CharP.char_is_prime_or_zero k p with hpr | hzero
  · let : Fact p.Prime := ⟨hpr⟩
    choose c hc using fun d : J →₀ ℕ => IsAlgClosed.exists_pow_nat_eq (P.coeff d) hpr.pos
    let div : (J →₀ ℕ) → (J →₀ ℕ) := fun d => Finsupp.mapRange (· / p) (Nat.zero_div p) d
    have ed (d : J →₀ ℕ) (hd : d ∈ P.support) : p • div d = d := by
      ext i
      rw [Finsupp.smul_apply,smul_eq_mul]
      exact Nat.mul_div_cancel' (dvdexp d hd i)
    let Q := ∑ d ∈ P.support, monomial (div d) (c d)
    have qe : Q ^ p = P := by
      dsimp [Q]
      rw [sum_pow_char]
      refine (Finset.sum_congr rfl (g := fun d => monomial d (P.coeff d)) ?_).trans
        (support_sum_monomial_coeff P)
      intro d hd
      rw [monomial_pow,ed d hd,hc]
    have q0 : aeval β Q = 0 := by
      rw [← qe,map_pow] at hz
      exact eq_zero_of_pow_eq_zero hz
    have hq : Q = 0 := by
      apply lower Q q0
      intro d hd
      obtain ⟨e,he,he'⟩ := Finset.mem_biUnion.mp (support_sum hd)
      have hde : div e = d := by
        rw [mem_support_iff,coeff_monomial] at he'
        exact by_contra fun hne => he' (ite_eq_right hne)
      have eq := ed e he
      rw [hde] at eq
      refine ⟨e,he, ?_, ?_⟩
      · intro i hi
        rw [← eq, Finsupp.mem_support_iff,Finsupp.smul_apply,smul_eq_mul]
        exact mul_ne_zero hpr.ne_zero (Finsupp.mem_support_iff.mp hi)
      · have hle : Finsupp.degree e ≤ P.totalDegree := le_totalDegree he
        rw [← eq,map_nsmul,smul_eq_mul] at hle
        have hm' := (Nat.mul_le_mul_right (Finsupp.degree d) hpr.two_le).trans hle
        omega
    exact hp (by rw [← qe,hq,zero_pow hpr.ne_zero])
  · have hle : P.totalDegree ≤ 0 := by
      refine Finset.sup_le fun d hd => ?_
      have eq : d = 0 := by
        ext i
        have hi := dvdexp d hd i
        rw [hzero,zero_dvd_iff] at hi
        exact hi
      change Finsupp.degree d ≤ 0
      rw [eq,map_zero]
    omega

end SN


theorem Conjectures.LanglandsBridges.SecantHypersurfaceJetNormal : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
      (r : ℕ), 0 < r →
      let I := Fin r
      let J := Fin (2*r+1)
      let dot := fun (x y : J → K) => ∑ j, x j * y j
      ∀ (u v : I → J → K) (h : J → K) (c : I → K)
        (D E : I → Derivation k K K),
        (∀ z : J → K, ¬ AlgebraicIndependent k z) →
        (∀ i, c i ≠ 0) → h ≠ 0 →
        (∀ x : J → K, ((∀ i, dot (u i) x = 0 ∧ dot (v i) x = 0) ↔
          ∃ t : K, x = t • h)) →
        (∀ i j, D i (c j) = (if i = j then 1 else 0) ∧ E i (c j) = 0) →
        (∀ i j s, D i (u j s) = 0 ∧
          E i (u j s) = (if i = j then v j s else 0)) →
        (∀ z : k, (z ≠ 0 → ∃ T : K ≃ₐ[k] K, ∀ i,
          T (c i) = algebraMap k K z * c i ∧ ∀ j, T (u i j) = u i j)) →
        let β := fun j => ∑ i, c i * u i j
        β ≠ 0 ∧ dot β h = 0 ∧
        ∃ (P : MvPolynomial J k) (d : ℕ) (a : K), 0 < d ∧ a ≠ 0 ∧
          Irreducible P ∧ (∀ s ∈ P.support, (∑ i, s i) = d) ∧
          (∀ Q : MvPolynomial J k, (MvPolynomial.aeval β Q = 0 ↔ P ∣ Q)) ∧
          (∀ i, MvPolynomial.aeval β (MvPolynomial.pderiv i P) = a * h i) ∧
          ∀ w : J → K, (dot w h ≠ 0 →
            (∑ i, MvPolynomial.aeval β (MvPolynomial.pderiv i P) * (-w i)) ≠ 0)) := by
  classical
  intro k K _ _ _ _ r hr I J dot u v h c D E hh hc hn hs hd he ht β
  have : Nontrivial J := by
    change Nontrivial (Fin (2*r+1))
    exact Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨s,hₛ⟩ := Function.ne_iff.mp hn
  refine ⟨SN.point_not_zero u v c h D E s hₛ hs hd he,SN.point_dot u v c h hs,?_⟩
  have line (P : MvPolynomial J k) (hp : P ≠ 0) (hz : MvPolynomial.aeval β P = 0)
      (hm : ∀ Q : MvPolynomial J k, Q ≠ 0 → MvPolynomial.aeval β Q = 0 →
        Q.vars ⊆ P.vars → P.totalDegree ≤ Q.totalDegree) :
      ∃ a : K, a ≠ 0 ∧ ∀ i, MvPolynomial.aeval β (MvPolynomial.pderiv i P) = a * h i := by
    obtain ⟨a,ha⟩ := SN.tangent_span u v c h D E hc hs hd he P hz
    refine ⟨a,?_,ha⟩
    obtain ⟨i,hi⟩ := SN.grad β P hp hz hm
    intro hzero
    apply hi
    exact (ha i).trans (by rw [hzero,zero_mul])
  have key (Q : MvPolynomial J k) (hq : Q ≠ 0) (hz : MvPolynomial.aeval β Q = 0) :
      s ∈ Q.vars := by
    by_contra hmiss
    obtain ⟨U,hu,hU,hms,hm⟩ := SN.least_relation β Q hq hz (fun T => s ∉ T.vars) hmiss
    obtain ⟨a,ha,heq⟩ := line U hu hU (fun T ht hT hl => hm T ht hT (fun e => hms (hl e)))
    have e := heq s
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hms,map_zero] at e
    exact (mul_ne_zero ha hₛ) e.symm
  obtain ⟨P,hp,hz,hm,hp₀,hi⟩ := SN.smallest β (hh β)
  obtain ⟨a,ha,heq⟩ := line P hp hz (fun Q hq hQ _ => hm Q hq hQ)
  have hom := SN.scaled_homogeneous β P (SN.scaled u c ht P hz) hm
  refine ⟨P,P.totalDegree,a,hp₀,ha,hi,SN.support_eq P hom,
    SN.principal β P hi hz s key,heq,?_⟩
  intro w hw
  have e : (∑ i, MvPolynomial.aeval β (MvPolynomial.pderiv i P) * (-w i)) = -a * dot w h := by
    unfold dot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [heq];ring
  rw [e]
  exact mul_ne_zero (neg_ne_zero.mpr ha) hw
