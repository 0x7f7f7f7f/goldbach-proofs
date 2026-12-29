import Mathlib
import Conjectures.LanglandsBridges.SymmetricConeConormal

section
namespace Cut62

noncomputable def monoCone (B : Type) [CommRing B] : Ideal (MvPolynomial (Fin 6) B) :=
  let X : Fin 6 → MvPolynomial (Fin 6) B := MvPolynomial.X
  let a := X 0
  let b := X 1
  let c := X 2
  let u := X 3
  let v := X 4
  let w := X 5
  Ideal.span {b * c - w ^ 2, a * c - v ^ 2, a * b - u ^ 2,
              v * w - c * u, u * w - b * v, u * v - a * w}

noncomputable def monoDet (B : Type) [CommRing B] : MvPolynomial (Fin 6) B :=
  let X : Fin 6 → MvPolynomial (Fin 6) B := MvPolynomial.X
  let a := X 0
  let b := X 1
  let c := X 2
  let u := X 3
  let v := X 4
  let w := X 5
  a * b * c + 2 * u * v * w - a * w ^ 2 - b * v ^ 2 - c * u ^ 2

section
variable {P A : Type} [CommRing P] [CommRing A] [Algebra P A] [Module.Flat P A]

/-- Flatness preserves the intersection of a submodule of pairs with the first axis. -/
private theorem flat_pair (L : Submodule P (P × P)) (K : Ideal P)
    (hK : ∀ p, (p, 0) ∈ L → p ∈ K) (f : A)
    (hf : (f, 0) ∈ Submodule.span A (Set.range (fun z : L =>
        (algebraMap P A z.val.1, algebraMap P A z.val.2)))) :
    f ∈ K.map (algebraMap P A) := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  let z (i : c.support) : P × P := i.val.val
  have he : ∑ i : c.support, c i.val • (algebraMap P A (z i).1,
      algebraMap P A (z i).2) = (f, 0) := by
    exact (Finset.sum_attach c.support (fun t : L =>
      c t • (algebraMap P A t.val.1, algebraMap P A t.val.2))).trans hc
  have hrel : ∑ i : c.support, (z i).2 • c i.val = 0 := by
    simp only [Algebra.smul_def]
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_comm] using congrArg Prod.snd he
  obtain ⟨m, a, y, ha, hy⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun i : c.support => (z i).2) (x := fun i : c.support => c i.val) hrel
  have hj (j : Fin m) : ∑ i, a i j * (z i).1 ∈ K := by
    apply hK
    have hmem := L.sum_mem (t := Finset.univ)
      (f := fun i => a i j • z i) (fun i _ => L.smul_mem (a i j) i.val.property)
    convert hmem using 1
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
    · simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_comm] using (hy j).symm
  have hf' := congrArg Prod.fst he
  simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] at hf'
  rw [← hf']
  simp_rw [ha, Finset.sum_mul, Algebra.smul_def]
  rw [Finset.sum_comm]
  apply Ideal.sum_mem
  intro j _
  have ht := (K.map (algebraMap P A)).mul_mem_left (y j)
    (Ideal.mem_map_of_mem (algebraMap P A) (hj j))
  rw [map_sum, Finset.mul_sum] at ht
  convert ht using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  ac_rfl

/-- Work with the graph of the derivation on J modulo I. Since J ≤ I, the graph
is linear and its intersection with the first axis cuts out one derivative condition. -/
private theorem flat_deriv (I J K : Ideal P) (hle : J ≤ I)
    (δ : P →+ P) (hδ : ∀ p q, δ (p*q) = δ p*q + p*δ q)
    (hK : ∀ p, p ∈ J → δ p ∈ I → p ∈ K)
    (D : A → A) (hadd : ∀ x y, D (x+y) = D x + D y)
    (hmul : ∀ x y, D (x*y) = x * D y + D x * y)
    (hu : ∀ x, D (algebraMap P A x) = algebraMap P A (δ x))
    (f : A) (hf : f ∈ J.map (algebraMap P A))
    (hdf : D f ∈ I.map (algebraMap P A)) : f ∈ K.map (algebraMap P A) := by
  let L : Submodule P (P × P) := {
    carrier := {z | z.1 ∈ J ∧ z.2 - δ z.1 ∈ I}
    zero_mem' := by simp, add_mem' := by
      intro r s hr hs
      refine ⟨J.add_mem hr.1 hs.1, ?_⟩
      change (r.2 + s.2) - δ (r.1 + s.1) ∈ I
      rw [map_add, add_sub_add_comm]
      exact I.add_mem hr.2 hs.2
    smul_mem' := by
      intro a z hz
      refine ⟨J.mul_mem_left a hz.1, ?_⟩
      change a * z.2 - δ (a * z.1) ∈ I
      rw [hδ, add_comm, ← sub_sub, ← mul_sub]
      exact I.sub_mem (I.mul_mem_left _ hz.2) (I.mul_mem_left _ (hle hz.1)) }
  let M := Submodule.span A (Set.range (fun z : L =>
    (algebraMap P A z.val.1, algebraMap P A z.val.2)))
  have hz (x : A) (hx : x ∈ I.map (algebraMap P A)) : ((0:A), x) ∈ M := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      have hp' : ((0:P),p) ∈ L := ⟨J.zero_mem, by simpa using hp⟩
      exact Submodule.subset_span ⟨⟨(0,p), hp'⟩, by simp⟩
    | zero => exact M.zero_mem
    | add x y _ _ hx hy => simpa using M.add_mem hx hy
    | smul a x _ hx => simpa using M.smul_mem a hx
  have hpair : (f, D f) ∈ M := by
    clear hdf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      rw [hu]
      exact Submodule.subset_span ⟨⟨(p,δ p), hp, by simp⟩, rfl⟩
    | zero =>
      have h0 : D 0 = 0 := by simpa using hu 0
      rw [h0]
      exact M.zero_mem
    | add x y _ _ hx hy =>
      rw [hadd]
      exact M.add_mem hx hy
    | smul a x hx ih =>
      rw [smul_eq_mul, hmul]
      simpa using M.add_mem (M.smul_mem a ih)
        (M.smul_mem (D a) (hz x (Ideal.map_mono hle hx)))
  apply flat_pair L K _ f
  · simpa using M.sub_mem hpair (hz _ hdf)
  · intro p hp
    exact hK p hp.1 (by simpa using hp.2)

end

theorem etCone {B A : Type} [CommRing B] [CommRing A] (h2 : IsUnit (2:B))
    (u : MvPolynomial (Fin 6) B →+* A) (hu : u.Etale) (f : A)
    (hf : f ∈ (monoCone B).map u)
    (hd : ∀ i : Fin 6, ∃ D : A → A, (∀ x y, D (x+y)=D x + D y) ∧
      (∀ x y, D (x*y)=x*D y + D x*y) ∧
      (∀ x, D (u x)=u (MvPolynomial.pderiv i x)) ∧ D f ∈ (monoCone B).map u) :
    ∃ c : A, f - c*u (monoDet B) ∈ (monoCone B).map u ^ 2 := by
  let P := MvPolynomial (Fin 6) B
  let _ := u.toAlgebra
  have : Algebra.Etale P A := hu
  have : Module.Flat P A := inferInstance
  let I : Ideal P := monoCone B
  let J (s : Finset (Fin 6)) : Ideal P := {
    carrier := {p | p ∈ I ∧ ∀ i ∈ s, MvPolynomial.pderiv i p ∈ I}
    zero_mem' := by simp, add_mem' := by
      intro p q hp hq
      refine ⟨I.add_mem hp.1 hq.1, fun i hi => ?_⟩
      rw [map_add]
      exact I.add_mem (hp.2 i hi) (hq.2 i hi)
    smul_mem' := by
      intro a p hp
      refine ⟨I.mul_mem_left a hp.1, fun i hi => ?_⟩
      rw [smul_eq_mul, MvPolynomial.pderiv_mul]
      exact I.add_mem (I.mul_mem_left _ hp.1) (I.mul_mem_left _ (hp.2 i hi)) }
  have hs (s : Finset (Fin 6)) : f ∈ (J s).map u := by
    induction s using Finset.induction_on with
    | empty =>
      exact Ideal.map_mono (I := I) (J := J ∅)
        (fun p hp => ⟨hp, by simp⟩) hf
    | @insert i s _ ih =>
      obtain ⟨D,hadd,hmul,hu',hdf⟩ := hd i
      refine flat_deriv I (J s) (J (insert i s)) (fun _ hp => hp.1)
        (MvPolynomial.pderiv i).toLinearMap.toAddMonoidHom
        (fun _ _ => MvPolynomial.pderiv_mul) ?_ D hadd hmul hu' f ih hdf
      intro p hp hi
      refine ⟨hp.1, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact hp.2 j hj
  have hJ : J Finset.univ ≤ I ^ 2 ⊔ Ideal.span {monoDet B} := by
    intro p hp
    obtain ⟨c, hc⟩ := (Conjectures.LanglandsBridges.SymmetricConeConormal B h2 p).mp
      ⟨hp.1, fun i => hp.2 i (Finset.mem_univ _)⟩
    exact Submodule.mem_sup.mpr ⟨p - c * monoDet B, hc, c * monoDet B,
      Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩, sub_add_cancel _ _⟩
  have hm := Ideal.map_mono hJ (hs Finset.univ)
  rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton] at hm
  obtain ⟨g,hg,t,ht,rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp ht
  exact ⟨c, by rw [add_sub_cancel_right]; exact hg⟩

end Cut62


namespace Cut62

theorem etLift {B A σ : Type} [CommRing B] [CommRing A] [Finite σ]
    (I K : Ideal (MvPolynomial σ B))
    (hk : ∀ p ∈ I, (∀ i, MvPolynomial.pderiv i p ∈ I) → p ∈ K)
    (u : MvPolynomial σ B →+* A) (hu : u.Etale) (f : A)
    (hf : f ∈ I.map u)
    (hd : ∀ i : σ, ∃ D : A → A, (∀ x y, D (x+y)=D x + D y) ∧
      (∀ x y, D (x*y)=x*D y + D x*y) ∧
      (∀ x, D (u x)=u (MvPolynomial.pderiv i x)) ∧ D f ∈ I.map u) :
    f ∈ K.map u := by
  classical
  let _ := Fintype.ofFinite σ
  let P := MvPolynomial σ B
  let _ := u.toAlgebra
  have : Algebra.Etale P A := hu
  have : Module.Flat P A := inferInstance
  let J (s : Finset σ) : Ideal P := {
    carrier := {p | p ∈ I ∧ ∀ i ∈ s, MvPolynomial.pderiv i p ∈ I}
    zero_mem' := by simp, add_mem' := by
      intro p q hp hq
      refine ⟨I.add_mem hp.1 hq.1, fun i hi => ?_⟩
      rw [map_add]
      exact I.add_mem (hp.2 i hi) (hq.2 i hi)
    smul_mem' := by
      intro a p hp
      refine ⟨I.mul_mem_left a hp.1, fun i hi => ?_⟩
      rw [smul_eq_mul, MvPolynomial.pderiv_mul]
      exact I.add_mem (I.mul_mem_left _ hp.1) (I.mul_mem_left _ (hp.2 i hi)) }
  have hs (s : Finset σ) : f ∈ (J s).map u := by
    induction s using Finset.induction_on with
    | empty =>
      exact Ideal.map_mono (I := I) (J := J ∅)
        (fun p hp => ⟨hp, by simp⟩) hf
    | @insert i s _ ih =>
      obtain ⟨D,hadd,hmul,hu',hdf⟩ := hd i
      refine flat_deriv I (J s) (J (insert i s)) (fun _ hp => hp.1)
        (MvPolynomial.pderiv i).toLinearMap.toAddMonoidHom
        (fun _ _ => MvPolynomial.pderiv_mul) ?_ D hadd hmul hu' f ih hdf
      intro p hp hi
      refine ⟨hp.1, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact hp.2 j hj
  have hJ : J Finset.univ ≤ K := fun p hp =>
    hk p hp.1 (fun i => hp.2 i (Finset.mem_univ _))
  exact Ideal.map_mono hJ (hs Finset.univ)

end Cut62
end

section
namespace Cut62

open MvPolynomial Conjectures.LanglandsBridges.SymmetricConeConormal_aux

private theorem verMono {R : Type} [CommRing R] (m : Fin 6 →₀ ℕ) :
    ∃ t : Fin 3 →₀ ℕ, ver (monomial m (1:R)) = monomial t 1 := by
  have hX (i : Fin 6) : ∃ t : Fin 3 →₀ ℕ, ver (X i : P R) = monomial t 1 := by
    rw [ver, aeval_X]
    fin_cases i <;> simp only [sq, X, monomial_mul_monomial, one_mul] <;> exact ⟨_, rfl⟩
  induction m using Finsupp.induction with
  | zero => exact ⟨0, by simp⟩
  | single_add i n m _ _ ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v,hv⟩ := hX i
    have hpow (j : ℕ) : ∃ w : Fin 3 →₀ ℕ, (monomial v (1:R))^j = monomial w 1 := by
      induction j with
      | zero => exact ⟨0, by simp⟩
      | succ j hj =>
        obtain ⟨w,hw⟩ := hj
        rw [pow_succ, hw, monomial_mul_monomial, one_mul]
        exact ⟨_,rfl⟩
    obtain ⟨w,hw⟩ := hpow n
    rw [monomial_single_add, map_mul, map_pow, hv, hu, hw, monomial_mul_monomial, one_mul]
    exact ⟨_,rfl⟩

private theorem sectionVer (R : Type) [CommRing R] :
    ∃ L : S R →ₗ[R] P R, ∀ x : P R, ver (L (ver x)) = ver x := by
  classical
  let B := basisMonomials (Fin 3) R
  let f (t : Fin 3 →₀ ℕ) : P R := Function.invFun ver (B t)
  let L := B.constr R f
  have h (m : Fin 6 →₀ ℕ) :
      ver (L (ver (monomial m (1:R)))) = ver (monomial m 1) := by
    obtain ⟨t,ht⟩ := verMono (R := R) m
    have he : ver (monomial m (1:R)) = B t := by
      simpa only [B, coe_basisMonomials] using ht
    rw [he, show L (B t) = f t from B.constr_basis R f t]
    exact Function.invFun_eq ⟨_, he⟩
  refine ⟨L, fun x => ?_⟩
  induction x using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [show monomial m r = r • monomial m (1:R) by rw [smul_eq_C_mul, C_mul_monomial, mul_one]]
    simp only [map_smul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem coneInter {R : Type} [CommRing R] (h2 : IsUnit (2:R)) (J : Ideal R) :
    monoCone R ⊓ J.map (MvPolynomial.C : R →+* MvPolynomial (Fin 6) R) ≤
      monoCone R * J.map (MvPolynomial.C : R →+* MvPolynomial (Fin 6) R) := by
  obtain ⟨L,hL⟩ := sectionVer R
  let π : P R →ₗ[R] P R := LinearMap.id - L.comp ver.toLinearMap
  have hp (x : P R) : π x ∈ monoCone R := by
    apply mem_cone h2
    change ver (x - L (ver x)) = 0
    rw [map_sub, hL, sub_self]
  have hx (x : P R) (hx : x ∈ J.map (C : R →+* P R)) :
      ∀ y : P R, π (y*x) ∈ monoCone R * J.map C := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨r,hr,rfl⟩ := h
      intro y
      rw [mul_comm y (C r), C_mul', map_smul, smul_eq_C_mul, mul_comm (C r) (π y)]
      exact Ideal.mul_mem_mul (hp y) (Ideal.mem_map_of_mem C hr)
    | zero => intro y; simp
    | add x z _ _ hx hz =>
      intro y
      rw [mul_add, map_add]
      exact Ideal.add_mem _ (hx y) (hz y)
    | smul a x _ ih =>
      intro y
      rw [smul_eq_mul, ← mul_assoc]
      exact ih _
  intro x h
  have ht := hx x h.2 1
  rw [one_mul] at ht
  change x - L (ver x) ∈ _ at ht
  rwa [ver_zero h.1, map_zero, sub_zero] at ht

end Cut62
end

section
namespace Cut62

noncomputable section

abbrev Vars (ι : Type) (e : ℕ) := ι ⊕ (Fin e × Fin 6)

def symMat (B : Type) [CommRing B] (ι : Type) (e : ℕ) (j : Fin e) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Vars ι e) B) :=
  let v := fun a : Fin 6 => (MvPolynomial.X (Sum.inr (j,a)) : MvPolynomial (Vars ι e) B)
  !![v 0,v 3,v 4; v 3,v 1,v 5; v 4,v 5,v 2]

def symJ (B : Type) [CommRing B] (ι : Type) (e : ℕ) :
    Ideal (MvPolynomial (Vars ι e) B) :=
  Ideal.span {u | ∃ (i : Fin e) (a b : Fin 3), u = (symMat B ι e i).adjugate a b}

def symD (B : Type) [CommRing B] (ι : Type) (e : ℕ) (j : Fin e) :
    MvPolynomial (Vars ι e) B := (symMat B ι e j).det

open MvPolynomial

private def mat6 {R : Type} (v : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![v 0,v 3,v 4; v 3,v 1,v 5; v 4,v 5,v 2]

set_option maxHeartbeats 900000 in
private theorem adj_set {R : Type} [CommRing R] (v : Fin 6 → R) :
    ({v 1 * v 2 - v 5 ^ 2, v 0 * v 2 - v 4 ^ 2, v 0 * v 1 - v 3 ^ 2,
      v 4 * v 5 - v 2 * v 3, v 3 * v 5 - v 1 * v 4, v 3 * v 4 - v 0 * v 5} : Set R) =
      {p | ∃ (a b : Fin 3), p = (mat6 v).adjugate a b} := by
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · refine ⟨0,0,?_⟩
      simp [mat6, Matrix.adjugate_fin_three, pow_two]
    · refine ⟨1,1,?_⟩
      simp [mat6, Matrix.adjugate_fin_three, pow_two]
    · refine ⟨2,2,?_⟩
      simp [mat6, Matrix.adjugate_fin_three, pow_two]
    · refine ⟨0,1,?_⟩
      simp [mat6, Matrix.adjugate_fin_three]
      ring
    · refine ⟨0,2,?_⟩
      simp [mat6, Matrix.adjugate_fin_three]
      ring
    · refine ⟨1,2,?_⟩
      simp [mat6, Matrix.adjugate_fin_three]
      ring
  · rintro ⟨a,b,rfl⟩
    fin_cases a <;> fin_cases b <;>
      simp [mat6, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]

private theorem mono_as_adj (R : Type) [CommRing R] :
    monoCone R = Ideal.span {p | ∃ (a b : Fin 3),
      p = (mat6 (X : Fin 6 → MvPolynomial (Fin 6) R)).adjugate a b} := by
  exact congrArg Ideal.span (adj_set _)

private theorem mono_as_det (R : Type) [CommRing R] :
    monoDet R = (mat6 (X : Fin 6 → MvPolynomial (Fin 6) R)).det := by
  simp [monoDet, mat6, Matrix.det_fin_three]
  ring

private theorem mat6_map {R S : Type} [CommRing R] [CommRing S] (v : Fin 6 → R)
    (u : R →+* S) : u.mapMatrix (mat6 v) = mat6 (fun i => u (v i)) := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

private theorem adj_map {R S : Type} [CommRing R] [CommRing S] (v : Fin 6 → R)
    (u : R →+* S) (a b : Fin 3) :
    u ((mat6 v).adjugate a b) = (mat6 (fun i => u (v i))).adjugate a b := by
  change u.mapMatrix (mat6 v).adjugate a b = _
  rw [RingHom.map_adjugate, mat6_map]

private theorem cone_map {R S : Type} [CommRing R] [CommRing S] (u : R →+* S) :
    (monoCone R).map (MvPolynomial.map u) = monoCone S := by
  simp [monoCone, Ideal.map_span, Set.image_insert_eq]

private theorem det_map {R S : Type} [CommRing R] [CommRing S] (u : R →+* S) :
    MvPolynomial.map u (monoDet R) = monoDet S := by simp [monoDet]

/-- Lift a conormal relation after reduction of the coefficients. The error belongs
to the product of the cone ideal with the coefficient ideal. -/
private theorem coeff_lift {R : Type} [CommRing R] (h2 : IsUnit (2 : R)) (J : Ideal R)
    (hi : monoCone R ⊓ J.map (C : R →+* MvPolynomial (Fin 6) R) ≤
      monoCone R * J.map (C : R →+* MvPolynomial (Fin 6) R))
    (F : MvPolynomial (Fin 6) R) (hf : F ∈ monoCone R)
    (hd : ∀ i, pderiv i (MvPolynomial.map (Ideal.Quotient.mk J) F) ∈ monoCone (R ⧸ J)) :
    ∃ c, F - c * monoDet R ∈ monoCone R ^ 2 ⊔ monoCone R * J.map C := by
  let q := MvPolynomial.map (σ := Fin 6) (Ideal.Quotient.mk J)
  have hq : Function.Surjective q := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hqI : (monoCone R).map q = monoCone (R ⧸ J) := cone_map _
  have hf' : q F ∈ monoCone (R ⧸ J) := hqI ▸ Ideal.mem_map_of_mem q hf
  have h2' : IsUnit (2 : R ⧸ J) := by simpa only [map_ofNat] using h2.map (Ideal.Quotient.mk J)
  obtain ⟨c,hc⟩ := (Conjectures.LanglandsBridges.SymmetricConeConormal _ h2' (q F)).mp
    ⟨hf', hd⟩
  obtain ⟨d,rfl⟩ := hq c
  have hm : q (F - d * monoDet R) ∈ (monoCone R ^ 2).map q := by
    rw [map_sub, map_mul, show q (monoDet R) = monoDet (R ⧸ J) from det_map _,
      Ideal.map_pow, hqI]
    exact hc
  obtain ⟨g,hg,hg'⟩ := (Ideal.mem_map_iff_of_surjective _ hq).mp hm
  refine ⟨d, Submodule.mem_sup.mpr ⟨g,hg,F - d * monoDet R - g, ?_, by abel⟩⟩
  apply hi
  constructor
  · have hdet : monoDet R ∈ monoCone R := by
      have hzero : monoDet R - 1 * monoDet R ∈ monoCone R ^ 2 := by simp
      exact ((Conjectures.LanglandsBridges.SymmetricConeConormal _ h2 (monoDet R)).mpr
        ⟨1,hzero⟩).1
    exact (monoCone R).sub_mem ((monoCone R).sub_mem hf ((monoCone R).mul_mem_left _ hdet))
      (Ideal.pow_le_self (by decide : 2 ≠ 0) hg)
  · have hk : RingHom.ker q = J.map C := by
      rw [show q = MvPolynomial.map (Ideal.Quotient.mk J) from rfl, MvPolynomial.ker_map, Ideal.mk_ker]
    rw [← hk]
    exact RingHom.mem_ker.mpr (by rw [map_sub, hg', sub_self])

variable {B : Type} [CommRing B] {ι : Type} {e : ℕ}
private abbrev Pol (B : Type) [CommRing B] (ι : Type) (e : ℕ) :=
  MvPolynomial (Vars ι e) B
private abbrev ExtP (B : Type) [CommRing B] (ι : Type) (e : ℕ) :=
  MvPolynomial (Fin 6) (Pol B ι e)

/-- Only block j remains variable. The full original polynomial ring is the new
coefficient ring, so evaluation at the original variables recovers the input. -/
private def vary (j : Fin e) : Vars ι e → ExtP B ι e
  | .inl x => C (X (.inl x))
  | .inr (k, i) => if k = j then X i else C (X (.inr (k,i)))

private def liftAt (j : Fin e) : Pol B ι e →+* ExtP B ι e :=
  eval₂Hom (C.comp C) (vary j)

private def back (j : Fin e) : ExtP B ι e →+* Pol B ι e :=
  eval (fun i => X (.inr (j, i)))

private def red : ExtP B ι e →+* MvPolynomial (Fin 6) (Pol B ι e ⧸ symJ B ι e) :=
  MvPolynomial.map (Ideal.Quotient.mk _)

private theorem lift_var (j : Fin e) (i : Vars ι e) :
    liftAt (B := B) j (X i) = vary j i := eval₂Hom_X' _ _ _

private theorem back_lift (j : Fin e) (p : Pol B ι e) :
    back j (liftAt j p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [liftAt, eval₂Hom_C, back]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, map_mul, hp, lift_var]
    rcases n with i|⟨k,i⟩
    · simp [vary, back]
    · by_cases h : k = j <;> simp [vary, back, h]

private theorem lift_deriv (j : Fin e) (i : Fin 6) (p : Pol B ι e) :
    pderiv i (liftAt j p) = liftAt j (pderiv (.inr (j,i)) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [liftAt, eval₂Hom_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p n hp =>
    have h : pderiv i (liftAt (B := B) j (X n)) =
        liftAt (B := B) j (pderiv (.inr (j,i)) (X n)) := by
      rw [lift_var]
      rcases n with a|⟨k,a⟩
      · simp [vary, pderiv_X]
      · by_cases hk : k = j
        · subst k
          by_cases ha : a = i <;> simp [vary, pderiv_X, ha]
        · simp [vary, pderiv_X, hk]
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp, h]

private theorem back_det (j : Fin e) :
    back j (monoDet (Pol B ι e)) = symD B ι e j := by
  rw [mono_as_det, RingHom.map_det, mat6_map]
  simp [back]
  rfl

private theorem back_cone (j : Fin e) :
    (monoCone (Pol B ι e)).map (back j) ≤ symJ B ι e := by
  rw [mono_as_adj, Ideal.map_le_iff_le_comap, Ideal.span_le]
  rintro p ⟨a,b,rfl⟩
  apply Ideal.subset_span
  refine ⟨j,a,b,?_⟩
  rw [adj_map]
  simp [back]
  rfl

private theorem lift_same (j : Fin e) (a b : Fin 3) :
    liftAt j ((symMat B ι e j).adjugate a b) =
      (mat6 (X : Fin 6 → ExtP B ι e)).adjugate a b := by
  change liftAt j ((mat6 (fun i => X (.inr (j,i)))).adjugate a b) = _
  rw [adj_map]
  simp [lift_var, vary]

private theorem lift_other (j k : Fin e) (hne : k ≠ j) (a b : Fin 3) :
    red (liftAt j ((symMat B ι e k).adjugate a b)) = 0 := by
  have hmem : (symMat B ι e k).adjugate a b ∈ symJ B ι e :=
    Ideal.subset_span ⟨k,a,b,rfl⟩
  have h : liftAt j ((symMat B ι e k).adjugate a b) =
      C ((symMat B ι e k).adjugate a b) := by
    let v : Fin 6 → Pol B ι e := fun i => X (.inr (k,i))
    change liftAt j ((mat6 v).adjugate a b) = C ((mat6 v).adjugate a b)
    rw [adj_map, adj_map]
    simp [v, lift_var, vary, hne]
  rw [h, red, map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]

/-- Split an element of the sum of cone ideals into individual cone lifts.
Modulo the total ideal on the coefficients, only the chosen block survives. -/
private theorem split_lifts (p : Pol B ι e) (hp : p ∈ symJ B ι e) :
    ∃ T : Fin e → ExtP B ι e, (∀ j, T j ∈ monoCone (Pol B ι e)) ∧
      (∀ j, red (T j) = red (liftAt j p)) ∧ ∑ j, back j (T j) = p := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨k,a,b,rfl⟩ := hp
    let g := (symMat B ι e k).adjugate a b
    refine ⟨fun j => if j = k then liftAt j g else 0, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = k
      · subst j
        simp only [↓reduceIte, mono_as_adj]
        exact Ideal.subset_span ⟨a,b,lift_same k a b⟩
      · simp [hj]
    · intro j
      by_cases hj : j = k
      · simp [hj,g]
      · simp [hj, lift_other j k (Ne.symm hj)]
    · simp [apply_ite (back _), back_lift, g]
  | zero => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨T,hT,hr,hb⟩ := hp
    obtain ⟨S,hS,hr',hb'⟩ := hq
    refine ⟨fun j => T j + S j, fun j => Ideal.add_mem _ (hT j) (hS j),
      fun j => by simp [hr,hr'], ?_⟩
    simp [Finset.sum_add_distrib, hb, hb']
  | smul a p _ hp =>
    obtain ⟨T,hT,hr,hb⟩ := hp
    refine ⟨fun j => liftAt j a * T j, fun j => Ideal.mul_mem_left _ _ (hT j),
      fun j => by simp [hr], ?_⟩
    simp [back_lift, ← Finset.mul_sum, hb]

private theorem red_mem (j : Fin e) (p : Pol B ι e) (hp : p ∈ symJ B ι e) :
    red (liftAt j p) ∈ monoCone (Pol B ι e ⧸ symJ B ι e) := by
  obtain ⟨T,hT,hr,_⟩ := split_lifts p hp
  rw [← hr, ← cone_map (Ideal.Quotient.mk (symJ B ι e))]
  exact Ideal.mem_map_of_mem _ (hT j)

private theorem eval_lift (h2 : IsUnit (2 : B)) (j : Fin e)
    (T : ExtP B ι e) (hT : T ∈ monoCone (Pol B ι e))
    (hd : ∀ i, pderiv i (red T) ∈ monoCone (Pol B ι e ⧸ symJ B ι e)) :
    ∃ c, back j T - c * symD B ι e j ∈ symJ B ι e ^ 2 := by
  have h2' : IsUnit (2 : Pol B ι e) := by
    simpa only [map_ofNat] using h2.map (C : B →+* Pol B ι e)
  obtain ⟨d,hd'⟩ := coeff_lift h2' (symJ B ι e) (coneInter h2' _) T hT hd
  refine ⟨back j d, ?_⟩
  have h := Ideal.mem_map_of_mem (back j) hd'
  have he : ((back j).comp C : Pol B ι e →+* Pol B ι e) = RingHom.id _ := by
    apply RingHom.ext
    intro x
    simp [back]
  rw [map_sub, map_mul, back_det, Ideal.map_sup, Ideal.map_pow, Ideal.map_mul,
    Ideal.map_map, he, Ideal.map_id, pow_two] at h
  rw [pow_two]
  exact sup_le (mul_le_mul' (back_cone j) (back_cone j))
    (mul_le_mul' (back_cone j) le_rfl) h

private theorem all_blocks (h2 : IsUnit (2 : B))
    (p : Pol B ι e) (hp : p ∈ symJ B ι e) (hd : ∀ i, pderiv i p ∈ symJ B ι e) :
    p ∈ symJ B ι e ^ 2 ⊔ Ideal.span (Set.range (symD B ι e)) := by
  obtain ⟨T,hT,hr,hb⟩ := split_lifts p hp
  have h (j : Fin e) : ∃ c, back j (T j) - c * symD B ι e j ∈ symJ B ι e ^ 2 := by
    refine eval_lift h2 j (T j) (hT j) (fun i => ?_)
    rw [hr, red, pderiv_map, lift_deriv]
    exact red_mem j _ (hd _)
  choose c hc using h
  have hs : (∑ j, (back j (T j) - c j * symD B ι e j)) ∈ symJ B ι e ^ 2 :=
    Ideal.sum_mem _ (fun j _ => hc j)
  rw [Finset.sum_sub_distrib, hb] at hs
  have hm : ∑ j, c j * symD B ι e j ∈ Ideal.span (Set.range (symD B ι e)) :=
    Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩))
  exact Submodule.mem_sup.mpr ⟨_,hs,_,hm,sub_add_cancel _ _⟩

theorem multiCone {B A : Type} [CommRing B] [CommRing A]
    (ι : Type) [Finite ι] (e : ℕ) (h2 : IsUnit (2:B))
    (u : MvPolynomial (Vars ι e) B →+* A) (hu : u.Etale) (f : A)
    (hf : f ∈ (symJ B ι e).map u)
    (hd : ∀ j : Vars ι e, ∃ D : A → A, (∀ x y, D (x+y)=D x+D y) ∧
      (∀ x y, D (x*y)=x*D y + D x*y) ∧
      (∀ x, D (u x)=u (MvPolynomial.pderiv j x)) ∧ D f ∈ (symJ B ι e).map u) :
    ∃ c : Fin e → A, f - ∑ i, c i * u (symD B ι e i) ∈ (symJ B ι e).map u ^ 2 := by
  have hm := etLift (symJ B ι e) _ (all_blocks h2) u hu f hf hd
  rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at hm
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hb
  refine ⟨c, ?_⟩
  simpa only [smul_eq_mul, Function.comp_apply, add_sub_cancel_right] using ha

end
end Cut62
end

section
namespace Ram58
variable {R A T B S : Type} [CommRing R] [CommRing A] [CommRing T] [CommRing B] [CommRing S]

abbrev Q {B : Type} (a b : B) := QuadraticAlgebra B a b
abbrev inc (a b : B) : B →+* Q a b := algebraMap B _
abbrev rt (a b : B) : Q a b := QuadraticAlgebra.omega

def Sol (base : R →+* A) (γ G : A) (e : R →+* T) (t : T) (α : T →+* B)
    (a b : B) (F : A →+* Q a b) : Prop :=
  (∀ r, F (base r) = inc a b (α (e r))) ∧ F γ = rt a b ∧ F G = inc a b (α t)

def Accept (α : T →+* B) (a b : B) (F : A →+* Q a b) (s : T →+* S)
    (u v : S) (f : A →+* Q u v) (φ : B →+* S) : Prop :=
  (∀ t, φ (α t) = s t) ∧ φ a = u ∧ φ b = v ∧
    ∀ x, (f x).re = φ (F x).re ∧ (f x).im = φ (F x).im

def Universal (base : R →+* A) (γ G : A) (e : R →+* T) (t : T) (α : T →+* B)
    (a b : B) (F : A →+* Q a b) : Prop :=
  Sol base γ G e t α a b F ∧ ∀ (S : Type) [CommRing S] (s : T →+* S)
    (u v : S) (f : A →+* Q u v), Sol base γ G e t s u v f →
    ∃! φ : B →+* S, Accept α a b F s u v f φ

end Ram58
end

section
namespace Ram58

theorem lift_et {R A B S : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
    (p : R →+* A) (hp : p.Etale) (π : B →+* S) (hs : Function.Surjective π)
    (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0) (b : R →+* B) (f : A →+* S)
    (hc : ∀ r, f (p r) = π (b r)) :
    ∃! g : A →+* B, (∀ r, g (p r) = b r) ∧ (∀ a, π (g a) = f a) := by
  let := p.toAlgebra
  let := b.toAlgebra
  let := (π.comp b).toAlgebra
  have : Algebra.Etale R A := hp
  let P : B →ₐ[R] S := ⟨π, fun _ => rfl⟩
  let F : A →ₐ[R] S := ⟨f, hc⟩
  let I := RingHom.ker π
  have hI : I ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff]
    exact Ideal.mul_le.mpr fun x hx y hy => h2 x y hx hy
  let e : (B ⧸ I) ≃ₐ[R] S := Ideal.quotientKerAlgEquivOfSurjective (f := P) hs
  have hbij := Algebra.FormallyEtale.comp_bijective R A I hI
  obtain ⟨G, hG⟩ := hbij.2 (e.symm.toAlgHom.comp F)
  have he (a : A) : π (G a) = f a := by
    exact (congrArg e (AlgHom.congr_fun hG a)).trans (e.apply_symm_apply (F a))
  refine ⟨G.toRingHom, ⟨G.commutes, he⟩, ?_⟩
  rintro g ⟨hg, hg'⟩
  let G' : A →ₐ[R] B := ⟨g, hg⟩
  have h : G' = G := by
    apply hbij.1
    apply AlgHom.ext
    intro a
    apply e.injective
    exact (hg' a).trans (he a).symm
  exact congrArg AlgHom.toRingHom h

theorem et_of_lift {R A : Type} [CommRing R] [CommRing A]
    (p : R →+* A) (hf : p.FinitePresentation)
    (h : ∀ (B S : Type) [CommRing B] [CommRing S] (π : B →+* S),
      Function.Surjective π → (∀ x y, π x = 0 → π y = 0 → x*y = 0) →
      ∀ (b : R →+* B) (f : A →+* S), (∀ r, f (p r) = π (b r)) →
      ∃! g : A →+* B, (∀ r, g (p r) = b r) ∧ (∀ a, π (g a) = f a)) : p.Etale := by
  let := p.toAlgebra
  change Algebra.Etale R A
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, hf⟩
  intro B _ _ I hI
  apply (Function.bijective_iff_existsUnique _).mpr
  intro f
  have h2 : ∀ x y, Ideal.Quotient.mk I x = 0 → Ideal.Quotient.mk I y = 0 → x*y = 0 := by
    intro x y hx hy
    have he : x * y ∈ I * I := Ideal.mul_mem_mul
      (Ideal.Quotient.eq_zero_iff_mem.mp hx) (Ideal.Quotient.eq_zero_iff_mem.mp hy)
    rw [← sq, hI] at he
    exact he
  obtain ⟨g, ⟨hg, hg'⟩, hu⟩ := h B (B ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective h2
    (algebraMap R B) f.toRingHom f.commutes
  refine ⟨⟨g, hg⟩, AlgHom.ext hg', ?_⟩
  intro G hG
  have h' := hu G.toRingHom ⟨G.commutes, AlgHom.congr_fun hG⟩
  exact AlgHom.ext (fun a => DFunLike.congr_fun h' a)

end Ram58
end

section
namespace Ram58

theorem unit_lift {C S : Type} [CommRing C] [CommRing S] (π : C →+* S)
    (hs : Function.Surjective π) (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (x : C) (h : IsUnit (π x)) : IsUnit x := by
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨y,rfl⟩ := hs z
  have he : π (1 - x*y) = 0 := by rw [map_sub, map_one, map_mul, hz, sub_self]
  refine isUnit_iff_exists_inv.mpr ⟨y * (2 - x*y), ?_⟩
  calc
    x * (y * (2 - x*y)) = 1 - (1 - x*y)*(1 - x*y) := by ring
    _ = 1 := by rw [h2 _ _ he he, sub_zero]

theorem local_et {T B : Type} [CommRing T] [CommRing B] (α : T →+* B)
    (hf : α.FinitePresentation) (n : B)
    (h : ∀ (C S : Type) [CommRing C] [CommRing S] (π : C →+* S),
      Function.Surjective π → (∀ x y, π x = 0 → π y = 0 → x*y = 0) →
      ∀ (s : T →+* C) (φ : B →+* S), (∀ t, φ (α t) = π (s t)) →
      IsUnit (φ n) → ∃! g : B →+* C, (∀ t, g (α t) = s t) ∧ (∀ x, π (g x) = φ x)) :
    ((algebraMap B (Localization.Away n)).comp α).Etale := by
  let j := algebraMap B (Localization.Away n)
  have hj : j.FinitePresentation := RingHom.finitePresentation_algebraMap.mpr
    (IsLocalization.Away.finitePresentation n)
  apply et_of_lift _ (hj.comp hf)
  intro C S _ _ π hs h2 s φ hφ
  have hn : IsUnit (j n) := IsLocalization.Away.algebraMap_isUnit n
  obtain ⟨g,⟨hg,hgπ⟩,hu⟩ := h C S π hs h2 s (φ.comp j) hφ (hn.map φ)
  have hgn : IsUnit (g n) := unit_lift π hs h2 _ (by rw [hgπ]; exact hn.map φ)
  let G : Localization.Away n →+* C := IsLocalization.Away.lift n hgn
  have hG (x : B) : G (j x) = g x := IsLocalization.Away.lift_eq n hgn x
  have hGπ : π.comp G = φ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers n)
    exact RingHom.ext fun x => (congrArg π (hG x)).trans (hgπ x)
  refine ⟨G,⟨fun t => (hG _).trans (hg t), DFunLike.congr_fun hGπ⟩,?_⟩
  rintro F ⟨hF,hFπ⟩
  have he : F.comp j = g := hu _ ⟨hF, fun x => hFπ (j x)⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers n)
  exact he.trans (RingHom.ext hG).symm

end Ram58
end

section
namespace Ram58

variable {B S : Type} [CommRing B] [CommRing S] {a b : B} {u v : S}

def push (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) : Q a b →+* Q u v where
  toFun x := ⟨φ x.re,φ x.im⟩
  map_one' := QuadraticAlgebra.ext (map_one φ) (map_zero φ)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [ha,hb]

@[simp] theorem push_re (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) (x : Q a b) :
    (push φ ha hb x).re = φ x.re := rfl

@[simp] theorem push_im (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) (x : Q a b) :
    (push φ ha hb x).im = φ x.im := rfl

@[simp] theorem push_inc (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) (x : B) :
    push φ ha hb (inc a b x) = inc u v (φ x) := by
  ext <;> simp [inc]

@[simp] theorem push_rt (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) :
    push φ ha hb (rt a b) = rt u v := by
  ext <;> simp [rt]

theorem push_surj (φ : B →+* S) (ha : φ a = u) (hb : φ b = v) (hs : Function.Surjective φ) :
    Function.Surjective (push φ ha hb) := by
  intro y
  obtain ⟨r,hr⟩ := hs y.re
  obtain ⟨s,hs⟩ := hs y.im
  exact ⟨⟨r,s⟩,QuadraticAlgebra.ext hr hs⟩

theorem push_sq (φ : B →+* S) (ha : φ a = u) (hb : φ b = v)
    (h2 : ∀ x y, φ x = 0 → φ y = 0 → x*y = 0) :
    ∀ x y, push φ ha hb x = 0 → push φ ha hb y = 0 → x*y = 0 := by
  intro x y hx hy
  have hxr : φ x.re = 0 := congrArg QuadraticAlgebra.re hx
  have hxi : φ x.im = 0 := congrArg QuadraticAlgebra.im hx
  have hyr : φ y.re = 0 := congrArg QuadraticAlgebra.re hy
  have hyi : φ y.im = 0 := congrArg QuadraticAlgebra.im hy
  ext <;> simp [mul_assoc,h2 _ _ hxr hyr,h2 _ _ hxi hyi,h2 _ _ hxr hyi,h2 _ _ hxi hyr]

end Ram58
end

section
namespace Ram58
variable {R A T B S : Type} [CommRing R] [CommRing A] [CommRing T] [CommRing B] [CommRing S]
abbrev Dual (B : Type) [CommRing B] := Q (0 : B) 0
abbrev Thick (a b : B) := Q (⟨a,1⟩ : Dual B) (⟨b,0⟩ : Dual B)
abbrev ct (a b : B) := (inc (⟨a,1⟩ : Dual B) (⟨b,0⟩ : Dual B)).comp (inc 0 0)
abbrev gen (a b : B) := rt (⟨a,1⟩ : Dual B) (⟨b,0⟩ : Dual B)

def line (B : Type) [CommRing B] : Dual B →+* B where
  toFun x := x.re
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := rfl
  map_mul' x y := by simp

abbrev trunc (a b : B) : Thick a b →+* Q a b :=
  push (line B) (a := (⟨a,1⟩ : Dual B)) (b := (⟨b,0⟩ : Dual B)) rfl rfl

def slope {a b : B} (x : Thick a b) : Q a b := ⟨x.re.im,x.im.im⟩

def Taylor (base : R →+* A) (γ : A) (ρ : R →+* B) (a b : B)
    (F : A →+* Q a b) (D : A →+* Thick a b) : Prop :=
  (∀ r, D (base r) = ct a b (ρ r)) ∧ D γ = gen a b ∧ ∀ x, trunc a b (D x) = F x

end Ram58
end

section
namespace Cut62
open Ram58
variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]

structure Diff (u : R →+* A) (x : A →+* B) (d : A → B) : Prop where
  add (a b : A) : d (a+b) = d a + d b
  mul (a b : A) : d (a*b) = x a * d b + d a * x b
  base (r : R) : d (u r) = 0

namespace Diff
variable {u : R →+* A} {x : A →+* B} {d : A → B}
theorem zero (h : Diff u x d) : d 0 = 0 := by simpa using h.base 0
theorem one (h : Diff u x d) : d 1 = 0 := by simpa using h.base 1
theorem sub (h : Diff u x d) (a b : A) : d (a-b) = d a - d b := by
  rw [eq_sub_iff_add_eq, ← h.add, sub_add_cancel]

def jet (h : Diff u x d) : A →+* Dual B where
  toFun a := ⟨x a, d a⟩
  map_zero' := QuadraticAlgebra.ext (map_zero x) h.zero
  map_one' := QuadraticAlgebra.ext (map_one x) h.one
  map_add' a b := QuadraticAlgebra.ext (map_add x _ _) (h.add _ _)
  map_mul' a b := by ext <;> simp [h.mul]

theorem jet_base (h : Diff u x d) (r : R) :
    h.jet (u r) = inc 0 0 (x (u r)) := QuadraticAlgebra.ext rfl (h.base r)

def mkDer [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    {d : A → B} (h : Diff (algebraMap R A) (algebraMap A B) d) : Derivation R A B where
  toFun := d
  map_add' := h.add
  map_smul' r a := by
    rw [RingHom.id_apply, Algebra.smul_def, h.mul, h.base, zero_mul, add_zero,
      Algebra.smul_def, IsScalarTower.algebraMap_apply R A B]
  map_one_eq_zero' := h.one
  leibniz' a b := by
    change d (a*b) = a • d b + b • d a
    rw [h.mul, Algebra.smul_def, Algebra.smul_def, mul_comm (d a)]

theorem post (h : Diff u x d) (g : B →+* C) :
    Diff u (g.comp x) (fun a => g (d a)) where
  add a b := by simp [h.add]
  mul a b := by simp [h.mul]
  base r := by simp [h.base]

theorem pre (h : Diff u x d) {S : Type} [CommRing S]
    (v : R →+* S) (g : S →+* A) (hg : ∀ r, g (v r) = u r) :
    Diff v (x.comp g) (fun a => d (g a)) where
  add a b := by simp [h.add]
  mul a b := by simp [h.mul]
  base r := by simp [hg,h.base]

theorem extend (u : R →+* A) (g : A →+* C) (hg : g.Etale) (y : C →+* B)
    (e : A → B) (he : Diff u (y.comp g) e) :
    ∃! D : C → B, Diff (g.comp u) y D ∧ ∀ a, D (g a) = e a := by
  have hs : Function.Surjective (line B) := fun b => ⟨⟨b,0⟩,rfl⟩
  have h2 : ∀ s t, line B s = 0 → line B t = 0 → s*t = 0 := by
    intro s t hs ht
    change s.re = 0 at hs
    change t.re = 0 at ht
    ext <;> simp [hs,ht]
  obtain ⟨F,⟨hb,hr⟩,hu⟩ := lift_et g hg (line B) hs h2 he.jet y (fun _ => rfl)
  change ∀ a, (F a).re = y a at hr
  refine ⟨fun a => (F a).im, ⟨⟨?_,?_,?_⟩, ?_⟩, ?_⟩
  · intro a b
    simp
  · intro a b
    simp [hr]
  · intro r
    rw [RingHom.comp_apply,hb]
    exact he.base r
  · intro a
    exact congrArg QuadraticAlgebra.im (hb a)
  · rintro D ⟨hD,hgD⟩
    have hF := hu hD.jet ⟨fun a => QuadraticAlgebra.ext rfl (hgD a), fun a => rfl⟩
    exact funext fun a => congrArg QuadraticAlgebra.im (RingHom.congr_fun hF a)

end Diff

theorem et_comp {u : R →+* A} {v : A →+* B} (hu : u.Etale) (hv : v.Etale) :
    (v.comp u).Etale := RingHom.Etale.stableUnderComposition u v hu hv

theorem et_sm {u : R →+* A} (hu : u.Etale) : u.Smooth :=
  ((RingHom.etale_iff_formallyUnramified_and_smooth u).mp hu).2

end Cut62
end

section
namespace Cut62
open Ram58 MvPolynomial

variable {R A B S : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
variable {ι : Type}

theorem lift_sm (p : R →+* A) (hp : p.Smooth) (π : B →+* S) (hs : Function.Surjective π)
    (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0) (b : R →+* B) (f : A →+* S)
    (hc : ∀ r, f (p r) = π (b r)) :
    ∃ g : A →+* B, (∀ r, g (p r) = b r) ∧ (∀ a, π (g a) = f a) := by
  let := p.toAlgebra
  let := b.toAlgebra
  let := (π.comp b).toAlgebra
  have : Algebra.Smooth R A := hp
  let P : B →ₐ[R] S := ⟨π, fun _ => rfl⟩
  let F : A →ₐ[R] S := ⟨f, hc⟩
  let I := RingHom.ker π
  have hI : I ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff]
    exact Ideal.mul_le.mpr fun x hx y hy => h2 x y hx hy
  let e : (B ⧸ I) ≃ₐ[R] S := Ideal.quotientKerAlgEquivOfSurjective (f := P) hs
  obtain ⟨G, hG⟩ := Algebra.FormallySmooth.comp_surjective R A I hI (e.symm.toAlgHom.comp F)
  exact ⟨G.toRingHom, G.commutes, fun a =>
    (congrArg e (AlgHom.congr_fun hG a)).trans (e.apply_symm_apply (F a))⟩

theorem diff_zero (u : R →+* A) (x : A →+* B) : Diff u x (fun _ => 0) :=
  ⟨by simp, by simp, fun _ => rfl⟩

theorem diff_sub (u : R →+* A) (π : B →+* S)
    (h2 : ∀ x y, π x = 0 → π y = 0 → x*y = 0)
    (g f : A →+* B) (hc : ∀ r, g (u r) = f (u r)) (hπ : ∀ a, π (g a) = π (f a)) :
    Diff u f (fun a => g a - f a) where
  add a b := by simp only [map_add]; ring
  mul a b := by
    simp only [map_mul]
    have h := h2 (g a - f a) (g b - f b) (by simp [hπ]) (by simp [hπ])
    calc
      _ = f a * (g b - f b) + (g a - f a) * f b + (g a - f a) * (g b - f b) := by ring
      _ = _ := by rw [h,add_zero]
  base r := by simp [hc]

def shift {u : R →+* A} {x : A →+* B} {d : A → B} (hd : Diff u x d)
    (h : ∀ a b, d a * d b = 0) : A →+* B where
  toFun a := x a + d a
  map_one' := by simp [hd.one]
  map_zero' := by simp [hd.zero]
  map_add' a b := by simp only [map_add, hd.add]; ring
  map_mul' a b := by simp only [map_mul, hd.mul, add_mul, mul_add, h]; ring

def Coord (u : R →+* A) (t : ι → A) : Prop :=
  ∀ (B : Type) [CommRing B] (x : A →+* B) (v : ι → B),
    ∃! d : A → B, Diff u x d ∧ ∀ i, d (t i) = v i

theorem Coord.uniq {u : R →+* A} {t : ι → A} (h : Coord u t) {x : A →+* B}
    {d e : A → B} (hd : Diff u x d) (he : Diff u x e) (hc : ∀ i, d (t i) = e (t i)) :
    d = e := (h B x (fun i => e (t i))).unique ⟨hd,hc⟩ ⟨he,fun _ => rfl⟩

theorem Coord.et {u : R →+* A} {t : ι → A} [Finite ι] (h : Coord u t)
    (hu : u.Smooth) : (eval₂Hom u t).Etale := by
  have hC : (C : R →+* MvPolynomial ι R).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr (inferInstance : Algebra.FinitePresentation R _)
  have hm : (eval₂Hom u t).FinitePresentation := by
    refine RingHom.FinitePresentation.of_comp_finiteType C ?_ (.of_finitePresentation hC)
    rw [show (eval₂Hom u t).comp C = u from RingHom.ext (eval₂Hom_C u t)]
    exact hu.finitePresentation
  refine et_of_lift _ hm ?_
  intro B S _ _ π hs h2 b f hc
  have hc' (r : R) : f (u r) = π (b (C r)) := by simpa using hc (C r)
  obtain ⟨g,hg,hπ⟩ := lift_sm u hu π hs h2 (b.comp C) f hc'
  obtain ⟨d,⟨hd,hv⟩,_⟩ := h B g (fun i => b (X i) - g (t i))
  have hp : ∀ a, π (d a) = 0 := by
    have he := h.uniq (hd.post π) (diff_zero _ _) (fun i => by
      have hi := hc (X i)
      rw [eval₂Hom_X'] at hi
      simp [hv,hπ,hi])
    exact congrFun he
  let G := shift hd (fun a b => h2 _ _ (hp a) (hp b))
  have hG : G.comp (eval₂Hom u t) = b := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply,eval₂Hom_C]
      change g (u r) + d (u r) = _
      rw [hd.base, add_zero,hg]
      rfl
    · rw [RingHom.comp_apply,eval₂Hom_X']
      change g (t i) + d (t i) = _
      rw [hv,add_sub_cancel]
  have hr (a : A) : π (G a) = f a := by
    change π (g a + d a) = _
    rw [map_add,hπ,hp,add_zero]
  refine ⟨G,⟨RingHom.congr_fun hG,hr⟩,?_⟩
  rintro F ⟨hF,hFπ⟩
  have he (a : MvPolynomial ι R) : F (eval₂Hom u t a) = G (eval₂Hom u t a) :=
    (hF a).trans (RingHom.congr_fun hG a).symm
  have hδ := diff_sub u π h2 F G (fun r => by simpa using he (C r))
    (fun a => (hFπ a).trans (hr a).symm)
  have hz := h.uniq hδ (diff_zero _ _) (fun i => by
    have hi := he (X i)
    rw [eval₂Hom_X'] at hi
    exact sub_eq_zero.mpr hi)
  exact RingHom.ext fun a => sub_eq_zero.mp (congrFun hz a)

end Cut62
end

section
namespace Cut62
open Ram58 MvPolynomial

variable {R A B S : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
variable {ι : Type}

theorem Coord.poly (R ι : Type) [CommRing R] :
    Coord (C : R →+* MvPolynomial ι R) X := by
  intro B _ x v
  let g : MvPolynomial ι R →+* Dual B :=
    eval₂Hom ((inc 0 0).comp (x.comp C)) (fun i => ⟨x (X i), v i⟩)
  have hg : (line B).comp g = x := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply,show g (C a) = _ from eval₂Hom_C _ _ a]; rfl
    · rw [RingHom.comp_apply,show g (X i) = _ from eval₂Hom_X' _ _ i]; rfl
  have hr (a) : (g a).re = x a := RingHom.congr_fun hg a
  refine ⟨fun a => (g a).im,⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro a b; simp
  · intro a b; simp [hr]
  · intro r
    exact congrArg QuadraticAlgebra.im (show g (C r) = _ from eval₂Hom_C _ _ r)
  · intro i
    exact congrArg QuadraticAlgebra.im (show g (X i) = _ from eval₂Hom_X' _ _ i)
  · rintro d ⟨hd,hv⟩
    have he : hd.jet = g := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · rw [hd.jet_base,show g (C a) = _ from eval₂Hom_C _ _ a]; rfl
      · rw [show g (X i) = _ from eval₂Hom_X' _ _ i]
        exact QuadraticAlgebra.ext rfl (hv i)
    exact funext fun a => congrArg QuadraticAlgebra.im (RingHom.congr_fun he a)

theorem Coord.extEt {u : R →+* A} {t : ι → A} (h : Coord u t)
    (g : A →+* S) (hg : g.Etale) : Coord (g.comp u) (fun i => g (t i)) := by
  intro B _ x v
  obtain ⟨d,⟨hd,ht⟩,hu⟩ := h B (x.comp g) v
  obtain ⟨D,⟨hD,hgD⟩,huD⟩ := Diff.extend u g hg x d hd
  refine ⟨D,⟨hD,fun i => (hgD _).trans (ht i)⟩,?_⟩
  rintro e ⟨he,ht'⟩
  exact huD e ⟨he,congrFun (hu _ ⟨he.pre u g (fun _ => rfl),ht'⟩)⟩

theorem Coord.of_et (u : R →+* A) (t : ι → A) (h : (eval₂Hom u t).Etale) :
    Coord u t := by
  have hh := (Coord.poly R ι).extEt _ h
  rw [show (eval₂Hom u t).comp C = u from RingHom.ext (eval₂Hom_C u t),
    show (fun i => eval₂Hom u t (X i)) = t from funext (eval₂Hom_X' u t)] at hh
  exact hh

theorem Diff.combo {u : R →+* A} {x : A →+* B} {D : ι → A → A} [Fintype ι]
    (h : ∀ i, Diff u (RingHom.id A) (D i)) (c : ι → B) :
    Diff u x (fun a => ∑ i, x (D i a) * c i) where
  add a b := by simp [(h _).add,add_mul,Finset.sum_add_distrib]
  mul a b := by
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).mul]; simp; ring
  base r := by simp [(h _).base]

theorem Coord.frame {u : R →+* A} {t : ι → A} [Fintype ι] [DecidableEq ι]
    (h : Coord u t) : ∃ D : ι → A → A, (∀ i, Diff u (RingHom.id A) (D i)) ∧
      (∀ i j, D i (t j) = if i = j then 1 else 0) ∧
      ∀ (B : Type) [CommRing B] (x : A →+* B) (d : A → B), Diff u x d →
        ∀ a, d a = ∑ i, x (D i a) * d (t i) := by
  choose D hD using fun i => (h A (RingHom.id A) (fun j => if i = j then 1 else 0)).exists
  refine ⟨D,fun i => (hD i).1,fun i => (hD i).2,?_⟩
  intro B _ x d hd
  have he := Diff.combo (x := x) (D := D) (fun i => (hD i).1) (fun i => d (t i))
  refine congrFun (h.uniq hd he ?_)
  intro j
  simp [(hD _).2, apply_ite x, ite_mul]

end Cut62
end

section
namespace Cut62
open MvPolynomial
variable {R A B k : Type} [CommRing R] [CommRing A] [CommRing B] [Field k]
variable {ι κ : Type}

theorem loc_et (s : A) : (algebraMap A (Localization.Away s)).Etale :=
  RingHom.etale_algebraMap.mpr (.of_isLocalizationAway s)

theorem std_coord (u : R →+* A) (hu : u.Smooth) (x : A →+* k) :
    ∃ s : A, x s ≠ 0 ∧ ∃ (n : ℕ) (t : Fin n → Localization.Away s),
      Coord ((algebraMap A _).comp u) t := by
  let := u.toAlgebra
  have : Algebra.Smooth R A := hu
  have : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  obtain ⟨s, hs, h⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R (RingHom.ker x)
  have h' : (algebraMap R (Localization.Away s)).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr h
  obtain ⟨n,g,hg,he⟩ := h'.exists_etale_mvPolynomial
  refine ⟨s,hs,n,fun i => g (X i),?_⟩
  have h1 := (Coord.poly R (Fin n)).extEt _ he
  rw [hg,IsScalarTower.algebraMap_eq R A (Localization.Away s)] at h1
  exact h1

theorem Coord.reindex {u : R →+* A} {t : ι → A} (h : Coord u t) (e : ι ≃ κ) :
    Coord u (fun i => t (e.symm i)) := by
  intro B _ y v
  obtain ⟨d,⟨hd,ht⟩,hu⟩ := h B y (fun i => v (e i))
  refine ⟨d, ⟨hd,fun i => by simpa using ht (e.symm i)⟩, ?_⟩
  rintro d' ⟨hd',ht'⟩
  exact hu d' ⟨hd',fun i => by simpa using ht' (e i)⟩

def Kills (u : R →+* A) (x : A →+* k) (t : ι → A) : Prop :=
  ∀ d : A → k, Diff u x d → (∀ i, d (t i) = 0) → ∀ a, d a = 0

theorem Coord.change {u : R →+* A} {t : ι → A} [Fintype ι] (h : Coord u t)
    (x : A →+* k) (s : ι → A) (hs : Kills u x s) :
    ∃ r : A, x r ≠ 0 ∧ Coord ((algebraMap A (Localization.Away r)).comp u)
      (fun i => algebraMap A (Localization.Away r) (s i)) := by
  classical
  obtain ⟨D,hD,ht,hf⟩ := h.frame
  let M := Matrix.of (fun i j => D j (s i))
  have he (B : Type) [CommRing B] (g : A →+* B) (d : A → B) (hd : Diff u g d) :
      (M.map g).mulVec (fun j => d (t j)) = fun i => d (s i) :=
    funext fun i => (hf B g d hd (s i)).symm
  have hk : Function.Injective (M.map x).mulVec := by
    apply (injective_iff_map_eq_zero (M.map x).mulVecLin).mpr
    intro v hv
    obtain ⟨d,⟨hd,hv'⟩,_⟩ := h k x v
    have hvt : (fun j => d (t j)) = v := funext hv'
    have h0 : (fun i => d (s i)) = 0 := by rw [← he k x d hd, hvt]; exact hv
    exact funext fun j => (hv' j).symm.trans (hs d hd (congrFun h0) (t j))
  have hr : x M.det ≠ 0 := by
    rw [RingHom.map_det, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.mulVec_injective_iff_isUnit.mp hk
  refine ⟨M.det, hr, ?_⟩
  let l := algebraMap A (Localization.Away M.det)
  intro B _ y v
  have hu : IsUnit ((M.map (y.comp l)).det) := by
    change IsUnit (((y.comp l).mapMatrix M).det)
    rw [← RingHom.map_det, RingHom.comp_apply]
    exact (IsLocalization.Away.algebraMap_isUnit M.det).map y
  have hi := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hi v
  obtain ⟨d,⟨hd,hdw⟩,huniq⟩ := (h.extEt l (loc_et _)) B y w
  have hd' := hd.pre u l (fun _ => rfl)
  have h1 := he B (y.comp l) _ hd'
  change (M.map (y.comp l)).mulVec (fun j => d (l (t j))) = fun i => d (l (s i)) at h1
  rw [funext hdw,hw] at h1
  refine ⟨d,⟨hd,congrFun h1.symm⟩,?_⟩
  rintro d' ⟨hD',hsv⟩
  have h2 := he B (y.comp l) _ (hD'.pre u l (fun _ => rfl))
  apply huniq
  refine ⟨hD',congrFun (Matrix.mulVec_injective_of_isUnit hi ?_)⟩
  exact h2.trans ((funext hsv).trans hw.symm)

end Cut62
end

section
namespace Cut62
variable {R A B k : Type} [CommRing R] [CommRing A] [CommRing B] [Field k]
variable {ι τ : Type}

theorem Coord.select {u : R →+* A} {n : ℕ} {t : Fin n → A} (h : Coord u t)
    (x : A →+* k) (s : τ → A) (hs : Kills u x s) :
    ∃ a : Fin n → τ, Function.Injective a ∧ Kills u x (s ∘ a) := by
  classical
  obtain ⟨D,hD,ht,hf⟩ := h.frame
  let P : τ → Module.Dual k (Fin n → k) := fun a => {
    toFun := fun v => ∑ i, x (D i (s a)) * v i
    map_add' := by intro v w; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro r v
      simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring }
  have hp : Submodule.span k (Set.range P) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun v hv => ?_
    by_contra! hn
    have hz := hs _ (Diff.combo (x := x) hD v) (fun i => hn (P i) ⟨i,rfl⟩)
    exact hv (funext fun i => by simpa [ht,apply_ite x,ite_mul] using hz (t i))
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' k P
  rw [hp] at hsp
  let b := Module.Basis.mk hli hsp.ge
  have : Finite κ := Module.Finite.finite_basis b
  let _ : Fintype κ := Fintype.ofFinite κ
  let e : Fin n ≃ κ := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq, Module.finrank_pi])
  refine ⟨a ∘ e,ha.comp e.injective,?_⟩
  intro d hd hd0
  apply hs d hd
  let v : Fin n → k := fun i => d (t i)
  have hz (j : κ) : (P (a j)) v = 0 := by
    obtain ⟨i,rfl⟩ := e.surjective j
    exact (hf k x d hd (s (a (e i)))).symm.trans (hd0 i)
  intro i
  rw [hf k x d hd]
  change P i v = 0
  have hi : P i ∈ Submodule.span k (Set.range (P ∘ a)) := by rw [hsp]; trivial
  generalize P i = q at hi ⊢
  induction hi using Submodule.span_induction with
  | mem _ h => obtain ⟨j,rfl⟩ := h; exact hz j
  | zero => rfl
  | add _ _ _ _ h1 h2 => simp [h1,h2]
  | smul c _ _ h => simp [h]

theorem split_family {n : ℕ} (a : Fin n → τ ⊕ ι) (ha : Function.Injective a)
    (hc : ∀ i, ∃ j, a j = Sum.inr i) :
    ∃ (σ : Type) (_ : Fintype σ) (b : σ → τ) (e : σ ⊕ ι ≃ Fin n),
      (∀ j, a (e (.inl j)) = .inl (b j)) ∧ (∀ i, a (e (.inr i)) = .inr i) := by
  classical
  choose f hf using hc
  have hi : Function.Injective f := fun i j h => Sum.inr.inj (by rw [← hf, ← hf,h])
  let σ := ((Set.range f)ᶜ : Set (Fin n))
  have ht (j : σ) : ∃ t, a j.val = Sum.inl t := by
    cases h : a j.val with
    | inl t => exact ⟨t,rfl⟩
    | inr i => exact (j.property ⟨i,ha ((hf i).trans h.symm)⟩).elim
  choose b hb using ht
  let e := ((Equiv.sumComm σ ι).trans
    (Equiv.sumCongr (Equiv.ofInjective f hi) (Equiv.refl σ))).trans
    (Equiv.Set.sumCompl (Set.range f))
  exact ⟨σ,inferInstance,b,e,hb,hf⟩

theorem pick {u : R →+* A} {n : ℕ} {t : Fin n → A} (h : Coord u t)
    (x : A →+* k) (s : τ → A) (v : ι → A) (hs : Kills u x (Sum.elim s v))
    (hv : ∀ i, ∃ d : A → k, Diff u x d ∧ (∀ j, d (s j) = 0) ∧
      d (v i) ≠ 0 ∧ ∀ l, l ≠ i → d (v l) = 0) :
    ∃ (σ : Type) (_ : Fintype σ) (b : σ → τ) (r : A), x r ≠ 0 ∧
      Coord ((algebraMap A (Localization.Away r)).comp u)
        (fun i => algebraMap A (Localization.Away r) (Sum.elim (s ∘ b) v i)) := by
  classical
  obtain ⟨a,ha,hj⟩ := h.select x _ hs
  have hc (i : ι) : ∃ j, a j = Sum.inr i := by
    by_contra! hn
    obtain ⟨d,hd,hs0,hv1,hv0⟩ := hv i
    refine hv1 (hj d hd ?_ _)
    intro j
    rw [Function.comp_apply]
    cases e : a j with
    | inl z => exact hs0 z
    | inr l => exact hv0 l (by rintro rfl; exact hn j e)
  obtain ⟨σ,hσ,b,e,he,he'⟩ := split_family a ha hc
  obtain ⟨r,hr,hc'⟩ := h.change x _ hj
  refine ⟨σ,hσ,b,r,hr,?_⟩
  have ht := hc'.reindex e.symm
  have heq : (fun i => algebraMap A (Localization.Away r) ((Sum.elim s v ∘ a) (e i))) =
      (fun i => algebraMap A (Localization.Away r) (Sum.elim (s ∘ b) v i)) := by
    funext i
    cases i <;> simp [he,he']
  rw [← heq]
  exact ht

end Cut62
end

section
namespace Cut62
open Ram58 MvPolynomial
variable {U A B W k : Type} [CommRing U] [CommRing A] [CommRing B] [CommRing W] [Field k]
variable {ι : Type}

theorem descend (p : A →+* W) (hp : Function.Surjective p) (g : A →+* B)
    (h : ∀ a, p a = 0 → g a = 0) : ∃ G : W →+* B, ∀ a, G (p a) = g a :=
  ⟨p.liftOfSurjective hp ⟨g,fun a ha => h a ha⟩,p.liftOfSurjective_comp_apply hp _⟩

theorem jet_et (q : A →+* W) (hq : q.Etale) (x : W →+* k)
    (g : A →+* Dual k) (he : ∀ a, (g a).re = x (q a)) :
    ∃! G : W →+* Dual k, (∀ a, G (q a) = g a) ∧ (∀ w, (G w).re = x w) := by
  refine lift_et q hq (line k) (fun b => ⟨⟨b,0⟩,rfl⟩) ?_ g x (fun a => (he a).symm)
  intro s t hs ht
  change s.re = 0 at hs
  change t.re = 0 at ht
  ext <;> simp [hs,ht]

def tagged (p : A →+* W) (z : MvPolynomial ι B →+* W) :=
  {a : A // ∃ b, p a = z (C b)}

theorem tag_kill (u : U →+* A) (p : A →+* W) (hp : Function.Surjective p)
    (J : Ideal (MvPolynomial ι B)) (q : (MvPolynomial ι B ⧸ J) →+* W) (hq : q.Etale)
    (x : W →+* k) (t : ι → A)
    (ht : ∀ i, p (t i) = q (Ideal.Quotient.mk J (X i))) :
    let z := q.comp (Ideal.Quotient.mk J)
    Kills u (x.comp p) (Sum.elim (fun j : tagged p z => j.val) t) := by
  intro z d hd hv
  obtain ⟨G,hG⟩ := descend p hp hd.jet (by
    intro a ha
    apply QuadraticAlgebra.ext
    · exact (show x (p a) = 0 by rw [ha,map_zero])
    · exact hv (.inl ⟨a,0,by rw [ha,map_zero,map_zero]⟩))
  let Y := (inc (0:k) 0).comp x
  have he : G.comp z = Y.comp z := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
    · obtain ⟨a,ha⟩ := hp (z (C b))
      change G (z (C b)) = Y (z (C b))
      rw [← ha,hG]
      exact QuadraticAlgebra.ext rfl (hv (.inl ⟨a,b,ha⟩))
    · have ht' : p (t i) = z (X i) := ht i
      change G (z (X i)) = Y (z (X i))
      rw [← ht',hG]
      exact QuadraticAlgebra.ext rfl (hv (.inr i))
  have hY : G = Y := by
    refine (jet_et q hq x (Y.comp q) (fun _ => rfl)).unique ⟨?_,?_⟩ ⟨fun _ => rfl,fun _ => rfl⟩
    · intro a
      obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective a
      exact RingHom.congr_fun he s
    · intro w
      obtain ⟨a,rfl⟩ := hp w
      rw [hG]
      rfl
  intro a
  exact congrArg QuadraticAlgebra.im ((hG a).symm.trans (RingHom.congr_fun hY (p a)))

theorem tag_dirs (u : U →+* A) (p : A →+* W)
    (J : Ideal (MvPolynomial ι B)) (q : (MvPolynomial ι B ⧸ J) →+* W) (hq : q.Etale)
    (x : W →+* k) (t : ι → A)
    (ht : ∀ i, p (t i) = q (Ideal.Quotient.mk J (X i))) :
    let z := q.comp (Ideal.Quotient.mk J)
    (∀ r, ∃ b, p (u r) = z (C b)) → J ≤ (RingHom.ker (x.comp z))^2 →
    ∀ i, ∃ d : A → k, Diff u (x.comp p) d ∧ (∀ j : tagged p z, d j.val = 0) ∧
      d (t i) ≠ 0 ∧ ∀ l, l ≠ i → d (t l) = 0 := by
  classical
  intro z hu hJ i
  obtain ⟨d,⟨hd,hv⟩,_⟩ := Coord.poly B ι k (x.comp z) (fun l => if l = i then 1 else 0)
  have hker : J ≤ RingHom.ker hd.jet := by
    apply hJ.trans
    rw [sq]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    change hd.jet (a*b) = 0
    rw [map_mul]
    change x (z a) = 0 at ha
    change x (z b) = 0 at hb
    ext <;> simp [Diff.jet,ha,hb]
  let g := Ideal.Quotient.lift J hd.jet (fun a ha => hker ha)
  obtain ⟨G,⟨hG,hGx⟩,_⟩ := jet_et q hq x g (by
    intro a
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl)
  have hg (a) : G (z a) = hd.jet a := hG (Ideal.Quotient.mk J a)
  have hs (a) (h : ∃ b, p a = z (C b)) : (G (p a)).im = 0 := by
    obtain ⟨b,hb⟩ := h
    rw [hb,hg]
    exact hd.base b
  have hl (l) : (G (p (t l))).im = if l = i then 1 else 0 := by
    rw [show p (t l) = z (X l) from ht l,hg]
    exact hv l
  refine ⟨fun a => (G (p a)).im,⟨?_,?_,fun r => hs _ (hu r)⟩,
    fun j => hs _ j.property,?_,?_⟩
  · intro a b; simp
  · intro a b; simp [hGx]
  · simpa using (show (G (p (t i))).im ≠ 0 by simp [hl])
  · intro l h; exact (hl l).trans (ite_eq_right h)

end Cut62
end

section
namespace Cut62

open MvPolynomial
variable {U A B W k : Type} [CommRing U] [CommRing A] [CommRing B] [CommRing W] [Field k]
variable {ι τ : Type}

theorem loc_pt (x : A →+* k) (s : A) (hs : x s ≠ 0) :
    ∃ y : Localization.Away s →+* k, y.comp (algebraMap A _) = x :=
  ⟨IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hs),
    RingHom.ext (IsLocalization.Away.lift_eq s (isUnit_iff_ne_zero.mpr hs))⟩

theorem adapt (u : U →+* A) (hu : u.Smooth) (x : A →+* k) (s : τ → A) (v : ι → A)
    (hs : Kills u x (Sum.elim s v))
    (hv : ∀ i, ∃ d : A → k, Diff u x d ∧ (∀ j, d (s j) = 0) ∧
      d (v i) ≠ 0 ∧ ∀ l, l ≠ i → d (v l) = 0) :
    ∃ (σ : Type) (_ : Fintype σ) (b : σ → τ) (Y : Type) (_ : CommRing Y)
      (α : A →+* Y) (y : Y →+* k), α.Etale ∧ y.comp α = x ∧
      Coord (α.comp u) (fun i => α (Sum.elim (s ∘ b) v i)) := by
  obtain ⟨r,hr,n,t,ht⟩ := std_coord u hu x
  obtain ⟨y,hy⟩ := loc_pt x r hr
  let j := algebraMap A (Localization.Away r)
  have he : j.Etale := loc_et r
  have hs' : Kills (j.comp u) y (Sum.elim (j ∘ s) (j ∘ v)) := by
    intro D hD h0
    have hp := hD.pre u j (fun _ => rfl)
    rw [show y.comp j = x from hy] at hp
    have hzero := hs _ hp (by intro i; cases i with
      | inl a => exact h0 (.inl a)
      | inr a => exact h0 (.inr a))
    have heq := (Diff.extend u j he y _ (diff_zero _ _)).unique
      ⟨hD,hzero⟩ ⟨diff_zero _ _,fun _ => rfl⟩
    exact congrFun heq
  have hv' (i) : ∃ D, Diff (j.comp u) y D ∧ (∀ l, D ((j ∘ s) l) = 0) ∧
      D ((j ∘ v) i) ≠ 0 ∧ ∀ l, l ≠ i → D ((j ∘ v) l) = 0 := by
    obtain ⟨d,hd,hs0,h1,h0⟩ := hv i
    rw [← show y.comp j = x from hy] at hd
    obtain ⟨D,⟨hD,hj⟩,_⟩ := Diff.extend u j he y d hd
    exact ⟨D,hD,fun l => (hj _).trans (hs0 l),fun h => h1 ((hj _).symm.trans h),
      fun l hl => (hj _).trans (h0 l hl)⟩
  obtain ⟨σ,hσ,b,w,hw,hc⟩ := pick ht y _ _ hs' hv'
  obtain ⟨z,hz⟩ := loc_pt y w hw
  let l := algebraMap (Localization.Away r) (Localization.Away w)
  refine ⟨σ,hσ,b,Localization.Away w,inferInstance,l.comp j,z,
    et_comp he (loc_et w),?_,?_⟩
  · rw [← RingHom.comp_assoc,show z.comp l = y from hz]
    exact hy
  · have h : (fun i => l (Sum.elim ((j ∘ s) ∘ b) (j ∘ v) i)) =
        (fun i => (l.comp j) (Sum.elim (s ∘ b) v i)) := by
      funext i; cases i <;> rfl
    rw [← h]
    exact hc

theorem tag_chart (u : U →+* A) (hu : u.Smooth) (p : A →+* W) (hp : Function.Surjective p)
    (J : Ideal (MvPolynomial ι B)) (q : (MvPolynomial ι B ⧸ J) →+* W) (hq : q.Etale)
    (x : W →+* k) (t : ι → A)
    (ht : ∀ i, p (t i) = q (Ideal.Quotient.mk J (X i))) :
    let z := q.comp (Ideal.Quotient.mk J)
    (∀ r, ∃ b, p (u r) = z (C b)) → J ≤ (RingHom.ker (x.comp z))^2 →
    ∃ (σ : Type) (_ : Fintype σ) (s : σ → A) (c : σ → B)
      (Y : Type) (_ : CommRing Y) (α : A →+* Y) (y : Y →+* k),
      α.Etale ∧ y.comp α = x.comp p ∧ (∀ j, p (s j) = z (C (c j))) ∧
      Coord (α.comp u) (fun i => α (Sum.elim s t i)) := by
  intro z hc hJ
  obtain ⟨σ,hσ,b,Y,hY,α,y,hα,hy,hc'⟩ :=
    adapt u hu (x.comp p) _ t (tag_kill u p hp J q hq x t ht)
      (tag_dirs u p J q hq x t ht hc hJ)
  choose c h using fun j => (b j).property
  exact ⟨σ,hσ,fun j => (b j).val,c,Y,hY,α,y,hα,hy,h,hc'⟩

end Cut62
end

section
namespace Cut62
open MvPolynomial
variable {U A B W k : Type} [CommRing U] [CommRing A] [CommRing B] [CommRing W] [Field k]
variable {ι σ : Type}

theorem mv_sm (U ι : Type) [CommRing U] [Finite ι] :
    (C : U →+* MvPolynomial ι U).Smooth :=
  RingHom.smooth_algebraMap.mpr (inferInstance : Algebra.Smooth U _)

theorem nest {u : U →+* A} (hu : u.Smooth) [Finite σ] [Finite ι] (s : σ → A)
    (t : ι → A) (h : Coord u (Sum.elim s t)) :
    (eval₂Hom (eval₂Hom u s) t).Etale := by
  let M := (sumAlgEquiv U ι σ).symm.toRingEquiv.toRingHom
  have hM : M.Etale := RingHom.Etale.of_bijective (sumAlgEquiv U ι σ).symm.bijective
  let N := eval₂Hom u (Sum.elim t s)
  have hN : N.Etale := by
    have he := h.reindex (Equiv.sumComm σ ι)
    rw [show (fun i => Sum.elim s t ((Equiv.sumComm σ ι).symm i)) = Sum.elim t s by
      funext i; cases i <;> rfl] at he
    exact he.et hu
  have he : N.comp M = eval₂Hom (eval₂Hom u s) t := by
    apply MvPolynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext <;> intro i <;> simp [N,M]
    · intro i; simp [N,M]
  exact he ▸ et_comp hM hN

abbrev sliceIdeal (t : ι → A) : Ideal A := Ideal.span (Set.range t)
abbrev sl (t : ι → A) := Ideal.Quotient.mk (sliceIdeal t)
theorem sl_kill (t : ι → A) (i : ι) : sl t (t i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

theorem sl_lift (t : ι → A) (x : A →+* B) (h : ∀ i, x (t i) = 0) :
    ∃ y : (A ⧸ sliceIdeal t) →+* B, ∀ a, y (sl t a) = x a := by
  have hker : sliceIdeal t ≤ RingHom.ker x :=
    Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  exact ⟨Ideal.Quotient.lift _ x (fun _ ha => hker ha),fun _ => rfl⟩

theorem sl_lift_ext (t : ι → A) {x y : (A ⧸ sliceIdeal t) →+* B}
    (h : ∀ a, x (sl t a) = y (sl t a)) : x = y :=
  RingHom.ext (fun a => by obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a; exact h b)

theorem sl_et [Finite ι] (J : Ideal (MvPolynomial ι B))
    (hJ : J ≤ RingHom.ker (constantCoeff : MvPolynomial ι B →+* B))
    (q : (MvPolynomial ι B ⧸ J) →+* W) (hq : q.Etale) :
    let z := q.comp (Ideal.Quotient.mk J)
    let t := fun i => z (X i)
    ((sl t).comp (z.comp C)).Etale := by
  intro z t
  let ρ := Ideal.Quotient.lift J constantCoeff (fun _ ha => hJ ha)
  have hρ : ∀ a, sl t (q a) = sl t (z (C (ρ a))) := by
    have he : (sl t).comp z = ((sl t).comp (z.comp C)).comp constantCoeff := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp
      · change sl t (t i) = _
        rw [sl_kill]
        simp
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact RingHom.congr_fun he b
  have hπ : (sl t).FinitePresentation := by
    refine RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective ?_
    rw [sl, Ideal.mk_ker]
    exact Submodule.fg_span (Set.finite_range _)
  have hfp : ((sl t).comp (z.comp C)).FinitePresentation := by
    refine RingHom.FinitePresentation.of_comp_finiteType ρ ?_ ?_
    · rw [show (((sl t).comp (z.comp C)).comp ρ) = (sl t).comp q from
        RingHom.ext (fun a => (hρ a).symm)]
      exact hπ.comp (et_sm hq).finitePresentation
    · apply RingHom.FiniteType.of_surjective
      exact fun b => ⟨Ideal.Quotient.mk J (C b),by change constantCoeff (C b) = b; simp⟩
  refine Ram58.et_of_lift _ hfp ?_
  intro D E _ _ π hs h2 b f hc
  have hh (a) : f (sl t (q a)) = π (b (ρ a)) := by rw [hρ]; exact hc (ρ a)
  obtain ⟨g,⟨hg,hgπ⟩,hu⟩ := Ram58.lift_et q hq π hs h2 (b.comp ρ) (f.comp (sl t)) hh
  have hg0 (i) : g (t i) = 0 := by
    change g (q (Ideal.Quotient.mk J (X i))) = _
    rw [hg]
    change b (constantCoeff (X i)) = _
    simp
  obtain ⟨G,hG⟩ := sl_lift t g hg0
  have hGb (a : B) : G (sl t (z (C a))) = b a := by
    rw [hG]
    change g (q (Ideal.Quotient.mk J (C a))) = _
    rw [hg]
    change b (constantCoeff (C a)) = _
    simp
  refine ⟨G,⟨hGb,?_⟩,?_⟩
  · intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (congrArg π (hG a)).trans (hgπ a)
  · rintro F ⟨hF,hFπ⟩
    have he : F.comp (sl t) = g := by
      refine hu _ ⟨fun a => ?_,fun a => hFπ (sl t a)⟩
      change F (sl t (q a)) = _
      rw [hρ]
      exact hF (ρ a)
    exact sl_lift_ext t fun a => (RingHom.congr_fun he a).trans (hG a).symm

theorem sl_et_free [Finite ι] (i : B →+* A) (s : ι → A)
    (he : (eval₂Hom i s).Etale) : ((sl s).comp i).Etale := by
  let J : Ideal (MvPolynomial ι B) := ⊥
  let q := Ideal.Quotient.lift J (eval₂Hom i s) (fun a ha => by
    have h : a = 0 := Ideal.mem_bot.mp ha
    rw [h,map_zero])
  let e := RingEquiv.quotientBot (MvPolynomial ι B)
  have he' : e.toRingHom.Etale := RingHom.Etale.of_bijective e.bijective
  have hq : q.Etale := by
    have h : q = (eval₂Hom i s).comp e.toRingHom := by
      apply RingHom.ext
      intro a
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
      rfl
    rw [h]; exact et_comp he' he
  have H := sl_et J bot_le q hq
  change ((sl (fun j => eval₂Hom i s (X j))).comp ((eval₂Hom i s).comp C)).Etale at H
  rw [show (eval₂Hom i s).comp C = i from RingHom.ext (eval₂Hom_C _ _),
    show (fun j => eval₂Hom i s (X j)) = s from funext (eval₂Hom_X' _ _)] at H
  exact H

end Cut62
end

section
namespace Cut62
variable {U A B : Type} [CommRing U] [CommRing A] [CommRing B]

theorem free_diff [Algebra U A] (D : Derivation U A A) :
    Diff (algebraMap U A) (RingHom.id A) D where
  add a b := map_add D a b
  mul a b := by rw [D.leibniz]; simp [mul_comm]
  base u := D.map_algebraMap u

theorem diff_frame (U A : Type) [CommRing U] [CommRing A] [Algebra U A]
    [Algebra.Smooth U A] :
    ∃ (m : ℕ) (D : Fin m → Derivation U A A),
      ∀ (B : Type) [CommRing B] (x : A →+* B) (d : A → B), Diff (algebraMap U A) x d →
      ∃ c : Fin m → B, (∀ a, d a = ∑ i, x (D i a) * c i) ∧
       ∀ (b : B), (∀ a, b*d a = 0) → ∀ i, b*c i = 0 := by
  classical
  obtain ⟨m,v,hv⟩ := Module.Finite.exists_fin (R := A) (M := KaehlerDifferential U A)
  obtain ⟨e,he⟩ := (Fintype.linearCombination A v).exists_rightInverse_of_surjective
    (by rw [Fintype.range_linearCombination,hv])
  let T := KaehlerDifferential.D U A
  let D := fun i : Fin m => ((LinearMap.proj i).comp e).compDer T
  refine ⟨m,D,?_⟩
  intro B _ x d hd
  let := x.toAlgebra
  let := (x.comp (algebraMap U A)).toAlgebra
  have : IsScalarTower U A B := IsScalarTower.of_algebraMap_eq' rfl
  let L := (Diff.mkDer (B := B) (R := U) (A := A) hd).liftKaehlerDifferential
  have hL (a) : L (T a) = d a := Derivation.liftKaehlerDifferential_comp_D _ _
  refine ⟨fun i => L (v i),?_,?_⟩
  · intro a
    have h : (∑ i, D i a • v i) = T a := by
      change Fintype.linearCombination A v (e (T a)) = _
      exact LinearMap.congr_fun he (T a)
    rw [← hL,← h,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,Algebra.smul_def]
    rfl
  · intro b hb i
    have hi : v i ∈ Submodule.span A (Set.range T) := by
      rw [show Submodule.span A (Set.range T) = ⊤ from
        KaehlerDifferential.span_range_derivation U A]
      trivial
    change b * L (v i) = 0
    generalize v i = z at hi ⊢
    induction hi using Submodule.span_induction with
    | mem _ h => obtain ⟨a,rfl⟩ := h; rw [hL,hb]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add,mul_add,h1,h2,zero_add]
    | smul c z _ h => rw [map_smul,Algebra.smul_def,mul_left_comm,h,mul_zero]

def grad (u : U →+* A) (f : A) : Ideal A :=
  Ideal.span {a | ∃ d : A → A, Diff u (RingHom.id A) d ∧ a = d f}

theorem grad_eq [Algebra U A] (f : A) :
    grad (algebraMap U A) f = Ideal.span (Set.range (fun D : Derivation U A A => D f)) := by
  apply congrArg Ideal.span
  ext a
  exact ⟨fun ⟨d,hd,h⟩ => ⟨Diff.mkDer (B := A) hd,h.symm⟩,
    fun ⟨D,h⟩ => ⟨D,free_diff D,h.symm⟩⟩

theorem grad_test {u : U →+* A} (hu : u.Smooth) (x : A →+* B) {d : A → B} (hd : Diff u x d)
    (f : A) : d f ∈ (grad u f).map x := by
  let := u.toAlgebra
  have : Algebra.Smooth U A := hu
  obtain ⟨m,D,hD⟩ := diff_frame U A
  obtain ⟨c,hc,_⟩ := hD B x d hd
  rw [hc]
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem x (Ideal.subset_span ⟨_,free_diff (D i),rfl⟩)))

theorem grad_et {u : U →+* A} (hu : u.Smooth) {v : A →+* B} (hv : v.Etale) (f : A) :
    grad (v.comp u) (v f) = (grad u f).map v := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨d,hd,rfl⟩
    exact grad_test hu v (hd.pre u v (fun _ => rfl)) f
  · unfold grad
    rw [Ideal.map_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨_,⟨d,hd,rfl⟩,rfl⟩
    obtain ⟨D,⟨hD,hDv⟩,_⟩ := Diff.extend u v hv (RingHom.id B) _ (hd.post v)
    exact Ideal.subset_span ⟨D,hD,(hDv f).symm⟩

end Cut62
end

section
namespace Cut62
noncomputable section
variable {U A B ι : Type} [CommRing U] [CommRing A] [CommRing B] {e : ℕ}

def matD (t : Vars ι e → A) (j : Fin e) : A :=
  let v := fun a : Fin 6 => t (.inr (j,a))
  (!![v 0,v 3,v 4; v 3,v 1,v 5; v 4,v 5,v 2] : Matrix (Fin 3) (Fin 3) A).det

def cof (t : Vars ι e → A) (j : Fin e) (a : Fin 6) : A :=
  let v := fun a : Fin 6 => t (.inr (j,a))
  ![v 1 * v 2 - v 5 ^ 2, v 0 * v 2 - v 4 ^ 2, v 0 * v 1 - v 3 ^ 2,
    2 * (v 4 * v 5 - v 2 * v 3), 2 * (v 3 * v 5 - v 1 * v 4),
    2 * (v 3 * v 4 - v 0 * v 5)] a

def coneI (t : Vars ι e → A) : Ideal A :=
  Ideal.span (Set.range (fun l : Fin e × Fin 6 => cof t l.1 l.2))

open MvPolynomial

private def symAt (t : Vars ι e → A) (j : Fin e) : Matrix (Fin 3) (Fin 3) A :=
  let v := fun a : Fin 6 => t (.inr (j,a))
  !![v 0,v 3,v 4; v 3,v 1,v 5; v 4,v 5,v 2]

private theorem symAt_map (u : MvPolynomial (Vars ι e) B →+* A)
    (t : Vars ι e → A) (ht : ∀ i, u (X i) = t i) (j : Fin e) :
    u.mapMatrix (symMat B ι e j) = symAt t j := by
  ext a b
  fin_cases a <;> fin_cases b <;> exact ht _

private theorem symJ_image (u : MvPolynomial (Vars ι e) B →+* A)
    (t : Vars ι e → A) (ht : ∀ i, u (X i) = t i) :
    (symJ B ι e).map u = Ideal.span {y | ∃ (j : Fin e) (a b : Fin 3),
        y = (symAt t j).adjugate a b} := by
  have he (j : Fin e) (a b : Fin 3) :
      u ((symMat B ι e j).adjugate a b) = (symAt t j).adjugate a b := by
    change u.mapMatrix (symMat B ι e j).adjugate a b = _
    rw [RingHom.map_adjugate, symAt_map u t ht]
  rw [symJ, Ideal.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨z,⟨j,a,b,rfl⟩,rfl⟩
    exact ⟨j,a,b,he j a b⟩
  · rintro ⟨j,a,b,rfl⟩
    exact ⟨_,⟨j,a,b,rfl⟩,he j a b⟩

theorem symJ_map (v : B →+* A) (ι : Type) (e : ℕ) :
    symJ A ι e = (symJ B ι e).map (MvPolynomial.map v) :=
  (symJ_image (MvPolynomial.map v) (X : Vars ι e → MvPolynomial (Vars ι e) A)
    (fun i => MvPolynomial.map_X v i)).symm

theorem symD_eval (v : B →+* A) (t : Vars ι e → A) (j : Fin e) :
    eval₂Hom v t (symD B ι e j) = matD t j := by
  rw [symD, RingHom.map_det, symAt_map _ t (eval₂Hom_X' v t)]
  rfl

private theorem cof_mem_det (t : Vars ι e → A) (j : Fin e) (a : Fin 6) :
    cof t j a ∈ coneI t := Ideal.subset_span ⟨(j,a),rfl⟩

theorem coneI_sq (t : Vars ι e → A) (I : Ideal A) (h : ∀ l : Fin e × Fin 6, t (.inr l) ∈ I) :
    coneI t ≤ I ^ 2 := by
  rw [coneI, Ideal.span_le, pow_two]
  rintro _ ⟨⟨j,a⟩,rfl⟩
  have hp (b c d f : Fin 6) :
      t (.inr (j,b)) * t (.inr (j,c)) - t (.inr (j,d)) * t (.inr (j,f)) ∈ I*I :=
    (I*I).sub_mem (Ideal.mul_mem_mul (h _) (h _)) (Ideal.mul_mem_mul (h _) (h _))
  fin_cases a <;> simp [cof, pow_two] <;>
    first | exact hp _ _ _ _ | exact (I*I).mul_mem_left _ (hp _ _ _ _)

theorem matD_mem (t : Vars ι e → A) (j : Fin e) : matD t j ∈ coneI t := by
  let v (a : Fin 6) := t (.inr (j,a))
  have he : matD t j = v 0 * cof t j 0 + v 1 * cof t j 1 -
      v 2 * cof t j 2 + v 3 * cof t j 3 := by
    simp [matD, cof, v, Matrix.det_fin_three]
    ring
  rw [he]
  exact Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (cof_mem_det _ _ _)) (Ideal.mul_mem_left _ _ (cof_mem_det _ _ _)))
    (Ideal.mul_mem_left _ _ (cof_mem_det _ _ _))) (Ideal.mul_mem_left _ _ (cof_mem_det _ _ _))

theorem matD_diff (u : U →+* A) (x : A →+* B) (d : A → B) (hd : Diff u x d)
    (t : Vars ι e → A) (j : Fin e) :
    d (matD t j) = ∑ l : Fin 6, x (cof t j l) * d (t (.inr (j,l))) := by
  simp [matD, Matrix.det_fin_three, cof, Fin.sum_univ_succ, hd.add, hd.sub, hd.mul, map_ofNat]
  ring

theorem cof_diff_zero (u : U →+* A) (x : A →+* B) (d : A → B) (hd : Diff u x d)
    (t : Vars ι e → A) (h : ∀ l : Fin e × Fin 6, x (t (.inr l)) = 0)
    (j : Fin e) (a : Fin 6) : d (cof t j a) = 0 := by
  fin_cases a <;> simp [cof, hd.sub, hd.mul, h, pow_two]

set_option maxHeartbeats 800000 in
theorem symJ_eval (h2 : IsUnit (2 : A)) (v : B →+* A) (t : Vars ι e → A) :
    (symJ B ι e).map (eval₂Hom v t) = coneI t := by
  rw [symJ_image _ t (eval₂Hom_X' v t)]
  let I := Ideal.span {y | ∃ (j : Fin e) (a b : Fin 3), y = (symAt t j).adjugate a b}
  have ha (j : Fin e) (a b : Fin 3) : (symAt t j).adjugate a b ∈ I :=
    Ideal.subset_span ⟨j,a,b,rfl⟩
  have hdiv (z : A) (hz : 2 * z ∈ coneI t) : z ∈ coneI t := by
    obtain ⟨c,hc⟩ := isUnit_iff_exists_inv'.mp h2
    simpa only [← mul_assoc, hc, one_mul] using (coneI t).mul_mem_left c hz
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j,a,b,rfl⟩
    change (symAt t j).adjugate a b ∈ coneI t
    fin_cases a <;> fin_cases b
    · simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using cof_mem_det t j 0
    · apply hdiv
      simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using cof_mem_det t j 3
    · apply hdiv
      simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using cof_mem_det t j 4
    · apply hdiv
      simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using cof_mem_det t j 3
    · simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using cof_mem_det t j 1
    · apply hdiv
      simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using cof_mem_det t j 5
    · apply hdiv
      simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using cof_mem_det t j 4
    · apply hdiv
      simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using cof_mem_det t j 5
    · simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using cof_mem_det t j 2
  · rw [coneI, Ideal.span_le]
    rintro _ ⟨⟨j,a⟩,rfl⟩
    change cof t j a ∈ I
    fin_cases a
    · simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using ha j 0 0
    · simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using ha j 1 1
    · simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using ha j 2 2
    · simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using I.mul_mem_left 2 (ha j 0 1)
    · simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using I.mul_mem_left 2 (ha j 0 2)
    · simpa [cof, symAt, Matrix.adjugate_fin_three, pow_two, sub_eq_add_neg, mul_comm, add_comm]
        using I.mul_mem_left 2 (ha j 1 2)

end
end Cut62
end

section
namespace Cut62

open Function
open scoped TensorProduct

variable {A L D V : Type} [CommRing A] [CommRing L] [CommRing D] [CommRing V]

def IsPush (i : D →+* A) (j : D →+* L) (u : A →+* V) (v : L →+* V) : Prop :=
  (∀ r, u (i r) = v (j r)) ∧
    ∀ (S : Type) [CommRing S] (φ : A →+* S) (ψ : L →+* S),
      (∀ r, φ (i r) = ψ (j r)) →
      ∃! g : V →+* S, (∀ a, g (u a) = φ a) ∧ (∀ b, g (v b) = ψ b)

theorem IsPush.hom_ext {i : D →+* A} {j : D →+* L} {u : A →+* V} {v : L →+* V}
    (h : IsPush i j u v) {S : Type} [CommRing S] {f g : V →+* S}
    (hu : ∀ a, f (u a) = g (u a)) (hv : ∀ b, f (v b) = g (v b)) : f = g :=
  (h.2 S (g.comp u) (g.comp v) (fun r => congrArg g (h.1 r))).unique
    ⟨hu,hv⟩ ⟨fun _ => rfl,fun _ => rfl⟩

theorem IsPush.surj {i : D →+* A} {j : D →+* L} {u : A →+* V} {v : L →+* V}
    (h : IsPush i j u v) {S : Type} [CommRing S] (e : S →+* V)
    (hu : ∀ a, u a ∈ e.range) (hv : ∀ b, v b ∈ e.range) : Surjective e := by
  obtain ⟨g, ⟨hg,hg'⟩, _⟩ := h.2 e.range (u.codRestrict e.range hu) (v.codRestrict e.range hv)
    (fun r => Subtype.ext (h.1 r))
  have he : e.range.subtype.comp g = RingHom.id V := h.hom_ext
    (fun a => congrArg Subtype.val (hg a)) (fun b => congrArg Subtype.val (hg' b))
  intro z
  have hz : (g z).val = z := RingHom.congr_fun he z
  exact hz ▸ (g z).property

private theorem tensor_is_push (D A L : Type) [CommRing D] [CommRing A] [CommRing L]
    [Algebra D A] [Algebra D L] :
    IsPush (algebraMap D A) (algebraMap D L) (algebraMap A (A ⊗[D] L))
      Algebra.TensorProduct.includeRight.toRingHom := by
  refine ⟨RingHom.congr_fun Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap, ?_⟩
  intro S _ φ ψ hc
  let := (φ.comp (algebraMap D A)).toAlgebra
  let f : A →ₐ[D] S := ⟨φ,fun _ => rfl⟩
  let g : L →ₐ[D] S := ⟨ψ,fun r => (hc r).symm⟩
  let e : A ⊗[D] L →ₐ[D] S := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hf (a : A) : e (algebraMap A (A ⊗[D] L) a) = φ a := by
    change e (a ⊗ₜ[D] (1 : L)) = f a
    simp [e]
  have hg (b : L) : e (Algebra.TensorProduct.includeRight b) = ψ b := by
    change e ((1 : A) ⊗ₜ[D] b) = g b
    simp [e]
  refine ⟨e.toRingHom, ⟨hf,hg⟩, ?_⟩
  rintro e' ⟨h₁,h₂⟩
  exact Algebra.TensorProduct.ringHom_ext
    (RingHom.ext fun a => (h₁ a).trans (hf a).symm)
    (RingHom.ext fun b => (h₂ b).trans (hg b).symm)

theorem pushout {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (u : A →+* B) (v : A →+* C) :
    ∃ (D : Type) (_ : CommRing D) (u' : B →+* D) (v' : C →+* D), IsPush u v u' v' := by
  let := u.toAlgebra
  let := v.toAlgebra
  exact ⟨B ⊗[A] C, inferInstance, _, _, tensor_is_push A B C⟩

theorem push_et (i : D →+* A) (j : D →+* L) (u : A →+* V) (v : L →+* V)
    (h : IsPush i j u v) (hj : j.Etale) : u.Etale := by
  let := i.toAlgebra
  let := j.toAlgebra
  let B := A ⊗[D] L
  let s := algebraMap A B
  let t : L →+* B := Algebra.TensorProduct.includeRight.toRingHom
  have ht : IsPush i j s t := tensor_is_push D A L
  have hs : s.Etale := RingHom.Etale.isStableUnderBaseChange.tensorProduct
    (R := D) (S := L) A hj
  obtain ⟨f, ⟨hf,hf'⟩, _⟩ := ht.2 V u v h.1
  obtain ⟨g, ⟨hg,hg'⟩, _⟩ := h.2 B s t ht.1
  have he : g.comp f = RingHom.id B := ht.hom_ext
    (fun a => (congrArg g (hf a)).trans (hg a)) (fun b => (congrArg g (hf' b)).trans (hg' b))
  have he' : f.comp g = RingHom.id V := h.hom_ext
    (fun a => (congrArg f (hg a)).trans (hf a)) (fun b => (congrArg f (hg' b)).trans (hf' b))
  have hb : Bijective f := ⟨(show LeftInverse g f from RingHom.congr_fun he).injective,
    (show RightInverse g f from RingHom.congr_fun he').surjective⟩
  rw [← show f.comp s = u from RingHom.ext hf]
  exact RingHom.Etale.stableUnderComposition s f hs (RingHom.Etale.of_bijective hb)

theorem push_ker {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (u : A →+* B) (v : A →+* C) (u' : B →+* D) (v' : C →+* D) (h : IsPush u v u' v')
    (hs : Surjective v) : Surjective u' ∧ RingHom.ker u' = (RingHom.ker v).map u := by
  constructor
  · apply h.surj u' (fun b => ⟨b,rfl⟩)
    intro c
    obtain ⟨a, rfl⟩ := hs c
    exact ⟨u a,h.1 a⟩
  · let I := (RingHom.ker v).map u
    let q := Ideal.Quotient.mk I
    have hk : RingHom.ker v ≤ RingHom.ker (q.comp u) :=
      fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem u ha)
    let g := v.liftOfSurjective hs ⟨q.comp u,hk⟩
    obtain ⟨f,⟨hf,_⟩,_⟩ := h.2 (B ⧸ I) q g
      (fun a => (v.liftOfSurjective_comp_apply hs ⟨q.comp u,hk⟩ a).symm)
    refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr ?_)
    · intro b hb
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact (hf b).symm.trans ((congrArg f (RingHom.mem_ker.mp hb)).trans (map_zero f))
    · intro a ha
      exact (h.1 a).trans ((congrArg v' (RingHom.mem_ker.mp ha)).trans (map_zero v'))


theorem glue {A L D W Z F : Type}
    [CommRing A] [CommRing L] [CommRing D] [CommRing W] [CommRing Z] [CommRing F]
    {k : Type} [Field k] (i : D →+* A) (j : D →+* L) (p : A →+* W) (p0 : L →+* Z)
    (a : F →+* W) (b : F →+* Z) (c : D →+* F)
    (hi : ∀ r, p (i r) = a (c r)) (hj : ∀ r, p0 (j r) = b (c r))
    (hp : Surjective p) (hp0 : Surjective p0) (he : j.Etale) (hb : b.Etale)
    (x : W →+* k) (y : Z →+* k) (hxy : ∀ r, x (a r) = y (b r)) :
    ∃ (V B : Type) (_ : CommRing V) (_ : CommRing B) (u : A →+* V) (v : L →+* V)
      (m : W →+* B) (n : Z →+* B) (w : V →+* B) (t : B →+* k),
      u.Etale ∧ m.Etale ∧ Surjective w ∧
      (∀ r, u (i r) = v (j r)) ∧ (∀ r, m (a r) = n (b r)) ∧
      (∀ r, w (u r) = m (p r)) ∧ (∀ r, w (v r) = n (p0 r)) ∧
      (∀ r, t (m r) = x r) ∧ (∀ r, t (n r) = y r) ∧
      IsPush i j u v ∧ IsPush a b m n := by
  obtain ⟨V,hV,u,v,h⟩ := pushout i j
  obtain ⟨B,hB,m,n,h'⟩ := pushout a b
  obtain ⟨w,⟨hw,hw'⟩,_⟩ := h.2 B (m.comp p) (n.comp p0) (fun r => by
    rw [RingHom.comp_apply, RingHom.comp_apply, hi, hj, h'.1])
  obtain ⟨t,⟨ht,ht'⟩,_⟩ := h'.2 k x y hxy
  refine ⟨V, B, hV, hB, u, v, m, n, w, t, push_et i j u v h he, push_et a b m n h' hb,
    h'.surj w ?_ ?_, h.1, h'.1, hw, hw', ht, ht', h, h'⟩
  · intro z
    obtain ⟨r,rfl⟩ := hp z
    exact ⟨u r,hw r⟩
  · intro z
    obtain ⟨r,rfl⟩ := hp0 z
    exact ⟨v r,hw' r⟩

end Cut62
end

section
namespace Cut62

open MvPolynomial

variable {A L D V ι : Type} [CommRing A] [CommRing L] [CommRing D] [CommRing V]

theorem IsPush.symm {i : D →+* A} {j : D →+* L} {u : A →+* V} {v : L →+* V}
    (h : IsPush i j u v) : IsPush j i v u := by
  refine ⟨fun r => (h.1 r).symm, ?_⟩
  intro B _ f g he
  obtain ⟨e,⟨hg,hf⟩,hu⟩ := h.2 B g f (fun r => (he r).symm)
  exact ⟨e,⟨hf,hg⟩,fun z hz => hu z hz.symm⟩

private theorem change_coeff {P Q : Type} [CommRing P] [CommRing Q]
    (i : D →+* A) (j : D →+* L) (u : A →+* V) (v : L →+* V)
    (h : IsPush i j u v) (t : ι → A)
    (p : P →+* A) (q : Q →+* V) (m : P →+* Q)
    (s : MvPolynomial ι D →+* P) (l : MvPolynomial ι L →+* Q)
    (hs : Function.Surjective s) (hl : Function.Surjective l)
    (hm : ∀ z, m (s z) = l (MvPolynomial.map j z))
    (hpc : ∀ z, p (s (C z)) = i z) (hpx : ∀ z, p (s (X z)) = t z)
    (hqc : ∀ z, q (l (C z)) = v z) (hqx : ∀ z, q (l (X z)) = u (t z)) :
    IsPush m p q u := by
  have hcomm : q.comp (m.comp s) = u.comp (p.comp s) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, hm, map_C, hqc, hpc, h.1]
    · intro r
      simp only [RingHom.comp_apply, hm, map_X, hqx, hpx]
  constructor
  · intro z
    obtain ⟨w,rfl⟩ := hs z
    exact RingHom.congr_fun hcomm w
  intro S _ φ ψ he
  have hec (r : D) : ψ (i r) = φ (l (C (j r))) := by
    rw [← hpc, ← he, hm, map_C]
  obtain ⟨g,⟨hg,hg'⟩,_⟩ := h.2 S ψ (φ.comp (l.comp C)) hec
  have hgl : (g.comp q).comp l = φ.comp l := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, hqc]
      exact hg' r
    · intro r
      simp only [RingHom.comp_apply, hqx, hg, ← hpx, ← he, hm, map_X]
  have hgq : ∀ z, g (q z) = φ z := by
    intro z
    obtain ⟨w,rfl⟩ := hl z
    exact RingHom.congr_fun hgl w
  refine ⟨g, ⟨hgq,hg⟩, ?_⟩
  rintro g' ⟨hf,hf'⟩
  apply h.hom_ext
  · exact fun a => (hf' a).trans (hg a).symm
  · intro a
    rw [← hqc, hf, hgq]

theorem push_mv (i : D →+* A) (j : D →+* L) (u : A →+* V) (v : L →+* V)
    (h : IsPush i j u v) (t : ι → A) (he : (MvPolynomial.eval₂Hom i t).Etale) :
    (MvPolynomial.eval₂Hom v (u ∘ t)).Etale := by
  exact push_et (MvPolynomial.map j) (MvPolynomial.eval₂Hom i t) _ u
    (change_coeff i j u v h t _ _ _ (RingHom.id _) (RingHom.id _)
      Function.surjective_id Function.surjective_id (fun _ => rfl)
      (eval₂Hom_C i t) (eval₂Hom_X' i t) (eval₂Hom_C v (u ∘ t)) (eval₂Hom_X' v (u ∘ t))) he

theorem push_mv_quot (i : D →+* A) (j : D →+* L) (u : A →+* V) (v : L →+* V)
    (h : IsPush i j u v) (t : ι → A)
    (I : Ideal (MvPolynomial ι D)) (J : Ideal (MvPolynomial ι L))
    (hJ : J = I.map (MvPolynomial.map j)) (p : (MvPolynomial ι D ⧸ I) →+* A)
    (hp : p.Etale) (hpc : ∀ r, p (Ideal.Quotient.mk I (C r)) = i r)
    (hpx : ∀ r, p (Ideal.Quotient.mk I (X r)) = t r) :
    ∃ q : (MvPolynomial ι L ⧸ J) →+* V, q.Etale ∧
      (∀ r, q (Ideal.Quotient.mk J (C r)) = v r) ∧
      (∀ r, q (Ideal.Quotient.mk J (X r)) = u (t r)) := by
  let e := MvPolynomial.eval₂Hom v (u ∘ t)
  have he : e.comp (MvPolynomial.map j) = u.comp (p.comp (Ideal.Quotient.mk I)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, map_C, e, eval₂Hom_C, hpc, h.1]
    · intro r
      simp only [RingHom.comp_apply, map_X, e, eval₂Hom_X', Function.comp_apply, hpx]
  have hker : J ≤ RingHom.ker e := by
    rw [hJ, Ideal.map_le_iff_le_comap]
    intro z hz
    change e.comp (MvPolynomial.map j) z = 0
    rw [he, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hz,
      map_zero, map_zero]
  let q := Ideal.Quotient.lift J e (fun _ hz => hker hz)
  let m := Ideal.quotientMap J (MvPolynomial.map j)
    (show I ≤ J.comap (MvPolynomial.map j) from Ideal.map_le_iff_le_comap.mp hJ.ge)
  have hqc (r) : q (Ideal.Quotient.mk J (C r)) = v r := eval₂Hom_C v (u ∘ t) r
  have hqx (r) : q (Ideal.Quotient.mk J (X r)) = u (t r) := eval₂Hom_X' v (u ∘ t) r
  refine ⟨q, push_et m p q u ?_ hp, hqc, hqx⟩
  exact change_coeff i j u v h t p q m (Ideal.Quotient.mk I) (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective (fun _ => rfl)
    hpc hpx hqc hqx

end Cut62
end

section
noncomputable section
namespace Cut62

open Polynomial in
private theorem rootStep {A k : Type} [CommRing A] [Field k] [IsAlgClosed k]
    (x : A →+* k) (h2 : IsUnit (2:A)) (c : A) (hc : x c ≠ 0) :
    ∃ (B : Type) (_ : CommRing B) (u : A →+* B) (y : B →+* k) (v : B),
      u.Etale ∧ (∀ a, y (u a) = x a) ∧ IsUnit v ∧ v ^ 2 = u c := by
  let f := X^2 - C c
  let P : StandardEtalePair A := ⟨f, monic_X_pow_sub_C _ (by decide), f.derivative,
    1, 0, 1, by simp⟩
  let : Algebra A k := x.toAlgebra
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x c) zero_lt_two
  have hzu : IsUnit z := isUnit_iff_ne_zero.mpr fun h => hc (by simp [← hz, h])
  have h2k : IsUnit (2:k) := by simpa only [map_ofNat] using h2.map x
  have hh : P.HasMap z := by
    constructor
    · change aeval z (X^2 - C c) = 0
      rw [map_sub, map_pow, aeval_X, aeval_C, hz]
      exact sub_self _
    · change IsUnit (aeval z (derivative (X^2 - C c)))
      rw [derivative_sub, derivative_X_sq, derivative_C, sub_zero, map_mul, aeval_C, aeval_X,
        map_ofNat]
      exact h2k.mul hzu
  refine ⟨P.Ring, inferInstance, algebraMap A P.Ring, (P.lift z hh).toRingHom, P.X,
    RingHom.etale_algebraMap.mpr inferInstance, fun a => (P.lift z hh).commutes a, ?_, ?_⟩
  · have h := P.hasMap_X.2
    change IsUnit (aeval P.X (derivative (X^2 - C c))) at h
    rw [derivative_sub, derivative_X_sq, derivative_C, sub_zero, map_mul, aeval_X] at h
    exact isUnit_of_mul_isUnit_right h
  · have h := P.hasMap_X.1
    change aeval P.X (X^2 - C c) = 0 at h
    rwa [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h

theorem roots {A k : Type} [CommRing A] [Field k] [IsAlgClosed k] {ι : Type} [Finite ι]
    (x : A →+* k) (h2 : IsUnit (2:A)) (c : ι → A) (hc : ∀ i, x (c i) ≠ 0) :
    ∃ (B : Type) (_ : CommRing B) (u : A →+* B) (y : B →+* k) (v : ι → B),
      u.Etale ∧ (∀ a, y (u a) = x a) ∧ ∀ i, IsUnit (v i) ∧ v i ^ 2 = u (c i) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ (B : Type) (_ : CommRing B) (u : A →+* B)
      (y : B →+* k) (v : ι → B), u.Etale ∧ (∀ a, y (u a) = x a) ∧
      ∀ i ∈ s, IsUnit (v i) ∧ v i ^ 2 = u (c i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨A, inferInstance, RingHom.id A, x, fun _ => 0,
      RingHom.Etale.of_bijective Function.bijective_id, fun _ => rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B, instB, u, y, v, hu, hy, hv⟩ := ih
    obtain ⟨C, instC, w, z, t, hw, hz, ht, he⟩ :=
      rootStep y (by simpa only [map_ofNat] using h2.map u) (u (c i)) ((hy _).trans_ne (hc i))
    refine ⟨C, instC, w.comp u, z, fun j => if j = i then t else w (v j),
      RingHom.Etale.stableUnderComposition _ _ hu hw,
      fun a => (hz _).trans (hy a), ?_⟩
    intro j hj
    by_cases hji : j = i
    · subst j; simp [ht, he]
    · obtain ⟨huv, hev⟩ := hv j ((Finset.mem_insert.mp hj).resolve_left hji)
      simp only [ite_eq_right hji]
      exact ⟨huv.map w, by rw [← map_pow, hev, RingHom.comp_apply]⟩

theorem etker_one {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (u : A →+* B) (v : B →+* C) (w : A →+* C) (hu : u.Etale) (hw : w.Etale)
    (h : ∀ a, v (u a) = w a) (hs : Function.Surjective v) :
    ∃ s : B, v s = 1 ∧ ∀ b : B, v b = 0 → s*b = 0 := by
  let : Algebra A B := u.toAlgebra
  let : Algebra A C := w.toAlgebra
  let : Algebra B C := v.toAlgebra
  have : Algebra.Etale A B := hu
  have : Algebra.Etale A C := hw
  let f : B →ₐ[A] C := { v with commutes' := h }
  have : IsScalarTower A B C := .of_algebraMap_eq' f.comp_algebraMap.symm
  have hfg : (RingHom.ker v).FG := Algebra.FinitePresentation.ker_fG_of_surjective f hs
  have he : IsIdempotentElem (RingHom.ker v) :=
    (Algebra.FormallyEtale.iff_of_surjective (R := B) (S := C) hs).mp
      (.of_restrictScalars (R := A))
  obtain ⟨e, he0, hem⟩ :=
    Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul (RingHom.ker v) (RingHom.ker v) hfg
      (by rw [smul_eq_mul]; exact he.ge)
  change v e = 0 at he0
  refine ⟨1 - e, by simp [he0], fun b hb => ?_⟩
  rw [sub_mul, one_mul, show e * b = b from hem b hb, sub_self]

theorem etker {A B C k : Type} [CommRing A] [CommRing B] [CommRing C] [Field k]
    (u : A →+* B) (v : B →+* C) (w : A →+* C) (hu : u.Etale) (hw : w.Etale)
    (h : ∀ a, v (u a) = w a) (hs : Function.Surjective v) (x : C →+* k) :
    ∃ s : B, x (v s) ≠ 0 ∧ ∀ b : B, v b = 0 → s*b = 0 := by
  obtain ⟨s, hs, hb⟩ := etker_one u v w hu hw h hs
  exact ⟨s, by simp [hs], hb⟩

end Cut62
end

section
namespace Cut62
open MvPolynomial

variable {A B C₀ D : Type} [CommRing A] [CommRing B] [CommRing C₀] [CommRing D]
variable {ι : Type}

theorem et_compare (u : A →+* B) (p : A →+* C₀) (v : B →+* D) (w : C₀ →+* D)
    (hu : u.Etale) (hw : w.Etale) (hp : Function.Surjective p) (hv : Function.Surjective v)
    (h : ∀ a, v (u a) = w (p a)) :
    (RingHom.ker p).map u ≤ RingHom.ker v ∧
    ∃ e : B, v e = 1 ∧ ∀ b, v b = 0 → e*b ∈ (RingHom.ker p).map u := by
  have hs : (RingHom.ker p).map u ≤ RingHom.ker v := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change v (u a) = 0
    rw [h, show p a = 0 from ha,map_zero]
  refine ⟨hs,?_⟩
  obtain ⟨Z,hZ,i,j,hh⟩ := pushout u p
  obtain ⟨hi,hker⟩ := push_ker _ _ _ _ hh hp
  obtain ⟨V,⟨hV,hV'⟩,_⟩ := hh.2 D v w h
  have hsur : Function.Surjective V := by
    intro a
    obtain ⟨b,rfl⟩ := hv a
    exact ⟨i b,hV b⟩
  obtain ⟨s,hs',hz⟩ := etker_one j V w (push_et _ _ _ _ hh.symm hu) hw hV' hsur
  obtain ⟨e,rfl⟩ := hi s
  refine ⟨e,(hV _).symm.trans hs', fun b hb => ?_⟩
  rw [← hker,RingHom.mem_ker,map_mul]
  exact hz (i b) ((hV b).trans hb)

theorem mv_push (p : A →+* B) (ι : Type) :
    IsPush (C : A →+* MvPolynomial ι A) p (MvPolynomial.map p) C := by
  refine ⟨fun r => map_C p r,?_⟩
  intro S _ f g hc
  let h := eval₂Hom g (fun i => f (X i))
  have H : h.comp (MvPolynomial.map p) = f := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [h,hc]
    · intro i; simp [h]
  refine ⟨h,⟨RingHom.congr_fun H,eval₂Hom_C _ _⟩,?_⟩
  rintro l ⟨hl,hl'⟩
  exact MvPolynomial.ringHom_ext (fun r => (hl' r).trans (eval₂Hom_C _ _ _).symm)
    (fun i => by simpa [h] using hl (X i))

theorem mv_ker (p : A →+* B) (hp : Function.Surjective p)
    (J : Ideal (MvPolynomial ι A)) :
    let M := MvPolynomial.map (σ := ι) p
    RingHom.ker ((Ideal.Quotient.mk (J.map M)).comp M) =
      J ⊔ (RingHom.ker p).map C := by
  intro M
  obtain ⟨hs,hk⟩ := push_ker _ _ _ _ (mv_push p ι) hp
  rw [← RingHom.comap_ker,Ideal.mk_ker,Ideal.comap_map_of_surjective M hs,
    ← RingHom.ker_eq_comap_bot]
  exact congrArg (J ⊔ ·) hk

theorem mv_compare (u : A →+* B) (t : ι → B) (p : A →+* C₀)
    (v : B →+* D) (J : Ideal (MvPolynomial ι A))
    (w : (MvPolynomial ι C₀ ⧸ J.map (MvPolynomial.map p)) →+* D)
    (hu : (eval₂Hom u t).Etale) (hw : w.Etale)
    (hp : Function.Surjective p) (hv : Function.Surjective v)
    (hc : ∀ a, v (u a) = w (Ideal.Quotient.mk _ (C (p a))))
    (ht : ∀ i, v (t i) = w (Ideal.Quotient.mk _ (X i))) :
    let K := J.map (eval₂Hom u t) ⊔ (RingHom.ker p).map u
    K ≤ RingHom.ker v ∧ ∃ e : B, v e = 1 ∧ ∀ b, v b = 0 → e*b ∈ K := by
  intro K
  let ρ := (Ideal.Quotient.mk (J.map (MvPolynomial.map p))).comp (MvPolynomial.map p)
  have he : v.comp (eval₂Hom u t) = w.comp ρ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [ρ,hc]
    · intro i; simp [ρ,ht]
  have hρ : Function.Surjective ρ := Ideal.Quotient.mk_surjective.comp (map_surjective p hp)
  have hk : K = (RingHom.ker ρ).map (eval₂Hom u t) := by
    unfold ρ
    rw [mv_ker p hp J,Ideal.map_sup,Ideal.map_map,
      show (eval₂Hom u t).comp C = u from RingHom.ext (eval₂Hom_C _ _)]
  rw [hk]
  exact et_compare _ _ _ _ hu hw hρ hv (RingHom.congr_fun he)

end Cut62
end

section
namespace Cut62
open MvPolynomial

variable {A C₀ U W k ι : Type} [CommRing A] [CommRing C₀] [CommRing U] [CommRing W]
    [Field k] [Finite ι]

def Near {V B : Type} [CommRing V] [CommRing B] (w : V →+* B) (I : Ideal V) :=
  I ≤ RingHom.ker w ∧ ∃ e : V, w e = 1 ∧ ∀ b, w b = 0 → e*b ∈ I

theorem cover (u : U →+* A) (hu : u.Smooth) (p : A →+* W) (hp : Function.Surjective p)
    (J : ∀ (S : Type) [CommRing S], Ideal (MvPolynomial ι S))
    (hmap : ∀ (B D : Type) [CommRing B] [CommRing D] (v : B →+* D),
      J D = (J B).map (MvPolynomial.map v))
    (h0 : J C₀ ≤ RingHom.ker constantCoeff)
    (q : (MvPolynomial ι C₀ ⧸ J C₀) →+* W) (hq : q.Etale)
    (x : W →+* k) (t : ι → A) (h : U →+* C₀) :
    let z := q.comp (Ideal.Quotient.mk (J C₀))
    (∀ i, p (t i) = z (X i)) → (∀ i, x (z (X i)) = 0) →
    (∀ r, p (u r) = z (C (h r))) → J C₀ ≤ (RingHom.ker (x.comp z))^2 →
    ∃ (σ : Type) (_ : Fintype σ) (L V Z B : Type)
      (_ : CommRing L) (_ : CommRing V) (_ : CommRing Z) (_ : CommRing B)
      (j : U →+* L) (s : σ → L) (v : L →+* V) (α : A →+* V) (χ : V →+* L)
      (r : C₀ →+* Z) (p₀ : L →+* Z) (w : V →+* B) (y : B →+* k),
      (eval₂Hom j s).Etale ∧ (eval₂Hom v (α ∘ t)).Etale ∧ α.Etale ∧ r.Etale ∧
      Function.Surjective p₀ ∧ Function.Surjective w ∧
      (∀ a, χ (v a) = a) ∧ (∀ i, χ (α (t i)) = 0) ∧
      (∀ a, w a = 0 → p₀ (χ a) = 0) ∧
      (∀ a, y (w (v (χ a))) = y (w a)) ∧
      (∀ a, α (u a) = v (j a)) ∧ (∀ a, p₀ (j a) = r (h a)) ∧
      (∀ a, y (w (α a)) = x (p a)) ∧
      (∀ a c, p a = z (C c) → w (v (χ (α a))) = w (α a)) ∧
      Near w ((RingHom.ker p).map α) ∧
      Near w ((J L).map (eval₂Hom v (α ∘ t)) ⊔ (RingHom.ker p₀).map v) := by
  classical
  intro z ht hx hc hJ
  obtain ⟨σ,hσ,s,c,Y,hY,α,y,hα,hy,hc',hco⟩ :=
    tag_chart u hu p hp _ q hq x t ht (fun r => ⟨h r,hc r⟩) hJ
  obtain ⟨W',hW',p',m,hm⟩ := pushout α p
  obtain ⟨hp',hk'⟩ := push_ker _ _ _ _ hm hp
  have he := push_et _ _ _ _ hm.symm hα
  obtain ⟨x',⟨hx',hxm⟩,_⟩ := hm.2 k y x (RingHom.congr_fun hy)
  let i := eval₂Hom (α.comp u) (α ∘ s)
  let t' := α ∘ t
  have hi : (eval₂Hom i t').Etale := by
    refine nest (hu.comp (et_sm hα)) _ _ ?_
    have hst : Sum.elim (α ∘ s) t' = (fun a => α (Sum.elim s t a)) := by
      funext a; cases a <;> rfl
    rw [hst]
    exact hco
  let z' := m.comp z
  let a := z'.comp C
  let c' := eval₂Hom h c
  have hac : p'.comp i = a.comp c' := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [i, a, c', z', RingHom.comp_apply,eval₂Hom_C,hm.1,hc]
    · intro j
      simp only [i, a, c', z', RingHom.comp_apply,eval₂Hom_X',Function.comp_apply,hm.1,hc']
      rfl
  let T := fun l => z' (X l)
  have hT (l) : p' (t' l) = T l := by
    change p' (α (t l)) = m (z (X l))
    rw [hm.1, ht]
  let L := Y ⧸ sliceIdeal t'
  let Z := W' ⧸ sliceIdeal T
  let j := (sl t').comp i
  let b := (sl T).comp a
  have hj : j.Etale := sl_et_free i t' hi
  have hb : b.Etale := sl_et _ h0 (m.comp q) (et_comp hq he)
  obtain ⟨p₀,hp₀⟩ := sl_lift t' ((sl T).comp p') (fun l => by
    rw [RingHom.comp_apply,hT,sl_kill])
  have hs₀ : Function.Surjective p₀ := by
    intro d
    obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨d,rfl⟩ := hp' d
    exact ⟨sl t' d,hp₀ d⟩
  have hc₀ (r) : p₀ (j r) = b (c' r) :=
    (hp₀ _).trans (congrArg (sl T) (RingHom.congr_fun hac r))
  obtain ⟨x₀,hx₀⟩ := sl_lift T x' (fun l => (hxm _).trans (hx l))
  obtain ⟨V,B,hV,hB,u',v,m',n,w,y',hu',hm',hw,hij,hab,hwu,hwv,hym,hyn,hP,hQ⟩ :=
    glue i j p' p₀ a b c' (RingHom.congr_fun hac) hc₀ hp' hs₀ hj hb x' x₀
      (fun r => (hx₀ _).symm)
  obtain ⟨χ,⟨hχ,hχv⟩,_⟩ := hP.2 L (sl t') (RingHom.id L) (fun _ => rfl)
  have heq : ((y'.comp w).comp v).comp χ = y'.comp w := by
    apply hP.hom_ext
    · intro d
      change y' (w (v (χ (u' d)))) = y' (w (u' d))
      rw [hχ,hwv,hp₀,RingHom.comp_apply,hyn,hx₀,hwu,hym]
    · intro d
      change y' (w (v (χ (v d)))) = y' (w (v d))
      rw [hχv]; rfl
  let j₀ := j.comp C
  obtain ⟨ρ,⟨hρ,hρ'⟩,_⟩ := hQ.2 Z (sl T) (RingHom.id Z) (fun _ => rfl)
  have hrw : ρ.comp w = p₀.comp χ := by
    apply hP.hom_ext
    · intro d
      change ρ (w (u' d)) = p₀ (χ (u' d))
      rw [hwu,hρ,hχ,hp₀]
      rfl
    · intro d
      change ρ (w (v d)) = p₀ (χ (v d))
      rw [hwv,hρ',hχv]
      rfl
  have hχ₀ (a) (h0 : w a = 0) : p₀ (χ a) = 0 :=
    (RingHom.congr_fun hrw a).symm.trans (by rw [RingHom.comp_apply,h0,map_zero])
  have hj₀ : eval₂Hom j₀ (fun l => j (X l)) = j :=
    MvPolynomial.ringHom_ext (eval₂Hom_C _ _) (eval₂Hom_X' _ _)
  have hv := push_mv i j u' v hP t' hi
  refine ⟨σ,hσ,L,V,Z,B,inferInstance,hV,inferInstance,hB,j₀,fun l => j (X l),v,
    u'.comp α,χ,b,p₀,w,y',hj₀.symm ▸ hj,hv,et_comp hα hu',hb,hs₀,hw,hχv,
    fun l => (hχ _).trans (sl_kill t' l),hχ₀,RingHom.congr_fun heq,?_,?_,?_,?_,?_,?_⟩
  · intro r
    have hh := hij (C r)
    rw [show i (C r) = α (u r) from eval₂Hom_C _ _ _] at hh
    exact hh
  · intro r
    exact (hc₀ (C r)).trans (congrArg b (eval₂Hom_C _ _ _))
  · intro r
    change y' (w (u' (α r))) = _
    rw [hwu,hym,hm.1,hxm]
  · intro d c hd
    change w (v (χ (u' (α d)))) = w (u' (α d))
    rw [hχ,hwv,hp₀,RingHom.comp_apply,hwu,hm.1,hd]
    exact (hab c).symm
  · exact et_compare _ _ _ _ (et_comp hα hu') (et_comp he hm') hp hw
      (fun r => (hwu _).trans (congrArg m' (hm.1 r)))
  · obtain ⟨q',hq',hc',ht'⟩ := push_mv_quot a b m' n hQ T (J C₀) ((J L).map (MvPolynomial.map p₀))
      ((hmap L Z p₀).symm.trans (hmap _ _ b))
      (m.comp q) (et_comp hq he) (fun _ => rfl) (fun _ => rfl)
    exact mv_compare v (u' ∘ t') p₀ w (J L) q' hv hq' hs₀ hw
      (fun r => (hwv r).trans (hc' _).symm)
      (fun l => (hwu _).trans ((congrArg m' (hT l)).trans (ht' l).symm))

end Cut62
end

section
namespace Cut62

variable {U A k σ ι : Type} [CommRing U] [CommRing A] [Field k] {e : ℕ}

abbrev Ax (σ ι : Type) (e : ℕ) := σ ⊕ Vars ι e

noncomputable def entries (t : Vars ι e → A) (l : σ → A) : Ax σ ι e → A
  | .inl i => l i
  | .inr (.inl _) => 0
  | .inr (.inr j) => cof t j.1 j.2

structure Grid [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (u : U →+* A) (s : σ → A) (t : Vars ι e → A) (D : Ax σ ι e → A → A) : Prop where
  coord : Coord u (Sum.elim s t)
  diff : ∀ i, Diff u (RingHom.id A) (D i)
  onvar : ∀ i j, D i (Sum.elim s t j) = if i = j then 1 else 0
  frame : ∀ (B : Type) [CommRing B] (x : A →+* B) (d : A → B), Diff u x d →
    ∀ a, d a = ∑ i, x (D i a) * d (Sum.elim s t i)

structure Shape [Fintype σ] [Fintype ι] (x : A →+* k) (t : Vars ι e → A)
    (D : Ax σ ι e → A → A) (G : A) (l : σ → A)
    (a : Ax σ ι e → Ax σ ι e → A) : Prop where
  tx : ∀ i, x (t i) = 0
  lx : ∀ j, x (l j) = 0
  dl : ∀ i j, D (.inr i) (l j) = 0
  dg : ∀ i, D (.inr i) G = 0
  ds : ∀ j, D (.inl j) G = l j
  az : ∀ i j, x (a (.inl i) j) = 0
  af : ∀ i j, a (.inr (.inl i)) j = 0

noncomputable def quad [Fintype σ] [Fintype ι] (t : Vars ι e → A) (l : σ → A)
    (a : Ax σ ι e → Ax σ ι e → A) :=
  ∑ i, ∑ j, a i j * entries t l i * entries t l j

end Cut62
end
