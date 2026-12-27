import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup059CoverTrack
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup018LangMatch

section zCoverNormPrime

/-! The product of the chosen linear factor over the orbit is the given monic prime. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable {P : K[X]} {a : F}

lemma norm_linear (hf : FixedBy ι σ) (hp : Irreducible P) (hm : P.Monic)
    (ha : (P.map ι).eval a=0) (he : (σ^P.natDegree) a=a) :
    normProd σ (X-C a) P.natDegree=P.map ι := by
  let J := X-C a
  have hu : J.Monic := monic_X_sub_C _
  have hs : (normProd σ J P.natDegree).map σ=normProd σ J P.natDegree :=
    normProd_fixed hu (by simp [J,he])
  obtain ⟨L,hL⟩ := (hf.poly _).mp hs
  change L.map ι=normProd σ J P.natDegree at hL
  have hL' : L.Monic := monic_map_iff.mp (by rw [hL];exact normProd_monic σ hu _)
  have hd : L.natDegree=P.natDegree := by
    rw [← natDegree_map (f:=ι) (p:=L),hL,normProd_degree σ hu]
    simp [J]
  have hj : J ∣ L.map ι := by
    rw [hL]
    have hn := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
    generalize P.natDegree=d at hn ⊢
    cases d with
    | zero => omega
    | succ d => rw [normProd];exact dvd_mul_left _ _
  have hv : P ∣ L := by
    by_contra hh
    have hc := (isCoprime_map ι).mpr (hp.coprime_iff_not_dvd.mpr hh)
    exact (irreducible_X_sub_C a).not_isUnit
      (hc.isUnit_of_dvd' (dvd_iff_isRoot.mpr ha) hj)
  have h₀ := eq_of_monic_of_dvd_of_natDegree_le hm hL' hv hd.le
  rw [h₀] at hL
  exact hL.symm

lemma linear_complement [Fintype K] (hp : Irreducible P) (ha : (P.map ι).eval a=0) :
    ∃ J : F[X], P.map ι=(X-C a)*J ∧ IsCoprime (X-C a) J := by
  have hs : Squarefree (P.map ι) := (PerfectField.separable_of_irreducible hp).map.squarefree
  obtain ⟨J,hJ⟩ := dvd_iff_isRoot.mpr (show (P.map ι).IsRoot a from ha)
  refine ⟨J,hJ,(irreducible_X_sub_C a).coprime_iff_not_dvd.mpr ?_⟩
  intro hj
  apply (irreducible_X_sub_C a).not_isUnit
  apply hs
  rw [hJ]
  exact mul_dvd_mul (dvd_refl _) hj

end DSWBlock.Cover

end

end zCoverNormPrime

section zCoverHalve

/-! The half trace and the trace-free part of a matrix with identity leading frame. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

def halfTrace (M : Arr K[X]) := C (2:K)⁻¹ * tr M
def traceless (M : Arr K[X]) := M - scalar (halfTrace M)

variable {M : Arr K[X]} {z : Entry Q}

lemma Valid.identity (v : Valid (RingHom.id K) (RingHom.id _) H s n z) :
    tip s s n z.mat=1 := by
  refine Arr.mul_cancel _ _ (show z.frame.det ≠ 0 by rw [v.frame];exact one_ne_zero) ?_
  rw [v.leading, one_mul]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl

lemma twice_half (ho : (2:K)≠0) (M : Arr K[X]) : 2*halfTrace M=tr M := by
  rw [halfTrace,← mul_assoc,← show C (2:K)=(2:K[X]) by exact map_ofNat C 2,← dswRoot_map_mul,
    mul_inv_cancel₀ ho, dswRoot_map_one, one_mul]

lemma rebuild (M : Arr K[X]) : M=pencil (traceless M) (halfTrace M) 1 := by
  rw [pencil_one,traceless,add_sub_cancel]

lemma traceless_curve (ho : (2:K)≠0) (h : M.det=H) :
    Curve (traceless M) (discr H (halfTrace M)) := by
  have ht := twice_half ho M
  rw [tr] at ht
  constructor
  · simp [tr,traceless,scalar]
    linear_combination -ht
  rw [← h]
  simp [discr,traceless,scalar,Arr.det]
  linear_combination halfTrace M*ht

lemma diagonal_top (h : Bound s s n M) (ht : tip s s n M=1) :
    M.a.natDegree=n ∧ M.d.natDegree=n ∧ M.a.coeff n=1 ∧ M.d.coeff n=1 := by
  have ha : rim (s+n) s M.a=1 := congrArg Arr.a ht
  have hd : rim n 0 M.d=1 := congrArg Arr.d ht
  have hi := (h.a.top (ha ▸ one_ne_zero)).2
  have hj := (h.d.top (hd ▸ one_ne_zero)).2
  simp [rim] at ha hd
  exact ⟨by omega,by omega,ha,hd⟩

lemma half_degree (ho : (2:K)≠0) (h : Bound s s n M) (ht : tip s s n M=1) :
    (halfTrace M).Monic ∧ (halfTrace M).natDegree=n := by
  obtain ⟨ha,hd,hi,hj⟩ := diagonal_top h ht
  have hb : (halfTrace M).natDegree≤n := by
    rw [halfTrace, tr]
    exact (natDegree_mul_le).trans (by simpa using
      ((natDegree_add_le M.a M.d).trans (show max M.a.natDegree M.d.natDegree ≤ n by simp [ha,hd])))
  have he : (halfTrace M).coeff n=1 := by
    rw [halfTrace,tr,coeff_C_mul,coeff_add,hi,hj,one_add_one_eq_two,inv_mul_cancel₀ ho]
  have hn := hb.antisymm (le_natDegree_of_ne_zero (by rw [he]; exact one_ne_zero))
  exact ⟨by rw [Monic,leadingCoeff,hn,he],hn⟩

end DSWBlock.Cover

end

end zCoverHalve

section zCoverTraceDeg

/-! An identity leading frame forces two degrees of cancellation in the discriminant. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable {M : Arr K[X]}

lemma lower_bound {M : Arr K[X]} (h : Bound s t n M) (ht : tip s t n M=0) (hn : 0<n) :
    Bound s t (n-1) M := by
  have ha := h.a.low (show rim (t+n) s M.a=0 from congrArg Arr.a ht)
  have hb := h.b.low (show rim (t+n) 0 M.b=0 from congrArg Arr.b ht)
  have hc := h.c.low (show rim n s M.c=0 from congrArg Arr.c ht)
  have hd := h.d.low (show rim n 0 M.d=0 from congrArg Arr.d ht)
  exact ⟨ha.imp_right (by omega),hb.imp_right (by omega),
    hc.imp_right (by omega),hd.imp_right (by omega)⟩

lemma traceless_bound (ho : (2:K)≠0) (h : Bound s s n M) (ht : tip s s n M=1) (hn : 0<n) :
    Bound s s (n-1) (traceless M) := by
  obtain ⟨hm,hd⟩ := half_degree ho h ht
  have hc := bound_scalar s (halfTrace M)
  have hl := tip_scalar s hm
  rw [hd] at hc hl
  apply lower_bound _ _ hn
  · constructor <;> simp only [traceless,sub_a,sub_b,sub_c,sub_d]
    · exact h.a.sub hc.a
    · exact h.b.sub hc.b
    · exact h.c.sub hc.c
    · exact h.d.sub hc.d
  rw [show tip s s n (traceless M)=tip s s n M-tip s s n (scalar (halfTrace M)) by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [tip,edge,traceless],ht,hl,sub_self]

lemma disc_degree (ho : (2:K)≠0) (h : Bound s s n M) (ht : tip s s n M=1)
    (hn : 0<n) (he : M.det=H) :
    (discr H (halfTrace M)).natDegree≤2*(n-1) := by
  have hd := (traceless_bound ho h ht hn).det
  rw [(traceless_curve ho he).det] at hd
  rcases hd with hz|hd
  · rw [neg_eq_zero.mp hz,natDegree_zero]
    exact Nat.zero_le _
  rw [natDegree_neg] at hd
  omega

lemma discr_map (ι : K →+* F) (H f : K[X]) :
    (discr H f).map ι=discr (H.map ι) (f.map ι) := by simp [discr]

end DSWBlock.Cover

end

end zCoverTraceDeg

section zCoverNormPlace

/-! The norm, residue and leading conditions at one root of a finite prime. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable [Fintype K] {P : K[X]} {a : F}

lemma regular_place (hs : ∀ x, σ x=x^Fintype.card K) (hp : Irreducible P)
    (hm : P.Monic) (ha : (P.map ι).eval a=0) (he : (σ^P.natDegree) a=a)
    (hf : f.Monic) (hd : f.natDegree=u*P.natDegree) (hn : 0<u*P.natDegree) :
    Place σ (Fintype.card K) P.natDegree (u*P.natDegree-1) u
      (discr ((P^(2*u)).map ι) (f.map ι)) ((X-C a)^(2*u)) (f.map ι) := by
  have hfix := finite_fixed ι hs
  refine ⟨natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp),
    Fintype.one_lt_card,hs,fixed_coeff hfix _,hf.map ι,by rwa [natDegree_map],
    by omega,((monic_X_sub_C a).pow _).ne_zero,?_,?_,?_⟩
  · rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  · obtain ⟨g,hg,hc⟩ := linear_complement hp ha
    refine ⟨g^(2*u),?_,.inl hc.pow⟩
    rw [discr,sub_sub_cancel,Polynomial.map_pow,hg,mul_pow]
  intro A hA
  rw [orbit_det,hA,normProd_power,norm_linear hfix hp hm ha he,discr,
    sub_sub_cancel,Polynomial.map_pow]

lemma cast_size (ι : K →+* F) : (Fintype.card K:F)=0 := by
  simpa only [map_natCast,dswRoot_map_zero] using congrArg ι (FiniteField.cast_card_eq_zero K)

end DSWBlock.Cover

end

end zCoverNormPlace

section zCoverNormLabel

/-! Solve the two norm equations simultaneously for a nonsquare half-trace discriminant. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable {L : Type} [Field L] [Algebra L F] [IsAlgClosed L] [IsAlgClosed F]
  {x : Fin (2*l) → F} [Fintype K] {P : K[X]} {a : F}

omit [IsAlgClosed L] [IsAlgClosed F] [Fintype K] in
lemma map_lift (hi : ∃ j : K →+* L, (algebraMap L F).comp j=ι) (f : K[X]) :
    f.map ι ∈ lifts (algebraMap L F) := by
  obtain ⟨j,rfl⟩ := hi
  exact (mem_lifts _).mpr ⟨f.map j,Polynomial.map_map ..⟩

lemma regular_label (hs : ∀ x, σ x=x^Fintype.card K) (hp : Irreducible P)
    (hm : P.Monic) (ha : (P.map ι).eval a=0) (he : (σ^P.natDegree) a=a)
    (hf : f.Monic) (hd : f.natDegree=u*P.natDegree) (hn : 1<u*P.natDegree)
    (ho : (2:F)≠0) (hi : ∃ j : K →+* L, (algebraMap L F).comp j=ι)
    (hu : (X-C a)^(2*u) ∈ lifts (algebraMap L F))
    (hb : (discr (P^(2*u)) f).natDegree ≤ 2*(u*P.natDegree-1))
    (hr : ¬IsSquare ((discr (P^(2*u)) f).map ι))
    (hl : u+(u*P.natDegree-1)<l) (ht : IsTranscendenceBasis L x) :
    Label L σ (Fintype.card K) P.natDegree (u*P.natDegree-1) u l
      ((P^(2*u)).map ι) ((X-C a)^(2*u)) (f.map ι) := by
  have hv := regular_place hs hp hm ha he hf hd (by omega)
  rw [discr_map] at hr
  refine ⟨hv,hr,?_⟩
  obtain ⟨g,hg,hc⟩ := linear_complement hp ha
  have hA : f.map ι ^ 2 - discr ((P^(2*u)).map ι) (f.map ι) = (X-C a)^(2*u)*g^(2*u) := by
    rw [discr,sub_sub_cancel,Polynomial.map_pow,hg,mul_pow]
  apply Lang.solve_pair ho (cast_size ι) hv.large hs (by omega) _ hr _
    ((monic_X_sub_C a).pow _) hv.degree _ hu (map_lift hi f) hA hc.pow hl ht
  · rw [← discr_map]
    exact fixed_coeff (finite_fixed ι hs) _
  · rwa [← discr_map,natDegree_map]
  rw [← discr_map]
  exact map_lift hi _

end DSWBlock.Cover

end

end zCoverNormLabel

section zLangReflect

/-! Translating the chosen branch of a norm presentation by a multiple of its modulus. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {σ : F →+* F} {u : ℕ}

def Pair.translate (p : Pair K σ n u l D U A) (hc : U ∣ A-B) :
    Pair K σ n u l D U B where
  h := p.h
  j := p.j
  L := p.L
  v := p.v
  w := p.w
  f := p.f
  g := p.g
  a := p.a
  b := p.b
  first := by
    refine { p.first with signs := ?_ }
    refine ⟨?_,p.first.signs.first,p.first.signs.last⟩
    rw [show p.f-B*p.g=p.f-A*p.g+(A-B)*p.g by ring]
    exact dvd_add p.first.signs.fixed (dvd_mul_of_dvd_left hc _)
  second := p.second
  agree := p.agree
  away_h := p.away_h
  away_j := p.away_j
  away_L := p.away_L
  monic := p.monic
  degree := p.degree

lemma move_branch (hc : IsCoprime U (2*B)) (ha : U ∣ A) :
    IsCoprime U (2*B+U+A) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,c,hb⟩ := hc
  refine ⟨b-c-c*a,c,?_⟩
  linear_combination hb

end DSWBlock.Lang

end

end zLangReflect

section zLangOverlap

/-! A pair of matching norm presentations even when the specified branch repeats. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

theorem solve_overlap {u : ℕ} [IsAlgClosed K] [IsAlgClosed F] {σ : F →+* F}
    (ho : (2:F)≠0) (hc : (q:F)=0) (hq : 1<q) (he : ∀ a, σ a = a^q)
    (hp : 0<n) (hd : D.map σ = D) (hn : ¬IsSquare D) (hb : D.natDegree ≤ 2*n)
    (hU : U.Monic) (hu : U.natDegree=2*u)
    (ld : D ∈ lifts (algebraMap K F)) (lu : U ∈ lifts (algebraMap K F))
    (lb : B ∈ lifts (algebraMap K F)) (hA : B^2-D=U*A) (ha : U ∣ A)
    (hB : IsCoprime U (2*B)) (hl : u+n<l)
    {t : Fin (2*l) → F} (ht : IsTranscendenceBasis K t) :
    Nonempty (Pair K σ n u l D U B) := by
  have hm : (B+U)^2-D=U*(2*B+U+A) := by linear_combination hA
  obtain ⟨p⟩ := solve_pair ho hc hq he hp hd hn hb hU hu ld lu
    (add_mem lb lu) hm (move_branch hB ha) hl ht
  exact ⟨p.translate (by rw [add_sub_cancel_left])⟩

end DSWBlock.Lang

end

end zLangOverlap

section zOrbitRepeat

/-! At a fixed rational prime a repeated degree-d norm is an ordinary power. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

lemma normProd_constant (hy : h.map σ=h) (d : ℕ) : normProd σ h d=h^d := by
  induction d with
  | zero => rw [normProd,pow_zero]
  | succ i ih =>
    rw [normProd,ih,Polynomial.map_pow,hy,pow_succ]

variable [Fintype K] {P : K[X]}

omit [Fintype K] in
lemma repeat_power (hp : d≥2) (P : F[X]) (u : ℕ) :
    ∃ A, P^(2*(u*d))=P^(2*u)*A ∧ P^(2*u) ∣ A := by
  rw [← mul_assoc,pow_mul]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [pow_add,pow_two,mul_assoc]
  exact ⟨_,rfl,dvd_mul_right ..⟩

lemma repeat_place (hs : ∀ x, σ x=x^Fintype.card K) (hp : P.natDegree=1)
    (hm : P.Monic) (he : 2≤d) (hf : f.Monic) (hd : f.natDegree=u*d)
    (hn : 0<u*d) (hc : IsCoprime P (2*f)) :
    Place σ (Fintype.card K) d (u*d-1) u
      (discr ((P^(2*(u*d))).map ι) (f.map ι)) ((P^(2*u)).map ι) (f.map ι) := by
  have hfix := finite_fixed ι hs
  refine ⟨by omega,Fintype.one_lt_card,hs,fixed_coeff hfix _,hf.map ι,by rwa [natDegree_map],
    by omega,((hm.pow _).map ι).ne_zero,?_,?_,?_⟩
  · rw [natDegree_map,natDegree_pow,hp,mul_one]
  · rw [discr,sub_sub_cancel,Polynomial.map_pow,Polynomial.map_pow]
    obtain ⟨A,hA,_⟩ := repeat_power he (P.map ι) u
    refine ⟨_,hA,.inr ?_⟩
    have ht := (isCoprime_map ι).mpr hc
    rw [Polynomial.map_mul, show (2:K[X]).map ι=2 from map_ofNat (extPoly ι) 2] at ht
    exact ht.pow_left
  intro A hA
  rw [orbit_det,hA,normProd_constant (fixed_coeff hfix _),discr,
    sub_sub_cancel,← Polynomial.map_pow,← pow_mul,mul_assoc]

end DSWBlock.Cover

end

end zOrbitRepeat

section zOrbitLabel

/-! A lifting label for every rational trace which is a unit at the chosen place and has nonsquare discriminant. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable {L : Type} [Field L] [Algebra L F] [IsAlgClosed L] [IsAlgClosed F]
  {x : Fin (2*l) → F} [Fintype K] {P : K[X]}

lemma repeat_label (hs : ∀ x, σ x=x^Fintype.card K) (hp : P.natDegree=1)
    (hm : P.Monic) (he : 2≤d) (hf : f.Monic) (hd : f.natDegree=u*d)
    (hn : 1<u*d) (hc : IsCoprime P (2*f))
    (ho : (2:F)≠0) (hi : ∃ j : K →+* L, (algebraMap L F).comp j=ι)
    (hb : (discr (P^(2*(u*d))) f).natDegree ≤ 2*(u*d-1))
    (hr : ¬IsSquare ((discr (P^(2*(u*d))) f).map ι))
    (hl : u+(u*d-1)<l) (ht : IsTranscendenceBasis L x) :
    Label L σ (Fintype.card K) d (u*d-1) u l
      ((P^(2*(u*d))).map ι) ((P^(2*u)).map ι) (f.map ι) := by
  have hv := repeat_place (ι:=ι) hs hp hm he hf hd (by omega) hc
  rw [discr_map] at hr
  refine ⟨hv,hr,?_⟩
  obtain ⟨A,hA,ha⟩ := repeat_power he (P.map ι) u
  have ham : (f.map ι)^2 - discr ((P^(2*(u*d))).map ι) (f.map ι) =
      (P^(2*u)).map ι*A := by
    rw [discr,sub_sub_cancel,Polynomial.map_pow,Polynomial.map_pow,hA]
  apply Lang.solve_overlap ho (cast_size ι) hv.large hs (by omega) _ hr _
    ((hm.pow _).map ι) hv.degree _ (map_lift hi _) (map_lift hi f) ham
    (by rwa [Polynomial.map_pow]) _ hl ht
  · rw [← discr_map]
    exact fixed_coeff (finite_fixed ι hs) _
  · rwa [← discr_map,natDegree_map]
  · rw [← discr_map]
    exact map_lift hi _
  have hu := (isCoprime_map ι).mpr hc
  rw [Polynomial.map_mul,show (2:K[X]).map ι=2 from map_ofNat (extPoly ι) 2] at hu
  rw [Polynomial.map_pow]
  exact hu.pow_left

end DSWBlock.Cover

end

end zOrbitLabel

section zOrbitNonsplit

/-! A geodesic return at a linear polynomial always has geometrically nonsquare discriminant. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable {P : K[X]}

lemma pos_factor (hp : Irreducible P) (hf : 0<f.natDegree) (hd : f ∣ P^n) : P ∣ f := by
  by_contra hc
  have he : IsCoprime (P^n) f := (hp.coprime_iff_not_dvd.mpr hc).pow_left
  exact hf.ne' (natDegree_eq_zero_of_isUnit (he.isUnit_of_dvd' hd (dvd_refl _)))

lemma nonsplit_fixed (hp : P.natDegree=1) (hm : P.Monic)
    (hn : 0<n) (hc : IsCoprime P (2*f)) (hd : f.natDegree=n)
    (hb : (discr (P^(2*n)) f).natDegree ≤ 2*(n-1)) :
    ¬IsSquare ((discr (P^(2*n)) f).map ι) := by
  rintro ⟨Z,hZ⟩
  have hz : Z.natDegree < (f.map ι).natDegree := by
    rw [natDegree_map,hd]
    rw [← natDegree_map (f:=ι),hZ,← sq,natDegree_pow] at hb
    omega
  have hi : Irreducible (P.map ι) := irreducible_of_degree_eq_one (by
    rw [degree_eq_natDegree (hm.map ι).ne_zero,natDegree_map,hp];rfl)
  rw [discr_map,discr,Polynomial.map_pow] at hZ
  have hh : P.map ι ^ (2*n) = (f.map ι+Z)*(f.map ι-Z) := by linear_combination -hZ
  have hl := pos_factor hi (f:=f.map ι+Z)
    (by rw [natDegree_add_eq_left_of_natDegree_lt hz,natDegree_map,hd];exact hn)
    (show f.map ι+Z ∣ P.map ι ^ (2*n) from ⟨_,hh⟩)
  have hr := pos_factor hi (f:=f.map ι-Z)
    (by rw [natDegree_sub_eq_left_of_natDegree_lt hz,natDegree_map,hd];exact hn)
    (show f.map ι-Z ∣ P.map ι ^ (2*n) from ⟨_,by rw [hh,mul_comm]⟩)
  apply hi.coprime_iff_not_dvd.mp ((isCoprime_map ι).mpr hc)
  rw [Polynomial.map_mul, show (2:K[X]).map ι=2 from map_ofNat (extPoly ι) 2,
    show 2*f.map ι=f.map ι+Z+(f.map ι-Z) by ring]
  exact dvd_add hl hr

end DSWBlock.Cover

end

end zOrbitNonsplit

section zCoverEligible

/-! Every ordinary return with nonsquare discriminant satisfies the lifting criterion. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable {L : Type} [Field L] [Algebra L F] [IsAlgClosed L] [IsAlgClosed F]
  {x : Fin (2*l) → F} [Fintype K] {P : K[X]} {a : F}
  {τ : AdjoinRoot U →+* AdjoinRoot U}
  (b : Side Q U (RingHom.id K) σ (RingHom.id _) τ 1) {z : Entry Q}

def Eligible (ι : K →+* F) (H : K[X]) (M : Arr K[X]) : Prop :=
  ¬IsSquare ((discr H (halfTrace M)).map ι)

lemma eligible_lift (hs : ∀ x, σ x=x^Fintype.card K) (hp : Irreducible P)
    (hm : P.Monic) (ha : (P.map b.inc).eval a=0) (he : (σ^P.natDegree) a=a)
    (hn : 1<u*P.natDegree) (ho : (2:K)≠0)
    (hi : ∃ j : K →+* L, (algebraMap L F).comp j=b.inc)
    (hu : (X-C a)^(2*u) ∈ lifts (algebraMap L F))
    (hl : u+(u*P.natDegree-1)<l) (ht : IsTranscendenceBasis L x)
    (hv : Valid (RingHom.id K) (RingHom.id _) (P^(2*u)) s (u*P.natDegree) z)
    (hr : Eligible b.inc (P^(2*u)) z.mat) :
    CanLift L σ (Fintype.card K) P.natDegree (u*P.natDegree-1) u l
      ((P^(2*u)).map b.inc) ((X-C a)^(2*u)) s (embed b z) := by
  obtain ⟨hβ,hd⟩ := half_degree ho hv.bound hv.identity
  have hb := disc_degree ho hv.bound hv.identity (by omega) hv.det
  have ho' : (2:F)≠0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff b.inc b.inc.injective).mpr ho
  refine ⟨_,regular_label hs hp hm ha he hβ hd hn ho' hi hu hb hr hl ht,
    (traceless z.mat).map (extPoly b.inc),?_,?_,?_,?_⟩
  · have h := congrArg (fun M => M.map (extPoly b.inc)) (rebuild z.mat)
    rw [pencil_map,dswRoot_map_one] at h
    exact h
  · exact (bound_map b.inc).mpr (traceless_bound ho hv.bound hv.identity (by omega))
  · rw [← discr_map]
    exact (traceless_curve ho hv.det).map (extPoly b.inc)
  exact (finite_fixed b.inc hs).poly.arr _

end DSWBlock.Cover

end

end zCoverEligible

section zOrbitLift

/-! The lifting criterion for a rational return whose trace is a unit at the prime. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable {L : Type} [Field L] [Algebra L F] [IsAlgClosed L] [IsAlgClosed F]
  {x : Fin (2*l) → F} [Fintype K] {P : K[X]} {a : F}
  {τ : AdjoinRoot U →+* AdjoinRoot U}
  (b : Side Q U (RingHom.id K) σ (RingHom.id _) τ 1) {z : Entry Q}

lemma repeat_lift (hs : ∀ x, σ x=x^Fintype.card K) (hp : P.natDegree=1)
    (hm : P.Monic) (he : 2≤d) (hn : 1<u*d) (ho : (2:K)≠0)
    (hi : ∃ j : K →+* L, (algebraMap L F).comp j=b.inc)
    (hl : u+(u*d-1)<l) (ht : IsTranscendenceBasis L x)
    (hv : Valid (RingHom.id K) (RingHom.id _) (P^(2*(u*d))) s (u*d) z)
    (hr : IsCoprime P (tr z.mat)) :
    CanLift L σ (Fintype.card K) d (u*d-1) u l
      ((P^(2*(u*d))).map b.inc) ((P^(2*u)).map b.inc) s (embed b z) := by
  obtain ⟨hβ,hd⟩ := half_degree ho hv.bound hv.identity
  have hb := disc_degree ho hv.bound hv.identity (by omega) hv.det
  have ho' : (2:F)≠0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff b.inc b.inc.injective).mpr ho
  rw [← twice_half ho] at hr
  have hr' := nonsplit_fixed (ι:=b.inc) hp hm (by omega) hr hd hb
  refine ⟨_,repeat_label hs hp hm he hβ hd hn hr ho' hi hb hr' hl ht,
    (traceless z.mat).map (extPoly b.inc),?_,?_,?_,?_⟩
  · have h := congrArg (fun M => M.map (extPoly b.inc)) (rebuild z.mat)
    rw [pencil_map,dswRoot_map_one] at h
    exact h
  · exact (bound_map b.inc).mpr (traceless_bound ho hv.bound hv.identity (by omega))
  · rw [← discr_map]
    exact (traceless_curve ho hv.det).map (extPoly b.inc)
  exact (finite_fixed b.inc hs).poly.arr _

end DSWBlock.Cover

end

end zOrbitLift

section zOrbitCut

/-! The upper count can be restricted by any test implied by the correspondence. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}
open Finset
variable [Fintype K] [Fintype F] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}
  {τ : AdjoinRoot U →+* AdjoinRoot U}

variable [Fintype (AdjoinRoot U)] {J : F[X]} {A : Table Q}

lemma count_compare_cut [IsArtinianRing (AdjoinRoot U)]
    (R : ℕ × Entry Q → ℕ × Entry U → Prop)
    (hr : Honors (res U) (frob σ) τ)
    (hA : ∀ a ∈ A, Pivot a.2.vec)
    (h : ∀ a ∈ A, ∃ b ∈ pack σ τ J n r, R a b)
    (hL : ∀ a ∈ A, ∀ b ∈ pack σ τ J n r, R a b → b.2.mat.c≠0 ∧
        ∀ (M : Arr F[X]) (w : Entry U), Rename σ b.1 M b.2 w → R a (b.1,w))
    (hR : ∀ b ∈ pack σ τ J n r, ∀ a ∈ A, R a b → ∀ a' ∈ A, R a' b →
      a'.1=a.1 ∧ ∃ M, Rename (RingHom.id K) a.1 M a.2 a'.2) :
    ∀ (cut : ℕ × Entry U → Prop), (∀ a ∈ A, ∀ b, R a b → cut b) →
    count A ≤ count ((pack σ τ J n r).filter cut) := by
  intro cut hc'
  apply count_exchange R
  · intro a ha
    obtain ⟨b,hb,he⟩ := h a ha
    obtain ⟨hs,hv⟩ := mem_pack.mp hb
    obtain ⟨hc,hT⟩ := hL a ha b hb he
    apply count_full (s:=b.1) (θ:=σ) hv.frame hc
    intro M hM
    have hg := (mem_autos.mp hM).1
    obtain ⟨w,hw,hq⟩ := hv.renamed ⟨tight_auto hM⟩ hg hr
    exact ⟨w,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_pack.mpr ⟨hs,hw⟩,hc' a ha _ (hT M w hq)⟩,hT M w hq⟩,hq⟩
  intro b hb
  by_cases hn : (A.filter fun a => R a b).Nonempty
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨hu,hv⟩ := mem_filter.mp ha
    apply count_cluster (θ:=RingHom.id K) (s:=a.1) (z:=a.2)
    · exact fun x hx => hR b (mem_filter.mp hb).1 a hu hv x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    exact fun x hx => hA x (mem_filter.mp hx).1
  rw [not_nonempty_iff_eq_empty.mp hn,count_zero];exact zero_le_one

end DSWBlock.Cover

end

end zOrbitCut

section zOrbitTail

/-! A cyclic path has a backtrack at its splice if the two incident matrices multiply to zero modulo the prime. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

def Tail (π : R →+* R) (x : R) (A : Arr R) := Div x (A.map π*A)

lemma Tail.orbit {π : R →+* R} (ht : Tail π x A) {k : ℕ} (hk : 2≤k) :
    Div x (orbit π A k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show 2=1+1 from rfl,orbit_succ,show 1=0+1 from rfl,turn_succ,turn_zero,
      orbit_succ,turn_zero,Cover.orbit,mul_one]
    exact ht
  | succ k _ ih =>
    rw [orbit_succ]
    exact ih.left _

lemma Div.trace (hd : Div x A) : x ∣ tr A := by
  obtain ⟨B,rfl⟩ := hd
  rw [tr_scalar]
  exact dvd_mul_right ..

lemma Tail.map {π : R →+* R} {σ : S →+* S} {ι : R →+* S}
    (ht : Tail π x A) (hh : Honors ι π σ) : Tail σ (ι x) (A.map ι) := by
  unfold Tail at *
  have he := ht.map ι
  rwa [Arr.map_mul,hh.arr] at he

end DSWBlock.Cover

end

end zOrbitTail

section zOrbitUntail

/-! A trace prime to the selected place rules out a backtrack at the twisted splice. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E L F : Type} [Field K] [Field E] [Field L] [Field F] [Algebra L F]
  {Q H : K[X]} {R J : E[X]} {U : F[X]} {s t r k l u d n q : ℕ}
  {σ : F →+* F} {θ : E →+* E} {ρ : AdjoinRoot R →+* AdjoinRoot R}
  {τ : AdjoinRoot U →+* AdjoinRoot U}
  (b : Side Q U (RingHom.id K) σ (RingHom.id _) τ 1)
  (e : Side R U θ σ ρ τ d)

variable {z : Entry Q} {w : Entry R} {P : K[X]}

lemma related_no_tail (hh : P.map b.inc=J.map e.inc)
    (hd : 2≤d) (hc : ¬P ∣ tr z.mat)
    (hr : Related L σ q d n u l (H.map b.inc) ((J^(2*u)).map e.inc)
      s t (embed b z) (embed e w)) :
    ¬Tail (frob θ) J w.mat := by
  intro ht
  obtain ⟨β,_,⟨a⟩⟩ := hr
  have hu := ht.map e.poly
  change Tail (frob σ) (J.map e.inc) (embed e w).mat at hu
  have he := (hu.orbit hd).trace
  have hx : tr (orbit (frob σ) (embed e w).mat d)=tr (embed b z).mat := by
    rw [a.old,a.norm,return_trace (a.move.curve a.curve),return_trace a.curve]
  rw [hx,← hh] at he
  apply hc
  rw [← map_dvd_map' b.inc]
  change P.map b.inc ∣ z.mat.a.map b.inc+z.mat.d.map b.inc at he
  rw [tr,Polynomial.map_add]
  exact he

end DSWBlock.Cover

end

end zOrbitUntail

section zOrbitCompare

/-! Weighted comparison for every collection of liftable returns. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E L F : Type} [Field K] [Field E] [Field L] [Field F] [Algebra L F]
  {Q H : K[X]} {R J : E[X]} {U : F[X]} {s t r k l u d n q : ℕ}
  {σ : F →+* F} {θ : E →+* E} {ρ : AdjoinRoot R →+* AdjoinRoot R}
  {τ : AdjoinRoot U →+* AdjoinRoot U}
  (b : Side Q U (RingHom.id K) σ (RingHom.id _) τ 1)
  (e : Side R U θ σ ρ τ d)

variable [Fintype K] [Fintype E] [Fintype (AdjoinRoot R)]

theorem weighted_transfer_cut (L : Type) [Field L] [Algebra L F] [IsAlgClosed F]
    (q n l : ℕ) (A : Table Q) (H : K[X]) (J : E[X]) (u r : ℕ) (hr : u<r)
    (ho : (2:F)≠0) (hm : U.Monic) (hm' : R.Monic)
    (hu : J.map e.inc ∈ lifts (algebraMap L F)) (hq : U ∈ lifts (algebraMap L F))
    (hc : IsCoprime U (J.map e.inc)) (ht : Honors (res U) (frob σ) τ)
    (hρ : Honors (res R) (frob θ) ρ)
    (hv : ∀ a ∈ A, Valid (RingHom.id K) (RingHom.id _) H a.1 (u*d) a.2)
    (hl : ∀ a ∈ A, CanLift L σ q d n u l (H.map b.inc) (J.map e.inc) a.1 (embed b a.2)) :
    ∀ (cut : ℕ × Entry R → Prop), (∀ a ∈ A, ∀ w : ℕ × Entry R,
      Related L σ q d n u l (H.map b.inc) (J.map e.inc) a.1 w.1 (embed b a.2) (embed e w.2) →
      cut w) → count A ≤ count ((pack θ ρ J u r).filter cut) := by
  intro cut hcut
  have := quotient_artinian hm
  have := quotient_artinian hm'
  let rel (a : ℕ × Entry Q) (w : ℕ × Entry R) :=
    Related L σ q d n u l (H.map b.inc) (J.map e.inc) a.1 w.1 (embed b a.2) (embed e w.2)
  refine count_compare_cut rel hρ (fun a ha => (hv a ha).normal) ?_ ?_ ?_ cut hcut
  · intro a ha
    obtain ⟨t,w,hs,hg,hp,ht'⟩ := (hl a ha).exists_related hu hq hm.ne_zero hc ht
      ((hv a ha).embed b) (Periodic.lift b _)
    obtain ⟨v,hv',rfl⟩ := hg.exists_down e hp
    exact ⟨(t,v),mem_pack.mpr ⟨hs.trans_lt hr,hv'⟩,ht'⟩
  · intro a _ w _ h
    obtain ⟨hn,hf⟩ := Related.left h
    refine ⟨?_,?_⟩
    · intro he
      apply hn
      change w.2.mat.c.map e.inc=0
      rw [he,Polynomial.map_zero]
    intro M v hr'
    obtain ⟨ha,hb⟩ := hr'.cycle e
    exact hf _ _ ha hb
  intro w hw a ha h a' _ h'
  have hp := ((mem_pack.mp hw).2.embed e).normal
  obtain ⟨hs,hn,N,hN⟩ := Related.right h h' ho hq hm.ne_zero hp
  exact ⟨hs,Rename.descend b (hv a ha) ht hn hN⟩

end DSWBlock.Cover

end

end zOrbitCompare
