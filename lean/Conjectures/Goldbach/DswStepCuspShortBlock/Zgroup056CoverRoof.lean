import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup055IdentifyLevel
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zCoverRoof

/-! Cancelling the leading terms in the polynomial matrix equation. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

lemma arc_scalar (s : ℕ) (hf : f.Monic) : Arc s s f.natDegree (scalar f) := by
  refine ⟨⟨bound_scalar s f,?_⟩⟩
  exact show (tip s s f.natDegree (scalar f)).det≠0 by rw [tip_scalar s hf,det_one]; exact one_ne_zero

lemma arc_one {A : Arr F[X]} (ha : Bound s s 0 A) (hd : A.det=1) : Arc s s 0 A :=
  ⟨Tight.of_deg ha (by rw [hd]; exact one_ne_zero) (by rw [hd];simp)⟩

lemma roof_quotient (ht : Arc s t r T) (hh : h.Monic)
    (hd : Bound s s (u+h.natDegree) M) (he : tip s s (u+h.natDegree) M=1)
    (hp : scalar h*(P*T)=T.map (frob σ)*M) :
    Bound t t u P ∧ tip t t u P * tip s t r T=(tip s t r T).map σ := by
  have ha := ht.map σ
  have hb : Bound s t (u+r+h.natDegree) (P*T*scalar h) := by
    rw [← scalar_comm,hp,show u+r+h.natDegree=r+(u+h.natDegree) by omega]
    exact bound_mul ha.toShape hd
  have hc := bound_reflect (arc_scalar s hh) hb
  have hq := bound_reflect ht hc
  refine ⟨hq,?_⟩
  have hf := tip_mul hc (bound_scalar s h)
  rw [tip_scalar s hh,mul_one,tip_mul hq ht.toShape,← scalar_comm,hp,
    show u+r+h.natDegree=r+(u+h.natDegree) by omega,tip_mul ha.toShape hd,he,mul_one,
    tip_map] at hf
  exact hf.symm

lemma combo_top (hw : Bound s s n W) :
    Bound s s (u+2*n+2*l) (combo p W) ∧ tip s s (u+2*n+2*l) (combo p W)=1 := by
  obtain ⟨ha,he⟩ := pencil_top hw p.first.top p.first.small
  obtain ⟨hb,hf⟩ := pencil_top (g:= -p.b) hw p.second.top (by
    rw [natDegree_neg]; exact p.second.small)
  rw [combo,show u+2*n+2*l=p.f.natDegree+p.a.natDegree by
    rw [p.first.size,p.second.size];omega]
  exact ⟨bound_mul ha hb,by rw [tip_mul ha hb,he,hf,one_mul]⟩

end DSWBlock.Cover

end

end zCoverRoof

section zCoverTravel

/-! A transfer retaining the height, leading frame, two intermediate changes of basis and twist. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

lemma exists_cut (c : Curve W D) (hh : h.Monic) (he : h ∣ x^2-D) (s : ℕ) :
    ∃ t r, ∃ A V : Arr F[X], Arc s t r A ∧ Cut D h x W V A := by
  have hd : h ∣ (pencil W x 1).det := by rw [c.pencil_det,one_pow,mul_one]; exact he
  obtain ⟨t,r,A,N,ha,ht,hn⟩ := tight_factor hh.ne_zero _ hd s
  exact ⟨t,r,A,_,⟨ht⟩,Cut.make c hh.ne_zero ha hn⟩

lemma bridge_top (hw : Bound s s n W) (ht : Arc s t r T)
    (hb : Bridge p W Z T P) :
    Bound t t u P ∧ tip t t u P * tip s t r T=(tip s t r T).map σ := by
  have hm := ((weight_monic p).map σ).mul p.monic
  have hd : u+(frob σ (weight p)*p.L).natDegree=u+2*n+2*l := by
    change u+((weight p).map σ*p.L).natDegree=_
    rw [natDegree_mul ((weight_monic p).map σ).ne_zero p.monic.ne_zero,
      natDegree_map,weight_degree,p.degree];omega
  apply roof_quotient ht hm _ _ hb.identity
  · exact hd.symm ▸ (combo_top p hw).1
  · exact hd.symm ▸ (combo_top p hw).2

structure Travel (s t r : ℕ) (W Z T P : Arr F[X]) : Prop where
  step : Bridge p W Z T P
  arc : Arc s t r T
  bound : Bound t t u P
  frame : tip t t u P * tip s t r T=(tip s t r T).map σ
  parts : ∃ k i m, ∃ V A B : Arr F[X], Arc s k i A ∧ Arc k t m B ∧
    Cut D p.h (-p.v) W V A ∧ Cut D p.j p.w V Z B ∧ B*A=T

theorem transfer (c : Curve W D) (hw : Bound s s n W) (hf : W.map (frob σ)=W)
    (hu : U ∈ lifts (algebraMap K F)) (hn : U≠0) (he : U ∣ β^2-D) :
    ∃ t r, ∃ Z T P : Arr F[X], Travel p s t r W Z T P := by
  obtain ⟨k,i,A,V,ha,hc⟩ := exists_cut c p.first.base (x:= -p.v) (by
    rw [neg_sq]; exact p.first.branch) s
  obtain ⟨t,m,B,Z,hb,hd⟩ := exists_cut hc.target p.second.base p.second.branch k
  obtain ⟨P,hp⟩ := bridge p hc hd hf hu hn he
  obtain ⟨hz,hy⟩ := bridge_top p hw (hb.mul ha) hp
  exact ⟨t,m+i,Z,B*A,P,hp,hb.mul ha,hz,hy,k,i,m,V,A,B,ha,hb,hc,hd,rfl⟩

end DSWBlock.Cover

end

end zCoverTravel

section zCoverUniq

/-! Uniqueness of the source height and leading transformation for two tight maps to the same height. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

lemma Arc.adjoint (ha : Arc s t r A) : Arc t s (A.det.natDegree-r) A.adj := by
  have h := ha.degree
  have ht := (ha.toShape.bounds ha.reg (by omega) (by omega)).1
  refine ⟨Tight.of_deg ?_ (by rw [det_adj]; exact ha.reg) (by rw [det_adj]; omega)⟩
  exact ⟨ha.d.mono (by omega),ha.b.neg.mono (by omega),
    ha.c.neg.mono (by omega),ha.a.mono (by omega)⟩

lemma Arc.backward (ha : Arc s t r A) (hb : Arc k t m B)
    (hn : M.det=1) (he : B*M=A) : k=s ∧ m=r := by
  have h0 := ha.adjoint
  have h1 := hb.adjoint
  have hd : B.det=A.det := by rw [← he,det_mul,hn,mul_one]
  have hh : M.adj*B.adj=A.adj := by rw [← adj_prod,he]
  obtain ⟨e,g,_⟩ := Tight.unique hh (by rw [det_adj,hn]) h1.toTight h0.toTight (by omega) (by omega)
  have := ha.degree
  have h := hb.degree
  rw [hd] at h
  omega

lemma Arc.inward (ha : Arc s t r A) (hb : Arc s t r B)
    (hn : M.det=1) (he : B*M=A) : Arc s s 0 M := by
  have h0 := ha.adjoint
  have h1 := hb.adjoint
  have hh : M.adj*B.adj=A.adj := by rw [← adj_prod,he]
  obtain ⟨_,_,h⟩ := Tight.unique hh (by rw [det_adj,hn]) h1.toTight h0.toTight (by omega) (by omega)
  apply arc_one _ hn
  rw [← adj_adj M]
  exact ⟨h.d.mono (by omega),h.b.neg.mono (by omega),h.c.neg.mono (by omega),h.a.mono (by omega)⟩

lemma Arc.change (ha : Arc s t r A) (he : Arc t t 0 E) : Arc s t r (E*A) := by
  simpa only [zero_add] using he.mul ha

lemma tip_change (ha : Bound s t r A) (he : Bound t t 0 E) :
    tip s t r (E*A)=tip t t 0 E*tip s t r A := by
  simpa only [zero_add] using tip_mul he ha

end DSWBlock.Cover

end

end zCoverUniq

section zCoverLift

/-! Lifting an isomorphism all the way back through the two modifications. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {p} {W' Z' T' P' : Arr F[X]}

lemma Travel.recover (a : Travel p s t r W Z T P) (b : Travel p k t m W' Z' T' P')
    (ho : (2:F)≠0) (hd : E.det=1) (he : E*Z=Z'*E) :
    ∃ N : Arr F[X], N.det=1 ∧ N*W=W'*N ∧ T'*N=E*T := by
  have hu : IsUnit (2:F[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr ho).map (Polynomial.C : F →+* F[X])
  have hh := branch_unit hu p.first.baseFixed.of_mul_left_left.of_mul_right_right
    (x:= -p.v) (by rw [neg_sq]; exact p.first.branch)
  have hj := branch_unit hu p.second.baseFixed.of_mul_left_left.of_mul_right_right p.second.branch
  obtain ⟨_,_,_,V,A,B,_,_,ca,da,rfl⟩ := a.parts
  obtain ⟨_,_,_,V',A',B',_,_,cb,db,rfl⟩ := b.parts
  obtain ⟨J,hj',he',hJ⟩ := da.back db hj he hd
  obtain ⟨N,hn,hw,hN⟩ := ca.back cb hh he' hj'
  exact ⟨N,hn,hw,by rw [mul_assoc,hN,← mul_assoc,hJ,mul_assoc]⟩

lemma Travel.heights (a : Travel p s t r W Z T P) (b : Travel p k t m W' Z' T' P')
    (ho : (2:F)≠0) (hd : E.det=1) (ha : Arc t t 0 E) (he : E*Z=Z'*E) :
    k=s ∧ m=r := by
  obtain ⟨_,hn,_,hN⟩ := a.recover b ho hd he
  exact (a.arc.change ha).backward b.arc hn hN

lemma Travel.back (a : Travel p s t r W Z T P) (b : Travel p s t r W' Z' T' P')
    (ho : (2:F)≠0) (hd : E.det=1) (ha : Arc t t 0 E) (he : E*Z=Z'*E) :
    ∃ N : Arr F[X], N.det=1 ∧ Arc s s 0 N ∧ N*W=W'*N ∧ T'*N=E*T ∧
      tip s t r T'*tip s s 0 N = tip t t 0 E*tip s t r T := by
  obtain ⟨N,hn,hw,hN⟩ := a.recover b ho hd he
  have hc := (a.arc.change ha).inward b.arc hn hN
  refine ⟨N,hn,hc,hw,hN,?_⟩
  rw [← tip_mul b.arc.toShape hc.toShape,hN,add_zero,tip_change a.arc.toShape ha.toShape]

end DSWBlock.Cover

end

end zCoverLift

section zCoverOrbit

/-! Ordered products of Frobenius conjugates of a two by two matrix. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

variable (π : R →+* R)

def turnBy (π : R →+* R) (i : ℕ) (A : Arr R) := A.map (π^i)

def orbit (π : R →+* R) (A : Arr R) : ℕ → Arr R
  | 0 => 1
  | i+1 => (orbit π A i).map π * A

@[simp] lemma turn_zero (A : Arr R) : turnBy π 0 A=A := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [turnBy,Arr.map]

lemma turn_succ (i : ℕ) (A : Arr R) : turnBy π (i+1) A=(turnBy π i A).map π := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [turnBy,Arr.map,pow_succ']

lemma orbit_succ (i : ℕ) (A : Arr R) : orbit π A (i+1)=turnBy π i A*orbit π A i := by
  induction i with
  | zero => simp [orbit]
  | succ i ih =>
    rw [orbit,ih,Arr.map_mul,← turn_succ,mul_assoc,← ih,orbit]

lemma orbit_divides (A : Arr R) {i k : ℕ} (h : i ≤ k) :
    (orbit π A i).det ∣ (orbit π A k).det := by
  induction k, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih =>
    rw [orbit_succ,det_mul]
    exact dvd_mul_of_dvd_right ih _

lemma orbit_inter (A : Arr R) (i : ℕ) (he : A*W=W.map π*A) :
    orbit π A i*W=turnBy π i W*orbit π A i := by
  induction i with
  | zero => simp [orbit]
  | succ i ih =>
    rw [orbit,turn_succ,mul_assoc,he,← mul_assoc,← Arr.map_mul,ih,Arr.map_mul,mul_assoc]

lemma orbit_det_ne [IsDomain R] (hp : Function.Injective π) (ha : A.det≠0) (i : ℕ) :
    (orbit π A i).det≠0 := by
  induction i with
  | zero => rw [orbit,det_one];exact one_ne_zero
  | succ i ih =>
    rw [orbit,det_mul,det_map]
    exact mul_ne_zero ((map_ne_zero_iff π hp).mpr ih) ha

end DSWBlock.Cover

end

end zCoverOrbit

section zCoverPeel

/-! The entire orbit right-divides the return when the chosen determinant is prime to its complement. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

variable [IsDomain R] {π : R →+* R} {d k : ℕ}

lemma orbit_div (ha : A.det≠0) (he : A*W=W.map π*A)
    (hv : Div A.det (W*A.adj)) (hc : IsCoprime A.det j)
    (hh : (orbit π A d).det=A.det*j) (hk : k≤d) :
    Div (orbit π A k).det (W*(orbit π A k).adj) := by
  induction k with
  | zero =>
    rw [orbit,det_one]
    exact ⟨_,by rw [scalar_one,one_mul]⟩
  | succ k ih =>
    have hd := orbit_divides π A hk
    rw [hh,orbit,det_mul,det_map,mul_comm _ A.det,mul_dvd_mul_iff_left ha] at hd
    rw [orbit,det_mul,det_map,adj_prod,← mul_assoc]
    apply Div.combine _ (hv.right _) (hc.of_isCoprime_of_dvd_right hd).symm
    have ht := (ih (by omega)).map π
    rw [Arr.map_mul,map_adj] at ht
    rw [← adj_inter ha he,mul_assoc]
    exact ht.left _

lemma orbit_factor (hp : Function.Injective π) (ha : A.det≠0)
    (he : A*W=W.map π*A) (hv : Div A.det (W*A.adj))
    (hc : IsCoprime A.det j) (hh : (orbit π A d).det=A.det*j)
    (hw : W.det=A.det*j) :
    ∃ E : Arr R, E.det=1 ∧ E*orbit π A d=W := by
  obtain ⟨E,hE⟩ := orbit_div ha he hv hc hh le_rfl
  have hn := orbit_det_ne π hp ha d
  have hz : E*orbit π A d=W := by
    apply scalar_cancel hn
    rw [← mul_assoc,hE,mul_assoc,adj_mul,scalar_comm]
  refine ⟨E,?_,hz⟩
  apply mul_right_cancel₀ hn
  rw [← det_mul,hz,one_mul,hh,hw]

end DSWBlock.Cover

end

end zCoverPeel

section zOrbitUnit

/-! Cayley–Hamilton multiplies the divisibilities along a Frobenius orbit when the trace is a unit. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

lemma Div.product (hu : Div h A) (hv : Div j B) : Div (h*j) (A*B) := by
  obtain ⟨C,rfl⟩ := hu
  obtain ⟨M,rfl⟩ := hv
  exact ⟨C*M,by rw [move_scalar,mul_assoc (scalar h),merge_scalar,mul_comm j h]⟩

lemma cayley (A : Arr R) : A*A+scalar A.det=scalar (tr A)*A := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [tr,Arr.det,scalar] <;> ring

variable [IsDomain R] {π : R →+* R} {d k : ℕ}

lemma orbit_unit (ha : A.det≠0) (he : A*W=W.map π*A)
    (hv : Div A.det (W*A.adj)) (hc : IsCoprime W.det (tr W))
    (hh : (orbit π A d).det=W.det) (hk : k≤d) :
    Div (orbit π A k).det (W*(orbit π A k).adj) := by
  induction k with
  | zero =>
    rw [orbit,det_one]
    exact ⟨_,by rw [scalar_one,one_mul]⟩
  | succ k ih =>
    have hd := orbit_divides π A hk
    rw [hh] at hd
    have ht := (ih (by omega)).map π
    rw [Arr.map_mul,map_adj] at ht
    have hz := hv.product ht
    rw [← mul_assoc,mul_assoc W A.adj,adj_inter ha he,← mul_assoc,mul_assoc (W*W),
      ← adj_prod, mul_comm A.det, ← det_map, ← det_mul, ← orbit] at hz
    have hr := hz.plus ((Div.scalar_dvd hd).right (orbit π A (k+1)).adj)
    rw [← add_mul,cayley,mul_assoc] at hr
    exact hr.cancel (hc.of_isCoprime_of_dvd_left hd)

end DSWBlock.Cover

end

end zOrbitUnit

section zOrbitFactor

/-! Factorization along a Frobenius orbit with repeated support. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

variable [IsDomain R] {π : R →+* R} {d : ℕ}

lemma orbit_factor_both (hp : Function.Injective π) (ha : A.det≠0)
    (he : A*W=W.map π*A) (hv : Div A.det (W*A.adj))
    (hc : IsCoprime A.det j ∨ IsCoprime W.det (tr W))
    (hh : (orbit π A d).det=A.det*j) (hw : W.det=A.det*j) :
    ∃ E : Arr R, E.det=1 ∧ E*orbit π A d=W := by
  rcases hc with hc | hc
  · exact orbit_factor hp ha he hv hc hh hw
  obtain ⟨E,hE⟩ := orbit_unit ha he hv hc (hh.trans hw.symm) le_rfl
  have hn := orbit_det_ne π hp ha d
  have hz : E*orbit π A d=W := by
    apply scalar_cancel hn
    rw [← mul_assoc,hE,mul_assoc,adj_mul,scalar_comm]
  refine ⟨E,?_,hz⟩
  apply mul_right_cancel₀ hn
  rw [← det_mul,hz,one_mul,hh,hw]

omit [IsDomain R] in
lemma trace_of_curve (c : Curve W D) (b : R) : tr (pencil W b 1) = 2*b := by
  simp [tr,pencil,scalar,c.last]
  ring

end DSWBlock.Cover

end

end zOrbitFactor

section zCoverCycle

/-! Compatibility of the determinant-one remainder with cycling the twisted factors. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

variable {π : R →+* R} {d : ℕ}

lemma orbit_cycle [IsDomain R] (hp : Function.Injective π) (ha : A.det≠0)
    (he : A*W=W.map π*A) (hr : E*orbit π A d=W) :
    E.map π*turnBy π d A=A*E := by
  apply Arr.mul_cancel _ _ (orbit_det_ne π hp ha d)
  rw [mul_assoc,← orbit_succ,mul_assoc,hr,he,← hr,Arr.map_mul,orbit,mul_assoc]

lemma orbit_back [IsDomain R] (hp : Function.Injective π) (ha : A.det≠0)
    (he : A*Z=Z.map π*A) (hw : W*Z=Z*W) (hr : E*orbit π A d=W) :
    E*turnBy π d Z=Z*E := by
  apply Arr.mul_cancel _ _ (orbit_det_ne π hp ha d)
  rw [mul_assoc,← orbit_inter π _ _ he,← mul_assoc,hr,hw,mul_assoc,hr]

lemma orbit_frame (π : R →+* R) (A M : Arr R) (hf : A*M=M.map π) (d : ℕ) :
    orbit π A d*M=turnBy π d M := by
  induction d with
  | zero => simp [orbit]
  | succ i ih =>
    rw [orbit,mul_assoc,hf,← Arr.map_mul,ih,turn_succ]

lemma turn_mul (π : R →+* R) (d : ℕ) (A B : Arr R) :
    turnBy π d (A*B) = turnBy π d A*turnBy π d B := Arr.map_mul _ _ _

lemma turn_map (π : R →+* R) (d : ℕ) (A : Arr R) :
    turnBy π d (A.map π)=(turnBy π d A).map π := by
  induction d with
  | zero => rw [turn_zero,turn_zero]
  | succ i ih => rw [turn_succ,ih,turn_succ]

end DSWBlock.Cover

end

end zCoverCycle

section zCoverGauge

/-! A change of frame converts a return with a determinant-one remainder into an exact norm. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

variable (π : R →+* R) {d : ℕ} {G : Arr R}

def gauge (G W : Arr R) := G*W*G.adj
def adjust (π : R →+* R) (G A : Arr R) := G.map π*A*G.adj

lemma gauge_mul (hg : G.det=1) (W : Arr R) : gauge G W * G=G*W := by
  rw [gauge,mul_assoc,adj_mul,hg,scalar_one,mul_one]

lemma adjust_mul (hg : G.det=1) (A : Arr R) : adjust π G A * G=G.map π*A := by
  rw [adjust,mul_assoc,adj_mul,hg,scalar_one,mul_one]

lemma gauge_det (hg : G.det=1) (W : Arr R) : (gauge G W).det=W.det := by
  rw [gauge,det_mul,det_mul,det_adj,hg,one_mul,mul_one]

lemma adjust_det (hg : G.det=1) (A : Arr R) : (adjust π G A).det=A.det := by
  rw [adjust,det_mul,det_mul,det_adj,det_map,hg,dswRoot_map_one,one_mul,mul_one]

lemma orbit_adjust (hg : G.det=1) (A : Arr R) (d : ℕ) :
    orbit π (adjust π G A) d*G=turnBy π d G*orbit π A d := by
  induction d with
  | zero => simp [orbit]
  | succ i ih =>
    rw [orbit,mul_assoc,adjust_mul π hg,← mul_assoc,← Arr.map_mul,ih,Arr.map_mul,
      turn_succ,mul_assoc,orbit]

lemma orbit_exact [IsDomain R] (hg : G.det=1) (ht : turnBy π d G=G*E)
    (hr : E*orbit π A d=W) : orbit π (adjust π G A) d=gauge G W := by
  apply Arr.mul_cancel _ _ (by rw [hg]; exact one_ne_zero : G.det≠0)
  rw [orbit_adjust π hg,ht,mul_assoc,hr,gauge_mul hg]

lemma adjust_fixed [IsDomain R] (hg : G.det=1) (he : E.det=1) (ht : turnBy π d G=G*E)
    (hc : E.map π*turnBy π d A=A*E) :
    turnBy π d (adjust π G A)=adjust π G A := by
  have hn : (turnBy π d G).det≠0 := by rw [ht,det_mul,hg,he,one_mul]; exact one_ne_zero
  apply Arr.mul_cancel _ _ hn
  rw [← turn_mul,adjust_mul π hg,turn_mul,turn_map,ht,Arr.map_mul,mul_assoc,hc,
    ← mul_assoc (adjust π G A),adjust_mul π hg,mul_assoc]

end DSWBlock.Cover

end

end zCoverGauge

section zCoverHeight

/-! The leading matrix of a Frobenius product and the height-preserving remainder. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {d : ℕ} {G : Arr F}

lemma arc_of_degree (ha : Bound s s m A) (hn : A.det≠0)
    (hd : A.det.natDegree=2*m) : Arc s s m A :=
  ⟨Tight.of_deg ha hn (by omega)⟩

lemma arc_orbit (σ : F →+* F) (ha : Arc s s m A) (d : ℕ) :
    Arc s s (m*d) (orbit (frob σ) A d) ∧
    tip s s (m*d) (orbit (frob σ) A d) = orbit σ (tip s s m A) d := by
  induction d with
  | zero =>
    rw [mul_zero,orbit,orbit]
    have hh : Bound s s 0 (1:Arr F[X]) := by
      simpa only [natDegree_one,scalar_one] using bound_scalar s (1:F[X])
    refine ⟨arc_one hh det_one,?_⟩
    simpa only [natDegree_one,scalar_one] using tip_scalar s (monic_one (R:=F))
  | succ d ih =>
    rw [orbit,orbit,Nat.mul_succ]
    have ht := ih.1.map σ
    exact ⟨ht.mul ha,by rw [tip_mul ht.toShape ha.toShape,tip_map,ih.2]⟩

lemma arc_close (ha : Arc s s m A) (hb : Bound s s m B)
    (hd : E.det=1) (he : E*A=B) : Arc s s 0 E := by
  apply arc_one _ hd
  apply bound_reflect ha
  rw [zero_add,he]
  exact hb

lemma close_frame (ha : Arc s s u P) (hE : Arc s s 0 E) (hf : tip s s u P*G=G.map σ)
    (he : E*orbit (frob σ) P d=M) (hm : tip s s (u*d) M=1) :
    tip s s 0 E*turnBy σ d G=G := by
  obtain ⟨ho,ht⟩ := arc_orbit σ ha d
  rw [← orbit_frame σ _ _ hf,← ht,← mul_assoc,← tip_change ho.toShape hE.toShape,
    he,hm,one_mul]

end DSWBlock.Cover

end

end zCoverHeight

section zCoverPower

/-! The scalar additive and multiplicative Frobenius equations. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {d q : ℕ}

lemma frob_pow (σ : F →+* F) (d : ℕ) : frob σ ^ d = frob (σ ^ d) := by
  induction d with
  | zero =>
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [frob]
  | succ d ih =>
    rw [pow_succ',pow_succ' σ,ih]
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [frob]

lemma turn_frob (σ : F →+* F) (d : ℕ) (A : Arr F[X]) :
    turnBy (frob σ) d A=A.map (frob (σ^d)) := by rw [turnBy,frob_pow]

lemma pow_iter (hs : ∀ a, σ a=a^q) (d : ℕ) (a : F) : (σ^d) a=a^(q^d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ' σ,pow_succ q,pow_mul,← ih]
    exact hs _

variable [IsAlgClosed F]

lemma solve_scalar (hq : 1<q) (b c : F) : ∃ a : F, a^q=c+b*a := by
  let R := Polynomial.C b*X + Polynomial.C c
  have hl : R.natDegree ≤ 1 := by
    unfold R
    exact natDegree_add_le _ _ |>.trans (by
      apply max_le _ (by simp)
      exact natDegree_mul_le.trans (by simp))
  have hn : (X^q-R).natDegree=q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];omega),natDegree_X_pow]
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (X^q-R) (fun e => by
    have h0 : (X^q-R).natDegree=0 := natDegree_eq_of_degree_eq_some e
    omega)
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,sub_eq_zero] at ha
  exact ⟨a,by rw [ha];simp [R,add_comm]⟩

lemma solve_unit (hq : 1<q) {b : F} (hb : b≠0) : ∃ a : F, a≠0 ∧ a^q=a*b := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq b (by omega : 0<q-1)
  refine ⟨a,fun e => hb (by rw [← ha,e,zero_pow (by omega)]),?_⟩
  rw [← ha,← pow_succ',show q-1+1=q by omega]

end DSWBlock.Cover

end

end zCoverPower

section zCoverTriangle

/-! Frobenius equations for the polynomial upper entry and the form of positive-height automorphisms. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {q : ℕ}

lemma solve_poly [IsAlgClosed F] (hq : 1<q) (hs : ∀ a, σ a=a^q)
    (x y : F) (hh : h.natDegree ≤ s) :
    ∃ z : F[X], z.natDegree ≤ s ∧ z.map σ=C x*h+z*C y := by
  choose a ha using fun i : Fin (s+1) => solve_scalar hq y (x*h.coeff i)
  refine ⟨Lang.fill a,?_,?_⟩
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => Lang.fill_lt a i hi)
  ext i
  rw [coeff_map,hs,coeff_add,coeff_C_mul,coeff_mul_C]
  by_cases hi : i<s+1
  · have hv : (Lang.fill a).coeff i=a ⟨i,hi⟩ := Lang.fill_apply a ⟨i,hi⟩
    rw [hv,ha,mul_comm _ y]
  rw [Lang.fill_lt a i (by omega),coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < i)]
  simp [zero_pow (by omega : q≠0)]

lemma constant_slot (ha : Slot s s f) : f=C (f.coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  rcases ha with h|h
  · rw [h,natDegree_zero]
  omega

lemma upper_form (hp : 0<s) (ha : Bound s s 0 A) (hd : A.det=1) :
    ∃ a b : F, ∃ z : F[X], a*b=1 ∧ z.natDegree ≤ s ∧ A=⟨C a,z,0,C b⟩ := by
  have hc := ha.c.resolve_right (by omega)
  have he := constant_slot ha.a
  have hf := constant_slot ha.d
  refine ⟨A.a.coeff 0,A.d.coeff 0,A.b,?_,?_,Arr.ext he rfl hc hf⟩
  · apply C_injective
    rw [Arr.det,hc,mul_zero,sub_zero] at hd
    rw [dswRoot_map_mul,← he,← hf,hd,dswRoot_map_one]
  rcases ha.b with h|h
  · rw [h,natDegree_zero];omega
  omega

lemma upper_bound (a b : F) (hz : h.natDegree ≤ s) :
    Bound s s 0 (⟨C a,h,0,C b⟩ : Arr F[X]) :=
  ⟨.inr (by simp),.inr hz,slot_zero _ _,.inr (by simp)⟩

end DSWBlock.Cover

end

end zCoverTriangle

section zCoverSolve

/-! A determinant-one solution of the Frobenius equation at each height. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {q d : ℕ} {g₀ : Arr F}

lemma positive_solution [IsAlgClosed F] (hp : 0<s) (hq : 1<q) (hs : ∀ a, σ a=a^q)
    (ha : Arc s s 0 E) (hd : E.det=1) :
    ∃ G : Arr F[X], G.det=1 ∧ Arc s s 0 G ∧ G.map (frob σ)=G*E := by
  obtain ⟨a,b,z,hb,hz,rfl⟩ := upper_form hp ha.toShape hd
  have hn : a≠0 := left_ne_zero_of_mul (hb ▸ one_ne_zero : a*b≠0)
  obtain ⟨x,hx,he⟩ := solve_unit hq hn
  obtain ⟨y,hy,hh⟩ := solve_poly hq hs x b hz
  let G : Arr F[X] := ⟨C x,y,0,C x⁻¹⟩
  have hg : G.det=1 := by
    simp only [G,det,mul_zero,sub_zero,← dswRoot_map_mul,mul_inv_cancel₀ hx,dswRoot_map_one]
  refine ⟨G,hg,arc_one (upper_bound x x⁻¹ hy) hg,?_⟩
  have hf : σ x=x*a := by rw [hs,he]
  have hi : σ x⁻¹=x⁻¹*b := by rw [dswRoot_map_inv₀,hf,mul_inv,inv_eq_of_mul_eq_one_right hb]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [G,Arr.map,frob,hf,hi,hh]

lemma small_constant (ha : Bound 0 0 0 E) : E=(tip 0 0 0 E).map C := by
  apply Arr.ext <;> simp only [tip,edge,rim,Arr.map,le_refl,ite_true,Nat.sub_zero]
  · exact constant_slot ha.a
  · exact constant_slot ha.b
  · exact constant_slot ha.c
  exact constant_slot ha.d

lemma small_bound (A : Arr F) : Bound 0 0 0 (A.map C) := by
  constructor <;> right <;> simp [Arr.map]

lemma zero_solution (ha : Arc 0 0 0 E) (hg : g₀.det=1)
    (he : tip 0 0 0 E*g₀.map σ=g₀) :
    ∃ G : Arr F[X], G.det=1 ∧ Arc 0 0 0 G ∧ G.map (frob σ)=G*E := by
  have h : g₀.adj.map σ=g₀.adj*tip 0 0 0 E := by
    apply Arr.mul_cancel _ _ (by rw [det_map,hg,dswRoot_map_one];exact one_ne_zero :
      (g₀.map σ).det≠0)
    rw [mul_assoc,he,adj_mul,← Arr.map_mul,adj_mul,hg,scalar_one,Arr.map_one]
  have hd : (g₀.adj.map C).det=1 := by rw [det_map,det_adj,hg,dswRoot_map_one]
  refine ⟨_,hd,arc_one (small_bound _) hd,?_⟩
  have hh : (g₀.adj.map C).map (frob σ)=(g₀.adj.map σ).map C := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,frob]
  rw [hh,h,Arr.map_mul,← small_constant ha.toShape]

lemma solution [IsAlgClosed F] (hq : 1<q) (hs : ∀ a, σ a=a^q) (hp : 0<d)
    (ha : Arc s s 0 E) (hd : E.det=1) (hg : g₀.det=1)
    (he : tip s s 0 E*turnBy σ d g₀=g₀) :
    ∃ G : Arr F[X], G.det=1 ∧ Arc s s 0 G ∧ turnBy (frob σ) d G=G*E := by
  simp_rw [turn_frob]
  rcases Nat.eq_zero_or_pos s with rfl|h
  · exact zero_solution ha hg he
  exact positive_solution h (one_lt_pow₀ hq hp.ne') (pow_iter hs d) ha hd

end DSWBlock.Cover

end

end zCoverSolve

section zCoverShift

/-! Covariance of a cut and of its divisibility test under a determinant-one change of basis. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

variable {G T P : Arr R} {π : R →+* R}

lemma Cut.shift (c : Cut D h x W Z A) (hg : G.det=1) :
    Cut D h x W (gauge G Z) (G*A) where
  base := c.base
  nz := c.nz
  det := by rw [det_mul,hg,one_mul,c.det]
  inter := by rw [mul_assoc,c.inter,← mul_assoc,← gauge_mul hg Z,mul_assoc]
  zero := by rw [adj_prod,← mul_assoc];exact c.zero.right _

lemma twist_shift [IsDomain R] (hg : G.det=1) (he : P*Z=Z.map π*P) :
    adjust π G P*gauge G Z=(gauge G Z).map π*adjust π G P := by
  apply Arr.mul_cancel _ _ (by rw [hg]; exact one_ne_zero : G.det≠0)
  rw [mul_assoc,gauge_mul hg,← mul_assoc,adjust_mul π hg,mul_assoc ((gauge G Z).map π),adjust_mul π hg,
    ← mul_assoc (Arr.map _ _),← Arr.map_mul,gauge_mul hg,Arr.map_mul,mul_assoc,mul_assoc,he]

lemma right_shift (hg : G.det=1) (hv : Div h (pencil Z x 1*P.adj)) :
    Div h (pencil (gauge G Z) x 1*(adjust π G P).adj) := by
  rw [adjust,adj_prod,adj_adj,adj_prod,← mul_assoc,← pencil_move (gauge_mul hg Z).symm,
    mul_assoc,← mul_assoc (pencil Z x 1)]
  exact (hv.right _).left _

lemma pencil_shift (hg : G.det=1) (Z : Arr R) (f g : R) :
    gauge G (pencil Z f g)=pencil (gauge G Z) f g := by
  rw [gauge,pencil_move (gauge_mul hg Z).symm,mul_assoc,mul_adj,hg,scalar_one,mul_one]

lemma frame_shift (π : R →+* R) (hg : G.det=1) (h : scalar x*(P*T)=T.map π*M) :
    scalar x*(adjust π G P*(G*T))=(G*T).map π*M := by
  rw [← mul_assoc (adjust π G P),adjust_mul π hg,mul_assoc (G.map π),← move_scalar,h,
    Arr.map_mul,mul_assoc]

end DSWBlock.Cover

end

end zCoverShift
