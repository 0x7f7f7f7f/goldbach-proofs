import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup056CoverRoof
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zCoverRebase

/-! Changing the target basis preserves the transfer and its leading condition. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {p} {G : Arr F[X]}

lemma Bridge.shift (a : Bridge p W Z T P) (hg : G.det=1) :
    Bridge p W (gauge G Z) (G*T) (adjust (frob σ) G P) where
  det := by rw [det_mul,hg,one_mul,a.det]
  inter := by rw [mul_assoc,a.inter,← mul_assoc,← gauge_mul hg Z,mul_assoc]
  step := by rw [adjust_det _ hg,a.step]
  twist := twist_shift hg a.twist
  divisor := right_shift hg a.divisor
  identity := frame_shift _ hg a.identity

lemma Travel.shift (a : Travel p s t r W Z T P) (hw : Bound s s n W)
    (hg : G.det=1) (hc : Arc t t 0 G) :
    Travel p s t r W (gauge G Z) (G*T) (adjust (frob σ) G P) := by
  have ht := a.arc.change hc
  have hb := a.step.shift hg
  obtain ⟨hu,hv⟩ := bridge_top p hw ht hb
  refine ⟨hb,ht,hu,hv,?_⟩
  obtain ⟨k,i,m,V,A,B,ha,ha',h₁,h₂,h₃⟩ := a.parts
  exact ⟨k,i,m,V,A,G*B,ha,ha'.change hc,h₁,h₂.shift hg,by rw [mul_assoc,h₃]⟩

lemma Travel.curve (a : Travel p s t r W Z T P) (hw : Curve W D) : Curve Z D :=
  hw.transfer a.arc.reg a.step.inter

lemma Travel.target (a : Travel p s t r W Z T P) (hw : Bound s s n W) : Bound t t n Z :=
  bound_inter a.arc hw a.step.inter

lemma Travel.frame_det (a : Travel p s t r W Z T P) : (tip s t r T).det=1 := by
  rw [a.arc.head,a.step.det]
  exact weight_monic p

end DSWBlock.Cover

end

end zCoverRebase

section zCoverPlace

/-! Input at one place and the leading frame equation after lifting. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

structure Place (σ : F →+* F) (q d n u : ℕ) (D U β : F[X]) : Prop where
  pos : 0<d
  large : 1<q
  action : ∀ a, σ a=a^q
  fixed : β.map σ=β
  monic : β.Monic
  size : β.natDegree=u*d
  small : n<u*d
  regular : U≠0
  degree : U.natDegree=2*u
  residue : ∃ J, β^2-D=U*J ∧ (IsCoprime U J ∨ IsCoprime (β^2-D) (2*β))
  norm : ∀ A : Arr F[X], A.det=U → (orbit (frob σ) A d).det=β^2-D

variable {p} {q d : ℕ} {G : Arr F}

lemma Place.return_top (y : Place σ q d n u D U β) (hw : Bound s s n W) :
    Bound s s (u*d) (pencil W β 1) ∧ tip s s (u*d) (pencil W β 1)=1 := by
  rw [← y.size]
  exact pencil_top hw y.monic (by rw [natDegree_one,zero_add,y.size]; exact y.small)

lemma Travel.move_frame (a : Travel p s t r W Z T P) (hg : G.map σ=G) :
    tip t t u P * (tip s t r T * G) = (tip s t r T * G).map σ := by
  rw [← mul_assoc,a.frame,Arr.map_mul,hg]

lemma Travel.arc_step (a : Travel p s t r W Z T P) (y : Place σ q d n u D U β) :
    Arc t t u P := arc_of_degree a.bound (by rw [a.step.step]; exact y.regular)
      (by rw [a.step.step,y.degree])

lemma Travel.through (a : Travel p s t r W Z T P) (y : Place σ q d n u D U β) :
    P*pencil Z β 1=(pencil Z β 1).map (frob σ)*P := by
  rw [pencil_move a.step.twist,pencil_map,dswRoot_map_one,
    show frob σ β=β from y.fixed]

end DSWBlock.Cover

end

end zCoverPlace

section zCoverClose

/-! Normalizing a transferred triple to an exact Frobenius norm with periodic entries. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {p} {q d : ℕ} {G : Arr F}

lemma Travel.remainder (a : Travel p s t r W Z T P) (y : Place σ q d n u D U β)
    (c : Curve W D) (hw : Bound s s n W) :
    ∃ E : Arr F[X], E.det=1 ∧ Arc t t 0 E ∧ E*orbit (frob σ) P d=pencil Z β 1 := by
  obtain ⟨J,hJ,hc⟩ := y.residue
  have hd := a.step.step
  have hh := (y.norm P hd).trans hJ
  have ht := (a.curve c).pencil_det β 1
  rw [one_pow,mul_one,hJ] at ht
  rw [← hd] at hh ht
  have hcc : IsCoprime P.det J ∨ IsCoprime (pencil Z β 1).det (tr (pencil Z β 1)) := by
    rw [trace_of_curve (a.curve c),ht,hd,← hJ]
    exact hc
  have hv := a.step.divisor
  rw [← hd] at hv
  obtain ⟨E,hE,he⟩ := orbit_factor_both (frob_inj σ) (a.arc_step y).reg (a.through y) hv hcc hh ht
  exact ⟨E,hE,arc_close (arc_orbit σ (a.arc_step y) d).1
    (y.return_top (a.target hw)).1 hE he,he⟩

structure Closed (p : Lang.Pair K σ n u l D U β) (d s t r : ℕ) (G : Arr F)
    (W Z T P : Arr F[X]) : Prop extends Travel p s t r W Z T P where
  exactNorm : orbit (frob σ) P d=pencil Z β 1
  fixed : turnBy (frob σ) d P=P
  periodic : turnBy σ d (tip s t r T * G)=tip s t r T * G

theorem Travel.close [IsAlgClosed F] (a : Travel p s t r W Z T P)
    (y : Place σ q d n u D U β) (c : Curve W D) (hw : Bound s s n W)
    (hg : G.det=1) (hf : G.map σ=G) :
    ∃ Z' T' P', Closed p d s t r G W Z' T' P' := by
  obtain ⟨E,hd,ha,he⟩ := a.remainder y c hw
  have h0 := close_frame (a.arc_step y) ha (a.move_frame hf) he (y.return_top (a.target hw)).2
  have h1 : (tip s t r T*G).det=1 := by rw [det_mul,a.frame_det,hg,one_mul]
  obtain ⟨J,hj,hb,ht⟩ := solution y.large y.action y.pos ha hd h1 h0
  have b := a.shift hw hj hb
  have hc := orbit_cycle (frob_inj σ) (a.arc_step y).reg (a.through y) he
  have hA := orbit_exact (frob σ) hj ht he
  rw [pencil_shift hj] at hA
  refine ⟨_,_,_,b,hA,adjust_fixed (frob σ) hj hd ht hc,?_⟩
  have hB := orbit_frame σ _ _ (b.move_frame hf) d
  have hz := (arc_orbit σ (b.arc_step y) d).2
  rw [hA,(y.return_top (b.target hw)).2] at hz
  rwa [← hz,one_mul,eq_comm] at hB

end DSWBlock.Cover

end

end zCoverClose

section zCoverLimit

/-! Nonsquare discriminants keep the twisted return in the admissible height range. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {p} {q d : ℕ} {G : Arr F}

lemma low_orbit (σ : F →+* F) (d : ℕ) (h : P.c=0) : (orbit (frob σ) P d).c=0 := by
  induction d with
  | zero => rw [orbit,one_c]
  | succ d ih =>
    rw [orbit,mul_c,h,mul_zero,add_zero]
    simp [Arr.map,ih]

lemma curve_lower (c : Curve W D) (hn : ¬IsSquare D) : W.c≠0 := by
  intro h
  have he := c.det
  rw [Arr.det,c.last,h,mul_zero,sub_zero,mul_neg,neg_inj] at he
  exact hn ⟨W.a,he.symm⟩

lemma Closed.height (a : Closed p d s t r G W Z T P)
    (c : Curve W D) (hn : ¬IsSquare D) : t ≤ u := by
  have ht : P.c ≠ 0 := by
    intro h
    have hl := low_orbit σ d h
    rw [a.exactNorm,pencil_one] at hl
    exact curve_lower (a.toTravel.curve c) hn (by simpa [scalar] using hl)
  have hh := a.bound.c.resolve_left ht
  omega

theorem lift_return [IsAlgClosed F] (p : Lang.Pair K σ n u l D U β)
    (y : Place σ q d n u D U β) (c : Curve W D) (hn : ¬IsSquare D) (hw : Bound s s n W)
    (hf : W.map (frob σ)=W) (hu : U ∈ lifts (algebraMap K F))
    (hg : G.det=1) (he : G.map σ=G) :
    ∃ t r, ∃ Z T P : Arr F[X], t ≤ u ∧ Closed p d s t r G W Z T P := by
  obtain ⟨J,hJ,_⟩ := y.residue
  obtain ⟨t,r,Z,T,P,a⟩ := transfer p c hw hf hu y.regular ⟨J,hJ⟩
  obtain ⟨Z',T',P',b⟩ := a.close y c hw hg he
  exact ⟨t,r,Z',T',P',b.height c hn,b⟩

end DSWBlock.Cover

end

end zCoverLimit

section zCoverIdem

/-! Support idempotents over Artinian residue rings, natural under ring homomorphisms. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

structure Support (x e : R) : Prop where
  idem : e*e=e
  dvd : x ∣ e
  stable : ∃ n : ℕ, e*x^n=x^n

variable {e r : R}

lemma Support.power (h : Support x e) (n : ℕ) : x^n ∣ e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact h.idem ▸ mul_dvd_mul ih h.dvd

lemma Support.fixes (h : Support x e) (g : Support x r) : e*r=r := by
  obtain ⟨n,hn⟩ := h.stable
  obtain ⟨w,hw⟩ := g.power n
  rw [hw,← mul_assoc,hn]

lemma Support.unique (h : Support x e) (g : Support x r) : e=r := by
  rw [← g.fixes h,mul_comm,h.fixes g]

lemma Support.map (h : Support x e) (π : R →+* S) : Support (π x) (π e) := by
  obtain ⟨n,hn⟩ := h.stable
  exact ⟨by rw [← dswRoot_map_mul,h.idem],map_dvd π h.dvd,
    n,by rw [← dswRoot_map_pow,← dswRoot_map_mul,hn]⟩

lemma Support.scale (h : Support x e) (hu : IsUnit r) : Support (r*x) e := by
  obtain ⟨n,hn⟩ := h.stable
  exact ⟨h.idem,by simpa only [one_mul] using mul_dvd_mul (hu.dvd : r ∣ 1) h.dvd,
    n,by rw [mul_pow,mul_left_comm,hn]⟩

lemma support_exists [IsArtinianRing R] (x : R) : ∃ e, Support x e := by
  obtain ⟨n,y,h⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1:R)
  rw [smul_eq_mul,smul_eq_mul,mul_one,pow_succ,mul_assoc] at h
  have hh (m : ℕ) : (x*y)^m*x^n=x^n := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',mul_assoc,ih,mul_comm,h]
  let e := (x*y)^(n+1)
  have hx : x ∣ e := dvd_pow_self _ (Nat.succ_ne_zero n) |>.trans
    (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _)
  have he : x^n ∣ e := (pow_dvd_pow_of_dvd (dvd_mul_right x y) n).trans
    (pow_dvd_pow _ (Nat.le_succ n))
  refine ⟨e,?_,hx,n,hh (n+1)⟩
  obtain ⟨z,hz⟩ := he
  calc
    e*e = e*(x^n*z) := congrArg (e*·) hz
    _ = e := by rw [← mul_assoc,show e*x^n=x^n from hh _,← hz]

end DSWBlock.Cover

end

end zCoverIdem

section zCoverPivot

/-! A projective chart adapted to the support of the first coordinate. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

open Plane

def key (e x y : R) := e*x+(1-e)*y
def Pivot (z : R×R) := ∃ e, Support z.1 e ∧ key e z.1 z.2=1

variable {e : R} {z w : R×R}

lemma key_mul (e x y u : R) : key e (u*x) (u*y)=u*key e x y := by unfold key;ring

lemma key_unit (h : Support x e) (hp : IsCoprime x y) : IsUnit (key e x y) := by
  obtain ⟨n,hn⟩ := h.stable
  obtain ⟨z,hz⟩ := h.dvd
  obtain ⟨a,b,he⟩ := (hp.pow_left : IsCoprime (x^n) y)
  have h0 : (1-e)*x^n=0 := by rw [sub_mul,one_mul,hn,sub_self]
  have h1 : (1-e)*(b*y)=1-e := by
    linear_combination (1-e)*he-a*h0
  have h2 : key e x y*e=e*x := by
    unfold key
    linear_combination (x-y)*h.idem
  have h3 : key e x y*(1-e)=(1-e)*y := by
    unfold key
    linear_combination (y-x)*h.idem
  apply isUnit_of_dvd_one
  refine ⟨e*z+(1-e)*b,?_⟩
  rw [mul_add,← mul_assoc,← mul_assoc (key _ _ _) (1-e),h2,h3,mul_assoc,mul_assoc,hz.symm,
    mul_comm y b,h1,h.idem]
  ring

lemma Pivot.prim (h : Pivot z) : prim z := by
  obtain ⟨e,_,he⟩ := h
  exact ⟨e,1-e,he⟩

def pair (π : R →+* S) (z : R×R) := (π z.1,π z.2)

lemma Pivot.map (h : Pivot z) (π : R →+* S) : Pivot (pair π z) := by
  obtain ⟨e,h,he⟩ := h
  exact ⟨π e,h.map π,by simpa [pair,key] using congrArg π he⟩

lemma normalize [IsArtinianRing R] (hp : prim z) :
    ∃ u : R, IsUnit u ∧ Pivot (u*z.1,u*z.2) := by
  obtain ⟨e,he⟩ := support_exists z.1
  obtain ⟨u,hu⟩ := (key_unit he hp).exists_left_inv
  have hU : IsUnit u := isUnit_of_dvd_one ⟨_,hu.symm⟩
  exact ⟨u,hU,e,he.scale hU,(key_mul _ _ _ _).trans hu⟩

end DSWBlock.Cover

end

end zCoverPivot

section zCoverRay

/-! Projective equality on primitive vectors and uniqueness of the chosen representatives. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}
open Plane
variable {z w v : R×R} {u : R}

def times (u : R) (z : R×R) := (u*z.1,u*z.2)
def Ray (z w : R×R) := ∃ u : R, times u z=w

lemma times_mul (u b : R) (z : R×R) : times u (times b z)=times (u*b) z := by
  simp [times,mul_assoc]

@[simp] lemma times_one (z : R×R) : times 1 z=z := by simp [times]

lemma times_unit (h : prim (times u z)) : IsUnit u := by
  obtain ⟨a,b,he⟩ := h
  change a*(u*z.1)+b*(u*z.2)=1 at he
  exact isUnit_of_dvd_one ⟨a*z.1+b*z.2,by rw [← he];ring⟩

lemma times_cancel (hp : prim z) (he : times x z=times y z) : x=y := by
  obtain ⟨a,b,h⟩ := hp
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  linear_combination a*ha+b*hb-(x-y)*h

lemma Ray.refl (z : R×R) : Ray z z := ⟨1,times_one z⟩

lemma Ray.trans (h : Ray z w) (g : Ray w v) : Ray z v := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨b*a,(times_mul _ _ _).symm⟩

lemma Ray.symm (h : Ray z w) (hw : prim w) : Ray w z := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,hb⟩ := (times_unit hw).exists_left_inv
  exact ⟨b,by rw [times_mul,hb,times_one]⟩

lemma Ray.map (h : Ray z w) (π : R →+* S) : Ray (pair π z) (pair π w) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨π a,by simp [times,pair]⟩

lemma Ray.unique (h : Ray z w) (hz : Pivot z) (hw : Pivot w) : z=w := by
  obtain ⟨u,rfl⟩ := h
  have hu := times_unit hw.prim
  obtain ⟨e,h₁,h₂⟩ := hz
  obtain ⟨r,h₃,h₄⟩ := hw
  have hh : r=e := h₃.unique (h₁.scale hu)
  change key r (u*z.1) (u*z.2)=1 at h₄
  rw [hh,key_mul,h₂,mul_one] at h₄
  rw [h₄,times_one]

lemma represent [IsArtinianRing R] (hz : prim z) : ∃ w, Pivot w ∧ Ray z w := by
  obtain ⟨u,_,h⟩ := normalize hz
  exact ⟨_,h,u,rfl⟩

end DSWBlock.Cover

end

end zCoverRay

section zCoverProject

/-! Reflection of projective equalities under extension of scalars. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}
open Plane
variable {z w v : R×R} {u : R}

lemma Pivot.reflect [IsArtinianRing R] {π : R →+* S} (hi : Function.Injective π)
    (h : Pivot (pair π z)) : Pivot z := by
  obtain ⟨e,h₁,h₂⟩ := h
  obtain ⟨r,hr⟩ := support_exists z.1
  have hh : π r=e := (hr.map π).unique h₁
  refine ⟨r,hr,hi ?_⟩
  simpa [key,hh,pair] using h₂

lemma ray_iff (hz : prim z) : Ray z w ↔ z.1*w.2=z.2*w.1 := by
  constructor
  · rintro ⟨u,rfl⟩
    simp [times];ring
  intro he
  obtain ⟨a,b,h⟩ := hz
  refine ⟨a*w.1+b*w.2,Prod.ext ?_ ?_⟩
  · change (a*w.1+b*w.2)*z.1=_
    linear_combination w.1*h+b*he
  change (a*w.1+b*w.2)*z.2=_
  linear_combination w.2*h-a*he

lemma Ray.reflect {π : R →+* S} (hi : Function.Injective π)
    (hz : prim z) (h : Ray (pair π z) (pair π w)) : Ray z w := by
  rw [ray_iff hz]
  have he := (ray_iff (z:=pair π z) ((show IsCoprime _ _ from hz).map π)).mp h
  apply hi
  rw [dswRoot_map_mul,dswRoot_map_mul]
  exact he

lemma pair_act (π : R →+* S) (A : Arr R) (z : R×R) :
    pair π (A.act z) = (A.map π).act (pair π z) := by simp [pair,Arr.map,Arr.act]

lemma times_act (A : Arr R) (u : R) (z : R×R) :
    A.act (times u z)=times u (A.act z) := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [times,Arr.act] <;> ring

lemma act_scalar (u : R) (z : R×R) : (scalar u).act z=times u z := by simp [scalar,times,Arr.act]

lemma Ray.act (h : Ray z w) (A : Arr R) : Ray (A.act z) (A.act w) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u,(times_act _ _ _).symm⟩

lemma Ray.back (ha : IsUnit A.det) (h : Ray (A.act z) (A.act w)) : Ray z w := by
  obtain ⟨a,h⟩ := h
  have he := congrArg A.adj.act h
  rw [times_act,← act_mul,← act_mul,adj_mul,act_scalar,act_scalar,times_mul,mul_comm a,
    ← times_mul] at he
  obtain ⟨b,hb⟩ := ha.exists_left_inv
  exact ⟨a,by simpa only [times_mul,← mul_assoc,hb,one_mul,times_one] using congrArg (times b) he⟩

end DSWBlock.Cover

end

end zCoverProject

section zCoverStable

/-! Projective eigendirections of the quadratic pencil and their Frobenius returns. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}
open Plane
variable {z w v : R×R} {u : R}

lemma act_converse (A : Arr R) (h : prim (A.act z)) : prim z := by
  obtain ⟨a,b,he⟩ := h
  change a*(A.a*z.1+A.b*z.2)+b*(A.c*z.1+A.d*z.2)=1 at he
  exact ⟨a*A.a+b*A.c,a*A.b+b*A.d,by linear_combination he⟩

lemma act_regular (ha : IsUnit A.det) (hz : prim z) : prim (A.act z) := by
  apply act_converse A.adj
  rw [← act_mul,adj_mul,act_scalar]
  exact (prim_scale ha).mpr hz

lemma Ray.pencil_keep (h : Ray z (W.act z)) (f g : R) : Ray z ((pencil W f g).act z) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ha
  refine ⟨f+g*a,Prod.ext ?_ ?_⟩
  · simp [pencil,scalar,times,Arr.act]
    linear_combination g*h₁
  simp [pencil,scalar,times,Arr.act]
  linear_combination g*h₂

lemma Ray.pencil_remove (h : Ray z ((pencil W f 1).act z)) : Ray z (W.act z) := by
  obtain ⟨a,ha⟩ := h
  rw [pencil_one] at ha
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ha
  simp [scalar] at h₁ h₂
  refine ⟨a-f,Prod.ext ?_ ?_⟩
  · simp only [times,Arr.act];linear_combination h₁
  simp only [times,Arr.act];linear_combination h₂

lemma Ray.product (h : Ray z (A.act z)) (k : Ray z (B.act z)) : Ray z ((A*B).act z) := by
  rw [act_mul]
  exact h.trans (k.act A)

lemma Ray.cancel_scalar (hu : IsUnit u) (h : Ray z ((scalar u*A).act w)) :
    Ray z (A.act w) := by
  obtain ⟨b,hb⟩ := hu.exists_left_inv
  rw [act_mul,act_scalar] at h
  exact h.trans ⟨b,by rw [times_mul,hb,times_one]⟩

end DSWBlock.Cover

end

end zCoverStable

section zCoverRoute

/-! Iterating a twisted projective line condition and descending the normalized direction. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}
open Plane
variable {z w v : R×R} {u : R}

def Route (ρ : R →+* R) (A : Arr R) (z : R×R) := Ray (pair ρ z) (A.act z)

variable {ρ : R →+* R}

lemma Route.transfer (h : Route ρ A z) (hw : prim w) (hr : Ray z w) :
    Route ρ A w := ((hr.symm hw).map ρ).trans ((show Ray _ _ from h).trans (hr.act A))

lemma Route.iterate (h : Route ρ A z) (d : ℕ) :
    Route (ρ^d) (orbit ρ A d) z := by
  induction d with
  | zero =>
    rw [Route,orbit,act_one,pow_zero]
    exact Ray.refl z
  | succ d ih =>
    have ht := Ray.map ih ρ
    rw [pair_act] at ht
    rw [Route,orbit,act_mul,pow_succ']
    exact ht.trans (Ray.act h _)

lemma Route.periodic (h : Route ρ A z) (hz : Pivot z) {d : ℕ}
    (hr : Ray z ((orbit ρ A d).act z)) (hu : IsUnit (orbit ρ A d).det) :
    pair (ρ^d) z=z :=
  ((Ray.trans (h.iterate d) (hr.symm (act_regular hu hz.prim))).unique (hz.map _) hz)

lemma Route.of_intertwine (he : scalar x*(A*B)=B.map ρ*M)
    (hx : IsUnit x) (hz : pair ρ z=z) (hm : Ray z (M.act z)) :
    Route ρ A (B.act z) := by
  rw [Route,pair_act,hz,← act_mul]
  apply Ray.cancel_scalar hx
  rw [he,act_mul]
  exact hm.act _

end DSWBlock.Cover

end

end zCoverRoute
