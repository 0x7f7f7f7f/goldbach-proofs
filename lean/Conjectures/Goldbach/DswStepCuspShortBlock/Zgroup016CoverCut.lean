import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup015CoverRing
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Mathlib

section zCoverCut

/-! An elementary modification at a selected factor of a quadratic norm. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

structure Cut (D h x : R) (W Z A : Arr R) : Prop where
  base : Curve W D
  nz : h≠0
  det : A.det=h
  inter : A*W=Z*A
  zero : Div h (pencil W x 1*A.adj)

lemma Cut.regular (c : Cut D h x W Z A) : A.det ≠ 0 := c.det ▸ c.nz

lemma Cut.target [IsDomain R] (c : Cut D h x W Z A) : Curve Z D :=
  c.base.transfer c.regular c.inter

lemma Cut.map (c : Cut D h x W Z A) (π : R →+* S) (hi : Function.Injective π) :
    Cut (π D) (π h) (π x) (W.map π) (Z.map π) (A.map π) where
  base := c.base.map π
  nz := (map_ne_zero_iff π hi).mpr c.nz
  det := by rw [det_map,c.det]
  inter := by rw [← Arr.map_mul,c.inter,Arr.map_mul]
  zero := by
    have he := c.zero.map π
    rwa [Arr.map_mul,pencil_map,dswRoot_map_one,map_adj] at he

lemma Cut.make (c : Curve W D) (hh : h≠0) (ha : A.det=h) (he : N*A=pencil W x 1) :
    Cut D h x W (A*N-scalar x) A := by
  refine ⟨c,hh,ha,?_,?_⟩
  · rw [sub_mul,mul_assoc,he,pencil_one,mul_add,← scalar_comm]
    abel
  rw [← he,mul_assoc,mul_adj,ha,← scalar_comm]
  exact ⟨_,rfl⟩

lemma Cut.sign (c : Cut D h x W Z A) (he : h ∣ f-x*g) :
    Div h (pencil W f g*A.adj) := by
  rw [pencil_split W f g x,add_mul,mul_assoc]
  exact (Div.of_dvd he A.adj).plus (c.zero.left _)

lemma Cut.conjugate (c : Cut D h x W Z A) (he : h ∣ f-x*(-g)) :
    Div h (A*pencil W f g) := by
  have hh := (c.sign he).adjugate
  rwa [adj_prod,adj_adj,c.base.star,neg_neg] at hh

lemma Cut.pull [IsDomain R] (c : Cut D h x W Z A) :
    Div h (A.adj*pencil Z x 1) := by
  rw [pencil_move (adj_inter c.regular c.inter)]
  exact c.zero

lemma Cut.push (c : Cut D h x W Z A) :
    Div h (pencil Z x (-1)*A) := by
  rw [← pencil_move c.inter]
  exact c.conjugate (by simp)

end DSWBlock.Cover

end

end zCoverCut

section zCoverBack

/-! Recovering a framed isomorphism before modification, even when successive supports meet. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

variable [IsDomain R] {V Y : Arr R}

lemma Cut.back_div (c : Cut D h x W Z A) (d : Cut D h x V Y B)
    (hf : IsCoprime h (x+x)) (he : E*Z=Y*E) :
    Div h (B.adj*E*A) := by
  have ht := (d.pull.right E).right A
  rw [mul_assoc B.adj,← pencil_move he,← mul_assoc B.adj E,mul_assoc] at ht
  have hu := c.push.left (B.adj*E)
  have hh := ht.plus hu
  rw [← mul_add,← add_mul,show pencil Z x 1+pencil Z x (-1)=scalar (x+x)
    by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [pencil,scalar] <;> ring,move_scalar] at hh
  exact hh.cancel hf

lemma Cut.back (c : Cut D h x W Z A) (d : Cut D h x V Y B)
    (hf : IsCoprime h (x+x)) (he : E*Z=Y*E) (hd : E.det=1) :
    ∃ T : Arr R, T.det=1 ∧ T*W=V*T ∧ B*T=E*A := by
  obtain ⟨T,ht⟩ := c.back_div d hf he
  have hh : B*T=E*A := by
    have h0 := congrArg (B * ·) ht
    rw [move_scalar,← mul_assoc B,← mul_assoc B,mul_adj,d.det,mul_assoc] at h0
    exact scalar_cancel c.nz h0
  refine ⟨T,?_,?_,hh⟩
  · have h0 := congrArg Arr.det hh
    rw [det_mul,det_mul,hd,d.det,c.det,one_mul] at h0
    exact mul_left_cancel₀ c.nz (h0.trans (mul_one h).symm)
  apply cancel_left d.regular
  rw [← mul_assoc,hh,mul_assoc,c.inter,← mul_assoc,he,← mul_assoc,d.inter,
    mul_assoc,mul_assoc,hh]

omit [IsDomain R] in
lemma branch_unit (ho : IsUnit (2:R)) (hd : IsCoprime h D) (hv : h ∣ x^2-D) :
    IsCoprime h (x+x) := by
  have hs : IsCoprime h (x^2) := by
    obtain ⟨a,b,he⟩ := hd
    obtain ⟨z,hz⟩ := hv
    exact ⟨a-b*z,b,by linear_combination he+b*hz⟩
  rw [← two_mul]
  obtain ⟨r,hr⟩ := ho.exists_left_inv
  have hc : IsCoprime h (2:R) := ⟨0,r,by rw [zero_mul,zero_add,hr]⟩
  exact hc.mul_right (by rw [sq] at hs; exact hs.of_mul_right_left)

end DSWBlock.Cover

end

end zCoverBack

section zCoverAcross

/-! Passing a twisted endomorphism through a modification. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

def Across (π : R →+* R) (X A Y : Arr R) :=
  scalar (π A.det)*(Y*A) = A.map π*X

variable {π : R →+* R} {X Y T : Arr R}

lemma across_of_div [IsDomain R] (ha : A.det≠0)
    (hd : Div (A.det * π A.det) (A.map π*X*A.adj)) :
    ∃ Y, Across π X A Y := by
  obtain ⟨Y,hy⟩ := hd
  refine ⟨Y,?_⟩
  have he := congrArg (· * A) hy
  rw [mul_assoc,mul_assoc _ A.adj,adj_mul,← scalar_comm,← merge_scalar] at he
  exact scalar_cancel ha he

lemma Across.det [IsDomain R] (h : Across π X A Y) (ha : A.det≠0)
    (hp : Function.Injective π) : A.det*π A.det*Y.det=X.det := by
  have he := congrArg Arr.det h
  rw [det_mul,det_mul,det_mul,det_map,show (scalar (π A.det)).det=π A.det*π A.det
    by simp [scalar,Arr.det]] at he
  apply mul_left_cancel₀ ((map_ne_zero_iff π hp).mpr ha)
  rw [← he]
  ring

lemma Across.inter [IsDomain R] (h : Across π X A Y) (ha : A.det≠0)
    (hp : Function.Injective π) (he : A*W=Z*A) (hx : X*W=W.map π*X) :
    Y*Z=Z.map π*Y := by
  have hi := congrArg (fun T => Arr.map T π) he
  rw [Arr.map_mul,Arr.map_mul] at hi
  apply Arr.mul_cancel _ _ ha
  apply scalar_cancel ((map_ne_zero_iff π hp).mpr ha)
  rw [mul_assoc,← he,← mul_assoc Y,← mul_assoc (scalar _),show scalar (π A.det)*(Y*A)=_ from h,
    mul_assoc,hx,← mul_assoc,hi,mul_assoc,mul_assoc (Z.map π),
    ← move_scalar,show scalar (π A.det)*(Y*A)=_ from h]

lemma Across.combine (h : Across π X A Y) (k : Across π (Y*M) B T) (he : M*A=A*N) :
    Across π (X*N) (B*A) T := by
  unfold Across at *
  rw [det_mul,dswRoot_map_mul,mul_comm (π B.det),← merge_scalar,← mul_assoc T,
    ← mul_assoc (scalar (π B.det)),k,mul_assoc,mul_assoc Y,he,← mul_assoc Y,
    ← move_scalar,← mul_assoc (scalar (π A.det)),h,Arr.map_mul]
  simp only [mul_assoc]

end DSWBlock.Cover

end

end zCoverAcross

section zCoverTwice

/-! Two successive modifications for a matched pair of norm pencils. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

variable [IsDomain R] {π : R →+* R} {T Y L : Arr R}

lemma Cut.across (c : Cut D h x W Z A) (hi : Function.Injective π)
    (hc : IsCoprime h (π h)) (ht : T*W=W.map π*T)
    (hu : h ∣ f-x*g) (hv : π h ∣ f-π x*(-g)) :
    ∃ P, Across π (T*pencil W f g) A P := by
  apply across_of_div c.regular
  rw [c.det]
  apply Div.combine _ _ hc
  · rw [mul_assoc,mul_assoc]
    exact ((c.sign hu).left T).left _
  rw [pencil_move ht,← mul_assoc]
  exact (((c.map π hi).conjugate hv).right _).right _

theorem twice (c : Cut D h (-x) W Z A) (d : Cut D j y Z Y B)
    (hi : Function.Injective π) (hw : W.map π=W)
    (hc : IsCoprime h (π h)) (hd : IsCoprime j (π j))
    (hf : h ∣ f-(-x)*g) (hg : π h ∣ f-π x*g)
    (ha : j ∣ a-(-y)*b) (hb : π j ∣ a-π y*b) :
    ∃ P, Across π (pencil W f g * pencil W a (-b)) (B*A) P := by
  have hv : π h ∣ f-π (-x)*(-g) := by rwa [dswRoot_map_neg,neg_mul_neg]
  obtain ⟨T,ht⟩ := c.across hi hc (T:=1) (by rw [hw,one_mul,mul_one]) hf hv
  rw [one_mul] at ht
  have he := ht.inter c.regular hi c.inter (by rw [hw,pencil_comm])
  obtain ⟨P,hp⟩ := d.across hi hd he (f:=a) (g:= -b)
    (by rwa [mul_neg,← neg_mul]) (by rwa [neg_neg])
  exact ⟨P,ht.combine hp (pencil_move c.inter _ _).symm⟩

end DSWBlock.Cover

end

end zCoverTwice

section zCoverShared

/-! Cancellation at the common residual factor and divisibility at the prescribed prime. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

lemma pencil_div (hf : h ∣ f) (hg : h ∣ g) (W : Arr R) : Div h (pencil W f g) :=
  (Div.scalar_dvd hf).plus (Div.of_dvd hg W)

lemma coincide (c : Curve W D) (hp : IsCoprime f g) (hn : h ∣ f^2-D*g^2)
    (he : h ∣ f*b-a*g) : Div h (pencil W f g*pencil W a (-b)) := by
  rw [c.product]
  apply pencil_div
  · obtain ⟨r,s,hp⟩ := hp
    have hu : f*a+D*g*(-b) = (r*a+s*b)*(f^2-D*g^2)-(r*D*g+s*f)*(f*b-a*g) := by
      linear_combination -(f*a-D*g*b)*hp
    rw [hu]
    exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_mul_of_dvd_right he _)
  rw [show f*(-b)+g*a= -(f*b-a*g) by ring]
  exact dvd_neg.mpr he

lemma endpoint (c : Curve W D) (hn : h ∣ x^2-D) (hf : h ∣ f-x*g) :
    Div h (pencil W x 1*(pencil W f g*pencil W a (-b)).adj) := by
  rw [adj_prod,c.star,c.star,neg_neg,← mul_assoc]
  have hr : pencil W x 1 * pencil W a b = pencil W a b * pencil W x 1 := by
    rw [c.product,c.product]; congr 1 <;> ring
  rw [hr,mul_assoc,c.product]
  apply Div.left
  apply pencil_div
  · rw [show x*f+D*1*(-g)=x*(f-x*g)+(x^2-D)*g by ring]
    exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_left hn _)
  rw [show x*(-g)+1*f=f-x*g by ring]
  exact hf

end DSWBlock.Cover

end

end zCoverShared

section zCoverRemove

/-! Removing a scalar residual factor without disturbing the norm or the right kernel. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

variable [IsDomain R] {π : R →+* R} {T P Y : Arr R} {L U : R}

omit [IsDomain R] in
lemma Across.remove (h : Across π T A Y) (ht : Div L T)
    (hc : IsCoprime L (A.det*π A.det)) :
    ∃ P, scalar L*P=Y := by
  have hd := ht.left (A.map π)
  unfold Across at h
  rw [← h] at hd
  exact (hd.cancel hc.of_mul_right_right).cancelR hc.of_mul_right_left

lemma Across.finish_det (h : Across π T A (scalar L*P)) (ha : A.det≠0)
    (hp : Function.Injective π) (hl : L≠0)
    (ht : T.det=A.det*π A.det*(L*L*U)) : P.det=U := by
  have he := h.det ha hp
  rw [det_mul,show (scalar L).det=L*L by simp [scalar,Arr.det],ht] at he
  exact mul_left_cancel₀ (mul_ne_zero hl hl)
    (mul_left_cancel₀ (mul_ne_zero ha ((map_ne_zero_iff π hp).mpr ha)) he)

lemma Across.finish_inter (h : Across π T A (scalar L*P)) (ha : A.det≠0)
    (hp : Function.Injective π) (hl : L≠0) (he : A*W=Z*A)
    (ht : T*W=W.map π*T) : P*Z=Z.map π*P := by
  have hi := h.inter ha hp he ht
  rw [mul_assoc,move_scalar] at hi
  exact scalar_cancel hl hi

lemma Across.finish_right (h : Across π T A (scalar L*P)) (ha : A.det≠0)
    (he : A*W=Z*A) (hd : Div U (pencil W x 1*T.adj))
    (hc : IsCoprime U (A.det*(L*π A.det))) :
    Div U (pencil Z x 1*P.adj) := by
  have hh := hd.right (A.map π).adj
  rw [mul_assoc,← adj_prod,← show scalar (π A.det)*(scalar L*P*A)=_ from h] at hh
  rw [mul_assoc,merge_scalar,adj_prod,adj_scalar,adj_prod,← scalar_comm,
    move_scalar,← mul_assoc (pencil W x 1),← pencil_move (adj_inter ha he),mul_assoc] at hh
  rw [mul_comm L] at hc
  exact (hh.cancel hc.of_mul_right_right).cancelL (by rw [det_adj]; exact hc.of_mul_right_left)

end DSWBlock.Cover

end

end zCoverRemove

section zLangDiff

/-! Differentiating parameters in a polynomial norm while keeping the variable fixed. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

def delta (δ : Derivation K F F) : Derivation K F[X] F[X] :=
  PolynomialModule.equivPolynomialSelf.compDer δ.mapCoeffs

variable (δ : Derivation K F F)

@[simp] lemma delta_coeff (f : F[X]) (i : ℕ) :
    (delta δ f).coeff i = δ (f.coeff i) := rfl

lemma delta_mul (f g : F[X]) :
    delta δ (f*g) = f*delta δ g + g*delta δ f := (delta δ).leibniz _ _

lemma delta_degree (f : F[X]) : (delta δ f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [delta_coeff,coeff_eq_zero_of_natDegree_lt hi,map_zero]

lemma delta_strict (hf : f.Monic) (hd : delta δ f ≠ 0) :
    (delta δ f).natDegree < f.natDegree := by
  refine lt_of_le_of_ne (delta_degree δ f) fun he => ?_
  have hn := leadingCoeff_ne_zero.mpr hd
  apply hn
  rw [leadingCoeff,he,delta_coeff,hf.coeff_natDegree,Derivation.map_one_eq_zero]

lemma delta_const (a : K[X]) : delta δ (a.map (algebraMap K F)) = 0 := by
  ext i
  simp [Derivation.map_algebraMap]

lemma delta_frobenius (σ : F →+* F) (e : ∀ x, σ x = x^q) (hq : (q:F)=0) (f : F[X]) :
    delta δ (f.map σ) = 0 := by
  ext i
  rw [delta_coeff,coeff_map,e,Derivation.leibniz_pow,nsmul_eq_mul,hq,zero_mul,coeff_zero]

lemma delta_dvd (ha : delta δ A = 0) (h : A ∣ f) : A ∣ delta δ f := by
  obtain ⟨g,rfl⟩ := h
  rw [delta_mul,ha,mul_zero,add_zero]
  exact dvd_mul_right _ _

end DSWBlock.Lang

end

end zLangDiff

section zLangDiv

/-! Two divisibilities for the numerator of the variation of a quotient. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable (δ : Derivation K F F)

lemma delta_norm (hD : delta δ D = 0) (f g : F[X]) :
    delta δ (f^2-D*g^2) = 2*(f*delta δ f-D*g*delta δ g) := by
  rw [sq,sq,map_sub,delta_mul,delta_mul,delta_mul,hD]
  ring

lemma delta_norm_dvd (ho : (2:F) ≠ 0) (hD : delta δ D=0)
    (ha : delta δ A=0) (h : A ∣ f^2-D*g^2) (hc : IsCoprime A f) :
    A ∣ f*delta δ g - g*delta δ f := by
  have hd := delta_dvd δ ha h
  rw [delta_norm δ hD] at hd
  have hu : IsUnit (2:F[X]) := by
    simpa only [map_ofNat] using (ho.isUnit.map (C : F →+* F[X]))
  apply hc.dvd_of_dvd_mul_left
  have hx : IsCoprime A (2:F[X]) := ⟨0,↑hu.unit⁻¹,by rw [zero_mul,zero_add]; exact hu.unit.inv_val⟩
  have he := hx.dvd_of_dvd_mul_left hd
  rw [show f*(f*delta δ g-g*delta δ f) =
      (f^2-D*g^2)*delta δ g - g*(f*delta δ f-D*g*delta δ g) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right he _)

lemma delta_endpoint_dvd (hu : delta δ U=0) (hb : delta δ B=0)
    (h : U ∣ f-B*g) : U ∣ f*delta δ g - g*delta δ f := by
  have hd := delta_dvd δ hu h
  rw [map_sub,delta_mul,hb,mul_zero,add_zero] at hd
  rw [show f*delta δ g-g*delta δ f =
      (f-B*g)*delta δ g - g*(delta δ f-B*delta δ g) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right hd _)

end DSWBlock.Lang

end

end zLangDiv

section zLangRigidity

/-! A degree comparison forces rigidity of the moving part of a binary norm factorization. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable (δ : Derivation K F F)

lemma delta_fixed (hf : f.Monic) (hc : IsCoprime f g)
    (he : f*delta δ g = g*delta δ f) : delta δ f=0 ∧ delta δ g=0 := by
  have hd : f ∣ delta δ f := hc.dvd_of_dvd_mul_left (he ▸ dvd_mul_right _ _)
  have hz : delta δ f=0 := by
    by_contra hn
    exact (delta_strict δ hf hn).not_ge (natDegree_le_of_dvd hd hn)
  rw [hz,mul_zero] at he
  exact ⟨hz,(mul_eq_zero.mp he).resolve_left hf.ne_zero⟩

lemma delta_rigid (ho : (2:F) ≠ 0) (hf : f.Monic) (hc : IsCoprime f g)
    (hD : delta δ D=0) (ha : delta δ A=0) (hu : delta δ U=0) (hb : delta δ B=0)
    (h : A ∣ f^2-D*g^2) (hy : U ∣ f-B*g) (h₁ : IsCoprime A f)
    (h₂ : IsCoprime A U) (hd : f.natDegree+g.natDegree < (A*U).natDegree) :
    delta δ f=0 ∧ delta δ g=0 := by
  apply delta_fixed δ hf hc
  have he := h₂.mul_dvd (delta_norm_dvd δ ho hD ha h h₁) (delta_endpoint_dvd δ hu hb hy)
  by_contra hn
  have hw := natDegree_le_of_dvd he (sub_ne_zero.mpr hn)
  have hq := hw.trans (natDegree_sub_le _ _)
  refine hd.not_ge (hq.trans (max_le ?_ ?_))
  · exact natDegree_mul_le.trans (Nat.add_le_add_left (delta_degree δ _) _)
  · rw [add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add_left (delta_degree δ _) _)

lemma delta_last (hn : f^2-D*g^2 ≠ 0) (he : f^2-D*g^2 = A*h)
    (hf : delta δ f=0) (hg : delta δ g=0) (hD : delta δ D=0) (ha : delta δ A=0) :
    delta δ h=0 := by
  rw [he] at hn
  have hd := congrArg (delta δ) he
  rw [delta_norm δ hD,delta_mul,ha,hf,hg,mul_zero,mul_zero,sub_zero,mul_zero,
    mul_zero,add_zero] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left (left_ne_zero_of_mul hn)

end DSWBlock.Lang

end

end zLangRigidity

section zLangFinite

/-! Triviality of scalar-valued derivations forces finiteness for a finitely generated field. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

open IntermediateField
open scoped KaehlerDifferential

lemma finite_derivations [Algebra.EssFiniteType K F]
    (h : ∀ δ : Derivation K F F, ∀ x : F, δ x=0) : Module.Finite K F := by
  have hd (x : F) : KaehlerDifferential.D K F x = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff F]
    exact fun φ => h (φ.compDer (KaehlerDifferential.D K F)) x
  have hs : Submodule.span F (Set.range ⇑(KaehlerDifferential.D K F)) ≤
      (⊥ : Submodule F Ω[F⁄K]) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact hd x
  rw [KaehlerDifferential.span_range_derivation] at hs
  have : Algebra.FormallyUnramified K F :=
    ⟨(subsingleton_iff_forall_eq (0:Ω[F⁄K])).mpr (fun x => hs (Submodule.mem_top : x ∈ _))⟩
  exact Algebra.FormallyUnramified.finite_of_free K F

lemma deriv_adjoin {S : Set F}
    (δ : Derivation K (adjoin K S) (adjoin K S))
    (h : ∀ x : adjoin K S, (x:F) ∈ S → δ x=0)
    (x : adjoin K S) : δ x = 0 := by
  refine adjoin_induction K (motive:=fun y hy => δ ⟨y,hy⟩ = 0)
    (fun y hy => h _ hy) ?_ ?_ ?_ ?_ x.2
  · exact fun y => δ.map_algebraMap y
  · intro a b ha hb ua ub
    change δ (⟨a,ha⟩+⟨b,hb⟩) = 0
    rw [map_add,ua,ub,add_zero]
  · intro a ha ua
    change δ (⟨a,ha⟩⁻¹) = 0
    rw [δ.leibniz_inv,ua,smul_zero]
  intro a b ha hb ua ub
  change δ (⟨a,ha⟩*⟨b,hb⟩) = 0
  rw [δ.leibniz,ua,ub,smul_zero,smul_zero,add_zero]

end DSWBlock.Lang

end

end zLangFinite

section zLangData

/-! Conditions placing the free parameters over a finite extension of the residual norm coefficients. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

structure Moving (q : ℕ) (D U B L f g h V : F[X]) : Prop where
  monic : f.Monic
  prim : IsCoprime f g
  flip : ∀ i, V.coeff i = h.coeff i ^ q
  norm : f^2-D*g^2 = U*(V*L)*h
  ne : f^2-D*g^2 ≠ 0
  congr : U ∣ f-B*g
  away : IsCoprime (V*L) f
  separate : IsCoprime (V*L) U
  degree : f.natDegree + g.natDegree < (V*L*U).natDegree

lemma Moving.down {E : Type} [Field E] (i : F →+* E)
    (hE : Moving q (D.map i) (U.map i) (B.map i) (L.map i)
      (f.map i) (g.map i) (h.map i) (V.map i)) :
    Moving q D U B L f g h V where
  monic := monic_map_iff.mp hE.monic
  prim := (isCoprime_map i).mp hE.prim
  flip j := by
    apply i.injective
    simpa only [coeff_map,dswRoot_map_pow] using hE.flip j
  norm := by
    apply Polynomial.map_injective i i.injective
    simpa only [sq,Polynomial.map_mul,Polynomial.map_sub] using hE.norm
  ne := by
    intro hn
    apply hE.ne
    simpa only [sq,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_zero]
      using congrArg (Polynomial.map i) hn
  congr := by
    rw [← map_dvd_map' i,Polynomial.map_sub,Polynomial.map_mul]
    exact hE.congr
  away := by rw [← isCoprime_map i,Polynomial.map_mul]; exact hE.away
  separate := by rw [← isCoprime_map i,Polynomial.map_mul]; exact hE.separate
  degree := by
    simpa only [← Polynomial.map_mul,natDegree_map] using hE.degree

lemma Moving.kill (δ : Derivation K F F) (ho : (2:F)≠0) (hq : (q:F)=0)
    (mv : Moving q D U B L f g h V)
    (hD : delta δ D=0) (hU : delta δ U=0) (hB : delta δ B=0) (hL : delta δ L=0) :
    delta δ f=0 ∧ delta δ g=0 ∧ delta δ h=0 := by
  have hV : delta δ V=0 := by
    ext i
    rw [delta_coeff,mv.flip,δ.leibniz_pow,nsmul_eq_mul,hq,zero_mul,coeff_zero]
  have hA : delta δ (V*L)=0 := by rw [delta_mul,hV,hL,mul_zero,mul_zero,add_zero]
  have hd : V*L ∣ f^2-D*g^2 := by
    rw [mv.norm]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  obtain ⟨hf,hg⟩ := delta_rigid δ ho mv.monic mv.prim hD hA hU hB hd mv.congr
    mv.away mv.separate mv.degree
  exact ⟨hf,hg,delta_last δ mv.ne mv.norm hf hg hD (by rw [delta_mul,hA,hU]; simp)⟩

end DSWBlock.Lang

end

end zLangData

section zLangLift

/-! Restriction of coefficients to intermediate fields and adjoining a finite family of parameters. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

open IntermediateField

lemma lift_set (K : Type) [Field K] [Algebra K F] {S : Set F} (p : F[X])
    (hs : (p.coeffs : Set F) ⊆ S) :
    ∃ p' : (adjoin K S)[X], p'.map (algebraMap (adjoin K S) F) = p := by
  apply (mem_lifts p).mp
  apply (lifts_iff_coeffs_subset_range p).mpr
  exact fun x hx => ⟨⟨x,subset_adjoin K S (hs hx)⟩,rfl⟩

lemma lift_const (S : IntermediateField K F) (p : F[X])
    (hp : p ∈ lifts (algebraMap K F)) :
    ∃ p' : S[X], p'.map (algebraMap S F) = p ∧
      ∀ δ : Derivation K S S, delta δ p'=0 := by
  obtain ⟨p,rfl⟩ := (mem_lifts p).mp hp
  refine ⟨p.map (algebraMap K S),?_,fun δ => delta_const δ p⟩
  rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq K S F]

lemma delta_lift_coeff (S : IntermediateField K F) {p : S[X]} {u : F[X]}
    (hp : p.map (algebraMap S F) = u) {δ : Derivation K S S} (he : delta δ p=0)
    (x : S) (hx : (x:F) ∈ u.coeffs) : δ x=0 := by
  obtain ⟨i,_,hi⟩ := mem_coeffs_iff.mp hx
  rw [← hp,coeff_map] at hi
  rw [show x=p.coeff i from Subtype.ext hi,← delta_coeff,he,coeff_zero]

lemma algebraic_coeff_of_finite (S : IntermediateField K F) [Module.Finite K S]
    {p : S[X]} {u : F[X]} (hp : p.map (algebraMap S F) = u) (i : ℕ) :
    IsAlgebraic K (u.coeff i) := by
  rw [← hp,coeff_map]
  exact (isAlgebraic_algebraMap_iff (algebraMap S F).injective).mpr
    (Algebra.IsAlgebraic.isAlgebraic _)

end DSWBlock.Lang

end

end zLangLift

section zLangAlgebraic

/-! The coefficient field in a moving norm is algebraic over the constants and the residual factor. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

open IntermediateField

theorem Moving.algebraic (mv : Moving q D U B L f g h V)
    (ho : (2:F) ≠ 0) (hq : (q:F)=0)
    (hD : D ∈ lifts (algebraMap K F)) (hU : U ∈ lifts (algebraMap K F))
    (hB : B ∈ lifts (algebraMap K F)) (hL : L ∈ lifts (algebraMap K F)) :
    (∀ i, IsAlgebraic K (f.coeff i)) ∧ (∀ i, IsAlgebraic K (g.coeff i)) ∧
      (∀ i, IsAlgebraic K (h.coeff i)) := by
  let S : Set F := ↑f.coeffs ∪ ↑g.coeffs ∪ ↑h.coeffs
  let E := adjoin K S
  have hs : S.Finite := ((f.coeffs.finite_toSet).union g.coeffs.finite_toSet).union
    h.coeffs.finite_toSet
  let ι := algebraMap E F
  obtain ⟨f',hf⟩ := lift_set K (S:=S) f (by unfold S; intro a ha; exact .inl (.inl ha))
  obtain ⟨g',hg⟩ := lift_set K (S:=S) g (by unfold S; intro a ha; exact .inl (.inr ha))
  obtain ⟨h',hh⟩ := lift_set K (S:=S) h (by unfold S; intro a ha; exact .inr ha)
  obtain ⟨D',hD',hd⟩ := lift_const E D hD
  obtain ⟨U',hU',hu⟩ := lift_const E U hU
  obtain ⟨B',hB',hb⟩ := lift_const E B hB
  obtain ⟨L',hL',hl⟩ := lift_const E L hL
  have hv : V ∈ lifts ι := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    refine ⟨h'.coeff i ^ q,?_⟩
    rw [mv.flip,← hh,coeff_map,dswRoot_map_pow]
  obtain ⟨V',hV'⟩ := (mem_lifts _).mp hv
  have me : Moving q D' U' B' L' f' g' h' V' := by
    apply Moving.down ι
    rw [hV',hD',hU',hB',hL',hf,hg,hh]
    exact mv
  have he : (2:E) ≠ 0 := fun e => ho (by simpa only [dswRoot_map_ofNat,dswRoot_map_zero] using congrArg ι e)
  have hz : (q:E) = 0 := ι.injective (by rw [dswRoot_map_natCast,dswRoot_map_zero,hq])
  have : Algebra.EssFiniteType K E := essFiniteType_iff.mpr (fg_adjoin_of_finite hs)
  have : Module.Finite K E := by
    apply finite_derivations
    intro δ
    obtain ⟨ue,ve,we⟩ := me.kill δ he hz (hd δ) (hu δ) (hb δ) (hl δ)
    refine deriv_adjoin δ ?_
    rintro x ((hx|hx)|hx)
    · exact delta_lift_coeff E hf ue x hx
    · exact delta_lift_coeff E hg ve x hx
    exact delta_lift_coeff E hh we x hx
  exact ⟨algebraic_coeff_of_finite E hf,algebraic_coeff_of_finite E hg,
    algebraic_coeff_of_finite E hh⟩

end DSWBlock.Lang

end

end zLangAlgebraic

section zLangBasis

/-! Passing full transcendence degree to the roots of a monic polynomial. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma replacement {x : ι → F} {y : κ → F} (hx : IsTranscendenceBasis K x)
    (hc : Fintype.card ι = Fintype.card κ)
    (hu : ∀ i, IsAlgebraic (IntermediateField.adjoin K (Set.range y)) (x i)) :
    IsTranscendenceBasis K y := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) F := by
    refine ⟨fun z => (hx.isAlgebraic.1 z).adjoin_of_forall_isAlgebraic ?_⟩
    rintro _ ⟨⟨i,rfl⟩,_⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (hu i)
  apply Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite
  rw [← hx.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Cardinal.mk_fintype,hc]

lemma algebraic_root (ha : ∀ i, IsAlgebraic K (f.coeff i)) (hf : f ≠ 0)
    {x : F} (hx : f.eval x=0) : IsAlgebraic K x := by
  let E := algebraicClosure K F
  have hl : f ∈ lifts (algebraMap E F) := by
    rw [lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨_,mem_algebraicClosure_iff.mpr (ha i)⟩,rfl⟩
  obtain ⟨b,rfl⟩ := (mem_lifts f).mp hl
  have he : IsAlgebraic E x :=
    ⟨b,fun e => hf (by rw [e,Polynomial.map_zero]),by rwa [eval_map_algebraMap] at hx⟩
  exact (isAlgebraic_iff_isIntegral.mp he).trans_isAlgebraic K

lemma enumerate (hf : f.Monic) (hs : f.Splits) (hd : f.natDegree = n) :
    ∃ y : Fin n → F, f = ∏ i, (X-C (y i)) := by
  have he : f.roots.toList.length = n := by rw [Multiset.length_toList,
    ← hs.natDegree_eq_card_roots,hd]
  rw [← he]
  refine ⟨f.roots.toList.get,?_⟩
  rw [← List.prod_ofFn,← Function.comp_def (f:=fun x => X-C x) (g:=f.roots.toList.get),
    ← List.map_ofFn,List.ofFn_get,← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList]
  exact hs.eq_prod_roots_of_monic hf

end DSWBlock.Lang

end

end zLangBasis

section zLangResidual

/-! Full independence of the roots left over after the moving and prescribed factors are removed. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

lemma extend_lift (S : IntermediateField K F) {p : F[X]} (hp : p ∈ lifts (algebraMap K F)) :
    p ∈ lifts (algebraMap S F) := by
  obtain ⟨a,ha,_⟩ := lift_const S p hp
  exact (mem_lifts p).mpr ⟨a,ha⟩

lemma product_lift {ι : Type} [Fintype ι] (K : Type) [Field K] [Algebra K F]
    (y : ι → F) :
    (∏ i, (X-C (y i))) ∈ lifts (algebraMap (IntermediateField.adjoin K (Set.range y)) F) := by
  let S := IntermediateField.adjoin K (Set.range y)
  let a (i) : S := ⟨y i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  apply (mem_lifts _).mpr
  refine ⟨∏ i, (X-C (a i)),?_⟩
  simp only [Polynomial.map_prod,Polynomial.map_sub,map_X,map_C]
  rfl

theorem Moving.residual {ι : Type} [Fintype ι] {x : ι → F}
    (hx : IsTranscendenceBasis K x) (mv : Moving q D U B L f g h V)
    (ho : (2:F) ≠ 0) (hq : (q:F)=0)
    (hD : D ∈ lifts (algebraMap K F)) (hU : U ∈ lifts (algebraMap K F))
    (hB : B ∈ lifts (algebraMap K F)) (hm : L.Monic) (hs : L.Splits)
    (hd : L.natDegree = Fintype.card ι)
    (hi : ∀ i, h.eval (x i) = 0 ∨ (∃ j, x i = f.coeff j) ∨ ∃ j, x i = g.coeff j) :
    ∃ y : Fin (Fintype.card ι) → F, IsTranscendenceBasis K y ∧ L = ∏ i, (X-C (y i)) := by
  obtain ⟨y,hy⟩ := enumerate hm hs hd
  refine ⟨y,replacement hx (by simp) ?_,hy⟩
  let S := IntermediateField.adjoin K (Set.range y)
  have hl : L ∈ lifts (algebraMap S F) := by rw [hy]; exact product_lift K y
  obtain ⟨hf,hg,hh⟩ := mv.algebraic ho hq (extend_lift S hD) (extend_lift S hU)
    (extend_lift S hB) hl
  intro i
  rcases hi i with hn|⟨j,hj⟩|⟨j,hj⟩
  · apply algebraic_root hh _ hn
    intro he
    exact mv.ne (by rw [mv.norm,he,mul_zero])
  · rw [hj]; exact hf j
  rw [hj]; exact hg j

end DSWBlock.Lang

end

end zLangResidual

section zLangAvoid

/-! Testing coprimality over a closed field and excluding a free scalar from a smaller closed field. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Lang
variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {f g h D U A B L V : F[X]} {n m l d q : ℕ}

lemma no_common [IsAlgClosed F] {a b : F[X]}
    (h : ∀ x : F, a.eval x = 0 → b.eval x ≠ 0) : IsCoprime a b := by
  rw [← EuclideanDomain.gcd_isUnit_iff]
  by_contra hn
  let t := EuclideanDomain.gcd a b
  have ht : t.degree ≠ 0 := fun e => hn (isUnit_iff_degree_eq_zero.mpr e)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root t ht
  have he (f : F[X]) (hm : t ∣ f) : f.eval x = 0 := by
    obtain ⟨g,rfl⟩ := hm
    rw [eval_mul,hx,zero_mul]
  exact h x (he _ (EuclideanDomain.gcd_dvd_left a b)) (he _ (EuclideanDomain.gcd_dvd_right a b))

lemma no_both {a b : F[X]} (h : IsCoprime a b) {x : F} (ha : a.eval x = 0) :
    b.eval x ≠ 0 := by
  intro hb
  have he := h.map (evalRingHom x)
  change IsCoprime (a.eval x) (b.eval x) at he
  simp [ha,hb] at he

lemma over_eval {x : F} (hx : x ∈ Set.range (algebraMap K F))
    (hf : f ∈ lifts (algebraMap K F)) : f.eval x ∈ Set.range (algebraMap K F) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨a,rfl⟩ := (mem_lifts f).mp hf
  exact ⟨aeval x a,by rw [eval_map_algebraMap,aeval_algebraMap_apply]⟩

lemma over_root [IsAlgClosed F] [IsAlgClosed K] {x : F}
    (hf : f ∈ lifts (algebraMap K F)) (hn : f≠0) (hx : f.eval x=0) :
    x ∈ Set.range (algebraMap K F) := by
  rw [← IntermediateField.mem_bot,← (IsAlgClosed.algebraicClosure_eq_bot_iff K F).mpr
    (inferInstance : IsAlgClosed K),mem_algebraicClosure_iff]
  obtain ⟨b,rfl⟩ := (mem_lifts _).mp hf
  exact ⟨b,fun e => hn (by rw [e,Polynomial.map_zero]),by rwa [eval_map_algebraMap] at hx⟩

lemma free_nonzero {x a b : F} (hx : x ∉ Set.range (algebraMap K F))
    (ha : a ∈ Set.range (algebraMap K F)) (hb : b ∈ Set.range (algebraMap K F))
    (hn : b≠0) : a+x*b ≠ 0 := by
  intro h
  apply hx
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  refine ⟨-u/v,?_⟩
  rw [dswRoot_map_div₀,dswRoot_map_neg,div_eq_iff hn]
  linear_combination -h

end DSWBlock.Lang

end

end zLangAvoid
