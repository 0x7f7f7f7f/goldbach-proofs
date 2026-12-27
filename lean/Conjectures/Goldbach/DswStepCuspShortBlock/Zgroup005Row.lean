import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup004Arr
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup003Join

section zRow

/-! Elementary row operations respecting a filtration by polynomial degree. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock

namespace Arr
variable {R : Type} [CommRing R] (x : R)

def upper : Arr R := ⟨1,x,0,1⟩
def turn : Arr R := ⟨0,-1,1,0⟩
def dil : Arr R := ⟨x,0,0,1⟩

@[simp] lemma det_upper : (upper x).det = 1 := by simp [upper,det]
@[simp] lemma det_turn : (turn : Arr R).det = 1 := by simp [turn,det]
@[simp] lemma det_dil : (dil x).det = x := by simp [dil,det]
@[simp] lemma upper_add (y : R) : upper x * upper y = upper (x+y) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [upper,add_comm]
@[simp] lemma upper_zero : upper (0:R) = 1 := rfl

lemma proportional {K : Type} [Field K] {A : Arr K} (hA : A.det = 0)
    (h : A.c ≠ 0 ∨ A.d ≠ 0) : ∃ k : K, A.a=k*A.c ∧ A.b=k*A.d := by
  rw [det,sub_eq_zero] at hA
  rcases h with h|h
  · refine ⟨A.a/A.c,by field_simp,?_⟩
    field_simp
    linear_combination -hA
  · refine ⟨A.b/A.d,?_,by field_simp⟩
    field_simp
    linear_combination hA

end Arr

open Arr
variable {K : Type} [Field K] {A : Arr K[X]} {u v s t : ℕ}

lemma Shape.turn (h : Shape u v s t A) : Shape v u s t (Arr.turn*A) := by
  constructor
  · simpa [Arr.turn] using h.c.neg
  · simpa [Arr.turn] using h.d.neg
  · simpa [Arr.turn] using h.a
  · simpa [Arr.turn] using h.b

lemma Tight.turn (h : Tight u v s t A) : Tight v u s t (Arr.turn*A) := by
  apply Tight.of_deg h.toShape.turn
  · simpa using h.deg.1
  · rw [det_mul,det_turn,one_mul,h.deg.2,add_comm]

lemma slot_monomial (h : v ≤ u) (k : K) :
    Slot u v (C k*X^(u-v)) ∧ rim u v (C k*X^(u-v)) = k := by
  constructor
  · exact .inr (by
      have hh : (C k*X^(u-v)).natDegree ≤ (C k).natDegree+(X^(u-v):K[X]).natDegree :=
        natDegree_mul_le
      rw [natDegree_C,natDegree_X_pow] at hh
      omega)
  · simp [rim,h]

lemma Slot.down {p : K[X]} (h : Slot u s p) (he : rim u s p = 0) :
    Slot (u-1) s p := (h.low he).imp_right fun _ => by omega

lemma Shape.down (h : Shape u v s t A) (hn : A.det ≠ 0)
    (ha : rim u s A.a = 0) (hb : rim u t A.b = 0) :
    0 < u ∧ Shape (u-1) v s t A := by
  refine ⟨?_,h.a.down ha,h.b.down hb,h.c,h.d⟩
  by_contra hh
  have e := (h.a.low ha).resolve_right (by omega)
  have f := (h.b.low hb).resolve_right (by omega)
  simp [Arr.det,e,f] at hn

lemma Shape.eliminate (h : Shape u v s t A) (hn : A.det ≠ 0)
    (hv : v ≤ u) (hz : (edge u v s t A).det = 0)
    (hp : rim v s A.c ≠ 0 ∨ rim v t A.d ≠ 0) :
    0 < u ∧ ∃ P : Arr K[X], P.det = 1 ∧ Shape (u-1) v s t (P*A) := by
  obtain ⟨k,ha,hb⟩ := proportional hz hp
  change rim u s A.a = k * rim v s A.c at ha
  change rim u t A.b = k * rim v t A.d at hb
  let z : K[X] := C k*X^(u-v)
  have hs : Slot u v z := (slot_monomial hv k).1
  have he : rim u v z = k := (slot_monomial hv k).2
  have hh : Shape u v s t (upper (-z)*A) := by
    constructor
    · simpa [upper,sub_eq_add_neg] using h.a.sub (hs.mul h.c)
    · simpa [upper,sub_eq_add_neg] using h.b.sub (hs.mul h.d)
    · simpa [upper] using h.c
    · simpa [upper] using h.d
  have hu := hh.down (by simpa using hn)
    (by simp [upper,rim_mul hs h.c,he,ha]) (by simp [upper,rim_mul hs h.d,he,hb])
  exact ⟨hu.1,_,det_upper _,hu.2⟩

end DSWBlock

end

end zRow

section zReduced

/-! Reduction of an arbitrary polynomial matrix by determinant-one row
operations. Its two sorted row weights are intrinsic. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] {A B M N : Arr K[X]} {s t u v i j : ℕ}

lemma any_shape (A : Arr K[X]) (s t : ℕ) : ∃ n, Shape n n s t A := by
  exact ⟨A.a.natDegree+A.b.natDegree+A.c.natDegree+A.d.natDegree+s+t,
    .inr (by omega),.inr (by omega),.inr (by omega),.inr (by omega)⟩

lemma raw_reduction (hn : M.det ≠ 0) (s t : ℕ) :
    ∃ u v, v ≤ u ∧ ∃ P : Arr K[X], P.det = 1 ∧ Tight u v s t (P*M) := by
  let GoodN := fun n => ∃ u v : ℕ, u+v=n ∧ ∃ P : Arr K[X], P.det=1 ∧ Shape u v s t (P*M)
  have ex : ∃ n, GoodN n := by
    obtain ⟨n,h⟩ := any_shape M s t
    exact ⟨_,n,n,rfl,1,det_one,by simpa using h⟩
  have he : ∃ u v : ℕ, v ≤ u ∧ u+v = Nat.find ex ∧
      ∃ P : Arr K[X], P.det=1 ∧ Shape u v s t (P*M) := by
    obtain ⟨u,v,he,P,hp,hs⟩ := Nat.find_spec ex
    rcases le_total v u with h|h
    · exact ⟨u,v,h,he,P,hp,hs⟩
    exact ⟨v,u,h,by omega,turn*P,by simp [hp],by rw [mul_assoc]; exact hs.turn⟩
  obtain ⟨u,v,hv,he,P,hp,hs⟩ := he
  have hz : (P*M).det ≠ 0 := by simpa [hp] using hn
  refine ⟨u,v,hv,P,hp,hs,?_⟩
  intro h
  by_cases hg : rim v s (P*M).c ≠ 0 ∨ rim v t (P*M).d ≠ 0
  · obtain ⟨hu,N,hN,hb⟩ := hs.eliminate hz hv h hg
    have hw : GoodN (u-1+v) := ⟨_,_,rfl,N*P,by simp [hN,hp],by rwa [mul_assoc]⟩
    have := Nat.find_min' ex hw
    omega
  push Not at hg
  obtain ⟨h₁,h₂⟩ := hg
  have hx := hs.turn.down (by simpa using hz)
    (by simp only [mul_a,Arr.turn,zero_mul,zero_add,neg_one_mul,rim_neg,h₁,neg_zero])
    (by simp only [mul_b,Arr.turn,zero_mul,zero_add,neg_one_mul,rim_neg,h₂,neg_zero])
  have hw : GoodN (v-1+u) := ⟨_,_,rfl,turn*P,by simp [hp],by rw [mul_assoc]; exact hx.2⟩
  have := Nat.find_min' ex hw
  omega

lemma reduce (hn : M.det ≠ 0) (s t : ℕ) :
    ∃ u v, v ≤ u ∧ ∃ B : Arr K[X], B.det=M.det ∧ Tight u v s t B ∧
      ∃ N : Arr K[X], N.det = 1 ∧ N*B=M := by
  obtain ⟨u,v,hv,P,hp,h⟩ := raw_reduction hn s t
  exact ⟨u,v,hv,P*M,by simp [hp],h,P.adj,by simp [hp],by rw [← mul_assoc,adj_mul,hp,
    scalar_one,one_mul]⟩

lemma Tight.unique (he : N*B=A) (hn : N.det = 1)
    (hb : Tight u v s t B) (ha : Tight i j s t A) (h₁ : v ≤ u) (h₂ : j ≤ i) :
    i=u ∧ j=v ∧ Shape u v u v N := by
  subst A
  have hs := ha.toShape.reflect hb
  have hd := ha.deg.2
  rw [det_mul,hn,one_mul,hb.deg.2] at hd
  have hh : j ≥ v := by
    by_contra hh
    have hc := hs.c.resolve_right (by omega)
    have h := hs.d.resolve_right (by omega)
    simp [Arr.det,hc,h] at hn
  have hu : i ≥ u := by
    by_contra hu
    have ha := hs.a.resolve_right (by omega)
    have hc := hs.c.resolve_right (by omega)
    simp [Arr.det,ha,hc] at hn
  have hi : i=u := by omega
  have hj : j=v := by omega
  exact ⟨hi,hj,by rwa [hi,hj] at hs⟩

end DSWBlock

end

end zReduced

section zBox

/-! Finite sets of bounded maps of a given determinant, and automorphisms at
fixed weights. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K]
variable {A B M N : Arr K[X]} {s t u v i j : ℕ} {H : K[X]}

def box (u v s t : ℕ) (H : K[X]) : Finset (Arr K[X]) :=
  (((V K (u+1) ×ˢ V K (u+1)) ×ˢ (V K (v+1) ×ˢ V K (v+1))).image
     (fun p => (⟨p.1.1,p.1.2,p.2.1,p.2.2⟩ : Arr K[X]))).filter
       (fun M => M.det=H ∧ Shape u v s t M)

lemma mem_box : M ∈ box u v s t H ↔ M.det=H ∧ Shape u v s t M := by
  rw [box,mem_filter,and_iff_right_of_imp]
  intro h
  exact mem_image.mpr ⟨((M.a,M.b),(M.c,M.d)),mem_product.mpr
    ⟨mem_product.mpr ⟨h.2.a.mem,h.2.b.mem⟩,mem_product.mpr ⟨h.2.c.mem,h.2.d.mem⟩⟩,rfl⟩

def bases (u v s t : ℕ) (H : K[X]) := (box u v s t H).filter (fun M => (edge u v s t M).det ≠ 0)

lemma mem_bases : B ∈ bases u v s t H ↔ B.det=H ∧ Tight u v s t B := by
  rw [bases,mem_filter,mem_box]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.toShape⟩,h.2.full⟩⟩

def autos (K : Type) [Field K] [Fintype K] (u v : ℕ) := box u v u v (1:K[X])

lemma mem_autos : A ∈ autos K u v ↔ A.det=1 ∧ Shape u v u v A := mem_box

lemma tight_auto (h : A ∈ autos K u v) : Tight u v u v A := by
  obtain ⟨ha,hb⟩ := mem_autos.mp h
  exact Tight.of_deg hb (by simp [ha]) (by simp [ha])

lemma adj_auto (h : A ∈ autos K u v) : A.adj ∈ autos K u v := by
  obtain ⟨ha,hb⟩ := mem_autos.mp h
  exact mem_autos.mpr ⟨by rwa [det_adj],hb.d.mono (by omega),hb.b.neg,hb.c.neg,hb.a.mono (by omega)⟩

lemma card_autos (K : Type) [Field K] [Fintype K] (u v : ℕ) :
    Fintype.card K^(u-v) ≤ (autos K u v).card := by
  have hu : (V K (u-v)).image upper ⊆ autos K u v := by
    intro A hA
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    exact mem_autos.mpr ⟨det_upper x,.inr (by simp [upper]),
      (show Slot u v x from (mem_iff.mp hx).imp_right fun _ => by omega),slot_zero _ _,.inr (by simp [upper])⟩
  have hi : Function.Injective (upper (R := K[X])) := fun _ _ e => congrArg Arr.b e
  simpa only [card_image_of_injective _ hi,CuspWindow.count] using card_le_card hu

lemma card_autos_pos (K : Type) [Field K] [Fintype K] (u v : ℕ) :
    0 < ((autos K u v).card : ℝ) := by
  exact_mod_cast (show 0 < (autos K u v).card from
    lt_of_lt_of_le (pow_pos (Fintype.card_pos (α := K)) _) (card_autos K u v))

def types (u v : ℕ) := ((range (u+1)) ×ˢ (range (v+1))).filter (fun p => p.2 ≤ p.1)

lemma mem_types : (i,j) ∈ types u v ↔ i ≤ u ∧ j ≤ v ∧ j ≤ i := by
  simp [types,and_assoc]

omit [Fintype K] in
lemma Shape.output (h : Shape u v i j N) (hn : N.det=1) (ht : v ≤ u) (hs : j ≤ i) :
    (i,j) ∈ types u v := by
  refine mem_types.mpr ⟨?_,?_,hs⟩
  · by_contra hh
    have ha := h.a.resolve_right (by omega)
    have hc := h.c.resolve_right (by omega)
    simp [Arr.det,ha,hc] at hn
  · by_contra hh
    have hc := h.c.resolve_right (by omega)
    have hd := h.d.resolve_right (by omega)
    simp [Arr.det,hc,hd] at hn

end DSWBlock

end

end zBox

section zMultiplicity

/-! Every bounded map of nonzero determinant has exactly one sorted type of
factorization. The number of factorizations of that type equals the order of
its automorphism group. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K]
variable {A B M N : Arr K[X]} {s t u v i j : ℕ} {H : K[X]}

def decs (u v s t : ℕ) (H : K[X]) (p : ℕ × ℕ) :=
  bases p.1 p.2 s t H ×ˢ box u v p.1 p.2 (1:K[X])

lemma mem_decs : (B,N) ∈ decs u v s t H (i,j) ↔
    (B.det=H ∧ Tight i j s t B) ∧ (N.det=1 ∧ Shape u v i j N) := by
  simp only [decs,mem_product,mem_bases,mem_box]

lemma dec_product (h : (B,N) ∈ decs u v s t H (i,j)) :
    N*B ∈ box u v s t H := by
  obtain ⟨⟨hb,hg⟩,hn,hs⟩ := mem_decs.mp h
  exact mem_box.mpr ⟨by rw [det_mul,hn,hb,one_mul],hs.mul hg.toShape⟩

lemma dec_exists (hv : v ≤ u) (hh : H ≠ 0) (hM : M ∈ box u v s t H) :
    ∃ p ∈ types u v, ∃ z ∈ decs u v s t H p, z.2*z.1=M := by
  obtain ⟨hm,hs⟩ := mem_box.mp hM
  obtain ⟨i,j,hj,B,hb,hg,N,hn,rfl⟩ := reduce (hm ▸ hh : M.det ≠ 0) s t
  have hf := hs.reflect hg
  exact ⟨(i,j),hf.output hn hv hj,(B,N),mem_decs.mpr ⟨⟨hb.trans hm,hg⟩,hn,hf⟩,rfl⟩

lemma dec_change {p q : ℕ × ℕ} {x y : Arr K[X] × Arr K[X]}
    (hp : p ∈ types u v) (hq : q ∈ types u v)
    (hx : x ∈ decs u v s t H p) (hy : y ∈ decs u v s t H q)
    (he : x.2*x.1=y.2*y.1) : p=q ∧ y.2.adj*x.2 ∈ autos K p.1 p.2 := by
  obtain ⟨i,j⟩ := p
  obtain ⟨m,n⟩ := q
  obtain ⟨B,N⟩ := x
  obtain ⟨C,D⟩ := y
  obtain ⟨⟨_,hb⟩,hn,_⟩ := mem_decs.mp hx
  obtain ⟨⟨_,hc⟩,hd,_⟩ := mem_decs.mp hy
  change N*B=D*C at he
  have ha : (D.adj*N).det=1 := by simp [hn,hd]
  have hw : (D.adj*N)*B=C := by rw [mul_assoc,he,← mul_assoc,adj_mul,hd,scalar_one,one_mul]
  obtain ⟨hm,hn',hs⟩ := Tight.unique hw ha hb hc (mem_types.mp hp).2.2 (mem_types.mp hq).2.2
  exact ⟨by rw [hm,hn'],mem_autos.mpr ⟨ha,hs⟩⟩

lemma dec_count {p : ℕ × ℕ} {x : Arr K[X] × Arr K[X]}
    (hp : p ∈ types u v) (hx : x ∈ decs u v s t H p) :
    ((decs u v s t H p).filter (fun y => y.2*y.1=x.2*x.1)).card = (autos K p.1 p.2).card := by
  obtain ⟨i,j⟩ := p
  obtain ⟨B,N⟩ := x
  obtain ⟨⟨hb,hg⟩,hn,hs⟩ := mem_decs.mp hx
  symm
  apply card_bij (fun T _ => (T*B,N*T.adj))
  · intro T ht
    obtain ⟨hd,hu⟩ := mem_autos.mp ht
    refine mem_filter.mpr ⟨mem_decs.mpr ⟨⟨by simp [hd,hb],(tight_auto ht).mul hg⟩,
      by simp [hn,hd],hs.mul (mem_autos.mp (adj_auto ht)).2⟩,?_⟩
    change N*T.adj*(T*B)=N*B
    rw [mul_assoc,← mul_assoc T.adj,adj_mul,hd,scalar_one,one_mul]
  · intro T _ U _ h
    exact Arr.mul_cancel T U hg.deg.1 (congrArg Prod.fst h)
  · rintro ⟨C,D⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    have ht := (dec_change hp hp hx h he.symm).2
    obtain ⟨⟨_,_⟩,hd,_⟩ := mem_decs.mp h
    change D*C=N*B at he
    refine ⟨D.adj*N,ht,Prod.ext ?_ ?_⟩
    · change D.adj*N*B=C
      rw [mul_assoc,← he,← mul_assoc,adj_mul,hd,scalar_one,one_mul]
    · change N*(D.adj*N).adj=D
      have he' : D*(D.adj*N)=N := by rw [← mul_assoc,mul_adj,hd,scalar_one,one_mul]
      have hd' := (mem_autos.mp ht).1
      change (D.adj*N).det=1 at hd'
      calc
        _ = D*(D.adj*N)*(D.adj*N).adj := by rw [he']
        _ = D := by rw [mul_assoc,mul_adj,hd',scalar_one,mul_one]

end DSWBlock

end

end zMultiplicity

section zExpand

/-! Exact change of variables through reduced polynomial bases. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K]
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {M : Arr K[X]} {s t u v : ℕ} {H : K[X]}

def invAut (K : Type) [Field K] [Fintype K] (p : ℕ × ℕ) : ℝ := ((autos K p.1 p.2).card : ℝ)⁻¹

lemma dec_average (hv : v ≤ u) (hh : H ≠ 0) (hM : M ∈ box u v s t H) (e : E) :
    (∑ p ∈ types u v, invAut K p •
      ∑ y ∈ decs u v s t H p, if y.2*y.1=M then e else 0) = e := by
  obtain ⟨p,hp,x,hx,rfl⟩ := dec_exists hv hh hM
  rw [sum_eq_single_of_mem p hp]
  · rw [← sum_filter,sum_const,dec_count hp hx,← Nat.cast_smul_eq_nsmul ℝ,
      invAut,inv_smul_smul₀ (card_autos_pos K _ _).ne']
  intro q hq hn
  rw [sum_eq_zero (fun y hy =>
    ite_eq_right (fun he => hn (dec_change hq hp hy hx he).1)),smul_zero]

lemma sum_box (hv : v ≤ u) (hh : H ≠ 0) (s t : ℕ) (f : Arr K[X] → E) :
    (∑ M ∈ box u v s t H, f M) =
      ∑ p ∈ types u v, invAut K p •
        ∑ B ∈ bases p.1 p.2 s t H, ∑ N ∈ box u v p.1 p.2 (1:K[X]), f (N*B) := by
  calc
    _ = ∑ M ∈ box u v s t H, ∑ p ∈ types u v, invAut K p •
        ∑ y ∈ decs u v s t H p, if y.2*y.1=M then f M else 0 :=
      sum_congr rfl fun M hM => (dec_average hv hh hM (f M)).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [← smul_sum,sum_comm]
      congr 1
      refine Eq.trans (b := ∑ y ∈ decs u v s t H p, f (y.2*y.1)) ?_ (sum_product _ _ _)
      refine sum_congr rfl fun ⟨B,N⟩ h => ?_
      rw [sum_ite_eq,ite_eq_left (dec_product h)]

def packet (u v s t : ℕ) (H : K[X]) (P : Arr K → Prop) :=
  (box u v s t H).filter fun M => P (edge u v s t M)

lemma mem_packet {P : Arr K → Prop} :
    M ∈ packet u v s t H P ↔ M.det=H ∧ Shape u v s t M ∧ P (edge u v s t M) := by
  simp only [packet,mem_filter,mem_box,and_assoc]

def framed (u v s t : ℕ) (H : K[X]) (D : Arr K) :=
  (bases u v s t H).filter (fun B => edge u v s t B=D)

lemma sum_packet (hv : v ≤ u) (hh : H ≠ 0) (s t : ℕ) (P : Arr K → Prop) (f : Arr K[X] → E) :
    (∑ M ∈ packet u v s t H P, f M) =
      ∑ p ∈ types u v, invAut K p • ∑ D : Arr K,
        ∑ B ∈ framed p.1 p.2 s t H D,
          ∑ N ∈ packet u v p.1 p.2 (1:K[X]) (fun A => P (A*D)), f (N*B) := by
  rw [packet,sum_filter,sum_box hv hh]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  rw [← sum_fiberwise (bases p.1 p.2 s t H) (edge p.1 p.2 s t)]
  refine sum_congr rfl fun D _ => sum_congr rfl fun B hb => ?_
  obtain ⟨hb,hd⟩ := mem_filter.mp hb
  rw [packet,sum_filter]
  refine sum_congr rfl fun N hn => ?_
  rw [edge_mul (mem_box.mp hn).2 (mem_bases.mp hb).2.toShape,hd]

end DSWBlock

end

end zExpand

section zWindow

/-! Decomposition of polynomial windows by the last coefficient. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {s : ℕ}
variable {E : Type} [AddCommMonoid E]

lemma V_shift_sum {u : K[X]} (hu : u ∈ V K s) (f : K[X] → E) :
    (∑ v ∈ V K s, f (u+v)) = ∑ v ∈ V K s, f v := by
  refine sum_nbij' (u + ·) (· - u) (fun _ hx => V_add hu hx) (fun _ hx => V_sub hx hu)
    (by intros; abel) (by intros; abel) (by intros; rfl)

lemma V_neg_sum (s : ℕ) (f : K[X] → E) :
    (∑ v ∈ V K s, f (-v)) = ∑ v ∈ V K s, f v := by
  exact sum_nbij' (-·) (-·) (fun _ hx => V_neg hx) (fun _ hx => V_neg hx)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (by intros; rfl)

lemma V_scale_sum (u : Kˣ) (s : ℕ) (f : K[X] → E) :
    (∑ v ∈ V K s, f (kc u*v)) = ∑ v ∈ V K s, f v :=
  sum_nbij' (kc u * ·) (kc u⁻¹ * ·) (fun _ hx => V_scale hx _) (fun _ hx => V_scale hx _)
    (fun _ _ => inv_kc_mul _ _) (fun _ _ => kc_mul _ _) (by intros; rfl)

lemma M_scale_sum (u : Kˣ) (s : ℕ) (f : K[X] → E) :
    (∑ a : ↥(M K s), f (kc u * a.val)) =
    ∑ v ∈ V K s, f (kc u * X^s + v) := by
  have he := sum_attach (M K s) (fun a => f (kc u*a))
  rw [attach_eq_univ] at he
  rw [he]
  rw [M,sum_image (add_right_injective _).injOn]
  simp only [mul_add]
  exact V_scale_sum u s (fun v => f (kc u*X^s+v))

lemma last_mem (u : K) (s : ℕ) : C u * X^s ∈ V K (s+1) := by
  exact V_scale (mem_iff.mpr (.inr (by simp))) _

lemma sum_V_succ (s : ℕ) (f : K[X] → E) :
    (∑ v ∈ V K (s+1), f v) = ∑ a : K, ∑ v ∈ V K s, f (C a * X^s + v) := by
  let g : K × K[X] → K[X] := fun z => C z.1 * X^s + z.2
  let S := (univ : Finset K) ×ˢ V K s
  have hc : ∀ z ∈ S, (g z).coeff s = z.1 := by
    intro z hz
    have h : z.2.coeff s = 0 := by
      rcases mem_iff.mp (mem_product.mp hz).2 with hh|hh
      · simp [hh]
      exact coeff_eq_zero_of_natDegree_lt hh
    simp [g,h]
  have hi : Set.InjOn g ↑S := by
    intro x hx y hy he
    have he' : x.1 = y.1 := by rw [← hc x hx,he,hc y hy]
    unfold g at he
    rw [he'] at he
    exact Prod.ext he' (add_left_cancel he)
  have hs : S.image g = V K (s+1) := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact V_add (last_mem z.1 s) (V_subset (Nat.le_succ _) (mem_product.mp hz).2)
    rw [card_image_of_injOn hi]
    unfold S
    rw [card_product,card_univ,CuspWindow.count,CuspWindow.count,
      pow_succ']
  rw [← hs,sum_image hi]
  unfold S
  rw [sum_product]

lemma sum_V_zero (f : K[X] → E) : (∑ v ∈ V K 0, f v) = f 0 := by
  have hh : V K 0 = {0} := by ext; simp [mem_iff]
  rw [hh,sum_singleton]

lemma sum_V_one (f : K[X] → E) : (∑ v ∈ V K 1, f v) = ∑ a : K, f (C a) := by
  rw [sum_V_succ 0]
  simp only [pow_zero,mul_one]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_V_zero (fun v => f (C a+v)), add_zero]

lemma sum_units_zero (f : K → E) :
    (∑ a : K, f a) = f 0 + ∑ u : Kˣ, f (u:K) := by
  rw [← add_sum_erase _ _ (mem_univ (0:K))]
  congr 1
  symm
  refine sum_bij (fun u _ => (u:K)) (fun u _ => mem_erase.mpr ⟨u.ne_zero,mem_univ _⟩)
    (fun _ _ _ _ he => Units.ext he) ?_ (by intros; rfl)
  intro a ha
  exact ⟨Units.mk0 a (mem_erase.mp ha).1,mem_univ _,rfl⟩

end DSWBlock

end

end zWindow
