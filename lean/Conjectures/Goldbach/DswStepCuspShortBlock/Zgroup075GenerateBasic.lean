import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup074SurfaceFrame
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zGenerateBasic

/-! Elementary matrices in the determinant-one group over an arbitrary commutative ring. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}

def high (x : R) : SL R := ⟨⟨1,x,0,1⟩,by simp [Arr.det]⟩
def low (x : R) : SL R := ⟨⟨1,0,x,1⟩,by simp [Arr.det]⟩
def flip (R : Type) [CommRing R] : SL R := ⟨Arr.turn,det_turn⟩
def tor (x : Rˣ) : SL R := ⟨⟨x,0,0,↑(x⁻¹)⟩,by simp [Arr.det]⟩

@[simp] lemma mat_high (x : R) : mat (high x)=⟨1,x,0,1⟩ := rfl
@[simp] lemma mat_low (x : R) : mat (low x)=⟨1,0,x,1⟩ := rfl
@[simp] lemma mat_flip : mat (flip R)=⟨0,-1,1,0⟩ := rfl
@[simp] lemma mat_tor (x : Rˣ) : mat (tor x)=⟨x,0,0,↑(x⁻¹)⟩ := rfl

@[simp] lemma high_add (x y : R) : high (x+y)=high x*high y := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [add_comm]

@[simp] lemma high_neg (x : R) : high (-x)=(high x)⁻¹ := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj]

@[simp] lemma low_add (x y : R) : low (x+y)=low x*low y := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [add_comm]

lemma flip_high (x : R) : flip R * high x * (flip R)⁻¹=low (-x) := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj]

lemma flip_low (x : R) : flip R * low x * (flip R)⁻¹=high (-x) := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj]

@[simp] lemma send_high (π : R →+* S) (x : R) : send π (high x)=high (π x) := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map]

@[simp] lemma send_low (π : R →+* S) (x : R) : send π (low x)=low (π x) := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map]

end Generate
end DSWBlock.Cover

end

end zGenerateBasic

section zGenerateUnit

/-! Over an Artinian coefficient ring one shear suffices to give a unit pivot. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}

lemma choose_pivot [IsArtinianRing R] {a b c d : R} (he : a*d-b*c=1) :
    ∃ u : R, IsUnit (a+u*c) := by
  obtain ⟨e,hs⟩ := support_exists a
  refine ⟨1-e,?_⟩
  by_contra hu
  obtain ⟨I,hi,hm⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hu)
  have hx : a+(1-e)*c ∈ I := hm (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have hy := I.mul_mem_left e hx
  rw [mul_add,← mul_assoc,mul_sub,mul_one,hs.idem,sub_self,zero_mul,add_zero] at hy
  have ha : a ∈ I := by
    rcases hi.isPrime.mem_or_mem hy with h|h
    · obtain ⟨n,hn⟩ := hs.stable
      exact hi.isPrime.mem_of_pow_mem n (hn ▸ I.mul_mem_right _ h)
    exact h
  have hc : c ∈ I := by
    have h := I.add_mem ((I.add_mem_iff_right ha).mp hx)
      (I.mul_mem_right c (I.mem_of_dvd hs.dvd ha))
    simpa only [sub_mul,one_mul,sub_add_cancel] using h
  have hh := I.sub_mem (I.mul_mem_right d ha) (I.mul_mem_left b hc)
  rw [he] at hh
  exact hi.ne_top (top_unique fun x _ => by simpa using I.mul_mem_left x hh)

lemma pivot [IsArtinianRing R] (g : SL R) :
    ∃ u : R, IsUnit (mat (high u*g)).a := by
  obtain ⟨u,hu⟩ := choose_pivot (mat_det g)
  exact ⟨u,by simpa only [mat_mul,mat_high,mul_a,one_mul] using hu⟩

end Generate
end DSWBlock.Cover

end

end zGenerateUnit

section zGenerateDiag

/-! The diagonal torus and the big cell have explicit decompositions in shears. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}

lemma flip_formula :
    flip R=low 1*high (-1)*low 1 := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj]

lemma tor_formula (u : Rˣ) : tor u=high (u:R)*low (-(↑u⁻¹:R))*high (u:R)*flip R := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [mul_assoc]

lemma cell_formula (u : Rˣ) (he : (mat g).a=(u:R)) :
    g=low ((mat g).c*↑u⁻¹) * tor u * high ((mat g).b*↑u⁻¹) := by
  have hd := mat_det g
  rw [det,he] at hd
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [he,mul_assoc]
  · rw [mul_left_comm,Units.mul_inv,mul_one]
  linear_combination (↑u⁻¹:R)*hd - (mat g).d * (Units.mul_inv u)

end Generate
end DSWBlock.Cover

end

end zGenerateDiag

section zGenerateCell

/-! Shear generation, together with explicit torus commutators. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}

lemma elementary [IsArtinianRing R] {P : SL R → Prop}
    (hm : ∀ g h, P g → P h → P (g*h))
    (hu : ∀ x, P (high x)) (hl : ∀ x, P (low x)) (g : SL R) : P g := by
  have h₀ : P (flip R) := by rw [flip_formula];exact hm _ _ (hm _ _ (hl _) (hu _)) (hl _)
  have ht (a : Rˣ) : P (tor a) := by
    rw [tor_formula]
    exact hm _ _ (hm _ _ (hm _ _ (hu _) (hl _)) (hu _)) h₀
  obtain ⟨u,hv⟩ := pivot g
  obtain ⟨v,hv⟩ := hv
  have hp : P (high u*g) := by
    rw [cell_formula v hv.symm]
    exact hm _ _ (hm _ _ (hl _) (ht _)) (hu _)
  simpa using hm _ _ (hu (-u)) hp

def bracket (g h : SL R) := g*h*g⁻¹*h⁻¹

lemma send_bracket (π : R →+* S) (g h : SL R) :
    send π (bracket g h)=bracket (send π g) (send π h) := by simp [bracket]

lemma high_comm (x : R) (u : Rˣ) :
    bracket (tor u) (high x)=high (((u:R)^2-1)*x) := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [bracket,adj]; ring

lemma low_comm (x : R) (u : Rˣ) :
    bracket (tor u⁻¹) (low x)=low (((u:R)^2-1)*x) := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [bracket,adj]; ring

end Generate
end DSWBlock.Cover

end

end zGenerateCell

section zGenerateKernel

/-! Compute congruence kernels and their products in arbitrary coefficient rings. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}

def Flat (x : R) (g : SL R) : Prop := ∃ B, mat g=1+scalar x*B

lemma Flat.mul (hg : Flat x g) (hh : Flat x h) : Flat x (g*h) := by
  obtain ⟨A,ha⟩ := hg
  obtain ⟨B,hb⟩ := hh
  refine ⟨A*mat h+B,?_⟩
  rw [mat_mul,ha,add_mul,one_mul]
  rw [mul_add,← mul_assoc,hb]
  abel

lemma Flat.map (π : R →+* S) (hg : Flat x g) : Flat (π x) (send π g) := by
  obtain ⟨A,ha⟩ := hg
  exact ⟨A.map π,by rw [mat_send,ha,map_sum,Arr.map_mul,map_scalar,Arr.map_one]⟩

lemma flat_high (x y : R) : Flat x (high (x*y)) := by
  refine ⟨⟨0,y,0,0⟩,?_⟩
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar]

lemma flat_low (x y : R) : Flat x (low (x*y)) := by
  refine ⟨⟨0,0,y,0⟩,?_⟩
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar]

lemma flat_unit (x : R) : Flat x 1 := ⟨0,by simp⟩

lemma Flat.reduce (π : R →+* S) (hx : π x=0) (hg : Flat x g) : send π g=1 := by
  obtain ⟨A,ha⟩ := hg.map π
  exact mat_ext (by rw [ha,hx,scalar_zero,zero_mul,add_zero,mat_one])

end Generate
end DSWBlock.Cover

end

end zGenerateKernel

section zGenerateOrder

/-! Taking a group commutator multiplies the orders of congruence. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}

lemma scalar_pair (A B : Arr R) (x y : R) :
    scalar x*A*(scalar y*B)=scalar (x*y)*(A*B) := by
  rw [← mul_assoc,mul_assoc _ A,← scalar_comm A y,← mul_assoc,scalar_mul,mul_assoc]

lemma bracket_mat {A B : Arr R} (ha : mat g=1+scalar x*A) (hb : mat h=1+scalar y*B) :
    mat (bracket g h)=1+scalar (x*y)*((A*B-B*A)*mat (g⁻¹*h⁻¹)) := by
  have hd : mat (g*h)-mat (h*g)=scalar (x*y)*(A*B-B*A) := by
    rw [mat_mul,mat_mul,ha,hb]
    simp only [add_mul,mul_add,one_mul,mul_one,scalar_pair,mul_comm y x,mul_sub]
    abel
  rw [← mul_assoc,← hd,sub_mul,← mat_mul,← mat_mul,
    show h*g*(g⁻¹*h⁻¹)=1 by group,mat_one,add_sub_cancel]
  exact congrArg mat (by unfold bracket;group)

lemma Flat.commOrder (hg : Flat x g) (hh : Flat y h) : Flat (x*y) (bracket g h) := by
  obtain ⟨_,ha⟩ := hg
  obtain ⟨_,hb⟩ := hh
  exact ⟨_,bracket_mat ha hb⟩

lemma Flat.commute (hg : Flat x g) (hh : Flat y h) (hxy : x*y=0) : g*h=h*g := by
  have hz := hg.commOrder hh
  rw [hxy] at hz
  obtain ⟨B,hb⟩ := hz
  have he : bracket g h=1 := mat_ext (by simp [hb])
  calc
    g*h=bracket g h*(h*g) := by unfold bracket; group
    _=h*g := by rw [he,one_mul]

end Generate
end DSWBlock.Cover

end

end zGenerateOrder

section zGenerateDeep

/-! A commutator with a constant lower shear isolates the new additive layer. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}

lemma first_comm (ht : t*(t*f)=0) :
    mat (bracket (high t) (low f))=⟨1+t*f,0,f*(t*f),1-t*f⟩ := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [bracket,adj] <;> first | ring1 | linear_combination -f*ht | linear_combination f * ht |
    linear_combination -ht

lemma second_comm (ht : t*(t*f)=0) :
    bracket (low 1) (bracket (high t) (low f))=low (2*(t*f)) := by
  have hw : (t*f)*(t*f)=0 := by linear_combination f * ht
  apply mat_ext
  rw [bracket,mat_mul,mat_mul,mat_mul,mat_inv,mat_inv,first_comm ht]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj] <;> first | linear_combination -2*hw | linear_combination -hw

lemma bracket_approx (he : Flat w (b⁻¹*h)) (hg : Flat t g) (ht : t*w=0) :
    bracket g h=bracket g b := by
  have hh := hg.commute he ht
  have hi : (b⁻¹*h)*g⁻¹=g⁻¹*(b⁻¹*h) := by
    exact (Commute.inv_left (show Commute g (b⁻¹*h) from hh)).symm
  calc
    _ = g*b*((b⁻¹*h)*g⁻¹)*h⁻¹ := by unfold bracket;group
    _ = _ := by rw [hi]; unfold bracket;group

end Generate
end DSWBlock.Cover

end

end zGenerateDeep

section zGenerateTangent

/-! Every first-order determinant-one perturbation is a product of three elementary perturbations. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}

lemma flat_product (hw : w*w=0) (A B : Arr R) :
    (1+scalar w*A)*(1+scalar w*B) = 1 + scalar w*(A+B) := by
  rw [mul_add,mul_one,add_mul,one_mul,scalar_pair,hw,scalar_zero,zero_mul,add_zero,
    mul_add,add_assoc]

lemma flat_factor (hw : w*w=0) (hg : Flat w g) : ∃ a b c : R,
    g=low (-1)*high (w*a)*low 1*high (w*b)*low (w*c) := by
  obtain ⟨A,ha⟩ := hg
  have hd := mat_det g
  rw [ha] at hd
  simp [Arr.det,scalar] at hd
  have hh : w*A.d= -(w*A.a) := by
    linear_combination hd - (A.a*A.d-A.b*A.c)*hw
  refine ⟨A.a,A.b-A.a,A.c+A.a,?_⟩
  have hj : mat (low (-1)*high (w*A.a)*low 1) =
      1+scalar w*⟨A.a,A.a,-A.a,-A.a⟩ := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar]; ring
  have hu (b : R) : mat (high (w*b))=1+scalar w*⟨0,b,0,0⟩ := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar]
  have hl (c : R) : mat (low (w*c))=1+scalar w*⟨0,0,c,0⟩ := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar]
  apply mat_ext
  rw [ha,mat_mul,mat_mul,hj,hu,hl,flat_product hw,flat_product hw]
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar,hh]

end Generate
end DSWBlock.Cover

end

end zGenerateTangent

section zGenerateLayer

/-! A group surjecting at the previous modulus contains the whole repeated-root kernel. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}

lemma bracket_mem (hg : g ∈ G) (hh : h ∈ G) : bracket g h ∈ G :=
  G.mul_mem (G.mul_mem (G.mul_mem hg hh) (G.inv_mem hg)) (G.inv_mem hh)

lemma deep_low (hg : high t ∈ G) (hl : low 1 ∈ G) (ht : t*w=0)
    (hf : t*f=w) (hu : IsUnit (2:R))
    (hm : ∀ x, ∃ h ∈ G, Flat w ((low x)⁻¹*h)) (x : R) : low (w*x) ∈ G := by
  obtain ⟨c,hc⟩ := hu
  let a := f*(↑c⁻¹*x)
  have he : t*a=w*(↑c⁻¹*x) := by rw [show a=f*(↑c⁻¹*x) from rfl,← mul_assoc,hf]
  obtain ⟨b,hb,hb'⟩ := hm a
  have hp := bracket_mem hl (bracket_mem hg hb)
  have hd : Flat t (high t) := by simpa using flat_high t 1
  have hh : t*(t*a)=0 := by rw [he,← mul_assoc,ht,zero_mul]
  rw [bracket_approx hb' hd ht,second_comm hh,he,mul_left_comm,← hc,← mul_assoc (↑c:R),
    Units.mul_inv,one_mul] at hp
  exact hp

lemma deepen (hg : high t ∈ G) (hl : low 1 ∈ G) (hb : flip R ∈ G) (ht : t*w=0)
    (hf : t*f=w) (hu : IsUnit (2:R)) (hm : ∀ x, ∃ h ∈ G, Flat w ((low x)⁻¹*h))
    (he : Flat w g) : g ∈ G := by
  have hw : w*w=0 := by linear_combination f * ht - w * hf
  have ll := deep_low hg hl ht hf hu hm
  have hh (a : R) : high (w*a) ∈ G := by
    have h := G.mul_mem (G.mul_mem hb (ll (-a))) (G.inv_mem hb)
    rwa [flip_low,mul_neg,neg_neg] at h
  obtain ⟨a,b,c,ha⟩ := flat_factor hw he
  have hn : low (-1) ∈ G := by
    rw [show low (-1:R)=(low 1)⁻¹ by apply mat_ext;(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj]]
    exact G.inv_mem hl
  rw [ha]
  exact G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem hn (hh _)) hl) (hh _)) (ll _)

end Generate
end DSWBlock.Cover

end

end zGenerateLayer

section zGeneratePerfect

/-! Over fields with more than three elements every multiplicatively closed predicate containing all commutators is universal. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}

lemma tor_choice [Fintype K] (hk : 3 < Fintype.card K) : ∃ u : Kˣ, (u:K)^2-1≠0 := by
  have hn : #({0,1,-1} : Finset K) < #(univ : Finset K) := by
    refine lt_of_le_of_lt ?_ hk
    exact (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hn
  simp only [mem_insert,mem_singleton,not_or] at hx
  refine ⟨Units.mk0 x hx.1,?_⟩
  change x^2-1≠0
  rw [show x^2-1=(x-1)*(x-(-1)) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hx.2.1) (sub_ne_zero.mpr hx.2.2)

lemma perfect [Fintype K] (hk : 3 < Fintype.card K) {P : SL K → Prop}
    (hm : ∀ g h, P g → P h → P (g*h)) (hc : ∀ g h, P (bracket g h)) (g : SL K) :
    P g := by
  obtain ⟨u,hu⟩ := tor_choice hk
  apply elementary hm _ _ g
  · intro x
    have he := hc (tor u) (high (x/((u:K)^2-1)))
    rwa [high_comm,mul_div_cancel₀ _ hu] at he
  intro x
  have he := hc (tor u⁻¹) (low (x/((u:K)^2-1)))
  rwa [low_comm,mul_div_cancel₀ _ hu] at he

end Generate
end DSWBlock.Cover

end

end zGeneratePerfect

section zGenerateReduce

/-! The explicit kernel is equivalent to equality after reduction modulo the polynomial. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}

variable {A B : SL K[X]}

lemma res_diff (U a b : K[X]) : res U a=res U b ↔ U ∣ a-b := by
  rw [← sub_eq_zero,← dswRoot_map_sub,res,AdjoinRoot.mk_eq_zero]

lemma flat_iff : Flat U A ↔ send (res U) A=1 := by
  constructor
  · exact fun h => h.reduce _ (AdjoinRoot.mk_eq_zero.mpr (dvd_refl _))
  intro he
  have hh := congrArg mat he
  rw [mat_send,mat_one] at hh
  have ha : res U (mat A).a=res U 1 := by rw [dswRoot_map_one];exact congrArg Arr.a hh
  have hb : res U (mat A).b=res U 0 := by rw [dswRoot_map_zero];exact congrArg Arr.b hh
  have hc : res U (mat A).c=res U 0 := by rw [dswRoot_map_zero];exact congrArg Arr.c hh
  have hd : res U (mat A).d=res U 1 := by rw [dswRoot_map_one];exact congrArg Arr.d hh
  obtain ⟨a,ha⟩ := (res_diff ..).mp ha
  obtain ⟨b,hb⟩ := (res_diff ..).mp hb
  obtain ⟨c,hc⟩ := (res_diff ..).mp hc
  obtain ⟨d,hd⟩ := (res_diff ..).mp hd
  refine ⟨⟨a,b,c,d⟩,?_⟩
  apply Arr.ext <;> simp [scalar]
  · linear_combination ha
  · linear_combination hb
  · linear_combination hc
  · linear_combination hd

end Generate
end DSWBlock.Cover

end

end zGenerateReduce

section zGenerateWords

/-! Groups containing the constants and linear upper shears. Reduction to a residue group is a homomorphism. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}
variable {H : Subgroup (SL K[X])} {A B : SL K[X]}

def induced (π : R →+* S) : SL R →* SL S where
  toFun := send π
  map_one' := send_one π
  map_mul' := send_mul π

def reduction (H : Subgroup (SL K[X])) (V : K[X]) := H.map (induced (res V))

lemma in_reduction {g : SL (AdjoinRoot V)} :
    g ∈ reduction H V ↔ ∃ A ∈ H, send (res V) A=g := Iff.rfl

lemma reduce_mem (V : K[X]) (ha : A ∈ H) : send (res V) A ∈ reduction H V :=
  in_reduction.mpr ⟨A,ha,rfl⟩

structure LinearGroup (H : Subgroup (SL K[X])) : Prop where
  base : ∀ g : SL K, send C g ∈ H
  first : ∀ x : K, high (C x*X) ∈ H

lemma LinearGroup.one (hg : LinearGroup H) : low 1 ∈ H := by
  simpa using hg.base (low 1)

lemma LinearGroup.flip (hg : LinearGroup H) : flip K[X] ∈ H := by
  have h := hg.base (Generate.flip K)
  rwa [show send C (Generate.flip K)=Generate.flip K[X] by
    apply mat_ext;apply Arr.ext <;> simp [Arr.map]] at h

lemma LinearGroup.affine (hg : LinearGroup H) (a c : K) : high ((X-C a)*C c) ∈ H := by
  have he := hg.base (high (-(a*c)))
  rw [send_high] at he
  rw [show (X-C a)*C c=C c*X+C (-(a*c)) by rw [map_neg,dswRoot_map_mul];ring,
    high_add]
  exact H.mul_mem (hg.first _) he

lemma LinearGroup.back (hg : LinearGroup H) (a c : K) : low ((X-C a)*C c) ∈ H := by
  have hh := H.mul_mem (H.mul_mem hg.flip (hg.affine a (-c))) (H.inv_mem hg.flip)
  rwa [flip_high,map_neg,mul_neg,neg_neg] at hh

end Generate
end DSWBlock.Cover

end

end zGenerateWords

section zGenerateSeparate

/-! Two distinct points can be separated using linear shears. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}
variable {H : Subgroup (SL K[X])} {A B : SL K[X]}

def Separate (H : Subgroup (SL K[X])) (W : K[X]) (a : K) (g : SL K) :=
  ∃ A ∈ H, Flat W A ∧ send (evalRingHom a) A=g

lemma Separate.mul {g h : SL K} (hg : Separate H W a g) (hh : Separate H W a h) :
    Separate H W a (g*h) := by
  obtain ⟨A,ha,hx,rfl⟩ := hg
  obtain ⟨B,hb,hy,rfl⟩ := hh
  exact ⟨A*B,H.mul_mem ha hb,hx.mul hy,send_mul ..⟩

lemma eval_linear (a c b : K) : evalRingHom a ((X-C c)*C b)=(a-c)*b := by
  change eval a _=_
  rw [eval_mul,eval_sub,eval_X,eval_C,eval_C]

lemma separate_pair (hg : LinearGroup H) (hne : a≠c) (g : SL K) :
    Separate H (X-C c) a g := by
  refine elementary (fun _ _ ha hb => ha.mul hb) ?_ ?_ g
  · intro x
    refine ⟨_,hg.affine c (x/(a-c)),flat_high ..,?_⟩
    rw [send_high,eval_linear,mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
  intro x
  refine ⟨_,hg.back c (x/(a-c)),flat_low ..,?_⟩
  rw [send_low,eval_linear,mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]

lemma separate_one (hg : LinearGroup H) (a : K) (g : SL K) : Separate H 1 a g := by
  refine ⟨_,hg.base g,⟨mat (send C g)-1,by rw [scalar_one,one_mul,add_sub_cancel]⟩,?_⟩
  apply mat_ext
  apply Arr.ext <;> exact eval_C

end Generate
end DSWBlock.Cover

end

end zGenerateSeparate

section zGenerateJoin

/-! Combine an old congruence with the value at a new root. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}
variable {H : Subgroup (SL K[X])} {A B : SL K[X]}

lemma join_scalar (hn : W.eval a≠0) {P Q : K[X]} (he : P.eval a=Q.eval a)
    (hr : res W P=res W Q) : res ((X-C a)*W) P=res ((X-C a)*W) Q := by
  have hc := (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hn)
  rw [res_diff]
  apply hc.mul_dvd _ ((res_diff ..).mp hr)
  rw [dvd_iff_isRoot,IsRoot,eval_sub,he,sub_self]

lemma join (hn : W.eval a≠0) (he : send (evalRingHom a) A=send (evalRingHom a) B)
    (hr : send (res W) A=send (res W) B) :
    send (res ((X-C a)*W)) A=send (res ((X-C a)*W)) B := by
  apply mat_ext
  apply Arr.ext
  · exact join_scalar hn (congrArg (fun g => (mat g).a) he) (congrArg (fun g => (mat g).a) hr)
  · exact join_scalar hn (congrArg (fun g => (mat g).b) he) (congrArg (fun g => (mat g).b) hr)
  · exact join_scalar hn (congrArg (fun g => (mat g).c) he) (congrArg (fun g => (mat g).c) hr)
  exact join_scalar hn (congrArg (fun g => (mat g).d) he) (congrArg (fun g => (mat g).d) hr)

end Generate
end DSWBlock.Cover

end

end zGenerateJoin

section zGenerateApprox

/-! Convert polynomial approximation at the previous level to a first-order lift in the new quotient. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R S : Type} [CommRing R] [CommRing S]
  {x y z w f t u : R} {g h b : SL R} {G : Subgroup (SL R)}
variable {K : Type} [Field K] {U V W P : K[X]} {a c : K}
variable {H : Subgroup (SL K[X])} {A B : SL K[X]}

def Dense (H : Subgroup (SL K[X])) (V : K[X]) :=
  ∀ A : SL K[X], send (res V) A ∈ reduction H V

lemma Dense.near (hh : Dense H W) (V : K[X]) (g : SL K[X]) :
    ∃ h ∈ reduction H V, Flat (res V W) ((send (res V) g)⁻¹*h) := by
  obtain ⟨b,hb,he⟩ := in_reduction.mp (hh g)
  have hb' : Flat W (g⁻¹*b) := by
    rw [flat_iff,send_mul,send_inv,he,inv_mul_cancel]
  refine ⟨_,reduce_mem V hb,?_⟩
  simpa only [send_mul,send_inv] using hb'.map (res V)

lemma Dense.lower (hh : Dense H W) (V : K[X]) (x : AdjoinRoot V) :
    ∃ h ∈ reduction H V, Flat (res V W) ((low x)⁻¹*h) := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  simpa only [send_low,res] using hh.near V (low P)

lemma Dense.unit (H : Subgroup (SL K[X])) : Dense H 1 := by
  intro A
  have ha : Flat 1 A := ⟨mat A-1,by rw [scalar_one,one_mul,add_sub_cancel]⟩
  rw [flat_iff.mp ha]
  exact (reduction H 1).one_mem

end Generate
end DSWBlock.Cover

end

end zGenerateApprox
