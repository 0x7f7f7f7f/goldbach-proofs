import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup070JetWhole
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup068JetFresh
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup061OrbitCycles

section zHilbertLocal

/-! It suffices to find invertible reductions of solutions separately at the maximal ideals. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

lemma Solves.normalize (ha : A.det=1) (hb : Solves ρ A B) (hu : IsUnit B.det) :
    ∃ g : SL R, Solves ρ A (mat g) := by
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  have ht : ρ v=v := by
    have h := congrArg ρ hv
    rw [dswRoot_map_mul,hb.fixed ha,dswRoot_map_one] at h
    exact hu.mul_right_inj.mp (h.trans hv.symm)
  let D : Arr R := ⟨1,0,0,v⟩
  have hd : D.map ρ=D := by simp [D,Arr.map,ht]
  refine ⟨⟨B*D,by rw [det_mul];simpa [Arr.det,D] using hv⟩,?_⟩
  change (B*D).map ρ=A*(B*D)
  rw [Arr.map_mul,hb,hd,mul_assoc]

lemma patch_many [IsArtinianRing R] (ha : A.det=1)
    (s : Finset (Arr R)) (hs : ∀ X ∈ s, Solves ρ A X) :
    ∃ B, Solves ρ A B ∧ ∀ I : Ideal R, I.IsMaximal → B.det ∈ I → ∀ X ∈ s, X.det ∈ I := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,?_,by simp⟩
    unfold Solves
    rw [mul_zero]
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map]
  | @insert X s hx ih =>
    obtain ⟨B,hb,h⟩ := ih (fun Y hy => hs Y (mem_insert_of_mem hy))
    obtain ⟨e,he⟩ := support_exists B.det
    refine ⟨_,solution_patch ha hb (hs X (mem_insert_self ..)) he,fun I hi hf Y hy => ?_⟩
    obtain ⟨hb',hx'⟩ := patch_bad he hi hf
    rcases mem_insert.mp hy with rfl|hy
    · exact hx'
    exact h I hi hb' Y hy

lemma local_global [Fintype R] [IsArtinianRing R] (ha : A.det=1)
    (h : ∀ I : Ideal R, I.IsMaximal → ∃ B, Solves ρ A B ∧ B.det ∉ I) :
    ∃ g : SL R, Solves ρ A (mat g) := by
  obtain ⟨B,hb,hs⟩ := patch_many ha (univ.filter (Solves ρ A)) (fun _ h => (mem_filter.mp h).2)
  apply hb.normalize ha
  by_contra hu
  obtain ⟨I,hi,he⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hu)
  obtain ⟨Y,hy,hf⟩ := h I hi
  exact hf (hs I hi (he (Ideal.mem_span_singleton.mpr (dvd_refl _))) Y
    (mem_filter.mpr ⟨mem_univ _,hy⟩))

end DSWBlock.Cover

end

end zHilbertLocal

section zHilbertSpan

/-! Two columns chosen from a spanning collection of solutions give a nonsingular pair at any maximal ideal. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

def splice (B M : Arr R) : Arr R := ⟨B.a,M.b,B.c,M.d⟩

lemma Solves.splice (hb : Solves ρ A B) (hm : Solves ρ A M) : Solves ρ A (Cover.splice B M) :=
  by
    unfold Solves at *
    have ea := congrArg Arr.a hb
    have eb := congrArg Arr.b hm
    have ec := congrArg Arr.c hb
    have ed := congrArg Arr.d hm
    exact Arr.ext ea eb ec ed

lemma splice_first {α : Type} (s : Finset α) (w : α → R) (f : α → Arr R) (B : Arr R) :
    (splice (∑ i ∈ s, scalar (w i)*f i) B).det = ∑ i ∈ s, w i*(splice (f i) B).det := by
  induction s using Finset.induction_on with
  | empty => simp [splice,Arr.det]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    simp [splice,Arr.det,scalar]
    ring

lemma splice_second {α : Type} (s : Finset α) (w : α → R) (f : α → Arr R) (B : Arr R) :
    (splice B (∑ i ∈ s, scalar (w i)*f i)).det = ∑ i ∈ s, w i*(splice B (f i)).det := by
  induction s using Finset.induction_on with
  | empty => simp [splice,Arr.det]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    simp [splice,Arr.det,scalar]
    ring

lemma spanning_solution [Fintype R] [IsArtinianRing R] {α : Type} [Fintype α]
    (ha : A.det=1) (w : α → R) (f : α → Arr R) (hf : ∀ i, Solves ρ A (f i))
    (hs : (∑ i, scalar (w i)*f i)=1) :
    ∃ g : SL R, Solves ρ A (mat g) := by
  apply local_global ha
  intro I hi
  by_contra! h
  have he : (splice (∑ i, scalar (w i)*f i) (∑ i, scalar (w i)*f i)).det ∈ I := by
    rw [splice_first]
    apply I.sum_mem
    intro i _
    rw [splice_second]
    exact I.mul_mem_left _ (I.sum_mem (fun j _ => I.mul_mem_left _ (h _ ((hf i).splice (hf j)))))
  rw [hs,show splice (1:Arr R) 1=1 from rfl,det_one] at he
  exact hi.ne_top (top_unique (fun x _ => by simpa using I.mul_mem_left x he))

end DSWBlock.Cover

end

end zHilbertSpan

section zHilbertOrtho

/-! Multiplicative orthogonality isolates the untwisted coefficient among a complete set of Frobenius powers. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

variable {F : Type} [Field F] [Fintype F] {q : ℕ}

lemma powers_units (hq : 1<q) (hd : Fintype.card F=q^d) (hi : i<d) :
    (∑ c : Fˣ, (-(c:F)⁻¹)*((c:F)^(q^i))) = if i=0 then 1 else 0 := by
  have he (c : Fˣ) : (-(c:F)⁻¹)*((c:F)^(q^i)) = -((c:F)^(q^i-1)) := by
    rw [neg_mul,neg_inj]
    apply mul_left_cancel₀ c.ne_zero
    rw [mul_inv_cancel_left₀ c.ne_zero,← pow_succ',Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
  simp only [he,sum_neg_distrib,FiniteField.sum_pow_units]
  by_cases h : i=0
  · subst i;simp
  have hh : q^i-1 < Fintype.card F-1 := by
    have hit := pow_lt_pow_right₀ hq hi
    rw [hd]
    have hp : 0<q^i := by positivity
    omega
  have hp : 0<q^i-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hq h)
  rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt hp hh),ite_eq_right h,neg_zero]

lemma scalar_sum {α : Type} (f : α → R) (s : Finset α) :
    (∑ i ∈ s, scalar (f i))=scalar (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,ih,scalar_add]

end DSWBlock.Cover

end

end zHilbertOrtho

section zHilbertFrame

/-! An elementary Hilbert 90 for two by two matrices over finite algebras, including rings with nilpotents. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

variable {F : Type} [Field F] [Fintype F] {q : ℕ} {ι : F →+* R}

omit [Fintype F] in
lemma roll_power (h : ∀ c, ρ (ι c)=ι (c^q)) (i : ℕ) (c : F) :
    (ρ^i) (ι c)=ι (c^(q^i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',pow_succ q,pow_mul]
    change ρ ((ρ^i) (ι c))=_
    rw [ih,h]

lemma roll_average (h : ∀ c, ρ (ι c)=ι (c^q)) (hq : 1<q)
    (hd : Fintype.card F=q^d) (hd' : 0<d) (A : Arr R) :
    (∑ c : Fˣ, scalar (ι (-(c:F)⁻¹)) * ∑ i ∈ range d, roll ρ A (ι c) i)=1 := by
  simp only [mul_sum,roll,roll_power h,← mul_assoc,scalar_mul,← dswRoot_map_mul]
  rw [sum_comm]
  simp_rw [← sum_mul,scalar_sum,← dswRoot_map_sum]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hd')]
  · rw [powers_units hq hd hd',ite_eq_left rfl,dswRoot_map_one,scalar_one,orbit,one_mul]
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.adj]
  intro i hi he
  rw [powers_units hq hd (mem_range.mp hi)]
  simp [he]

theorem hilbert_frame [Fintype R] [IsArtinianRing R]
    (h : ∀ c, ρ (ι c)=ι (c^q)) (hq : 1<q) (hd : Fintype.card F=q^d) (hd' : 0<d)
    (ha : A.det=1) (hn : orbit ρ A d=1) :
    ∃ g : SL R, Solves ρ A (mat g) := by
  apply spanning_solution ha (fun c : Fˣ => ι (-(c:F)⁻¹))
    (fun c => ∑ i ∈ range d, roll ρ A (ι c) i) _ (roll_average h hq hd hd' A)
  intro c
  apply roll_solves ha hn
  rw [roll_power h,← hd,FiniteField.pow_card]

end DSWBlock.Cover

end

end zHilbertFrame

section zHilbertGroup

/-! The coefficient action on determinant-one matrices and its fixed subgroup. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

variable {π : R →+* S} {τ : S →+* S}

lemma send_inj (hi : Function.Injective π) : Function.Injective (send π) := by
  intro g h he
  exact mat_ext (matrix_inj hi (congrArg mat he))

@[simp] lemma send_one (π : R →+* S) : send π 1=1 := mat_ext (by simp)
@[simp] lemma send_mul (π : R →+* S) (g h : SL R) :
    send π (g*h)=send π g * send π h := mat_ext (by simp)
@[simp] lemma send_inv (π : R →+* S) (g : SL R) :
    send π g⁻¹=(send π g)⁻¹ := mat_ext (by simp [map_adj])

lemma FixedBy.sl (hf : FixedBy π τ) (hi : Function.Injective π) (g : SL S) :
    send τ g=g ↔ g ∈ Set.range (send π) := by
  constructor
  · intro he
    obtain ⟨A,ha⟩ := hf.matrix (B:=mat g) (congrArg mat he)
    have hd : A.det=1 := hi (by rw [← det_map,ha,mat_det,dswRoot_map_one])
    exact ⟨⟨A,hd⟩,mat_ext ha⟩
  rintro ⟨h,rfl⟩
  exact mat_ext (hf.arr (mat h))

lemma central_descend (hi : Function.Injective π) {g : SL R}
    (h : Central (send π g)) : Central g := by
  rw [Central,← central_units (by rw [mat_det];exact isUnit_one),central_entries]
  rw [Central,← central_units (by rw [mat_det];exact isUnit_one),central_entries,
    mat_send] at h
  exact ⟨hi (by rw [dswRoot_map_zero];exact h.1),hi (by rw [dswRoot_map_zero];exact h.2.1),
    hi h.2.2⟩

def frobProduct (ρ : R →+* R) (d : ℕ) (g : SL R) : SL R :=
  ⟨orbit ρ (mat g) d,by
    induction d with
    | zero => simp [orbit]
    | succ d ih => simp [orbit,ih]⟩

lemma mat_product (ρ : R →+* R) (d : ℕ) (g : SL R) :
    mat (frobProduct ρ d g) = orbit ρ (mat g) d := rfl

end DSWBlock.Cover

end

end zHilbertGroup

section zHilbertNorm

/-! An ordered product which is scalar descends and becomes trivial after doubling the period. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

variable {π : R →+* S} {τ : S →+* S} {g : SL R}

lemma Honors.product (h : Honors π ρ τ) (d : ℕ) (g : SL R) :
    send π (frobProduct ρ d g)=frobProduct τ d (send π g) :=
  mat_ext (h.orbit_map (mat g) d)

lemma product_step (ρ : R →+* R) (d : ℕ) (g : SL R) :
    frobProduct ρ (d+1) g=send ρ (frobProduct ρ d g)*g := by
  apply mat_ext
  simp [mat_product,orbit]

lemma product_shift (ρ : R →+* R) (d i : ℕ) (g : SL R) :
    frobProduct ρ (d+i) g=send (ρ^i) (frobProduct ρ d g)*frobProduct ρ i g := by
  induction i with
  | zero =>
    apply mat_ext
    rw [Nat.add_zero,mat_mul,mat_send,pow_zero,mat_product,mat_product,orbit,mul_one]
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl
  | succ i ih =>
    rw [← Nat.add_assoc,product_step,ih,send_mul,product_step ρ i,← mul_assoc]
    congr 2
    apply mat_ext
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,pow_succ']

lemma product_fixed (hp : ρ^d=1) (hc : Central (frobProduct ρ d g)) :
    send ρ (frobProduct ρ d g)=frobProduct ρ d g := by
  apply mul_right_cancel (b:=g)
  rw [← product_step,central_comm hc g]
  apply mat_ext
  rw [mat_product,orbit_succ,turnBy,hp,mat_mul,mat_product]
  congr 1

lemma central_square (hc : Central g) : g*g=1 := by
  obtain ⟨t,ht⟩ := hc
  have he := mat_det g
  rw [ht] at he
  have hh : (t:R)*t=1 := by simpa [Arr.det,scalar] using he
  exact mat_ext (by rw [mat_mul,ht,scalar_mul,hh,scalar_one,mat_one])

lemma product_double (hp : ρ^d=1) (hc : Central (frobProduct ρ d g)) :
    frobProduct ρ (d+d) g=1 := by
  rw [product_shift,hp,show send (1:R →+* R) (frobProduct ρ d g)=frobProduct ρ d g by
    apply mat_ext;(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl,central_square hc]

end DSWBlock.Cover

end

end zHilbertNorm

section zHilbertLift

/-! A lift to twice the degree supplies a full frame whenever the norm is central. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

variable {π : R →+* S} {τ : S →+* S} {g x : SL R}

lemma solution_product (he : send ρ x=g*x) (d : ℕ) :
    send (ρ^d) x = frobProduct ρ d g * x := by
  induction d with
  | zero =>
    apply mat_ext
    rw [mat_mul,mat_product,orbit,one_mul,mat_send,pow_zero]
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl
  | succ d ih =>
    have hh : send (ρ^(d+1)) x=send ρ (send (ρ^d) x) := by
      apply mat_ext
      (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map,pow_succ']
    rw [hh,ih,send_mul,he,product_step,mul_assoc]

lemma solution_exists [Fintype S] [IsArtinianRing S]
    {F : Type} [Field F] [Fintype F] {q : ℕ} {ι : F →+* S}
    (ht : Honors π ρ τ) (hp : ρ^d=1)
    (h : ∀ c, τ (ι c)=ι (c^q)) (hq : 1<q) (hd : Fintype.card F=q^(d+d)) (hd' : 0<d)
    (hc : Central (frobProduct ρ d g)) :
    ∃ x : SL S, send τ x=send π g*x := by
  have hn : frobProduct τ (d+d) (send π g)=1 := by
    rw [← ht.product,product_double hp hc,send_one]
  obtain ⟨x,hx⟩ := hilbert_frame h hq hd (by omega) (mat_det (send π g))
    ((mat_product ..).symm.trans ((congrArg mat hn).trans mat_one))
  exact ⟨x,mat_ext hx⟩

end DSWBlock.Cover

end

end zHilbertLift

section zHilbertFibre

/-! Fibres of a semilinear equation have size at most the order of the fixed subgroup. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

variable {π : R →+* S} {τ : S →+* S}

lemma frame_ratio {g x y : SL S} (hx : send τ x=g*x) (hy : send τ y=g*y) :
    send τ (x⁻¹*y)=x⁻¹*y := by
  rw [send_mul,send_inv,hx,hy,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

lemma fibre_limit [Fintype R] {α : Type} [Fintype α] {g : SL S}
    (hf : FixedBy π τ) (hi : Function.Injective π)
    (f : α → SL S) (hj : Function.Injective f) (he : ∀ i, send τ (f i)=g*f i) :
    Fintype.card α ≤ Fintype.card (SL R) := by
  rcases isEmpty_or_nonempty α with h|ha
  · simp
  obtain ⟨a⟩ := ha
  choose v hv using fun i => (hf.sl hi _).mp (frame_ratio (he a) (he i))
  apply Fintype.card_le_of_injective v
  intro i j hij
  exact hj (mul_left_cancel (by rw [← hv i,← hv j,hij] :
    (f a)⁻¹*f i = (f a)⁻¹*f j))

lemma stamp_limit {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
    {κ : K →+* E} {θ : E →+* E} (hf : FixedBy κ θ) (D : Arr E) (hd : D.det=1) :
    stamp θ D ≤ Fintype.card (SL K) := by
  let l : SL E := ⟨D,hd⟩
  let T := univ.filter fun g : SL E => D=offsetFrame θ g
  rw [stamp,← Fintype.card_coe]
  apply fibre_limit (g:=l) hf κ.injective (fun g : T => g.val) Subtype.val_injective
  intro g
  have he : D=offsetFrame θ g.val := (mem_filter.mp g.property).2
  apply mat_ext
  change (mat g.val).map θ=mat (l*g.val)
  rw [mat_mul]
  change _=D*mat g.val
  rw [he,offsetFrame,mul_assoc,← mat_mul,inv_mul_cancel,mat_one,mul_one]

end DSWBlock.Cover

end

end zHilbertFibre

section zHilbertBound

/-! A fibre of the ordered product at a central element has at most the expected size. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

variable [Fintype R] [Fintype S]
  {π : R →+* S} {j : S →+* T} {σ : S →+* S} {τ : T →+* T}

def ScalarFibres (R : Type) [CommRing R] [Fintype R] (σ : S →+* S) (d : ℕ) : Prop :=
  ∀ z : SL S, Central z →
    (univ.filter fun g => frobProduct σ d g=z).card * Fintype.card (SL R) ≤ Fintype.card (SL S)

lemma equal_frame {g g' x x' y y' : SL T}
    (hx : send τ x=g*x) (hx' : send τ x'=g'*x')
    (hy : send τ y=y) (hy' : send τ y'=y') (he : x*y=x'*y') : g=g' := by
  have h := congrArg (send τ) he
  rw [send_mul,send_mul,hx,hx',hy,hy',mul_assoc,mul_assoc,he] at h
  exact mul_right_cancel h

lemma scalar_fibres (hi : Function.Injective π) (hj : Function.Injective j)
    (hc : Honors j σ τ) (hf : FixedBy π σ) (he : FixedBy j (τ^d))
    (hs : ∀ g : SL S, Central (frobProduct σ d g) → ∃ x : SL T, send τ x=send j g*x) :
    ScalarFibres R σ d := by
  intro z hz
  let U := univ.filter fun g => frobProduct σ d g=z
  have hn (g : U) : frobProduct σ d g.val=z := (mem_filter.mp g.property).2
  choose x hx using fun g : U => hs g.val (by rw [hn];exact hz)
  let y : SL R → SL T := fun k => send j (send π k)
  have hy (k : SL R) : send τ (y k)=y k := by
    apply mat_ext
    rw [show y k=send j (send π k) from rfl,mat_send,mat_send,← hc.arr,mat_send,hf.arr]
  change U.card*_≤_
  rw [← Fintype.card_coe,← Fintype.card_prod]
  apply fibre_limit (g:=send j z) he hj (fun a : U × SL R => x a.1*y a.2)
  · rintro ⟨g,k⟩ ⟨g',k'⟩ h
    have hh := equal_frame (hx g) (hx g') (hy k) (hy k') h
    have eg : g=g' := Subtype.ext (send_inj hj hh)
    subst g'
    have ek : k=k' := send_inj hi (send_inj hj (mul_left_cancel h))
    rw [ek]
  rintro ⟨g,k⟩
  have ht : send τ (x g*y k)=send j g.val*(x g*y k) := by rw [send_mul,hx,hy,mul_assoc]
  rw [← hn g,hc.product,solution_product ht]

end DSWBlock.Cover

end

end zHilbertBound

section zStampCenter

/-! The central choices at level V which are trivial at zero lose the full constant centre factor. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}

variable {K E : Type} [Field K] [Field E] {κ : K →+* E}
  {π : R →+* S} {p : S →+* E} {ι : K →+* R}
  [Fintype R] [Fintype S] [Fintype K] [Fintype E]

def centralSet (R : Type) [CommRing R] [Fintype R] := univ.filter (Central (R:=R))

def trivialAt (π : R →+* S) (p : S →+* E) :=
  (centralSet R).filter fun z => send p (send π z)=1

lemma central_count (R : Type) [CommRing R] [Fintype R] :
    ((centralSet R).card:ℝ)=centers R := by
  rw [centers,centralSet]
  simp [isScalar,sum_boole]

omit [Fintype K] [Fintype E] [Fintype R] [Fintype S] in
lemma send_const (hc : ∀ k, p (π (ι k))=κ k) (g : SL K) :
    send p (send π (send ι g))=send κ g := by
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> exact hc _

omit [Fintype E] [Fintype S] in
lemma trivial_count (hc : ∀ k, p (π (ι k))=κ k) :
    ((trivialAt π p).card:ℝ)*centers K ≤ centers R := by
  rw [← central_count,← central_count,← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun a : SL R × SL K => a.1 * send ι a.2)
  · intro a ha
    obtain ⟨hz,hg⟩ := mem_product.mp ha
    have h := (mem_filter.mp (mem_filter.mp hz).1).2
    exact mem_filter.mpr ⟨mem_univ _, (central_mul h _).mpr (central_send ι (mem_filter.mp hg).2)⟩
  intro a ha b hb he
  have hh := congrArg (fun t => send p (send π t)) he
  dsimp only at hh he
  rw [send_mul,send_mul,send_mul,send_mul,send_const hc,send_const hc,
    (mem_filter.mp (mem_product.mp ha).1).2,(mem_filter.mp (mem_product.mp hb).1).2,
    one_mul,one_mul] at hh
  have hg := send_inj κ.injective hh
  rw [hg] at he
  exact Prod.ext (mul_right_cancel he) hg

end DSWBlock.Cover

end

end zStampCenter

section zStampMark

/-! A nonzero contribution to the residue test forces the norm to be trivial at zero. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}
variable {K E : Type} [Field K] [Field E] {κ : K →+* E}
  {π : R →+* S} {p : S →+* E} {ι : K →+* R} {θ : E →+* E} {σ : S →+* S}
  [Fintype R] [Fintype S] [Fintype K] [Fintype E]

def stampTest (p : S →+* E) (θ : E →+* E) (σ : S →+* S) (d : ℕ) (g : SL S) : ℝ :=
  if Central (frobProduct σ d g) then stamp θ (mat (send p g)) else 0

omit [Fintype S] in
lemma stamp_nonneg (p : S →+* E) (θ : E →+* E) (σ : S →+* S) (d : ℕ) (g : SL S) :
    0 ≤ stampTest p θ σ d g := by
  unfold stampTest
  split <;> simp

omit [Fintype S] in
lemma stampTest_bound (hf : FixedBy κ θ) (p : S →+* E) (σ : S →+* S) (d : ℕ) (g : SL S) :
    stampTest p θ σ d g ≤ (Fintype.card (SL K):ℝ) := by
  unfold stampTest
  split
  · exact_mod_cast stamp_limit hf _ (mat_det _)
  exact Nat.cast_nonneg _

lemma stamp_norm {g : SL E} (ht : θ^d=1) (hs : stamp θ (mat g)≠0) :
    frobProduct θ d g=1 := by
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hs)
  have hh : mat g=offsetFrame θ x := (mem_filter.mp hx).2
  have he : send θ x=g*x := by
    apply mat_ext
    rw [mat_mul,hh,offsetFrame,mul_assoc,← mat_mul,inv_mul_cancel,mat_one,mul_one,mat_send]
  have hm := solution_product he d
  rw [ht,show send (1:E →+* E) x=x by apply mat_ext;(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl] at hm
  exact mul_right_cancel (hm.symm.trans (one_mul x).symm)

omit [Fintype S] in
lemma stamp_locate (hi : Function.Injective π) (hf : FixedBy π σ)
    (hp : Honors p σ θ) (ht : θ^d=1) (hs : σ^d=1)
    (g : SL S) (hg : stampTest p θ σ d g≠0) :
    ∃ z ∈ trivialAt π p, send π z=frobProduct σ d g := by
  unfold stampTest at hg
  split at hg
  case isFalse => contradiction
  rename_i hn
  obtain ⟨z,hz⟩ := (hf.sl hi _).mp (product_fixed hs hn)
  refine ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,central_descend hi (hz.symm ▸ hn)⟩,?_⟩,hz⟩
  rw [hz,hp.product]
  exact stamp_norm ht (by exact_mod_cast hg)

end DSWBlock.Cover

end

end zStampMark

section zStampSum

/-! The total frame and scalar weight has the expected one-sided estimate with no loss. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {A B M N Z : Arr R} {ρ : R →+* R} {u v e : R} {m d i : ℕ}
variable {K E : Type} [Field K] [Field E] {κ : K →+* E}
  {π : R →+* S} {p : S →+* E} {ι : K →+* R} {θ : E →+* E} {σ : S →+* S}
  [Fintype R] [Fintype S] [Fintype K] [Fintype E]

lemma stamp_mass (hi : Function.Injective π) (hf : FixedBy π σ) (hk : FixedBy κ θ)
    (hp : Honors p σ θ) (ht : θ^d=1) (hs : σ^d=1)
    (hb : ScalarFibres R σ d) :
    (∑ g, stampTest p θ σ d g) * (Fintype.card (SL R):ℝ) ≤
      ((trivialAt π p).card:ℝ)*(Fintype.card (SL S):ℝ)*Fintype.card (SL K) := by
  let L (g : SL S) (z : SL R) : ℝ :=
    if frobProduct σ d g=send π z then Fintype.card (SL K) else 0
  have hu (g : SL S) : stampTest p θ σ d g ≤ ∑ z ∈ trivialAt π p, L g z := by
    have nn (z : SL R) (_ : z ∈ trivialAt π p) : 0 ≤ L g z := by unfold L;split <;> simp
    by_cases he : stampTest p θ σ d g=0
    · rw [he];exact sum_nonneg nn
    obtain ⟨z,hz,hh⟩ := stamp_locate hi hf hp ht hs g he
    exact le_trans (by simpa [L,hh] using stampTest_bound hk p σ d g)
      (single_le_sum nn hz)
  refine (mul_le_mul_of_nonneg_right (sum_le_sum fun g _ => hu g)
    (Nat.cast_nonneg _)).trans ?_
  rw [sum_comm,sum_mul,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => ?_
  have hc : Central z := (mem_filter.mp (mem_filter.mp hz).1).2
  have hh : (((univ.filter fun g => frobProduct σ d g=send π z).card:ℝ) *
      Fintype.card (SL R)) ≤ (Fintype.card (SL S):ℝ) := by
    exact_mod_cast hb _ (central_send π hc)
  unfold L
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)

lemma stamp_average (hi : Function.Injective π) (hf : FixedBy π σ) (hk : FixedBy κ θ)
    (hp : Honors p σ θ) (ht : θ^d=1) (hs : σ^d=1)
    (hb : ScalarFibres R σ d) (hc : ∀ k, p (π (ι k))=κ k) :
    factor K R*(∑ g, stampTest p θ σ d g) ≤ (Fintype.card (SL S):ℝ) := by
  have hm := stamp_mass hi hf hk hp ht hs hb
  have hn := trivial_count hc
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ (mul_pos (by positivity) (centers_pos R))]
  have h := centers_pos K
  linear_combination centers K*hm + (Fintype.card (SL K):ℝ)*Fintype.card (SL S)*hn

end DSWBlock.Cover

end

end zStampSum

section zManyTransfer

/-! Weighted comparison with scalar congruence conditions in the opposite chart. -/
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

variable [Fintype K] [Fintype E] [Fintype (AdjoinRoot Q)] [Fintype (AdjoinRoot R)]
  [IsAlgClosed L] [IsAlgClosed F] {x : Fin (2*l) → F} {V : K[X]} {Y : E[X]}

theorem many_transfer
    (hs : ∀ x, σ x=x^Fintype.card K) (he : 2≤d) (hn' : 1<u*d) (hr : u<r) (ho : (2:K)≠0)
    (hi : ∃ j : K →+* L, (algebraMap L F).comp j=b.inc)
    (hj : ∃ j : E →+* L, (algebraMap L F).comp j=e.inc)
    (hl : u+(u*d-1)<l) (hx : IsTranscendenceBasis L x)
    (hU : U.Monic) (hR : R.Monic)
    (hq : U ∈ lifts (algebraMap L F)) (hc : IsCoprime U (X:F[X]))
    (ht : Honors (res U) (frob σ) τ) (hρ : Honors (res R) (frob θ) ρ)
    (hn : V≠0) (hy : V.map b.inc=Y.map e.inc) (k : ℕ) :
    count ((cycles (RingHom.id K) (RingHom.id (AdjoinRoot Q)) X (u*d) k).filter
      fun z => Seal V z.1 (u*d) z.2.mat) ≤
    count ((cycles θ ρ X u r).filter
      fun z => Seal Y z.1 (u*d) (orbit (frob θ) z.2.mat d)) := by
  have ho' : (2:F)≠0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff b.inc b.inc.injective).mpr ho
  have hp : Irreducible (X:K[X]) := irreducible_X
  have hh : X.map b.inc=X.map e.inc := by simp
  have ha : (X^(2*u)).map b.inc=(X^(2*u)).map e.inc := by simp
  apply le_trans (weighted_transfer_cut b e L (Fintype.card K) (u*d-1) l _
    (X^(2*(u*d))) (X^(2*u)) u r hr ho' hU hR (map_lift hj _) hq
    (by rw [Polynomial.map_pow,map_X];exact hc.pow_right) ht hρ _ _
    (fun z => ¬Tail (frob θ) X z.2.mat ∧ Seal Y z.1 (u*d) (orbit (frob θ) z.2.mat d)) _)
  · apply le_of_eq
    congr 1
    ext z
    simp only [cycles,mem_filter,and_assoc]
  · intro z hz
    exact (mem_pack.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
  · intro z hz
    have hz' := (mem_filter.mp hz).1
    rw [← ha]
    exact repeat_lift b hs natDegree_X monic_X he hn' ho hi hl hx
      (mem_pack.mp (mem_filter.mp hz').1).2 (cycle_tr hp (by omega) hz')
  intro z hz w hw
  obtain ⟨hz',hv⟩ := mem_filter.mp hz
  refine ⟨related_no_tail b e hh he (hp.coprime_iff_not_dvd.mp
    (cycle_tr hp (by omega) hz')) hw,?_⟩
  exact related_seal b e (map_lift hi V) hn hy
    (mem_pack.mp (mem_filter.mp hz').1).2.bound hw hv

end DSWBlock.Cover

end

end zManyTransfer

section zManyAcross

/-! The scalar cut compares to a variable-length twisted count, uniformly at all heights. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

variable {E : Type} [Field E] [Fintype E] {V : K[X]} {d : ℕ}

theorem many_extension [Fintype (AdjoinRoot Q)] (κ : K →+* E)
    [Fintype (AdjoinRoot (Q.map κ))]
    (hq : Q.Monic) (hc : IsCoprime Q X) (hn : V≠0)
    (he : Fintype.card E=Fintype.card K^d) (hd : 2≤d) (ho : (2:K)≠0) (hu : 0<u) (hr : u<r) (k : ℕ) :
    count ((cycles (RingHom.id K) (RingHom.id (AdjoinRoot Q)) X (u*d) k).filter
      fun z => Seal V z.1 (u*d) z.2.mat) ≤
    count ((cycles (powerHom κ) (residuePower κ Q) X u r).filter
      fun z => Seal (V.map κ) z.1 (u*d) (orbit (frob (powerHom κ)) z.2.mat d)) := by
  let L := AlgebraicClosure E
  let l := u+(u*d-1)+1
  let F := Lang.Ambient L (2*l)
  let j : E →+* F := (algebraMap L F).comp (algebraMap E L)
  obtain ⟨b,hb⟩ := ground_side (j.comp κ) hq
  obtain ⟨e,hj⟩ := upper_side κ j hq he
  have hi : ∃ i : K →+* L, (algebraMap L F).comp i=b.inc :=
    ⟨(algebraMap E L).comp κ,hb.symm⟩
  refine many_transfer b e (powerHom_apply _) hd (lt_of_lt_of_le hd (Nat.le_mul_of_pos_left _ hu)) hr ho hi ⟨algebraMap E L,hj.symm⟩
    (Nat.lt_succ_self _) (Lang.generic_basis L (2*l)) (hq.map _) (hq.map _)
    (map_lift (show ∃ i : K →+* L, (algebraMap L F).comp i=j.comp κ from
      ⟨(algebraMap E L).comp κ,rfl⟩) _) ?_
    (residuePower_honors _ _) (residuePower_honors _ _) hn ?_ k
  · simpa only [Polynomial.map_X] using (isCoprime_map (j.comp κ)).mpr hc
  rw [hj,hb,Polynomial.map_map]

end DSWBlock.Cover

end

end zManyAcross

section zManyCut

/-! Arithmetic transfer of the cyclic scalar count to any extension degree dividing the length. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {a b : ℕ → ℝ} {c q x y z : ℝ}

variable {E : Type} [Field E] [Fintype E]

lemma many_cut (κ : K →+* E)
    (hn : V≠0) (he : Fintype.card E=Fintype.card K^d)
    (hd : 2≤d) (ho : (2:K)≠0) (hu : 0<u) :
    jetLoops V (u*d) ≤
      loopMass (powerHom κ) X (jetMark (powerHom κ) (V.map κ) d) (u+1) u := by
  let Q := (1:K[X])
  have hq : Q.Monic := monic_one
  have hc : IsCoprime Q X := isCoprime_one_left
  let := Plane.fin hq.ne_zero
  let := Plane.fin (hq.map κ).ne_zero
  have h := many_extension κ hq hc hn he hd ho hu (Nat.lt_succ_self u) (u*d)
  have e₁ := counted (show Q=1 from rfl) (RingHom.id K) (RingHom.id _) V 1 (u*d) (u*d)
  have e₂ := counted (show Q.map κ=1 by simp [Q]) (powerHom κ) (residuePower κ Q)
    (V.map κ) d u (Nat.succ u)
  simp only [token_id] at e₁
  simp only [Token] at e₂
  exact (le_of_eq e₁.symm).trans (h.trans (le_of_eq e₂))

end DSWBlock.Cover

end

end zManyCut

section zHilbertResidue

/-! Apply the fibre bound to arbitrary monic residue rings by adjoining a quadratic extension of constants. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}

lemma residue_period (he : Fintype.card E=Fintype.card K^d) (κ : K →+* E) (V : K[X]) :
    (residuePower κ V)^d=1 := by
  apply RingHom.ext
  intro a
  obtain ⟨z,rfl⟩ := AdjoinRoot.mk_surjective a
  have ht := (residuePower_honors κ V).power d z
  rw [frob_pow,power_period κ he] at ht
  change res (V.map κ) (frob (RingHom.id E) z)=_ at ht
  rw [frob_id] at ht
  exact ht.symm

omit [Fintype E] in
lemma power_constant (κ : K →+* E) (V : K[X]) (a : E) :
    residuePower κ V (((res (V.map κ)).comp C) a)=
      ((res (V.map κ)).comp C) (a^Fintype.card K) := by
  rw [RingHom.comp_apply,RingHom.comp_apply,← residuePower_honors κ V (C a)]
  change res _ ((C a).map (powerHom κ))=_
  rw [Polynomial.map_C,powerHom_apply]

lemma residue_fibres [Fintype (AdjoinRoot V)] [Fintype (AdjoinRoot (V.map κ))]
    (hm : V.Monic) (ho : Odd (Fintype.card K)) (hd : 0<d)
    (he : Fintype.card E=Fintype.card K^d) :
    ScalarFibres (AdjoinRoot V) (residuePower κ V) d := by
  have ho' : Odd (Fintype.card E) := by rw [he];exact ho.pow
  obtain ⟨L⟩ := Transfer.quad_exists ho'
  let j := L.σ
  let := Plane.fin (hm.map (j.comp κ)).ne_zero
  let := quotient_artinian (hm.map (j.comp κ))
  obtain ⟨e,_⟩ := upper_side κ j hm he
  obtain ⟨b,_⟩ := ground_side κ hm
  have hb := b.periodic
  rw [pow_one] at hb
  refine scalar_fibres b.inj e.inj e.quot hb e.periodic ?_
  intro g hg
  exact solution_exists e.quot (residue_period he κ V)
    (power_constant (j.comp κ) V) Fintype.one_lt_card
    (by rw [L.count,he,sq,pow_add]) hd hg

end DSWBlock.Cover

end

end zHilbertResidue
