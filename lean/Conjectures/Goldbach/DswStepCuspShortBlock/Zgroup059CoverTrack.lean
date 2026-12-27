import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup058CoverEquivariance
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup032FieldAction

section zCoverTrack

/-! Bookkeeping for one correspondence between two framed returns with their normalized lines. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {d : ℕ}

structure Track (Q : F[X]) (d s t : ℕ) (z w : Entry Q) where
  W : Arr F[X]
  Z : Arr F[X]
  T : Arr F[X]
  r : ℕ
  old : z.mat=pencil W β 1
  curve : Curve W D
  small : Bound s s n W
  move : Travel p s t r W Z T w.mat
  norm : orbit (frob σ) w.mat d=pencil Z β 1
  frame : tip s t r T*z.frame=w.frame
  line : Ray ((T.map (res Q)).act z.vec) w.vec

variable {p} {z w y : Entry Q}

lemma Track.source_lower (a : Track p Q d s t z w) (hn : ¬IsSquare D) : z.mat.c≠0 := by
  rw [a.old,pencil_one]
  simpa [scalar] using curve_lower a.curve hn

lemma Track.target_lower (a : Track p Q d s t z w) (hn : ¬IsSquare D) : w.mat.c≠0 := by
  intro he
  have hh := low_orbit σ d he
  rw [a.norm,pencil_one] at hh
  exact curve_lower (a.move.curve a.curve) hn (by simpa [scalar] using hh)

lemma Track.unique_Z (a : Track p Q d s t z w) (b : Track p Q d k t y w) :
    a.Z=b.Z := by
  have hh := a.norm.symm.trans b.norm
  rw [pencil_one,pencil_one] at hh
  exact add_left_cancel hh

lemma Track.transport (a : Track p Q d s t z w) {G : Arr F[X]} (r : Rename σ t G w y)
    (hf : turnBy (frob σ) d G=G) : Nonempty (Track p Q d s t z y) := by
  have h := a.move.shift a.small r.det r.arc
  rw [r.adjusted] at h
  have he := orbit_exact (frob σ) r.det (E:=1) (hf.trans (mul_one G).symm)
    ((one_mul _).trans a.norm)
  rw [r.adjusted,pencil_shift r.det] at he
  refine ⟨⟨_,_,_,_,a.old,a.curve,a.small,h,he,?_,?_⟩⟩
  · rw [tip_change a.move.arc.toShape r.arc.toShape,mul_assoc,a.frame,r.frame]
  rw [Arr.map_mul,act_mul]
  exact (a.line.act _).trans r.line

end DSWBlock.Cover

end

end zCoverTrack

section zJetOrbit

/-! Bounds of ordered products and commutation of reflection with the ordered norm. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}

lemma bound_orbit (h : Bound s s n A) (θ : K →+* K) (d : ℕ) :
    Bound s s (n*d) (orbit (frob θ) A d) := by
  induction d with
  | zero => simpa only [orbit,mul_zero,natDegree_one,scalar_one] using (bound_scalar s (1:K[X]))
  | succ d ih =>
    rw [orbit,Nat.mul_succ]
    exact bound_mul ((bound_map θ).mpr ih) h

lemma jet_orbit (h : Bound s s n A) (θ : K →+* K) (d : ℕ) :
    jet s s (n*d) (orbit (frob θ) A d) = orbit (frob θ) (jet s s n A) d := by
  induction d with
  | zero => (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [jet,mirror,orbit,reflect_one]
  | succ d ih =>
    rw [orbit,orbit,Nat.mul_succ,jet_comp ((bound_map θ).mpr (bound_orbit h θ d)) h,
      jet_frob,ih]

end DSWBlock.Cover

end

end zJetOrbit

section zCoverLiftEntry

/-! Lifting a framed return to a periodic entry in the twisted packet. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {q d : ℕ} {τ : AdjoinRoot Q →+* AdjoinRoot Q}
variable {z : Entry Q}

structure Periodic (σ : F →+* F) (τ : AdjoinRoot Q →+* AdjoinRoot Q) (d : ℕ)
    (z : Entry Q) : Prop where
  mat : turnBy (frob σ) d z.mat=z.mat
  frame : turnBy σ d z.frame=z.frame
  vec : pair (τ^d) z.vec=z.vec

lemma lift_entry [IsAlgClosed F] [IsArtinianRing (AdjoinRoot Q)]
    (place : Place σ q d n u D U β) (ns : ¬IsSquare D)
    (hu : U ∈ lifts (algebraMap K F)) (hq : Q ∈ lifts (algebraMap K F)) (hn : Q≠0)
    (hc : IsCoprime Q U) (ht : Honors (res Q) (frob σ) τ)
    (valid : Valid σ τ H s (u*d) z)
    (hg : z.frame.map σ=z.frame) (hz : pair τ z.vec=z.vec)
    (hW : z.mat=pencil W β 1) (hw : Bound s s n W) (cw : Curve W D)
    (hf : W.map (frob σ)=W) :
    ∃ t, ∃ w : Entry Q, t ≤ u ∧ Valid σ τ U t u w ∧ Periodic σ τ d w ∧
      Nonempty (Track p Q d s t z w) := by
  obtain ⟨t,r,Z,T,P,hs,b⟩ := lift_return p place cw ns hw hf hu valid.frame hg
  have he : Ray z.vec ((W.map (res Q)).act z.vec) := by
    have hl := valid.line
    rw [Route,hz,hW,pencil_map,dswRoot_map_one] at hl
    exact hl.pencil_remove
  obtain ⟨x,hx,hr,ha,hb⟩ := b.move_line hq hn hc ht hz valid.normal he
  let w : Entry Q := ⟨P,tip s t r T*z.frame,x⟩
  have hdet : w.frame.det=1 := by
    change (tip s t r T*z.frame).det=1
    rw [det_mul,b.toTravel.frame_det,valid.frame,one_mul]
  exact ⟨t,w,hs,⟨b.step.step,b.bound,hdet,b.toTravel.move_frame hg,hx,ha⟩,
    ⟨b.fixed,b.periodic,hb⟩,⟨⟨W,Z,T,r,hW,cw,hw,b.toTravel,b.exactNorm,rfl,hr⟩⟩⟩

end DSWBlock.Cover

end

end zCoverLiftEntry

section zCoverBackward

/-! Two inputs above the same twisted tuple are related by an ordinary isomorphism. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {p} {d : ℕ} {z w y : Entry Q}

lemma identity_arc (s : ℕ) : Arc s s 0 (1 : Arr F[X]) := by
  apply arc_one _ det_one
  simpa only [natDegree_one,scalar_one] using bound_scalar s (1:F[X])

lemma identity_tip (s : ℕ) : tip s s 0 (1 : Arr F[X])=1 := by
  simpa only [natDegree_one,scalar_one] using tip_scalar s (monic_one (R:=F))

lemma Track.heights (a : Track p Q d s t z w) (b : Track p Q d k t y w)
    (ho : (2:F)≠0) : k=s ∧ b.r=a.r :=
  a.move.heights b.move ho det_one (identity_arc t)
    (by rw [one_mul,mul_one,a.unique_Z b])

lemma frob_id (F : Type) [Field F] : frob (RingHom.id F)=RingHom.id F[X] := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [frob]

lemma Track.recover (a : Track p Q d s t z w) (b : Track p Q d s t y w)
    (ho : (2:F)≠0) (hq : Q ∈ lifts (algebraMap K F)) (hn : Q≠0)
    (hp : Pivot w.vec) :
    ∃ N, Rename (RingHom.id F) s N z y := by
  have h := b.move
  have hr := (a.heights b ho).2
  rw [hr] at h
  obtain ⟨N,hd,ha,hw,ht,hf⟩ := a.move.back h ho det_one (identity_arc t)
    (by rw [one_mul,mul_one,a.unique_Z b])
  rw [one_mul] at ht
  rw [identity_tip,one_mul] at hf
  have hb : (tip s t a.r b.T).det≠0 := by rw [← hr,b.move.frame_det]; exact one_ne_zero
  refine ⟨N,hd,ha,?_,?_,?_⟩
  · rw [frob_id,show N.map (RingHom.id F[X])=N by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl,a.old,b.old,pencil_move hw]
  · apply cancel_left hb
    rw [← mul_assoc,hf,a.frame,← hr,b.frame]
  apply Ray.back (A:=b.T.map (res Q))
  · rw [det_map,b.move.step.det];exact (weight_free p hq hn).1
  rw [← act_mul,← Arr.map_mul,ht]
  exact a.line.trans (b.line.symm hp.prim)

end DSWBlock.Cover

end

end zCoverBackward

section zJetTransport

/-! Rotating a twisted norm across an intertwiner of unit reversed determinant. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}

variable {d : ℕ}

lemma orbit_morphism {R : Type} [CommRing R] (π : R →+* R) {U V C : Arr R}
    (he : C.map π*U=V*C) (d : ℕ) :
    turnBy π d C * orbit π U d = orbit π V d * C := by
  induction d with
  | zero => simp [orbit]
  | succ d ih =>
    rw [turn_succ,orbit,orbit,← mul_assoc,← Arr.map_mul,ih,Arr.map_mul,mul_assoc,he,mul_assoc]

lemma periodic_poly (ht : θ^d = 1) (B : Arr K[X]) :
    turnBy (frob θ) d B=B := by
  rw [turn_frob,ht]
  exact show B.map (frob (RingHom.id K))=B from by rw [frob_id];(first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl

def Token (θ : K →+* K) (Q : K[X]) (d s n : ℕ) (A : Arr K[X]) :=
  Seal Q s (n*d) (orbit (frob θ) A d)

lemma token_transport (ht : θ^d=1) (hb : Bound s t k B)
    (hu : IsUnit (res Q (jet s t k B).det))
    (ha : Bound s s n A) (hm : Bound t t n M)
    (he : B.map (frob θ)*A=M*B) :
    Token θ Q d s n A ↔ Token θ Q d t n M := by
  have h := orbit_morphism (frob θ) he d
  rw [periodic_poly ht] at h
  exact seal_rotate hb (bound_orbit ha θ d) (bound_orbit hm θ d) hu h

lemma token_id (Q : K[X]) (s n : ℕ) (A : Arr K[X]) :
    Token (RingHom.id K) Q 1 s n A ↔ Seal Q s n A := by
  simp only [Token,mul_one,orbit,Arr.map_one,one_mul]

end DSWBlock.Cover

end

end zJetTransport

section zCoverDescend

/-! Recovering entries and isomorphisms over the fixed field. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}
variable {ρ : AdjoinRoot Q →+* AdjoinRoot Q} {τ : AdjoinRoot U →+* AdjoinRoot U}
  {e : Side Q U θ σ ρ τ d}

variable {z w : Entry Q}

lemma embed_injective (e : Side Q U θ σ ρ τ d) : Function.Injective (embed e) := by
  rintro ⟨A,G,z⟩ ⟨B,H,w⟩ he
  obtain ⟨h₁,h₂,h₃⟩ := Entry.mk.inj he
  have ha : A=B := matrix_inj (Polynomial.map_injective _ e.inc.injective) h₁
  have hg : G=H := matrix_inj e.inc.injective h₂
  have hz : z=w := pair_inj e.inj h₃
  rw [ha,hg,hz]

lemma Periodic.lift (e : Side Q U θ σ ρ τ d) (z : Entry Q) :
    Periodic σ τ d (embed e z) :=
  ⟨e.polynomials.arr _,e.fixed.arr _,e.periodic.pair _⟩

lemma Periodic.descend (e : Side Q U θ σ ρ τ d) {a : Entry U} (h : Periodic σ τ d a) :
    ∃ z : Entry Q, embed e z=a := by
  obtain ⟨A,hA⟩ := e.polynomials.matrix h.mat
  obtain ⟨G,hG⟩ := e.fixed.matrix h.frame
  obtain ⟨x,hx⟩ := e.periodic.vector h.vec
  exact ⟨⟨A,G,x⟩,by unfold embed;dsimp;rw [hA,hG,hx]⟩

lemma Periodic.one (h : Periodic θ ρ 1 z) :
    z.mat.map (frob θ)=z.mat ∧ z.frame.map θ=z.frame ∧ pair ρ z.vec=z.vec := by
  obtain ⟨a,b,c⟩ := h
  simp only [turnBy,pow_one] at a b c
  exact ⟨a,b,c⟩

lemma Rename.conjugated {M : Arr K[X]} (r : Rename (RingHom.id K) s M z w)
    (hz : Periodic θ ρ 1 z) (hw : Periodic θ ρ 1 w)
    (hc : Honors (res Q) (frob θ) ρ) :
    Rename (RingHom.id K) s (M.map (frob θ)) z w := by
  obtain ⟨hz₁,hz₂,hz₃⟩ := hz.one
  obtain ⟨hw₁,hw₂,hw₃⟩ := hw.one
  have he := r.inter
  rw [frob_id,show M.map (RingHom.id K[X])=M by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl] at he
  refine ⟨by rw [det_map,r.det,dswRoot_map_one],r.arc.map _,?_,?_,?_⟩
  · have h := congrArg (fun T => Arr.map T (frob θ)) he
    rw [Arr.map_mul,Arr.map_mul,hz₁,hw₁] at h
    rw [frob_id];exact h
  · have h := congrArg (fun T => Arr.map T θ) r.frame
    rw [Arr.map_mul,hz₂,hw₂] at h
    rw [tip_map];exact h
  have h := r.line.map ρ
  rw [pair_act,hz₃,hw₃,← hc.arr] at h
  exact h

end DSWBlock.Cover

end

end zCoverDescend

section zCoverDescent

/-! An ordinary isomorphism between nontriangular source entries descends uniquely. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}
variable {ρ : AdjoinRoot Q →+* AdjoinRoot Q} {τ : AdjoinRoot U →+* AdjoinRoot U}
  {e : Side Q U θ σ ρ τ d}

variable {z w : Entry Q}

lemma Rename.descend (b : Side Q U (RingHom.id K) σ (RingHom.id _) τ 1)
    (v : Valid (RingHom.id K) (RingHom.id _) H s n z)
    (hc : Honors (res U) (frob σ) τ) (hn : (embed b z).mat.c≠0) {N : Arr F[X]}
    (r : Rename (RingHom.id F) s N (embed b z) (embed b w)) :
    ∃ M, Rename (RingHom.id K) s M z w := by
  have hf := (r.conjugated (Periodic.lift b z) (Periodic.lift b w) hc).unique r
    (v.embed b).frame hn
  have hg : N.map ((frob σ)^1)=N := by rw [pow_one]; exact hf
  obtain ⟨A,ha⟩ := b.polynomials.matrix hg
  have h : Rename σ s N (embed b z) (embed b w) := by
    refine ⟨r.det,r.arc,?_,r.frame,r.line⟩
    rw [hf]
    have he := r.inter
    rw [frob_id] at he
    exact he
  rw [← ha] at h
  exact ⟨A,Rename.down v b h⟩

lemma Valid.exists_down [IsArtinianRing (AdjoinRoot Q)]
    (e : Side Q U θ σ ρ τ d) {a : Entry U}
    (v : Valid σ τ (H.map e.inc) s n a) (h : Periodic σ τ d a) :
    ∃ b : Entry Q, Valid θ ρ H s n b ∧ Cover.embed e b=a := by
  obtain ⟨b,rfl⟩ := h.descend e
  exact ⟨b,Valid.reflect e v,rfl⟩

lemma Rename.cycle (e : Side Q U θ σ ρ τ d) {M : Arr K[X]} (r : Rename θ s M z w) :
    Rename σ s (M.map (extPoly e.inc)) (embed e z) (embed e w) ∧
      turnBy (frob σ) d (M.map (extPoly e.inc))=M.map (extPoly e.inc) :=
  ⟨r.up e,e.polynomials.arr _⟩

end DSWBlock.Cover

end

end zCoverDescent

section zCoverMass

/-! Weighted cardinalities of framed entries and a two-sided counting lemma. -/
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

abbrev Table (Q : K[X]) := Finset (ℕ × Entry Q)

def count (A : Table Q) : ℝ := ∑ a ∈ A, volume K a.1

lemma count_mono {A B : Table Q} (h : A ⊆ B) : count A ≤ count B :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => (volume_pos ..).le

lemma count_flat {A : Table Q} (h : ∀ a ∈ A, a.1=s) :
    count A=(A.card:ℝ)*volume K s := by
  unfold count
  rw [sum_congr rfl (fun a ha => congrArg (volume K) (h a ha)),sum_const,nsmul_eq_mul]

lemma count_exchange {A : Table Q} {B : Table U}
    (R : ℕ × Entry Q → ℕ × Entry U → Prop)
    (lo : ∀ a ∈ A, 1 ≤ count (B.filter (R a)))
    (hi : ∀ b ∈ B, count (A.filter (fun a => R a b)) ≤ 1) : count A ≤ count B := by
  calc
    count A ≤ ∑ a ∈ A, volume K a.1 * count (B.filter (R a)) :=
      sum_le_sum fun a ha => le_mul_of_one_le_right (volume_pos _ _).le (lo a ha)
    _ = ∑ b ∈ B, count (A.filter (fun a => R a b)) * volume F b.1 := by
      simp only [count,sum_filter,mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      rw [sum_comm]
    _ ≤ count B :=
      sum_le_sum fun b hb => mul_le_of_le_one_left (volume_pos _ _).le (hi b hb)

lemma count_automorphism (K : Type) [Field K] [Fintype K] (s : ℕ) :
    ((autos K s 0).card:ℝ)*volume K s=1 :=
  mul_inv_cancel₀ (card_autos_pos K s 0).ne'

lemma count_zero (Q : K[X]) : count (∅ : Table Q)=0 := by simp [count]

end DSWBlock.Cover

end

end zCoverMass

section zCoverCluster

/-! An isomorphism class has mass at most one, with equality for each full free orbit. -/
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

variable {A : Table Q} {z : Entry Q}

lemma count_cluster (h : ∀ a ∈ A, a.1=s ∧
    ∃ M, Rename θ s M z a.2) (hp : ∀ a ∈ A, Pivot a.2.vec) : count A ≤ 1 := by
  have hm (a) (ha : a ∈ A) : ∃ M, Rename θ s M z a.2 := (h a ha).2
  choose! M hM using hm
  have hi : Set.InjOn M ↑A := by
    intro a ha b hb he
    have hr := hM a ha
    rw [he] at hr
    exact Prod.ext ((h a ha).1.trans (h b hb).1.symm)
      (hr.functional (hM b hb) (hp _ ha) (hp _ hb))
  have hc : A.card ≤ (autos K s 0).card := card_le_card_of_injOn M
    (fun a ha => mem_autos.mpr ⟨(hM a ha).det,(hM a ha).arc.toShape⟩) hi
  rw [count_flat (fun a ha => (h a ha).1),← count_automorphism K s]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (volume_pos _ _).le

lemma count_full (hf : z.frame.det=1) (hc : z.mat.c≠0)
    (h : ∀ M ∈ autos K s 0, ∃ w : Entry Q, (s,w) ∈ A ∧ Rename θ s M z w) :
    1 ≤ count A := by
  let S := A.filter (fun a => a.1=s)
  have : Nonempty (Entry Q) := ⟨z⟩
  choose! w hw hr using h
  let tag M := (s,w M)
  have hi : Set.InjOn tag ↑(autos K s 0) := by
    intro M hM N hN he
    have h' : w M=w N := congrArg Prod.snd he
    have ha := hr M hM
    rw [h'] at ha
    exact ha.unique (hr N hN) hf hc
  have he : (autos K s 0).card ≤ S.card :=
    card_le_card_of_injOn tag (fun M hM => mem_filter.mpr ⟨hw M hM,rfl⟩) hi
  refine le_trans ?_ (count_mono (show S ⊆ A from filter_subset _ _))
  rw [count_flat (fun a ha => (mem_filter.mp ha).2),← count_automorphism K s]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (volume_pos _ _).le

end DSWBlock.Cover

end

end zCoverCluster

section zCoverTable

/-! Finite return tables, indexed by height. -/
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

variable [Fintype (AdjoinRoot Q)]

def entries (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (H : K[X]) (s n : ℕ) :=
  ((box (s+n) n s 0 H ×ˢ ((univ : Finset (Arr K)) ×ˢ
    (univ : Finset (AdjoinRoot Q × AdjoinRoot Q)))).image
    fun a => (⟨a.1,a.2.1,a.2.2⟩ : Entry Q)).filter (Valid θ ρ H s n)

lemma mem_entries {z : Entry Q} : z ∈ entries θ ρ H s n ↔ Valid θ ρ H s n z := by
  rw [entries,mem_filter,and_iff_right_of_imp]
  intro v
  exact mem_image.mpr ⟨(z.mat,z.frame,z.vec),mem_product.mpr
    ⟨mem_box.mpr ⟨v.det,v.bound⟩,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,rfl⟩

def pack (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (H : K[X]) (n r : ℕ) :
    Table Q :=
  (range r).biUnion fun s => (entries θ ρ H s n).image (Prod.mk s)

lemma mem_pack {a : ℕ × Entry Q} :
    a ∈ pack θ ρ H n r ↔ a.1<r ∧ Valid θ ρ H a.1 n a.2 := by
  rw [pack,mem_biUnion]
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨mem_range.mp hs,mem_entries.mp hz⟩
  rintro ⟨hs,h⟩
  exact ⟨a.1,mem_range.mpr hs,mem_image.mpr ⟨a.2,mem_entries.mpr h,rfl⟩⟩

lemma count_pack (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (H : K[X]) (n r : ℕ) :
    count (pack θ ρ H n r) = ∑ s ∈ range r, volume K s * (entries θ ρ H s n).card := by
  rw [pack,count,sum_biUnion]
  · refine sum_congr rfl fun s _ => ?_
    rw [sum_image (fun _ _ _ _ he => (Prod.mk.inj he).2)]
    simp [mul_comm]
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro a hi hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,he⟩ := mem_image.mp hj
  exact hij (Prod.mk.inj he).1.symm

end DSWBlock.Cover

end

end zCoverTable

section zCoverMassCompare

/-! Comparing weighted counts by counting compatible pairs in the two orders. -/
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

lemma count_compare [IsArtinianRing (AdjoinRoot U)]
    (R : ℕ × Entry Q → ℕ × Entry U → Prop)
    (hr : Honors (res U) (frob σ) τ)
    (hA : ∀ a ∈ A, Pivot a.2.vec)
    (h : ∀ a ∈ A, ∃ b ∈ pack σ τ J n r, R a b)
    (hL : ∀ a ∈ A, ∀ b ∈ pack σ τ J n r, R a b → b.2.mat.c≠0 ∧
        ∀ (M : Arr F[X]) (w : Entry U), Rename σ b.1 M b.2 w → R a (b.1,w))
    (hR : ∀ b ∈ pack σ τ J n r, ∀ a ∈ A, R a b → ∀ a' ∈ A, R a' b →
      a'.1=a.1 ∧ ∃ M, Rename (RingHom.id K) a.1 M a.2 a'.2) :
    count A ≤ count (pack σ τ J n r) := by
  apply count_exchange R
  · intro a ha
    obtain ⟨b,hb,he⟩ := h a ha
    obtain ⟨hs,hv⟩ := mem_pack.mp hb
    obtain ⟨hc,hT⟩ := hL a ha b hb he
    apply count_full (s:=b.1) (θ:=σ) hv.frame hc
    intro M hM
    have hg := (mem_autos.mp hM).1
    obtain ⟨w,hw,hq⟩ := hv.renamed ⟨tight_auto hM⟩ hg hr
    exact ⟨w,mem_filter.mpr ⟨mem_pack.mpr ⟨hs,hw⟩,hT M w hq⟩,hq⟩
  intro b hb
  by_cases hn : (A.filter fun a => R a b).Nonempty
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨hu,hv⟩ := mem_filter.mp ha
    apply count_cluster (θ:=RingHom.id K) (s:=a.1) (z:=a.2)
    · exact fun x hx => hR b hb a hu hv x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    exact fun x hx => hA x (mem_filter.mp hx).1
  rw [not_nonempty_iff_eq_empty.mp hn,count_zero];exact zero_le_one

end DSWBlock.Cover

end

end zCoverMassCompare

section zCoverLabel

/-! The trace labels a correspondence uniquely and determines the paired construction for its whole fiber. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {d : ℕ} {z w y : Entry Q}

lemma return_trace (c : Curve W D) (b : F[X]) :
    tr (pencil W b 1)=b+b := by
  rw [pencil_one]
  simp [tr,scalar,c.last]
  ring

lemma Track.label {p : Lang.Pair K σ n u l D U β} {D' β' : F[X]} {p' : Lang.Pair K σ n u l D' U β'}
    (a : Track p Q d s t z w) (b : Track p' Q d k t y w) (ho : (2:F)≠0) : β=β' := by
  have ht := congrArg tr (a.norm.symm.trans b.norm)
  rw [return_trace (a.move.curve a.curve),return_trace (b.move.curve b.curve),
    ← two_mul,← two_mul] at ht
  have hn : (2:F[X])≠0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (Polynomial.C : F →+* F[X]) Polynomial.C_injective).mpr ho
  exact mul_left_cancel₀ hn ht

def discr (H β : F[X]) := β^2-H

structure Label (K : Type) [Field K] [Algebra K F] (σ : F →+* F) (q d n u l : ℕ)
    (H U β : F[X]) : Prop where
  place : Place σ q d n u (discr H β) U β
  nonsplit : ¬IsSquare (discr H β)
  pair : Nonempty (Lang.Pair K σ n u l (discr H β) U β)

variable {q : ℕ}

def Label.choose (a : Label K σ q d n u l H U β) := Classical.choice a.pair

def CanLift (K : Type) [Field K] [Algebra K F] (σ : F →+* F)
    (q d n u l : ℕ) (H U : F[X]) (s : ℕ) (z : Entry Q) :=
  ∃ β, Label K σ q d n u l H U β ∧ ∃ W : Arr F[X],
    z.mat=pencil W β 1 ∧ Bound s s n W ∧ Curve W (discr H β) ∧ W.map (frob σ)=W

def Related (K : Type) [Field K] [Algebra K F] (σ : F →+* F)
    (q d n u l : ℕ) (H U : F[X]) (s t : ℕ) (z w : Entry Q) :=
  ∃ β, ∃ a : Label K σ q d n u l H U β, Nonempty (Track a.choose Q d s t z w)

end DSWBlock.Cover

end

end zCoverLabel

section zCoverRelation

/-! Compatibility and fiber properties of the relation over the common coefficient field. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

variable {q d : ℕ} {z y w : Entry Q} {τ : AdjoinRoot Q →+* AdjoinRoot Q}

lemma Related.left (a : Related K σ q d n u l H U s t z w) :
    w.mat.c≠0 ∧ ∀ (M : Arr F[X]) (v : Entry Q), Rename σ t M w v →
      turnBy (frob σ) d M=M → Related K σ q d n u l H U s t z v := by
  obtain ⟨β,h,⟨r⟩⟩ := a
  exact ⟨r.target_lower h.nonsplit,fun _ _ g hg => ⟨β,h,r.transport g hg⟩⟩

lemma Related.right (a : Related K σ q d n u l H U s t z w)
    (b : Related K σ q d n u l H U k t y w)
    (ho : (2:F)≠0) (hq : Q ∈ lifts (algebraMap K F)) (hn : Q≠0) (hp : Pivot w.vec) :
    k=s ∧ z.mat.c≠0 ∧ ∃ M, Rename (RingHom.id F) s M z y := by
  obtain ⟨β,h,⟨r⟩⟩ := a
  obtain ⟨β',h',⟨r'⟩⟩ := b
  obtain rfl := r.label r' ho
  obtain rfl := (r.heights r' ho).1
  exact ⟨rfl,r.source_lower h.nonsplit,r.recover r' ho hq hn hp⟩

lemma CanLift.exists_related [IsAlgClosed F] [IsArtinianRing (AdjoinRoot Q)]
    (a : CanLift K σ q d n u l H U s z)
    (hu : U ∈ lifts (algebraMap K F)) (hq : Q ∈ lifts (algebraMap K F))
    (hn : Q≠0) (hc : IsCoprime Q U) (ht : Honors (res Q) (frob σ) τ)
    (valid : Valid σ τ H s (u*d) z) (h : Periodic σ τ 1 z) :
    ∃ t, ∃ w : Entry Q, t ≤ u ∧ Valid σ τ U t u w ∧ Periodic σ τ d w ∧
      Related K σ q d n u l H U s t z w := by
  obtain ⟨β,a,W,hW,hw,cw,hf⟩ := a
  obtain ⟨_,hg,hz⟩ := h.one
  obtain ⟨t,v,hs,he,hp,hr⟩ := lift_entry a.choose a.place a.nonsplit hu hq hn hc ht
    valid hg hz hW hw cw hf
  exact ⟨t,v,hs,he,hp,β,a,hr⟩

end DSWBlock.Cover

end

end zCoverRelation

section zCoverCompare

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

theorem weighted_transfer (L : Type) [Field L] [Algebra L F] [IsAlgClosed F]
    (q n l : ℕ) (A : Table Q) (H : K[X]) (J : E[X]) (u r : ℕ) (hr : u<r)
    (ho : (2:F)≠0) (hm : U.Monic) (hm' : R.Monic)
    (hu : J.map e.inc ∈ lifts (algebraMap L F)) (hq : U ∈ lifts (algebraMap L F))
    (hc : IsCoprime U (J.map e.inc)) (ht : Honors (res U) (frob σ) τ)
    (hρ : Honors (res R) (frob θ) ρ)
    (hv : ∀ a ∈ A, Valid (RingHom.id K) (RingHom.id _) H a.1 (u*d) a.2)
    (hl : ∀ a ∈ A, CanLift L σ q d n u l (H.map b.inc) (J.map e.inc) a.1 (embed b a.2)) :
    count A ≤ count (pack θ ρ J u r) := by
  have := quotient_artinian hm
  have := quotient_artinian hm'
  let rel (a : ℕ × Entry Q) (w : ℕ × Entry R) :=
    Related L σ q d n u l (H.map b.inc) (J.map e.inc) a.1 w.1 (embed b a.2) (embed e w.2)
  apply count_compare rel hρ (fun a ha => (hv a ha).normal)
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

end zCoverCompare

section zCoverFinite

/-! Finite fixed fields of coefficient Frobenius and compatibility with the two ground fields. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable [Fintype K]

def powerHom (ι : K →+* F) : F →+* F := by
  let _ := ι.toAlgebra
  exact (FiniteField.frobeniusAlgHom K F).toRingHom

lemma powerHom_apply (ι : K →+* F) (x : F) : powerHom ι x=x^Fintype.card K := rfl

lemma finite_fixed (ι : K →+* F) (hs : ∀ x, σ x=x^Fintype.card K) :
    FixedBy ι σ := by
  have hq := Fintype.one_lt_card (α:=K)
  have hm : (X^Fintype.card K-X : K[X]).Splits := by
    rw [splits_iff_card_roots,natDegree_X_pow_sub_X hq,FiniteField.roots_X_pow_card_sub_X]
    exact Finset.card_univ
  intro x
  rw [hs]
  constructor
  · intro he
    apply hm.mem_range_of_isRoot (i:=ι) (X_pow_sub_X_ne_zero hq)
    simp [IsRoot.def,he]
  rintro ⟨a,rfl⟩
  rw [← dswRoot_map_pow,FiniteField.pow_card]

lemma extension_fixed [Fintype E] (ι : K →+* F) (j : E →+* F)
    (he : Fintype.card E=Fintype.card K^d) : FixedBy j ((powerHom ι)^d) := by
  apply finite_fixed
  intro a
  rw [he,pow_iter (powerHom_apply ι)]

lemma honors_power (ι : K →+* F) (j : E →+* F) (k : K →+* E) :
    Honors j (powerHom k) (powerHom ι) := by
  intro a
  rw [powerHom_apply,powerHom_apply,dswRoot_map_pow]

omit [Fintype K] in
lemma fixed_coeff (hs : FixedBy ι σ) (Q : K[X]) : (Q.map ι).map σ=Q.map ι :=
  hs.poly.value Q

end DSWBlock.Cover

end

end zCoverFinite

section zCoverNormProd

/-! The ordered product of conjugate scalar polynomials. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

def normProd (σ : F →+* F) (h : F[X]) : ℕ → F[X]
  | 0 => 1
  | i+1 => (normProd σ h i).map σ*h

lemma orbit_det (σ : F →+* F) (A : Arr F[X]) (d : ℕ) :
    (orbit (frob σ) A d).det=normProd σ A.det d := by
  induction d with
  | zero => rw [orbit,det_one,normProd]
  | succ i ih => rw [orbit,det_mul,det_map,ih,normProd];rfl

lemma normProd_power (σ : F →+* F) (h : F[X]) (d m : ℕ) :
    normProd σ (h^m) d=normProd σ h d ^ m := by
  induction d with
  | zero => rw [normProd,normProd,one_pow]
  | succ i ih => rw [normProd,normProd,ih,Polynomial.map_pow,mul_pow]

lemma normProd_monic (σ : F →+* F) (hm : h.Monic) (d : ℕ) :
    (normProd σ h d).Monic := by
  induction d with
  | zero => rw [normProd];exact monic_one
  | succ i ih => rw [normProd];exact (ih.map σ).mul hm

lemma normProd_degree (σ : F →+* F) (hm : h.Monic) (d : ℕ) :
    (normProd σ h d).natDegree=h.natDegree*d := by
  induction d with
  | zero => rw [normProd,natDegree_one,mul_zero]
  | succ i ih =>
    rw [normProd,natDegree_mul ((normProd_monic σ hm i).map σ).ne_zero hm.ne_zero,
      natDegree_map,ih,Nat.mul_succ]

lemma normProd_next (σ : F →+* F) (h : F[X]) (d : ℕ) :
    normProd σ h (d+1)=h.map (σ^d)*normProd σ h d := by
  induction d with
  | zero => ext i; simp [normProd,coeff_map]
  | succ i ih =>
    rw [normProd,ih,Polynomial.map_mul,Polynomial.map_map,mul_assoc,pow_succ' σ,← ih,normProd]
    rfl

lemma normProd_fixed (hm : h.Monic) (hd : h.map (σ^d)=h) :
    (normProd σ h d).map σ=normProd σ h d := by
  apply mul_right_cancel₀ hm.ne_zero
  rw [← normProd,normProd_next,hd,mul_comm]

end DSWBlock.Cover

end

end zCoverNormProd
