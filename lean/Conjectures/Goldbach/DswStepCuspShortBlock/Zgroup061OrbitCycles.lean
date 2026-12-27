import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup060CoverNormPrime
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup032FieldAction

section zOrbitCycles

/-! A weighted table of cyclically reduced loops, over either of the two fields. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

open Finset
variable [Fintype K] [Fintype (AdjoinRoot Q)] {P : K[X]}

def cycles (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (P : K[X]) (n r : ℕ) :=
  (pack θ ρ (P^(2*n)) n r).filter fun z => ¬Tail (frob θ) P z.2.mat

omit [Fintype K] in
lemma tr_coprime (hp : Irreducible P) {A : Arr K[X]} (hd : P ∣ A.det)
    (ht : ¬Tail (frob (RingHom.id K)) P A) : IsCoprime P (tr A) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro he
  apply ht
  have hm := (Div.of_dvd he A).minus (Div.scalar_dvd hd)
  rw [← cayley,add_sub_cancel_right] at hm
  unfold Tail
  rw [frob_id]
  convert hm using 2
  have hi : A.map (RingHom.id K[X])=A := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.map]
  rw [hi]

lemma cycle_tr (hp : Irreducible P) (hn : 0<n) {z : ℕ × Entry Q}
    (hz : z ∈ cycles (RingHom.id K) (RingHom.id _) P n r) :
    IsCoprime P (tr z.2.mat) := by
  obtain ⟨hv,ht⟩ := mem_filter.mp hz
  exact tr_coprime hp (by rw [(mem_pack.mp hv).2.det];exact dvd_pow_self _ (by omega)) ht

end DSWBlock.Cover

end

end zOrbitCycles

section zOrbitSelect

/-! Transfer of marked geodesic counts with no square-discriminant exceptions. -/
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
  [IsAlgClosed L] [IsAlgClosed F] {P : K[X]} {x : Fin (2*l) → F}

theorem cycle_transfer
    (hs : ∀ x, σ x=x^Fintype.card K) (hp : P.natDegree=1)
    (hm : P.Monic) (he : 2≤d) (hn : 1<u*d) (ho : (2:K)≠0)
    (hi : ∃ j : K →+* L, (algebraMap L F).comp j=b.inc)
    (hj : ∃ j : E →+* L, (algebraMap L F).comp j=e.inc)
    (hl : u+(u*d-1)<l) (hx : IsTranscendenceBasis L x)
    (hr : u<r) (hU : U.Monic) (hR : R.Monic)
    (hq : U ∈ lifts (algebraMap L F)) (hc : IsCoprime U (J.map e.inc))
    (hh : P.map b.inc=J.map e.inc)
    (ht : Honors (res U) (frob σ) τ) (hρ : Honors (res R) (frob θ) ρ)
    (k : ℕ) :
    count (cycles (RingHom.id K) (RingHom.id (AdjoinRoot Q)) P (u*d) k) ≤
    count (cycles θ ρ J u r) := by
  have ho' : (2:F)≠0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff b.inc b.inc.injective).mpr ho
  have hP : Irreducible P := irreducible_of_degree_eq_one (by
    rw [degree_eq_natDegree hm.ne_zero,hp];rfl)
  have hj' : (P^(2*u)).map b.inc=(J^(2*u)).map e.inc := by simp only [Polynomial.map_pow,hh]

  refine le_trans (weighted_transfer_cut b e L (Fintype.card K) (u*d-1) l (cycles (RingHom.id K) (RingHom.id (AdjoinRoot Q)) P (u*d) k)
    (P^(2*(u*d))) (J^(2*u)) u r hr ho' hU hR (map_lift hj _) hq
    (by rw [Polynomial.map_pow];exact hc.pow_right) ht hρ ?_ ?_
    (fun z => ¬Tail (frob θ) J z.2.mat) ?_) (le_of_eq (congrArg count ?_))
  · intro z hz
    exact (mem_pack.mp (mem_filter.mp hz).1).2
  · intro z hz
    rw [← hj']
    exact repeat_lift b hs hp hm he hn ho hi hl hx (mem_pack.mp (mem_filter.mp hz).1).2
      (cycle_tr hP (by omega) hz)
  · intro z hz w hw
    exact related_no_tail b e hh he (hP.coprime_iff_not_dvd.mp (cycle_tr hP (by omega) hz)) hw
  ext z
  simp only [cycles,mem_filter]

end DSWBlock.Cover

end

end zOrbitSelect

section zCoverSelect

/-! Selection of regular discriminants in an ordinary packet and the resulting inequality. -/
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
  [IsAlgClosed L] [IsAlgClosed F] {P : K[X]} {a : E} {x : Fin (2*l) → F}

def selected (ι : K →+* F) (Q H : K[X]) [Fintype (AdjoinRoot Q)] (n r : ℕ) :=
  (pack (RingHom.id K) (RingHom.id (AdjoinRoot Q)) H n r).filter
    fun z => Eligible ι H z.2.mat

lemma selected_transfer
    (e : Side R U θ σ ρ τ P.natDegree)
    (hs : ∀ x, σ x=x^Fintype.card K) (hp : Irreducible P)
    (hm : P.Monic) (ha : (P.map b.inc).eval (e.inc a)=0)
    (hn : 1<u*P.natDegree) (ho : (2:K)≠0)
    (hi : ∃ j : K →+* L, (algebraMap L F).comp j=b.inc)
    (hj : ∃ j : E →+* L, (algebraMap L F).comp j=e.inc)
    (hl : u+(u*P.natDegree-1)<l) (hx : IsTranscendenceBasis L x)
    (hr : u<r) (hU : U.Monic) (hR : R.Monic)
    (hq : U ∈ lifts (algebraMap L F)) (hc : IsCoprime U (X-C (e.inc a)))
    (ht : Honors (res U) (frob σ) τ) (hρ : Honors (res R) (frob θ) ρ)
    (k : ℕ) :
    count (selected b.inc Q (P^(2*u)) (u*P.natDegree) k) ≤
    count (pack θ ρ ((X-C a)^(2*u)) u r) := by
  have ho' : (2:F)≠0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff b.inc b.inc.injective).mpr ho
  have he : ((X-C a)^(2*u)).map e.inc=(X-C (e.inc a))^(2*u) := by simp
  have hu := map_lift hj ((X-C a)^(2*u))
  apply weighted_transfer b e L (Fintype.card K) (u*P.natDegree-1) l _
    (P^(2*u)) _ _ _ hr ho' hU hR hu hq _ ht hρ
  · intro z hz
    exact (mem_pack.mp (mem_filter.mp hz).1).2
  · intro z hz
    obtain ⟨hv,hz⟩ := mem_filter.mp hz
    rw [he] at hu ⊢
    exact eligible_lift b hs hp hm ha (e.fixed.value _) hn ho hi hu hl hx (mem_pack.mp hv).2 hz
  rw [he]
  exact hc.pow_right

end DSWBlock.Cover

end

end zCoverSelect

section zCoverGround

/-! The two coefficient actions used by the selected transfer. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable [Fintype K] {τ : AdjoinRoot U →+* AdjoinRoot U}
  {j : E →+* F} {κ : K →+* E}

omit [Fintype K] in
lemma id_honors (Q : K[X]) :
    Honors (res Q) (frob (RingHom.id K)) (RingHom.id _) := by
  rw [frob_id]
  intro a; rfl

omit [Fintype K] in
lemma sideOf_inc {ρ : AdjoinRoot Q →+* AdjoinRoot Q} (he : Q.map ι=U) (hm : Q.Monic)
    (hc : Honors ι θ σ) (hf : FixedBy ι (σ^d))
    (hρ : Honors (res Q) (frob θ) ρ) (ht : Honors (res U) (frob σ) τ) :
    (sideOf ι he hm hc hf hρ ht).inc=ι := by
  subst U
  rfl

def residuePower (κ : K →+* E) (Q : K[X]) :=
  relative (powerHom κ) (fixed_coeff (finite_fixed κ (powerHom_apply κ)) Q)

lemma residuePower_honors (κ : K →+* E) (Q : K[X]) :
    Honors (res (Q.map κ)) (frob (powerHom κ)) (residuePower κ Q) :=
  relative_honors (fixed_coeff (finite_fixed κ (powerHom_apply κ)) Q)

lemma ground_side (ι : K →+* F) (hm : Q.Monic) :
    ∃ b : Side Q (Q.map ι) (RingHom.id K) (powerHom ι) (RingHom.id _)
        (residuePower ι Q) 1, b.inc=ι := by
  have hf := finite_fixed ι (powerHom_apply ι)
  have hc : Honors ι (RingHom.id K) (powerHom ι) := fun x => (hf.value x).symm
  have hg : FixedBy ι ((powerHom ι)^1) := by rwa [pow_one]
  exact ⟨_,sideOf_inc rfl hm hc hg (id_honors Q) (residuePower_honors ι Q)⟩

lemma upper_side [Fintype E] (κ : K →+* E) (j : E →+* F) (hm : Q.Monic)
    (he : Fintype.card E=Fintype.card K^d) :
    ∃ e : Side (Q.map κ) (Q.map (j.comp κ)) (powerHom κ) (powerHom (j.comp κ))
        (residuePower κ Q) (residuePower (j.comp κ) Q) d, e.inc=j := by
  exact ⟨_,sideOf_inc (Polynomial.map_map ..) (hm.map κ) (honors_power (j.comp κ) j κ)
    (extension_fixed _ j he) (residuePower_honors κ Q) (residuePower_honors _ Q)⟩

end DSWBlock.Cover

end

end zCoverGround

section zOrbitAcross

/-! Unconditional Frobenius comparison for cyclic returns at any linear prime. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable [Fintype K] [Fintype E] {P : K[X]}

theorem cycles_compare [Fintype (AdjoinRoot Q)] (κ : K →+* E)
    [Fintype (AdjoinRoot (Q.map κ))]
    (hq : Q.Monic) (hc : IsCoprime Q P) (hp : P.natDegree=1) (hm : P.Monic)
    (he : Fintype.card E=Fintype.card K^d) (hd : 2≤d) (ho : (2:K)≠0)
    (hu : 0<u) (hr : u<r) (k : ℕ) :
    count (cycles (RingHom.id K) (RingHom.id (AdjoinRoot Q)) P (u*d) k) ≤
    count (cycles (powerHom κ) (residuePower κ Q) (P.map κ) u r) := by
  let L := AlgebraicClosure E
  let l := u+(u*d-1)+1
  let F := Lang.Ambient L (2*l)
  let j : E →+* F := (algebraMap L F).comp (algebraMap E L)
  obtain ⟨b,hb⟩ := ground_side (j.comp κ) hq
  obtain ⟨e,hj⟩ := upper_side κ j hq he
  have hi : ∃ i : K →+* L, (algebraMap L F).comp i=j.comp κ :=
    ⟨(algebraMap E L).comp κ,rfl⟩
  have hn : 1<u*d := lt_of_lt_of_le hd (Nat.le_mul_of_pos_left _ hu)
  refine cycle_transfer b e (powerHom_apply _) hp hm hd hn ho ?_ ?_
    (Nat.lt_succ_self _) (Lang.generic_basis L (2*l)) hr (hq.map _) (hq.map _)
    (map_lift hi _) ?_ ?_ (residuePower_honors _ _) (residuePower_honors _ _) k
  · rwa [hb]
  · exact ⟨algebraMap E L,hj.symm⟩
  · rw [hj,Polynomial.map_map]
    exact (isCoprime_map _).mpr hc
  rw [hb,hj,Polynomial.map_map]

end DSWBlock.Cover

end

end zOrbitAcross

section zOrbitRank

/-! Cancellation through the middle of a product of three matrices of rank at most one. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

lemma sandwich (hd : A.det=0) (X : Arr R) : A*X*A=scalar (tr (X*A))*A := by
  have h : A*X*A + scalar A.det*X.adj=scalar (tr (X*A))*A := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.det,scalar,tr,Arr.adj] <;> ring
  simpa only [hd,scalar_zero,zero_mul,add_zero] using h

lemma three_blank [IsDomain R] (hd : B.det=0) (he : A*B*C=0) (hn : A*B≠0) :
    B*C=0 := by
  have ht (X : Arr R) : tr (B*C*X)=0 := by
    have hs : scalar (tr (B*C*X))*(A*B)=0 := by
      rw [mul_assoc B,tr_flip,← move_scalar,← sandwich hd,← mul_assoc,← mul_assoc,← mul_assoc,he,zero_mul,zero_mul]
    by_contra hx
    exact hn (scalar_cancel hx (by rw [hs,mul_zero]))
  have ha := ht ⟨1,0,0,0⟩
  have hb := ht ⟨0,0,1,0⟩
  have hc := ht ⟨0,1,0,0⟩
  have hh := ht ⟨0,0,0,1⟩
  apply Arr.ext <;> simp [tr] at ha hb hc hh ⊢ <;> assumption

end DSWBlock.Cover

end

end zOrbitRank

section zOrbitZero

/-! Testing entrywise divisibility by a prime, and cancellation on a rank one product. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}

lemma div_iff_blank : Div P A ↔ (A.map (AdjoinRoot.mk P)).Blank := (blank_iff _ _).symm

lemma div_zero : Div P A ↔ A.map (AdjoinRoot.mk P)=0 := by
  rw [div_iff_blank]
  exact ⟨fun h => Arr.ext h.1 h.2.1 h.2.2.1 h.2.2.2,fun h => by rw [h];exact ⟨rfl,rfl,rfl,rfl⟩⟩

lemma div_frob (ht : P.map θ=P) : Div P (A.map (frob θ)) ↔ Div P A := by
  rw [div_iff_blank,div_iff_blank]
  simp only [Blank,Arr.map,AdjoinRoot.mk_eq_zero]
  change (P ∣ A.a.map θ ∧ P ∣ A.b.map θ ∧ P ∣ A.c.map θ ∧ P ∣ A.d.map θ) ↔ _
  calc
    _ ↔ (P.map θ ∣ A.a.map θ ∧ P.map θ ∣ A.b.map θ ∧ P.map θ ∣ A.c.map θ ∧
      P.map θ ∣ A.d.map θ) := by rw [ht]
    _ ↔ _ := by simp only [map_dvd_map']

lemma div_middle (hp : Irreducible P) (hd : P ∣ B.det) (h : Div P (A*B*M)) :
    Div P (A*B) ∨ Div P (B*M) := by
  let : Fact (Irreducible P) := ⟨hp⟩
  rw [div_zero,Arr.map_mul,Arr.map_mul] at h
  rw [div_zero,div_zero,Arr.map_mul,Arr.map_mul]
  apply or_iff_not_imp_left.mpr
  exact three_blank (by rw [det_map];exact AdjoinRoot.mk_eq_zero.mpr hd) h

end DSWBlock.Cover

end

end zOrbitZero

section zOrbitRotate

/-! The splice condition for a primitive path and the two forbidden directions at a vertex. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}

lemma div_flip : Div P A.adj ↔ Div P A :=
  ⟨fun h => by simpa only [Arr.adj_adj] using h.adjugate, Div.adjugate⟩

lemma div_right_factor (hb : B.det=P) (hp : P≠0) :
    Div P (M*B) ↔ ∃ N, N*B.adj=M := by
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨N,by apply scalar_cancel hp
                rw [← mul_assoc,hN,mul_assoc,mul_adj,hb,scalar_comm]⟩
  rintro ⟨N,rfl⟩
  exact ⟨N,by rw [mul_assoc,adj_mul,hb,scalar_comm]⟩

lemma rotated_tail (hp : Irreducible P) (ht : P.map θ=P)
    (hb : B.det=P) (hd : P ∣ N.det) (h : ¬Div P (N*B)) :
    Tail (frob θ) P (N*B) ↔ Div P (B.map (frob θ)*N) := by
  unfold Tail
  rw [Arr.map_mul,← mul_assoc]
  constructor
  · intro hu
    have hx := (div_middle hp hd hu).resolve_right h
    have hj : P ∣ (B.map (frob θ)).det := by rw [det_map,hb];exact dvd_of_eq ht.symm
    exact (div_middle hp hj hx).resolve_left (by
      rw [← Arr.map_mul,div_frob ht]; exact h)
  intro hu
  exact (by rw [mul_assoc _ _ N];exact (hu.left _).right _)

lemma shared_tail (hp : Irreducible P) (ht : P.map θ=P)
    (hb : B.det=P) (h : ¬Div P M) (hd : Div P (M*B)) :
    Div P ((B.map (frob θ)).adj*M) ↔ Tail (frob θ) P M := by
  obtain ⟨N,hN⟩ := (div_right_factor hb hp.ne_zero).mp hd
  unfold Tail
  conv_rhs => rhs; lhs; rw [← hN,Arr.map_mul,map_adj]
  refine ⟨fun hv => by rw [mul_assoc];exact hv.left _,fun hv => ?_⟩
  have hj : P ∣ (B.map (frob θ)).adj.det := by rw [det_adj,det_map,hb];exact dvd_of_eq ht.symm
  exact (div_middle hp hj hv).resolve_left (by
    rw [← map_adj,← Arr.map_mul,hN,div_frob ht];exact h)

end DSWBlock.Cover

end

end zOrbitRotate

section zOrbitIncoming

/-! The normalized count of incoming edges with image in a prescribed kernel. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

lemma link_frob (ht : P.map θ=P) (hb : B ∈ links s t P) :
    B.map (frob θ) ∈ links s t P := by
  have h : Arc s t (drift s t P) B := ⟨link_tight hb⟩
  rw [mem_links,det_map,link_det hb]
  exact ⟨ht,(h.map θ).toTight⟩

lemma sum_links_frob (ht : P.map θ=P) (f : Arr K[X] → ℝ) :
    ∑ B ∈ links s t P, f (B.map (frob θ)) = ∑ B ∈ links s t P, f B := by
  have hi : Function.Injective (fun B : Arr K[X] => B.map (frob θ)) :=
    matrix_inj (frob_inj θ)
  have hu : (links s t P).image (fun B => B.map (frob θ)) = links s t P :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h => link_frob ht h)
      (card_image_of_injective _ hi).ge
  exact (sum_image (f:=f) hi.injOn).symm.trans (by rw [hu])

lemma sum_links_adj (P : K[X]) (s t : ℕ) (f : Arr K[X] → ℝ) :
    ∑ B ∈ links s t P, f B.adj = ∑ B ∈ links t s P, f B := by
  exact sum_nbij' Arr.adj Arr.adj (fun _ => link_adj) (fun _ => link_adj)
    (fun _ _ => Arr.adj_adj _) (fun _ _ => Arr.adj_adj _) (fun _ _ => rfl)

def incoming (P : K[X]) (t : ℕ) (f : Arr K[X] → ℝ) : ℝ :=
  ∑ s ∈ range (t+P.natDegree+1), volume K s * ∑ B ∈ links s t P, f B

end DSWBlock.Cover

end

end zOrbitIncoming

section zOrbitForbidden

/-! A nonzero singular reduction excludes exactly one incoming direction at each end of the loop. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

lemma incoming_first (hp : Irreducible P) (hb : B ∈ links t s P)
    (hm : M ∈ links t t (H*P)) :
    (if Div P (M*B.adj) then (1:ℝ) else 0) =
    ∑ N ∈ links s t H, if N*B=M then (1:ℝ) else 0 := by
  have he := div_right_factor (M:=M) (B:=B.adj) ((det_adj B).trans (link_det hb)) hp.ne_zero
  rw [Arr.adj_adj] at he
  rw [he]
  split
  next h =>
    obtain ⟨N,rfl⟩ := h
    rw [sum_eq_single_of_mem N (link_div hb hm),ite_eq_left rfl]
    exact fun D _ hn => ite_eq_right (fun hv => hn (Arr.mul_cancel D N ((link_det hb).symm ▸ hp.ne_zero) hv))
  next h =>
    symm
    exact sum_eq_zero fun N _ => ite_eq_right (fun hv => h ⟨N,hv⟩)

lemma incoming_mass (hp : Irreducible P) (hm : M ∈ links t t (H*P)) :
    incoming P t (fun B => if Div P (M*B) then 1 else 0) =
      1+(Fintype.card K:ℝ)^P.natDegree*(if Div P M then 1 else 0) := by
  have h := path_mass hp hm (1:ℝ)
  rw [← div_iff_blank,nsmul_eq_mul,Nat.cast_pow] at h
  rw [← h,incoming]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_links_adj P t s,paths,sum_product,smul_eq_mul]
  congr 1
  exact sum_congr rfl fun _ hb => incoming_first hp hb hm

lemma incoming_one (hp : Irreducible P) (hm : M ∈ links t t (H*P)) (he : ¬Div P M) :
    incoming P t (fun B => if Div P (M*B) then 1 else 0) = 1 := by
  rw [incoming_mass hp hm,ite_eq_right he,mul_zero,add_zero]

end DSWBlock.Cover

end

end zOrbitForbidden

section zOrbitDegree

/-! Counting all incoming directions and the one forbidden by the outgoing end. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

lemma incoming_all (hp : Irreducible P) (t : ℕ) :
    incoming P t (fun _ => 1) = 1+(Fintype.card K:ℝ)^P.natDegree := by
  have h := incoming_mass hp (scalar_link hp.ne_zero t)
  have hd := Div.scalar_dvd (dvd_refl P)
  simpa only [ite_eq_left hd,ite_eq_left (hd.right _),mul_one] using h

lemma incoming_other (hp : Irreducible P) (hm : M ∈ links t t (H*P))
    (he : ¬Div P M) (ht : P.map θ=P) :
    incoming P t (fun B => if Div P ((B.map (frob θ)).adj*M) then 1 else 0) = 1 := by
  refine Eq.trans ?_ (incoming_one hp (link_adj hm) (mt div_flip.mp he))
  rw [incoming,incoming]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_links_frob (s:=s) (t:=t) ht (fun B => if Div P (M.adj*B) then 1 else 0)]
  congr 1
  refine sum_congr rfl fun B _ => ?_
  rw [← div_flip (A:=(B.map (frob θ)).adj*M),adj_prod,Arr.adj_adj]

def sandwichAt (θ : K →+* K) (M B : Arr K[X]) := (B.map (frob θ)).adj*M*B

omit [Fintype K] in
lemma div_sandwich (hp : Irreducible P) (hd : P ∣ M.det) :
    Div P (sandwichAt θ M B) ↔ Div P ((B.map (frob θ)).adj*M) ∨ Div P (M*B) := by
  refine ⟨div_middle hp hd,?_⟩
  rintro (h|h)
  · exact h.right _
  unfold sandwichAt
  rw [mul_assoc]
  exact h.left _

end DSWBlock.Cover

end

end zOrbitDegree

section zOrbitIndicator

/-! Scalar indicators for primitive and cyclic reductions. The forbidden directions coincide precisely on the tail. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

def primitive (P : K[X]) (M : Arr K[X]) : ℝ := if Div P M then 0 else 1
def cyclic (θ : K →+* K) (P : K[X]) (M : Arr K[X]) : ℝ :=
  if Tail (frob θ) P M then 0 else 1

omit [Fintype K] in
lemma Tail.of_div (θ : K →+* K) (h : Div P M) : Tail (frob θ) P M := h.left _

omit [Fintype K] in
lemma count_indicator (hp : Irreducible P) (ht : P.map θ=P)
    (hd : P ∣ M.det) (hm : ¬Div P M) (hb : B.det=P) :
    primitive P (sandwichAt θ M B) = 1 -
      (if Div P ((B.map (frob θ)).adj*M) then 1 else 0) -
      (if Div P (M*B) then 1 else 0) * cyclic θ P M := by
  rw [primitive,div_sandwich hp hd]
  by_cases he : Div P (M*B)
  · rw [shared_tail hp ht hb hm he,cyclic]
    by_cases hh : Tail (frob θ) P M <;> simp [hh,he]
  simp only [he,or_false,↓reduceIte,zero_mul,sub_zero]
  split <;> simp

lemma incoming_sub (P : K[X]) (t : ℕ) (f g : Arr K[X] → ℝ) :
    incoming P t (fun B => f B-g B)=incoming P t f-incoming P t g := by
  simp only [incoming,sum_sub_distrib,mul_sub]

lemma incoming_smul (P : K[X]) (t : ℕ) (f : Arr K[X] → ℝ) (a : ℝ) :
    incoming P t (fun B => f B*a)=incoming P t f*a := by
  simp only [incoming,sum_mul,mul_sum,mul_assoc]

end DSWBlock.Cover

end

end zOrbitIndicator

section zOrbitBranch

/-! Exact branching formula for extending the two sides of a tail. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

lemma branch_count (hp : Irreducible P) (ht : P.map θ=P)
    (hm : M ∈ links t t (H*P)) :
    incoming P t (fun B => primitive P (sandwichAt θ M B)) =
    (Fintype.card K:ℝ)^P.natDegree*primitive P M-cyclic θ P M := by
  by_cases he : Div P M
  · have hu (B : Arr K[X]) : primitive P (sandwichAt θ M B)=0 :=
      ite_eq_left ((he.left _).right _)
    simp only [ incoming,hu,sum_const_zero,mul_zero]
    simp only [mul_zero,primitive,cyclic,Tail.of_div θ he,he,
      ↓reduceIte,sub_zero]
  have hd : P ∣ M.det := by rw [link_det hm];exact dvd_mul_left _ _
  refine Eq.trans (b:=incoming P t (fun B => 1 -
      (if Div P ((B.map (frob θ)).adj*M) then 1 else 0) -
      (if Div P (M*B) then 1 else 0) * cyclic θ P M)) ?_ ?_
  · exact sum_congr rfl fun _ _ => congrArg (_ * ·)
      (sum_congr rfl fun _ h => count_indicator hp ht hd he (link_det h))
  rw [incoming_sub,incoming_sub,incoming_smul,incoming_all hp,incoming_one hp hm he,
    incoming_other hp hm he ht,primitive,ite_eq_right he,one_mul,mul_one]
  ring

end DSWBlock.Cover

end

end zOrbitBranch

section zOrbitShorten

/-! Shortening through the reversed first step, with the necessary change of Frobenius frame. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

lemma link_div_left (hb : B ∈ links s t P) (hm : B.adj*M ∈ links t s (H*P)) :
    M ∈ links t t H := by
  have hh := link_adj hm
  rw [adj_prod,Arr.adj_adj] at hh
  have := link_adj (link_div hb hh)
  rwa [Arr.adj_adj] at this

omit [Fintype K] in
lemma div_left_factor (hb : B.det=P) (hp : P≠0) :
    Div P (B*N) ↔ ∃ M, B.adj*M=N := by
  constructor
  · rintro ⟨M,hM⟩
    exact ⟨M,by apply scalar_cancel hp
                rw [← move_scalar,hM,← mul_assoc,adj_mul,hb]⟩
  rintro ⟨M,rfl⟩
  exact ⟨M,by rw [← mul_assoc,mul_adj,hb]⟩

lemma shorten_sum (hp : Irreducible P) (hb : B ∈ links s t P)
    (H : K[X]) (f : Arr K[X] → ℝ) :
    (∑ N ∈ links t s (H*P), if Div P (B*N) then f N else 0) =
    ∑ M ∈ links t t H, f (B.adj*M) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun M _ => B.adj*M)
  · intro M hm
    refine mem_filter.mpr ⟨?_,(div_left_factor (link_det hb) hp.ne_zero).mpr ⟨_,rfl⟩⟩
    rw [mul_comm H]
    exact (link_mul (link_adj hb) hm).1
  · intro M _ N _ he
    exact cancel_left (by rw [det_adj,link_det hb];exact hp.ne_zero) he
  · intro N hn
    obtain ⟨hm,hv⟩ := mem_filter.mp hn
    obtain ⟨M,rfl⟩ := (div_left_factor (link_det hb) hp.ne_zero).mp hv
    exact ⟨M,link_div_left hb hm,rfl⟩
  exact fun _ _ => rfl

end DSWBlock.Cover

end

end zOrbitShorten

section zOrbitWeights

/-! Mass at a fixed height and the two orientations of a shortened path. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

structure PathWeight (θ : K →+* K) (P : K[X]) (W : ℕ → Arr K[X] → ℝ) : Prop where
  nonneg : ∀ s M, 0 ≤ W s M
  dilate : ∀ {s H M}, M ∈ links s s H → W s (scalar P*M)=W s M
  shorten : ∀ {s t H M B}, M ∈ links t t H → B ∈ links s t P →
    W s (sandwichAt θ M B)=W t M

variable (θ P) (W : ℕ → Arr K[X] → ℝ) (H : K[X]) (s t : ℕ)

def fullAt : ℝ := volume K s * ∑ M ∈ links s s H, W s M
def primAt : ℝ := volume K s * ∑ M ∈ links s s H, primitive P M * W s M
def loopAt (θ : K →+* K) (P : K[X]) (W : ℕ → Arr K[X] → ℝ) (H : K[X]) (s : ℕ) : ℝ := volume K s * ∑ M ∈ links s s H, cyclic θ P M * W s M

def forkAt (θ : K →+* K) (P : K[X]) (W : ℕ → Arr K[X] → ℝ) (H : K[X]) (s t : ℕ) : ℝ :=
  volume K s * (volume K t * ∑ B ∈ links s t P, ∑ M ∈ links t t H,
    primitive P (sandwichAt θ M B) * W t M)

variable {θ P W H s t}

lemma fork_nonneg (h : PathWeight θ P W) :
    0 ≤ forkAt θ P W H s t := by
  refine mul_nonneg (volume_pos _ _).le (mul_nonneg (volume_pos _ _).le
    (sum_nonneg fun B _ => sum_nonneg fun M _ =>
      mul_nonneg ?_ (h.nonneg _ _)))
  unfold primitive
  split <;> simp

lemma primAt_eq (hp : P.Monic) (h : PathWeight θ P W) (H : K[X]) (s : ℕ) :
    primAt P W (H*(P*P)) s = fullAt W (H*(P*P)) s - fullAt W H s := by
  rw [primAt,fullAt,fullAt,← mul_sub]
  congr 1
  have he := blank_sum hp H s s (W s)
  rw [sum_congr (s₂:=links s s H) rfl (fun M hm => h.dilate hm)] at he
  rw [← he,← sum_sub_distrib]
  refine sum_congr rfl fun M _ => ?_
  rw [primitive,← div_iff_blank]
  split <;> simp

end DSWBlock.Cover

end

end zOrbitWeights

section zOrbitByEnd

/-! Column sums of fork masses computed from the number of allowable incoming directions. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K] {W : ℕ → Arr K[X] → ℝ}

lemma fork_column (hp : Irreducible P) (ht : P.map θ=P)
    (W : ℕ → Arr K[X] → ℝ) (H : K[X]) (t : ℕ) :
    (∑ s ∈ range (t+P.natDegree+1), forkAt θ P W (H*P) s t) =
      (Fintype.card K:ℝ)^P.natDegree * primAt P W (H*P) t - loopAt θ P W (H*P) t := by
  have he (s : ℕ) :
      forkAt θ P W (H*P) s t = volume K t *
      ∑ M ∈ links t t (H*P), (volume K s * ∑ B ∈ links s t P,
        primitive P (sandwichAt θ M B))*W t M := by
    rw [forkAt,mul_left_comm,sum_comm]
    simp only [sum_mul,mul_sum,mul_assoc]
  simp_rw [he]
  rw [← mul_sum,sum_comm,primAt,loopAt,mul_left_comm ((Fintype.card K:ℝ)^_),
    ← mul_sub]
  congr 1
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun M hm => ?_
  rw [← sum_mul,← incoming,branch_count hp ht hm,sub_mul,mul_assoc]

omit [Fintype K] in
lemma tail_value (θ : K →+* K) (P : K[X]) (M : Arr K[X]) (a : ℝ) :
    (primitive P M-cyclic θ P M)*a =
      if Tail (frob θ) P M then primitive P M * a else 0 := by
  by_cases h : Tail (frob θ) P M
  · simp [h,cyclic]
  have he : ¬Div P M := mt (Tail.of_div θ) h
  simp [h,he,primitive,cyclic]

end DSWBlock.Cover

end

end zOrbitByEnd
