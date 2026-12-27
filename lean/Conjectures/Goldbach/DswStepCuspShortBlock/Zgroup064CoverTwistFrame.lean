import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup063HeightOrdinary
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup059CoverTrack
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup040StripCount

section zCoverTwistFrame

/-! Fixing the frame converts the leading equation to an ordinary framed matrix condition. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}
open Finset
variable [Fintype K] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}
  {τ : AdjoinRoot U →+* AdjoinRoot U}
open Congruence
variable {g₀ : SL K} {M : Arr K[X]} {P : K[X]} {m : ℕ}

def offsetFrame (θ : K →+* K) (g : SL K) := (mat g).map θ * mat g⁻¹

omit [Fintype K] in
lemma offset_det (θ : K →+* K) (g : SL K) : (offsetFrame θ g).det=1 := by
  rw [offsetFrame,det_mul,det_map,mat_det,mat_det,dswRoot_map_one,mul_one]

omit [Fintype K] in
lemma offset_id (g : SL K) : offsetFrame (RingHom.id K) g=1 := by
  rw [offsetFrame,show (mat g).map (RingHom.id K)=mat g by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> rfl,
    ← mat_mul,mul_inv_cancel,mat_one]

omit [Fintype K] in
lemma offset_iff {B : Arr K} :
    B=offsetFrame θ g₀ ↔ B*mat g₀=(mat g₀).map θ := by
  rw [offsetFrame]
  constructor
  · rintro rfl
    rw [mul_assoc,← mat_mul,inv_mul_cancel,mat_one,mul_one]
  intro he
  rw [← he,mul_assoc,← mat_mul,mul_inv_cancel,mat_one,mul_one]

def oneFrame (θ : K →+* K) (g : SL K) (H : K[X]) (s n : ℕ) :=
  framed (s+n) n s 0 H (offsetFrame θ g)

lemma mem_oneFrame :
    M ∈ oneFrame θ g₀ H s n ↔ M.det=H ∧ Bound s s n M ∧
      tip s s n M * mat g₀=(mat g₀).map θ := by
  rw [oneFrame,framed,mem_filter,mem_bases,← offset_iff]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2.toShape,h.2⟩
  rintro ⟨hd,hb,ht⟩
  exact ⟨⟨hd,hb,show (tip s s n M).det≠0 by rw [ht,offset_det];exact one_ne_zero⟩,ht⟩

variable [Fintype (AdjoinRoot Q)]

lemma mem_with_frame {v : AdjoinRoot Q × AdjoinRoot Q} :
    (⟨M,mat g₀,v⟩ : Entry Q) ∈ entries θ ρ H s n ↔
      M ∈ oneFrame θ g₀ H s n ∧ v ∈ fixedLines ρ (M.map (res Q)) := by
  rw [mem_entries,mem_oneFrame,mem_fixedLines]
  exact ⟨fun a => ⟨⟨a.det,a.bound,a.leading⟩,a.normal,a.line⟩,
    fun ⟨⟨hd,hb,he⟩,hp,hr⟩ => ⟨hd,hb,mat_det _,he,hp,hr⟩⟩

end DSWBlock.Cover

end

end zCoverTwistFrame

section zOrbitFrameStamp

/-! Cyclicity of the number of admissible leading frames and invariance of line marks under a unit. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}

open Plane Congruence Finset

lemma dilate_lines [Fintype R] (ρ : R →+* R) (hx : IsUnit x) (A : Arr R) :
    fixedLines ρ (scalar x*A) = fixedLines ρ A := by
  ext z
  rw [mem_fixedLines,mem_fixedLines]
  apply and_congr_right
  intro _
  refine ⟨Ray.cancel_scalar hx,fun h => ?_⟩
  unfold Route
  rw [act_mul,act_scalar]
  exact h.trans ⟨x,rfl⟩

variable {K : Type} [Field K] [Fintype K] {θ : K →+* K}

def stamp (θ : K →+* K) (F : Arr K) : ℕ :=
  (univ.filter fun g : SL K => F=offsetFrame θ g).card

lemma stamp_rotate {D : Arr K} (hd : D.det=1) (A : Arr K) :
    stamp θ (A*D) = stamp θ (D.map θ*A) := by
  let h : SL K := ⟨D,hd⟩
  have hh : mat h=D := rfl
  have he (g : SL K) : A*D=offsetFrame θ g ↔ D.map θ*A=offsetFrame θ (h*g) := by
    rw [offset_iff,offset_iff,mat_mul,hh,Arr.map_mul,mul_assoc,mul_assoc]
    have hu : (D.map θ).det≠0 := by rw [det_map,hd,dswRoot_map_one];exact one_ne_zero
    exact ⟨fun ha => by rw [ha],cancel_left hu⟩
  unfold stamp
  apply card_bij (fun g _ => h*g)
  · intro g hg
    exact mem_filter.mpr ⟨mem_univ _,(he g).mp (mem_filter.mp hg).2⟩
  · exact fun _ _ _ _ h₀ => mul_left_cancel h₀
  intro g hg
  refine ⟨h⁻¹*g,?_,mul_inv_cancel_left ..⟩
  rw [mem_filter,he,mul_inv_cancel_left]
  exact ⟨mem_univ _,(mem_filter.mp hg).2⟩

end DSWBlock.Cover

end

end zOrbitFrameStamp

section zCoverMark

/-! Count any matrix-selected subcollection by its frame, matrix and marked line. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}
open Finset
variable [Fintype K] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}
  {τ : AdjoinRoot U →+* AdjoinRoot U}
open Congruence
variable {g₀ : SL K} {M : Arr K[X]} {P : K[X]} {m : ℕ}

variable [Fintype (AdjoinRoot Q)]

def marked (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (H : K[X]) (s n : ℕ) (B : Arr K[X] → Prop) :=
  (univ : Finset (SL K)).sigma fun g =>
    ((oneFrame θ g H s n).filter B).sigma fun M => fixedLines ρ (M.map (res Q))

lemma entries_marked (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (H : K[X]) (s n : ℕ) (B : Arr K[X] → Prop) :
    ((entries θ ρ H s n).filter (fun z => B z.mat)).card =
    ∑ g : SL K, ∑ M ∈ (oneFrame θ g H s n).filter B, (fixedLines ρ (M.map (res Q))).card := by
  trans (marked θ ρ H s n B).card
  swap
  · simp only [marked,card_sigma]
  symm
  apply card_bij (fun x _ => (⟨x.2.1,mat x.1,x.2.2⟩ : Entry Q))
  · rintro ⟨g,M,v⟩ h
    obtain ⟨⟨hm,hb⟩,hv⟩ := (show (M ∈ oneFrame θ g H s n ∧ B M) ∧
        v ∈ fixedLines ρ (M.map (res Q)) by simpa [marked] using h)
    exact mem_filter.mpr ⟨mem_with_frame.mpr ⟨hm,hv⟩,hb⟩
  · rintro ⟨g,M,v⟩ _ ⟨g',M',v'⟩ _ h
    obtain ⟨rfl,he,rfl⟩ := Entry.mk.inj h
    have : g=g' := mat_ext he
    subst g'
    rfl
  rintro ⟨M,g,v⟩ h
  have hg := (mem_entries.mp (mem_filter.mp h).1).frame
  let y : SL K := ⟨g,hg⟩
  obtain ⟨hm,hv⟩ := (mem_with_frame (g₀:=y)).mp (mem_filter.mp h).1
  exact ⟨⟨y,M,v⟩,mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr
    ⟨mem_filter.mpr ⟨hm,(mem_filter.mp h).2⟩,hv⟩⟩,rfl⟩

end DSWBlock.Cover

end

end zCoverMark

section zCoverEntrySum

/-! Decompose the count of marked matrices into the twisted sum and the unmarked count. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}
open Finset
variable [Fintype K] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}
  {τ : AdjoinRoot U →+* AdjoinRoot U}
open Congruence
variable {g₀ : SL K} {M : Arr K[X]} {P : K[X]} {m : ℕ}

variable [Fintype (AdjoinRoot Q)]

lemma entries_card (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (H : K[X]) (s n : ℕ) :
    (entries θ ρ H s n).card =
    ∑ g : SL K, ∑ M ∈ oneFrame θ g H s n, (fixedLines ρ (M.map (res Q))).card := by
  simpa using entries_marked θ ρ H s n (fun _ => True)

def rawSum (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (P : K[X]) (s m : ℕ) : ℝ :=
  volume K s * ∑ g : SL K, twistedSum (res Q) P (resPair ρ) (offsetFrame θ g) s m

def unmarked (θ : K →+* K) (H : K[X]) (s n : ℕ) : ℝ :=
  volume K s * ∑ g : SL K, ((oneFrame θ g H s n).card:ℝ)

lemma entries_decompose (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (hq : Q.Monic) (hc : IsCoprime Q P) (s m : ℕ) :
    volume K s * (entries θ ρ (P^(2*m)) s (m*P.natDegree)).card =
      rawSum θ ρ P s m + unmarked θ (P^(2*m)) s (m*P.natDegree) := by
  have := quotient_artinian hq
  rw [entries_card,rawSum,unmarked,← mul_add,← sum_add_distrib,Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  let V := oneFrame θ g (P^(2*m)) s (m*P.natDegree)
  have hd (M : Arr K[X]) (h : M ∈ V) :
      twistedDeviation (resPair ρ) (M.map (res Q))=(fixedLines ρ (M.map (res Q))).card-1 := by
    apply deviation_lines
    rw [det_map,(mem_oneFrame.mp h).1]
    exact unit_mk hc.pow_right
  change ((∑ M ∈ V, _ : ℕ):ℝ) = (∑ M ∈ V, twistedDeviation (resPair ρ) (M.map (res Q))) + V.card
  rw [sum_congr rfl hd, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sub_add_cancel,
    Nat.cast_sum]

end DSWBlock.Cover

end

end zCoverEntrySum

section zCoverPackSum

/-! Summation over heights and separation of the omitted square discriminants. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}
open Finset
variable [Fintype K] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}
  {τ : AdjoinRoot U →+* AdjoinRoot U}
open Congruence
variable {g₀ : SL K} {M : Arr K[X]} {P : K[X]} {m : ℕ}

variable [Fintype (AdjoinRoot Q)]

def totalRaw (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (P : K[X]) (r m : ℕ) : ℝ :=
  ∑ s ∈ range (r+m*P.natDegree), rawSum θ ρ P s m

def totalPlain (θ : K →+* K) (P : K[X]) (r m : ℕ) : ℝ :=
  ∑ s ∈ range (r+m*P.natDegree), unmarked θ (P^(2*m)) s (m*P.natDegree)

def omitted (ι : K →+* F) (Q H : K[X]) [Fintype (AdjoinRoot Q)] (n r : ℕ) :=
  (pack (RingHom.id K) (RingHom.id (AdjoinRoot Q)) H n r).filter
    fun z => ¬Eligible ι H z.2.mat

lemma pack_decompose (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (hq : Q.Monic) (hc : IsCoprime Q P) (r m : ℕ) :
    count (pack θ ρ (P^(2*m)) (m*P.natDegree) (r+m*P.natDegree)) =
      totalRaw θ ρ P r m + totalPlain θ P r m := by
  rw [count_pack,totalRaw,totalPlain,← sum_add_distrib]
  exact sum_congr rfl fun s _ => entries_decompose _ _ hq hc s m

lemma selected_partition (ι : K →+* F) (H : K[X]) (n r : ℕ) :
    count (selected ι Q H n r) + count (omitted ι Q H n r) =
    count (pack (RingHom.id K) (RingHom.id (AdjoinRoot Q)) H n r) := by
  exact sum_filter_add_sum_filter_not _ (fun z : ℕ × Entry Q => Eligible ι H z.2.mat) _

lemma sum_subpack (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (H : K[X])
    (n r : ℕ) (B : Arr K[X] → Prop) :
    count ((pack θ ρ H n r).filter fun z => B z.2.mat) =
      ∑ s ∈ range r, volume K s * ((entries θ ρ H s n).filter fun z => B z.mat).card := by
  rw [pack,count,sum_filter,sum_biUnion]
  · refine sum_congr rfl fun s _ => ?_
    rw [sum_image (fun _ _ _ _ he => (Prod.mk.inj he).2)]
    dsimp only
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro a hi hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,he⟩ := mem_image.mp hj
  exact hij (Prod.mk.inj he).1.symm

end DSWBlock.Cover

end

end zCoverPackSum

section zOrbitMark

/-! The number of ways to mark a matrix by a frame and a projective line. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

def markings (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (s : ℕ) (M : Arr K[X]) : ℝ :=
  (stamp θ (face s s M.det M):ℝ) * (fixedLines ρ (M.map (res Q))).card

lemma markings_dilate (hm : P.Monic) (hc : IsCoprime Q P) (hn : M ∈ links s s H) :
    markings θ ρ s (scalar P*M)=markings θ ρ s M := by
  rw [markings,markings,link_det (scalar_lift hm hn).1,(scalar_lift hm hn).2,link_det hn,
    Arr.map_mul,map_scalar,dilate_lines ρ (unit_mk hc)]

lemma markings_rotate [IsArtinianRing (AdjoinRoot Q)]
    (hm : P.Monic) (ht : P.map θ=P) (hc : IsCoprime Q P)
    (hr : Honors (res Q) (frob θ) ρ)
    (hn : N ∈ links t s H) (hb : B ∈ links s t P) :
    markings θ ρ s (N*B)=markings θ ρ t (B.map (frob θ)*N) := by
  have hu : IsUnit (B.map (res Q)).det := by
    rw [det_map,link_det hb]
    exact unit_mk hc
  have he : face s t P (B.map (frob θ))=(face s t P B).map θ :=
    tip_map θ _ _ _ _
  rw [markings,markings,link_det (link_mul hn hb).1,(link_mul hn hb).2,
    link_det (link_mul (link_frob ht hb) hn).1,(link_mul (link_frob ht hb) hn).2,he,
    Arr.map_mul,Arr.map_mul,hr.arr,
    stamp_rotate ((face_det hb).trans hm),rotate_lines ρ hu]

end DSWBlock.Cover

end

end zOrbitMark

section zOrbitRecord

/-! Marked matrices give a path weight. Summation over frames recovers the original table. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

lemma marked_weight (hm : P.Monic) (ht : P.map θ=P) (hq : Q.Monic)
    (hc : IsCoprime Q P) (hr : Honors (res Q) (frob θ) ρ) :
    PathWeight θ P (markings θ ρ) := by
  have := quotient_artinian hq
  refine ⟨fun s M => by unfold markings;positivity,fun h => markings_dilate hm hc h,?_⟩
  intro s t H M B hg hb
  rw [sandwichAt,markings_rotate hm ht hc hr (link_mul (link_adj (link_frob ht hb)) hg).1 hb,
    ← mul_assoc,mul_adj,link_det (link_frob ht hb),markings_dilate hm hc hg]

omit [Fintype (AdjoinRoot Q)] in
lemma frame_as_filter (θ : K →+* K) (g : SL K) (hH : H.natDegree=2*n) (s : ℕ) :
    oneFrame θ g H s n = (links s s H).filter fun M => face s s M.det M=offsetFrame θ g := by
  have he : drift s s H=n := by unfold drift;omega
  ext M
  rw [mem_oneFrame,mem_filter,mem_links,he]
  by_cases hd : M.det=H
  · rw [hd,face,he,offset_iff]
    have hu : edge (s+n) n s 0 M * mat g=(mat g).map θ →
        (edge (s+n) n s 0 M).det≠0 := by
      intro h
      rw [offset_iff.mpr h,offset_det]
      exact one_ne_zero
    simp only [true_and,tip,Bound]
    exact ⟨fun h => ⟨⟨h.1,hu h.2⟩,h.2⟩,fun h => ⟨h.1.toShape,h.2⟩⟩
  simp [hd]

end DSWBlock.Cover

end

end zOrbitRecord

section zJetToken

/-! Mark a return by its frame only if the reversed norm is scalar at the level. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]

variable {d : ℕ}

def jetMark (θ : K →+* K) (Q : K[X]) (d s : ℕ) (M : Arr K[X]) : ℝ :=
  if Token θ Q d s (drift s s M.det) M then (stamp θ (face s s M.det M):ℝ) else 0

lemma token_rotate (hd : θ^d=1) (Q : K[X]) (ha : A ∈ links t s H) (hb : B ∈ links s t X) :
    jetMark θ Q d s (A*B)=jetMark θ Q d t (B.map (frob θ)*A) := by
  have ht : X.map θ=X := Polynomial.map_X θ
  have hg := link_frob ht hb
  have hh := link_mul ha hb
  have hk := link_mul hg ha
  have hz : drift s s (H*X)=drift t t (X*H) := by rw [mul_comm];unfold drift; omega
  have ha' := (link_tight hh.1).toShape
  rw [hz] at ha'
  have hu : IsUnit (res Q (jet s t (drift s t (X:K[X])) B).det) := by
    rw [jet_power ⟨link_tight hb⟩ ((link_det hb).trans (pow_one X).symm),dswRoot_map_one]
    exact isUnit_one
  have hit := token_transport hd (link_tight hb).toShape hu ha'
    (link_tight hk.1).toShape (mul_assoc _ _ _).symm
  have he : face s t X (B.map (frob θ))=(face s t X B).map θ := tip_map θ _ _ _ _
  rw [jetMark,jetMark,link_det hh.1,link_det hk.1,hh.2,hk.2,he,
    stamp_rotate ((face_det hb).trans monic_X),hz,hit]

end DSWBlock.Cover

end

end zJetToken

section zOrbitTotal

/-! The full and cyclic masses as exact counts of marked tables. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

lemma markings_entries (hH : H.natDegree=2*n) (s : ℕ) (B : Arr K[X] → Prop)
    (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q) :
    (((entries θ ρ H s n).filter fun z => B z.mat).card:ℝ) =
      ∑ M ∈ links s s H, if B M then markings θ ρ s M else 0 := by
  rw [entries_marked,Nat.cast_sum]
  simp_rw [frame_as_filter _ _ hH,Nat.cast_sum,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun M _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,markings,stamp]
  split <;> simp

lemma marked_full (hd : P.natDegree=1) (θ : K →+* K)
    (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (k n : ℕ) :
    fullMass P (markings θ ρ) k n=count (pack θ ρ (P^(2*n)) n k) := by
  rw [fullMass,count_pack]
  refine sum_congr rfl fun s _ => ?_
  have he : (P^(2*n)).natDegree=2*n := by rw [natDegree_pow,hd,mul_one]
  rw [fullAt]
  congr 1
  simpa using (markings_entries he s (fun _ => True) θ ρ).symm

lemma marked_loops (hd : P.natDegree=1) (θ : K →+* K)
    (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (k n : ℕ) :
    loopMass θ P (markings θ ρ) k n=count (cycles θ ρ P n k) := by
  rw [loopMass]
  refine Eq.trans ?_ ((sum_subpack θ ρ (P^(2*n)) n k (fun M => ¬Tail (frob θ) P M)).symm.trans (congrArg count ?_))
  case refine_2 => ext z; simp only [cycles,mem_filter]
  have he : (P^(2*n)).natDegree=2*n := by rw [natDegree_pow,hd,mul_one]
  refine sum_congr rfl fun s _ => ?_
  rw [markings_entries he s (fun M => ¬Tail (frob θ) P M) θ ρ,loopAt]
  congr 1
  refine sum_congr rfl fun M _ => ?_
  rw [cyclic]
  split <;> simp [*]

end DSWBlock.Cover

end

end zOrbitTotal

section zCoverRaw

/-! Higher prime returns are bounded by linear prime returns plus the two arithmetic corrections. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}
open Finset
variable [Fintype K] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}
  {τ : AdjoinRoot U →+* AdjoinRoot U}
open Congruence
variable {g₀ : SL K} {M : Arr K[X]} {P : K[X]} {m : ℕ}

variable [Fintype E] [Fintype (AdjoinRoot Q)] {a : E}

def ordinaryRaw (Q P : K[X]) [Fintype (AdjoinRoot Q)] (r m : ℕ) :=
  totalRaw (RingHom.id K) (RingHom.id (AdjoinRoot Q)) P r m

theorem compare_raw (κ : K →+* E) [Fintype (AdjoinRoot (Q.map κ))]
    (hq : Q.Monic) (hc : IsCoprime Q P) (hp : Irreducible P) (hm : P.Monic)
    (ha : (P.map κ).eval a=0) (he : Fintype.card E=Fintype.card K^P.natDegree)
    (ho : (2:K)≠0) (hd : 2≤P.natDegree) (hu : 0 < m) (hr : 0 < r) :
    ∃ (F : Type) (_ : Field F) (j : E →+* F),
      ordinaryRaw Q P r m ≤
      totalRaw (powerHom κ) (residuePower κ Q) (X-C a) r m +
      (totalPlain (powerHom κ) (X-C a) r m - totalPlain (RingHom.id K) P r m) +
      count (omitted (j.comp κ) Q (P^(2*m)) (m*P.natDegree) (r+m*P.natDegree)) := by
  obtain ⟨F,hF,j,hj⟩ := selected_bound κ hq hc hp hm ha he ho hd hu
    (show m<r+m by omega) (r+m*P.natDegree)
  refine ⟨F,hF,j,?_⟩
  have hc' : IsCoprime (Q.map κ) (X-C a) :=
    ((isCoprime_map κ).mpr hc).of_isCoprime_of_dvd_right (dvd_iff_isRoot.mpr ha)
  have ht := pack_decompose (powerHom κ) (residuePower κ Q) (hq.map κ) hc' r m
  rw [natDegree_X_sub_C,mul_one] at ht
  rw [ht] at hj
  have hs := selected_partition (Q:=Q) (j.comp κ) (P^(2*m)) (m*P.natDegree) (r+m*P.natDegree)
  rw [pack_decompose _ _ hq hc] at hs
  unfold ordinaryRaw
  linarith only [hj,hs]

end DSWBlock.Cover

end

end zCoverRaw

section zCoverColumn

/-! Disintegrating first columns by their exact monic greatest common divisor. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

lemma cols_fiber (hg : g.Monic) (u v s : ℕ) (D : Arr K) :
    ((cols u v s D).filter (fun z => common z.1 z.2=g)).card =
      (primCols u v (s+g.natDegree) D).card := by
  symm
  refine card_bij (fun z _ => (g*z.1,g*z.2)) ?_
    (fun _ _ _ _ he => Prod.ext (mul_left_cancel₀ hg.ne_zero (congrArg Prod.fst he))
      (mul_left_cancel₀ hg.ne_zero (congrArg Prod.snd he))) ?_
  · intro z hz
    simp only [cols,mem_filter,mem_product,mem_strip,pin_div hg,common_scale hg,and_assoc]
    exact mem_primCols.mp hz
  rintro ⟨x,y⟩ hz
  simp only [cols,mem_filter,mem_product,mem_strip] at hz
  obtain ⟨⟨hp,hr⟩,he⟩ := hz
  obtain ⟨a,rfl⟩ := show g ∣ x from he ▸ common_dvd_left x y
  obtain ⟨b,rfl⟩ := show g ∣ y from he ▸ common_dvd_right _ y
  exact ⟨(a,b),mem_primCols.mpr ⟨(pin_div hg).mp hp,(pin_div hg).mp hr,
    (common_scale hg).mp he⟩,rfl⟩

lemma cols_union (hv : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0) (s : ℕ) :
    (cols u v s D).card =
    ∑ k ∈ range (u-s+1), Fintype.card K ^ k * (primCols u v (s+k) D).card := by
  let T k := (cols u v s D).filter fun z => (common z.1 z.2).natDegree=k
  have he := card_eq_sum_card_fiberwise (s:=cols u v s D) (t:=range (u-s+1))
    (f:=fun z => (common z.1 z.2).natDegree) (by
      intro z hz
      obtain ⟨ha,hc⟩ := mem_product.mp hz
      have := (col_common hv hn (mem_strip.mp ha) (mem_strip.mp hc)).2
      exact mem_range.mpr (by dsimp only;omega))
  rw [he]
  refine sum_congr rfl fun k _ => ?_
  have ht := card_eq_sum_card_fiberwise (s:=T k) (t:=M K k) (f:=fun z => common z.1 z.2) (by
    intro z hz
    obtain ⟨hp,hk⟩ := mem_filter.mp hz
    obtain ⟨ha,hc⟩ := mem_product.mp hp
    exact mem_M.mpr ⟨(col_common hv hn (mem_strip.mp ha) (mem_strip.mp hc)).1,hk⟩)
  rw [ht,← card_M,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun g hg => ?_
  obtain ⟨hm,hd⟩ := mem_M.mp hg
  have ht' : (T k).filter (fun z => common z.1 z.2=g) =
      (cols u v s D).filter (fun z => common z.1 z.2=g) := by
    ext z
    simp only [T,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ hd⟩,h.2⟩⟩
  rw [ht',cols_fiber hm,hd]

end DSWBlock.Cover

end

end zCoverColumn

section zCoverPrimitive

/-! The primitive column count is the first difference of two unrestricted counts. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

lemma cols_recur (hv : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0) (s : ℕ) :
    (cols u v s D).card =
    (primCols u v s D).card + Fintype.card K * (cols u v (s+1) D).card := by
  rw [cols_union hv hn s,sum_range_succ',pow_zero,one_mul,add_zero,add_comm]
  congr 1
  by_cases hs : s<u
  · rw [cols_union hv hn (s+1),mul_sum,show u-(s+1)+1=u-s by omega]
    refine sum_congr rfl fun k _ => ?_
    rw [show s+(k+1)=s+1+k by omega,pow_succ',mul_assoc]
  rw [show u-s=0 by omega,sum_range_zero,cols_empty hv hn (by omega : u<s+1),
    card_empty,mul_zero]

lemma prim_diff (hv : v ≤ u) (hn : D.a ≠ 0 ∨ D.c ≠ 0) (s : ℕ) :
    ((primCols u v s D).card:ℝ) =
    (cols u v s D).card - (Fintype.card K:ℝ) * (cols u v (s+1) D).card := by
  rw [cols_recur hv hn s,Nat.cast_add,Nat.cast_mul,add_sub_cancel_right]

lemma strip_base (hs : s ≤ u) (a : K) : C a * X^(u-s) ∈ strip u s a := by
  apply mem_strip.mpr
  have hc : Pin u u a (C a) := ⟨.inr (by simp),by simp [rim]⟩
  have ht : Pin u s 1 (X^(u-s) : K[X]) := by
    simpa [natDegree_X_pow,Nat.add_sub_of_le hs] using pin_monic (monic_X_pow (R:=K) (u-s)) s
  simpa using hc.mul ht

lemma strip_exact (hs : s ≤ u) (a : K) :
    (strip u s a).card = Fintype.card K^(u-s) := by
  apply (strip_card _ _ _).antisymm
  rw [← CuspWindow.count]
  let z := C a * X^(u-s)
  have ht := mem_strip.mp (strip_base hs a)
  apply card_le_card_of_injOn (fun f => z+f)
  · intro f hf
    have hl : Pin u s 0 f := by
      rcases mem_iff.mp hf with rfl|hh
      · exact ⟨slot_zero _ _,rim_zero _ _⟩
      exact ⟨.inr (by omega),rim_lt (by omega)⟩
    apply mem_strip.mpr
    simpa using ht.add hl
  exact (add_right_injective z).injOn

lemma cols_exact (hv : v≤u) (hs : s≤v) (D : Arr K) :
    (cols u v s D).card = Fintype.card K^((u-s)+(v-s)) := by
  rw [cols,card_product,strip_exact (hs.trans hv),strip_exact hs,pow_add]

end DSWBlock.Cover

end

end zCoverPrimitive

section zCoverFrameCount

/-! Framed determinants which are powers of a prime, grouped by first-column content. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

def weightCol (u v s : ℕ) (D : Arr K) : ℝ :=
  (Fintype.card K:ℝ)^s * (cols u v s D).card

def weightPrim (u v s : ℕ) (D : Arr K) : ℝ :=
  (Fintype.card K:ℝ)^s * (primCols u v s D).card

lemma weightPrim_nonneg (u v s : ℕ) (D : Arr K) : 0≤weightPrim u v s D := by
  unfold weightPrim
  positivity

lemma weightPrim_eq (hv : v≤u) (hn : D.a≠0 ∨ D.c≠0) (s : ℕ) :
    weightPrim u v s D = weightCol u v s D - weightCol u v (s+1) D := by
  rw [weightPrim,prim_diff hv hn,weightCol,weightCol,pow_succ,mul_sub,mul_assoc]

lemma framed_card (h : Transfer.Valid u v s H D) :
    ((framed u v s 0 H D).card:ℝ) =
    ∑ g ∈ divs H, weightPrim u v (s+g.natDegree) D := by
  apply Complex.ofReal_injective
  simpa [weightPrim] using column_formula h (fun _ _ => 1)

lemma prime_sum (hp : Irreducible P) (hm : P.Monic) (n : ℕ) (f : K[X] → ℝ) :
    ∑ g ∈ divs (P^n), f g = ∑ i ∈ range (n+1), f (P^i) := by
  symm
  refine sum_bij (fun i _ => P^i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact (divs_mem (pow_ne_zero n hp.ne_zero)).mpr
      ⟨hm.pow i,pow_dvd_pow _ (Nat.le_of_lt_succ (mem_range.mp hi))⟩
  · intro i _ j _ he
    have h := congrArg natDegree he
    rw [natDegree_pow,natDegree_pow] at h
    exact Nat.eq_of_mul_eq_mul_right
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)) h
  intro g hg
  obtain ⟨h₁,h₂⟩ := (divs_mem (pow_ne_zero n hp.ne_zero)).mp hg
  obtain ⟨j,hj,ha⟩ := (dvd_prime_pow hp.prime n).mp h₂
  exact ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),(eq_of_monic_of_associated h₁ (hm.pow j) ha).symm⟩

lemma framed_prime (hp : Irreducible P) (hm : P.Monic) (hD : D.det=1) (s m : ℕ) :
    ((framed (s+m*P.natDegree) (m*P.natDegree) s 0 (P^(2*m)) D).card:ℝ) =
    ∑ i ∈ range (2*m+1), weightPrim (s+m*P.natDegree) (m*P.natDegree) (s+i*P.natDegree) D := by
  have h : Transfer.Valid (s+m*P.natDegree) (m*P.natDegree) s (P^(2*m)) D := by
    refine ⟨hD ▸ one_ne_zero,?_⟩
    rw [hD]
    have hb := pin_monic (hm.pow (2*m)) s
    rw [natDegree_pow,mul_assoc,two_mul,← add_assoc] at hb
    exact hb
  rw [framed_card h,prime_sum hp hm]
  simp only [natDegree_pow]

end DSWBlock.Cover

end

end zCoverFrameCount

section zCoverLinearCount

/-! For a linear prime the content sum telescopes. Remaining free coefficients give the sharp upper bound. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

omit [Fintype K] in
lemma frame_left (hD : D.det=1) : D.a≠0 ∨ D.c≠0 := by
  by_contra! h
  simp [Arr.det,h.1,h.2] at hD

lemma linear_count (P : K[X]) (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (hD : D.det=1) (s m : ℕ) :
    ((framed (s+m) m s 0 (P^(2*m)) D).card:ℝ) = weightCol (s+m) m s D := by
  have hf := framed_prime hp hm hD s m
  rw [hd,mul_one] at hf
  simp only [mul_one] at hf
  rw [hf]
  have he (k : ℕ) :
      ∑ i ∈ range k, weightPrim (s+m) m (s+i) D =
        weightCol (s+m) m s D - weightCol (s+m) m (s+k) D := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,weightPrim_eq (by omega) (frame_left hD),
        ← add_assoc s k 1]
      ring
  rw [he,weightCol,weightCol,
    cols_empty (show m ≤ s+m by omega) (frame_left hD) (show s+m < s+(2*m+1) by omega),card_empty,
    Nat.cast_zero,mul_zero,sub_zero]

lemma linear_upper (P : K[X]) (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (hD : D.det=1) (s m : ℕ) :
    ((framed (s+m) m s 0 (P^(2*m)) D).card:ℝ) ≤
      (Fintype.card K:ℝ)^(m+max m s) := by
  rw [linear_count P hp hm hd hD,weightCol]
  have hc := cols_card (s+m) m s D
  have hh : ((cols (s+m) m s D).card:ℝ) ≤
      (Fintype.card K:ℝ)^((s+m-s)+(m-s)) := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0≤(Fintype.card K:ℝ)^s)).trans_eq
    (by rw [← pow_add,show s+((s+m-s)+(m-s))=m+max m s by omega])

end DSWBlock.Cover

end

end zCoverLinearCount

section zCoverAutos

/-! At determinant one the same count gives the exact size of the automorphism group. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

lemma strip_origin (s : ℕ) (a : K) :
    (strip 0 s a).card = if s=0 ∨ a=0 then 1 else 0 := by
  split
  next h =>
    rcases h with rfl|rfl
    · rw [strip_exact le_rfl,Nat.sub_zero,pow_zero]
    apply le_antisymm
    · simpa using strip_card 0 s (0:K)
    exact card_pos.mpr ⟨0,mem_strip.mpr ⟨slot_zero _ _,rim_zero _ _⟩⟩
  next h =>
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro f hf
    have := ((mem_strip.mp hf).nonzero (fun e => h (.inr e))).2
    exact h (.inl (by omega))

lemma unit_frame (hD : D.det=1) (s : ℕ) :
    ((framed s 0 s 0 1 D).card:ℝ) =
      if s=0 ∨ D.c=0 then (Fintype.card K:ℝ)^s else 0 := by
  have h := linear_count X irreducible_X monic_X natDegree_X hD s 0
  simp only [add_zero,mul_zero,pow_zero] at h
  rw [h,weightCol,cols,card_product,strip_origin,strip_exact le_rfl]
  split <;> simp

lemma autos_sum (K : Type) [Field K] [Fintype K] (s : ℕ) :
    (autos K s 0).card = ∑ g : SL K, (framed s 0 s 0 1 (mat g)).card := by
  rw [← card_sigma]
  symm
  apply card_bij (fun p _ => p.2)
  · rintro ⟨g,A⟩ h
    obtain ⟨⟨hd,hb⟩,_⟩ : (A.det=1 ∧ Tight s 0 s 0 A) ∧ edge s 0 s 0 A=mat g := by
      simpa only [framed,mem_filter,mem_bases] using (mem_sigma.mp h).2
    exact mem_autos.mpr ⟨hd,hb.toShape⟩
  · rintro ⟨g,A⟩ h ⟨k,B⟩ h' he
    have ha : edge s 0 s 0 A=mat g := (mem_filter.mp (mem_sigma.mp h).2).2
    have hb : edge s 0 s 0 B=mat k := (mem_filter.mp (mem_sigma.mp h').2).2
    change A=B at he
    subst B
    have : g=k := mat_ext (ha.symm.trans hb)
    subst k
    rfl
  intro A h
  obtain ⟨hd,hb⟩ := mem_autos.mp h
  have ht : (edge s 0 s 0 A).det=1 := by rw [edge_det hb,hd];simp [rim]
  exact ⟨⟨⟨_,ht⟩,A⟩,mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_bases.mpr ⟨hd,tight_auto h⟩,rfl⟩⟩,rfl⟩

end DSWBlock.Cover

end

end zCoverAutos

section zCoverBorel

/-! The index of an upper triangular stabilizer in the determinant-one group. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

def borel (K : Type) [Field K] [Fintype K] :=
  univ.filter fun g : SL K => (mat g).c=0

def cosetRep (x : K) : SL K :=
  ⟨⟨x,-1,1,0⟩,by simp [Arr.det]⟩

lemma borel_index (K : Type) [Field K] [Fintype K] :
    Fintype.card (SL K) = (Fintype.card K+1)*(borel K).card := by
  have he : ((univ : Finset K) ×ˢ borel K).card =
      (univ.filter fun g : SL K => (mat g).c≠0).card := by
    apply card_bij (fun p _ => cosetRep p.1*p.2)
    · rintro ⟨x,g⟩ h
      have hc : (mat g).c=0 := (mem_filter.mp (mem_product.mp h).2).2
      have ha := (frame_left (mat_det g)).resolve_right (not_not.mpr hc)
      exact mem_filter.mpr ⟨mem_univ _,by rw [mat_mul,Arr.mul_c];simpa [cosetRep,mat] using ha⟩
    · rintro ⟨x,g⟩ h ⟨y,k⟩ h' he
      have hc : (mat g).c=0 := (mem_filter.mp (mem_product.mp h).2).2
      have hd : (mat k).c=0 := (mem_filter.mp (mem_product.mp h').2).2
      have ha := (frame_left (mat_det g)).resolve_right (not_not.mpr hc)
      change cosetRep x*g=cosetRep y*k at he
      have h₁ := congrArg (fun h => (mat h).c) he
      have h₂ := congrArg (fun h => (mat h).a) he
      simp only [mat_mul,Arr.mul_a,Arr.mul_c,hc,hd,mul_zero,add_zero,
        show ∀ x : K, (mat (cosetRep x)).c=1 from fun _ => rfl,
        show ∀ x : K, (mat (cosetRep x)).a=x from fun _ => rfl,one_mul] at h₁ h₂
      rw [← h₁] at h₂
      have := mul_right_cancel₀ ha h₂
      subst y
      exact Prod.ext rfl (mul_left_cancel he)
    intro g hg
    have hc := (mem_filter.mp hg).2
    let x := (mat g).a/(mat g).c
    have hb : (mat ((cosetRep x)⁻¹*g)).c=0 := by
      rw [mat_mul,mat_inv,Arr.mul_c]
      change -1*(mat g).a+x*(mat g).c=0
      rw [show x*(mat g).c=(mat g).a from div_mul_cancel₀ _ hc]
      ring
    exact ⟨(x,(cosetRep x)⁻¹*g),mem_product.mpr ⟨mem_univ _,
      mem_filter.mpr ⟨mem_univ _,hb⟩⟩,mul_inv_cancel_left _ _⟩
  rw [card_product,card_univ] at he
  rw [add_mul,one_mul,he,add_comm]
  exact card_univ.symm.trans (card_filter_add_card_filter_not (fun g : SL K => (mat g).c=0)).symm

end DSWBlock.Cover

end

end zCoverBorel
