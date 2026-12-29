import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D056
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D060
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S A B C K:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
namespace Device
variable [CommRing A] [Algebra K A]
abbrev tap [Monoid B] (s:S) (b:ℝ) (x:B):Device S B:=
 atom s (fun n:ℕ=>b*n) (fun n=>x^n)
lemma here_tap (s:S) (b:ℝ) (x:A):Here s (tap s b x):=
 here_atom ..
lemma stock_tap (s:S) (b:ℝ) (x:A):Stock P (tap s b x):=by
 constructor
 · exact here_le (here_pure ..) (here_tap ..) (fun _=>0) (by simp) (by simp)
 · exact here_le ((here_tap ..).prod (here_tap ..)) (here_tap ..) (fun z=>z.1+z.2)
    (by simp [pow_add]) (by simp [mul_add])
omit [Algebra K A] in
lemma tap_map [CommRing B] [Algebra K B] {H:Type*} [FunLike H A B] [MonoidHomClass H A B]
  (f:H) (s:S) (b:ℝ) (x:A):
  Same P ((tap s b x).map f) (tap s b (f x)):=
 same_equiv (.refl _) (fun _ _ _ h=>h) (fun _=>map_pow f ..) (fun _=>rfl)
lemma tap_weaken (s:S) {a b:ℝ} (hab:a≤b) (x:A):
  Le P (tap s a x) (tap s b x):=
 here_le (here_tap ..) (here_tap ..) id (by simp)
  (fun _=>mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))
lemma tap_mul (s:S) (a b:ℝ) (x y:A):
  Le P (tap s (a+b) (x*y)) ((tap s a x).prod (tap s b y)):=
 here_le (here_tap ..) ((here_tap ..).prod (here_tap ..))
  (fun n=>(n,n)) (fun _=>mul_pow ..) (fun _=>(add_mul ..).le)
lemma tap_neg_le (s:S) (b:ℝ) (x:A):
  Le P (tap s b (-x)) (tap s b x):=
 here_le_mul (here_tap ..) (here_tap ..) id (fun n=>(-1)^n)
  (by simp [Algebra.smul_def,←mul_pow]) (by simp)
lemma tap_neg (s:S) (b:ℝ) (x:A):
  Same P (tap s b (-x)) (tap s b x):=
 (tap_neg_le ..).antisymm (by simpa using tap_neg_le P s b (-x))
lemma tap_add (s:S) (b:ℝ) (x y:A):
   Le P (tap s b (x+y)) ((tap s b x).prod (tap s b y)):=by
 refine here_le_sum (here_tap ..) ((here_tap ..).prod (here_tap ..))
   (fun n j=>(j,n-j)) (fun n j=>n.choose j) (fun n=>Finset.range (n+1)) ?_ ?_
 · intro n
   simp [Algebra.smul_def,add_pow,mul_comm]
 · intro n j hj _
   rw [Finset.mem_range] at hj
   change _≤b*j+b*(n-j:ℕ)
   rw [←mul_add,←Nat.cast_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
   exact add_le_of_nonpos_right (Real.log_nonpos (v.nonneg _) (P.ultra.apply_natCast_le_one (by simp) (map_one _)))
lemma tap_sub (s:S) (b:ℝ) (x y:A):
  Le P (tap s b (x-y)) ((tap s b x).prod (tap s b y)):=by
 rw [sub_eq_add_neg]
 exact (tap_add ..).trans ((tap_neg ..).le.prod_right _)
lemma tap_pow_recover (s:S) (a b:ℝ) (x:A) {k:ℕ} (hk:0<k):
   Le P (tap s a x)
    (((tap s (k*a) (x^k)).prod (tap s b x)).bonus (|a-b| *k)):=by
 refine here_le (here_tap ..) (((here_tap ..).prod (here_tap ..)).bonus _)
   (fun n=>(n/k,n % k)) ?_ ?_
 · simp [←pow_mul,←pow_add,Nat.div_add_mod]
 · intro n
   change a*n≤k*a*(n/k:ℕ)+b*(n % k:ℕ)+_
   have h:=mul_le_mul (le_abs_self (a-b))
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.mod_lt n hk).le)
    (Nat.cast_nonneg _) (abs_nonneg _)
   conv_lhs=>rw [←Nat.div_add_mod n k,Nat.cast_add,Nat.cast_mul]
   linarith
end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
structure Enough (U:ℝ):Prop where
 count:(Fintype.card s.Sensor:ℝ)≤U
 gap:1/U≤ s.dust*s.floor
 hi (i σ):s.precision i σ≤U
lemma enough: ∀ᶠ U in atTop,s.Enough U:=by
 have high: ∀ᶠ U in atTop,∀i σ,s.precision i σ≤U:=
  eventually_all.mpr fun _=>eventually_all.mpr fun _=>eventually_ge_atTop _
 filter_upwards [eventually_ge_atTop (Fintype.card s.Sensor:ℝ),
  eventually_ge_atTop (1/(s.dust*s.floor)),eventually_gt_atTop 0,high] with U a b c h
 exact ⟨a,(div_le_iff₀ c).mpr (by
  rwa [mul_comm,←div_le_iff₀ (mul_pos s.dust_pos s.floor_pos)]),h⟩
structure Trial where
 radio: ∀j,s.Radio j
 k:ℕ
 responses:Responses K
 mixer:s.Mixer (fun j=>responses (radio j).address) k
 b:Band
 fit:Fit s.a b
namespace Trial
variable {s} (d:s.Trial)
def w:s.Sensor→ℝ
 | .inl _=>s.wpre d.k
 | .inr (j,_)=>(d.radio j).w
def center:s.Sensor→s.Msg d.k→𝓞 K
 | .inl j,m=>tint s.ϖ s.m j*(m.parcel j).val
 | .inr (j,_),m=>(d.radio j).signal m
variable [IsTotallyComplex K]
def design:Design K where
 J:=Row K
 owner:=row
 pair:=row_pair
 M:=s.Msg d.k
 Message:=s.Cue d.k
 post:=s.post
 equiv:=s.posting d.k
 v:=s.v d.k
 I:=s.Sensor
 band i:=(s.spot i).band d.b
 w:=d.w
 prec:=s.precision
 fee:=s.fee
 center:=d.center
 goal i m:=m.offset i+d.center i m
 pad:=s.pad
def layout:Layout s.L d.design where
 k:=d.k
 p j m:=(Msg.parcel m j).val
 z:=s.z d.k
 r:=Msg.r
 T:=s.Call
 atTok j:=(d.radio j).address
 bit j m:=Msg.digit m j
 coeff:=d.mixer.coeff
lemma offset (i:d.design.I) (m:d.design.M):
  (d.design.goal-d.design.center) i m=Msg.offset m i:=
 (add_sub_cancel_right) _ _
lemma close (i:d.design.I) (σ:Arch K) (m:d.design.M):
  ‖σ ((d.design.goal-d.design.center) i m)‖ ≤1:=by
 rw [d.offset]
 rcases Msg.gap m i with h|⟨_,h⟩<;> simp [h]
lemma unpad:d.design.unpad=s.bare:=by
 classical
 ext i
 rw [Design.unpad,Finset.mem_sdiff]
 change s.Sensor at i
 change (i∈Finset.univ∧i∉s.pad)↔i∈s.bare
 simp [pad]<;>exact fun _=>Finset.mem_univ _
lemma good {U} (h:s.Enough U):
  d.design.Good s.soft s.m s.L s.a d.b s.g s.C (overhead s.A s.H) U where
 entropy:=by rw [d.unpad];exact s.entropy d.k d.b
 count:=h.count
 hard:=s.roster_hard
 lower i:=s.floor_ge.trans ((s.spot i).lower d.fit)
 upper i:=(s.spot i).upper d.fit
 ratio i:=(s.spot i).ratio d.fit
 gap i:=h.gap.trans ((s.spot i).gap d.fit)
 lo:=s.precision_ge
 hi:=h.hi
 symm:=s.precision_star
 errors:=s.errors
 fee_pos:=s.fee_pos
 fee_le:=le_rfl
 forecast:=by
  rintro (j|⟨j,n⟩) σ
  · exact forecast_zero _ _ _ _ _ _ (fun m=>s.parcel_tint (Msg.parcel m j) j σ)
  · exact (d.radio j).forecast d.k _ ((s.sample n).lower d.fit) σ
 tiny:=by
  rintro soft (j|⟨j,n⟩) σ m
  · exact s.parcel_tint (Msg.parcel m j) j σ
  · have hf:s.thin j=false:=by simp [thin,soft]
    exact (d.radio j).tiny σ (by simp [hf]) m
 close:=d.close
lemma lift (j) (m m') (h:2^d.layout.k∣d.layout.p j m-d.layout.p j m'):
  d.layout.p j m=d.layout.p j m' :=
 congrArg Parcel.val (Parcel.recover (Msg.parcel m j) (Msg.parcel m' j) h)
lemma feed (j:s.Call) (n:Fin s.samples):
  Feed d.design s.A (d.layout.atTok j) (d.layout.bit j) (Sum.inr (j,n)) (d.radio j).c where
 half:=(d.radio j).half
 center:=(d.radio j).decode
 normal x hx:=(d.radio j).normal x hx
 special m:=(d.radio j).special _ (fun σ=>d.close (Sum.inr (j,n)) σ m)
lemma valid:d.layout.Valid s.ϖ s.soft s.m s.a d.b s.g s.A s.B s.C d.responses where
 bits j m:=Msg.bits m j
 repr m:=d.mixer.repr (Prod.fst m) (Prod.snd m).1
 injective:=by
  intro x y h
  simp only [Prod.mk.injEq] at h
  apply Msg.recover h.1 (fun j=>congrFun h.2.1 j)
  intro i
  exact (d.offset i x).symm.trans ((congrFun h.2.2 i).trans (d.offset i y))
 gap i m:=by rw [d.offset];exact Msg.gap m i
 divisible:=by
  rintro (j|⟨j,n⟩) h m
  · left
    change _∣tint s.ϖ s.m j*_
    rw [tint,ite_eq_right (s.pad_prefix j h)]
    exact dvd_mul_right _ _
  · exact Or.inr ((d.radio j).signal_even m)
 lift:=d.lift
 nonneg:=s.z_nonneg d.k
 size j m:=s.parcel_size (Msg.parcel m j)
 pre j:=by
  refine ⟨Sum.inl j,s.central.supplies d.fit 1 ?_,fun _=>rfl,?_⟩
  · simpa [central] using s.dust_pos.le
  · intro m x hx σ
    exact s.parcel_noisy (s.parcel_tint (Msg.parcel m j) j σ) (hx σ)
 tokens j:=by
  change s.g≤ s.t j
  linarith [s.precise j,s.g0]
 budget:=s.budget
 booster j u lo hi:=by
  obtain ⟨n,hn⟩:=s.cover lo hi
  exact ⟨Sum.inr (j,n),(s.sample n).supplies d.fit u hn,_,d.feed j n⟩
 output x hx m:=d.mixer.output x hx (Prod.fst m) (Prod.snd m).1
end Trial
lemma deliver [IsTotallyComplex K] (responses:Responses K) {U} (h:s.Enough U)
   (w₀:ℝ):
   ∀ᶠ k in atTop,∀b,Fit s.a b→
    ∃d:Design K,
     d.Good s.soft s.m s.L s.a b s.g s.C (overhead s.A s.H) U∧
     d.v=s.v k∧(∀i,w₀≤d.w i)∧
     ∃l:Layout s.L d,l.Valid s.ϖ s.soft s.m s.a b s.g s.A s.B s.C responses:=by
 obtain ⟨r,hr⟩:=s.radios w₀
 filter_upwards [s.mixers (fun j=>responses (r j).address),
   eventually_ge_atTop ⌈2*w₀⌉₊] with k mix hk
 intro b hb
 obtain ⟨mixer⟩:=mix
 let t:s.Trial:=⟨r,k,responses,mixer,b,hb⟩
 refine ⟨t.design,t.good h,rfl,?_,t.layout,t.valid⟩
 rintro (_|⟨j,_⟩)
 · change w₀≤ s.wpre k
   have:2*w₀≤k:=(Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
   unfold wpre
   linarith [mul_le_mul_of_nonneg_left ln2_dn (Nat.cast_nonneg k),s.P0]
 · exact hr _
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S A B C K:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
open Chip
namespace Device
variable [CommRing A] [Algebra K A]
abbrev bundle (F:Finset (Pair S)) (x:A):Device S A:=
 pi fun p:F=>tap p.val.site p.val.score x
lemma bundle_val_pow (F:Finset (Pair S)) (x:A) (d:F→ℕ):
  (bundle F x).val d=x^(∑p,d p):=by
 simp [Finset.prod_pow_eq_pow_sum]
lemma stock_bundle (F:Finset (Pair S)) (x:A):Stock P (bundle F x):=
 stock_pi fun _=>stock_tap ..
variable {P} {F G:Finset (Pair S)} {x:A}
lemma Stock.bundle_le {D:Device S A} (h:Stock P D)
  (ht: ∀p∈F,Le P (tap p.site p.score x) D):
  Le P (bundle F x) D:=
 h.pi_le fun p=>ht p p.property
lemma tap_le_bundle {p:Pair S} (h:p∈F):Le P (tap p.site p.score x) (bundle F x):=
 le_pi (D:=fun q:F=>tap q.val.site q.val.score x) (fun _=>stock_tap ..) ⟨p,h⟩
lemma bundle_fit (h: ∀p∈F,∃q∈G,Pair.Fits p q):
  Le P (bundle F x) (bundle G x):=by
 refine (stock_bundle ..).bundle_le (fun p hp=> ?_)
 obtain ⟨q,hq,e,i⟩:=h p hp
 rw [e]
 exact (tap_weaken _ _ i _).trans (tap_le_bundle hq)
lemma bundle_mono (h:F⊆G):Le P (bundle F x) (bundle G x):=
 (stock_bundle ..).bundle_le fun _ hp=>tap_le_bundle (h hp)
variable (P F G x)
lemma bundle_union:
   Same P (bundle (F∪G) x) ((bundle F x).prod (bundle G x)):=by
 refine Le.antisymm ?_ ((stock_bundle ..).sup (bundle_mono Finset.subset_union_left)
   (bundle_mono Finset.subset_union_right))
 refine ((stock_bundle ..).prod (stock_bundle ..)).bundle_le fun p hp=> ?_
 rcases Finset.mem_union.mp hp with hp | hp
 · exact (tap_le_bundle hp).trans ((stock_bundle ..).fst _)
 · exact (tap_le_bundle hp).trans ((stock_bundle ..).snd _)
lemma bundle_empty:Same P (bundle ∅ x) (pure 1):=
 pi_empty _
lemma bundle_singleton (p:Pair S):
  Same P (bundle {p} x) (tap p.site p.score x):=by
 refine ((stock_tap ..).bundle_le ?_).antisymm (tap_le_bundle (by simp))
 intro q h
 rw [Finset.mem_singleton.mp h]
 apply Le.refl
lemma bundle_add (y:A):Le P (bundle F (x+y)) ((bundle F x).prod (bundle F y)):=
 ((stock_bundle ..).prod (stock_bundle ..)).bundle_le fun _ hp=>
  (tap_add ..).trans ((tap_le_bundle hp).prod (tap_le_bundle hp))
lemma bundle_neg:Same P (bundle F (-x)) (bundle F x):=
 same_pi fun _=>tap_neg ..
omit [Algebra K A] in
lemma bundle_map [CommRing B] [Algebra K B] {H:Type*} [FunLike H A B] [MonoidHomClass H A B]
  (f:H):
  Same P ((bundle F x).map f) (bundle F (f x)):=
 same_equiv (.refl _) (fun _ _ _ h=>h)
  (fun _=>by rw [map_val,bundle_val_pow,bundle_val_pow,map_pow];rfl) (fun _=>rfl)
lemma bundle_index {I:Type} [Fintype I] (p:I→Pair S)
  (h: ∀q,q∈F↔ ∃i,p i=q):
  Same P (bundle F x) (pi fun i=>tap (p i).site (p i).score x):=by
 refine Le.antisymm ((stock_pi (fun _=>stock_tap ..)).bundle_le ?_)
  ((stock_bundle ..).pi_le (fun i=>tap_le_bundle ((h _).2 ⟨i,rfl⟩)))
 intro q hq
 obtain ⟨i,rfl⟩:=(h q).1 hq
 exact le_pi (D:=fun j=>tap (p j).site (p j).score x) (fun _=>stock_tap ..) i
end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open Device hiding X
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis Polynomial
variable {S K:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
namespace Device
lemma bill_atom_le {A I J Y:Type} [AddCommMonoid A] [Module K A]
   {r:I→A→ₗ[K] K} {t:J→A→ₗ[K] K} {w:I→ℝ} {u:J→ℝ}
   {s:S} (D:Device S A)
   (f:I→Y→J) (g:I→Y→K)
   (he: ∀i a,∃F:Finset Y,r i a= ∑y∈F,t (f i y) a*g i y∧
      ∀y∉F,t (f i y) a*g i y=0)
   (hw: ∀i y,g i y≠0→w i+Real.log (v (g i y))≤u (f i y)):
   bill P (atom s w r) D≤bill P (atom s u t) D:=by
 unfold bill price
 choose F he hz using he
 have hs i a:Function.support (fun y=>t (f i y) a*g i y)⊆ ↑(F i a):=
   fun y h=>by_contra fun h'=>h (hz i a y h')
 refine P.sector_le_of_pull_contract_finsum
   ((Set.finite_singleton _).subset (Layout.supp_atom s Y))
   (fun z=>(f z.1.1 z.2,z.1.2)) (fun z=>g z.1.1 z.2)
   (read (atom s u t) D).isScore ?_ (Layout.At.pure (s:=s) ?_) ?_ ?_ ?_
 · exact fun _ _ _ h=>⟨fun e=>congrArg₂ f (h.1.1 e) (h.2 e),h.1.2⟩
 · exact fun _ _ h=>congrArg₂ g (h.1.1 rfl) (h.2 rfl)
 · exact fun z=>(F z.1 (D.val z.2)).finite_toSet.subset (hs z.1 (D.val z.2))
 · exact fun z=>(he z.1 (D.val z.2)).trans
     (finsum_eq_sum_of_support_subset _ (hs z.1 (D.val z.2))).symm
 · intro i _ h
   change w _+D.w _+_≤u _+_
   rw [add_right_comm]
   exact add_le_add (hw _ _ h) le_rfl
end Device
namespace Jet
abbrev fine (s:S) (b:ℝ) {A:Type} (f:ℕ→A):=
 atom s (fun n:ℕ=>b*n) f
abbrev coarse (s:S) (b:ℝ) {A:Type} (f:Slot→A):=
 atom s (fun a=>2*b*a.1) f
lemma encode_le (s:S) {b:ℝ} (hb:b≤0):
   Le P (coarse s b encode) ((fine s b (fun n=>(X:K[X])^n)).bonus (-b)):=by
 refine here_le_sum (here_atom ..) ((here_atom ..).bonus _)
   (fun _ n=>n) (fun a n=>(encode a).coeff n)
   (fun a=>Finset.range (2*a.1+2)) ?_ ?_
 · intro a
   change encode a= ∑n∈Finset.range _,_•(X:K[X])^n
   simp only [smul_eq_C_mul]
   exact as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (encode_degree _))
 · intro a n hn hv
   have hl:=Real.log_nonpos (v.nonneg _) (encode_tight P.ultra a n)
   have hn':(n:ℝ)≤2*a.1+1:=by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hn)
   change 2*b*a.1+_≤b*n+_
   linarith [mul_le_mul_of_nonpos_left hn' hb]
lemma radix_le (s:S) {b:ℝ} (hb:0≤b):
  Le P (fine s b (fun n=>atPair (radix n))) ((coarse s b (pulse (K:=K))).bonus b):=by
 choose F hF using fun n=>decompose (atPair (radix n:K[X]))
 refine here_le_sum (here_atom ..) ((here_atom ..).bonus _)
  (fun _ r=>r) (fun n r=>read r (atPair (radix n))) F hF ?_
 intro n a _ hv
 change ℕ at n
 change Slot at a
 have hl:Real.log (v (read a (atPair (radix n))))≤0:=
  Real.log_nonpos (v.nonneg _) (pair_radix_tight P.ultra n _ _)
 have ha: ¬a.1<n/2:=fun h=>hv (read_radix a n h)
 have hn:(n:ℝ)≤2*a.1+1:=by exact_mod_cast (show n≤2*a.1+1 by omega)
 change b*n+_≤2*b*a.1+b
 linarith [mul_le_mul_of_nonneg_left hn hb]
lemma bill_pair_le (s:S) (D:Device S K[X]):
   bill P (coarse s 0 (fun r=>(read r).comp atPair.toLinearMap)) D≤
     bill P (fine s 0 (lcoeff K)) D:=by
 apply Device.bill_atom_le P D (fun _ n=>n) (fun r n=>read r (atPair (X^n)))
 · intro r p
   let F:=Finset.range (p.natDegree+1)
   refine ⟨F,?_,fun n hn=> ?_⟩
   · have e:p= ∑n∈F,p.coeff n•X^n:=by
      simp only [smul_eq_C_mul]
      exact p.as_sum_range_C_mul_X_pow
     conv_lhs=>rw [e]
     simp only [map_sum,map_smul,smul_eq_mul]
     rfl
   · have:=coeff_eq_zero_of_natDegree_lt (show p.natDegree<n from
      Nat.le_of_not_gt (mt Finset.mem_range.mpr hn))
     simp [this]
 · intro r n _
   have hl:v (read r (atPair (X^n)))≤1:=by
     rw [read_apply,map_pow,Pi.pow_apply]
     exact (atPair_X_tight P.ultra _).pow P.ultra _ _
   simpa using Real.log_nonpos (v.nonneg _) hl
theorem bill_radix (s:S) {b:ℝ} (hb:b≤0):
   ∃r:ℕ→((Bool→K[X])→ₗ[K] K),
     (∀n p,p.natDegree≤n→ r n (atPair p)=p.coeff n)∧
     ∀D,bill P (fine s b r) D≤bill P (coarse s b read) D:=by
 choose w hw he using reconstruction P.ultra
 refine ⟨_,he,fun D=> ?_⟩
 apply Device.bill_atom_le P D (fun _=>spot)
   (fun n i=>if i≤n then w n i else 0)
 · intro n f
   refine ⟨Finset.range (n+1),?_,fun i hi=> ?_⟩
   · rw [reconstruct,LinearMap.sum_apply]
     exact Finset.sum_congr rfl fun i hi=>by
      rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
       LinearMap.smul_apply,smul_eq_mul,mul_comm]
   · rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using hi),mul_zero]
 · intro n i
   split
   case isFalse=>simp
   rename_i hi
   intro _
   have hl:=Real.log_nonpos (v.nonneg _) (hw n i)
   have hai:(2:ℝ)*(spot i).1≤n:=by
     dsimp [spot]
     exact_mod_cast (show 2*(i/2)≤n by omega)
   linarith [mul_le_mul_of_nonpos_left hai hb]
end Jet
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
def boostWidth (W:ℝ) {L:ℕ} (i:Fin L):=W+i.val*log 2
lemma cofinal {L:ℕ} (hL:0<L) (W:ℝ) {P:Fin L→ℕ→Prop}
  (h: ∀i,∀ᶠ k in atTop,P i k):
  ∀ᶠ v:ℝ in atTop,∃i k,P i k∧
   v≤L*(k*log 2)+boostWidth W i∧L*(k*log 2)+boostWidth W i≤v+1:=by
 obtain ⟨k₀,h₀⟩:=eventually_atTop.1 (eventually_all.2 h)
 have pos:0<log 2:=by linarith [ln2_dn]
 filter_upwards [eventually_ge_atTop (W+k₀*L*log 2)] with v hv
 let z:=(v-W)/log 2
 let n:= ⌈z⌉₊
 have hz:k₀*(L:ℝ)≤z:=(le_div_iff₀ pos).mpr (by linarith)
 have hk:k₀≤n/L:=by
  rw [Nat.le_div_iff_mul_le hL]
  exact_mod_cast hz.trans (Nat.le_ceil z)
 let i:Fin L:=⟨n % L,Nat.mod_lt _ hL⟩
 let k:=n/L
 have e:i.val+L*k=n:=Nat.mod_add_div n L
 refine ⟨i,k,h₀ k hk i,?_⟩
 rw [show L*(k*log 2)+boostWidth W i=W+n*log 2 by
  rw [boostWidth,←e];push_cast;ring]
 have lo:v-W≤n*log 2:=(div_le_iff₀ pos).mp (Nat.le_ceil z)
 have upper:(n:ℝ)-1≤z:=sub_le_iff_le_add.mpr
  (Nat.ceil_lt_add_one (le_trans (by positivity) hz)).le
 have:=(le_div_iff₀ pos).mp upper
 constructor<;>linarith [ln2_up]
lemma high_exists [NumberField K] (ϖ:𝓞 K) (A B:ℝ):
  ∃H:ℝ,1000≤H∧A≤H∧B≤H∧dim K≤H∧HR.rad K≤H∧
   (∀σ:Arch K,‖σ ϖ‖ ≤H)∧Fintype.card (Chip (.wide (K:=K)))≤H:=by
 apply Eventually.exists (f:=atTop)
 simp only [eventually_and,eventually_all]
 exact ⟨eventually_ge_atTop _,eventually_ge_atTop _,eventually_ge_atTop _,
  eventually_ge_atTop _,eventually_ge_atTop _,fun _=>eventually_ge_atTop _,
  eventually_ge_atTop _⟩
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder
open Payload Real Filter
theorem layouts:Layouts:=by
 intro A hA
 let C:=1000000*A*A
 have hC:A≤C:=by unfold C;nlinarith
 refine ⟨C,hC,?_⟩
 intro K _ _ _ _ ϖ B hB
 obtain ⟨H,high,highA,highB,highD,highRad,highTint,highN⟩:=high_exists ϖ A B
 have ha:0<A:=by linarith
 have hh:0<H:=by linarith
 refine ⟨overhead A H,highB.trans (le_add_of_nonneg_left (by positivity)),?_⟩
 intro soft m L a scale g hg responses
 have hL:=scale.pos.trans_le scale.lower
 have hL':1≤(L:ℝ):=by exact_mod_cast hL
 let W:=Payload.span A H g L
 have big:(L:ℝ)≤W:=by
  have h₁:1≤deep H g L:=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [log_nonneg hL'])
  calc
    _=1*(1*L*1:ℝ):=by ring
    _≤100*(A*L*deep H g L):=by gcongr;norm_num
 let s (i:Fin L):Payload.Stage K:=
  { A,hA,C
    hC:=le_rfl
    ϖ,B,hB,H,high,highA,highB,highD,highRad,highTint,highN
    soft,m,L,a,scale,g,hg
    W:=boostWidth W i
    lo:=le_add_of_nonneg_right
     (mul_nonneg (Nat.cast_nonneg _) (by linarith [ln2_dn]))
    hi:=by
     have hi:(i.val:ℝ)≤L:=by exact_mod_cast i.isLt.le
     have:=(mul_le_of_le_one_right (Nat.cast_nonneg i.val) ln2_up).trans (hi.trans big)
     change W+i.val*log 2≤2*W
     linarith }
 obtain ⟨U,hu,enough⟩:=((eventually_ge_atTop (1:ℝ)).and
  (eventually_all.mpr fun i=>(s i).enough)).exists
 refine ⟨U,hu,fun w₀=> ?_⟩
 filter_upwards [cofinal hL W (fun i=>(s i).deliver responses (enough i) w₀)] with v h
 obtain ⟨i,k,hk,lo,hi⟩:=h
 intro b hb
 obtain ⟨d,good,dv,wide,l,valid⟩:=hk b hb
 exact ⟨d,good,dv.symm ▸ lo,dv.symm ▸ hi,wide,l,valid⟩
end OAI.NumberTheory.RankCircuits.Sharp.Encoder
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Complex (ofReal)
open scoped Topology
namespace PoleTest
variable {I:Type} {c z:I→ℂ}
def pulse (z:ℂ) (t:ℝ):=Complex.exp (-t*z)
def sample (c z:I→ℂ) (r:ℝ) (n:ℕ) (i:I) (t:ℝ):=
 c i*pulse (z i) t*(r/z i)^n
def echo (c z:I→ℂ) (r:ℝ) (n:ℕ) (t:ℝ):=
 ∑' i,sample c z r n i t
lemma pulse_norm (s:ℂ) (t:ℝ): ‖pulse s t‖ =exp (-(t*s.re)):=by
 rw [pulse,Complex.norm_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
lemma pulse_decay (s:ℂ) (hs:0< s.re):Tendsto (pulse s) atTop (𝓝 0):=by
 rw [tendsto_zero_iff_norm_tendsto_zero]
 simp_rw [pulse_norm]
 exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hs)
lemma sample_deriv (i:I) (hz:z i≠0) (r:ℝ) (n:ℕ) (t:ℝ):
  HasDerivAt (sample c z r (n+1) i) (-r*sample c z r n i t) t:=by
 have d:=(((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
  (hasDerivAt_id' t)).neg.mul_const (z i)).cexp.const_mul (c i)).mul_const
   ((r/z i)^(n+1))
 convert! d using 1
 simp [sample,pulse,pow_succ]
 field_simp
structure Basis (c z:I→ℂ) (r:ℝ):Prop where
 summable:Summable (fun i=> ‖c i‖)
 pos:0<r
 stable: ∀i,0<(z i).re
 gap: ∀i,r≤ ‖z i‖
namespace Basis
variable {r:ℝ} (h:Basis c z r)
include h
lemma ne (i):z i≠0:=norm_pos_iff.mp (h.pos.trans_le (h.gap i))
lemma disk (i): ‖r/z i‖ ≤1:=by
 rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h.pos.le,
  div_le_one (norm_pos_iff.mpr (h.ne i))]
 exact h.gap i
lemma cost (n:ℕ) {t} (ht:0< t) (i):
  ‖sample c z r n i t‖ ≤ ‖c i‖ :=by
 rw [sample,norm_mul,norm_mul,norm_pow,pulse_norm]
 refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (h.disk i))).trans
  (mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (by nlinarith [h.stable i])))
lemma series (n:ℕ) {t} (ht:0< t):
  HasSum (fun i=>sample c z r n i t) (echo c z r n t):=
 (h.summable.of_norm_bounded (h.cost n ht)).hasSum
lemma decay (n:ℕ):Tendsto (echo c z r n) atTop (𝓝 0):=by
 have lim (i):Tendsto (sample c z r n i) atTop (𝓝 0):=by
  unfold sample
  simpa only [mul_zero,zero_mul] using
   ((pulse_decay (z i) (h.stable i)).const_mul (c i)).mul_const ((r/z i)^n)
 rw [←show ∑' _:I,(0:ℂ)=0 from tsum_zero]
 exact tendsto_tsum_of_dominated_convergence h.summable lim
  ((eventually_gt_atTop 0).mono (fun _ ht=>h.cost n ht))
lemma derivative (n:ℕ) {t} (ht:0< t):
  HasDerivAt (echo c z r (n+1)) (-r*echo c z r n t) t:=by
 rw [(h.series n ht).tsum_eq.symm, ←tsum_mul_left]
 refine hasDerivAt_tsum_of_isPreconnected
  (g:=sample c z r (n+1)) (g' :=fun i x=> -r*sample c z r n i x)
  (h.summable.mul_left ‖-(r:ℂ)‖) (show IsOpen (Set.Ioi (0:ℝ)) from isOpen_Ioi) isPreconnected_Ioi
  (fun i x _=>sample_deriv i (h.ne i) r n x) ?_
  ht (h.series _ ht).summable ht
 intro i x hx
 rw [norm_mul]
 exact mul_le_mul_of_nonneg_left (h.cost n hx i) (norm_nonneg _)
lemma iterate {T b M:ℝ} (hT:0<T) (hb:0<b) (α:ℂ)
  (base: ∀t≥T,(α*echo c z r 0 t).re≤M*exp (-(t*b))) (n:ℕ):
  ∀t≥T,(α*echo c z r n t).re≤M*exp (-(t*b))*(r/b)^n:=by
 let f (k:ℕ) (t:ℝ):=(α*echo c z r k t).re-M*exp (-(t*b))*(r/b)^k
 induction n with
 | zero=>simpa only [pow_zero,mul_one]
 | succ n ih=>
  have der (t) (ht:t∈ Set.Ici T):
    HasDerivAt (f (n+1)) (-r*f n t) t:=by
   have d1:=(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((h.derivative n (hT.trans_le ht)).const_mul α))
   have d2:=((((hasDerivAt_id' t).mul_const b).neg).exp.const_mul M).mul_const ((r/b)^(n+1))
   convert! d1.sub d2 using 1
   rw [neg_mul (r:ℂ),mul_neg,mul_left_comm α,Complex.reCLM_apply,
    Complex.neg_re,Complex.re_ofReal_mul,pow_succ]
   dsimp [f]
   generalize (r/b)^n=w
   field_simp<;>ring
  have diff:DifferentiableOn ℝ (f (n+1)) (Set.Ici T):=
   fun t ht=>(der t ht).differentiableAt.differentiableWithinAt
  have mono:MonotoneOn (f (n+1)) (Set.Ici T):=by
   apply monotoneOn_of_deriv_nonneg (convex_Ici T) diff.continuousOn (diff.mono interior_subset)
   intro x hx
   have hx' :=interior_subset hx
   rw [(der x hx').deriv]
   nlinarith [h.pos,ih x hx']
  have lim:Tendsto (f (n+1)) atTop (𝓝 0):=by
   unfold f
   have e:=(tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const hb)).const_mul M
   simpa [Function.comp_def] using ((Complex.continuous_re.tendsto _).comp
    ((h.decay (n+1)).const_mul α)).sub (e.mul_const ((r/b)^(n+1)))
  intro t ht
  apply sub_nonpos.mp
  exact ge_of_tendsto lim ((eventually_ge_atTop t).mono (fun x tx=>mono ht (ht.trans tx) tx))
end Basis
open scoped BigOperators
lemma cesaro_zero {F:Type} [RCLike F] {s:F} (hs: ‖s‖ ≤1) (ne:s≠1):
  Tendsto (fun k=>𝔼 n∈ Finset.range k,s^n) atTop (𝓝 0):=by
 rw [tendsto_zero_iff_norm_tendsto_zero]
 refine squeeze_zero (fun _=>norm_nonneg _) ?_
  (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a:=2/ ‖s-1‖))
 intro k
 rw [Finset.expect_eq_sum_div_card,Finset.card_range,geom_sum_eq ne,
  norm_div,norm_div,RCLike.norm_natCast]
 gcongr
 apply (norm_sub_le ..).trans
 rw [norm_pow,norm_one]
 nlinarith [pow_le_one₀ (norm_nonneg _) hs (n:=k)]
open Classical in
lemma cesaro {s:ℂ} (hs: ‖s‖ ≤1):
   Tendsto (fun k=>𝔼 n∈ Finset.range k,s^n) atTop (𝓝 (if s=1 then 1 else 0)):=by
 split
 · subst s
   refine tendsto_const_nhds.congr' ?_
   filter_upwards [eventually_gt_atTop 0] with k hk
   simp [Finset.expect_eq_sum_div_card,hk.ne']
 · exact cesaro_zero hs ‹_›
lemma norm_mean_le {s:Finset I} {f:I→ℂ} {b:ℝ} (ne:s.Nonempty)
  (h: ∀i∈ s, ‖f i‖ ≤b): ‖𝔼 i∈ s,f i‖ ≤b:=by
 rw [Finset.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
  div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr ne),mul_comm,←nsmul_eq_mul]
 exact (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ h)
open Classical in
def extracted (c z:I→ℂ) (t:ℝ) (s:ℂ):=
 ∑' i,if z i= s then c i*pulse (z i) t else 0
variable {r:ℝ}
lemma Basis.extract (h:Basis c z r) {q:ℂ} (hq: ‖q‖ =1) {t:ℝ} (ht:0< t):
   Tendsto (fun k=>𝔼 n∈ Finset.range k,q^n*echo c z r n t)
    atTop (𝓝 (extracted c z t (q*r))):=by
 classical
 let twist (k:ℕ) (i:I):=𝔼 n∈ Finset.range k,q^n*sample c z r n i t
 have sum (k):HasSum (twist k) (𝔼 n∈ Finset.range k,q^n*echo c z r n t):=by
   unfold twist
   simp_rw [Finset.expect_eq_sum_div_card]
   exact (hasSum_sum (fun n _=>(h.series n ht).mul_left (q^n))).div_const _
 refine Tendsto.congr (fun k=>(sum k).tsum_eq) ?_
 apply tendsto_tsum_of_dominated_convergence h.summable
 · intro i
   have hs: ‖q*(r/z i)‖ ≤1:=by rw [norm_mul,hq,one_mul];exact h.disk i
   have l:=(cesaro hs).const_mul (c i*pulse (z i) t)
   have iff:q*(r/z i)=1↔z i=q*r:=by
    rw [←mul_div_assoc,div_eq_one_iff_eq (h.ne i),eq_comm]
   simp only [iff,mul_ite,mul_one,mul_zero] at l
   apply l.congr
   intro k
   rw [Finset.mul_expect]
   refine Finset.expect_congr rfl (fun n _=> ?_)
   rw [mul_pow,sample,mul_left_comm]
 · filter_upwards [eventually_gt_atTop 0] with k hk i
   refine norm_mean_le ⟨0,Finset.mem_range.mpr hk⟩ fun n _=> ?_
   rw [norm_mul,norm_pow,hq,one_pow,one_mul]
   exact h.cost n ht i
lemma Basis.law (h:Basis c z r) {T b M σ:ℝ} (hT:0<T) (hb:r<b)
  (base: ∀t≥T, ‖echo c z r 0 t‖ ≤ σ*(echo c z r 0 t).re+M*exp (-(t*b)))
  {q v:ℂ} (hq: ‖q‖ =1) (hv: ‖v‖ =1):
  (v*extracted c z T (q*r)).re≤ σ*(extracted c z T r).re:=by
 have tw:=(Complex.continuous_re.tendsto _).comp ((h.extract hq hT).const_mul v)
 have ord:=((Complex.continuous_re.tendsto _).comp (h.extract (q:=1) (norm_one) hT)).const_mul σ
 simp only [Function.comp_def,one_pow,one_mul] at tw ord
 have hp:=h.pos.trans hb
 have small:r/b<1:=(div_lt_one hp).mpr hb
 have bound: ‖r/b‖ ≤1:=by
  rw [Real.norm_eq_abs,abs_of_pos (div_pos h.pos hp)]
  exact small.le
 have slack:=(cesaro_zero bound small.ne).const_mul (M*exp (-(T*b)))
 have limit:=ord.add slack
 rw [mul_zero,add_zero] at limit
 apply le_of_tendsto_of_tendsto' tw limit
 intro k
 rw [Finset.mul_expect,Complex.re_expect,Complex.re_expect,
  Finset.mul_expect,Finset.mul_expect, ←Finset.expect_add_distrib]
 apply Finset.expect_le_expect
 intro n _
 rw [←sub_le_iff_le_add', ←Complex.re_ofReal_mul, ←Complex.sub_re,
  ←mul_assoc, ←sub_mul]
 refine h.iterate hT hp _ ?_ n T le_rfl
 intro t ht
 rw [sub_mul,Complex.sub_re,Complex.re_ofReal_mul,sub_le_iff_le_add']
 apply (Complex.re_le_norm _).trans
 rw [norm_mul,norm_mul,norm_pow,hv,hq,one_pow,one_mul,one_mul]
 exact base t ht
lemma extracted_ne (t:ℝ) (i:I) (hc:c i≠0)
   (fin:Set.Finite {j | z j=z i}) (eq: ∀j,z j=z i→c j=c i):
   extracted c z t (z i)≠0:=by
 classical
 rw [extracted,tsum_eq_sum (s:=fin.toFinset)]
 · rw [Finset.sum_congr rfl (g:=fun _=>c i*pulse (z i) t) (by
    intro j hj
    have e:z j=z i:=fin.mem_toFinset.mp hj
    rw [ite_eq_left e,eq j e,e]),Finset.sum_const,nsmul_eq_mul]
   exact mul_ne_zero (by exact_mod_cast (Finset.card_pos.mpr
    ⟨i,fin.mem_toFinset.mpr rfl⟩).ne') (mul_ne_zero hc (Complex.exp_ne_zero _))
 · intro j hj
   exact ite_eq_right (fun e=>hj (fin.mem_toFinset.mpr e))
lemma Basis.impossible (h:Basis c z r) {T b M σ:ℝ} (hT:0<T) (hb:r<b)
  (base: ∀t≥T, ‖echo c z r 0 t‖ ≤ σ*(echo c z r 0 t).re+M*exp (-(t*b)))
  (absent:σ=0∨ ∀i,z i≠r)
  {i:I} (nearest: ‖z i‖ =r) (hc:c i≠0)
  (fin:Set.Finite {j | z j=z i}) (eq: ∀j,z j=z i→c j=c i):
  False:=by
 have zero:σ*(extracted c z T r).re=0:=by
  rcases absent with hz|no
  · rw [hz,zero_mul]
  · simp [extracted,no]
 have ne:=extracted_ne T i hc fin eq
 let a:=extracted c z T (z i)
 have pos:0< ‖a‖ :=norm_pos_iff.mpr ne
 have q: ‖z i/r‖ =1:=by
  rw [norm_div,nearest,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.pos,div_self h.pos.ne']
 have v: ‖‖a‖ /a‖ =1:=by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_self pos.ne']
 have l:=h.law hT hb base q v
 rw [zero,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.pos.ne'),
  div_mul_cancel₀ _ ne,Complex.ofReal_re] at l
 exact pos.not_ge l
end PoleTest
end OAI.NumberTheory.RankCircuits.DES
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta DirSeries Tally
lemma exp_y (q:PP):exp q.y=(q.p.val:ℝ)^q.k:=by
 rw [PP.y,PNT.logp,exp_nat_mul,exp_log (by exact_mod_cast q.p.property.pos)]
variable (K:Type) [Field K] [NumberField K]
lemma ell_logs (A:Band):A.ell=log (u A)-log (v A):=by
 rw [Band.ell,u,v,log_inv,log_inv,log_div A.pos'.ne' A.pos.ne']
 ring
omit [NumberField K] in
lemma ramps_zero {x:ℝ} (hx:1/2≤x):ramps K x=0:=by
 rw [ramps]
 refine (tsum_congr (g:=fun _=>(0:ℝ)) ?_).trans tsum_zero
 · intro q
   have h:(2:ℝ)≤q.p.val:=by exact_mod_cast q.p.property.two_le
   have h' :=pow_le_pow_right₀ ((by (first | positivity | nlinarith)):1≤(q.p.val:ℝ)) (show 1≤q.k from q.k_pos)
   rw [exp_neg,exp_y]
   rw [pow_one] at h'
   have sm:((q.p.val:ℝ)^q.k)⁻¹≤x:=
    (by rw [one_div] at hx;exact ((inv_le_inv₀ (by positivity) (by norm_num)).mpr
     (h.trans h')).trans hx)
   rw [max_eq_right (sub_nonpos.mpr sm),mul_zero]
lemma mu_eq (A:Band):A.mu=u A-v A:=rfl
lemma arch_edge (A:Band):
  u A*arch 1 (v A/u A)= -2*A.edge:=by
 have hp:=up A
 rw [arch_one ⟨div_nonneg (vp A).le hp.le,(div_lt_one hp).mpr (vu A)⟩,
  show 1-v A/u A=A.mu/u A by rw [mu_eq,sub_div,div_self hp.ne'],
  log_div (vp A).ne' hp.ne',log_div A.mu_pos.ne' hp.ne']
 change _= -2*((u A*log (u A)-v A*log (v A)-A.mu*log A.mu)/2)
 rw [mul_add, ←mul_assoc,mul_div_cancel₀ _ hp.ne',
  ←mul_assoc (u A),mul_div_cancel₀ _ hp.ne',mu_eq]
 ring
lemma diagonal [IsGalois ℚ K] [IsTotallyComplex K] (A:Band) (hr:A.b≤2*A.a):
  kernel K A A 0 0=2*d K*A.target K:=by
 have half:1/2≤v A/u A:=by
  rw [v,u,inv_div_inv]
  rw [le_div_iff₀ A.pos'];linarith only [hr]
 rw [kernel,zero_div,exp_zero,one_mul,one_mul,shift_zero,
  corners,glass_self K (up A),glass_self K (vp A),glass_symm K (v A) (u A),
  glass_explicit K (vp A) (vu A).le,ramps_zero K half,
  offsetTerm,C,k_complex,Nat.cast_one,div_one,mul_assoc (_/2) (u A),arch_edge,
  ←mu_eq,Band.target,ell_logs,show wt K=(d K)⁻¹ from rfl]
 have dp:=d_pos K
 rw [mu_eq]
 field_simp
 <;>ring
def wedge (q:PP) (x y:ℝ):=max (exp (-q.y)*x-y) 0
private lemma imax {a b:ℝ} (ha:0<a) (hb:0<b):
   (max a b)⁻¹= min a⁻¹ b⁻¹:=by
 rcases le_total a b with h|h
 · rw [max_eq_right h,min_eq_right ((inv_le_inv₀ hb ha).mpr h)]
 · rw [max_eq_left h,min_eq_left ((inv_le_inv₀ ha hb).mpr h)]
private lemma imin {a b:ℝ} (ha:0<a) (hb:0<b):
   (min a b)⁻¹= max a⁻¹ b⁻¹:=by
 rcases le_total a b with h|h
 · rw [min_eq_left h,max_eq_left ((inv_le_inv₀ hb ha).mpr h)]
 · rw [min_eq_right h,max_eq_right ((inv_le_inv₀ ha hb).mpr h)]
lemma corners_wedge (q:PP) (A B:Band):
  corners A B (wedge q)= -A.overlapMu B (exp q.y):=by
 rw [Band.overlapMu,imax (mul_pos (exp_pos _) A.pos) B.pos,
  imin (mul_pos (exp_pos _) A.pos') B.pos',mul_inv,mul_inv,←exp_neg]
 change _= -max 0 (min (exp (-q.y)*u A) (u B)-max (exp (-q.y)*v A) (v B))
 have le:=mul_lt_mul_of_pos_left (vu A) (exp_pos (-q.y))
 have aux (a b c d:ℝ) (l:b<a) (r:d<c):
   max (a-c) 0-max (b-c) 0-max (a-d) 0+max (b-d) 0=
    -max 0 (min a c-max b d):=by
  simp only [min_def,max_def]
  grind
 exact aux _ _ _ _ le (vu B)
def wakes (S:Finset PP) (x y:ℝ):=
 ∑q∈ S,von K q*wedge q x y
omit [NumberField K] in
lemma corners_wakes (c:Cut) (A B:Band):
  corners A B (wakes K c.rect)= -stubs K c.ps c.js A B:=by
 simp only [corners,wakes,stubs,Cut.rect,Finset.sum_product]
 simp only [←Finset.sum_sub_distrib,←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
 refine Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun j _=> ?_
 have e:=corners_wedge (p,j) A B
 rw [exp_y] at e
 unfold corners at e
 linear_combination (von K (p,j))*e
variable {x y t:ℝ}
omit [NumberField K] in
lemma wakes_through (hx:0<x) (lo:exp (-t)≤y/x):
  wakes K (through t) x y=x*ramps K (y/x):=by
 rw [wakes,ramps_cut K _ _ lo]
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun q _=> ?_
 rw [mul_left_comm x,mul_max_of_nonneg _ _ hx.le,mul_zero,mul_sub,
  mul_div_cancel₀ _ hx.ne',wedge,mul_comm x]
omit [NumberField K] in
lemma wakes_rect (R:Finset PP) (hx:0<x) (lo:exp (-t)≤y/x):
  x*ramps K (y/x)=wakes K R x y+wakes K (through t \ R) x y:=by
 rw [←wakes_through K hx lo,wakes,wakes,wakes,
  ←Finset.sum_union disjoint_sdiff_self_right,Finset.union_sdiff_self_eq_union]
 apply Finset.sum_subset Finset.subset_union_right
 intro q _ hq
 rw [mem_through,not_le] at hq
 have le:=(le_div_iff₀ hx).mp ((exp_le_exp.mpr (neg_le_neg hq.le)).trans lo)
 rw [wedge,max_eq_right (sub_nonpos.mpr le),mul_zero]
def bill (S:Finset PP):= ∑q∈ S,von K q
omit [NumberField K] in
lemma wakes_sub (S:Finset PP) (x:ℝ) (hy:0<y):
  |wakes K S x y-wakes K S x 0| ≤bill K S*y:=by
 unfold wakes bill
 apply abs_le.mpr
 rw [←Finset.sum_sub_distrib,Finset.sum_mul,←Finset.sum_neg_distrib]
 constructor<;>refine Finset.sum_le_sum fun q _=> ?_<;>
  simp only [wedge,sub_zero,←mul_sub,←mul_neg]<;>
  apply mul_le_mul_of_nonneg_left _ (von_nonneg K q)<;> simp only [max_def]<;> split<;> split<;>linarith
variable (L:Type) [Field L] [NumberField L]
def clean (j:ℝ):Cut:=⟨(cut j).unram L,(cut j).js⟩
variable [IsGalois ℚ K]
lemma bill_clean:
  ∃C:ℝ,0≤C∧ ∀{j t:ℝ},0≤ t→t≤2*j→
   bill K (through t \ (clean L j).rect)≤C*t:=by
 obtain ⟨s,hs⟩:=out_finset (cofinite_unram L)
 refine ⟨s.card*d K,mul_nonneg (Nat.cast_nonneg _) (d_pos K).le,?_⟩
 intro j t ht le
 have map: ∀q∈ through t \ (clean L j).rect,q.p∈ s:=by
  intro q hq
  obtain ⟨q1,q2⟩:=Finset.mem_sdiff.mp hq
  obtain ⟨q3,q4⟩:=Finset.mem_product.mp (cut_yes ((mem_through.mp q1).trans le))
  exact of_not_not fun bad=>q2 (Finset.mem_product.mpr
   ⟨Finset.mem_filter.mpr ⟨q3,hs q.p bad⟩,q4⟩)
 rw [bill, ←Finset.sum_fiberwise_of_maps_to map,mul_assoc, ←nsmul_eq_mul]
 refine Finset.sum_le_card_nsmul _ _ _ fun p _=>von_sum_one K ht p _ (fun q h=> ?_)
 obtain ⟨hq,e⟩:=Finset.mem_filter.mp h
 exact ⟨e,mem_through.mp (Finset.mem_sdiff.mp hq).1⟩
def blemish (j t:ℝ) (x y:ℝ):=
 glass K x y-
  (x-y)*(log y-log x+offsetTerm K)-
  d K/2*x*arch (k K) 0-
  wakes K (clean L j).rect x y-
  wakes K (through t \ (clean L j).rect) x 0
omit [IsGalois ℚ K] in
lemma corners_blemish (A B:Band) (j t:ℝ):
  corners A B (blemish K L j t)=
   corners A B (glass K)-(pole A B-stubs K ((cut j).unram L) (cut j).js A B):=by
 have h:corners A B (wakes K (clean L j).rect)= -stubs K ((cut j).unram L) (cut j).js A B:=
  corners_wakes K (clean L j) A B
 rw [pole,mu_eq,mu_eq,ell_logs,ell_logs]
 unfold corners at h ⊢
 unfold blemish
 linear_combination-h
omit [IsGalois ℚ K] in
lemma arch_cost:
  ∃C:ℝ,0<C∧ ∀{t x y:ℝ},0<y→y≤x→exp (-t)≤y/x→
   |x*(arch (k K) (y/x)-arch (k K) 0)| ≤C*y*(1+t):=by
 obtain ⟨C,hc,h⟩:=arch_small (k:=k K) (by rcases k_cases K with e|e<;>omega)
 refine ⟨C,hc,?_⟩
 intro t x y hy le lo
 have hx:=hy.trans_le le
 have hp:=div_pos hy hx
 have h1:=(div_le_one hx).mpr le
 have lg: |log (y/x)| ≤ t:=by
  rw [abs_of_nonpos (log_nonpos hp.le h1)]
  linarith only [(le_log_iff_exp_le hp).mpr lo]
 rw [abs_mul,abs_of_pos hx]
 apply (mul_le_mul_of_nonneg_left (h _ ⟨hp.le,h1⟩) hx.le).trans
 rw [←mul_assoc,mul_left_comm x,mul_div_cancel₀ _ hx.ne']
 exact mul_le_mul_of_nonneg_left (add_le_add le_rfl lg) (mul_pos hc hy).le
lemma blemish_cost:
  ∃C:ℝ,0<C∧ ∀{j t x y:ℝ},0≤ t→t≤2*j→
   0<y→y≤x→exp (-t)≤y/x→
   |blemish K L j t x y| ≤C*y*(1+t):=by
 obtain ⟨A,ha,a⟩:=arch_cost K
 obtain ⟨B,hb,b⟩:=bill_clean K L
 have dpos:=d_pos K
 refine ⟨d K/2*A+B,by (first | positivity | nlinarith), ?_⟩
 intro j t x y ht tj hy le lo
 set S:=through t \ (clean L j).rect
 have hbill:bill K S≤B*t:=b ht tj
 rw [blemish,glass_explicit K hy le,wakes_rect K (clean L j).rect (hy.trans_le le) lo]
 have h₁:=mul_le_mul_of_nonneg_left (a hy le lo) (div_pos dpos (by norm_num:(0:ℝ)<2)).le
 have h₂:=(wakes_sub K S x hy).trans (mul_le_mul_of_nonneg_right hbill hy.le)
 have eq: |d K/2*(x*(arch (k K) (y/x)-arch (k K) 0))| =
   d K/2* |x*(arch (k K) (y/x)-arch (k K) 0)| :=by
  rw [abs_mul,abs_of_pos (div_pos dpos (by norm_num:(0:ℝ)<2))]
 rw [←eq] at h₁
 apply abs_le.mpr
 constructor<;>linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
  (abs_le.mp h₂).1,(abs_le.mp h₂).2,mul_nonneg hb hy.le]
def traceDue (A B:Band) (i j:ℝ):=
 exp (i/2)*exp (j/2)*
  (pole (shift A i) (shift B j)-
   stubs K ((cut j).unram L) (cut j).js (shift A i) (shift B j))
lemma trace_cost (D:ℝ) (hd:10≤D):
  ∃C:ℝ,0<C∧ ∀{A B:Band} {i j:ℝ},Shelf D A→Shelf D B→
    0≤ i→2*D^2≤j-i→
    |kernel K A B i j-traceDue K L A B i j| ≤
      C*(exp (-(j-i)/2)*(1+2*(j-i))):=by
 obtain ⟨C,hc,h⟩:=blemish_cost K L
 refine ⟨4*C*D,by (first | positivity | nlinarith),?_⟩
 intro A B i j a b hi gap
 let X:=shift A i
 let Y:=shift B j
 let t:=2*(j-i)
 obtain ⟨xy,lo⟩:=a.far b gap
 have lx:u Y<v X:=(inv_lt_inv₀ Y.pos X.pos').mpr xy
 have elo:exp (-t)≤v Y/u X:=by
  rw [v,u,inv_div_inv]
  simpa [t] using lo
 have hY:u Y≤exp (-j)*D:=by
  rw [u_shift];exact mul_le_mul_of_nonneg_left b.u_le (exp_pos _).le
 have ht:0≤ t:=by unfold t;nlinarith only [gap,sq_nonneg D]
 let r:=C*(exp (-j)*D)*(1+t)
 let f:=blemish K L j t
 have cost (x y) (xh:x∈ Set.Icc (v X) (u X)) (yh:y∈ Set.Icc (v Y) (u Y)):
    |f x y| ≤r:=by
  have hx:=(vp X).trans_le xh.1
  have hy:=(vp Y).trans_le yh.1
  refine (h ht (by unfold t;linarith only [hi]) hy ((yh.2.trans lx.le).trans xh.1) (elo.trans ?_)).trans ?_
  · gcongr
    · exact yh.1
    · exact xh.2
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (yh.2.trans hY) hc.le) (by positivity)
 have all: |corners X Y f| ≤4*r:=by
  have x1:=Set.left_mem_Icc.mpr (vu X).le
  have x2:=Set.right_mem_Icc.mpr (vu X).le
  have y1:=Set.left_mem_Icc.mpr (vu Y).le
  have y2:=Set.right_mem_Icc.mpr (vu Y).le
  unfold corners
  have a₁:=abs_le.mp (cost _ _ x1 y1)
  have a₂:=abs_le.mp (cost _ _ x1 y2)
  have a₃:=abs_le.mp (cost _ _ x2 y1)
  have a₄:=abs_le.mp (cost _ _ x2 y2)
  exact abs_le.mpr ⟨by linarith only [a₁,a₂,a₃,a₄],by linarith only [a₁,a₂,a₃,a₄]⟩
 rw [kernel,traceDue, ←mul_sub, ←corners_blemish K L X Y j t]
 have pp:=mul_pos (exp_pos (i/2)) (exp_pos (j/2))
 rw [abs_mul,abs_of_pos pp]
 apply (mul_le_mul_of_nonneg_left all pp.le).trans
 rw [show-(j-i)/2= i/2+j/2+ -j by (first | ring1 | nlinarith),exp_add,exp_add]
 unfold r t;exact le_of_eq (by ring)
lemma decays (C:ℝ):
  Tendsto (fun r=>C*(exp (-r/2)*(1+2*r))) atTop (nhds 0):=by
 have h:=((tendsto_exp_neg_atTop_nhds_zero.add
  ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 4)).const_mul C).comp
   (tendsto_id.atTop_div_const (by (first | positivity | nlinarith):(0:ℝ)<2))
 simp only [Function.comp_def,id_eq,pow_one,mul_zero,add_zero] at h
 apply h.congr
 intro r
 rw [neg_div]
 ring
lemma trace_small (D ε:ℝ) (hd:10≤D) (he:0< ε):
  ∃R:ℝ, ∀{A B:Band} {i j:ℝ},Shelf D A→Shelf D B→
   0≤ i→R≤j-i→
   |kernel K A B i j-traceDue K L A B i j| ≤ ε:=by
 obtain ⟨C,_,h⟩:=trace_cost K L D hd
 obtain ⟨R,hR⟩:=eventually_atTop.mp
  ((eventually_ge_atTop (2*D^2)).and ((decays C).eventually (ge_mem_nhds he)))
 exact ⟨R,fun a b hi g=>(h a b hi (hR _ g).1).trans (hR _ g).2⟩
end OAI.NumberTheory.RankCircuits.DES
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta Tally
private lemma log_error {a b:ℝ} (ha:1/2≤a) (hb:1/2≤b):
  log a-log b≤2* |a-b| :=by
 have A:0<a:=by linarith
 have B:0<b:=by linarith
 rw [←log_div A.ne' B.ne']
 apply (log_le_sub_one_of_pos (div_pos A B)).trans
 rw [sub_le_iff_le_add,div_le_iff₀ B]
 linarith only [le_abs_self (a-b),mul_le_mul_of_nonneg_left hb (abs_nonneg (a-b))]
lemma ph_error {a b j:ℝ} {z:ℂ} (hp:0<z.re) (hq:z.re<1)
  (hb:1≤b) (hj:2≤j) (h: |a-b| ≤exp (-3*j)):
  ‖ph a⁻¹ z-ph b⁻¹ z‖ ≤8*exp (-3*j/2)* √‖z‖ :=by
 have sm:=short_exp hj
 have ha:1/2≤a:=by linarith only [(abs_le.mp h).1,sm,hb]
 let t:=log b⁻¹
 let u:=log b-log a
 have ht:t≤0:=log_nonpos (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hb)
 have hb' :1/2≤b:=by linarith
 have hu: |u| ≤2*exp (-3*j):=by
  have e:=log_error hb' ha
  rw [abs_sub_comm b a] at e
  unfold u
  exact abs_le.mpr ⟨by linarith only [log_error ha hb',h],by linarith only [e,h]⟩
 have cl:min 1 (|u| * ‖z‖)≤2*exp (-3*j/2)* √‖z‖ :=by
  have e:exp (-3*j)=exp (-3*j/2)^2:=by rw [sq,←exp_add,add_halves]
  let v:=exp (-3*j/2)* √‖z‖
  rcases le_total v 1 with h|h
  · apply (min_le_right ..).trans
    apply (mul_le_mul_of_nonneg_right hu (norm_nonneg z)).trans
    have hv:v^2≤v:=by
     rw [sq];exact mul_le_of_le_one_left (by unfold v;positivity) h
    unfold v at hv
    rw [mul_pow,sq_sqrt (norm_nonneg _),←e] at hv
    linarith only [hv]
  · exact (min_le_left ..).trans (by dsimp [v] at h;linarith only [h])
 rw [ph,ph,show log a⁻¹= t+u by dsimp [t,u];rw [log_inv,log_inv];(first | ring1 | nlinarith),
  ←phase_eq,←phase_eq]
 apply (phase_sub z hp.le hq.le t u (by linarith only [hu,sm])).trans
 have ht' :=exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht hp.le)
 refine (mul_le_of_le_one_left (by positivity) ht').trans ?_
 linarith only [cl]
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
 {D i j:ℝ} {A B:Band}
lemma flash_error (hj:2≤j) (h:Close B j) (w:Spectrum K):
  ‖flash B (1-w.z)-flash refBand (1-w.z)‖ ≤16*exp (-3*j/2)* √w.h:=by
 have hh: ‖1-w.z‖ ≤w.h:=(norm_sub_le ..).trans (by rw [norm_one];exact le_rfl)
 have hs:=(reflect K w).strip
 rw [reflect_z] at hs
 rw [flash,flash,sub_sub_sub_comm]
 apply (norm_sub_le ..).trans
 apply (add_le_add (ph_error hs.1 hs.2 le_rfl hj h.1)
  (ph_error hs.1 hs.2 (by (first | positivity | nlinarith)) hj h.2)).trans
 linarith only [mul_le_mul_of_nonneg_left (sqrt_le_sqrt hh) (exp_pos (-3*j/2)).le]
lemma toll_error (s:Shelf D A) (hi:0≤ i) (hj:2≤j) (hr:i≤j∨RH K)
  (h:Close B j) (w:Spectrum K):
  ‖toll A B w.z*carrier w.z (j-i)-toll A refBand w.z*carrier w.z (j-i)‖ ≤
    (w.mass* √w.h)*(32*D*exp (-j)):=by
 rw [←sub_mul,toll,toll,←mul_sub,norm_mul,norm_mul,norm_mul,norm_coin,norm_carrier]
 have car:(j-i)*(w.z.re-1/2)≤j/2:=by
  rcases hr with r|r
  · linarith only [hi,mul_le_mul_of_nonneg_left w.strip.2.le (sub_nonneg.mpr r)]
  · rw [r w];(first | positivity | nlinarith)
 rw [show-j= -3*j/2+j/2 by (first | ring1 | nlinarith),exp_add]
 have:=w.mass_pos
 have hD:0<D:=by nlinarith [s.large]
 calc
  _≤w.mass*(2*D)*(16*exp (-3*j/2)* √w.h)*exp (j/2):=by
    gcongr
    · exact s.norm_flash w.strip.1 w.strip.2
    · exact flash_error K hj h w
  _=_:=by (first | ring1 | nlinarith)
lemma kernel_small (D ε:ℝ) (he:0< ε):
  ∃R:ℝ, ∀{A B:Band} {i j:ℝ},Shelf D A→0≤ i→R≤j→
   (i≤j∨RH K)→Close B j→
   |kernel K A B i j-kernel K A refBand i j| ≤ ε:=by
 let c:= ∑' w:Spectrum K,w.mass* √w.h
 have t:=(tendsto_exp_neg_atTop_nhds_zero.const_mul (32*D)).const_mul c
 rw [mul_zero,mul_zero] at t
 obtain ⟨R,hR⟩:=eventually_atTop.mp ((eventually_ge_atTop 2).and (t.eventually (ge_mem_nhds he)))
 refine ⟨R, ?_⟩
 intro A B i j s hi hj r h
 rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
 refine le_trans ?_ (hR _ hj).2
 exact ((kernel_sum K A B i j).sub (kernel_sum K A refBand i j)).norm_le_of_bounded
  ((summable_sqrt K).hasSum.mul_right _) (toll_error K s hi (hR _ hj).1 r h)
def exactBand (A:Band) (i:ℝ):=if i=0 then A else refBand
lemma Shelf.exactBand (s:Shelf D A) (i:ℝ):Shelf D (exactBand A i):=by
 unfold DES.exactBand
 split
 · exact s
 · exact shelf_ref s.large
def ping (A:Band) (i j:ℝ):=
 kernel K (exactBand A i) (exactBand A j) i j
lemma swap_to_ping (L:Type) [Field L] [NumberField L] (D ε:ℝ)
   (hd:10≤D) (he:0< ε):
   ∃R:ℝ, ∀{t b},Gaps R t→(t.card≤1∨RH K)→Shapes D t b→
    ∀{i j},(i,j)∈ pairs (insert 0 t)→
    |traceDue K L (b i) (b j) i j-ping K (b 0) i j| ≤ ε:=by
 obtain ⟨R,hR⟩:=trace_small K L D (ε/3) hd (by (first | positivity | nlinarith))
 obtain ⟨S,hS⟩:=kernel_small K D (ε/3) (by (first | positivity | nlinarith))
 refine ⟨max R S,?_⟩
 intro t b g r s i j pair
 obtain ⟨hi,hj,lt⟩:=mem_pairs.mp pair
 simp only at hi hj lt
 have jh:=g.next hi hj lt
 have h1:=hR (s.shelf i hi) (s.shelf j hj) (g.nn hi)
   ((le_max_left ..).trans (g.gap _ hi _ jh lt))
 have h2:=hS (s.shelf i hi) (g.nn hi) ((le_max_right ..).trans (g.le jh))
   (.inl lt.le) (s.close _ jh)
 unfold ping exactBand
 rw [ite_eq_right (g.pos _ jh).ne']
 split
 · subst i
   exact abs_le.mpr ⟨by linarith only [abs_le.mp h1,abs_le.mp h2,he],
    by linarith only [abs_le.mp h1,abs_le.mp h2,he]⟩
 rename_i ne
 have ih:=(Finset.mem_insert.mp hi).resolve_left ne
 have rh:=r.resolve_left fun c=>lt.ne (Finset.card_le_one.mp c i ih j jh)
 have h3:=hS (shelf_ref hd) (g.nn hj) ((le_max_right ..).trans (g.le ih))
   (.inr rh) (s.close _ ih)
 rw [kernel_symm K _ (b i),kernel_symm K refBand refBand] at h3
 exact abs_le.mpr ⟨by linarith only [abs_le.mp h1,abs_le.mp h2,abs_le.mp h3],
   by linarith only [abs_le.mp h1,abs_le.mp h2,abs_le.mp h3]⟩
local instance cabLaunchInst0605x1:(fun {t:Sort _} (_:t)=>t) (@ratGal):= @ratGal
def ideal (A:Band) (a:ℝ→ℝ) (i j:ℝ):=
 blend (a i*a j) (ping ℚ A i j) (ping K A i j)
omit [IsGalois ℚ K] in
lemma blend_trace (b:ℝ→Band) (a:ℝ→ℝ) (i j:ℝ):
  preScaled K b a i j=
   blend (a i*a j)
    (traceDue ℚ K (b i) (b j) i j) (traceDue K K (b i) (b j) i j):=by
 unfold preScaled shifted pre blend traceDue
 ring
variable {K}
variable {t:Finset ℝ}
private lemma charge_eta {m:ℝ→ℕ} {M η:ℝ} (hm:Stock M t m) (he:0< η)
   {r s:ℝ→ℝ→ℝ}
   (h: ∀{i j},(i,j)∈ pairs (insert 0 t)→ r i j-s i j≤ η/(1+M^2)):
   payPairs t (amp m) r≤ payPairs t (amp m) s+ η:=by
 have pc:=pairs_cost (insert 0 t) (amp m) (fun i _=>amp_nn m i)
 have hn:=Finset.sum_nonneg (s:=insert 0 t) (fun i _=>amp_nn m i)
 rw [←sub_le_iff_le_add']
 apply le_trans (b:=(∑p∈ pairs (insert 0 t),amp m p.1*amp m p.2)*(η/(1+M^2)))
 · unfold payPairs
   rw [←Finset.sum_sub_distrib,Finset.sum_mul]
   apply Finset.sum_le_sum
   rintro ⟨i,j⟩ hp
   rw [←mul_sub]
   exact mul_le_mul_of_nonneg_left (h hp) (mul_nonneg (amp_nn m i) (amp_nn m j))
 rw [←mul_div_assoc,div_le_iff₀ (by (first | positivity | nlinarith))]
 rw [mul_comm η]
 apply mul_le_mul_of_nonneg_right (pc.trans _) he.le
 exact (pow_le_pow_left₀ hn hm.limit 2).trans (le_add_of_nonneg_left zero_le_one)
def ReadyRH (K:Type) [Field K] [NumberField K] (t:Finset ℝ):=
 t.card≤1∨(RH ℚ∧RH K)
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
def Tested (P:Setup F S) (ι:K →+* F) (D C η:ℝ) (t:Finset ℝ)
  (m:ℕ) (f:ℝ→ℝ) (w:ℝ):=
 ∀A,Shelf D A→
  ∀z:Batch P K,z.Cube w→z.Tagged ι A m→
  ∀a,(∀i∈ insert 0 t,Hue K (a i))→
   0≤d K*z.excess A m+C*dev w z*energyFee t f+
    payPairs t f (ideal K A a)+ η
variable [Laws P] [Rebates P] [Harvest P] [Spectrum.WAPI]
theorem ideal_master {ι:K →+* F} (coarse:Coarse P ι)
  (D M η:ℝ) (hd:10≤D) (hm:0≤M) (he:0< η):
  ∃C L:ℝ,0≤C∧1≤L∧
  ∀{t m},Gaps L t→ReadyRH K t→Stock M t m→
   ∀ᶠ w in atTop,Tested P ι D C η t (m 0) (amp m) w:=by
 obtain ⟨C,L,hc,hl,H⟩:=master coarse D M hd hm
 let ε:=η/(1+M^2)/3
 have ep:0< ε:=by (first | positivity | nlinarith)
 obtain ⟨R,hR⟩:=swap_to_ping ℚ K D ε hd ep
 obtain ⟨T,hT⟩:=swap_to_ping K K D ε hd ep
 refine ⟨C,max L (max R T),hc,hl.trans (le_max_left ..),?_⟩
 intro t m g r s
 filter_upwards [H (g.mono (le_max_left ..)) s] with w h A shelf z cube tag a hue
 obtain ⟨b,rfl,sh,k⟩:=h A shelf z cube tag
 rw [add_assoc]
 refine (k a hue).trans (add_le_add le_rfl (charge_eta s he ?_))
 intro i j hp
 have h1:=hR (g.mono ((le_max_left R T).trans (le_max_right ..))) (Or.imp_right And.left r) sh hp
 have h2:=hT (g.mono ((le_max_right R T).trans (le_max_right ..))) (Or.imp_right And.right r) sh hp
 obtain ⟨hi,hj,_⟩:=mem_pairs.mp hp
 have ab: |a i*a j| ≤1:=by
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul (hue i hi).abs (hue j hj).abs
   (abs_nonneg _) zero_le_one
 rw [blend_trace,ideal]
 have ac: |1-a i*a j| ≤2:=by
  exact (abs_sub _ _).trans (by rw [abs_one];linarith)
 have b1:=mul_le_mul ac h1 (abs_nonneg _) (by norm_num:(0:ℝ)≤2)
 have b2:=mul_le_mul ab h2 (abs_nonneg _) zero_le_one
 rw [←abs_mul] at b1 b2
 unfold blend
 linarith only [(abs_le.mp b1).2,(abs_le.mp b2).2,show 3* ε= η/(1+M^2) from by unfold ε;ring]
end OAI.NumberTheory.RankCircuits.DES
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → gR
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pE, AlmostLE → pL, Much → pM
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA, asLegal → pK
open OAI.NumberTheory.RankCircuits.NSA.Legal renaming map → lM, app → lB
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lC, legal_ieval_const → lI, plot_fun → pF, legal_fun → lF, fixed → Hf
noncomputable section
namespace OAI.NumberTheory
namespace EllipticRank.Casting
open RankCircuits Square
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K][NumberField K] {S:Scene}
 {P:Setup K S}{α:Type}
structure Roller (P:Setup K S) (L J:Type) where
 I:Type
 [finite:Fintype I]
 [nonempty:Nonempty I]
 α:Type
 x:Desk P α
 rods:α→I→Letter K L J
 pads:α→I→(Gal(K/ℚ))→Rod K L
 inj: ∀a b,rods a=rods b→pads a=pads b→a=b
instance cabLaunchInst0418x1:(fun {t:Sort _} (_:t)=>t) (@Roller.finite):= @Roller.finite
instance cabLaunchInst0418x2:(fun {t:Sort _} (_:t)=>t) (@Roller.nonempty):= @Roller.nonempty
variable [Fintype J]
structure Roller.Ready (r:Roller P L J) (k:Kit K) (s:Stamp) (n:ℕ)
  (c g:ℝ) (u:J→ℝ) (v w:ℝ):Prop where
 tag (i σ j):r.x.Tagged (entry n s σ) (fun a=>r.pads a i σ j)
 pad (a i σ):Tin.Box (k.coord L) w (r.pads a i σ)
 bound (a i):Rect.bound k u v (r.rods a i)
 ent:((((finrank ℚ K:ℝ))*Nat.card L))*((∑j,u j)+v+(((finrank ℚ K:ℝ))*w-bill s n g ((finrank ℚ K:ℝ))))≤r.x.e/Nat.card r.I
 ht:r.x.ht/Nat.card r.I≤((((finrank ℚ K:ℝ))*Nat.card L))*dutyB k s n c g w
variable [Grading P] (k:Kit K) [Fintype L][Nonempty L]
variable [PrismAPI][IsGalois ℚ K]
lemma spin (s:Stamp) {n:ℕ} (hn:0< s.m n) {c:ℝ} (pack:Sharp.Packets P c)
   (u:J→ℝ) (v:ℝ) {w g:ℝ} (hw:10≤w) (hg:1≤g):
   ∃r:Roller P L J,r.Ready k s n c g u v w:=by
 classical
 choose a sw en ht using fun σ=>mono_paint pack k s hn hw hg σ
 obtain ⟨I,fJ,nJ,b,copy⟩:=align L a
 have sw' (σ):=(sw σ).copy (copy σ)
 obtain ⟨α,x,l,il,bl,el,hl⟩:=fresh (P:=P) (I:=I) (L:=L) k u
 obtain ⟨β,y,r,ir,br,er,hr⟩:=rod_block (P:=P) (I:=I) (L:=L) k v
 let z σ:=(b σ).desk
 let X:=x.pair y
 let Y:=Desk.pi z
 let wheel:Roller P L J:={
   I:=I
   α:=_
   x:=X.pair Y
   rods:=fun a i=>(l a.1.1 i,r a.1.2 i)
   pads:=fun a i σ j=>(b σ).signal (a.2 σ) (i,j)
   inj:=fun _ _ e h=>Prod.ext (Prod.ext
    (il (funext fun i=>congrArg Prod.fst (congrFun e i)))
    (ir (funext fun i=>congrArg Prod.snd (congrFun e i))))
    (funext fun σ=>(b σ).inj (funext fun ij=>
     congrFun (congrFun (congrFun h ij.1) σ) ij.2))
 }
 have tot (p:ℝ):((((finrank ℚ K:ℝ))*Nat.card L))*p= ∑_:(Gal(K/ℚ)),Nat.card L*p:=by
   rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card (α:=(Gal(K/ℚ))),
    IsGalois.card_aut_eq_finrank,nsmul_eq_mul,mul_assoc]
 refine ⟨wheel,⟨?_,(fun _ i σ j=>(sw' σ).mem _ (i,j.1) _),
   (fun _ _=>⟨bl _ _,br _ _⟩),?_,?_⟩⟩
 · intro i σ j
   let f a:=(b σ).signal a (i,j)
   let m:=hue P n s σ
   exact m.carry (m.carry ((sw' σ).tag (i,j)) ((Desk.carry_pi z σ).comp f))
    ((X.carry_snd Y).comp (fun y=>f (y σ)))
 · change _≤((x.pair y).pair (Desk.pi z)).e/Nat.card I
   rw [Desk.e_pair,Desk.e_pair,add_div,add_div,mul_add,mul_add]
   refine add_le_add (add_le_add el er) ?_
   rw [Desk.e_pi,Finset.sum_div,tot]
   refine Finset.sum_le_sum fun σ _=> ?_
   rw [batch_units L (b σ)]
   exact mul_le_mul_of_nonneg_left ((en σ).trans_eq (copy σ).e.symm) (by positivity)
 · have high:(X.pair Y).ht≤ ∑σ,(z σ).ht:=
    (X.ht_pair Y).trans ((add_le_of_nonpos_left
     ((x.ht_pair y).trans (add_nonpos hl hr))).trans (Desk.ht_pi z))
   change (X.pair Y).ht/Nat.card I≤_
   apply (div_le_div_of_nonneg_right high (by positivity)).trans
   rw [Finset.sum_div,tot]
   refine Finset.sum_le_sum fun σ _=> ?_
   rw [batch_units L (b σ)]
   exact mul_le_mul_of_nonneg_left ((copy σ).h.trans (ht σ)) (by positivity)
end Rect
end EllipticRank.Casting
namespace EllipticRank.Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth
open RankCircuits.HX
local instance {G:Scale}{I:NSA.Obj} [h:G.Small I]:(⊤ :Obs G).q.Small I:=topSmall
variable {r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
variable [h.B.Rolls] {q:Hot h.B}
namespace Film
def roll (U:Film h a) (X:r.G.R):Film h a:=
 ⟨fun j=>(U.still j).roll X,by exact fun I=>pF fun J r_1 x a_1=>pA (pA (pA (Sub.legal_roll J) (pA (pA (Hall.legal_room h J) (lC a J)) a_1)) (pA (pA (pA (legal_still_fn J) (lC a J)) (lC U J)) a_1)) (lC X J)⟩
def back (U:Film h a) (X:r.G.R):Film h a:=
 ⟨fun j=>(U.still j).back X,by exact fun I=>pF fun J r_1 x a_1=>pA (pA (pA (Sub.legal_back J) (pA (pA (Hall.legal_room h J) (lC a J)) a_1)) (pA (pA (pA (legal_still_fn J) (lC a J)) (lC U J)) a_1)) (lC X J)⟩
theorem legal_roll:Legal (fun a=>@roll r h a _):=by
 refine lF fun _ _ a=>pF fun _ d _ u=>pF fun _ t _ v=>pF fun _ e _ w=>?_
 have i:=((a.reindex d).reindex t).reindex e
 have s:=((legal_still_fn (h:=h)).map i).app ((u.reindex t).reindex e)
 exact ((Sub.legal_roll.map ((h.legal_room.map i).app w)).app (s.app w)).app (v.reindex e)
theorem legal_back:Legal (fun a=>@back r h a _):=by
 refine lF fun _ _ a=>pF fun _ d _ u=>pF fun _ t _ v=>pF fun _ e _ w=>?_
 have i:=((a.reindex d).reindex t).reindex e
 have s:=((legal_still_fn (h:=h)).map i).app ((u.reindex t).reindex e)
 exact ((Sub.legal_back.map ((h.legal_room.map i).app w)).app (s.app w)).app (v.reindex e)
theorem frame_roll (U:Film h a) (X j):
 (U.roll X).frame j=(U.frame j).roll X⊔h.d.get a j:=rfl
theorem frame_inf_back (U V:Film h a) (X j):
  (U⊓V.back X).frame j=(U.frame j).rollPre X (V.frame j):=
 Sub.zone_inf_back (U.still j) (V.still j) X
@[simp] theorem montage_roll (U:Film h a) (X):
 (U.roll X).montage=U.montage.roll X:=(Sub.roll_pi (V:=U.still) (t:=X) (h.legal_room.app (lC a)) U.legal_still).symm
@[simp] theorem montage_back (U:Film h a) (X):
 (U.back X).montage=U.montage.back X:=(Sub.back_pi (V:=U.still) (t:=X) (h.legal_room.app (lC a)) U.legal_still).symm
end Film
abbrev Hot.fire (q:Hot h.B) (t:Tune r.G r.L) [Sized h t]:=(Hot.spool q).low t
variable [Sized h t]
set_option synthInstance.maxSize 2048 in
def Hot.showFilm (q:Hot h.B) (t:Tune r.G r.L) [Sized h t] (U:Film h a):
  (q.fire t).Zone a:=
 (Hot.spool q).project t U (q.dubs t U)
theorem Hot.screen (q:Hot h.B) (t:Tune r.G r.L) [Sized h t] (U:Film h a):
 Screens U (q.showFilm t U):=(Hot.spool q).screens ..
theorem Hot.legal_showFilm:Legal (fun a=>q.showFilm (a:=a) t):=by
 unfold showFilm;exact fun I=>pF fun J r_1 x a=>pF fun J_1 r_2 x_1 a_1=>pA (pA (pA (Spool.legal_project J_1) (pA (pK a J_1) (pA (lI r_2 J_1) (plot_id J_1)))) a_1)
  (plot_proof fun i=>dubs q t (x_1 i))
def turn (u:(q.fire t).Zone a) (x:r.L.R):=
 q.showFilm t ((Screens.exists_rep u).choose.roll (t.climb x))
def returnTo (u:(q.fire t).Zone a) (x:r.L.R):=
 q.showFilm t ((Screens.exists_rep u).choose.back (t.climb x))
variable {o:Obs r.L}
abbrev run (p:(q.fire t).Pin o a) (x:r.L.R):(q.fire t).Pin o a:=
 El.roll p (t.climb x)
theorem mem_turn (p:(q.fire t).Pin o a) (u:(q.fire t).Zone a) (x):
  ((turn u x).contains (p))↔ ∃y:(q.fire t).Pin o a,u.contains y∧run y x=p:=by
 erw [turn,(q.screen t _).mem,Film.montage_roll,Sub.mem_roll]
 exact exists_congr fun y=>and_congr ((Screens.exists_rep u).choose_spec.mem y).symm Iff.rfl
theorem mem_return (p:(q.fire t).Pin o a) (u:(q.fire t).Zone a) (x):
  ((returnTo u x).contains (p))↔((u).contains (run p x)):=by
 erw [returnTo,(q.screen t _).mem,Film.montage_back,Sub.mem_back]
 exact ((Screens.exists_rep u).choose_spec.mem _).symm
variable [Steady h t]
variable {U:Film h a}{u:(q.fire t).Zone a}{X:r.G.R}{x:r.L.R}
theorem turns (e:Screens U u) (k:t.Fix X x):Screens (U.roll X) (turn u x):=by
 refine (Screens.of_mem (U:=U.roll (t.climb x)) (fun p=>?_)).change ?_
 · erw [mem_turn,Film.montage_roll,Sub.mem_roll]
   exact exists_congr fun y=>and_congr (e.mem y) Iff.rfl
 · rw [Film.Same,Film.montage_roll,Film.montage_roll]
   exact ⟨roll_near _ (t.climb_fix _) k,roll_near _ k (t.climb_fix _)⟩
theorem returns (e:Screens U u) (k:t.Fix X x):Screens (U.back X) (returnTo u x):=by
 refine (Screens.of_mem (U:=U.back (t.climb x)) (fun p=>?_)).change ?_
 · erw [mem_return,Film.montage_back,Sub.mem_back]
   exact e.mem _
 · rw [Film.Same,Film.montage_back,Film.montage_back]
   exact ⟨back_near _ (t.climb_fix _) k,back_near _ k (t.climb_fix _)⟩
theorem legal_turn:Legal (fun a=>turn (a:=a) (q:=q) (t:=t)):=by
 suffices p4h:∀ (I:Probe) (x:NSA.Obj.El ↑I→(Reel.sig r).Wire),Plot x→ ∀(x_1:(i:NSA.Obj.El ↑I)→(Hot.fire q t).Zone (x i)),Plot x_1→ ∀(x_2:NSA.Obj.El ↑I→Scale.R r.L),Plot x_2→Plot fun i=>turn (x_1 i) (x_2 i) from
  fun I=>pF fun J r_1 x a=>pF fun J_1 r_2 x_1 a_1=>pF fun J_2 r_3 x_2 a_2=>p4h J_2 (fun j=>x (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a r_2) r_3) (fun j=>x_1 (ieval r_3 j))
  (Plot.reindex a_1 r_3) x_2 a_2
 refine fun P A hA u hu x hx=>(?_:Plot fun i=>turn (u i) (x i))
 obtain ⟨_,_,e⟩:=Screens.legal.mp hu.asLegal
 obtain ⟨_,_,k⟩:=t.legal_lift_fix hx.asLegal
 exact plot_iff_legal.mpr (Screens.legal.mpr ⟨_,by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7;exact fun I=>pF fun J r_1 x a=>pA (pA (pA (Film.legal_roll J) (pA (pK hA J) a)) (pA (‹Legal p4_4› J) a)) (pA (‹Legal p4_6› J) a)),fun i=>turns (e i) (k i)⟩)
theorem legal_return:Legal (fun a=>returnTo (a:=a) (q:=q) (t:=t)):=by
 suffices p4h:∀ (I:Probe) (x:NSA.Obj.El ↑I→(Reel.sig r).Wire),Plot x→ ∀(x_1:(i:NSA.Obj.El ↑I)→(Hot.fire q t).Zone (x i)),Plot x_1→ ∀(x_2:NSA.Obj.El ↑I→Scale.R r.L),Plot x_2→Plot fun i=>returnTo (x_1 i)
  (x_2 i) from fun I=>pF fun J r_1 x a=>pF fun J_1 r_2 x_1 a_1=>pF fun J_2 r_3 x_2 a_2=>p4h J_2 (fun j=>x (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a r_2) r_3) (fun j=>x_1 (ieval r_3 j))
  (Plot.reindex a_1 r_3) x_2 a_2
 refine fun P A hA u hu x hx=>(?_:Plot fun i=>returnTo (u i) (x i))
 obtain ⟨_,_,e⟩:=Screens.legal.mp hu.asLegal
 obtain ⟨_,_,k⟩:=t.legal_lift_fix hx.asLegal
 exact plot_iff_legal.mpr (Screens.legal.mpr ⟨_,by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7;exact fun I=>pF fun J r_1 x a=>pA (pA (pA (Film.legal_back J) (pA (pK hA J) a)) (pA (‹Legal p4_4› J) a)) (pA (‹Legal p4_6› J) a)),fun i=>returns (e i) (k i)⟩)
instance:(q.fire t).Rolls where
 run:=run
 push:=turn
 pull u x v:=u⊓returnTo v x
 run_nonpos x _ l:=El.roll_nonpos x (t.climb_nonpos l)
 run_run x _ _ l k:=by
  unfold run;rw [t.climb_add]
  exact El.roll_roll x (t.climb_pos l) (t.climb_pos k)
 run_add _ _ _:=El.add_roll ..
 act_run f _ _:=(h.shift f).apply_roll ..
 run_mem p x u:=by
  obtain ⟨_,e⟩:=Screens.exists_rep u
  rw [e.mem,e.mem];exact Sub.roll_mem _ _
 mem_push p x u:=mem_turn p u x
 mem_pull p x u v:=by rw [Zone.mem_inf,mem_return]
 dim_pull x u v:=by
  obtain ⟨_,e⟩:=Screens.exists_rep u;obtain ⟨_,k⟩:=Screens.exists_rep v
  rw [eq_sub_iff_add_eq,add_comm,←eq_sub_iff_add_eq]
  apply ((turns e (t.climb_fix x)).leak k).eq (e.leak (returns k (t.climb_fix x)))
  rw [Film.montage_roll,Film.montage_back,Sub.leak_roll]
 legal_run o x:=lF fun _ _ a=>(El.legal_roll (s:=t.zoom o) (t.climb x)).map (h.legal_box.map a)
 legal_push:=legal_turn
 legal_pull:=by
  refine lF fun _ _ a=>pF fun _ s _ u=>pF fun _ d _ w=>pF fun _ e _ v=>?_
  have i:=((a.reindex s).reindex d).reindex e
  exact ((Zone.legal_inf.map i).app ((u.reindex d).reindex e)).app
   (((legal_return.map i).app v).app (w.reindex e))
end EllipticRank.Low
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open Param ScaleSeq
def turnY (x:(Hf ℝ)):=y₀.shear x
def turnD (r x y:(Hf ℝ)):=(turnY x).dsq r (turnY y)
section
omit [PlaceAPI]
theorem near_turn {x:(Hf ℝ)}{a:ℝ} (hx:HasSt x a):
  Near (turnY x) ((y 0).shear a):=
 HParam.shear_near (near_std _) hx
theorem ns_turn {x:(Hf ℝ)} (hx:(gR 2 (x) 1)):NS (turnY x):=
 ⟨_,near_turn (has_sts hx)⟩
set_option maxHeartbeats 940000 in
open NSA.Pin35 in
theorem turnD_bounds (r x y):
  2*(x-y)^2-4*|x-y|^3≤turnD r x y∧turnD r x y≤2*(x-y)^2:=by
 refine (ask (ad (ad (ad start r) x) y) _).use ?_
 rintro ⟨⟨⟨_,r⟩,x⟩,y⟩
 change 2*(x-y)^2-4*|x-y|^3≤dsq r ((Param.y 0).shear x) ((Param.y 0).shear y)∧
  dsq r ((Param.y 0).shear x) ((Param.y 0).shear y)≤2*(x-y)^2
 rw [dsq_comm,←dsq_shear _ _ _ (-y)]
 simpa [shear,sub_eq_add_neg,add_assoc] using (show _∧_ from shear_origin r (x-y))
end
namespace Cab
variable (F:Cab z)
set_option synthInstance.maxSize 2048 in
def dart (s) (x:(Hf ℝ)):=F.move s (x*hsqrt s.a) y₀
set_option synthInstance.maxSize 2048 in
theorem legal_dart:Legal F.dart:=by
 refine lF fun I s h=>pF fun J r x u=>?_
 have a:Plot (fun j=>hsqrt (s (r j)).a):=by
  apply Transfer.Prog.plot_read
  apply Transfer.Prog.plot_push
  · exact lC Transfer.Prog.empty J
  · exact Lift.plot_map Band.a (Lift.plot_map Stamp.toBand (h.reindex r))
 exact ((F.legal_move.map (h.reindex r)).app
  (Lift.plot_map₂ (fun a b:ℝ=>a*b) u a)).app (lC y₀ J)
set_option synthInstance.maxSize 2048 in
theorem dart_zero {s} (h:z.main.Live s):F.dart s 0=F.lamp s y₀:=by
 rw [dart,zero_mul,F.move_zero h]
set_option synthInstance.maxSize 2048 in
theorem dart_orbit (s x):F.dart s x=F.orbit s (turnY x):=by
 rw [turnY,orbit_shear,show y₀.θ=0 from Pin27.mapStd Param.θ (Param.y 0),zero_mul,add_zero]
 rfl
theorem dart_window (s t x):
  F.move t (x*hsqrt s.a) y₀=F.dart t (x*aperture s t):=by
 have v:hsqrt t.a≠0:=by
  intro h
  have l:=(trop_hsqrt t.a).2
  rw [h,zero_pow (by decide:2≠0),max_eq_left t.a_pos.le] at l
  exact t.a_pos.ne l
 rw [dart,mul_assoc,aperture,div_mul_cancel₀ _ v]
theorem dart_avg {s}{n:(Hf ℕ)} [Nonempty (HFin n)] (hs:s.Good gS) (hn:gS.Mod n) (x y):
  (pE (Camp.main.G.res gS.v) ((F.dart s x).nd (F.dart s y)^2) (ravg (fun i:HFin n=>
   (F.dart (s.sector i) (x*aperture s (s.sector i))).nd
    (F.dart (s.sector i) (y*aperture s (s.sector i)))^2))):=by
 simp_rw [←dart_window]
 exact (F.project_move (ns_std _) _).squared (F.project_move (ns_std _) _) hs hn
variable {F}{s:Slot}{x y:(Hf ℝ)}
private theorem PAS.speed_lean (r:F.PAS) (h:LeanBand s) (hx:(gR 2 (x) 1)) (hy:(gR 2 (y) 1)):
  (pL 2 (((F.dart s x).nd (F.dart s y)^2).val) (2*(x-y)^2)):=by
 have e:=r.upper h.1 h.2 (ns_turn hx) (ns_turn hy)
 rw [←dart_orbit,←dart_orbit] at e
 change (pL 2 (_) (z.main.G.res (hsqrt (turnD (std z.rankR) x y)))) at e
 rw [Scale.R.val_pow]
 let d:=((F.dart s x).nd (F.dart s y)).val
 let b:=hsqrt (turnD (std z.rankR) x y)
 have d₀:0≤d:=(F.dart s x).unitPt.d_nonneg _
 have k:=turnD_bounds (std z.rankR) x y
 have b₀:0≤b:=(trop_hsqrt _).1
 have b₁:b^2≤2*(x-y)^2:=by
  rw [show b^2=_ from (trop_hsqrt _).2]
  exact max_le k.2 (by positivity)
 have mb:gR 2 b 1:=by
  have u:gR 2 (x-y) 1:=by
    rw [sub_eq_add_neg]
    exact hx.add ((Grow.of_abs_le (le_of_eq (abs_neg y))).trans hy)
  have v:gR 2 (2*(x-y)^2) 1:=by
    have w:=u.pow 2
    rw [one_pow] at w
    simpa only [two_mul] using w.add w
  rcases le_total b 1 with l|l
  · exact Grow.of_abs_le (by rw [abs_of_nonneg b₀,abs_one];exact l)
  refine (Grow.of_abs_le ?_).trans v
  rw [abs_of_nonneg b₀,abs_of_nonneg (by positivity:0≤2*(x-y)^2)]
  exact (le_self_pow₀ l (by decide:2≠0)).trans b₁
 have e':AlmostLE 2 d b:=by
  have w:AlmostEq 2 b (z.main.G.res b).val:=by
    intro l
    exact Scale.res_approx (G:=z.main.G) mb.weaken (Grow.weaken l)
  exact AlmostLE.trans e w.symm.le
 have md:gR 2 d 1:=by
  have l:gR 2 (max (d-b) 0) 1:=Much.grow e'
  refine (Grow.of_abs_le ?_).trans (l.add mb)
  rw [abs_of_nonneg d₀]
  exact (sub_le_iff_le_add.mp (le_max_left _ _)).trans (le_abs_self _)
 apply AlmostLE.trans _ (AlmostLE.of_le b₁)
 rw [sq,sq]
 exact (e'.mul_right_nonneg d₀ md).trans (e'.mul_left_nonneg b₀ mb)
section
open NSA.Transfer NSA.Transfer.Prog NSA.Pin35
private lemma scope87 (s:Slot):Legal s.scopeBand:=by
 refine lF fun J w h=>?_
 unfold Slot.scopeBand
 apply plot_dite
 · exact legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y) (Lift.plot_map Band.b h)
    (Lift.plot_map₂ (fun x y:ℝ=>x*y) (lC (2:Hy ℝ) J) (Lift.plot_map Band.a h)))
 · apply pF
   intro V t p _
   unfold Slot.mk Slot.mkCore
   refine plot_read _ _ _ ?_
   apply plot_assumeProof
   exact plot_push _ _ (plot_push _ _ (lC Prog.empty V) (h.reindex t)) (lC s.t V)
 · exact pF fun K _ _ _=>lC s K
private lemma hv87 (n:Hy ℕ):Legal (fun i:HFin n=>(hval i:Hy ℝ)):=
 lF fun _ _ h=>Lift.plot_map (fun a:ℕ=>(a:ℝ)) (NSA.P743Read.indexLeg.map h)
private lemma sector87 (s:Slot) (n:Hy ℕ):Legal (fun i:HFin n=>s.sector i):=
 lF fun J _ h=>(scope87 s).map (Lift.plot_map₂ logBand
  (Lift.plot_map₂ (fun x y:ℝ=>x+y) (lC (hlog s.a) J)
   (Lift.plot_map₂ (fun x y:ℝ=>x*y) ((hv87 n).map h) (lC (s.threadWidth n) J)))
  (lC (s.threadWidth n) J))
end
set_option maxHeartbeats 1050000 in
theorem PAS.speed (r:F.PAS) (hs:s.Good gS) (hx:(gR 2 (x) 1)) (hy:(gR 2 (y) 1)):
  (pL 2 (((F.dart s x).nd (F.dart s y)^2).val) (2*(x-y)^2)):=by
 have ne:Nonempty (HFin (QN 100)):=by
  open NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog in
   obtain ⟨j,a,h⟩:=exists_rep_hy (QN 100)
   apply (tr_nonempty _ _ (rep_hfin h)).mpr
   filter_upwards [(plt (pz j) h).mp (QN_pos 100)] with i v
   exact ⟨⟨0,v⟩⟩
 have m:gS.Mod (QN 100):=Scale.Mod.mono (show (QS 100).Mod (Q 100) from (QS_cmp 100).2)
  (QS_strictMono.monotone (by decide:100≤1000000))
 let f (i:HFin (QN 100)):=
  (F.dart (s.sector i) (x*aperture s (s.sector i))).nd
   (F.dart (s.sector i) (y*aperture s (s.sector i)))^2
 have:Testable (HFin (QN 100)):=by
  rw [testable_iff_card,hcard_hFin,QN_cast]
  have v:gR (Q 100) (Q 100) 1:=⟨1,by rw [pow_one,abs_one,mul_one];exact le_max_right _ _⟩
  exact Grow.base_of_le (Much.abs_lt (v.trans_much (Q_below 100))).le
 have lf:Legal f:=by
  unfold f
  simp_rw [←dart_window]
  refine lF fun I _ h=>?_
  have k:=(sector87 s (QN 100)).map h
  have l:=F.legal_move.map k
  exact (Scale.legal_pow 2).map (((Flag.legal_nd.map (z.main.legal_X.map k)).app
   ((l.app (lC (x*hsqrt s.a) I)).app (lC y₀ I))).app
   ((l.app (lC (y*hsqrt s.a) I)).app (lC y₀ I)))
 obtain ⟨i,w⟩:=exists_high (p:=f) lf
 have k:(pL 2 ((F.dart s x).nd (F.dart s y)^2) (f i)):=
  (AlmostEq.le (weak (F.dart_avg hs m x y))).trans (AlmostLE.of_le w)
 apply AlmostLE.trans (y:=(f i).val) k
 have a:=aperture_bounds (s.sector_le i)
 have l:LeanBand (s.sector i):=by
  refine ⟨s.sector_good hs m i,?_⟩
  rw [s.sector_ell,QN_cast]
  intro g
  apply (Q_large 100).2
  have u:=g.mul (Grow.refl (Q 100))
  rw [one_mul,div_mul_cancel₀ _ (Q_pos 100).ne'] at u
  exact u.trans (Grow.of_abs_le (by rw [abs_of_pos s.ell_pos,abs_one];exact s.ell_lt.le))
 have v:gR 2 (aperture s (s.sector i)) 1:=Grow.of_abs_le
  (by rw [abs_of_nonneg a.1,abs_one];exact a.2.1)
 refine AlmostLE.trans (r.speed_lean l (by simpa only [one_mul] using hx.mul v)
  (by simpa only [one_mul] using hy.mul v)) ?_
 rw [←sub_mul,mul_pow]
 exact AlmostLE.of_le (mul_le_mul_of_nonneg_left
  (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ a.1 a.2.1)) (by norm_num))
end Cab
end RankCircuits.Assembly
namespace RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open HX HX.Obj
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{X:C.Obj}
structure Cost (A B:X.Flag) (q:ℝ):Prop where
 ui:A.unitPt.UI B.unitPt
 sq:HasSt (A.nd B^2) q
lemma back_zero (θ:ℝ):back θ 0=0:=by simp [back]
lemma flat_back {P:Type*} [Lattice P][Zero P][Velo.Kit P] {f:Phase→P}
  (h:Flat f) (θ:ℝ):
  Flat (fun x=>f (back θ x)):=by
 have a (x y):back θ (x+y)=back θ x+back θ y:=by ext<;> simp [back]<;>ring
 have m (q:ℝ) (x):back θ (q•x)=q•back θ x:=by ext<;> simp [back]<;>ring
 refine ⟨⟨by rw [back_zero,h.base],fun x y z=>by rw [a,a,h.move]⟩,?_⟩
 intro x t;dsimp only;rw [m];exact h.speed _ t
lemma grid_ready {P:Board G} (b:Body P X) (θ:ℝ) (Y:Phase→X.Flag)
  (horiz:∀ x y z,Cost (Y (x,z)) (Y (y,z)) ((x-y)^2*2))
  (vert:∀ x y z,Cost (Y (z,x)) (Y (z,y)) ((x-y)^2*2))
  (link:∀ k,pM 2 ((b.run k).nd (Y (back θ (P.dir k)))) 1):b.Ready:=by
 have o:=link P.o
 rw [P.dir_o,back_zero] at o
 have d:pM 2 ((Y 0).nd b.base) (1):=by rw [Flag.nd,Arena.Pt.d_comm];exact o
 have ui (v:Phase):(Y v).unitPt.UI b.focus.center:=
  (horiz v.1 0 v.2).ui.trans ((vert v.2 0 0).ui.trans (.of_tiny d))
 let f (v:Phase):=b.focus.proj (Y v).unitPt (ui v)
 have s (v):(f v).Seen (Y v).unitPt:=b.focus.seen_proj _
 have hor (x y z):D (f (x,z)) (f (y,z))=(x-y)^2*2:=
  ((s _).D (s _)).unique (horiz x y z).sq
 have g:Flat f:=by
  apply (Runs.flat (g:=fun x=>f (x,0)) (fun x y=>hor x y 0)
    ((s 0).unique (b.tangent_zero.of_tiny d))).grid (k:=2) (fun _=>rfl)
  · exact fun z x y=>((s _).D (s _)).unique (vert x y z).sq
  · exact fun x y=>⟨_,fun z=>(hor x y z).le⟩
 exact ⟨⟨_,flat_back g θ⟩,fun k=>(s _).of_tiny (link k)⟩
end RankCircuits.Por
namespace EllipticRank.Casting
open RankCircuits Square
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K][NumberField K] {S:Scene}
 {P:Setup K S}{α:Type}
variable [Fintype L][Fintype J] (a:Cols K L J) (d:𝓞 K) (k:Kit K)
variable {s:Stamp}{n:ℕ}{c g v top:ℝ}{u:J→ℝ}
namespace Roller
variable (r:Roller P L J)
def output (t:r.α) (i:r.I) (σ:(Gal(K/ℚ))):Rod K L:=
 r.pads t i σ-form a d σ (r.rods t i)
abbrev coords:=r.I×(Gal(K/ℚ))×L×Arch K
def value (t:r.α) (j:r.coords):ℤ:=
 k.coord L (r.output a d t j.1 j.2.1) j.2.2
lemma output_eq {t t'} (h:∀ j,r.value a d k t j=r.value a d k t' j):
  r.output a d t=r.output a d t':=
 funext fun _=>funext fun _=>(k.coord L).injective (funext fun j=>h (_,_,j))
lemma ent_inj:Function.Injective (fun t=>(r.rods t,r.output a d t)):=by
 intro t t' h
 obtain ⟨e,q⟩:=Prod.mk.inj h
 refine r.inj _ _ e (funext fun i=>funext fun σ=>?_)
 simpa [output,e] using congrFun (congrFun q i) σ
variable [IsGalois ℚ K]
omit [Fintype J] in
lemma card_coords:(Nat.card r.coords:ℝ)=Nat.card r.I*(((((finrank ℚ K:ℝ))*Nat.card L))*((finrank ℚ K:ℝ))):=by
 simp only [coords,Nat.card_prod,IsGalois.card_aut_eq_finrank]
 simp [Arch,Embeddings.card,mul_assoc]
end Roller
structure Loom (P:Setup K S) (k:Kit K) (s:Stamp) (n:ℕ) (c g:ℝ) (u:J→ℝ) (v top:ℝ)
  (a:Cols K L J) (d:𝓞 K) extends Roller P L J where
 room:Room a d u v top
 ample:g≤curtain k J top g
 ready:toRoller.Ready k s n c g u v (curtain k J top g)
variable {a d k}
namespace Loom
variable (r:Loom P k s n c g u v top a d)
abbrev z:=r.toRoller.output a d
abbrev coord:=r.toRoller.value a d k
lemma diameter (t t') (j:r.toRoller.coords):
  |(r.coord t j:ℝ)-(r.coord t' j:ℝ)| <exp (((curtain k J top g))+exp (-g)):=by
 rcases j with ⟨i,σ,p⟩
 have hz (t): |(k.coord L (form a d σ (r.rods t i)) p:ℝ)| ≤exp (((curtain k J top g))-g-4):=
  r.room.size (r.ready.bound t i) σ p
 have dp:=(r.ready.pad t i σ p).diam (r.ready.pad t' i σ p)
 simp only [coord,Roller.value,Roller.output,map_sub,Pi.sub_apply,Int.cast_sub]
 suffices exp ((curtain k J top g))+2*exp (((curtain k J top g))-g-4)≤exp (((curtain k J top g))+exp (-g)) by
  rw [abs_lt]
  constructor<;>linarith [abs_lt.mp dp,abs_le.mp (hz t),abs_le.mp (hz t')]
 rw [exp_add]
 apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
 rw [mul_add,mul_one,add_comm (exp ((curtain k J top g))),←exp_add]
 gcongr
 apply le_trans (mul_le_mul_of_nonneg_right (show 2≤exp 4 by linarith [add_one_le_exp 4])
  (exp_pos _).le)
 rw [←exp_add]
 apply exp_le_exp.mpr
 linarith
def supplement (m:ℕ) t j:=
 chunk m (((curtain k J top g))+exp (-g)) (r.coord t j)
lemma det {m} (hm:0< m) {t t'} (e:r.supplement m t=r.supplement m t')
  (h:∀ j,(r.coord t j:ZMod m)=r.coord t' j):r.z t=r.z t':=
 r.toRoller.output_eq a d k fun j=>
  chunk_sep hm (r.diameter t t' j) (congrFun e j) (h j)
variable [Grading P][IsGalois ℚ K]
lemma supply (m:ℕ) (h:g≤((curtain k J top g))-log m):
  r.x.H (r.supplement m)≤Nat.card r.I*(((((finrank ℚ K:ℝ))*Nat.card L))*((finrank ℚ K:ℝ)))*(((curtain k J top g))-log m+2*exp (-g)):=by
 rw [←r.toRoller.card_coords]
 exact chunk_cost _ _ h _
def gap:ℝ:=
 ((((finrank ℚ K:ℝ))*Nat.card L))*((finrank ℚ K:ℝ))*(((curtain k J top g))+2*exp (-g))-r.x.H r.z/Nat.card r.I
lemma gap_nonneg:0≤r.gap:=by
 rw [gap,sub_nonneg,div_le_iff₀' (Nat.cast_pos.mpr Nat.card_pos),←mul_assoc]
 apply (r.x.ctx.ent_mono (g:=r.supplement 1)
  (fun _ _ e=>r.det one_pos e (fun _=>Subsingleton.elim ..))).trans
 simpa using r.supply 1 (by simpa using r.ample)
variable [PrismAPI]
def readout:=r.x.reveal r.z
def load:Batch P k n s a d u v where
 I:=r.I
 α:=r.α
 x:=r.readout.k
 f:=r.rods
 tag i:=by
  intro σ j
  let m:=hue P n s σ
  have pad:=m.carry (show m.check _ _ from r.ready.tag i σ j)
   (r.readout.kernel.carry.comp (fun t=>r.pads t i σ j))
  have erased:=r.readout.kernel.vanish.comp (fun z=>z i σ j)
  have tag:=m.sub pad (m.vanish erased)
  change m.check r.readout.k (fun t=>form a d σ (r.rods t i) j)
  convert tag using 1
  funext t
  simp [z,Roller.output]
 bound i t:=r.ready.bound t i
lemma floor_gap:
  ((((finrank ℚ K:ℝ))*Nat.card L))*((∑j,u j)+v-bill s n g ((finrank ℚ K:ℝ))-((finrank ℚ K:ℝ))*(2*exp (-g)))+r.gap≤r.load.floor:=by
 have size:r.readout.k.e≤r.readout.k.H r.rods:=by
  rw [←r.readout.k.H_inj (r.toRoller.ent_inj a d)]
  apply (r.readout.k.ctx.ent_pair_le _ r.z).trans_eq
  change r.readout.k.H _+r.readout.k.H r.z=_
  rw [r.readout.kernel.trivial,add_zero]
 change _≤r.readout.k.H _/Nat.card r.I
 apply le_trans _ (div_le_div_of_nonneg_right size (by positivity))
 rw [r.readout.kernel.e,sub_div,gap]
 linarith only [r.ready.ent]
lemma floor_low:
  ((((finrank ℚ K:ℝ))*Nat.card L))*((∑j,u j)+v-bill s n g ((finrank ℚ K:ℝ))-((finrank ℚ K:ℝ))*(2*exp (-g)))≤r.load.floor:=
 (le_add_of_nonneg_right r.gap_nonneg).trans r.floor_gap
lemma rebate (q:Flow.Request P.flow):
  r.load.price+q.rebate r.x.ctx r.z/Nat.card r.I≤((((finrank ℚ K:ℝ))*Nat.card L))*dutyB k s n c g ((curtain k J top g)):=by
 apply le_trans _ r.ready.ht
 have l:=r.readout.kernel.ht q
 have p:=r.readout.kernel.nonneg
 rw [Load.price]
 change r.readout.k.ht/Nat.card r.I+_≤_
 rw [←add_div]
 exact div_le_div_of_nonneg_right (by linarith only [l,p]) (Nat.cast_nonneg _)
lemma price:r.load.price≤((((finrank ℚ K:ℝ))*Nat.card L))*dutyB k s n c g ((curtain k J top g)):=by
 let q:Flow.Request P.flow:=⟨∅,fun _=>0,fun _ _=>le_rfl⟩
 simpa [Flow.Request.rebate,q] using r.rebate q
end Loom
lemma spin_loom [PrismAPI][Grading P][IsGalois ℚ K][Nonempty L]
  (pack:Sharp.Packets P c) (hn:0< s.m n)
  (hg:1≤g) (hd:Room a d u v top):
  Nonempty (Loom P k s n c g u v top a d):=by
 have:=hd.nn
 have l:top+g+10≤curtain k J top g:=curtain_ge
 obtain ⟨r,ready⟩:=spin (L:=L) k s hn pack u v
  (show 10≤curtain k J top g by linarith) hg
 exact ⟨⟨r,hd,by linarith,ready⟩⟩
end Rect
end EllipticRank.Casting
namespace EllipticRank.Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth
open RankCircuits.HX
local instance {G:Scale}{I:NSA.Obj} [h:G.Small I]:(⊤ :Obs G).q.Small I:=topSmall
variable {r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
variable [h.B.Rolls] {q:Hot h.B}
variable [Sized h t]
theorem Hot.spins {I:NSA.Obj.{3}}{P:Probe} (g:I→P) (A:P→ r.sig.Wire)
   {X:P→ r.G.R}
   {U V:∀ i,Film h (A (g i))}
   (hU:q.spool.Stock U) (hV:q.spool.Stock V)
   (hg:IsInternal g) (hA:Legal A) (hX:Legal X):
   q.spool.Stock (fun i=>(U i).roll (X (g i)))∧
   q.spool.Stock (fun i=>U i⊓(V i).back (X (g i))):=by
 let B p:=core (A p)
 constructor<;>refine ⟨fun _=>trivial,?_⟩
 · intro K u hu j hj
   simp only [Film.frame_roll]
   exact q.reset <| (q.roll (a:=B) _ X (hg.comp hu) (by exact fun I=>pF fun J r_1 x a=>pA (legal_core J) (pA (hA J) ‹Plot x›)) hX
     (hU.rush u hu j hj) (hV.rush u hu j hj)).1.sup (ha:=by exact fun I=>pF fun J r_1 x a=>pA (legal_core J) (pA (hA J) ‹Plot x›)) _ B
     ((q.spool.wall hA).1 _ (hg.comp hu) j hj) (hg.comp hu)
 · intro K u hu j hj
   simp only [Film.frame_inf_back]
   exact (q.roll (a:=B) _ X (hg.comp hu) (by exact fun I=>pF fun J r_1 x a=>pA (legal_core J) (pA (hA J) ‹Plot x›)) hX
     (hU.rush u hu j hj) (hV.rush u hu j hj)).2
variable [Steady h t]
theorem Screens.roll {U:Film h a}{u:(q.fire t).Zone a} (e:Screens U u)
  {X x} (k:t.Fix X x):
  Screens (U.roll X) (u.roll x):=
 turns e k
theorem Screens.rollPre {U V:Film h a}{u v:(q.fire t).Zone a}
  (e:Screens U u) (k:Screens V v) {X x} (d:t.Fix X x):
  Screens (U⊓V.back X) (u.rollPre x v):=
 e.inf (returns k d)
theorem Hot.rplot_turn {I:NSA.Obj.{3}}{P:Probe} (g:I→P)
   {A:P→ r.sig.Wire} (x:P→ r.L.R)
   {u v:∀ i,(q.fire t).Zone (A (g i))}
   (hg:IsInternal g) (hA:Legal A) (hx:Legal x)
   (hu:(q.fire t).rplot u) (hv:(q.fire t).rplot v):
   (q.fire t).rplot (fun i=>(u i).roll (x (g i)))∧
   (q.fire t).rplot (fun i=>(u i).rollPre (x (g i)) (v i)):=
 let ⟨_,hX,k⟩:=t.legal_lift_fix hx
 let ⟨_,hU,e⟩:=Screens.rplot.mp hu
 let ⟨_,hV,w⟩:=Screens.rplot.mp hv
 let ⟨s,t⟩:=Hot.spins g A hU hV hg hA hX
 ⟨Screens.rplot.mpr ⟨_,s,fun i=>(e i).roll (k _)⟩,
  Screens.rplot.mpr ⟨_,t,fun i=>(e i).rollPre (w i) (k _)⟩⟩
end EllipticRank.Low
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open Param ScaleSeq NSA.Pin35
def bell (v u:(Hf ℝ)):=Transfer.Prog.read ((_:(_:PUnit.{1})× ℝ)× ℝ) (fun _=>ℝ)
 (fun r=>Normal.tail r.1.2 r.2) (Transfer.Prog.push _ (fun _=>ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun _=>ℝ) (fixed ℝ) Transfer.Prog.empty v) u)
 (fixed ℝ) (by
  obtain ⟨t,a,b,h,g⟩:=pair_rep_hy v u
  have m:=Transfer.Prog.models_push PUnit.{1} (fun _=>ℝ) (fixed ℝ) _ v _ a
   (@Transfer.Prog.models_empty t) h
  exact Transfer.Prog.fits _ _ _ _ _ _
   (Transfer.Prog.models_push _ (fun _=>ℝ) (fixed ℝ) _ u _ b m g)
   (@Transfer.tr_std t Type ℝ))
section
omit [PlaceAPI]
lemma bell_scale (v u:(Hf ℝ)) {t} (ht:0≤t):
  bell (t*v) (t*u)=t*bell v u:=by
 revert ht
 refine (ask (ad (ad (ad start t) v) u) _).use ?_
 rintro ⟨⟨⟨_,t⟩,v⟩,u⟩ p
 exact Normal.tail_scale _ _ p
lemma bell_st {v u:(Hf ℝ)}{v' u':ℝ} (h:HasSt v v') (k:HasSt u u'):
  HasSt (bell v u) (Normal.tail v' u'):=by
 have g: |bell v u-std (Normal.tail v' u')| ≤ |v-std v'| + |u-std u'| :=by
  exact (ask (ad (ad start v) u) _).use fun _=>Normal.tail_lip ..
 have m:pM 2 (v-std v') 1:=h
 have n:pM 2 (u-std u') 1:=k
 exact Grow.trans_much (Grow.of_abs_le (g.trans (le_abs_self _)))
  (Much.add (Grow.trans_much (Grow.of_abs_le (abs_abs _).le) m)
   (Grow.trans_much (Grow.of_abs_le (abs_abs _).le) n))
lemma tail_self_prob {G:Scale}{A:Arena G}{V:A.Obj} (m:V.mass=1)
  (X:V.Pt) (a:G.R):X.tail X a=max a 0:=by
 have e:X.shift a⊔X=X.shift (max a 0):=by
  rcases le_total 0 a with t|t
  · have k:=Arena.Pt.shift_mono (le_refl X) t
    rw [Arena.Pt.shift_zero] at k
    rw [sup_eq_left.mpr k,max_eq_left t]
  · have k:=Arena.Pt.shift_mono (le_refl X) t
    rw [Arena.Pt.shift_zero] at k
    rw [sup_eq_right.mpr k,max_eq_right t,Arena.Pt.shift_zero]
 apply (pow_left_inj₀ (X.tail_nonneg X a) (le_max_right a 0) (by decide:2≠0)).mp
 rw [Arena.Pt.tail,e,Arena.Pt.d_shift_sq,m,Arena.Pt.d_self,sub_self]
 ring
lemma tail_lip_prob {G:Scale}{A:Arena G}{V:A.Obj} (m:V.mass=1)
   (X Y:V.Pt) (a b:G.R): |X.tail Y a-X.tail Y b| ≤ |a-b| :=by
 have h:=X.tail_triangle X Y (a-b) b
 have k:=X.tail_triangle X Y (b-a) a
 rw [sub_add_cancel,tail_self_prob m] at h k
 apply abs_le.mpr
 constructor
 · have p:max (b-a) 0≤|a-b|:=by rw [abs_sub_comm];exact max_le (le_abs_self _) (abs_nonneg _)
   linarith only [p,k]
 · have p:max (a-b) 0≤|a-b|:=max_le (le_abs_self _) (abs_nonneg _)
   linarith only [p,h]
end
namespace Cab
variable {F:Cab z}{s:Slot}
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
lemma sky_mass (h:s.Good gS):
  (z.main.X s).unitView.mass=1:=
 HX.Obj.mass_volView _ _ (z.main.volumeUnit_X_eq_dim
  (Slot.good37 h (QS_strictMono.monotone (by decide:1000000≤200000000))))
lemma anti (F:Cab z) (h:s.Good gS) (a:ℝ):
  HasSt ((F.sky s (y 0)).tail (F.sky s diagTest) (Camp.main.G.ofReal a))
   (Normal.tail (Real.sqrt 2) a):=by
 have live:=z.main.live (Slot.later35 h.1 (show gS≤z.main.u from QS_strictMono.monotone (by decide:1000000≤200000000)))
 simp only [sky]
 rw [F.orbit_zero live (by rw [HParam.θ,hmap,Pin27.mapStd];exact std_zero),
  F.orbit_zero live (by rw [HParam.θ,hmap,Pin27.mapStd];exact std_zero)]
 unfold lamp ret
 rw [dome_y₀,show HParam.dome z.E (std diagTest)=std antiTest by
  rw [HParam.dome,HParam.panel,hmap,Pin27.mapStd]
  have g:=dome_y₀ z.E
  rw [HParam.dome,y₀,HParam.panel,hmap,Pin27.mapStd] at g
  have z0:Param.panel (Dot z.E) (y 0)=0:=std_inj.mp g
  have u:=congrArg Panel.c z0
  exact congrArg std (Panel.ext rfl rfl u)]
 exact (F.beacon h).anti a
set_option maxHeartbeats 1100000 in
theorem PAS.sky_chirp (r:F.PAS) (h:s.Good gS) (sh:Sheet z.rankR (F.sky s))
   (p:Param) (k a:ℝ):
   HasSt ((F.sky s p).tail (F.sky s (p.shear k)) (Camp.main.G.ofReal a))
    (Normal.tail (ρ z.rankR p (p.shear k)) a):=by
 have m:=sky_mass (z:=z) h
 by_cases hk:k=0
 · subst k
   rw [p.shear_zero,ρ_self,Normal.tail_zero,tail_self_prob m]
   exact (HasSt.ofReal _ _).max .zero
 obtain ⟨w,hw,e,t⟩:=sh.shear_law (r.slides h) (by rw [m];exact Grow.refl _) hk p
 have l:ρ z.rankR p (p.shear k)=w*Real.sqrt 2:=by
   rw [ρ,e,Real.sqrt_mul (by norm_num:(0:ℝ)≤2),Real.sqrt_sq hw.le,mul_comm]
 rw [l,←mul_div_cancel₀ a hw.ne',Normal.tail_scale _ _ hw.le]
 exact ((HasSt.ofReal Camp.main.G w).mul (F.anti h (a/w))).of_approx (t (a/w))
set_option maxHeartbeats 1100000 in
theorem PAS.dart_chirp (r:F.PAS) (h:LeanBand s) (sh:Sheet z.rankR (F.sky s))
   {x y u:(Hf ℝ)} (hx:(gR 2 (x) 1)) (hy:(gR 2 (y) 1)) (hu:(gR 2 (u) 1)):
   (pE 2 (((F.dart s x).ntail (F.dart s y) (Camp.main.G.res u)).val) (bell (hsqrt (turnD (std z.rankR) x y)) u)):=by
 let p:=(Param.y 0).shear (sts x)
 let q:=(Param.y 0).shear (sts y)
 have hp:Near (turnY x) p:=near_turn (has_sts hx)
 have hq:Near (turnY y) q:=near_turn (has_sts hy)
 have a:=r.sky_chirp h.1 sh p (sts y-sts x) (sts u)
 rw [show p.shear (sts y-sts x)=q by simp [p,q,shear,add_assoc]] at a
 have b:=bell_st (HParam.ρ_near (.of_std z.rankR) hp hq) (has_sts hu)
 apply AlmostEq.trans _ (AlmostEq.symm b)
 rw [dart_orbit,dart_orbit]
 apply HasSt.val.mpr
 apply AlmostEq.trans _ a
 have u':HasSt (Camp.main.G.res u) (sts u):=by
   apply HasSt.val.mpr
   refine (has_sts hu).of_approx (AlmostEq.symm ?_)
   exact fun g=>Scale.res_approx (B35.unif hu Camp.main.G) (Grow.weaken g)
 apply AlmostEq.trans (y:=(F.sky s p).tail (F.sky s q) (Camp.main.G.res u))
 · have e:=(F.orbit s (turnY x)).unitPt.abs_tail_sub (F.orbit s (turnY y)).unitPt
      (F.sky s p) (F.sky s q) (Camp.main.G.res u)
   exact Grow.trans_much (Grow.of_abs_le (e.trans (le_abs_self _))) (Much.add (r.near_sky h hp) (r.near_sky h hq))
 · exact Grow.trans_much (Grow.of_abs_le (tail_lip_prob (sky_mass h.1) (F.sky s p) (F.sky s q)
     (Camp.main.G.res u) (Camp.main.G.ofReal (sts u)))) u'
end Cab
end RankCircuits.Assembly
namespace EllipticRank.Casting
open RankCircuits Square
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K][NumberField K] {S:Scene}
 {P:Setup K S}{α:Type}
variable [Fintype L][Fintype J]
variable {s:Stamp}{n:ℕ}{c g v top:ℝ}{u:J→ℝ}{a:Cols K L J}{k:Kit K}
abbrev nilcol (K:Type) [Field K][NumberField K] (L:Type):
 Gal(K/ℚ)→Matrix L L K:=0
namespace Loom
variable (r:Loom P k s n c g u v top a 1)
def scratch (i:r.I) (t:r.α) (σ:(Gal(K/ℚ))):Rod K L:=
 r.z t i σ-columns a 1 σ (r.rods t i).1
lemma masked (i:r.I):
  Sale.Masked s.toBand (s.m n) (nilcol K L) r.x (r.scratch i):=by
 refine ⟨0,fun t=>(r.rods t i).2,fun σ j=>?_⟩
 have e t:r.scratch i t σ j+(r.rods t i).2 j-
   Track.act (nilcol K L σ) ((0:r.α→Rod K L) t) j=r.pads t i σ j:=by
  simp [scratch,z,Roller.output,form]
  abel
 simp_rw [e]
 exact r.ready.tag i σ j
lemma read_scratch {p:Nat.Primes}{m:ℕ}
  (blur:∀ j σ,Blurred (a j σ) (p.val^m)) (i:r.I):
  Sale.read k p m∘r.scratch i=Sale.read k p m∘(fun t=>r.z t i):=by
 funext t σ j
 change ((k.coord L (_-_) j:ℤ):ZMod (p.val^m))=_
 rw [map_sub,Pi.sub_apply,Int.cast_sub,blurred_coord blur,sub_zero]
 rfl
variable [Grading P][IsGalois ℚ K]
open RankCircuits.Flow (Test)
def refund (h:ℝ) (p:Nat.Primes) (j:FinEmb K p):=
 h*r.x.H r.z-r.x.ctx.Q (some ⟨p,j⟩) 0 (Test.exact h r.z)
lemma one_prime {p:Nat.Primes}{m:ℕ}{h save:ℝ}
  (sale:Sale.Discount P k s.toBand (s.m n) p (nilcol K L) h m save)
  (hh:0≤h) (fit:m*log p.val≤top)
  (blur:∀ j σ,Blurred (a j σ) (p.val^m)):
  save-h*r.gap≤ ∑j,wt K*r.refund h p j/Nat.card r.I:=by
 obtain ⟨ex,lower,cost⟩:=sale
 have steps (j:FinEmb K p):ex j-h*r.gap≤r.refund h p j/Nat.card r.I:=by
  have unitCost:=
   exact_sequence r.x _ hh r.z (r.supplement (p.val^m))
    (fun i=>Sale.read k p m∘fun t=>r.z t i)
    (fun _ _ e reads=>r.det (pow_pos p.prop.pos _) e (fun j=>
     congrFun (congrFun (reads j.1) j.2.1) j.2.2))
    (fun i=>by rw [←r.read_scratch blur i];exact cost j r.x _ (r.masked i))
  have rest:g≤((curtain k J top g))-log ((p.val^m:ℕ):ℝ):=by
   rw [Nat.cast_pow,log_pow]
   linarith [show top+g+10≤((curtain k J top g)) from curtain_ge]
  have cost':=unitCost.trans (add_le_add
   (mul_le_mul_of_nonneg_left (r.supply _ rest) hh) le_rfl)
  rw [Nat.cast_pow,log_pow,←Nat.card_eq_fintype_card (α:=L)] at cost'
  have ci:(0:ℝ)<Nat.card r.I:=Nat.cast_pos.mpr Nat.card_pos
  rw [gap,refund,le_div_iff₀' ci,mul_sub h,mul_sub,mul_sub,
   mul_left_comm _ h (_/_),mul_div_cancel₀ _ ci.ne']
  linarith only [cost']
 have e (x:ℝ):x= ∑_:FinEmb K p,wt K*x:=by
  simp [wt,FinEmb,Embeddings.card,Module.finrank_pos.ne']
 apply (sub_le_sub_right lower (h*r.gap)).trans
 rw [e (h*r.gap),←Finset.sum_sub_distrib]
 refine Finset.sum_le_sum fun j _=>?_
 rw [←mul_sub,mul_div_assoc]
 exact mul_le_mul_of_nonneg_left (steps j) (by unfold wt;positivity)
variable [PrismAPI]
lemma remit {primes:Finset Nat.Primes}{save:Nat.Primes→ℝ}{h:ℝ} (hh:0≤h)
  (sale:∀ p∈ primes,∃m,
   Sale.Discount P k s.toBand (s.m n) p (nilcol K L) h m (save p)∧m*log p.val≤top∧
   (∀j σ,Blurred (a j σ) (p.val^m))):
  r.load.price+(∑p∈ primes,save p)≤((((finrank ℚ K:ℝ))*Nat.card L))*dutyB k s n c g ((curtain k J top g))+primes.card*(h*r.gap):=by
 let q:Flow.Request P.flow:=⟨primes.sigma (fun p=>(Finset.univ:Finset (FinEmb K p))),
  fun _=>h,fun _ _=>hh⟩
 rw [←sub_le_iff_le_add,add_sub_assoc]
 refine le_trans (add_le_add le_rfl ?_) (r.rebate q)
 simp only [Flow.Request.rebate,q,Finset.sum_sigma,Finset.sum_div]
 rw [show primes.card*(h*r.gap)= ∑_∈ primes,h*r.gap by simp,←Finset.sum_sub_distrib]
 apply Finset.sum_le_sum
 intro p hp
 obtain ⟨m,h1,h2,blur⟩:=sale p hp
 exact r.one_prime h1 hh h2 blur
end Loom
end Rect
end EllipticRank.Casting
namespace EllipticRank.Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth
open RankCircuits.HX
open Obj Cable
structure Booth where
 G:Scale
 L:Scale
 le:L≤G
 K:Sig G
 P:NSA.Obj.{0}
 labels:HFinset P
 [high:G.Light labels]
 [light:L.Light labels]
 D:G.R
 d:L.R
 approx:(pE (L.v) (D.val) (d.val))
 Q:QGauge G P labels D K
 pair:Pairing Q.C Q.H Q.red Q.ht
 tape:Q.C.Obj
 floor:Q.ht tape.den=0
 discount:L.Mod Q.δ.val
 shoot:Shoot (r:=⟨G,L,le,K,Q.C,tape⟩) pair.cold
namespace Booth
instance (b:Booth):b.G.Light b.labels:=b.high
instance (b:Booth):b.L.Light b.labels:=b.light
variable (b:Booth)
abbrev reel:Reel:=⟨b.G,b.L,b.le,b.K,b.Q.C,b.tape⟩
abbrev s:Shoot (r:=b.reel) b.pair.cold:=b.shoot
abbrev W:=b.reel.sig.Wire
abbrev J:=b.s.J
abbrev t:=b.s.meter
abbrev cold:=b.s.hall
abbrev C:=b.s.ice
theorem money:b.t.Fix b.D b.d:=b.approx
abbrev I:=ISub (HFinset.pred b.labels)
set_option synthInstance.maxSize 2048 in
scoped instance (priority:=low) big {T:NSA.Obj} [h:b.L.Small T]:b.G.Small T:=
 h.mono b.le
instance:b.L.Small b.I:=Scale.light_small _ _
instance:b.G.Small b.J:=b.s.small
section
private theorem oldTC {r:Reel}{q:Cold r.C} (s:Shoot q):
   Sized s.hall s.meter∧s.spool.Ready s.meter∧s.ice.FullStock:=
 ⟨inferInstance,inferInstance,inferInstance⟩
end
set_option synthInstance.maxSize 2048 in
instance:Sized b.cold b.t:=(oldTC b.s).1
set_option synthInstance.maxSize 2048 in
instance:b.s.spool.Ready b.t:=(oldTC b.s).2.1
set_option synthInstance.maxSize 2048 in
instance:b.C.FullStock:=(oldTC b.s).2.2
abbrev Kicks:=(NSA.ProdObj (b.I) (b.J))
def label (k:b.Kicks):b.P:=ival (ifst k)
theorem legal_label:Legal b.label:=by unfold label;exact fun I=>pF fun J r x a=>Transfer.Prog.plot_read ((ρ:(ρ:(_:PUnit.{1})×Type)×(ρ.2→Prop))×Subtype ρ.2) (fun ρ=>ρ.1.1.2) (fun ρ=>↑ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Type)×(ρ.2→Prop)) (fun ρ=>Subtype ρ.2) (lC (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>ρ.2→Prop) (IPred b.P)
 (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty b.P) (HFinset.pred b.labels)) J) (Transfer.Prog.plot_read ((ρ:(_:(_:PUnit.{1})×Type)×Type)× ρ.1.2× ρ.2) (fun ρ=>ρ.1.1.2) (fun ρ=>
 ρ.2.1) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2× ρ.2) (lC (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type)
 (GermKit.U.standard Type) Transfer.Prog.empty (ISub (HFinset.pred b.labels))) (Booth.J b)) J) ‹Plot x›)))
theorem active (k):b.label k∈b.labels:=HFinset.mem_pred.mp (ival_mem _)
abbrev oven (p:b.P) (X:b.Q.C.Obj):b.Q.H.Obj:=
 ⟨X.wire,b.Q.red p X.num,b.Q.red p X.den,b.Q.red_mono p X.le⟩
theorem legal_oven:Legal b.oven:=by unfold oven;exact fun I=>pF fun J _ x u=>pF fun J_1 r x_1 v=>pA (pA (pA (pA (Obj.legal_mk J_1) (pA (legal_wire J_1) v)) (pA (pA (pA (b.Q.legal_red J_1) (pA (pK u J_1) (pA (lI r J_1) (plot_id J_1)))) (pA (legal_wire J_1) v)) (pA (legal_num J_1) v))) (pA (pA (pA (b.Q.legal_red J_1) (pA (pK u J_1) (pA (lI r J_1) (plot_id J_1)))) (pA (legal_wire J_1) v)) (pA (legal_den J_1) v))) (plot_proof fun (i:NSA.Obj.El ↑J_1)=>(fun (b:Booth) (p:NSA.Obj.El b.P) (X:HX.Obj b.Q.C)=>QBar.red_mono b.Q.toQBar p X.le) b (x (ieval r i)) (x_1 i))
abbrev redWall (w:Wall b.reel b.Q.C b.J):Wall b.reel b.Q.H b.Kicks where
 get a k:=b.Q.red (b.label k) (w.get a (isnd k))
 legal_get:=by exact fun I=>pF fun J r x a=>pF fun J_1 r x_1 a=>pA (pA (pA (b.Q.legal_red J_1) (pA (legal_label b J_1) ‹Plot x_1›)) (pA (legal_core J_1) (pA (pK ‹Plot x› J_1) (pA (lI r J_1) (plot_id J_1))))) (pA (pA (w.legal_get J_1) (pA (pK ‹Plot x› J_1) (pA (lI r J_1) (plot_id J_1))))
  (Transfer.Prog.plot_read ((ρ:(_:(_:PUnit.{1})×Type)×Type)× ρ.1.2× ρ.2) (fun ρ=>ρ.1.2) (fun ρ=>ρ.2.2) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2× ρ.2) (lC (Transfer.Prog.push
  ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Booth.I b)) (Booth.J b)) J_1) ‹Plot x_1›)))
 image f k:=b.Q.red_carries _ _ _ _ (w.image f (isnd k))
 prod a z k:=by rw [w.prod];exact b.Q.red_prod ..
 pi k hA:=by rw [w.pi _ hA];exact b.Q.red_pi (hW:=by exact fun I=>pF fun J r x a=>pA (legal_core J) (pA (hA J) ‹Plot x›)) (hU:=by exact fun I=>pF fun J r x a=>pA (pA (w.legal_get J) (pA (hA J) ‹Plot x›)) (lC (isnd k) J)) ..
abbrev hot:Hall b.reel where
 B:=b.Q.H
 J:=b.Kicks
 n:=b.redWall b.cold.n
 d:=b.redWall b.cold.d
 le a k:=(b.oven (b.label k) (bay a)).le
theorem oven_free {p} (hp:p∈b.labels) (X:b.Q.C.Obj):
  (b.oven p X).Free b.D X.dim:=
 let o:=b.oven p X
 let V:o.num.obj.Sub:=⟨_,bot_le,o.le⟩
 have d:V.obj.Free b.D X.den.dim:=b.Q.free_red hp _
 (Sub.free_obj.mp d).quo (b.Q.free_red hp _)
def mass (a:b.W):=b.G.res (hcard b.I)*(b.cold.box a).dim
theorem free (a:b.W):(b.hot.box a).Free b.D (b.mass a):=by
 have plan (k:b.hot.J):(b.hot.room a k).Free b.D (bay a).dim:=
  b.oven_free (b.active k) (bay a)
 have u:=Obj.free_pi (ha:=by exact fun I=>pA (Hall.legal_room (hot b) I) (lC a I)) (hr:=by exact fun I=>pF fun J r x a_1=>lC (dim (bay a)) J) b.Q.depth_nonneg plan
 have e:Scale.sum (fun _:b.hot.J=>(bay a).dim)=b.mass a:=by
  rw [Scale.sum_prod]
  unfold mass;rw [Hall.box,Obj.dim_pi (hA:=by exact fun I=>pA (Hall.legal_room (cold b) I) (lC a I)) (b.cold.room a)]
  exact Scale.sum_const _
  exact fun I=>pF fun J r x a_1=>lC (dim (bay a)) J
 rwa [e] at u
theorem fits_mass (a:b.W):b.t.Fits (b.mass a):=
 ((b.t.fix_res (b.L.small_mod b.I)).times ((Sized.fits a).span)).fits
instance:Sized b.hot b.t where
 fits a:=by
  rw [(b.free a).dim]
  exact (b.money.times (b.fits_mass a).span).fits
instance:Steady b.hot b.t where
 free a:=⟨_,_,b.free a,b.fits_mass a,
  mul_nonneg (by
   rw [←b.G.res_zero]
   exact (Scale.res_le_iff b.G.mod_zero (b.G.small_mod b.I)).mpr
    (AlmostLE.of_le (trop_hnatCast _))) (b.cold.box a).dim_nonneg⟩
abbrev q:Hot b.hot.B:=b.pair.hot
abbrev H:=Hot.fire (h:=b.hot) b.q b.t
instance:b.H.Wealth:=Spool.wealth _ _ b.s.low
end Booth
end EllipticRank.Low
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open Param ScaleSeq Filter
open scoped Whisk
open Whisk.Test
section
omit [PlaceAPI]
def Treble (ξ:(fixed ℝ)) (s:Slot):=
 s.Good (QS 80000)∧MF 2 s∧(gR 2 (s.ell) (ξ))
private def Score (ξ q:(fixed ℝ)) (s:Slot):=
 MF q s∧(gR (q) (s.ell) (ξ))∧
  s.t≤Q 90000∧s.t⁻¹≤Q 90000∧s.ell⁻¹≤Q 90000
private lemma cost87 {x:Hy ℝ} (a:(QS 80000).Mod x):x≤Q 90000:=
 (K36.cap (Grow.change a (QS_cmp _).1) (Q_gap (by decide:80000<90000)) (Q_pos _)).le
private lemma Treble.score {ξ s} (h:Treble ξ s) (q):Score ξ q s:=
 ⟨⟨h.2.1.1.weaken,h.2.1.2.weaken⟩,h.2.2.weaken,cost87 h.1.1.2.2,cost87 h.1.2.1,cost87 h.1.2.2⟩
private lemma Score.largeScale' {ξ s} (h:Score ξ 2 s) (hξ:(pM 2 (ξ) 1)) (ω):
  Macro ω s:=by
 have a:=h.1.2.mul (Grow.refl s.a⁻¹)
 rw [one_mul,mul_inv_cancel₀ s.a_pos.ne'] at a
 have b {x:Hy ℝ} (p:0<x) (l:x≤Q 90000):yard.Mod x:=
  (K36.rise p.le l).trans (QS_cmp _).2
 exact ⟨⟨⟨h.1.1.weaken,a.weaken,b s.t_pos h.2.2.1⟩,b (inv_pos.mpr s.t_pos) h.2.2.2.1,
  b (inv_pos.mpr s.ell_pos) h.2.2.2.2⟩,⟨h.1.1.weaken,h.1.2.weaken⟩,Grow.trans_much h.2.1 hξ⟩
def clipLevel (a:(fixed ℝ)):=
 Camp.main.G.res (min (Q 0) (max (-Q 0) a))
theorem legal_clipLevel:Legal clipLevel:=
 Scale.legal_res_of_mod (lF fun i _ h=>Lift.plot_map₂ min (lC (Q 0) i)
  (Lift.plot_map₂ max (lC (-Q 0) i) h)) fun i=>by
   have m:Camp.main.G.Mod (Q 0):=(N36.mq (by decide:0≤200000000)).mono N36.camp
   exact B35.bounded m.neg m (B35.le (le_min (neg_le_self (Q_pos _).le) (le_max_left ..)))
    (B35.le (min_le_left ..))
private theorem clipLevel_eq {x} (h:(gR 2 (x) 1)):clipLevel x=Camp.main.G.res x:=by
 have l:|x|<Q 0:=by simpa only [abs_of_pos (Q_pos _)] using (Grow.trans_much h (Q_large 0).2).abs_lt
 rw [clipLevel,max_eq_right (abs_lt.mp l).1.le,min_eq_right (abs_lt.mp l).2.le]
end
namespace Cab
variable (F:Cab z)
structure Tone (ξ ε:(fixed ℝ)):Prop where
 tiny:(pM 2 (ε) 1)
 pos:0< ε
 orbit {s}:Treble ξ s→ ∀p q,NS p→NS q→
  (pE (ε⁻¹) (((F.orbit s p).nd (F.orbit s q)^2).val) (HParam.dsq (std z.rankR) p q))
 angle {s}:Treble ξ s→ ∀x y u,((gR 2 (x) 1))→((gR 2 (y) 1))→((gR 2 (u) 1))→
  (pE (ε⁻¹) (((F.dart s x).ntail (F.dart s y) (Camp.main.G.res u)).val) (bell (hsqrt (turnD (std z.rankR) x y)) u))
variable {F} [SQ.Passage][SQ.PassagePlus]
private lemma Lit.score (r:F.Lit) {ξ} (hξ:(pM 2 (ξ) 1)) {s} (h:Score ξ 2 s):
  LeanBand s∧Sheet z.rankR (F.sky s):=by
 obtain ⟨ω,f⟩:=r.largeScale.exists
 exact ⟨(h.largeScale' hξ 2).narrow,f _ (h.largeScale' hξ ω)⟩
private lemma score87 {I:Probe}{s:I→Slot} (x:Plot s) (ξ:Hy ℝ):
  Plot (fun i=>Whisk.Test.neg fun q=>Score ξ q (s i)):=by
 simp only [Score,MF,mk_nand,mk_ngrow,mk_much]
 simp only [Whisk.Test.neg_const]
 have r:=Lift.plot_map Stamp.toBand x
 have u:=Lift.plot_map Band.a r
 have v:=Lift.plot_map Band.ell r
 have t:=Lift.plot_map Stamp.t x
 have o:=lC (1:Hy ℝ) I
 let e:=legal_either
 let m:=legal_much
 have l {a:I→Hy ℝ} (h:Plot a):=legal_const.map (legal_not.map
  (legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y) h (lC (Q 90000) I))))
 exact (e.map ((e.map ((m.map o).app u)).app ((m.map u).app o))).app
  ((e.map ((m.map (lC ξ I)).app v)).app ((e.map (l t)).app
   ((e.map (l (Lift.plot_map Inv.inv t))).app (l (Lift.plot_map Inv.inv v)))))
private lemma pitch87 {I:Probe}{p:I→HParam} (h:Plot p):
  Plot (fun i=>Whisk.Test.neg fun q=>MCoords q (p i)):=by
 simp only [MCoords,mk_nand,mk_ngrow,mk_much]
 let m:=legal_much.map (lC (1:Hy ℝ) I)
 let e:=legal_either
 exact (e.map (m.app (Lift.plot_map Param.h h))).app
  ((e.map (m.app (Lift.plot_map Param.v h))).app
   ((e.map (m.app (Lift.plot_map Param.θ h))).app (m.app (Lift.plot_map Param.c h))))
private lemma equal87 {I:Probe}{a:I→Camp.main.G.R}{b:I→Hy ℝ} (h:⊥<Camp.main.G)
  (x:Plot a) (y:Plot b):Plot (fun i=>Whisk.Test.mk fun q=>pE q (a i).val (b i)):=by
 simp only [mk_eq]
 have w:=(Whisk.legal_res h).map x
 have z:=Whisk.legal_flake.map y
 exact (legal_both.map ((legal_le.map w).app z)).app ((legal_le.map z).app w)
set_option maxHeartbeats 1150000 in
private theorem Lit.adagio (r:F.Lit) {ξ} (hξ:(pM 2 (ξ) 1)):
   ∀ᶠ b in Swell,∀s p q,Score ξ b s→MCoords b p→MCoords b q→
    (pE (b) (((F.orbit s p).nd (F.orbit s q)^2).val) (HParam.dsq (std z.rankR) p q)):=by
 have hG:⊥<Camp.main.G:=lt_of_lt_of_le (lt_of_le_of_lt bot_le (QS_strictMono (by decide:0<200000000))) N36.camp
 iterate 2 apply swPair
 apply swIntro
 intro f
 refine Whisk.overspill ?_ ?_
 · rw [mk_all]
   apply (Whisk.Test.legal_all.app (lC ShelfGrid)).app (lC (inferInstance:Testable ShelfGrid)) |>.app
   simp only [mk_imp]
   refine lF fun I _ x=>?_
   have y:=(lI f).map x
   have b:=legal_ifst.map y
   have d:=legal_isnd.map y
   have c:=legal_isnd.map b
   have a:=legal_ifst.map b
   have l:=F.legal_orbit.map a
   have m:=((Flag.legal_nd.map (z.main.legal_X.map a)).app (l.app c)).app (l.app d)
   have r:=equal87 hG ((Scale.legal_pow 2).map m) (Lift.plot_map₂ (fun p:ℝ×Param=>Param.dsq p.1 p.2)
    (Lift.plot_map₂ Prod.mk (lC (std z.rankR) I) c) d)
   let e:=legal_either
   exact (e.map (score87 a ξ)).app ((e.map (pitch87 c)).app ((e.map (pitch87 d)).app r))
 intro idx h mp mq
 obtain ⟨i,j⟩:=r.score hξ h
 obtain ⟨a,ha⟩:=HParam.ns_iff.mpr mp
 obtain ⟨c,hc⟩:=HParam.ns_iff.mpr mq
 have e:=(r.pas.near i j ha hc).pow 2
 rw [sq_ρ z.rankR_pos] at e
 exact AlmostEq.trans (HasSt.val.mpr e)
   (AlmostEq.symm (HParam.dsq_near (.of_std z.rankR) ha hc))
set_option maxHeartbeats 1150000 in
private theorem Lit.allegro (r:F.Lit) {ξ} (hξ:(pM 2 (ξ) 1)):
   ∀ᶠ b in Swell,∀s x y u,Score ξ b s→((gR (b) (x) 1))→((gR (b) (y) 1))→((gR (b) (u) 1))→
   (pE (b) (((F.dart s x).ntail (F.dart s y) (clipLevel u)).val) (bell (hsqrt (turnD (std z.rankR) x y)) u)):=by
 have hG:⊥<Camp.main.G:=lt_of_lt_of_le (lt_of_le_of_lt bot_le (QS_strictMono (by decide:0<200000000))) N36.camp
 iterate 3 apply swPair
 apply swIntro
 intro f
 refine Whisk.overspill ?_ ?_
 · rw [mk_all]
   apply (Whisk.Test.legal_all.app (lC ShelfGrid)).app (lC (inferInstance:Testable ShelfGrid)) |>.app
   simp only [mk_imp]
   refine lF fun I _ x=>?_
   have y:=(lI f).map x
   have b:=legal_ifst.map y
   have d:=legal_isnd.map y
   have c:=legal_isnd.map b
   have w:=legal_ifst.map b
   have a:=legal_ifst.map w
   have u:=legal_isnd.map w
   have l:=F.legal_dart.map a
   have m:=(((Flag.legal_ntail.map (z.main.legal_X.map a)).app (l.app u)).app
     (l.app c)).app (legal_clipLevel.map d)
   have k {f:I→Hy ℝ} (h:Plot f):=Lift.plot_map₂ Param.shear (lC y₀ I) h
   have g:=Lift.plot_map₂ (fun p:ℝ×Param=>Param.dsq p.1 p.2)
     (Lift.plot_map₂ Prod.mk (lC (std z.rankR) I) (k u)) (k c)
   let e:=legal_either
   have n {f:I→Hy ℝ} (h:Plot f):Plot (fun i=>Whisk.Test.neg fun q=>gR q (f i) 1):=by
     simp only [mk_ngrow,mk_much]
     exact (legal_much.map (lC (1:Hy ℝ) I)).app h
   refine (e.map (score87 a ξ)).app ((e.map (n u)).app
     ((e.map (n c)).app ((e.map (n d)).app (equal87 hG m ?_))))
   apply Transfer.Prog.plot_read
   apply Transfer.Prog.plot_push
   · apply Transfer.Prog.plot_push
     · exact lC Transfer.Prog.empty I
     · apply Transfer.Prog.plot_read
       apply Transfer.Prog.plot_push
       · exact lC Transfer.Prog.empty I
       · exact g
   · exact d
 intro idx h hx hy hu
 rw [clipLevel_eq hu]
 obtain ⟨i,j⟩:=r.score hξ h
 exact r.pas.dart_chirp i j hx hy hu
theorem Lit.tone (r:F.Lit) {ξ} (hξ:(pM 2 (ξ) 1)):
   ∀ᶠ ε in Slow,F.Tone ξ ε:=by
 apply via_swell
 filter_upwards [swell_pos,swell_inf,r.adagio hξ,r.allegro hξ] with b p f n t
 refine ⟨K36.inv f,inv_pos.mpr p,?_,?_⟩
 · intro s h x y hx hy
   rw [inv_inv]
   exact n s _ _ (h.score b) (mcoords b hx) (mcoords b hy)
 · intro s h x y u hx hy hu
   rw [inv_inv,←clipLevel_eq hu]
   exact t s x y u (h.score b) hx.weaken hy.weaken hu.weaken
end Cab
end RankCircuits.Assembly
namespace EllipticRank.Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth
open RankCircuits.HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
abbrev tune:=b.s.tune
abbrev lane (a:b.W) (p):=b.oven p (bay a)
theorem legal_lane:Legal b.lane:=by unfold lane;exact fun I=>pF fun J r x a=>pF fun J_1 r x_1 a=>pA (pA (legal_oven b J_1) ‹Plot x_1›) (pA (legal_bay J_1) (pA (pK ‹Plot x› J_1)
 (pA (lI r J_1) (plot_id J_1))))
theorem descLane (f:b.reel.sig.Arr a c) (p):
   Descends (b.lane a p) (b.lane c p) (up f):=
 let j:b.J:=Classical.ofNonempty
 ⟨b.Q.red_carries _ _ _ _ (b.cold.n.image f j),
  b.Q.red_carries _ _ _ _ (b.cold.d.image f j)⟩
def wireLane (f:b.reel.sig.Arr a c) (p):=
 (b.descLane f p).hom
open Classical
def flash (a:b.W) (p l):(HX.Hom (b.lane a p) (b.lane a l)):=
 if h:p=l then Hom.ofEq (by rw [h]) else 0
theorem legal_flash:Legal b.flash:=by
 unfold flash
 refine lF fun _ _ w=>pF fun _ d _ u=>pF fun _ e _ v=>?_
 have a:=(w.reindex d).reindex e
 have p:=u.reindex e
 have i:=(b.legal_lane.map a).app p
 have j:=(b.legal_lane.map a).app v
 refine plot_dite (((legal_internal_eq.map (lC b.P _)).app p).app v) ?_ ?_
 · exact pF fun _ k f _=>((Hom.legal_ofEq.map (i.reindex k)).app (j.reindex k)).app (plot_proof _)
 · exact pF fun _ k _ _=>(Hom.legal_zero.map (i.reindex k)).app (j.reindex k)
@[simp] theorem flash_self (p):b.flash a p p=Hom.id _:=by rw [flash,dite_eq_left rfl];rfl
theorem flash_wire (f:b.reel.sig.Arr a c) (p l) {o} (x:(b.lane a p).El o):
   b.wireLane f l (b.flash a p l x)=b.flash c p l (b.wireLane f p x):=by
 by_cases e:p=l
 · subst l;simp
 · simp [flash,e]
def pad (a:b.W) (p):(HX.Hom (b.tune.film (b.lane a p)) (b.hot.box a)):=
 Hom.pi fun k=>(b.flash a p (b.label k)).comp (Hom.eval _ (isnd k))
theorem get_pad {p o} (x:(b.tune.film (b.lane a p)).El o) (k):
  (b.pad a p x).eval k=b.flash a p (b.label k) (x.eval (isnd k)):=by
 have hs:Legal (fun k:b.hot.J=>(b.flash a p (b.label k)).comp (Hom.eval (fun _:b.J=>b.lane a p) (isnd k))):=by
  refine lF fun W _ i=>?_
  have w:=lC (b.lane a p) W
  have f:=((b.legal_flash.app (lC a)).app (lC p)).map (b.legal_label.map i)
  have e:=(((Hom.legal_eval.app (lC b.J)).app (lC (inferInstance:b.G.Small b.J))).app
   (show Legal (fun _:b.J=>b.lane a p) from lF fun _ _ _=>lC (b.lane a p) _)).map ((@legal_isnd b.I b.J).map i)
  exact ((((Hom.legal_comp.map (lC (b.tune.film (b.lane a p)) _)).app w).app
   ((b.hot.legal_room.app (lC a)).map i)).app f).app e
 erw [pad,Hom.eval_pi (b.hot.legal_room.app (lC a)) hs,Hom.comp_apply]
 rfl
local instance {G:Scale}{I:NSA.Obj} [h:G.Small I]:(⊤ :Obs G).q.Small I:=topSmall
theorem shift_pad (f:b.reel.sig.Arr a c) (p):
  (b.hot.shift f).comp (b.pad a p)=
   (b.pad c p).comp (b.tune.shot (b.wireLane f p)):=by
 apply Hom.ext;intro x;apply El.pi_ext;intro k
 erw [Hom.comp_apply,Hom.comp_apply,Hall.eval_shift,get_pad,get_pad,Tune.eval_shot]
 exact b.flash_wire f p _ _
theorem dark {p} (hp:p∉b.labels) {o} (x:(b.lane a p).El o):x=0:=by
 induction x using El.ind with | view x hx=>
 change ((b.Q.red p _).contains (x)) at hx
 rw [b.Q.red_off hp,Zone.mem_bot] at hx
 subst x;rfl
theorem stars {p} (hp:p∈b.labels) (j:b.J):
   ∃k,b.label k=p∧isnd k=j:=
 ⟨ipair (isub p (HFinset.mem_pred.mpr hp)) j,by simp [label],by simp⟩
theorem mono_pad (a:b.W) (p):(b.pad a p).Injective:=by
 rw [←Hom.ker_eq_bot_iff]
 apply bot_unique
 rw [Sub.le_iff]
 intro x hx
 rw [Hom.mem_ker] at hx
 rw [Sub.mem_bot]
 apply El.pi_ext;intro j
 rw [El.eval_zero]
 by_cases hp:p∈b.labels
 · obtain ⟨k,hk,w⟩:=b.stars hp j
   have key:=b.get_pad x k
   rw [hx,El.eval_zero] at key
   change (0:(b.lane a (b.label k)).El ⊤)=_ at key
   rw [hk,w,flash_self,Hom.id_apply] at key
   exact key.symm
 · exact b.dark hp _
end Booth
end EllipticRank.Low
namespace RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open Param
section
omit [PlaceAPI]
private theorem scale_bounds {r x y ε:(Hf ℝ)} (p:0< ε):
   2*(x-y)^2-4*|x-y|^3*ε≤turnD r (x*ε) (y*ε)/ε^2∧
    turnD r (x*ε) (y*ε)/ε^2≤2*(x-y)^2:=by
 rw [le_div_iff₀ (sq_pos_of_pos p),div_le_iff₀ (sq_pos_of_pos p)]
 have h:=turnD_bounds r (x*ε) (y*ε)
 rw [←sub_mul,abs_mul,abs_of_pos p,mul_pow,mul_pow] at h
 constructor
 · exact le_trans (le_of_eq (by ring)) h.1
 · exact le_trans h.2 (le_of_eq (by ring))
private theorem scale_st {r x y ε:(Hf ℝ)}{a b:ℝ}
  (hx:HasSt x a) (hy:HasSt y b) (p:0< ε) (t:(pM 2 (ε) 1)):
  HasSt (turnD r (x*ε) (y*ε)/ε^2) (2*(a-b)^2):=by
 have k:HasSt (2*(x-y)^2) (2*(a-b)^2):=
  HasSt.mul (.ofNat _) ((hx.sub hy).pow _)
 have v:=scale_bounds (r:=r) (x:=x) (y:=y) p
 have u:HasSt ε 0:=HasSt.zero.of_approx (by change pM 2 (ε-0) 1;rwa [sub_zero])
 have l:=k.sub (((HasSt.ofNat 4).mul ((hx.sub hy).abs.pow 3)).mul u)
 rw [mul_zero,sub_zero] at l
 exact k.of_approx (AlmostLE.antisymm (AlmostLE.of_le v.2)
  (AlmostLE.trans (AlmostEq.le (AlmostEq.trans k (AlmostEq.symm l))) (AlmostLE.of_le v.1)))
end
namespace Cab.Tone
variable {F:Cab z}{ξ ε:(Hf ℝ)}{s:Slot}
variable {x y u:(Hf ℝ)}{a b c:ℝ}
theorem dart_sq (t:F.Tone ξ ε) (h:Treble ξ s) (hx:HasSt x a) (hy:HasSt y b):
  HasSt (((F.dart s (x*ε)).nd (F.dart s (y*ε))^2).val/ε^2) (2*(a-b)^2):=by
 refine (scale_st (r:=std z.rankR) hx hy t.pos t.tiny).of_approx ?_
 rw [F.dart_orbit,F.dart_orbit,div_eq_mul_inv,div_eq_mul_inv]
 have k:=t.orbit h _ _ (ns_turn (B35.mul1 hx.bdd (Much.grow t.tiny))) (ns_turn (B35.mul1 hy.bdd (Much.grow t.tiny)))
 have j:=AlmostEq.mul_right k (show gR ε⁻¹ (ε^2)⁻¹ 1 by rw [←inv_pow];exact K36.pow (K36.same _) _)
 exact fun g=>j (Grow.weaken g)
open NSA.Pin35 in
set_option maxHeartbeats 900000 in
theorem dart_tail (t:F.Tone ξ ε) (h:Treble ξ s)
  (hx:HasSt x a) (hy:HasSt y b) (hu:HasSt u c):
  HasSt (((F.dart s (x*ε)).ntail (F.dart s (y*ε)) (Camp.main.G.res (u*ε))).val/ε)
   (Normal.tail (Real.sqrt 2* |a-b|) c):=by
 let d:=hsqrt (turnD (std z.rankR) (x*ε) (y*ε))
 have k:HasSt (ε⁻¹*d) (Real.sqrt 2* |a-b|):=by
  rw [←Real.sqrt_sq_eq_abs,←Real.sqrt_mul (by norm_num:(0:ℝ)≤2)]
  have e (z':(Hf ℝ)):ε⁻¹*hsqrt z'=hmap Real.sqrt (z'/ ε^2):=by
   have p:=t.pos
   revert p
   refine (ask (ad (ad start ε) z') _).use ?_
   rintro ⟨⟨_,e⟩,z'⟩ p
   rw [div_eq_mul_inv,mul_comm z',Real.sqrt_mul (by positivity),
    Real.sqrt_inv,Real.sqrt_sq p.le]
  unfold d
  rw [e]
  exact ((near_real.mpr (scale_st (r:=std z.rankR) hx hy t.pos t.tiny)).map
   Real.continuous_sqrt.continuousAt).almost
 have m:=bell_scale d (u*ε) (inv_nonneg.mpr t.pos.le)
 rw [mul_comm u ε,inv_mul_cancel_left₀ t.pos.ne',mul_comm ε u] at m
 refine (bell_st k hu).of_approx ?_
 rw [m,div_eq_mul_inv,mul_comm _ ε⁻¹]
 have l:=Much.grow t.tiny
 have j:=AlmostEq.mul_left (t.angle h _ _ _ (B35.mul1 hx.bdd l) (B35.mul1 hy.bdd l)
  (B35.mul1 hu.bdd l)) (K36.same _)
 exact fun g=>j (Grow.weaken g)
end Cab.Tone
end RankCircuits.Assembly
namespace RankCircuits.Square
open NSA Growth
open NumberField WPrism
variable {K:Type} [Field K][NumberField K] {p:Nat.Primes}
 {v:FinEmb K p}{J:ℤ} (P:WPrism v J)
section
namespace SignalLab
lemma eval_iff (i:Node K J) (r:P.T) (x:K):
  P.eval i r=v (i.2 x)↔
   P.atX (P.β i) (P.ι r)=P.atX (P.β i) (P.κ x):=by
 obtain ⟨⟨a,b⟩,e⟩:=IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
 change x*(b.val:K)=(a:K) at e
 have hb:(b.val:K)≠0:=by exact_mod_cast nonZeroDivisors.ne_zero b.property
 have ne:v (i.2 (b.val:K))≠0:=by simp
 have hu:=((isUnit_iff_ne_zero.mpr hb).map P.κ).map (P.atX (P.β i))
 rw [←mul_left_inj' ne,←hu.mul_left_inj,
  ←map_mul v (i.2 x),←map_mul,e,←P.eval_ofR,←P.eval_ofR,
  ←map_mul,←sub_eq_zero,←map_sub,←P.beta_dvd,
  ←map_mul (P.atX _),←map_mul (P.atX _),←map_mul P.κ,e,
  P.κ_of,P.κ_of,←map_mul,P.atX_ι (P.clean_beta i)]
lemma unit_of_code (j:Shift J) (r:P.T)
  (h:∀ σ,‖P.eval (j,σ) r‖ =1):IsUnit r:=by
 by_contra ne
 obtain ⟨M,hM,l⟩:=Ideal.exists_le_maximal (Ideal.span {r})
  (mt Ideal.span_singleton_eq_top.mp ne)
 have xi:P.X j∈M:=by
  change P.Xi j∈M.under P.R
  rw [IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under P.R M),P.maximal]
  obtain ⟨a,b,_,_,e⟩:=P.Xi_eq j
  rw [e]
  exact sub_mem
   (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
   (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (dvd_pow_self _ (P.e_pos j).ne')
    (Ideal.subset_span (by simp))))
 have c:IsCoprime (P.X j) r:=by
  rw [P.X_prod]
  exact IsCoprime.prod_left (fun σ _=>P.cop_beta_unit (h σ))
 obtain ⟨a,b,e⟩:=c
 exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (e ▸
  (add_mem) (M.mul_mem_left a xi) (M.mul_mem_left b (l (Ideal.subset_span (by simp))))))
variable (j:Shift J)
def cable:Subring (Gal(K/ℚ)→K):={
 carrier:={f | ∃r:P.T,∀σ,P.eval (j,σ) r=v (σ (f σ))}
 zero_mem':=⟨0,by simp⟩,one_mem':=⟨1,by simp⟩,add_mem':=by
  rintro _ _ ⟨a,h⟩ ⟨b,k⟩;exact ⟨a+b,by simp [h,k]⟩
 mul_mem':=by
  rintro _ _ ⟨a,h⟩ ⟨b,k⟩;exact ⟨a*b,by simp [h,k]⟩
 neg_mem':=by
  rintro _ ⟨a,h⟩;exact ⟨-a,by simp [h]⟩ }
lemma cable_lift [PrismAPI] {f:Gal(K/ℚ)→K} (h:TensorLift p f):
   f∈cable P j:=by
 apply h;intro x hx
 constructor
 · obtain ⟨r,e⟩:=P.interpolate (s:=Finset.univ) (g:=fun σ=>(j,σ)) (y:=fun _=>x)
    (fun _ _ _ _ e=>congrArg Prod.snd e) (fun σ _=>hx (PrismRaw.changeColor v σ))
    (fun _ _ _ _ _=>rfl) (fun _=>1)
   refine ⟨r,fun σ=>(eval_iff ..).mpr ?_⟩
   have:=e σ (by simp)
   rwa [pow_one] at this
 · obtain ⟨r,e⟩:=P.ζ_lifts j x (hx v)
   exact ⟨Over.ofL K r,by simp [e]⟩
def liftUnit (f:Gal(K/ℚ)→K):P.Tˣ:=
 Classical.epsilon (fun u=>∀ σ,P.eval (j,σ) u=v (σ (f σ)))
lemma lift_at [PrismAPI] {f:Gal(K/ℚ)→K} (h:TensorUnit p f) (σ):
  P.atX (P.β (j,σ)) (P.ι (liftUnit P j f))=P.atX (P.β (j,σ)) (P.κ (f σ)):=by
 rw [←eval_iff]
 apply Classical.epsilon_spec (p:=fun u:P.Tˣ=>∀ σ,P.eval (j,σ) u=v (σ (f σ)))
 obtain ⟨r,e⟩:=cable_lift P j h.1
 obtain ⟨u,rfl⟩:=unit_of_code P j r (fun τ=>by
  rw [e];exact h.2 _ (PrismRaw.changeColor v τ))
 exact ⟨u,e⟩
end SignalLab
end
section
open Spectrum DeskTheory WPrism.Ray
variable {S:Scene}{α:Type}
namespace Cabin
variable {P} (X:Cabin P)
def Posted (R:Ray P S) (w:World S p α) (σ:Gal(K/ℚ)) (f:α→𝓞 K):=
 P.overMap w.M.A (X.beta σ)∣wave w R.E R.c f
variable [IsGalois ℚ K]
variable {R:Ray P S}{w:World S p α}
lemma combine_over {y:Over K (W p w.M.A)}
  (div:∀ σ,P.overMap w.M.A (X.beta σ)∣y):
  P.overMap w.M.A X.code∣y:=by
 let f:Gal(K/ℚ) ↪ Node K J:=⟨fun σ=>(X.j,σ),fun _ _ e=>congrArg Prod.snd e⟩
 have:=(P.prod_overMap_beta_dvd (Finset.univ.map f) (fun _=>X.m) y).mpr
  (fun _ h=>by obtain ⟨σ,_,rfl⟩:=Finset.mem_map.mp h;rw [←map_pow];exact div σ)
 rw [code,←P.prod_B,map_prod]
 simp only [Finset.prod_map,←map_pow] at this
 exact this
variable [Fintype α]
lemma overcast_branch {d:ℕ} (hd:d≠0) {t:P.T}{x:α→P.T}
  {σ f} (tag:X.Posted R w σ f)
  (relation:∀ a,P.atX (X.beta σ) (d*P.ι (x a))=
    P.atX (X.beta σ) (P.ι t*P.κ (f a))):
  P.overMap w.M.A (X.beta σ)∣R.overcast w x:=by
 rw [beta,B,map_pow]
 refine P.beta_cancel _ d (by simpa) _ _ ?_
 rw [←map_pow,show P.β (X.j,σ)^X.m=X.beta σ by rfl]
 apply (dvd_sub_left (dvd_mul_of_dvd_right tag (P.overMap w.M.A t))).mp
 rw [←R.of_wave]
 simp only [overcast,Finset.mul_sum,←Finset.sum_sub_distrib]
 refine Finset.dvd_sum (fun a _=>?_)
 rw [Function.comp_apply,mul_smul_comm,mul_smul_comm,←smul_sub,
  ←map_mul,←map_mul,←map_sub]
 erw [Algebra.smul_def (R.flare w a) (P.overMap w.M.A _)]
 refine dvd_mul_of_dvd_right (map_dvd _ ((P.atX_ι (P.clean_B ..) _).mp ?_)) _
 rw [map_mul P.ι,map_natCast,map_mul P.ι,←P.κ_of]
 exact relation a
lemma dispatch {h c} (fit:R.Fits h) (hc:c∈R.palette h w)
  {x:α→P.F} (lat:∀ a,x a∈X.lat)
  {d:ℕ} (hd:d≠0) {t:P.T}{f:Gal(K/ℚ)→α→𝓞 K}
  (tag:∀ σ,X.Posted R w σ (f σ))
  (relation:∀ σ a,P.atX (X.beta σ) (d*x a)=
    P.atX (X.beta σ) (P.ι t*P.κ (f σ a))):
  ∑a,P.ι (Over.ofL K (c a))*x a∈X.ghost⊔P.crate R.D.k R.D.d:=by
 choose y e using fun a=>P.mem_lat.mp (lat a)
 have div:P.overMap w.M.A X.code∣R.overcast w y:=by
  refine X.combine_over (fun σ=>X.overcast_branch hd (t:=t) (tag σ) (fun a=>?_))
  rw [←relation,map_mul,map_mul _ _ (x a)]
  exact congrArg _ (P.atX_mono (P.B_dvd ..) (e a).symm)
 have on:P.On X.code (X.ghost⊔P.crate R.D.k R.D.d):=le_sup_left
 refine on.of_eq ?_ (R.hue_cast fit hc div)
 rw [undercast,map_sum,map_sum,map_sum]
 refine Finset.sum_congr rfl (fun a _=>?_)
 erw [Algebra.smul_def (c a) (y a)]
 rw [map_mul P.ι,map_mul,e,map_mul]
 rfl
end Cabin
end
section
namespace Cabin
variable {P} (X:Cabin P)
variable {ι α:Type} [Fintype ι]
open Classical SignalLab
variable (f:α→Gal(K/ℚ)→K) (l:ι→α) (k:ι→ℤ)
def outer:Matrix ι ι P.F:=
 Matrix.diagonal (fun i=>P.ι ((liftUnit P X.j (f (l i)))⁻¹^k i:P.Tˣ))
def whirl (σ:Gal(K/ℚ)):Matrix ι ι K:=Matrix.diagonal (fun i=>f (l i) σ^k i)
def trimNib:=penNib (X.outer f l k)
lemma trim_cancel:
  (X.trimNib f l k).comp (X.trimNib f l (-k))= .id:=by
 have e:X.outer f l k*X.outer f l (-k)=1:=by
  rw [outer,outer,Matrix.diagonal_mul_diagonal]
  ext i j;obtain rfl|ne:=eq_or_ne i j
  · rw [Matrix.diagonal_apply_eq,←map_mul,←Units.val_mul,Pi.neg_apply,zpow_neg,
     mul_inv_cancel];simp
  · simp [ne]
 rw [trimNib,trimNib,←penNib_mul,e,penNib_one]
lemma trim_preserves (L:P.Lattice):
   lanes ι L≤(lanes ι L).comap (X.trimNib f l k):=by
 rw [trimNib,penNib_le]
 intro i j
 obtain rfl|ne:=eq_or_ne i j
 · rw [outer,Matrix.diagonal_apply_eq]
   exact scale_ι ..
 · rw [outer,Matrix.diagonal_apply_ne _ ne,←map_zero P.ι];exact scale_ι ..
variable {f}
variable (u:∀ a,TensorUnit p (f a))
omit [Fintype ι] in
include u in
lemma whirl_ok (σ:Gal(K/ℚ)) (i j) (v:FinEmb K p):
   ‖v (σ (whirl f l k σ i j))‖ ≤1:=by
 unfold whirl
 obtain rfl|ne:=eq_or_ne i j
 · have h: ‖v (σ (f (l i) σ))‖ =1:=(u (l i)).2 σ (PrismRaw.changeColor v σ)
   rw [Matrix.diagonal_apply_eq,map_zpow₀,map_zpow₀,norm_zpow,h,one_zpow]
 · simp [ne]
include u
variable [PrismAPI]
lemma outer_ratio (σ:Gal(K/ℚ)):
   ∃ξ:α→P.Fˣ,
     (∀a,P.ι (P.β (X.j,σ))∣(ξ a:P.F)-1)∧
     X.outer f l k*P.float (whirl f l k σ)=
      Matrix.diagonal (fun i=>((ξ (l i)^k i:P.Fˣ):P.F)):=by
 have fu (a):IsUnit (f a σ):=by
   rw [isUnit_iff_ne_zero];intro h
   have:=(u a).2 σ v;simp [h] at this
 let g a:=liftUnit P X.j (f a)
 let ξ a:=(Units.map P.ι.toMonoidHom ((g a)⁻¹))*
   Units.map P.κ.toMonoidHom (fu a).unit
 refine ⟨ξ,fun a=>P.atX_eq.mp ?_,?_⟩
 · change P.atX _ (P.ι ↑((g a)⁻¹)*P.κ (f a σ))=_
   have e:=lift_at P X.j (u a) σ
   rw [map_mul,←e,←map_mul,←map_mul,←Units.val_mul]
   simp [g]
 · ext i j;rw [outer,Matrix.diagonal_mul,whirl,float,Matrix.map_apply]
   obtain rfl|ne:=eq_or_ne i j
   · rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
     unfold ξ
     rw [mul_zpow,←map_zpow,←map_zpow,Units.val_mul]
     congr 1
     change _=P.κ (↑((fu _).unit^k i))
     simp
   · simp [ne]
end Cabin
end
section
open Spectrum DeskTheory WPrism.Ray
variable {S:Scene}{α:Type}
namespace Cabin
variable {P} (X:Cabin P)
variable {L:Type}
def cast (P:WPrism v J) (x:L→𝓞 K):=fun i=>P.κ (x i)
lemma cast_lat (x:L→𝓞 K):cast P x∈lanes L X.lat:=
 mem_lanes.mpr (fun i=>by rw [cast,P.κ_of];exact P.ι_lat _ _)
lemma sum_blend [Fintype α] (c:α→P.R) (x:α→L→𝓞 K):
  P.blend c x= ∑a,Over.ofL K (c a)•cast P (x a):=by
 ext i;rw [P.blend_apply,Finset.sum_apply]
 exact Finset.sum_congr rfl (fun a _=>(Algebra.smul_def (Over.ofL K (c a)) (P.κ _)).symm)
variable {R:Ray P S}{w:World S p α}
lemma solo [IsGalois ℚ K][Fintype α] {h c} (fit:R.Fits h) (hc:c∈R.palette h w)
  {x:α→L→𝓞 K} (tag:∀ σ i,X.Posted R w σ (fun a=>x a i)):
  P.blend c x∈lanes L X.ghost⊔lanes L (P.crate R.D.k R.D.d):=by
 rw [lanes_sup,mem_lanes]
 intro i;rw [blend_apply]
 exact X.dispatch fit hc (fun a=>mem_lanes.mp (X.cast_lat (x a)) i) one_ne_zero (t:=1)
  (fun σ=>tag σ i) (by simp)
variable [Fintype L] {X}
variable {r:(L→P.F)→ₗ[P.T] (L→P.F)}{A:Gal(K/ℚ)→Matrix L L K}
lemma Letter.label (h:X.Letter r A) {σ}{d:ℕ} (int:Integral ((d:K)•A σ)) (x) (i):
  P.atX (X.beta σ) (P.κ (Track.act ((d:K)•A σ) x i))=
  P.atX (X.beta σ) (d*r (cast P x) i):=by
 obtain ⟨B,rfl,g⟩:=h
 have lift:(fun j=>(Track.act ((d:K)•A σ) x j:K))=
   ((d:K)•A σ).mulVec (fun j=>(x j:K)):=by
  funext j
  simp [Track.act,Track.verts,Matrix.mulVec,dotProduct]
  refine Finset.sum_congr rfl (fun k _=>?_)
  exact congrArg (fun a:K=>a*(x k:K)) (Track.coe_coeff (int j k))
 rw [congrFun lift i,Matrix.smul_mulVec]
 change _=P.atX (X.beta σ) (d*B.mulVec (cast P x) i)
 unfold beta
 simp [Matrix.mulVec,dotProduct,cast,fun j=>g i j σ]
lemma Letter.duo [IsGalois ℚ K][Fintype α] (letter:X.Letter r A)
  {h c} (fit:R.Fits h) (hc:c∈R.palette h w)
  {t:P.T} (clear:∀ x∈lanes L X.lat,P.ι t•r x∈lanes L X.lat)
  {d:ℕ} (hd:d≠0) (int:∀ σ,Integral ((d:K)•A σ))
  {x y:α→L→𝓞 K} (tag:∀ σ i,X.Posted R w σ
    (fun a=>d*y a i-Track.act ((d:K)•A σ) (x a) i)):
  P.ι t•(P.blend c y-r (P.blend c x))∈lanes L X.ghost⊔lanes L (P.crate R.D.k R.D.d):=by
 let z:=fun a=>P.ι t•(cast P (y a)-r (cast P (x a)))
 have lat (a):z a∈lanes L X.lat:=by
  simp only [z,smul_sub]
  refine sub_mem (mem_lanes.mpr (fun i=>?_)) (clear _ (X.cast_lat _))
  rw [Pi.smul_apply,smul_eq_mul,←Algebra.smul_def]
  exact X.lat.smul_mem t (mem_lanes.mp (X.cast_lat _) i)
 have e:P.ι t•(P.blend c y-r (P.blend c x))= ∑a,Over.ofL K (c a)•z a:=by
  simp only [sum_blend,map_sum,map_smul,←Finset.sum_sub_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun a _=>?_)
  unfold z
  rw [smul_comm (Over.ofL K (c a)) (P.ι t)]
  exact congrArg _ (smul_sub ((Over.ofL K (c a)):P.T) (cast P (y a)) _).symm
 rw [e,lanes_sup,mem_lanes]
 intro i
 simp only [Finset.sum_apply,Pi.smul_apply,Algebra.smul_def]
 refine X.dispatch fit hc (fun a=>mem_lanes.mp (lat a) i) hd (t:=t)
  (fun σ=>tag σ i) (fun σ a=>?_)
 push_cast
 simp only [z,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
  map_mul,map_sub,map_natCast,letter.label (int _)]
 unfold cast
 ring
end Cabin
end
section
namespace Cabin
variable {P} (X:Cabin P)
variable {ι α:Type} [Fintype ι]
open Classical SignalLab
variable (f:α→Gal(K/ℚ)→K) (l:ι→α) (k:ι→ℤ)
variable {f l k}
variable {A B:Matrix ι ι ℤ}{h:ℕ}
variable (uh:UniversalOrder A B l k h)
include uh
lemma order_here (r:P.F) (ξ:α→P.Fˣ)
  (d: ∀a,r∣(ξ a:P.F)-1) (i j:ι):
  r^h∣(A.map (Int.castRingHom P.F)*
   Matrix.diagonal (fun s=>((ξ (l s)^k s:P.Fˣ):P.F))*
   B.map (Int.castRingHom P.F)) i j:=by
 have u:=uh P.F (Ideal.span {r}) ξ (fun a=>Ideal.mem_span_singleton.mpr (d a)) i j
 rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at u
 rwa [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance:Fintype ι)] at u
variable [PrismAPI] (t: ∀a,TensorUnit p (f a))
include t
lemma boost (W:Matrix ι ι P.F)
  (w: ∀i j,P.Represents X.j X.m (W i j) (fun σ=>whirl f l k σ i j)) (i j:ι):
  P.ι (P.X X.j^min h X.m)∣
   (A.map (Int.castRingHom P.F)*
    (X.outer f l k*(W*B.map (Int.castRingHom P.F)))) i j:=by
 rw [←P.atX_zero,←map_zero (P.atX _)]
 apply P.combine_B;intro σ;rw [map_zero]
 have e:(P.atX (P.B X.j (min h X.m) σ)).mapMatrix W=
   (P.atX (P.B X.j (min h X.m) σ)).mapMatrix (P.float (whirl f l k σ)):=by
  ext a b
  exact P.atX_mono (pow_dvd_pow _ (min_le_right h X.m)) (w a b σ)
 obtain ⟨ξ,d,m⟩:=X.outer_ratio l k t σ
 change (P.atX (P.B X.j (min h X.m) σ)).mapMatrix
  (A.map (Int.castRingHom P.F)*(X.outer f l k*(W*B.map (Int.castRingHom P.F)))) i j=_
 rw [map_mul,map_mul,map_mul,e,
  ←map_mul,←map_mul,←map_mul,←mul_assoc (X.outer f l k),m,
  RingHom.mapMatrix_apply,Matrix.map_apply,P.atX_zero,WPrism.B,map_pow,←mul_assoc]
 exact (pow_dvd_pow _ (min_le_left h X.m)).trans (order_here uh _ ξ d i j)
def spring (q:ℕ):=P.I (P.X X.j^min X.m (max q 1))
lemma boost_ghost (q:ℕ) {r} (w:X.Letter r (whirl f l k)):
  lanes ι (X.spring q)≤(lanes ι (X.spring (q+h))).comap
   ((penNib (P.float (A.map (Int.castRingHom K)))).comp
    ((X.trimNib f l k).comp
     (r.comp (penNib (P.float (B.map (Int.castRingHom K))))))):=by
 have e (M:Matrix ι ι ℤ):P.float (M.map (Int.castRingHom K))=
   M.map (Int.castRingHom P.F):=by ext;simp [float]
 obtain ⟨W,rfl,w⟩:=w
 rw [trimNib,e,e,←penNib_mul,←penNib_mul,←penNib_mul,penNib_le]
 intro i j;apply scale_le.mpr
 intro x hx
 rw [spring,mem_I,P.atX_zero] at hx ⊢
 refine dvd_trans ?_ (mul_dvd_mul (X.boost uh t W w i j) hx)
 rw [←map_mul,←pow_add]
 exact map_dvd _ (pow_dvd_pow _ (by omega))
end Cabin
end
section
open Spectrum DeskTheory WPrism.Ray
variable {S:Scene}{α:Type}
namespace Cabin
variable {P} (X:Cabin P)
variable {L:Type}
def braid:((Gal(K/ℚ)×L)→P.T)→ₗ[P.T] (L→P.F) where
 toFun x i:=P.stitch X.j X.m (fun σ=>P.ι (x (σ,i)))
 map_add':=by intro x y;ext;simp [stitch_eq,mul_add,Finset.sum_add_distrib]
 map_smul':=by
  intro t x;ext
  simp [stitch_eq,Algebra.smul_def,Finset.mul_sum,mul_left_comm]
lemma braid_at (x:(Gal(K/ℚ)×L)→P.T) (σ i):
  P.atX (X.beta σ) (X.braid x i)=P.atX (X.beta σ) (P.ι (x (σ,i))):=
 P.stitch_at ..
lemma braid_sep (x:(Gal(K/ℚ)×L)→P.T):X.braid x∈lanes L X.sep:=
 mem_lanes.mpr (fun _=>P.stitch_sep _ _ (fun _=>P.ι_lat _ _))
def weave (K:P.Rack L):=show Plane P _ from K.comap X.braid
variable {K₁:P.Rack L}
lemma weave_in (g:lanes L X.ghost≤K₁) {x:(Gal(K/ℚ)×L)→P.T}{y} (m:y∈K₁)
  (e: ∀σ i,P.atX (X.beta σ) (P.ι (x (σ,i)))=P.atX (X.beta σ) (y i)):
  x∈X.weave K₁:=by
 change X.braid x∈K₁
 suffices h:X.braid x-y∈lanes L X.ghost from
  sub_add_cancel (X.braid x) y ▸ add_mem (g h) m
 apply mem_lanes.mpr;intro i
 rw [Pi.sub_apply,ghost,P.mem_I,map_sub,sub_eq_zero]
 exact P.combine_B _ _ (fun σ=>(X.braid_at x σ i).trans (e σ i))
lemma weave_cost (g:lanes L X.ghost≤K₁):
  P.len (X.weave K₁) ⊤ =P.len K₁ (lanes L X.sep):=by
 suffices e:rix (X.weave K₁) ⊤ =rix K₁ (lanes L X.sep) by rw [len,len,e]
 refine rix_via X.braid (fun _ _=>Iff.rfl) (fun _ _=>X.braid_sep _) ?_
 intro y m
 choose r e using (fun i=>(P.sep_iff _ _).mp (mem_lanes.mp m i))
 refine ⟨fun j=>r j.2 j.1,trivial,g (mem_lanes.mpr (fun i=>?_))⟩
 rw [Pi.sub_apply,ghost,P.mem_I,map_sub,sub_eq_zero]
 exact e i
lemma weave_floor (D:P.Pane)
  (pk: ∀x∈lanes L X.sep,(↑(P.pp^D.k):P.F)•x∈K₁)
  (ud: ∀x∈lanes L X.sep,(↑(P.uu^D.d):P.F)•x∈K₁):
  D.plinth (Gal(K/ℚ)×L)≤X.weave K₁:=by
 intro x m
 change X.braid x∈K₁
 choose y z e using fun i=>mem_box.mp (mem_lanes.mp m i)
 have t:x=P.pi^D.k•y+P.U^D.d•z:=funext e
 rw [t,map_add,map_smul,map_smul]
 rw [pp_pow] at pk
 rw [uu_pow] at ud
 rw [←algebraMap_smul P.F (P.pi^D.k),←algebraMap_smul P.F (P.U^D.d)]
 exact add_mem (pk _ (X.braid_sep _)) (ud _ (X.braid_sep _))
lemma warp (g:lanes L X.ghost≤K₁) [DecidableEq (Gal(K/ℚ)×L)] (i:(Gal(K/ℚ)×L)):
   Pi.single i (X.beta i.1)∈X.weave K₁:=by
 refine X.weave_in g (zero_mem K₁) (fun σ j=>?_)
 rcases eq_or_ne (σ,j) i with e|n
 · subst i;simp [P.atX_self]
 · simp [n]
end Cabin
end
section
open Spectrum DeskTheory WPrism.Ray
variable {S:Scene}{α:Type}
namespace Cabin
variable {P} (X:Cabin P)
variable {L:Type}
variable {X} [Fintype L]
variable {r:(L→P.F)→ₗ[P.T] (L→P.F)}{A:Gal(K/ℚ)→Matrix L L K}
lemma Letter.offset (letter:X.Letter r A) (int: ∀σ,Integral (A σ)) (x y:L→𝓞 K)
  {K₁:P.Rack L} (base:lanes L X.lat≤K₁) (maps:lanes L X.lat≤K₁.comap r):
  (fun i:(Gal(K/ℚ)×L)=>Over.ofR P.R (Track.act (A i.1) x i.2-y i.2))∈X.weave K₁:=by
 refine X.weave_in ((lanes_mono _ (P.on_lat X.code)).trans base)
  (y:=r (cast P x)-cast P y)
  (sub_mem (maps (X.cast_lat x)) (base (X.cast_lat y))) (fun σ i=>?_)
 rw [←P.κ_of,Pi.sub_apply]
 push_cast
 rw [map_sub,map_sub,map_sub]
 congr 1
 simpa using letter.label (d:=1) (σ:=σ) (by simpa using int σ) x i
lemma Letter.value [Finite α] (letter:X.Letter r A) (int: ∀σ,Integral (A σ))
  (D:P.Pane)
  {K₁:P.Rack L} (base:lanes L X.lat≤K₁) (maps:lanes L X.lat≤K₁.comap r)
  (pk: ∀u∈lanes L X.sep,(↑(P.pp^D.k):P.F)•u∈K₁)
  (ud: ∀u∈lanes L X.sep,(↑(P.uu^D.d):P.F)•u∈K₁)
  (w:World S p α) (E:Frame S) (c:Band)
  (z:α→(Gal(K/ℚ)×L)→𝓞 K) (x y:α→L→𝓞 K)
  (tag: ∀σ i,P.overMap w.M.A (X.beta σ)∣
    wave w E c (fun a=>z a (σ,i)+y a i-Track.act (A σ) (x a) i)):
  Value D w E c z (P.len K₁ (lanes L X.sep)):=by
 classical
 have g:lanes L X.ghost≤K₁:=(lanes_mono _ (P.on_lat X.code)).trans base
 refine ⟨_,X.weave_floor D pk ud,?_,(X.weave_cost g).ge⟩
 let R:Ray P S:=⟨D,E,c⟩
 refine R.salvage w (y:=fun a i=>Track.act (A i.1) (x a) i.2-y a i.2)
  (fun a=>letter.offset int _ _ base maps) (X.warp g) ?_
 rintro ⟨σ,i⟩;simp only [sub_sub_eq_add_sub];exact tag σ i
end Cabin
end
end RankCircuits.Square
end OAI.NumberTheory
end
end
