import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D029
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D028
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
namespace Reel
def Trail (x:Reel C Ω α) (f:α→Bool):=
 ∀a:ℝ, ∀ᶠ s in horizon, ∃d≤a,(x.shot s).cfg.Holds (S.core d) (f∘x.port)
def Behind (x:Reel C Ω α):=
 ∀ ⦃i j:α⦄,i≠j→ ∃f:α→Bool,x.Trail f∧f i≠f j
variable {x:Reel C Ω α} {y:Reel C Ω' β}
lemma Iso.trail {e E} (h:x.Iso y e E) {f:β→Bool} (hy:y.Trail f):
  x.Trail (f∘e):=by
 intro a
 filter_upwards [hy a] with s hs
 obtain ⟨d,hd,u⟩:=hs
 refine ⟨d,hd,?_⟩
 rw [h.shot,Function.comp_assoc,h.port]
 exact u.pull E
lemma Iso.behind {e E} (h:x.Iso y e E) (hy:y.Behind):x.Behind:=by
 intro i j hij
 obtain ⟨f,t,n⟩:=hy (e.injective.ne hij)
 exact ⟨_,h.trail t,n⟩
lemma Trail.prod_fst {f} (t:x.Trail f):
  (x.prod y).Trail (f∘Prod.fst):=by
 intro a
 filter_upwards [t a] with s hs
 obtain ⟨d,hd,u⟩:=hs
 exact ⟨d,hd,(u.pull Prod.fst).add⟩
lemma Trail.prod_snd {f} (t:y.Trail f):
  (x.prod y).Trail (f∘Prod.snd):=
 (prod_comm_iso ..).trail t.prod_fst
lemma Behind.prod (hx:x.Behind) (hy:y.Behind):
   (x.prod y).Behind:=by
 intro i j hij
 by_cases h:i.1=j.1
 · obtain ⟨_,t,n⟩:=hy (show i.2≠j.2 from fun e=>hij (Prod.ext h e))
   exact ⟨_,t.prod_snd,n⟩
 · obtain ⟨_,t,n⟩:=hx h
   exact ⟨_,t.prod_fst,n⟩
lemma behind_unit:(unit C).Behind:=
 fun _ _ h=>(h (Subsingleton.elim ..)).elim
lemma Trail.install {f} (t:x.Trail f) (D:ℝ→Shot C α):
  (x.install D).Trail f:=by
 intro a
 filter_upwards [rest_tendsto.eventually (t a)] with s hs
 obtain ⟨d,hd,u⟩:=hs
 exact ⟨d,hd,u.add⟩
lemma Behind.install (h:x.Behind) (D:ℝ→Shot C α):
  (x.install D).Behind:=by
 intro i j hij
 obtain ⟨_,t,n⟩:=h hij
 exact ⟨_,t.install D,n⟩
lemma Trail.placeAt {f} (t:x.Trail f) (b:ℝ):(x.placeAt b).Trail f:=by
 intro a
 filter_upwards [t (a-b)] with s hs
 obtain ⟨d,hd,u⟩:=hs
 exact ⟨d+b,le_sub_iff_add_le.mp hd,u.shift b⟩
lemma Behind.placeAt (h:x.Behind) (b:ℝ):(x.placeAt b).Behind:=by
 intro i j hij
 obtain ⟨_,t,n⟩:=h hij
 exact ⟨_,t.placeAt b,n⟩
lemma behind_of_full
  (h: ∀a:ℝ, ∀ᶠ s in horizon, ∃d≤a,
   (x.shot s).cfg.Holds (S.core d) x.port):
  x.Behind:=by
 classical
 intro i j hij
 refine ⟨fun u=>decide (u=j),fun a=> ?_,by simp [hij]⟩
 filter_upwards [h a] with s hs
 obtain ⟨d,hd,u⟩:=hs
 exact ⟨d,hd,u.comp _⟩
lemma Trail.recover {f} (t:x.Trail f) (hp:x.Ported) {a:ℝ} (ha:a≤0):
  ∀ᶠ s in horizon,RD (x.shot s).cfg (S.core a) (f∘x.port):=by
 filter_upwards [t a,eventually_ge 0] with s hs s0
 obtain ⟨_,hl,u⟩:=hs
 exact (RD.holds u).between (RD.holds ((hp s0).comp f)) hl ha
lemma Behind.recover [Finite Ω] (h:x.Behind) (hp:x.Ported)
  {a:ℝ} (ha:a≤0):
  ∀ᶠ s in horizon,RD (x.shot s).cfg (S.core a) x.port:=by
 have g: ∀ᶠ s in horizon, ∀i j,x.port i≠x.port j→
    ∃(B:Type) (f:Ω→B),RD (x.shot s).cfg (S.core a) f∧f i≠f j:=by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases e:x.port i=x.port j
  · exact Eventually.of_forall fun _ k=>(k e).elim
  obtain ⟨_,t,n⟩:=h e
  exact (t.recover hp ha).mono fun _ r _=>⟨_,_,r,n⟩
 exact g.mono fun _=>RD.separated
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace W
variable {p:Nat.Primes}
private lemma D_int (p:Nat.Primes) (x:ℤ):
  ∃y:ℤ,D (x:Ainf p)=y∧p.val*y=x-x^p.val:=by
 have e:(p.val:ℤ)∣x-x^p.val:=by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr (map_intCast (frobenius (ZMod p.val) p.val) x).symm
 obtain ⟨y,hy⟩:=e
 refine ⟨y,regular.left ?_,hy.symm⟩
 beta_reduce
 rw [D_spec,map_intCast]
 simpa using congrArg (Int.cast:ℤ→Ainf p) hy
lemma unit_int {x:ℤ} (hx: ¬(p.val:ℤ)∣x):IsUnit (x:Ainf p):=by
 have h:Prime (p.val:ℤ):=Nat.prime_iff_prime_int.mp p.prop
 obtain ⟨a,b,e⟩:=h.coprime_iff_not_dvd.mpr hx
 have e' :(b:Ainf p)*x=1+ -(a*(p.val:Ainf p)):=by
  rw [←sub_eq_add_neg,eq_sub_iff_add_eq']
  simpa using congrArg (Int.cast:ℤ→Ainf p) e
 exact isUnit_of_mul_isUnit_right (show IsUnit ((b:Ainf p)*x) by
  rw [e'];exact unit_one_add (by simp))
lemma digit_separate {x y:ℤ} {k:ℕ} (h: ¬x≡y [ZMOD (p.val:ℤ)^k]):
  ∃i<k,IsUnit (D^[i] (x:Ainf p)-D^[i] (y:Ainf p)):=by
 contrapose! h
 apply Int.ModEq.symm
 rw [Int.modEq_iff_dvd]
 induction k generalizing x y with
 | zero=>simp
 | succ k ih=>
  have h0:(p.val:ℤ)∣x-y:=by
    by_contra g
    exact h 0 (by omega) (by simpa using unit_int g)
  rcases k with _|n
  · simpa using h0
  have hp:(p.val:ℤ)^(n+1)∣x-y:=ih (fun i hi=>h i (by omega))
  have he:(p.val:ℤ)^(n+1+1)∣x^p.val-y^p.val:=by
    nth_rw 1 [←sub_add_cancel x y]
    apply p.prop.dvd_add_pow_sub_pow_of_dvd
    · exact (pow_dvd_pow _ (show n+1+1≤(n+1)*p.val by nlinarith [p.prop.two_le])).trans
       (by rw [pow_mul];exact pow_dvd_pow_of_dvd hp _)
    · rw [pow_succ'];exact mul_dvd_mul_left _ hp
  obtain ⟨a,ha,hx⟩:=D_int p x
  obtain ⟨b,hb,hy⟩:=D_int p y
  have hx' :(p.val:ℤ)^(n+1)∣a-b:=ih (by
    intro i hi
    rw [←ha,←hb]
    exact h (i+1) (by omega))
  rw [show x-y=(x^p.val-y^p.val)+p.val*(a-b) by linarith]
  exact dvd_add he (by rw [pow_succ'];exact mul_dvd_mul_left _ hx')
end W
namespace Spectrum
open W
lemma interpolate {R α:Type*} [CommRing R] [Finite α] (B:Subring (α→R))
  (hc: ∀r,(fun _=>r)∈B) (f:α→R)
  (sep: ∀i j,f i≠f j→ ∃g∈B,IsUnit (g i-g j)):
  f∈B:=by
 classical
 let:=Fintype.ofFinite α
 have localize (i:α): ∃g∈B,g i=1∧ ∀j,f i≠f j→ g j=0:=by
  have pair (j:α): ∃g∈B,g i=1∧(f i≠f j→ g j=0):=by
   by_cases h:f i= f j
   · exact ⟨1,B.one_mem,rfl,fun e=>False.elim (e h)⟩
   obtain ⟨g,hg,u⟩:=sep i j h
   obtain ⟨r,e⟩:=isUnit_iff_exists_inv.mp u
   exact ⟨_,B.mul_mem (B.sub_mem hg (hc (g j))) (hc r),e,fun _=>by simp⟩
  choose g hg hi hj using pair
  refine ⟨∏j,g j,B.prod_mem fun _ _=>hg _,by simp [hi], ?_⟩
  intro j h
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hj j h)
 have aux (s:Finset α): ∃z∈B, ∀i∈ s,z i= f i:=by
  induction s using Finset.induction_on with
  | empty=>exact ⟨0,B.zero_mem,by simp⟩
  | @insert i s _ ih=>
   obtain ⟨z,hz,h⟩:=ih
   obtain ⟨g,hg,hi,e⟩:=localize i
   refine ⟨_,B.add_mem hz (B.mul_mem hg (B.sub_mem (hc (f i)) hz)),?_⟩
   simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Finset.mem_insert]
   rintro j (rfl|hj)
   · simp [hi]
   rw [h j hj]
   by_cases h:f i= f j
   · simp [h]
   · simp [e j h]
 obtain ⟨z,hz,h⟩:=aux Finset.univ
 rwa [←show z= f from funext fun _=>h _ (Finset.mem_univ _)]
variable {S:Scene} {p:Nat.Primes} {α:Type}
lemma Model.Symbol.wval_D {M:Model S (Cp p)} (x:M.Symbol α) (f):
  x.wval (fun i=>D (f i))=D (x.wval f):=by
 apply regular.left
 beta_reduce
 rw [D_spec,phi_wval,←map_pow,←map_sub,←map_natCast x.wval,←map_mul]
 exact congrArg _ (funext fun i=>by simp [D_spec])
lemma Model.Symbol.wval_iter {M:Model S (Cp p)} (x:M.Symbol α) (f) (i:ℕ):
  x.wval (fun a=>D^[i] (f a))=D^[i] (x.wval f):=by
 induction i with
 | zero=>rfl
 | succ i ih=>simp only [Function.iterate_succ_apply',wval_D,ih]
namespace World
variable {w:World S p α} {F:Frame S} {d:ℝ} {k:ℕ}
private lemma slope_const (r:Ainf p):
  w.M.Slope F k d 0 (w.x.wval (fun _=>r)):=by
 change w.M.Slope _ _ _ _ (w.x.wval (algebraMap _ _ r))
 rw [AlgHom.commutes,w.M.algebraMap_apply]
 exact Model.slope_scalar r
private def slopeRing (w:World S p α) (F:Frame S) (k:ℕ) (d:ℝ):
  Subring (α→Ainf p):={
 carrier:={f | w.M.Slope F k d 0 (w.x.wval f)}
 zero_mem' :=slope_const 0
 one_mem' :=slope_const 1
,add_mem' :=by
  simp only [Set.mem_ofPred_eq,map_add]
  exact fun hf hg=>Model.Slope.add hf hg
 neg_mem' :=by
  simp only [Set.mem_ofPred_eq,map_neg]
  exact fun hf=>(w.M.slope_filtered ..).neg hf
 mul_mem' :=by
  simp only [Set.mem_ofPred_eq,map_mul]
  intro f g hf hg
  simpa using hf.mul hg }
lemma finite_digit [Finite α] (hw:w.Forward) (x:α→ℤ)
  (hx:w.M.Slope F k d 0 (w.x.wval (fun a=>x a)))
  (f:α→Ainf p) (hf: ∀i j,x i≡x j [ZMOD (p.val:ℤ)^k]→f i= f j) (n:ℕ):
  w.M.Slope F n d 0 (w.x.wval f):=by
 rw [Model.slope_iff (hw.wval F f)]
 intro m _
 rw [←w.x.wval_iter]
 apply interpolate (w.slopeRing F 1 d) (fun _=>slope_const _)
 intro i j h
 obtain ⟨l,hl,u⟩:=digit_separate
  (show ¬x i≡x j [ZMOD (p.val:ℤ)^k] from fun e=>h (congrArg _ (hf i j e)))
 refine ⟨fun a=>D^[l] (x a:Ainf p), ?_,u⟩
 change w.M.Slope ..
 rw [w.x.wval_iter]
 exact (Model.slope_iff hx.forward).mp hx l hl
lemma Forward.mapped_digit {β:Type} (hw:w.Forward) (f:α→β):
  (w.map f).Forward:=by
 intro F U h g v
 rw [proj_map]
 exact hw F U h g _
lemma slope_dvd (hw:w.Forward) (f:α→Ainf p) (hf: ∀i,(p.val:Ainf p)^k∣ f i):
  w.M.Slope F k d 0 (w.x.wval f):=by
 refine ⟨hw.wval F f,?_⟩
 choose z hz using hf
 have e:f=(p.val:α→Ainf p)^k*z:=funext fun i=>by simpa using hz i
 intro U _ _ b _
 apply Model.deep_e
 rw [e,map_mul,map_pow,map_natCast]
 exact deep_of_p_pow_dvd (dvd_mul_right ..)
open Set
open scoped Pointwise
lemma slope_digit (hw:w.Forward) (x:α→ℤ)
   (hx:w.M.Slope F k d 0 (w.x.wval (fun a=>x a)))
   (f:α→Ainf p) (hf: ∀i j,x i≡x j [ZMOD (p.val:ℤ)^k]→f i= f j) (n:ℕ):
   w.M.Slope F n d 0 (w.x.wval f):=by
 let r:=(p.val:ℤ)^k
 have hr:0<r:=pow_pos (by exact_mod_cast p.prop.pos) _
 let y:α→Ico 0 r:=fun i=>⟨x i % r,Int.emod_nonneg _ hr.ne',Int.emod_lt_of_pos _ hr⟩
 obtain ⟨g,rfl⟩:=(Function.factorsThrough_iff (f:=y) f).mp
   (fun i j h=>hf i j (congrArg Subtype.val h))
 rw [←w.x.wval_map]
 apply finite_digit (k:=k) (hw.mapped_digit y) Subtype.val _ g _ n
 · change w.M.Slope _ _ _ _ ((w.x.map y).wval _)
   rw [Model.Symbol.wval_map]
   rw [←sub_add_cancel (w.x.wval _) (w.x.wval (fun i=>x i))]
   apply Model.Slope.add _ hx
   rw [←map_sub]
   apply slope_dvd hw
   intro i
   have h:r∣(y i:ℤ)-x i:=Int.modEq_iff_dvd.mp (Int.mod_modEq _ r).symm
   simpa [r] using map_dvd (Int.castRingHom (Ainf p)) h
 · intro i j h
   apply congrArg g
   apply Subtype.ext
   rwa [Int.ModEq,Int.emod_eq_of_lt i.prop.1 i.prop.2,Int.emod_eq_of_lt j.prop.1 j.prop.2] at h
lemma digit_readout (hw:w.Forward) (x:α→ℤ) {a} (ha:0<a) (k:ℕ)
  (F:Frame S) {d} (hd:0≤d)
  (hx:w.Hit (.shell p F a ha k) 0 d (fun j=>x j))
  (z:α→Bool) (hz: ∀i j,x i≡x j [ZMOD (p.val:ℤ)^k]→z i=z j)
  (b:Band):
  w.N ((Word.leaf (fun j=>if z j then 1 else 0)).cut F (F.slab b)
    (F.slab_cell b))≤Real.exp (-(d*b.a)):=by
 let f:α→Ainf p:=fun j=>if z j then 1 else 0
 have s:=slope_digit hw x (hx.slope hw hd (fun _ _=>map_intCast ..)) f
  (fun i j h=>by simp [f,hz i j h])
 have g:=norm_le_of_deep (fun n=>(s n).deep _ (F.slab_cell b)
  ⟨b.a,b.b,Subset.rfl⟩ (d*b.a) (fun q hq=>by
    rw [zero_add,mul_comm]
    exact mul_le_mul_of_nonneg_right hq.1.le hd))
 rw [w.M.ghost_e F (F.slab_cell b),zpow_zero,one_smul,w.x.ghost_wval] at g
 simpa [N,Model.Symbol.eval,f,apply_ite] using g
end World
end Spectrum
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
abbrev send (d:ℝ) (f:α→β):Config S K α:=record (S.core d) f
omit [NumberField K] in
lemma good_send {d:ℝ} {f:α→β}:(send d f:Config S K α).Good:=good_record
omit [NumberField K] in
lemma pull_send (g:Ω→α) (d:ℝ) (f:α→β):
 pull g (send d f:Config S K α)= send d (f∘g):=pull_record _
omit [NumberField K] in
lemma pull_full (g:Ω→α) (d:ℝ):
 pull g (send d id:Config S K α)= send d g:=pull_send g d id
omit [NumberField K] in
lemma shift_send (t d:ℝ) (f:α→β):
 shift t (send d f:Config S K α)= send (d+t) f:=shift_record _
omit [NumberField K] in
lemma scale_send {t:ℝ} (ht:0≤ t) (d:ℝ) (f:α→β):
  scale t (send d f:Config S K α)= send (t*d) f:=by
 rw [send,scale_record,Scene.smul_core ht]
omit [NumberField K] in
lemma match_pair (d:ℝ) (f:Ω→α) (g:Ω→β):
  Match (send d f+send d g:Config S K Ω) (send d (fun i=>(f i,g i))):=by
 have u:RD (send d (fun i=>(f i,g i)):Config S K Ω) (S.core d)
   (fun i=>(f i,g i)):= .record_self
 have h:RD _ _ f:=u.comp Prod.fst
 have k:RD _ _ g:=u.comp Prod.snd
 refine ((RD.record_self.add.pair RD.record_self.add_left).cert).trans ?_
 rw [add_comm (_+_) _, ←add_assoc]
 exact (h.cert_two k).symm
omit [NumberField K] in
lemma match_prod {A B:Type} (d:ℝ) (f:α→A) (g:β→B):
  Match ((send d f:Config S K α).prod (send d g)) (send d (Prod.map f g)):=by
 rw [Config.prod,pull_send,pull_send]
 exact match_pair ..
namespace Reel
structure Chase (x y:Reel C Ω α) (T:Config S K α) (d:ℝ):Prop where
 port:y.port=x.port
 recover: ∀ᶠ s in horizon,Match (y.shot s).cfg (x.trial T s).cfg
 fee: ∀ᶠ s in horizon,(y.shot s).q=(x.shot s).q+d
variable {x y:Reel C Ω α} {T:Config S K α} {d:ℝ}
lemma Chase.refl (x:Reel C Ω α):Chase x x 0 0:=
 ⟨rfl,Eventually.of_forall fun _=>by rw [trial_zero];exact .refl _,
   Eventually.of_forall fun _=>(add_zero _).symm⟩
lemma Chase.change (h:Chase x y T d) {U:Config S K α} (m:Match T U):
   Chase x y U d:=
 ⟨h.port,h.recover.mono (fun _ n=>n.trans ((m.pull _).add_left _)),h.fee⟩
lemma Chase.recover_trial (h:Chase x y T d) (U:Config S K α):
  ∀ᶠ s in horizon,Match (y.trial U s).cfg (x.trial (T+U) s).cfg:=
 h.recover.mono fun _ n=>by
  rw [trial_cfg,trial_cfg,h.port,map_add,←add_assoc]
  exact n.add_right _
lemma Chase.placeAt (h:Chase x y T d) (t:ℝ):
  Chase (x.placeAt t) (y.placeAt t) (shift t T) d:=by
 refine ⟨h.port,?_,h.fee⟩
 filter_upwards [h.recover] with s n
 rw [placeAt_trial]
 exact n.shift t
lemma Chase.prod (h:Chase x y T d) {u v:Reel C Ω' β} {U d'} (k:Chase u v U d'):
   Chase (x.prod u) (y.prod v) (T.prod U) (d+d'):=by
 refine ⟨congrArg₂ Prod.map h.port k.port,?_,?_⟩
 · filter_upwards [h.recover,k.recover] with s a b
   rw [prod_trial]
   exact a.prod b
 · filter_upwards [h.fee,k.fee] with s a b
   simp only [prod_shot,Shot.q_prod,a,b];abel
lemma Iso.chase {u v:Reel C Ω' β} {e E} (i:x.Iso u e E) (j:y.Iso v e E)
   {U:Config S K β} (h:Chase u v U d):
   Chase x y (pull e U) d:=by
 refine ⟨j.port_eq i h.port,?_,?_⟩
 · filter_upwards [h.recover] with s m
   rw [j.shot,i.trial]
   exact m.pull E
 · filter_upwards [h.fee] with s m
   rw [i.shot,j.shot]
   exact m
variable [Finite Ω] [Nonempty Ω]
lemma Chase.price (h:Chase x y T d) (hx:x.Roll) (hy:y.Roll)
  (v:Flavor K) {U:Config S K α} (hT:T.Good) (hU:U.Good):
  x.price v (T+U)=y.price v U+d:=by
 apply tendsto_nhds_unique (hx.tendsto v (hT.add hU))
 refine ((hy.tendsto v hU).add_const d).congr' ?_
 filter_upwards [h.recover_trial U,h.fee,eventually_ge 0] with s m f hs
 unfold Shot.bill
 rw [m.cost C v (hy.trial_valid hU hs) (hx.trial_valid (hT.add hU) hs),trial_q,trial_q,f]
 abel
lemma Roll.price_match (hx:x.Roll) (v:Flavor K) {U:Config S K α}
  (hT:T.Good) (hU:U.Good) (m:Match T U):
  x.price v T=x.price v U:=by
 apply hx.eq_raw v hT hU
 filter_upwards [eventually_ge 0] with s hs
 exact ((m.pull x.port).add_left _).cost C v (hx.trial_valid hT hs) (hx.trial_valid hU hs)
def H (x:Reel C Ω α) (f:α→β):ℝ:=
 x.price .cold (send 1 f)
abbrev e (x:Reel C Ω α):=x.H id
lemma Roll.H_nonneg (hx:x.Roll) (f:α→β):0≤x.H f:=
 hx.nonneg good_send
lemma Stock.send_price (hx:x.Stock) (f:α→β) (hd:0≤d):
  x.price .cold (send d f)=d*x.H f:=by
 rw [H,←hx.scale good_send hd,scale_send hd,mul_one]
variable [Finite Ω'] [Nonempty Ω']
lemma Roll.H_prod (hx:x.Roll) {y:Reel C Ω' β} (hy:y.Roll)
  {A B:Type} (f:α→A) (g:β→B):
  (x.prod y).H (Prod.map f g)=x.H f+y.H g:=by
 rw [H,H,H,←hx.price_prod hy .cold good_send good_send]
 exact (hx.prod hy).price_match .cold good_send
  (by simp [Config.prod,send]) (match_prod ..).symm
lemma Roll.e_prod (hx:x.Roll) {y:Reel C Ω' β} (hy:y.Roll):
  (x.prod y).e=x.e+y.e:=
 hx.H_prod hy id id
lemma Iso.H {y:Reel C Ω' β} {e E} (i:x.Iso y e E) (hy:y.Roll)
  {A:Type} (f:β→A):
  x.H (f∘e)=y.H f:=by
 rw [Reel.H,←pull_send]
 exact i.price hy .cold good_send
end Reel
omit [NumberField K] in
lemma send_inj {f:α→β} (hf:Function.Injective f) (d:ℝ):
  send d f=(send d id:Config S K α):=
 record_congr _ fun _ _=>hf.eq_iff
lemma Reel.Iso.e [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
  {x:Reel C Ω α} {y:Reel C Ω' β} {e E} (i:x.Iso y e E) (hy:y.Roll):
  x.e=y.e:=by
 rw [Reel.e,Reel.H, ←send_inj e.injective]
 exact i.H hy id
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
variable {p:Nat.Primes}
namespace W
open Real Filter Topology
variable {A:Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
def hush (k:ℕ):Ideal (W p A):={
 carrier:={x | ∃h>0,Deep k h x}
 zero_mem' :=⟨1,one_pos,deep_zero⟩
,add_mem' :=by
  rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
  exact ⟨min a b,lt_min ha hb,(hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))⟩
 smul_mem' :=by
  rintro x y ⟨b,hb,hy⟩
  exact ⟨b,hb,hy.mul_left x⟩ }
lemma mem_hush {k:ℕ} {x:W p A}:x∈hush k↔ ∃h>0,Deep k h x:=Iff.rfl
lemma hush_one (x:W p A):x∈hush 1↔ ‖ghost 0 x‖ <1:=by
 rw [mem_hush]
 constructor
 · rintro ⟨h,hh,hx⟩
   exact hx.norm_le.trans_lt (max_lt (exp_lt_one_iff.mpr (neg_lt_zero.mpr hh))
    (by rw [pow_one];exact inv_lt_one_of_one_lt₀ (q_gt p)))
 · intro hx
   have g: ∀ᶠ h in 𝓝 (0:ℝ), ‖ghost 0 x‖ ≤exp (-h):=
    (show Continuous (fun h=>exp (-h)) by fun_prop).continuousAt.eventually
     (le_mem_nhds (by simpa))
   have g' :=g.and (ge_mem_nhds (log_pos p))
   have d: ∀ᶠ h in 𝓝[>] (0:ℝ),0<h:=self_mem_nhdsWithin
   obtain ⟨h,hh,hx,hp⟩:=(d.and
    (g'.filter_mono nhdsWithin_le_nhds)).exists
   exact ⟨h,hh,deep_succ.mpr ⟨(high_ghost (j:=0) (by simpa using hp)).mpr (by simpa),deep_empty⟩⟩
end W
namespace Spectrum
open W Set
open scoped Pointwise
variable {S:Scene} {α:Type} {k:ℕ}
lemma Model.e_hush {M:Model S (Cp p)} (F:Frame S) (U:Set F.M)
  {x:W p M.A} (hx:x∈hush k):
  M.wact.e F U x∈hush k:=
 let ⟨a,ha,h⟩:=mem_hush.mp hx
 mem_hush.mpr ⟨a,ha,Model.deep_e F U h⟩
namespace World
variable {w:World S p α} {f g:α→Ainf p}
lemma quiet_iff_hush:
  w.QuietThrough f k↔
   ∀(F:Frame S) (U:Set F.M),IsCell U→PosBand U→
    w.proj F U f∈hush k:=by
 simp only [QuietThrough,mem_hush]
lemma quiet_iff_slab (F:Frame S):
   w.QuietThrough f k↔ ∀b:Band,w.proj F (F.slab b) f∈hush k:=by
 rw [quiet_iff_hush]
 constructor
 · exact fun h b=>h F _ (F.slab_cell b) ⟨_,_,b.pos,Subset.rfl⟩
 · intro h G U hu hb
   obtain ⟨b,sub⟩:=(hb.window hu).bounded
   change w.M.wact.e G U _∈_
   rw [←w.M.wact.e_subset G hu (G.slab_cell b) sub,
    w.M.wact.cross_eq (G.slab_tandem F b)]
   exact Model.e_hush G U (h b)
private lemma quiet_const (r:Ainf p):w.QuietThrough (fun _=>r) k:=by
 rw [quiet_iff_hush]
 intro F U hu hb
 change w.M.wact.e F U (w.x.wval (algebraMap _ _ r))∈_
 rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,
  w.M.wact.one_zero F hu hb.zero_notMem,smul_zero]
 exact Ideal.zero_mem _
private lemma quiet_mul (hw:w.Forward) (hf:w.QuietThrough f k) (hg:w.QuietThrough g k):
   w.QuietThrough (f*g) k:=by
 rw [quiet_iff_hush] at*
 intro F U hu hb
 change w.M.wact.e F U (w.x.wval _)∈_
 rw [map_mul]
 have bh:=hb.hBd
 obtain ⟨a,b,ha,h⟩:=hb
 have ht:0<a/4:=by positivity
 refine w.M.wact.mesh_mul F (hw.wval F f) (hw.wval F g) hu bh ht
   (· ∈hush k) (Ideal.zero_mem _) (fun _ _=>Ideal.add_mem _) ?_
 rintro V X hV hX _ _ c d hc hd ⟨q,hq,e⟩
 apply Model.e_hush
 have test {c} {V:Set F.M} (g: ∀r∈V, |r.fst-c| <a/4)
    (gt:a/4<c):PosBand V:=by
   refine ⟨c-a/4,c+a/4,by linarith,fun r hr=> ?_⟩
   constructor<;>linarith [abs_lt.mp (g r hr)]
 rcases lt_or_ge (a/4) c with hi|hi
 · exact Ideal.mul_mem_right _ _ (hf F V hV (test hc hi))
 · exact Ideal.mul_mem_left _ _ (hg F X hX (test hd (by linarith [(h hq).1,abs_lt.mp e])))
def quietRing (hw:w.Forward) (k:ℕ):Subring (α→Ainf p):={
 carrier:={f | w.QuietThrough f k}
 zero_mem' :=quiet_const 0
 one_mem' :=quiet_const 1
 mul_mem' :=quiet_mul hw
,add_mem' :=by
  simp only [mem_ofPred_eq,quiet_iff_hush,map_add]
  intro _ _ hf hg F U hu hb
  exact Ideal.add_mem _ (hf F U hu hb) (hg F U hu hb)
 neg_mem' :=by
  simp only [mem_ofPred_eq,quiet_iff_hush,map_neg]
  intro _ hf F U hu hb
  exact Submodule.neg_mem _ (hf F U hu hb) }
lemma mem_quietRing (hw:w.Forward):f∈quietRing hw k↔w.QuietThrough f k:=Iff.rfl
lemma quiet_integer (hw:w.Forward) (x:α→ℤ) (hx:w.QuietThrough (fun i=>x i) k)
  (f:α→Ainf p) (hf: ∀i j,x i≡x j [ZMOD (p.val:ℤ)^k]→f i= f j)
  (n:ℕ):w.QuietThrough f n:=by
 intro F U hu hb
 obtain ⟨d,hd,h⟩:=QuietThrough.hit (l:= .shell p F 1 one_pos k) hx
 have s:=slope_digit hw x (h.slope hw hd.le (fun _ _=>map_intCast ..)) f hf n
 have bh:=hb.hBd
 obtain ⟨a,_,ha,e⟩:=hb
 exact ⟨a*d,mul_pos ha hd,s.deep U hu bh _ (fun q hq=>by
  rw [zero_add];exact mul_le_mul_of_nonneg_right (e hq).1.le hd.le)⟩
variable [Finite α] {ι X:Type*}
lemma quiet_residue_tuple (hw:w.Forward) (x:ι→α→ℤ) (k:ι→ℕ)
  (hx: ∀i,w.QuietThrough (fun j=>x i j) (k i))
  (z:α→X)
  (hz: ∀j j',(∀i,x i j≡x i j' [ZMOD (p.val:ℤ)^(k i)])→z j=z j'):
  w.Quiet z:=by
 intro f n
 apply interpolate (quietRing hw n) (fun r=>quiet_const r)
 intro j j' h
 obtain ⟨i,hi⟩:=not_forall.mp (mt (hz j j') (fun e=>h (congrArg f e)))
 classical
 unfold Int.ModEq at hi
 refine ⟨fun a=>if x i j % (p.val:ℤ)^k i=x i a % (p.val:ℤ)^k i then 1 else 0,
  quiet_integer hw _ (hx i) _ ?_ n,by simp [hi]⟩
 intro a b e
 unfold Int.ModEq at e
 rw [e]
lemma quiet_of_separation (hw:w.Forward) (z:α→X)
   (hz: ∀i j,z i≠z j→ ∃g,w.QuietThrough g 1∧IsUnit (g i-g j)):
   w.Quiet z:=by
 classical
 let x (r:X) (i:α):ℤ:=if z i=r then 1 else 0
 apply quiet_residue_tuple hw x (fun _=>1)
 · intro r
   apply interpolate (quietRing hw 1) (fun s=>quiet_const s)
   intro i j h
   exact hz i j (by rintro e;apply h;simp [x,e])
 · intro i j h
   by_contra g
   have h' :=h (z j)
   rw [pow_one,Int.modEq_iff_dvd] at h'
   simp [x,g] at h'
   have d:p.val∣1:=by exact_mod_cast h'
   exact p.prop.ne_one (Nat.dvd_one.mp d)
lemma quiet_residue_Cp (hw:w.Forward) (x:ι→α→Cp p) (hx: ∀i j, ‖x i j‖ ≤1)
   (F:Frame S) (hs: ∀i (b:Band),
    w.N ((Word.leaf (x i)).cut F _ (F.slab_cell b))<1)
   (z:α→X)
   (hz: ∀j j',(∀i, ‖x i j-x i j'‖ <1)→z j=z j'):
   w.Quiet z:=by
 apply quiet_of_separation hw
 intro j j' h
 obtain ⟨i,hi⟩:=not_forall.mp (mt (hz j j') h)
 choose g _ hg using fun a=>teich_exists _ (hx i a)
 refine ⟨g,(quiet_iff_slab F).mpr (fun b=> ?_),?_⟩
 · rw [hush_one]
   change ‖ghost 0 (w.M.wact.e F _ (w.x.wval g))‖ <1
   rw [w.M.ghost_e F (F.slab_cell b),zpow_zero,one_smul,w.x.ghost_wval]
   simp only [hg]
   exact hs i b
 · rw [unit_ghost _ 0]
   refine le_antisymm (norm_ghost_le _ _) ?_
   rw [map_sub,hg,hg]
   exact not_lt.mp hi
end World
end Spectrum
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
namespace Reel
variable [Finite Ω] [Nonempty Ω]
structure Rail (x:Reel C Ω α) (M:ℝ→Reel C Ω α) (r:ℝ):Prop where
 zero:M 0=x
 onto:Function.Surjective x.port
 pulse (a):(M a).Pulse
 ported (a):(M a).Ported
 joined (a b):Joined (M a) (M b) (M (a+b))
 scaled {t:ℝ} (ht:0≤ t) (a):Scaled (M a) (M (t*a)) t
 q (a s):((M a).shot s).q=(x.shot s).q+a*r
structure Mobile (x:Reel C Ω α) (M:ℝ→Reel C Ω α) (r:ℝ):Prop
  extends Rail x M r where
 slide {a:ℝ} (ha:0≤a):
  ∀ᶠ s in horizon,Match ((M a).shot s).cfg
   (shift (-a) (x.shot s).cfg+send 0 x.port)
structure Ready (x:Reel C Ω α):Prop extends Stock x where
 behind:x.Behind
 mobile: ∃M,Mobile x M x.e
variable {x:Reel C Ω α} {M:ℝ→Reel C Ω α} {r a:ℝ}
namespace Rail
variable (h:Rail x M r)
include h
lemma port (a):(M a).port=x.port:=by
 rw [←h.zero]
 exact (h.joined a 0).left.trans (h.joined a 0).right.symm
lemma stock:x.Stock where
 toPulse:=h.zero ▸ h.pulse 0
 onto:=h.onto
 ported:=h.zero ▸ h.ported 0
 joined:=by simpa [h.zero] using h.joined 0 0
 hom:=by
  intro t ht s hs
  simpa [h.zero] using (h.scaled ht 0).eq hs
lemma reaches (a b):(M a).Reaches (M b):=
 ⟨_,h.pulse (b-a),h.ported _,by simpa using h.joined a (b-a)⟩
lemma roll (a):(M a).Roll:=
 ⟨h.pulse a,h.reaches ..⟩
lemma out (a):x.Reaches (M a):=h.zero ▸ h.reaches 0 a
lemma back (a):(M a).Reaches x:=h.zero ▸ h.reaches a 0
lemma price (a) (v:Flavor K) {T:Config S K α} (hT:T.Good):
  (M a).price v T=x.price v T:=
 le_antisymm
  (h.stock.roll.reaches_le (h.roll a) (h.out a) v hT)
  ((h.roll a).reaches_le h.stock.roll (h.back a) v hT)
end Rail
namespace Mobile
variable (h:Mobile x M r)
include h
lemma chase (ha:0≤a):Chase (x.placeAt (-a)) (M a) (send 0 id) (a*r) where
 port:=h.port _
 recover:=by simpa only [trial_cfg,placeAt_port,pull_full] using! h.slide ha
 fee:=Eventually.of_forall (h.q _)
lemma chase_right (ha:0≤a):Chase x ((M a).placeAt a) (send a id) (a*r):=by
 simpa only [placeAt_placeAt,neg_add_cancel,placeAt_zero,shift_send,zero_add]
  using (h.chase ha).placeAt a
lemma move (ha:0≤a) (v:Flavor K) {T:Config S K α} (hT:T.Good):
  x.price v (send a id+shift a T)=x.price v T+a*r:=by
 rw [(h.chase_right ha).price h.stock.roll ((h.roll a).placeAt a)
  v good_send ((good_shift _).mpr hT),
  (h.roll a).placeAt_price _ _ hT,h.price _ _ hT]
lemma entropy:x.e=r:=by
 simpa [h.stock.roll.cold_zero] using! h.move zero_le_one .cold good_zero
lemma ready (b:x.Behind):x.Ready:=
 ⟨h.stock,b,M,h.entropy.symm ▸ h⟩
end Mobile
lemma Ready.move (hx:x.Ready) (ha:0≤a) (v:Flavor K)
  {T:Config S K α} (hT:T.Good):
  x.price v (send a id+shift a T)=x.price v T+a*x.e:=
 hx.mobile.choose_spec.move ha v hT
lemma Rail.mobile (h:Rail x M r)
   (g: ∀a,0≤a→Chase (x.placeAt (-a)) (M a) (send 0 id) (a*r)):
   Mobile x M r:=
 ⟨h,fun ha=>by simpa only [trial_cfg,placeAt_port,pull_full] using! (g _ ha).recover⟩
lemma Stock.rail (hx:x.Stock):Rail x (fun _=>x) 0:=
 ⟨rfl,hx.onto,fun _=>hx.toPulse,fun _=>hx.ported,fun _ _=>hx.joined,
  fun ht _=>hx.hom.scaled ht,by simp⟩
lemma mobile_unit:Mobile (unit C) (fun _=>unit C) 0:=by
 refine ⟨stock_unit.rail,fun ha=>Eventually.of_forall fun s=> ?_⟩
 simp only [unit_shot,Shot.cfg_zero,map_zero]
 exact (RD.holds (fun _ _ _=>Subsingleton.elim ..)).cert
lemma ready_unit:(unit C).Ready:=
 mobile_unit.ready behind_unit
variable [Finite Ω'] [Nonempty Ω']
variable {y:Reel C Ω' β} {N:ℝ→Reel C Ω' β} {r' :ℝ}
lemma Iso.rail {e E} (i:x.Iso y e E) (j: ∀a,(M a).Iso (N a) e E)
  (h:Rail y N r):
  Rail x M r where
 zero:=by rw [(j 0).eq_rename,h.zero];exact i.eq_rename.symm
 onto:=i.onto h.onto
 pulse a:=(j a).pulse (h.pulse a)
 ported a:=(j a).ported (h.ported a)
 joined a b:=(j a).joined (j b) (j _) (h.joined a b)
 scaled ht a:=(j a).scaled (j _) (h.scaled ht a)
 q a s:=by rw [(j a).shot,i.shot];exact h.q a s
lemma Iso.mobile {e E} (i:x.Iso y e E) (j: ∀a,(M a).Iso (N a) e E)
  (h:Mobile y N r):
  Mobile x M r:=by
 refine (i.rail j h.toRail).mobile fun a ha=> ?_
 have t:=(i.placeAt _).chase (j a) (h.chase ha)
 rwa [pull_full,send_inj e.injective] at t
lemma Iso.ready {e E} (i:x.Iso y e E) (hy:y.Ready):x.Ready:=by
 obtain ⟨L,h⟩:=hy.mobile
 exact (i.mobile (fun _=>rename_iso _ e E) h).ready (i.behind hy.behind)
lemma Rail.prod (h:Rail x M r) (k:Rail y N r'):
  Rail (x.prod y) (fun a=>(M a).prod (N a)) (r+r') where
 zero:=by rw [h.zero,k.zero]
 onto:=h.onto.prodMap k.onto
 pulse a:=(h.pulse a).prod (k.pulse a)
 ported a:=(h.ported a).prod (k.ported a)
 joined a b:=(h.joined a b).prod (k.joined a b)
 scaled ht a:=(h.scaled ht a).prod (k.scaled ht a)
 q a s:=by simp only [prod_shot,Shot.q_prod,h.q,k.q,mul_add];abel
lemma Mobile.prod (h:Mobile x M r) (k:Mobile y N r'):
  Mobile (x.prod y) (fun a=>(M a).prod (N a)) (r+r'):=by
 refine (h.toRail.prod k.toRail).mobile fun a ha=> ?_
 rw [placeAt_prod,mul_add]
 exact ((h.chase ha).prod (k.chase ha)).change (match_prod ..)
lemma Ready.prod (hx:x.Ready) (hy:y.Ready):(x.prod y).Ready:=
 (hx.mobile.choose_spec.prod hy.mobile.choose_spec).ready (hx.behind.prod hy.behind)
lemma Roll.move_snd (hx:x.Roll) (hy:y.Ready)
  (ha:0≤a) (v:Flavor K)
  {T:Config S K (α× β)} (hT:T.Good):
  (x.prod y).price v (send a Prod.snd+T)=
    (x.prod (y.placeAt a)).price v T+a*y.e:=by
 obtain ⟨L,h⟩:=hy.mobile
 have k:=(Chase.refl x).prod (h.chase_right ha)
 rw [Config.prod,map_zero,zero_add,pull_full,zero_add] at k
 have r:=hx.prod ((h.roll a).placeAt a)
 have p:=hx.prod (hy.roll.placeAt a)
 rw [k.price (hx.prod hy.roll) r v good_send hT]
 congr 1
 exact le_antisymm
  (p.reaches_le r (hx.reaches.prod ((h.out a).placeAt a)) _ hT)
  (r.reaches_le p (hx.reaches.prod ((h.back a).placeAt a)) _ hT)
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config
variable {S:Scene} {K X A I:Type} [Field K]
lemma Match.sum {x y:I→ Config S K X} {s:Finset I}
  (h: ∀i∈ s,Match (x i) (y i)):
  Match (∑i∈ s,x i) (∑i∈ s,y i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only [Finset.sum_empty];exact Match.refl _
 | insert i s ni ih=>
  rw [Finset.sum_insert ni,Finset.sum_insert ni]
  exact (h i (by simp)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
variable {x:Config S K X}
lemma Match.omit_sum {y:I→ Config S K X} {s:Finset I} (h: ∀i∈ s,Match x (x+y i)):
  Match x (x+ ∑i∈ s,y i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>
  rw [Finset.sum_empty,add_zero]
  exact Match.refl _
 | insert i s ni ih=>
  rw [Finset.sum_insert ni, ←add_assoc]
  exact (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))).trans
   ((h i (by simp)).add_right _)
lemma Match.of_both {y:Config S K X} (h:Match x (x+y)) (k:Match y (y+x)):
  Match x y:=
 h.trans (add_comm y x ▸ k.symm)
lemma RD.of_sum {y:I→ Config S K X} {s:Finset I} {i:I} (hi:i∈ s)
  {p:S.Site} {f:X→A} (h:RD (y i) p f):
  RD (∑j∈ s,y j) p f:=by
 classical
 rw [←Finset.add_sum_erase _ _ hi]
 exact h.add
variable [Fintype I] {B:I→Type}
lemma Match.tuple (p:S.Site) (f:X→ ∀i,B i):
   Match (∑i,record p (fun a=>f a i):Config S K X) (record p f):=by
 apply Match.of_both
 · apply RD.holds
   intro a b h
   funext i
   exact (holds_sum (Finset.mem_univ i) holds_record) h
 · exact Match.omit_sum (fun i _=>((RD.record_self (f:=f)).comp (fun g=>g i)).cert)
lemma RD.tuple {p:S.Site} {f:X→ ∀i,B i} (h: ∀i,RD x p (fun a=>f a i)):
  RD x p f:=
 (Match.omit_sum (fun i _=>(h i).cert)).trans ((Match.tuple p f).add_left x)
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
namespace OAI.NumberTheory.RankCircuits.Spectrum
namespace World
theorem worldRules (S:Scene) (p:Nat.Primes):Rules S p where
 accepts _ _ _ _ _:=hit_accepts
 hit_mono h:=Hit.lower h
 hit_free _ _ _ _ _:=hit_of_deep (W.deep_nonpos le_rfl)
 shift_hit h:=Shift.carry_hit h
 shift_carries:=Shift.carry
 carries_closed:=carries_closure
 digit:=digit_readout
 quiet_hit _ _:=QuietThrough.hit
 quiet_residue:=quiet_residue_tuple
 quiet_mod:=quiet_residue_Cp
end World
theorem wapi_of_prism [PrismAPI]:WAPI where
 rules:=World.worldRules
 tagRules _ _:=World.tagRules
end OAI.NumberTheory.RankCircuits.Spectrum
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tint
open W NumberField
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K] {p:Nat.Primes}
 {A:Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
def noise:Ideal (W p A):= ⨅ k,hush k
def Q (p:Nat.Primes) (A:Type*) [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]:=
 W p A ⧸ noise
instance:CommRing (Q p A):=inferInstanceAs (CommRing (W p A ⧸ noise))
def reduce:W p A →+* Q p A:=Ideal.Quotient.mk _
lemma reduce_surj:Function.Surjective (reduce (A:=A) (p:=p)):=Ideal.Quotient.mk_surjective
lemma reduce_zero (x:W p A):reduce x=0↔ ∀k,x∈hush k:=
 Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_iInf
lemma regular_p:IsRegular (p.val:Q p A):=by
 rw [Commute.isRegular_iff (Commute.all _),isLeftRegular_iff_right_eq_zero_of_mul]
 intro x
 obtain ⟨y,rfl⟩:=reduce_surj x
 change _*reduce y=0→ reduce y=0
 rw [←map_natCast reduce, ←map_mul,reduce_zero,reduce_zero]
 intro h k
 obtain ⟨g,hg,e⟩:=mem_hush.mp (h (k+1))
 exact mem_hush.mpr ⟨g,hg,deep_p_mul.mp e⟩
lemma reduce_dvd (k) (x:W p A):
   (p.val:Q p A)^k∣reduce x↔x∈hush k:=by
 constructor
 · rintro ⟨b,e⟩
   obtain ⟨y,rfl⟩:=reduce_surj b
   have h:reduce (x-(p.val:W p A)^k*y)=0:=by
    rw [map_sub,e,map_mul,map_pow,map_natCast];exact sub_self _
   rw [←sub_add_cancel x ((p.val:W p A)^k*y)]
   exact add_mem ((reduce_zero _).mp h k)
    (mem_hush.mpr ⟨1,one_pos,deep_of_p_pow_dvd (dvd_mul_right ..)⟩)
 · intro hx
   obtain ⟨g,hg,h⟩:=mem_hush.mp hx
   obtain ⟨c,hc,hcg,t,ht,he⟩:=exists_teich_between p le_rfl hg
   have hz:reduce (scalar A t)=0:=
    (reduce_zero _).mpr (fun k=>mem_hush.mpr ⟨c,hc,deep_teich ht he⟩)
   obtain ⟨y,z,rfl⟩:=deep_factor ht he (h.mono hcg.le)
   simp [hz]
def shift (i:ℤ):Q p A →+* Q p A:=
 Ideal.Quotient.lift noise (reduce.comp (phi i).toRingHom) (by
  intro x hx
  apply (reduce_zero _).mpr
  intro k
  obtain ⟨g,hg,h⟩:=mem_hush.mp (Ideal.mem_iInf.mp hx k)
  exact mem_hush.mpr ⟨_,mul_pos (qpow_pos _ _) hg,(deep_phi i).mpr h⟩)
lemma shift_reduce (i) (x:W p A):shift i (reduce x)=reduce (phi i x):=by rfl
lemma shift_neg_shift (i) (x:Q p A):shift (-i) (shift i x)=x:=by
 obtain ⟨y,rfl⟩:=reduce_surj x
 rw [shift_reduce,shift_reduce,phi_phi,neg_add_cancel,phi_zero]
lemma shift_residue (n:ℕ) (x:Q p A):
  (p.val:Q p A)∣x^p.val^n-shift n x:=by
 obtain ⟨y,rfl⟩:=reduce_surj x
 rw [shift_reduce]
 rw [←map_pow,←map_sub,←map_natCast reduce]
 apply map_dvd reduce
 induction n with
 | zero=>simp
 | succ n ih=>
  rw [pow_succ,pow_mul,
   ←sub_add_sub_cancel _ (phi n y^p.val)]
  apply dvd_add (ih.trans (sub_dvd_pow_sub_pow ..))
  apply dvd_sub_comm.mpr
  have e:=D_spec (phi (n+1) y)
  rw [phi_phi,show (-1:ℤ)+(n+1)=n by ring] at e
  rw [Nat.cast_succ,←e]
  exact dvd_mul_right ..
omit [IsGalois ℚ K] in
lemma regular_p_over:IsRegular (p.val:(Over K (Q p A))):=by
 rw [←map_natCast (Over.ofL K)]
 exact Over.regular_ofL K regular_p
omit [IsGalois ℚ K] in
lemma dvd_over (a b:𝓞 K) (ha:(a:K)≠0)
  (h: ∀v:FinEmb K p, ‖v b‖ ≤ ‖v a‖):
  ((Over.ofR (Q p A) (K:=K))) a∣((Over.ofR (Q p A) (K:=K))) b:=by
 obtain ⟨z,hz,hx⟩:=clear_p ((b:K)/a) (p:=p) (by
  intro v;rw [map_div₀,norm_div,div_le_one (norm_pos_iff.mpr ((map_ne_zero v).mpr ha))]
  exact h v)
 have hu:IsUnit (z:(Over K (Q p A))):=by
  rw [←map_intCast (Over.ofL K (R:=Q p A)),←map_intCast reduce,←map_intCast (scalar A)]
  exact ((((unit_ghost _ 0).mpr (by rwa [map_intCast])).map _).map _).map _
 apply hu.dvd_mul_left.mp
 rw [←map_intCast ((Over.ofR (Q p A) (K:=K))),←map_mul]
 apply map_dvd
 exact ⟨⟨_,hx⟩,by
  apply Subtype.ext
  change (z:K)*(b:K)=(a:K)*((z:K)*((b:K)/(a:K)))
  field_simp [ha]⟩
omit [IsGalois ℚ K] in
lemma regular_nat_over (n:ℕ) (hn:0<n):IsRegular (n:(Over K (Q p A))):=by
 have h0:0< ‖(n:Cp p)‖ :=norm_pos_iff.mpr (by exact_mod_cast hn.ne')
 obtain ⟨k,hk⟩:=((W.inv_pow_tendsto p).eventually (gt_mem_nhds h0)).exists
 have h:((Over.ofR (Q p A) (K:=K))) n∣((Over.ofR (Q p A) (K:=K))) ((p.val:𝓞 K)^k):=dvd_over _ _ (by simpa using hn.ne') (by
  intro v;simpa [cp_norm_p] using (show (p.val:ℝ)⁻¹^k<_ from hk).le)
 rw [map_natCast,map_pow,map_natCast] at h
 obtain ⟨z,e⟩:=h
 exact ((e ▸ regular_p_over.pow k):IsRegular ((n:(Over K (Q p A)))*z)).of_mul_left
def Uniform (p:Nat.Primes) (ϖ:𝓞 K):Prop:=
 ∀v:FinEmb K p, ‖v ϖ‖ = padRadius K p
namespace Uniform
variable {ϖ:𝓞 K} (h:Uniform p ϖ)
include h
omit [IsGalois ℚ K] in
lemma ne:(ϖ:K)≠0:=by
 intro e
 obtain ⟨v⟩:=(inferInstance:Nonempty (FinEmb K p))
 exact padRadius_pos.ne (by rw [←h v,e,map_zero,norm_zero])
lemma pow_dvd_p:((Over.ofR (Q p A) (K:=K))) ϖ^padE K p∣(p.val:(Over K (Q p A))):=by
 rw [←map_pow,←map_natCast ((Over.ofR (Q p A) (K:=K)))]
 exact dvd_over _ _ (by simp [h.ne]) (by intro v;simp [h v,padRadius_pow])
lemma p_dvd_pow:(p.val:(Over K (Q p A)))∣((Over.ofR (Q p A) (K:=K))) ϖ^padE K p:=by
 rw [←map_pow,←map_natCast ((Over.ofR (Q p A) (K:=K)))]
 exact dvd_over _ _ (by simp [p.prop.ne_zero]) (by intro v;simp [h v,padRadius_pow])
lemma dvd_p:((Over.ofR (Q p A) (K:=K))) ϖ∣(p.val:(Over K (Q p A))):=
 (dvd_pow_self _ padE_pos.ne').trans h.pow_dvd_p
lemma regular:IsRegular (((Over.ofR (Q p A) (K:=K))) ϖ):=by
 obtain ⟨z,e⟩:=h.dvd_p (A:=A)
 exact ((e ▸ regular_p_over):IsRegular (((Over.ofR (Q p A) (K:=K))) ϖ*z)).of_mul_left
lemma dvd_residue (b:𝓞 K):((Over.ofR (Q p A) (K:=K))) ϖ∣((Over.ofR (Q p A) (K:=K))) (b^p.val^padF K p-b):=by
 apply dvd_over _ _ h.ne
 intro v
 rw [h v]
 apply le_padRadius_int
 let k:=𝓞 K ⧸ padCenter v
 let:Field k:=Ideal.Quotient.field _
 let:Fintype k:=Fintype.ofFinite _
 rw [←Ideal.Quotient.eq,map_pow,←padCenter_card v,Nat.card_eq_fintype_card]
 exact FiniteField.pow_card (K:=k) _
lemma dvd_shift (x:(Over K (Q p A))):
  ((Over.ofR (Q p A) (K:=K))) ϖ∣x^p.val^padF K p-Over.map (Tint.shift (padF K p)) x:=by
 induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
 | zero=>simp [p.prop.ne_zero]
 | add x y hx hy=>
  obtain ⟨z,e⟩:=exists_add_pow_prime_pow_eq p.prop x y (padF K p)
  rw [e,map_add,add_sub_right_comm,add_sub_add_comm]
  exact dvd_add (dvd_add hx hy) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (dvd_mul_of_dvd_left h.dvd_p _) _) _)
 | tmul a b=>
  rw [←Over.ofL_mul_ofR,map_mul,Over.map_ofL,Over.map_ofR,mul_pow]
  rw [←sub_add_sub_cancel _ (Over.ofL K a^p.val^padF K p*((Over.ofR (Q p A) (K:=K))) b),
   ←mul_sub, ←sub_mul, ←map_pow, ←map_pow, ←map_sub, ←map_sub]
  exact dvd_add (dvd_mul_of_dvd_right (h.dvd_residue b) _)
   (dvd_mul_of_dvd_left (h.dvd_p.trans (by
    simpa using map_dvd (Over.ofL K) (shift_residue (padF K p) a))) _)
lemma dvd_of_sq (x:(Over K (Q p A))) (hx:((Over.ofR (Q p A) (K:=K))) ϖ∣x^2):((Over.ofR (Q p A) (K:=K))) ϖ∣x:=by
 have h1:=hx.trans (pow_dvd_pow x (one_lt_pow₀ p.prop.one_lt
  (padF_pos (K:=K) (p:=p)).ne'))
 have h2:=dvd_sub h1 (h.dvd_shift x)
 rw [sub_sub_cancel] at h2
 have h3:=map_dvd (Over.map (Tint.shift (-(padF K p:ℤ)))) h2
 have e:(Tint.shift (-(padF K p:ℤ))).comp (Tint.shift (padF K p))=
   RingHom.id (Q p A):=by ext;exact shift_neg_shift ..
 rwa [Over.map_ofR,Over.map_map,e,Over.map_id] at h3
lemma cancel (n:ℕ) (x y:(Over K (Q p A))):
  ((Over.ofR (Q p A) (K:=K))) ϖ^n*x∣((Over.ofR (Q p A) (K:=K))) ϖ^n*y↔x∣y:=by
 simp only [dvd_def,mul_assoc,(h.regular.pow n).left.eq_iff]
lemma step (n:ℕ) (x:(Over K (Q p A))):((Over.ofR (Q p A) (K:=K))) ϖ^(n+1)∣((Over.ofR (Q p A) (K:=K))) ϖ*x↔((Over.ofR (Q p A) (K:=K))) ϖ^n∣x:=by
 rw [pow_succ']
 simpa using h.cancel 1 (((Over.ofR (Q p A) (K:=K))) ϖ^n) x
lemma strict (n:ℕ) (x:(Over K (Q p A))) (hx:((Over.ofR (Q p A) (K:=K))) ϖ^n∣x)
  (hxx:((Over.ofR (Q p A) (K:=K))) ϖ^(2*n+1)∣x^2):((Over.ofR (Q p A) (K:=K))) ϖ^(n+1)∣x:=by
 obtain ⟨y,rfl⟩:=hx
 rw [mul_comm 2 n,pow_succ,mul_pow, ←pow_mul,h.cancel] at hxx
 rw [pow_succ,h.cancel]
 exact h.dvd_of_sq _ hxx
end Uniform
end OAI.NumberTheory.RankCircuits.Tint
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Flow (Ctx Test)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
 {S:Scene} {P:Setup F S} {I α:Type} [Fintype I]
open scoped BigOperators
open Tally
def pot (s:ℝ) (x:Desk P α):=x.ht-s*x.e
def req (P:Setup F S) (p:Nat.Primes) (s:ℝ) (hs:0≤ s):Flow.Request P.flow:=
 ⟨Finset.univ.map
    (⟨fun v:FinEmb F p=>⟨p,v⟩,fun _ _ e=>sigma_mk_injective e⟩),
   fun _=>s,fun _ _=>hs⟩
lemma rebate (p:Nat.Primes) (s:ℝ) (hs:0≤ s)
  (x:Desk P α) {A:Type} (f:α→A):
  (req P p s hs).rebate x.ctx f=
   𝔼 v:FinEmb F p,
    (s*x.H f-x.ctx.Q (some ⟨p,v⟩) 0 (Test.exact s f)):=by
 unfold Flow.Request.rebate req
 simp only [Finset.sum_map]
 rw [Finset.expect_eq_sum_div_card,Finset.card_univ,Embeddings.card,
  div_eq_inv_mul,Finset.mul_sum]
 rfl
variable [Laws P]
lemma req_step {p:Nat.Primes} {s:ℝ} (hs:0≤ s)
  {x y:Desk P α} {A:Type} {f:α→A} {r}
  (h:Kernel x f y r):
  pot s y≤ pot s x+
    𝔼 v:FinEmb F p,x.ctx.Q (some ⟨p,v⟩) 0 (Test.exact s f):=by
 have g:=h.ht (req P p s hs)
 rw [rebate,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at g
 rename_i hx1 hx2 hx3;letI: ∀{K:Type _} [Field K] [LinearOrder K] [IsStrictOrderedRing K],OAI.NumberTheory.RankCircuits.Cash.Proof.Setup K:=fun {_} f o h=>⟨f,o,h⟩;exact (let _s0:=Cash.Proof.eps;
let _s1:=Cash.Proof.z;
let _s2:=Cash.Proof.azl _s1;
let _s3:=Cash.Proof.pre (Desk.e x) (nat_lit 1) _s0;
let _s4:=Cash.Proof.pre (Desk.e y) (nat_lit 1) _s0;
let _s5:=Cash.Proof.pre (Desk.H x f) (nat_lit 1) _s0;
let _s6:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.pre s (nat_lit 1) _s0);
let _s7:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.pre r (nat_lit 1) _s0);
let _s8:=Cash.Proof.pre s (nat_lit 1) _s4;
let _s9:=Cash.Proof.pre s (nat_lit 1) _s3;
let _s10:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s3;
let _s11:=Cash.Proof.pre s (nat_lit 1) _s5;
let _s12:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.pre (Desk.ht x) (nat_lit 1) _s0);
let _s13:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.pre (Desk.ht y) (nat_lit 1) _s0);
let _s14:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s4;
let _s15:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.pre (Desk.ht x) (nat_lit 1) _s0);
let _s16:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s5;
let _s17:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s9;
let _s18:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s8;
let _s19:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s9;
let _s20:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s8;
let _s21:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s11;
let _s22:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s11;
let _s23:=Cash.Proof.node _s10 _s14;
let _s24:=Cash.Proof.node _s21 (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.pre r (nat_lit 1) _s0));
let _s25:=Cash.Proof.node _s22 _s7;
let _s26:=Cash.Proof.node _s18 _s19;
let _s27:=Cash.Proof.node _s20 _s17;
let _s28:=Cash.Proof.node _s23 _s16;
let _s29:=Cash.Proof.node _s27 _s21;
let _s30:=Cash.Proof.aj _s27 _s21;
let _s31:=Cash.Proof.node _s26 _s22;
let _s32:=fun (i:FinEmb F p)=>Ctx.Q (Desk.ctx x) (some (Sigma.mk p i)) (OfNat.ofNat (nat_lit 0)) (Test.exact s f);
let _s33:=Finset.univ;
let _s34:=Finset.expect _s33 _s32;
let _s35:=Cash.Proof.normAtom _s34;
let _s36:=Cash.Proof.pre _s34 (nat_lit 1) _s0;
let _s37:=pot s x+_s34;
let _s38:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s36;
let _s39:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s36;
let _s40:=Cash.Proof.cLeaf _s36 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true);
let _s41:=s*Desk.H x f-Finset.expect _s33 _s32;
let _s42:=Desk.ht y+r+_s41;
let _s43:=Cash.Proof.node _s39 (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.pre (Desk.ht y) (nat_lit 1) _s0));
let _s44:=Cash.Proof.node _s38 _s13;
let _s45:=Cash.Proof.ajs _s13 _s38;
let _s46:=Cash.Proof.node _s15 _s39;
let _s47:=Cash.Proof.node _s12 _s38;
let _s48:=Cash.Proof.node _s22 _s38;
let _s49:=Cash.Proof.node _s15 _s43;
let _s50:=Cash.Proof.node _s12 _s44;
let _s51:=Cash.Proof.node _s19 _s46;
let _s52:=Cash.Proof.node _s17 _s47;
let _s53:=Cash.Proof.node _s24 _s43;
let _s54:=Cash.Proof.node _s25 _s44;
let _s55:=Cash.Proof.node _s21 _s49;
let _s56:=Cash.Proof.node _s24 _s49;
let _s57:=Cash.Proof.node _s27 _s50;
let _s58:=Cash.Proof.both _s38 _s13 _s39 (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.pre (Desk.ht y) (nat_lit 1) _s0)) _s1 _s1 _s1 (Cash.Proof.cLeaf _s36 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.cLeaf (Cash.Proof.pre (Desk.ht y) (nat_lit 1) _s0) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true)) _s2;
Classical.byContradiction fun (h_1: ¬pot s y≤_s37)=>Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _s31 _s29 _s1 (Cash.Proof.heqMul _s29 (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s0) _s31 (Cash.Proof.heqMul _s28 _s6 _s29 (Cash.Proof.certify Cash.Proof.Kind.eq (Desk.e y) (Desk.e x-Desk.H x f) _s28 (Cash.Proof.normSub (Desk.e x-Desk.H x f) (Desk.e y) (Cash.Proof.node _s10 _s16) _s14 _s28 (Cash.Proof.normSub (Desk.e x) (Desk.H x f) _s10 _s16 (Cash.Proof.node _s10 _s16) (Cash.Proof.normAtom (Desk.e x)) (Cash.Proof.normNeg (Desk.H x f) (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s5) _s16 (Cash.Proof.normAtom (Desk.H x f)) (Cash.Proof.cLeaf _s5 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true))) (Cash.Proof.aj _s10 _s16)) (Cash.Proof.normNeg (Desk.e y) (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s4) _s14 (Cash.Proof.normAtom (Desk.e y)) (Cash.Proof.cLeaf _s4 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true))) (Cash.Proof.left0 _s10 _s16 _s14 _s23 _s28 (Cash.Proof.aj _s10 _s14) (Cash.Proof.aj _s23 _s16))) (Kernel.e h)) (Cash.Proof.mulL _s23 _s16 _s6 _s27 _s21 _s29 (Cash.Proof.mulL _s10 _s14 _s6 _s17 _s20 _s27 (Cash.Proof.mLeaf _s3 (Cash.Proof.pre s (nat_lit 1) _s0) _s9 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.preR s _s3 _s0 _s3 (nat_lit 1) (Cash.Proof.epsR _s3)) (Eq.refl true)) (Cash.Proof.mLeaf _s4 (Cash.Proof.pre s (nat_lit 1) _s0) _s8 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.preR s _s4 _s0 _s4 (nat_lit 1) (Cash.Proof.epsR _s4)) (Eq.refl true)) (Cash.Proof.ajs _s17 _s20)) (Cash.Proof.mLeaf _s5 (Cash.Proof.pre s (nat_lit 1) _s0) _s11 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.preR s _s5 _s0 _s5 (nat_lit 1) (Cash.Proof.epsR _s5)) (Eq.refl true)) _s30)) (Cash.Proof.mulL _s27 _s21 (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s0) _s26 _s22 _s31 (Cash.Proof.mulL _s20 _s17 (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s0) _s18 _s19 _s26 (Cash.Proof.mLeaf _s8 _s0 _s8 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.epsR _s8) (Eq.refl true)) (Cash.Proof.mLeaf _s9 _s0 _s9 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.epsR _s9) (Eq.refl true)) (Cash.Proof.aj _s18 _s19)) (Cash.Proof.mLeaf _s11 _s0 _s11 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.epsR _s11) (Eq.refl true)) (Cash.Proof.aj _s26 _s22))) (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _s57 _s55 _s29 (Cash.Proof.certify Cash.Proof.Kind.gt _s37 (Desk.ht y-s*Desk.e y) _s57 (Cash.Proof.normSub (Desk.ht y-s*Desk.e y) _s37 (Cash.Proof.node _s20 _s13) _s52 _s57 (Cash.Proof.normSub (Desk.ht y) (s*Desk.e y) _s13 _s20 (Cash.Proof.node _s20 _s13) (Cash.Proof.normAtom (Desk.ht y)) (Cash.Proof.normNeg (s*Desk.e y) _s18 _s20 (Cash.Proof.normMul s (Desk.e y) _s6 (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s4) _s18 (Cash.Proof.normAtom s) (Cash.Proof.normAtom (Desk.e y)) (Cash.Proof.mLeaf (Cash.Proof.pre s (nat_lit 1) _s0) _s4 _s8 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.preL s _s0 _s4 _s4 (nat_lit 1) (Cash.Proof.epsL _s4)) (Eq.refl true))) (Cash.Proof.cLeaf _s8 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true))) (Cash.Proof.ajs _s13 _s20)) (Cash.Proof.normNeg _s37 _s51 _s52 (Cash.Proof.normAdd (Desk.ht x-s*Desk.e x) _s34 (Cash.Proof.node _s19 _s15) _s39 _s51 (Cash.Proof.normSub (Desk.ht x) (s*Desk.e x) _s15 _s19 (Cash.Proof.node _s19 _s15) (Cash.Proof.normAtom (Desk.ht x)) (Cash.Proof.normNeg (s*Desk.e x) _s17 _s19 (Cash.Proof.normMul s (Desk.e x) _s6 _s10 _s17 (Cash.Proof.normAtom s) (Cash.Proof.normAtom (Desk.e x)) (Cash.Proof.mLeaf (Cash.Proof.pre s (nat_lit 1) _s0) _s3 _s9 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.preL s _s0 _s3 _s3 (nat_lit 1) (Cash.Proof.epsL _s3)) (Eq.refl true))) (Cash.Proof.cLeaf _s9 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true))) (Cash.Proof.ajs _s15 _s19)) _s35 (Cash.Proof.left1 _s19 _s15 _s39 _s46 _s51 (Cash.Proof.aj _s15 _s39) (Cash.Proof.aj _s19 _s46))) (Cash.Proof.both _s19 _s46 _s17 _s47 _s1 _s1 _s1 (Cash.Proof.cLeaf _s9 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.both _s15 _s39 _s12 _s38 _s1 _s1 _s1 (Cash.Proof.cLeaf (Cash.Proof.pre (Desk.ht x) (nat_lit 1) _s0) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true)) _s40 _s2) _s2)) (Cash.Proof.both _s20 _s13 _s17 _s47 _s27 _s50 _s57 (Cash.Proof.aj _s20 _s17) (Cash.Proof.right1 _s12 _s38 _s13 _s44 _s50 _s45 (Cash.Proof.aj _s12 _s44)) (Cash.Proof.aj _s27 _s50))) (Cash.Proof.negLE ℝ (pot s y) _s37 h_1)) (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _s7 _s56 _s55 (Cash.Proof.certify Cash.Proof.Kind.ge (OfNat.ofNat (nat_lit 0)) r _s7 (Cash.Proof.normSub r (OfNat.ofNat (nat_lit 0)) _s7 _s1 _s7 (Cash.Proof.normAtom r) (Cash.Proof.normNeg (OfNat.ofNat (nat_lit 0)) _s1 _s1 Cash.Proof.normZero _s2) (Cash.Proof.azr _s7)) (Kernel.nonneg h)) (Cash.Proof.certify Cash.Proof.Kind.ge _s42 (Desk.ht x) _s56 (Cash.Proof.normSub (Desk.ht x) _s42 _s15 _s53 _s56 (Cash.Proof.normAtom (Desk.ht x)) (Cash.Proof.normNeg _s42 _s54 _s53 (Cash.Proof.normAdd (Desk.ht y+r) _s41 (Cash.Proof.node _s7 _s13) _s48 _s54 (Cash.Proof.normAdd (Desk.ht y) r _s13 _s7 (Cash.Proof.node _s7 _s13) (Cash.Proof.normAtom (Desk.ht y)) (Cash.Proof.normAtom r) (Cash.Proof.ajs _s13 _s7)) (Cash.Proof.normSub (s*Desk.H x f) _s34 _s22 _s38 _s48 (Cash.Proof.normMul s (Desk.H x f) _s6 (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s5) _s22 (Cash.Proof.normAtom s) (Cash.Proof.normAtom (Desk.H x f)) (Cash.Proof.mLeaf (Cash.Proof.pre s (nat_lit 1) _s0) _s5 _s11 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.preL s _s0 _s5 _s5 (nat_lit 1) (Cash.Proof.epsL _s5)) (Eq.refl true))) (Cash.Proof.normNeg _s34 _s39 _s38 _s35 _s40) (Cash.Proof.aj _s22 _s38)) (Cash.Proof.both _s7 _s13 _s22 _s38 _s25 _s44 _s54 (Cash.Proof.ajs _s7 _s22) _s45 (Cash.Proof.aj _s25 _s44))) (Cash.Proof.both _s25 _s44 _s24 _s43 _s1 _s1 _s1 (Cash.Proof.both _s22 _s7 _s21 (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.pre r (nat_lit 1) _s0)) _s1 _s1 _s1 (Cash.Proof.cLeaf _s11 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.cLeaf (Cash.Proof.pre r (nat_lit 1) _s0) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true)) _s2) _s58 _s2)) (Cash.Proof.right1 _s24 _s43 _s15 _s49 _s56 (Cash.Proof.aj _s15 _s43) (Cash.Proof.aj _s24 _s49))) g) (Cash.Proof.right0 _s24 _s49 _s7 _s21 _s55 (Cash.Proof.right1 _s21 (Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.pre r (nat_lit 1) _s0)) _s7 _s1 _s21 (Cash.Proof.cLeaf (Cash.Proof.pre r (nat_lit 1) _s0) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.azr _s21)) (Cash.Proof.aj _s21 _s49))) (Cash.Proof.left1 _s27 _s50 _s55 _s21 _s29 (Cash.Proof.right1 _s21 _s49 _s50 _s1 _s21 (Cash.Proof.both _s12 _s44 _s15 _s43 _s1 _s1 _s1 (Cash.Proof.cLeaf (Cash.Proof.pre (Desk.ht x) (nat_lit 1) _s0) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) _s58 _s2) (Cash.Proof.azr _s21)) _s30)) (Cash.Proof.both _s26 _s22 _s27 _s21 _s1 _s1 _s1 (Cash.Proof.both _s18 _s19 _s20 _s17 _s1 _s1 _s1 (Cash.Proof.cLeaf _s8 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.cLeaf _s9 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) _s2) (Cash.Proof.cLeaf _s11 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true)) _s2)))
lemma H_pair {A B C:Type} (x:Desk P α)
  (f:α→A) (g:α→B) (h:α→C)
  (factor: ∀a b,g a= g b→h a=h b→f a= f b):
  x.H f≤x.H g+x.H h:=
 le_trans (x.ctx.ent_mono (fun _ _ e=>factor _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2))
  (x.ctx.ent_pair_le _ _)
def Sale (x:Desk P α) (f:α→I→𝓞 K) (s:ℝ) (k:ℕ)
  (p:Nat.Primes) (gain:FinEmb F p→ℝ):Prop:=
 ∀y,x.Carries id y id→ ∀(v:FinEmb F p) i,
  Local.AddBound y ⟨p,v⟩ k s (fun a=>f a i)
   (s*(finrank ℚ K*k*log p.val)-gain v)
def radix (ps:Finset Nat.Primes) (k:ℕ):ℕ:= ∏p∈ ps,p.val^k
lemma radix_pos (ps:Finset Nat.Primes) (k:ℕ):0<radix ps k:=
 Finset.prod_pos fun p _=>pow_pos p.property.pos _
lemma radix_coprime {ps:Finset Nat.Primes} {p} (h:p∉ ps) (k:ℕ):
  (p.val^k).Coprime (radix ps k):=
 Nat.Coprime.prod_right fun q hq=>
  ((Nat.coprime_primes p.property q.property).mpr (fun e=>
   h ((Subtype.ext e:p=q) ▸ hq))).pow _ _
variable (x:Desk P α) (f:α→I→𝓞 K) {s:ℝ} (hs:0≤ s)
 (ps:Finset Nat.Primes) (k:ℕ)
 (gain: ∀p,FinEmb F p→ℝ)
 (sale: ∀p∈ ps,Sale x f s k p (gain p))
include hs sale
lemma cuts_res:
  ∃y,x.Carries id y id∧y.H (mods (radix ps k) f)≤0∧
    pot s y≤ pot s x+Fintype.card I*
     (s*(finrank ℚ K*log (radix ps k))- ∑p∈ ps,𝔼 v,gain p v):=by
 induction ps using Finset.induction_on with
 | empty=>
  refine ⟨x, .refl _ _, ?_,by simp [radix]⟩
  simp only [radix,Finset.prod_empty]
  exact (x.ctx.ent_mono (fun _ _ _=>Subsingleton.elim ..)).trans
    (x.ctx.ent_const ()).le
 | @insert p ps hp ih=>
  obtain ⟨y,carry,hm,hy⟩:=ih (fun q h=>sale _ (Finset.mem_insert_of_mem h))
  obtain ⟨z,r,hz,_⟩:=Grading.reveal y (mods (p.val^k) f)
  rw [show radix (insert p ps) k= p.val^k*radix ps k from Finset.prod_insert hp]
  refine ⟨z,carry.trans hz.carry, ?_, ?_⟩
  · refine (H_pair z _ (mods (p.val^k) f) (mods (radix ps k) f)
     (fun a b h g=>funext fun i=>
      mod_mul (radix_coprime hp k) (congrFun h i) (congrFun g i))).trans ?_
    rw [hz.trivial,zero_add]
    exact (hz.dom.comp (mods (radix ps k) f)).le_ent.trans hm
  · refine (req_step (p:=p) hs hz).trans ?_
    have q:(𝔼 v:FinEmb F p,y.ctx.Q (some ⟨p,v⟩) 0 (Test.exact s (mods (p.val^k) f)))≤
      Fintype.card I*(s*(finrank ℚ K*k*log p.val)- 𝔼 v,gain p v):=by
     refine (Finset.expect_le_expect (fun v _=>
      grouped0 y ⟨p,v⟩ k s f _ (sale p (by simp) y carry v))).trans_eq ?_
     rw [←Finset.mul_expect,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
    rw [Finset.sum_insert hp,Nat.cast_mul,log_mul
     (by exact_mod_cast (pow_pos p.property.pos k).ne') (by exact_mod_cast (radix_pos ps k).ne'),
     Nat.cast_pow,log_pow]
    nlinarith
lemma cuts [Nonempty I] {B W:ℝ}
  (box: ∀a i σ, |har σ (f a i)| ≤B/2)
  (wide: ∃T,Safe K (radix ps k) T∧B+T≤exp W):
  ∃y,x.Carries id y id∧y.Vanish f∧y.H f=0∧
   pot s y≤ pot s x+Fintype.card I*
    (s*(finrank ℚ K*(W-rdLog K/2))- ∑p∈ ps,𝔼 v,gain p v):=by
 have:=x.finite
 have:=x.nonempty
 obtain ⟨T,hT,hw⟩:=wide
 obtain ⟨y,carry,hm,hy⟩:=cuts_res x f hs ps k gain sale
 obtain ⟨z,r,hz,_⟩:=Grading.reveal y f
 refine ⟨z,carry.trans hz.carry,hz.vanish,hz.trivial, ?_⟩
 have he:=(H_pair y f (mods (radix ps k) f) (highs (radix ps k) f) (fun _ _=>recover_many)).trans
  (add_le_add hm ((y.H_le _).trans (hT.box hw f box)))
 (simp only [pot] at*; nlinarith [hz.e,hz.ht',hz.nonneg])
end OAI.NumberTheory.RankCircuits.DES
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
structure Station (C:Costs S K) (α:Type) where
 Ω:Type
 [fin:Finite Ω]
 [inh:Nonempty Ω]
 reel:Reel C Ω α
 ready:reel.Ready
instance cabLaunchInst0041x1:(fun {t:Sort _} (_:t)=>t) (@Station.fin):= @Station.fin
instance cabLaunchInst0041x2:(fun {t:Sort _} (_:t)=>t) (@Station.inh):= @Station.inh
lemma Station.finite (x:Station C α):Finite α:=
 Finite.of_surjective _ x.ready.onto
lemma Station.nonempty (x:Station C α):Nonempty α:=
 Nonempty.map x.reel.port inferInstance
abbrev Reel.Ready.box [Finite Ω] [Nonempty Ω] {x:Reel C Ω α} (hx:x.Ready):Station C α:=
 ⟨Ω,x,hx⟩
structure Bundle (C:Costs S K) where
 α:Type
 st:Station C α
namespace Bundle
def prod (x y:Bundle C):Bundle C:=
 ⟨_,(x.st.ready.prod y.st.ready).box⟩
instance:Setoid (Bundle C) where
 r x y:= ∃e E,x.st.reel.Iso y.st.reel e E
 iseqv:=
  ⟨fun _=>⟨_,_,Reel.Iso.refl _⟩,
   by rintro _ _ ⟨_,_,h⟩;exact ⟨_,_,h.symm⟩,
   by rintro _ _ _ ⟨_,_,h⟩ ⟨_,_,g⟩;exact ⟨_,_,h.trans g⟩⟩
end Bundle
def Classes (C:Costs S K):=Quotient (α:=Bundle C) inferInstance
namespace Classes
def mk (b:Bundle C):Classes C:=Quotient.mk' b
lemma exists_rep (t:Classes C): ∃b,mk b= t:=Quotient.exists_rep _
lemma congr {x y:Bundle C} {e E} (i:x.st.reel.Iso y.st.reel e E):
 mk x= mk y:=Quotient.sound ⟨_,_,i⟩
instance:Zero (Classes C):=⟨mk ⟨_,Reel.ready_unit.box⟩⟩
instance:Add (Classes C):=
 ⟨Quotient.map₂ Bundle.prod (by
   rintro _ _ ⟨_,_,h⟩ _ _ ⟨_,_,k⟩
   exact ⟨_,_,h.prod k⟩)⟩
lemma zero_eq:(0:Classes C)= mk ⟨_,Reel.ready_unit.box⟩:=rfl
lemma add_eq (x y:Bundle C):mk x+mk y= mk (x.prod y):=rfl
lemma comm (a b:Classes C):a+b=b+a:=by
 obtain ⟨x,rfl⟩:=exists_rep a
 obtain ⟨y,rfl⟩:=exists_rep b
 rw [add_eq,add_eq]
 exact congr (Reel.prod_comm_iso x.st.reel y.st.reel)
lemma ident (a:Classes C):a+0=a:=by
 obtain ⟨x,rfl⟩:=exists_rep a
 rw [zero_eq,add_eq]
 exact congr (Reel.prod_unit_iso x.st.reel)
instance:AddCommMonoid (Classes C):={
 zero_add _:=(comm ..).trans (ident _)
,add_zero:=ident
,add_comm:=comm
,add_assoc a b c:=by
  obtain ⟨x,rfl⟩:=exists_rep a
  obtain ⟨y,rfl⟩:=exists_rep b
  obtain ⟨z,rfl⟩:=exists_rep c
  simp only [add_eq]
  exact congr (Reel.prod_assoc_iso x.st.reel y.st.reel z.st.reel)
 nsmul:=nsmulRec }
def budget:Classes C→ℝ:=
 Quotient.lift (fun x:Bundle C=>x.st.reel.budget) (by
  rintro x y ⟨_,_,i⟩
  exact i.budget y.st.ready.roll)
lemma budget_nonneg (a:Classes C):0≤a.budget:=by
 obtain ⟨x,rfl⟩:=exists_rep a
 exact x.st.ready.roll.budget_nonneg
def cap:Classes C→ℝ:=
 (Credit.exists_credit budget_nonneg).choose
lemma credit:Credit (budget (C:=C)) cap:=
 (Credit.exists_credit budget_nonneg).choose_spec
end Classes
namespace Reel
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x:Reel C Ω α} {y:Reel C Ω' β}
variable {T U:Config S K α}
namespace Ready
def cls (hx:x.Ready):Classes C:=Classes.mk ⟨_,hx.box⟩
lemma unit_cls:(ready_unit (C:=C)).cls=0:=rfl
lemma prod_cls (hx:x.Ready) (hy:y.Ready):
 (hx.prod hy).cls=hx.cls+hy.cls:=rfl
lemma iso_cls (hx:x.Ready) (hy:y.Ready) {e E} (i:x.Iso y e E):
 hx.cls=hy.cls:=Classes.congr i
lemma cls_budget (hx:x.Ready):hx.cls.budget=x.budget:=rfl
def cap (hx:x.Ready):=hx.cls.cap
lemma cap_nonneg (hx:x.Ready):0≤hx.cap:=Classes.credit.nonneg _
lemma cap_le (hx:x.Ready):hx.cap≤x.budget:=
 (Classes.credit.le _).trans hx.cls_budget.le
lemma cap_prod (hx:x.Ready) (hy:y.Ready):hx.cap+hy.cap≤(hx.prod hy).cap:=by
 unfold cap
 rw [prod_cls]
 exact Classes.credit.add _ _
lemma cap_iso (hx:x.Ready) (hy:y.Ready) {e E} (i:x.Iso y e E):hx.cap=hy.cap:=
 congrArg Classes.cap (iso_cls hx hy i)
lemma cap_mono (hx:x.Ready) (hy:y.Ready)
  (h: ∀{Ω₁ γ:Type} [Finite Ω₁] [Nonempty Ω₁] (z:Reel C Ω₁ γ),
   z.Ready→(x.prod z).budget≤(y.prod z).budget):
  hx.cap≤hy.cap:=by
 apply Classes.credit.mono
 intro t
 obtain ⟨z,rfl⟩:=Classes.exists_rep t
 change (hx.cls+z.st.ready.cls).budget≤(hy.cls+z.st.ready.cls).budget
 rw [←prod_cls, ←prod_cls,cls_budget,cls_budget]
 exact h _ z.st.ready
def ht (hx:x.Ready):=x.pot 0-hx.cap
lemma ht_nonneg (hx:x.Ready):0≤hx.ht:=
 sub_nonneg.mpr (hx.cap_le.trans (hx.roll.budget_le good_zero))
lemma ht_prod (hx:x.Ready) (hy:y.Ready):(hx.prod hy).ht≤hx.ht+hy.ht:=by
 unfold ht
 rw [hx.roll.pot_prod hy.roll, ←add_sub_add_comm]
 exact sub_le_sub le_rfl (hx.cap_prod hy)
lemma ht_iso (hx:x.Ready) (hy:y.Ready) {e E} (i:x.Iso y e E):hx.ht=hy.ht:=by
 unfold ht;rw [i.pot hy.roll,cap_iso hx hy i]
lemma tight (hx:x.Ready) (ε:ℝ) (hε:0< ε):
  ∃(n:ℕ) (z:Bundle C),0<n∧
   (n•hx.cls+z.st.ready.cls).budget<n*(hx.cap+ ε)+z.st.ready.cap:=by
 obtain ⟨n,t,p,h⟩:=Classes.credit.tight hx.cls ε hε
 obtain ⟨z,rfl⟩:=Classes.exists_rep t
 exact ⟨n,z,p,h⟩
end Ready
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
namespace Reel
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α} {M:ℝ→Reel C Ω α} {r:ℝ}
lemma Rail.suffix (h:Rail x M r) {T:Config S K α} (hT:T.Good):
  Rail (x.attach T)
   (fun a=>(M a).install (fun t=>Shot.scale t (x.tariff T))) r where
 zero:=by rw [h.zero];rfl
 onto:=h.onto
 pulse a:=(h.roll a).install_pulse (fun _ ht=>hT.scale ht)
  ((eventually_ge_atTop 0).mono fun _ ht=>
   (h.price a _ (hT.scale ht)).trans (h.stock.scale hT ht))
 ported a:=(h.ported a).install _
 joined a b:=(h.joined a b).install fun _ _ hs ht=>Shot.Adv.along _ hs ht
 scaled hp a:=(h.scaled hp a).install fun _ ht=>(Shot.scale_scale hp ht).symm
 q a s:=by
  rw [install_shot,attach_shot,Shot.q_add,Shot.q_add,Shot.q_pull,Shot.q_pull,h.q,add_right_comm]
lemma Rail.rebase (h:Rail x M r) {f:α→β} (hf:Function.Surjective f)
  (d:ℝ→Clock→ℝ) (hl: ∀a,Light (d a))
  (hp: ∀a,((M a).rebase f (d a)).Ported)
  (ha: ∀a b s t,d (a+b) (s+t)=d a s+d b t)
  (hh: ∀p a s,d (p*a) (p•s)= p*d a s):
  Rail (x.rebase f (d 0)) (fun a=>(M a).rebase f (d a)) r where
 zero:=by rw [h.zero]
 onto:=hf.comp h.onto
 pulse a:=(h.pulse a).rebase _ (hl a)
 ported:=hp
 joined a b:=(h.joined a b).rebase _ (ha a b)
 scaled ht a:=(h.scaled ht a).rebase _ (hh _ _)
 q:=h.q
def residual (x:Reel C Ω α) (f:α→β):=
 x.attach (send 1 f)
lemma Stock.residual (hx:x.Stock) (f:α→β):
  (x.residual f).Stock:=
 hx.attach good_send
@[simp] lemma residual_port {f:α→β}:
 (x.residual f).port=x.port:=rfl
lemma residual_cfg (f:α→β) {s:Clock} (hs:0≤ s.now):
  ((x.residual f).shot s).cfg=
   (x.shot s.rest).cfg+send s.now (f∘x.port):=by
 rw [residual,attach_cfg,scale_send hs,mul_one,pull_send]
section Line
private def script (x:Reel C Ω α) (f:α→β) (b t:ℝ):Shot C α:=
 ⟨shift b (scale t (send 1 f)),(t+b)*x.H f⟩
variable (f:α→β)
private lemma script_cfg (b:ℝ) {t:ℝ} (ht:0≤ t):
  (script x f b t).cfg= send (t+b) f:=by
 rw [script]
 dsimp
 rw [scale_send ht,mul_one,shift_send]
private lemma script_zero (t:ℝ):
   script x f 0 t= Shot.scale t (x.tariff (send 1 f)):=by
 apply Shot.ext
 · exact shift_zero
 · exact congrArg (· *x.H f) (add_zero t)
private lemma Rail.edge (h:Rail x M r) (k:ℝ):
   Rail (x.residual f)
     (fun a=>(M a).install (script x f (k*a))) (r+k*x.H f):=by
 refine ⟨?_,h.onto,?_,fun a=>(h.ported a).install _,?_,?_,?_⟩
 · rw [h.zero,mul_zero,funext (script_zero (x:=x) f)]
   rfl
 · intro a
   apply (h.roll a).install_pulse
   · intro t ht
     rw [script_cfg _ _ ht]
     exact good_send
   · filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (-(k*a))] with t ht ht'
     rw [script_cfg _ _ ht,h.price _ _ good_send]
     exact h.stock.send_price _ (neg_le_iff_add_nonneg.mp ht')
 · intro a b
   rw [mul_add]
   refine (h.joined a b).install fun s t hs ht=> ?_
   exact ⟨(Push.along _ hs ht).shift _ _,by simp only [script];ring⟩
 · intro p hp a
   refine (h.scaled hp a).install fun t ht=> ?_
   apply Shot.ext
   · simp only [script,Shot.cfg_scale]
     rw [mul_left_comm k p,scale_shift,scale_scale hp ht]
   · simp only [script,Shot.q_scale];ring
 · intro a s
   simp only [install_shot,script,Shot.q_add,Shot.q_pull,h.q,residual,attach_q,H]
   ring
lemma Ready.residual_result (hx:x.Ready):
  (x.residual f).Ready∧(x.residual f).e=x.e-x.H f:=by
 obtain ⟨L,h⟩:=hx.mobile
 have b:(x.residual f).Behind:=by
  unfold residual attach
  apply hx.behind.install
 have rail:=h.toRail.edge f (-1)
 have m:Mobile (x.residual f)
   (fun a=>(L a).install (script x f ((-1)*a))) (x.e-x.H f):=by
  refine ⟨by simpa only [sub_eq_add_neg,neg_one_mul] using rail,?_⟩
  intro a ha
  filter_upwards [rest_tendsto.eventually (h.slide ha)] with s hs
  rw [install_shot,Shot.cfg_add,Shot.cfg_pull,residual_port,
   residual,attach_cfg,h.port,map_add,add_right_comm _ _ (send _ _)]
  rw [←pull_shift,neg_one_mul]
  exact hs.add_right _
 exact ⟨m.ready b,m.entropy⟩
end Line
def flight (x:Reel C Ω α) (f:α→β) (T:Config S K α):=
 ((x.residual f).attach T).rebase f (fun s=> -s.rest.now)
variable {T:Config S K α} {f:α→β}
@[simp] lemma flight_port:(x.flight f T).port= f∘x.port:=rfl
lemma flight_shot (s:Clock):
 (x.flight f T).shot s=
  Shot.shift (-s.rest.now) (((x.residual f).attach T).shot s):=rfl
lemma flight_cfg {s:Clock} (hs:0≤ s.rest.now):
  ((x.flight f T).shot s).cfg=
   shift (-s.rest.now)
    ((x.shot s.rest.rest).cfg+pull x.port (scale s.now T))
   +send 0 (f∘x.port):=by
 rw [flight_shot,Shot.cfg_shift,attach_cfg,residual_cfg f hs,residual_port,
  (add_right_comm),map_add,shift_send,add_neg_cancel]
lemma Stock.flight_behind (hx:x.Stock) (f:α→β) (T:Config S K α):
  (x.flight f T).Behind:=by
 apply behind_of_full
 intro a
 filter_upwards [rest_tendsto.eventually (eventually_ge (cons (-a) 0))] with s hs
 rw [Clock.le_iff,now_cons,rest_cons] at hs
 refine ⟨-s.rest.now,by linarith only [hs.1],?_⟩
 rw [flight_port,flight_shot,Shot.cfg_shift,attach_cfg,Reel.residual,attach_cfg]
 have k:=(hx.ported hs.2).comp f
 rw [show S.core (-s.rest.now)= Scene.shift (-s.rest.now) 0 by
  rw [←Scene.core_zero,Scene.shift_core,zero_add]]
 exact k.add.add.shift _
section
private def extending (x:Reel C Ω α) (f:α→β) (T:Config S K α)
  (a:ℝ):Reel C Ω α:=
 (x.install (script x f a)).install
  (fun t=>Shot.scale t ((x.residual f).tariff T))
private def rear (a:ℝ) (s:Clock):= -(s.rest.now+a)
private def soaring (x:Reel C Ω α) (f:α→β) (T:Config S K α)
  (a:ℝ):Reel C Ω β:=
 (extending x f T a).rebase f (rear a)
private lemma soaring_cfg (a:ℝ) {s:Clock} (hs:0≤ s.rest.now):
  ((soaring x f T a).shot s).cfg=
   shift (-(s.rest.now+a))
    ((x.shot s.rest.rest).cfg+pull x.port (scale s.now T))
   +send 0 (f∘x.port):=by
 simp only [soaring,rear,extending,rebase_shot,install_shot,install_port,
  Shot.cfg_shift,Shot.cfg_add,Shot.cfg_pull,Shot.cfg_scale,tariff]
 rw [script_cfg _ _ hs,pull_send,add_right_comm,map_add,shift_send,add_neg_cancel]
lemma Stock.flight_result (hx:x.Stock) (hf:Function.Surjective f) (hT:T.Good):
   (x.flight f T).Ready∧(x.flight f T).e=x.H f:=by
 have line:Rail ((x.residual f).attach T) (extending x f T) (x.H f):=by
   unfold extending
   simpa only [one_mul,zero_add] using (hx.rail.edge f 1).suffix hT
 have ported (a:ℝ):(soaring x f T a).Ported:=by
   intro s hs
   rw [parts_nonneg,parts_nonneg (x:=s.rest)] at hs
   rw [soaring_cfg _ hs.2.1]
   exact holds_record.add_left
 have rail:Rail (x.flight f T) (soaring x f T) (x.H f):=by
   rw [flight,←show rear 0=(fun s=> -s.rest.now) by ext;simp [rear]]
   exact line.rebase hf rear (fun a=> .step fun _=> .step fun t=> .const (-(t+a))) ported
     (by intros;simp only [rear,rest_add,now_add];ring)
     (by intros;simp only [rear,rest_smul,now_smul];ring)
 suffices m:Mobile (x.flight f T) (soaring x f T) (x.H f) from
   ⟨m.ready (hx.flight_behind f T),m.entropy⟩
 refine ⟨rail,?_⟩
 intro a ha
 filter_upwards [rest_tendsto.eventually (eventually_ge 0)] with s hs
 rw [parts_nonneg] at hs
 rw [soaring_cfg _ hs.1,flight_cfg hs.1,flight_port,map_add (shift (-a)),
   shift_shift, ←neg_add,shift_send,zero_add,
   (add_right_comm) _ (send (-a) _) (send 0 _)]
 apply RD.cert
 apply RD.between (a:= -(s.rest.now+a)) (b:=0)
 · rw [show S.core (-(s.rest.now+a))= Scene.shift (-(s.rest.now+a)) 0 by
     rw [←Scene.core_zero,Scene.shift_core,zero_add]]
   exact ((RD.holds ((hx.ported hs.2).comp f)).add.shift _).add
 · exact RD.record_self.add_left
 · exact neg_le_neg (le_add_of_nonneg_left hs.1)
 · exact neg_nonpos.mpr ha
end
lemma Stock.flight_base (hx:x.Stock) (hf:Function.Surjective f) (hT:T.Good)
  (v:Flavor K):
  (x.flight f T).price v 0=((x.residual f).attach T).price v 0:=by
 unfold flight
 apply ((hx.residual f).attach hT).roll.rebase_base
 exact (hx.flight_result hf hT).1.roll
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open OAI.NumberTheory.RankCircuits.Flow (Test Read)
variable {P:OAI.NumberTheory.RankCircuits.Flow.Ports} {v:Flavor K}
structure Query (P:OAI.NumberTheory.RankCircuits.Flow.Ports) (α:Type) where
 d:ℝ
 l:P.Label
 f:α→P.Val l
abbrev Tape (P:OAI.NumberTheory.RankCircuits.Flow.Ports) (α:Type):=Multiset (Query P α)
namespace Tape
def pull (g:β→α):Tape P α →+Tape P β where
 toFun:=Multiset.map (fun q=>⟨q.d,q.l,q.f∘g⟩)
 map_zero' :=rfl
 map_add' _ _:=Multiset.map_add _ _ _
def prod (w:Tape P α) (u:Tape P β):Tape P (α× β):=
 pull Prod.fst w+pull Prod.snd u
abbrev read (d:ℝ) (l:P.Label) (f:α→P.Val l):Tape P α:={⟨d,l,f⟩}
inductive Mix (s:ℝ):Tape P α→Tape P α→Tape P α→Prop where
 | refl (w):Mix s w w w
 | add {w₁ w₂ w₃ u₁ u₂ u₃}:
  Mix s w₁ w₂ w₃→Mix s u₁ u₂ u₃→Mix s (w₁+u₁) (w₂+u₂) (w₃+u₃)
 | read (d e:ℝ) (l:P.Label) (f:α→P.Val l):
  Mix s (read d l f) (read e l f) (read ((1-s)*d+s*e) l f)
lemma pull_mem (w:Tape P α) (g:β→α) (q:Query P β):
  q∈ pull g w↔ ∃t∈w,(⟨t.d,t.l,t.f∘g⟩:Query P β)=q:=
 Multiset.mem_map
lemma pull_read (g:β→α) (d l f):
 pull g (read (P:=P) d l f)=read d l (f∘g):=rfl
lemma pull_pull {w:Tape P α} (f:β→α) (g:Ω→β):
  pull g (pull f w)= pull (f∘g) w:=
 Multiset.map_map _ _ _
lemma Mix.pull {s} {w₁ w₂ w₃:Tape P α} (h:Mix s w₁ w₂ w₃) (g:β→α):
  Mix s (pull g w₁) (pull g w₂) (pull g w₃):=by
 induction h with
 | refl=>exact .refl _
 | add _ _ a b=>simpa using a.add b
 | read d e l f=>exact .read d e l (f∘g)
end Tape
structure Legit (h:ℝ) (x:Config S K α) (w:Tape P α):Prop where
 valid:x.Valid
 held: ∀q∈w,x.Holds (S.core h) q.f
structure Lab (C:Costs S K) (v:Flavor K) (P:OAI.NumberTheory.RankCircuits.Flow.Ports) where
 cost {α:Type} [Finite α] [Nonempty α]:
  ℝ→ Config S K α→Tape P α→ℝ
 base {α:Type} [Finite α] [Nonempty α] (h) {x:Config S K α} (hx:x.Valid):
  cost h x 0=C.cost v x
 prod {α β:Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
  {h} {x:Config S K α} {w} (hx:Legit h x w)
  {y:Config S K β} {u} (hy:Legit h y u):
  cost h (x.prod y) (w.prod u)=cost h x w+cost h y u
 pull {α β:Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
  {h} {x:Config S K α} {w} (hx:Legit h x w) (e:β≃ α):
  cost h (Config.pull e x) (Tape.pull e w)=cost h x w
 mono {α:Type} [Finite α] [Nonempty α]
  {h} {x y:Config S K α} {w u} (hx:Legit h x w) (hy:Legit h (x+y) (w+u)):
  cost h x w≤cost h (x+y) (w+u)
 free {α:Type} [Finite α] [Nonempty α]
  {h} {x:Config S K α} {w} (hx:Legit h x w)
  {p:S.Site} {A:Type} {f:α→A} (hp:x.Holds p f):
  cost h (x+record p f) w=cost h x w
 convex {α:Type} [Finite α] [Nonempty α]
  {h} {x y z:Config S K α} {w u r}
  (hx:Legit h x w) (hy:Legit h y u) (hz:Legit h z r)
  {s:ℝ} (hs:s∈ Set.Icc 0 1) (mix:Mix s x y z) (tm:Tape.Mix s w u r):
  cost h z r≤(1-s)*cost h x w+s*cost h y u
 anchor {α:Type} [Finite α] [Nonempty α]
  {h k} {x:Config S K α} {w} (hx:Legit h x w) (hy:Legit k x w):
  cost h x w=cost k x w
 exact {α:Type} [Finite α] [Nonempty α]
  {h} {x:Config S K α} {w} (hx:Legit h x w)
  {d:ℝ} {l:P.Label} {f:α→P.Val l}
  (ha:x.Holds (S.core h) f) (hd:x.Holds (S.core d) f):
  cost h x (w+Tape.read d l f)≤cost h x w
 shallow {α:Type} [Finite α] [Nonempty α]
  {h} {x:Config S K α} {w} (hx:Legit h x w)
  {d e:ℝ} {l:P.Label} {f:α→P.Val l}
  (hf:(⟨e,l,f⟩:Query P α)∈w) (hde:d≤e):
  cost h x (w+Tape.read d l f)≤cost h x w
 diff {α:Type} [Finite α] [Nonempty α]
  {h} {x:Config S K α} {w} (hx:Legit h x w)
  {d:ℝ} {l:P.Label} {f g:α→P.Val l}
  (hf:(⟨d,l,f⟩:Query P α)∈w) (hg:(⟨d,l,g⟩:Query P α)∈w):
  cost h x (w+Tape.read d l (f-g))≤cost h x w
namespace Legit
omit [NumberField K]
variable {h:ℝ} {x y:Config S K α} {w u:Tape P α}
lemma add_cfg (a:Legit h x w) (hy:y.Good):Legit h (x+y) w:=
 ⟨a.valid.add hy,fun q hq=>(a.held q hq).add⟩
lemma left (a:Legit h x (w+u)):Legit h x w:=
 ⟨a.valid,fun q hq=>a.held q (Multiset.mem_add.mpr (.inl hq))⟩
lemma right (a:Legit h x (w+u)):Legit h x u:=
 ⟨a.valid,fun q hq=>a.held q (Multiset.mem_add.mpr (.inr hq))⟩
end Legit
namespace Lab
variable [Finite α] [Nonempty α] {h:ℝ} {x y:Config S K α} {w u:Tape P α}
 (L:Lab C v P)
lemma mono_cfg (hx:Legit h x w) (hy:y.Good):
  L.cost h x w≤L.cost h (x+y) w:=by
 simpa using L.mono hx (y:=y) (u:=0) (by simpa using hx.add_cfg hy)
lemma mono_tape (hx:Legit h x (w+u)):L.cost h x w≤L.cost h x (w+u):=by
 simpa using L.mono hx.left (y:=0) (u:=u) (by simpa using hx)
lemma chord (h:ℝ) (w:Tape P α):
  ChordCompatible (fun x=>Legit h x w) (fun x=>L.cost h x w) where
 valid:=Legit.add_cfg
 mono:=L.mono_cfg
 free hx hp:=L.free hx hp
 convex x y z s m:=L.convex x y z s m (.refl _)
lemma same (hx:Legit h x w) (hy:Legit h y w) (m:Match x y):
  L.cost h x w=L.cost h y w:=
 m.eq_of (L.chord h w) hx hy
end Lab
def simpleLab (C:Costs S K) (v:Flavor K):Lab C v plain where
 cost _ x _:=C.cost v x
 base _ _ _:=rfl
 prod hx _ _ hy:=C.prod v hx.valid hy.valid
 pull hx e:=C.pull v hx.valid e
 mono hx hy:=C.mono v hx.valid (good_add.mp hy.valid.good).2
 free hx _ _ _ hp:=C.free v hx.valid hp
 convex hx hy _ _ hs m _:=C.convex v hx.valid hy.valid hs m
 anchor _ _:=rfl
 exact _ _ _ _ _ _:=le_rfl
 shallow _ _ _ _ _ _ _:=le_rfl
 diff _ _ _ _ _ _ _:=le_rfl
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Real Square Module
variable {L:Type}
def Trim (k:Kit K) (w:ℝ) (f:α→L→𝓞 K):Prop:=
 ∀a i, |(k.coord L (f a) i:ℝ)| ≤exp w
variable {k:Kit K} {f:α→L→𝓞 K} {w:ℝ}
set_option maxHeartbeats 500000 in
lemma Trim.width (h:Trim k w f) (i:L):Width (fun a=>f a i) (k.surcharge+w):=
 by
  intro σ a
  refine k.size_fwd (w:=w) (x:=f a i) ?_ σ
  intro j
  have e:k.b.equivFun (f a i) j=k.b.repr (f a i) j:=
   congrFun (k.b.equivFun_apply (f a i)) j
  rw [←e]
  exact h a (i,j)
section
variable {I:Type} (s:I→Stamp) (n:ℕ)
def profiles (ij:I×Gal(K/ℚ)):=entry n (s ij.1) ij.2
lemma sep_profiles (h: ∀i j,i≠j→(s i).b≤(s j).a∨(s j).b≤(s i).a):
  Separate (profiles (K:=K) s n):=by
 rintro ⟨i,a⟩ ⟨j,b⟩ h' (e:a=b)
 subst b
 rw [Set.disjoint_left]
 intro x (hx:(s i).a<x∧x<(s i).b) (hy:(s j).a<x∧x<(s j).b)
 rcases h i j (fun e=>h' (by rw [e])) with l|l<;>linarith
lemma ell_le (s:Stamp):s.ell≤1:=
 (Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos)).trans
  (by linarith [((div_le_iff₀ s.pos).mpr s.b_le)])
variable [Fintype I] [IsGalois ℚ K]
lemma sum_aut (g:I→ℝ):wt K* ∑i:I×Gal(K/ℚ),g i.1= ∑i,g i:=by
 have pos:0<(finrank ℚ K:ℝ):=Nat.cast_pos.mpr Module.finrank_pos
 simp [wt,Fintype.sum_prod_type, ←Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
  ←Finset.mul_sum,pos.ne']
lemma ell_profiles:
  ell (profiles (K:=K) s n)= ∑i,(s i).m n*(s i).ell:=
 sum_aut (K:=K) (fun i=>(s i).m n*(s i).ell)
lemma breadth_profiles:
  breadth (profiles (K:=K) s n)= ∑i,((s i).m n:ℝ):=
 sum_aut (K:=K) (fun i=>(s i).m n)
lemma target_profiles:
  n*(∑i,(s i).t*(s i).ell)≤ell (profiles (K:=K) s n):=by
 rw [Finset.mul_sum,ell_profiles]
 apply Finset.sum_le_sum
 intro i _
 rw [←mul_assoc]
 exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (s i).ell_pos.le
lemma ell_le_breadth_profiles:
  ell (profiles (K:=K) s n)≤breadth (profiles (K:=K) s n):=by
 rw [ell_profiles,breadth_profiles]
 exact Finset.sum_le_sum fun i _=>mul_le_of_le_one_right (by positivity) (ell_le _)
lemma breadth_le_profiles {b:ℝ} (bound: ∀i,(s i).t≤b):
  breadth (profiles (K:=K) s n)≤Nat.card I*(n*b+1):=by
 rw [breadth_profiles,show Nat.card I*(n*b+1)= ∑_i:I,(n*b+1) by simp [mul_add]]
 refine Finset.sum_le_sum fun i _=> ?_
 apply le_trans (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (s i).t_pos.le)).le
 gcongr
 exact bound i
variable [Fintype L] [Harvest P]
def slush (n b d w overhead:ℝ):=
 overhead+100*log (4+(overhead+w)+2*(d*(n*b+1)))
lemma ceiling (x:Desk P α)
   (sep: ∀i j,i≠j→(s i).b≤(s j).a∨(s j).b≤(s i).a)
   {b:ℝ} (bound: ∀i,(s i).t≤b)
   (hw:0≤w) (trim:Trim k w f)
   (tag: ∀i σ j,x.Tagged (entry n (s i) σ) (fun a=>f a j)):
   x.H f≤ finrank ℚ K*(Nat.card L:ℝ)*
     (max 0 (w-n* ∑i,(s i).t*(s i).ell)+slush n b (Nat.card I) w k.surcharge):=by
 rw [mul_assoc,Nat.card_eq_fintype_card (α:=L),
   ←inv_mul_le_iff₀ (Nat.cast_pos.mpr (Module.finrank_pos (R:=ℚ) (M:=K)))]
 apply (Harvest.low x _ (sep_profiles s n sep) f (fun _=>tag _ _) _
   (add_nonneg k.surcharge_nonneg hw) trim.width).trans
 gcongr 1
 have surv:=k.surcharge_nonneg
 have low:=target_profiles (K:=K) s n
 have e:=ell_le_breadth_profiles (K:=K) s n
 have r:=breadth_le_profiles (K:=K) s n bound
 have nn:0≤ell (profiles (K:=K) s n):=by
   rw [ell_profiles]
   exact Finset.sum_nonneg fun i _=>mul_nonneg (by positivity) (s i).ell_pos.le
 rw [slush,←add_assoc (max _ _) k.surcharge]
 apply add_le_add
 · rw [←max_add_add_right]
   gcongr 1<;>linarith
 · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by norm_num)
end
end OAI.NumberTheory.RankCircuits.Frost
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Real Square
def chunk (m:ℕ) (b:ℝ) (n:ℤ):ZMod (Tin.side (b-log m)):=
 (n/(m:ℤ):ℤ)
lemma chunk_sep {m:ℕ} (hm:0< m) {b:ℝ} {i j:ℤ}
  (d: |(i:ℝ)-j| <exp b) (e:chunk m b i=chunk m b j)
  (h:(i:ZMod m)=j):i=j:=by
 have p:(0:ℝ)< m:=Nat.cast_pos.mpr hm
 have eq:i % m=j % m:=(ZMod.intCast_eq_intCast_iff ..).mp h
 have step:i-j=(i/m-j/m)*(m:ℤ):=by
  linarith [Int.emod_add_mul_ediv i m,Int.emod_add_mul_ediv j m]
 have dv: |((i/m:ℤ):ℝ)-(j/m:ℤ)| <exp (b-log m):=by
  rw [exp_sub,exp_log p,lt_div_iff₀ p, ←abs_of_pos p, ←abs_mul]
  have this:=congrArg (fun n:ℤ=>(n:ℝ)) step
  push_cast at this
  rwa [←this]
 rw [Tin.mod_inj (dv.trans_le (Tin.side_lo _)) e] at step
 simpa [sub_eq_zero] using step
lemma log_side_fine {w g:ℝ} (h:g≤w):log (Tin.side w)≤w+exp (-g):=by
 rw [log_le_iff_le_exp (Nat.cast_pos.mpr (Tin.side_pos _)),exp_add]
 apply (Tin.side_hi w).le.trans
 apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos w).le)
 rw [mul_add,mul_one,add_comm _ (exp w),←exp_add]
 gcongr
 exact one_le_exp_iff.mpr (by linarith)
variable [Grading P]
lemma range_size [Finite A] (x:Desk P α) (f:α→A):x.H f≤log (Nat.card A):=by
 have:=x.finite
 have:=x.nonempty
 exact (x.H_le f).trans (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
  (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective)))
lemma chunk_cost [Finite β] (x:Desk P α) {w g:ℝ} (m:ℕ) (h:g≤w-log m)
  (f:α→β→ℤ):
  x.H (fun a i=>chunk m (w+exp (-g)) (f a i))
   ≤Nat.card β*(w-log m+2*exp (-g)):=by
 apply (range_size ..).trans
 rw [Nat.card_fun,Nat.card_zmod,Nat.cast_pow,log_pow]
 gcongr
 exact (log_side_fine (g:=g) (by linarith [exp_pos (-g)])).trans_eq (by ring)
open Flow (Test)
lemma exact_sequence (x:Desk P α) (v:Option P.flow.V)
   {h:ℝ} (hh:0≤h)
   {I:Type} [Fintype I] (f:α→A) (g:α→B) (r:I→α→β) {q:ℝ}
   (det: ∀a b,g a= g b→(∀i,r i a=r i b)→f a= f b)
   (cost: ∀i t,
     x.ctx.Q v 0 (t+Test.exact h (r i))≤x.ctx.Q v 0 t+q):
   x.ctx.Q v 0 (Test.exact h f)≤h*x.H g+Nat.card I*q:=by
 classical
 have series (s:Finset I):
     x.ctx.Q v 0 (Test.exact h g+ ∑i∈ s,Test.exact h (r i))≤h*x.H g+s.card*q:=by
   induction s using Finset.induction_on with
   | empty=>simpa using Flow.Laws.aligned x.ctx v h hh g
   | @insert i s hi ih=>
     rw [Finset.sum_insert hi,add_comm _ (∑_∈ s,_), ←add_assoc,
      Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      ←add_assoc _ (_*q)]
     exact (cost ..).trans (add_le_add ih le_rfl)
 rw [Nat.card_eq_fintype_card,←Finset.card_univ]
 refine (x.ctx.Q_mono _ _ (Test.exact_le.mpr ?_)).trans (series _)
 intro a b e
 refine det a b ?_ ?_
 · exact Test.exact_le.mp Test.fst_le e
 · intro i
   exact Test.exact_le.mp ((Test.le_sum (T:=fun i=>Test.exact h (r i)) (Finset.mem_univ i)).trans Test.snd_le) e
end OAI.NumberTheory.RankCircuits.Frost
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
def dust:=exp (-2*s.g)
lemma dust_pos:0< s.dust:=exp_pos _
lemma dust_small:s.dust≤1/1000:=by
 have h:1000*exp (-2*s.g)≤1:=soak_one (by linarith [s.huge])
 unfold dust;linarith
def mesh:=if s.soft then s.dust else 1/1000
lemma mesh_ge:s.dust≤ s.mesh:=by
 unfold mesh
 split
 · exact le_rfl
 · exact s.dust_small
lemma mesh_le:s.mesh≤1/1000:=by
 unfold mesh
 split
 · exact s.dust_small
 · exact le_rfl
lemma mesh_pos:0< s.mesh:=s.dust_pos.trans_le s.mesh_ge
structure Spot where
 x:ℝ
 lo: -log s.A≤x
 hi:x≤log s.A
 r:ℝ
 ge:s.dust≤r
 le:r≤ s.mesh
def central:s.Spot:=
 ⟨0,neg_nonpos.mpr (log_nonneg s.hA),log_nonneg s.hA,s.dust,le_rfl,s.mesh_ge⟩
def samples:= ⌊2*log s.A/s.mesh⌋₊ +1
lemma sample_bound:(⌊2*log s.A/s.mesh⌋₊ :ℝ)≤2*log s.A/s.mesh:=
 Nat.floor_le (div_nonneg (by linarith [log_nonneg s.hA]) s.mesh_pos.le)
def sample (i:Fin s.samples):s.Spot where
 x:= -log s.A+i.val*s.mesh
 lo:=le_add_of_nonneg_right (mul_nonneg (by positivity) s.mesh_pos.le)
 hi:=by
  have h:(i.val:ℝ)≤2*log s.A/s.mesh:=by
   apply le_trans _ s.sample_bound
   exact_mod_cast Nat.le_of_lt_succ i.isLt
  rw [le_div_iff₀ s.mesh_pos] at h
  linarith
 r:=s.mesh
 ge:=s.mesh_ge
 le:=le_rfl
lemma cover {u:ℝ} (h:1/s.A≤u) (h' :u≤ s.A):
  ∃i, |log u-(s.sample i).x| ≤(s.sample i).r:=by
 rw [one_div] at h
 have pos:=inv_pos.mpr s.A0
 have hlu:=log_le_log pos h
 rw [log_inv] at hlu
 let y:=(log u+log s.A)/s.mesh
 have hi: ⌊y⌋₊ < s.samples:=by
  apply Nat.lt_succ_of_le
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right (by linarith [log_le_log (pos.trans_le h) h']) s.mesh_pos.le
 have hlo:=(le_div_iff₀ s.mesh_pos).mp
  (Nat.floor_le (show 0≤y from div_nonneg (by linarith) s.mesh_pos.le))
 have hup:=(div_lt_iff₀ s.mesh_pos).mp (Nat.lt_floor_add_one y)
 refine ⟨⟨_,hi⟩, ?_⟩
 rw [abs_le]
 dsimp [sample]
 constructor<;>linarith [s.mesh_pos]
lemma samples_count:s.samples*s.mesh≤3*s.A:=by
 unfold samples
 push_cast
 have h:=(le_div_iff₀ s.mesh_pos).mp s.sample_bound
 linarith [log_le_sub_one_of_pos s.A0,s.mesh_le,s.hA]
lemma samples_all:(s.samples:ℝ)≤exp (3*s.g):=by
 rw [←mul_le_mul_iff_left₀ s.dust_pos]
 have h:=(mul_le_mul_of_nonneg_left s.mesh_ge (Nat.cast_nonneg s.samples)).trans s.samples_count
 apply h.trans
 rw [dust, ←exp_add]
 linarith [add_one_le_exp (3*s.g+ -2*s.g),s.hg,s.largeC,s.hA]
lemma samples_hard (h:s.soft= false):(s.samples:ℝ)≤3000*s.A:=by
 have:=s.samples_count
 rw [show s.mesh=1/1000 by simp [mesh,h]] at this
 linarith
def floor:=s.a/(4*s.A)
lemma floor_pos:0< s.floor:=div_pos s.a0 (by linarith [s.A0])
lemma floor_ge:s.a/s.C≤ s.floor:=
 div_le_div_of_nonneg_left s.a0.le (by linarith [s.A0]) (by linarith [s.largeC,s.A0])
namespace Spot
variable {s} (p:s.Spot) (b:Band)
lemma pos:0< p.r:=s.dust_pos.trans_le p.ge
lemma tiny:p.r≤1/1000:=p.le.trans s.mesh_le
def band:Band where
 a:=exp (p.x-2*p.r)*b.a
 b:=exp (p.x+2*p.r)*b.b
 pos:=mul_pos (exp_pos _) b.pos
 lt:=mul_lt_mul'' (exp_lt_exp.mpr (by linarith [p.pos])) b.lt (exp_pos _).le b.pos.le
lemma width:(p.band b).ell=b.ell+4*p.r:=by
 rw [Band.ell_eq,Band.ell_eq]
 simp only [band]
 rw [log_mul (exp_pos _).ne' b.pos'.ne',log_mul (exp_pos _).ne' b.pos.ne',log_exp,log_exp]
 ring
variable {b}
lemma lower (hb:Fit s.a b):s.floor≤(p.band b).a:=by
 have hl:exp (-(2*p.r))≥1/2:=by
  linarith [add_one_le_exp (-(2*p.r)),p.tiny]
 have hx:(s.A)⁻¹≤exp p.x:=by
  simpa [exp_neg,exp_log s.A0] using exp_le_exp.mpr p.lo
 have ha:=s.a0
 have hA:=s.A0
 calc
  s.floor=(s.A⁻¹*(1/2))*(s.a/2):=by unfold floor;field_simp;ring
  _≤exp p.x*exp (-(2*p.r))*b.a:=by
   gcongr
   exact hb.lower
  _=_:=by rw [←exp_add];rfl
lemma upper (hb:Fit s.a b):(p.band b).a≤ s.C*s.a:=by
 have hx:exp (p.x-2*p.r)≤ s.A:=
  (le_log_iff_exp_le s.A0).mp (by linarith [p.pos,p.hi])
 calc
  _≤ s.A*(2*s.a):=
   mul_le_mul hx (b.lt.le.trans hb.upper) b.pos.le s.A0.le
  _≤_:=by
   rw [←mul_assoc]
   exact mul_le_mul_of_nonneg_right (by linarith [s.largeC,s.A0]) s.a0.le
lemma expansion:exp (4*p.r)≤1+8*p.r:=by
 have h:=add_one_le_exp (-(4*p.r))
 rw [exp_neg, ←one_div,le_div_iff₀ (exp_pos _)] at h
 apply le_of_mul_le_mul_left _ (show 0< -(4*p.r)+1 by linarith [p.tiny])
 nlinarith [p.tiny,p.pos]
lemma ratio (hb:Fit s.a b):(p.band b).b≤2*(p.band b).a:=by
 calc
  _=exp (4*p.r)*(exp (p.x-2*p.r)*b.b):=by
   rw [←mul_assoc, ←exp_add,show 4*p.r+(p.x-2*p.r)= p.x+2*p.r by ring];rfl
  _≤(20/17)*(exp (p.x-2*p.r)*((17/10)*b.a)):=by
   have:=b.pos'
   gcongr
   · linarith [p.expansion,p.tiny]
   · exact hb.ratio
  _=_:=by simp only [band];ring
lemma gap (hb:Fit s.a b):s.dust*s.floor≤(p.band b).b-(p.band b).a:=by
 rw [le_sub_iff_add_le]
 calc
  _≤exp (4*p.r)*(p.band b).a:=by
   have h:s.dust≤exp (4*p.r)-1:=by linarith [p.ge,p.pos,add_one_le_exp (4*p.r)]
   have:=mul_le_mul h (p.lower hb) s.floor_pos.le (s.dust_pos.le.trans h)
   linarith
  _≤_:=by
   simp only [band]
   rw [←mul_assoc, ←exp_add,show 4*p.r+(p.x-2*p.r)= p.x+2*p.r by ring]
   exact mul_le_mul_of_nonneg_left b.lt.le (exp_pos _).le
lemma mass (hb:Fit s.a b) (y:ℝ)
  (hl:p.x-2*p.r<y) (hu:y< p.x+2*p.r):
  exp y*(s.a*(p.band b).mu)≤ s.a*b.mu+24*p.r:=by
 let lo:=s.a*b.a⁻¹
 let hi:=s.a*b.b⁻¹
 have l0:0<lo:=mul_pos s.a0 (inv_pos.mpr b.pos)
 have h0:0<hi:=mul_pos s.a0 (inv_pos.mpr b.pos')
 have l2:lo≤2:=by
  rw [show lo= s.a/b.a from (div_eq_mul_inv ..).symm,div_le_iff₀ b.pos]
  linarith [hb.lower]
 have h2:hi≤2:=by
  rw [show hi= s.a/b.b from (div_eq_mul_inv ..).symm,div_le_iff₀ b.pos']
  linarith [hb.lower,b.lt]
 calc
  _=exp (y-(p.x-2*p.r))*lo-exp (y-(p.x+2*p.r))*hi:=by
   simp only [Band.mu,band,mul_inv_rev,lo,hi]
   rw [exp_sub y,exp_sub y];ring
  _≤(1+8*p.r)*lo-(1-4*p.r)*hi:=by
   gcongr
   · exact le_trans (exp_le_exp.mpr (by linarith)) p.expansion
   · linarith [add_one_le_exp (y-(p.x+2*p.r))]
  _≤_:=by
   rw [Band.mu,mul_sub s.a]
   change _≤lo-hi+_
   linarith [mul_le_mul_of_nonneg_left l2 p.pos.le,
     mul_le_mul_of_nonneg_left h2 p.pos.le]
lemma supplies (hb:Fit s.a b) (u) (hu: |log u-p.x| ≤ p.r):
   Supplies s.soft s.a s.g b u (p.band b):=by
 intro w hw he
 rw [abs_le] at hu he
 have h:exp (-4*s.g)< p.r:=
   lt_of_lt_of_le (exp_lt_exp.mpr (by linarith [s.g0])) p.ge
 have hl:p.x-2*p.r<log w:=by linarith
 have hr:log w< p.x+2*p.r:=by linarith
 constructor
 · rw [Band.Inside,b.a_scale hw,b.b_scale hw]
   rw [←exp_log hw]
   exact ⟨mul_lt_mul_of_pos_right (exp_lt_exp.mpr hl) b.pos,
    mul_lt_mul_of_pos_right (exp_lt_exp.mpr hr) b.pos'⟩
 intro hs
 rw [←exp_log hw]
 apply (p.mass hb _ hl hr).trans
 have hrd:p.r= s.dust:=
   le_antisymm (by simpa [mesh,hs] using p.le) p.ge
 rw [hrd]
 exact add_le_add le_rfl (soak (by linarith [s.huge]))
end Spot
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
def jump (W:ℝ) (j:ℕ):ℝ:=exp (W-j*log 2)/4
def step (W:ℝ) (j:ℕ) (b:Bool):=
 if b then jump W j else-jump W j
lemma jump_pos (W:ℝ) (j:ℕ):0<jump W j:=by unfold jump;positivity
lemma step_abs (W:ℝ) (j:ℕ) (b:Bool): |step W j b| =jump W j:=by
 cases b<;> simp [step,abs_of_pos (jump_pos ..)]
lemma step_succ (W:ℝ) (j:ℕ) (b:Bool):
  step W (j+1) b= step (W-log 2) j b:=by
 have:W-(↑(j+1:ℕ):ℝ)*log 2=W-log 2-j*log 2:=by push_cast;ring
 unfold step jump
 rw [this]
variable {n:ℕ} {W x:ℝ}
def axis (W:ℝ) (a:Fin n→Bool):=
 ∑i,step W i.val (a i)
def Inside (W:ℝ) (a:Fin n→Bool) (x:ℝ):Prop:=
 |x-axis W a| <exp (W-n*log 2)/2
lemma Inside.tail {a:Fin (n+1)→Bool} (h:Inside W a x):
  Inside (W-log 2) (fun i=>a i.succ) (x-step W 0 (a 0)):=by
 unfold Inside axis at*
 rw [Fin.sum_univ_succ] at h
 rw [Nat.cast_succ,show W-(n+1:ℝ)*log 2=W-log 2-n*log 2 by ring] at h
 simpa only [Fin.val_zero,Fin.val_succ,step_succ,sub_sub] using h
lemma Inside.small {a:Fin n→Bool} (h:Inside W a x): |x| <exp W/2:=by
 induction n generalizing W x with
 | zero=>simpa [Inside,axis] using h
 | succ n ih=>
  have ht:=ih h.tail
  rw [exp_sub,exp_log (by norm_num)] at ht
  have he:=step_abs W 0 (a 0)
  simp [jump] at he
  rw [←sub_add_cancel x (step W 0 (a 0))]
  exact (abs_add_le ..).trans_lt (by linarith)
lemma Inside.sign {a:Fin (n+1)→Bool} (h:Inside W a x):a 0=decide (0<x):=by
 have ht:=h.tail.small
 rw [exp_sub,exp_log (by norm_num),abs_lt] at ht
 cases h0:a 0<;> simp [h0,step,jump] at ht ⊢ <;>linarith
lemma Inside.unique {a b:Fin n→Bool} (ha:Inside W a x) (hb:Inside W b x):a=b:=by
 induction n generalizing W x with
 | zero=>funext i;exact i.elim0
 | succ n ih=>
  have e:=ha.sign.trans hb.sign.symm
  have t:=ha.tail
  rw [e] at t
  funext i
  exact Fin.cases e (fun j=>congrFun (ih t hb.tail) j) i
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
def wpre (k:ℕ):=k*log 2+10*s.P
def z (k:ℕ):=k*log 2+20*s.P
def v (k:ℕ):=s.L*(k*log 2)+s.W
lemma z_nonneg (k):0≤ s.z k:=by
 unfold z
 have:0≤log (2:ℝ):=by linarith [ln2_dn]
 have:=s.P0
 positivity
lemma v_exp (k):exp (s.v k)=(2:ℝ)^(k*s.L)*exp s.W:=by
 rw [v,exp_add, ←exp_bits,Nat.cast_mul]
 ring_nf
variable {k:ℕ}
lemma parcel_small (p:Parcel K k) (σ:Arch K):
  ‖σ p.val‖ ≤exp (k*log 2+s.P):=by
 rw [exp_add,exp_bits]
 apply (p.size σ).trans
 gcongr
 linarith [add_one_le_exp s.P,s.highRad,s.HP]
lemma parcel_size (p:Parcel K k) (σ:Arch K):
  ‖σ p.val‖ ≤exp (s.z k):=
 (s.parcel_small p σ).trans (exp_le_exp.mpr (by unfold z;linarith [s.P0]))
lemma parcel_tint (p:Parcel K k) (j:Fin s.L) (σ:Arch K):
  ‖σ ↑(tint s.ϖ s.m j*p.val)‖ ≤exp (s.wpre k-2*s.g):=by
 have h: ‖σ (tint s.ϖ s.m j)‖ ≤exp s.P:=by
  rw [tint]
  split
  · simpa using one_le_exp_iff.mpr s.P0.le
  · linarith [add_one_le_exp s.P,s.highTint σ,s.HP]
 change ‖σ ((tint s.ϖ s.m j:K)*p.val)‖ ≤_
 rw [map_mul,norm_mul]
 apply (mul_le_mul h (s.parcel_small p σ) (norm_nonneg _) (exp_pos _).le).trans
 rw [←exp_add,exp_le_exp,wpre]
 linarith [s.gP,s.g0]
lemma parcel_noisy {b x:𝓞 K} {σ:Arch K}
  (hb: ‖σ b‖ ≤exp (s.wpre k-2*s.g))
  (hx: ‖σ x‖ ≤exp (s.wpre k+2*s.g)):
  ‖σ ↑(b+x)‖ ≤exp (s.z k):=by
 have hb' :=hb.trans (exp_le_exp.mpr (show _≤ s.wpre k+2*s.g by linarith [s.g0]))
 change ‖σ ((b:K)+x)‖ ≤_
 rw [map_add]
 apply ((norm_add_le ..).trans (add_le_add hb' hx)).trans
 rw [←two_mul]
 exact soak (by unfold z wpre;linarith [s.gP,s.huge])
lemma room_x (k:ℕ):
  s.L*s.z k+s.B*s.L*(s.g+log s.L)≤ s.v k-9*s.g:=by
 have hp:s.L*s.P≤ s.R:=mul_le_mul_of_nonneg_right
  (le_mul_of_one_le_left (by positivity) s.hA) s.P0.le
 have hb:s.B*(s.g+log s.L)≤ s.P:=
  mul_le_mul_of_nonneg_right s.highB (by linarith [s.g0,s.log0])
 unfold z v
 linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg s.L),
  s.wide,s.gP,s.PR,s.R0]
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
theorem alphabet_cap [Finite A] [Finite α] [Nonempty α] (f:α→A):
  Config.rangeLog f≤log (Nat.card A):=
 log_le_log (by exact_mod_cast Nat.card_pos)
  (by exact_mod_cast Nat.card_le_card_of_injective (fun x:Set.range f=>x.val) Subtype.val_injective)
theorem H_cap [Laws P] [Finite A] (x:Desk P α) (f:α→A):
  x.H f≤log (Nat.card A):=
 have:=x.finite
 have:=x.nonempty
 x.H_le f |>.trans (alphabet_cap _)
variable {N:Type}
theorem H_support [Laws P] [Fintype N] (x:Desk P α) (f:α→N→A) (s:Finset A)
  (h: ∀a i,f a i∈ s):
  x.H f≤ Fintype.card N*log s.card:=by
 classical
 let g (a:α) (i): ↥s:=⟨f a i,h a i⟩
 have cut:x.H f≤x.H g:=
  x.ctx.ent_comp_le (fun (v:N→ ↥s) i=>(v i).val) g
 apply (cut.trans (H_cap _ _)).trans_eq
 simp [Nat.card_eq_fintype_card,log_pow]
variable {K:Type} [Field K] [NumberField K]
def Cubic (v:ℝ) (X:α→N→𝓞 K):= ∀a i,Encoder.Cube v (X a i)
theorem deg_one (K:Type) [Field K] [NumberField K]:(1:ℝ)≤ finrank ℚ K:=
 by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
theorem lane_pos (N:Type) [Fintype N] [Nonempty N]:
 (0:ℝ)< Fintype.card N:=by positivity
def chest (K:Type) [Field K] [NumberField K] (w:ℝ):=
 HR.ball (K:=K) 0 (exp w)
variable {u v w:ℝ}
theorem mem_chest {a:𝓞 K}:a∈chest K w↔Encoder.Cube w a:=by
 simp [chest,HR.mem_ball,Encoder.Cube]
theorem chest_exp (h:4*HR.rad K≤exp w):
  (chest K w).Nonempty∧
  |log (chest K w).card-((Module.finrank ℚ K:ℕ):ℝ)*(w-rdLog K/2)| ≤
   ((Module.finrank ℚ K:ℕ):ℝ)*(4*HR.rad K/exp w):=
 HR.ball_exp 0 w h
namespace Cubic
variable {X:α→N→𝓞 K} {Y:β→N→𝓞 K}
section
omit [NumberField K]
theorem comp (h:Cubic w X) (f:β→α):Cubic w (X∘f):=
 fun _=>h _
theorem mono (h:Cubic u X) (le:u≤v):Cubic v X:=by
 intro a i σ
 exact (h a i σ).trans (div_le_div_of_nonneg_right (exp_le_exp.mpr le) (by norm_num))
theorem neg (h:Cubic w X):Cubic w (-X):=by
 intro a i σ
 simpa using h a i σ
theorem add {Y:α→N→𝓞 K} (x:Cubic u X) (y:Cubic v Y)
  (h:exp u+exp v≤exp w):Cubic w (X+Y):=by
 intro a i σ
 rw [Pi.add_apply,Pi.add_apply,map_add]
 exact (abs_add_le _ _).trans ((add_le_add (x a i σ) (y a i σ)).trans (by linarith only [h]))
theorem joined (x:Cubic u X) (y:Cubic v Y)
  (h:exp u+exp v≤exp w):Cubic w (join X Y):=
 (x.comp Prod.fst).add (y.comp Prod.snd) h
end
theorem cap [Fintype N] [Laws P] (x:Cubic w X) (d:Desk P α)
  (h:4*HR.rad K≤exp w):
  d.H X≤(Fintype.card N:ℝ)*(((Module.finrank ℚ K:ℕ):ℝ)*(w-rdLog K/2+4*HR.rad K/exp w)):=by
 refine (H_support d X (chest K w) (fun a i=>mem_chest.mpr (x a i))).trans ?_
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 linarith only [(abs_le.mp (chest_exp h).2).2]
end Cubic
variable (P) (N) [Fintype N] [Laws P]
omit [NumberField K] in
theorem full (s:Finset (𝓞 K)) (ne:s.Nonempty):
  ∃x:Batch.On P K N,(∀a i,x.signal a i∈ s)∧
   x.desk.e=(Fintype.card N:ℝ)*log s.card∧x.desk.ht=0:=by
 classical
 have:Nonempty ↥s:=ne.to_subtype
 obtain ⟨x,e,h⟩:=Grading.fresh (P:=P) (N→ ↥s)
 refine ⟨⟨_,x,fun f i=>(f i).val,
  fun _ _ eq=>funext (fun i=>Subtype.ext (congrFun eq i))⟩,fun f i=>(f i).property,?_,h⟩
 change x.e=_
 simp [e,Nat.card_eq_fintype_card,log_pow]
theorem full_cube (h:4*HR.rad K≤exp w):
  ∃x:Batch.On P K N,Cubic w x.signal∧
   x.desk.e=(Fintype.card N:ℝ)*log (chest K w).card∧x.desk.ht=0:=by
 obtain ⟨x,c,e⟩:=full P N _ (chest_exp h).1
 exact ⟨x,fun a i=>mem_chest.mp (c a i),e⟩
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
structure Shot (P:Setup F S) (f:α→A) where
 pre:Desk P α
 reveal:Reveal pre f
def Shot.e {f:α→A} (u:Shot P f):=u.pre.H f
def Shot.r {f:α→A} (u:Shot P f):=u.reveal.r
variable {I:Type} {W:I→Type}
structure Tape (x:Desk P α) (s:Finset I) (f: ∀i,α→W i) where
 atIndex: ∀i,Shot P (f i)
 k:Desk P α
 holds:Holds x k id
 step (i):Holds x (atIndex i).pre id
 gone: ∀i∈ s,k.Vanish (f i)
 income:k.e+ ∑i∈ s,(atIndex i).e=x.e
 cost:k.ht+ ∑i∈ s,(atIndex i).r≤x.ht
 stamps (t:Ticket F α) (d:I→Arch F→ℝ) (hd: ∀i σ,0≤d i σ):
  k.liquid t+ ∑i∈ s,postage (d i)*(atIndex i).e≤
   x.liquid (t+ ∑i∈ s,stamp (d i) (f i))
 paid (t:Exact α) (d:I→ℝ) (hd: ∀i,0≤d i):
  cold k t+ ∑i∈ s,d i*(atIndex i).e≤
   cold x (t+ ∑i∈ s,Test.exact (d i) (f i))
namespace Tape
variable [Laws P]
theorem make (x:Desk P α) (s:Finset I) (f: ∀i,α→W i):
  Nonempty (Tape x s f):=by
 classical
 induction s using Finset.induction_on with
 | empty=>
  exact ⟨⟨fun i=>⟨x,x.reveal _⟩,x,.refl _,fun _=> .refl _,by simp,
    by simp,by simp,by simp,by simp⟩⟩
 | @insert i s hi ih=>
  obtain ⟨b⟩:=ih
  let r:=b.k.reveal (f i)
  let v:=Function.update b.atIndex i ⟨b.k,r⟩
  have here:v i=⟨b.k,r⟩:=Function.update_self ..
  have there (j) (e:j≠i):v j=b.atIndex j:=Function.update_of_ne e ..
  have sum (g: ∀j,Shot P (f j)→ℝ):
      ∑j∈ insert i s,g j (v j)=
       g i ⟨b.k,r⟩+ ∑j∈ s,g j (b.atIndex j):=by
    rw [Finset.sum_insert hi,here]
    exact congrArg (_+ ·) (Finset.sum_congr rfl fun j hj=>
      congrArg _ (there j (by rintro rfl;contradiction)))
  refine ⟨⟨v,r.k,b.holds.comp r.holds,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j
    by_cases h:j= i
    · rw [h,here];exact b.holds
    rw [there j h];exact b.step j
  · intro j hj
    rcases Finset.mem_insert.mp hj with h|m
    · rw [h];exact r.kernel.vanish
    exact r.holds.gone (b.gone j m)
  · rw [sum (fun _ w=>w.e), ←add_assoc]
    change r.k.e+b.k.H (f i)+_=_
    rw [r.kernel.e,sub_add_cancel,b.income]
  · rw [sum (fun _ w=>w.r),←add_assoc]
    exact (add_le_add_left r.kernel.ht' _).trans b.cost
  · intro t d hd
    rw [sum (fun j w=>postage (d j)*w.e),Finset.sum_insert hi,←add_assoc t,←add_assoc]
    apply le_trans _ (b.stamps _ d hd)
    apply add_le_add_left
    exact (add_le_add_left (le_add_of_nonneg_right r.kernel.nonneg) _).trans
      (stamp_budget r t (hd i))
  · intro t d hd
    rw [sum (fun j w=>d j*w.e),Finset.sum_insert hi,←add_assoc t,←add_assoc]
    apply le_trans _ (b.paid _ d hd)
    apply add_le_add_left
    rw [add_comm]
    exact r.kernel.subgradient _ (hd i) t
end Tape
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tint
open W NumberField
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K] {p:Nat.Primes}
section
variable {A:Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
def layer (ϖ:𝓞 K) (n:ℕ):Ideal (Over K (W p A)):=
 (Ideal.span {Over.ofR _ ϖ^n}).comap ((Over.map reduce (K:=K) (R:=W p A)))
variable {ϖ:𝓞 K}
omit [IsGalois ℚ K] in
section
omit [NumberField K] in
lemma mem_layer (n:ℕ) (x:(Over K (W p A))):x∈layer ϖ n↔Over.ofR _ ϖ^n∣((Over.map reduce (K:=K) (R:=W p A))) x:=
 Ideal.mem_span_singleton
lemma surj_over:Function.Surjective ((Over.map reduce (K:=K) (R:=W p A))):=by
 let b:=RingOfIntegers.basis K
 intro y
 choose a ha using fun i=>reduce_surj (Over.coord b i y)
 obtain ⟨x,e⟩:=Over.surj b a
 exact ⟨x,Over.ext b fun i=>by rw [Over.coord_map,e,ha]⟩
lemma zero_coords (x:(Over K (W p A))):
   ((Over.map reduce (K:=K) (R:=W p A))) x=0↔ ∀i k,Over.coord (RingOfIntegers.basis K) i x∈hush k:=by
 simp_rw [←reduce_zero, ←Over.coord_map]
 constructor
 · intro h;simp [h]
 · intro h;exact Over.ext (RingOfIntegers.basis K) (fun i=>by simp [h])
omit [NumberField K] in
lemma layer_mul (m n:ℕ):
  (layer ϖ m:Ideal (Over K (W p A)))*layer ϖ n≤layer ϖ (m+n):=by
 rw [Ideal.mul_le]
 simp only [mem_layer,map_mul,pow_add]
 exact fun _ h _ g=>mul_dvd_mul h g
end
namespace Uniform
variable (h:Uniform p ϖ)
include h
lemma level (x:(Over K (W p A))) (k:ℕ):
   x∈layer ϖ (k*padE K p)↔
    ∀i,Over.coord (RingOfIntegers.basis K) i x∈hush k:=by
 rw [mem_layer,Nat.mul_comm,pow_mul]
 trans (p.val:Over K (Q p A))^k∣((Over.map reduce (K:=K) (R:=W p A))) x
 · exact ⟨dvd_trans (pow_dvd_pow_of_dvd h.p_dvd_pow _),
     dvd_trans (pow_dvd_pow_of_dvd h.pow_dvd_p _)⟩
 rw [←map_natCast (Over.ofL K),←map_pow,Over.ofL_dvd (RingOfIntegers.basis K)]
 simp only [Over.coord_map,reduce_dvd]
lemma all_layer (x:(Over K (W p A))):(∀n,x∈layer ϖ n)↔((Over.map reduce (K:=K) (R:=W p A))) x=0:=by
 constructor
 · intro g;exact (zero_coords x).mpr fun i k=>(h.level x k).mp (g _) i
 · intro g;simp [mem_layer,g]
lemma saturated (x:(Over K (W p A))) (n:ℕ) (hn:0<n):
  (∀i,(n:(Over K (W p A)))*x∈layer ϖ i)→ ∀i,x∈layer ϖ i:=by
 rw [h.all_layer,h.all_layer,map_mul,map_natCast]
 intro g
 exact (regular_nat_over n hn).left (by simpa)
end Uniform
end
open Spectrum
variable {S:Scene} {α:Type} {ϖ:𝓞 K}
omit [IsGalois ℚ K] in
lemma stable (M:Model S (Cp p)) (n) (F:Frame S) (U)
  (x:Over K (W p M.A)) (hx:x∈layer ϖ n):
  M.oe F U x∈layer ϖ n:=by
 rw [mem_layer] at*
 obtain ⟨y,e⟩:=hx
 obtain ⟨z,rfl⟩:=surj_over y
 have d:Over.map reduce (x-Over.ofR _ (ϖ^n)*z)=0:=by simp [e]
 have g:Over.map reduce (M.oe F U (x-Over.ofR _ (ϖ^n)*z))=0:=by
  rw [zero_coords] at d ⊢
  intro i k
  rw [Model.coord_oe]
  exact Model.e_hush F U (d i k)
 rw [map_sub,M.oe_ofR_mul,map_sub,sub_eq_zero,map_mul,Over.map_ofR,map_pow] at g
 exact ⟨_,g⟩
variable [Finite α]
variable {w:World S p α}
lemma quiet_pi (hw:w.Forward) {I:Type} {σ:I→Type} (f:α→ ∀i,σ i)
  (h: ∀i,w.Quiet (fun a=>f a i)):w.Quiet f:=by
 classical
 apply World.quiet_of_separation hw
 intro a b hne
 obtain ⟨i,e⟩:=Function.ne_iff.mp hne
 exact ⟨_,h i (fun x=>if x= f a i then 1 else 0) 1,by simp [Ne.symm e]⟩
namespace Uniform
lemma decode (h:Uniform p ϖ) (hw:w.Forward) (k:ℕ) (f:α→𝓞 K)
   (hf: ∀F U,IsCell U→PosBand U→
    w.M.oe F U (w.signal f)∈layer ϖ (k*padE K p))
   (hd: ∀a r,(p.val:𝓞 K)^k∣ f a-f r→f a= f r):
   w.Quiet f:=by
 apply World.quiet_residue_tuple hw (fun i a=>((RingOfIntegers.basis K)).repr (f a) i) (fun _=>k)
 · intro i
   refine World.quiet_iff_hush.mpr (fun F U hu hb=> ?_)
   have e:=(h.level _ _).mp (hf F U hu hb) i
   rw [Model.coord_oe,World.coord_signal] at e
   exact e
 · intro a r he
   symm
   apply hd
   rw [←((RingOfIntegers.basis K)).sum_repr (_-_)]
   apply Finset.dvd_sum
   intro i _
   rw [zsmul_eq_mul]
   apply dvd_mul_of_dvd_left
   rw [map_sub,Finsupp.sub_apply]
   simpa using map_dvd (Int.castRingHom (𝓞 K)) (Int.modEq_iff_dvd.mp (he i))
lemma silence (h:Uniform p ϖ) (hw:w.Forward) (f:α→𝓞 K):
   (∀n F U,IsCell U→PosBand U→w.M.oe F U (w.signal f)∈layer ϖ n)↔
     w.Quiet f:=by
 constructor
 · intro hf
   apply World.quiet_residue_tuple hw (fun ik:_× ℕ=>fun a=>((RingOfIntegers.basis K)).repr (f a) ik.1) Prod.snd
   · rintro ⟨i,k⟩
     refine World.quiet_iff_hush.mpr (fun F U hu hb=> ?_)
     have e:=(h.level _ k).mp (hf _ F U hu hb) i
     rw [Model.coord_oe,World.coord_signal] at e
     exact e
   · intro a r he
     apply ((RingOfIntegers.basis K)).ext_elem
     intro i
     let z:=((RingOfIntegers.basis K)).repr (f r) i-((RingOfIntegers.basis K)).repr (f a) i
     obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt z.natAbs p.prop.one_lt
     have hz:p.val^n∣z.natAbs:=by
      simpa using Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (he (i,n)))
     by_contra ne
     exact hn.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))) hz)
 · intro hf n F U hu hb
   refine (h.all_layer _).mpr ((zero_coords _).mpr (fun i k=> ?_)) n
   rw [Model.coord_oe,World.coord_signal]
   exact World.quiet_iff_hush.mp (hf (fun x=>(((RingOfIntegers.basis K)).repr x i:Ainf p)) k) F U hu hb
end Uniform
open Set
open scoped Pointwise
omit [Finite α] in
lemma hush_shell (g:α→Ainf p) (hg: ∀i a,phi i (g a)= g a)
  (k:ℕ) (b:Band) (hb:(p.val:ℝ)*b.a≤b.b)
  (h: ∀F:Frame S,w.proj F (F.slab b) g∈hush k):
  w.QuietThrough g k:=by
 rw [World.quiet_iff_hush]
 intro F U hu hp
 change w.M.wact.e F U (w.x.wval g)∈hush k
 apply w.M.wact.shell_glue b.pos (q_gt p) hu hp _ (· ∈hush k) (fun _ _=>add_mem)
 intro V hv _ j sh
 have t:=Model.scale_pos p j
 have sv:V⊆((p.val:ℝ)^j)•F.slab b:=by
  intro q hq
  obtain ⟨r,rfl⟩: ∃r,((p.val:ℝ)^j)•r=q:=
   ⟨_,smul_inv_smul₀ t.ne' _⟩
  obtain ⟨g,g'⟩:=sh hq
  rw [zpow_add_one₀ (q_pos p).ne',mul_assoc] at g'
  exact smul_mem_smul_set ⟨(mul_lt_mul_iff_right₀ t).mp g,
   ((mul_lt_mul_iff_right₀ t).mp g').trans_le hb⟩
 rw [←w.M.wact.e_subset F hv ((F.slab_cell b).smul t) sv]
 apply Model.e_hush
 obtain ⟨d,hd,e⟩:=mem_hush.mp (h F)
 change Deep k d (w.M.wact.e F _ (w.x.wval g)) at e
 exact mem_hush.mpr ⟨_,mul_pos t hd,by simpa [w.M.phi_e F (F.slab_cell b),w.x.phi_wval,hg] using (deep_phi j).mpr e⟩
lemma Uniform.pad (h:Uniform p ϖ) (hw:w.Forward) (f bit:α→𝓞 K)
  (hf: ∀a,ϖ∣ f a∨(p.val:𝓞 K)∣ f a)
  (binary: ∀a,bit a=0∨bit a=1)
  (v:FinEmb K p) (b:Band) (hb:(p.val:ℝ)*b.a≤b.b)
  (ht: ∀F:Frame S,w.Tag F (F.slab b) v 1 (f+bit)):
  w.Quiet bit:=by
 classical
 let g:α→Ainf p:=fun a=>if bit a=0 then 0 else 1
 have he:(fun a=>ghost 0 (g a))= fun a=>v (bit a):=by
  funext a;rcases binary a with h|h<;> simp [g,h]
 have hg:w.QuietThrough g 1:=by
  apply hush_shell g (by intro i a;simp only [g];split<;> simp) 1 b hb
  intro F
  rw [hush_one]
  change ‖ghost 0 (w.M.wact.e _ _ (w.x.wval g))‖ <1
  rw [w.M.ghost_e F (F.slab_cell b),w.x.ghost_wval,he,zpow_zero,one_smul]
  have hit:=(w.tag_one F (F.slab_cell b) v _).mp (ht F)
  have e:(fun a=>v ((f+bit) a))=(fun a=>v (f a))+(fun a=>v (bit a)):=by
    ext;simp
  rw [e,map_add,map_add] at hit
  rw [eq_neg_of_add_eq_zero_right hit,norm_neg]
  refine ((w.M.contraction F (F.slab_cell b) _).trans
    (w.x.bound _ padRadius_pos.le (fun a=>le_padRadius v ?_))).trans_lt padRadius_lt
  apply (mem_padCenter ..).mp
  rcases hf a with ⟨x,e⟩|⟨x,e⟩<;>rw [e]<;>
    apply Ideal.mul_mem_right<;>rw [mem_padCenter]
  · rw [h v];exact padRadius_lt
  · simpa using cp_p_lt p
 apply World.quiet_of_separation hw
 intro a b h
 refine ⟨g,hg,?_⟩
 rcases binary a with ha|ha<;>rcases binary b with hb|hb<;> simp [g,ha,hb] at*
open Sharp.Encoder
def layers (w:World S two α) (hw:w.Forward) (h:Uniform two ϖ):
  Layers ϖ (padE K two) w where
 layer:=layer ϖ
 top:=top_unique (by intro x _;simp [mem_layer])
 anti _ _ le _ hx:=(mem_layer ..).mpr ((pow_dvd_pow _ le).trans ((mem_layer ..).mp hx))
 mul:=layer_mul
 stable n F U _:=stable w.M n F U
 step n x:=by
  rw [mem_layer,map_mul,Over.map_ofR,mem_layer,h.step]
 two_mem:=by
  rw [mem_layer,map_ofNat]
  simpa [two] using h.pow_dvd_p (A:=w.M.A)
 strict n x:=by
  rw [mem_layer,mem_layer,mem_layer,map_pow]
  exact h.strict n _
 saturated:=h.saturated
 silence:=h.silence hw
 quiet_const _ _:=World.quiet_of_separation hw _ (by simp)
 quiet_pi:=quiet_pi hw
 decode k f:=by simpa [two] using h.decode hw k f
 pad f bit hf binary v b hb:=h.pad hw f bit (by simpa [two]) binary v b (by simpa [two] using hb.le)
theorem encoderLocal:Local:=by
 intro K _ _ _
 obtain ⟨ϖ,h⟩:=exists_uniform_all K two
 exact ⟨ϖ,padE K two,padE_pos,fun w hw=>⟨layers w hw h⟩⟩
end OAI.NumberTheory.RankCircuits.Tint
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plc
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Desk
open NSA Growth HX HX.Obj Square Square.Curve
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [C.Compact]
variable {t:Roof G} {W:Curve C H t} [W.Graded]
variable {D:Desk W} {X:C.Obj}
open scoped Bounds
namespace Label
variable (A:D.Label X)
open Tally
set_option synthInstance.maxSize 2048 in
def receipt (U V):=A.raw V-D.slope*D.delta U V
set_option synthInstance.maxSize 2048 in
theorem legal_receipt:Legal A.receipt:=by
 refine legal_fun fun _ _ u=>plot_fun fun I r _ v=>?_
 have x:=legal_auto X I
 exact (Scale.legal_sub.map (((Label.legal_raw (D:=D)).map x).app (legal_auto A I) |>.app v)).app
  ((Scale.legal_mul.map (legal_auto D.slope I)).app (((D.legal_delta.map x).app (u.reindex r)).app v))
private theorem upper60 {g a b x y:G.R} (h:plc g a b) (e:x-y≤a-b):plc g x y:=by
 refine Grow.trans_much (Grow.of_abs_le ?_) h
 rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..)]
 exact max_le_max e le_rfl
private theorem sum60 {I:NSA.Obj.{0}} [G.Small I] {g:G.R}
   (m:Grow g (G.res (hcard I)) 1) (f:I→G.R) (l:Legal f)
   (p:∀ i,plc g (f i) 0):plc g (Scale.sum f) 0:=by
 have:=G.small_hFinite I
 let _:Testable I:=Scale.Small.testable G _
 rcases isEmpty_or_nonempty I with e|ne
 · rw [show f=(fun _:I=>(0:G.R)) from funext (fun i=>isEmptyElim i),Scale.sum_const,mul_zero]
   exact AlmostLE.refl _
 rw [sum_avg f l]
 obtain ⟨_,i,_,le⟩:=avg_range (f:=f) l
 have h:=AlmostLE.mul_left_nonneg (AlmostLE.trans (AlmostLE.of_le le) (p i))
   (G.small_card_pos I).le m
 rwa [mul_zero] at h
private theorem legalRv60 (U:X.Sub):Legal (A.receipt U):=fun I=>
 (A.legal_receipt I).app (legal_auto U I)
private theorem legalRaw60:Legal A.raw:=fun I=>
 ((Label.legal_raw (D:=D)).map (legal_auto X I)).app (legal_auto A I)
set_option synthInstance.maxSize 2048 in
theorem pull {U V} (v:U≤V) {P} (best: ∀Q,A.receipt V Q≤A.receipt V P)
  (Q):(plc (G.res t.h.v) (A.receipt U Q) (A.receipt U (Q⊓P))):=by
 have sort:=(Hom.id X).delta_stop_pass U Q V P
 have pre (U):(Hom.id X).preimage U=U:=by apply Sub.ext;intro;simp
 have im (U):(Hom.id X).image U=U:=by
  apply eq_of_forall_ge_iff;intro;rw [Hom.image_le,pre]
 simp only [Hom.stop,Hom.pass,im,pre,inf_of_le_left v,sup_of_le_right v] at sort
 have k:
   D.slope*D.delta U (Q⊓P)+D.slope*D.delta V (Q⊔P)≤
    D.slope*D.delta U Q+D.slope*D.delta V P:=by
  rw [←mul_add, ←mul_add]
  apply mul_le_mul_of_nonneg_left _ D.slope_nn
  unfold delta
  rw [←add_div,←add_div]
  exact div_le_div_of_nonneg_right sort D.unit_pos.le
 unfold receipt at*
 exact upper60 (A.raw_super Q P) (by linarith only [k,best (Q⊔P)])
set_option synthInstance.maxSize 2048 in
theorem repair_cells (s:Grain G) (small:(Grow (G.res t.h.v) (G.res (hcard s.cell)) 1))
  (F:X.Flag):
  ∃Y:X.Flag,Y.On s∧ ∀i:s.cell,
    (plc (G.res t.h.v) (A.deg (F.cut (s.right i))+A.bump) (A.receipt (F.cut (s.right i)) (Y.cut (s.right i)))):=by
 let _:Testable s.cell:=Scale.Small.testable G _
 have ls:Legal s.right:=legal_fun fun _ _ a=>s.legal_weight.map (HMeasure.legal_ival.map a)
 have lf:Legal (fun i=>F.cut (s.right i)):=legal_fun fun _ _ a=>F.legal.map (ls.map a)
 have lx:Legal (fun _:s.cell=>X):=legal_fun fun _ _ _=>(legal_all X).plot
 have la:Legal (fun _:s.cell=>A):=legal_fun fun _ _ _=>(legal_all A).plot
 obtain ⟨v,lv,b⟩:=(stocked_sub (fun _:s.cell=>X) lx).max
  (fun i=>A.receipt (F.cut (s.right i))) (by
    intro J u iu B rb
    have x:=lx.petit.pull u iu
    have a:=la.petit.pull u iu
    have y:=Sub.rich_petit x (lf.petit.pull u iu)
    have q:=(Sub.twoway_leak x y rb).add (Sub.twoway_leak x rb y)
    have w:=((q.mul_right (Global.const D.unit⁻¹)).mul_left (Global.const D.slope)).penalty
    simpa only [receipt,delta,Sub.delta,div_eq_mul_inv] using
     (reward_raw (D:=D) (B:=fun _=>A) x a rb).sub_penalty w)
 let p:=fun i j=>if s.right j≤ s.right i then v j else ⊤
 have lp:Legal p:=by
  refine legal_fun fun _ _ i=>plot_fun fun J r _ j=>?_
  exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y)
    (ls.map j) ((ls.map i).reindex r))) (lv.map j) (legal_auto (⊤:X.Sub) J)
 have lj (i):Legal (p i):=fun J=>(lp J).app (legal_auto i J)
 have lm:Legal (fun i=>Sub.meet (p i)):=by
  refine legal_fun fun J _ i=>?_
  exact (((Sub.legal_meet.map (legal_auto s.cell J)).app (plot_proof _)).app (legal_auto X J)).app (lp.map i)
 have self (i):Sub.meet (p i)≤v i:=by simpa [p] using Sub.meet_le (p i) i
 have m:Flag.Nested (fun i=>Sub.meet (p i)):=by
  intro i j h
  apply Sub.meet_mono _ (lj i)
  intro k
  dsimp only [p]
  split_ifs<;> first | exact le_rfl | exact le_top | exfalso;linarith
 refine ⟨Flag.steps s _ m lm,Flag.steps_on .., ?_⟩
 intro i;rw [Flag.steps_cut_right]
 obtain ⟨U,e⟩:=A.recovery (F.cut (s.right i))
 unfold Reaches at e
 rw [e]
 refine AlmostLE.trans (AlmostLE.of_le (b i U)) ?_
 have k:(plc (G.res t.h.v) (A.receipt (F.cut (s.right i)) (v i)-
    A.receipt (F.cut (s.right i)) (Sub.meet (p i))) 0):=by
  have hd:=A.legalRv60 (F.cut (s.right i))
  have hu:=lj i
  have eq:=meet_telescope (A.receipt (F.cut (s.right i))) (p i) (v i) hd hu
  rw [inf_eq_right.mpr (self i)] at eq
  rw [←eq]
  refine sum60 small _ ?_ ?_
  · refine legal_fun fun J _ j=>?_
    have x:=legal_auto X J
    have z:=((Sub.legal_inf.map x).app (legal_auto (v i) J)).app
     (((legal_strip (I:=s.cell) (X:=X)).map (hu J)).app (past39.map j))
    exact (Scale.legal_sub.map (hd.map z)).app
     (hd.map (((Sub.legal_inf.map x).app z).app (hu.map j)))
  intro j
  by_cases h:s.right j≤ s.right i
  · rw [show p i j=v j by simp [p,h]]
    exact upper60 (A.pull (F.antitone h) (b j) (v i⊓strip (p i) (past j))) (by rw [sub_zero])
  · rw [show p i j= ⊤ by simp [p,h],inf_top_eq,sub_self];exact AlmostLE.of_le le_rfl
 exact upper60 k (by rw [sub_zero])
set_option synthInstance.maxSize 2048 in
def cost (F:X.Flag):= -F.lift A.raw
set_option synthInstance.maxSize 2048 in
theorem legal_cost:Legal A.cost:=by
 exact legal_fun fun I _ p=>Scale.legal_neg.map
  (((Flag.legal_lift.map (legal_auto X I)).app p).app (A.legalRaw60 I))
namespace Home
variable {A} (h:A.Home)
include h
theorem dim:X.dim=D.unit:=by
 have:X.dim/D.unit=1:=h.size
 exact (div_eq_one_iff_eq D.unit_pos.ne').mp this
set_option synthInstance.maxSize 2048 in
theorem cost {F} {r} (hf:F.box r) (m:(Grow D.r.val r 1)):
   (plc D.r ((A.levy h.size).cost F) (A.cost F)):=by
 change (plc D.r (F.lift A.rate) (-F.lift A.raw))
 have l:Legal A.rate:=(A.levy h.size).legal_rate
 rw [Flag.lift_layer _ _ l,Flag.lift_layer _ _ A.legalRaw60,←Piece.integral_neg]
 apply Piece.Layer.both
 intro x
 dsimp only [Piece.Layer.Rule.Goal]
 rw [Piece.neg_val,Flag.density_val,Flag.density_val,Flag.cut_zero]
 split
 · rename_i z
   rw [A.rate_top h.size]
   by_cases xlow:x≤ -r
   · rw [hf.low xlow,A.rate_top h.size];left;simp
   · refine Or.inr ⟨?_,Grow.trans (Grow.of_abs_le ?_) m⟩
     · have b:=AlmostEq.le (AlmostEq.symm h.balanced.top)
       rw [zero_mul] at b
       exact almost_shift (h.raw_le (F.cut x)) b (by abel)
     · exact abs_le.mpr ⟨(neg_le_neg (le_abs_self _)).trans (not_le.mp xlow).le,z.trans (abs_nonneg _)⟩
 · rename_i z
   rw [A.rate_bot,A.raw_bot]
   by_cases high:r<x
   · rw [hf.high high,A.rate_bot,A.raw_bot];left;simp
   · refine Or.inr ⟨upper60 (h.raw_le (F.cut x)) (by linarith only),Grow.trans (Grow.of_abs_le ?_) m⟩
     rw [abs_of_pos (not_le.mp z)]
     exact (not_lt.mp high).trans (le_abs_self _)
set_option synthInstance.maxSize 2048 in
theorem repair_grid {s:Grain G} (small:(Grow (G.res t.h.v) (G.res (hcard s.cell)) 1))
   {r:(fixed ℝ)} (pos:0≤r) (m:(Grow D.r.val r 1)) (low:s.lo= -r) (high:s.hi=r)
   {F:X.Flag} (hf:F.On s):
   ∃Y:X.Flag,Y.On s∧
     (plc D.r (A.cost Y+D.slope*(F.d₁ Y/D.unit)) ((A.levy h.size).cost F)):=by
 obtain ⟨Y,y,c⟩:=A.repair_cells s small F
 refine ⟨Y,y,?_⟩
 unfold Label.cost Levy.cost
 rw [Flag.lift_layer _ _ A.legalRaw60,Flag.lift_layer _ _ (A.levy h.size).legal_rate,
   Flag.d₁,Flag.over_layer,Flag.over_layer,←Piece.integral_neg,←Piece.integral_add,
   ←Piece.integral_div,←Piece.integral_smul,←Piece.integral_add]
 apply Piece.Layer.both
 intro x
 dsimp only [Piece.Layer.Rule.Goal]
 rw [Piece.add_val,Piece.neg_val,Piece.smul_val,Piece.div_val,Piece.add_val,
   Flag.density_val,Flag.density_val,Flag.overDensity_val,Flag.overDensity_val,Flag.cut_zero]
 change (-_+_≤A.rate _-A.rate _)∨(plc D.r _ (A.rate _-A.rate _)∧_)
 rcases s.cases x with u|u|⟨i,ii⟩
 · have z:x≤0:=by linarith
   left;rw [ite_eq_left z,hf.low u,y.low u];simp
 · have z: ¬x≤0:=by linarith
   left;rw [ite_eq_right z,hf.high u,y.high u];simp
 · have tick:plc D.r (A.deg (F.cut x)+A.bump)
       (A.raw (Y.cut x)-D.slope*(((F.cut x).leak (Y.cut x)+(Y.cut x).leak (F.cut x))/D.unit)):=by
     rw [hf.cell ii,y.cell ii]
     intro q
     apply c i
     exact q.change (C38.changeG t.gaps.2.2.le |>.mpr (D.r_limit.mono t.gaps.2.1.le))
   refine Or.inr ⟨?_,Grow.trans (Grow.of_abs_le ?_) m⟩
   · have b:=AlmostEq.le (AlmostEq.symm (h.rate_eq (F.cut x)))
     have j:=AlmostLE.trans b (AlmostLE.trans (AlmostLE.of_le
       (le_add_of_nonneg_right A.bump_nn)) tick)
     split
     · rw [A.rate_top h.size]
       have z:=AlmostEq.le h.balanced.top
       rw [zero_mul] at z
       exact almost_shift j z (by abel)
     · rw [A.rate_bot,A.raw_bot]
       exact upper60 j (by linarith only)
   · rw [abs_of_nonneg pos]
     have w:=ii.inside
     exact abs_le.mpr ⟨low.ge.trans w.1.le,w.2.trans high.le⟩
open NSA.Transfer NSA.Transfer.Prog Filter
omit h in
private lemma hcard60 {I:NSA.Obj.{0}} [fin:HFinite I] (p:IPred I):
  (hcard (ISub p):fixed ℝ)≤hcard I:=by
 obtain ⟨j,a,ha⟩:=exists_rep_hy I
 obtain ⟨r,P,hp⟩:=(rep_arr ha (rep_std j Prop)).exists_rep p
 have u:=ha.reidx r
 apply (ple (phnat (rep_hcard (rep_isubtype u hp))) (phnat (rep_hcard u))).mpr
 filter_upwards [(rep_finite u).mp fin.out] with i hi
 exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
omit h in
private theorem positive60 (D:Desk W):0<D.slope:=by
 refine lt_of_le_of_ne D.slope_nn ?_
 intro e
 apply D.slope_high
 rw [←e]
 exact Grow.zero _
omit h in
set_option maxHeartbeats 700000 in
private theorem grid {r:(fixed ℝ)} (pos:0≤r) (m:(Grow D.r.val r 1)):
  ∃(s:Grain G),(Grow (G.res t.h.v) (G.res (hcard s.cell)) 1)∧
   s.lo= -r∧s.hi=r∧s.Fine ((D.slope.val^2)⁻¹):=by
 let e:=(D.slope.val^2)⁻¹
 have ep:0<e:=inv_pos.mpr (pow_pos (D37.positive38 (positive60 D)) _)
 have mr:t.h.Mod r:=Grow.change m (D.r_limit.mono t.gaps.2.1.le)
 have mg:G.Mod r:=mr.mono t.gaps.2.2.le
 have me:t.h.Mod e⁻¹:=by
  rw [show e=(D.slope.val^2)⁻¹ from rfl,inv_inv]
  have k:t.h.Mod D.k.rate.val:=D37.md (y:=G.res t.h.v)
   (B35.resMod t.gaps.2.2.le (B35.selfMod t.h)) D.k.nonneg D.k.le
  unfold slope
  rw [Scale.R.val_mul,Scale.R.val_mul]
  exact (((D.mult_good.2.1.mono t.gaps.2.1.le).mul k).mul
   (D.unit_good.2.1.mono t.gaps.2.1.le)).pow _
 let s:=Grain.mesh G (-r) r e (by linarith) ep mg.neg mg (me.mono t.gaps.2.2.le)
 have hw:s.HasMesh (-r) r (min (r- -r) (e/2)) e:=Grain.mesh_spec
 refine ⟨s, ?_,hw.lo,hw.hi,hw.fine⟩
 have card:(s.card:(fixed ℝ))≤(r- -r)/e+2:=Grain.mesh_card
 have cc:(hcard s.cell:(fixed ℝ))≤ s.card:=by
  change _≤(hcard s.index:(fixed ℝ))
  have fin:=G.small_hFinite s.index
  exact hcard60 s.cellPred
 have lim:t.h.Mod ((r- -r)/e+2):=by
  rw [div_eq_mul_inv]
  exact ((mr.sub mr.neg).mul me).add (B35.twoMod _)
 exact D37.grow t.gaps.2.2.le (B35.resMod t.gaps.2.2.le
  (B35.down lim (trop_hnatCast _) (cc.trans card)))
omit h in
private lemma invSq60 (x:G.R):G.Mod ((x.val^2)⁻¹):=
 ((x^(2:ℕ))⁻¹).mod
omit h in
set_option maxHeartbeats 800000 in
private lemma charge60 (D:Desk W):
  plc D.r (D.slope*max (G.res ((D.slope.val^2)⁻¹)) 0) 0:=by
 have n:0<D.slope:=positive60 D
 have eq:G.res ((D.slope.val^2)⁻¹)=(D.slope^2)⁻¹:=Scale.res_val ((D.slope^(2:ℕ))⁻¹)
 rw [eq,max_eq_left (inv_nonneg.mpr (sq_nonneg _)),
  show D.slope*(D.slope^2)⁻¹=D.slope⁻¹ by
   rw [sq,mul_inv,←mul_assoc,mul_inv_cancel₀ n.ne',one_mul]]
 unfold plc
 rw [sub_zero,max_eq_left (inv_nonneg.mpr n.le)]
 intro u
 apply D.slope_high
 have m:=Grow.mul (show Grow D.r 1 D.slope⁻¹ from u) (Grow.refl D.slope)
 rwa [one_mul,inv_mul_cancel₀ n.ne'] at m
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
private theorem adjust60 {F:X.Flag} {s:Grain G} (w:F.Within s.lo s.hi)
  (p:s.Pick) (g:s.Fine ((D.slope.val^2)⁻¹)) (Y:X.Flag):
  D.slope*(F.d₁ Y/X.dim)≤
   D.slope*((F.round p).d₁ Y/D.unit)+
   D.slope*max (G.res ((D.slope.val^2)⁻¹)) 0:=by
 obtain ⟨lo,hi⟩:=w.round_bounds p g (invSq60 D.slope)
 have a:=Flag.d₁_le_of_bracket lo hi
 rw [←mul_add]
 apply mul_le_mul_of_nonneg_left _ D.slope_nn
 rw [h.dim] at a ⊢
 rw [div_le_iff₀ D.unit_pos,add_mul,div_mul_cancel₀ _ D.unit_pos.ne']
 exact (F.d₁_triangle (F.round p) Y).trans (by rw [add_comm];exact add_le_add le_rfl a)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1350000 in
theorem repair {r} (pos:0≤r) (m:(Grow D.r.val r 1)) {F:X.Flag} (hf:F.box r):
  ∃Y:X.Flag,Y.box r∧
   (plc D.r (A.cost Y+D.slope*(F.d₁ Y/X.dim)) ((A.levy h.size).cost F)):=by
 obtain ⟨s,small,l,u,g⟩:=grid pos m
 have w:F.Within s.lo s.hi:=by rw [l,u];exact hf
 obtain ⟨p,k⟩:=s.exists_pick_cut F (A.levy h.size).rate (A.levy h.size).legal_rate
 obtain ⟨Y,y,bill⟩:=h.repair_grid small pos m l u (F.round_on p)
 have c:(A.levy h.size).cost (F.round p)≤(A.levy h.size).cost F:=
  w.round_lift_le p (A.levy h.size).rate k (A.levy h.size).legal_rate
 refine ⟨Y,y.within.mono l.ge u.le,?_⟩
 have e:=h.adjust60 w p g Y
 have a0:=charge60 D
 refine AlmostLE.trans ?_ (AlmostLE.trans bill (AlmostLE.of_le c))
 exact upper60 a0 (by linarith only [e])
end Home
end Label
end OAI.NumberTheory.RankCircuits.MW.Desk
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
namespace Assembly
open Square Curve
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→H.Obj}
variable {a:w.Bundle V V'} {c:ℝ} {P:V.unitView.Pt} {F:V.Flag}
variable [w.Graded]
set_option synthInstance.maxSize 2048 in
lemma Guard.mod (g:Guard a P c F) (n:Normal w V) {X:V.Flag}
  (h:OAI.NumberTheory.RankCircuits.Growth.Grow (2) ((radiusBench a c F).cost X) (1)):t.r.Mod (a.dg X):=by
 have r:=t.gaps.2.1.le.trans t.gaps.2.2.le
 have u:t.r.Mod V.volumeUnit:=by rw [n.unit];exact a.mod_dim
 have m:t.r.Mod ((radiusBench a c F).cost X):=
  (C38.changeG (x:=(radiusBench a c F).cost X) (y:=1) r).mp h.weaken
 have b:t.r.Mod (G.ofReal c):=t.r.mod_std c
 have d:a.dg X=a.dg F-((radiusBench a c F).cost X-G.ofReal c)*V.volumeUnit:=by
  simp only [radiusBench,Bundle.height]
  field_simp [V.volumeUnit_pos.ne']
  <;>ring
 rw [d]
 exact g.cost.sub ((m.sub b).mul u)
variable [H.Rolls] [w.IsFree] {p:HPrime} {h:G.R}
variable (hp:p∈ t.pays) (hl:0<h) (hu:h≤ G.res t.bar)
variable (deep:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (h))
include hp hl hu deep
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 620000 in
lemma Normal.bar_volume (n:Normal w V) (a:w.Bundle V V'):
  ((V' p).bar h).volumeUnit=h*V.volumeUnit:=by
 have e:=(a.barDye_homothetic (t.only hp) hl.le hu).total
 rw [n.unit, ←e]
 apply volumeUnit_eq
 rw [e, ←n.unit]
 have r:=t.gaps.2.1.trans t.gaps.2.2
 apply C38.unit r (mul_nonneg hl.le V.volumeUnit_pos.le)
 have g:Grow (G.res t.r.v) 1 (h*V.volumeUnit):=by
  simpa only [one_mul] using (show Grow (G.res t.r.v) 1 h from deep.weaken).mul n.floor
 exact fun q=>q ((C38.changeG (x:=1) (y:=h*V.volumeUnit) r.le).mp g)
variable [C.Compact]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 620000 in
lemma Guard.bar (g:Guard a P c F) (n:Normal w V):
   Rebates (radiusBench a c F)
    (a.barDye_homothetic (t.only hp) hl.le hu).unit_descends.map h:=by
 let f:=a.barDye_homothetic (t.only hp) hl.le hu
 have v:=n.bar_volume hp hl hu deep a
 refine ⟨hl,deep,f.unit_owe v,?_⟩
 intro X Y x y mx my k mk
 have m:=a.dg_mid_bar hp hl.le hu
   (Flag.Close.fits x g.fits) (Flag.Close.fits y g.fits)
   (g.mod n mx) (g.mod n my) k
   ((C38.changeG (x:=k) (y:=1) (t.gaps.2.1.le.trans t.gaps.2.2.le)).mp mk.weaken)
 rw [a.barDy_eq _ _ (t.only hp),a.barDy_eq _ _ (t.only hp)] at m
 simp only [radiusBench] at x y ⊢
 refine ⟨_,x.seg y (r:=1/2) (by norm_num) (by norm_num),?_,?_⟩
 · have j:¬G.Tiny 2:=fun e=>e (Grow.of_abs_le (by norm_num))
   have hm:G.Mod (1/2):=by rw [one_div];exact Scale.mod_inv_of_nontiny j
   rw [X.unitPt_seg Y hm,Scale.res_div G.mod_one (B35.twoMod G) j,Scale.res_one,Scale.res_ofNat]
 rw [f.map_unitPt,f.map_unitPt]
 rw [←Flag.nowe, ←Flag.nowe]
 rw [Flag.nowe_eq,Flag.nowe_eq,v]
 rw [mul_sub h,mul_comm h (_/V.volumeUnit)]
 have e (x:G.R):h*(x/(h*V.volumeUnit))=x/V.volumeUnit:=by
   rw [←div_div, ←mul_div_assoc,mul_div_cancel₀ _ hl.ne']
 rw [e]
 have j:=AlmostLE.mul_right_nonneg m (inv_pos.mpr V.volumeUnit_pos).le n.floor.inv_bounded
 simp only [Bundle.height,div_eq_mul_inv] at j ⊢
 have down {b c:G.R} (e:AlmostLE (G.res t.r.v) b c):AlmostLE 2 b c:=fun w=>e w.weaken
 exact almost_shift (down j) (AlmostLE.refl 0) (by ring)
set_option synthInstance.maxSize 2048 in
theorem Shelter.hot {r:ℝ} (F:Param→V.Flag)
  (s:Shelter a r (fun q=>(F q).unitPt))
  (u: ∀q q',(F q).unitPt.UI (F q').unitPt)
  (sl:Slip (fun q=>(a.barDy p h (F q)).unitPt)):
  Sheet r (fun q=>(a.barDy p h (F q)).unitPt):=by
 have e:(fun q=>(a.barDy p h (F q)).unitPt)=
   (a.barDye_homothetic (t.only hp) hl.le hu).unit_descends.map∘
   (fun q=>(F q).unitPt):=by
  funext q
  rw [a.barDy_eq _ _ (t.only hp)]
  exact ((a.barDye_homothetic (t.only hp) hl.le hu).map_unitPt (F q)).symm
 rw [e] at sl ⊢
 obtain ⟨_,g⟩:=s.safe (Param.y 0) rfl
 exact (g.bar hp hl hu deep s.quiet.toNormal).retain s.hr (g.low s) u sl
end Assembly
end OAI.NumberTheory.RankCircuits
end
end
end
