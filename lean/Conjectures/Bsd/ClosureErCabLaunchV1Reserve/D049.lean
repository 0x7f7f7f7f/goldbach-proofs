import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D045
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D047
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Params
open NSA Growth Classical Pas NSA.Pin27 NSA.ShelfModel NF FlightRep Filter NSA.Transfer.Prog
set_option maxHeartbeats 1600000 in
private lemma rt78 {s:Stage} {K:Sample→StationField} {N:Sample→Type} {q:Sample→Nat.Primes}
  {a:Sample→ℤ} {X:∀i,Box (K i) (N i) (q i)} {z:Params} {p:HPrime} {j:Hy ℤ} {A:z.localMat p}
  (h:Rep s z.k K) (l:Rep s z.L N) (m:Rep s p q) (u:Rep s A X) (e:Rep s j a):
  Rep s (z.retag j A) (fun i v σ=>X i v (tag v (a i) σ)):=by
 have b:=rep_mat h l l
 have g:=rep_Gal h
 have f:=rep_fin h m
 unfold retag
 refine opack_rep _ _ _ _ _ (fun i v σ=>X i v (tag v (a i) σ)) f (rep_arr g b) ?_
 intro v r x t
 have d:=rep_ieval (f.reidx r) ((rep_arr g b).reidx r) (u.reidx r) t
 refine opack_rep _ _ _ _ _ (fun i σ=>X (r i) (x i) (tag (x i) (a (r i)) σ)) (g.reidx r) (b.reidx r) ?_
 intro σ w y o
 refine rep_ieval ((g.reidx r).reidx w) ((b.reidx r).reidx w) (d.reidx w) ?_
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (model₂ ((h.reidx r).reidx w) ((m.reidx r).reidx w)) (t.reidx w)) ((e.reidx r).reidx w)) o)
end OAI.NumberTheory.RankCircuits.Square.Params
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Pas Collision
open Window
namespace Collision
set_option synthInstance.maxSize 2048 in
def twang (χ:Color) (p:Nat.Primes) (k:ℕ):Bool:=
 χ p && k % 2 == 1
set_option synthInstance.maxSize 2048 in
@[simp] lemma twang_clear (p k):twang clear p k= false:=by simp [twang,clear]
set_option synthInstance.maxSize 2048 in
lemma twang_even (χ p) {k} (h:Even k):twang χ p k= false:=by
 simp [twang,Nat.even_iff.mp h]
set_option synthInstance.maxSize 2048 in
lemma hue_twang (χ q):
  hue χ q= if twang χ q.1 (ppow q) then-1 else 1:=by
 cases e:q.2<;>cases g:χ q.1<;>norm_num [hue,Window.ppow,twang,e,g]
namespace Sign
variable {E:EC.Env} (J:EC.Job E)
set_option synthInstance.maxSize 2048 in
lemma inv (σ):bit J (σ⁻¹)=bit J σ:=by
 have h:=mul J σ⁻¹ σ
 simpa [one] using h.symm
set_option synthInstance.maxSize 2048 in
lemma retag [PlaceAPI] {p:Nat.Primes} (hp:p∉E.bad) (k:ℕ) v σ:
  bit J (Pas.tag (p:=p) v k σ)=(twang E.flip p k ^^ bit J σ):=by
 rw [Pas.tag,mul,zpow_neg,inv,zpow_natCast,pow,frob _ hp];rfl
end Sign
section
open Filter NSA.ShelfModel NSA.Transfer.Prog
private theorem data73.{u,v} {J:NSA.ShelfModel.Stage} {Γ:Type u} {A:Γ→Type v} {f: ∀t,A t}
  {e:NSA.Transfer.Prog.Env Γ} {I:NSA.Obj.{v}} {h:NSA.Transfer.Prog.Fits Γ A f e I}
  {s:Sample→Γ} {T:Sample→Type v} {y: ∀i,T i}
  (t:Models J e s) (eq:GermKit.pay J (fun i=>f (s i))= GermKit.pay J y):
  Rep J (NSA.Transfer.Prog.read Γ A f e I h) y:=
 (rep_read _ _ _ _ _ h _ t).trans eq
private theorem type73.{u,v} {J:NSA.ShelfModel.Stage} {Γ:Type u} {A:Γ→Type v} {e:NSA.Transfer.Prog.Env Γ}
  {s:Sample→Γ} {T:Sample→Type v}
  (t:Models J e s) (eq:(fun i=>A (s i))=T):Rep J (readType Γ A e) T:=by
 subst T
 exact rep_readType _ _ _ _ t
private theorem finite73 {J:NSA.ShelfModel.Stage} {S:NSA.Obj.{0}} {l:Sample→Type}
  (h:Rep J S l) (f:HFinite S): ∀ᶠ i in NSA.base J,Finite (l i):=
 (rep_finite h).mp f.out
end
open NSA.Transfer.Prog Filter
variable [PlaceAPI] {z:Archive}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2400000 in
lemma retag_dye {p:Nat.Primes} (hp:p∉z.E.bad) (k:ℕ)
   {P:z.main.mat} (h:P*P=1):
   z.main.retag (std (k:ℤ)) (z.main.atPrime (std p) (dye z P))=
     z.main.atPrime (std p)
      (dye z P*z.main.vert (if twang z.E.flip p k then P else 1)):=by
 classical
 obtain ⟨j,w,l,hw,hl⟩:=pair_rep_hy z.job z.main.L
 have hk:Rep j z.k (fun i=>Igneous.Job.nf (w i)):=by
   apply data73
   · solve_by_elim only [models_push,models_empty,hw]
   · rfl
 have hm:Rep j z.main.mat (fun i=>Matrix (l i) (l i) (w i).K):=by
   apply type73
   · solve_by_elim (maxDepth:=14) only [models_push,models_empty,hk,hl]
   · rfl
 have hg:Rep j z.k.Gal (fun i=>(w i).Gal):=by
   apply type73
   · solve_by_elim only [models_push,models_empty,hk]
   · rfl
 have hbr:Rep j z.main.branch (fun i=>(w i).Gal→Matrix (l i) (l i) (w i).K):=by
   apply type73
   · solve_by_elim (maxDepth:=14) only [models_push,models_empty,hg,hm]
   · rfl
 obtain ⟨r,a,ha⟩:=hm.exists_rep P
 obtain ⟨t,_,fin⟩:=reindex_of_eventually (finite73 (hl.reidx r) z.main.finite)
 let J:=t.stage
 let L:=fun i=>l (r (t i))
 let W:=fun i=>w (r (t i))
 let M:=fun i=>Matrix (L i) (L i) (W i).K
 let C:=fun i=>(W i).Gal→M i
 let A:=fun i=>a (t i)
 let D: ∀i,C i:=fun i σ=>if Sign.bit (W i) σ then A i else 1
 let prodM: ∀i,C i→C i→C i:=fun i (x y:C i)=>by
   letI:Finite (L i):=fin i
   letI:=Fintype.ofFinite (L i)
   exact x*y
 have rK:=(hk.reidx r).reidx t
 have rL:=(hl.reidx r).reidx t
 have rW:=(hw.reidx r).reidx t
 have rM:=(hm.reidx r).reidx t
 have rG:=(hg.reidx r).reidx t
 have rB:=(hbr.reidx r).reidx t
 have rP:=ha.reidx t
 have o:Rep J (1:z.main.mat) (fun i=>(1:M i)):=by
   apply data73
   · solve_by_elim (maxDepth:=16) only [models_push,models_empty,rL,rK,rM]
   · rfl
 have vd {X:z.main.mat} {x: ∀i,M i} (hx:Rep J X x):
     Rep J (z.main.vert X) (fun i (_:(W i).Gal)=>x i):=by
   apply data73
   · solve_by_elim (maxDepth:=16) only [models_push,models_empty,rM,hx,rG,rL,rK]
   · rfl
 have dd:Rep J (dye z P) D:=by
   apply data73
   · solve_by_elim (maxDepth:=24) only [models_push,models_empty,rP,o,rW,rL,rK,rM,rG]
   · rfl
 have mul {X Y:z.main.branch} {x y: ∀i,C i} (hx:Rep J X x) (hy:Rep J Y y):
     Rep J (X*Y) (fun i=>prodM i (x i) (y i)):=by
   exact Square.FlightRep.mulB rK rL hx hy z.main.finite.out fin
 have sm:=((mul (vd rP) (vd rP)).eq_iff (vd o)).mp (by rw [←z.main.vert_mul,h])
 have atp {X:z.main.branch} {x: ∀i,C i} (hx:Rep J X x):
     Rep J (z.main.atPrime (std p) X) (fun i (_:FinEmb (W i).K p)=>x i):=by
   have rp:=rep_std J p
   have rf:=Square.NF.rep_fin rK rp
   apply data73
   · solve_by_elim (maxDepth:=18) only [models_push,models_empty,rp,rf,hx,rL,rK,rB,rG,rM]
   · rfl
 have rt:=Square.Params.rt78 rK rL (rep_std J p) (atp dd) (rep_std J (k:ℤ))
 split<;>rename_i t₀
 · apply (rt.eq_iff (atp (mul dd (vd rP)))).mpr
   filter_upwards [sm] with i hi
   letI:Finite (L i):=fin i
   letI:=Fintype.ofFinite (L i)
   have hi:A i*A i=1:=congrFun hi 1
   funext v σ
   change D i (Pas.tag v (k:ℤ) σ)=D i σ*A i
   simp only [D,Sign.retag _ hp,t₀]
   cases Sign.bit (W i) σ<;> simp [hi]
 · apply (rt.eq_iff (atp (mul dd (vd o)))).mpr
   apply Eventually.of_forall
   intro i
   letI:Finite (L i):=fin i
   letI:=Fintype.ofFinite (L i)
   funext v σ
   change D i (Pas.tag v (k:ℤ) σ)=D i σ*1
   simp [D,Sign.retag _ hp,t₀]
end Collision
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
open Pas Igneous Igneous.Freeze
namespace Prism.Rotor
variable {z:Archive} [Keeps z] {m:(NSA.fixed ℕ)} {D:Rotor z.Spect m}
set_option synthInstance.maxSize 2048 in
lemma Valid.window {s:Slot} (hs:z.main.Live s) (h:D.Valid s.t)
  (w:D.Sized) (T:Torch z):
  SQ.Fixture.Shows (D.plain z s) (D.gate T s) haze:=by
 have hp:z.main.Has z.main.q:=z.main.q_mem
 intro x
 rw [dyHome_gate hs hp T z.main.valid_sep _ (pivot_sep T hs hp _) (pivot_sea ..),Iso.cut_move,
  h.dyHome_plain_cut hs hp w z.main.valid_sep,h.dyHome_plain_cut hs hp w z.main.valid_sep,
  h.dyHome_sorted hs hp (by
   unfold Station.PilotMode
   rw [Mode.shift_sep,Params.load_zero,abs_zero]
   exact zero_le_two.trans z.main.d.two_le)]
 exact h.veil hs hp T (shelters_ell T) w h.ma x
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Tally
open scoped BigOperators
structure Cut where
 ps:Finset Nat.Primes
 js:Finset ℕ+
def Cut.unram (c:Cut) (K:Type) [Field K] [NumberField K]:Finset Nat.Primes:=
 c.ps.filter fun p=> ¬(p.val:ℤ)∣discr K
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
 {S:Scene} {P:Setup F S}
 (ι:K →+* F)
 {α I:Type}
def paint (σ:Gal(K/ℚ)):K →+* F:=ι.comp σ.toAlgHom.toRingHom
def step [IsGalois ℚ K] {p:Nat.Primes} (v:FinEmb F p) (j:ℕ+):=
 frobeniusAt (v.comp ι)^j.val
variable [IsGalois ℚ K]
open scoped Classical in
def matchFee (g σ τ:Gal(K/ℚ)):ℝ:=
 if g*σ=τ then 1 else 0
def slice (c:Cut) (A B:Band) {p:Nat.Primes} (v:FinEmb F p) (σ τ:Gal(K/ℚ)):=
 log p.val* ∑j∈c.js,matchFee (step ι v j) σ τ*A.overlapMu B ((p.val:ℝ)^j.val)
def saving (c:Cut) (A B:Band) (σ τ:Gal(K/ℚ)):=
 ∑p∈c.unram K,𝔼 v:FinEmb F p,slice ι c A B v σ τ
omit [NumberField F] in
lemma hit {p:Nat.Primes} (v:FinEmb F p) (j:ℕ+) (σ τ:Gal(K/ℚ))
  (h:step ι v j*σ=τ) (a:𝓞 K):
  ‖v (paint ι τ a)-v (paint ι σ a)^(p.val^j.val)‖ <1:=by
 subst τ
 have e:=pad_frob_iter (v.comp ι) j.val (σ•a)
 rw [←map_pow] at e
 have:=(mem_padCenter _ _).mp (Ideal.Quotient.eq.mp e)
 change ‖(v.comp ι) ((step ι v j*σ) a-σ a^(p.val^j.val))‖ <1 at this
 rw [map_sub,map_pow] at this
 exact this
omit [NumberField F] in
lemma collect (c:Cut) (A B:Band) {p:Nat.Primes} (v:FinEmb F p) (σ τ:Gal(K/ℚ)):
   ∃J:Finset ℕ,
     (∀j∈J,0<j)∧
     (∀j∈J,∀a:𝓞 K,‖v (paint ι τ a)-v (paint ι σ a)^(p.val^j)‖ <1)∧
     slice ι c A B v σ τ=log p.val*
      ∑j∈J,A.overlapMu B ((p.val:ℝ)^j):=by
 classical
 refine ⟨(c.js.filter (fun j=>step ι v j*σ=τ)).map
   ⟨fun j:ℕ+ =>j.val,Subtype.val_injective⟩,?_,?_,?_⟩
 · intro j hj
   obtain ⟨k,_,rfl⟩:=Finset.mem_map.mp hj
   exact k.pos
 · intro j hj
   obtain ⟨k,h,rfl⟩:=Finset.mem_map.mp hj
   exact hit ι v k σ τ (Finset.mem_filter.mp h).2
 · simp [Finset.sum_filter,slice,matchFee,ite_mul]
   left
   exact Finset.sum_congr rfl fun _ _=>rfl
structure Ordered (b:ℝ→Band) (t:Finset ℝ):Prop where
 ratio: ∀i∈t,(b i).b≤2*(b i).a
 sep: ∀i∈t,∀j∈t,i<j→(b i).b<(b j).a
lemma Ordered.subset {b:ℝ→Band} {t u:Finset ℝ}
   (h:Ordered b t) (g:u⊆t):Ordered b u:=
 ⟨fun _ i=>h.ratio _ (g i),fun _ i _ j=>h.sep _ (g i) _ (g j)⟩
def orderTotal (m:ℝ→ℕ) (t:Finset ℝ) (j:ℝ):=m j+ ∑i∈t,m i
structure Ready (K:Type) [Field K] [NumberField K] (b:ℝ→Band) (m:ℝ→ℕ)
  (t:Finset ℝ) (j:ℝ) (c:Cut) (s w:ℝ):Prop where
 sorted:Ordered b (insert j t)
 above: ∀i∈t,i<j
 pos:0< s
 depth: ∀p∈c.unram K,orderTotal m t j*log p.val< s*(b j).a
 wide: ∃T≤exp w,Safe K (radix (c.unram K) (orderTotal m t j)) T
def paid (K:Type) [Field K] [NumberField K] (w j:ℝ):ℝ:=
 finrank ℚ K*(w+j+2*exp (-j)-rdLog K/2)
def point (s:ℝ) (x:Batch P K):=x.h-s*x.e
variable [Laws P] [Spectrum.WAPI] [Rebates P]
variable {b:ℝ→Band} {m:ℝ→ℕ} {t:Finset ℝ} {j:ℝ} {c:Cut} {s w:ℝ}
 (σ:ℝ→Gal(K/ℚ))
omit [Laws P] in
lemma sale_ready (r:Ready K b m t j c s w)
  (x:Desk P α) (f g:α→I→𝓞 K)
  (hf: ∀i∈t,∀l,PowerTag (paint ι (σ i)) (b i) (m i) x (fun a=>f a l))
  (hg: ∀l,PowerTag (paint ι (σ j)) (b j) (m j) x (fun a=>g a l))
  (p:Nat.Primes) (hp:p∈c.unram K):
  Sale x (f-g) s (orderTotal m t j) p (fun v=>
   ∑i∈t,m i*(m j:ℝ)*slice ι c (b i) (b j) v (σ i) (σ j)):=by
 intro y carry v l
 have hj:=Finset.mem_insert_self j t
 have hi (i:t):i.val∈insert j t:=Finset.mem_insert_of_mem i.property
 choose J pos hit price using fun i=>collect ι c (b i) (b j) v (σ i) (σ j)
 beta_reduce
 rw [←Finset.sum_attach]
 simp_rw [price]
 have rebate:=Rebates.rebate (P:=P) K p (Finset.mem_filter.mp hp).2 v
 convert! rebate.multi y (fun i:t=>b i) (b j)
  (fun i=>r.sorted.ratio _ (hi i)) (r.sorted.ratio _ hj)
  (fun i k ne=>(lt_or_gt_of_ne (fun e=>ne (Subtype.ext e))).imp
   (r.sorted.sep _ (hi i) _ (hi k))
   (r.sorted.sep _ (hi k) _ (hi i)))
  (fun i=>r.sorted.sep _ (hi i) _ hj (r.above _ i.property))
  (fun i=>m i) (m j) (fun i=>paint ι (σ i)) (paint ι (σ j))
  (fun a=>f a l) (fun a=>g a l)
  (fun i=>(hf i i.property l).carry (carry.comp (fun a=>f a l)))
  ((hg l).carry (carry.comp (fun a=>g a l)))
  (orderTotal m t j) (by simp [orderTotal,Finset.sum_attach])
  s r.pos (r.depth p hp)
  (fun i=>J i) (fun i=>pos _) (fun i=>hit _) using 1
 rw [Finset.mul_sum]
 congr 1
 exact Finset.sum_congr rfl fun _ _=>by nlinarith
lemma merge_common [Fintype I] [Nonempty I] (r:Ready K b m t j c s w)
   (x y:Batch.On P K I) (cx:x.batch.Cube w) (cy:y.batch.Cube (w+j))
   (tx: ∀i∈t,x.batch.Tagged (paint ι (σ i)) (b i) (m i))
   (ty:y.batch.Tagged (paint ι (σ j)) (b j) (m j)):
   ∃z:Batch P K,
     z.Cube w∧
     (∀i∈insert j t,z.Tagged (paint ι (σ i)) (b i) (m i))∧
     point s z≤point s x.batch+point s y.batch+s*paid K w j-
      ∑i∈t,m i*(m j:ℝ)*saving ι c (b i) (b j) (σ i) (σ j):=by
 let d:=x.desk.pair y.desk
 let f (a:x.α×y.α):=x.signal a.1
 let g (a:x.α×y.α):=y.signal a.2
 have tf (i) (hi:i∈t) (l):
     PowerTag (paint ι (σ i)) (b i) (m i) d (fun a=>f a l):=
   (tx i hi l).carry ((x.desk.carry_fst y.desk).comp fun a=>x.signal a l)
 have tg (l):PowerTag (paint ι (σ j)) (b j) (m j) d (fun a=>g a l):=
   (ty l).carry ((x.desk.carry_snd y.desk).comp fun a=>y.signal a l)
 obtain ⟨T,ht,safe⟩:=r.wide
 have bd: ∀a l σ,|har σ ((f-g) a l)| ≤(exp w+exp (w+j))/2:=by
   intro a l σ
   change |har σ (x.batch.signal a.1 l-y.batch.signal a.2 l)| ≤_
   rw [map_sub]
   rw [add_div]
   exact (abs_sub _ _).trans (add_le_add (cx a.1 l σ) (cy a.2 l σ))
 have wide:exp w+exp (w+j)+T≤exp (w+j+2*exp (-j)):=by
   rw [exp_add (w+j),exp_add,exp_neg]
   have v:=mul_le_mul_of_nonneg_left (add_one_le_exp (2*(exp j)⁻¹))
     (mul_pos (exp_pos w) (exp_pos j)).le
   rw [mul_add,←mul_assoc,mul_right_comm (exp w*exp j) 2,mul_assoc (exp w) (exp j),
     mul_inv_cancel₀ (exp_pos j).ne'] at v
   linarith only [v,ht]
 let gain p (v:FinEmb F p):=
   ∑i∈t,m i*(m j:ℝ)*slice ι c (b i) (b j) v (σ i) (σ j)
 obtain ⟨k,carry,hv,h0,hpot⟩:=cuts d (f-g) r.pos.le _ _ gain
   (sale_ready ι σ r d f g tf tg) bd ⟨T,safe,wide⟩
 obtain ⟨z,hz,_⟩:=k.image_batch f
 refine ⟨z.batch,hz.cube (fun a=>cx a.1),?_,?_⟩
 · intro i hi
   apply hz.tagged
   intro l
   rcases Finset.mem_insert.mp hi with e | hi
   · subst i
     exact ((tg l).carry (carry.comp fun a=>g a l)).of_vanish_sub (hv.comp fun v=>v l)
   exact (tf i hi l).carry (carry.comp fun a=>f a l)
 have he:k.e≤k.H f:=by
   rw [←add_zero (k.H f),←h0]
   refine H_pair k id _ _ fun a b h h'=>Prod.ext (x.inj h) (y.inj ?_)
   change f a-_=f b-_ at h'
   rwa [h,sub_right_inj] at h'
 have sum:(∑p∈c.unram K,𝔼 v,gain p v)=
     ∑i∈t,m i*(m j:ℝ)*saving ι c (b i) (b j) (σ i) (σ j):=by
   unfold gain saving
   simp only [Finset.expect_eq_sum_div_card]
   simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=t)]
   simp only [Finset.sum_div,Finset.mul_sum,mul_div_assoc]
   rw [Finset.sum_comm]
 rw [sum] at hpot
 have hd:pot s d≤pot s x.desk+pot s y.desk:=by
   dsimp only [d,pot]
   rw [x.desk.e_pair,mul_add]
   linarith only [x.desk.ht_pair y.desk]
 have n:0<(Fintype.card I:ℝ):=by positivity
 have scale (u:Batch.On P K I):
     (Fintype.card I:ℝ)*point s u.batch=pot s u.desk:=by
   change (Fintype.card I:ℝ)*(u.desk.ht/Fintype.card I-s*(u.desk.e/Fintype.card I))=_
   unfold pot
   rw [mul_sub,mul_div_cancel₀ _ n.ne',mul_left_comm,mul_div_cancel₀ _ n.ne']
 have hz':Fintype.card I*point s z.batch≤pot s k:=by
   unfold point pot
   rw [mul_sub,mul_left_comm (Fintype.card I:ℝ) s,hz.e,mul_div_cancel₀ _ n.ne']
   exact sub_le_sub ((le_div_iff₀' n).mp hz.h) (mul_le_mul_of_nonneg_left he r.pos.le)
 apply (mul_le_mul_iff_right₀ n).mp
 rw [mul_sub,mul_add,mul_add,scale x,scale y]
 unfold paid
 exact hz'.trans (hpot.trans (by rw [mul_sub];linarith only [hd]))
lemma merge (r:Ready K b m t j c s w)
  (x y:Batch P K) (cx:x.Cube w) (cy:y.Cube (w+j))
  (tx: ∀i∈t,x.Tagged (paint ι (σ i)) (b i) (m i))
  (ty:y.Tagged (paint ι (σ j)) (b j) (m j)):
  ∃z:Batch P K,
   z.Cube w∧
   (∀i∈insert j t,z.Tagged (paint ι (σ i)) (b i) (m i))∧
   point s z≤point s x+point s y+s*paid K w j-
    ∑i∈t,m i*(m j:ℝ)*saving ι c (b i) (b j) (σ i) (σ j):=by
 have hx:=x.copy_spread (Equiv.refl (x.I×y.I))
 have hy:=y.copy_spread (Equiv.prodComm x.I y.I)
 obtain ⟨z,c,t,h⟩:=merge_common ι σ r
  (x.spread (Equiv.refl (x.I×y.I))) (y.spread (Equiv.prodComm x.I y.I))
  (hx.cube cx) (hy.cube cy)
  (fun i hi=>hx.tagged (tx i hi)) (hy.tagged ty)
 refine ⟨z,c,t,h.trans ?_⟩
 unfold point
 rw [hx.e,hy.e]
 linarith only [hx.h,hy.h]
end OAI.NumberTheory.RankCircuits.DES
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
variable [Fintype α]
open Classical
namespace Ray
variable (R:Ray P S) {h:ℝ}
def soot (h:ℝ) (w:World S p α):=
 R.hears h w (fun a=>Pi.single a (1:ℤ))
lemma soot_mem {w:World S p α} {s}:
  s∈R.soot h w↔w.Hit R.label 0 h (P.map∘s):=by
 rw [soot,R.heard]
 congr! 1
 funext a
 simp [tone,dotProduct,Pi.single_apply]
def palette (h:ℝ) (w:World S p α):=R.D.dual (R.soot h w)
lemma dual_palette (fit:R.Fits h) (w:World S p α):
  R.D.dual (R.palette h w)=R.soot h w:=
 R.D.dual_dual (R.hear_floor fit w _)
lemma heard_iff (fit:R.Fits h) {w:World S p α} {x:α→ι→ℤ} {r}:
  r∈R.hears h w x↔
   ∀c∈R.palette h w,
    (∑a,c a•(fun i=>(x a i:P.R))) ⬝ᵥ r∈R.D.ideal:=by
 have eq:P.tone x r=P.map∘(fun a=>r ⬝ᵥ fun i=>(x a i:P.R)):=rfl
 rw [R.heard,eq,←R.soot_mem,←R.dual_palette fit,R.D.in_dual]
 congr! 3
 rw [sum_dotProduct];simp_rw [smul_dotProduct,←dotProduct_comm r]
 rw [dotProduct_comm]
 rfl
lemma hears_iff (fit:R.Fits h) {X:Subspace P ι} (hx:R.D.floor ι≤X)
   (w:World S p α) (x:α→ι→ℤ):
   R.D.dual X≤R.hears h w x↔
    ∀c∈R.palette h w,(∑a,c a•(fun i=>(x a i:P.R)))∈X:=by
 constructor
 · intro l c m
   rw [←R.D.dual_dual hx]
   exact fun r k=>(R.heard_iff fit).mp (l k) c m
 · intro l r k
   exact (R.heard_iff fit).mpr (fun c m=>dotProduct_comm _ r ▸ k _ (l c m))
end Ray
variable {L:Type}
def ink (P:WPrism ν J) (c:α→P.R) (x:α→L→𝓞 K):L→P.T:=
 ∑a,c a•(fun i=>Over.ofR _ (x a i))
def blend (P:WPrism ν J) (c:α→P.R) (x:α→L→𝓞 K):L→P.F:=
 P.push (P.ink c x)
variable (P)
lemma ink_coord (b:Module.Basis ι ℤ (𝓞 K)) (c:α→P.R) (x:α→L→𝓞 K):
  xray b (P.ink c x)= ∑a,c a•(fun i=>(stave b (x a) i:P.R)):=by
 simp only [ink,map_sum,map_smul]
 congr! 2
 ext;simp [xray_apply,stave]
lemma blend_apply (c:α→P.R) (x:α→L→𝓞 K) (i):
  P.blend c x i=
   ∑a,P.ι (Over.ofL K (c a))*P.κ (x a i):=by
 change P.ι (P.ink c x i)=_
 rw [ink,Finset.sum_apply,map_sum]
 refine Finset.sum_congr rfl (fun a _=> ?_)
 rw [P.κ_of,←map_mul,Pi.smul_apply]
 exact congrArg P.ι (Algebra.smul_def (c a) (Over.ofR P.R (x a i)))
lemma blend_add (c:α→P.R) (x y:α→L→𝓞 K):
  P.blend c (x+y)=P.blend c x+P.blend c y:=by
 ext;simp [blend_apply,mul_add,Finset.sum_add_distrib]
lemma blend_mul [Fintype L] (c:α→P.R) (A:Matrix L L K)
  (x y:α→L→𝓞 K)
  (e: ∀a,A.mulVec (fun i=>x a i)=fun i=>(y a i:K)):
  P.blend c y=(A.map P.κ).mulVec (P.blend c x):=by
 ext i
 simp only [blend_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,Finset.mul_sum]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl (fun a _=> ?_)
 rw [←congrFun (e a) i,Matrix.mulVec,dotProduct,map_sum,Finset.mul_sum]
 exact Finset.sum_congr rfl (fun _ _=>by rw [map_mul,mul_left_comm])
lemma blend_O (c:α→P.R) (x:α→L→𝓞 K):P.blend c x∈lanes L P.O:=
 P.push_range ▸ (show P.blend c x∈P.push.range from ⟨_,rfl⟩)
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
structure Scanner (g:Mesh p) (P:WPrism ν J) (S:Scene) where
 E:Frame S
 k:ℕ
 d:g.Tile→ℕ
namespace Scanner
variable {g:Mesh p} (M:Scanner g P S)
abbrev Panel (g:Mesh p) (P:WPrism ν J) (ι:Type):=g.Tile→Subspace P ι
def pane (i:g.Tile):P.Pane:=⟨M.k,M.d i⟩
def ray (i:g.Tile):Ray P S:=⟨M.pane i,M.E,g.cell i⟩
def Fits (h:ℝ):Prop:= ∀i,(M.ray i).Fits h
def floor (ι):Panel g P ι:=fun i=>(M.pane i).floor ι
def scan (h:ℝ) (x:α→ι→ℤ) (X:Panel g P ι):Sheet S p α:=
 ∑i,(M.ray i).radio h x ((M.pane i).dual (X i))
def state (h:ℝ) (w:World S p α) (x:α→ι→ℤ):Panel g P ι:=
 fun i=>(M.pane i).dual ((M.ray i).hears h w x)
def Reads (h:ℝ) (w:World S p α) (x:α→ι→ℤ) (X:Panel g P ι):=
 ∀i,(M.pane i).dual (X i)≤(M.ray i).hears h w x
variable {h:ℝ} {X Y:Panel g P ι}
lemma reads_iff (fit:M.Fits h) (hx:M.floor ι≤X) {w:World S p α} {x}:
   M.Reads h w x X↔M.state h w x≤X:=by
 constructor
 · intro r i
   exact ((M.pane i).dual_anti (r i)).trans ((M.pane i).dual_dual (hx i)).le
 · intro s i
   exact ((M.pane i).dual_anti (s i)).trans ((M.pane i).dual_dual
    ((M.ray i).hear_floor (fit i) w x)).le
lemma reads_top (fit:M.Fits h) (w:World S p α) (x:α→ι→ℤ):
  M.Reads h w x ⊤ :=
 (M.reads_iff fit le_top).mpr le_top
lemma scan_pull {β:Type} (h:ℝ) (x:α→ι→ℤ) (X) (f:β→α):
  (M.scan h x X).pull f=M.scan h (x∘f) X:=by
 simp only [scan,Test.sum_pull,Ray.radio_pull]
lemma scan_shift (h:ℝ) (x:α→ι→ℤ) (X) (e:ℝ):
  (M.scan h x X).shift e=M.scan (h+e) x X:=by
 simp only [scan,Test.sum_shift,Ray.radio_shift]
lemma scan_additive [AddCommGroup α] (h:ℝ) (x:α →+(ι→ℤ)) (X):
  (M.scan h x X).Additive:=
 Test.additive_sum (fun _ _=>Ray.radio_additive ..)
lemma scan_bounded (h:ℝ) (x:α→ι→ℤ) (X):
  (M.scan h x X).Bounded h:=
 Test.bounded_sum.mpr (fun _ _=>Ray.radio_bounded _ _ _ _)
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
 {C:Ctx G.flow} {v:FinEmb F p}
variable [Flow.Laws G.flow]
lemma checks (fit:M.Fits h) (x:C.Ω→ι→ℤ) (X):
  Checks C v (M.scan h x X) (fun w=>M.Reads h w x X):=
 Checks.sum (fun i=>(M.ray i).checks (fit i) x _)
variable [Probing G]
lemma tune (fit:M.Fits h) (x:C.Ω→ι→ℤ) (hx:M.floor ι≤X) (hy:X≤Y):
  Pays C v (M.scan h x Y) (M.scan h x X)
   (∑i,(g.cell i).mu*P.len (X i) (Y i)):=by
 refine Pays.sum (fun i=> ?_) _
 rw [←(M.pane i).len_dual (hx i) (hy i)]
 exact ((M.ray i).tune (fit i) x ((M.pane i).floor_dual _) ((M.pane i).dual_anti (hy i))).enlarge
  (Test.le_total (fun j=>(M.ray j).radio h x ((M.pane j).dual (Y j))) i)
lemma price (fit:M.Fits h) (x:C.Ω→ι→ℤ) (hx:M.floor ι≤X):
  Pays C v 0 (M.scan h x X) (∑i,(g.cell i).mu*P.len (X i) ⊤):=by
 obtain ⟨w,att⟩:=attest C v 0
 exact ((M.checks fit x ⊤).free att (M.reads_top fit w x)).after_free
  (M.tune fit x hx le_top)
end Scanner
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
open Module
variable (w:World S p α) (E:Frame S) (c:Band)
def wave:(α→𝓞 K) →+Over K (W p w.M.A):=
 (w.M.oe E (E.slab c)).comp w.signal.toAddMonoidHom
open scoped Pointwise in
lemma slab_scale {t:ℝ} (ht:0< t):
  E.slab (c.scale t)=t•E.slab c:=by
 ext q
 obtain ⟨q,rfl⟩: ∃r,q=t•r:=⟨_,(smul_inv_smul₀ ht.ne' q).symm⟩
 rw [Set.smul_mem_smul_set_iff₀ ht.ne']
 exact c.mul_mem_scale ht q.fst
lemma wave_tag [IsGalois ℚ K] (i:Node K J) (n:ℕ) (f:α→𝓞 K):
  P.overMap _ (P.β i^n)∣wave w E c f↔
  w.Tag E (E.slab (c.scale (rho p i.1.val))) (color ν i) n f:=by
 rw [map_pow,←P.mem_branch_pow,slab_scale _ _ (rho_pos ..)]
 exact (w.tag_iff_shift E (E.slab_cell c) _ _ _ _).symm
variable {L:Type}
def waves (x:α→L→𝓞 K):L→Over K (W p w.M.A):=
 fun l=>wave w E c (fun a=>x a l)
namespace Ray
variable (R:Ray P S) {h:ℝ}
variable (b:Basis ι ℤ (𝓞 K))
lemma waves_xray (x:α→L→𝓞 K):
  xray b (waves w R.E R.c x)=R.imageTone w (stave b∘x):=by
 funext j
 rw [xray_apply,waves]
 unfold wave;rw [AddMonoidHom.comp_apply,Model.coord_oe]
 exact congrArg (w.M.wact.e R.E (R.E.slab R.c)) (w.coord_signal b j.2 (fun a=>x a j.1))
lemma hear_extended [Fintype L] (fit:R.Fits h)
  {x:α→L→𝓞 K} {X:Plane P L}
  (mem:waves w R.E R.c x∈extend X w.M.A):
  R.D.dual (flat b X)≤R.hears h w (stave b∘x):=by
 intro r hr
 refine R.hear_of_proj fit ?_
 rw [←R.waves_xray]
 exact extended_dot b R.D mem hr
end Ray
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Stage Filter
variable {K:Type} [Field K] {R:Stage K}
namespace Knife
variable (d:Knife)
def tie (N:ℕ) (p:R.Point) (x y:R.A):=
 p.e (x*y)-d.select N p x y-d.select N p y x
def Near (r a:ℝ):=d.lo r≤a∧a≤d.hi r
lemma Near.pos {d:Knife} {r a} (h:d.Near r a) (hr:0<r):0<a:=
 (d.lo_pos hr).trans_le h.1
def Tied (x y z:R.A):=
 ∀ᶠ n in atTop,∀p:R.Point,p.e z=d.tie n p x y
variable (N:ℕ) (p:R.Point) {x y z:R.A}
lemma symmetric (x y):d.tie N p x y=d.tie N p y x:=by
 rw [tie,tie,mul_comm x y,sub_right_comm]
lemma tie_form:R.Form (d.tie N p):=
 ((Form.mul.post (.slice _)).minus (d.form N p)).minus (d.form N p).flip
lemma tie_rate (x y):R.Rate p.r (d.tie N p x y):=
 ⟨((p.loc.ge _).sub (d.rate N p _ _).ge).sub (d.rate N p _ _).ge,
  ((p.loc.le _).sub (d.rate N p _ _).le).sub (d.rate N p _ _).le⟩
variable {d N p}
lemma near (hd:d.t=1/2) {a b}
   (hx:R.Rate a x) (hy:R.Rate b y) (e:a+b=p.r)
   (h:d.tie N p x y≠0):d.Near p.r a:=by
 have mid:d.lo p.r+d.hi p.r=p.r:=by unfold lo hi;rw [hd];ring
 constructor
 · by_contra! lt
   exact h (by rw [tie,d.zero N p hx lt,d.raw N p hy (by linarith only [e,mid,lt]),mul_comm x y,sub_zero,sub_self])
 · by_contra! gt
   exact h (by rw [tie,d.raw N p hx gt,d.zero N p hy (by linarith only [e,mid,gt]),sub_self,sub_zero])
variable {P Q V:R.Port}
lemma tie_port (hd:d.t=1/2) (hx:R.Pos x) (hy:R.Pos y)
   (h: ∀u v:R.Point,u.r+v.r=p.r→d.Near p.r u.r→d.Near p.r v.r→
    V (d.tie N p (u.e x) (v.e y))):
   V (d.tie N p x y):=by
 refine ((d.tie_form N p).double (d.tie_rate N p) hx hy).port ?_
 intro i j a b jn
 by_cases hz:d.tie N p (R.slice i x) (R.slice j y)=0
 · rw [hz];exact V.zero
 have ha:=near hd (jn.left _) (jn.right _) jn.eq hz
 rw [symmetric] at hz
 have hb:=near hd (jn.right _) (jn.left _) jn.flip.eq hz
 exact h ⟨i,a,ha.pos p.pos,jn.left⟩ ⟨j,b,hb.pos p.pos,jn.right⟩ jn.eq ha hb
lemma tie_on (hd:d.t=1/2) (hx:R.Pos x) (hy:R.Pos y)
  (hp:P.All) (hq:Q.All) (hv:V.All) (prod:P.Product Q V)
  (mx:P.On x) (my:Q.On y):V (d.tie N p x y):=
 tie_port hd hx hy (fun u v _ _ _=>
  (d.tie_form N p).pass hp.hardy hq.hardy hv.hardy prod (mx u) (my v))
namespace Tied
lemma localize (h:d.Tied x y z) (hd:d.t=1/2)
  (hx:R.Pos x) (hy:R.Pos y)
  (hv:V.All)
  (g: ∀u v:R.Point,u.r+v.r=p.r→d.Near p.r u.r→d.Near p.r v.r→
   ∃P Q:R.Port,P.All∧Q.All∧P.Product Q V∧P (u.e x)∧Q (v.e y)):
  V (p.e z):=by
 obtain ⟨N,e⟩:=h.exists
 rw [e]
 refine tie_port hd hx hy (fun u v r a b=> ?_)
 obtain ⟨P,Q,hp,hq,m,f,g⟩:=g u v r a b
 exact (d.tie_form N p).pass hp.hardy hq.hardy hv.hardy m f g
lemma on (h:d.Tied x y z) (hd:d.t=1/2) (hx:R.Pos x) (hy:R.Pos y)
  (hp:P.All) (hq:Q.All) (hv:V.All) (prod:P.Product Q V)
  (mx:P.On x) (my:Q.On y):V.On z:=
 fun _=>h.localize hd hx hy hv (fun _ _ _ _ _=>⟨P,Q,hp,hq,prod,mx _,my _⟩)
lemma ideal (h:d.Tied x y z) (hd:d.t=1/2) (hx:R.Pos x) (hy:R.Pos y)
  (hp:P.All) (hi:P.Ideal) (mx:P.On x):P.On z:=
 h.on hd hx hy hp Port.top_all hp hi.product_top mx (fun _=>trivial)
lemma congr (h:d.Tied x y z) {x' y' z':R.A} (h':d.Tied x' y' z')
  (hd:d.t=1/2) (hx:R.Pos x) (hy:R.Pos y)
  (hx':R.Pos x') (hy':R.Pos y')
  (hp:P.All) (hi:P.Ideal) (mx:P.On (x-x')) (my:P.On (y-y')):
  P.On (z-z'):=by
 obtain ⟨N,e,e'⟩:=(h.and h').exists
 intro p
 have a:P (d.tie N p (x-x') y):=
  tie_on hd (hx.sub hx') hy hp Port.top_all hp hi.product_top mx (fun _=>trivial)
 have b:P (d.tie N p x' (y-y')):=
  tie_on hd hx' (hy.sub hy') Port.top_all hp hp hi.product_top.symm (fun _=>trivial) my
 rw [(d.tie_form ..).sub1] at a
 rw [(d.tie_form ..).sub2] at b
 rw [map_sub,e,e',←sub_add_sub_cancel _ (d.tie N p x' y)]
 exact a.add b
lemma scale (h:d.Tied x y z) (a b:K):
  d.Tied (a•x) (b•y) ((a*b)•z):=by
 filter_upwards [h] with n e
 intro p
 rw [map_smul,e,(d.tie_form ..).smul1,(d.tie_form ..).smul2,smul_smul]
end Tied
section
variable (hd:d.t=1/2) (hp:P.All) (hq:Q.All)
 (prod:P.Product P Q) (twice: ∀x,Q x→V (x+x))
include hd hp hq prod twice in
private lemma split_diag
  (hx:R.Pos x) (mx:P.On x)
  (h:V (d.tie N p x x)) {c:ℝ} (hc:c≠0):
  V (d.tie N p (R.below c x) (R.below c x))∧
  V (d.tie N p (R.above c x) (R.above c x)):=by
 let u:=R.below c x
 let v:=R.above c x
 have e:u+v=x:=R.split hc x
 have quv:Q (d.tie N p u v):=by
  apply tie_on hd (hx.below hc) (hx.above hc) hp hp hq prod
  · intro s
    change P (R.slice s.i (R.below c x))
    rw [R.slice_below s.i hc x]
    exact (mx s).below hc
  · intro s
    change P (R.slice s.i (R.above c x))
    rw [R.slice_above s.i hc x]
    exact (mx s).above hc
 have m:=d.tie_form N p
 have sum:V (d.tie N p u u+d.tie N p v v):=by
  rw [←e,m.add1,m.add2,m.add2,d.symmetric N p v u] at h
  have:=h.sub (twice _ quv)
  convert this using 1
  abel
 have lu:R.Lt (c+c) (d.tie N p u u):=
  m.pass lt_all.hardy lt_all.hardy lt_all.hardy
    (lt_prod hc hc) (R.below_lt _ _) (R.below_lt _ _)
 have gv:R.Gt (c+c) (d.tie N p v v):=
  m.pass gt_all.hardy gt_all.hardy gt_all.hardy
    (gt_prod hc hc) (R.above_gt _ _) (R.above_gt _ _)
 have ne:c+c≠0:=by intro e;apply hc;linarith only [e]
 have uok:=sum.below ne
 have vok:=sum.above ne
 rw [map_add,lu.below_eq ne,gv.below_zero ne,add_zero] at uok
 rw [map_add,lu.above_zero ne,gv.above_eq ne,zero_add] at vok
 exact ⟨uok,vok⟩
include hd hp hq prod twice in
theorem diagonal {W:R.Port}
   (strict: ∀x,P x→V (x^2)→W x)
   (hx:R.Pos x) (mx:P.On x) (t:d.Tied x x z) (hz:V.On z):
   W.On x:=by
 obtain ⟨N,e⟩:=t.exists
 apply W.on_of_slab
 intro a b ha hab
 have hb:=ha.trans hab
 let y:=R.slab a b x
 have py:P y:=mx.slab ha hb
 have sqon (p:R.Point):V (p.e (y*y)):=by
   have got:V (d.tie N p y y):=by
    have bb:=(split_diag hd hp hq prod twice hx mx (e p ▸ hz p) hb.ne').1
    exact (split_diag hd hp hq prod twice (hx.below hb.ne')
     (by
      intro s
      unfold Point.e
      rw [R.slice_below s.i hb.ne' x]
      exact (mx s).below hb.ne') bb ha.ne').2
   have sel:=(d.form N p).pass hp.hardy hp.hardy hq.hardy prod py py
   rw [tie,sub_sub] at got
   simpa only [sub_add_cancel] using got.add (twice _ sel)
 have lo:R.Ge a y:=(R.slab_gt _ _ _).ge ha.ne'
 have hi:R.Le b y:=(R.slab_lt ha.ne' _ _).le hb.ne'
 apply strict _ py
 rw [sq]
 apply V.of_slice
 intro i
 by_cases g:R.slice i (y*y)=0
 · rw [g];exact V.zero
 obtain ⟨r,l,_,hr⟩:=bounded_slice ((ge_prod lo lo).slice i) ((le_prod hi hi).slice i) g
 exact sqon ⟨i,r,(add_pos ha ha).trans_le l,hr⟩
end
end Knife
namespace Game
open Real Encoder
variable (G:Game K) [G.Live] {z:Zoom K} {C g a b:ℝ} {x y:G.Signal}
theorem tie (hf:Fuel z C) {d:Knife} (hg:32≤g)
   (hd:exp (-g)≤d.eta) (hx:Width z a x) (hy:Width z b y):
   G.Get g (fun U=>
    ∃v,Width z (a+b+2*C*g) v∧ ∀w∈U,d.Tied (w.e x) (w.e y) (w.e v)):=by
 have hg':32≤g+1:=by linarith
 have hd':exp (-(g+1))≤d.eta:=
   (exp_le_exp.mpr (by linarith: -(g+1)≤ -g)).trans hd
 refine ((G.selector hf hg' hd' hx hy).both
   (G.selector hf hg' hd' hy hx) le_rfl le_rfl).map ?_
 rintro U ⟨⟨u,wu,cu⟩,⟨v,wv,cv⟩⟩
 have:=hf.big
 refine ⟨x*y-u-v,?_,?_⟩
 · have cg:=mul_le_mul_of_nonneg_left hg (show 0≤C by linarith)
   exact ((((hx.mul hy).mono (by linarith)).sub wu).sub (wv.mono (by linarith))).mono
    (by linarith)
 intro w hw
 filter_upwards [cu w hw,cv w hw] with N e f
 intro p
 simp only [map_sub,map_mul,e,f,Knife.tie]
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open WPrism Wind Spectrum DeskTheory
open OAI.NumberTheory.RankCircuits.Flow (Ctx Test)
open NumberField
namespace Earshot
variable {ι:Type} [Fintype ι] {S:Scene} {p:Nat.Primes}
variable {F:Type} [Field F] [NumberField F] {G:Setup F S} {C:Ctx G.flow} {v:FinEmb F p}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {I:Type} [Fintype I]
variable {a:Chart S ι} {k:Sector ι}
variable (R:Ray P S) {h:ℝ} {x:C.Ω→I→ℤ}
variable [Flow.Laws G.flow] [Probing G]
lemma pay_row (focused:R.E=frame a) (hv:Baffled C v a k x)
  {t w} (att:Attest C v t w) (r)
  (pHit:(p.val:P.R)•r∈R.hears h w x)
  (uHit:P.u•r∈R.hears h w x):
  Pays C v t (.probe h R.label (P.tone x r)) (k.mass*(R.c.mu*P.μ)):=by
 rw [R.heard,tone_smul,map_natCast,hit_p] at pHit
 rw [R.heard,tone_smul,hit_teich P.teich P.teich_norm,zero_sub] at uHit
 rcases R with ⟨D,E,b⟩
 change E=_ at focused
 subst E
 exact pay_probe hv att P.μ_pos.le (g:=P.tone id r) (m:=D.k) (b:=b) (h:=h)
  pHit uHit
lemma ray_step (focused:R.E=frame a) (hv:Baffled C v a k x)
  (fit:R.Fits h) {X r} (s:Step X r):
  Pays C v (R.radio h x X) (R.radio h x (annex X r)) (k.mass*(R.c.mu*P.μ)):=by
 have old:=R.checks (v:=v) fit x X
 obtain ⟨w,att⟩:=attest C v (R.radio h x X)
 have hX:=old.forces_self att
 rw [←add_zero (k.mass*(R.c.mu*P.μ))]
 refine (pay_row R focused hv att r (hX s.p) (hX s.u)).step ?_
 exact (old.add Checks.probe).implies (R.checks fit x _)
  (fun _ ww=>annex_le.mpr ww)
lemma ray_tune (focused:R.E=frame a) (hv:Baffled C v a k x)
   (fit:R.Fits h) {X Y} (hx:R.D.floor I≤X) (xy:X≤Y):
   Pays C v (R.radio h x X) (R.radio h x Y) (k.mass*(R.c.mu*P.len X Y)):=by
 refine R.D.induct (fun A B=>Pays C v (R.radio h x A) (R.radio h x B)
   (k.mass*(R.c.mu*P.len A B))) ?_ ?_ hx xy
 · intro A _
   rw [P.len_zero le_rfl,mul_zero,mul_zero]
   exact Pays.free le_rfl
 · intro A r B m s b ih
   have i:A≤annex A r:=le_sup_left
   rw [←P.len_add (R.D.finite m B) i b,s.len_annex,mul_add,mul_add]
   exact (ray_step R focused hv fit s).chain ih
lemma tune {g:Mesh p} (M:Scanner g P S)
  (focused:M.E=frame a) (hv:Baffled C v a k x)
  (fit:M.Fits h) {X Y} (hx:M.floor I≤X) (hy:X≤Y):
  Pays C v (M.scan h x Y) (M.scan h x X)
   (k.mass*(∑i,(g.cell i).mu*P.len (X i) (Y i))):=by
 rw [Finset.mul_sum]
 refine Pays.sum (fun i=> ?_) _
 rw [←(M.pane i).len_dual (hx i) (hy i)]
 exact (ray_tune (M.ray i) focused hv (fit i) ((M.pane i).floor_dual _)
   ((M.pane i).dual_anti (hy i))).enlarge
  (Test.le_total (fun j=>(M.ray j).radio h x ((M.pane j).dual (Y j))) i)
end Earshot
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
namespace ACT.Grid
variable {G:Grouping A} {s:Spec ι} {B:Block G}
variable (L:Grid s B)
lemma fuel (a:L.Key):
  (L.facet a).fuel=L.l*(Nat.card B.J*L.α):=by
 change (∑_:Fin L.l,∑_:Fin (Nat.card B.J),L.α)=_
 simp
def ore (B:Block G):=Nat.card B.J*dens ι B.Rx* ∏k,B.w k
variable {L} (g:L.Good)
include g
namespace Good
lemma total:
  (∑ᶠ a,(L.facet a).fuel)=
   ((L.H*(L.V:ℝ))^s.axes.card*L.l)*
    ((1-s.q)*L.r^dim ι)*ore B:=by
 simp_rw [fuel]
 rw [finsum_eq_sum_of_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
  ←Nat.card_eq_fintype_card]
 have v:(0:ℝ)<L.U:=by exact (mul_pos (add_pos zero_lt_one g.block.t_pos) (g.spec.P_pos.trans_le g.v)).trans_le g.u
 have vol:
   (L.U:ℝ)^s.axes.card*(∏k,L.wx k)=
    L.r^dim ι* ∏k,B.w k:=by
  have U:(L.U:ℝ)^s.axes.card=
    ∏k,if k∈s.axes then (L.U:ℝ) else 1:=by
   rw [←Finset.prod_filter];simp
  rw [U,dim,←Finset.card_univ,←Finset.prod_const,
   ←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _=> ?_
  unfold wx
  split<;> field_simp
 rw [Key,card_square,α,ore]
 push_cast
 linear_combination
  ((L.H:ℝ)*L.V)^s.axes.card*L.l*Nat.card B.J*(1-s.q)*dens ι B.Rx*vol
lemma flood:
   (1-10^4*s.q)*B.claim*s.h≤
    (1-1000*s.q)* ∑ᶠ a,(L.facet a).fuel:=by
 have he:B.claim*s.h=Nat.card B.I*ore B:=by
   rw [Block.claim,ore,Fintype.prod_option,g.block.w_none]
   ring
 rw [g.total,mul_assoc _ B.claim,he,
   ←mul_assoc _ _ (ore B),←mul_assoc _ _ (ore B)]
 rcases (Nat.card B.J).eq_zero_or_pos with h | h
 · simp [ore,h]
 refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg
   (mul_nonneg (Nat.cast_nonneg _) (dens_pos _ g.block.Rx_pos).le)
   (Finset.prod_nonneg fun _ _=>(g.block.w_pos _).le))
 have tiny:=g.spec.cashbox
 have scalar:
    1-10^4*s.q≤(1-1000*s.q)*((1-200*s.q)*((1-s.q)*(1-s.q))):=by
   have n:0≤1-200*s.q:=by linarith only [g.spec.q_le]
   have m:0≤1-1000*s.q:=by linarith only [g.spec.q_le]
   have l:1-202*s.q≤(1-200*s.q)*((1-s.q)*(1-s.q)):=by
    linarith only [mul_le_mul_of_nonneg_left (show 1-2*s.q≤(1-s.q)*(1-s.q) by nlinarith [sq_nonneg s.q]) n,sq_nonneg s.q]
   linarith only [mul_le_mul_of_nonneg_left l m,sq_nonneg s.q,g.spec.q_pos]
 refine (mul_le_mul_of_nonneg_right scalar (Nat.cast_nonneg _)).trans ?_
 rw [mul_assoc _ ((1-200*s.q)*_),mul_right_comm (1-200*s.q)]
 have p:0≤1-1000*s.q:=by linarith only [g.spec.q_le]
 have q:0≤1-s.q:=by linarith only [g.spec.q_le]
 gcongr _*(?_*(_* ?_))
 · exact g.yield h
 · exact g.trim
end Good
end ACT.Grid
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Tally
open scoped BigOperators
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
 {S:Scene} {P:Setup F S}
def recolor (σ:Gal(K/ℚ)) (x:Batch P K):Batch P K:=
 let f:=RingOfIntegers.mapRingHom σ.symm.toAlgHom.toRingHom
 have hi:Function.Injective f:=
   fun _ _ h=>Subtype.ext (σ.symm.injective (congrArg Subtype.val h))
 { x with
   signal:=fun a l=>f (x.signal a l)
   inj:=fun _ _ h=>x.inj (funext fun l=>hi (congrFun h l)) }
variable (ι:K →+* F)
lemma recolor_tag {x:Batch P K} {b:Band} {m:ℕ} (h:x.Tagged ι b m)
  (σ:Gal(K/ℚ)):
  (recolor σ x).Tagged (paint ι σ) b m:=
 fun l=>(h l).map σ.symm.toAlgHom.toRingHom _ (RingHom.ext fun _=>
  congrArg ι (σ.apply_symm_apply _))
lemma recolor_cube {x:Batch P K} {w} (h:x.Cube w) (σ:Gal(K/ℚ)):
  (recolor σ x).Cube w:=
 fun a l τ=>h a l (τ.comp σ.symm.toAlgHom.toRingHom)
def prior (t:Finset ℝ) (j:ℝ):=
 insert 0 (t.filter fun i=>i<j)
structure Offered (b:ℝ→Band) (m:ℝ→ℕ) (x:ℝ→Batch P K)
  (c:ℝ→Cut) (t:Finset ℝ) (s w:ℝ):Prop where
 pos: ∀i∈t,0< i
 sorted:Ordered b (insert 0 t)
 ready: ∀j∈t,Ready K b m (prior t j) j (c j) s w
 cube: ∀i∈insert 0 t,(x i).Cube (w+i)
 tag: ∀i∈insert 0 t,(x i).Tagged ι (b i) (m i)
variable {b:ℝ→Band} {m:ℝ→ℕ} {x:ℝ→Batch P K}
 {c:ℝ→Cut} {t:Finset ℝ} {s w:ℝ} {ι}
lemma Offered.drop {j} (h:Offered ι b m x c (insert j t) s w)
  (lt: ∀i∈t,i<j):Offered ι b m x c t s w where
 pos _ hi:=h.pos _ (Finset.mem_insert_of_mem hi)
 sorted:=h.sorted.subset (by simp)
 ready i hi:=by
  simpa [prior,Finset.filter_insert,(lt i hi).not_gt]
   using h.ready i (Finset.mem_insert_of_mem hi)
 cube _ hi:=h.cube _ (by rw [Finset.insert_comm];exact Finset.mem_insert_of_mem hi)
 tag _ hi:=h.tag _ (by rw [Finset.insert_comm];exact Finset.mem_insert_of_mem hi)
variable [IsGalois ℚ K] [Laws P] [Rebates P] [Spectrum.WAPI]
def tray (s w:ℝ) (x:ℝ→Batch P K) (t:Finset ℝ):=
 point s (x 0)+ ∑i∈t,(point s (x i)+s*paid K w i)
lemma Offered.build (h:Offered ι b m x c t s w) (σ:ℝ→Gal(K/ℚ)):
  ∃z:Batch P K,
    z.Cube w∧
    (∀i∈insert 0 t,z.Tagged (paint ι (σ i)) (b i) (m i))∧
    point s z≤tray s w x t-
     ∑p∈pairs (insert 0 t),m p.1*(m p.2:ℝ)*
      saving ι (c p.2) (b p.1) (b p.2) (σ p.1) (σ p.2):=by
 induction t using Finset.induction_on_max with
 | empty=>
  refine ⟨recolor (σ 0) (x 0),recolor_cube ?_ _,?_,?_⟩
  · simpa using h.cube 0 (by simp)
  · simp only [Finset.insert_empty,Finset.mem_singleton,forall_eq]
    exact recolor_tag ι (h.tag 0 (by simp)) _
  simp only [tray,Finset.insert_empty,pairs_singleton,Finset.sum_empty,sub_zero,add_zero]
  exact le_rfl
 | insert j t lt ih=>
  obtain ⟨y,cy,ty,hy⟩:=ih (h.drop lt)
  have r:=h.ready j (by simp)
  rw [prior,Finset.filter_insert,ite_eq_right (lt_irrefl j),
    Finset.filter_true_of_mem lt] at r
  obtain ⟨z,cz,tz,hz⟩:=merge ι σ r y (recolor (σ j) (x j))
    cy (recolor_cube (h.cube j (by simp)) _) ty
    (recolor_tag ι (h.tag j (by simp)) _)
  rw [Finset.insert_comm (0:ℝ) j]
  refine ⟨z,cz,tz,hz.trans ?_⟩
  rw [show point s (recolor (σ j) (x j))=point s (x j) from rfl]
  rw [pairs_add r.above,tray,Finset.sum_insert (show j∉t from fun e=>(lt j e).false)]
  rename_i hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8;letI: ∀{K:Type _} [Field K] [LinearOrder K] [IsStrictOrderedRing K],OAI.NumberTheory.RankCircuits.Cash.Proof.Setup K:=fun {_} f o h=>⟨f,o,h⟩;exact (let _s0:=Cash.Proof.z;
let _s1:=Cash.Proof.azl _s0;
let _s2:=Cash.Proof.pre (paid K w j) 1 Cash.Proof.eps;
let _s3:=Cash.Proof.pre s 1 _s2;
let _s4:=Cash.Proof.leaf { p:=0,n:=1,d:=0 } (Cash.Proof.pre (point s y) 1 Cash.Proof.eps);
let _s5:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } (Cash.Proof.pre (point s y) 1 Cash.Proof.eps);
let _s6:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } (Cash.Proof.pre (point s (x j)) 1 Cash.Proof.eps);
let _s7:= ∑x_1∈t,(point s (x x_1)+s*paid K w x_1);
let _s8:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s3;
let _s9:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } (Cash.Proof.pre (point s (x 0)) 1 Cash.Proof.eps);
let _s10:=Cash.Proof.pre _s7 1 Cash.Proof.eps;
let _s11:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s10;
let _s12:=Cash.Proof.node _s5 _s8;
let _s13:=Cash.Proof.node _s6 _s8;
let _s14:= ∑p∈pairs (insert 0 t),↑(m p.1)* ↑(m p.2)*saving ι (c p.2) (b p.1) (b p.2) (σ p.1) (σ p.2);
let _s15:=Cash.Proof.normAtom _s14;
let _s16:=Cash.Proof.pre _s14 1 Cash.Proof.eps;
let _s17:=point s (x 0)+(point s (x j)+s*paid K w j+_s7);
let _s18:=tray s w x t-_s14;
let _s19:= ∑i∈insert 0 t,↑(m (i,j).1)* ↑(m (i,j).2)*saving ι (c (i,j).2) (b (i,j).1) (b (i,j).2) (σ (i,j).1) (σ (i,j).2);
let _s20:=Cash.Proof.node _s8 _s11;
let _s21:=Cash.Proof.node (Cash.Proof.leaf { p:=0,n:=1,d:=0 } (Cash.Proof.pre (point s (x 0)) 1 Cash.Proof.eps)) (Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s10);
let _s22:=Cash.Proof.node _s9 _s11;
let _s23:=Cash.Proof.aj _s9 _s11;
let _s24:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s16;
let _s25:=Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s16;
let _s26:=Cash.Proof.normAtom _s19;
let _s27:=point s y+point s (x j)+s*paid K w j- ∑i∈insert 0 t,↑(m i)* ↑(m j)*saving ι (c j) (b i) (b j) (σ i) (σ j);
let _s28:=Cash.Proof.cLeaf _s16 { p:=0,n:=1,d:=0 } { p:=1,n:=0,d:=0 } (Eq.refl true);
let _s29:=Cash.Proof.cLeaf _s16 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true);
let _s30:=Cash.Proof.pre _s19 1 Cash.Proof.eps;
let _s31:=Cash.Proof.node _s6 _s12;
let _s32:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s30;
let _s33:=Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s30;
let _s34:=Cash.Proof.cLeaf _s30 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true);
let _s35:=Cash.Proof.node _s6 _s20;
let _s36:=Cash.Proof.node _s8 _s22;
let _s37:=Cash.Proof.node (Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s3) _s24;
let _s38:=Cash.Proof.node _s8 _s25;
let _s39:=Cash.Proof.node _s32 (Cash.Proof.leaf { p:=0,n:=1,d:=0 } (Cash.Proof.pre (point s (x j)) 1 Cash.Proof.eps));
let _s40:=Cash.Proof.node _s33 _s6;
let _s41:=Cash.Proof.ajs _s6 _s33;
let _s42:=Cash.Proof.node _s6 _s36;
let _s43:=_s19+_s14;
let _s44:=Cash.Proof.node _s25 _s22;
let _s45:=Cash.Proof.node _s24 _s21;
let _s46:=Cash.Proof.node _s33 _s25;
let _s47:=Cash.Proof.node _s32 _s24;
let _s48:=Cash.Proof.node _s40 _s12;
let _s49:=Cash.Proof.node _s4 _s44;
let _s50:=Cash.Proof.node _s5 _s45;
let _s51:=Cash.Proof.node _s38 _s22;
let _s52:=Cash.Proof.node _s37 _s21;
let _s53:=Cash.Proof.normMul s (paid K w j) (Cash.Proof.leaf { p:=1,n:=0,d:=0 } (Cash.Proof.pre s 1 Cash.Proof.eps)) (Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s2) _s8 (Cash.Proof.normAtom s) (Cash.Proof.normAtom (paid K w j)) (Cash.Proof.mLeaf (Cash.Proof.pre s 1 Cash.Proof.eps) _s2 _s3 { p:=1,n:=0,d:=0 } { p:=1,n:=0,d:=0 } { p:=1,n:=0,d:=0 } (Cash.Proof.preL s Cash.Proof.eps _s2 _s2 1 (Cash.Proof.epsL _s2)) (Eq.refl true));
let _s54:=_s17-_s43;
let _s55:=Cash.Proof.both _s9 _s11 (Cash.Proof.leaf { p:=0,n:=1,d:=0 } (Cash.Proof.pre (point s (x 0)) 1 Cash.Proof.eps)) (Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s10) _s0 _s0 _s0 (Cash.Proof.cLeaf (Cash.Proof.pre (point s (x 0)) 1 Cash.Proof.eps) { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true)) (Cash.Proof.cLeaf _s10 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true)) _s1;
let _s56:=Cash.Proof.node _s39 _s52;
let _s57:=Cash.Proof.node _s40 _s51;
let _s58:=Cash.Proof.both _s33 _s6 _s32 (Cash.Proof.leaf { p:=0,n:=1,d:=0 } (Cash.Proof.pre (point s (x j)) 1 Cash.Proof.eps)) _s0 _s0 _s0 (Cash.Proof.cLeaf _s30 { p:=0,n:=1,d:=0 } { p:=1,n:=0,d:=0 } (Eq.refl true)) (Cash.Proof.cLeaf (Cash.Proof.pre (point s (x j)) 1 Cash.Proof.eps) { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true)) _s1;
Classical.byContradiction fun h=>Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _s49 _s50 _s0 (Cash.Proof.certify Cash.Proof.Kind.ge (point s y) _s18 _s49 (Cash.Proof.normSub _s18 (point s y) _s44 _s4 _s49 (Cash.Proof.normSub (point s (x 0)+_s7) _s14 _s22 _s25 _s44 (Cash.Proof.normAdd (point s (x 0)) _s7 _s9 _s11 _s22 (Cash.Proof.normAtom (point s (x 0))) (Cash.Proof.normAtom _s7) _s23) (Cash.Proof.normNeg _s14 _s24 _s25 _s15 _s29) (Cash.Proof.ajs _s22 _s25)) (Cash.Proof.normNeg (point s y) _s5 _s4 (Cash.Proof.normAtom (point s y)) (Cash.Proof.cLeaf (Cash.Proof.pre (point s y) 1 Cash.Proof.eps) { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true))) (Cash.Proof.ajs _s44 _s4)) hy) (Cash.Proof.certify Cash.Proof.Kind.gt _s54 _s27 _s50 (Cash.Proof.normSub _s27 _s54 _s48 _s56 _s50 (Cash.Proof.normSub (point s y+point s (x j)+s*paid K w j) _s19 _s31 _s33 _s48 (Cash.Proof.normAdd (point s y+point s (x j)) (s*paid K w j) (Cash.Proof.node _s6 _s5) _s8 _s31 (Cash.Proof.normAdd (point s y) (point s (x j)) _s5 _s6 (Cash.Proof.node _s6 _s5) (Cash.Proof.normAtom (point s y)) (Cash.Proof.normAtom (point s (x j))) (Cash.Proof.ajs _s5 _s6)) _s53 (Cash.Proof.left1 _s6 _s5 _s8 _s12 _s31 (Cash.Proof.aj _s5 _s8) (Cash.Proof.aj _s6 _s12))) (Cash.Proof.normNeg _s19 _s32 _s33 _s26 _s34) (Cash.Proof.left0 _s6 _s12 _s33 _s40 _s48 _s41 (Cash.Proof.aj _s40 _s12))) (Cash.Proof.normNeg _s54 _s57 _s56 (Cash.Proof.normSub _s17 _s43 _s42 _s46 _s57 (Cash.Proof.normAdd (point s (x 0)) (point s (x j)+s*paid K w j+_s7) _s9 _s35 _s42 (Cash.Proof.normAtom (point s (x 0))) (Cash.Proof.normAdd (point s (x j)+s*paid K w j) _s7 _s13 _s11 _s35 (Cash.Proof.normAdd (point s (x j)) (s*paid K w j) _s6 _s8 _s13 (Cash.Proof.normAtom (point s (x j))) _s53 (Cash.Proof.aj _s6 _s8)) (Cash.Proof.normAtom _s7) (Cash.Proof.left1 _s6 _s8 _s11 _s20 _s35 (Cash.Proof.aj _s8 _s11) (Cash.Proof.aj _s6 _s20))) (Cash.Proof.right1 _s6 _s20 _s9 _s36 _s42 (Cash.Proof.right1 _s8 _s11 _s9 _s22 _s36 _s23 (Cash.Proof.aj _s8 _s22)) (Cash.Proof.aj _s6 _s36))) (Cash.Proof.normNeg _s43 _s47 _s46 (Cash.Proof.normAdd _s19 _s14 _s32 _s24 _s47 _s26 _s15 (Cash.Proof.aj _s32 _s24)) (Cash.Proof.both _s32 _s24 _s33 _s25 _s0 _s0 _s0 _s34 _s29 _s1)) (Cash.Proof.both _s6 _s36 _s33 _s25 _s40 _s51 _s57 _s41 (Cash.Proof.left0 _s8 _s22 _s25 _s38 _s51 (Cash.Proof.aj _s8 _s25) (Cash.Proof.aj _s38 _s22)) (Cash.Proof.aj _s40 _s51))) (Cash.Proof.both _s40 _s51 _s39 _s52 _s0 _s0 _s0 _s58 (Cash.Proof.both _s38 _s22 _s37 _s21 _s0 _s0 _s0 (Cash.Proof.both _s8 _s25 (Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s3) _s24 _s0 _s0 _s0 (Cash.Proof.cLeaf _s3 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true)) _s28 _s1) _s55 _s1) _s1)) (Cash.Proof.both _s40 _s12 _s39 _s52 _s0 _s50 _s50 _s58 (Cash.Proof.left1 _s5 _s8 _s52 _s45 _s50 (Cash.Proof.right0 _s37 _s21 _s8 _s24 _s45 (Cash.Proof.right0 (Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s3) _s24 _s8 _s0 _s24 (Cash.Proof.cLeaf _s3 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true)) (Cash.Proof.azl _s24)) (Cash.Proof.aj _s24 _s21)) (Cash.Proof.aj _s5 _s45)) (Cash.Proof.azl _s50))) (Cash.Proof.negLE ℝ _s27 _s54 h)) (Cash.Proof.both _s4 _s44 _s5 _s45 _s0 _s0 _s0 (Cash.Proof.cLeaf (Cash.Proof.pre (point s y) 1 Cash.Proof.eps) { p:=0,n:=1,d:=0 } { p:=1,n:=0,d:=0 } (Eq.refl true)) (Cash.Proof.both _s25 _s22 _s24 _s21 _s0 _s0 _s0 _s28 _s55 _s1) _s1)))
def south (m:ℕ) (b:Band):=m*b.mu
def spanU (b:ℝ→Band) (m:ℝ→ℕ) (t:Finset ℝ):=
 ∑i∈insert 0 t,south (m i) (b i)
def rate (K:Type) [Field K] [NumberField K] (b:ℝ→Band) (m:ℝ→ℕ) (t:Finset ℝ):=
 spanU b m t/finrank ℚ K
variable [Harvest P]
lemma Offered.price (h:Offered ι b m x c t (rate K b m t) w)
  (σ:ℝ→Gal(K/ℚ)):
  (∑p∈pairs (insert 0 t),m p.1*(m p.2:ℝ)*
     saving ι (c p.2) (b p.1) (b p.2) (σ p.1) (σ p.2))
    ≤ tray (rate K b m t) w x t:=by
 obtain ⟨z,_,tz,hz⟩:=h.build σ
 let e (i: ↥(insert 0 t:Finset ℝ)):Entry K:=⟨σ i,b i,m i⟩
 have sep:Separate e:=by
  intro i j ne _
  refine Set.disjoint_left.mpr fun a ha hb=> ?_
  rcases lt_or_gt_of_ne (Subtype.coe_injective.ne ne) with lt|lt
  · exact (h.sorted.sep _ i.property _ j.property lt).not_gt (hb.1.trans ha.2)
  · exact (h.sorted.sep _ j.property _ i.property lt).not_gt (ha.1.trans hb.2)
 have g:=Harvest.highSub z.desk ι e sep z.signal (fun i=>tz i i.property)
 have:DeskTheory.mu e=rate K b m t:=by
  unfold rate spanU
  rw [div_eq_inv_mul,←Finset.sum_attach]
  rfl
 rw [this,z.desk.H_inj z.inj] at g
 rename_i hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10;letI: ∀{K:Type _} [Field K] [LinearOrder K] [IsStrictOrderedRing K],OAI.NumberTheory.RankCircuits.Cash.Proof.Setup K:=fun {_} f o h=>⟨f,o,h⟩;exact (let _s0:=rate K b m t;
let _s1:=Cash.Proof.z;
let _s2:=Cash.Proof.eps;
let _s3:=z.N;
let _s4:=tray _s0 w x t;
let _s5:=Cash.Proof.pre _s3 1 _s2;
let _s6:=z.desk.e;
let _s7:=z.desk.ht;
let _s8:=_s3⁻¹;
let _s9:=Cash.Proof.pre _s4 1 _s2;
let _s10:=Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s5;
let _s11:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s5;
let _s12:=_s0*_s6;
let _s13:=Cash.Proof.normAtom _s8;
let _s14:=z.h-_s0*z.e;
let _s15:=Cash.Proof.pre _s6 1 _s2;
let _s16:=_s6/_s3;
let _s17:=Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s9;
let _s18:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s9;
let _s19:=Cash.Proof.pre _s8 1 _s2;
let _s20:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s15;
let _s21:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } (Cash.Proof.pre _s7 1 _s2);
let _s22:=Cash.Proof.cLeaf _s9 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true);
let _s23:=Cash.Proof.epsL _s19;
let _s24:=Cash.Proof.pre _s0 1 _s15;
let _s25:=_s0*_s16;
let _s26:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s19;
let _s27:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s24;
let _s28:=Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s24;
let _s29:=Cash.Proof.pre _s6 1 _s19;
let _s30:=Cash.Proof.pre _s7 1 _s19;
let _s31:= ∑p∈pairs (insert 0 t),↑(m p.1)* ↑(m p.2)*saving ι (c p.2) (b p.1) (b p.2) (σ p.1) (σ p.2);
let _s32:=Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s30;
let _s33:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s29;
let _s34:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s30;
let _s35:=Cash.Proof.pre _s0 1 _s29;
let _s36:=Cash.Proof.normAtom _s31;
let _s37:=Cash.Proof.pre _s31 1 _s2;
let _s38:=Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s35;
let _s39:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s35;
let _s40:=Cash.Proof.leaf { p:=0,n:=1,d:=0 } _s37;
let _s41:=_s4-_s31;
let _s42:=Cash.Proof.leaf { p:=1,n:=0,d:=0 } _s37;
let _s43:=Cash.Proof.node _s28 _s21;
let _s44:=Cash.Proof.node _s40 _s18;
let _s45:=Cash.Proof.node _s42 _s17;
let _s46:=Cash.Proof.preL _s6 _s2 _s19 _s19 1 _s23;
let _s47:=Cash.Proof.node _s34 _s38;
let _s48:=Cash.Proof.node _s32 _s39;
let _s49:=Cash.Proof.node _s40 _s39;
let _s50:=Cash.Proof.node _s32 _s49;
let _s51:=Cash.Proof.mLeaf (Cash.Proof.pre _s7 1 _s2) _s19 _s30 { p:=1,n:=0,d:=0 } { p:=1,n:=0,d:=0 } { p:=1,n:=0,d:=0 } (Cash.Proof.preL _s7 _s2 _s19 _s19 1 _s23) (Eq.refl true);
let _s52:=Cash.Proof.node _s50 _s18;
let _s53:=Cash.Proof.both _s34 _s38 _s32 _s39 _s1 _s1 _s1 (Cash.Proof.cLeaf _s30 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true)) (Cash.Proof.cLeaf _s35 { p:=0,n:=1,d:=0 } { p:=1,n:=0,d:=0 } (Eq.refl true)) (Cash.Proof.azl _s1);
Classical.byContradiction fun h=>Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _s47 _s48 _s1 (Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _s43 _s26 _s47 (Cash.Proof.certify Cash.Proof.Kind.ge _s12 _s7 _s43 (Cash.Proof.normSub _s7 _s12 _s21 _s28 _s43 (Cash.Proof.normAtom _s7) (Cash.Proof.normNeg _s12 _s27 _s28 (Cash.Proof.normMul _s0 _s6 (Cash.Proof.leaf { p:=1,n:=0,d:=0 } (Cash.Proof.pre _s0 1 _s2)) _s20 _s27 (Cash.Proof.normAtom _s0) (Cash.Proof.normAtom _s6) (Cash.Proof.mLeaf (Cash.Proof.pre _s0 1 _s2) _s15 _s24 { p:=1,n:=0,d:=0 } { p:=1,n:=0,d:=0 } { p:=1,n:=0,d:=0 } (Cash.Proof.preL _s0 _s2 _s15 _s15 1 (Cash.Proof.epsL _s15)) (Eq.refl true))) (Cash.Proof.cLeaf _s24 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true))) (Cash.Proof.ajs _s21 _s28)) g) (Or.resolve_right (Or.imp (fun h=>Cash.Proof.certify Cash.Proof.Kind.gt 0 _s8 _s26 (Cash.Proof.normSub _s8 0 _s26 _s1 _s26 _s13 (Cash.Proof.normNeg 0 _s1 _s1 Cash.Proof.normZero (Cash.Proof.azl _s1)) (Cash.Proof.azr _s26)) h) (fun h=>Cash.Proof.certify Cash.Proof.Kind.ge _s3 0 _s10 (Cash.Proof.normSub 0 _s3 _s1 _s10 _s10 Cash.Proof.normZero (Cash.Proof.normNeg _s3 _s11 _s10 (Cash.Proof.normAtom _s3) (Cash.Proof.cLeaf _s5 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true))) (Cash.Proof.azl _s10)) h) (Cash.Rules.inv_rule _s3).2.2.1) fun h=>Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _s10 _s11 _s1 h (Cash.Proof.certify Cash.Proof.Kind.gt 0 _s3 _s11 (Cash.Proof.normSub _s3 0 _s11 _s1 _s11 (Cash.Proof.normAtom _s3) (Cash.Proof.normNeg 0 _s1 _s1 Cash.Proof.normZero (Cash.Proof.azl _s1)) (Cash.Proof.azr _s11)) (Batch.N_pos z)) (Cash.Proof.cLeaf _s5 { p:=0,n:=1,d:=0 } { p:=1,n:=0,d:=0 } (Eq.refl true)))) (Cash.Proof.mulL _s28 _s21 _s26 _s38 _s34 _s47 (Cash.Proof.mLeaf _s24 _s19 _s35 { p:=0,n:=1,d:=0 } { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Cash.Proof.preL _s0 _s15 _s19 _s29 1 _s46) (Eq.refl true)) _s51 (Cash.Proof.ajs _s38 _s34))) (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _s52 _s45 _s48 (Cash.Proof.certify Cash.Proof.Kind.ge _s14 _s41 _s52 (Cash.Proof.normSub _s41 _s14 _s44 _s48 _s52 (Cash.Proof.normSub _s4 _s31 _s18 _s40 _s44 (Cash.Proof.normAtom _s4) (Cash.Proof.normNeg _s31 _s42 _s40 _s36 (Cash.Proof.cLeaf _s37 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true))) (Cash.Proof.ajs _s18 _s40)) (Cash.Proof.normNeg _s14 _s47 _s48 (Cash.Proof.normSub (_s7/_s3) _s25 _s34 _s38 _s47 (Eq.trans (Cash.Rules.div_rule _s7 _s3) (Cash.Proof.normMul _s7 _s8 _s21 _s26 _s34 (Cash.Proof.normAtom _s7) _s13 _s51)) (Cash.Proof.normNeg _s25 _s39 _s38 (Cash.Proof.normMul _s0 _s16 (Cash.Proof.leaf { p:=1,n:=0,d:=0 } (Cash.Proof.pre _s0 1 _s2)) _s33 _s39 (Cash.Proof.normAtom _s0) (Eq.trans (Cash.Rules.div_rule _s6 _s3) (Cash.Proof.normMul _s6 _s8 _s20 _s26 _s33 (Cash.Proof.normAtom _s6) _s13 (Cash.Proof.mLeaf _s15 _s19 _s29 { p:=1,n:=0,d:=0 } { p:=1,n:=0,d:=0 } { p:=1,n:=0,d:=0 } _s46 (Eq.refl true)))) (Cash.Proof.mLeaf (Cash.Proof.pre _s0 1 _s2) _s29 _s35 { p:=1,n:=0,d:=0 } { p:=1,n:=0,d:=0 } { p:=1,n:=0,d:=0 } (Cash.Proof.preL _s0 _s2 _s29 _s29 1 (Cash.Proof.epsL _s29)) (Eq.refl true))) (Cash.Proof.cLeaf _s35 { p:=1,n:=0,d:=0 } { p:=0,n:=1,d:=0 } (Eq.refl true))) (Cash.Proof.aj _s34 _s38)) _s53) (Cash.Proof.left0 _s40 _s18 _s48 _s50 _s52 (Cash.Proof.right1 _s32 _s39 _s40 _s49 _s50 (Cash.Proof.aj _s40 _s39) (Cash.Proof.aj _s32 _s49)) (Cash.Proof.aj _s50 _s18))) hz) (Cash.Proof.certify Cash.Proof.Kind.gt _s4 _s31 _s45 (Cash.Proof.normSub _s31 _s4 _s42 _s17 _s45 _s36 (Cash.Proof.normNeg _s4 _s18 _s17 (Cash.Proof.normAtom _s4) _s22) (Cash.Proof.aj _s42 _s17)) (Cash.Proof.negLE ℝ _s31 _s4 h)) (Cash.Proof.both _s50 _s18 _s42 _s17 _s48 _s1 _s48 (Cash.Proof.left1 _s32 _s49 _s42 _s39 _s48 (Cash.Proof.left0 _s40 _s39 _s42 _s1 _s39 (Cash.Proof.cLeaf _s37 { p:=0,n:=1,d:=0 } { p:=1,n:=0,d:=0 } (Eq.refl true)) (Cash.Proof.azl _s39)) (Cash.Proof.aj _s32 _s39)) _s22 (Cash.Proof.azr _s48))) _s53))
open Leaf
lemma Offered.price_avg (h:Offered ι b m x c t (rate K b m t) w)
  (q:ℝ→Prob (Gal(K/ℚ))):
  (∑p∈pairs (insert 0 t),m p.1*(m p.2:ℝ)*
   (q p.1).avg (fun σ=>(q p.2).avg (saving ι (c p.2) (b p.1) (b p.2) σ)))
   ≤ tray (rate K b m t) w x t:=by
 have g:=mix_pairs (insert 0 t) q (fun i j σ τ=>
  -(m i*(m j:ℝ)*saving ι (c j) (b i) (b j) σ τ))
  (c:= -tray _ _ _ _) (fun σ=>by
   rw [Finset.sum_neg_distrib]
   exact neg_le_neg (h.price σ))
 simpa only [Prob.avg_neg,←Prob.mul_avg,Finset.sum_neg_distrib,neg_le_neg_iff] using g
end OAI.NumberTheory.RankCircuits.DES
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Housing Wind Gems
open scoped Classical
theorem Dial.klog (d:Dial):
  d.k*Real.log 2=d.width*d.n:=
 (div_mul_cancel₀ _ (by exact (lt_of_lt_of_le (by norm_num) d.n_large).ne')).symm
namespace Stage
variable (t:Stage)
theorem sizeRow:(Nat.card t.Row:ℝ)=2*t.N:=by simp [Row]
theorem sizeLab (r:Shard):
  (Nat.card (t.RowLabel r):ℝ)=Nat.card r.label*(2*t.N):=by
 rw [←t.sizeRow,Nat.card_prod,Nat.cast_mul]
theorem rows_mass (c:t.stock.C):
  ∑ᶠ i,(t.site i c).mass=2*t.N*t.ω c:=by
 rw [ω,finsum_eq_sum_of_fintype,mul_div_cancel₀ _ (mul_pos (by norm_num:(0:ℝ)<2) (lt_of_lt_of_le (by norm_num) t.N_large)).ne']
theorem ω_upper (c):t.ω c≤ t.dens₀*t.eps^6:=by
 have h:=FSum.upper _ (fun i=>t.site_upper i c)
 rw [rows_mass,sizeRow] at h
 exact le_of_mul_le_mul_left h (mul_pos (by norm_num:(0:ℝ)<2) (lt_of_lt_of_le (by norm_num) t.N_large))
theorem ω_lower (c):t.eps^100≤ t.ω c:=by
 have h:=FSum.lower _ (fun i=>t.site_lower i c)
 rw [rows_mass,sizeRow] at h
 exact le_of_mul_le_mul_left h (mul_pos (by norm_num:(0:ℝ)<2) (lt_of_lt_of_le (by norm_num) t.N_large))
theorem site_two (i j c):(t.site i c).mass≤2*(t.site j c).mass:=by
 let a:=t.toEnv.factor*(t.stock.cell c).payload
 have h (k): |(t.site k c).mass-a| ≤ t.s^490*a:=(t.goodNode k c).mass t.valid
 have small:t.s^490≤1/10:=by exact (pow_le_of_le_one t.s_pos.le (t.s_small.trans (by norm_num)) (by decide)).trans (t.s_small.trans (by norm_num))
 have cancel (n:ℕ) (hn:0≤ t.s^n*a):0≤a:=
  nonneg_of_mul_nonneg_right hn (pow_pos t.s_pos n)
 have ha:0≤a:=cancel 490 ((abs_nonneg _).trans (h i))
 linarith only [(abs_le.mp (h i)).2,(abs_le.mp (h j)).1,mul_le_mul_of_nonneg_right small ha,ha]
theorem site_le (i c):(t.site i c).mass≤2*t.ω c:=by
 have h:=FSum.lower _ (fun j=>t.site_two i j c)
 rw [←mul_finsum,rows_mass,sizeRow,mul_left_comm 2 _ (t.ω c)] at h
 exact le_of_mul_le_mul_left h (mul_pos (by norm_num:(0:ℝ)<2) (lt_of_lt_of_le (by norm_num) t.N_large))
theorem W_upper:t.W≤ t.dens₀*t.eps^5:=by
 unfold W
 refine (div_le_self (finsum_nonneg fun _=>(t.ω_pos _).le) t.ratio_ge).trans ?_
 refine (FSum.upper _ (fun _=>t.ω_upper _)).trans ?_
 rw [Nat.card_prod]
 push_cast
 have he:=t.eps_pos
 have hd:0< t.dens₀:=normalizer_pos _
 have hm:(Nat.card t.stock.slot:ℝ)*(Nat.card t.D:ℝ)≤ t.eps⁻¹:=by
  have m:1≤ t.M:=(by norm_num:(1:ℝ)≤1000000).trans t.M_large
  have s:1≤ t.s⁻¹:=(one_le_inv₀ t.s_pos).mpr (t.s_small.trans (by norm_num))
  apply le_trans _ t.M_eps'
  apply le_trans _ (pow_le_pow_right₀ m (by decide:2≤(10000:ℕ)))
  rw [sq]
  exact mul_le_mul t.fits.count_slot (t.card.trans ((le_self_pow₀ s (by decide)).trans
   (t.s_z.trans t.z_M))) (Nat.cast_nonneg _) (zero_le_one.trans m)
 apply (mul_le_mul_of_nonneg_right hm (mul_pos hd (pow_pos he 6)).le).trans_eq
 field_simp
theorem W_fuel (i):t.W≤ t.eps*(t.fuelSite i).mass:=by
 exact t.W_upper.trans ((show t.dens₀*t.eps^5= t.eps*(t.dens₀*t.eps^4) by ring).trans_le
  (mul_le_mul_of_nonneg_left (t.fuel_lower i) t.eps_pos.le))
theorem W_le:t.W≤ t.eps:=by
 refine (t.W_fuel 0).trans (mul_le_of_le_one_right t.eps_pos.le (Sector.mass_le _))
theorem W_lower:t.eps^101≤ t.W:=by
 unfold W
 rw [le_div_iff₀ t.ratio_pos]
 refine le_trans ?_ (FSum.lower _ (fun _=>t.ω_lower _))
 have hi:(t.I.G:ℝ)≤ t.N:=
  (le_self_pow₀ (t.width_ge.trans t.width_le) (by decide:(10000:ℕ)≠0)).trans t.G_N
 have ha:(t.N:ℝ)≤ t.eps⁻¹:=
  (le_self_pow₀ (le_trans (by norm_num) t.N_large) (by decide:(10000:ℕ)≠0)).trans
   (t.N_n.trans (t.n_H.trans (((le_self_pow₀ (le_trans (by norm_num) t.H_large)
    (by decide:(10000:ℕ)≠0)).trans t.H_s).trans (inv_anti₀ t.eps_pos (t.eps_s.trans (pow_le_of_le_one t.s_pos.le (t.s_small.trans (by norm_num)) (by decide)))))))
 apply (mul_le_mul_of_nonneg_left (t.ratio_le.trans (hi.trans ha)) (pow_pos t.eps_pos _).le).trans
 rw [pow_succ,mul_assoc,mul_inv_cancel₀ t.eps_pos.ne',mul_one]
 exact le_mul_of_one_le_left (pow_pos t.eps_pos _).le (by exact_mod_cast Nat.card_pos)
theorem labs_mass (r:Shard) (c):
  (∑ᶠ i:t.RowLabel r,(t.site i.2 c).mass)=
   Nat.card (t.RowLabel r)*t.ω c:=by
 rw [FSum.prod]
 simp only [rows_mass,FSum.const,sizeLab,mul_assoc]
variable {r:Shard} (a:Shape (t.g r))
def mu:= ∑ᶠ z:a.slot,t.ω (a.cell z)
theorem mu_eq:t.mu a=a.vol*t.W/t.width:=by
 rw [eq_div_iff t.width_pos.ne',mu,finsum_mul,Shape.vol,finsum_mul]
 exact finsum_congr fun _=>(div_mul_cancel₀ _ t.W_pos.ne').symm
theorem mu_nn:0≤ t.mu a:=finsum_nonneg fun _=>(t.ω_pos _).le
theorem mass_single (i):
  ∑ᶠ z:a.slot,(t.site i (a.cell z)).mass≤2*t.mu a:=by
 rw [mu,mul_finsum]
 exact FSum.le fun z=>t.site_le _ _
abbrev Wire:=t.RowLabel r×a.slot
abbrev air (x:t.Wire a):=t.site x.1.2 (a.cell x.2)
abbrev focus (x:t.Wire a):=t.trimSite x.1.2 (a.cell x.2)
def see:a.Label ≃+(t.Wire a→t.R) where
 toFun v x:=a.coord (v x.1) x.2
 invFun f i:=a.coord.symm (fun z=>f (i,z))
 left_inv v:=by ext;simp
 right_inv f:=by ext;simp
 map_add' v w:=by ext;simp
theorem mass_total:
  ∑ᶠ x,(t.air a x).mass=Nat.card (t.RowLabel r)*t.mu a:=by
 rw [FSum.prod,FSum.comm,mu,mul_finsum]
 exact finsum_congr fun z=>t.labs_mass r (a.cell z)
theorem mass_vol:
  (∑ᶠ x,(t.air a x).mass)*(t.k*Real.log 2)= t.E r*a.vol:=by
 rw [t.mass_total,t.klog,E,t.mu_eq]
 field_simp [t.width_pos.ne']
theorem log_ring:Real.log (Nat.card t.R)= t.k*Real.log 2:=by
 simp [R,Nat.card_eq_fintype_card,ZMod.card,Real.log_pow]
def cap (r:Shard) (K:Sector (Axis t.d)):=
 K.mass*Real.log (Nat.card t.R)/t.E r
theorem caps:
  ∑ᶠ x,t.cap r (t.air a x)=a.vol:=by
 unfold cap
 rw [FSum.div,←finsum_mul,t.log_ring,t.mass_vol,
  mul_div_cancel_left₀ _ (t.E_pos r).ne']
theorem cap_row (i):
  ∑ᶠ x:t.Wire a,(if x.1.2= i then t.cap r (t.air a x) else 0)
  ≤a.vol/t.N:=by
 let row j:= ∑ᶠ z,t.cap r (t.site j (a.cell z))
 have h (l:t.RowLabel r):
    (∑ᶠ z,if l.2= i then t.cap r (t.air a (l,z)) else 0)=
    if l.2= i then row l.2 else 0:=by
  split
  · subst i;simp [air,row]
  · simp [*]
 rw [FSum.prod,finsum_congr h,FSum.prod]
 change (∑ᶠ _:r.label,∑ᶠ j,if j= i then row j else 0)≤_
 rw [FSum.const,finsum_eq_sum_of_fintype]
 simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
 unfold row cap
 rw [FSum.div,←finsum_mul,t.log_ring,t.klog]
 calc
  _≤Nat.card r.label*((2*t.mu a)*(t.width*t.n)/t.E r):=by
    have:=t.width_pos;have:=t.E_pos r
    gcongr
    exact t.mass_single ..
  _=_:=by
    have hn:(Nat.card r.label:ℝ)≠0:=(Nat.cast_pos.mpr Nat.card_pos).ne'
    rw [t.mu_eq,E,t.sizeLab]
    field_simp [hn,t.n_pos.ne',t.width_pos.ne',t.W_pos.ne']
end Stage
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
namespace Shard
structure Lift (r s:Shard) where
 fiber:Shard
 coord:s.label≃ fiber.label×r.label
abbrev prod (r s:Shard):Shard where
 label:=r.label×s.label
namespace Lift
variable {r s t:Shard}
abbrev I (u:Lift r s):=u.fiber.label
abbrev one (r:Shard):Lift r r where
 fiber:={label:=Unit}
 coord:=(Equiv.uniqueProd _ Unit).symm
abbrev repeatBy (r f:Shard):Lift r (f.prod r) where
 fiber:=f
 coord:= .refl _
abbrev trans (u:Lift r s) (v:Lift s t):Lift r t where
 fiber:=v.fiber.prod u.fiber
 coord:=v.coord.trans <|
  (.trans (.prodCongr (.refl _) u.coord) (Equiv.prodAssoc ..).symm)
def Same (u v:Lift r s):Prop:=
 ∃e:u.I≃v.I,∀a,v.coord a=(e (u.coord a).1,(u.coord a).2)
lemma common {J:Type} [Finite J] {s:J→Shard} (u:(j:J)→Lift r (s j)):
  ∃(t:Shard) (v:Lift r t),∀j,∃w,((u j).trans w).Same v:=by
 classical
 let:=Fintype.ofFinite J
 let f:Shard:={label:=(j:J)→(u j).I}
 refine ⟨_,repeatBy r f,fun j=> ?_⟩
 let d:Shard:={label:=(i:{i // i≠j})→(u i.val).I}
 let e:f.label≃d.label×(u j).I:=(Equiv.piSplitAt j _).trans (.prodComm ..)
 let w:Lift (s j) (f.prod r):=
  { fiber:=d
    coord:=((Equiv.prodCongr e (.refl _)).trans (.prodAssoc ..)).trans
     (.prodCongr (.refl _) (u j).coord.symm)}
 refine ⟨w,e.symm,fun a=> ?_⟩
 have h:(u j).coord (w.coord a).2=((e a.1).2,a.2):=
  (u j).coord.apply_symm_apply _
 change a=(e.symm ((e a.1).1,((u j).coord (w.coord a).2).1),((u j).coord (w.coord a).2).2)
 rw [h,Prod.eta,e.symm_apply_apply,Prod.eta]
end Lift
lemma common {J:Type} [Finite J] (s:J→Shard): ∃t,∀j,Nonempty (Lift (s j) t):=by
 let u (j:J):Lift .one (s j):=
  {fiber:=s j,coord:=(Equiv.prodUnique _ Unit).symm}
 obtain ⟨t,_,h⟩:=Lift.common u
 exact ⟨t,fun j=>(h j).nonempty⟩
end Shard
open Gems
namespace Shard.Lift
variable {r s:Shard} {t:Stage} (u:Lift r s)
def rep (t:Stage):t.RowLabel s≃u.I×t.RowLabel r:=
 (Equiv.prodCongr u.coord (.refl _)).trans (.prodAssoc ..)
abbrev glue (a:Shape (t.g r)):
  (u.I→a.Label) ≃+(t.adjust s a).Label where
 toFun p b:=p (u.rep t b).1 (u.rep t b).2
 invFun z i b:=z ((u.rep t).symm (i,b))
 left_inv p:=by
  funext i b
  dsimp
  rw [(u.rep t).apply_symm_apply]
 right_inv z:=by
  funext b
  simp
 map_add' _ _:=rfl
abbrev size:ℝ:=Fintype.card u.I
lemma size_pos:0<u.size:=Nat.cast_pos.mpr Fintype.card_pos
lemma E (t:Stage):t.E s=u.size*t.E r:=by
 rw [Stage.E,Stage.E,Nat.card_congr (u.rep t),Nat.card_prod,Nat.cast_mul,
  Nat.card_eq_fintype_card (α:=u.I)]
 unfold size
 ring
lemma Z (t:Stage):t.Z s=u.size*t.Z r:=by
 rw [Stage.Z,Stage.Z,u.E,mul_assoc]
end Lift
end Shard
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory Gems ANG
open Arrow (Duo)
abbrev Stage.Pair (t:Stage) (r:Shard):=Duo (t.S r)
namespace Theater
variable (t:Theater)
def base:=(t.n:ℝ)*Nat.card t.D/t.ratio
structure Item where
 sku:SKU t.K (t.D⊕t.D)
 width (a):sku.width a≤ t.n*(t.width-(t.N:ℝ)⁻¹^100)
 band (c) (hc:c∈ sku.stripes):c.band.b≤2*c.band.a
 h:ℝ
 e:ℝ
 supply:sku.Supply t.P (h*(base t*t.n)) (e*base t)
 h_le:h≤(t.I.G:ℝ)^4
 e_lo:0≤e
 e_le:e≤(t.I.G:ℝ)^4
abbrev Packet (A:Type):=Flow.Packet t.P.flow A
abbrev Pe {A:Type} (r:Shard) (p:t.Packet A):=t.P.flow.e p.desk/t.E r
abbrev Ph {A:Type} (r:Shard) (p:t.Packet A):=t.P.flow.ht p.desk/t.Z r
structure Sidecar (r:Shard) where
 Aux:Type
 alphabet:Aux→Type
 [finite (a):Finite (alphabet a)]
 [inh (a):Nonempty (alphabet a)]
 packet:(a:Aux)→t.Packet (alphabet a)
 rate_le (a):t.Pe r (packet a)≤(t.I.M:ℝ)^4
 cost_le (a):t.Ph r (packet a)≤(t.I.M:ℝ)^4
instance cabLaunchInst0229x1:(fun {t:Sort _} (_:t)=>t) (@Sidecar.finite):= @Sidecar.finite
instance cabLaunchInst0229x2:(fun {t:Sort _} (_:t)=>t) (@Sidecar.inh):= @Sidecar.inh
end Theater
structure Demand (t:Stage) (U:Type) (roll:Inv.Roll) where
 src:Shape (t.g .one)
 dst:roll.Ω→Shape (t.g .one)
 noise:SlotList (Option U)
 test:(j:roll.Ω)→
  (src.prod (.pi fun _:noise.I=>t.Pair .one)).Hom (dst j)
 src_le:src.vol≤ t.I.M
 dst_le (j):(dst j).vol≤ t.I.M
 noise_le:noise.size≤ t.I.M
structure Script extends Theater where
 U:Type
 [finiteItem:Finite U]
 item:U→toTheater.Item
 roll:Inv.Roll
 J:Type
 [finiteDemand:Finite J]
 demand:J→Demand toStage U roll
 side:(r:Shard)→toTheater.Sidecar r
instance cabLaunchInst0229x3:(fun {t:Sort _} (_:t)=>t) (@Script.finiteItem):= @Script.finiteItem
instance cabLaunchInst0229x4:(fun {t:Sort _} (_:t)=>t) (@Script.finiteDemand):= @Script.finiteDemand
namespace Script
variable (t:Script)
inductive Mark (t:Script)
 | mask (u:Option t.U)
 | gate (G:t.stock.Table)
abbrev Stub:={ a:Shape.Code (t.g .one) // a.shape.vol≤ t.I.M }
inductive Key (t:Script)
 | mark (m:t.Mark)
 | win (j:t.J)
 | nil (a:t.Stub)
abbrev source (r:Shard) (j:t.J):=t.adjust r (t.demand j).src
abbrev cat (r:Shard):Catalog (t.g r) where
 Key:=t.Key
 shape
  | .mark _=>t.Pair r
  | .win j=>t.source r j
  | .nil a=>t.adjust r a.val.shape
 Aux:=(t.side r).Aux
 auxSym:=(t.side r).alphabet
abbrev read (r:Shard):
  Rename (Arrow.aln (t.S r) t.Mark) (t.cat r).tokens.Sym where
 slot m:= .key (.seed (.mark m))
 alphabet _:= .refl _
abbrev request (r:Shard) (j:t.J) (S:ℝ):
  Inv.Coupon (t.cat r) t.roll where
 src:=t.source r j
 fog:= .pi fun _:(t.demand j).noise.I=>t.Pair r
 noise:=SlotList.wrap (t.cat r) ((t.demand j).noise.map fun u=>Key.mark (.mask u))
 dst i:=t.adjust r ((t.demand j).dst i)
 test:=(t.demand j).test
 S:=S
end Script
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Flow.Ctx
variable {F:Flow}
structure Rename (c d:Ctx F) where
 key:c.I≃d.I
 agrees (i):c.desk i=d.desk (key i)
namespace Rename
variable {c d:Ctx F} (R:Rename c d)
def send:c.Ω≃d.Ω:=
 (c.symbols.trans ((Equiv.piCongrRight
   (fun i=>Equiv.cast (congrArg F.Sym (R.agrees i)))).trans
   (Equiv.piCongrLeft (fun j=>F.Sym (d.desk j)) R.key))).trans
  d.symbols.symm
lemma apply (i:c.I) (x:c.Ω):
  cast (congrArg F.Sym (R.agrees i)) (c.sym i x)=d.sym (R.key i) (R.send x):=by
 rw [send,sym,sym,Equiv.trans_apply,Equiv.apply_symm_apply,
  Equiv.trans_apply,Equiv.trans_apply,Equiv.piCongrLeft_apply_apply]
 rfl
lemma symm_apply (i:c.I) (y:d.Ω):
  c.sym i (R.send.symm y)=
  cast (congrArg F.Sym (R.agrees i)).symm (d.sym (R.key i) y):=by
 obtain ⟨x,rfl⟩:=R.send.surjective y
 rw [←R.apply,Equiv.symm_apply_apply,cast_cast,cast_eq]
open DeskTheory DeskTheory.Proof
variable {K:Type} [Field K] [NumberField K] {S:Scene}
 {C:Config.Costs S K} {k:Kit C}
 {c d:Ctx k.flow}
lemma reindex (R:Rename c d) (v s t):
  c.Q v (s∘R.key) (t.pull R.send)=d.Q v s t:=
 Kit.reindex c d R.key R.send R.agrees R.apply ..
lemma reindex_symm (R:Rename c d) (v s t):
  d.Q v s (t.pull R.send.symm)=c.Q v (s∘R.key) t:=by
 rw [←R.reindex,Test.pull_pull,Equiv.symm_comp_self,Test.pull_id]
lemma iso (R:Rename c d) (s):
  (Kit.rig c (s∘R.key)).Iso (Kit.rig d s) R.send
   (Kit.indexLabel c d R.key R.agrees):=
 Kit.reindex_iso c d R.key R.send R.agrees R.apply s
end Rename
end OAI.NumberTheory.RankCircuits.Flow.Ctx
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Flow (Test Read Ctx Request)
namespace Kit
variable {k:Kit C} (c d:Ctx k.flow)
open Flow (Ports)
lemma reveals_tape (s) (P:OAI.NumberTheory.RankCircuits.Flow.Ports):tape (P:=P) (c.reveals s)=0:=by
 simp [Flow.Ctx.reveals]
lemma reveals_manifest (s) (P:OAI.NumberTheory.RankCircuits.Flow.Ports):
  manifest S K (P:=P) (c.reveals s)=
   pull c.symbols (∑i,pull (proj i) (send (s i) id)):=by
 simp only [Flow.Ctx.reveals,map_sum,manifest_exact,pull_full]
 rfl
private lemma step_chase (s t:ℝ) (h:s≤ t)
  [Finite Ω] [Nonempty Ω]
  {x:Reel C Ω α} {M r} (m:Reel.Mobile x M r):
  Reel.Chase (x.placeAt s) ((M (1*(t-s))).placeAt t) (send t id) ((t-s)*r):=by
 have g:=(m.chase_right (sub_nonneg.mpr h)).placeAt s
 rw [Reel.placeAt_placeAt,shift_send,sub_add_cancel] at g
 rwa [one_mul]
lemma ready (v) {s s':c.I→ℝ} (h:s≤ s') (t):
   c.Q v s (t+c.reveals s')=
    c.Q v s' t+ ∑i,(s' i-s i)*k.flow.e (c.desk i):=by
 simp only [Q_eq,flow_e]
 choose M m using fun i=>(item c i).ready.mobile
 let D (r:ℝ) (i):=(M i (r*(s' i-s i))).placeAt (s' i)
 let line (r:ℝ):=(Reel.pi (D r)).rename c.symbols (.refl _)
 have iso (r):(line r).Iso (Reel.pi (D r)) c.symbols (.refl _):=Reel.rename_iso ..
 have eq:D 0= part c s':=by
   funext i
   unfold D part
   rw [zero_mul,(m i).zero]
 refine (k.lab v).pay_move (rig_run c s) (rig_run c s')
   (by rw [rig_base,rig_base]) (reveals_tape c _ _) line ?_ ?_ ?_ ?_ ?_ t
 · unfold line;rw [eq];rfl
 · exact fun r=>(iso r).roll (Reel.Roll.pi (fun i=>((m i).roll _).placeAt _))
 · exact fun r=>(iso 0).reaches (iso r)
    (Reel.Reaches.pi (fun i=>((m i).reaches _ _).placeAt _))
 · intro a b r hr
   apply Reel.Blend.rename
   apply Reel.Blend.pi
   intro i
   apply Reel.Blend.place
   rw [add_mul,mul_assoc,mul_assoc r]
   exact (m i).blend hr _ _
 · rw [reveals_manifest]
   exact (rig_iso c s).chase (iso 1)
    (Reel.Chase.pi (fun i=>step_chase _ _ (h i) (m i)))
lemma mono (v s) {t u:Test (ports S v) c.Ω} (g:t≤u+c.reveals s):
  c.Q v s t≤c.Q v s u:=by
 have eq:c.Q v s (u+c.reveals s)=c.Q v s u:=by
  simpa using ready c v (s:=s) le_rfl u
 rw [←eq,Q_eq,Q_eq]
 exact (k.lab v).pay_mono (rig_run c s) g
lemma rig_blend {s:ℝ→c.I→ℝ}
  (hs: ∀i,(∀x,s x i= s 0 i+x)∨(∀x,s x i= s 0 i))
  (a b r:ℝ):
  Reel.Blend r (rig c (s a)) (rig c (s b)) (rig c (s ((1-r)*a+r*b))):=by
 refine Reel.Blend.rename (Reel.Blend.pi (fun i=> ?_)) _ _
 have eq:s ((1-r)*a+r*b) i=(1-r)*s a i+r*s b i:=by
  rcases hs i with h|h<;>rw [h,h a,h b]<;>ring
 unfold part
 rw [eq]
 exact (Reel.Blend.refl _ r).placeAt _ _
lemma convex (v) (s:ℝ→c.I→ℝ)
  (hs: ∀i,(∀x,s x i= s 0 i+x)∨(∀x,s x i= s 0 i))
  (t u:Test (ports S v) c.Ω):
  ConvexOn ℝ Set.univ (fun x=>c.Q v (s x) (t+u.shift x)):=by
 refine ⟨convex_univ,?_⟩
 intro a _ b _ p q hp hq e
 simp only [Q_eq,smul_eq_mul]
 rw [eq_sub_of_add_eq e]
 exact (k.lab v).pay_convex (rig_run c _) (rig_run c _) (rig_run c _)
  ⟨hq,by linarith only [e,hp]⟩ (rig_blend c hs a b q)
  (by rw [rig_base,rig_base]) (by rw [rig_base,rig_base]) t u a b
lemma aligned (v) (d:ℝ) (hd:0≤d) (f:c.Ω→α):
  c.Q v 0 (.exact d f)≤d*c.ent f:=by
 rw [Q_exact,ent_eq,←(rig_ready c).send_price _ hd]
 exact (rig_ready c).up_na (flavor_na v) good_send
lemma flow_laws (k:Kit C):Flow.Laws k.flow where
 weight_nonneg _:=weight_nonneg
 ht_nonneg d:=le_trans (st d.2).ready.ht_nonneg (ht_eq d.2).ge
 empty c v s:=by rw [Q_eq,Lab.pay_zero _ (rig_run c s)]
 mono c v s:=mono c v s
 prod:=prod_add
 reindex:=reindex
 ready:=ready
 convex:=convex
 aligned c v d hd _ f:=aligned c v d hd f
 size c _ f:=le_trans (ent_eq c f).le ((rig_ready c).size f)
end Kit
namespace Reel
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α} {y:ℝ→Reel C Ω α} {T:Config S K α}
lemma Roll.cold_limit (hx:x.Roll) (hy: ∀r,(y r).Roll)
   (e: ∀r,0≤r→Scaled x (y r) r) (v:Flavor K) (hT:T.Good):
   Tendsto (fun r=>(y r).price v (scale r T)/r) atTop (𝓝 (x.price .cold T)):=by
 have lim (b:ℝ):Tendsto (fun r=>(r*x.price .cold T+b)/r)
    atTop (𝓝 (x.price .cold T)):=by
   have t:=(tendsto_const_nhds (x:=x.price .cold T)).add (tendsto_const_nhds.div_atTop
    (a:=b) (tendsto_id (α:=ℝ) (x:=atTop)))
   rw [add_zero] at t
   apply t.congr'
   filter_upwards [eventually_gt_atTop 0] with r hr
   rw [add_div,mul_div_cancel_left₀ _ hr.ne'];rfl
 let b:=C.fees.total (x.trial T 0).cfg
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
   (lim (-(Fintype.card (Arch K)*b))) (lim b)
 · filter_upwards [eventually_gt_atTop 0] with r hr
   have h:=(hy r).lower v (hT.scale hr.le)
   rw [(e r hr.le).fees,(e r hr.le).cold hr.le hx (hy r) hT] at h
   exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr h) hr.le
 · filter_upwards [eventually_gt_atTop 0] with r hr
   have h:=(hy r).upper v (hT.scale hr.le)
   rw [(e r hr.le).fees,(e r hr.le).cold hr.le hx (hy r) hT] at h
   exact div_le_div_of_nonneg_right h hr.le
lemma Stock.cold_limit (hx:x.Stock) (v:Flavor K) (hT:T.Good):
  Tendsto (fun r=>x.price v (Config.scale r T)/r) atTop (𝓝 (x.price .cold T)):=
 hx.roll.cold_limit (y:=fun _=>x) (fun _=>hx.roll) (fun _=>hx.hom.scaled) v hT
end Reel
namespace Kit
variable {k:Kit C} (c:Ctx k.flow)
lemma rig_scaled (s) {r:ℝ} (hr:0≤r):Reel.Scaled (rig c s) (rig c (r•s)) r:=
 (rig_iso c s).scaled (rig_iso c _)
  (Reel.Scaled.pi (fun i=>((item c i).ready.hom.scaled hr).placeAt _))
lemma cold_scale (s) (t:Exact c.Ω) {r:ℝ} (hr:0≤r):
  c.Q none (r•s) (t.retime (r* ·))=r*c.Q none s t:=by
 rw [Q_cold,Q_cold,manifest_scale _ _ _ hr]
 exact (rig_scaled c s hr).cold hr (rig_run c s).toRoll (rig_run c _).toRoll
  (good_manifest _ _ _)
lemma cold_limit (v:FinPlace K) (s) (t:Exact c.Ω):
  Tendsto (fun r:ℝ=>
   c.Q (some v) (r•s) (widen (t.retime (r* ·)))/r)
   atTop (𝓝 (c.Q none s t)):=by
 rw [Q_cold]
 have a:=(rig_run c s).toRoll
 have b {T}:=a.cold_limit (T:=T) (fun r=>(rig_run c (r•s)).toRoll)
  (fun _=>rig_scaled c s) (flavor (some v))
 have l:=(b (good_manifest S K t)).sub (b good_zero)
 rw [a.cold_zero,sub_zero] at l
 apply l.congr'
 filter_upwards [eventually_ge_atTop 0] with r hr
 rw [map_zero,←sub_div,Q_widen,manifest_scale _ _ _ hr,Reel.up]
end Kit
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
open Spectrum
variable {v:FinPlace K}
lemma Clock.eventually_now (t:ℝ): ∀ᶠ s in horizon,t≤ s.now:=
 (eventually_ge (cons t 0)).mono fun _ h=>h 0
namespace Reel
def bare (x:Reel C Ω α) (s:Clock):Session S v Ω:=⟨(x.shot s).cfg,0⟩
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {R:Spectrum.Arena C v.2}
variable {x:Reel C Ω α} {y:Reel C Ω' β}
abbrev Watches (x:Reel C Ω α) (R:Spectrum.Arena C v.2) (w:World S v.1 α):=
 Sees R x.bare 0 x.port w
lemma Pulse.bare_light (hx:x.Pulse):Light (x.bare (v:=v)):=
 hx.light.map (fun r=>(⟨r.cfg,0⟩:Session S v Ω))
lemma Stock.finite (hx:x.Stock):Finite α:=Finite.of_surjective _ hx.onto
lemma Stock.exists_watch (hx:x.Stock) (R:Spectrum.Arena C v.2):
  ∃w:World S v.1 α,x.Watches R w:=by
 have:=hx.finite
 refine Sees.exists_world R hx.bare_light ?_
 filter_upwards [eventually_ge 0] with s hs
 exact ⟨⟨hx.valid hs,by simp [bare]⟩,hx.ported hs⟩
def Stock.world (hx:x.Stock) (R:Spectrum.Arena C v.2):World S v.1 α:=
 (hx.exists_watch R).choose
lemma Stock.watches (hx:x.Stock) (R:Spectrum.Arena C v.2):
  x.Watches R (hx.world R):=
 (hx.exists_watch R).choose_spec
omit [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] in
lemma bare_grows {g:Ω'→Ω} {m:ℝ} {s} {z:Session S v Ω'}
   (hg:Function.Surjective g)
   (e: ∃d,z.c=Config.pull g (Config.shift m (x.shot s).cfg)+d):
   (x.bare s).Grows g m z:=
 ⟨hg,e,z.ts,by simp [bare]⟩
lemma Watches.vanish_residual {f:α→β} {w} (wx:(x.residual f).Watches R w):
  w.Vanish f:=by
 apply wx.vanish
 intro t
 filter_upwards [Clock.eventually_now t,Clock.eventually_now 0] with s ht hs
 refine ⟨s.now,ht,?_⟩
 simp only [bare,residual_port,residual_cfg _ hs]
 exact holds_record.add_left
variable [World.Rules S v.1]
lemma Watches.inlet {w u} (wx:x.Watches R w) (wy:y.Watches R u)
  {f} (h:x.Inlet y f):
  w.Carries id u f:=by
 obtain ⟨g,hg,e,grow⟩:=h
 refine wx.carries wy (m:=0) ?_ e
 exact Eventually.of_forall fun s=>bare_grows hg (by rw [shift_zero];exact grow s)
lemma Watches.sees {w} (wx:x.Watches R w)
  {z:Clock→Session S v Ω'} {k u} (wy:Sees R z k y.port u)
  (add: ∀ᶠ s in horizon, ∃d,(z s).c=(y.shot s).cfg+d)
  {m f} (h:(x.placeAt m).Inlet y f):
  w.Carries id u f:=by
 obtain ⟨g,hg,e,grow⟩:=h
 refine wx.carries wy (m:=m) ?_ e
 filter_upwards [add] with s ⟨d,hd⟩
 obtain ⟨b,r⟩:=grow s
 exact bare_grows hg ⟨b+d,by rw [hd,r,add_assoc];rfl⟩
lemma Watches.attach {w} (wx:x.Watches R w) {T u}
  (wy:(x.attach T).Watches R u):
  w.Carries id u id:=by
 refine wx.rest.carries wy (g:=id) (m:=0) ?_ rfl
 apply Eventually.of_forall
 intro s
 refine bare_grows Function.surjective_id ?_
 rw [pull_id,shift_zero]
 exact ⟨_,attach_cfg⟩
lemma Watches.flight {w} (wx:x.Watches R w) {f:α→β} {T}
  (hy:(x.flight f T).Stock) {u} (wy:(x.flight f T).Watches R u):
  w.Carries f u id:=by
 have:=hy.finite
 apply wy.carries_cons hy.bare_light
 intro t _ wy
 apply wy.carries_cons (hy.bare_light.partial_left t)
 intro q _ wy
 refine wx.carries wy (g:=id) (m:= -q) ?_ rfl
 apply Eventually.of_forall
 intro s
 refine bare_grows Function.surjective_id ?_
 rw [pull_id]
 simp only [bare,flight_shot]
 change ∃d,shift (-q) (((x.residual f).attach T).shot _).cfg=_+d
 rw [attach_cfg,residual,attach_cfg,map_add,map_add,add_assoc]
 exact ⟨_,rfl⟩
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits
open Config DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open Filter
open scoped Topology
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {α A B D:Type}
open Wind
variable {ι:Type} [Fintype ι]
variable {a:Chart S ι} {p q:Face ι} {f:α→A} {g:α→B}
variable {b:Booth C α} {u v w:Config S K α} {c d:ℝ}
structure Offer (b:Booth C α) (u v:Config S K α) (c:ℝ):Prop where
 good:v.Good
 le {z}:(u+z).Good→b.q (u+z+v)≤b.q (u+z)+c
namespace Offer
lemma weaken (h:Offer b u v c) (le:c≤d):Offer b u v d:=
 ⟨h.good,fun {_} hz=>(h.le hz).trans (by gcongr)⟩
lemma zero:Offer b u 0 0:=⟨good_zero,by simp⟩
lemma shift (h:Offer b u v c):Offer b (u+w) v c:=
 ⟨h.good,fun {_} hz=>by rw [add_assoc u w] at hz ⊢;exact h.le hz⟩
lemma step (h:Offer b u v c) (g:Offer b (u+v) w d):Offer b u (v+w) (c+d):=by
 refine ⟨h.good.add g.good,fun {_} hz=> ?_⟩
 have hzv:=hz.add h.good
 rw [add_right_comm] at hzv
 have t:=g.le hzv
 rw [add_right_comm u v] at t
 rw [←add_assoc, ←add_assoc]
 exact t.trans (by gcongr;exact h.le hz)
lemma add (h:Offer b u v c) (g:Offer b u w d):Offer b u (v+w) (c+d):=
 h.step g.shift
lemma then_offer (h:Offer b u v c) (g:Offer b (u+v) w d):Offer b u w (c+d):=by
 refine ⟨g.good,fun {_} hz=>le_trans ?_ ((h.step g).le hz)⟩
 rw [add_comm v w, ←add_assoc]
 exact b.mono (hz.add g.good) h.good
lemma sum {i:Type*} (s:Finset i) (v:i→ Config S K α) (c:i→ℝ)
  (h: ∀j∈ s,Offer b u (v j) (c j)):Offer b u (∑j∈ s,v j) (∑j∈ s,c j):=by
 classical
 induction s using Finset.induction with
 | empty=>rw [Finset.sum_empty,Finset.sum_empty];exact zero
 | insert j s js ih=>
  rw [Finset.sum_insert js,Finset.sum_insert js]
  exact (h j (Finset.mem_insert_self ..)).add (ih (fun _ m=>h _ (Finset.mem_insert_of_mem m)))
lemma cost (h:Offer b u v c) (hu:u.Good):b.q (u+v)≤b.q u+c:=by
 simpa using h.le (z:=0) (by simpa)
lemma of_le_all (h: ∀d>c,Offer b u v d):Offer b u v c:=by
 refine ⟨(h _ (lt_add_of_pos_right _ one_pos)).good,fun {_} hz=>
  sub_le_iff_le_add'.mp (le_of_forall_gt_imp_ge_of_dense (fun d hd=>
   sub_le_iff_le_add'.mpr ((h d hd).le hz)))⟩
lemma read {p:S.Site} (h:u.Holds p f):Offer b u (record p f) 0:=
 ⟨good_record,fun {_} hz=>by rw [b.free hz (.inl h.add),add_zero]⟩
lemma base:Offer b u (tap a f 0) 0:=
 ⟨good_record,fun {_} hz=>by
   rw [tap,b.free hz (.inr (by simp [here])),add_zero]⟩
lemma fetch {p:S.Site} (h:Offer b u v c) (j:v.Holds p f):
  Offer b u (record p f) c:=
 (h.then_offer (read j.add_left)).weaken (by simp)
lemma by_eq {p:S.Site} (h:Offer b u (record p f) c)
  (j: ∀x y,f x= f y→ g x= g y):Offer b u (record p g) c:=
 h.fetch fun x y k=>j x y (holds_record k)
lemma fetch₂ {p:S.Site} (h:Offer b u (record p f) c)
  (j:Offer b u (record p g) d) {k:α→D}
  (r: ∀x y,f x= f y→ g x= g y→k x=k y):
  Offer b u (record p k) (c+d):=
 (h.add j).fetch fun x y s=>r x y (holds_record.add s) (holds_record.add_left s)
lemma copy (h:Offer b u (tap a f p) c) (q):
  Offer b u (tap a f q) (c+solo b.x a f (q-p)):=by
 refine ⟨good_record,fun {_} hz=> ?_⟩
 have k:=b.recede a f hz p (q-p)
 rw [add_sub_cancel] at k
 rw [←add_assoc]
 exact k.trans (by gcongr;exact h.le hz)
end Offer
abbrev Knows (b:Booth C α) (u:Config S K α) (a:Chart S ι) (f:α→A) (p:Face ι):=
 Offer b u (tap a f p) 0
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Scenery
variable (z:Scenery)
open NumberField
instance:Fintype z.L:=Fintype.ofFinite _
abbrev Col:=Gal(z.K/ℚ)→Matrix z.L z.L z.K
abbrev Cols:=Usher.Cols z.K z.L z.Pad
abbrev Rod:=z.L→𝓞 z.K
abbrev Letter:=Usher.Letter z.K z.L z.Pad
abbrev Lane:=z.stage.D⊕z.stage.D
abbrev Numeral:=z.Rows→ℤ
abbrev Line:=z.Lane→ℤ
abbrev Path:=z.Pad⊕z.Pad
def walk:z.Path→z.Rows→z.Lane
 | .inl j=>fun i=> .inl (j,i)
 | .inr j=>fun i=> .inr (j,i)
def spread {α:Type*} (f:z.Path→z.Rows→α):z.Lane→α
 | .inl (j,i)=>f (.inl j) i
 | .inr (j,i)=>f (.inr j) i
@[simp] theorem spread_walk {α:Type*} (f:z.Path→z.Rows→α) (i j):
 z.spread f (z.walk i j)= f i j:=by cases i<;>rfl
theorem lane (a:z.Lane): ∃i j,a=z.walk i j:=by
 cases a
 · exact ⟨.inl _,_,rfl⟩
 · exact ⟨.inr _,_,rfl⟩
def format {α:Type*} [Zero α] (x:z.Pad→α) (y:α):z.Path→α
 | .inl j=>x j
 | .inr j=>if j=0 then y else 0
abbrev encode:=z.kit.coord z.L
abbrev decode:=z.encode.symm
def unpack (p:z.Path):z.Line →+z.Rod where
 toFun l:=z.decode (fun i=>l (z.walk p i))
 map_zero':=map_zero z.decode
 map_add' _ _:=map_add z.decode _ _
def place (m:z.Letter):z.Line:=
 z.spread (fun p=>z.encode (z.format m.1 m.2 p))
@[simp] theorem place_walk (m:z.Letter) (p i):
  z.place m (z.walk p i)=z.encode (z.format m.1 m.2 p) i:=
 z.spread_walk ..
@[simp] theorem unpack_place (m:z.Letter) (p):
  z.unpack p (z.place m)=z.format m.1 m.2 p:=by
 change z.decode _=_
 simp_rw [place_walk]
 exact z.encode.symm_apply_apply _
def read:z.Line →+z.Letter where
 toFun l:=(fun j=>z.unpack (.inl j) l,z.unpack (.inr 0) l)
 map_zero':=Prod.ext (funext fun _=>map_zero _) (map_zero _)
 map_add' _ _:=Prod.ext (funext fun _=>map_add _ _ _) (map_add _ _ _)
@[simp] theorem read_place (m:z.Letter):z.read (z.place m)= m:=by
 simp [read,format]
theorem place_injective:Function.Injective z.place:=
 Function.LeftInverse.injective z.read_place
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA
private theorem cert89.{u,v} {A:Type u} {B:Type v} (f:A→B) (x:Hy A):
  Transfer.Prog.Fits ((_:PUnit.{1})×A) (fun _=>B) (fun r=>f r.2)
   (Transfer.Prog.push PUnit.{1} (fun _=>A) (fixed A) Transfer.Prog.empty x) (fixed B):=by
 obtain ⟨j,y,h⟩:=exists_rep_hy x
 exact Transfer.Prog.fits _ _ _ _ _ (fun i=>⟨PUnit.unit,y i⟩)
  (Transfer.Prog.models_push _ (fun _=>A) (fixed A) _ x _ y
   (@Transfer.Prog.models_empty j) h) (@Transfer.tr_std j (Type v) B)
private def proj89.{u,v} {A:Type u} {B:Type v} (f:A→B) (x:Hy A):Hy B:=
 Transfer.Prog.read _ _ _ _ _ (cert89 f x)
private lemma comp89.{u,v,w} {A:Type u} {B:Type v} {C:Type w}
  (f:B→C) (g:A→B) (x:Hy A):
  proj89 (fun i=>f (g i)) x= proj89 f (proj89 g x):=by
 have e {D:Type u} {E:Type w} (k:D→E) (y:Hy D):Lift.map k y= proj89 k y:=
  Lift.map_eq k y
 rw [←e]
 have a:Lift.map g x= proj89 g x:=Lift.map_eq g x
 have b:Lift.map f (proj89 g x)= proj89 f (proj89 g x):=Lift.map_eq f _
 rw [←b,←a]
 unfold Lift.map
 rw [Equiv.apply_symm_apply]
 apply congrArg
 apply Subtype.ext
 have m {I:Type} {F:Filter I} (y:Filter.Germ F A):
   Filter.Germ.map (fun i=>f (g i)) y= Filter.Germ.map f (Filter.Germ.map g y):=
  Quotient.inductionOn y (fun _=>rfl)
 exact m (germEquiv A x).1
set_option maxHeartbeats 1500000 in
def snapshot (s:Hy Scenery):StageData where
 k:=proj89 Scenery.toStationField s
 kit:=Transfer.Prog.read ((_:PUnit.{1})×Scenery) (fun r=>Kit r.2.K)
  (fun r=>r.2.kit) (Transfer.Prog.push PUnit.{1} (fun _=>Scenery) (fixed Scenery)
   Transfer.Prog.empty s) (NF.kits (proj89 Scenery.toStationField s)) (by
   obtain ⟨j,y,h⟩:=exists_rep_hy s
   have t:=Transfer.Prog.models_push _ (fun _=>Scenery) (fixed Scenery) _ s _ y
    (@Transfer.Prog.models_empty j) h
   have p:=Transfer.Prog.rep_read _ _ _ _ _ (cert89 Scenery.toStationField s) _ t
   have q:=Transfer.Prog.models_push PUnit.{1} (fun _=>StationField) (fixed StationField) _
    (proj89 Scenery.toStationField s) _ (fun i=>(y i).toStationField)
    (@Transfer.Prog.models_empty j) p
   exact Transfer.Prog.fits _ _ _ _ _ _ t (Transfer.Prog.rep_readType ((_:PUnit.{1})×StationField) (fun r=>Kit r.2.K) _ _ q))
 K0:=proj89 Scenery.K0 s
 n:=proj89 (fun r:Scenery=>r.dial.n) s
 bar:=proj89 Scenery.bar s
 L:=Transfer.Prog.readType ((_:PUnit.{1})×Scenery) (fun r=>r.2.L)
  (Transfer.Prog.push PUnit.{1} (fun _=>Scenery) (fixed Scenery) Transfer.Prog.empty s)
 primes:=Transfer.Prog.read ((_:PUnit.{1})×Scenery) (fun _=>Finset Nat.Primes)
  (fun r=>r.2.primes) (Transfer.Prog.push PUnit.{1} (fun _=>Scenery) (fixed Scenery)
   Transfer.Prog.empty s) (HFinset hPrimes) (by
   obtain ⟨j,y,h⟩:=exists_rep_hy s
   exact Transfer.Prog.fits _ _ _ _ _ (fun i=>⟨PUnit.unit,y i⟩)
    (Transfer.Prog.models_push _ (fun _=>Scenery) (fixed Scenery) _ s _ y
     (@Transfer.Prog.models_empty j) h)
    (@rep_hFinset j hPrimes (fun _=>Nat.Primes) (rep_std j Nat.Primes)))
 q:=proj89 Scenery.q s
 fin:=by
  (suffices q0: ∀(s:Scenery),Finite s.L from (by
    let q4:=Transfer.Prog.readType ((_:PUnit.{1})×Scenery) (fun ρ=>ρ.2.L) (Transfer.Prog.push PUnit.{1} (fun ρ=>Scenery) (fixed Scenery) Transfer.Prog.empty s)
    have q13:=fun (q1:ShelfModel.Stage)=>have q11:=(fun (q2:ShelfModel.Sample→Scenery) (q3:Rep q1 s q2)=>have q5:=(Transfer.Prog.models_push _ (fun ρ=>Scenery) (fixed Scenery) _ s _ q2
     (@Transfer.Prog.models_empty q1) q3:);have q6:=(Transfer.Prog.rep_readType _ (fun ρ=>ρ.2.L) _ _ q5:);have q7:=(Transfer.Prog.models_push _ (fun ρ=>Type) (GermKit.U.standard Type) _ q4 _ (fun i=>(q2 i).L)
     (@Transfer.Prog.models_empty q1) q6:);have q8:=(Transfer.Prog.tr_readProp _ (fun ρ=>Finite ρ.2) _ _ q7:);have q10:=(Transfer.finish _ _ (Transfer.tr_fact (IsHFinite q4) _ q8) (fun (q9:ShelfModel.Sample)=>q0
     (q2 q9)):);(Transfer.doneBase q1 _ q10:):);(Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q11:)
    exact Transfer.doneClose _ _ q13);clear s;intro s);exact s.finite
 nonempty:=by
  (suffices q0: ∀(s:Scenery),Nonempty s.L from (by
    have q10:=fun (q1:ShelfModel.Stage)=>have q8:=(fun (q2:ShelfModel.Sample→Scenery) (q3:Rep q1 s q2)=>have q4:=(Transfer.Prog.models_push _ (fun ρ=>Scenery) (fixed Scenery) _ s _ q2
     (@Transfer.Prog.models_empty q1) q3:);have q5:=(Transfer.Prog.rep_readType _ (fun ρ=>ρ.2.L) _ _ q4:);have q7:=(Transfer.finish _ _ (Transfer.tr_nonempty _ _ q5) (fun (q6:ShelfModel.Sample)=>q0
     (q2 q6)):);(Transfer.doneBase q1 _ q7:):);(Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q8:)
    exact Transfer.doneClose _ _ q10);clear s;intro s);exact s.nonempty
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Scenery
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems
variable (s:Scenery) (r:Shard)
set_option synthInstance.maxSize 2048 in
abbrev Stereo:=s.stage.S r
set_option synthInstance.maxSize 2048 in
abbrev Raw:Shape (s.stage.g r):=
 .of _ fun a:s.stock.slot×s.Rows=>s.stock.color a.1
local instance rawAddMonoid:AddCommMonoid (s.Raw r).Sig:=
 (s.Raw r).add.toAddCommMonoid
local instance rawModule:Module (s.stage.g r).𝕜 (s.Raw r).Sig:=
 (s.Raw r).mod
local instance packedAddMonoid:AddCommMonoid (Shape.pi fun _:s.Pad=>s.Raw r).Sig:=
 (Shape.pi fun _:s.Pad=>s.Raw r).add.toAddCommMonoid
local instance packedModule:Module (s.stage.g r).𝕜 (Shape.pi fun _:s.Pad=>s.Raw r).Sig:=
 (Shape.pi fun _:s.Pad=>s.Raw r).mod
set_option synthInstance.maxSize 2048 in
def pick (j:s.Pad):(s.Stereo r).Hom (s.Raw r) where
 toFun x z:=x (z.1,j,z.2)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
set_option synthInstance.maxSize 2048 in
def pack:(s.Stereo r).Iso (.pi fun _:s.Pad=>s.Raw r) where
 toFun x j:=s.pick r j x
 invFun v z:=v z.2.1 (z.1,z.2.2)
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
set_option synthInstance.maxSize 2048 in
@[simp] theorem raw_vol:(s.Raw r).vol= s.dial.width:=by
 have h:=Shape.vol_eq_of_iso (s.pack r)
 rw [Shape.vol_pi,Stage.vol,finsum_eq_sum_of_fintype,Finset.sum_const,nsmul_eq_mul,
  Finset.card_univ,Fintype.card_fin] at h
 exact mul_left_cancel₀ s.stage.ratio_pos.ne' h.symm
set_option synthInstance.maxSize 2048 in
def poke (j:s.Pad):(s.Raw r).Hom (s.Stereo r) where
 toFun x z:=if z.2.1=j then x (z.1,z.2.2) else 0
 map_add' _ _:=by
  funext z;by_cases h:z.2.1=j<;> simp [h]<;>rfl
 map_smul' _ _:=by
  funext z;by_cases h:z.2.1=j<;> simp [h]<;>rfl
set_option synthInstance.maxSize 2048 in
theorem pick_coord (j x i t):
 (s.Raw r).coord (s.pick r j x) (i,t)=(s.Stereo r).coord x (i,j,t):=rfl
set_option synthInstance.maxSize 2048 in
theorem poke_coord (j x i k t):
   (s.Stereo r).coord (s.poke r j x) (i,k,t)=
    if k=j then (s.Raw r).coord x (i,t) else 0:=by
 change Layer.get (s.stage.stock.color i) (s.stage.g r).R (if k=j then x (i,t) else 0)=_
 by_cases e:k=j
 · erw [if_pos e,if_pos e]<;>rfl
 · erw [if_neg e,if_neg e]<;>exact map_zero _
set_option synthInstance.maxSize 2048 in
theorem pick_poke (j):
  (s.pick r j).comp (s.poke r j)=LinearMap.id:=by
 apply LinearMap.ext
 intro x;apply (s.Raw r).coord.injective
 funext t;obtain ⟨i,t⟩:=t
 erw [LinearMap.comp_apply,pick_coord,poke_coord,ite_eq_left rfl]
 <;>rfl
set_option synthInstance.maxSize 2048 in
abbrev Beam:=Matrix s.Rows s.Rows ℤ
set_option synthInstance.maxSize 2048 in
def strut (M:s.Beam):(s.Raw r).Hom (s.Raw r):=
 Stage.taps _ (fun z j=>(z.1,j)) (fun z=>M z.2) fun _ _ _=>rfl
set_option synthInstance.maxSize 2048 in
theorem strut_coord (M x i j):
  (s.Raw r).coord (s.strut r M x) (i,j)=
   ∑ᶠ k,M j k•(s.Raw r).coord x (i,k):=by
 simp [strut,Stage.taps]
set_option synthInstance.maxSize 2048 in
theorem strut_one [DecidableEq s.Rows]:
  s.strut r 1=LinearMap.id:=by
 let:=Fintype.ofFinite s.Rows
 apply LinearMap.ext
 intro x;apply (s.Raw r).coord.injective
 funext t;obtain ⟨i,j⟩:=t
 rw [strut_coord];simp [Matrix.one_apply,finsum_eq_sum_of_fintype,ite_smul]
set_option synthInstance.maxSize 2048 in
theorem strut_add (M N):
  s.strut r (M+N)= s.strut r M+s.strut r N:=by
 let:=Fintype.ofFinite s.Rows
 apply LinearMap.ext
 intro x;apply (s.Raw r).coord.injective
 funext t;obtain ⟨i,j⟩:=t
 simp-proj only [LinearMap.add_apply,map_add,Pi.add_apply,strut_coord,Matrix.add_apply,
  (add_smul),finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
set_option synthInstance.maxSize 2048 in
theorem strut_mul [Fintype s.Rows] (M N):
  s.strut r (M*N)=(s.strut r M).comp (s.strut r N):=by
 apply LinearMap.ext
 intro x;apply (s.Raw r).coord.injective
 funext t;obtain ⟨i,j⟩:=t
 simp-proj only [LinearMap.comp_apply,strut_coord,finsum_eq_sum_of_fintype,
  Matrix.mul_apply,Finset.smul_sum,Finset.sum_smul,mul_smul]
 exact Finset.sum_comm
set_option synthInstance.maxSize 2048 in
def block (j k:s.Pad) (M:s.Beam):s.stage.D→s.stage.D→ℤ:=
 fun z t=>if z.1=j then if t.1=k then M z.2 t.2 else 0 else 0
set_option synthInstance.maxSize 2048 in
theorem block_eq (j k M):
   s.stage.laneMul r (s.block j k M)=
     (s.poke r j).comp ((s.strut r M).comp (s.pick r k)):=by
 let:=Fintype.ofFinite s.Rows
 apply LinearMap.ext
 intro x;apply (s.Stereo r).coord.injective
 funext z;obtain ⟨i,l,u⟩:=z
 erw [LinearMap.comp_apply,Stage.laneMul_coord,poke_coord,strut_coord]
 simp-proj only [pick_coord,finsum_eq_sum_of_fintype]
 change (∑ᶠ k1:s.Pad×s.Rows,s.block j k M (l,u) k1•(s.Stereo r).coord x (i,k1))=_
 rw [finsum_eq_sum_of_fintype]
 rw [Fintype.sum_prod_type]
 by_cases h:l=j
 · rw [Finset.sum_eq_single k]
   · simp [block,h]<;>rfl
   · intro b _ hb;simp [block,hb]
   · simp
 · simp [block,h]<;>rfl
end OAI.NumberTheory.EllipticRank.Casting.Scenery
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems OAI.NumberTheory.EllipticRank.Inv
def Script.plain (t:Script) (r:Shard):(t.cat r).Slot→Prop
 | .key (.mark (.gate _))=>False
 | _=>True
structure Cast (t:Script) (r:Shard) where
 packet (s:(t.cat r).Slot):t.Packet ((t.cat r).Sym s)
 score:t.J→ℝ
theorem Dial.G_large (d:Dial):10^6≤(d.I.G:ℝ):=by
 have h:(10:ℝ)^6≤d.I.l:=by exact_mod_cast (d.I.large.trans d.I.J_le)
 have hl:(1:ℝ)≤d.I.l:=(by norm_num:(1:ℝ)≤10^6).trans h
 have hL:=(le_self_pow₀ hl (by decide:(32:ℕ)≠0)).trans d.I.l_le
 exact (h.trans hL).trans ((le_self_pow₀ (hl.trans hL) (by decide:(32:ℕ)≠0)).trans d.I.L_le)
namespace Cast
variable {t:Script} {r:Shard} (x:Cast t r)
abbrev rate (s:(t.cat r).Slot):=t.Pe r (x.packet s)
abbrev cost (s:(t.cat r).Slot):=t.Ph r (x.packet s)
abbrev award (j:t.J):=t.request r j (x.score j)
inductive Accept (x:Cast t r):Coupon (t.cat r) t.roll→Prop
 | award (j):Accept x (x.award j)
 | pad (a:Shape (t.g r)) (h:a.vol≤ t.I.M):Accept x (.pad _ _ a)
structure Meets:Prop where
 rate_nn (s):0≤x.rate s
 cost_nn (s):0≤x.cost s
 rate_le (s):x.rate s≤(t.I.M:ℝ)^4
 cost_le (s):x.cost s≤(t.I.M:ℝ)^4
 nil (a):x.rate (.key (.nil a))=0∧x.cost (.key (.nil a))=0
 score_le (j): |x.score j| ≤(t.I.M:ℝ)^5
abbrev palette (m:x.Meets):Palette where
 g:=t.g r
 C:=t.cat r
 K:=t.clock
 s:=t.I
 rate:=x.rate
 cost:=x.cost
 roll:=t.roll
 accept:=x.Accept
 pads:=Accept.pad
 wt_nn _:=by
  change 0≤OAI.NumberTheory.RankCircuits.DeskTheory.wt t.K
  unfold OAI.NumberTheory.RankCircuits.DeskTheory.wt
  positivity
 wt_le:=by
  change ∑_:t.retain,_≤_
  simpa [Theater.clock] using t.wt_le
 vol_le
  | .mark _=>by
   change ((t.S r).prod (t.S r)).vol≤_
   rw [Shape.vol_prod,Stage.vol]
   rw [←two_mul]
   have g:(2:ℝ)≤ t.I.G:=(by norm_num:(2:ℝ)≤10^6).trans t.G_large
   have w:0≤ t.width:=zero_le_one.trans t.width_ge
   have h:t.ratio*t.width≤(t.I.G:ℝ)*t.I.G:=
    mul_le_mul t.ratio_le t.width_le w (Nat.cast_nonneg _)
   refine (mul_le_mul g h (mul_nonneg (zero_le_one.trans t.ratio_ge) w)
    (Nat.cast_nonneg _)).trans ?_
   rw [←pow_two,←pow_succ']
   exact (pow_le_pow_right₀ (le_trans (by norm_num:(1:ℝ)≤2) g)
    (by decide:(3:ℕ)≤64)).trans t.I.G_le
  | .win j=>(t.demand j).src_le
  | .nil a=>a.property
 rate_nn:=m.rate_nn
 cost_nn:=m.cost_nn
 rate_le:=m.rate_le
 cost_le:=m.cost_le
 zero a h:=by
  let b:=t.adjust .one a
  let u:t.Stub:=⟨b.code,by rw [Shape.vol_code];exact h⟩
  exact ⟨.nil u,⟨b.codeIso.symm⟩,m.nil u⟩
 src_le h:=by cases h with
  | award j=>exact (t.demand j).src_le
  | pad a h=>exact h
 noise_le h:=by cases h with
  | award j=>exact (t.demand j).noise_le
  | pad=>exact Nat.zero_le _
 S_le h:=by cases h with
  | award j=>exact m.score_le j
  | pad=>simp
end Cast
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems OAI.NumberTheory.RankCircuits Flow
open scoped Classical
abbrev along {A B:Type} [AddCommGroup A] [AddCommGroup B]
 (f:A →+B) {I:Type}:(I→A) →+(I→B):=Deck.rows f I
namespace Shard.Lift
variable {t:Stage} {r s:Shard} (u:Lift r s)
variable (a b:Shape (t.g r)) {F:Flow}
def copy (x:Deck F a.Label):Deck F (t.adjust s a).Label:=
 (x.block u.I).map (u.glue a).toAddMonoidHom
abbrev scatter (i:u.I):a.Label →+(t.adjust s a).Label:=
 (u.glue a).toAddMonoidHom.comp (.single (fun _=>a.Label) i)
lemma scatter_at (i:u.I) (x:a.Label) (j):
  u.scatter a i x j= if (u.rep t j).1= i then x (u.rep t j).2 else 0:=by
 change (Pi.single i x:u.I→a.Label) (u.rep t j).1 (u.rep t j).2=_
 rw [Pi.single_apply]
 split<;>rfl
lemma copy_sum (x:Deck F a.Label):
  u.copy a x= ∑i,x.map (u.scatter a i):=by
 simp only [copy,Deck.block,Deck.pi_eq,Deck.sum_map,Deck.map_map]
lemma copy_one (x:Deck F a.Label):(one r).copy a x=x:=by
 rw [copy_sum,Fintype.sum_unique]
 apply Eq.trans _ (Deck.map_id x)
 congr 1
 apply AddMonoidHom.ext
 intro z
 funext j
 rw [scatter_at,ite_eq_left (Subsingleton.elim ..)]
 rfl
lemma copy_same (v:Lift r s) (h:u.Same v) (x:Deck F a.Label):
  u.copy a x=v.copy a x:=by
 obtain ⟨e,h⟩:=h
 rw [copy_sum,copy_sum,←Equiv.sum_comp e (fun i=>x.map (v.scatter a i))]
 refine Finset.sum_congr rfl fun i _=> ?_
 congr 1
 apply AddMonoidHom.ext
 intro z
 funext j
 have eq:v.rep t j=(e (u.rep t j).1,(u.rep t j).2):=by simp [rep,h]
 rw [scatter_at,scatter_at,eq]
 simp
lemma copy_trans {p:Shard} (v:Lift s p) (x:Deck F a.Label):
  v.copy (t.adjust s a) (u.copy a x)=(u.trans v).copy a x:=by
 rw [copy_sum,copy_sum,copy_sum,Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun i _=> ?_
 rw [Deck.sum_map]
 refine Finset.sum_congr rfl fun j _=> ?_
 rw [Deck.map_map]
 congr 1
 apply AddMonoidHom.ext
 intro z
 funext k
 rw [AddMonoidHom.comp_apply,scatter_at,scatter_at,scatter_at]
 change _=(@ite _ (((v.rep t k).1,(u.rep t (v.rep t k).2).1)=(i,j)) (Classical.propDecidable _)
  (z (u.rep t (v.rep t k).2).2) 0)
 simp [ite_and]
lemma copy_along (f:a.Sig →+b.Sig) (x:Deck F a.Label):
   u.copy b (x.map (along f))=(u.copy a x).map (along f):=by
 rw [copy_sum,copy_sum,Deck.sum_map]
 refine Finset.sum_congr rfl fun i _=> ?_
 rw [Deck.map_map,Deck.map_map]
 congr 1
 apply AddMonoidHom.ext
 intro z
 funext j
 change u.scatter b i _ j= f (u.scatter a i z j)
 rw [scatter_at,scatter_at]
 split
 · rfl
 · rw [f.map_zero]
abbrev copier:Deck F a.Label →+Deck F (t.adjust s a).Label where
 toFun:=u.copy a
 map_zero':=by simp [copy_sum]
 map_add' x y:=by simp [copy_sum,Finset.sum_add_distrib]
lemma copy_add (x y:Deck F a.Label):
  u.copy a (x+y)=u.copy a x+u.copy a y:=
 map_add (u.copier a) x y
lemma copy_fsum {J:Type} (D:Finset J) (x:J→Deck F a.Label):
  u.copy a (∑j∈D,x j)= ∑j∈D,u.copy a (x j):=
 map_sum (u.copier a) x D
lemma copy_ent [Laws F] (x:Deck F a.Label):
  (u.copy a x).ent=u.size*x.ent:=by
 rw [copy,Deck.ent_map_eq _ ((u.glue a).injective),Deck.ent_block]
lemma copy_mono {x y:Deck F a.Label} (h:x≤y):
  u.copy a x≤u.copy a y:=
 Deck.map_mono _ (Deck.block_mono _ h)
end Lift
end Shard
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Gems ANG Wind
namespace Stage
variable (t:Stage)
abbrev Lane:=t.D⊕t.D
abbrev line (r:Shard) (l:t.stock.slot):t.Lane→(t.Pair r).slot
 | .inl a=> .inl (l,a)
 | .inr a=> .inr (l,a)
abbrev pitch (r:Shard) {a:Shape (t.g r)}
  (i:t.RowLabel r) (z:a.slot) (v:a.Label):t.R:=
 a.coord (v i) z
abbrev lineLift (r:Shard) (i:t.RowLabel r) (l:t.stock.slot)
  (v:(t.Pair r).Label) (a:t.Lane):ℤ:=
 (t.pitch r (a:=t.Pair r) i (t.line r l a) v).valMinAbs
end Stage
namespace Theater
variable (t:Theater) (r:Shard)
abbrev Reg (a:Shape (t.g r)):=t.Packet a.Label
def Tone (a:Shape (t.g r)) (p:t.Reg r a):Prop:=
 ∀(i:t.RowLabel r) (z:a.slot) φ,
 (∀s∈ t.site i.2 (a.cell z),φ (dir s)≤0)→
 solo (Kit.st p.desk.2) t.frame (t.pitch r (a:=a) i z∘p.signal) φ=0
def Tuned (T:t.Item) (p:t.Reg r (t.Pair r)):Prop:=
 t.Tone r _ p∧
 ∀i l,T.sku.Fit ((t.N:ℝ)^10) (t.s^5) p.desk.2 (t.lineLift r i l∘p.signal)
def Limit (T:t.Item) (b:ℝ):Prop:=
 ∀p,t.Tuned r T p→t.Pe r p≤b
end Theater
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K} [World.Rules S v.1]
variable [Finite Ω] [Nonempty Ω]
variable {R:Spectrum.Arena C v.2}
lemma Sees.carries_graft [Finite β]
  {y:Clock→Session S v Ω} {k} {b:Ω→β}
  {u:World S v.1 β} {w:World S v.1 α} (hy:Sees R y k b u)
  (light:Light y) (n:ℕ) {X:Type} {f:α→X} {g:β→X}
  (step: ∀t u',Sees R (fun s=>y (graft n t s)) k b u'→w.Carries f u' g):
  w.Carries f u g:=by
 induction n generalizing y u with
 | zero=>exact step 0 u hy
 | succ n ih=>
  exact hy.carries_cons light fun a _ z=>
    ih z (light.partial_left a) (fun t=>step (cons a t))
namespace Reel
lemma Multi.Booked.carries
  {m:Multi C α β} {x:Reel C Ω α} (h:m.Booked x)
  {w u} (wx:x.Watches R w) (wy:(m.emit x).Watches R u):
  w.Carries m.out u id:=by
 have:=h.emit.finite
 apply wy.carries_graft h.emit.bare_light m.n
 intro t _ z
 refine wx.carries z (g:=id) (m:= -m.depth t) ?_ rfl
 apply Eventually.of_forall
 intro s
 refine bare_grows Function.surjective_id ?_
 rw [pull_id]
 simp only [bare,Multi.emit,Multi.pre,rebase_shot,Pi.neg_apply,h.depth.graft_eq,drop_graft,
  Shot.cfg_shift,Shot.cfg_add,map_add]
 exact ⟨_,rfl⟩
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
open Flow (Test Read Ctx Request)
namespace Kit
variable {k:Kit C} (c d:Ctx k.flow)
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
section Bridge
variable (k:Kit C)
lemma desk_ht (hx:x.Ready):
  (k.desk hx).ht=hx.ht:=
 ht_eq _
lemma desk_liquid (hx:x.Ready) (t:Ticket K α):
 (k.desk hx).liquid t=hx.liquid (fun w=>manifest S K (t w)):=rfl
lemma desk_H (hx:x.Ready) (f:α→β):
  (k.desk hx).H f=x.H f:=
 H_eq _ _
lemma desk_e (hx:x.Ready):
  (k.desk hx).e=x.e:=
 k.desk_H hx id
lemma desk_cold (hx:x.Ready) (t:Exact α):
  (k.desk hx).ctx.Q none 0 t=x.price .cold (manifest S K t):=
 Q_single_cold (k.desk hx) t
lemma desk_joint (hx:x.Ready) (z:Ctx k.flow) (f:α×z.Ω→β):
  ((k.desk hx).ctx.prod z).ent f=(x.prod (rig z 0)).H f:=by
 rw [ent_prod]
 exact ((single_iso (k.desk hx)).prod (.refl _)).H (hx.roll.prod (rig_ready z).roll) f
lemma desk_rebate (hx:x.Ready) (f:α→β) (a:Request k.flow):
  a.rebate (k.desk hx).ctx f=
   ∑v∈a.places,wt K*
    (a.depth v*x.H f-x.up (.fin v) (send (a.depth v) f)):=by
 unfold Request.rebate
 have e:(k.desk hx).ctx.ent f=x.H f:=k.desk_H hx f
 refine Finset.sum_congr rfl (fun v _=> ?_)
 rw [e,Q_single_exact (k.desk hx) _ _ f]
 rfl
lemma dom_of_extension [Finite Ω'] [Nonempty Ω'] {y:Reel C Ω' β}
   (hx:x.Ready) (hy:y.Ready) {f:α→β} (e:x.Extension y f):
   (k.desk hy).Dom id (k.desk hx) f:=by
 refine ⟨?_, ?_⟩
 · rintro _ ⟨a,rfl⟩
   exact e.onto a
 · intro z A g
   rw [desk_joint,desk_joint]
   exact e.dom (rig_ready z) (fun a=>g a.1 a.2)
lemma fresh_desk [Finite α] [Nonempty α]:
   ∃d:Desk k.setup α,d.e=Real.log (Nat.card α)∧d.ht=0:=
 ⟨k.desk Reel.fresh_ready,
   (k.desk_e _).trans Reel.fresh_e,(k.desk_ht _).trans Reel.fresh_ht⟩
end Bridge
lemma ticket_mono (d:Desk k.setup α) {t u:Ticket K α}
  (h: ∀w,t w≤u w+Test.exact 0 id):d.liquid t≤d.liquid u:=by
 rw [liquid_eq,liquid_eq]
 apply Reel.Ready.liquid_mono
 intro w
 have r:=(st d).ready.run
 have g:=(simpleLab C (.arch w)).pay_mono r (h w)
 rw [Lab.pay_plain _ r (plain_tape _),Lab.pay_plain _ r (plain_tape _),
  Reel.up,Reel.up,map_add,manifest_exact,add_comm _ (send 0 id),
  (st d).ready.send_zero _ (good_manifest _ _ _)] at g
 exact (sub_le_sub_iff_right _).mp g
lemma rig_all (r:ℝ):(rig c 0).placeAt r=rig c (fun _=>r):=by
 apply Reel.ext
 · funext t
   simp only [Reel.placeAt_shot,rig_shot,Pi.zero_apply,Shot.shift_zero,
    map_sum,Shot.pull_shift]
 · funext a
   apply c.symbols.injective
   rw [Reel.placeAt_port,rig_port,rig_port]
abbrev jointDesk:=k.desk (rig_ready c)
lemma joint_Q (v) (r:ℝ) (s:d.I→ℝ) (t):
  ((jointDesk c).ctx.prod d).Q v (Sum.elim (fun _=>r) s) t=
   (c.prod d).Q v (Sum.elim (fun _=>r) s) t:=by
 have i:=single_iso_start (jointDesk c) (fun _=>r)
 have eq:(st (jointDesk c)).reel=rig c 0:=rfl
 rw [eq,rig_all] at i
 rw [Q_prod,Q_prod]
 exact Lab.pay_iso_same _ (i.prod (.refl _)) ((rig_run c _).prod (rig_run d _)) t
lemma joint_liquid (t: ∀i,Ticket K (c.desk i).1):
  (jointDesk c).liquid (fun w=> ∑i,(t i w).pull (c.sym i))≤
   ∑i,(c.desk i).2.liquid (t i):=by
 rw [jointDesk,desk_liquid]
 have h:=Reel.Ready.liquid_pi (fun i=>(item c i).ready)
  (fun i w=>good_manifest S K (t i w))
 have g:=(rig_ready c).liquid_iso
  (Reel.Ready.pi (fun i=>(item c i).ready)) (rig_zero_iso c)
  (t:=fun w=> ∑i,pull (proj i) (manifest S K (t i w)))
  (by simp [good_manifest])
 simp only [map_sum,pull_pull] at g
 simp only [map_sum,manifest_pull]
 exact g.le.trans h
lemma Traffic.merge (tr:k.Traffic):Merge c (jointDesk c) where
 carry i:=tr.inlet (item c i).ready (rig_ready c) (rig_zero_inlet c i)
 H f:=(k.desk_H _ f).trans (ent_eq c f).symm
 joint z:=joint_Q c z
 liquid:=joint_liquid c
lemma Traffic.image (tr:k.Traffic) (hx:x.Ready) (f:α→β):
   ∃y,Image (k.desk hx) f y:=by
 have s:Function.Surjective (Set.rangeFactorization f):=Set.rangeFactorization_surjective
 let r:=hx.flight s good_zero
 refine ⟨k.desk r,
   (tr.flight hx s good_zero).comp Subtype.val,
   (k.dom_of_extension hx r (hx.flight_ext s good_zero)).comp Subtype.val,
   ?_,?_⟩
 · rw [desk_e,desk_H]
   exact (hx.flight_result s good_zero).2.trans (Reel.H_range f)
 · rw [desk_ht,desk_ht];exact hx.short_ht s
lemma Traffic.kernel (tr:k.Traffic) (hx:x.Ready) (f:α→β):
  Kernel (k.desk hx) f (k.desk (hx.residual f)) (hx.rate f) where
 dom:=k.dom_of_extension _ _ (hx.residual_ext f)
 carry:=(tr.residual hx f).1
 e:=by rw [desk_e,desk_e,desk_H];exact (hx.residual_result f).2
 trivial:=by rw [desk_H];exact hx.residual_trivial f
 vanish:=(tr.residual hx f).2
 nonneg:=hx.rate_nonneg f
 subgradient d hd t:=by
  rw [desk_H,desk_cold]
  refine le_trans ?_ (k.desk_cold hx (t+Test.exact d f)).ge
  rw [map_add,manifest_exact,add_comm _ (send d f)]
  exact le_sub_iff_add_le'.mp (hx.residual_bound _ f (good_manifest _ _ _) hd)
 budget t d hd a:=by
  rw [desk_liquid,desk_liquid,desk_rebate,desk_H]
  simp only [map_add,manifest_exact]
  exact hx.kernel_rebate f (fun _=>good_manifest _ _ _) d hd _ _ a.ok
section Copies
variable (k:Kit C)
variable {n:ℕ}
abbrev replicas (hx:x.Ready) (n:ℕ):Ctx k.flow:=
 .ofFamily (fun _:Fin n=>(k.desk hx).bundle)
lemma copies_iso (hx:x.Ready) (n:ℕ):
  (rig (k.replicas hx n) 0).Iso (x.copies n) (.refl _) (.refl _):=
 rig_zero_iso _
lemma copies_joint (hx:x.Ready) (z:Ctx k.flow) (g:(Fin n→α)×z.Ω→β):
  ((k.replicas hx n).prod z).ent g=((x.copies n).prod (rig z 0)).H g:=by
 rw [ent_prod]
 exact ((k.copies_iso hx n).prod (.refl _)).H ((hx.copies n).roll.prod (rig_ready z).roll) g
variable {A:Type} [Finite Ω'] [Nonempty Ω'] {y:Reel C Ω' β}
variable (hx:x.Ready) {f:α→A} (hf:Function.Surjective f)
 (hy:y.Ready)
 {T:Config S K ((Fin n→α)× β)} (hT:T.Good)
lemma output_dom:
   (k.desk (hx.output_ready hf hy hT)).ctx.Dom id (k.replicas hx n)
    (Reel.batch n f):=by
 refine ⟨?_, ?_⟩
 · rintro _ ⟨a,rfl⟩;exact Reel.batch_onto hf a
 · intro z B g
   rw [desk_joint,copies_joint]
   exact hx.output_dom hf hy hT (rig_ready z) (fun p=>g p.1 p.2)
lemma output_carry (tr:k.Traffic) (i:Fin n):
  (k.desk hx).Carries f (k.desk (hx.output_ready hf hy hT)) (proj i):=by
 have p:x.Inlet ((x.copies n).prod y) (proj i∘Prod.fst):=
  (Reel.inlet_pi i).trans Reel.inlet_left
 have s:=(hx.copies n).prod hy
 exact ((tr.inlet hx s p).comp f).trans
  ((tr.flight s (hy.senders_onto hf) hT).comp (proj i))
end Copies
lemma Traffic.block (tr:k.Traffic) (hx:x.Ready) (f:α→β) (ε:ℝ) (hε:0< ε):
   Nonempty (Block (k.desk hx) f (hx.rate f) ε):=by
 have s:Function.Surjective (Set.rangeFactorization f):=Set.rangeFactorization_surjective
 obtain ⟨n,z,T,hT,hn,h⟩:=hx.factory s ε hε
 have:Nonempty (Fin n):=⟨⟨0,hn⟩⟩
 refine ⟨{
   I:=Fin n
   y:=k.desk (hx.output_ready s z.st.ready hT)
   carry:=fun i=>(k.output_carry hx s z.st.ready hT tr i).comp Subtype.val
   dom:=k.output_dom hx s z.st.ready hT
   e:= ?_
   ht:= ?_ }⟩
 · rw [desk_e,desk_H,Fintype.card_fin,hx.output_e s z.st.ready hT,Reel.H_range]
 · rw [desk_ht,Fintype.card_fin,←hx.rate_range]
   exact h
theorem Traffic.grading (tr:k.Traffic):Grading k.setup where
 laws:=k.flow_laws
 fresh _ _ _:=k.fresh_desk
 liquid a:=ticket_mono a
 merge c:=⟨jointDesk c,tr.merge c⟩
 image d f:=tr.image (st d).ready f
 reveal d f:=⟨_,_,tr.kernel (st d).ready f,tr.block (st d).ready f⟩
end Kit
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
open Spectrum
variable {v:FinPlace K}
open Flow (Test Read Ctx Request)
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
def span (b:Band) (t:ℝ):=
 max 0 (Real.log ((b.b/(1-t))/(b.a/(1+t))))
lemma span_zero (b:Band):span b 0=b.ell:=by
 simpa [span,Band.ell] using max_eq_right b.ell_pos.le
lemma span_limit (b:Band):Tendsto (span b) (𝓝[>] 0) (𝓝 b.ell):=by
 rw [←span_zero]
 apply tendsto_nhdsWithin_of_tendsto_nhds
 change ContinuousAt (span b) 0
 have:=b.pos
 have:=b.pos'
 unfold span
 fun_prop (disch:=positivity)
namespace Reel
variable (A:Spectrum.Arena C v.2)
include A
lemma mask_tax_cost {y:Config S K Ω} (hy:y.Valid) (b:Band) (f:Ω→𝓞 K)
  (hf:y.Holds 0 f) {r:ℝ} (hr:0<r) {t:ℝ} (ht:0< t) (ht':t<1):
  C.cost (.fin v) (y+mask b f (r*t) r)≤
    C.cost (.fin v) (y+mask b f 0 r)+r*t*span b t:=by
 let z:Sensor K Ω:=⟨b,f,0,r⟩
 let z':={ z with center:=r*t }
 have ht1:=mul_pos hr ht
 have ht2:=(mul_lt_of_lt_one_right hr ht')
 have old:0∈ Set.Ioo z.minus z.plus:=by simp [z,Sensor.minus,Sensor.plus,hr]
 have new:0∈ Set.Ioo z'.minus z'.plus:=⟨sub_neg.mpr ht2,add_pos ht1 hr⟩
 have g (u:ℝ):(mask (S:=S) b f u r).Good:=good_mask.mpr hr.le
 have h:=A.add_shift_sensor (ts:=0) (z:=z)
  ⟨hy.add (g 0),by simp⟩ (by simp [mask,z]) old (by simpa using hf.add) ht1.le
 dsimp only at h
 rw [show { z with center:=z.center+r*t }=z' from by simp [z,z']] at h
 have hi:z'.hi 0=b.b/(1-t):=by
  simp [z',z,Sensor.hi,Sensor.minus,show r-r*t=(1-t)*r by ring]
  exact mul_div_mul_right _ _ hr.ne'
 have lo:z'.lo 0=b.a/(1+t):=by
  simp [z',z,Sensor.lo,Sensor.plus,show r*t+r=(1+t)*r by ring]
  exact mul_div_mul_right _ _ hr.ne'
 specialize h new
 rw [A.base ((hy.add (g 0)).add (g (r*t))),A.base (hy.add (g 0)),hi,lo] at h
 refine le_trans ?_ h
 rw [add_right_comm]
 exact C.mono _ (hy.add (g (r*t))) (g 0)
lemma Stock.mask_tax (hx:x.Stock) {T:Config S K α} (hT:T.Good)
  (b:Band) (f:α→𝓞 K) {t:ℝ} (ht:0< t) (ht':t<1):
  x.price .cold (T+mask b f t 1)≤x.price .cold (T+mask b f 0 1)+t*span b t:=by
 have g (u):(T+mask b f u 1).Good:=hT.add (by simp)
 apply le_of_tendsto_of_tendsto (hx.cold_limit (.fin v) (g t))
  ((hx.cold_limit (.fin v) (g 0)).add_const _)
 filter_upwards [eventually_gt_atTop 0] with r hr
 rw [←show r*t*span b t/r= t*span b t by field_simp,←add_div,
  div_le_div_iff_of_pos_right hr]
 apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ ((g _).scale hr.le))
  ((hx.roll.tendsto _ ((g _).scale hr.le)).add_const _)
 filter_upwards [Clock.eventually_ge 0] with s hs
 simp only [Shot.bill,trial_q,sub_add_eq_add_sub,sub_le_sub_iff_right,trial_cfg,
  map_add,scale_mask,mul_zero,mul_one,pull_mask,←add_assoc]
 exact mask_tax_cost A (hx.roll.trial_valid (hT.scale hr.le) hs) b (f∘x.port)
  ((hx.ported hs).comp f).add hr ht ht'
lemma Stock.family_tax (hx:x.Stock) {I:Type} (b:I→Band) (f:I→α→𝓞 K)
  (s:Finset I) {T:Config S K α} (hT:T.Good)
  {t:ℝ} (ht:0< t) (ht':t<1):
  x.price .cold (T+ ∑i∈ s,mask (b i) (f i) t 1)≤
    x.price .cold (T+ ∑i∈ s,mask (b i) (f i) 0 1)+t* ∑i∈ s,span (b i) t:=by
 classical
 induction s using Finset.induction_on generalizing T with
 | empty=>simp
 | @insert i s hi ih=>
  have m:=hx.mask_tax A
    (T:=T+ ∑j∈ s,mask (b j) (f j) 0 1)
    (hT.add (by simp)) (b i) (f i) ht ht'
  rw [add_right_comm T _ (mask _ _ t _),add_right_comm T _ (mask _ _ 0 _)] at m
  simp only [Finset.sum_insert hi,←add_assoc]
  rw [mul_add,←add_assoc]
  exact (ih (hT.add (by simp))).trans (add_le_add_left m _)
lemma Ready.array_loss (hx:x.Ready) {I:Type} [Fintype I]
  (b:I→Band) (f:I→α→𝓞 K):
  x.loss (array S b f)≤ ∑i,(b i).ell:=by
 apply ge_of_tendsto (tendsto_finsetSum _ fun i _=>span_limit (b i))
 filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
 apply le_of_mul_le_mul_left _ ht.1
 refine le_of_add_le_add_left ((hx.slope good_array t).trans ?_)
 simpa [array] using hx.family_tax A b f Finset.univ good_zero ht.1 ht.2
lemma Ready.mask_loss (hx:x.Ready) (b:Band) (f:α→𝓞 K):
  x.loss (mask b f 0 1)≤b.ell:=by
 simpa [array] using hx.array_loss A (fun _:Unit=>b) (fun _=>f)
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits
open Config DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open Filter
open scoped Topology
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {α A B D:Type}
open Wind
variable {ι:Type} [Fintype ι]
variable {a:Chart S ι} {p q:Face ι} {f:α→A} {g:α→B}
variable {x:Station C α} {b:Booth C α} {u:Config S K α}
variable {k l:Sector ι}
def Hue (a:Chart S ι) (x:Station C α) (k:Sector ι) (f:α→A):Prop:=
 ∀p:Face ι,(∀s∈k,p (dir s)≤0)→solo x a f p=0
def cold (x:Station C α):Booth C α:=
 ⟨x,none,simpleLab C _,0⟩
lemma cold_q (x:Station C α) (h:u.Good):
  (cold x).q u=x.reel.price .cold u:=by
 have e:=(cold x).plain h (map_zero _)
 rw [show (cold x).t=0 from rfl,map_zero,add_zero] at e
 exact e
lemma Offer.cold {c:ℝ} (h:Offer (cold x) 0 u c):
  x.reel.price .cold u≤c:=by
 have t:=h.cost good_zero
 rwa [zero_add,cold_q _ h.good,cold_q _ good_zero,x.ready.roll.cold_zero,zero_add] at t
lemma Offer.move {c:ℝ} (h:Offer b u (tap a f p) c) (hf:Hue a b.x k f)
  (hle: ∀s∈k,q (dir s)≤ p (dir s)):Offer b u (tap a f q) c:=by
 have z:=hf (q-p) (fun s m=>sub_nonpos.mpr (hle s m))
 simpa [z] using h.copy q
namespace Hue
lemma mono (h:Hue a x k f) (hle:k≤l):Hue a x l f:=
 fun p hp=>h p fun s m=>hp s (hle m)
lemma knows (h:Hue a b.x k f) (hle: ∀s∈k,p (dir s)≤0):Knows b u a f p:=
 Offer.base.move h hle
lemma knowsCold (h:Hue a x k f) (hle: ∀s∈k,p (dir s)≤0):
  Knows (cold x) u a f p:=
 h.knows hle
lemma make (h: ∀p:Face ι,(∀s∈k,p (dir s)≤0)→Knows (cold x) 0 a f p):
 Hue a x k f:=fun p hp=>le_antisymm (h p hp).cold (solo_nonneg ..)
lemma const (h: ∀y z,f y= f z):Hue a x k f:=
 make fun _ _=>Offer.read fun y z _=>h y z
lemma by_eq (h:Hue a x k f) (e: ∀y z,f y= f z→ g y= g z):
  Hue a x k g:=
 make fun _ r=>(h.knowsCold r).by_eq e
lemma by_pair {d:α→D} (h:Hue a x k f) (j:Hue a x k g)
  (e: ∀y z,f y= f z→ g y= g z→d y=d z):Hue a x k d:=
 make fun _ r=>((h.knowsCold r).fetch₂ (j.knowsCold r) e).weaken (by simp)
lemma add [Add A] {g:α→A} (h:Hue a x k f) (j:Hue a x k g):
  Hue a x k (f+g):=
 h.by_pair j (fun _ _=>congrArg₂ (·+·))
lemma sub [Sub A] {g:α→A} (h:Hue a x k f) (j:Hue a x k g):
  Hue a x k (f-g):=
 h.by_pair j (fun _ _=>congrArg₂ (·-·))
lemma by_pi {I:Type} [Finite I] {V:I→Type} (z: ∀i,α→V i)
  (h: ∀i,Hue a x k (z i)) (e: ∀y y',(∀i,z i y=z i y')→f y= f y'):
  Hue a x k f:=by
 refine make fun p hp=> ?_
 let:=Fintype.ofFinite I
 have t:=Offer.sum Finset.univ (fun i=>tap a (z i) p) (fun _=>0)
  (fun i _=>(h i).knowsCold (u:=0) hp)
 simp only [Finset.sum_const_zero] at t
 exact t.fetch fun y y' hloc=>e y y' fun i=>
  holds_sum (Finset.mem_univ i) holds_record hloc
lemma pi {I:Type} [Finite I] {V:I→Type} {z:α→ ∀i,V i}
  (h: ∀i,Hue a x k (fun y=>z y i)):Hue a x k z:=
 by_pi _ h fun _ _=>funext
end Hue
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA Growth ScaleSeq StageSize
abbrev padCount:=EjN 14
private lemma certMul89 (x y:Hy ℝ):
  Transfer.Prog.Fits ((_:(_:PUnit.{1})× ℝ)× ℝ) (fun _=>ℝ)
   (fun r=>r.1.2*r.2) (Transfer.Prog.push _ (fun _=>ℝ) (fixed ℝ)
    (Transfer.Prog.push PUnit.{1} (fun _=>ℝ) (fixed ℝ) Transfer.Prog.empty x) y) (fixed ℝ):=by
 obtain ⟨j,a,b,h,k⟩:=pair_rep_hy x y
 have t:=Transfer.Prog.models_push _ (fun _=>ℝ) (fixed ℝ) _ x _ a (@Transfer.Prog.models_empty j) h
 exact Transfer.Prog.fits _ _ _ _ _ _ (Transfer.Prog.models_push _ (fun _=>ℝ) (fixed ℝ) _ y _ b t k)
  (@Transfer.tr_std j Type ℝ)
private lemma gap89 {x y g:NSA.fixed ℝ} (h:Grow g x 1) (t:Much g 1 y)
  (p:0<y):x≤y:=by
 apply le_of_not_gt
 intro e
 apply t
 exact Grow.trans (Grow.of_abs_le (by
  rw [abs_of_pos p,abs_of_pos (p.trans e)]
  exact e.le)) h
private lemma base89 (g:NSA.fixed ℝ):Grow g g 1:=
 Grow.base_of_le le_rfl
private lemma up89 {x g v:NSA.fixed ℝ} (h:Grow g x 1) (a:Grow v g 1):Grow v x 1:=by
 apply h.mono_scale
 rcases le_total 2 |g| with e|e
 · rw [scale,max_eq_right e]
   obtain ⟨n,r⟩:=a
   exact ⟨n,by rwa [abs_abs]⟩
 · rw [scale,max_eq_left e]
   exact Grow.weaken (base89 _)
private lemma below89 {g x:NSA.fixed ℝ} (p:0≤x) (h:x≤ g):Grow g x 1:=
 Grow.trans (Grow.of_abs_le (by rwa [abs_of_nonneg p,abs_of_nonneg (p.trans h)])) (base89 g)
private lemma prod89 {g x y:NSA.fixed ℝ} (p:Grow g x 1) (h:Grow g y 1):
 Grow g (x*y) 1:=by simpa only [one_mul] using p.mul h
private lemma u89 {x:NSA.fixed ℝ} (h:U.Mod x):Grow (Q 509999999) x 1:=
 up89 (up89 h (QS_cmp 200000000).1)
  (below89 (Q_pos _).le (Q_strictMono (by decide:200000000<509999999)).le)
private lemma log89 {x y:NSA.fixed ℝ} (p:0<y) (l:hlog x≤hlog y):x≤y:=
 le_of_not_gt fun e=>(not_lt_of_ge l) (Cash.L.Law.strict (K:=NSA.fixed ℝ) y x p e)
private theorem nn89 (n:Hy ℕ):0≤(n:Hy ℝ):=by
 rw [←show (hnatCast 0:Hy ℝ)=0 from hnatCast_zero,hnatCast_le]
 exact zero_le
private theorem nest89.{u,v,w} {A:Type u} {B:Type v} {C:Type w}
  (f:B→C) (g:A→B) (x:Hy A):
  proj89 (fun i=>f (g i)) x=Lift.map f (Lift.map g x):=by
 have a:Lift.map g x= proj89 g x:=Lift.map_eq g x
 have b:Lift.map f (proj89 g x)= proj89 f (proj89 g x):=Lift.map_eq f _
 rw [a,b,comp89]
theorem pad_large:padCount≠0:=by
 have n:(padCount:Hy ℝ)≠0:=(lt_of_lt_of_le zero_lt_two (Ej_two_le 14)).ne'
 intro e
 exact n (by rw [e,hnatCast_zero])
namespace Soundstage
variable (z:Soundstage)
theorem degree:z.k.dg≤Cloud 640000000:=by
 apply log89 (Cloud_pos _)
 rw [hlog_Cloud]
 exact gap89 (u89 z.size.log_dg) (Q_Slack_gap _) (Slack_positive _)
def padCard:(NSA.fixed ℝ):=
 Transfer.Prog.read ((_:(_:(_:PUnit.{1})× ℕ)×Type)×StationField) (fun ρ=>ℝ) (fun ρ=>Nat.cast (Nat.card (Fin (((ρ.1).1).2)×((ρ.1).2)×Arch (ρ.2).K))) (Transfer.Prog.push
  ((_:(_:PUnit.{1})× ℕ)×Type) (fun ρ=>StationField) (fixed StationField) (Transfer.Prog.push ((_:PUnit.{1})× ℕ) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>ℕ) (fixed ℕ) Transfer.Prog.empty
  (EjN 14)) (z.toStageData.6)) (z.toStageData.1)) (fixed ℝ) (by
   (
    have q18:=fun (q1:ShelfModel.Stage)=>have q16:=(fun (q2:ShelfModel.Sample→Type) (q3:Rep q1 z.L q2)=>have q14:=(fun (q4:ShelfModel.Sample→StationField) (q5:Rep q1 z.k q4)=>have q12:=(fun
     (q6:ShelfModel.Sample→ℕ) (q7:Rep q1 (EjN 14) q6)=>have q8:=(Transfer.Prog.models_push _ (fun ρ=>ℕ) (fixed ℕ) _ (EjN 14) _ q6 (@Transfer.Prog.models_empty q1) q7:);have q9:=(Transfer.Prog.models_push _ (fun ρ=>
     Type) (GermKit.U.standard Type) _ z.L _ q2 q8 q3:);have q10:=(Transfer.Prog.models_push _ (fun ρ=>StationField) (fixed StationField) _ z.k _ q4 q9 q5:);have q11:=(Transfer.Prog.fits _ (fun ρ=>ℝ) (fun ρ=>Nat.cast
     (Nat.card (Fin ρ.1.1.2× ρ.1.2×Arch ρ.2.K))) _ (fixed ℝ) _ q10 (@Transfer.tr_std q1 Type ℝ):);(Transfer.doneBase q1 _ q11:):);(Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12:):);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q14:):);(Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q16:)
    exact Transfer.doneClose _ _ q18))
private lemma ej89:Grow (Cloud 640000000) (Ej 14) 1:=by
 have r:=gap89 (base89 _) (Ej_trigger 14).2.2 (Q_pos _)
 exact below89 (zero_le_two.trans (Ej_two_le _)) (r.trans
  (gap89 (base89 _) (Q_Cloud_gap _ _) (Cloud_pos _)))
set_option maxHeartbeats 1800000 in
theorem pad_capacity:z.padCard≤Cloud 630000000:=by
 have e:z.padCard= padCount*(hcard z.L*z.k.dg):=by
  obtain ⟨j,a,k⟩:=exists_rep_hy z.k
  obtain ⟨r,b,l⟩:=(rep_std j Type).exists_rep z.L
  obtain ⟨s,c,t⟩:=(rep_std r.stage ℕ).exists_rep padCount
  have g:=(k.reidx r).reidx s
  have m:=l.reidx s
  have h:Rep s.stage z.padCard (fun i=>(Nat.card
    (Fin (c i)×b (s i)×Arch (a (r (s i))).K):ℝ)):=by
   unfold padCard
   exact Transfer.Prog.rep_read _ _ _ _ _ _ _
    (Transfer.Prog.models_push _ _ _ _ _ _ _ (Transfer.Prog.models_push _ _ _ _ _ _ _
     (Transfer.Prog.models_push _ _ _ _ _ _ _ Transfer.Prog.models_empty t) m) g)
  have f:=Lift.rep_map (fun K:StationField=>(Module.finrank ℚ K.K:ℝ)) g
  have u:=Lift.rep_map (fun n:ℕ=>(n:ℝ)) (rep_hcard m)
  have v:=Lift.rep_map (fun n:ℕ=>(n:ℝ)) t
  apply (h.eq_iff (Lift.rep_map₂ (fun a b:ℝ=>a*b) v
   (Lift.rep_map₂ (fun a b:ℝ=>a*b) u f))).mpr
  apply Filter.Eventually.of_forall
  intro i
  simp only [Nat.card_prod,Nat.card_fin,Nat.cast_mul]
  rw [Nat.card_eq_fintype_card (α:=Arch _),NumberField.Embeddings.card]
 rw [e]
 exact gap89 (prod89 ej89 (prod89 (below89 (nn89 _) z.size.lanes)
  (below89 (zero_le_one.trans z.k.dg_ge) z.degree)))
  (Cloud_gap (by decide:630000000<640000000)) (Cloud_pos _)
theorem place_capacity:
  (HFinset.card z.primes:(NSA.fixed ℝ))*z.k.dg≤Cloud 630000000:=by
 have a:=u89 (U.light_mod z.primes)
 have b:=gap89 a (Q_Cloud_gap _ 640000000) (Cloud_pos _)
 exact gap89 (prod89 (below89 (nn89 _) b)
  (below89 (zero_le_one.trans z.k.dg_ge) z.degree))
  (Cloud_gap (by decide:630000000<640000000)) (Cloud_pos _)
theorem lane_fit {x} (h:Pitch.On x):
  z.padCard≤(proj89 (fun i:Gate.Dial=>i.s) x)⁻¹:=by
 have hs:proj89 (fun i:Gate.Dial=>i.s) x=Pitch.s:=
  by
   refine (nest89 Housing.Env.s Gate.Dial.toEnv x).trans ((congrArg (Lift.map Housing.Env.s) h.env).trans ?_)
   obtain ⟨j,a,ha⟩:=exists_rep_hy Pitch.env
   exact (Lift.rep_map Housing.Env.s ha).unique (NSA.Pin27.mapRep Housing.Env.s ha)
 rw [hs]
 apply z.pad_capacity.trans
 apply log89 (inv_pos.mpr Pitch.str.1)
 rw [hlog_Cloud,(Cash.L.HRules.inv _).2.2,Pitch.str.2,neg_neg,Geo.N0_trigger]
 have hq:=Slack_gap (by decide:0<630000000)
 rw [Slack_zero,←Geo.n_trigger.2] at hq
 have ht:Slack 630000000≤(Geo.n:NSA.fixed ℝ):=by
  apply le_of_not_gt
  intro b
  apply hq
  simpa only [one_pow] using (below89 Geo.n_trigger.1.le b.le).pow 1048576
 have hj:=(Q_Slack_gap 630000000).abs_lt
 rw [abs_one,abs_of_pos (Slack_positive _)] at hj
 rw [←pow_mul]
 exact ht.trans (le_self_pow₀ (hj.le.trans ht) (by decide:(128:ℕ)*40≠0))
theorem pad_fit {x} (h:Pitch.On x):
  padCount≤ proj89 (fun i:Gate.Dial=>i.I.G) x:=by
 have e:proj89 (fun i:Gate.Dial=>i.I.G) x=Drum.G:=
  (nest89 Inv.Scale.G Gate.Dial.I x).trans h.drum.2.2.1
 rw [e]
 exact (hnatCast_le (α:=ℝ)).mp (show (padCount:NSA.fixed ℝ)≤Drum.G from
  gap89 (base89 _) (Ej_gap (by decide:14<55)) (zero_lt_two.trans_le (Ej_two_le _)))
theorem prime_fit {x} (h:Pitch.On x):
  HFinset.card z.primes≤ proj89 (fun i:Gate.Dial=>i.I.l) x:=by
 have e:proj89 (fun i:Gate.Dial=>i.I.l) x=Drum.l:=
  (nest89 Inv.Scale.l Gate.Dial.I x).trans h.drum.2.1
 rw [e]
 have r:=gap89 (u89 (U.light_mod z.primes)) (Q_gap (by decide:509999999<510000000)) (Q_pos _)
 rw [←Ej_zero] at r
 exact (hnatCast_le (α:=ℝ)).mp (show (HFinset.card z.primes:NSA.fixed ℝ)≤Drum.l from r.trans (Ej_trigger 15).1)
theorem depth_fit {x} (h:Pitch.On x):
  0≤z.bar∧2*z.bar≤ proj89 (fun i:Gate.Dial=>i.I.B) x:=by
 have e:proj89 (fun i:Gate.Dial=>i.I.B) x=Drum.B:=
  (nest89 Inv.Scale.B Gate.Dial.I x).trans h.drum.2.2.2.2.1
 rw [e,z.size.bar,two_mul]
 have b:=up89 (QS_cmp 300000000).1
  (below89 (Q_pos _).le (Q_strictMono (by decide:300000000<510000000)).le)
 rw [←Ej_zero] at b
 exact ⟨zero_le_two.trans R.two_le,
  gap89 (b.add b) (Ej_gap (by decide:0<1)) (zero_lt_two.trans_le (Ej_two_le _))⟩
end Soundstage
end OAI.NumberTheory.EllipticRank.Casting
end
end
end
