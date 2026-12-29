import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D087
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D085
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.NumberTheory.RankCircuits.Rectangle.Engine.Prune
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX Params
namespace Boat
variable [PrismAPI] {z:Boat} [Fair z] {p:HPrime} {X:z.Stage} {K L:z.soil p}
set_option synthInstance.maxSize 2048 in
lemma Paints.prunes {g:(HX.Hom (X.obj) (X.obj))} {f}
    (h:Paints X X g K (z.prune (z.placeFlag f)))
    (s:Fits X K L) (U:X.Sub) :
    g.image U ≤ U:= by
  rw [g.image_le]
  rintro o _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,t⟩ := z.color_prune s.hp (U.hi.trans s.master) hx f
  erw [g.mem_preimage,show g (X.view x (U.hi hx)) = X.view y (U.hi hy) from
    (h.iff s _ _).mpr (Tint.mono t s.low),HX.Obj.Sub.view_mem]
  exact hy
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Bisect
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
namespace Model
variable (h:Model X K L) {B a:z.G.R}
include h
set_option synthInstance.maxSize 2048 in
lemma bisect (pos:0 < B)
    {i} (plays:z.Plays (p:= p) (z.rhythm (i+i)) B)
    (half:z.Plays (p:= p) (z.rhythm i) (B/2))
    (k:(Params.Wind.blow (z.stroke (i+i)) L) = K)
    (len:X.dim = B * a) : X.obj.Free B a:= by
  refine Sub.free_of_one len ?_ (s:= B/2) (by nlinarith) (by nlinarith) ?_
  · have e:= h.wind plays
    rw [← stroke,k,sup_idem] at e
    exact e.eq h.marks_bot
  change _ ≤ (X.obj.rollIm (B/2)).dim
  rw [stroke_add,Wind.mul] at k
  have hi:= z.gust_le (z.rhythm i) L
  have lo:= k.ge.trans (z.gust_le ..)
  have d:= h.wind half
  rw [sup_of_le_right lo] at d
  have m:= h.size
  rw [← z.vol_add h.link lo hi,← k,(z.stroke i).vol] at m
  have g:= h.dim d lo hi
  rw [←k,(z.stroke i).vol] at g
  have:X.dim = (X.obj.rollIm (B/2)).dim + (X.obj.rollIm (B/2)).dim:= by
    rw [← div_left_inj' z.unit_pos.ne',add_div]
    apply Scale.R.eq_iff.mpr
    rw [Scale.R.val_add]
    exact AlmostEq.trans m (AlmostEq.symm (AlmostEq.add g g))
  linarith
set_option synthInstance.maxSize 2048 in
lemma free_four (k:(Params.Wind.blow (z.stroke 4) L) = K) (len:X.dim = z.B * a) : X.obj.Free z.B a:=
  h.bisect (i:=2) z.B_pos
    (by norm_num;exact z.plays_bar p)
    (z.plays_film p) (by norm_num;exact k) len
set_option synthInstance.maxSize 2048 in
lemma free_eight (k:(Params.Wind.blow (z.stroke 8) L) = K)
    (len:X.dim = (2*z.B) * a) : X.obj.Free (2*z.B) a:=
  h.bisect (i:= 4) (mul_pos zero_lt_two z.B_pos)
    (by norm_num;exact z.plays_full p)
    (by rw [show 2*z.B/2 = z.B by ring];exact z.plays_bar p)
    (by norm_num;exact k) len
end Model
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.NumberTheory.RankCircuits.Assembly.Air
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Collision Window Classical

variable {S T : Set Nat.Primes} (h : S ⊆ T) {θ : Nat.Primes → ℝ}
variable {r K : ℝ} {χ : Color} {G : Gear r}

set_option synthInstance.maxSize 2048 in
def divert (h : S ⊆ T) (R : Tracks T θ) : Tracks S θ :=
  ⟨fun p i => R.rail p (h i)⟩

set_option synthInstance.maxSize 2048 in
lemma Budget.divert {R : Tracks T θ} (b : Budget G R χ K) :
    Budget G (divert h R) χ K := by
  intro I E _ _ L l c
  have t : L.Legal T :=
    { l with prime := h l.prime, edges := fun a => ⟨h (l.edges a).1,(l.edges a).2⟩ }
  have e : L.reward (Assembly.divert h R) χ = L.reward R χ := by
    apply Finset.sum_congr rfl
    intro a _
    have s := (l.edges a).1
    rw [Strip.reward,Tracks.strip,dite_eq_left s,
      Strip.reward,Tracks.strip,dite_eq_left (h s)]
    rfl
  rw [Layout.Bound,e]
  exact b L t c

set_option synthInstance.maxSize 2048 in
lemma Budgets.divert (b : Budgets T θ χ r) (h : S ⊆ T) :
    Budgets S θ χ r := by
  intro G
  obtain ⟨R,k,p,u,v⟩ := b G
  exact ⟨_,k,p,u.divert h,v.divert h⟩

set_option synthInstance.maxSize 2048 in
def AirBudget (z : Archive) :=
  Budgets ({p : Nat.Primes | p ∉ z.E.bad}) z.E.θ z.E.flip z.rankR

set_option synthInstance.maxSize 2048 in
lemma AirBudget.tests {z : Archive} (b : AirBudget z)
    (r : ℕ) (hr : r = 0 ∨ r = z.E.r ∧ z.E.Untwisted)
    (T : Set Nat.Primes) (ht : Tᶜ.Finite) :
    ∃ S ⊆ T, Sᶜ.Finite ∧ CellTests S z.E.θ z.E.flip r := by
  refine ⟨{p : Nat.Primes | p ∉ z.E.bad} ∩ T, Set.inter_subset_right, ?_, ?_⟩
  · have e : {p : Nat.Primes | p ∉ z.E.bad} = (z.E.bad : Set Nat.Primes)ᶜ := rfl
    rw [e,Set.compl_inter,compl_compl]
    exact z.E.bad.finite_toSet.union ht
  · apply (Budgets.divert b Set.inter_subset_left).deliver z.rankR_pos
    rcases hr with zero | ⟨rfl,u⟩
    · exact Or.inl zero
    · right
      refine ⟨le_rfl,?_⟩
      funext p
      simp [clear, EC.Base.flip, show z.E.rad = 1 from u]

set_option synthInstance.maxSize 2048 in
theorem sharp_air (z : Archive) (p : Nat.Primes) (hp : p ∉ z.E.bad) :
    Real.sin (z.E.θ p) ≠ 0 := by
  have t := (z.E.clean_good p hp).hasse_cos
  intro h
  have e := Real.sin_sq_add_cos_sq (z.E.θ p)
  rw [h] at e
  have c : Real.cos (z.E.θ p) = 1 ∨ Real.cos (z.E.θ p) = -1 :=
    (sq_eq_sq_iff_eq_or_eq_neg ..).mp (by linarith only [e])
  have i := p.prop.irrational_sqrt

  rcases c with c | c <;> rw [c] at t
  · exact i ⟨(z.E.tr p : ℚ) / 2,by push_cast; linarith only [t]⟩
  · exact i ⟨-(z.E.tr p : ℚ) / 2,by push_cast; linarith only [t]⟩

end OAI.NumberTheory.RankCircuits.Assembly
end
end

-- OAI.NumberTheory.RankCircuits.Assembly.Airport
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 2048 in
theorem Cab.lease (F : Cab z) : F.Lease := by
  refine ⟨2^z.E.r,one_le_pow₀ (by norm_num),fun p =>
    ⟨F.dawn (ns_std p),fun {_} hw => ?_⟩⟩
  have h := F.rough (ns_std p) hw
  rw [HPanel.charge_std,
    show (2:(NSA.fixed ℝ))^z.E.r * std p.charge = std (2^z.E.r * p.charge) by
      rw [std_mul, std_pow, std_ofNat], Scale.res_std] at h
  exact h

end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.NumberTheory.EllipticRank.LEX.Coin
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
def tariff (E:Env) {Ω α} [Finite Ω] [Nonempty Ω] (x:Reel E.C Ω α)
    (T:Exact α):ℝ:=
  x.price .cold (manifest _ _ (T.dil E.D))/E.Z
namespace Trace
variable {α:Type}
structure Coin (τ:E.Trace) (X:Exact E.Ω)
    (f:E.Ω→α) (d:Station E.C α):Prop where
  frame:τ.Good X
  live:τ.Live X f
  rate:E.rate d=τ.H X f
  bound (T:Exact α):
    E.tariff d.reel T≤τ.p (X.stamp 0+T.pull f)
  joint (z:Ctx E.flow) (r:E.Roster z) (dis:Disjoint τ.roots r.roots)
      (T:Exact (α × z.Ω)):
    E.tariff (d.reel.prod (Kit.rig z 0)) T ≤
      (τ.enlarge r.roots).p (X.stamp 0+tap r.vec+T.pull (fun u=>(f u,r.vec u)))
  height (s:Finset E.Place):
    E.ht d+wt E.K*(∑ v∈s,τ.earned v)≤∑ r∈τ.roots,r.ht
end Trace
structure Chart.Colors (c:E.Chart) {α:Type} (f:E.Ω→α) (d:Station E.C α):Prop where
  uses:Uses c f
  cold {T:Config E.S E.K α} (g:T.Good):
    d.reel.price .cold T ≤
      (Kit.rig c.ctx 0).price .cold (Config.pull (f ∘ c.emb) T)
abbrev wrap {α:Type} (f:E.Ω→α) (ω:E.Ω):Set.range f:=
  ⟨f ω,ω,rfl⟩
lemma wrap_onto {α:Type} (f:E.Ω→α):Function.Surjective (wrap f):=
  by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
-- OAI.NumberTheory.EllipticRank.LEX.Mirror
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
namespace Chart
variable {c d:E.Chart}
section
variable [DecidableEq E.Spot] (g:Disjoint c d)
lemma join_iso:
    ∃ L,(c.reel.prod d.reel).Iso (reel (c ∪ d)) (join g).send L:=
  ⟨_,(Kit.prod_zero_iso c.ctx d.ctx).symm.trans ((join g).iso 0)⟩
end
def mirror (c d:E.Chart):=d.reel.screen (c.read ∘ d.emb)
lemma echo (l:c ⊆ d):(mirror c d).Echo c.reel:=by
  classical
  rw [← Finset.sdiff_union_of_subset l]
  generalize hg:d \ c=k
  have g:Disjoint k c:=hg ▸ Finset.sdiff_disjoint
  obtain ⟨_,i⟩:=join_iso g
  have e:c.read ∘ emb (k ∪ c)=Prod.snd ∘ (join g).send.symm:=by
    funext a
    obtain ⟨b,rfl⟩:=(join g).send.surjective a
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact congrFun (join_snd g) b
  rw [mirror,e]
  exact i.symm.echo k.reel_ready.toStock c.reel_ready
lemma ht {s:Finset E.Root} (w:c.Within s) (g:c.Sound):
    c.reel_ready.ht/E.Z≤∑ r∈s,r.ht:=by
  classical
  let f (p:E.Spot):=p.st.ready.ht
  have zero {p} (m:p∈c) (n:p ∉ roots s):f p=0:=by
    cases p with
    | root r=>exact (n (mem_roots.mpr (w _ m))).elim
    | key a=>exact (g _ m).1.height
  have le:∑ p∈c,f p≤∑ p∈roots s,f p:=calc
    _=∑ p∈c ∩ roots s,f p:=
      (Finset.sum_subset Finset.inter_subset_left (fun _ m n=>
        zero m (fun l=>n (Finset.mem_inter.mpr ⟨m,l⟩)))).symm
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun p _ _=>p.st.ready.ht_nonneg)
  have claim:c.reel_ready.ht≤∑ p∈c,f p:=by
    let h (i):=(Kit.item c.ctx i).ready
    rw [c.reel_ready.ht_iso (Reel.Ready.pi h) (Kit.rig_zero_iso _),← Finset.sum_attach]
    exact Reel.ht_pi h
  refine (div_le_div_of_nonneg_right (claim.trans le) E.Z_pos.le).trans_eq ?_
  rw [roots,Finset.sum_map,Finset.sum_div]
  rfl
local instance cabLaunchInst0265x1:(fun {t:Sort _} (_:t)=>t) (@Kit.flow_laws):=@Kit.flow_laws
lemma rate_eq (c:E.Chart):c.reel.e*(E.D/E.Z)=∑ p∈c,p.e:=by
  rw [Reel.e,reel,← Kit.ent_eq,c.ctx.ent_id,Finset.sum_mul,← Finset.sum_attach c]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Kit.flow_e]
  rfl
lemma roots_rate (s:Finset E.Root):
    (roots s).reel.e*(E.D/E.Z)=∑ r∈s,r.e:=by
  rw [rate_eq,roots,Finset.sum_map]
  rfl
end Chart
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
-- OAI.NumberTheory.RankCircuits.Aero.Rent
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
namespace Inner
open Chip Spectrum Set Filter Topology
variable {S:Scene} {K L:Type} [Field K] [Field L]
  (d:Inner K L) (i:d.State S)
section
variable {X Y:Type}
lemma row_mem (A:Book X):A.row∈A.pairs:=Finset.mem_insert_self ..
lemma cozy (A:Book X):Good A.row A.pairs:=
  Good.insert (fun p hp=>Or.inl (A.strict p hp))
lemma cozy_more {A:Book X} {q:Pair X} (hl:q.score<A.row.score):
    Good A.row (A.pairs ∪ {q}):=by
  simpa [Good,hl] using cozy A
lemma pairs_map (A:Book X) (f:X→Y):
    (A.map f).pairs=A.pairs.image (Pair.map f):=by simp [Book.pairs,Book.map]
lemma fits_map {A B:Book X} (h:A.Fits B) (f:X→Y):(A.map f).Fits (B.map f):=by
  rw [Book.Fits,pairs_map,pairs_map]
  intro q hq
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨r,hr,e⟩:=h p hp
  exact ⟨_,Finset.mem_image_of_mem _ hr,congrArg f e.1,e.2⟩
end
def heat:=billPair (@id S.Site) i.t
def web (A:Book S.Site):=A.pairs.image (d.heat i)
lemma snug (A:Book S.Site):insert (d.heat i A.row) (d.web i A)=d.web i A:=
  Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ (row_mem A))
variable {A B:Book S.Site} {q p:Pair S.Site}
lemma heat_fits (h:p.Fits q):(d.heat i p).Fits (d.heat i q):=
  ⟨h.1,div_le_div_of_nonneg_right h.2 (by positivity)⟩
lemma web_fits (h:A.Fits B):
    ∀ p∈d.web i A,∃ q∈d.web i B,Pair.Fits p q:=by
  intro p hp
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨q,hq,hf⟩:=h u hu
  exact ⟨_,Finset.mem_image_of_mem _ hq,d.heat_fits i hf⟩
def rent (A:Book S.Site):=thermal (d.price i) id i.t A.row A.pairs
def rentUp (A:Book S.Site) (q:Pair S.Site):=
  thermal (d.price i) id i.t A.row (A.pairs ∪ {q})
def rise (A:Book S.Site) (q:Pair S.Site):=d.rentUp i A q-d.rent i A
lemma rent_eq (A:Book S.Site):
    model (d.price i) (d.heat i A.row) (d.web i A)=d.rent i A:=
  (coe_thermal _ (cozy A) _ (Nat.cast_pos.mpr i.pos)).symm
lemma rentUp_eq (hl:q.score<A.row.score):
    model (d.price i) (d.heat i A.row) (d.web i A ∪ {d.heat i q})=d.rentUp i A q:=by
  rw [rentUp,coe_thermal _ (cozy_more hl) _ (Nat.cast_pos.mpr i.pos),
    Finset.image_union,Finset.image_singleton]
  rfl
variable {V:Type} [CommRing V] [Algebra L V]
lemma rise_pay (hl:q.score<A.row.score) (x:V):
    port (d.price i) (d.heat i q) x ≤
      bank (d.price i) (d.web i A) x+coin (d.rise i A q):=by
  simpa only [bank_singleton,snug,rise] using bank_increment (d.rent_eq i A) (d.rentUp_eq i hl) x
def fold (s:Split S.Site) (x:V):Asset (d.market i) V:=
  mint _ (mask (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo} x) +
    coin (-d.rentUp i s.B s.lo)
lemma fold_nonneg (s:Split S.Site) (x:V):0≤d.fold i s x:=by
  have h:=via (mask_high (d.price i) (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo} x)
  rw [model_coin _ _ (d.rentUp_eq i s.strict)] at h
  rw [fold,← coin_move,zero_add]
  exact h
private lemma refund {x y:EReal} {a b c:ℝ} (h:x+a≤y+b+c):
    x≤y+↑(c-a+b):=by
  simpa only [add_assoc,← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero,
    show b+(c+-a)=c-a+b by ring] using add_le_add_left h ((-a:ℝ):EReal)
lemma fold_pay (s:Split S.Site) (hf:A.Fits s.B) (hl:s.lo.score<A.row.score) (x:V):
    d.fold i s x ≤
      bank (d.price i) (d.web i A) x +
        coin (d.rise i A s.lo-d.rise i s.B s.lo):=by
  rw [fold,coin_move,neg_neg,add_assoc,← map_add,rise,rise,
    show ∀ a b c:ℝ,a-(b-c)+b=a+c by intros; ring]
  refine via_fee fun R=>refund ?_
  have h:=mask_bill_le (d.price i) (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo}
    R x (d.heat i A.row) (d.web i A) (by rw [snug,snug]; exact d.web_fits i hf)
  rwa [snug,rent_eq,rent_eq,d.rentUp_eq i hl] at h
variable {α:Type} {m:Sensor K α}
lemma heat_plus:d.heat i (plus S m)=front S i.t m:=by
  simp [heat,billPair,plus,front,neg_div,mul_comm]
lemma heat_minus:d.heat i (minus S m)=rear S i.t m:=by
  simp [heat,billPair,minus,rear,mul_comm]
lemma fold_sensor (hm:0 < m.size) (x:V):
    d.fold i (sensorSplit S hm) x =
      scope (d.price i) (front S i.t m) (rear S i.t m) x+coin (-d.trim i m):=by
  have h:=d.rentUp_eq i (sensorSplit S hm).strict
  have ew:d.web i (sensorSplit S hm).B=insert (rear S i.t m) ∅:=by
    simp [sensorSplit,web,Book.pairs,Book.single,heat_minus]
  have er:d.heat i (sensorSplit S hm).B.row=rear S i.t m:=d.heat_minus i
  have ef:d.heat i (sensorSplit S hm).lo=front S i.t m:=d.heat_plus i
  rw [er,ew,ef,Finset.insert_union,model_insert,
    model_pulse _ (d.low i hm.le),EReal.coe_eq_coe_iff] at h
  rw [fold,← h,er,ew,ef,trim,scope_mask]
  congr 1
  exact same (row_bundle_fold ..)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB112
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u} {B:Type v} {C:Type w}
private def mh (s:Hy A) (f:A→B):Hy B:=
  (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
private theorem mr8 {j:ShelfModel.Stage} {s:Hy A} {a:ShelfModel.Sample→A}
    (h:Rep j s a) (f:A→B):Rep j (mh s f) (fun i=>f (a i)):=by
  apply rep_hy.mpr
  rw [mh,Equiv.apply_symm_apply,rep_hy.mp h]
  rfl
private theorem mc8 (s:Hy A) (f:A→B) (g:B→C):
    mh (mh s f) g = mh s (fun i=>g (f i)):=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have hs:Rep j s a:=rep_hy.mpr h.symm
  exact payload_inj ((mr8 (mr8 hs f) g).trans (mr8 hs (fun i=>g (f i))).symm)
private theorem mi8 (s:Hy A):mh s id = s:=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have hs:Rep j s a:=rep_hy.mpr h.symm
  exact payload_inj ((mr8 hs id).trans hs.symm)
private theorem mkc8 (s:Hy A) (b:B):mh s (fun _=>b) = std b:=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  exact payload_inj ((mr8 (rep_hy.mpr h.symm) (fun _=>b)).trans (rep_std j b).symm)
private theorem pe8 (s:Hy A) (F:A→Type v) {I:Obj.{v}} (x:I)
    (e:I = mh s F) : ∃ z:Hy (Sigma F),mh z Sigma.fst = s ∧
      ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→Sigma F),
        Rep j z a ∧ Rep j x (fun i=>(a i).2):=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a:=rep_hy.mpr h.symm
  have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mr8 h₀ F
  obtain ⟨r,y,hy⟩:=h₁.exists_rep x
  let p:ShelfModel.Sample→Sigma F:=fun i=>⟨a (r i),y i⟩
  exact ⟨germ r.stage p,payload_inj ((mr8 (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
    r.stage,p,rep_germ _ _,hy⟩
private def ph (s:Hy A) (F:A→Type v) {I:Obj.{v}} (x:I)
    (e:I = mh s F):Hy (Sigma F):=
  (pe8 s F x e).choose
private theorem mp8 (s:Hy A) (F:A→Type v) {I:Obj.{v}} (x:I)
    (e:I = mh s F) (g:A→C):
    mh (ph s F x e) (fun p=>g p.1) = mh s g:=by
  rw [← mc8 _ Sigma.fst g]
  exact congrArg (fun q=>mh q g) (pe8 s F x e).choose_spec.1
private def readH (s:Hy A) (F:A→Type v) (f:∀ a,F a)
    {I:Obj.{v}} (e:I = mh s F):I:=by
  have h : ∃ x:I,∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→A),
      Rep j s a ∧ Rep j x (fun i=>f (a i)):=by
    obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
    have h₀:Rep j s a:=rep_hy.mpr h.symm
    have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mr8 h₀ F
    obtain ⟨x,hx⟩:=h₁.exists_represented (fun i=>f (a i))
    exact ⟨x,j,a,h₀,hx⟩
  exact h.choose
private def zipH (x:Hy A) (y:Hy B):Hy (A × B):=
  (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
private theorem mapH_fst (x:Hy A) (y:Hy B) (f:A→C):
    mh (zipH x y) (fun p=>f p.1) = mh x f:=by
  obtain ⟨j,a,b,h,k⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
  unfold mh zipH
  rw [Equiv.apply_symm_apply,← h,← k]
  rfl
private def valH (s:Hy A) (f:A→GermKit.D.{v}) {I:Obj.{v}}
    (e:I = mh s (fun i=>(f i).type)):I:=
  readH s (fun i=>(f i).type) (fun i=>(f i).val) e
private def tyH (s:Hy A) (F:A→Type v):Obj.{v}:=mh s F
end
end WdB112
open WdB112
noncomputable section
namespace OAI.NumberTheory
-- OAI.NumberTheory.EllipticRank.ANG.Spill.Peel
namespace EllipticRank.ANG
open Wind Set
variable {ι:Type} [Fintype ι] {z k l:Sector ι} {f:Face ι}
inductive Peel (z:Sector ι):Sector ι→ℕ→Prop
 | refl:Peel z z 0
 | step {k f n} (s:Split k f) (p:Peel z s.l n):Peel z k (n+1)
lemma Peel.le {n} (p:Peel z k n):z≤k:=by
 induction p with
 | refl=>exact le_rfl
 | step s _ ih=>exact ih.trans s.l_le
private lemma peel_aux (T:Finset (Face ι)) (h:z≤k)
   (low:∀ f∈T,z.carrier ⊆ side f)
   (finish:∀ x∈k.carrier,(∀ f∈T,x∈side f)→x∈z.carrier):
   ∃ n≤T.card,Peel z k n:=by
 classical
 induction T using Finset.induction_on generalizing k with
 | empty =>
   obtain rfl:=le_antisymm h (fun x m=>finish x m (by simp))
   exact ⟨0,Nat.zero_le _,.refl⟩
 | @insert f T ne ih =>
   rw [Finset.card_insert_of_notMem ne]
   simp only [Finset.mem_insert,forall_eq_or_imp] at low finish
   rcases slice k f with left|⟨nz,right⟩|s
   · obtain ⟨n,m,p⟩:=ih h low.2 (fun x a b=>finish x a ⟨left a,b⟩)
     exact ⟨n,by omega,p⟩
   · obtain ⟨x,m⟩:=z.solid
     exact ((side_strict nz low.1 ((Sector.dir_mem_interior_cone _).mpr m)).not_ge
       ((mem_side_neg x).mp (right (h (interior_subset m))))).elim
   · have sub:z ≤ s.l:=fun x m=>s.left.symm.subset ⟨h m,low.1 m⟩
     obtain ⟨n,m,p⟩:=ih sub low.2 (fun x a b=>finish x (s.l_le a) ⟨s.low a,b⟩)
     exact ⟨n+1,Nat.succ_le_succ m,.step s p⟩
private lemma rect_faces (c w:Slope ι):
   ∃ T:Finset (Face ι),T.card≤2 * Fintype.card ι ∧
     ∀ x,x∈rect c w ↔ ∀ f∈T,x∈side f:=by
 classical
 let l:ι→Face ι:=fun i=>(c i - w i/2) • coord none - coord (some i)
 let r:ι→Face ι:=fun i=>coord (some i) - (c i+w i/2) • coord none
 refine ⟨Finset.univ.image l ∪ Finset.univ.image r,(Finset.card_union_le ..).trans ?_,?_⟩
 · simpa [two_mul] using add_le_add (Finset.card_image_le (f:=l) (s:=Finset.univ))
     (Finset.card_image_le (f:=r) (s:=Finset.univ))
 intro x
 simp [rect_Icc,Pi.le_def,or_imp,forall_and,l,r,side]
lemma peel_path [Nonempty ι] (k l:Sector ι)
   (box : ∃ c w,z.carrier=rect c w):
   ∃ K n,k≤K∧l≤K∧Peel z K n∧0 < n∧n≤2 * Fintype.card ι:=by
 obtain ⟨c,w,e⟩:=box
 obtain ⟨T,b,m⟩:=rect_faces c w
 simp only [← e] at m
 have e:z.carrier ≠ univ:=z.compact.ne_univ
 obtain ⟨x,out⟩:=not_forall.mp (mt eq_univ_of_forall e)
 let X:=Sector.ofRect x 1 (fun _=>zero_lt_one)
 have inX:x∈X.carrier:=fun _=>by simp
 let K:=hull (hull k l) (hull z X)
 have zk:z≤K:=(hull_left z X).trans (hull_right ..)
 obtain ⟨n,p,j⟩:=peel_aux T zk (fun f mf x mx=>(m x).mp mx f mf)
   (fun x _=>(m x).mpr)
 refine ⟨K,n,(hull_left k l).trans (hull_left ..),(hull_right k l).trans (hull_left ..),j,?_,
   p.trans b⟩
 by_contra! h
 obtain rfl:=Nat.eq_zero_of_le_zero h
 have eq:z=K:=by
   generalize K=L at j ⊢
   cases j
   rfl
 rw [eq] at out
 exact out ((hull_right (hull k l) _) ((hull_right z X) inX))
lemma Split.out (s:Split k f) (h:z ≤ s.l):
   ∀ p∈z.cone,p ∉ interior s.r.cone:=by
 intro p m j
 have low:=side_cone s.low (Sector.cone_mono h m)
 have high:=side_strict (neg_ne_zero.mpr s.ne) s.high j
 exact (not_lt_of_ge low) (by simpa using high)
lemma Split.ortho (s:Split k f) (h:z ≤ s.l):
   Disjoint (interior s.r.carrier) (interior z.carrier):=
 disjoint_left.mpr fun x m j=>s.out h (Wind.dir x)
   (interior_subset ((Sector.dir_mem_interior_cone _).mpr j))
   ((Sector.dir_mem_interior_cone _).mpr m)
end EllipticRank.ANG
-- OAI.NumberTheory.EllipticRank.Low.Curtain
namespace EllipticRank.Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth
open RankCircuits.HX
open RankCircuits.Square
open Obj Cable
namespace Ask
variable {z:Plates false} {r:Scope z.toParams} (a:Ask z r)
set_option synthInstance.maxSize 2048 in
theorem fresh_menu (i):a.frosty (a.menu i):=
  ⟨a.contained (a.range i).1 (a.range i).2,a.funds.menu i⟩
def card (i:a.S):a.kit.out.C.Zone a.tinwire:=
  a.b.ice _ (a.fresh_menu i)
set_option synthInstance.maxSize 2048 in
theorem legal_card:Legal a.card:=by
  exact legal_fun fun J i h=>Plot.app
    ((a.b.legal_ice.app (legal_auto a.tinwire)).map (a.legal_menu.map h))
    (plot_proof fun j=>a.fresh_menu (i j))
set_option synthInstance.maxSize 2048 in
theorem hit_card (i):a.b.pale.Hit (a.menu i) (a.card i):=
  a.b.hit_ice _
set_option synthInstance.maxSize 2048 in
theorem observe (i x):(a.gate x).Matches
    (z.restrict (a.menu i) x) (a.kit.out.restrict (a.card i) x):=by
  let c:=a.hit_card i
  let v:=a.hit_v x
  let d:=a.hit_den
  let w:=z.restrict (a.menu i) x
  have e:=(a.pale x).has w
  apply (a.pale x).test.mpr
  refine ⟨e,?_⟩
  have eq:a.b.white (a:=a.tinwire) w.zone =
      a.b.white (a.menu i) ⊓ a.b.white (z.v x) ⊔ a.b.white z.den:=
    Film.byFrame fun j=>by
      rw [a.b.frame_white e,Film.frame_sup,Film.frame_inf,
          a.b.frame_white c.has,a.b.frame_white v.has,a.b.frame_white d.has]
      rfl
  change Screens (a.b.white (a:=a.tinwire) w.zone) _
  rw [eq]
  exact (c.screens.inf v.screens).sup d.screens
set_option synthInstance.maxSize 2048 in
theorem good (i) (h:GoodCut z a.grid (a.menu i)):
    GoodCut a.kit.out a.lineup (a.card i):=
  let e:=a.hit_card i
  a.performance.good h (a.observe i) (a.b.beat_zero (a.fresh_menu i) e h.ht)
    (fun A=>e.carries (a.engine.track A) e (h.track A))
    (fun M=>e.carries (a.lineup.strut M) e (h.strut M))
def roof:=a.b.s.spool.roof a.b.t a.tinwire
set_option synthInstance.maxSize 2048 in
theorem bounded_low:Bounded a.kit.out a.lineup a.W a.roof:=by
  have k:=a.contained a.den_le le_rfl
  have h:a.b.pale.Hit a.top a.roof:=by
    refine ⟨k,?_⟩
    have e:a.b.pale.echo (a:=a.tinwire) a.top = ⊤:=
      Film.byFrame fun _=>(a.b.frame_white k _).trans a.n_eq.symm
    rw [e]
    exact Spool.roof_screens
  refine ⟨fun _=>Spool.roof_all _,a.b.beat_zero ⟨k,a.funds.top⟩ h a.bounded.zero,
    fun A=>a.hit_den.carries (a.engine.track A) a.hit_den (a.bounded.den_track A),
    fun _=>Spool.roof_all _,fun _=>Spool.roof_all _,?_⟩
  have span:=h.span
  rw [show (a.b.pale.room a.tinwire).d = z.den from a.d_eq] at span
  rw [show a.kit.out.den = ⊥ from rfl,Zone.dim_bot,sub_zero]
  exact span.eq (a.performance.unit_mul (a.performance.tune.fix_res a.mod)) a.bounded.dimension
abbrev win:Outcome a where
  b:=a.kit
  pages:=a.pass_pages
  render:=a.performance
  discount:=a.discount_low
  grid:=a.lineup
  menu:=a.card
  legal_menu:=a.legal_card
  menu_matches:=a.observe
  good:=a.good
  top:=a.roof
  top_all:=Spool.roof_all
  bounded:=a.bounded_low
  total:=a.performance.total a.total
  strut:=a.maps_strut
  ht_MM:=a.ht_MM
end Ask
end EllipticRank.Low
-- OAI.NumberTheory.RankCircuits.Aero.Fence
namespace RankCircuits.Aero
open Transcendence.Tensor ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
lemma below_chord {f:ℝ→ℝ}
   (h:∀ s∈Set.Icc 0 1,∃ U,IsOpen U∧s∈U∧ConvexOn ℝ U f)
   {t} (ht:t∈Set.Icc 0 1):
   f t≤(1-t) * f 0+t * f 1:=by
 have cont:ContinuousOn f (Set.Icc 0 1):=by
   intro s hs
   obtain ⟨U,o,m,c⟩:=h s hs
   exact ((c.continuousOn o).continuousAt (o.mem_nhds m)).continuousWithinAt
 let g s:=f s - ((1-s) * f 0+s * f 1)
 apply sub_nonpos.mp
 change g t≤0
 by_contra! ht'
 let k s:=g s+(g t)*s*(s-1)
 have cn:ContinuousOn k (Set.Icc 0 1):=by unfold k g; fun_prop
 obtain ⟨u,hu,hm⟩:=isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ cn
 have pos:0 < k u:=lt_of_lt_of_le (by
   change 0 < k t
   rw [show k t=g t*((t-1/2)^2+3/4) by unfold k;ring]
   positivity) (hm ht)
 have iu:0 < u:=lt_of_le_of_ne hu.1 (by rintro rfl; simp [k,g] at pos)
 have ju:u < 1:=lt_of_le_of_ne hu.2 (by rintro rfl; simp [k,g] at pos)
 obtain ⟨U,o,m,c⟩:=h u hu
 obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds m) (Icc_mem_nhds iu ju))
 let d:=r/2
 have hd:0 < d:=by positivity
 have hp:=sub (show u+d∈Metric.ball u r by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; unfold d;constructor <;> linarith)
 have hq:=sub (show u-d∈Metric.ball u r by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; unfold d;constructor <;> linarith)
 have hcv:=c.2 hp.1 hq.1 (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
 simp only [smul_eq_mul,show 1/2*(u+d)+1/2*(u-d)=u by ring] at hcv
 have gd:=mul_pos ht' (sq_pos_of_pos hd)
 have gp:=hm hp.2
 have gq:=hm hq.2
 unfold k g at gp gq; unfold g at gd
 simp only [Set.mem_ofPred_eq] at gp gq
 linarith only [gp,gq,hcv,gd]
end Aero
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Aero.Rig
namespace RankCircuits.Aero
open Transcendence.Tensor ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
namespace Inner
variable (d:Inner K L) (i:d.State S)
def drag (z:Sensor K α) (x y:ℝ):ℝ:=
 z.size * (z.band.a*x+z.band.b*y)
abbrev block (z:Sensor K α) (n:ℕ):
   Device S.Site ((Fin n→α)→L) where
 X:=(Fin n→ℕ) × (Fin n→ℕ)
 loc:=pair (S.core z.plus) (S.core z.minus)
 w x:=-drag z (weight x.1/i.t) (weight x.2/i.t) - n * d.trim i z
 val x a:=brick (d.signal z ∘ a) x.1 x.2
 isScore:=by
   let p (j:Fin n→ℕ):=-drag z (weight j/i.t) 0 - n * d.trim i z
   let q (k:Fin n→ℕ):=-drag z 0 (weight k/i.t)
   convert (Layout.isScore_atom _ p).prod (Layout.isScore_atom _ q) using 1
   funext; dsimp [p,q,drag]; ring
lemma mint_block (z:Sensor K α) (n:ℕ):
   mint (d.market i) (d.block i z n)=repeatBy (Fin n) (d.lens i z):=by
 rw [lens,openSensor,scope,←mint_bonus,repeatBy_mint]
 refine mint_eq (Equiv.arrowProdEquivProdArrow ..).symm
   (fun _ _ _ h j=>⟨fun e=>congrFun (h.1 e) j,fun e=>congrFun (h.2 e) j⟩) ?_ ?_
 · intro x; ext
   simp [block,brick,cell,Finset.prod_apply,add_comm (Polynomial.C _),
     Polynomial.coeff_X_add_C_pow,mul_comm]
 · intro x
   simp [block,weight,drag,scopeDev,front,rear,Finset.sum_add_distrib,← Finset.mul_sum]
   ring
variable {z:Sensor K α} (M:Mesh)
lemma drag_mono (hz:0≤z.size) {x y x' y':ℝ} (hx:x≤x') (hy:y≤y'):
   drag z x y≤drag z x' y':=by
 have:=z.band.pos
 have:=z.band.pos'
 unfold drag
 gcongr
lemma packet_upper (hz:0≤z.size) (o:Pick n):
   packet (d.market i) d.σ M i.t z o ≤
     repeatBy (Fin n) (d.lens i z)+coin (n * |d.trim i z - ideal i.t z|):=by
 have tn:=d.tpos i
 cases o
 · rw [packet_none]
   refine add_nonneg (repeatBy_nn (d.lens_nn i hz)) ?_
   rw [← map_zero coin]
   exact coin_mono (by positivity)
 rename_i o
 rw [packet,wave,post,← mint_block,← mint_bonus,← mint_bonus]
 refine via (le_of (fun x=>(x.1.val,x.2.val))
   (fun _ _ _ h=>⟨fun e=>congrArg Subtype.val (h.1 e),
     fun e=>congrArg Subtype.val (h.2 e)⟩) (fun _=>rfl) ?_)
 intro x
 have hg:=(M.step_pos z).le
 have h:=drag_mono hz
   ((div_le_iff₀ tn).mpr (batch_le x.1 (mul_nonneg (cutP_nn hg _) tn.le)))
   ((div_le_iff₀ tn).mpr (batch_le x.2 (mul_nonneg (cutM_nn hg _) tn.le)))
 have ha:=mul_le_mul_of_nonneg_left (le_abs_self (d.trim i z - ideal i.t z)) (Nat.cast_nonneg (α:=ℝ) n)
 simp [debit_eq,drag,units,tick]
 unfold drag at h
 linear_combination h+ha
variable [Finite α] [Nonempty α]
private lemma overhead (n:ℕ) {x:Config S K α} (hx:x.Good):
   ∃ fee:d.State S→ℝ,(∀ p:d.Rep S,Tendsto fee p.f (𝓝 0)) ∧
     ∀ i,∀ u∈boxes (d.market i) d.σ M n i.t x,
       u≤repeatBy (Fin n) (d.raw i x)+coin (fee i):=by
 induction x using Config.induction_on
 case add h g =>
   obtain ⟨a,ha,fa⟩:=h (good_add.mp hx).1
   obtain ⟨b,hb,fb⟩:=g (good_add.mp hx).2
   refine ⟨fun i=>a i+b i,fun p=>by simpa using (ha p).add (hb p),fun i=>?_⟩
   rw [map_add,map_add,map_add,map_add]
   rintro _ ⟨_,hu,_,hv,rfl⟩
   exact (add_le_add (fa i _ hu) (fb i _ hv)).trans_eq (add_add_add_comm ..)
 case mask b f c s =>
   let z:Sensor K α:=⟨b,f,c,s⟩
   have hz:0≤z.size:=good_mask.mp hx
   refine ⟨fun i=>n * |d.trim i z - ideal i.t z|,
     fun p=>by simpa using (d.trim_ideal p hz).abs.const_mul (n:ℝ),fun i=>?_⟩
   rw [raw_sensor,boxes_sensor]
   rintro _ ⟨o,rfl⟩
   exact d.packet_upper i M hz o
 all_goals exact ⟨fun _=>0,fun _=>tendsto_const_nhds,by simp⟩
lemma block_spot (n:ℕ) {x:Config S K α} (hx:x.Valid):
   cost (repeatBy (Fin n) (d.raw i x))=↑(n*d.spot x i):=by
 rw [cost_repeatBy,← d.spot_coe hx,Fintype.card_fin,
   ← nsmul_eq_mul,EReal.coe_nsmul]
lemma ticket_upper [NumberField K] (m:Mean (d.Rep S)) (hn:0 < n) {x:Config S K α}
   (hx:x.Valid):
   ticket m d.σ M n x≤d.toll m x:=by
 obtain ⟨fee,hf,h⟩:=d.overhead M n hx.good
 have hp:(0:ℝ) < n:=by positivity
 apply le_of_mul_le_mul_left _ hp
 rw [← add_zero ((n:ℝ)*d.toll ..)]
 refine ((peak_quote M hn d m hx).const_mul _).le (((d.quote_spot m hx).const_mul _).add
   (quote m hf)) fun i=>?_
 obtain ⟨u,hu,e⟩:=peak_witness (d.market i) d.σ M i.t hn hx.sep
 have a:=cost_mono (h i _ hu)
 rwa [cost_coin,block_spot _ _ _ hx,e,← EReal.coe_add,EReal.coe_le_coe_iff] at a
end Inner
end Aero
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Relay.Binary
namespace RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
def HX.Obj.Flag.signal (X:V.Flag):=
 (X.scale 2 (by simpa only [one_add_one_eq_two] using G.mod_one.add G.mod_one)).shift
   (-1) G.mod_one.neg
private lemma wdAbsMod (G:Scale) {x:fixed Real} (h : |x| ≤ 1):G.Mod x:=
 Grow.of_abs_le (by rwa [abs_one])
private lemma wdSmallRes (G:Scale) {x:fixed Real}
   (f:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 x 1):
   Much 2 (G.res x) 1:=by
 have u:AlmostEq 2 x (G.res x).val:=
   fun t=>Scale.res_approx (G:=G) (Grow.weaken (Much.grow f)) t.weaken
 have v:AlmostEq 2 x 0:=by rw [AlmostEq,sub_zero]; exact f
 have e:=u.symm.trans v
 rw [AlmostEq,sub_zero] at e
 exact e
private lemma wdDist {X Y:V.Flag} {z:G.R} {x:fixed Real}
   (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z (X.nd Y ^ 2) (G.res x))
   (f:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 x 1):Ink.Blur X Y:=by
 have t:AlmostEq 2 (X.nd Y ^ 2) (G.res x):=fun k=>h k.weaken
 have v:AlmostEq 2 (G.res x) 0:=by rw [AlmostEq,sub_zero]; exact wdSmallRes G f
 have q:=t.trans v
 rw [AlmostEq,sub_zero] at q
 intro e
 exact q (by simpa only [one_pow] using e.pow 2)
private lemma wdRamp {X:V.Flag} {a:fixed Real} (b:X.box (1/2))
   (p:0 ≤ a) (m:G.Mod a) (f:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 a 1):
   Ink.Blur (X.scale a m) 0:=by
 rw [Ink.Blur,Flag.nd_zero]
 have c:(X.scale a m).box a:=
   (b.scale a m).mono (by rw [max_eq_left p]; linarith)
 apply Grow.trans_much _ (wdSmallRes G f)
 exact Grow.of_abs_le (by rw [abs_of_nonneg (X.scale a m).nnorm_nonneg]
                          exact (c.nnorm m p).trans (le_abs_self _))
namespace Pas
variable {S:NSA.Obj.{0}} [HIdx S] [Testable S]
omit [Testable S] in
lemma Board.Striped.shift {b:Board S V} {f:Paint S} {X}
   (x:b.Striped f X) (r m):
   b.Striped (f + iconst S r) (X.shift r m):=by
 intro t
 rw [Flag.cut_shift,x]
 congr 2
 apply arr_ext
 intro i
 have c (u:Hy Bool):u=std false ∨ u=std true:=by
   obtain ⟨j,a,h⟩:=exists_rep_hy u
   apply (Transfer.tr_or _ _ _ _ (h.eq_iff (rep_std j false)) (h.eq_iff (rep_std j true))).mpr
   exact Filter.Eventually.of_forall fun k=>by cases a k <;> simp
 have e (u v:Hy Bool) (k:u=std true ↔ v=std true):u=v:=by
   by_cases q:u=std true
   · exact q.trans (k.mp q).symm
   exact ((c u).resolve_right q).trans ((c v).resolve_right (mt k.mpr q)).symm
 apply e
 rw [patch_eq,patch_eq,Arr.add_apply,iconst_apply,sub_le_iff_le_add]
variable [Nonempty S]
private lemma d_const_sq_res (v:V.unitView.mass = 1)
   (x y:(fixed Real)) (u:G.Mod x) (w:G.Mod y):
   ((V.unitView.const (G.res x)).d (V.unitView.const (G.res y)))^2 =
     G.res ((x-y)^2):=by
 rw [Scale.res_pow (u.sub w),Scale.res_sub u w]
 conv_rhs=>rw [← mul_one (_^2),← v]
 let j:=Arena.Pt.joint (0:V.unitView.Pt) 0
 apply j.stat_eq (j.stat_d (j.rep_const _) (j.rep_const _)) (j.stat_mul _ j.stat_mass)
 apply j.of_all; intro x y; ring
private lemma leg112 (f g:Paint S):Legal (fun i=>(f i-g i)^2):=
 legal_fun fun _ _ h=>Lift.plot_map (fun x:ℝ=>x^2) (Lift.plot_map₂
  (fun x y:ℝ=>x-y) ((legal_ieval_const f).map h) ((legal_ieval_const g).map h))
set_option maxHeartbeats 560000 in
private lemma drift112 (v:V.unitView.mass=1) {f g:Paint S}
 (hf:∀ i,|f i|≤1) (hg:∀ i,|g i|≤1):
 rexpect (HDist.unif S) (fun i=>((V.unitView.const (G.res (f i))).d (V.unitView.const (G.res (g i))))^2)=
 G.res (hexpect (HDist.unif S) (fun i=>(f i-g i)^2)):=by
 have e i:=d_const_sq_res v (f i) (g i) (wdAbsMod G (hf i)) (wdAbsMod G (hg i))
 have t:=reval_res (G:=G) (HDist.measure (HDist.unif S)) (g:=fun i=>(f i - g i)^2)
   (leg112 f g)
   (fun i=>((wdAbsMod G (hf i)).sub (wdAbsMod G (hg i))).pow 2)
 unfold rexpect hexpect
 rw [← t]
 exact congrArg (reval (HDist.measure (HDist.unif S))) (funext e)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 450000 in
set_option maxRecDepth 4096 in
lemma Stacks.faint {b:Board S V} {z:G.R} (st:Stacks z b)
   (v:V.unitView.mass = 1)
   {f g:Paint S} {X Y} (x:b.Striped f X) (y:b.Striped g Y)
   (pf:Printable G f) (pg:Printable G g)
   (hf:∀ i,|f i| ≤ 1) (hg:∀ i,|g i| ≤ 1)
   (l:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (hexpect (HDist.unif S) (fun i=>(f i - g i)^2)) (1)):
   Ink.Blur X Y:=by
 rw [x.eq (st.covers.stripe pf),y.eq (st.covers.stripe pg)]
 have h:=(st.parcel_stripe pf hf G.mod_one (by rw [Scale.res_one]; exact Grow.refl 1)).d_sq
   (st.parcel_stripe pg hg G.mod_one (by rw [Scale.res_one]; exact Grow.refl 1))
 refine wdDist (X:=b.stripe f) (Y:=b.stripe g) (z:=z) ?_ l
 rw [←drift112 v hf hg]
 exact h
end Pas
namespace Prism
def first (S:NSA.Obj.{0}) (i:Bool):Orders S:=
 (readH (S) (fun S=>S→Route) (fun S=>fun _=>⟨i,fun _=>false⟩) (by
   obtain ⟨j,a,h⟩:=exists_rep_hy S
   exact (rep_arr h (rep_std j Route)).unique (mr8 h (fun T=>T→Route))))
private lemma first112 (S) (i):first S i = iconst S (std (⟨i,fun _=>false⟩:Route)):=by
 have h:∃ x:Orders S,∃ j,∃ a:ShelfModel.Sample→Type,
     Rep j S a ∧ Rep j x (fun k (_:a k)=>(⟨i,fun _=>false⟩:Route)):=by
   obtain ⟨j,a,w⟩:=exists_rep_hy S
   exact ⟨_,j,a,w,rep_iconst w (rep_std _ Route) (rep_std _ _)⟩
 obtain ⟨j,a,w,d⟩:=h.choose_spec
 exact d.unique (rep_iconst w (rep_std _ Route) (rep_std _ _))
lemma first_false (S):first S false = natural S:=first112 S false
open NSA.Pin21
private theorem readW112.{u,v} {A:Type u} {s:Hy A} (F:A→Type v) (f:∀ a,F a)
    {I:Obj.{v}} (e:I=mh s F)
    {j:ShelfModel.Stage} {a:ShelfModel.Sample→A} (h:Rep j s a):
    Rep j (readH s F f e) (fun i=>f (a i)):=by
  have d:∃ k,∃ b:ShelfModel.Sample→A,Rep k s b ∧
      Rep k (readH s F f e) (fun i=>f (b i)):=by
    have hex:∃ x:I,∃ k,∃ b:ShelfModel.Sample→A,Rep k s b ∧
        Rep k x (fun i=>f (b i)):=by
      have hi:Rep j I (fun i=>F (a i)):=e.symm ▸ mr8 h F
      obtain ⟨x,hx⟩:=hi.exists_represented (fun i=>f (a i))
      exact ⟨x,j,a,h,hx⟩
    exact hex.choose_spec
  obtain ⟨k,b,hb,hf⟩:=d
  refine Eq.trans hf ?_
  change GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g k b) =
    GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g j a)
  rw [← rep_hy.mp hb,← rep_hy.mp h]

open NSA.Transfer.Prog in
set_option maxHeartbeats 1440000 in
private theorem wink112 {S:NSA.Obj.{0}} (p:Bit S) (i:Bool) (r:fixed ℝ):
 p.wink i r=(im (ad (ad (ad start S) p) r) (Paint S)).pick
  (by rintro ⟨⟨⟨_,T⟩,q⟩,s⟩;exact fun x=>if q.get x=i then s else 0):=by
 rfl
namespace Rotor
variable {S:NSA.Obj.{0}} {m:(fixed Nat)} (D:Rotor S m)
set_option maxHeartbeats 950000 in
lemma first_free (i):hpFree D.strip (first _ i):=by
 rw [first112]
 refine (Pin21.ask (ad (ad (ad start S) (Pages m)) D.strip) _).use ?_
 rintro ⟨⟨⟨_,S⟩,A⟩,x⟩
 intro s j;rfl
set_option maxHeartbeats 1400000 in
lemma sign_first (i):
   icomp (halfBit m) (D.pos (first _ i)) =
     (2:(fixed Real)) • D.plug.wink i 1 + iconst _ (-1):=by
 apply arr_ext; intro s
 rw [icomp_apply,D.half_pos,first112,Arr.add_apply,Arr.smul_apply,iconst_apply,wink112]
 split <;> rename_i h <;> revert h <;> refine (Pin21.ask (ad (ad (ad start S) D.bit) s) _).use ?_
 all_goals
  rintro ⟨⟨⟨_,S⟩,p⟩,s⟩ h
  dsimp at h ⊢
  simp [h] <;> norm_num
lemma half_abs (m) (i) : |halfBit m i| ≤ 1:=by
 refine (Pin21.ask (ad (ad start m) i) _).use ?_
 rintro ⟨⟨_,m⟩,i⟩
 dsimp;split <;> simp
set_option maxHeartbeats 1000000 in
lemma half_print (m):Printable G (halfBit m):=by
 refine ⟨le_trans ?_ G.two_le,fun i=>(half_abs m i).trans (one_le_two.trans G.two_le)⟩
 refine (Pin21.ask (ad (ad start m) (HIdx.idxFin (I:=Rows m))) _).use ?_
 rintro ⟨⟨_,m⟩,fi⟩
 letI:=fi
 norm_cast
 apply le_trans _ ((Finset.card_insert_le (1:ℝ) {-1}).trans (by simp))
 apply Finset.card_le_card
 intro x hx
 obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hx
 change (if s.val < m then (1:ℝ) else -1)∈({1,-1}:Finset ℝ)
 split <;> simp
variable [HIdx S] [Testable S] [Nonempty S] {D}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1450000 in
lemma Valid.faint {t} (h:D.Valid t) {b:Board S V} {z:G.R} (st:Stacks z b)
   (v:V.unitView.mass = 1)
   (large:QS 400000 < G) (thin:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (D.θ) (1)) (i):
   Ink.Blur (b.stripe (D.paint (first _ i))) (b.band D.plug i).flag.signal:=by
 obtain ⟨p,hp⟩:=D.seated _ (D.first_free i)
 have:=hp_nonempty p
 have:=hose p
 have c:=h.paint_printable large (first _ i)
 apply (st.focus p).faint v (f:=D.brush) (g:=halfBit m)
 · apply (Board.striped_focus ..).mpr
   rw [hp]
   exact st.covers.stripe c
 · apply (Board.striped_focus ..).mpr
   rw [hp,D.sign_first]
   exact ((st.covers.band_striped D.plug i).shrink (by norm_num) _).shift _ _
 · apply c.mono
   unfold paint
   rw [← hp]
   obtain ⟨s⟩:=‹Nonempty S›
   have sub {T:NSA.Obj.{0}} (w:HP S T) (j:T):hpGet w (hpPut w s j)=j:=by
     refine (Pin21.ask (ad (ad (ad (ad (ad start S) T) w) s) j) _).use ?_
     rintro ⟨⟨⟨⟨⟨_,S⟩,T⟩,w⟩,s⟩,j⟩
     exact w.get_put s j
   intro j
   exact ⟨hpPut p s j,by rw [icomp_apply,sub]⟩
 · exact half_print _
 · exact D.brush_abs
 · exact half_abs _
 · have l:0 ≤ hexpect (HDist.unif (Rows m)) (fun i=>(D.brush i - halfBit m i)^2):=by
     refine (heval_zero _).symm.trans_le (heval_mono _ (legal_fun fun _ _ _=>legal_auto _ _) (legal_fun fun _ _ e=>
       Lift.plot_map (fun x:ℝ=>x^2) (Lift.plot_map₂ (fun x y:ℝ=>x-y)
         ((legal_ieval_const D.brush).map e) ((legal_ieval_const (halfBit m)).map e))) fun i=>sq_nonneg _)
   have u:=Q_large 400000
   have d:Growth.Much 2 (1/Q 400000) 1:=by
     intro k
     apply u.2
     simpa only [one_mul,div_mul_cancel₀ _ u.1.ne'] using Grow.mul k (Grow.refl (Q 400000))
   apply Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg l).trans_le (h.brush_gap.trans (le_abs_self _))))
   rw [mul_comm]
   exact Much.mul_bounded (Much.add thin d) ⟨3,by norm_num⟩
omit [HIdx S] [Testable S] [Nonempty S] in
set_option maxHeartbeats 4080000 in
set_option maxRecDepth 4096 in
lemma wink_order (i) {r} (hr:0 ≤ r):
   D.ordered (first _ (!i)) (D.plug.wink i r):=by
 rw [first112,wink112]
 revert hr
 refine (Pin21.ask (ad (ad (ad (ad start S) m) D) r) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,m⟩,D⟩,r⟩ hr s t _ h
 unfold Rail.pos at h
 rw [Rail.get_eq _ s,Rail.get_eq _ t,Fin.le_def] at h
 dsimp at h ⊢
 split
 · split
   · exact le_rfl
   rename_i g k
   simp [Route.pos_apply,g,Bool.eq_not_of_ne k] at h
   omega
 · split <;> first | exact hr | exact le_rfl
end Rotor
end Prism
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Spar.Canvas
namespace RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
section
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X Y:V.Flag}
private theorem two112 (g:G.R):Grow g 2 1:=by
 rw [← one_add_one_eq_two]
 exact Grow.add_of_abs_le le_rfl
lemma mist_iff:Mist 2 X Y↔Blur X Y:=Iff.rfl
lemma ramp_blur {A:NSA.Obj.{0}} [HIdx A] [Testable A] [Nonempty A] {b:Board A V}
  {u v:A→V.Flag} (f:Ramp b X u) (g:Ramp b Y v)
  (h:∀ i,Blur (u i) (v i)):Blur X Y:=
 mist_iff.mp (f.mist g (two112 _) fun i=>mist_iff.mpr (h i))
end
variable [PlaceAPI] {z:Archive}
 {s:Slot} {F:Cab z} {q:HParam} {k l:Steps z} {x y w:Paint z.Spect}
namespace Shot
variable {p:HPrime}
lemma focus_puff (j:Shot z s p) (b:Breeze F s x) (X):
  lens z s p (puff F s x • X) =
   j.deck.swing F.torch F.air.home x • lens z s p X:=
 b.caravan.engrave j.land _ X
lemma focus_gun (j:Shot z s p) (b:Rig F s l) (X):
  lens z s p (F.torch.gun s l • X) =
   j.deck.gun F.torch l • lens z s p X:=
 (Caravan.gun F.torch b.load).engrave j.land _ X
def Open (F:Cab z) (q:HParam) (s:Slot) (p:HPrime):=
 ∀ (x:(fixed Real)) (l:(fixed Int)),OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (hsqrt s.a)→(p.nat:(fixed Int)) ∣ l →
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((l/shearBase-x)) (hsqrt s.a) →
  Blur (lens z s p (F.move s x q))
   (lens z s p (F.torch.gun s (iconst _ l) • F.lamp s q))
lemma flap (j:Shot z s p) (o:Open F q s p) (n:NS q) (b:Breeze F s x) (a:Rig F s l)
  (d:∀ i,(p.nat:(fixed Int)) ∣ l i) (t:∀ i,OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((l i/shearBase - x i)) (hsqrt s.a)):
  Blur (j.deck.swing F.torch F.air.home x • (lens z s p (F.lamp s q))) (j.deck.gun F.torch l • (lens z s p (F.lamp s q))):=by
 inhabit z.Spect.El
 have u:Linen j.deck.helm (lens z s p (F.lamp s q)):=(j.hold.skid F n).toLinen
 have v:=u.ramp_port (margin F.air.home default)
 have g:=(j.deck.trio F.torch).gun
 apply ramp_blur (v.smul (g.route_glide b.ready (margin_orth ..))) (v.smul (g.route_port a.load _))
 intro i
 rw [b.free.margin_at i,a.free.margin_at i]
 let c:=Margin.val i
 rw [← j.focus_gun (Rig.const F a.good (a.small c)),
   ← j.focus_puff (Breeze.const F b.good (b.small c))]
 exact o _ _ (b.small c) (d c) (t c)
lemma rigged (j:Shot z s p) (o:Open F q s p)
  (n:NS q) (a:Rig F s k) (b:Breeze F s x)
  (h:Agree s k x w) (f:hpFree F.air.home w):
  Blur (lens z s p (tack F s q k x))
   (j.grip F.torch k (spool k w p) • (lens z s p (F.lamp s q))):=by
 have r:=h.rig j a b f
 have e:=j.flap o n b r (fun i=>by rw [Arr.sub_apply]; exact (spool_bound k w p i).1)
  (fun i=>by rw [Arr.sub_apply,hintCast_sub]; exact h.turn j i)
 have m:lens z s p (tack F s q k x) =
   j.deck.mast F.torch k • lens z s p (puff F s x • F.lamp s q):=
  (Caravan.mast F.torch a.load).engrave j.land _ _
 rw [m,j.focus_puff b]
 apply (e.act _).trans
 rw [grip,mul_smul]
 have skid:Skid _ j.deck.helm (j.deck.gun F.torch) (lens z s p (F.lamp s q)):=j.hold.skid F n
 have h:=skid.slip a.load r.load
 rw [add_sub_cancel] at h
 have u:=(j.deck.trio F.torch).gun_eq a.load
 rw [u,mul_smul,mul_smul] at h
 replace h:=(mist_iff.mp (h.mono (two112 _))).act ((j.deck.yaw F.torch k)⁻¹)
 rw [inv_smul_smul] at h
 exact h
end Shot
private lemma mul112 {a p x n d:Hy ℝ} (ha:0<a) (hp:0<p) (hn:0<n)
 (hd:1≤d) (h:x/n≤2*(a/p/d)):p*x≤2*a*n:=by
 have u:=mul_le_mul_of_nonneg_left (div_le_self (div_pos ha hp).le hd) zero_le_two
 have v:=mul_le_mul_of_nonneg_left (((div_le_iff₀ hn).mp h).trans
  (mul_le_mul_of_nonneg_right u hn.le)) hp.le
 rwa [← mul_assoc p,mul_left_comm p,mul_div_cancel₀ _ hp.ne'] at v
set_option maxHeartbeats 950000 in
lemma tack_cargo {m} {D:Rotor z.Spect m}
  (port:F.PortEnd)
  (r:Ready s)
  (n:NS q) (a:Rig F s D.k) (b:Breeze F s x)
  (h:Agree s D.k x w) (f:hpFree F.air.home w)
  (zipped:Floats z s (tack F s q D.k x)) (o):
  Cargo F.torch s D o (spool D.k w) (tack F s q D.k x):=by
 obtain ⟨S,pool,g⟩:=port s r.good r.2.1 q n
 apply Cargo.lamp q n F zipped pool
 refine fun (p:HPrime) m j=>?_
 have a':pencilWidth=(z.main.n:Hy ℝ):=by rw [z.main_n,pencilWidthN_cast]
 have n0:0<(z.main.n:Hy ℝ):=by rw [← a'];exact Q_pos _
 have big:1≤packetLog:=by
  have e:=(logQ_large 10000003).2.1.abs_lt
  rw [abs_one,abs_of_pos (logQ_large _).1] at e
  exact e.le
 have root (x:Hy ℝ) (h:1≤x):1≤hsqrt x:=by
  have e:=trop_hsqrt x
  nlinarith only [e.1,e.2.trans (max_eq_left (zero_le_one.trans h)),h]
 have d:=root _ (root _ big)
 have t:=div_pos s.a_pos p.num_pos
 have l:=((le_div_iff₀ n0).mp j.rounds.1)
 have nn:0≤(depth z s p:Hy ℝ):=
  (mul_nonneg (div_nonneg t.le (zero_le_one.trans d)) n0.le).trans l
 have e:=mul112 s.a_pos p.num_pos n0 d j.rounds.2
 have v:(QS 2000000).Mod (2*s.a):=by
  refine Scale.Mod.mul ?_ (r.1.1.1.mono (QS_strictMono.monotone (by decide:200000≤2000000)))
  rw [← one_add_one_eq_two]
  exact Scale.Mod.add (Scale.mod_one _) (Scale.mod_one _)
 have u:Shot.Open F q s p:=by
  refine g p m _ ?_ j.hold.2.2.2
  rw [a']
  refine Grow.trans (Grow.of_abs_le ((abs_of_nonneg (mul_nonneg p.num_pos.le nn)).le.trans
   (e.trans (le_abs_self _)))) ?_
  simpa only [one_mul] using Grow.mul (Grow.change v (QS_cmp 2000000).1)
   (Grow.refl (z.main.n:Hy ℝ))
 exact j.rigged u n a b h f
end Ink
end RankCircuits
-- OAI.NumberTheory.EllipticRank.Low.Final
namespace EllipticRank.Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth
open RankCircuits.HX
open Obj Cable
namespace Booth
variable (b:Booth) {a c:b.W}
theorem warm:b.H.Wealth:=inferInstance
variable {I:NSA.Obj.{3}} {A:I→b.W} {u:∀ i,b.C.Zone (A i)}
theorem penalty_ht' (h:Petit A) (k:Richly u):
  Penalty (fun i=>b.ht (u i)):=by
 obtain ⟨_,g,A',hA,rfl⟩:=h.factor
 exact b.penalty_ht _ _ (rich_zone_iff.mp k).2 (isInternal_arr g) hA
theorem rich_red' {p:I→b.P} (h:Petit A) (k:Richly u) (hp:Petit p):
  Richly (fun i=>b.red (p i) (u i)):=by
 refine rich_zone_iff.mpr ⟨h,?_⟩
 have:∃ P:Probe,∃ g:(NSA.Arr (I) (P)),∃ A':P→b.W,∃ p':P→b.P,
   Legal A'∧Legal p'∧(A=fun i=>A' (g i))∧p=fun i=>p' (g i):=
  let ⟨_,f,g,e⟩:=(h.small.and hp.small).factor
  ⟨_,g,_,_,(h.pull f (isInternal_arr f)).legal,(hp.pull f (isInternal_arr f)).legal,
   funext fun i=>(eq_of_heq (e i).1).symm,funext fun i=>(eq_of_heq (e i).2).symm⟩
 obtain ⟨_,g,_,_,hA,lp,rfl,rfl⟩:=this
 exact b.rich_red _ _ _ (isInternal_arr g) hA lp (rich_zone_iff.mp k).2
end Booth
open RankCircuits.Square
theorem solve {z:Plates false} {r:Scope z.toParams} (a:Ask z r):
  ∃ o:Outcome a,o.b.out.Solvent:=
 ⟨a.win,{
  stock:=inferInstanceAs a.b.C.FullStock
  warm:=a.b.warm
  height:=a.b.penalty_ht'
  red₂:=a.b.rich_red'
 }⟩
end EllipticRank.Low
-- OAI.NumberTheory.RankCircuits.Aero.Gate
namespace RankCircuits.Aero
open Transcendence.Tensor ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
namespace Inner
variable (d:Inner K L) (i:d.State S) (M:Mesh) {z:Sensor K α}
abbrev Gate (n:ℕ):=Option (Fin n)
abbrev Bin (n:ℕ):=Gate n × Gate n
def gate (n:ℕ) (m x:ℝ):Gate n:=
 if h : ⌊x/m⌋₊ < n then some ⟨_,h⟩ else none
lemma sound {m x:ℝ} (hm:0 < m) (hx:0≤x) {j:Fin n}
   (e:gate n m x=some j):cut m j≤x+m∧x≤cut m j:=by
 unfold gate at e
 split at e <;> cases e
 unfold cut
 have lo:=(le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg hx hm.le))
 have hi:=(div_le_iff₀ hm).mp (Nat.lt_floor_add_one (x/m)).le
 dsimp
 constructor <;> linarith
lemma overflow {m x:ℝ} (hm:0 < m) (hx:0≤x)
   (e:gate n m x=none):m * n≤x:=by
 unfold gate at e
 split at e
 · cases e
 rename_i h
 rw [mul_comm,← le_div_iff₀ hm]
 exact (Nat.cast_le.mpr (not_lt.mp h)).trans (Nat.floor_le (div_nonneg hx hm.le))
def gateLane (z:Sensor K α) (u:Fin n→ℕ):=
 gate n (M.step z) (weight u / i.t)
def accept (z:Sensor K α) (b:Bin n) (x:(d.block i z n).X):Prop:=
 (d.gateLane i M z x.1,d.gateLane i M z x.2)=b
def piece (z:Sensor K α) (b:Bin n) (x:(d.block i z n).X):=
 if d.accept i M z b x then (d.block i z n).val x else 0
lemma piece_sum (z:Sensor K α) (x:(d.block i z n).X):
   (d.block i z n).val x=∑ b,d.piece i M z b x:=by
 classical
 symm
 let key:=(d.gateLane i M z x.1,d.gateLane i M z x.2)
 rw [Finset.sum_eq_single_of_mem key (Finset.mem_univ _)]
 · exact ite_eq_left rfl
 · intro b _ hb
   exact ite_eq_right (Ne.symm hb)
abbrev patch (z:Sensor K α) (b:Bin n):=
 mint (d.market i) (replace (d.block i z n) (d.piece i M z b))
lemma patch_le {b:Bin n} {E:Device S.Site ((Fin n→α)→L)}
   (f:(d.block i z n).X→E.X)
   (hl:(d.block i z n).loc.Local E.loc f)
   (h:∀ x,d.accept i M z b x →
      (d.block i z n).val x=E.val (f x) ∧
      (d.block i z n).w x≤E.w (f x)):
   d.patch i M z b ≤ mint _ E:=by
 refine via (le_mul f (fun x=>if d.accept i M z b x then 1 else 0) hl ?_ ?_ ?_)
 · rcases b with ⟨j,k⟩
   simp only [accept,Prod.mk.injEq]
   simp_rw [show ∀ (p q:Prop) [Decidable p] [Decidable q] [Decidable (p∧q)],
     (if p∧q then (1:L) else 0)=(if p then 1 else 0) * (if q then 1 else 0) by
       intros p q _ _ _
       by_cases hp:p <;> simp [hp]]
   exact Layout.Pure.mul (Layout.At.pure (fun _ _ e=>by rw [e.1 rfl]))
     (Layout.At.pure (fun _ _ e=>by rw [e.2 rfl]))
 · intro x
   split
   · rename_i a; simpa [piece,a] using (h x a).1
   · rename_i a; simp [piece,a]
 · intro x
   split
   · rename_i a; simpa using (h x a).2
   · simp
def clip (m:ℝ) (u:Fin n→ℕ):Batch n m:=
 if h:weight u ≤ max 0 m then ⟨u,h⟩ else 0
lemma clip_ok {m:ℝ} (u:Fin n→ℕ) (h:weight u ≤ m):
   (clip m u).val=u:=by simp [clip,h.trans (le_max_right 0 _)]
def gapDrag (M:Mesh) (z:Sensor K α):=
 drag z (M.step z) (M.step z)
lemma patch_good (hz:0≤z.size) (j k:Fin n):
   d.patch i M z (some j,some k) ≤
     packet _ d.σ M i.t z (some (j,k)) +
     coin (n * (ideal i.t z - d.trim i z)+gapDrag M z):=by
 rw [packet,wave,post,← mint_bonus,← mint_bonus]
 refine d.patch_le i M (fun x=>(clip _ x.1,clip _ x.2))
   (fun _ _ _ h=>⟨fun e=>congrArg (clip _) (h.1 e),fun e=>congrArg (clip _) (h.2 e)⟩) ?_
 intro x a
 have ht:=d.tpos i
 obtain ⟨p,q⟩:=Prod.mk.inj a
 obtain ⟨j1,j2⟩:=sound (M.step_pos z) (div_nonneg (weight_nn _) ht.le) p
 obtain ⟨k1,k2⟩:=sound (M.step_pos z) (div_nonneg (weight_nn _) ht.le) q
 constructor
 · simp [cutP,cutM,clip_ok _ ((div_le_iff₀ ht).mp j2),clip_ok _ ((div_le_iff₀ ht).mp k2)]
   rfl
 · have h:=drag_mono hz j1 k1
   simp [debit_eq,tick,units,cutP,cutM,gapDrag]
   unfold drag at *
   linear_combination h
def half (z:Sensor K α):Sensor K α:={z with band:=
 ⟨z.band.a/2,z.band.b/2,half_pos z.band.pos,by linarith [z.band.lt]⟩}
def shadow (M:Mesh) (z:Sensor K α):=
 M.step z * z.band.a * z.size / 2
lemma drag_tail (hz:0≤z.size) {x y:ℝ} (hx:0≤x) (hy:0≤y)
   (h:M.step z * n≤x∨M.step z * n≤y):
   drag (half z) x y+n * shadow M z≤drag z x y:=by
 have g:M.step z * n≤x+y:=by rcases h with h|h <;> linarith
 have ha:=mul_nonneg z.band.pos.le hz
 have hb:=mul_nonneg hy hz
 dsimp [drag,half,shadow]
 linear_combination (z.band.a*z.size/2) * g+(y*z.size/2) * z.band.lt.le
variable [Finite α] [Nonempty α]
def surplus (z:Sensor K α):=
 shadow M z - (d.trim i (half z) - d.trim i z+d.spill i z)
lemma patch_bad (hz:0≤z.size) (b:Bin n)
   (h:b.1=none∨b.2=none):
   d.patch i M z b ≤
     mint _ (d.block i z n)+coin (-(n * d.surplus i M z)):=by
 let c:ℝ:=-(n * d.surplus i M z) - n * d.spill i z
 calc
   _ ≤ mint _ (d.block i (half z) n)+coin c:=?_
   _≤_:=?_
 · rw [← mint_bonus]
   refine d.patch_le i M id (fun _ _ _=>id) ?_
   intro x a
   refine ⟨rfl,?_⟩
   unfold accept at a
   rw [← a] at h
   have hx:=div_nonneg (weight_nn x.1) (d.tpos i).le
   have hy:=div_nonneg (weight_nn x.2) (d.tpos i).le
   have g:=drag_tail M hz hx hy
     (h.imp (overflow (M.step_pos z) hx) (overflow (M.step_pos z) hy))
   simp [c,surplus]
   linear_combination g
 · have h0:0≤(half z).size:=hz
   have g:=(d.lens_le i h0).trans (d.decode_lens i (z:=z) hz)
   rw [mint_block,mint_block]
   refine (add_le_add (repeatBy_le g) le_rfl).trans_eq ?_
   rw [map_add,repeatBy_coin,Fintype.card_fin,add_assoc,← map_add]
   rw [show (n:ℝ) * d.spill i z+c=-((n:ℝ) * d.surplus i M z) from add_sub_cancel ..]
lemma pair_supp {R X Y:Type} {p q:R} {s:Finset R} (hp:p∈s) (hq:q∈s):
   (pair (X:=X) (Y:=Y) p q).supp ⊆ s:=
 (Layout.supp_prod ..).trans (Set.union_subset
   ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hp))
   ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hq)))
lemma lens_hunt (hz:0≤z.size) {s:Finset S.Site}
   (hp:S.core z.plus∈s) (hq:S.core z.minus∈s) {c r:ℝ}
   (hr:i.price.width s * Real.log (Fintype.card (Bin n)) < r)
   (hgood:n * (ideal i.t z - d.trim i z)+gapDrag M z≤c-r)
   (hbad:r≤n * d.surplus i M z):
   Hunt s (repeatBy (Fin n) (d.lens i z))
     (Set.range (packet (d.market i) d.σ M i.t z)) c:=by
 rw [← mint_block]
 refine hunt_fragments (d.price i) ⟨_,hp⟩ (d.block i z n) (pair_supp hp hq)
   (d.piece i M z) (d.piece_sum i M z) hr _ ?_
 intro b
 by_cases h:b.1=none∨b.2=none
 · exact .inr ((d.patch_bad i M hz b h).trans (add_le_add le_rfl (coin_mono (neg_le_neg hbad))))
 rcases b with ⟨_|j,_|k⟩
 · simp at h
 · simp at h
 · simp at h
 left
 refine ⟨_,⟨some (j,k),rfl⟩,?_,(d.patch_good i M hz j k).trans
   (add_le_add le_rfl (coin_mono hgood)),?_⟩
 · exact Here.add ⟨_,rfl,pair_supp hp hq⟩ (here_coin _)
 · change ∃ fee,_ ≤ mint (d.market i) _+_
   rw [mint_block]
   exact ⟨_,d.packet_upper i M hz _⟩
end Inner
end Aero
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Aero.Sky
namespace RankCircuits.Aero
open Transcendence.Tensor ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
open Geo PF
variable [Finite α] [Nonempty α]
 {v:AbsoluteValue L ℝ} {na:Bool} {k:ℝ} (σ:K →+* L)
namespace Truss
variable {T:Truss K α} (m:Mesh)
lemma Script.cover (s:Script T n) (p:T.Pos S) (hp:T.Separates)
   (i:State S v na k) (b:ℝ):
   cost (s.act (plain i.price) σ p)≤b ↔
     i.price.val (s.layout.map (seat p)) (σ ∘ s.tensor)≤↑(s.rent p+b):=by
 have h:σ ∘ s.tensor ≠ 0:=fun e =>
   s.tensor_ne hp (funext (fun x=>σ.injective (by simpa using congrFun e x)))
 rw [cost_act s hp,EReal.coe_le_coe_iff,i.price.val_eq_real _ h,WithBot.coe_le_coe,
   sub_le_iff_le_add',plain]
lemma envelope (hn:0 < n) (p:T.Pos S) (hp:T.Separates)
   (i:State S v na k) (b:ℝ):
   n * play σ m n (showAt p) i≤b ↔
     ∀ o,let s:=(Election.mk (T:=T) (n:=n) m o).script i.t
       i.price.val (s.layout.map (seat p)) (σ ∘ s.tensor)≤↑(s.rent p+b):=by
 have hs:=(sep_iff p).mpr hp
 constructor
 · intro h o
   exact (Script.cover σ _ _ hp _ _).mp
     ((le_peak hn hs ((Election.mk m o).script _ |>.act_mem ..)).trans (EReal.coe_le_coe h))
 intro h
 obtain ⟨u,hu,e⟩:=peak_witness (plain i.price) σ m i.t hn hs
 rw [acts] at hu
 obtain ⟨o,rfl⟩:=hu
 exact EReal.coe_le_coe_iff.mp (e.ge.trans ((Script.cover σ _ _ hp _ _).mpr (h o)))
namespace Rail
variable (g:T.Rail S)
lemma local_bound (hr:g.r∈Set.Ioo 0 1) (hs:T.Separates) (p:Rep S v na k)
   (hn:0 < n) (f:Grid T.Leg→ℝ)
   (hf:∀ z,∀ᶠ i in p.f,n * play σ m n (showAt (g.pos z)) i≤f z)
   (b:ℝ) (hb:(1-g.r) * f (fun _=>.L)+g.r * f (fun _=>.R) < b):
   ∀ᶠ i in p.f,n * play σ m n (showAt (g.pos (fun _=>.M))) i≤b:=by
 simp only [envelope σ m hn _ hs,eventually_all]
 intro o
 let e:Election T n:=⟨m,o⟩
 obtain ⟨A,hA⟩:=g.site_cap p
 obtain ⟨B,hB⟩:=g.pitch_cap e
 let C:=max 0 (max A B)
 have ac:A≤C:=le_max_of_le_right (le_max_left ..)
 have bc:B≤C:=le_max_of_le_right (le_max_right ..)
 obtain ⟨η,hη,slope⟩:=landscape (length:=g.length) hr (fun _=>abs_nonneg _)
   hb (show 0≤C from le_max_left ..)
 filter_upwards [eventually_all.mpr hf,hA,g.near e p hη] with i hi hia hin
 rw [← placement]
 refine slope i.price _ 0 (hia.1.trans ac) (fun d u=>(hia.2 d u).trans ac)
   _ hin _ (g.drift e i.t) _ _ (fun d =>
     (hB i.t (by exact_mod_cast i.pos) d).trans (add_le_add bc le_rfl)) ?_
 intro z
 rw [placement]
 exact (envelope σ m hn _ hs _ _).mp (hi z) o
private lemma pass {J:Type} (l r x:J)
   {μ:Mean (Rep S v na k)} {f:J→State S v na k→ℝ} {F:J→ℝ} {t:ℝ}
   (hf:∀ j,Quote μ (f j) (F j))
   (h:∀ (p:Rep S v na k) (y:J→ℝ),(∀ j,∀ᶠ i in p.f,f j i≤y j) →
     ∀ b,(1-t)*y l+t*y r < b→∀ᶠ i in p.f,f x i≤b):
   F x≤(1-t)*F l+t*F r:=by
 apply le_of_forall_pos_le_add
 intro ε hε
 refine (hf x).le' ((((hf l).const_mul _).add ((hf r).const_mul _)).add
   (quote_const μ ε)) fun p=>?_
 let w j:=resolve (f j) p
 have hf' j:Tendsto (f j) p.f (𝓝 (w j)):=(hf j).stable p
 let b:=(1-t)*w l+t*w r+ε/2
 have hh:=h p (fun j=>w j+ε/4) (fun j=>(hf' j).eventually (ge_mem_nhds (by linarith)))
   b (by unfold b;linarith)
 exact EventuallyLE.trans (g:=fun _=>b) hh (((((hf' l).const_mul (1-t)).add ((hf' r).const_mul t)).add_const ε).eventually
   (le_mem_nhds (show b < _ by unfold b;linarith)))
end Rail
variable [NumberField K] {σ} (μ:Mean (Rep S v na k)) (hσ:Mode σ v na k) (hn:0 < n)
include hσ hn
lemma Rail.ride_bound (g:T.Rail S) (hr:g.r∈Set.Ioo 0 1)
   (hv:∀ z,(showAt (g.pos z)).Valid):
   ticket μ σ m n (showAt (g.train.ride ((1-g.r)*g.x+g.r*g.y))) ≤
     (1-g.r) * ticket μ σ m n (showAt (g.train.ride g.x)) +
       g.r * ticket μ σ m n (showAt (g.train.ride g.y)):=by
 have hs:=(sep_iff _).mp (hv (fun _=>.L)).sep
 have h:=pass (t:=g.r) (fun _=>.L) (fun _=>.R) (fun _=>.M)
   (fun z=>(play_quote μ hσ m hn (hv z)).const_mul n)
     (fun p=>g.local_bound σ m hr hs p hn)
 rw [mul_left_comm (1-g.r),mul_left_comm g.r,← mul_add] at h
 have:=le_of_mul_le_mul_left h (by positivity)
 simpa [Rail.pos,Function.comp_def,Rail.clock,coord,Train.ride]
lemma Train.local_convex {c:T.Train S} {U:Set ℝ} (h:c.Track U):
   ConvexOn ℝ U (fun t=>ticket μ σ m n (showAt (c.ride t))):=by
 refine convexOn_iff_forall_pos.mpr ⟨h.convex,?_⟩
 intro x hx y hy a b ha hb he
 obtain rfl:a=1-b:=by linarith
 refine Rail.ride_bound m μ hσ hn ⟨c,x,y,b⟩ (show b∈_ from ⟨hb,by linarith⟩) (fun z =>
   h.valid fun d=>?_)
 have hz:=coord_mem (t:=b) ⟨hb.le,by linarith⟩ (z d)
 exact h.convex hx hy (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel ..)
end Truss
open Truss
lemma ticket_convex [NumberField K] {σ} (μ:Mean (Rep S v na k))
   (hσ:Mode σ v na k) (m:Mesh) (hn:0 < n)
   {x y z:Config S K α} (hx:Interior x) (hy:Interior y)
   {t:ℝ} (ht:t∈Set.Icc 0 1) (hz:Mix t x y z):
   ticket μ σ m n z≤(1-t)*ticket μ σ m n x+t*ticket μ σ m n y:=by
 obtain ⟨T,p,q,r,rfl,rfl,rfl,h⟩:=represent hz
 obtain ⟨c,rfl,rfl,rfl⟩:=Train.lift h
 refine below_chord (f:=fun s=>ticket μ σ m n (showAt (c.ride s))) (fun s hs=>?_) ht
 obtain ⟨U,o,u,g⟩:=c.track_nhds (c.interior_ride hx hy hs)
 exact ⟨U,o,u,c.local_convex m μ hσ hn g⟩
end Aero
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Relay.Wash
namespace RankCircuits
open NSA Growth HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
namespace HX.Obj.Flag
def soap (a:(fixed Real)):=max 0 (1/2-min 1 (max 0 a)/4)
lemma soap_range (a):0≤ soap a∧soap a≤1:=by
 unfold soap
 exact ⟨le_max_left ..,max_le zero_le_one (by
  linarith [le_min (zero_le_one:(0:fixed Real)≤1) (le_max_left 0 a)])⟩
private lemma wh (G:Scale):G.Mod (1/2):=
 G.mod_one.of_between (by norm_num) (by norm_num)
private lemma wt (G:Scale):G.Mod 2:=by
 simpa only [one_add_one_eq_two] using G.mod_one.add G.mod_one
private lemma wr (G:Scale):G.res (1/2)=1/2:=by
 have h:¬ G.Tiny 2:=fun t=>t (Grow.of_abs_le (by norm_num))
 rw [Scale.res_div G.mod_one (wt G) h,Scale.res_one,Scale.res_ofNat]
private lemma ws (G:Scale) (a):G.Mod (soap a):=
 G.mod_one.of_between (soap_range a).1 (soap_range a).2
private lemma wb (G:Scale) (a):0≤G.res (soap a)∧G.res (soap a)≤1:=by
 have l:=(Scale.res_le_iff G.mod_zero (ws G a)).mpr (AlmostLE.of_le (soap_range a).1)
 have u:=(Scale.res_le_iff (ws G a) G.mod_one).mpr (AlmostLE.of_le (soap_range a).2)
 rw [Scale.res_zero] at l
 rw [Scale.res_one] at u
 exact ⟨l,u⟩
private lemma wg (G:Scale) (a):Grow 2 (G.res (soap a)) 1:=by
 apply Grow.of_abs_le
 rw [abs_of_nonneg (wb G a).1,abs_one]
 exact (wb G a).2
lemma soap_eq {a} (p:0≤a) (q:a≤1):soap a=1/2-a/4:=by
 rw [soap,max_eq_right p,min_eq_right q,max_eq_right (by linarith)]
def wash (X:V.Flag) (a):=
 (X.scale (soap a) (ws G a)).shift (1/2) (wh G)
lemma wash_within {X:V.Flag} {a} (p:0≤a) (q:a≤1) (b:X.box (1+a/2)):
  (X.wash a).Within 0 1:=by
 refine ((Within.scale b (soap a) (ws G a)).shift (1/2) (wh G)).mono ?_ ?_ <;>
  rw [max_eq_left (soap_range a).1,soap_eq p q] <;> nlinarith
set_option maxHeartbeats 850000 in
lemma wash_signal (X:V.Flag) (a):
  ((X.signal.wash a).nd X)^2=(G.res (soap a)-1/2)^2 * X.signal.nnorm^2:=by
 simp only [wash,signal,nd_def,nnorm_def,unitPt_shift,unitPt_scale]
 rw [wr G,Scale.res_neg,Scale.res_one,Scale.res_ofNat]
 have p:0≤G.res (soap a):=(wb G a).1
 let j:=Arena.Pt.joint X.unitPt X.unitPt
 have l:=j.rep_shift (-1) (j.rep_smul 2 j.rep_X)
 apply j.stat_eq (j.stat_d (j.rep_shift (1/2) (j.rep_smul (G.res (soap a)) l)) j.rep_X)
  (j.stat_mul ((G.res (soap a)-1/2)^2) (j.stat_norm l))
 apply j.of_all; intro x y
 rw [max_eq_left p,max_eq_left (by norm_num:(0:G.R)≤2)]
 ring
lemma signal_box {X:V.Flag} (w:X.Within 0 1):X.signal.box 1:=
 ((w.scale 2 (wt G)).shift (-1) G.mod_one.neg).mono (by norm_num) (by norm_num)
end HX.Obj.Flag
namespace Ink.Blur
variable {X Y:V.Flag}
lemma wash (h:Blur X Y) (a):Blur (X.wash a) (Y.wash a):=by
 rw [Flag.wash,Flag.wash,Blur,Flag.nd_def,Flag.unitPt_shift,Flag.unitPt_shift,
  Flag.unitPt_scale,Flag.unitPt_scale,Arena.Pt.d_shift_shift,Arena.Pt.d_smul]
 rw [max_eq_left (Flag.wb G a).1,mul_comm]
 exact Much.mul_bounded h (Flag.wg G a)
set_option maxHeartbeats 850000 in
lemma rinsed {a:(fixed Real)} (p:0≤a) (q:a≤1) (f:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (a) (1))
  (h:Blur X Y.signal) (w:Y.Within 0 1):Blur (X.wash a) Y:=by
 refine (h.wash a).trans ?_
 have c:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (G.res (Flag.soap a)-1/2) (1):=by
  have d:AlmostEq 2 (Flag.soap a) (1/2):=by
   rw [Flag.soap_eq p q]
   apply Grow.trans_much _ f
   exact Grow.of_abs_le (by rw [abs_of_nonneg p,abs_le]; constructor <;> linarith)
  have k {x:fixed Real} (m:G.Mod x):AlmostEq 2 x (G.res x).val:=
   fun t=>Scale.res_approx m t.weaken
  rw [← Flag.wr G]
  change AlmostEq (2:fixed Real) (G.res (Flag.soap a)).val (G.res (1/2)).val
  exact (k (Flag.ws G a)).symm.trans (d.trans (k (Flag.wh G)))
 have r:=(Flag.signal_box w).nnorm G.mod_one zero_le_one
 rw [Scale.res_one] at r
 have u:Grow 2 Y.signal.nnorm 1:=
  Grow.of_abs_le (by rw [abs_of_nonneg Y.signal.nnorm_nonneg,abs_one]; exact r)
 intro t
 have l:=t.pow 2
 rw [one_pow,Y.wash_signal] at l
 exact Much.mul_bounded (Much.mul_bounded c (Much.grow c))
  (show Grow 2 (Y.signal.nnorm^2) 1 by simpa only [one_pow] using u.pow 2)
  (by rw [← sq]; exact l)
end Ink.Blur
namespace HX.Obj.Flag
lemma pair_wash (X Y:V.Flag) (a):
  X.npair (Y.wash a)=G.res (soap a) * X.npair Y+X.ntr/2:=by
 simp only [wash,npair_def,ntr_def,unitPt_shift,unitPt_scale]
 rw [wr G]
 norm_num
 have p:0≤G.res (soap a):=(wb G a).1
 rw [max_eq_left p]
 ring
lemma match_wash {X Y A B:V.Flag}
  (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (X.npair A - Y.npair A) (X.npair B - Y.npair B)) (a):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (X.npair (A.wash a) - Y.npair (A.wash a)) (
     X.npair (B.wash a) - Y.npair (B.wash a)):=by
 simp only [pair_wash]
 have z:=AlmostEq.add (AlmostEq.mul_left h (wg G a))
  (AlmostEq.refl (X.ntr/2 - Y.ntr/2))
 rw [mul_sub,mul_sub] at z
 rw [add_sub_add_comm,add_sub_add_comm (G.res (soap a) * X.npair B)]
 exact z
end HX.Obj.Flag
end RankCircuits
-- OAI.NumberTheory.EllipticRank.Desk.Premium
namespace EllipticRank.Desk
theorem luxury:Luxury:=by
 intro z r a h
 obtain ⟨o,ok⟩:=Low.solve a
 exact ⟨o,fun _=>⟨ok,h⟩⟩
end EllipticRank.Desk
-- OAI.NumberTheory.RankCircuits.Aero.Return
namespace RankCircuits.Aero
open Transcendence.Tensor ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
namespace Inner
variable (d:Inner K L) (i:d.State S) (M:Mesh) {z:Sensor K α}
lemma width_bounded (s:Finset S.Site):
   ∃ W,∀ p:d.Rep S,∀ᶠ i in p.f,i.price.width s≤W:=by
 choose r h using fun q:S.Site=>step_zero q
 refine ⟨r 0+∑ q∈s,r q+1,fun p=>?_⟩
 have a:=(p.good.step (h 0)).add (tendsto_finsetSum s fun q _=>p.good.step (h q))
 filter_upwards [a.eventually_lt_const (lt_add_one _)] with i hi
 exact (i.price.width_le_star 0 s).trans hi.le
lemma bins_small:
   Tendsto (fun n:ℕ=>Real.log (Fintype.card (Bin n)) / n) atTop (𝓝 0):=by
 have hn:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 have h:=(Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
   (tendsto_atTop_add_const_right _ (1:ℝ) hn)).mul
   (((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hn).const_add (1:ℝ))
 rw [zero_mul] at h
 have g:=h.add h
 rw [add_zero] at g
 refine g.congr' ?_
 filter_upwards [eventually_gt_atTop 0] with n hn
 simp [Bin,Gate]
 rw [Real.log_mul (by positivity) (by positivity)]
 field_simp
variable [Finite α]
def reserve (z:Sensor K α):=
 shadow M z - (2*z.size * Real.log 2+d.tollLoss z)
lemma surplus_limit (hz:0≤z.size) (p:d.Rep S):
   Tendsto (fun i=>d.surplus i M z) p.f (𝓝 (d.reserve M z)):=by
 have h:=((d.trim_ideal p (z:=half z) hz).sub (d.trim_ideal p hz)).add_const
   (2*z.size * Real.log 2)
 rw [sub_self,zero_add] at h
 refine ((h.add (d.spill_tendsto hz p)).const_sub (shadow M z)).congr fun i=>?_
 rw [surplus,ideal,ideal,show reach (half z).band=2*reach z.band by
   simp only [half,reach,← add_div]
   rw [div_div_eq_mul_div]; ring,
   Real.log_mul (by norm_num) (reach_pos _).ne',show (half z).size=z.size from rfl]
 ring
def Returns (x:Config S K α):Prop:=
 ∀ᶠ s in atTop,∀ ε:ℝ,0 < ε→∀ᶠ n:ℕ in atTop,∀ p:d.Rep S,∀ᶠ i in p.f,
   Hunt s (repeatBy (Fin n) (d.raw i x)) (boxes (d.market i) d.σ M n i.t x) (n * ε)
lemma Returns.add {x y:Config S K α} {d:Inner K L} {M}
   (h:d.Returns M x) (g:d.Returns M y):
   d.Returns M (x+y):=by
 filter_upwards [h,g] with s a b ε hε
 filter_upwards [a _ (half_pos hε),b _ (half_pos hε)] with n a b p
 filter_upwards [a p,b p] with i a b
 rw [map_add,map_add,map_add]
 exact (a.add b).mono (by linarith)
lemma returns_zero:d.Returns M (0:Config S K α):=by
 refine .of_forall fun _ ε h=>.of_forall fun n _=>.of_forall fun i=>?_
 rw [map_zero,map_zero,map_zero]
 exact hunt_refl here_zero (by simp) (by positivity)
variable [Nonempty α] {x:Config S K α}
lemma returns_record (p:S.Site) (f:α→β):
   d.Returns M (record p f):=by
 filter_upwards [eventually_finset_mem_atTop p] with s h ε hε
 refine .of_forall fun n _=>.of_forall fun i=>?_
 rw [raw_record,boxes_record,repeatBy_stamp]
 exact hunt_refl (here_stamp h _) rfl (by positivity)
lemma returns_sensor (hz:0≤z.size) (hr:0 < d.reserve M z):
   d.Returns M (sensor (S:=S) z):=by
 filter_upwards [eventually_finset_mem_atTop (S.core z.plus),
   eventually_finset_mem_atTop (S.core z.minus)] with s hp hq ε hε
 obtain ⟨W,hW⟩:=d.width_bounded s
 obtain ⟨a,ha,h⟩:=exists_between (lt_min hε hr)
 have hd:=sub_pos.mpr (lt_min_iff.mp h).1
 filter_upwards [eventually_gt_atTop 0,
   (bins_small.const_mul W).eventually_lt_const (by rwa [mul_zero]:W*0 < a),
   ((tendsto_const_nhds (x:=gapDrag M z)).div_atTop tendsto_natCast_atTop_atTop).eventually_lt_const hd]
   with n hn hb hg p
 have npos:(0:ℝ) < n:=by positivity
 have c:=(div_lt_iff₀ npos).mp hg
 have g:=((d.trim_ideal p hz).neg.const_mul (n:ℝ)).add_const (gapDrag M z)
 rw [neg_zero,mul_zero,zero_add] at g
 filter_upwards [hW p,g.eventually_lt_const c,
     (d.surplus_limit M hz p).eventually_const_lt (lt_min_iff.mp h).2] with i w g b
 rw [raw_sensor,boxes_sensor]
 refine d.lens_hunt i M hz hp hq ?_ ?_ (mul_le_mul_of_nonneg_left b.le npos.le)
 · rw [← mul_div_assoc,div_lt_iff₀ npos,mul_comm a] at hb
   exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right w (Real.log_natCast_nonneg _)) hb
 · linear_combination g.le
lemma returned [NumberField K] (m:Mean (d.Rep S)) (hx:x.Valid) (h:d.Returns M x):
   Tendsto (fun n=>ticket m d.σ M n x) atTop (𝓝 (d.toll m x)):=by
 refine tendsto_order.2 ⟨fun a ha=>?_,fun b hb=>?_⟩
 swap
 · filter_upwards [eventually_gt_atTop 0] with n hn using (d.ticket_upper M m hn hx).trans_lt hb
 obtain ⟨ε,hε,e⟩:=exists_between (sub_pos.mpr ha)
 obtain ⟨s,hs⟩:=h.exists
 filter_upwards [eventually_gt_atTop 0,hs _ hε] with n hn g
 suffices d.toll m x≤ticket m d.σ M n x+ε by linarith
 refine ((d.quote_spot m hx).le' ((peak_quote M hn d m hx).add (quote_const ..))) fun p=>?_
 filter_upwards [g p] with i h
 obtain ⟨y,hy,_,b,eb,lo⟩:=h.offer here_zero (by rw [zero_add]; exact d.block_spot i n hx)
 rw [zero_add] at eb
 apply le_of_mul_le_mul_left _ (by positivity:(0:ℝ)<n)
 rw [mul_add]
 exact lo.trans (add_le_add (EReal.coe_le_coe_iff.mp (eb.ge.trans (le_peak hn hx.sep hy))) le_rfl)
def flat (r:ℝ):Mesh where
 gap _ _:=max 1 r
 pos _ _:=lt_max_of_lt_left zero_lt_one
omit [Nonempty α] in
lemma reserve_eventually (hz:0 < z.size):
   ∀ᶠ r in atTop,0 < d.reserve (flat r) z:=by
 let c:=2*z.size * Real.log 2+d.tollLoss z
 filter_upwards [eventually_gt_atTop (c * 2 / z.size / z.band.a)] with r hr
 rw [reserve,sub_pos,shadow,lt_div_iff₀ zero_lt_two,← div_lt_iff₀ hz,← div_lt_iff₀ z.band.pos]
 exact lt_max_of_lt_right hr
lemma returns_flat (hx:Strict x):
   ∀ᶠ r in atTop,d.Returns (flat r) x:=by
 induction x using Config.induction_on
 case add f g =>
   filter_upwards [f (strict_add.mp hx).1,g (strict_add.mp hx).2] with r a b using a.add b
 case zero=>exact .of_forall fun _=>d.returns_zero _
 case record=>exact .of_forall fun _=>d.returns_record _ _ _
 case mask =>
   rw [Config.mask,strict_sensor] at hx
   filter_upwards [d.reserve_eventually hx] with r h using d.returns_sensor _ hx.le h
def ratio (b:Band) (m:ℝ):=
 Real.log 2+Real.log ((m*b.a+b.b)/(b.a+b.b))
end Inner
def standard:Mesh where
 gap b m:=max 1 (4 * (Inner.ratio b m+1) / b.a)
 pos _ _:=lt_max_of_lt_left zero_lt_one
namespace Inner
variable (d:Inner K L) (i:d.State S) (M:Mesh) {z:Sensor K α}
variable [Finite α] (hk:d.k=0)
include hk
lemma reserve_standard (hz:0 < z.size):
   0 < d.reserve standard z:=by
 rw [reserve,sub_pos,shadow,lt_div_iff₀ zero_lt_two,tollLoss,d.dust_zero hk,loss_unit]
 have h:4 * (ratio z.band (count z.read)+1) / z.band.a ≤ standard.step z:=
   le_max_right _ _
 rw [div_le_iff₀ z.band.pos] at h
 unfold ratio at h
 linear_combination z.size * h+4*hz
lemma returns_standard [Nonempty α] {x:Config S K α} (hx:Strict x):
   d.Returns standard x:=by
 induction x using Config.induction_on
 case add f g=>exact (f (strict_add.mp hx).1).add (g (strict_add.mp hx).2)
 case zero=>exact d.returns_zero _
 case record=>exact d.returns_record _ _ _
 case mask =>
   rw [Config.mask,strict_sensor] at hx
   exact d.returns_sensor _ hx.le (d.reserve_standard hk hx)
end Inner
end Aero
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Relay.Coupon
namespace RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
open scoped HX.Sizes
section
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
private lemma small12 {Z:V.Flag} (g:Z.Within 0 1):Grow 2 Z.nnorm 1:=by
 have t:Z.box 1:=g.mono (by norm_num) le_rfl
 have r:=t.nnorm G.mod_one zero_le_one
 rw [Scale.res_one] at r
 exact Grow.of_abs_le (by rw [abs_of_nonneg Z.nnorm_nonneg,abs_one];exact r)
private lemma transfer12 {X Y A B H L:V.Flag}
 (g:H.Within 0 1) (l:L.Within 0 1) (a:Blur A X) (b:Blur B Y)
 (q:AlmostEq 2 (X.npair H-Y.npair H) (X.npair L-Y.npair L)):
 AlmostEq 2 (A.npair H-B.npair H) (A.npair L-B.npair L):=by
 have h:=small12 g
 have t:=small12 l
 exact (AlmostEq.sub (a.pair h) (b.pair h)).trans (q.trans (AlmostEq.sub (a.pair t) (b.pair t)).symm)
private lemma sweep15 {X Y K R D:V.Flag} {u:fixed Real}
 (d:Grow 2 (X.nd Y) 1) (e:Blur (R.wash u) D)
 (q:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq 2 (X.npair K-Y.npair K) (X.npair R-Y.npair R)):
 AlmostEq 2 (X.npair (K.wash u)-Y.npair (K.wash u)) (X.npair D-Y.npair D):=
 AlmostEq.trans (Flag.match_wash (X:=X) (Y:=Y) (A:=K) (B:=R) q u)
  (Blur.change_gate (X:=X) (Y:=Y) e d)
set_option maxHeartbeats 950000 in
private lemma relay12 (F:V.Flag→W.Flag)
 (nd:∀ X Y,(F X).nd (F Y)=X.nd Y)
 (np:∀ X Y,(F X).npair (F Y)=X.npair Y)
 {X Y K R D:V.Flag} {A B H:W.Flag} (u:fixed Real)
 (g:H.Within 0 1) (l:(F D).Within 0 1) (a:Blur A (F X)) (b:Blur B (F Y))
 (d:Grow 2 (X.nd Y) 1) (w:Blur (F (K.wash u)) H) (e:Blur (R.wash u) D)
 (q:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq 2 (X.npair K-Y.npair K) (X.npair R-Y.npair R)):
 AlmostEq 2 (A.npair H-B.npair H) (A.npair (F D)-B.npair (F D)):=by
 have c:Grow 2 ((F X).nd (F Y)) 1:=by rw [nd];exact d
 have f:=Blur.change_gate (X:=F X) (Y:=F Y) w.symm c
 refine transfer12 (X:=F X) (Y:=F Y) (H:=H) (L:=F D) g l a b (AlmostEq.trans f ?_)
 rw [np X (K.wash u),np Y (K.wash u),np X D,np Y D]
 exact sweep15 (X:=X) (Y:=Y) (K:=K) (R:=R) (u:=u) d e q
end
variable [PlaceAPI]
variable {z:Archive} {s:Slot}
variable {m:(fixed Nat)} {D:Rotor z.Spect m}
structure Fly (z:Archive) (s:Slot) (D:Rotor z.Spect m):Prop
  extends Rated z s D where
 step:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (D.a) (1)
 slim:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (D.θ) (1)
namespace Fly
omit [PlaceAPI]
variable (f:Fly z s D)
include f
lemma wire:(z.helm s).Covers LoadsMat:=z.wire f.ready.live
lemma sorted (i):
  Blur ((D.sorted z s (first _ i)).wash D.a) ((z.helm s).band D.plug i).flag:=by
 apply Blur.rinsed f.valid.a_pos.le f.valid.a f.step _ (Sub.flag_within _)
 have a:gS≤z.main.G:=
  (QS_strictMono.monotone (by decide:1000000≤509999999)).trans ((QS_cmp _).1.change
   ((Grow.base_of_le ((Grow.base_of_le le_rfl).trans_much (Q_Slack_gap _)).abs_lt.le).change (SlackS_cmp 600000000).2))
 have st:Stacks (z.main.G.res (Q 1000000)) (z.helm s):=
  ⟨by
    have b:=Scale.res_approx (G:=z.main.G) ((QS_cmp 1000000).2.change a)
    have e:=Grow.add (g:=((z.main.G.res (Q 1000000)).val)) (Grow.of_abs_le b.abs_lt.le) (Grow.base_of_le le_rfl)
    rw [sub_add_cancel] at e
    exact z.spect_mod.change ((QS_cmp _).1.change e),f.wire.slim⟩
 have t:=f.valid.faint st (f.ready.mass z) ((QS_strictMono (by decide:400000<1000000)).trans_le a) f.slim i
 rw [f.valid.sorted_eq]
 have u:Blur ((z.main.rampX s).scale D.a f.valid.ma) 0:=by
  exact wdRamp (z.main.rampX_box (s:=s)) f.valid.a_pos.le f.valid.ma f.step
 simpa using u.add t
variable (T:Torch z)
def packet:=f.wire.send D.plug ((D.gate T s).wash D.a)
lemma within:(f.packet T).Within 0 1:=
 f.wire.send_within D.plug (Flag.wash_within f.valid.a_pos.le f.valid.a
  (f.valid.gate_box f.ready.live T))
lemma flies:Blur (f.packet T) (D.hook T s).graph.flag:=by
 have h:=f.sorted false
 rw [first_false] at h
 rw [packet,← D.lift_sorted,← f.valid.sling T f.ready.live f.size,
  Blur,f.wire.send_nd (f.ready.mass z)]
 rw [Flag.wash,← Iso.move_scale,← Iso.move_shift,Iso.nd_move]
 exact h
end Fly
namespace Fly
variable [Keeps z]
variable (f:Fly z s D) {T:Torch z}
include f
set_option maxHeartbeats 4800000 in
lemma quota (i) {X Y:(z.main.X s).Flag} {reel:HPrime→Shift z.Spect}
  (per:∀ p,Shot z s p→D.Periodic p (reel p))
  (x:Cargo T s D (first _ i) reel X) (y:Cargo T s D (first _ i) reel Y)
  (d:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.nd Y) (1))
  {A B} (a:Blur A (f.wire.send D.plug X)) (b:Blur B (f.wire.send D.plug Y)):
  let H:=(D.hook T s).graph.flag
  let L:=f.wire.send D.plug ((z.helm s).band D.plug i).flag
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (A.npair H - B.npair H) (A.npair L - B.npair L):=by
 intro H L
 have v:=f.ready.mass z
 exact relay12 (V:=z.main.X s) (W:=HX.Obj.prod (z.main.X s) (z.main.X s))
   (f.wire.send D.plug) (f.wire.send_nd v D.plug) (f.wire.send_np v D.plug)
   (X:=X) (Y:=Y) (K:=D.gate T s) (R:=D.sorted z s (first _ i))
   (D:=((z.helm s).band D.plug i).flag) (H:=H) D.a
   (Sub.flag_within (D.hook T s).graph) (f.wire.send_within D.plug (Sub.flag_within ((z.helm s).band D.plug i)))
   a b d (f.flies T) (f.sorted i) (f.toRated.quota (D.first_free i) per x y d)
end Fly
end Ink
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Relay.Cost
namespace RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
open Square.Curve Bundle
open scoped Square.CastFees
namespace Pas.Board.Covers
variable {G σ:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t} [C.Compact] [W.Graded]
variable {V:C.Obj} {V':HPrime→H.Obj}
variable {S:NSA.Obj.{0}} [HIdx S] {b:Board S V} {ok} (h:b.Covers ok) (p:Bit S)
variable {a:W.Bundle V V'}
variable (r:∀ i j,a.Budget σ a (b.leg p i j) 0)
private lemma cv {G:Scale} {x:Hy ℝ} (h:G.Mod x):
 Grow x (G.res x).val 1 ∧ Grow (G.res x).val x 1:=by
 have u:=Scale.res_approx h
 have v:=AlmostEq.symm u
 constructor
 · have a:=Grow.add (g:=x) (Grow.of_abs_le v.abs_lt.le) (Grow.base_of_le le_rfl)
   rwa [sub_add_cancel] at a
 · have a:=Grow.add (g:=(G.res x).val) (Grow.of_abs_le u.abs_lt.le) (Grow.base_of_le le_rfl)
   rwa [sub_add_cancel] at a
private lemma co (e:σ≤t.r):Grow (G.res t.h.v) (G.res σ.v) 1:=by
 have h:=t.gaps.2.2.le
 have l:=e.trans t.gaps.2.1.le
 exact ((cv (show G.Mod σ.v from l.trans h)).1.change l).change
  (cv (show G.Mod t.h.v from h)).2
include r
lemma relay_budget:
  (Bundle.prod a a).Budget σ (Bundle.prod a a) (h.relay p).hom 0:=by
 rw [h.relay_hom,Board.remix]
 simpa only [add_zero] using
  ((r false false).copair (r true false)).pair ((r false true).copair (r true true))
lemma relay_half {F:((HX.Obj.prod (V) (V))).Flag} (w:F.box 2):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res σ.v) ((Bundle.prod a a).dg F) ((Bundle.prod a a).dg ((h.relay p).move F)):=by
 have m:t.h.Mod 2:=by simpa only [one_add_one_eq_two] using t.h.mod_one.add t.h.mod_one
 have l:=(Bundle.prod a a).dg_auto (h.relay p) w (by norm_num) t.fast m.neg m
 have b:=h.relay_budget p r
 have q:AlmostLE (G.res σ.v) ((Bundle.prod a a).pole (Bundle.prod a a) (h.relay p).hom) 0:=
  fun k=>b.2 (Grow.change k (cv (show G.Mod σ.v from (b.1.trans t.gaps.2.1.le).trans t.gaps.2.2.le)).1)
 rw [Scale.res_neg,Scale.res_ofNat] at l
 have a:=q.mul_left_nonneg (z:=2- -2) (by norm_num) ⟨2,by rw [abs_one,mul_one]; exact le_trans (by norm_num:|2- -(2:G.R)|≤2^2) (pow_le_pow_left₀ (by norm_num) (le_max_left ..) _)⟩
 rw [mul_zero] at a
 exact AlmostLE.trans (fun k=>l (Grow.change k (co (t:=t) b.1))) (by simpa only [add_zero] using (AlmostLE.refl _).add a)
lemma dg_send {F:V.Flag} (w:F.box 2):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res σ.v) ((Bundle.prod a a).dg (h.send p F)) (2*a.dg F):=by
 have l:=h.relay_half p r (w.prod w)
 have u:=h.relay_half p r (h.send_box p w)
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (_) (_) ((Bundle.prod a a).dg (h.send p F)) at l
 rw [show (h.relay p).move (h.send p F)=F.prod F from h.return_send p F] at u
 have fit:=w.fits (g:=t.h) (by simpa only [one_add_one_eq_two] using t.h.mod_one.add t.h.mod_one)
 have d:=a.dg_prod a fit fit
 rw [two_mul]
 exact (AlmostLE.antisymm u l).trans (fun k=>d (Grow.change k (co (t:=t) (r false false).1)))
end Pas.Board.Covers
namespace Ink
variable [PlaceAPI]
variable {z:Archive} {s:Slot}
variable (p:Bit z.Spect)
omit [PlaceAPI] in
lemma Test.ver {f} (t:Test z s false f)
  (l:z.main.Live s) {A} (c:z.main.Cheap A):
  f.comp (z.main.ver s A)=(z.main.ver s A).comp f:=by
 rcases t with rfl|⟨q,i,m,_,rfl⟩
 ·simp
 · have d:z.main.Cheap (z.main.powMat q i):=by
    have e:=z.main.price_powMat q i
    rw [abs_of_nonneg (z.main.fare_nonneg q i)] at e
    exact (m.of_between (z.main.price_nonneg _) e).mono
     ((QS_strictMono.monotone (by decide:30000000≤200000000)).trans z.main.gaps_d.1.le)
   exact (z.main.ver_scalar_comm l d c).symm
omit [PlaceAPI] in
lemma price_leg (i j):z.main.price (z.hawser.map (p.leg i j))=0:=by
 have h:=z.hawser.price (p.leg i j)
 rw [p.ht_leg,zero_div] at h
 exact h.antisymm (z.main.price_nonneg _)
lemma raw_leg (r:s.Mod z.main.u) (i j):
  (z.fixture.bank s).Budget z.main.u (z.fixture.bank s) ((z.helm s).leg p i j) 0:=by
 have b:=z.main.slot_ver_price r z.main.u.mod_zero z.fixture.worn_base
  (A:=z.hawser.map (p.leg i j)) (by rw [price_leg]; exact z.main.u.mod_zero)
 rwa [price_leg,mul_zero,zero_mul] at b
lemma fixed_leg (r:s.Mod z.main.u) (i j):
  (z.torque.body s 0).Budget z.main.u (z.torque.body s 0) ((z.helm s).leg p i j) 0:=by
 have b:=z.torque.slot_ver_price r z.main.u.mod_zero z.torque.ready_coat
  (A:=z.hawser.map (p.leg i j)) (by rw [price_leg]; exact z.main.u.mod_zero)
 rwa [price_leg,mul_zero,zero_mul] at b
omit [PlaceAPI]
lemma Test.send {f} (t:Test z s false f) (l:z.main.Live s) {F:(z.main.X s).Flag}
  (e:F.leak f F=0):
  ((z.wire l).send p F).leak (f.prod f) ((z.wire l).send p F)=0:=by
 have c:(f.prod f).comp ((z.wire l).relay p).hom =
   ((z.wire l).relay p).hom.comp (f.prod f):=by
  have comm (i j):f.comp ((z.helm s).leg p i j)=((z.helm s).leg p i j).comp f:=
   t.ver l (A:=z.hawser.map (p.leg i j)) (by unfold Params.Cheap; rw [price_leg];exact z.main.d.mod_zero)
  apply Hom.ext
  intro w
  simp [Board.Covers.relay_hom,Board.remix_apply]
  simp only [← Hom.comp_apply,comm,and_self]
 rw [(z.wire l).send_def,Flag.leak_move_square (f.prod f) (f.prod f) _ _ _ c]
 apply le_antisymm _ (Flag.leak_nonneg ..)
 exact (Flag.leak_prod_le ..).trans_eq (by rw [e,zero_add])
end Ink
end RankCircuits
-- OAI.NumberTheory.RankCircuits.Torque.Relay.Hit
namespace RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace HX.Obj.Flag
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable (u:V.Aut)
lemma dim_graph_inf (A B:V.Sub):
  (A.prod B ⊓ u.graph).dim=(u.image A ⊓ B).dim:=by
 let R:=A.prod B ⊓ u.graph
 have d:R.dom=A ⊓ u.preimage B:=by
  apply Sub.ext
  intro x
  rw [Sub.mem_dom,Sub.mem_inf,Hom.mem_preimage]
  constructor
  · rintro ⟨y,h⟩
    dsimp only [R] at h
    rw [Sub.mem_inf,Sub.mem_prod,El.fst_pair,El.snd_pair,Hom.pair_mem_graph] at h
    exact ⟨h.1.1,h.2.symm ▸ h.1.2⟩
  · rintro ⟨a,b⟩
    refine ⟨u x,?_⟩
    dsimp only [R]
    rw [Sub.mem_inf,Sub.mem_prod,El.fst_pair,El.snd_pair,Hom.pair_mem_graph]
    exact ⟨⟨a,b⟩,rfl⟩
 have v:R.vert=⊥:=by
  apply Sub.ext
  intro y
  simp [R,eq_comm]
  rintro rfl
  simp
 change R.dim=_
 rw [← R.dim_vert_add_dom,d,v,Sub.dim_bot,zero_add,← u.dim_image,Hom.image_inf_preimage]
lemma pair_graph (X Y:V.Flag):
  (X.prod Y).pair u.graph.flag=(u.move X ⊓ Y).tr:=by
 rw [pair_comm,Sub.indicator_pair,moment,lift_layer _ _ (legal_dim_at _),tr_layer]
 apply congrArg Piece.integral
 apply Piece.ext
 intro t
 simp only [density_val]
 rw [cut_prod,inf_comm,dim_graph_inf,cut_inf,Iso.cut_move,cut_zero,cut_zero]
 split <;> simp [Hom.dim_graph]
variable (v:V.unitView.mass=1) (X Y:V.Flag)
include v
lemma npair_graph:
  (X.prod Y).npair u.graph.flag=((u.move X).unitPt ⊓ Y.unitPt).tr / 2:=by
 rw [npair_eq,pair_graph,← unitPt_inf,← ntr_def,ntr_eq,volume_pair v]
 ring
set_option maxHeartbeats 550000 in
lemma gap_graph:
  (u.move X).unitPt.gap Y.unitPt 1=2 * (
   (((X.shift 1 G.mod_one).prod Y).npair u.graph.flag - (X.prod Y).npair u.graph.flag) +
   ((X.prod (Y.shift 1 G.mod_one)).npair u.graph.flag - (X.prod Y).npair u.graph.flag)):=by
 simp only [npair_graph u v,Iso.move_shift,unitPt_shift,Scale.res_one,Arena.Pt.gap,Arena.Pt.oweCut]
 let j:=Arena.Pt.joint (u.move X).unitPt Y.unitPt
 have e:=j.stat_div 2 (j.stat_tr (j.rep_inf j.rep_X j.rep_Y))
 have l:=j.stat_div 2 (j.stat_tr (j.rep_inf (j.rep_shift 1 j.rep_X) j.rep_Y))
 have r:=j.stat_div 2 (j.stat_tr (j.rep_inf j.rep_X (j.rep_shift 1 j.rep_Y)))
 apply j.stat_eq (j.stat_add (j.stat_sub (j.stat_owe _ j.rep_X j.rep_Y) (j.stat_owe _ j.rep_X j.rep_Y))
  (j.stat_sub (j.stat_owe _ j.rep_Y j.rep_X) (j.stat_owe _ j.rep_Y j.rep_X)))
  (j.stat_mul _ (j.stat_add (j.stat_sub l e) (j.stat_sub r e)))
 apply j.of_all
 intro x y
 have o (a b:G.R):max (a-b) 0=a-min a b:=by simp only [min_def,max_def];split_ifs <;>linarith
 simp only [max_eq_left zero_le_one,add_zero,←sub_eq_add_neg,←sub_add_eq_sub_sub,o]
 rw [min_comm y x,min_comm y (x+1)]
 ring
end HX.Obj.Flag
namespace Ink.Fly
open scoped HX.Sizes
section
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
private lemma add13 (X K:V.Flag) (h:K.Within 0 1):Grow 2 ((X+K).nd X) 1:=by
 have w:K.box 1:=h.mono (by norm_num) le_rfl
 have r:=w.nnorm G.mod_one zero_le_one
 rw [Scale.res_one] at r
 rw [Flag.plus_comm,Flag.nd_def,Flag.unitPt_add]
 apply Grow.of_abs_le
 rw [abs_of_nonneg (Arena.Pt.d_nonneg ..),abs_one]
 have l:=K.unitPt.d_add_right 0 X.unitPt
 rw [Arena.Pt.zero_add_pt,Arena.Pt.d_zero] at l
 exact l.trans r
private lemma flat13 (v:V.unitView.mass=1) (A B:V.Flag) (i:Bool):
 let E:=if i then A.prod (B.shift 1 G.mod_one) else (A.shift 1 G.mod_one).prod B
 let L:=if !i then (0:V.Flag).prod (V.const 1 G.mod_one) else (V.const 1 G.mod_one).prod (0:V.Flag)
 E.npair L - (A.prod B).npair L=0:=by
 have zero (F:V.Flag):F.npair 0=0:=by simp [Flag.npair_def]
 cases i <;> simp [Flag.npair_prod v,zero]
end
variable [PlaceAPI]
variable {z:Archive} {s:Slot}
variable [Keeps z]
variable {m:(fixed Nat)} {D:Rotor z.Spect m} (f:Fly z s D) {T:Torch z}
variable {X A B:(z.main.X s).Flag} {reel:HPrime→Shift z.Spect}
include f
set_option maxHeartbeats 3800000 in
lemma push (i)
  (per:∀ p,Shot z s p→D.Periodic p (reel p))
  (x:Cargo T s D (first _ (!i)) reel X)
  (a:Blur (A.prod B) (f.wire.send D.plug X)):
  let H:=(D.hook T s).graph.flag
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((if i then A.prod (B.shift 1 z.main.G.mod_one) else (A.shift 1 z.main.G.mod_one).prod B).npair H - (A.prod B).npair H) (1):=by
 let K:=((z.helm s).band D.plug i).flag
 have y:Cargo T s D (first _ (!i)) reel (X+K):=by
  have c:=D.plug.wink_print (G:=z.main.G)
   (fun k=>Q_Slack_gap 600000000 ((SlackS_cmp _).2.change k.weaken)) i (r:=1) (Grow.refl 1)
  dsimp [K]
  rw [(f.wire.band_striped D.plug i).eq (f.wire.stripe c)]
  have h:∀ u,|D.plug.wink i 1 u|≤1:=by
   intro u
   simpa only [abs_one] using D.plug.wink_bound i 1 u
  exact x.stripe f.ready c h (Grow.refl 1) (D.wink_order i zero_le_one)
 have d:Grow 2 ((X+K).nd X) 1:=add13 X K (Sub.flag_within _)
 have b:Blur (if i then A.prod (B.shift 1 z.main.G.mod_one) else (A.shift 1 z.main.G.mod_one).prod B)
   (f.wire.send D.plug (X+K)):=by
  rw [f.wire.send_add]
  have l:=a.add (Blur.refl (f.wire.send D.plug K))
  dsimp [K] at l ⊢
  rw [f.wire.send_band] at l ⊢
  cases i <;> simpa [Flag.add_prod,Flag.plus_const,Flag.plus_zero] using l
 have q:=f.quota (!i) per y x d b a
 dsimp only at q ⊢
 rw [f.wire.send_band] at q
 have r:=flat13 (f.ready.mass z) A B i
 dsimp only at r
 rw [r] at q
 rw [OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq,sub_zero] at q
 exact q
set_option maxHeartbeats 1100000 in
lemma hit (per:∀ p,Shot z s p→D.Periodic p (reel p))
  (x:∀ i,Cargo T s D (first _ i) reel X)
  (a:Blur (A.prod B) (f.wire.send D.plug X)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (((D.hook T s).move A).unitPt.gap B.unitPt 1) (1):=by
 have l:=f.push false per (x _) a
 have r:=f.push true per (x _) a
 simp only [Bool.false_eq_true,↓reduceIte] at l r
 rw [Flag.gap_graph _ (f.ready.mass z),mul_comm]
 exact Much.mul_bounded (Much.add l r) ⟨1,by norm_num⟩
end Ink.Fly
end RankCircuits
end OAI.NumberTheory
end
end
