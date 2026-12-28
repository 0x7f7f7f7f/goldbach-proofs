import Conjectures.Goldbach.Bsd386Dispersion.Volume060
import Conjectures.Goldbach.Bsd386Dispersion.Volume068
import Conjectures.Goldbach.Bsd386Dispersion.Volume070
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.ENNReal.BigOperators
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
noncomputable section
universe u
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Degree
variable {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
 {a b:L} {s t r ε:ℝ}
section Bounds
variable {d:Degree L}
lemma support_iff:d.Supported s t ↔ ∀ a:L,d.Rat a →
  s*(size (⊤:L)-size a)≤d.val ⊤-d.val a∧d.val a≤t*size a:=by
 constructor
 · intro h a ha
   have:d.Wins s ⊤:=wins_top.mpr h.put
   constructor
   · linarith only [le_call ha s,this.2]
   · exact sub_nonpos.mp ((le_call ha t).trans h.call.le)
 · intro h
   constructor
   · apply wins_top.mp
     apply wins_of_ge d.rat_top
     apply call_le
     intro a ha
     linarith only [(h a ha).1]
   · refine le_antisymm (call_le ?_) (call_nonneg ..)
     exact fun a ha ↦ sub_nonpos.mpr (h a ha).2
lemma support_interval_iff [Fact (a≤b)] (ha:d.Rat a) (hb:d.Rat b):
  (d.interval ha hb).Supported s t ↔ ∀ x:L,a≤x → x≤b → d.Rat x →
   s*(size b-size x)≤d.val b-d.val x ∧
   d.val x-d.val a≤t*(size x-size a):=by
 rw [support_iff]
 simp only [interval_rat,interval_top,size_Icc,Set.Icc.coe_top,
  sub_sub_sub_cancel_right]
 constructor
 · intro h x hax hxb hx
   let y:Set.Icc a b:=⟨x,hax,hxb⟩
   specialize h y hx
   rw [interval_val (hx:=hx),sub_sub_sub_cancel_right] at h
   exact h
 · intro h x hx
   rw [interval_val (hx:=hx),sub_sub_sub_cancel_right]
   exact h x x.2.1 x.2.2 hx
end Bounds
section Cost
variable {d e:Degree L}
lemma CostLe.support (h:d.CostLe e r) (hd:d.Supported s t):
  e.Supported (s-r) (t+r):=by
 rw [support_iff]
 intro a ha
 have ha':=(h.rat _).mpr ha
 obtain ⟨h₁,h₂⟩:=support_iff.mp hd a ha'
 constructor
 · linarith only [h₁,(abs_le.mp <| h.bound le_top ha' d.rat_top).2]
 · have h₃:=(abs_le.mp <| h.bound bot_le d.rat_bot ha').1
   rw [val_bot,val_bot,size_bot] at h₃
   linarith only [h₂,h₃]
lemma CostLe.dist (h:d.CostLe e r) (ha:d.Rat a) (hb:d.Rat b):
  |(d.val a-e.val a)-(d.val b-e.val b)| ≤ r*dist a b:=by
 obtain ⟨h₁,h₂⟩:=abs_le.mp (h.bound inf_le_left (ha.inf hb) ha)
 obtain ⟨h₃,h₄⟩:=abs_le.mp (h.bound inf_le_right (ha.inf hb) hb)
 have:=congrArg (fun z ↦ r*z) (size_inf_add_size_sup a b)
 rw [LengthLattice.dist_eq,abs_le]
 constructor <;> linarith
end Cost
section Tax
variable (d:Degree L)
def tax (s:ℝ):Degree L:=
 d.adjust id continuous_id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) d.rat_top
  (fun a ↦ -(s*size a)) (continuous_size.const_mul s).neg
  ⟨|s| * size (⊤:L),fun a ↦ by
   rw [← neg_mul]
   exact mul_le_mul (neg_le_abs _) (size_mono le_top) (size_nonneg _) (abs_nonneg _)⟩
  (fun a b ↦ by
   rw [← neg_add, ← mul_add, ← neg_add, ← mul_add,size_inf_add_size_sup])
  (by simp)
lemma tax_apply (s:ℝ) (a:L):d.tax s a=d a + ↑(-(s*size a)):=rfl
@[simp] theorem tax_rat (s:ℝ) (a:L):(d.tax s).Rat a ↔ d.Rat a:=by
 rw [Rat,tax_apply,WithBot.add_ne_bot,and_iff_left WithBot.coe_ne_bot]
 rfl
variable {d} in
lemma Rat.tax (ha:d.Rat a) (s:ℝ):(d.tax s).Rat a:=
 (d.tax_rat s a).mpr ha
lemma tax_val (s:ℝ) (ha:d.Rat a):
  (d.tax s).val a=d.val a-s*size a:=by
 rw [← WithBot.coe_eq_coe,(ha.tax s).coe,tax_apply,sub_eq_add_neg,
  WithBot.coe_add,ha.coe]
@[simp] theorem tax_zero:d.tax 0=d:=by
 apply Degree.ext; funext u; simp [tax_apply]
lemma tax_call (s t:ℝ):(d.tax s).call t=d.call (s+t):=by
 apply le_antisymm <;> apply call_le <;> intro a ha
 · rw [tax_rat] at ha
   rw [tax_val _ _ ha]
   linarith only [le_call ha (s+t)]
 · have h:=le_call (ha.tax s) t
   rw [tax_val _ _ ha] at h
   linarith only [h]
lemma tax_tilt (s:ℝ) (p:Tilt L):
  (d.tax s).tilt p=(d.tilt p).tax s:=by
 apply Degree.ext; funext u
 rw [tilt_apply,tax_apply,tax_apply,tilt_apply,add_right_comm]
end Tax
structure Band (d:Degree L) (a b:L) (ε:ℝ):Prop where
 le:a≤b
 low:d.Rat a
 high:d.Rat b
 center:d.val a=d.val b
 bound (x:L):a≤x → x≤b → d.Rat x →
  -ε*(size b-size x)≤d.val b-d.val x ∧
  d.val x-d.val a≤ε*(size x-size a)
variable {d:Degree L}
lemma Band.support [Fact (a≤b)] (h:d.Band a b ε):
  (d.interval h.low h.high).Supported (-ε) ε:=
 (support_interval_iff ..).mpr h.bound
lemma Band.via {M:Type*} [Lattice M] [BoundedOrder M] [MetricSpace M] [LengthLattice M]
  [CompleteSpace L] [CompleteSpace M] {e:Degree M} (f:L → M)
  (h:d.Band a b ε)
  (hm:Monotone f) (hs : ∀ x,size (f x)=size x*r)
  (hr : ∀ x,d.Rat x → e.Rat (f x))
  (hv : ∀ x,d.Rat x → e.val (f x)=d.val x*r)
  (hu : ∀ p t,(e.tilt (Tilt.via p f)).call t≤(d.tilt p).call t*r):
  e.Band (f a) (f b) ε where
 le:=hm h.le
 low:=hr _ h.low
 high:=hr _ h.high
 center:=by rw [hv _ h.low,hv _ h.high,h.center]
 bound:=by
  have:Fact (a≤b):=⟨h.le⟩
  have:Fact (f a≤f b):=⟨hm h.le⟩
  apply (support_interval_iff (hr _ h.low) (hr _ h.high)).mp
  apply Supported.via f (r:=r) h.support
  · rw [hv _ h.low,mul_comm]
  · rw [hv _ h.high,mul_comm]
  · rw [hs,mul_comm]
  · rw [hs,mul_comm]
  · simpa only [mul_comm r] using hu
lemma Bins.Fine.band {B:d.Bins} {i:ℕ} (h:B.Fine s t ε) (hi:i<B.n):
  (d.tax (B.mid i)).Band (B.p i) (B.p (i+1)) ε where
 le:=(B.lt hi).le
 low:=(B.rat _).tax _
 high:=(B.rat _).tax _
 center:=by
  rw [tax_val _ _ (B.rat _),tax_val _ _ (B.rat _)]
  have:=B.len_mid hi
  unfold Bins.len at this
  linarith only [this]
 bound x h₁ h₂ hx:=by
  have:Fact (B.p i≤B.p (i+1)):=⟨(B.lt hi).le⟩
  rw [tax_rat] at hx
  rw [tax_val _ _ (B.rat _),tax_val _ _ (B.rat _),tax_val _ _ hx]
  obtain ⟨h₃,h₄⟩:=(support_interval_iff ..).mp (h.supported hi) x h₁ h₂ hx
  constructor <;> linarith only [h₃,h₄]
lemma band_full (h : ∀ x,d x≤0) (e:d ⊤=0) (he:0≤ε):
  d.Band ⊥ ⊤ ε:=by
 have top:d.val ⊤=0:=by rw [← WithBot.coe_eq_coe,d.rat_top.coe,e,WithBot.coe_zero]
 refine ⟨bot_le,d.rat_bot,d.rat_top,by rw [val_bot,top],fun x h₁ h₂ hx ↦ ?_⟩
 have nonpos:d.val x≤0:=hx.ge_iff.mp (h x)
 rw [val_bot,top]
 constructor
 · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he)
    (sub_nonneg.mpr (size_mono h₂))).trans (sub_nonneg.mpr nonpos)
 · exact (sub_nonpos.mpr nonpos).trans (mul_nonneg he (sub_nonneg.mpr (size_mono h₁)))
end Degree
end BSD.H.Bundles
end
noncomputable section
universe u
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
structure Setup where
 R:Type u
 [catR:SmallCategory R]
 [addR:Preadditive R]
 [sumR:HasBinaryBiproducts R]
 [monR:MonoidalCategory R]
 [symR:SymmetricCategory R]
 [preR:MonoidalPreadditive R]
 D:Decoration R
 G:Type u
 [catG:SmallCategory G]
 [abG:Abelian G]
 [lenG:Length G]
 [monG:MonoidalCategory G]
 [symG:SymmetricCategory G]
 [exactG:TensorExact G]
 [linG:Linear ℚ G]
 [completeG:Length.Complete G]
 [multG:Length.Multiplicative G]
 F:R ⥤ G
 [addF:F.Additive]
 [braidF:F.Braided]
 scheme:Scheme D F
 ready:Ready scheme
noncomputable instance projection2506L264p1:BsdAux.TypeOf (@Setup.catR) := @Setup.catR
noncomputable instance projection2506L264p2:BsdAux.TypeOf (@Setup.addR) := @Setup.addR
noncomputable instance projection2506L264p3:BsdAux.TypeOf (@Setup.sumR) := @Setup.sumR
noncomputable instance projection2506L264p4:BsdAux.TypeOf (@Setup.monR) := @Setup.monR
noncomputable instance projection2506L264p5:BsdAux.TypeOf (@Setup.symR) := @Setup.symR
noncomputable instance projection2506L264p6:BsdAux.TypeOf (@Setup.preR) := @Setup.preR
noncomputable instance projection2506L264p7:BsdAux.TypeOf (@Setup.catG) := @Setup.catG
noncomputable instance projection2506L264p8:BsdAux.TypeOf (@Setup.abG) := @Setup.abG
noncomputable instance projection2506L264p9:BsdAux.TypeOf (@Setup.lenG) := @Setup.lenG
noncomputable instance projection2506L264p10:BsdAux.TypeOf (@Setup.monG) := @Setup.monG
noncomputable instance projection2506L264p11:BsdAux.TypeOf (@Setup.symG) := @Setup.symG
noncomputable instance projection2506L264p12:BsdAux.TypeOf (@Setup.exactG) := @Setup.exactG
noncomputable instance projection2506L264p13:BsdAux.TypeOf (@Setup.linG) := @Setup.linG
noncomputable instance projection2506L264p14:BsdAux.TypeOf (@Setup.completeG) := @Setup.completeG
noncomputable instance projection2506L264p15:BsdAux.TypeOf (@Setup.multG) := @Setup.multG
noncomputable instance projection2506L264p16:BsdAux.TypeOf (@Setup.addF) := @Setup.addF
noncomputable instance projection2506L264p17:BsdAux.TypeOf (@Setup.braidF) := @Setup.braidF
namespace Setup
variable (P:Setup) {X Y:P.R}
abbrev Mark:=P.D.Mark
abbrev mul:=P.D.mul (X:=X) (Y:=Y)
abbrev base:=P.ready.base
abbrev Cut (X:P.R):=Subobject (P.F.obj X)
abbrev d:=P.scheme.degree (X:=X)
abbrev c:=Cyl.ofBraided P.F
def m (X:P.R):=len (P.F.obj X)
lemma size_top (X:P.R):size (⊤:P.Cut X)=P.m X:=SharedCat.size_top _
lemma nn (X:P.R):0≤P.m X:=len_nonneg _
lemma unit:P.m (𝟙_ P.R)=1:=by
 rw [m, ← len_iso (Functor.Monoidal.εIso P.F),len_unit]
lemma rect (a:P.Cut X) (b:P.Cut Y):
  size (P.c.rect a b)=size a*size b:=
 Cyl.size_ofBraided_rect ..
lemma left (Y:P.R) (a:P.Cut X):
  size (P.c.left Y a)=size a*P.m Y:=by
 rw [← Cyl.rect_top,P.rect,P.size_top]
lemma right (X:P.R) (b:P.Cut Y):
  size (P.c.right X b)=P.m X*size b:=by
 rw [← Cyl.top_rect,P.rect,P.size_top]
lemma base_top (X:P.R):(P.d (P.base X)).val ⊤=0:=by
 rw [← WithBot.coe_eq_coe,(P.d (P.base X)).rat_top.coe,P.ready.base_top,WithBot.coe_zero]
end Setup
structure Angle (P:Setup) (X:P.R) where
 mark:P.Mark X
 tilt:Tilt (P.Cut X)
 rate:ℝ
namespace Angle
variable {P:Setup} {X Y Z:P.R} (g:Angle P X)
def d:Degree (P.Cut X):=((P.d g.mark).tilt g.tilt).tax g.rate
lemma rat (a:P.Cut X):g.d.Rat a ↔ (P.d g.mark).Rat a:=by
 rw [d,Degree.tax_rat,Degree.tilt_rat]
def cost (a:P.Cut X):=g.tilt.score a-g.rate*size a
lemma apply (a:P.Cut X):g.d a=P.d g.mark a + ↑(g.cost a):=by
 rw [d,Degree.tax_apply,Degree.tilt_apply,cost,sub_eq_add_neg,WithBot.coe_add,add_assoc]
lemma val {a} (ha:g.d.Rat a):g.d.val a=(P.d g.mark).val a+g.cost a:=by
 rw [← WithBot.coe_eq_coe,ha.coe,apply,WithBot.coe_add,((g.rat a).mp ha).coe]
def bump (p:Tilt (P.Cut X)) (r:ℝ):Angle P X:=
 ⟨g.mark,g.tilt ++ p,g.rate+r⟩
lemma bump_d (p:Tilt (P.Cut X)) (r:ℝ):
  (g.bump p r).d=(g.d.tilt p).tax r:=by
 unfold d
 rw [Degree.tax_tilt,Degree.tilt_tilt]
 apply Degree.ext; funext u
 simp only [Degree.tax_apply,bump,add_mul,neg_add,WithBot.coe_add,add_assoc]
def times (y:P.Mark Y):Angle P (X ⊗ Y):=
 ⟨P.mul g.mark y,g.tilt.via (P.c.left Y),g.rate⟩
private lemma via_iso (f:X ⟶ Y) [IsIso f] (p:Tilt (P.Cut X)) (a:P.Cut X):
  (p.via (Subobject.push (P.F.map f))).score (a.push (P.F.map f))=p.score a:=by
 induction p <;> simp_all [← Subobject.push_inf,size_push_of_mono]
lemma invariant {g:Angle P X} {h:Angle P Y} {i:X ≅ Y}
  (hi:P.D.Structural g.mark h.mark i)
  (ht:g.tilt.via (Subobject.push (P.F.map i.hom))=h.tilt) (hr:g.rate=h.rate)
  (a:P.Cut X):
  h.d (a.push (P.F.map i.hom))=g.d a:=by
 rw [apply,apply,P.scheme.invariant hi,cost,cost, ← ht,via_iso,hr,size_push_of_mono]
lemma times_assoc (y:P.Mark Y) (z:P.Mark Z) (a):
  (g.times (P.mul y z)).d (a.push (P.F.map (α_ X Y Z).hom)) =
   ((g.times y).times z).d a:=by
 refine invariant (g:=(g.times y).times z) (h:=g.times (P.mul y z))
  (P.D.alpha g.mark y z) ?_ rfl a
 simp only [times,Tilt.via_via,Function.comp_def,Cyl.left_assoc]
lemma times_invariant {y:P.Mark Y} {z:P.Mark Z} {i:Y ≅ Z}
  (hi:P.D.Structural y z i) (a):
  (g.times z).d (a.push (P.F.map (X ◁ i.hom)))=(g.times y).d a:=by
 refine invariant (g:=g.times y) (h:=g.times z) (P.ready.mul_left g.mark hi) ?_ rfl a
 simp only [times,Tilt.via_via,Function.comp_def,whiskerLeftIso_hom,
  Cyl.left_iso_whiskerLeft]
private lemma rect_inf_left (a c:P.Cut X) (b:P.Cut Y):
  P.c.rect a b⊓P.c.left Y c=P.c.rect (a⊓c) b:=by
 rw [Cyl.rect,Cyl.rect,Cyl.left_inf]
 ac_rfl
private lemma via_rect (p:Tilt (P.Cut X)) (a:P.Cut X) (b:P.Cut Y):
  (p.via (P.c.left Y)).score (P.c.rect a b)=p.score a*size b:=by
 induction p with
 | nil => simp
 | cons i p ih =>
   rw [Tilt.via_cons,Tilt.score_cons,Tilt.score_cons,ih,rect_inf_left,P.rect]
   ring
lemma cost_rect (y:P.Mark Y) (a:P.Cut X) (b:P.Cut Y):
  (g.times y).cost (P.c.rect a b)=g.cost a*size b:=by
 simp only [cost,times,via_rect,P.rect]
 ring
lemma times_rect (y:P.Mark Y) {a b} (ha:g.d.Rat a) (hb:(P.d y).Rat b):
  (g.times y).d (P.c.rect a b) =
   ↑(g.d.val a*size b+size a*(P.d y).val b):=by
 rw [apply,cost_rect,Cyl.rect,Cyl.ofBraided_left,Cyl.ofBraided_right]
 change P.d (P.mul g.mark y) _+_=_
 rw [P.ready.rect g.mark y ((g.rat _).mp ha) hb,val g ha, ← WithBot.coe_add,
  WithBot.coe_eq_coe]
 ring
lemma left (y:P.Mark Y) {a} (ha:g.d.Rat a):
  (g.times y).d (P.c.left Y a) = ↑(g.d.val a*P.m Y+size a*(P.d y).val ⊤):=by
 rw [← Cyl.rect_top,times_rect g y ha (P.d y).rat_top,P.size_top]
lemma rat_left (y:P.Mark Y) {a} (ha:g.d.Rat a):
  (g.times y).d.Rat (P.c.left Y a):=Degree.rat_of_le (left g y ha).ge
lemma val_left (y:P.Mark Y) {a} (ha:g.d.Rat a):
  (g.times y).d.val (P.c.left Y a)=g.d.val a*P.m Y+size a*(P.d y).val ⊤:=by
 rw [← WithBot.coe_eq_coe,(g.rat_left y ha).coe,g.left y ha]
lemma rat_right (y:P.Mark Y) {b} (hb:(P.d y).Rat b):
  (g.times y).d.Rat (P.c.right X b):=by
 rw [← Cyl.top_rect]
 exact Degree.rat_of_le (g.times_rect y g.d.rat_top hb).ge
lemma val_rect (y:P.Mark Y) {a b} (ha:g.d.Rat a) (hb:(P.d y).Rat b):
  (g.times y).d.val (P.c.rect a b) =
   g.d.val a*size b+size a*(P.d y).val b:=by
 have h:(g.times y).d.Rat (P.c.rect a b):=(g.rat_left y ha).inf (g.rat_right y hb)
 rw [← WithBot.coe_eq_coe,h.coe,g.times_rect y ha hb]
private lemma size_sup (a:P.Cut X) (b:P.Cut Y):
  size (P.c.left Y a⊔P.c.right X b) =
   size a*P.m Y+P.m X*size b-size a*size b:=by
 rw [← P.left, ← P.right, ← P.rect,Cyl.rect, ← size_inf_add_size_sup]
 ring
private lemma pair_meet (a:P.Cut X) (b:P.Cut Y) (w:P.Cut X):
  let A:=P.c.left Y a
  let B:=P.c.right X b
  let W:=P.c.left Y w
  size ((A⊓B)⊓W)+size ((A⊔B)⊓W)=size (A⊓W)+size (B⊓W):=by
 dsimp only
 have h:=size_inf_add_size_sup (P.c.left Y a⊔P.c.right X b) (P.c.left Y w)
 rw [size_sup,P.left,sup_right_comm, ← Cyl.left_sup,size_sup] at h
 rw [← Cyl.rect,rect_inf_left,P.rect, ← Cyl.left_inf,P.left,
  inf_comm (P.c.right ..), ← Cyl.rect,P.rect]
 have e:size (a⊔w)=size a+size w-size (a⊓w):=by
  rw [← size_inf_add_size_sup]; ring
 rw [e] at h
 linarith only [h]
private lemma pair_score (a:P.Cut X) (b:P.Cut Y) (p:Tilt (P.Cut X)):
  let A:=P.c.left Y a
  let B:=P.c.right X b
  let f:=(p.via (P.c.left Y)).score
  f (A⊓B)+f (A⊔B)=f A+f B:=by
 dsimp only
 induction p with
 | nil => rfl
 | cons i p ih =>
   rw [Tilt.via_cons]
   simp only [Tilt.score_cons]
   rw [add_add_add_comm, ← mul_add,pair_meet,mul_add,ih]
   exact add_add_add_comm _ _ _ _
lemma cost_pair (y:P.Mark Y) (a:P.Cut X) (b:P.Cut Y):
  let A:=P.c.left Y a
  let B:=P.c.right X b
  let f:=(g.times y).cost
  f (A⊓B)+f (A⊔B)=f A+f B:=by
 simp only [cost,times]
 rw [sub_add_sub_comm,pair_score, ← mul_add,size_inf_add_size_sup,mul_add,
  ← sub_add_sub_comm]
lemma pair (y:P.Mark Y) {a b} (ha:g.d.Rat a) (hb:(P.d y).Rat b):
  let A:=P.c.left Y a
  let B:=P.c.right X b
  let f:=(g.times y).d.val
  f (A⊓B)+f (A⊔B)=f A+f B:=by
 dsimp only
 have hA:=g.rat_left y ha
 have hB:=g.rat_right y hb
 have e:
   let A:=P.c.left Y a
   let B:=P.c.right X b
   let f:=P.d (g.times y).mark
   f (A⊓B)+f (A⊔B)=f A+f B:=by
  dsimp only
  rw [Cyl.ofBraided_left,Cyl.ofBraided_right]
  exact P.ready.join g.mark y ((g.rat _).mp ha) hb
 rw [← WithBot.coe_eq_coe,WithBot.coe_add,WithBot.coe_add,hA.coe,hB.coe,
  (hA.inf hB).coe,(hA.sup hB).coe,apply,apply,apply,apply, add_add_add_comm,e, ← WithBot.coe_add,cost_pair,WithBot.coe_add]

 exact add_add_add_comm _ _ _ _
private lemma pair_sub {L:Type*} [Lattice L] [BoundedOrder L]
  [MetricSpace L] [IsModularLattice L] {d:Degree L} {A B C:L}
  (lo:A⊓B≤C) (hi:C≤B)
  (hA:d.Rat A) (hB:d.Rat B) (hC:d.Rat C)
  (e:d.val (A⊓B)+d.val (A⊔B)=d.val A+d.val B):
  d.val (A⊔C)-d.val A=d.val C-d.val (A⊓B):=by
 have h₁:=Degree.val_super hA hC
 have h₂:=Degree.val_super (hA.sup hC) hB
 have:A⊓C=A⊓B:=
  le_antisymm (inf_le_inf le_rfl hi) (le_inf inf_le_left lo)
 rw [this] at h₁
 rw [sup_assoc,sup_of_le_right hi,sup_comm A C,sup_inf_assoc_of_le _ hi,
  sup_of_le_left lo,sup_comm C A] at h₂
 linarith only [e,h₁,h₂]
lemma tile (y:P.Mark Y) {l u b} (le:l≤u)
  (hl:g.d.Rat l) (hu:g.d.Rat u) (hb:(P.d y).Rat b):
  let base:=P.c.left Y l
  let f:=(g.times y).d
  f.Rat (base⊔P.c.rect u b) ∧
  f.val (base⊔P.c.rect u b)-f.val base =
   (g.d.val u-g.d.val l)*size b+(size u-size l)*(P.d y).val b:=by
 dsimp only
 have hA:=g.rat_left y hl
 have hB:=g.rat_right y hb
 have hC:(g.times y).d.Rat (P.c.rect u b):=
  (g.rat_left y hu).inf hB
 refine ⟨hA.sup hC, ?_⟩
 rw [pair_sub (P.c.rect_mono le le_rfl) (P.c.rect_le_right ..) hA hB hC
   (g.pair y hl hb),
  ← Cyl.rect,val_rect g y hu hb,val_rect g y hl hb]
 ring
lemma stable (Y:P.R) (p:Tilt (P.Cut X)) (z:ℝ):
  ((g.times (P.base Y)).d.tilt (p.via (P.c.left Y))).call z ≤
   (g.d.tilt p).call z*P.m Y:=by
 simp only [times,d,Degree.tax_tilt,Degree.tax_call,Degree.tilt_tilt, ← Tilt.via_append]
 rw [show P.c.left (X:=X) Y=leftCut P.F Y from funext fun _ ↦ Cyl.ofBraided_left ..]
 exact P.ready.stable g.mark Y _ _
lemma band (Y:P.R) {l u ε} (h:g.d.Band l u ε):
  (g.times (P.base Y)).d.Band (P.c.left Y l) (P.c.left Y u) ε:=by
 refine h.via _ (P.c.left_mono _) (P.left Y) (fun _ ↦ g.rat_left _) ?_ (g.stable Y)
 intro a ha
 rw [val_left g _ ha,P.base_top,mul_zero,add_zero]
lemma costLe (y z:P.Mark Y) {r}
  (h:(P.d (P.mul g.mark y)).CostLe (P.d (P.mul g.mark z)) r):
  (g.times y).d.CostLe (g.times z).d r:=by
 have hr (a):(g.times y).d.Rat a ↔ (g.times z).d.Rat a:=by
  rw [rat,rat]
  exact h.rat a
 refine ⟨hr,fun {a b} le ha hb ↦ ?_⟩
 rw [val _ hb,val _ ha,val _ ((hr a).mp ha),val _ ((hr b).mp hb),
  show (g.times y).cost=(g.times z).cost from rfl, add_sub_add_comm,add_sub_add_comm _ _ (Degree.val (P.d (g.times z).mark) a), add_sub_add_right_eq_sub]


 exact h.bound le ((rat _ _).mp ha) ((rat _ _).mp hb)
end Angle
end Election
end BSD.H.Bundles
end
end CurveBSD
end
noncomputable section
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.Score
open CategoryTheory CategoryTheory MonoidalCategory SharedCat H MeasureTheory
variable {A:Arith} {X Y:A.C}
@[simp] theorem law_slideIso (f:Score (Cut X)) (e:X ≅ Y):
  ((BSD.P2.Score.slideIso e f)).law=f.law:=by
 apply ext_real_Ici
 intro a
 rw [law_Ici,level_slideIso,law_Ici]
 rw [size_pushCut,pullCut_bot_of_mono,inf_bot_eq,size_bot,sub_zero]
section
variable (f g:Score (Cut X)) (e:X ≅ Y)
@[simp] theorem pair_slideIso:((BSD.P2.Score.slideIso e f)).pair ((BSD.P2.Score.slideIso e g))=f.pair g:=by
 apply ext_real_rect
 intro a b
 rw [pair_rect,pair_rect,level_slideIso,level_slideIso, ← pushCut_inf,size_pushCut,
  pullCut_bot_of_mono,inf_bot_eq,size_bot,sub_zero]
@[simp] theorem inner_slideIso:((BSD.P2.Score.slideIso e f)).inner ((BSD.P2.Score.slideIso e g))=f.inner g:=by simp [inner]
@[simp] theorem d₂_slideIso:((BSD.P2.Score.slideIso e f)).d₂ ((BSD.P2.Score.slideIso e g))=f.d₂ g:=by simp [d₂]
@[simp] theorem trace_slideIso:((BSD.P2.Score.slideIso e f)).trace=f.trace:=by simp [trace]
@[simp] theorem d₁_slideIso:((BSD.P2.Score.slideIso e f)).d₁ ((BSD.P2.Score.slideIso e g))=f.d₁ g:=by
 simp only [d₁,level_slideIso,(isometry_pushCut e.hom).dist_eq]
end
section
variable (f g:Score (Cut X)) (Y:A.C)
lemma law_leftCy:(f.leftCy Y).law=(P2.H.mass Y).toNNReal•f.law:=by
 apply ext_real_Ici
 intro a
 rw [measureReal_nnreal_smul_apply,law_Ici,law_Ici,Real.coe_toNNReal _ (mass_nonneg _),
  level_leftCy,size_tensorCut,size_cut_top,mul_comm]
lemma pair_leftCy:(f.leftCy Y).pair (g.leftCy Y)=(P2.H.mass Y).toNNReal•f.pair g:=by
 apply ext_real_rect
 intro a b
 rw [measureReal_nnreal_smul_apply,pair_rect,pair_rect,Real.coe_toNNReal _ (mass_nonneg _),
  level_leftCy,level_leftCy, ← inf_tensorCut,size_tensorCut,size_cut_top,mul_comm]
lemma inner_leftCy:(f.leftCy Y).inner (g.leftCy Y)=P2.H.mass Y*f.inner g:=by
 rw [inner,inner,pair_leftCy,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,
  Real.coe_toNNReal _ (mass_nonneg _)]
lemma d₂_leftCy:(f.leftCy Y).d₂ (g.leftCy Y) = √(P2.H.mass Y)*f.d₂ g:=by
 rw [d₂,d₂,pair_leftCy,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,
  Real.coe_toNNReal _ (mass_nonneg _),Real.sqrt_mul (mass_nonneg _)]
variable {f} {Y}
lemma L2.leftCy (h:f.L2) (Y:A.C):(f.leftCy Y).L2:=by
 rw [L2,law_leftCy]
 exact MemLp.smul_measure h (ENNReal.coe_ne_top)
end
section
variable (f g:Score (Cut X)) (Y:A.C)
lemma law_rightCy:(f.rightCy Y).law=(P2.H.mass Y).toNNReal•f.law:=by
 apply ext_real_Ici
 intro a
 rw [measureReal_nnreal_smul_apply,law_Ici,law_Ici,Real.coe_toNNReal _ (mass_nonneg _),
  level_rightCy,size_tensorCut,size_cut_top]
lemma pair_rightCy:(f.rightCy Y).pair (g.rightCy Y)=(P2.H.mass Y).toNNReal•f.pair g:=by
 apply ext_real_rect
 intro a b
 rw [measureReal_nnreal_smul_apply,pair_rect,pair_rect,Real.coe_toNNReal _ (mass_nonneg _),
  level_rightCy,level_rightCy, ← tensorCut_inf,size_tensorCut,size_cut_top]
lemma inner_rightCy:(f.rightCy Y).inner (g.rightCy Y)=P2.H.mass Y*f.inner g:=by
 rw [inner,inner,pair_rightCy,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,
  Real.coe_toNNReal _ (mass_nonneg _)]
variable {f} {Y}
lemma L2.rightCy (h:f.L2) (Y:A.C):(f.rightCy Y).L2:=by
 rw [L2,law_rightCy]
 exact MemLp.smul_measure h (ENNReal.coe_ne_top)
end
lemma pair_leftCy_rightCy (f:Score (Cut X)) (g:Score (Cut Y)):
  (f.leftCy Y).pair (g.rightCy X)=f.law.prod g.law:=by
 apply ext_real_rect
 intro a b
 rw [pair_rect,level_leftCy,level_rightCy, ← tensorCut_eq_inf,size_tensorCut,
  ← law_Ici, ← law_Ici]
 simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
lemma inner_leftCy_rightCy (f:Score (Cut X)) (g:Score (Cut Y)):
  (f.leftCy Y).inner (g.rightCy X)=f.trace*g.trace:=by
 rw [inner,pair_leftCy_rightCy]
 exact integral_prod_mul id id
variable {f f':Score (Cut X)} {g g':Score (Cut Y)}
lemma L2.boxtimes (hf:f.L2) (hg:g.L2):((BSD.P2.Score.boxtimes f g)).L2:=
 (hf.leftCy _).add (hg.rightCy _)
lemma inner_boxtimes_self (hf:f.L2) (hg:g.L2):
  ((BSD.P2.Score.boxtimes f g)).inner ((BSD.P2.Score.boxtimes f g))=P2.H.mass Y*f.inner f+P2.H.mass X*g.inner g+2*f.trace*g.trace:=by
 rw [boxtimes,inner_add_self (hf.leftCy _) (hg.rightCy _),inner_leftCy,inner_rightCy,
  inner_leftCy_rightCy,mul_assoc]
lemma inner_boxtimes (hf:f.L2) (hg:g.L2) (hf':f'.L2) (hg':g'.L2):
  ((BSD.P2.Score.boxtimes f g)).inner ((BSD.P2.Score.boxtimes f' g')) =
   P2.H.mass Y*f.inner f'+P2.H.mass X*g.inner g'+f.trace*g'.trace+f'.trace*g.trace:=by
 have h:=inner_add_self (hf.boxtimes hg) (hf'.boxtimes hg')
 rw [inner_boxtimes_self hf hg,inner_boxtimes_self hf' hg', ← boxtimes_add_add,
  inner_boxtimes_self (hf.add hf') (hg.add hg'),inner_add_self hf hf',inner_add_self hg hg',
  trace_add hf.l1 hf'.l1,trace_add hg.l1 hg'.l1] at h
 linear_combination -h/2
lemma d₂_boxtimes_sq (hf:f.L2) (hg:g.L2) (hf':f'.L2) (hg':g'.L2):
  ((BSD.P2.Score.boxtimes f g)).d₂ ((BSD.P2.Score.boxtimes f' g'))^2 =
   P2.H.mass Y*f.d₂ f'^2+P2.H.mass X*g.d₂ g'^2 +
   2*(f.trace-f'.trace)*(g.trace-g'.trace):=by
 rw [d₂_sq_inner (hf.boxtimes hg) (hf'.boxtimes hg'),d₂_sq_inner hf hf',d₂_sq_inner hg hg']
 rw [inner_boxtimes_self hf hg,inner_boxtimes_self hf' hg',inner_boxtimes hf hg hf' hg']
 ring
end CurveBSD.BSD.P2.Score
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
namespace Envelope
open Functor.LaxMonoidal
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  {s:Scheme D F}
  [MonoidalCategory G] [SymmetricCategory G] [TensorExact G]
  [F.Braided]
namespace Band
abbrev mul (A B:Band s):Band s where
 r:=A.r ⊗ B.r
 a:=D.mul A.a B.a
 g:=A.g ⊗ B.g
 m:=A.m ⊗ B.m
 i:=(A.i ⊗ₘ B.i) ≫ μ F A.r B.r
 q:=A.q ⊗ₘ B.q
variable (A B:Band s)
omit [Preadditive R] [HasBinaryBiproducts R] [MonoidalPreadditive R] [Length G] [F.Additive] in
lemma rectangle {X Y:R} (a:Subobject (F.obj X)) (b:Subobject (F.obj Y)):
  leftCut F Y a⊓rightCut F X b=(a.tensor b).push (μ F X Y):=by
 rw [Subobject.tensor_eq_inf,Subobject.push_inf,
  Subobject.tensor_top,Subobject.top_tensor]
 unfold leftCut rightCut
 rw [Subobject.image_comp,Subobject.image_comp]
 rfl
lemma mul_top:(A.mul B).lift ⊤=leftCut F _ (A.lift ⊤)⊓rightCut F _ (B.lift ⊤):=by
 dsimp only [mul]
 rw [rectangle,lift_top,lift_top,lift_top,Subobject.tensor_image]
 exact Subobject.image_comp ..
lemma mul_bot:
  (A.mul B).lift ⊥ =
  leftCut F _ (A.lift ⊥)⊓rightCut F _ (B.lift ⊤) ⊔
  leftCut F _ (A.lift ⊤)⊓rightCut F _ (B.lift ⊥):=by
 simp only [rectangle,lift,mul,Subobject.pull_bot,Subobject.pull_top]
 rw [Subobject.kernel_tensor,Subobject.push_comp,Subobject.push_sup,
  Subobject.push_tensor,Subobject.push_tensor,Subobject.push_sup]
lemma mul_tensor (u:Subobject A.g) (v:Subobject B.g):
  (A.mul B).lift (u.tensor v) =
  (A.mul B).lift ⊥⊔leftCut F _ (A.lift u)⊓rightCut F _ (B.lift v):=by
 simp only [rectangle,lift,mul,Subobject.pull_bot]
 rw [Subobject.pull_tensor,Subobject.push_sup,Subobject.push_comp,Subobject.push_comp,
  Subobject.push_tensor]
def orderIso:Subobject A.g ≃o Set.Icc (A.lift ⊥) (A.lift ⊤):=
 OrderIso.ofSurjective
  { toFun x:=⟨A.lift x,A.lift_mono bot_le,A.lift_mono le_top⟩
    inj':=fun _ _ h => A.lift_injective (congrArg Subtype.val h)
    map_rel_iff':=A.lift_le_lift _ _ }
  (fun y => by
   obtain ⟨x,e⟩:=(A.range_lift y).mpr y.property
   exact ⟨x,Subtype.ext e⟩)
end Band
namespace Interval
variable (A B:Interval s)
omit [MonoidalCategory G] [SymmetricCategory G] [TensorExact G] [F.Braided] in
lemma dg_iso [Fact (A.lift ⊥≤A.lift ⊤)]:
  A.dg.Iso ((s.degree A.a).interval A.bot A.top) A.orderIso where
 deg_eq _:=rfl
 size_eq x:=by
  rw [← dist_bot_eq_size, ← dist_bot_eq_size]
  exact A.lift_dist x ⊥
variable [hf:Fact s.Framed]
abbrev mul:Interval s where
 toBand:=A.toBand.mul B.toBand
 bot:=by
  have h:=hf.out A.a B.a
  rw [Band.mul_bot]
  exact ((h.l_rat A.bot).inf (h.r_rat B.top)).sup
   ((h.l_rat A.top).inf (h.r_rat B.bot))
 top:=by
  have h:=hf.out A.a B.a
  rw [Band.mul_top]
  exact (h.l_rat A.top).inf (h.r_rat B.top)
lemma frame [Length.Complete G]:
  Frame A.dg B.dg (A.mul B).dg (fun a => a.tensor ⊤) (fun b => Subobject.tensor ⊤ b):=by
 have (X:Interval s):Fact (X.lift ⊥≤X.lift ⊤):=⟨X.lift_mono bot_le⟩
 let h:=hf.out A.a B.a
 exact h.box_iso A.bot A.top B.bot B.top (A.mul B).bot (A.mul B).top
  (A.mul_bot _) (A.mul_top _)
  A.dg_iso B.dg_iso (A.mul B).dg_iso
  (fun _ => A.mul_tensor ..) (fun _ => A.mul_tensor ..)
lemma d_mul [Length.Complete G]:
  (A.mul B).d=A.d*len B.g+len A.g*B.d:=by
 simpa [d] using (A.frame B).val_top
section
omit [Fact s.Framed] [TensorExact G]
abbrev oneBand (s:Scheme D F):Band s where
 r:=𝟙_ R
 a:=D.one
 g:=𝟙_ G
 m:=𝟙_ G
 i:=ε F
 q:=𝟙 _
abbrev one (s:Scheme D F):Interval s where
 toBand:=oneBand s
 bot:=by
  dsimp only [Band.lift,oneBand]
  rw [Subobject.pull_id,Subobject.push_bot]
  exact Degree.rat_bot _
 top:=by
  rw [Band.lift_top]
  have w:Epi (oneBand s).i:=inferInstanceAs (Epi (ε F))
  rw [Subobject.image_eq_top_iff.mpr w]
  exact Degree.rat_top _
lemma strong_one:
  Strong (one s) (of s D.one) (Functor.Monoidal.εIso F):=by
 have:IsIso (one s).i:=inferInstanceAs (IsIso (ε F))
 apply strong_to_of
 exact Category.id_comp _
end
lemma strong_mul_of {X Y} (x:D.Mark X) (y:D.Mark Y):
  Strong ((of s x).mul (of s y)) (of s (D.mul x y)) (Functor.Monoidal.μIso F X Y):=by
 have:IsIso ((of s x).mul (of s y)).i:=by
  dsimp only [mul,Band.mul,of,Band.of]; rw [id_tensorHom_id,Category.id_comp]; infer_instance
 apply strong_to_of
 dsimp only [mul,Band.mul,of,Band.of]
 rfl
lemma strong_braid:
  Strong (A.mul B) (B.mul A) (β_ A.g B.g):=by
 refine ⟨_,β_ A.m B.m,D.braid A.a B.a,?_,?_⟩ <;> dsimp only [mul,Band.mul]
 · rw [Category.assoc,Functor.LaxBraided.braided,
    BraidedCategory.braiding_naturality_assoc]
 · exact BraidedCategory.braiding_naturality _ _
lemma strong_left:
  Strong ((one s).mul A) A (λ_ A.g):=by
 refine ⟨_,λ_ A.m,D.left A.a,?_,?_⟩ <;> dsimp only [mul,Band.mul,one,oneBand]
 · rw [Category.assoc,tensorHom_def',Category.assoc, ← left_unitality,leftUnitor_naturality]
 · rw [id_tensorHom,leftUnitor_naturality]
lemma strong_right:
  Strong (A.mul (one s)) A (ρ_ A.g):=by
 refine ⟨_,ρ_ A.m,D.right A.a,?_,?_⟩ <;> dsimp only [mul,Band.mul,one,oneBand]
 · rw [Category.assoc,tensorHom_def,Category.assoc, ← right_unitality,rightUnitor_naturality]
 · rw [tensorHom_id,rightUnitor_naturality]
variable (C:Interval s)
lemma strong_alpha:
  Strong ((A.mul B).mul C) (A.mul (B.mul C)) (α_ A.g B.g C.g):=by
 refine ⟨_,α_ A.m B.m C.m,D.alpha A.a B.a C.a,?_,?_⟩ <;> dsimp only [mul,Band.mul]
 · have e:((A.i ⊗ₘ B.i) ≫ μ F _ _) ⊗ₘ C.i =
     ((A.i ⊗ₘ B.i) ⊗ₘ C.i) ≫ μ F _ _ ▷ _:=by
    rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.comp_id]
   have g:A.i ⊗ₘ ((B.i ⊗ₘ C.i) ≫ μ F _ _) =
     (A.i ⊗ₘ B.i ⊗ₘ C.i) ≫ _ ◁ μ F _ _:=by
    rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.comp_id]
   rw [e,g]
   simp only [Category.assoc]
   rw [Functor.LaxMonoidal.associativity,associator_naturality_assoc]
 · exact associator_naturality _ _ _
section Dist
noncomputable local instance projection1670L219p1:BsdAux.TypeOf (@preservesBinaryBiproduct_of_preservesBiproduct) := @preservesBinaryBiproduct_of_preservesBiproduct
variable {P:Type*} [Category* P] [Preadditive P] [HasBinaryBiproducts P]
 [MonoidalCategory P] [MonoidalPreadditive P] (X Y Z:P)
def distrib:(X ⊞ Y) ⊗ Z ≅ (X ⊗ Z) ⊞ (Y ⊗ Z):=(tensorRight Z).mapBiprod _ _
lemma distrib_fst:(distrib X Y Z).hom ≫ biprod.fst=biprod.fst ▷ Z:=by
 exact (show ((tensorRight Z).mapBiprod X Y).hom ≫ biprod.fst =
  (tensorRight Z).map biprod.fst by rw [Functor.mapBiprod_hom,biprod.lift_fst])
lemma distrib_snd:(distrib X Y Z).hom ≫ biprod.snd=biprod.snd ▷ Z:=by
 exact (show ((tensorRight Z).mapBiprod X Y).hom ≫ biprod.snd =
  (tensorRight Z).map biprod.snd by rw [Functor.mapBiprod_hom,biprod.lift_snd])
end Dist
section Pack
noncomputable local instance projection1670L238p1:BsdAux.TypeOf (@preservesBinaryBiproduct_of_preservesBiproduct) := @preservesBinaryBiproduct_of_preservesBiproduct
omit [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R] [Length G]
 [MonoidalCategory G] [SymmetricCategory G] [TensorExact G] [F.Braided] [Fact s.Framed]
variable {X Y:R} {U V:G} (i:U ⟶ F.obj X) (j:V ⟶ F.obj Y)
lemma pack_fst:pack F i j ≫ F.map biprod.fst=biprod.fst ≫ i:=by
 ext <;> simp [pack, ← Functor.map_comp]
lemma pack_snd:pack F i j ≫ F.map biprod.snd=biprod.snd ≫ j:=by
 ext <;> simp [pack, ← Functor.map_comp]
lemma pack_ext {f g:U ⟶ F.obj (X ⊞ Y)}
  (h:f ≫ F.map biprod.fst=g ≫ F.map biprod.fst)
  (k:f ≫ F.map biprod.snd=g ≫ F.map biprod.snd):
  f=g:=by
 rw [← cancel_mono (F.mapBiprod X Y).hom,F.mapBiprod_hom]
 ext <;> simp [h,k]
end Pack
section
omit [Abelian G] [Length G] [SymmetricCategory G] [TensorExact G]
lemma tensor_slide {U V U' V' W W':G} {i:U ⟶ V} {j:U' ⟶ V'}
  {u:U ⟶ U'} {v:V ⟶ V'} (h:i ≫ v=u ≫ j) (k:W ⟶ W'):
  (i ⊗ₘ k) ≫ v ▷ W'=u ▷ W ≫ (j ⊗ₘ k):=by
 rw [← tensorHom_id, ← tensorHom_id,
  tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,h,Category.id_comp,Category.comp_id]
lemma tensor_slide_assoc {U V U' V' W W':G} {i:U ⟶ V} {j:U' ⟶ V'} {u:U ⟶ U'} {v:V ⟶ V'} (h:i ≫ v=u ≫ j) (k:W ⟶ W')
  {BXZ} (BXw:_ ⟶ BXZ):
  (i ⊗ₘ k) ≫ v ▷ W' ≫ BXw=u ▷ W ≫ (j ⊗ₘ k) ≫ BXw:=by
 apply BX.Follow.two
 apply tensor_slide <;> assumption
end
lemma strong_distrib:
  Strong ((A.add B).mul C) ((A.mul C).add (B.mul C)) (distrib A.g B.g C.g):=by
 refine ⟨distrib A.r B.r C.r,distrib A.m B.m C.m,D.distrib A.a B.a C.a,?_,?_⟩ <;>
  dsimp only [mul,Band.mul,add,Band.add]
 · apply pack_ext
   · rw [Category.assoc, ← F.map_comp,distrib_fst,Category.assoc,
      ← μ_natural_left,tensor_slide_assoc (pack_fst _ _),
      Category.assoc,pack_fst]
     rw [← distrib_fst,Category.assoc]
   · rw [Category.assoc, ← F.map_comp,distrib_snd,Category.assoc,
      ← μ_natural_left,tensor_slide_assoc (pack_snd _ _),
      Category.assoc,pack_snd]
     rw [← distrib_snd,Category.assoc]
 · ext
   · rw [Category.assoc,distrib_fst,tensor_slide (biprod.map_fst _ _),
      Category.assoc,biprod.map_fst, ← distrib_fst,Category.assoc]
   · rw [Category.assoc,distrib_snd,tensor_slide (biprod.map_snd _ _),
      Category.assoc,biprod.map_snd, ← distrib_snd,Category.assoc]
omit [Length G] [SymmetricCategory G] in
lemma distrib_graph {X Y:G} (f:X ⟶ Y) (Z:G):
  ((graphSub f).tensor (⊤:Subobject Z)).push (distrib X Y Z).hom=graphSub (f ▷ Z):=by
 have e:imageSubobject (𝟙 Z)=⊤:=Subobject.image_eq_top_iff.mpr inferInstance
 rw [graphSub_eq_image, ← e,Subobject.tensor_image,
  tensorHom_id, ← Subobject.image_comp,graphSub_eq_image]
 congr 1
 ext
 · rw [Category.assoc,distrib_fst, ← comp_whiskerRight]
   simp [graphIncl]
 · rw [Category.assoc,distrib_snd, ← comp_whiskerRight]
   simp [graphIncl]
variable [Length.Complete G]
lemma l_rat {x} (hx:A.dg.Rat x):(A.mul B).dg.Rat (x.tensor ⊤):=(A.frame B).l_rat hx
lemma l_val {x} (hx:A.dg.Rat x):
  (A.mul B).dg.val (x.tensor ⊤)=A.dg.val x*len B.g+size x*B.d:=by
 rw [← size_top]
 exact (A.frame B).val_l hx
variable {A B} {f:A.g ⟶ B.g}
lemma Integral.whiskerRight (hf:Integral A B f):
  Integral (A.mul C) (B.mul C) (f ▷ C.g):=by
 have d:(A.add B).dg (graphSub f) = ↑A.d:=hf.dg_graph.trans A.coe_d.symm
 have r:(A.add B).dg.Rat (graphSub f):=by rw [Degree.Rat,d]; simp
 have v:(A.add B).dg.val (graphSub f)=A.d:=WithBot.coe_eq_coe.mp (r.coe.trans d)
 have s':size (graphSub f)=len A.g:=size_mk (graphIncl f)
 rw [Integral, ← distrib_graph,(A.strong_distrib B C).push, ← (l_rat _ C r).coe,
  l_val _ C r,v,s', ← d_mul,coe_d]
lemma Integral.whiskerLeft (hf:Integral A B f):
  Integral (C.mul A) (C.mul B) (C.g ◁ f):=by
 have e:C.g ◁ f=(β_ C.g A.g).hom ≫ f ▷ C.g ≫ (β_ C.g B.g).inv:=by
  rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right,Category.assoc,
   Iso.hom_inv_id,Category.comp_id]
 rw [e]
 exact (C.strong_braid A).integral.comp
  ((hf.whiskerRight C).comp (C.strong_braid B).integral_inv)
lemma Integral.tensor {C D':Interval s} {g:C.g ⟶ D'.g}
  (hf:Integral A B f) (hg:Integral C D' g):
  Integral (A.mul C) (B.mul D') (f ⊗ₘ g):=by
 rw [tensorHom_def]
 exact (hf.whiskerRight C).comp (hg.whiskerLeft B)
abbrev mulRaw:MonoidalCategoryStruct (Interval s) where
 tensorObj A B:=A.mul B
 tensorUnit:=one s
 associator A B C:=(A.strong_alpha B C).iso
 leftUnitor A:=A.strong_left.iso
 rightUnitor A:=A.strong_right.iso
 whiskerLeft C _ _ f:=⟨C.g ◁ f.1,Integral.whiskerLeft C f.2⟩
 whiskerRight f C:=⟨f.1 ▷ C.g,Integral.whiskerRight C f.2⟩
 tensorHom f g:=⟨f.1 ⊗ₘ g.1,Integral.tensor f.2 g.2⟩
instance:MonoidalCategory (Interval s) where
 toMonoidalCategoryStruct:=mulRaw
 tensorHom_def f g:=Subtype.ext (tensorHom_def f.1 g.1)
 id_tensorHom_id X Y:=Subtype.ext (id_tensorHom_id X.g Y.g)
 tensorHom_comp_tensorHom f g i j:=
  Subtype.ext (tensorHom_comp_tensorHom f.1 g.1 i.1 j.1)
 whiskerLeft_id X Y:=
  Subtype.ext (whiskerLeft_id X.g Y.g)
 id_whiskerRight X Y:=
  Subtype.ext (id_whiskerRight X.g Y.g)
 associator_naturality f g h:=
  Subtype.ext (associator_naturality f.1 g.1 h.1)
 leftUnitor_naturality f:=
  Subtype.ext (leftUnitor_naturality f.1)
 rightUnitor_naturality f:=
  Subtype.ext (rightUnitor_naturality f.1)
 pentagon W X Y Z:=
  Subtype.ext (pentagon W.g X.g Y.g Z.g)
 triangle X Y:=
  Subtype.ext (triangle X.g Y.g)
open BraidedCategory SymmetricCategory in
instance:SymmetricCategory (Interval s) where
 braiding A B:=(A.strong_braid B).iso
 braiding_naturality_right X _ _ f:=
  Subtype.ext (braiding_naturality_right X.g f.1)
 braiding_naturality_left f X:=
  Subtype.ext (braiding_naturality_left f.1 X.g)
 hexagon_forward X Y Z:=
  Subtype.ext (hexagon_forward X.g Y.g Z.g)
 hexagon_reverse X Y Z:=
  Subtype.ext (hexagon_reverse X.g Y.g Z.g)
 symmetry X Y:=
  Subtype.ext (symmetry X.g Y.g)
open MonoidalPreadditive in
instance:MonoidalPreadditive (Interval s) :=
 { whiskerLeft_zero {X Y Z}:=
    Subtype.ext (whiskerLeft_zero (X:=X.g) (Y:=Y.g) (Z:=Z.g))
 , zero_whiskerRight {X Y Z}:=
    Subtype.ext (zero_whiskerRight (X:=X.g) (Y:=Y.g) (Z:=Z.g))
 , whiskerLeft_add {X _ _} f g:=
    Subtype.ext (whiskerLeft_add (X:=X.g) f.1 g.1)
 , add_whiskerRight {X _ _} f g:=
    Subtype.ext (add_whiskerRight (X:=X.g) f.1 g.1) }
def genericCore (s:Scheme D F) [Fact s.Framed]:(generic s).CoreMonoidal where
 εIso:=Iso.refl _
 μIso _ _:=Iso.refl _
 μIso_hom_natural_left f X:=(Category.comp_id (f.1 ▷ X.g)).trans (Category.id_comp _).symm
 μIso_hom_natural_right X f:=(Category.comp_id (X.g ◁ f.1)).trans (Category.id_comp _).symm
 associativity X Y Z:=by
  change 𝟙 (X.g ⊗ Y.g) ▷ Z.g ≫ 𝟙 _ ≫ (α_ X.g Y.g Z.g).hom =
   (α_ X.g Y.g Z.g).hom ≫ X.g ◁ 𝟙 (Y.g ⊗ Z.g) ≫ 𝟙 _
  simp
 left_unitality X:=by
  change (λ_ X.g).hom=𝟙 (𝟙_ G) ▷ X.g ≫ 𝟙 _ ≫ (λ_ X.g).hom
  simp
 right_unitality X:=by
  change (ρ_ X.g).hom=X.g ◁ 𝟙 (𝟙_ G) ≫ 𝟙 _ ≫ (ρ_ X.g).hom
  simp
instance:(generic s).Braided where
 toMonoidal:=(genericCore s).toMonoidal
 braided X Y:=
  (Category.id_comp (β_ X.g Y.g).hom).trans (Category.comp_id _).symm
end Interval
end Envelope
end BSD.H.Bundles
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory BSD.SharedCat
variable {A:Arith} {X:A.C}
variable {S T L U:Subobject X}
namespace Depth
variable [Bundle X] (d:Depth A)
lemma subchi_onSub (S:Subobject X) (b:ℝ):
  subchi (d.onSub S) b=subchi S (b-d.cost):=by
 simp only [subchi,chi, ← subdeg.eq_1,subdeg_onSub,mass_onSub]
 ring
lemma H0_onSub (S:Subobject X) (b:ℝ):
  H0 (d.onSub S:A.C) b=H0 (S:A.C) (b-d.cost):=by
 apply le_antisymm
 · refine H0_sub_le_of_le fun T hT ↦ ?_
   obtain ⟨U,rfl⟩:=d.exists_onSub_eq (hT.trans (d.onSub_le_down S))
   rw [subchi_onSub]
   exact subchi_le_H0_sub (d.onSub_le_onSub_iff.mp hT) _
 · refine H0_sub_le_of_le fun T hT ↦ ?_
   rw [← subchi_onSub]
   exact subchi_le_H0_sub (d.onSub_mono hT) _
lemma H1_onSub (S:Subobject X) (b:ℝ):
  H1 (d.onSub S:A.C) b=H1 (S:A.C) (b-d.cost):=by
 rw [H1,H1,H0_onSub]
 exact congrArg _ (d.subchi_onSub S b)
lemma H0_onSub_grade (h:S≤T) (b:ℝ):
  H0 ((d.onSub S).grade (d.onSub T)) b=H0 (S.grade T) (b-d.cost):=by
 apply le_antisymm
 · refine H0_grade_le (d.onSub_mono h) fun R l u ↦ ?_
   obtain ⟨R,rfl⟩:=d.exists_onSub_eq (u.trans (d.onSub_le_down T))
   rw [subchi_onSub,subchi_onSub]
   exact subchi_le_H0_grade (d.onSub_le_onSub_iff.mp l) (d.onSub_le_onSub_iff.mp u) _
 · refine H0_grade_le h fun R l u ↦ ?_
   rw [← subchi_onSub, ← subchi_onSub]
   exact subchi_le_H0_grade (d.onSub_mono l) (d.onSub_mono u) _
variable (X)
lemma H0_down (b:ℝ):
  H0 (d.down X:A.C) b=H0 X (b-d.cost):=by
 rw [← onSub_top,H0_onSub,H0_iso (asIso (⊤:Subobject X).arrow)]
lemma H1_down (b:ℝ):
  H1 (d.down X:A.C) b=H1 X (b-d.cost):=by
 rw [← onSub_top,H1_onSub,H1_iso (asIso (⊤:Subobject X).arrow)]
end Depth
lemma subchi_mono_of_lift (h:S≤T) (g:liftCut T≤liftCut S) (b:ℝ):
  subchi S b ≤ subchi T b := by
 simp only [subchi,chi, ← size_liftCut,g.antisymm (liftCut_mono h)]
 gcongr
 exact subdeg_le h ((liftCut_mono h).antisymm g)
lemma subchi_le_H1_sub (h:S≤T) (b:ℝ):
  subchi S b-subchi T b≤H1 (T:A.C) b:=
 sub_le_sub_right (subchi_le_H0_sub h _) _
lemma H1_grade_le_sub (h:L≤U) (u:T≤U)
  (gen:liftCut U≤liftCut L⊔liftCut T) (b:ℝ):
  H1 (L.grade U) b≤H1 (T:A.C) b:=by
 apply H1_grade_le h
 intro R hR kR
 have m:=subchi_mono_of_lift (sup_le kR u)
  (by rw [liftCut_sup]; exact gen.trans (sup_le_sup_right (liftCut_mono hR) _)) b
 linarith only [m,subchi_modular R T b,subchi_le_H1_sub (S:=R⊓T) inf_le_right b]
lemma H1_sub_le_sub (u:T≤U) (gen:liftCut U≤liftCut T) (b:ℝ):
  H1 (U:A.C) b≤H1 (T:A.C) b:=by
 rw [H1,sub_le_iff_le_add]
 apply H0_sub_le_of_le
 intro R kR
 have m:=subchi_mono_of_lift (sup_le kR u) (gen.trans (liftCut_mono le_sup_right)) b
 change subchi R b≤_+subchi U b
 linarith only [m,subchi_modular R T b,subchi_le_H1_sub (S:=R⊓T) inf_le_right b]
end CurveBSD.BSD.P2.H
end
section
open Filter
namespace CurveBSD
open Filter Topology Set
namespace BSD.P2.Edges.Opp.Stage
open SharedCat
open MeasureTheory
def Cell (p:Profile):=
 ∃ (c:TimeCell) (h:ℝ) (z:TimeAxis),p=(h•c.openProfile).right z
lemma Cell.right {p:Profile} (h:Cell p) (z:TimeAxis):Cell (p.right z):=by
 obtain ⟨_,_,_,rfl⟩:=h
 exact ⟨_,_,_,Profile.right_right ..⟩
variable {O:H.Arith} (S:Stage O)
structure Panel (p:Profile) (r:ℝ) where
 f:Profile
 g:Profile
 hf:f.Phase S.F
 hg:g.Phase S.F
 small_f:f.mu<r
 small_g:g.mu<r
 left_cell:Cell f
 right_cell:Cell g
 slack : ∃ q:Profile,q.Lsc∧q≤p∧q =ᵐ[volume] p∧q.StrictPair f g
def panel (a b:ℝ) {p:Profile} {r:ℝ} (m:S.Panel p r):
  Cut ((pair (S.T a) (S.T b))):=(rect (S.slot a m.f) (S.slot b m.g))
def Panel.right {S:Stage O} {p:Profile} {r:ℝ}
  (m:S.Panel p r) (z:TimeAxis):S.Panel p r where
 f:=m.f.right z
 g:=m.g.right z
 hf:=m.hf.right z
 hg:=m.hg.right z
 small_f:=by simpa using m.small_f
 small_g:=by simpa using m.small_g
 left_cell:=m.left_cell.right z
 right_cell:=m.right_cell.right z
 slack:=by
  obtain ⟨q,h,e,g,s⟩:=m.slack
  refine ⟨q,h,e,g,fun x y hx hy => ?_⟩
  have k:=s (x*z⁻¹) (y*z⁻¹) hx hy
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right,
   TimeType.mul_R,TimeType.mul_R] at k
  apply lt_of_mul_lt_mul_left _ (TimeType.R_pos z⁻¹).le
  rw [Profile.right_apply,Profile.right_apply]
  linear_combination k
variable [S.Laws]
variable {S} in
lemma Panel.le {p:Profile} {r:ℝ} (m:S.Panel p r) (a b:ℝ):
  (rect (S.slot a m.f) (S.slot b m.g))≤S.tri a b p:=by
 obtain ⟨q,h,e,g,s⟩:=m.slack
 rw [← S.tri_congr _ _ h.nonneg (h.nonneg.trans e) g]
 exact S.rect_le_tri _ _ h m.hf.basic m.hg.basic s.testPair
lemma shift_panel {p:Profile} {r:ℝ}
  (a b:ℝ) (m:S.Panel p r) (z:TimeAxis):
  S.Shift z (S.panel a b m) (S.panel a b (m.right z)):=
 (S.shift_slot z a m.hf).rect (S.shift_slot z b m.hg)
private structure Tiny (U:Set S.F.Time) (h r:ℝ) (f:Profile):Prop where
 phase:f.Phase S.F
 cell:Cell f
 small:f.mu<r
 region (z:TimeAxis):0<f z → f z=h∧S.F.resTime z∈U
omit [S.Laws] in
private lemma tiny_near {U:Set S.F.Time} (ho:IsOpen U) {x:TimeAxis}
  (hx:S.F.resTime x∈U) {h r:ℝ} (hh:0<h) (hr:0<r):
  ∃ f,Tiny S U h r f ∧ ∀ᶠ z in 𝓝 x,f z=h:=by
 let g:=S.F.res x.g
 have hm:{t:ℝ | (⟨t,g⟩:S.F.Time)∈U}∈𝓝 x.t:=
  (ho.preimage (TimeType.continuous_mk continuous_id' continuous_const)).mem_nhds hx
 obtain ⟨δ,hδ,hδ'⟩:=Metric.mem_nhds_iff.mp hm
 have hD:(0:ℝ)<S.F.degree:=Nat.cast_pos.mpr S.F.degree_pos
 obtain ⟨e,he,he'⟩:=exists_between (lt_min hδ (show 0<r*S.F.degree/(2*h) by positivity))
 let c:TimeCell:=⟨S.F,g,x.t-e,x.t+e,by linarith only [he]⟩
 have hc:c.openProfile.Phase S.F:=
  ⟨c.openProfile_nonneg,c.compact_openProfile,c.atLevel_openProfile,c.bv_openProfile⟩
 refine ⟨h•c.openProfile,⟨hc.smul hh.le,⟨c,h,1,by simp⟩, ?_, ?_⟩, ?_⟩
 · rw [Profile.mu_smul,c.mu_openProfile]
   change h*((x.t+e-(x.t-e))/_)<r
   rw [← mul_div_assoc,div_lt_iff₀ hD]
   have:=(lt_div_iff₀ (mul_pos (by norm_num) hh)).mp (lt_min_iff.mp he').2
   linarith only [this]
 · intro z
   rw [Profile.smul_apply,c.openProfile_apply]
   by_cases hz:z∈interior c.set
   · rw [indicator_of_mem hz,Pi.one_apply,mul_one]
     rw [c.interior_set] at hz
     obtain ⟨⟨ha,hb⟩,hg⟩:(x.t-e<z.t∧z.t<x.t+e)∧S.F.res z.g=g:=hz
     have ht:z.t∈Metric.ball x.t δ:=by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [(lt_min_iff.mp he').1]
     exact fun _ => ⟨rfl,(show S.F.resTime z=⟨z.t,g⟩ from
      TimeType.ext rfl hg).symm ▸ (show (⟨z.t,g⟩:S.F.Time)∈U from hδ' ht)⟩
   · rw [indicator_of_notMem hz,mul_zero]
     exact fun h => (lt_irrefl _ h).elim
 · have hx:x∈interior c.set:=by
    rw [c.interior_set]
    exact ⟨⟨sub_lt_self _ he,lt_add_of_pos_right _ he⟩,rfl⟩
   filter_upwards [isOpen_interior.mem_nhds hx] with z hz
   rw [Profile.smul_apply,c.openProfile_apply_of_mem hz,mul_one]
private lemma tiny_induction {f:Profile} (hf:f.IsPacket)
  {h:ℝ} (hh:0<h) (he : ∀ z,f z≠0 → f z=h)
  {U:Set S.F.Time} (ho:IsOpen U) (hs:S.F.resTime '' {z | f z≠0}⊆U)
  {r:ℝ} (hr:0<r) (a:ℝ) (P:Cut (S.T a) → Prop)
  (bot:P ⊥) (mono : ∀ ⦃x y⦄,x≤y → P y → P x)
  (sup : ∀ ⦃x y⦄,P x → P y → P (x⊔y))
  (tiny : ∀ g,Tiny S U h r g → P (S.slot a g)):P (S.slot a f):=by
 let Q (s:Set TimeAxis):Prop := ∃ p:Profile,0≤p∧P (S.slot a p) ∧ ∀ z∈s,h≤p z
 suffices hall:Q {z | f z≠0} by
  obtain ⟨p,hp,hP,h⟩:=hall
  refine mono (S.slot_mono _ hf.basic.nonneg ?_) hP
  intro z
  by_cases hz:f z=0
  · rw [hz]; exact hp _
  · rw [he _ hz]; exact h _ hz
 refine hf.compact.induction_on (p:=Q) ?_ ?_ ?_ ?_
 · exact ⟨0,le_rfl,by rwa [S.slot_zero],by simp⟩
 · rintro _ _ k ⟨p,hp,hP,h⟩
   exact ⟨p,hp,hP,fun _ hz => h _ (k hz)⟩
 · rintro _ _ ⟨p,hp,hP,h⟩ ⟨q,hq,hQ,k⟩
   refine ⟨p⊔q,hp.trans le_sup_left, ?_, ?_⟩
   · rw [S.slot_sup _ hp hq]
     exact sup hP hQ
   · rintro z (hz|hz)
     · exact (h _ hz).trans (le_max_left _ _)
     · exact (k _ hz).trans (le_max_right _ _)
 · intro z hz
   obtain ⟨p,hp,he⟩:=tiny_near S ho (hs (mem_image_of_mem _ hz)) hh hr
   exact ⟨_,mem_nhdsWithin_of_mem_nhds he,p,hp.phase.nonneg,tiny p hp,fun _ h => h.ge⟩
lemma panel_gen {p:Profile} (hp:p.Phase S.F) {r:ℝ} (hr:0<r) (a b:ℝ):
  (⨆ m:S.Panel p r,S.panel a b m)=S.tri a b p:=by
 refine le_antisymm (iSup_le fun m => m.le a b) ?_
 obtain ⟨q,hq,hF,qp,he⟩:=hp.exists_lower
 have he' (a b:ℝ):=S.tri_congr a b hq.nonneg hp.nonneg he
 rw [← he' a b]
 refine S.tri_gen hq hF ?_
 intro f g _ _ hf hg h
 obtain ⟨c,hc,ef⟩:=hf.height
 obtain ⟨d,hd,eg⟩:=hg.height
 let fn (xy:S.F.Time×S.F.Time):=
  -(xy.1.R*c+xy.2.R*d)+xy.2.R*q.down S.F (xy.2*xy.1⁻¹)
 have hfn:LowerSemicontinuous fn:=
  Continuous.lowerSemicontinuous (show Continuous (fun xy:S.F.Time×S.F.Time =>
    -(xy.1.R*c+xy.2.R*d)) from
   (((TimeType.continuous_R.comp continuous_fst).mul continuous_const).add
    ((TimeType.continuous_R.comp continuous_snd).mul continuous_const)).neg) |>.add
   (Profile.lsc_mul_left (TimeType.continuous_R.comp continuous_snd) (fun _ => TimeType.R_pos _)
    ((hq.down _).comp (continuous_snd.mul continuous_fst.inv)))
 have iff (x y:TimeAxis):
   (S.F.resTime x,S.F.resTime y)∈fn ⁻¹' Ioi 0 ↔
   x.R*c+y.R*d<y.R*q (y*x⁻¹):=by
  rw [mem_preimage,mem_Ioi]
  dsimp only [fn]
  rw [← map_inv, ← map_mul,hF.down_resTime,Level.resTime_R,Level.resTime_R,
   ← sub_eq_neg_add,sub_pos]
 have ht:(S.F.resTime '' {z | f z≠0}) ×ˢ (S.F.resTime '' {z | g z≠0}) ⊆
   fn ⁻¹' Ioi 0:=by
  rintro ⟨_,_⟩ ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩
  rw [iff, ← ef x hx, ← eg y hy]
  exact h x y (by rwa [ef x hx]) (by rwa [eg y hy])
 obtain ⟨U,V,hU,hV,hs,ht,k⟩:=generalized_tube_lemma
  (hf.compact.image S.F.continuous_resTime) (hg.compact.image S.F.continuous_resTime)
  (hfn.isOpen_preimage 0) ht
 let z := ⨆ m:S.Panel p r,S.panel a b m
 refine S.tiny_induction hf hc ef hU hs hr a (fun x => (rect x (S.slot b g))≤z)
  (by simp) (fun _ _ h => le_trans (rect_mono h le_rfl)) ?_ ?_
 · intro _ _ h i; rw [sup_rect]; exact sup_le h i
 intro f hf
 refine S.tiny_induction hg hd eg hV ht hr b (fun y => (rect (S.slot a f) y)≤z)
  (by simp) (fun _ _ h => le_trans (rect_mono le_rfl h)) ?_ ?_
 · intro _ _ h i; rw [rect_sup]; exact sup_le h i
 intro g hg
 refine le_iSup (S.panel a b) ⟨f,g,hf.phase,hg.phase,hf.small,hg.small,
  hf.cell,hg.cell,⟨q,hq,qp,he,?_⟩⟩
 intro x y hx hy
 rw [(hf.region _ hx).1,(hg.region _ hy).1]
 exact (iff x y).mp (k ⟨(hf.region _ hx).2,(hg.region _ hy).2⟩)
end BSD.P2.Edges.Opp.Stage
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
namespace BSD.CAT.Zoom
open H2
variable {X:Type*} {r:ℝ}
lemma factor_of_pos (h:0<r):factor r=r:=ite_eq_left h
lemma ext {x y:Zoom r X} (h:x.val=y.val):x=y:=congrArg Zoom.mk h
instance [Zero X]:Zero (Zoom r X):=⟨⟨0⟩⟩
@[simp] theorem val_zero [Zero X]:(0:Zoom r X).val=0:=rfl
instance [MetricSpace X] [CAT0 X] [Zero X] [IsCone X]:IsCone (Zoom r X) where
 exists_dilations:=by
  refine ⟨fun t x => ⟨scale t x.1⟩, ?_⟩
  constructor
  · exact fun x => ext (scale_zero x.1)
  · exact fun x => ext (scale_one x.1)
  · intro x s t hs ht
    rw [dist_def,dist_def]
    simp [ray_scale x.1 hs ht,mul_left_comm]
  · intro t ht x y
    rw [dist_def,dist_def]
    simp [dist_scale_scale ht,mul_left_comm]
variable [Lattice X]
instance:Lattice (Zoom r X):=by
 letI:Max (Zoom r X):=⟨fun x y => ⟨x.1⊔y.1⟩⟩
 letI:Min (Zoom r X):=⟨fun x y => ⟨x.1⊓y.1⟩⟩
 letI:LE (Zoom r X):=⟨fun x y => x.1≤y.1⟩
 letI:LT (Zoom r X):=⟨fun x y => x.1<y.1⟩
 exact Function.Injective.lattice val (fun _ _ => ext) Iff.rfl Iff.rfl
  (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] theorem val_sup (x y:Zoom r X):(x⊔y).1=x.1⊔y.1:=rfl
@[simp] theorem val_inf (x y:Zoom r X):(x⊓y).1=x.1⊓y.1:=rfl
variable [Shifted X]
instance:Shifted (Zoom r X) where
 mass:=mass X
 vol x:=factor r*vol x.1
 shift t x:=⟨shift (t/factor r) x.1⟩
 mass_nonneg:=mass_nonneg
 vol_mono _ _ h:=mul_le_mul_of_nonneg_left (vol_mono h) (factor_pos _).le
 vol_modular x y:=by rw [val_inf,val_sup, ←mul_add,vol_modular,mul_add]
 shift_zero x:=ext (by simp)
 shift_shift s t x:=ext (by simp [add_div])
 vol_shift t x:=by simp [mul_add, ←mul_assoc,mul_div_cancel₀ _ (factor_pos r).ne']
 shift_mono {s t x y} h k:=shift_mono (x:=x.1) (y:=y.1)
  (div_le_div_of_nonneg_right h (factor_pos r).le) k
@[simp] theorem val_shift (t) (x:Zoom r X):
  (shift t x).1=shift (t/factor r) x.1:=rfl
lemma vol_def (x:Zoom r X):vol x=factor r*vol x.1:=rfl
instance [Zero X] [Based X]:Based (Zoom r X) where
 vol_zero:=by simp [vol_def]
instance [MetricSpace X] [Loose X]:Loose (Zoom r X) where
 dist_sq_sort x y z w:=by
  simp only [dist_def,mul_pow,val_sup,val_inf, ←mul_add]
  exact mul_le_mul_of_nonneg_left (dist_sq_sort ..) (sq_nonneg _)
 dist_sq_shift t x y:=by
  rw [dist_def,dist_def,val_shift,mul_pow,dist_sq_shift,vol_def,vol_def]
  change _=_+_*mass X
  have:=factor_pos r
  field_simp
end BSD.CAT.Zoom
open CategoryTheory MonoidalCategory
namespace BSD.H2
open CAT Zoom
variable {G:Rig} {A B C:G}
namespace Raw
def zoom (X:Raw G) (r:ℝ):Raw G where
 pt A:=Zoom r (X.pt A)
 act e x:=⟨(BSD.H2.Device.act _ e x.1)⟩
 ten x y:=⟨(BSD.H2.Device.ten _ x.1 y.1)⟩
 blk s x y:=⟨(BSD.H2.Raw.blk _ s x.1 y.1)⟩
 proj s z:=⟨(BSD.H2.Raw.proj _) s z.1⟩
 restr s z:=⟨(BSD.H2.Raw.restr _) s z.1⟩
 act_refl x:=Zoom.ext (X.act_refl x.1)
 act_trans e f x:=Zoom.ext (X.act_trans e f x.1)
 dist_act e x y:=congrArg (Zoom.factor r * ·) (X.dist_act e x.1 y.1)
 dist_ten_left x y z:=congrArg (Zoom.factor r * ·) (X.dist_ten_left x.1 y.1 z.1)
 dist_ten_right x y z:=congrArg (Zoom.factor r * ·) (X.dist_ten_right x.1 y.1 z.1)
 act_tensor e f x y:=Zoom.ext (X.act_tensor e f x.1 y.1)
 act_assoc x y z:=Zoom.ext (X.act_assoc x.1 y.1 z.1)
 act_braid x y:=Zoom.ext (X.act_braid x.1 y.1)
 mass_eq A:=X.mass_eq A
 act_zero e:=Zoom.ext (X.act_zero e)
 act_sup e x y:=Zoom.ext (X.act_sup e x.1 y.1)
 act_shift e t x:=Zoom.ext (X.act_shift e (_/Zoom.factor r) x.1)
 ten_zero_zero A B:=Zoom.ext (X.ten_zero_zero A B)
 sup_ten x y z:=Zoom.ext (X.sup_ten x.1 y.1 z.1)
 inf_ten x y z:=Zoom.ext (X.inf_ten x.1 y.1 z.1)
 shift_ten t x y:=Zoom.ext (X.shift_ten (_/Zoom.factor r) x.1 y.1)
 blk_zero s:=Zoom.ext (X.blk_zero s)
 blk_sup s x y z w:=Zoom.ext (X.blk_sup s x.1 y.1 z.1 w.1)
 blk_inf s x y z w:=Zoom.ext (X.blk_inf s x.1 y.1 z.1 w.1)
 blk_shift s t x y:=Zoom.ext (X.blk_shift s (_/Zoom.factor r) x.1 y.1)
 dist_blk_sq s x y z w:=by
  rw [dist_def,dist_def,dist_def]
  change (Zoom.factor r*dist (BSD.H2.Raw.blk _ s x.1 y.1) (BSD.H2.Raw.blk _ s z.1 w.1))^2=_
  rw [mul_pow,dist_blk_sq]
  ring
 blk_swap s x y:=Zoom.ext (X.blk_swap s x.1 y.1)
 blk_assoc s l r x y z:=Zoom.ext (X.blk_assoc s l r x.1 y.1 z.1)
 act_mapIso_blk s t e f x y:=Zoom.ext (X.act_mapIso_blk s t e f x.1 y.1)
 blk_ten s x y z:=Zoom.ext (X.blk_ten s x.1 y.1 z.1)
 shear_id s x y h:=Zoom.ext (X.shear_id s (x:=x.1) (y:=y.1) h)
 le_upper s z:=X.le_upper s z.1
 upper_le s z x:=X.upper_le s z.1 x.1
 lower_le s z:=X.lower_le s z.1
 le_lower s z y:=X.le_lower s z.1 y.1
variable (X:Raw G) {r c:ℝ}
def zoomEmb (h:factor r=c):X.Embedding (X.zoom r) (𝟭 G) c where
 pos:=h ▸ factor_pos r
 map x:=⟨x⟩
 dist_map x y:=congrArg (· * dist x y) h
 map_zero _:=rfl
 map_sup _ _:=rfl
 map_inf _ _:=rfl
 map_shift t x:=by
  apply Zoom.ext
  change shift t x=shift (_/factor r) x
  rw [←h,mul_div_cancel_left₀ _ (factor_pos _).ne']
 map_act _ _:=rfl
 map_ten _ _:=((X.zoom r).act_refl _).symm
 map_blk _ _ _:=rfl
def valEmb (h:factor r=c):(X.zoom r).Embedding X (𝟭 G) c⁻¹ where
 pos:=inv_pos.mpr (h ▸ factor_pos r)
 map x:=x.1
 dist_map:=by
  intro A x y
  change dist x.1 y.1=c⁻¹*(factor r*_)
  rw [←h,inv_mul_cancel_left₀ (factor_pos r).ne']
 map_zero _:=rfl
 map_sup _ _:=rfl
 map_inf _ _:=rfl
 map_shift t x:=by rw [←h, ←div_eq_inv_mul]; rfl
 map_act _ _:=rfl
 map_ten _ _:=(X.act_refl _).symm
 map_blk _ _ _:=rfl
instance [X.Geo]:(X.zoom r).Geo where
 complete A:=inferInstanceAs (CompleteSpace (Zoom r (X.pt A)))
 cat A:=inferInstanceAs (CAT0 (Zoom r (X.pt A)))
instance [X.Geo] [X.Conical]:(X.zoom r).Conical where
 cone A:=inferInstanceAs (IsCone (Zoom r (X.pt A)))
instance [X.AllTight]:(X.zoom r).AllTight:=(X.valEmb rfl).allTight
instance [X.Factor]:(X.zoom r).Factor:=(X.valEmb rfl).factor
namespace zoom
variable {X}
@[simp] theorem val_zero (X:Raw G) (r:ℝ) (A:G):(0:(X.zoom r).pt A).1=0:=rfl
@[simp] theorem val_sup (x y:(X.zoom r).pt A):(x⊔y).1=x.1⊔y.1:=rfl
@[simp] theorem val_inf (x y:(X.zoom r).pt A):(x⊓y).1=x.1⊓y.1:=rfl
@[simp] theorem val_shift (t) (x:(X.zoom r).pt A):
  (shift t x).1=shift (t/factor r) x.1:=rfl
@[simp] theorem val_act (e:A ≅ B) (x:(X.zoom r).pt A):((BSD.H2.Device.act _ e x)).1=(BSD.H2.Device.act _ e x.1):=rfl
@[simp] theorem val_ten (x:(X.zoom r).pt A) (y:(X.zoom r).pt B):
  ((BSD.H2.Device.ten _ x y)).1=(BSD.H2.Device.ten _ x.1 y.1):=rfl
@[simp] theorem val_blk (s:SumFrame A B C) (x:(X.zoom r).pt A) (y:(X.zoom r).pt B):
  ((BSD.H2.Raw.blk _ s x y)).1=(BSD.H2.Raw.blk _ s x.1 y.1):=rfl
@[simp] theorem val_proj (s:SumFrame A B C) (z:(X.zoom r).pt C):
  ((BSD.H2.Raw.proj _) s z).1=(BSD.H2.Raw.proj _) s z.1:=rfl
@[simp] theorem val_restr (s:SumFrame A B C) (z:(X.zoom r).pt C):
  ((BSD.H2.Raw.restr _) s z).1=(BSD.H2.Raw.restr _) s z.1:=rfl
lemma dist_def (x y:(X.zoom r).pt A):dist x y=factor r*dist x.1 y.1:=rfl
section
variable [X.Geo]
@[simp] theorem val_mix (t) (x y:(X.zoom r).pt A):(mix t x y).1=mix t x.1 y.1:=
 (X.valEmb rfl).map_mix ..
@[simp] theorem val_mid (x y:(X.zoom r).pt A):(mid x y).1=mid x.1 y.1:=
 (X.valEmb rfl).map_mid ..
variable [X.Conical]
@[simp] theorem val_scale (t) (x:(X.zoom r).pt A):(scale t x).1=scale t x.1:=
 (X.valEmb rfl).map_scale ..
@[simp] theorem val_plus (x y:(X.zoom r).pt A):(plus x y).1=plus x.1 y.1:=
 (X.valEmb rfl).map_plus ..
end
end zoom
end Raw
namespace HeightSystem
variable {P:Places} (S:HeightSystem P G) {r c:ℝ}
abbrev zoom (r:ℝ):HeightSystem P G where
 gen:=S.gen.zoom r
 loc v:=(S.loc v).zoom r
 R v _ x:=⟨S.R v x.1⟩
 dist_R v _ x y:=mul_le_mul_of_nonneg_left (S.dist_R v x.1 y.1) (factor_pos r).le
 norm_R v _ x:=congrArg (factor r * ·) (S.norm_R v x.1)
 R_shift v _ t x:=Zoom.ext (S.R_shift v (t/factor r) x.1)
 R_act v _ _ e x:=Zoom.ext (S.R_act v e x.1)
 R_ten v _ _ x y:=Zoom.ext (S.R_ten v x.1 y.1)
 R_blk v _ _ _ s x y:=Zoom.ext (S.R_blk v s x.1 y.1)
@[simp] theorem val_R (v:P) (x:(S.zoom r).gen.pt A):
  ((S.zoom r).R v x).1=S.R v x.1:=rfl
abbrev zoomEmb (h:factor r=c):S.Embedding (S.zoom r) c where
 F:=𝟭 _
 cnt_obj _:=rfl
 gen:=S.gen.zoomEmb h
 loc v:=(S.loc v).zoomEmb h
 map_R _ _ _:=rfl
abbrev valEmb (h:factor r=c):(S.zoom r).Embedding S c⁻¹ where
 F:=𝟭 _
 cnt_obj _:=rfl
 gen:=S.gen.valEmb h
 loc v:=(S.loc v).valEmb h
 map_R _ _ _:=rfl
end HeightSystem
end BSD.H2
end CurveBSD
end
namespace CurveBSD.BSD.P7
open NumberField
open P2
structure Colors (F:Level) (I:Type) (C:ℝ) where
 idx:Type
 [fintype:Fintype idx]
 color:I → idx → F.G
 inj : ∀ i,Function.Injective (color i)
 dense:Nat.card F.G≤C*Nat.card idx
noncomputable instance projection60L24p1:BsdAux.TypeOf (@Colors.fintype) := @Colors.fintype
structure Palette (p:Plan) (n:ℕ) (C:ℝ) where
 bad:Finset Nat.Primes
 bad_card:bad.card≤C*p.B n
 val:Nat.Primes → 𝓞 p.E
 zero : ∀ q∈bad,val q=0
 bound : ∀ (q:Nat.Primes) (j:InfinitePlace p.E),j ((val q:𝓞 p.E):p.E)≤C*(q:ℝ)^p.α j
 F:Level
 disc:F.logRootDisc≤C*p.B n
 unram : ∀ q,q∉bad → F.Unram q
 chi:F.G →* (p.W (p.M n))ˣ
 cyclo : ∀ q,q∉bad →
  (chi (F.res (ratPlace q).arithFrob):p.W (p.M n))=q.val
 col:F.G → Fin p.r → p.W (p.M n)
 pick:F.G → Fin p.r → p.W (p.M n)
 pick_dot : ∀ g,pick g ⬝ᵥ col g=1
 row:F.G → Fin p.r → p.W (p.M n)
 dot : ∀ q,q∉bad → ∀ g h,
  IsConj (F.res (ratPlace q).arithFrob) (g⁻¹*h) →
  row h ⬝ᵥ col g=p.wd _ (val q)
 src:Colors F (Fin p.N) C
 snk:Colors F (Fin p.r) C
 parity : ∀ i z j,p.t _∣row (snk.color i z) j-(if j=i then 1 else 0)
 spread:Spread (p:=p) (n:=n) (fun y => col (src.color y.1 y.2))
 aug : ∀ y i,spread.aug y i =
  p.red (p.b_le_M n) (↑((chi (src.color y.1 y.2))⁻¹))^(i:ℕ)
end CurveBSD.BSD.P7
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2.Raw
open Filter Filter Topology CategoryTheory MonoidalCategory CAT
variable {G:Rig} {A B C:G} {I:Type}
structure Origin (X:Raw G) where
 pt (A:G):X.pt A
 act {A B:G} (e:A ≅ B):(Device.act _ e (pt A))=pt B
 ten (A B:G):(Device.ten _ (pt A) (pt B))=pt (A ⊗ B)
 blk {A B C:G} (s:SumFrame A B C):(Raw.blk _ s (pt A) (pt B))=pt C
namespace Origin
variable {X:Raw G}
instance:CoeFun X.Origin (fun _ => (A:G) → X.pt A):=⟨pt⟩
instance:Zero X.Origin:=⟨⟨fun _ => 0,X.act_zero,X.ten_zero_zero,X.blk_zero⟩⟩
@[simp] theorem zero_apply (A:G):(0:X.Origin) A=0:=rfl
@[simp] theorem rewrite2189L46p1:BsdAux.TypeOf (@act) := @act
@[simp] theorem rewrite2189L46p2:BsdAux.TypeOf (@ten) := @ten
@[simp] theorem rewrite2189L46p3:BsdAux.TypeOf (@blk) := @blk
variable (o:X.Origin) (s:SumFrame A B C)
@[simp] theorem proj:(Raw.proj _) s (o C)=o A:=by rw [← o.blk s,proj_blk]
@[simp] theorem restr:(Raw.restr _) s (o C)=o B:=by rw [← o.blk s,restr_blk]
end Origin
variable (l:Ultrafilter I) (X:I → Raw G) (o : ∀ i,(X i).Origin)
instance (A:G):MassConv l (fun i => (X i).pt A):=
 ⟨1,by simp⟩
namespace Staging
variable {l X o}
abbrev P (l:Ultrafilter I) {X:I → Raw G} (o : ∀ i,(X i).Origin) (A:G):=
 UL l (fun i => o i A)
def Ac (e:A ≅ B):P l o A → P l o B:=
 UL.map _ (fun _ x => (Device.act _ e x))
def Pr (s:SumFrame A B C):P l o C → P l o A:=
 UL.map _ (fun _ => (Raw.proj _) s)
def Rs (s:SumFrame A B C):P l o C → P l o B:=
 UL.map _ (fun _ => (Raw.restr _) s)
variable {a:P l o A} {b:P l o B} {c:P l o C}
 {x : ∀ i,(X i).pt A} {y : ∀ i,(X i).pt B} {z : ∀ i,(X i).pt C}
lemma ac (e:A ≅ B) (h:a.Rep x):
  (Ac e a).Rep fun i => (Device.act _ e (x i)):=
 h.map (K:=1) (.of_forall fun _ _ _ => by simp) (by simp; exact UL.bd_self)
lemma pr (s:SumFrame A B C) (h:c.Rep z):
  (Pr s c).Rep fun i => (Raw.proj _) s (z i):=
 h.map (.of_forall fun i => ((X i).lipschitz_proj s).dist_le_mul) (by simp; exact UL.bd_self)
lemma rs (s:SumFrame A B C) (h:c.Rep z):
  (Rs s c).Rep fun i => (Raw.restr _) s (z i):=
 h.map (.of_forall fun i => ((X i).lipschitz_restr s).dist_le_mul) (by simp; exact UL.bd_self)
def Bi (f : ∀ i,(X i).pt A → (X i).pt B → (X i).pt C)
  (a:P l o A) (b:P l o B):P l o C:=
 UL.mk _ _ (fun i => f i (a.repr i) (b.repr i))
lemma bi (f : ∀ i,(X i).pt A → (X i).pt B → (X i).pt C)
  (hf : ∀ i,f i (o i A) (o i B)=o i C)
  (hd : ∀ i x y x' y',dist (f i x y) (f i x' y')≤dist x x'+dist y y')
  (hx:a.Rep x) (hy:b.Rep y):
  (Bi f a b).Rep fun i => f i (x i) (y i):=by
 have bd:UL.Bd l (fun i => o i C) (fun i => f i (a.repr i) (b.repr i)):=
  UL.bd_of_le (a.rep.bd.tendsto.add b.rep.bd.tendsto) (.of_forall fun i => by rw [← hf]; apply hd)
 have h:=(hx.dist_lim a.rep).add (hy.dist_lim b.rep)
 rw [dist_self,dist_self,add_zero] at h
 exact bd.rep.of_le h (.of_forall fun _ => hd ..)
def Te:P l o A → P l o B → P l o (A ⊗ B):=
 Bi (fun i => (X i).ten)
lemma te (hx:a.Rep x) (hy:b.Rep y):
  (Te a b).Rep fun i => (Device.ten _ (x i) (y i)):=
 bi _ (fun i => (o i).ten A B) (fun _ _ _ _ _ => Device.dist_ten_le ..) hx hy
def Bl (s:SumFrame A B C):P l o A → P l o B → P l o C:=
 Bi (fun i => (X i).blk s)
lemma bl (s:SumFrame A B C) (hx:a.Rep x) (hy:b.Rep y):
  (Bl s a b).Rep fun i => (Raw.blk _ s (x i) (y i)):=
 bi _ (fun i => (o i).blk s) (fun _ _ _ _ _ => (dist_blk_le ..).trans
  (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg))) hx hy
end Staging
open Staging UL
abbrev ulAt:Raw G where
 pt:=P l o
 act:=Ac
 ten:=Te
 blk:=Bl
 proj:=Pr
 restr:=Rs
 mass_eq A:=tendsto_nhds_unique (mass_lim _) (by simp)
 act_refl a:=(ac _ a.rep).eq_of_ae a.rep (.of_forall fun _ => Device.act_refl ..)
 act_trans e f a:=(ac _ a.rep).eq_of_ae (ac _ (ac _ a.rep)) (.of_forall fun _ => Device.act_trans ..)
 dist_act e a b:=tendsto_nhds_unique_of_eventuallyEq
  ((ac e a.rep).dist_lim (ac e b.rep)) (a.rep.dist_lim b.rep) (.of_forall fun _ => Device.dist_act ..)
 dist_ten_left a b c:=tendsto_nhds_unique_of_eventuallyEq
  ((te a.rep b.rep).dist_lim (te a.rep c.rep)) (b.rep.dist_lim c.rep)
  (.of_forall fun _ => Device.dist_ten_left ..)
 dist_ten_right a b c:=tendsto_nhds_unique_of_eventuallyEq
  ((te a.rep c.rep).dist_lim (te b.rep c.rep)) (a.rep.dist_lim b.rep)
  (.of_forall fun _ => Device.dist_ten_right ..)
 act_tensor _ _ a b:=(ac _ (te a.rep b.rep)).eq_of_ae (te (ac _ a.rep) (ac _ b.rep))
  (.of_forall fun _ => Device.act_tensor ..)
 act_assoc a b c:=(ac _ (te (te a.rep b.rep) c.rep)).eq_of_ae (te a.rep (te b.rep c.rep))
  (.of_forall fun _ => Device.act_assoc ..)
 act_braid a b:=(ac _ (te a.rep b.rep)).eq_of_ae (te b.rep a.rep) (.of_forall fun _ => Device.act_braid ..)
 act_zero _:=(ac _ rep_zero).eq_of_ae rep_zero (.of_forall fun _ => Origin.act ..)
 act_sup _ a b:=(ac _ (a.rep.sup b.rep)).eq_of_ae ((ac _ a.rep).sup (ac _ b.rep))
  (.of_forall fun _ => act_sup ..)
 act_shift _ _ a:=(ac _ (a.rep.shift _)).eq_of_ae ((ac _ a.rep).shift _) (.of_forall fun _ => act_shift ..)
 ten_zero_zero _ _:=(te rep_zero rep_zero).eq_of_ae rep_zero (.of_forall fun _ => Origin.ten ..)
 sup_ten a b c:=(te (a.rep.sup b.rep) c.rep).eq_of_ae ((te a.rep c.rep).sup (te b.rep c.rep))
  (.of_forall fun _ => sup_ten ..)
 inf_ten a b c:=(te (a.rep.inf b.rep) c.rep).eq_of_ae ((te a.rep c.rep).inf (te b.rep c.rep))
  (.of_forall fun _ => inf_ten ..)
 shift_ten _ a b:=(te (a.rep.shift _) b.rep).eq_of_ae ((te a.rep b.rep).shift _)
  (.of_forall fun _ => shift_ten ..)
 blk_zero _:=(bl _ rep_zero rep_zero).eq_of_ae rep_zero (.of_forall fun _ => Origin.blk ..)
 blk_sup _ a b c d:=(bl _ (a.rep.sup b.rep) (c.rep.sup d.rep)).eq_of_ae
  ((bl _ a.rep c.rep).sup (bl _ b.rep d.rep)) (.of_forall fun _ => blk_sup ..)
 blk_inf _ a b c d:=(bl _ (a.rep.inf b.rep) (c.rep.inf d.rep)).eq_of_ae
  ((bl _ a.rep c.rep).inf (bl _ b.rep d.rep)) (.of_forall fun _ => blk_inf ..)
 blk_shift _ _ a b:=(bl _ (a.rep.shift _) (b.rep.shift _)).eq_of_ae
  ((bl _ a.rep b.rep).shift _) (.of_forall fun _ => blk_shift ..)
 dist_blk_sq s a b c d:=tendsto_nhds_unique_of_eventuallyEq
  (((bl s a.rep b.rep).dist_lim (bl s c.rep d.rep)).pow 2)
  ((((a.rep.dist_lim c.rep).pow 2).const_mul _).add (((b.rep.dist_lim d.rep).pow 2).const_mul _))
  (.of_forall fun _ => dist_blk_sq ..)
 blk_swap _ a b:=(bl _ a.rep b.rep).eq_of_ae (bl _ b.rep a.rep) (.of_forall fun _ => blk_swap ..)
 blk_assoc _ _ _ a b c:=(bl _ a.rep (bl _ b.rep c.rep)).eq_of_ae
  (bl _ (bl _ a.rep b.rep) c.rep) (.of_forall fun _ => blk_assoc ..)
 act_mapIso_blk _ _ _ _ a b:=(ac _ (bl _ a.rep b.rep)).eq_of_ae (bl _ (ac _ a.rep) (ac _ b.rep))
  (.of_forall fun _ => act_mapIso_blk ..)
 blk_ten _ a b c:=(te (bl _ a.rep b.rep) c.rep).eq_of_ae
  (bl _ (te a.rep c.rep) (te b.rep c.rep)) (.of_forall fun _ => blk_ten ..)
 shear_id {_ _} s {a b} h:=by
  obtain ⟨y,hy,le⟩:=a.rep.exists_ge h
  exact (ac _ (bl _ a.rep hy)).eq_of_ae (bl _ a.rep hy)
   (.of_forall fun i => (X i).shear_id s (le i))
 le_upper _ z:=z.rep.le (bl _ (pr _ z.rep) (pr _ z.rep)) (.of_forall fun _ => le_upper ..)
 upper_le _ z a:=(bl _ (pr _ z.rep) (pr _ z.rep)).le (z.rep.sup (bl _ a.rep (pr _ z.rep)))
  (.of_forall fun _ => upper_le ..)
 lower_le _ z:=(bl _ (rs _ z.rep) (rs _ z.rep)).le z.rep (.of_forall fun _ => lower_le ..)
 le_lower _ z b:=(z.rep.inf (bl _ (rs _ z.rep) b.rep)).le (bl _ (rs _ z.rep) (rs _ z.rep))
  (.of_forall fun _ => le_lower ..)
instance [∀ i,(X i).Geo]:(ulAt l X o).Geo where
 complete A:=inferInstanceAs (CompleteSpace (P l o A))
 cat A:=inferInstanceAs (CAT0 (P l o A))
abbrev ul:=ulAt l X 0
def Seat {l:Ultrafilter I} {X:I → Raw G} {o : ∀ i,(X i).Origin}
  (a:(ulAt l X o).pt A) (x : ∀ i,(X i).pt A):Prop:=
 UL.Rep a x
def mkAt (x : ∀ i,(X i).pt A):(ulAt l X o).pt A:=
 UL.mk l (fun i => o i A) x
abbrev mkUL (x : ∀ i,(X i).pt A):(ul l X).pt A:=mkAt l X 0 x
variable {l X o}
 {x x' : ∀ i,(X i).pt A} {y y' : ∀ i,(X i).pt B} {z : ∀ i,(X i).pt C}
 {a a':(ulAt l X o).pt A} {b b':(ulAt l X o).pt B}
 {c:(ulAt l X o).pt C}
def row (a:(ulAt l X o).pt A) : ∀ i,(X i).pt A:=UL.repr a
lemma seat (a:(ulAt l X o).pt A):Seat a (row a):=UL.rep a
lemma seat_mk (hx:Bd l 0 x):Seat (mkUL l X x) x:=hx.rep
lemma seat_zeroAt:Seat (0:(ulAt l X o).pt A) (fun i => o i A):=rep_zero
lemma seat_zero:Seat (0:(ul l X).pt A) (fun _ => 0):=seat_zeroAt
namespace Seat
variable (h:Seat a x)
include h
lemma rep:UL.Rep a x:=h
lemma bd:Bd l (fun i => o i A) x:=h.rep.bd
lemma mk_eq:mkAt l X o x=a:=h.rep.mk
lemma unique (k:Seat a' x):a=a':=h.rep.unique k
lemma congr (h' : ∀ᶠ i in (l:Filter I),x i=x' i):Seat a x':=h.rep.congr h'
lemma eq_of_ae (k:Seat a' x') (e : ∀ᶠ i in (l:Filter I),x i=x' i):a=a':=(h.congr e).unique k
lemma le (k:Seat a' x') (e : ∀ᶠ i in (l:Filter I),x i≤x' i):a≤a':=
 h.rep.le k e
lemma act (e:A ≅ B):Seat ((Device.act _ e a)) (fun i => (Device.act _ e (x i))):=ac _ h
lemma ten (k:Seat b y):Seat ((Device.ten _ a b)) (fun i => (Device.ten _ (x i) (y i))):=te h k
lemma blk (k:Seat b y) (s:SumFrame A B C):
  Seat (Raw.blk _ s a b) (fun i => (Raw.blk _ s (x i) (y i))):=bl s h k
lemma sup (k:Seat a' x'):Seat (a⊔a') (fun i => x i⊔x' i):=h.rep.sup k
lemma inf (k:Seat a' x'):Seat (a⊓a') (fun i => x i⊓x' i):=h.rep.inf k
lemma shift (t):Seat (shift t a) (fun i => shift t (x i)):=h.rep.shift t
lemma dist_lim (k:Seat a' x'):
  Tendsto (fun i => dist (x i) (x' i)) l (𝓝 (dist a a')):=h.rep.dist_lim k
lemma vol_sub_lim (k:Seat a' x'):
  Tendsto (fun i => vol (x i)-vol (x' i)) l (𝓝 (vol a-vol a')):=
 h.rep.vol_sub_lim k
lemma gap_lim (k:Seat a' x'):
  Tendsto (fun i => gap (x i) (x' i)) l (𝓝 (gap a a')):=h.rep.gap_lim k
lemma cross_lim (h':Seat a' x') (k:Seat b y) (k':Seat b' y'):
  Tendsto (fun i => cross (x i) (x' i) (y i) (y' i)) l (𝓝 (cross a a' b b')):=
 (((((h.ten k).dist_lim (h'.ten k')).pow 2).sub ((h.dist_lim h').pow 2)).sub
  ((k.dist_lim k').pow 2)).div_const 2
lemma mix_lim [∀ i,(X i).Geo] (k:Seat a' x') {r:I → ℝ} {t}
  (e:Tendsto r l (𝓝 t)):Seat (mix t a a') (fun i => mix (r i) (x i) (x' i)):=
 h.rep.mix_lim k e
lemma mix [∀ i,(X i).Geo] (k:Seat a' x') (t):
  Seat (mix t a a') (fun i => mix t (x i) (x' i)):=h.mix_lim k tendsto_const_nhds
omit h
lemma proj (k:Seat c z) (s:SumFrame A B C):
  Seat ((Raw.proj _) s c) (fun i => (Raw.proj _) s (z i)):=pr s k
lemma restr (k:Seat c z) (s:SumFrame A B C):
  Seat ((Raw.restr _) s c) (fun i => (Raw.restr _) s (z i)):=rs s k
variable {p p':(ul l X).pt A}
lemma vol_lim (k:Seat p x):Tendsto (fun i => vol (x i)) l (𝓝 (vol p)):=
 k.rep.vol_lim_based
lemma pair_lim (k:Seat p x) (k':Seat p' x'):
  Tendsto (fun i => pair (x i) (x' i)) l (𝓝 (pair p p')):=
 ((((seat_zero.dist_lim k).pow 2).add ((seat_zero.dist_lim k').pow 2)).sub
  ((k.dist_lim k').pow 2)).div_const 2
end Seat
instance [∀ i,(X i).Factor]:(ulAt l X o).Factor where
 eq a a' b b':=tendsto_nhds_unique_of_eventuallyEq
  ((seat a).cross_lim (seat a') (seat b) (seat b'))
  (((seat a').vol_sub_lim (seat a)).mul ((seat b').vol_sub_lim (seat b)))
  (.of_forall fun _ => Factor.eq ..)
lemma obeys_ulAt {L:Law} (h : ∀ᶠ i in (l:Filter I),(X i).Obeys L):
  (ulAt l X o).Obeys L:=by
 let T:SpanLaws (ulAt l X o) X:={
  F:=fun _ => 𝟭 G
  r:=fun _ => 1
  pos:=fun _ => zero_lt_one
  good:=fun i => (X i).Obeys L
  rel:=Seat
  sup:=Seat.sup
  inf:=Seat.inf
  move:=by
   intro _ t _ _ k
   simp only [one_mul]
   exact k.shift t
  act:=fun e _ _ k => k.act e
  blk:=fun s _ _ _ _ k k' => k.blk k' s
  proj:=fun s _ _ k => k.proj s
  gap:=fun k k' g => le_of_tendsto (k.vol_sub_lim k')
   (h.mono fun i hi => (g i hi).trans_eq (one_mul _))
 }
 exact T.obeys _ (fun _ => id) (fun x => ⟨_,seat x⟩)
lemma obeys_ul {L:Law} (h : ∀ᶠ i in (l:Filter I),(X i).Obeys L):
  (ul l X).Obeys L:=obeys_ulAt h
section Conical
variable [∀ i,(X i).Geo] [∀ i,(X i).Conical] {p:(ul l X).pt A}
private def stretch (t:ℝ):(ul l X).pt A → (ul l X).pt A:=
 UL.map 0 (fun _ => scale t)
private lemma Seat.stretch_aux (k:Seat p x) (t):
  Seat (stretch t p) (fun i => scale t (x i)):=
 k.rep.map (K:=max t 0) (.of_forall fun _ x y => by
  simpa using (dist_scale_scale (le_max_right t 0) x y).le)
  (by simp; exact bd_self)
private lemma stretch_ok:Dilations (stretch (l:=l) (X:=X) (A:=A)) where
 zero p:=((seat p).stretch_aux 0).eq_of_ae seat_zero (.of_forall fun _ => scale_zero ..)
 one p:=((seat p).stretch_aux 1).eq_of_ae (seat p) (.of_forall fun _ => scale_one ..)
 ray p s t hs ht:=tendsto_nhds_unique_of_eventuallyEq
  (((seat p).stretch_aux s).dist_lim ((seat p).stretch_aux t))
  ((seat_zero.dist_lim (seat p)).const_mul _)
  (.of_forall fun _ => ray_scale _ hs ht)
 dist_eq {t} ht p q:=tendsto_nhds_unique_of_eventuallyEq
  (((seat p).stretch_aux t).dist_lim ((seat q).stretch_aux t))
  (((seat p).dist_lim (seat q)).const_mul _)
  (.of_forall fun _ => dist_scale_scale ht ..)
instance:(ul l X).Conical where
 cone _:=⟨_,stretch_ok⟩
instance:IsCone ((ulAt l X 0).pt A):=Conical.cone (X:=ul l X) A
lemma Seat.scale (k:Seat p x) (t):
  Seat (scale t p) (fun i => scale t (x i)):=by
 have h:=k.stretch_aux (max t 0)
 rw [(stretch_ok (l:=l) (X:=X) (A:=A)).eq_scale (le_max_right t 0)] at h
 simpa only [scale_max] using h
lemma Seat.scale_lim (k:Seat p x) {r:I → ℝ} {t} (e:Tendsto r l (𝓝 t)):
  Seat (CAT.scale t p) (fun i => CAT.scale (r i) (x i)):=by
 have h:=(((e.max (tendsto_const_nhds (x:=0))).sub_const (max t 0)).abs.mul
  (seat_zero.dist_lim k))
 rw [sub_self,abs_zero,zero_mul] at h
 refine (k.scale t).rep.of_le h (.of_forall fun i => ?_)
 simpa only [scale_max] using
  (ray_scale (x i) (le_max_right (r i) 0) (le_max_right t 0)).le
end Conical
end CurveBSD.BSD.H2.Raw
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter
namespace Count
variable {σ:Scale} {I J:ℕ → Type} [∀ n,Finite (I n)]
section
variable {G:ℕ → Type} [∀ n,AddGroup (G n)] {x y : ∀ n,I n → G n}
lemma cost_add_zero (hx:cost σ x=0) (hy:cost σ y=0):cost σ (x+y)=0:=
 le_antisymm ((cost_add_le σ _ _).trans (by rw [hx,hy,add_zero])) zero_le
lemma cost_sub_zero (hx:cost σ x=0) (hy:cost σ y=0):cost σ (x-y)=0:=by
 rw [sub_eq_add_neg]
 exact cost_add_zero hx (by rw [cost_neg,hy])
end
namespace Near
variable {K:Type} [SeminormedRing K] {A B:ℕ → Type}
variable {x y:Lists I A K} {r s:ℝ}
section
omit [∀ n,Finite (I n)]
lemma of_cost (hx:cost σ x=0):Near σ r x:=
 ⟨0,LocalBB.zero,by simpa⟩
lemma zero:Near σ r (0:Lists I A K):=of_cost (cost_zero _)
lemma of_bound (hx:LocalBB σ r x):Near σ r x:=
 ⟨x,hx,by simp⟩
lemma mono (hx:Near σ r x) (h:r≤s):Near σ s x:=by
 obtain ⟨z,hz,e⟩:=hx
 exact ⟨z,hz.mono h,e⟩
lemma congr (hx:Near σ r x) (hy : ∀ᶠ n in σ.f,x n=y n):Near σ r y:=by
 obtain ⟨z,hz,e⟩:=hx
 exact ⟨z,hz,(cost_congr (hy.mono fun _ h => by simp [h])).trans e⟩
end
lemma add (hx:Near σ r x) (hy:Near σ r y):Near σ r (x+y):=by
 obtain ⟨z,hz,e⟩:=hx
 obtain ⟨w,hw,e'⟩:=hy
 exact ⟨z+w,hz.add hw,by rw [add_sub_add_comm]; exact cost_add_zero e e'⟩
lemma sub (hx:Near σ r x) (hy:Near σ r y):Near σ r (x-y):=by
 obtain ⟨z,hz,e⟩:=hx
 obtain ⟨w,hw,e'⟩:=hy
 exact ⟨z-w,hz.sub hw,by rw [sub_sub_sub_comm]; exact cost_sub_zero e e'⟩
lemma neg (hx:Near σ r x):Near σ r (-x):=by simpa using zero.sub hx
lemma reindex (hx:Near σ r x) (f : ∀ n,J n → I n):
  Near σ r (fun n j => x n (f n j)):=by
 obtain ⟨z,hz,e⟩:=hx
 exact ⟨_,hz.reindex f,
  le_antisymm ((cost_reindex_le σ (x-z) f).trans e.le) zero_le⟩
lemma run [∀ n,Fintype (A n)] {M : ∀ n,Matrix (B n) (A n) K}
  (hx:Near σ r x) (hM:LocalMatBound σ s M)
  (hA:Slow σ (fun n => Fintype.card (A n))):
  Near σ (s+r) (run M x):=by
 obtain ⟨z,hz,e⟩:=hx
 refine ⟨_,hM.act hz hA, ?_⟩
 rw [← run_sub]
 exact le_antisymm ((cost_map_le σ (x-z) (fun n => (M n).mulVec)).trans e.le) zero_le
end CurveBSD.BSD.P2.Count.Near
end
section
namespace CurveBSD.BSD.P2
namespace Count
variable {σ:Scale} (c:Coords σ) (F:Level) (v:FPlace F)
lemma log_norm_rho_bounds (k:ℕ) (h:ℝ):
  k*h-Real.log (v.p:ℕ)<Real.log ‖rho F v k h‖ ∧
  Real.log ‖rho F v k h‖ ≤ k*h:=by
 have hp:0<Real.log (v.p:ℕ):=Real.log_pos (by exact_mod_cast v.p.property.one_lt)
 have hl:=(le_div_iff₀ hp).mp (Int.floor_le (k*h/Real.log (v.p:ℕ)))
 have hu:=(div_lt_iff₀ hp).mp (Int.lt_floor_add_one (k*h/Real.log (v.p:ℕ)))
 have hn : ‖((v.p:ℕ):v.Completion)‖ = ((v.p:ℕ):ℝ)⁻¹:=by
  rw [← map_natCast (algebraMap ℚ_[v.p] v.Completion),norm_algebraMap',Padic.norm_p]
 rw [rho,norm_zpow,hn,Real.log_zpow,Real.log_inv,Int.cast_neg,neg_mul_neg]
 exact ⟨by linarith,hl⟩
lemma norm_rho_le (k:ℕ) (h:ℝ):
  ‖rho F v k h‖ ≤ Real.exp (k*h):=
 (Real.log_le_iff_le_exp (norm_pos_iff.mpr (rho_ne_zero _ _ _ _))).mp
  (log_norm_rho_bounds F v k h).2
lemma rho_mul_le (k:ℕ) (h:ℝ) (x:LocalInt v.Completion):
  ‖rho F v k h*(x:v.Completion)‖ ≤ Real.exp (k*h):=by
 rw [norm_mul]
 exact le_trans (mul_le_of_le_one_right (norm_nonneg _) x.2) (norm_rho_le ..)
lemma rho_mul_le_of_tail (k:ℕ) (h d:ℝ) (x:LocalInt v.Completion)
  (hx:x∈tail F v (tailLog F v k d)):
  ‖rho F v k h*(x:v.Completion)‖ ≤ Real.exp (k*(h-d)):=by
 rw [norm_mul,sub_eq_add_neg,mul_add,Real.exp_add]
 apply mul_le_mul (norm_rho_le ..) _ (norm_nonneg _) (Real.exp_pos _).le
 apply le_trans (show ‖(x:v.Completion)‖ ≤ ((v.p:ℕ):ℝ)⁻¹^tailLog F v k d from hx)
 have hp:0<((v.p:ℕ):ℝ):=by exact_mod_cast v.p.property.pos
 rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,Real.log_inv,mul_neg,mul_neg,
  neg_le_neg_iff]
 exact le_trans (mul_le_mul_of_nonneg_left (le_posPart d) (Nat.cast_nonneg k))
  (tailLog_bounds ..).1
def residueMk (k:ℕ) (d:ℝ):
  LocalInt v.Completion →+ residue F v (tailLog F v k d):=
 QuotientAddGroup.mk' _
variable (h d:ℝ)
def slotResidue (n:ℕ):slot c F (.finite v) h d n ≃+
  (c n → residue F v (tailLog F v (σ.k n) d)):=
 AddEquiv.refl _
def reduceSlot (n:ℕ):
  (c n → LocalInt v.Completion) →+ slot c F (.finite v) h d n where
 toFun x j:=residueMk F v (σ.k n) d (x j)
 map_zero':=by funext j; exact map_zero _
 map_add' _ _:=by funext j; exact map_add _ _ _
def liftSlot (n:ℕ) (z:slot c F (.finite v) h d n) (j:c n):
  LocalInt v.Completion:=
 Quotient.out (slotResidue c F v h d n z j)
@[simp] theorem reduce_lift (n) (z):
  reduceSlot c F v h d n (liftSlot c F v h d n z)=z:=by
 funext j; exact Quotient.out_eq _
def scaleSlot (n:ℕ):
  (c n → LocalInt v.Completion) →+ (c n → v.Completion) where
 toFun x j:=rho F v (σ.k n) h*(x j:v.Completion)
 map_zero':=by funext j; exact mul_zero _
 map_add' _ _:=by funext j; exact mul_add _ _ _
lemma slotLift_finite (n) (z):
  slotLift c F (.finite v) h d n z =
   scaleSlot c F v h n (liftSlot c F v h d n z):=rfl
lemma scaleSlot_le (n) (x) (j):
  ‖scaleSlot c F v h n x j‖ ≤ σ.rad n h:=
 rho_mul_le ..
lemma reduce_eq (n:ℕ) (x y):
  reduceSlot c F v h d n x=reduceSlot c F v h d n y ↔
   ∀ j,x j-y j∈tail F v (tailLog F v (σ.k n) d):=by
 constructor
 · intro e j
   exact QuotientAddGroup.eq_iff_sub_mem.mp (congrFun e j)
 · intro e; funext j; exact QuotientAddGroup.eq_iff_sub_mem.mpr (e j)
lemma scaleSlot_close (n:ℕ) {x y}
  (e:reduceSlot c F v h d n x=reduceSlot c F v h d n y) (j):
  ‖(scaleSlot c F v h n x-scaleSlot c F v h n y) j‖ ≤ σ.rad n (h-d):=by
 rw [← map_sub]
 exact rho_mul_le_of_tail _ _ _ _ _ _ ((reduce_eq ..).mp e j)
lemma scaleSlot_bound {I:ℕ → Type} (x:Lists I c (LocalInt v.Completion)):
  LocalBB σ h (fun n i => scaleSlot c F v h n (x n i)):=
 LocalBound.of_exact (Filter.Eventually.of_forall fun _ _ => scaleSlot_le ..)
end CurveBSD.BSD.P2.Count
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter
namespace Count
variable {σ:Scale} {F:Level} {p q:Pole}
lemma balance_spec (hp:p.Valid F) (hw:p.width=0):Balance p F (balance F p):=by
 exact BalanceProof.balance_spec hp hw
lemma Balance.scalarBound (σ:Scale) {a:ℕ → Qbar} (h:Balance p F a):
  ScalarBound σ F p (fun n => a (σ.k n)):=by
 exact BalanceProof.scalarBound σ h
lemma Balance.scalarBound_inv (σ:Scale) {a:ℕ → Qbar} (h:Balance p F a):
  ScalarBound σ F (-p) (fun n => (a (σ.k n))⁻¹):=by
 exact BalanceProof.scalarBound_inv σ h
lemma Balance.integral {a:ℕ → Qbar} (h:Balance p F a)
  {w:ℝ} (hp:p≤w•Pole.H) (k):IsIntegral ℤ (a k):=by
 exact BalanceProof.integral h hp k
variable {I:ℕ → Type} {x : ∀ n,I n → Qbar}
lemma Bound.eventually_zero (hx:Bound σ F p x) (hp:p.Valid F) (h:p.width<0):
  ∀ᶠ n in σ.f,x n=0:=by
 exact BalanceProof.eventually_zero hx hp h
lemma Bound.clear_small {w:ℝ} (hx:Bound σ F (w•Pole.H) x):
  ∃ d:ℕ → ℕ,(∀ n,0<d n)∧Slow σ d ∧
   ScalarBound σ F 0 (fun n => d n)∧ScalarBound σ F 0 (fun n => (d n:Qbar)⁻¹) ∧
   ∀ᶠ n in σ.f, ∀ i,IsIntegral ℤ ((d n:Qbar)*x n i):=by
 exact BalanceProof.clear_small hx
lemma Bound.clear_large (hx:Bound σ F p x) (hp:p.Valid F):
  ∃ (w:ℝ) (d:ℕ → ℕ),(∀ n,0<d n) ∧
   ScalarBound σ F (w•Pole.H) (fun n => d n) ∧
   Bound σ F (w•Pole.H) (fun n i => (d n:Qbar)*x n i) ∧
   ∀ᶠ n in σ.f, ∀ i,IsIntegral ℤ ((d n:Qbar)*x n i):=by
 exact BalanceProof.clear_large hx hp
lemma Bound.split_sup (hx:Bound σ F (p⊔q) x) (hp:p.Valid F) (hq:q.Valid F)
  (h:0≤(p⊓q).width):
  ∃ y z,Bound σ F p y∧Bound σ F q z∧y+z=x:=by
 exact BalanceProof.split_sup hx hp hq h
end CurveBSD.BSD.P2.Count
end
end
namespace CurveBSD.BSD.P7.Plane
open SharedCat
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X] (P:Plane X)
@[simp] theorem cylX_size (x:X):size (P.cylX x)=size x:=by
 simpa [P.topY] using P.independent x ⊤
@[simp] theorem cylY_size (y:P.Y):size (P.cylY y)=size y:=by
 simpa [P.topX] using P.independent ⊤ y
lemma block_size (x:X) (y:P.Y):
  size (P.block x y)=1-(1-size x)*(1-size y):=by
 have hm:=LengthLattice.isSize.modular (P.cylX x) (P.cylY y)
 rw [P.independent,P.cylX_size,P.cylY_size] at hm
 unfold block
 linarith
@[simp] theorem block_top_left (y:P.Y):P.block ⊤ y=⊤:=by simp [block]
@[simp] theorem block_top_right (x:X):P.block x ⊤=⊤:=by simp [block]
@[simp] theorem block_bot_left (y:P.Y):P.block ⊥ y=P.cylY y:=by simp [block]
@[simp] theorem block_bot_right (x:X):P.block x ⊥=P.cylX x:=by simp [block]
lemma block_mono {x x':X} {y y':P.Y} (hx:x≤x') (hy:y≤y'):
  P.block x y≤P.block x' y':=
 sup_le_sup (OrderHomClass.mono P.cylX hx) (OrderHomClass.mono P.cylY hy)
lemma block_sup_left (x x':X) (y:P.Y):
  P.block (x⊔x') y=P.block x y⊔P.block x' y:=by
 simp only [block,map_sup]
 ac_rfl
lemma block_sup_right (x:X) (y y':P.Y):
  P.block x (y⊔y')=P.block x y⊔P.block x y':=by
 simp only [block,map_sup]
 ac_rfl
private lemma preserves_inf {Y:Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
  (f:X → Y) (c:ℝ) (hs : ∀ a b,f (a⊔b)=f a⊔f b)
  (hw : ∀ a,size (f a)=1-(1-size a)*c) (a b:X):
  f (a⊓b)=f a⊓f b:=by
 have hm:Monotone f:=fun _ _ h => by rw [← sup_eq_right, ← hs,sup_eq_right.mpr h]
 by_contra hne
 have hlt:=LengthLattice.isSize.strictMono (lt_of_le_of_ne
  (le_inf (hm inf_le_left) (hm inf_le_right)) hne)
 have h:=LengthLattice.isSize.modular (f a) (f b)
 rw [← hs,hw,hw,hw] at h
 rw [hw] at hlt
 linarith only [h,hlt,congrArg (· * c) (LengthLattice.isSize.modular a b)]
lemma block_inf_left (x x':X) (y:P.Y):
  P.block (x⊓x') y=P.block x y⊓P.block x' y:=
 preserves_inf (P.block · y) _ (fun _ _ => P.block_sup_left ..)
  (fun _ => P.block_size ..) x x'
lemma block_inf_right (x:X) (y y':P.Y):
  P.block x (y⊓y')=P.block x y⊓P.block x y':=
 preserves_inf (P.block x) (1-size x) (P.block_sup_right x)
  (fun _ => by rw [P.block_size,mul_comm]) y y'
lemma block_finset_inf_left {ι:Type*} (s:Finset ι) (x:ι → X) (y:P.Y):
  P.block (s.inf x) y=s.inf (fun i => P.block (x i) y):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert _ _ _ ih => rw [Finset.inf_insert,Finset.inf_insert,P.block_inf_left,ih]
lemma block_dist_left (x x':X) (y:P.Y):
  dist (P.block x y) (P.block x' y)=(1-size y)*dist x x':=by
 rw [LengthLattice.dist_eq,LengthLattice.dist_eq, ← P.block_sup_left, ← P.block_inf_left,
  P.block_size,P.block_size]
 ring
lemma block_dist_right (x:X) (y y':P.Y):
  dist (P.block x y) (P.block x y')=(1-size x)*dist y y':=by
 rw [LengthLattice.dist_eq,LengthLattice.dist_eq, ← P.block_sup_right, ← P.block_inf_right,
  P.block_size,P.block_size]
 ring
end CurveBSD.BSD.P7.Plane
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2
namespace Count.Proof
open Filter
variable {σ:Scale} (c:Coords σ) (F:Level) (h d:ℝ) (I:Index)
private lemma tight {I:Index} {K:Type} [NontriviallyNormedField K] [ProperSpace K]
  {x:Lists I c K} {r a:ℝ} (hx:Near σ r x) (ha:0<a):
  ∀ᶠ ij in pairs σ I, ∀ j, ‖delta x ij j‖ ≤ a*σ.rad ij.n r:=by
 obtain ⟨y,hy,e⟩:=hx
 filter_upwards [hy.tight c ha,(cost_sub_zero_iff_pairs ..).mp e] with ij hj he
 rwa [he]
section
variable (v:FPlace F)
private lemma rho_lower (k:ℕ):
  (v.p.val:ℝ)⁻¹*Real.exp (k*h) ≤ ‖rho F v k h‖ := by
 rw [← Real.exp_log (norm_pos_iff.mpr (rho_ne_zero F v k h))]
 have ht:=Real.exp_le_exp.mpr (log_norm_rho_bounds F v k h).1.le
 rwa [Real.exp_sub,Real.exp_log (by exact_mod_cast v.p.property.pos),
  div_eq_inv_mul] at ht
private lemma tail_test (k:ℕ) (x:LocalInt v.Completion)
  (hx : ‖rho F v k h*(x:v.Completion)‖ ≤
   (v.p.val:ℝ)⁻¹^2*Real.exp (k*(h-d))):
  x∈tail F v (tailLog F v k d):=by
 have hp:0<(v.p.val:ℝ):=by exact_mod_cast v.p.property.pos
 change ‖(x:v.Completion)‖ ≤ (v.p.val:ℝ)⁻¹^tailLog F v k d
 rcases le_total d 0 with hd|hd
 · rw [← tailLog_posPart,posPart_of_nonpos hd]
   simp [tailLog]; exact x.property
 apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (rho_ne_zero F v k h))
 rw [← norm_mul]
 apply hx.trans
 rw [mul_sub,Real.exp_sub,pow_two,mul_div_assoc',mul_right_comm (v.p.val:ℝ)⁻¹,
  mul_div_assoc]
 apply mul_le_mul (rho_lower ..) _ (by positivity) (norm_nonneg _)
 rw [← Real.log_le_log_iff (by positivity) (by positivity),
  Real.log_div (by positivity) (by positivity),Real.log_inv,Real.log_exp,
  Real.log_pow,Real.log_inv]
 have ht:=(tailLog_bounds F v k d).2.le
 rw [posPart_of_nonneg hd] at ht
 linarith
private lemma finite_cover {x:Lists I c v.Completion} (hx:LocalBB σ h x):
  ∃ z,Near σ (h-d) (x-slotDecode c F (.finite v) h d I z):=by
 have hp:0<(v.p.val:ℝ):=by exact_mod_cast v.p.property.pos
 obtain ⟨g,hg,he⟩:=pairs_center (hx.tight c (inv_pos.mpr hp))
 let u:=center g x
 have he' : ∀ᶠ n in σ.f, ∃ a:I n → c n → LocalInt v.Completion,
   ∀ i,u n i=scaleSlot c F v h n (a i):=by
  filter_upwards [he] with n hn
  let r:=rho F v (σ.k n) h
  have hr:r≠0:=rho_ne_zero _ _ _ _
  refine ⟨fun i j => ⟨u n i j/r, ?_⟩,fun i => ?_⟩
  · change ‖_/_‖ ≤ 1
    rw [norm_div,div_le_one (norm_pos_iff.mpr hr)]
    exact (hn i j).trans (rho_lower ..)
  · funext j; exact (mul_div_cancel₀ _ hr).symm
 obtain ⟨s,hs,ha⟩:=eventually_iff_exists_mem.mp he'
 choose! a ha using ha
 refine ⟨fun n i => reduceSlot c F v h d n (a n i), ?_⟩
 rw [← sub_add_sub_cancel x u]
 refine .add (.of_cost (cost_sub_center hg x)) (.of_bound (LocalBound.of_exact ?_))
 filter_upwards [hs] with n hn ij
 rw [Pi.sub_apply,Pi.sub_apply,ha _ hn,slotDecode,slotLift_finite]
 exact scaleSlot_close c F v h d n (reduce_lift ..).symm _
private lemma finite_realization:SlotRealization c F (.finite v) h d I where
 bound z:=scaleSlot_bound c F v h (fun n i => liftSlot c F v h d n (z n i))
 carry z z':=by
  refine .of_bound (LocalBound.of_exact (Eventually.of_forall fun n ij => ?_))
  rw [Pi.sub_apply,Pi.add_apply,Pi.sub_apply,Pi.add_apply,slotDecode,slotDecode,slotDecode,
   slotLift_finite,slotLift_finite,slotLift_finite,← map_add]
  exact scaleSlot_close c F v h d n (by simp) _
 cover hx:=finite_cover c F h d I v hx
 faithful z hz:=by
  have hp:0<(v.p.val:ℝ):=by exact_mod_cast v.p.property.pos
  rw [cost_zero_iff_pairs]
  filter_upwards [tight c hz (sq_pos_of_pos (inv_pos.mpr hp))] with r hr
  rw [← reduce_lift c F v h d r.n (z _ r.i), ← reduce_lift c F v h d r.n (z _ r.j),
   reduce_eq]
  intro j
  specialize hr j
  rw [delta,slotDecode,slotDecode,slotLift_finite,slotLift_finite,← map_sub] at hr
  exact tail_test F h d v _ _ hr
end
section
variable {F} (v:IPlace F)
private def coord:v.Completion ≃L[ℝ] (Fin v.localDegree → ℝ):=
 (Module.finBasis ℝ v.Completion).equivFun.toContinuousLinearEquiv
variable {I c}
private lemma coord_bound {x:Lists I c v.Completion}
  (hx : ∀ n i j b, |coord v (x n i j) b| ≤ σ.rad n h):LocalBB σ h x:=by
 let L:=(coord v).symm.toContinuousLinearMap
 refine LocalBound.of_const_mul (C := ‖L‖) (Eventually.of_forall fun n ij => ?_)
 rw [← (coord v).symm_apply_apply (x n ij.1 ij.2)]
 refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
 exact (pi_norm_le_iff_of_nonneg (σ.rad_pos ..).le).mpr (hx _ _ _)
private lemma coord_tight {x:Lists I c v.Completion} (hx:Near σ h x):
  ∀ᶠ r in pairs σ I, ∀ j b, |coord v (delta x r j) b| < σ.rad r.n h:=by
 let L:=(coord v).toContinuousLinearMap
 have hp:0 < ‖L‖ + 1:=by positivity
 filter_upwards [tight c hx (inv_pos.mpr hp)] with r hr j b
 refine (norm_le_pi_norm (L (delta x r j)) b).trans_lt ((L.le_opNorm _).trans_lt ?_)
 apply (mul_le_mul_of_nonneg_left (hr j) (norm_nonneg L)).trans_lt
 rw [← mul_assoc, ← div_eq_mul_inv]
 exact mul_lt_of_lt_one_left (σ.rad_pos ..) ((div_lt_one hp).mpr (by linarith))
private lemma arch_coord (z : ∀ n,I n → slot c F (.infinite v) h d n) (n i j b):
  coord v (slotDecode c F (.infinite v) h d I z n i j) b =
   ((z n i j b).val:ℝ)*σ.rad n (h-d):=by
 change coord v ((coord v).symm _) b=_
 exact congrFun ((coord v).apply_symm_apply (fun j' => ((z n i j j').val:ℝ)*σ.rad n (h-d))) b
private lemma arch_bound (z : ∀ n,I n → slot c F (.infinite v) h d n):
  LocalBB σ h (slotDecode c F (.infinite v) h d I z):=by
 refine coord_bound h v (fun n i j b => ?_)
 rw [arch_coord,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (σ.rad_pos ..).le)]
 apply le_trans (b:=σ.rad n d*σ.rad n (h-d))
 · exact mul_le_mul_of_nonneg_right (Nat.lt_ceil.mp (ZMod.val_lt (z n i j b))).le (σ.rad_pos ..).le
 rw [← Scale.rad_add,add_sub_cancel]
private def Represents (x:Lists I c v.Completion)
  (z : ∀ n,I n → slot c F (.infinite v) h d n):Prop:=
 ∀ n i j b, ∃ m:ℤ,coord v (x n i j) b=m*σ.rad n (h-d)∧z n i j b=m
private lemma represents_decode (z : ∀ n,I n → slot c F (.infinite v) h d n):
  Represents h d v (slotDecode c F (.infinite v) h d I z) z:=by
 intro n i j b
 exact ⟨(z n i j b).val,by rw [arch_coord,Int.cast_natCast],
  by rw [Int.cast_natCast,ZMod.natCast_zmod_val]⟩
variable {v} {x y:Lists I c v.Completion} {z z' : ∀ n,I n → slot c F (.infinite v) h d n}
 {h d}
private lemma Represents.sub (hx:Represents h d v x z) (hy:Represents h d v y z'):
  Represents h d v (x-y) (z-z'):=by
 intro n i j b
 obtain ⟨m,hm,em⟩:=hx n i j b
 obtain ⟨k,hk,ek⟩:=hy n i j b
 refine ⟨m-k,by simp [hm,hk,sub_mul], ?_⟩
 rw [Int.cast_sub,← em,← ek]; rfl
private lemma Represents.deltaPair (hx:Represents h d v x z) (r:Pair I) (j b):
  ∃ m:ℤ,coord v (delta x r j) b=m*σ.rad r.n (h-d) ∧
   z r.n r.i j b-z r.n r.j j b=m:=by
 obtain ⟨m,hm,em⟩:=hx r.n r.i j b
 obtain ⟨k,hk,ek⟩:=hx r.n r.j j b
 exact ⟨m-k,by simp [delta,hm,hk,sub_mul],by rw [Int.cast_sub,em,ek]⟩
private lemma Represents.cost_zero (hx:Represents h d v x 0) (hb:LocalBB σ h x):
  cost σ x=0:=by
 rw [cost_zero_iff_pairs]
 filter_upwards [coord_tight h v (.of_bound hb)] with r hr
 funext j
 rw [← sub_eq_zero]
 apply (coord v).injective
 rw [map_zero]
 change coord v (delta x r j)=0
 funext b
 obtain ⟨m,hm,em⟩:=hx.deltaPair r j b
 have he:(m:Digit (σ.k r.n) d)=0:=em.symm.trans (sub_self _)
 specialize hr j b
 rw [hm,abs_mul,abs_of_pos (σ.rad_pos ..)] at hr
 have hl : |(m:ℝ)| < σ.rad r.n d:=by
  rw [← mul_lt_mul_iff_left₀ (σ.rad_pos r.n (h-d)), ← Scale.rad_add,add_sub_cancel]
  exact hr
 have ht : |m| < modulus (σ.k r.n) d:=by exact_mod_cast hl.trans_le (rad_le_modulus ..)
 have hm0:m=0:=by
  by_contra hn
  apply not_le.mpr ht
  apply Int.le_of_dvd (abs_pos.mpr hn)
  have hd:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he
  rcases le_total 0 m with ha|ha
  · rwa [abs_of_nonneg ha]
  · rwa [abs_of_nonpos ha,dvd_neg]
 simpa [hm0] using hm
private lemma Represents.faithful (hx:Represents h d v x z) (hb:Near σ (h-d) x):
  cost σ z=0:=by
 rw [cost_zero_iff_pairs]
 filter_upwards [coord_tight (h-d) v hb] with r hr
 funext j b
 obtain ⟨m,hm,em⟩:=hx.deltaPair r j b
 specialize hr j b
 rw [hm,abs_mul,abs_of_pos (σ.rad_pos ..)] at hr
 have hl : |(m:ℝ)| < 1:=by
  rw [← mul_lt_mul_iff_left₀ (σ.rad_pos r.n (h-d)),one_mul]
  exact hr
 have hm0:m=0:=Int.abs_lt_one_iff.mp (by exact_mod_cast hl)
 exact sub_eq_zero.mp (by rw [em,hm0,Int.cast_zero])
variable (h d)
private lemma rounded (x:Lists I c v.Completion):
  ∃ y z,Represents h d v y z∧LocalBB σ (h-d) (x-y):=by
 let m n i j b := ⌊coord v (x n i j) b/σ.rad n (h-d)⌋
 let y n i j:=(coord v).symm fun b => m n i j b*σ.rad n (h-d)
 have he n i j b:coord v (y n i j) b=m n i j b*σ.rad n (h-d):=by
  unfold y; rw [ContinuousLinearEquiv.apply_symm_apply]
 refine ⟨y,fun n i j b => m n i j b,fun n i j b => ⟨_,he n i j b,rfl⟩,
  coord_bound (h-d) v (fun n i j b => ?_)⟩
 have hp:=σ.rad_pos n (h-d)
 rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,map_sub,Pi.sub_apply,he,
  ← div_le_one hp, ← abs_of_pos hp, ← abs_div,abs_of_pos hp,
  sub_div,mul_div_cancel_right₀ _ hp.ne']
 exact (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le
variable (c I v)
private lemma arch_realization:SlotRealization c F (.infinite v) h d I where
 bound z:=arch_bound h d v z
 carry z z':=by
  have h:=((represents_decode h d v (z+z')).sub
   (represents_decode h d v z)).sub (represents_decode h d v z')
  rw [sub_sub,sub_sub,sub_self] at h
  exact .of_cost (h.cost_zero ((arch_bound _ _ _ _).sub
   ((arch_bound _ _ _ _).add (arch_bound _ _ _ _))))
 faithful z hz:=(represents_decode h d v z).faithful hz
 cover {x} hx:=by
  rcases le_total d 0 with hd|hd
  · exact ⟨0,.of_bound ((hx.sub (arch_bound h d v _)).mono (by linarith))⟩
  obtain ⟨y,z,hy,he⟩:=rounded h d (v:=v) x
  have hb:=hx.sub (he.mono (sub_le_self _ hd))
  rw [sub_sub_cancel] at hb
  have hr:=hy.sub (represents_decode h d v z)
  rw [sub_self] at hr
  refine ⟨z, ?_⟩
  rw [← sub_add_sub_cancel x y]
  exact .add (.of_bound he) (.of_cost (hr.cost_zero (hb.sub (arch_bound _ _ _ _))))
end
lemma slot_realization (c:Coords σ) (F:Level) (v:Place F) (h d:ℝ)
  (I:Index):SlotRealization c F v h d I:=by
 cases v
 · apply finite_realization
 · apply arch_realization
end CurveBSD.BSD.P2.Count.Proof
end
section
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open Filter CategoryTheory
namespace Count
open CountCat
variable {σ:Scale} {c c' c'':Coords σ} {F:Level} {p q r:Pole}
variable {I:Index} {x:Lists I c} {M N:Mat c c'}
lemma MatBound.run (hM:MatBound σ F (q-p) M) (hx:BB σ F p x):
  BB σ F q (run M x):=
 (hM.act hx c.slow).mono (sub_add_cancel ..).le
lemma room_ext (hp:p.Valid F) {Y:CountCat σ} {f g:room c F p ⟶ Y}
  (h : ∀ I x,BB σ F p x →
   app I f (roomRead c F p I x)=app I g (roomRead c F p I x)):f=g:=by
 apply hom_ext
 intro I u
 obtain ⟨x,hx,rfl⟩:=roomRead_surj hp u
 exact h I x hx
variable (hp:p.Valid F) (hq:q.Valid F)
include hp hq
lemma roomMap_read (hM:MatBound σ F (q-p) M) (hx:BB σ F p x):
  app I (roomMap c c' F p q M) (roomRead c F p I x) =
   roomRead c' F q I (run M x):=by
 unfold roomMap
 refine GoodRule.spec ?_ ⟨x,hx,rfl,rfl⟩
 constructor
 · intro I u
   obtain ⟨x,hx,rfl⟩:=roomRead_surj hp u
   exact ⟨_,x,hx,rfl,rfl⟩
 · rintro I _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,e,rfl⟩
   rw [roomRead_eq hq (hM.run hx) (hM.run hy), ← run_sub]
   exact le_antisymm ((cost_map_le σ (x-y) (fun n => (M n).mulVec)).trans
    ((roomRead_eq hp hx hy).mp e.symm).le) zero_le
 · rintro I _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩
   exact ⟨x+y,hx.add hy,roomRead_add hp hx hy,
    by rw [run_add,roomRead_add hq (hM.run hx) (hM.run hy)]⟩
 · rintro I J _ _ f ⟨x,hx,rfl,rfl⟩
   rw [reindex_roomRead hp hx,reindex_roomRead hq (hM.run hx)]
   exact ⟨_,hx.reindex f,rfl,rfl⟩
lemma roomIncl_read (hpq:p≤q) (hx:BB σ F p x):
  app I (roomIncl c F p q) (roomRead c F p I x)=roomRead c F q I x:=by
 classical
 rw [roomIncl,roomMap_read hp hq (MatBound.one.mono (sub_nonneg.mpr hpq)) hx,one_run]
lemma roomMap_add (hM:MatBound σ F (q-p) M) (hN:MatBound σ F (q-p) N):
  roomMap c c' F p q (M+N)=roomMap c c' F p q M+roomMap c c' F p q N:=by
 apply room_ext hp
 intro I x hx
 rw [roomMap_read hp hq (hM.add hN) hx,app_add,
  roomMap_read hp hq hM hx,roomMap_read hp hq hN hx,add_run]
 exact roomRead_add hq (hM.run hx) (hN.run hx)
lemma roomMap_comp (hr:r.Valid F) {D:Mat c' c''}
  (hM:MatBound σ F (q-p) M) (hD:MatBound σ F (r-q) D):
  roomMap c c' F p q M ≫ roomMap c' c'' F q r D =
   roomMap c c'' F p r (fun n => D n*M n):=by
 have h:=(hD.mul hM c'.slow).mono (sub_add_sub_cancel r q p).le
 apply room_ext hp
 intro I x hx
 rw [app_comp,roomMap_read hp hq hM hx,roomMap_read hq hr hD (hM.run hx),
  run_run,roomMap_read hp hr h hx]
lemma roomMap_congr (hM:MatBound σ F (q-p) M)
  (h : ∀ᶠ n in σ.f,M n=N n):
  roomMap c c' F p q M=roomMap c c' F p q N:=by
 have hN:=hM.congr h
 apply room_ext hp
 intro I x hx
 rw [roomMap_read hp hq hM hx,roomMap_read hp hq hN hx,
  roomRead_eq hq (hM.run hx) (hN.run hx)]
 refine (cost_congr (y:=0) ?_).trans (cost_zero σ)
 filter_upwards [h] with n hn
 funext i; simp [run,hn]
lemma roomMap_zero:
  roomMap c c' F p q 0=0:=by
 apply room_ext hp
 intro I x hx
 rw [app_zero,roomMap_read hp hq MatBound.zero hx,zero_run,roomRead_zero hq]
lemma roomMap_one [∀ n,DecidableEq (c n)] (h:p≤q):
  roomMap c c F p q 1=roomIncl c F p q:=by
 apply room_ext hp
 intro I x hx
 rw [roomMap_read hp hq (MatBound.one.mono (sub_nonneg.mpr h)) hx,one_run,
  roomIncl_read hp hq h hx]
omit hq in
lemma roomIncl_refl:roomIncl c F p p=𝟙 _:=by
 apply room_ext hp
 intro I x hx
 rw [app_id,roomIncl_read hp hp le_rfl hx]
lemma roomIncl_comp (hr:r.Valid F) (h:p≤q) (k:q≤r):
  roomIncl c F p q ≫ roomIncl c F q r=roomIncl c F p r:=by
 apply room_ext hp
 intro I x hx
 rw [app_comp,roomIncl_read hp hq h hx,
  roomIncl_read hq hr k (hx.mono h),roomIncl_read hp hr (h.trans k) hx]
lemma roomIncl_mono (h:p≤q):Mono (roomIncl c F p q) where
 right_cancellation f g e:=by
  apply hom_ext
  intro I x
  obtain ⟨a,ha,ea⟩:=roomRead_surj hp (app I f x)
  obtain ⟨b,hb,eb⟩:=roomRead_surj hp (app I g x)
  rw [← ea, ← eb,roomRead_eq hp ha hb,
   ← roomRead_eq hq (ha.mono h) (hb.mono h), ← roomIncl_read hp hq h ha,
   ← roomIncl_read hp hq h hb,ea,eb, ← app_comp, ← app_comp,e]
end CurveBSD.BSD.P2.Count
end
section
namespace CurveBSD.BSD.P2
namespace Count
lemma slot_realization {σ:Scale} (c:Coords σ) (F:Level) (v:Place F) (h d:ℝ)
  (I:Index):SlotRealization c F v h d I:=by
 exact Proof.slot_realization c F v h d I
end CurveBSD.BSD.P2.Count
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter
namespace Count
variable {σ:Scale} {c:Coords σ} {F:Level} {v:Place F} {h d:ℝ} {I J:Index}
private lemma codec_BX36e213e8c8a7 (c:Coords σ) (F:Level) (v:Place F) (h d:ℝ) (I:Index):
  Codec ((slot c F v h d).test I) (slotDecode c F v h d I)
   { carrier:={x | Near σ (h-d) x}
     , zero_mem':=Near.zero
     , add_mem':=Near.add
     , neg_mem':=Near.neg }
   (LocalBB σ h) (slotRead c F v h d I) where
 carry:=(slot_realization c F v h d I).carry
 ker z:=by
  rw [← map_zero ((slot c F v h d).test I),Reduced.mk_eq_mk,sub_zero]
  refine ⟨(slot_realization c F v h d I).faithful z,fun hz => ?_⟩
  exact Near.of_cost <| le_antisymm ((cost_map_le σ z _).trans hz.le) zero_le
 read {x} hx:=by
  have g:=(slot_realization c F v h d I).cover hx
  exact ⟨g.choose,g.choose_spec,by rw [slotRead,dite_eq_left g]⟩
lemma slotDecode_bound (z):LocalBB σ h (slotDecode c F v h d I z):=
 (slot_realization c F v h d I).bound z
variable {x y:Lists I c v.Completion}
lemma slotRead_test (hx:LocalBB σ h x) (z):
  slotRead c F v h d I x=(slot c F v h d).test I z ↔
   Near σ (h-d) (x-slotDecode c F v h d I z):=
 (codec_BX36e213e8c8a7 c F v h d I).read_test hx z
lemma slotRead_eq (hx:LocalBB σ h x) (hy:LocalBB σ h y):
  slotRead c F v h d I x=slotRead c F v h d I y ↔ Near σ (h-d) (x-y):=
 (codec_BX36e213e8c8a7 c F v h d I).read_eq hx hy
lemma slotRead_add (hx:LocalBB σ h x) (hy:LocalBB σ h y):
  slotRead c F v h d I (x+y)=slotRead c F v h d I x+slotRead c F v h d I y:=
 (codec_BX36e213e8c8a7 c F v h d I).read_add hx hy (hx.add hy)
lemma slotRead_zero:slotRead c F v h d I 0=0:=by
 simpa using slotRead_add (c:=c) (I:=I) (F:=F) (v:=v) (h:=h) (d:=d) LocalBB.zero LocalBB.zero
lemma slotRead_decode (z):
  slotRead c F v h d I (slotDecode c F v h d I z)=(slot c F v h d).test I z:=by
 rw [slotRead_test (slotDecode_bound z),sub_self]; exact Near.zero
lemma slotRead_surj (u:(slot c F v h d).Test I):
  ∃ x,LocalBB σ h x∧slotRead c F v h d I x=u:=by
 obtain ⟨z,rfl⟩:=Reduced.mk_surj u
 exact ⟨_,slotDecode_bound z,slotRead_decode z⟩
lemma reindex_slotRead (hx:LocalBB σ h x) (f : ∀ n,J n → I n):
  Reduced.reindex (J:=J) f (slotRead c F v h d I x) =
   slotRead c F v h d J (fun n j => x n (f n j)):=by
 obtain ⟨z,hz⟩:=Reduced.mk_surj (slotRead c F v h d I x)
 rw [← hz]
 symm
 apply (slotRead_test (hx.reindex f) (fun n j => z n (f n j))).mpr
 exact ((slotRead_test hx z).mp hz.symm).reindex f
end CurveBSD.BSD.P2.Count
end
section
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open Filter CategoryTheory
namespace Count
open CountCat
variable {σ:Scale} {c c' c'':Coords σ}
variable {h d h' d' h'' d'':ℝ} {I:Index}
section
variable {K:Type} [SeminormedRing K] {A B:ℕ → Type}
structure Safe (σ:Scale) (h d h' d':ℝ) (M : ∀ n,Matrix (B n) (A n) K):Prop where
 ceiling:LocalMatBound σ (h'-h) M
 precision:LocalMatBound σ ((h'-d')-(h-d)) M
namespace Safe
variable {M N : ∀ n,Matrix (B n) (A n) K}
lemma of_bound {b} (hM:LocalMatBound σ b M) (hc:b+h≤h')
  (hp:b+(h-d)≤h'-d'):Safe σ h d h' d' M:=
 ⟨hM.mono (by linarith),hM.mono (by linarith)⟩
lemma of_shorter (hM:LocalMatBound σ (h'-h) M) (hd:d'≤d):
  Safe σ h d h' d' M:=of_bound hM (by linarith) (by linarith)
lemma run {M:Mat c c' K} {x:Lists I c K}
  (hM:Safe σ h d h' d' M) (hx:LocalBB σ h x):
  LocalBB σ h' (run M x):=
 (hM.ceiling.act hx c.slow).mono (by linarith)
end Safe
end
variable {F:Level} {v:Place F} {x:Lists I c v.Completion}
variable {M N:Mat c c' v.Completion}
lemma slotMap_read (hM:Safe σ h d h' d' M) (hx:LocalBB σ h x):
  app I (slotMap c c' F v h d h' d' M) (slotRead c F v h d I x) =
   slotRead c' F v h' d' I (run M x):=by
 unfold slotMap
 refine GoodRule.spec ?_ ⟨x,hx,rfl,rfl⟩
 constructor
 · intro I u
   obtain ⟨x,hx,rfl⟩:=slotRead_surj u
   exact ⟨_,x,hx,rfl,rfl⟩
 · rintro I _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,e,rfl⟩
   rw [slotRead_eq (hM.run hx) (hM.run hy), ← run_sub]
   rw [slotRead_eq hy hx] at e
   exact (Near.run (by simpa using e.neg:Near σ (h-d) (x-y)) hM.precision c.slow).mono (by linarith)
 · rintro I _ _ _ _ ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩
   exact ⟨x+y,hx.add hy,slotRead_add hx hy,
    by rw [run_add,slotRead_add (hM.run hx) (hM.run hy)]⟩
 · rintro I J _ _ f ⟨x,hx,rfl,rfl⟩
   rw [reindex_slotRead hx,reindex_slotRead (hM.run hx)]
   exact ⟨_,hx.reindex f,rfl,rfl⟩
end CurveBSD.BSD.P2.Count
end
section
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open Filter CategoryTheory
namespace Count
open CountCat
variable {σ:Scale}
variable {c c':Coords σ} {F:Level} {v:Place F} {p q:Pole} {h d h' d':ℝ}
variable {I:Index} {x:Lists I c}
end CurveBSD.BSD.P2.Count
end
section
open Filter
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory Filter
variable {R S:Type} [CommRing R] [CommRing S]
namespace LineMod.Trans
variable [Algebra R S] {M:LineMod R} {N:LineMod S}
variable (f:Trans (algebraMap R S) M N) (W:Submonoid R) [IsLocalization W S]
lemma localization:
  (∀ y:N, ∃ (r:W) (x:M),f x=algebraMap R S r•y) ∧
  (∀ {x₁ x₂},f x₁=f x₂ → ∃ r:W,(r:R)•x₁=(r:R)•x₂):=by
 let:=Module.compHom N (algebraMap R S)
 let:IsScalarTower R S N:=⟨fun r s y =>
  (congrArg (· • y) (Algebra.smul_def r s)).trans (mul_smul _ _ _)⟩
 have:=(isLocalizedModule_iff_isBaseChange W S _).mpr f.isBaseChange
 constructor
 · intro y
   obtain ⟨⟨x,r⟩,e⟩:=IsLocalizedModule.surj W f.restrict y
   exact ⟨r,x,e.symm⟩
 · exact fun h => IsLocalizedModule.exists_of_eq (f:=f.restrict) h
end LineMod.Trans
variable {X:Sch R} {p q:X.Arg}
namespace LineBundle
open LineMod
variable {L M:LineBundle X}
lemma transport_tmul (i:p ⟶ q) (a:M.modAt p) (b:L.modAt p):
  (M*L).transport i (tmul a b)=tmul (M.transport i a) (L.transport i b):=
 Trans.tensor_tmul ..
namespace Section
variable (s:L.Section)
abbrev coordAt (d:(L.modAt p).Frame):=d.coord (s.atArg p)
lemma isUnit_coordAt (d:(L.modAt p).Frame) (i:p ⟶ q):
  IsUnit (i.φ (s.coordAt d)) ↔ s.basicOpen.contains q.x:=by
 rw [coordAt,(L.transport i).coord,s.transport,← isFrame_one]
 exact isFrame_equiv (P:=1) ..
lemma pow_atArg (d:(L.modAt p).Frame) (n:ℕ):
  (s.pow n).atArg p=(s.coordAt d)^n•(d.pow n).val:=by
 apply (d.pow n).coord.injective
 change (d.pow n).coord (tpow (s.atArg p) n)=_
 simp [coordAt]
lemma tmul_pow_atArg (d:(L.modAt p).Frame) (a:M.modAt p) (n:ℕ):
  tmul a ((s.pow n).atArg p)=tmul ((s.coordAt d)^n•a) (d.pow n).val:=by
 rw [s.pow_atArg d]
 exact (TensorProduct.smul_tmul ..).symm
private lemma local_eq (d:(L.modAt p).Frame) (a b:M.modAt p)
  (h : ∀ {q:X.Arg} (i:p ⟶ q),s.basicOpen.contains q.x →
   M.transport i a=M.transport i b):
  ∀ᶠ n:ℕ in atTop,tmul a ((s.pow n).atArg p)=tmul b ((s.pow n).atArg p):=by
 let f:=s.coordAt d
 let T:=Localization.Away f
 let i:=p.underHom (.of (algebraMap p T))
 have e:=h i ((s.isUnit_coordAt d i).mp (IsLocalization.Away.algebraMap_isUnit f (S:=T)))
 obtain ⟨⟨_,m,rfl⟩,hm⟩:=(Trans.localization (S:=T) (M.transport i) (.powers f)).2 e
 change f^m•a=f^m•b at hm
 filter_upwards [eventually_ge_atTop m] with n hn
 rw [s.tmul_pow_atArg d,s.tmul_pow_atArg d]
 congr 1
 rw [← Nat.sub_add_cancel hn,pow_add,mul_smul,mul_smul,hm]
variable {U:X.OpenSub}
private def ExtendsAt (a:M.modAt p) (t:(M.pull U.ι).Section):Prop:=
 ∀ {q:X.Arg} (i:p ⟶ q) (h:U.contains q.x),
  M.transport i a=t.app ⟨q.x,h⟩
private lemma ExtendsAt.tmul {a:M.modAt p} {t:(M.pull U.ι).Section}
  (ha:ExtendsAt a t):
  ExtendsAt (M:=M*L) (tmul a (s.atArg p)) (t.mul (s.pull U.ι)):=by
 intro q i h
 rw [transport_tmul,ha i h,s.transport]
 rfl
private lemma open_transport (t:(M.pull U.ι).Section) (i:p ⟶ q)
  (hp:U.contains p.x) (hq:U.contains q.x):
  M.transport i (t.app ⟨p.x,hp⟩)=t.app ⟨q.x,hq⟩:=
 t.naturality (x:=⟨p.x,hp⟩) (y:=⟨q.x,hq⟩) i.φ i.base.w (Subtype.ext i.comm)
private lemma ExtendsAt.global {u:M.Section} {t:(M.pull U.ι).Section}
  (ha:ExtendsAt (u.atArg p) t) (hp:p.Covers):
  u.pull U.ι=t:=by
 apply (hp.ctx.pull U.ι).section_ext
 intro q i
 exact (u.transport i).symm.trans (ha i q.x.property)
private lemma eventual_of_local {H:X.SingleCover} (d:(L.modAt H.p).Frame)
  {t:(M.pull s.basicOpen.ι).Section}
  {a:M.modAt H.p} (ha:ExtendsAt a t):
  ∀ᶠ n:ℕ in atTop, ∃ u:(M*L^n).Section,
   u.pull s.basicOpen.ι=t.mul ((s.pow n).pull s.basicOpen.ι):=by
 have e:=s.local_eq ((L.transport H.i).frame d) (M.transport H.i a) (M.transport H.j a)
  (fun k h => by rw [transport_transport,transport_transport,ha _ h,ha _ h])
 filter_upwards [e] with n hn
 obtain ⟨u,hu⟩:=H.section_desc (L:=M*L^n) (v:=tmul a ((s.pow n).atArg H.p)) (by
  simpa only [transport_tmul,Section.transport] using hn)
 refine ⟨u,ExtendsAt.global ?_ H.covers⟩
 rw [hu]
 exact ha.tmul (s.pow n)
variable (t:(M.pull s.basicOpen.ι).Section)
private lemma exists_local (d:(L.modAt p).Frame):
  ∃ (n:ℕ) (a:(M*L^n).modAt p),ExtendsAt a (t.mul ((s.pow n).pull s.basicOpen.ι)):=by
 let f:=s.coordAt d
 let T:=Localization.Away f
 let q:=p.under (.of (algebraMap p T))
 let i:p ⟶ q:=p.underHom _
 have hq:=(s.isUnit_coordAt d i).mp (IsLocalization.Away.algebraMap_isUnit f (S:=T))
 let b:=t.app ⟨q.x,hq⟩
 obtain ⟨⟨_,n,rfl⟩,a,e⟩:=(Trans.localization (S:=T) (M.transport i) (.powers f)).1 b
 change M.transport i a=i.φ (f^n)•b at e
 refine ⟨n,tmul a (d.pow n).val,?_⟩
 let u:((M*L^n).pull s.basicOpen.ι).Section:=t.mul ((s.pow n).pull s.basicOpen.ι)
 have g:(M*L^n).transport i (tmul a (d.pow n).val)=u.app ⟨q.x,hq⟩:=by
  change _=tmul b ((s.pow n).atArg q)
  rw [transport_tmul,e, ← (s.pow n).transport i,s.pow_atArg d,Trans.map_smul]
  exact TensorProduct.smul_tmul ..
 intro r k hr
 have hu:=(s.isUnit_coordAt d k).mpr hr
 let j:=Sch.Arg.factor i k (IsLocalization.Away.lift f hu)
  (RingHom.ext (IsLocalization.Away.lift_eq _ hu))
 have hj:i ≫ j=k:=Sch.Arg.hom_ext (RingHom.ext (IsLocalization.Away.lift_eq _ hu))
 rw [← hj,← transport_transport,g]
 exact open_transport u j hq hr
private lemma combine {m n:ℕ}
  {u:(M*L^m*L^n).Section}
  (hu:u.pull s.basicOpen.ι =
   (t.mul ((s.pow m).pull s.basicOpen.ι)).mul ((s.pow n).pull s.basicOpen.ι)):
  ∃ v:(M*L^(m+n)).Section,
   v.pull s.basicOpen.ι=t.mul ((s.pow (m+n)).pull s.basicOpen.ι):=by
 let e:=(Iso.assoc M (L^m) (L^n)).trans ((Iso.refl M).tensor (Iso.powAdd L m n))
 refine ⟨e.sections u,Section.ext ?_⟩
 rintro _ _ _ ⟨x,hx⟩
 let d:(L.fiber x).Frame:=⟨_,hx⟩
 let a:M.fiber x:=t.app ⟨x,hx⟩
 have h:u.app x=tmul (tmul a (tpow d.val m)) (tpow d.val n):=
  congrArg (fun w => w.app ⟨x,hx⟩) hu
 change e.app x (u.app x)=tmul a (tpow d.val _)
 rw [h, ← Frame.val_pow,← Frame.val_pow,← Frame.val_pow,← Frame.map_powAdd]
 change tcongr (LinearEquiv.refl ..) ((L.fiber x).powAdd m n)
  (((M.fiber x).assoc ((L.fiber x)^m) ((L.fiber x)^n))
   (tmul (tmul a (d.pow m).val) (d.pow n).val))=_
 rw [assoc_tmul,tcongr_tmul]; rfl
lemma eventually_extend [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom]:
  ∀ᶠ n:ℕ in atTop, ∃ u:(M*L^n).Section,
   u.pull s.basicOpen.ι=t.mul ((s.pow n).pull s.basicOpen.ι):=by
 obtain ⟨H,⟨d⟩⟩:=Sch.SingleCover.exists_ctx L.frameCtx
 obtain ⟨m,a,ha⟩:=s.exists_local t d
 rw [← map_add_atTop_eq_nat m,eventually_map]
 filter_upwards [s.eventual_of_local d ha] with n hn
 obtain ⟨u,hu⟩:=hn
 rw [Nat.add_comm]
 exact s.combine t hu
end Section
end LineBundle
namespace Sch
universe u
def DivisorialFamily {ι:Type u} (L:ι → LineBundle X):Prop:=
 ∀ p:X.scheme.left, ∃ (i:ι) (s:(L i).Section),
  p∈s.basicOpen.opens∧s.basicOpen.obj.Aff
def Divisorial (X:Sch R):Prop:=DivisorialFamily (X:=X) id
lemma DivisorialFamily.bc {ι:Type u} {L:ι → LineBundle X}
  (h:DivisorialFamily L) (f:R →+* S):
  DivisorialFamily (fun i => (L i).bc f):=by
 intro p
 obtain ⟨i,s,hp,hA⟩:=h (X.bcProj f p)
 refine ⟨i,s.bc f,?_⟩
 rw [LineBundle.Section.basicOpen_bc,OpenSub.opens_bc,OpenSub.obj_bc]
 exact ⟨hp,inferInstance⟩
def Arg.global (X:Sch R) [X.Aff]:X.Arg:=Arg.of X.gpt
def Arg.fromGlobal [X.Aff] (p:X.Arg):global X ⟶ p:=
 hom _ (eval_over _) (map_eval_gpt _)
lemma Arg.fromGlobal_comp [X.Aff] (i:p ⟶ q):
  p.fromGlobal ≫ i=q.fromGlobal:=
 hom_ext (RingHom.ext fun a => (Arg.eval_map i a).symm)
end Sch
namespace LineBundle
open Sch
variable (M:LineBundle X)
def affineSection [X.Aff] (a:M.fiber X.gpt):M.Section where
 app x:=M.transport (Arg.of x).fromGlobal a
 naturality i h e:=(M.transport_transport (Arg.fromGlobal _) (Arg.hom i h e) a).trans (by rw [Arg.fromGlobal_comp])
lemma exists_basicOpen_aff [X.Aff] (p:X.scheme.left):
  ∃ s:M.Section,p∈s.basicOpen.opens:=by
 obtain ⟨_,_,_,_,x,rfl⟩:=Sch.exists_support_ac p
 simp only [← OpenSub.contains_local,Section.mem_basicOpen_field]
 by_contra! h
 let d:(M.fiber x).Frame:=Classical.ofNonempty
 apply ((M.fiber x).isFrame_field _).mp d.spans
 generalize d.val=a
 induction a using (M.transport (Arg.of x).fromGlobal).ind
 · rename_i b; exact h (M.affineSection b)
 · rfl
 · simp_all
 · simp_all
variable [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom]
open Section
lemma eventual_support {L:LineBundle X} (s:L.Section)
  [s.basicOpen.obj.Aff] {p:X.scheme.left} (hp:p∈s.basicOpen.opens):
  ∃ V:X.scheme.left.Opens,p∈V ∧
   ∀ᶠ n:ℕ in atTop, ∃ t:(M*L^n).Section,V≤t.basicOpen.opens:=by
 let u:=s.basicOpen.ι
 obtain ⟨x,rfl⟩:p∈Set.range u.scheme.left:=by rw [OpenSub.range_ι]; exact hp
 obtain ⟨t,hx⟩:=(M.pull u).exists_basicOpen_aff x
 refine ⟨⟨_,u.scheme.left.isOpenEmbedding.isOpenMap _ t.basicOpen.opens.isOpen⟩,
  ⟨x,hx,rfl⟩,?_⟩
 filter_upwards [s.eventually_extend t] with n hn
 obtain ⟨v,h⟩:=hn
 suffices (v.basicOpen.pull u).opens=t.basicOpen.opens by
  rw [OpenSub.opens_pull] at this
  exact ⟨v,Set.image_subset_iff.mpr (show t.basicOpen.opens≤_ from this.ge)⟩
 have hf:((s.pow n).pull u).IsFrame:=((s.pow n).pull u).isFrame_iff.mpr fun x => by
  let d:=s.isFrame_basicOpen.frame x
  change ((L.fiber x.val)^n).IsFrame (LineMod.tpow d.val n)
  rw [← LineMod.Frame.val_pow]
  exact (d.pow n).spans
 rw [← basicOpen_pull,h,basicOpen_mul,show _=⊤ from hf,inf_top_eq]
lemma eventually_covered {ι:Type*} {L:ι → LineBundle X} (h:DivisorialFamily L):
  ∃ (I:Type) (_:Finite I) (a:I → ι),
   ∀ᶠ n:ℕ in atTop, ∃ t:(j:I) → (M*L (a j)^n).Section,
    ⨆ j,(t j).basicOpen=⊤:=by
 have hp (p:X.scheme.left):
   ∃ (i:ι) (V:X.scheme.left.Opens),p∈V ∧
    ∀ᶠ n:ℕ in atTop, ∃ t:(M*L i^n).Section,V≤t.basicOpen.opens:=by
  obtain ⟨i,s,hs,ha⟩:=h p
  exact ⟨i,M.eventual_support s hs⟩
 choose i V hV ht using hp
 have:=QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
 obtain ⟨I,hI⟩:=isCompact_univ.elim_finite_subcover _ (fun p => (V p).isOpen)
  (fun p _ => Set.mem_iUnion.mpr ⟨p,hV p⟩)
 refine ⟨I,inferInstance,fun j => i j,?_⟩
 filter_upwards [eventually_all.mpr (fun j:I => ht j)] with n hn
 choose t ht using hn
 refine ⟨t,OpenSub.opens_injective ?_⟩
 rw [OpenSub.opens_iSup,OpenSub.opens_top]
 refine top_unique fun p _ => ?_
 obtain ⟨j,hj,e⟩:=Set.mem_iUnion₂.mp (hI (Set.mem_univ p))
 exact (le_iSup (fun k:I => (t k).basicOpen.opens) (⟨j,hj⟩:I)) (ht _ e)
end LineBundle
end CurveBSD.BSD.Common
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2
open CurveBSD
open CategoryTheory CategoryTheory Limits Count
namespace CountCat
variable {σ:Scale} {X Y:CountCat σ} {I J:Index}
lemma has_retraction (f:X ⟶ Y) [Mono f] : ∃ g,f ≫ g=𝟙 _:=by
 obtain ⟨g,h⟩:=split f
 exact ⟨g,(cancel_mono f).mp (by simpa)⟩
lemma has_section (f:X ⟶ Y) [Epi f] : ∃ g,g ≫ f=𝟙 _:=by
 obtain ⟨g,h⟩:=split f
 exact ⟨g,(cancel_epi f).mp (by simpa)⟩
lemma app_surjective (I:Index) (f:X ⟶ Y) [Epi f]:
  Function.Surjective (app I f):=by
 obtain ⟨g,h⟩:=has_section f
 exact fun x => ⟨app I g x,by rw [← app_comp,h,app_id]⟩
lemma mono_of_app {f:X ⟶ Y} (h : ∀ I,Function.Injective (app I f)):Mono f where
 right_cancellation _ _ e:=hom_ext fun I x =>
  h I (by rw [← app_comp, ← app_comp,e])
def In (x:X.Test I) (S:Subobject X):Prop:=
 ∃ y,app I S.arrow y=x
variable {x y:X.Test I} {S T:Subobject X}
@[simp] theorem in_arrow (S:Subobject X) (z):In (app I S.arrow z) S:=⟨z,rfl⟩
@[simp] theorem zero_in:In (0:X.Test I) S:=⟨_,map_zero _⟩
namespace In
lemma add (hx:In x S) (hy:In y S):In (x+y) S:=by
 obtain ⟨a,rfl⟩:=hx; obtain ⟨b,rfl⟩:=hy; exact ⟨_,map_add _ _ _⟩
lemma mono (hx:In x S) (h:S≤T):In x T:=by
 obtain ⟨a,rfl⟩:=hx
 exact ⟨app I (S.ofLE T h) a,by rw [← app_comp,Subobject.ofLE_arrow]⟩
end In
lemma in_iff_proj:In x S ↔ app I S.proj x=0:=by
 constructor
 · rintro ⟨a,rfl⟩
   rw [← app_comp,cokernel.condition,app_zero]
 · intro hx
   obtain ⟨r,hr⟩:=has_retraction S.arrow
   have h:S.arrow ≫ (𝟙 _-r ≫ S.arrow)=0:=by
    rw [Preadditive.comp_sub,Category.comp_id, ← Category.assoc,hr,Category.id_comp,sub_self]
   have:app I (𝟙 _-r ≫ S.arrow) x=0:=by
    rw [← cokernel.π_desc _ _ h,app_comp,hx,map_zero]
   rw [app_sub,app_id,app_comp,sub_eq_zero] at this
   exact ⟨_,this.symm⟩
lemma le_of_in (h : ∀ (I:Index) (x:X.Test I),In x S → In x T):S≤T:=by
 have hz:S.arrow ≫ T.proj=0:=
  hom_ext fun I x => by
   rw [app_comp,app_zero, ← in_iff_proj]; exact h _ _ (in_arrow _ _)
 exact Subobject.le_of_comm (Abelian.monoLift T.arrow S.arrow hz) (Abelian.monoLift_comp _ _ hz)
lemma eq_of_in (h : ∀ (I:Index) (x:X.Test I),In x S ↔ In x T):S=T:=
 le_antisymm (le_of_in fun _ _ => (h ..).mp) (le_of_in fun _ _ => (h ..).mpr)
lemma in_mk {f:Y ⟶ X} [Mono f]:
  In x (Subobject.mk f) ↔ ∃ z,app I f z=x:=by
 constructor
 · rintro ⟨z,rfl⟩
   exact ⟨app I (Subobject.underlyingIso f).hom z,by
    rw [← app_comp,Subobject.underlyingIso_hom_comp_eq_mk]⟩
 · rintro ⟨z,rfl⟩
   exact ⟨app I (Subobject.underlyingIso f).inv z,by
    rw [← app_comp,Subobject.underlyingIso_arrow]⟩
@[simp] theorem in_top:In x ⊤:=by
 rw [Subobject.top_eq_id,in_mk]; exact ⟨x,rfl⟩
@[simp] theorem in_bot:In x ⊥ ↔ x=0:=by
 refine ⟨?_,fun h => h ▸ zero_in⟩
 rintro ⟨a,rfl⟩; rw [Subobject.bot_arrow,app_zero]
lemma in_image {f:Y ⟶ X}:
  In x (imageSubobject f) ↔ ∃ z,app I f z=x:=by
 refine (in_mk (f:=image.ι f)).trans ?_
 constructor
 · rintro ⟨z,rfl⟩
   obtain ⟨y,rfl⟩:=app_surjective I (factorThruImage f) z
   exact ⟨y,by rw [← app_comp,image.fac]⟩
 · rintro ⟨z,rfl⟩
   exact ⟨app I (factorThruImage f) z,by rw [← app_comp,image.fac]⟩
@[simp] theorem in_kernel {f:X ⟶ Y}:
  In x (kernelSubobject f) ↔ app I f x=0:=by
 refine (in_mk (f:=kernel.ι f)).trans ?_
 constructor
 · rintro ⟨z,rfl⟩; rw [← app_comp,kernel.condition,app_zero]
 · intro h
   obtain ⟨r,hr⟩:=split f
   have hz:(𝟙 _-f ≫ r) ≫ f=0:=by simp [Preadditive.sub_comp,hr]
   exact ⟨app I (kernel.lift _ _ hz) x,by
    rw [← app_comp,kernel.lift_ι,app_sub,app_id,app_comp,h,map_zero,sub_zero]⟩
lemma in_push {f:X ⟶ Y} {y:Y.Test I}:
  In y (S.push f) ↔ ∃ x,In x S∧app I f x=y:=by
 rw [Subobject.push,in_image]
 constructor
 · rintro ⟨z,rfl⟩; exact ⟨_,in_arrow S z,by rw [app_comp]⟩
 · rintro ⟨_,⟨z,rfl⟩,rfl⟩; exact ⟨z,by rw [app_comp]⟩
lemma In.app (hx:In x S) (f:X ⟶ Y):In (app I f x) (S.push f):=
 in_push.mpr ⟨_,hx,rfl⟩
@[simp] theorem in_pull {f:X ⟶ Y} {U:Subobject Y}:
  In x (U.pull f) ↔ In (app I f x) U:=by
 have pb:=Subobject.isPullback f U
 rw [Subobject.pull]
 constructor
 · rintro ⟨z,rfl⟩
   rw [← app_comp, ← pb.w,app_comp]
   exact in_arrow _ _
 · intro hx
   have hz:In x (kernelSubobject (f ≫ U.proj)):=by
    rw [in_kernel,app_comp, ← in_iff_proj]
    exact hx
   obtain ⟨a,ha⟩:=(in_mk (f:=kernel.ι (f ≫ U.proj))).mp hz
   have hk:(kernel.ι (f ≫ U.proj) ≫ f) ≫ U.proj=0:=by
    rw [Category.assoc,kernel.condition]
   exact ⟨app I (pb.lift _ _ (Abelian.monoLift_comp U.arrow _ hk)) a,by
    rw [← app_comp,pb.lift_snd,ha]⟩
@[simp] theorem in_inf:In x (S⊓T) ↔ In x S∧In x T:=by
 let U:=(T.pull S.arrow).push S.arrow
 have h:U≤S⊓T:=le_inf
  (le_of_in fun _ _ hx => by obtain ⟨_,_,rfl⟩:=in_push.mp hx; exact in_arrow _ _)
  (le_of_in fun _ _ hx => by obtain ⟨_,h,rfl⟩:=in_push.mp hx; exact in_pull.mp h)
 constructor
 · exact fun hx => ⟨hx.mono inf_le_left,hx.mono inf_le_right⟩
 · rintro ⟨⟨_,rfl⟩,ht⟩; exact ((in_pull.mpr ht).app _).mono h
lemma in_sup:In x (S⊔T) ↔ ∃ a b,In a S∧In b T∧a+b=x:=by
 constructor
 · intro hx
   have h:S⊔T≤(T.push S.proj).pull S.proj:=by
    apply sup_le
    · apply le_of_in
      intro I y hy
      rw [in_pull,in_iff_proj.mp hy]; exact zero_in
    · exact le_of_in fun _ _ ht => in_pull.mpr (ht.app _)
   obtain ⟨b,hb,e⟩:=in_push.mp (in_pull.mp (hx.mono h))
   exact ⟨x-b,b,by rw [in_iff_proj,map_sub,e,sub_self],hb,sub_add_cancel _ _⟩
 · rintro ⟨_,_,ha,hb,rfl⟩; exact (ha.mono le_sup_left).add (hb.mono le_sup_right)
end CurveBSD.BSD.P2.CountCat
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology CurveBSD.BSD.P2.Count
namespace Pencil
variable (P:Pencil)
lemma power_posPart (a:ℚ) (k:ℕ):P.power a⁺ k=P.power a k:=by
 rcases le_total 0 a with h|h
 · rw [posPart_of_nonneg h]
 · rw [posPart_of_nonpos h,power,zero_mul,zero_div,Nat.floor_zero,
    power,Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
     (mul_nonpos_of_nonpos_of_nonneg h (by positivity)) (by positivity))]
lemma tendsto_card_hMon_any (u:Factorial) (a:ℚ):
  Tendsto (fun n => (Fintype.card (P.HMon (P.power a n.factorial)):ℝ)/n.factorial)
   u.f (𝓝 (a⁺ : ℚ)):=by
 simpa only [power_posPart] using P.tendsto_card_hMon (posPart_nonneg a) u.tendsto_factorial
end Pencil
namespace Canvas
lemma rows_of_nonpos {t:ℝ} (h:t≤0) (n:ℕ):rows t n=0:=
 Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
lemma tendsto_rows (u:Factorial) (t:ℝ):
  Tendsto (fun n => (rows t n:ℝ)/n.factorial) u.f (𝓝 t⁺):=by
 rcases le_total t 0 with h|h
 · rw [posPart_of_nonpos h]
   simp only [rows_of_nonpos h,Nat.cast_zero,zero_div]
   exact tendsto_const_nhds
 rw [posPart_of_nonneg h]
 have h':Tendsto (fun n => t-1/(n.factorial:ℝ)) u.f (𝓝 t):=by
  simpa only [sub_zero] using tendsto_const_nhds (x:=t) |>.sub
   (u.tendsto_factorial_real.const_div_atTop 1)
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le h' tendsto_const_nhds <;>
  intro n <;> have hk:(0:ℝ)<n.factorial:=by exact_mod_cast Nat.factorial_pos n
 · rw [le_div_iff₀ hk,sub_mul,div_mul_cancel₀ _ hk.ne',mul_comm,sub_le_iff_le_add]
   exact (Nat.lt_floor_add_one _).le
 · rw [div_le_iff₀ hk,mul_comm]
   exact Nat.floor_le (by positivity)
variable (C:Canvas) {ι:Type} (P:ι → Pencil) (a:ι → ℚ)
lemma factor_pos:0<C.F.degree*C.c:=
 mul_pos (by exact_mod_cast C.F.degree_pos) C.c_pos
lemma scale_s (ι:Type) (n):
  (C.scale ι).s n=(n.factorial:ℝ)^(Nat.card ι+1)*(C.F.degree*C.c):=
 C.u.scale_s _ C.factor_pos n
lemma normalized_tendsto (ι:Type) {m:ℕ → ℕ} {x:ℝ}
  (h:Tendsto (fun n => (m n:ℝ)/(n.factorial:ℝ)^Nat.card ι) C.u.f (𝓝 x)):
  Tendsto (fun n => ((C.scale ι).k n:ℝ)*(m n:ℝ)/(C.scale ι).s n)
   (C.scale ι).f (𝓝 (x/(C.F.degree*C.c))):=by
 apply (h.div_const _).congr
 intro n
 have hk:(n.factorial:ℝ)≠0:=by exact_mod_cast (Nat.factorial_pos n).ne'
 rw [scale_s,pow_succ',mul_assoc,show (C.scale ι).k n=n.factorial from rfl,
  mul_div_mul_left _ _ hk,div_div]
lemma volume_eq_prod [Fintype ι]:
  volume a = ∏ i,(a i:ℝ):=finprod_eq_prod_of_fintype _
lemma volume_pos [Finite ι] {a:ι → ℚ} (ha : ∀ i,0<a i):0<volume a:=by
 cases nonempty_fintype ι
 rw [volume_eq_prod]
 exact Finset.prod_pos fun i _ => by exact_mod_cast ha i
variable [Fintype ι] [DecidableEq ι]
lemma tendsto_card_box (u:Factorial):
  Tendsto (fun n => (Fintype.card (Box P a n):ℝ) /
   (n.factorial:ℝ)^Nat.card ι) u.f (𝓝 (volume a⁺)):=by
 rw [volume_eq_prod]
 simp only [Fintype.card_pi,Nat.cast_prod,Nat.card_eq_fintype_card]
 simpa only [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ] using!
  tendsto_finsetProd Finset.univ fun i _ => (P i).tendsto_card_hMon_any u (a i)
abbrev coords:Coords (C.scale ι) where
 val:=Box P a
 fits:=Index.fits_of_tendsto (C.normalized_tendsto ι (tendsto_card_box P a C.u))
lemma volume_coords:
  (C.coords P a).volume=volume a⁺ / (C.F.degree*C.c):=
 Coords.volume_eq _ (C.normalized_tendsto ι (tendsto_card_box P a C.u))
abbrev Window (i:ι) (n m:ℕ):=
 Fin m×Box (fun j:{j // j≠i} => P j) (fun j => a j) n
omit [DecidableEq ι] in
lemma card_tail (i:ι):
  Nat.card ι=1+Nat.card {j // j≠i}:=by
 classical
 have:=Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
 rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
  Fintype.card_subtype_eq]
 omega
lemma tendsto_card_window (i:ι) (u:Factorial) {m:ℕ → ℕ} {t:ℝ}
  (h:Tendsto (fun n => (m n:ℝ)/n.factorial) u.f (𝓝 t)):
  Tendsto (fun n => (Fintype.card (Window P a i n (m n)):ℝ) /
   (n.factorial:ℝ)^Nat.card ι) u.f
   (𝓝 (t*volume (fun j:{j // j≠i} => a j)⁺)):=by
 apply (h.mul (tendsto_card_box (fun j:{j // j≠i} => P j) (fun j => a j) u)).congr
 intro n
 rw [div_mul_div_comm,card_tail i,pow_add,pow_one,Fintype.card_prod,Fintype.card_fin,
  Nat.cast_mul]
abbrev window (i:ι) {m:ℕ → ℕ} {t:ℝ}
  (h:Tendsto (fun n => (m n:ℝ)/n.factorial) C.u.f (𝓝 t)):
  Coords (C.scale ι) where
 val n:=Window P a i n (m n)
 fits:=Index.fits_of_tendsto (C.normalized_tendsto ι (tendsto_card_window P a i C.u h))
lemma volume_window (i:ι) {m:ℕ → ℕ} {t:ℝ}
  (h:Tendsto (fun n => (m n:ℝ)/n.factorial) C.u.f (𝓝 t)):
  (C.window P a i h).volume =
   t*volume (fun j:{j // j≠i} => a j)⁺ / (C.F.degree*C.c):=
 Coords.volume_eq _ (C.normalized_tendsto ι (tendsto_card_window P a i C.u h))
abbrev split (i:ι) (n:ℕ):
  Box P a n ≃ (P i).HMon (degrees P a n i) ×
   Box (fun j:{j // j≠i} => P j) (fun j => a j) n:=
 Equiv.piSplitAt i (fun j => (P j).HMon (degrees P a n j))
end CurveBSD.BSD.P2.Canvas
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2
open Filter CategoryTheory CategoryTheory SharedCat
namespace Count
open CountCat
variable {σ:Scale}
variable (c:Coords σ) (F:Level) (p:Pole) (v:Place F) (h d:ℝ)
lemma len_room:
  len (room c F p)=c.volume*F.degree*p.width⁺ := by
 have:=c.volume_nonneg
 rw [len_eq,weight_room,ENNReal.toReal_ofReal (by positivity)]
variable {h d} {h' d':ℝ}
open Limits
variable {c F v}
end CurveBSD.BSD.P2.Count
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H2.Atlas
open CategoryTheory CategoryTheory Limits
open SharedCat
open scoped ENNReal
variable {L:Type*} [Category* L] [Preadditive L]
 {V:Type*} {wt:V → ℝ} (M:Atlas L wt)
 {A B:L}
lemma ht_pair (f:A ⟶ B) (x:M.gen.Cut A) (y:M.gen.Cut B):
  M.ht (x⊓M.gen.pull f y)+M.ht (M.gen.push f x⊔y)≤M.ht x+M.ht y:=by
 simpa using M.excess f x y ∅ (fun _ ↦ 0) (fun _ ↦ le_rfl)
lemma ht_submod (x y:M.gen.Cut A):
  M.ht (x⊓y)+M.ht (x⊔y)≤M.ht x+M.ht y:=by
 simpa [Cabinet.pull,Cabinet.push] using M.ht_pair (𝟙 A) x y
lemma ht_push_le (f:A ⟶ B) (x:M.gen.Cut A):
  M.ht (M.gen.push f x)≤M.ht x:=by
 have h:=M.ht_pair f x ⊥
 rw [sup_bot_eq,M.ht_bot,add_zero] at h
 exact le_trans le_add_self h
lemma ht_pull_le (f:A ⟶ B) (y:M.gen.Cut B):
  M.ht (M.gen.pull f y)≤M.ht y:=by
 have h:=M.ht_pair f ⊤ y
 rw [top_inf_eq,M.ht_top,zero_add] at h
 exact le_trans le_self_add h
lemma ht_inf_ne_top {x y:M.gen.Cut A} (hx:M.ht x ≠ ∞) (hy:M.ht y ≠ ∞):
  M.ht (x⊓y) ≠ ∞ :=
 ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx,hy⟩)
  (le_trans le_self_add (M.ht_submod x y))
lemma ht_sup_ne_top {x y:M.gen.Cut A} (hx:M.ht x ≠ ∞) (hy:M.ht y ≠ ∞):
  M.ht (x⊔y) ≠ ∞ :=
 ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx,hy⟩)
  (le_trans le_add_self (M.ht_submod x y))
variable (v:V) {t:ℝ}
lemma red_le_pull (ht:0≤t) (f:A ⟶ B) (y:M.gen.Cut B):
  M.red v t (M.gen.pull f y)≤(M.loc v t).pull f (M.red v t y):=
 M.red_pull v ht f le_rfl
lemma push_le_red (ht:0≤t) (f:A ⟶ B) (x:M.gen.Cut A):
  (M.loc v t).push f (M.red v t x)≤M.red v t (M.gen.push f x):=
 Subobject.push_le_iff_le_pull.mpr (M.red_pull v ht f (Subobject.push_le_iff_le_pull.mp le_rfl))
lemma red_mono (ht:0≤t):Monotone (M.red v t (A:=A)):=by
 intro x y h
 simpa [Cabinet.pull] using
  M.red_pull v ht (𝟙 A) (x:=x) (y:=y) (by simpa [Cabinet.pull] using h)
lemma len_loc (ht:0≤t) (A:L):
  len ((M.loc v t).inc.obj A)=t*len (M.gen.inc.obj A):=by
 simpa [M.red_top v ht,size_top] using M.size_red v ht (⊤:M.gen.Cut A)
lemma red_le_inf (ht:0≤t) (x y:M.gen.Cut A):
  M.red v t (x⊓y)≤M.red v t x⊓M.red v t y:=
 le_inf (M.red_mono v ht inf_le_left) (M.red_mono v ht inf_le_right)
lemma dirDist_red (ht:0≤t) (x y:M.gen.Cut A):
  dirDist (M.red v t x) (M.red v t y)≤t*dirDist x y:=by
 unfold dirDist
 rw [mul_sub, ← M.size_red v ht, ← M.size_red v ht]
 gcongr
 exact size_mono (M.red_le_inf v ht x y)
lemma dist_red (ht:0≤t) (x y:M.gen.Cut A):
  dist (M.red v t x) (M.red v t y)≤t*dist x y:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add,mul_add]
 exact add_le_add (M.dirDist_red v ht ..) (M.dirDist_red v ht ..)
def loss (t:ℝ) (f:A ⟶ B) (x:M.gen.Cut A) (y:M.gen.Cut B):ℝ:=
 size (M.red v t x⊓(M.loc v t).pull f (M.red v t y)) -
  t*size (x⊓M.gen.pull f y)
lemma red_inf_pull_le (ht:0≤t) (f:A ⟶ B) (x:M.gen.Cut A) (y:M.gen.Cut B):
  M.red v t (x⊓M.gen.pull f y)≤M.red v t x⊓(M.loc v t).pull f (M.red v t y):=
 le_inf (M.red_mono v ht inf_le_left) (M.red_pull v ht f inf_le_right)
lemma loss_nonneg (ht:0≤t) (f:A ⟶ B) (x:M.gen.Cut A) (y:M.gen.Cut B):
  0≤M.loss v t f x y:=by
 rw [loss, ← M.size_red v ht]
 exact sub_nonneg.mpr (size_mono (M.red_inf_pull_le v ht ..))
lemma excess_real (f:A ⟶ B) {x:M.gen.Cut A} {y:M.gen.Cut B}
  (hx:M.ht x ≠ ∞) (hy:M.ht y ≠ ∞)
  (S:Finset V) (t:V → ℝ) (h : ∀ v,0≤t v):
  (M.ht (x⊓M.gen.pull f y)).toReal+(M.ht (M.gen.push f x⊔y)).toReal +
   ∑ v∈S,wt v*M.loss v (t v) f x y≤(M.ht x).toReal+(M.ht y).toReal:=by
 let g v:=wt v*M.loss v (t v) f x y
 have hnn v:0≤g v:=mul_nonneg (M.wt_nonneg v) (M.loss_nonneg v (h v) ..)
 have hex:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx,hy⟩) (M.excess f x y S t h)
 have hne:=ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx,hy⟩) (M.ht_pair f x y)
 obtain ⟨hne₁,hne₂⟩:=ENNReal.add_ne_top.mp hne
 change (_ + ∑ v∈S,ENNReal.ofReal (g v)).toReal≤_ at hex
 rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hnn v),
  ENNReal.toReal_add hne ENNReal.ofReal_ne_top,
  ENNReal.toReal_ofReal (Finset.sum_nonneg fun v _ => hnn v),
  ENNReal.toReal_add hne₁ hne₂,
  ENNReal.toReal_add hx hy] at hex
 exact hex
lemma loss_bound (ht:0≤t) (f:A ⟶ B) {x:M.gen.Cut A} {y:M.gen.Cut B}
  (hx:M.ht x ≠ ∞) (hy:M.ht y ≠ ∞):
  wt v*M.loss v t f x y≤(M.ht x).toReal+(M.ht y).toReal:=by
 have h:=M.excess_real f hx hy {v} (fun _ => t) (fun _ => ht)
 rw [Finset.sum_singleton] at h
 exact le_trans (le_add_of_nonneg_left (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) h
lemma le_pull_of_red (hv:0<wt v) (f:A ⟶ B) {x:M.gen.Cut A} {y:M.gen.Cut B}
  (hx:M.ht x ≠ ∞) (hy:M.ht y ≠ ∞)
  (h : ∀ t>0,M.red v t x≤(M.loc v t).pull f (M.red v t y)):
  x≤M.gen.pull f y:=by
 by_contra hn
 have hs:size (x⊓M.gen.pull f y)<size x:=
  size_strictMono (lt_of_le_of_ne inf_le_left (fun e => hn (inf_eq_left.mp e)))
 let d:=wt v*(size x-size (x⊓M.gen.pull f y))
 have hd:0<d:=mul_pos hv (sub_pos.mpr hs)
 obtain ⟨t,ht⟩:=exists_gt (max 0 (((M.ht x).toReal+(M.ht y).toReal)/d))
 obtain ⟨ht,ht'⟩:=max_lt_iff.mp ht
 apply not_le.mpr ((div_lt_iff₀ hd).mp ht')
 have hl:=M.loss_bound v ht.le f hx hy
 rw [loss,inf_eq_left.mpr (h t ht),M.size_red v ht.le, ← mul_sub,mul_left_comm] at hl
 exact hl
end CurveBSD.BSD.H2.Atlas
end
end
