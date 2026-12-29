import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D082
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NumberField Classical
namespace Scenery
variable (z:Scenery) {p:Nat.Primes} {A:z.Port p}
set_option maxRecDepth 8192 in
def Safe (s:Stamp) (c:A.Chip):=
 c.Lit s→ ∃ h,c.Lit (z.core s h)
variable (A)
private abbrev lamp (s:Stamp) (c:A.Chip):ℝ:=
 if c.Lit s then 1 else 0
private lemma envelope (s:Stamp):
  s.ell≤ A.measure.eval (lamp z A s)+ 2*A.g.err∧
   A.measure.eval (lamp z A s)≤ s.ell+ A.g.err:=by
 have h:=A.fog_bounds (Atlas.Chip.slim p s)
 simp only [Atlas.Chip.fog_lit] at h
 refine ⟨h.1,h.2.trans ?_⟩
 gcongr
 exact mul_le_of_le_one_right A.g.err_pos.le (Frost.ell_le s)
private lemma lost102 (a b c:Prop) [Decidable a] [Decidable b] [Decidable (¬ c)]
  (u:b→ a) (v:b→ c) (w: ¬ a→ c):
  (if ¬ c then (1:ℝ) else 0)≤ (if a then 1 else 0)- (if b then 1 else 0):=by
 split_ifs<;> first | norm_num1 | grind
 all_goals grind
private lemma cost102 (s t:Stamp) (ok:A.Chip→ Prop)
  (cut: ∀ c:A.Chip,c.Lit t→ c.Lit s) (good: ∀ c:A.Chip,c.Lit t→ ok c)
  (outside: ∀ c:A.Chip, ¬ c.Lit s→ ok c):
  A.measure.eval (fun c=> if ¬ ok c then 1 else 0)≤
   A.measure.eval (lamp z A s)- A.measure.eval (lamp z A t):=by
 rw [← A.measure.eval_sub]
 refine A.measure.mono_on (fun c _=> ?_)
 exact lost102 (c.Lit s) (c.Lit t) (ok c) (cut c) (good c) (outside c)
private lemma balance102 {a b e t v:ℝ}
 (h:a≤ v+ e) (k:v- 2*t≤ b+ 2*e):
 a- b≤ 2*t+ 3*e:=by linarith only [h,k]
set_option maxRecDepth 32768 in
lemma safe_charge (s:Stamp):
   A.measure.eval (fun c=> if ¬ z.Safe s c then 1 else 0)≤
     2*z.trim+ 3*A.g.err:=by
 have h:=(z.envelope A s).2
 by_cases r:z.Rings s
 · refine le_trans (cost102 z A s (z.core s r) (fun c=> z.Safe s c) ?_ ?_ ?_) ?_
   · intro c lit
     exact A.g.active_mono (z.core_le r).1 lit
   · intro c lit _
     exact ⟨r,lit⟩
   · intro c no lit
     exact False.elim (no lit)
   · apply balance102 h
     rw [← z.core_ell r]
     exact (z.envelope A (z.core s r)).1
 · apply le_trans _ (le_trans h _)
   · refine A.measure.mono_on (fun c _=> ?_)
     have d: ¬ c.Lit s→ z.Safe s c:=fun no lit=> False.elim (no lit)
     change (if ¬ z.Safe s c then (1:ℝ) else 0)≤ (if c.Lit s then 1 else 0)
     by_cases h:c.Lit s
     · rw [if_pos h]; split<;> norm_num
     · rw [if_neg h,if_neg (not_not.mpr (d h))]
   · exact add_le_add (le_of_not_gt r)
       (by linarith only [A.g.err_pos])
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NumberField WPrism DeskTheory DeskTheory.Proof ANG
namespace Scenery
variable (z:Scenery) {T I:Type}
abbrev Stops (T:Type):=T→ Wind.Sector (Housing.Axis z.dial.d)
def stopMass (s:z.Stops T):= ∑ᶠ j,(s j).mass
def taper (s:z.Stops T) (I:Type):ℝ:=z.stopMass s* Nat.card (I× Arch z.K)
structure Focus (s:z.Stops T) (w:ℝ) (c:z.StageDoor) (x:c.Ω→ T→ z.Tape I):Prop where
 inj:Function.Injective x
 box (a j i): |(x a j i:ℝ)| ≤ Real.exp w
 paint (j):Hue z.chart (rigSt c) (s j) (fun a=> x a j)
end Scenery
open scoped Scenery.LandInstances102
def Sounding [Spectrum.WAPI]:=
 ∀ (z:Scenery) [Laws z.theater.P],Estate z.desk→
  ∀ {T I:Type} [Finite T] [Finite I] {s:z.Stops T} {w:ℝ},0≤ w→
   ∀ {c x},z.Focus (I:=I) s w c x→
   ∀ {p} {A:z.Port p} {X:A.Land I},A.sea I≤ X→
   ∀ v,
    z.alarmFee A X v c x≤
      z.stopMass s* z.charge A X (A.earth I) v+
       z.scanTime* (8* z.taper s I)∧
     z.alarmFee A (A.sea I) v c x≤ z.alarmFee A X v c x+
      z.stopMass s* z.charge A (A.sea I) (X⊓ A.earth I) v+
      z.scanTime* ((w+8)*z.taper s I- c.ent x)
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology
variable {S:Scene} {F:Fleet} {C:Frame S}
variable {D:F.Slot→ Set C.M} {K L α:Type} [Field K] [NormedField L]
variable [Finite α] [Nonempty α] {v:K →+* L} {I:Type}
open Real (exp)
namespace Theater
variable (T:Theater S v α)
variable (ts:Multiset (Test S L α))
def endpoint (qs):=Virtual.quote T.E T.c (ts+ qs)
structure Amplifies (D:F.Slot→ Set C.M) (f:F.Slot→ Row S L)
  (b:Log S L α):Prop where
 finite: ⊥ < T.cost b.1
 start {qs} (g:Valid T.c (ts+ qs)) (x:ℝ) (paid:T.endpoint ts qs≤ x):
  T.Reach b x (T.Passes qs)
 finish {qs} (g:Valid T.c (ts+ qs)) (x:ℝ)
  {R q} (wet:F.Wet R q) (rate: ∀ s,R s< C.mass (D s))
  {a:ℝ} (ha:1≤ a) {h:F.I→ ℝ} (hn: ∀ i,0≤ h i)
  (win:T.Reach b x (fun u=> T.Passes qs u∧ T.Shines f a h u)):
  T.endpoint ts qs+ ↑((∑ s,a*C.mass (D s))+ F.payoff R q h)≤ x
variable {T ts} {c:Cage D} {f:F.Slot→ Row S L}
theorem amplify (e:Hydro T.E)
   {t} (impl:Impl v ts t)
   (finite: ⊥ < T.cost t)
   (r:Cage.Ready f t)
   (R:T.Rehearsal) (B:Block R.J) (l:R.J.seed≤ B.tape)
   (eq:R.J.seed= t+ c.ignite f):
   T.Amplifies ts D f ⟨_,B.physical⟩:=by
 let b:Log S L α:=⟨_,B.physical⟩
 have seed:Physical R.J.seed:=eq ▸ impl.physical.add (r.physical c)
 have ign:c.ignite f≤ R.J.seed:=eq ▸ le_add_self
 have old:t≤ B.tape:=(show t≤ R.J.seed by rw [eq]; exact le_self_add).trans l
 have ready {p} (d:Apart B.tape p):Cage.Ready f (t+p):=by
   refine ⟨r.rows,r.inj,fun s=> ?_⟩
   rw [used_add]
   refine not_or.mpr ⟨r.fresh s,disjoint_left.mp d
     (used_mono (ign.trans l) ?_)⟩
   rw [Cage.used_ignite]
   exact mem_range_self _
 constructor
 · have a:=R.free B physical_zero (by simp [used_zero])
   rw [add_zero,add_zero,eq,r.free c T e] at a
   exact finite.trans_eq a.symm
 · intro qs g x paid
   obtain ⟨p,i,d⟩:=implement_fresh v qs (used_fin B.tape)
   refine T.enter b (fun _ m=> g.held _ (Multiset.mem_add.mpr (.inr m))) i d x ?_
   change T.cost (B.tape+p)≤ _
   rw [R.free B i.physical (d.symm.mono_left sdiff_subset),eq,
     (add_right_comm),(ready d).free c T e,cost,
     ←(impl.add i (d.mono_left (used_mono old))).quote T.E g]
   exact paid
 · intro qs g x A q wet rate a ha h hn win
   have cmd:=cmd_flash (T:=T) (b:=⟨_,seed⟩) ign a h
   obtain ⟨p,i,d,paid⟩:=T.exit
     (fun _ m=> g.held _ (Multiset.mem_add.mpr (.inr m))) win
     (cmd_flash (b:=b) (ign.trans l) a h)
   change T.cost (B.tape+ _)≤ _ at paid
   rw [R.free B (i.physical.add cmd.physical) (by
     rw [used_add]
     refine disjoint_left.mpr fun _ hx=> disjoint_right.mp d ?_
     exact Or.resolve_right hx.1 (fun m=> hx.2 (cmd.footprint m))),
     eq,←add_assoc,add_right_comm t] at paid
   rw [endpoint,(impl.add i (d.mono_left (used_mono old))).quote T.E g]
   exact (e.earn wet rate ha hn _ _ c f r.inj (ready d).fresh).trans paid
theorem lift (e:Hydro T.E) (g:Valid T.c ts)
  (finite: ⊥ < T.cost 0)
  (c:Cage D)
  (w:Word S L α) (held:w.All (T.c.Holds (S.core 0))):
  ∃ (R:T.Rehearsal) (f:F.Slot→ Row S L),
    R.J.word= w∧ R.J.center= 0∧ c.ignite f≤ R.first.tape∧
    ∀ᶠ B in R.stage,c.ignite f≤ B.tape∧
     T.Amplifies ts D f ⟨_,B.physical⟩:=by
 obtain ⟨t,i⟩:=implement v ts
 have m: ⊥ < T.cost t:=by
  rw [cost,←i.quote T.E g]
  exact finite.trans_le (quote_lower _ g)
 obtain ⟨f,r⟩:=Cage.ready (F:=F) t
 let J:Job S v α:=⟨w,0,∅,finite_empty,t+c.ignite f⟩
 let R:T.Rehearsal:=
  ⟨J,held,.first J (i.physical.add (r.physical c)) (disjoint_empty _).symm⟩
 have base:c.ignite f≤ R.first.tape:=le_add_self
 exact ⟨R,f,rfl,rfl,base,R.began.mono fun B l=>
  ⟨base.trans l,amplify e i m r R B l (c:=c) rfl⟩⟩
end Theater
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
variable {S K X Y Z α:Type} [Field K] (P:Market S K)
def beam (p q:S) (A:α→ X→ Y→ K):Ledger P α:=
 post P (pair p q) (fun z x=> A x z.1 z.2)
lemma beam_swap (p q:S) (A:α→ X→ Y→ K):
  beam P p q A= beam P q p (fun x j i=> A x i j):=
 post_eq (.prodComm ..) (fun _ _ _ h=> ⟨h.2,h.1⟩) (fun _=> rfl)
lemma fuse [Finite X] [Fintype Y] [Finite Z] (p q r:S)
   (A:α→ X→ Y→ K) (B:α→ Y→ Z→ K):
   beam P p r (fun x i k=> ∑ j,A x i j* B x j k)≤
    beam P p q A+ beam P q r B:=by
 let:=Fintype.ofFinite X
 let:=Fintype.ofFinite Z
 simp only [beam,post_add]
 refine post_forward _ (Layout.Pure.mul
   (Layout.pure_eq (M:=pair p r) (f:=fun a=> (a.1.1.1,a.1.2.2))
    (fun _ _ _ h=> ⟨h.1.1.1,h.1.2.2⟩) (Layout.local_snd _ _))
   (Layout.pure_eq (M:= .atom q Y) (f:=fun a=> a.1.1.2) (g:=fun a=> a.1.2.1)
    (fun _ _ _ h=> h.1.1.2) (fun _ _ _ h=> h.1.2.1))) ?_ ?_ ?_
 · intro; split_ifs<;> simp
 · simp; grind
 · rintro ⟨i,k⟩
   ext x
   simp [Finset.sum_apply,Fintype.sum_prod_type,ite_and,ite_apply]
def diagonal (w:X→ K) (i j:X):K:=if i= j then w i else 0
def Fare [Finite X] (p q:S) (w:X→ K) (c:ℝ):Prop:=
 P.q.val (pair p q) (fun a=> diagonal w a.1 a.2)≤ c
lemma fare_one [Finite X] [Nonempty X] (p q:S):
  Fare P p q (fun _:X=> 1) (P.q.dist p q* mass X):=
 (P.q.val_wire p q X).le
lemma fare_soft [Fintype X] (p q:S) {w:X→ K} {c:ℝ}
  (h:soft (P.q.dist p q) (fun i=> scaleBot P.k (logBot (P.v (w i))))≤ c):
  Fare P p q w c:=by
 have g:(fun a:X× X=> diagonal w a.1 a.2)= View.push (fun i=> (i,i)) w:=by
  funext ⟨i,j⟩
  simp [diagonal,View.push_apply,ite_and]
 rw [Fare,g,P.q.val_label (s:={p,q}) (by simp) _ _ (by simp [pair,or_imp,eq_comm])]
 exact h
variable {P}
lemma Fare.send [Finite X] [Finite Y] {p q:S} {w:Y→ K} {c:ℝ}
  (h:Fare P p q w c) (r:S) (A:α→ X→ Y→ K):
  beam P r q (fun x i j=> A x i j* w j)≤ beam P r p A+ coin c:=by
 let:=Fintype.ofFinite Y
 refine le_trans ?_ (add_le_add le_rfl (post_le_coin _ h))
 simpa [diagonal] using! fuse P r p q A (fun _=> diagonal w)
lemma Fare.double [Finite X] [Finite Y] {p q p' q' :S}
  {w:X→ K} {v:Y→ K} {c d:ℝ} (h:Fare P p p' w c) (g:Fare P q q' v d)
  (A:α→ X→ Y→ K):
  beam P p' q' (fun x i j=> A x i j* w i* v j)≤ beam P p q A+ coin (c+d):=by
 rw [map_add,←add_assoc]
 refine (g.send _ (fun x i j=> A x i j* w i)).trans (add_le_add ?_ le_rfl)
 rw [beam_swap,beam_swap P p q]
 exact h.send _ _
def kiosk (P:Market S K) (p:S) (f:α→ X→ K):Ledger P α:=
 post P (.atom p X) (fun i x=> f x i)
lemma beam_kiosk (p:S) (A:α→ X→ Y→ K):
  beam P p p A= kiosk P p (fun x (a:X× Y)=> A x a.1 a.2):=
 post_eq (.refl _) (fun _ _ _ h e=> Prod.ext (h.1 e) (h.2 e)) (fun _=> rfl)
lemma kiosk_sum {I:Type} [Fintype I] {X:I→ Type} (p:S) (A: ∀ i,α→ X i→ K):
  (∑ i,kiosk P p (A i))= kiosk P p (fun x (y: ∀ i,X i)=> ∏ i,A i x (y i)):=by
 rw [show (∑ i,kiosk P p (A i))= _ from post_sum ..]
 refine post_eq (.refl _) (fun _ _ _ h e=> funext (fun i=> h i e)) ?_
 intro; ext; simp [Finset.prod_apply]
variable [Finite α] [Nonempty α] [Finite X] [Nonempty X]
lemma kiosk_via {C:ℝ} (hk:0≤ P.k) (p:S) (f:α→ X→ K) (u:α→ Y)
   (hu: ∀ x y,u x= u y→ f x= f y) (hb: ∀ x i,P.v (f x i)≤ Real.exp C):
   kiosk P p f≤ stamp P p u+ coin (P.k*C+ P.q.dist p p*
    (mass (Set.range u)+ mass X)):=by
 let Y' :=Set.range u
 let:=Fintype.ofFinite Y'
 let uu:=Set.rangeFactorization u
 let g (y:Y'):=f y.property.choose
 have he (x):g (uu x)= f x:=hu _ _ (uu x).property.choose_spec
 let A x (_:Unit) (y:Y'):K:=if uu x= y then 1 else 0
 have h:=fuse P p p p A (fun _=> g)
 simp [A,he] at h
 refine le_trans ?_ (h.trans (add_le_add ?_ ?_))
 · exact le_of_eq (post_eq (Equiv.punitProd _).symm (fun _ _ _ h=> ⟨fun _=> rfl,h⟩) (fun _=> rfl))
 · apply le_of_eq
   exact post_eq (Equiv.punitProd _) (fun _ _ _ h=> h.2) (by intro; ext; congr! 3)
 rw [beam_kiosk]
 refine post_le_coin (fun y:Y'× X=> g y.1 y.2) ?_
 rw [WithBot.coe_add,QPrice.dist_eq,Finset.pair_eq_singleton,← mass_prod]
 apply P.q.val_le_of_entry_le (by simp) (by simpa using Layout.supp_atom p _)
 intro y
 rw [logBot]
 split
 · exact bot_le
 · apply WithBot.coe_le_coe.mpr
   refine mul_le_mul_of_nonneg_left ((Real.log_le_log ?_ (hb _ _)).trans_eq (Real.log_exp C)) hk
   exact lt_of_le_of_ne (P.v.nonneg _) (Ne.symm ‹_›)
lemma beam_via {C:ℝ} [Finite Y] [Nonempty Y] (hk:0≤ P.k)
  (p:S) (A:α→ X→ Y→ K) (u:α→ Z)
  (hu: ∀ x y,u x= u y→ A x= A y) (hb: ∀ x i j,P.v (A x i j)≤ Real.exp C):
  beam P p p A≤ stamp P p u+ coin (P.k*C+ P.q.dist p p*
   (mass (Set.range u)+ (mass X+ mass Y))):=by
 rw [beam_kiosk, ← mass_prod]
 exact kiosk_via hk _ _ _ (by intros; rw [hu _ _ ‹_›]) (fun _ _=> hb ..)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
section replicate
variable {R I:Type} {P:Market R L} [Fintype I]
lemma repeatBy_le {x y:Ledger P α} (h:x≤ y):
 repeatBy I x≤ repeatBy I y:=(repeatBy I).monotone' h
lemma repeatBy_nn {x:Ledger P α} (h:0≤ x):0≤ repeatBy I x:=
 by simpa using repeatBy_le (I:=I) h
@[simp] lemma repeatBy_coin (c:ℝ):
  repeatBy I (coin c:Ledger P α)= coin (Fintype.card I* c):=by
 simp [repeatBy_apply, ← nsmul_eq_mul]
lemma pre_repeatBy (g:β→ α) (x:Ledger P α):
  pre (fun b=> g∘ b) (repeatBy I x)= repeatBy I (pre g x):=by
 simp [repeatBy_apply,pre_pre,Function.comp_def]
end replicate
variable {P:Market S.Site L} {σ:K →+* L} {M:Mesh} {t:ℝ}
private def Thin (x:Ledger P α):Prop:=
 ∃ X:Type,Finite X∧ ∃ L:Layout S.Site X, ∃ f c,x= post P L f+ coin c
private lemma thin_add {x y:Ledger P α} (hx:Thin x) (hy:Thin y):Thin (x+y):=by
 obtain ⟨_,_,_,_,_,rfl⟩:=hx
 obtain ⟨_,_,_,_,_,rfl⟩:=hy
 rw [add_add_add_comm,post_add,← map_add]
 exact ⟨_,inferInstance,_,_,_,rfl⟩
private lemma thin_post {X} [Finite X] (L:Layout S.Site X) (f):
 Thin (post P L f:Ledger P α):=⟨X,inferInstance,L,f,0,by simp⟩
variable [Finite α] [Nonempty α] {x:Config S K α}
private lemma thin_box {u} (hu:u∈ boxes P σ M n t x):Thin u:=by
 induction x using Config.induction_on generalizing u
 case zero=> simp at hu; rw [hu,← post_zero]; exact thin_post ..
 case record=> simp at hu; rw [hu,repeatBy_stamp]; exact thin_post ..
 case add h g=>
  rw [map_add] at hu
  obtain ⟨_,ha,_,hb,rfl⟩:=hu
  exact thin_add (h ha) (g hb)
 case mask=>
  rw [boxes_sensor] at hu
  obtain ⟨_,rfl⟩:=hu
  unfold packet wave
  exact ⟨_,inferInstance,_,_,_,rfl⟩
def peak (P:Market S.Site L) (σ:K →+* L) (M:Mesh) (n:ℕ) (t:ℝ)
  (x:Config S K α):ℝ:=
 (⨆ u∈ boxes P σ M n t x,cost u).toReal/ n
lemma peak_max (hn:0< n) (hx:x.Sep):
  IsGreatest (cost '' boxes P σ M n t x) (((n:ℝ)* peak P σ M n t x:ℝ):EReal):=by
 obtain ⟨u,hu,high⟩:=Set.exists_max_image (boxes P σ M n t x) cost (boxes_finite _)
  ⟨_,base_mem_boxes x⟩
 have hlo:0≤ cost u:=by
  refine le_trans ?_ (high _ (base_mem_boxes x))
  rw [cost_repeatBy]
  exact nsmul_nonneg (cost_notes hx) _
 have hhi:cost u≠ ⊤ :=by
  let:=Fintype.ofFinite α
  obtain ⟨X,_,L,f,c,rfl⟩:=thin_box hu
  rw [cost_coin,cost_post]
  exact EReal.add_ne_top (embedBot_ne_top _) (EReal.coe_ne_top _)
 rw [peak,mul_div_cancel₀ _ (by positivity),
  show (⨆ u∈ boxes P σ M n t x,cost u)= cost u from
    le_antisymm (iSup₂_le high) (le_iSup₂_of_le u hu le_rfl),EReal.coe_toReal hhi
     (ne_of_gt (lt_of_lt_of_le (by simp) hlo))]
 exact ⟨⟨_,hu,rfl⟩,by rintro _ ⟨_,hv,rfl⟩; exact high _ hv⟩
lemma peak_witness (P:Market S.Site L) (σ:K →+* L) (M:Mesh) (t:ℝ)
  (hn:0< n) (hx:x.Sep):
  ∃ u∈ boxes P σ M n t x,cost u= ↑((n:ℝ)* peak P σ M n t x):=
 (peak_max hn hx).1
lemma le_peak (hn:0< n) (hx:x.Sep) {u} (hu:u∈ boxes P σ M n t x):
  cost u≤ ↑((n:ℝ)* peak P σ M n t x):=
 (peak_max hn hx).2 ⟨_,hu,rfl⟩
lemma peak_le (hn:0< n) (hx:x.Sep) {c:ℝ}
  (h: ∀ u∈ boxes P σ M n t x,cost u≤ ↑((n:ℝ)*c)):
  peak P σ M n t x≤ c:=by
 obtain ⟨u,hu,e⟩:=peak_witness P σ M t hn hx
 exact le_of_mul_le_mul_left
  (EReal.coe_le_coe_iff.mp (e.ge.trans (h _ hu))) (by positivity)
lemma peak_nn (hn:0< n) (hx:x.Sep):0≤ peak P σ M n t x:=by
 have h:=le_peak (P:=P) (σ:=σ) (M:=M) (t:=t) hn hx (base_mem_boxes x)
 rw [cost_repeatBy] at h
 exact nonneg_of_mul_nonneg_right
  (EReal.coe_le_coe_iff.mp ((nsmul_nonneg (cost_notes hx) _).trans h))
  (by positivity)
lemma peak_mono (hn:0< n) (hx:x.Sep) (y:Config S K α):
  peak P σ M n t x≤ peak P σ M n t (x+y):=by
 apply peak_le hn hx
 intro u hu
 exact (cost_mono (le_add_of_nonneg_right (repeatBy_nn (stock_notes y).pos))).trans
  (le_peak hn hx.add (by rw [map_add]; exact Set.add_mem_add hu (base_mem_boxes y)))
variable {B:Type} {f:α→ B} {p q:S.Site}
lemma box_hand {u} (hu:u∈ boxes P σ M n t x) (h:x.Holds p f):
  Hand u (repeatBy (Fin n) (stamp P p f)):=by
 obtain ⟨_,he,_,_,rfl⟩:=hu
 rw [Set.mem_singleton_iff] at he
 rw [he]
 exact Hand.more (Hand.map ((stock_notes _).hand.free (stock_stamp ..).pos (held h)) _)
lemma peak_free (hn:0< n) (hx:x.Sep) (h:x.Holds p f):
  peak P σ M n t (x+ record p f)= peak P σ M n t x:=by
 refine le_antisymm (peak_le hn hx.add ?_) (peak_mono hn hx _)
 rw [map_add,boxes_record]
 rintro _ ⟨_,hu,_,he,rfl⟩
 dsimp only
 rw [Set.mem_singleton_iff.mp he,(box_hand hu h).eq]
 exact le_peak hn hx hu
lemma peak_move (hn:0< n) (hx:(x+ record p f).Sep):
  peak P σ M n t (x+ record q f)≤ peak P σ M n t (x+ record p f)+
   P.q.dist p q* rangeLog f:=by
 apply peak_le hn (by simpa [sep_iff] using hx)
 rw [map_add,boxes_record,mul_add,EReal.coe_add]
 rintro _ ⟨_,hu,_,he,rfl⟩
 rw [Set.mem_singleton_iff.mp he]
 refine (cost_mono (add_le_add le_rfl (repeatBy_le (stamp_move p q f)))).trans ?_
 rw [map_add (repeatBy _),repeatBy_coin,Fintype.card_fin,← add_assoc,cost_coin]
 exact add_le_add (le_peak hn hx (by rw [map_add,boxes_record]; exact Set.add_mem_add hu rfl)) le_rfl
variable [Finite β] [Nonempty β]
lemma boxes_pull (x:Config S K α) {g:β→ α} (hg:Function.Surjective g):
  boxes P σ M n t (pull g x)= pre (fun a=> g∘ a) '' boxes P σ M n t x:=by
 induction x using Config.induction_on
 case zero=> simp; rfl
 case add h g=> rw [map_add,map_add,map_add,h,g,Set.image_add]
 case record=> simp [pre_repeatBy]
 case mask=>
  rw [pull_mask,boxes_sensor,boxes_sensor,← Set.range_comp]
  congr 1
  funext o
  simp [packet,debit,Mesh.step,Mesh.span,Set.range_comp,hg.range_eq]
  rw [wave,wave,pre_post]
  rfl
lemma peak_pull (x:Config S K α) (e:β≃ α):
  peak P σ M n t (pull e x)= peak P σ M n t x:=by
 have hh (u:Ledger P (Fin n→ α)):cost (pre (fun a=> e∘ a) u)= cost u:=
  cost_equiv u (Equiv.arrowCongr (.refl _) e)
 rw [peak,peak,boxes_pull x e.surjective]
 simp_rw [iSup_image,hh]
lemma peak_prod (hn:0< n) {y:Config S K β} (hx:x.Valid) (hy:y.Valid):
   peak P σ M n t (x.prod y)= peak P σ M n t x+ peak P σ M n t y:=by
 have ee:=(hx.prod hy).sep
 have he (u:Ledger P (Fin n→ α)) (v:Ledger P (Fin n→ β)):
    cost (pre (fun a=> Prod.fst∘ a) u+ pre (fun a=> Prod.snd∘ a) v)=
     cost u+ cost v:=by
   rw [← cost_prod, ← cost_equiv (pre _ u+ pre _ v) (Equiv.arrowProdEquivProdArrow ..),
     map_add (pre _),pre_pre,pre_pre]
   rfl
 apply le_antisymm
 · apply peak_le hn ee
   rw [Config.prod,map_add,boxes_pull x Prod.fst_surjective,boxes_pull y Prod.snd_surjective,
     mul_add,EReal.coe_add]
   rintro _ ⟨_,⟨_,hu,rfl⟩,_,⟨_,hv,rfl⟩,rfl⟩
   exact (he _ _).le.trans (add_le_add (le_peak hn hx.sep hu) (le_peak hn hy.sep hv))
 · apply le_of_mul_le_mul_left _ (show (0:ℝ)< n by positivity)
   obtain ⟨u,hu,eu⟩:=peak_witness P σ M t hn hx.sep
   obtain ⟨v,hv,ev⟩:=peak_witness P σ M t hn hy.sep
   rw [mul_add, ← EReal.coe_le_coe_iff,EReal.coe_add, ←eu,←ev,←he]
   refine le_peak hn ee ?_
   rw [Config.prod,map_add,boxes_pull x Prod.fst_surjective,boxes_pull y Prod.snd_surjective]
   exact Set.add_mem_add ⟨_,hu,rfl⟩ ⟨_,hv,rfl⟩
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
structure Truss (K α:Type) [Field K] where
 R:Type
 I:Type
 [finiteR:Fintype R]
 [finiteI:Fintype I]
 rel:R→ Setoid α
 band:I→ Band
 read:I→ α→ 𝓞 K
instance cabLaunchInst1281x1:(fun {t:Sort _} (_:t)=> t) (@Truss.finiteR):= @Truss.finiteR
instance cabLaunchInst1281x2:(fun {t:Sort _} (_:t)=> t) (@Truss.finiteI):= @Truss.finiteI
namespace Truss
variable (T:Truss K α)
structure Pos (S:Scene) where
 point:T.R→ S.Site
 plus:T.I→ ℝ
 minus:T.I→ ℝ
theorem Pos.ext {K α:Type} [Field K] {T:Truss K α} {S:Scene} {x y:T.Pos S}
  (h0:x.point= y.point) (h1:x.plus= y.plus) (h2:x.minus= y.minus):x= y:=by
 cases x
 cases y
 simp_all
abbrev Leg:=T.R⊕ (T.I⊕ T.I)
def label (r:T.R):=Quotient.mk (T.rel r)
variable {T} (p:T.Pos S)
def seat:T.Leg→ S.Site:=
 Sum.elim p.point (Sum.elim (S.core∘ p.plus) (S.core∘ p.minus))
def unit (i:T.I):Sensor K α where
 band:=T.band i
 read:=T.read i
 center:=(p.plus i+ p.minus i)/ 2
 size:=(p.plus i- p.minus i)/ 2
@[simp] lemma unit_plus (i):(unit p i).plus= p.plus i:=by
 simp [Sensor.plus,unit]; ring
@[simp] lemma unit_minus (i):(unit p i).minus= p.minus i:=by
 simp [Sensor.minus,unit]; ring
def showAt:Config S K α:=
 ∑ r,record (p.point r) (T.label r)+ ∑ i,sensor (unit p i)
def Separates (T:Truss K α):Prop:=
 ∀ a b,(∀ r,T.label r a= T.label r b)→ a= b
lemma sep_iff:(showAt p).Sep↔ T.Separates:=by
 simp [Config.Sep,showAt,Separates,Multiset.mem_sum]
lemma good_iff:(showAt p).Good↔ ∀ i,p.minus i≤ p.plus i:=by
 simp [showAt,unit,le_div_iff₀ (by norm_num:(0:ℝ)<2)]
lemma strict_iff:Strict (showAt p)↔ ∀ i,p.minus i< p.plus i:=by
 simp [showAt,Strict,unit,Multiset.mem_sum]
def magnify (r:ℝ):T.Pos S where
 point x:=r• p.point x
 plus i:=r* p.plus i
 minus i:=r* p.minus i
lemma seat_magnify {r:ℝ} (hr:0≤ r):
  seat (magnify p r)= fun d=> r• seat p d:=by
 funext d; rcases d with _ | _ | _<;> simp [seat,magnify,Scene.smul_core hr]
lemma show_magnify (r:ℝ):
  showAt (magnify p r)= Config.scale r (showAt p):=by
 simp [showAt,unit,magnify,← Config.mask.eq_def, ← mul_add,← mul_sub,mul_div_assoc]
variable {x y z:Config S K α} {t:ℝ}
structure Lerp (t:ℝ) (p q r:T.Pos S):Prop where
 point (d):Scene.Mix t (p.point d) (q.point d) (r.point d)
 plus (i):r.plus i= (1-t)*p.plus i+ t*q.plus i
 minus (i):r.minus i= (1-t)*p.minus i+ t*q.minus i
private def join (T U:Truss K α):Truss K α where
 R:=T.R⊕ U.R
 I:=T.I⊕ U.I
 rel:=Sum.elim T.rel U.rel
 band:=Sum.elim T.band U.band
 read:=Sum.elim T.read U.read
private def glue {U:Truss K α} (q:U.Pos S):(T.join U).Pos S where
 point:=Sum.elim p.point q.point
 plus:=Sum.elim p.plus q.plus
 minus:=Sum.elim p.minus q.minus
private lemma glue_show {U:Truss K α} (q:U.Pos S):
  showAt (glue p q)= showAt p+ showAt q:=by
 dsimp [showAt,glue,join]
 rw [Fintype.sum_sum_type,Fintype.sum_sum_type,add_add_add_comm]
 rfl
private def Handles (t:ℝ) (x y z:Config S K α):Prop:=
 ∃ (T:Truss K α) (p q r:T.Pos S),
  showAt p= x∧ showAt q= y∧ showAt r= z∧ Lerp t p q r
private lemma handles_add {x' y' z' :Config S K α}
   (h:Handles t x y z) (g:Handles t x' y' z'):
   Handles t (x+x') (y+y') (z+z'):=by
 obtain ⟨_,_,_,_,rfl,rfl,rfl,h⟩:=h
 obtain ⟨_,_,_,_,rfl,rfl,rfl,g⟩:=g
 refine ⟨_,_,_,_,glue_show ..,glue_show ..,glue_show ..,?_⟩
 constructor
 · rintro (_|_); exact h.point _; exact g.point _
 · rintro (_|_); exact h.plus _; exact g.plus _
 · rintro (_|_); exact h.minus _; exact g.minus _
private lemma handles_record {p q r:S.Site} {B:Type} (f:α→ B)
  (h:Scene.Mix t p q r):
  Handles (K:=K) t (record p f) (record q f) (record r f):=by
 let T:Truss K α:={
  R:=Unit,I:=Empty,rel:=fun _=> Setoid.ker f,
  band:=Empty.elim,read:=Empty.elim }
 let atPos (u):T.Pos S:=⟨fun _=> u,Empty.elim,Empty.elim⟩
 have ha (u):showAt (atPos u)= record u f:=by
  simp [showAt,T,atPos,label]
  exact record_congr f (by simp [Quotient.eq])
 exact ⟨T,_,_,_,ha _,ha _,ha _,fun _=> h,by rintro ⟨⟩,by rintro ⟨⟩⟩
private lemma handles_mask (b:Band) (f:α→ 𝓞 K) (c s c' s'):
  Handles (S:=S) t (Config.mask b f c s) (Config.mask b f c' s')
   (Config.mask b f ((1-t)*c+t*c') ((1-t)*s+t*s')):=by
 let T:Truss K α:={
  R:=Empty,I:=Unit,rel:=Empty.elim,band:=fun _=> b,read:=fun _=> f }
 let p (c s):T.Pos S:=⟨Empty.elim,fun _=> c+s,fun _=> c-s⟩
 have h (c s):showAt (p c s)= Config.mask b f c s:=by
  simp [showAt,p,T,unit,Config.mask]
 refine ⟨T,_,_,_,h ..,h ..,h ..,by rintro ⟨⟩,fun _=> ?_,fun _=> ?_⟩<;> dsimp [p]<;> ring
lemma represent (h:Mix t x y z):
  ∃ (T:Truss K α) (p q r:T.Pos S),
   showAt p= x∧ showAt q= y∧ showAt r= z∧ Lerp t p q r:=by
 change Handles ..
 induction h with
 | add _ _ hx hy=> exact handles_add hx hy
 | record f h=> exact handles_record f h
 | mask=> exact handles_mask ..
 | refl x=>
  induction x using Config.induction_on
  case add h g=> exact handles_add h g
  case record=> exact handles_record _ (.refl ..)
  case mask b f c s=>
   convert handles_mask (S:=S) (t:=t) b f c s c s using 1
   ring_nf
  case zero=>
   let T:Truss K α:={
    R:=Empty,I:=Empty,rel:=Empty.elim,band:=Empty.elim,read:=Empty.elim }
   let p:T.Pos S:=⟨Empty.elim,Empty.elim,Empty.elim⟩
   have h:showAt p= 0:=by simp [showAt,T]
   exact ⟨T,p,p,p,h,h,h,by rintro ⟨⟩,by rintro ⟨⟩,by rintro ⟨⟩⟩
lemma exists_show (x:Config S K α):
  ∃ (T:Truss K α) (p:T.Pos S),showAt p= x:=by
 obtain ⟨_,_,_,_,e,_⟩:=represent (t:=0) (.refl x)
 exact ⟨_,_,e⟩
end Truss
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate DeskTheory Real NumberField
structure Scenery.Curtained (z:Scenery):Prop where
 height:z.kit.surcharge≤ z.N
 fold:z.tix+ (z.N:ℝ)^10≤ z.n* z.fold
 trim:z.tix+ z.dial.s^5≤ z.trim
lemma Scenery.fold_pos (z:Scenery):0< z.fold:=by
 have:0< (z.N:ℝ):=lt_of_lt_of_le (by norm_num) z.dial.N_large
 unfold fold; positivity
namespace Flyer
variable {z:Scenery} (f:Flyer z) {r:Shard}
abbrev letter (b:(z.Duo r).Label) (v:z.Seat r):z.Letter:=
 (fun j=> z.album b (.inl j) v,z.album b (.inr 0) v)
lemma letter_eq (b:(z.Duo r).Label) (v:z.Seat r):
  letter b v= z.read (z.stage.lineLift r v.1 v.2 b):=by
 simp only [letter,Scenery.album_eq]; rfl
set_option maxRecDepth 16384 in
structure Released (p:z.Demo r):Prop where
 tone:z.theater.Tone r _ p
 span a u:z.Range (z.n* (f.span a- z.fold)) (z.album (p.signal u) a)
 tag: ∃ d,Usher.Coherent f.A d∧
  ∀ h v σ i,p.desk.2.Tagged (Frost.entry z.n (z.core f.s h) σ)
   (fun u=> Usher.form f.A d σ (letter (p.signal u) v) i)
variable {f}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1100000 in
lemma release (covers:z.Curtained) {k:z.Item}
   (h:f.Print k.sku z.tix) {p:z.Demo r} (t:z.theater.Tuned r k p):
   f.Released p:=by
 refine ⟨t.1,?_,?_⟩
 · intro a u v i
   erw [z.album_coord]
   refine ((t.2 v.1 v.2).1 u (z.walk a i)).trans (exp_le_exp.mpr ?_)
   change k.sku.width _+ (z.N:ℝ)^10≤ _
   apply (add_le_add_left (h.width _) _).trans
   rw [widths_walk,Scenery.raw]
   linarith only [covers.fold]
 · obtain ⟨d,b,c,l,r',m⟩:=h.tag
   refine ⟨d,c,?_⟩
   intro s v σ i
   have e:=funext fun u=> letter_eq (z:=z) (p.signal u) v
   have E:=congrArg (fun q=> fun u=> Usher.form f.A d σ (q u) i) e
   erw [E]
   intro w F j hj
   apply (t.2 v.1 v.2).2 w _ (m σ i) F j
   constructor
   · change b.a* exp (z.dial.s^ 5)< j.a
     apply lt_of_le_of_lt _ (show f.s.a* exp z.trim< j.a from hj.1)
     rw [← log_le_log_iff (mul_pos b.pos (exp_pos _)) (mul_pos f.s.pos (exp_pos _)),
      log_mul b.pos.ne' (exp_pos _).ne',log_mul f.s.pos.ne' (exp_pos _).ne',log_exp,log_exp]
     linarith only [l,covers.trim]
   · apply lt_of_lt_of_le (show j.b< f.s.b/ exp z.trim from hj.2)
     change _≤ b.b
     rw [← log_le_log_iff (div_pos f.s.pos' (exp_pos _)) b.pos',
      log_div f.s.pos'.ne' (exp_pos _).ne',log_exp]
     have n:0≤ z.dial.s^5:=pow_nonneg z.dial.s_pos.le _
     linarith only [r',covers.trim,n]
variable (f)
def flicker (b:(z.Duo r).Label):z.Chord r:=
 z.sing (z.album b (.inr 0))-
 ∑ j,z.play (f.A j) (z.sing (z.album b (.inl j)))
lemma flicker_value {d} (h:Usher.Coherent f.A d) (b:(z.Duo r).Label) (v σ i):
  (Usher.form f.A d σ (letter b v) i:z.K)= d* f.flicker b v σ i:=by
 rw [Usher.form_value _ h]
 simp only [flicker,Pi.sub_apply,Finset.sum_apply]
 rfl
variable {f} {p:z.Demo r}
lemma Released.zero (h:f.Released p) {a} (s:f.span a= 0) (u):
  z.album (p.signal u) a= 0:=by
 apply (h.span a u).zero
 rw [s]
 exact mul_neg_of_pos_of_neg z.stage.n_pos (sub_neg.mpr z.fold_pos)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1100000 in
lemma Released.flicker [PrismAPI] (h:f.Released p):
  (z.shade f.s).check p.desk.2 (fun u=> f.flicker (p.signal u)):=by
 obtain ⟨d,c,t⟩:=h.tag
 apply (z.checkSong102 f.s p.desk.2 (fun u=> f.flicker (p.signal u))).mpr
 exact fun v k σ i=> ⟨d,_,⟨c.1,fun _=> f.flicker_value c _ _ _ _⟩,t k v σ i⟩
end Flyer
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems FQ DeskTheory
namespace Production
variable (z:Production)
def Cue {S:z.Shape} (x:z.Ore S):=
 ∀ i,z.script.plain z.shard (.key (x.l.slot i))
theorem cue_prod {S T:z.Shape} {x:z.Ore S} {y:z.Ore T} (h:z.Cue x) (g:z.Cue y):
   z.Cue (x.prod y):=by
 rintro (i|j)
 · exact h i
 · exact g j
theorem cue_pi {I:Type} [Fintype I] {S:I→ z.Shape} {x: ∀ i,z.Ore (S i)}
 (h: ∀ i,z.Cue (x i)):z.Cue (Bundle.pi x):=fun _=> h _ _
abbrev sample (k:z.U):z.Demo z.shard:=
 z.cast.x.packet (.key (.mark (.mask (some k))))
abbrev masked (k:z.U):z.Ore z.Satchel:=
 Bundle.single z.frame.C (.mark (.mask (some k)))
lemma cue_masked (k:z.U):z.Cue (z.masked k):=by
 intro _; trivial
def Panel.lot {z} {S} (p:Panel z S) (k:z.U):z.Ore p.Sock:=
 letI:=Fintype.ofFinite p.T
 (SlotList.ofFamily (fun _:p.T=> Script.Key.mark (t:=z.script) (.mask (some k)))).wrap z.frame.C
lemma cue_lot {S} (p:Panel z S) (k):z.Cue (p.lot k):=fun _=> z.cue_masked k ()
variable {S T:z.Shape}
abbrev floor (x:z.Ore S):=z.cast.x.cues x.ctx
abbrev call (x:z.Ore S):(z.floor x).Ω→ S.Label:=z.cast.x.messages x.ctx
abbrev hear (x:z.Ore S) (f:S.Hom T) (a:(z.floor x).Ω):T.Label:=
 fun i=> f (z.call x a i)
lemma call_injective (x:z.Ore S):Function.Injective (z.call x):=by
 intro a b e
 have h:=x.ctx.symbols.symm.injective e
 exact funext fun i=> (z.cast.x.packet (x.ctx.slot i)).inj (congrFun h i)
private lemma heard (x:z.Ore S) (j:x.l.I) (k:z.frame.C.Key)
  (e:x.l.slot j= k) (a:(z.floor x).Ω) (i):
  Eq.mp (congrArg (fun k=> (z.frame.C.shape k).Sig) e) (x.coords (z.call x a i) j)=
   (z.cast.x.packet (.key k)).signal
    (Eq.mp (congrArg z.theater.P.flow.Sym (congrArg (fun k=> (z.cast.x.packet (.key k)).desk) e))
     ((z.floor x).sym j a)) i:=by
 subst k
 have h:=x.ctx.symbols.apply_symm_apply
  (fun j=> (z.cast.x.packet (x.ctx.slot j)).signal (a j))
 exact congrFun (congrFun h j) i
lemma tuner {x:z.Ore S} {k:z.U} {f:S.Hom z.Satchel}
  (m:Projects x (z.masked k) f):
  ∃ (slot:(z.floor x).I) (g:z.theater.P.flow.Sym ((z.floor x).desk slot)→ z.Satchel.Label)
   (h:Function.Injective g),
   z.theater.Tuned z.shard (z.item k) ⟨_,g,h⟩∧
   z.hear x f= fun a=> g ((z.floor x).sym slot a):=by
 obtain ⟨j,e,r⟩:=m
 refine ⟨j (), ?_⟩
 have d:((z.floor x).desk (j ()))= (z.sample k).desk:=
  congrArg (fun k=> (z.cast.x.packet (.key k)).desk) (e ())
 have match_sig (a):z.hear x f a= (z.sample k).signal
   (Eq.mp (congrArg z.theater.P.flow.Sym d) ((z.floor x).sym (j ()) a)):=by
  funext i
  exact (r _ ()).symm.trans (z.heard _ _ _ (e ()) a i)
 have tuned:z.theater.Tuned z.shard (z.item k) (z.sample k):=z.cast.quality.mask k
 generalize z.sample k= p at*
 cases p; cases d
 exact ⟨_,_,tuned,funext match_sig⟩
lemma Panel.projects_pocket {z:Production} {S} (p:z.Panel S) (k j):
   Projects (p.lot k) (z.masked k) (p.pocket j):=
 ⟨⟨fun _=> j,fun _ _ _=> rfl⟩,fun _=> rfl,fun _ _=> rfl⟩
end Production
end OAI.NumberTheory.EllipticRank.Casting
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems
variable {g:Grid} {C:Catalog g} {a b c:Shape g}
variable (x:Bundle C a) (y:Bundle C b)
lemma Projects.refl:Projects x x LinearMap.id:=
 ⟨.refl _,fun _=> rfl,fun _ _=> rfl⟩
lemma Projects.fst:Projects (x.prod y) x (LinearMap.fst ..):=
 ⟨.inl,fun _=> rfl,fun _ _=> rfl⟩
lemma Projects.snd:Projects (x.prod y) y (LinearMap.snd ..):=
 ⟨.inr,fun _=> rfl,fun _ _=> rfl⟩
lemma Projects.trans {x:Bundle C a} {y:Bundle C b} {z:Bundle C c}
  {f:a.Hom b} {h:b.Hom c}
  (u:Projects x y f) (v:Projects y z h):Projects x z (h.comp f):=by
 obtain ⟨i,e,r⟩:=u
 obtain ⟨j,d,s⟩:=v
 refine ⟨j.trans i,fun l=> (e _).trans (d _),fun a l=> ?_⟩
 have eq:=s (f a) l
 rwa [←r,cast_cast] at eq
end OAI.NumberTheory.EllipticRank.FQ
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open NumberField WPrism DeskTheory DeskTheory.Proof Wind ANG
open OAI.NumberTheory.RankCircuits.Flow (Ctx)
namespace Scenery
variable {z:Scenery} {T I:Type}
open Earshot Square.Tin
variable [Fintype T] [Finite I] [Laws z.theater.P] [Spectrum.WAPI]
lemma anechoic (E:Estate z.desk) (s:z.Stops T) (w:ℝ):
   ∃ (c:z.StageDoor) (x:c.Ω→ T→ z.Tape I),
    z.Focus s w c x∧
    w* z.taper s I≤ c.ent x∧
    ∀ {p} (v:FinEmb z.K p) j,Baffled c v z.chart (s j) (fun a=> x a j):=by
 classical
 have mem (j) {f} (m:f∈ (s j).faces):dual _ f∈ (s j).normals:=Finset.mem_image_of_mem _ m
 let I' :=I× Arch z.K
 let A:=I'→ X w
 let g:A→ z.Tape I:=fun a i=> put (a i)
 let d (j:T):Desk z.theater.P A:=
   z.desk.box (sectorStation z.costs z.chart (s j) A)
 have chamber (j):Chamber (d j) (frame z.chart) (s j).normals:=
   sectorChamber _ _ _ E
 let c:z.StageDoor:=Ctx.ofFamily (fun j=> (d j).bundle)
 let x:c.Ω→ T→ z.Tape I:=fun a j=> g (c.sym j a)
 have inj:Function.Injective x:=fun _ _ h=> funext fun j=> funext fun i=>
   inj_put _ (congrFun (congrFun h j) i)
 refine ⟨c,x,⟨inj,(fun a j i=> (in_put _).abs.le),?_⟩,?_,?_⟩
 · intro j
   have hh:Hue z.chart (Kit.item c j) (s j) id:=
    Hue.of_faces fun _ m=> (chamber j).ray _ (mem j m)
   exact (hue_sym _ c j g).mpr (hh.by_eq fun _ _=> congrArg g)
 · rw [taper,stopMass,finsum_eq_sum_of_fintype,Finset.sum_mul,Finset.mul_sum,c.ent_inj inj]
   refine Finset.sum_le_sum (fun j _=> ?_)
   change w* ((s j).mass* Nat.card I')≤ (d j).e
   erw [(chamber j).e,weight_eq_mass,show Nat.card A= side w^ Nat.card I' by
    rw [show A= (I'→ Fin (side w)) from rfl,Nat.card_fun,Nat.card_fin],
    Nat.cast_pow,Real.log_pow,mul_comm w,mul_assoc]
   refine mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
   exact mul_le_mul_of_nonneg_left (log_side_lo w) (by positivity)
 · intro p v j t r att U cu pos f m out u
   refine (att.carry j).zero (frame z.chart) U cu pos.hBd (u∘ g) ?_
   refine (chamber j).wall _ (mem j m) ⟨p,v⟩ _ cu pos ?_ (u∘ g)
   intro q hq
   exact (out q hq).le.trans_eq (dual_inner _ _).symm
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open NumberField WPrism DeskTheory DeskTheory.Proof Wind ANG
open OAI.NumberTheory.RankCircuits.Flow (Test Deck)
namespace Scenery
variable {z:Scenery} {T I:Type}
variable {s:z.Stops T} {w:ℝ} {c d:z.StageDoor}
 {x:c.Ω→ T→ z.Tape I} {y:d.Ω→ T→ z.Tape I}
lemma scanTime_nonneg (z:Scenery):0≤ z.scanTime:=
 mul_nonneg (mul_nonneg (by norm_num) z.depth_fit.1) (by positivity)
lemma taper_nonneg (s:z.Stops T) (I:Type):0≤ z.taper s I:=
 mul_nonneg (finsum_nonneg (fun _=> MeasureTheory.measureReal_nonneg)) (by positivity)
variable [Fintype T] [Finite I] [Laws z.theater.P]
open Real
lemma overlap (hw:0≤ w)
  (hx:z.Focus s w c x) (hy:z.Focus s w d y):
  (Deck.mk c 0 x+ Deck.mk d 0 y).ent≤ (w+3)*z.taper s I:=by
 rw [Deck.add_mk,Deck.ent_mk]
 let f (j:T) (a:(c.prod d).Ω):=x a.1 j+ y a.2 j
 refine (subadd ..).trans ?_
 rw [mul_comm,taper,stopMass,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
  mul_assoc,Finset.sum_mul]
 refine Finset.sum_le_sum (fun j _=> ?_)
 change (c.prod d).ent (f j)≤ _
 have glow:Hue z.chart (rigSt (c.prod d)) (s j) (f j):=
  (hue_prod ..).mpr <|
   ((hue_fst _ _ _ (fun a=> x a j)).mpr (hx.paint j)).add
    ((hue_snd _ _ _ (fun a=> y a j)).mpr (hy.paint j))
 rw [Kit.ent_eq]
 refine glow.capacity.trans (mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg)
 rw [show w+ 3= (w+1)+2 by ring]
 refine Square.Tin.log_card_le (by positivity) Subtype.val_injective ?_
 rintro ⟨_,a,rfl⟩ i
 change |((x a.1 j i+ y a.2 j i:ℤ):ℝ)| ≤ _
 rw [Int.cast_add,exp_add]
 apply (abs_add_le ..).trans
 exact (add_le_add (hx.box a.1 j i) (hy.box a.2 j i)).trans
  (by nlinarith [exp_pos w,add_one_le_exp 1])
variable {p:Nat.Primes} (A:z.Port p) (X:A.Land I) (v:FinEmb z.K p)
lemma klaxon_rank:
  (Deck.mk c 0 x).rank (some ⟨p,v⟩) (z.klaxon A X v z.scanTime id)=
   z.alarmFee A X v c x:=by
 erw [Deck.rank_mk,klaxon_pull]
 rfl
lemma compare_fee (hw:0≤ w)
  (hx:z.Focus s w c x) (hy:z.Focus s w d y):
  z.alarmFee A X v c x≤ z.alarmFee A X v d y+
   z.scanTime* ((w+3)*z.taper s I- d.ent y):=by
 rw [← klaxon_rank,← klaxon_rank]
 have fx:(Deck.mk c 0 x).FullAt 0:=⟨c,x,hx.inj,rfl⟩
 have fy:(Deck.mk d 0 y).FullAt 0:=⟨d,y,hy.inj,rfl⟩
 refine (Deck.dpi' (F:=z.theater.P.flow) (t:=z.klaxon A X v z.scanTime id)
  (some ⟨p,v⟩) fy fx.startsGE
  (z.klaxon_additive (T:=T) A X v z.scanTime (AddMonoidHom.id _))
  z.scanTime_nonneg (by rw [zero_add]; exact z.klaxon_bounded (T:=T) A X v _ id)).trans ?_
 rw [Deck.ent_mk]
 exact add_le_add le_rfl <| mul_le_mul_of_nonneg_left
  (sub_le_sub (overlap hw hy hx) le_rfl) z.scanTime_nonneg
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open NumberField WPrism DeskTheory DeskTheory.Proof Wind ANG
open OAI.NumberTheory.RankCircuits.Flow (Test Deck)
namespace Scenery
variable {z:Scenery} {T I:Type}
open Earshot
variable [Fintype T] [Fintype I] [Laws z.theater.P]
variable {p:Nat.Primes} {A:z.Port p} {X:A.Land I}
 {v:FinEmb z.K p} {c:z.StageDoor}
open scoped Scenery.LandInstances102
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1100000 in
lemma quayside {s:z.Stops T} {x:c.Ω→ T→ z.Tape I}
   (h:A.sea I≤ X)
   (box: ∀ j,Baffled c v z.chart (s j) (fun a=> x a j)):
   z.alarmFee A X v c x≤ z.stopMass s* z.charge A X (A.earth I) v∧
   z.alarmFee A (A.sea I) v c x≤ z.alarmFee A X v c x+
    z.stopMass s* z.charge A (A.sea I) (X⊓ A.earth I) v:=by
 letI fl:Flow.Laws z.theater.P.flow:=z.theater.kit.flow_laws
 let M:=z.horn A v
 have fit:M.Fits z.scanTime:=A.fits v _
 simp only [alarmFee,stopMass,finsum_eq_sum_of_fintype,Finset.sum_mul,klaxon_eq]
 constructor
 · have pay (j):
     Pays c v 0 (M.scan z.scanTime (fun a=> x a j) (z.quay A X v))
      ((s j).mass* z.charge A X (A.earth I) v):=by
    let y:=fun a=> x a j
    obtain ⟨w,att⟩:=attest c v 0
    have hc:= @Scanner.checks _ _ _ _ _ _ _ _ _ _ _ M _ _ _ _ z.theater.P c v fl fit y ⊤
    have u:=hc.free att (M.reads_top fit w y)
    refine Pays.after_free (G:=z.theater.P) u ?_
    refine (tune (G:=z.theater.P) (C:=c) (v:=v) M rfl (box j) fit (z.quay_floor A h v) le_top).relax (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl (fun i _=> ?_)
    rw [quay,Pi.top_apply,colength_flat,WPrism.len,(A.P v).rix_trace]
    rfl
   have t:=Pays.sum pay Finset.univ 0
   rw [add_zero,zero_add] at t
   have empty:rate c v 0= 0:=c.Q_zero (some ⟨p,v⟩) 0
   rw [empty,zero_add] at t
   exact t
 · have le:z.quay A (A.sea I) v≤ z.quay A X v:=
    fun _=> (flat_le _).mpr (fun _ m=> h _ m)
   let r:=fun j=> M.scan z.scanTime (fun a=> x a j) (z.quay A X v)
   have pay (j):
     Pays c v (∑ j,r j) (M.scan z.scanTime (fun a=> x a j) (z.quay A (A.sea I) v))
      ((s j).mass* z.charge A (A.sea I) (X⊓ A.earth I) v):=by
    refine Pays.enlarge ?_ (Test.le_total r j)
    refine (tune (G:=z.theater.P) (C:=c) (v:=v) M rfl (box j) fit (z.quay_floor A (fun _=> le_rfl) v) le).relax (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl (fun i _=> ?_)
    rw [quay,quay,len_flat,WPrism.len,WPrism.trace,WPrism.trace,rix_comap,
     Submodule.map_comap_eq,WPrism.push_range,inf_comm]
    rfl
   have t:=Pays.sum pay Finset.univ 0
   rw [add_zero] at t
   exact (c.Q_mono _ _ Test.snd_le).trans t
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems DeskTheory Real
namespace Production.Panel
variable {z:Production} {S:z.Shape} (p:z.Panel S)
set_option synthInstance.maxSize 2048 in
def Box (w:ℝ) (x:p.Line):=
 ∀ j,z.Range w (x j)
set_option synthInstance.maxSize 2048 in
def Timbre (c:z.StageDoor) (x:c.Ω→ p.Line):=
 ∀ j,z.Timbre c (fun a=> x a j)
set_option synthInstance.maxSize 2048 in
structure Blend (c:z.StageDoor) (w:ℝ) (x:c.Ω→ p.Line):Prop where
 range a:p.Box w (x a)
 timbre:p.Timbre c x
variable {p}
variable {u w:ℝ}
section
variable {x y:p.Line}
set_option synthInstance.maxSize 2048 in
lemma Box.mono (h:p.Box u x) (e:u≤ w):p.Box w x:=fun j=> (h j).mono e
set_option synthInstance.maxSize 2048 in
lemma Box.neg (h:p.Box u x):p.Box u (-x):=fun j=> (h j).neg
set_option synthInstance.maxSize 2048 in
lemma Box.add (hx:p.Box u x) (hy:p.Box w y):p.Box (max u w+ 1) (x+ y):=
 fun j=> (hx j).add (hy j)
set_option synthInstance.maxSize 2048 in
lemma Box.zero (h:p.Box u x) (e:u< 0):x= 0:=funext fun j=> (h j).zero e
set_option synthInstance.maxSize 2048 in
lemma Box.replay_record (h:p.Box w x) (room:2* exp w< (2:ℝ)^z.dial.k):
   p.replay (p.record x)= x:=by
 funext j v
 apply z.encode.injective
 funext i
 have eq:p.replay (p.record x) j= z.replay (z.record (x j)):=
   congrArg z.replay (funext fun a=> p.record_ear j x a)
 rw [eq,z.replay_coord,z.record_coord]
 apply (ZMod.valMinAbs_spec ..).mpr
 have t:=abs_le.mp (h j v i)
 refine ⟨rfl, ?_, ?_⟩
 · exact_mod_cast (show-((2:ℝ)^z.dial.k)< (z.encode (x j v) i:ℝ)* 2 by linarith)
 · exact_mod_cast (show (z.encode (x j v) i:ℝ)* 2≤ (2:ℝ)^z.dial.k by linarith)
set_option synthInstance.maxSize 2048 in
lemma Box.eq_of_record (hx:p.Box w x) (hy:p.Box w y)
 (room:2* exp w< (2:ℝ)^z.dial.k) (e:p.record x= p.record y):
 x= y:=by rw [← hx.replay_record room,e,hy.replay_record room]
end
variable {c d:z.StageDoor} {x y:c.Ω→ p.Line}
set_option synthInstance.maxSize 2048 in
lemma Blend.mono (h:p.Blend c u x) (e:u≤ w):p.Blend c w x:=
 ⟨fun a=> (h.range a).mono e,h.timbre⟩
set_option synthInstance.maxSize 2048 in
lemma Blend.neg (h:p.Blend c u x):p.Blend c u (-x):=
 ⟨fun a=> (h.range a).neg,fun j=> (h.timbre j).neg⟩
set_option synthInstance.maxSize 2048 in
lemma Blend.add (hx:p.Blend c u x) (hy:p.Blend c w y):
   p.Blend c (max u w+ 1) (x+ y):=
 ⟨fun a=> (hx.range a).add (hy.range a),fun j=> (hx.timbre j).add (hy.timbre j)⟩
set_option synthInstance.maxSize 2048 in
lemma Blend.left (h:p.Blend c u x):
   p.Blend (c.prod d) u (x∘ Prod.fst):=
 ⟨fun a=> h.range a.1,fun j=> (h.timbre j).left⟩
set_option synthInstance.maxSize 2048 in
lemma Blend.right (h:p.Blend c u x):
   p.Blend (d.prod c) u (x∘ Prod.snd):=
 ⟨fun a=> h.range a.2,fun j=> (h.timbre j).right⟩
variable [Laws z.theater.P]
set_option synthInstance.maxSize 2048 in
lemma Blend.cap (h:p.Blend c w x) (pos:0≤ w):
  c.ent x/ z.stage.E z.shard≤ Nat.card p.T* ((w+ 2)/ z.n):=by
 rw [div_le_iff₀ (z.stage.E_pos _),mul_assoc,← Gate.FSum.const]
 exact (subadd c x).trans (Gate.FSum.le fun j=>
  (div_le_iff₀ (z.stage.E_pos _)).mp ((h.timbre j).cap pos (fun a=> h.range a j)))
set_option synthInstance.maxSize 2048 in
lemma Blend.record_cap (h:p.Blend c w x) (pos:0≤ w):
  c.ent (p.record∘ x)/ z.stage.E z.shard≤ Nat.card p.T* ((w+ 2)/ z.n):=
 (div_le_div_of_nonneg_right (c.ent_comp_le _ _) (z.stage.E_pos _).le).trans (h.cap pos)
end Panel
end Production
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace
variable {S:Scene} {C:Frame S} {U V:Set C.M}
variable {F:Fleet} {G I:Type} [Fintype I]
variable {J:Stencil C F G} {L:Desk C I G}
open Virtual Chip Filter Theater Sheet
variable {K P α:Type} [Field K] [NormedField P] [Finite α] [Nonempty α] {v:K →+* P}
variable {W:World S v α} {T:Theater S v α}
variable {N:Lens J}
lemma chord_kept {A:Type*} [CommRing A] (j:F.Entry) (x:F.Slot→ A):
   chord (Fleet.kept j) x= F.emit x j:=by
 symm
 unfold Fleet.emit chord
 refine Finset.sum_bij (fun i _=> (F.x j.1 i j.2.2,F.y j.1 j.2.1 i))
   (fun i _=> mem_pairs.mpr ⟨i,rfl,rfl⟩) ?_ ?_ (fun _ _=> rfl)
 · simp [Fleet.x,Chunk.x]
 · rintro ⟨s,t⟩ h
   obtain ⟨i,rfl,rfl⟩:=mem_pairs.mp h
   exact ⟨i,Finset.mem_univ _,rfl⟩
abbrev helm (W:World S v α) (U:Set C.M):=(W.action 0).e C U
lemma High.cut {x:W.A 0} {a} (h:High a x) (c:IsCell U):
  High a (helm W U x):=
 (W.contraction 0 C c x).trans h
lemma High.inside {x:W.A 0} {a} (h:High a (helm W U x)) (c:IsCell U)
  (d:IsCell V) (l:V⊆ U):High a (helm W V x):=by
 have k:=h.cut d
 rwa [helm,helm,(W.action 0).inter C d c,inter_eq_left.mpr l] at k
lemma body_iff (W:World S v α) (c:C.Window U) (w:Word S P α) (a:ℝ):
   Pass W.profile ⟨C,U,c,0,w,a,0⟩↔ High a (helm W U (W.value 0 w)):=by
 change Meets (W.profile 0) w C U (fun r=> a+0*r)↔ _
 simp only [zero_mul,add_zero,Meets,World.profile,W.value_cut]
 refine ⟨fun h=> h U Subset.rfl c.cell a (by simp),fun k V l d b hb=> ?_⟩
 rcases V.eq_empty_or_nonempty with rfl|⟨x,m⟩
 · change High b (helm W (∅ :Set C.M) (W.value 0 w))
   rw [helm,(W.action 0).empty]
   exact .zero
 exact (k.inside c.cell d l).weaken (hb x m)
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
structure Car (S:Scene) where
 site:ℝ→ S.Site
 rate:ℝ
 step (x y):Scene.Step (site x) (site y) |rate* (x-y)|
lemma car_exists {p q r:S.Site} {t} (h:Scene.Mix t p q r):
  ∃ c:Car S,c.site 0= p∧ c.site 1= q∧ c.site t= r:=by
 cases h with | apt a p q=>
 refine ⟨⟨fun x=> a.site ((1-x)• p+ x• q),dist p q, ?_⟩,by simp,by simp,rfl⟩
 intro x y
 convert Scene.Step.apt a _ _ using 1
 rw [abs_mul,abs_of_nonneg dist_nonneg,@dist_comm _ _ p q]
 simp only [dist_eq_norm]
 rw [show (1-x)• p+ x• q- ((1-y)• p+ y• q)= (x-y)• (q-p) by module,
  norm_smul,Real.norm_eq_abs,mul_comm]
namespace Truss
structure Train (T:Truss K α) (S:Scene) where
 car:T.R→ Car S
 plus:T.I→ ℝ
 minus:T.I→ ℝ
 v:T.I→ ℝ
 w:T.I→ ℝ
variable {T:Truss K α}
namespace Train
variable (c:T.Train S)
def plusAt (t:ℝ) (i):=c.plus i+ c.v i* t
def minusAt (t:ℝ) (i):=c.minus i- c.w i* t
def speed:T.Leg→ ℝ:=Sum.elim (fun r=> (c.car r).rate) (Sum.elim c.v c.w)
def park (t:T.Leg→ ℝ):T.Pos S where
 point r:=(c.car r).site (t (.inl r))
 plus i:=c.plusAt (t (.inr (.inl i))) i
 minus i:=c.minusAt (t (.inr (.inr i))) i
def ride (t:ℝ):T.Pos S:=c.park (fun _=> t)
def site (d:T.Leg) (t:ℝ):=seat (c.ride t) d
lemma seat_park (t):
 seat (c.park t)= fun d=> c.site d (t d):=by funext d; rcases d with _|_|_<;> rfl
lemma lift {t} {p q r:T.Pos S} (h:Lerp t p q r):
  ∃ c:T.Train S,c.ride 0= p∧ c.ride 1= q∧ c.ride t= r:=by
 choose car h₀ h₁ ht using fun d=> car_exists (h.point d)
 let c:T.Train S:=⟨car,p.plus,p.minus,fun i=> q.plus i- p.plus i,
  fun i=> p.minus i- q.minus i⟩
 refine ⟨c,Pos.ext (funext h₀) ?_ ?_,Pos.ext (funext h₁) ?_ ?_,Pos.ext (funext ht) ?_ ?_⟩
 all_goals funext i; simp [ride,park,c,plusAt,minusAt,h.plus,h.minus]; try ring
lemma interior_ride (hx:Interior (showAt (c.ride 0))) (hy:Interior (showAt (c.ride 1)))
   {t} (ht:t∈ Set.Icc 0 1):Interior (showAt (c.ride t)):=by
 simp only [Interior,sep_iff,strict_iff,ride,park,plusAt,minusAt] at*
 refine ⟨hx.1,fun i=> ?_⟩
 rcases ht.1.eq_or_lt with e|e
 · rw [← e]; exact hx.2 i
 have:=sub_nonneg.mpr ht.2
 linear_combination (1-t)* (hx.2 i)+ t* (hy.2 i)
structure Track (U:Set ℝ):Prop where
 convex:Convex ℝ U
 valid {t} (h: ∀ d,t d∈ U):(showAt (c.park t)).Valid
lemma track_nhds {t} (ht:Interior (showAt (c.ride t))):
  ∃ U,IsOpen U∧ t∈ U∧ c.Track U:=by
 have h: ∀ᶠ z:ℝ× ℝ in 𝓝 (t,t), ∀ i,c.minusAt z.1 i≤ c.plusAt z.2 i:=by
  rw [eventually_all]
  intro i
  exact (Filter.Tendsto.eventually_lt
   (show ContinuousAt (fun z:ℝ× ℝ=> c.minusAt z.1 i) (t,t) by unfold minusAt; fun_prop)
   (show ContinuousAt (fun z:ℝ× ℝ=> c.plusAt z.2 i) (t,t) by unfold plusAt; fun_prop)
   ((strict_iff _).mp ht.2 i)).mono (fun _ hz=> hz.le)
 obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp h
 refine ⟨_,Metric.isOpen_ball,Metric.mem_ball_self hr,convex_ball _ _,?_⟩
 intro u hu
 refine ⟨(sep_iff _).mpr ((sep_iff _).mp ht.1),(good_iff _).mpr (fun i=> ?_)⟩
 exact sub (show (u (.inr (.inr i)),u (.inr (.inl i)))∈ Metric.ball (t,t) r by
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt (hu _) (hu _)) i
lemma faster (d:T.I⊕ T.I) (x y:ℝ):
   ∃ u v,c.site (.inr d) x= S.core u∧ c.site (.inr d) y= S.core v∧
    dist u v= |c.speed (.inr d)* (x-y)| :=by
 cases d
 · refine ⟨_,_,rfl,rfl,?_⟩
   simp [ride,park,speed,plusAt,Real.dist_eq,mul_sub]
 · refine ⟨_,_,rfl,rfl,?_⟩
   rw [dist_comm]
   simp [ride,park,speed,minusAt,Real.dist_eq,mul_sub]
   congr 1; ring
end Train
end Truss
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
structure Gust (v:AbsoluteValue L ℝ) (x:α→ L) (g:ℝ):Prop where
 nn:0≤ g
 le (a):2* max 1 (v (x a))≤ Real.exp g
variable {v:AbsoluteValue L ℝ} {x:α→ L} {g:ℝ}
lemma Gust.cell_le (h:Gust v x g) (a:α) (j k):
   v (cell (x a) j k)≤ Real.exp (g*j):=by
 rw [cell,map_mul,map_pow,mul_comm g,Real.exp_nat_mul]
 refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (h.le a) _)
 rw [mul_pow]
 apply mul_le_mul _ _ (pow_nonneg (v.nonneg _) _) (by positivity)
 · refine le_trans (b:=(j.choose k:ℝ)) ?_ (by exact_mod_cast Nat.choose_le_two_pow j k)
   exact v.apply_nat_le_self _
 · exact (pow_le_pow_left₀ (v.nonneg _) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left ..) (Nat.sub_le ..))
lemma Gust.brick_le (h:Gust v x g) (a:Fin n→ α) {j} {d:ℝ}
  (hj:weight j≤ d) (k):
  v (brick (x∘ a) j k)≤ Real.exp (g*d):=by
 refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj h.nn))
 rw [brick,map_prod,weight,Finset.mul_sum,Real.exp_sum]
 exact Finset.prod_le_prod₀ (fun _ _=> v.nonneg _) (fun _ _=> h.cell_le ..)
lemma gust_exists {I:Type} [Finite I] [Finite α] (v:AbsoluteValue L ℝ) (x:I→ α→ L):
  ∃ g,0≤ g∧ ∀ i,Gust v (x i) g:=by
 let f (p:I× α):=2* max 1 (v (x p.1 p.2))
 obtain ⟨c,hc⟩:=(Set.finite_range f).bddAbove
 refine ⟨max 0 c,le_max_left ..,fun i=> ⟨le_max_left ..,fun a=> ?_⟩⟩
 exact (hc (Set.mem_range_self (i,a))).trans ((le_max_right ..).trans (Real.add_one_le_exp _ |>.trans' (by linarith)))
variable [Finite α] [Nonempty α]
lemma wave_via (P:Market S.Site L) (hk:0≤ P.k) (hg:Gust P.v x g)
  (p q:S.Site) {r:ℝ} (hr:0≤ r) (s:ℝ):
  wave (n:=n) P p q r s x≤ stamp P p id+
   coin (P.k*(g*r)+
    P.q.dist p p* (mass (Set.range (@id (Fin n→ α)))+
     (mass (Batch n r)+ mass (Batch n s)))+
    P.q.dist p q* mass (Batch n s)):=by
 let A (a:Fin n→ α) (i:Batch n r) (j:Batch n s):=brick (x∘ a) i j
 have h:=(fare_one P p q).send p A
 simp only [mul_one] at h
 rw [map_add, ←add_assoc]
 exact h.trans (add_le_add (beam_via hk p A id (fun _ _=> congrArg A)
  (fun a i _=> hg.brick_le a (batch_le i hr) _)) le_rfl)
variable {na:Bool} {k} (p:PF.Rep S v na k)
lemma step_zero (q:S.Site): ∃ d,Scene.Step 0 q d:=by
 obtain ⟨a,x,rfl⟩:=Scene.exists_site q
 exact ⟨dist 0 x,by simpa using Scene.Step.apt a 0 x⟩
lemma stamp_bounded (q:S.Site) (f:α→ β):
  ∃ C, ∀ᶠ i in p.f,stamp (plain i.price) q f≤ stamp (plain i.price) 0 id+ coin C:=by
 obtain ⟨d,h⟩:=step_zero q
 obtain ⟨C,hC⟩:=((p.good.step h).mul_const (rangeLog f)).isBoundedUnder_le
 exact ⟨C,(eventually_map.mp hC).mono fun i hi=> (stamp_move 0 q f).trans
  (add_le_add (stamp_mono _ fun _ _=> congrArg f) (coin_mono hi))⟩
lemma core_mass_bound (x y:ℝ) {d:ℝ} (hd:0≤ d) (n:ℕ):
  ∃ C, ∀ᶠ i in p.f,
   i.price.dist (S.core x) (S.core y)* mass (Batch n (d*i.t))≤
   dist x y* n* Real.log i.t+ C:=by
 obtain ⟨C,hC⟩:=(((p.good.core_fast x y).mul_const (n:ℝ)).add
  ((p.good.step (.core x y)).mul_const (n*Real.log (d+1)))).isBoundedUnder_le
 refine ⟨C, ?_⟩
 filter_upwards [eventually_map.mp hC] with i hi
 refine (mul_le_mul_of_nonneg_left (mass_batch hd (by exact_mod_cast i.pos)) (i.price.dist_nonneg ..)).trans ?_
 linarith
lemma wave_core_bound (hk:0≤ k) (x:α→ L) (a b:ℝ)
  {r s:ℝ} (hr:0≤ r) (hs:0≤ s) (n:ℕ):
  ∃ C, ∀ᶠ i in p.f,
    wave (n:=n) (plain i.price) (S.core a) (S.core b) (r*i.t) (s*i.t) x≤
     stamp (plain i.price) 0 id+ coin (dist a b* n* Real.log i.t+ C):=by
 obtain ⟨g,_,hg⟩:=gust_exists v (fun _:Unit=> x)
 obtain ⟨A,hA⟩:=core_mass_bound p a a hr n
 obtain ⟨B,hB⟩:=core_mass_bound p a a hs n
 obtain ⟨C,hC⟩:=core_mass_bound p a b hs n
 obtain ⟨D,hD⟩:=stamp_bounded p (S.core a) (@id (Fin n→ α))
 obtain ⟨E,hE⟩:=((p.good.step (.core a a)).mul_const
  (mass (Set.range (@id (Fin n→ α))))).isBoundedUnder_le
 refine ⟨k*g*r+ A+B+C+D+E, ?_⟩
 filter_upwards [hA,hB,hC,hD,eventually_map.mp hE] with i ia ib ic ih ie
 have t0:(0:ℝ)< i.t:=by exact_mod_cast i.pos
 refine (wave_via _ (div_nonneg hk t0.le) (hg ()) _ _ (mul_nonneg hr t0.le) _).trans
  ((add_le_add ih le_rfl).trans ?_)
 rw [add_assoc,← map_add]
 refine add_le_add le_rfl (coin_mono ?_)
 rw [dist_self] at ia ib
 dsimp [plain]
 rw [show k/ (i.t:ℝ)* (g* (r*i.t))= k*g*r by field_simp]
 linear_combination ia+ ib+ ic+ ie
variable (σ:K →+* L) (M:Mesh)
lemma packet_bound (hk:0≤ k) {z:Sensor K α} (hz:0≤ z.size) (o:Pick n):
   ∃ C, ∀ᶠ i in p.f,packet (plain i.price) σ M i.t z o≤
    stamp (plain i.price) 0 id+ coin C:=by
 cases o
 · exact ⟨0,.of_forall fun i=> by rw [packet_none,map_zero,add_zero]; exact (stock_stamp ..).pos⟩
 rename_i o
 obtain ⟨C,hC⟩:=wave_core_bound p hk (fun a=> σ (z.read a)) z.plus z.minus
   (cutP_nn (M.step_pos z).le (some o)) (cutM_nn (M.step_pos z).le (some o)) n
 refine ⟨C- debit M 1 z (some o),hC.mono fun i hi=> (add_le_add hi le_rfl).trans ?_⟩
 rw [add_assoc,←map_add]
 refine add_le_add le_rfl (coin_mono ?_)
 simp only [space hz,debit_eq,units,Option.elim,ideal,Real.log_one]
 exact le_of_eq (by ring)
lemma boxes_bound (hk:0≤ k) (n:ℕ) {x:Config S K α} (hx:x.Good):
  ∃ C:ℝ, ∀ᶠ (i:PF.State S v na k) in p.f, ∀ u∈ boxes (plain i.price) σ M n i.t x,cost u≤ C:=by
 suffices ∃ C:ℝ, ∀ᶠ (i:PF.State S v na k) in p.f, ∀ u∈ boxes (plain i.price) σ M n i.t x,
   u≤ stamp (plain i.price) 0 id+ coin C by
  obtain ⟨C,hC⟩:=this
  obtain ⟨D,hD⟩:=((p.good.step (.refl 0)).mul_const (mass (Fin n→ α))).isBoundedUnder_le
  refine ⟨D+C,?_⟩
  filter_upwards [hC,eventually_map.mp hD] with i hi hd u hu
  refine (cost_mono (hi u hu)).trans ?_
  rw [cost_coin,cost_stamp,EReal.coe_add]
  rw [QPrice.dist_eq,Finset.pair_eq_singleton] at hd
  exact add_le_add (EReal.coe_le_coe hd) le_rfl
 induction x using Config.induction_on
 case zero=>
  exact ⟨0,.of_forall fun i=> by simp; exact (stock_stamp ..).pos⟩
 case add h g=>
  obtain ⟨C,hC⟩:=h (good_add.mp hx).1
  obtain ⟨D,hD⟩:=g (good_add.mp hx).2
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with i hic hid
  rw [map_add]
  rintro _ ⟨_,hu,_,hv,rfl⟩
  exact (add_le_add (hic _ hu) (hid _ hv)).trans (by
   rw [add_add_add_comm,(stock_stamp ..).hand.eq,map_add])
 case record q B f=>
  simpa [repeatBy_stamp] using stamp_bounded p q (fun a:Fin n→ α=> fun i=> f (a i))
 case mask=>
  choose C hC using packet_bound (n:=n) p σ M hk (good_sensor.mp hx)
  obtain ⟨D,hD⟩:=(Set.finite_range C).bddAbove
  refine ⟨D,(eventually_all.mpr hC).mono fun i hi=> ?_⟩
  rw [boxes_sensor]
  rintro _ ⟨o,rfl⟩
  exact (hi o).trans (add_le_add le_rfl (coin_mono (hD (Set.mem_range_self _))))
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
namespace Warm
open MeasureTheory
variable {a D:ℝ} {f:ℝ→ ℝ}
def mist (a:ℝ) (f:ℝ→ ℝ) (x t:ℝ):=
 a* Real.exp (-a*x+ t*f x)
def mean (a:ℝ) (f:ℝ→ ℝ) (D:ℝ):=
 ∫ x in Set.Ioi (0:ℝ),mist a f x D⁻¹
def shift (a:ℝ) (f:ℝ→ ℝ) (D:ℝ):=
 D* (mean a f D- 1)
def MistOK (a:ℝ) (f:ℝ→ ℝ) (D:ℝ):=
 0< a∧ 0< D∧ ContinuousOn f (Set.Ici 0)∧
 IntegrableOn (fun x=> mist a f x D⁻¹) (Set.Ioi (0:ℝ))
lemma mist_zero (ha:0< a):
  (∫ x in Set.Ioi (0:ℝ),mist a f x 0)= 1:=by
 simp [-neg_mul,mist,integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos ha),ha.ne']
lemma mistOK_zero (ha:0< a) (hD:0< D):
   MistOK a 0 D:=
 ⟨ha,hD,continuousOn_const,by
   simpa [mist] using! (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul a⟩
lemma shift_zero (ha:0< a):
  shift a 0 D= 0:=by
 simp [shift,mean,show ∀ x,mist a 0 x D⁻¹= mist a 0 x 0 by simp [mist],mist_zero ha]
lemma convex_mist (ha:0< a) (x:ℝ):
  ConvexOn ℝ Set.univ (mist a f x):=
 ConvexOn.smul ha.le (convexOn_exp.comp_affineMap
  (AffineMap.const ℝ ℝ (-a*x)+ (LinearMap.toSpanSingleton ℝ ℝ (f x)).toAffineMap))
lemma mist_zone (ha:0< a) (hf:Gauge f):
   ∃ r:ℝ,0< r∧ ∀ t:ℝ, |t| ≤ r→
    IntegrableOn (fun x=> mist a f x t) (Set.Ioi (0:ℝ)):=by
 obtain ⟨hf,C,hC⟩:=hf
 have h:=(continuous_id'.tendsto (0:ℝ)).mul_const C
 rw [zero_mul] at h
 obtain ⟨r,hr,g⟩:=((show ∀ᶠ r:ℝ in 𝓝[>] 0,0< r from self_mem_nhdsWithin).and
   (h.mono_left nhdsWithin_le_nhds |>.eventually_lt_const ha)).exists
 change 0< r at hr
 refine ⟨r,hr,fun t ht=> ?_⟩
 refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr g) 0).const_mul
   (a* Real.exp (r*C))).mono' ?_ ?_
 · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
   have:=hf.mono Set.Ioi_subset_Ici_self
   unfold mist; fun_prop
 · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
   rw [mist,Real.norm_of_nonneg (by positivity),mul_assoc, ← Real.exp_add]
   apply mul_le_mul_of_nonneg_left _ ha.le
   have b:t*f x≤ r*(C*(1+x)):=(le_abs_self (t*f x)).trans (by rw [abs_mul]; exact mul_le_mul ht (hC x hx.le) (abs_nonneg _) hr.le)
   exact Real.exp_le_exp.mpr (by linarith)
lemma mist_eventually (ha:0< a) (hf:Gauge f):
  ∀ᶠ D in atTop,MistOK a f D:=by
 obtain ⟨r,hr,h⟩:=mist_zone ha hf
 filter_upwards [eventually_gt_atTop 0,tendsto_inv_atTop_zero.eventually_lt_const hr]
  with D hD g using ⟨ha,hD,hf.1,h _ (by rw [abs_of_pos (by positivity)]; exact g.le)⟩
lemma shift_limit (ha:0< a) (hf:Gauge f):
   Tendsto (shift a f) atTop (𝓝 (expAvg a f)):=by
 obtain ⟨r,hr,h⟩:=mist_zone ha hf
 let s (t x:ℝ):=slope (mist a f x) 0 t
 have hz:=h 0 (by simpa using hr.le)
 have ii (t) (ht: |t| ≤ r):IntegrableOn (s t) (Set.Ioi (0:ℝ)):=by
   simp only [s,slope_def_field]
   exact ((h _ ht).sub hz).div_const _
 have b: ∀ᶠ D:ℝ in atTop,0< D⁻¹∧ |D⁻¹| ≤ r:=by
   filter_upwards [eventually_gt_atTop 0,tendsto_inv_atTop_zero.eventually_lt_const hr] with D hD g
   exact ⟨by positivity,by rw [abs_of_pos (by positivity)]; exact g.le⟩
 suffices Tendsto (fun D:ℝ=> ∫ x in Set.Ioi (0:ℝ),s D⁻¹ x) atTop (𝓝 (expAvg a f)) by
   apply this.congr'
   filter_upwards [b] with D g
   simp [s,slope_def_field,integral_mul_const,integral_sub (h _ g.2) hz,mist_zero ha,shift,mean]
   ring
 refine tendsto_integral_filter_of_dominated_convergence
   (fun x=> max |s (-r) x| |s r x|) (b.mono fun _ g=> (ii _ g.2).aestronglyMeasurable) ?_ ?_ ?_
 · filter_upwards [b] with D g
   refine .of_forall fun x=> ?_
   have m:=(convex_mist (f:=f) ha x).slope_mono (Set.mem_univ 0)
   exact abs_le_max_abs_abs
    (m ⟨trivial,neg_ne_zero.mpr hr.ne'⟩ ⟨trivial,g.1.ne'⟩ (abs_le.mp g.2).1)
    (m ⟨trivial,g.1.ne'⟩ ⟨trivial,hr.ne'⟩ (abs_le.mp g.2).2)
 · exact (ii _ (by simp [abs_of_pos hr])).abs.sup (ii _ (by simp [abs_of_pos hr])).abs
 · refine .of_forall fun x=> ?_
   have d:HasDerivAt (mist a f x) (a* Real.exp (-a*x)* f x) 0:=by
    simpa [-neg_mul,mul_assoc] using!
     ((((hasDerivAt_id' 0).mul_const (f x)).const_add (-a*x)).exp.const_mul a)
   exact d.tendsto_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
    b.mono fun _ g=> g.1.ne'⟩)
lemma stair_sum {t:ℝ} (ht:0< t) {n:ℕ} {g:ℝ→ ℝ}
  (hg:IntegrableOn g (Set.Ioi 0)) (nn: ∀ x,0≤ g x)
  (p:Fin n→ ℝ)
  (h: ∀ j x,j.val/ t< x→ x≤ (j.val+ 1)/t→ p j≤ g x):
  (∑ j,p j/ t)≤ ∫ x in Set.Ioi 0,g x:=by
 let s (j:Fin n):=Set.Ioc (j.val/t) ((j.val+1)/t)
 have sub (j):s j⊆ Set.Ioi 0:=fun _ hx=> lt_of_le_of_lt (by positivity) hx.1
 have dis {j k:Fin n} (h:j< k):Disjoint (s j) (s k):=
  Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right
   (by exact_mod_cast (show j.val+ 1≤ k.val from h)) ht.le)
 refine le_trans ?_ (setIntegral_mono_set (s:=⋃ i,s i) hg (.of_forall nn)
  (.of_forall (Set.iUnion_subset sub)))
 rw [integral_iUnion_fintype (fun _=> measurableSet_Ioc)
  (fun _ _ h=> (lt_or_gt_of_ne h).elim dis fun h=> (dis h).symm)
  (fun j=> hg.mono_set (sub j))]
 refine Finset.sum_le_sum fun j _=> le_trans ?_
  (setIntegral_mono_on (f:=fun _=> p j) (integrableOn_const (by simp))
   (hg.mono_set (sub j)) measurableSet_Ioc (fun x hx=> h _ x hx.1 hx.2))
 rw [setIntegral_const,Real.volume_real_Ioc,add_div,add_sub_cancel_left,
  max_eq_left (by positivity),smul_eq_mul,one_div,inv_mul_eq_div]
def raw (a D:ℝ) (f:ℝ→ ℝ) (x:ℝ):=
 -D*a*x+ f x
def pool (a D:ℝ) (f:ℝ→ ℝ) (r t d:ℝ):=
 ∑ j:Segment (r*t),Real.exp (raw a D f (j.val/t)/ d)
variable {ι:Type*} {l:Filter ι} {t d:ι→ ℝ} {r ε:ℝ}
lemma mist_sum (h:MistOK a f D) (hr:0≤ r) (hε:0< ε)
  (ht:Tendsto t l atTop) (hd:Tendsto d l (𝓝 D)):
  ∀ᶠ i in l,a* pool a D f r (t i) (d i)/ t i≤ Real.exp ε* mean a f D:=by
 obtain ⟨ha,hD,hf,hg⟩:=h
 have hs:Set.Icc (D/2) (D+1)∈ 𝓝 D:=
  Icc_mem_nhds (half_lt_self hD) (lt_add_one _)
 have cf:ContinuousOn (fun z:ℝ× ℝ=> raw a D f z.1/ z.2)
   (Set.Icc 0 (r+1)×ˢ Set.Icc (D/2) (D+1)):=by
  refine ContinuousOn.div ?_ continuousOn_snd
   (fun _ hx=> ((half_pos hD).trans_le hx.2.1).ne')
  exact ((continuousOn_const.mul continuousOn_fst).add
   (hf.comp continuousOn_fst (fun _ hx=> hx.1.1)))
 obtain ⟨δ,hδ,u⟩:=Metric.uniformContinuousOn_iff.mp
  ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous cf) ε hε
 filter_upwards [ht.eventually (eventually_ge_atTop 1),
  ((tendsto_const_nhds (x:=1)).div_atTop ht).eventually_lt_const hδ,hd.eventually hs,
  Metric.tendsto_nhds.mp hd δ hδ] with i ht hit hd hdi
 rw [mean, ← integral_const_mul,pool,Finset.mul_sum,Finset.sum_div]
 refine stair_sum (by positivity) (hg.const_mul _) (fun _=> by unfold mist; positivity) _ ?_
 intro j x lo hi
 rw [add_div] at hi
 have j0:0≤ j.val/ t i:=by positivity
 have j1:j.val/ t i≤ r:=(div_le_iff₀ (by positivity)).mpr (seg_le (by positivity) j)
 have x1:=hi.trans (add_le_add j1 ((one_div_le_one_div_of_le zero_lt_one ht).trans_eq (one_div_one)))
 have b:=u (j.val/t i,d i) ⟨⟨j0,lo.le.trans x1⟩,hd⟩
  (x,D) ⟨⟨j0.trans lo.le,x1⟩,mem_of_mem_nhds hs⟩
  (by rw [Prod.dist_eq]; exact max_lt (Real.dist_eq .. ▸ abs_lt.mpr (by dsimp; constructor<;> linarith)) hdi)
 dsimp at b
 rw [mist,mul_left_comm (Real.exp ε), ← Real.exp_add,
  show-a*x+ D⁻¹*f x= raw a D f x/ D by unfold raw; field_simp]
 exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
  (sub_le_iff_le_add.mp (le_trans (le_abs_self _) b.le))) ha.le
def span (a t:ℝ):=Real.log t- Real.log a
lemma mist_log (h:MistOK a f D) (hr:0≤ r) (hε:0< ε)
  (ht:Tendsto t l atTop) (hd:Tendsto d l (𝓝 D))
  (hw:Tendsto (fun i=> (d i- D)* Real.log (t i)) l (𝓝 0)):
  ∀ᶠ i in l,d i* Real.log (pool a D f r (t i) (d i))≤
   D* span a (t i)+ shift a f D+ ε:=by
 let s c:=Real.exp c* mean a f D- 1
 have hs:Continuous s:=by unfold s; fun_prop
 have le:D* s 0< shift a f D+ ε:=by simpa [s,shift]
 obtain ⟨c,hc,hc'⟩:=((show ∀ᶠ c in 𝓝[>] (0:ℝ),0< c from self_mem_nhdsWithin).and
  (((hs.tendsto 0).const_mul D).mono_left nhdsWithin_le_nhds |>.eventually_lt_const le)).exists
 have l:=(hd.mul_const (s c)).add (hw.sub ((hd.sub_const D).mul_const (Real.log a)))
 rw [sub_self,zero_mul,sub_zero,add_zero] at l
 filter_upwards [l.eventually_lt_const hc',mist_sum h hr hc ht hd,hd.eventually_const_lt h.2.1,
  ht.eventually (eventually_gt_atTop 0)] with i hi sum pos ht
 have ha:=h.1
 have hp:0< pool a D f r (t i) (d i):=by unfold pool; positivity
 have hb:=Real.log_le_sub_one_of_pos (div_pos (mul_pos ha hp) ht)
 rw [Real.log_div (by positivity) ht.ne',Real.log_mul ha.ne' hp.ne'] at hb
 unfold span
 dsimp [s] at hi
 linear_combination d i* hb+ d i* sum+ hi.le
lemma pool_zero (t d:ℝ) (hd' :0< d):
  d* Real.log (pool a D f 0 t d)= f 0:=by
 unfold pool Segment
 rw [zero_mul,Nat.floor_zero]
 simp [raw]
 field_simp
end Warm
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
namespace WdB109
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u} {B:Type v} {C:Type w}
private def mapH (s:Hy A) (f:A→ B):Hy B:=
 (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
private theorem mapH_rep {j:ShelfModel.Stage} {s:Hy A} {a:ShelfModel.Sample→ A}
  (h:Rep j s a) (f:A→ B):Rep j (mapH s f) (fun i=> f (a i)):=by
 apply rep_hy.mpr
 rw [mapH,Equiv.apply_symm_apply,rep_hy.mp h]
 rfl
private theorem mapH_comp (s:Hy A) (f:A→ B) (g:B→ C):
  mapH (mapH s f) g= mapH s (fun i=> g (f i)):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr h.symm
 exact payload_inj ((mapH_rep (mapH_rep hs f) g).trans (mapH_rep hs (fun i=> g (f i))).symm)
private theorem mapH_id (s:Hy A):mapH s id= s:=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr h.symm
 exact payload_inj ((mapH_rep hs id).trans hs.symm)
private theorem mapH_const (s:Hy A) (b:B):mapH s (fun _=> b)= std b:=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 exact payload_inj ((mapH_rep (rep_hy.mpr h.symm) (fun _=> b)).trans (rep_std j b).symm)
private theorem pairH_exists (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F): ∃ z:Hy (Sigma F),mapH z Sigma.fst= s∧
   ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→ Sigma F),
    Rep j z a∧ Rep j x (fun i=> (a i).2):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have h₀:Rep j s a:=rep_hy.mpr h.symm
 have h₁:Rep j I (fun i=> F (a i)):=e.symm ▸ mapH_rep h₀ F
 obtain ⟨r,y,hy⟩:=h₁.exists_rep x
 let p:ShelfModel.Sample→ Sigma F:=fun i=> ⟨a (r i),y i⟩
 exact ⟨germ r.stage p,payload_inj ((mapH_rep (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
  r.stage,p,rep_germ _ _,hy⟩
private def pairH (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F):Hy (Sigma F):=
 (pairH_exists s F x e).choose
private theorem mapH_pair (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F) (g:A→ C):
  mapH (pairH s F x e) (fun p=> g p.1)= mapH s g:=by
 rw [← mapH_comp _ Sigma.fst g]
 exact congrArg (fun q=> mapH q g) (pairH_exists s F x e).choose_spec.1
private def readH (s:Hy A) (F:A→ Type v) (f: ∀ a,F a)
  {I:Obj.{v}} (e:I= mapH s F):I:=by
 have h: ∃ x:I, ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→ A),
    Rep j s a∧ Rep j x (fun i=> f (a i)):=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a:=rep_hy.mpr h.symm
  have h₁:Rep j I (fun i=> F (a i)):=e.symm ▸ mapH_rep h₀ F
  obtain ⟨x,hx⟩:=h₁.exists_represented (fun i=> f (a i))
  exact ⟨x,j,a,h₀,hx⟩
 exact h.choose
private def zipH (x:Hy A) (y:Hy B):Hy (A× B):=
 (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
private theorem mapH_fst (x:Hy A) (y:Hy B) (f:A→ C):
  mapH (zipH x y) (fun p=> f p.1)= mapH x f:=by
 obtain ⟨j,a,b,h,k⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 unfold mapH zipH
 rw [Equiv.apply_symm_apply,← h,← k]
 rfl
private def valH (s:Hy A) (f:A→ GermKit.D.{v}) {I:Obj.{v}}
  (e:I= mapH s (fun i=> (f i).type)):I:=
 readH s (fun i=> (f i).type) (fun i=> (f i).val) e
private def tyH (s:Hy A) (F:A→ Type v):Obj.{v}:=mapH s F
theorem readH_rep {s:Hy A} (F:A→ Type v) (f: ∀ a,F a)
  {I:Obj.{v}} (e:I= mapH s F)
  {j:ShelfModel.Stage} {a:ShelfModel.Sample→ A} (h:Rep j s a):
  Rep j (readH s F f e) (fun i=> f (a i)):=by
 have d: ∃ k, ∃ b:ShelfModel.Sample→ A,Rep k s b∧
    Rep k (readH s F f e) (fun i=> f (b i)):=by
  have hex: ∃ x:I, ∃ k, ∃ b:ShelfModel.Sample→ A,Rep k s b∧
     Rep k x (fun i=> f (b i)):=by
    have hi:Rep j I (fun i=> F (a i)):=e.symm ▸ mapH_rep h F
    obtain ⟨x,hx⟩:=hi.exists_represented (fun i=> f (a i))
    exact ⟨x,j,a,h,hx⟩
  exact hex.choose_spec
 obtain ⟨k,b,hb,hf⟩:=d
 refine Eq.trans hf ?_
 change GermKit.G.map (fun z=> GermKit.D.mk (F z) (f z)) (GermKit.g k b)=
  GermKit.G.map (fun z=> GermKit.D.mk (F z) (f z)) (GermKit.g j a)
 rw [← rep_hy.mp hb, ← rep_hy.mp h]
open Filter ShelfModel
private theorem some_inj {q r:GermKit.G A}
  (h:GermKit.G.map some q= GermKit.G.map some r):q= r:=by
 obtain ⟨j,x,y,ex,ey⟩:=GermKit.pair_surj q r
 rw [← ex, ← ey] at h ⊢
 have ht:GermKit.g j (fun i=> some (x i))= GermKit.g j (fun i=> some (y i)):=h
 exact GermKit.geq.mpr ((GermKit.geq.mp ht).mono fun _ e=> Option.some.inj e)
theorem pairH_rep {s:Hy A} (F:A→ Type v) {I:Obj.{v}} {x:I}
  (e:I= mapH s F) {j:Stage} {a:Sample→ A}
  {b: ∀ i,F (a i)} (hs:Rep j s a) (hx:Rep j x b):
  Rep j (pairH s F x e) (fun i=> (⟨a i,b i⟩:Sigma F)):=by
 obtain ⟨he,k,c,hc,hx'⟩:=(pairH_exists s F x e).choose_spec
 have hs' :Rep k s (fun i=> (c i).1):=he ▸ mapH_rep hc Sigma.fst
 have hk:=Transfer.Prog.models_push A F I (mapH s some) x _ _
  (rep_hy.mp (mapH_rep hs' some)) hx'
 have hj:=Transfer.Prog.models_push A F I (mapH s some) x _ _
  (rep_hy.mp (mapH_rep hs some)) hx
 unfold Transfer.Prog.Models at hk hj
 refine rep_hy.mpr ((rep_hy.mp hc).trans ?_)
 exact some_inj (hk.symm.trans hj)
theorem sum_paths (s:Hy A) (F:A→ Type v) {I J:Obj.{v}}
   (hi:I= mapH s F) (hj:J= mapH s (fun p=> F p⊕ F p)) (x:J):
   (∃ y:I,x= readH (pairH s F y hi) (fun p=> F p.1⊕ F p.1)
    (fun p=> .inl p.2) (hj.trans (mapH_pair s F y hi (fun q=> F q⊕ F q)).symm))∨
   (∃ y:I,x= readH (pairH s F y hi) (fun p=> F p.1⊕ F p.1)
    (fun p=> .inr p.2) (hj.trans (mapH_pair s F y hi (fun q=> F q⊕ F q)).symm)):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy s
 have hI:Rep j I (fun i=> F (a i)):=hi.symm ▸ mapH_rep h F
 have hJ:Rep j J (fun i=> F (a i)⊕ F (a i)):=
   hj.symm ▸ mapH_rep h (fun p=> F p⊕ F p)
 obtain ⟨r,b,hb⟩:=hJ.exists_rep x
 let v: ∀ i:Sample,F (a (r i)):=fun i=> Sum.elim id id (b i)
 obtain ⟨y,hy⟩:=(hI.reidx r).exists_represented v
 have hp:=pairH_rep F hi (h.reidx r) hy
 have e:J= mapH (pairH s F y hi) (fun p=> F p.1⊕ F p.1):=
   hj.trans (mapH_pair s F y hi (fun p=> F p⊕ F p)).symm
 have hor: ∀ᶠ i in base r.stage,b i= Sum.inl (v i)∨ b i= Sum.inr (v i):=
   Filter.Eventually.of_forall fun i=> by
    dsimp only [v]
    cases b i
    · exact Or.inl rfl
    · exact Or.inr rfl
 rcases Ultrafilter.eventually_or.mp hor with l | r'
 · left
   exact ⟨y,(hb.eq_iff (readH_rep (fun p:Sigma F=> F p.1⊕ F p.1)
    (fun p=> .inl p.2) e hp)).mpr l⟩
 · right
   exact ⟨y,(hb.eq_iff (readH_rep (fun p:Sigma F=> F p.1⊕ F p.1)
    (fun p=> .inr p.2) e hp)).mpr r'⟩
theorem sum_count (s:Hy A) (F:A→ Type v) {I J:Obj.{v}}
   (hi:I= mapH s F) (hj:J= mapH s (fun p=> F p⊕ F p))
   (fin:HFinite I):HFinite J∧ hcard J= hcard I+ hcard I:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy s
 have hI:Rep j I (fun i=> F (a i)):=hi.symm ▸ mapH_rep h F
 have hJ:Rep j J (fun i=> F (a i)⊕ F (a i)):=
   hj.symm ▸ mapH_rep h (fun p=> F p⊕ F p)
 have t:=(rep_finite hI).mp fin.out
 constructor
 · refine ⟨(rep_finite hJ).mpr (t.mono ?_)⟩
   intro i hfin
   letI:Finite (F (a i)):=hfin
   infer_instance
 · apply ((rep_hcard hJ).eq_iff (pa (rep_hcard hI) (rep_hcard hI))).mpr
   refine t.mono ?_
   intro i hfin
   letI:Finite (F (a i)):=hfin
   exact Nat.card_sum
theorem legal_family (s:Hy A) (F:A→ Type v) (K:A→ Type w)
  (f: ∀ p,F p→ K p) {I:Obj.{v}} {J:Obj.{w}}
  (hi:I= mapH s F) (x0:I) (w:I→ J)
  (hw: ∀ {j:Stage} {a:Sample→ A} {x:I} {b: ∀ i,F (a i)},
   Rep j s a→ Rep j x b→ Rep j (w x) (fun i=> f (a i) (b i))):
  Legal w:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy s
 have hI:Rep j I (fun i=> F (a i)):=hi.symm ▸ mapH_rep h F
 obtain ⟨r,y,hy⟩:=hI.exists_rep x0
 have ej:J= mapH s K:=(hw (h.reidx r) hy).type.unique (mapH_rep (h.reidx r) K)
 have hJ:Rep j J (fun i=> K (a i)):=ej.symm ▸ mapH_rep h K
 have er:Arr I J= mapH s (fun p=> F p→ K p):=
  (rep_arr hI hJ).unique (mapH_rep h (fun p=> F p→ K p))
 apply IsInternal.legal
 refine ⟨readH s (fun p=> F p→ K p) f er, ?_⟩
 funext x
 obtain ⟨q,b,hb⟩:=hI.exists_rep x
 exact (hw (h.reidx q) hb).unique
  (rep_ieval (hI.reidx q) (hJ.reidx q)
   (readH_rep (fun p=> F p→ K p) f er (h.reidx q)) hb)
theorem legal_inl (s:Hy A) (F:A→ Type v) {I J:Obj.{v}}
  (hi:I= mapH s F) (hj:J= mapH s (fun p=> F p⊕ F p)) (x0:I):
  Legal (fun x:I=> readH (pairH s F x hi) (fun p=> F p.1⊕ F p.1)
   (fun p=> .inl p.2) (hj.trans (mapH_pair s F x hi (fun q=> F q⊕ F q)).symm)):=by
 refine legal_family s F (fun p=> F p⊕ F p) (fun _=> Sum.inl) (J:=J) hi x0 _ ?_
 intro j a x b hs hx
 exact readH_rep (fun p:Sigma F=> F p.1⊕ F p.1) (fun p=> .inl p.2)
  (hj.trans (mapH_pair s F x hi (fun q=> F q⊕ F q)).symm) (pairH_rep F hi hs hx)
end
end WdB109
open WdB109
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open Scenery
theorem sounding [Spectrum.WAPI]:Sounding:=by
 intro z laws E T I _ _ s w hw c x hx p A X h v
 let:=Fintype.ofFinite T
 let:=Fintype.ofFinite I
 obtain ⟨d,y,hy,vol,baffled⟩:=anechoic (I:=I) E s w
 obtain ⟨upper,lower⟩:=quayside h (baffled v)
 constructor
 · refine (compare_fee A X v hw hx hy).trans (add_le_add upper ?_)
   exact mul_le_mul_of_nonneg_left (by linarith [taper_nonneg s I]) z.scanTime_nonneg
 · have t:=mul_le_mul_of_nonneg_left vol z.scanTime_nonneg
   have nn:=mul_nonneg z.scanTime_nonneg (taper_nonneg s I)
   linarith only [lower,t,nn,compare_fee A (A.sea I) v hw hx hy,
    compare_fee A X v hw hy hx]
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
set_option synthInstance.maxSize 2048 in
def booth:m.C.Obj:=
 ((z.hall m).num.image (z.pick 0)).obj
set_option synthInstance.maxSize 2048 in
instance:(z.booth m).Whole where
 den:=rfl
 le U:=by
  change U≤ (z.hall m).num.image (z.pick 0)
  intro s x hx
  refine Zone.mem_image.mpr ⟨_,Whole.le (z.hall m) _ (Zone.act_mem_image (z.poke 0) hx), ?_⟩
  refine (m.C.act_comp (z.pick 0) (z.poke 0) x).symm.trans ?_
  rw [pick_poke]
  exact m.C.act_id x
set_option synthInstance.maxSize 2048 in
theorem ht_booth:m.ht (z.booth m).num= 0:=
 le_antisymm ((m.ht_isWeight.image_le ..).trans_eq (z.ht_hall m)) (m.ht_isWeight.nonneg _)
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
universe u v
variable {j b:ShelfModel.Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm:= @models_empty j
private abbrev ze:=Prog.empty
private abbrev zv {D:Unit→Type v} {w:Sample→D ()}:= @models_push j Unit D I ze x (fun _=>()) w models_empty
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
set_option maxHeartbeats 600000 in
private theorem pick_rep109 {j:ShelfModel.Stage} {a:ShelfModel.Sample→ Production}
  (h:Rep j z.p a) {x:z.Pad} {y: ∀ i,(a i).Pad} (e:Rep j x y):
  Rep j (z.pick x) (fun i=> (a i).toScenery.pick (a i).shard (y i)):=by
 have b:=models_push Unit (fun _=>Production) (fixed Production) Prog.empty z.p
  (fun _=>()) _ models_empty h
 exact rep_read (Σ t:(Σ _:Unit,Production),t.2.Pad) (fun q=>(q.1.2.Stereo q.1.2.shard).Hom (q.1.2.Raw q.1.2.shard))
  (fun q=>q.1.2.toScenery.pick q.1.2.shard q.2) _ (z.input.Map z.padWire z.rawWire) _ _
  (models_push (Σ _:Unit,Production) (fun t=>t.2.Pad) z.Pad _ x _ _ b e)
private theorem ext109 {k:Gems.Grid} {X Y:Shape k} {f g:X.Hom Y}
 (h: ∀ x,f x= g x):f= g:=LinearMap.ext h
private def rev109 {k:Gems.Grid} {X Y:Shape k} (e:X.Iso Y):Y.Hom X:=
 e.symm.toLinearMap
private def fwd109 {k:Gems.Grid} {X Y:Shape k} (e:X.Iso Y):X.Hom Y:=
 e.toLinearMap
set_option maxHeartbeats 900000 in
private theorem inverse109 {K:FQ.Input} {j:ShelfModel.Stage} {b:Sample→ FQ.Frame}
  (h:Rep j K.f b) {A B:K.Reg}
  {a c: ∀ i,Shape (b i).toPalette.g} (ha:Rep j A.val a) (hc:Rep j B.val c)
  {f:K.Map A B} {g:K.Map B A} (ev: ∀ i,(a i).Iso (c i))
  (hf:Rep j f (fun i=> fwd109 (ev i))) (hg:Rep j g (fun i=> rev109 (ev i))):
  K.knobs.compCore g f= K.knobs.idCore A:=by
 have r:Rep j (K.knobs.compCore g f)
    (fun i=> (rev109 (ev i)).comp (fwd109 (ev i))):=
  zr (zp (zp (zp (zp (zp (zv h) ha) hc) ha) hg) hf)
 have t:Rep j (K.knobs.idCore A) (fun i=> (LinearMap.id:(a i).Hom (a i))):=
  zr (zp (zv h) ha)
 apply (r.eq_iff t).mpr
 refine Filter.Eventually.of_forall fun i=> ?_
 exact LinearMap.ext fun x=> (ev i).symm_apply_apply x
private def flip109 {k:Gems.Grid} {X Y:Shape k} (e:X.Iso Y):Y.Iso X:=
 e.symm
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
theorem inverse_exists:
   ∃ g,(Knobs.tuple z.pick).comp g= Knobs.id _∧
    g.comp (Knobs.tuple z.pick)= Knobs.id _:=by
 classical
 obtain ⟨j,a,h⟩:=exists_rep_hy z.p
 have hf:Rep j z.input.f (fun i=> (a i).frame):=mapH_rep h Production.frame
 have hi:Rep j z.Pad (fun i=> (a i).Pad):=mapH_rep h (fun P=> P.Pad)
 have ha:Rep j z.padWire.val (fun i=> (a i).Stereo (a i).shard):=by
   exact rep_read (Σ _:Unit,Production) (fun t=>Shape (t.2.stage.g t.2.shard))
    (fun t=>t.2.Stereo t.2.shard) _ z.input.shapes _ _
    (models_push Unit (fun _=>Production) (fixed Production) Prog.empty z.p (fun _=>()) _ models_empty h)
 have hb:Rep j z.rawWire.val (fun i=> (a i).Raw (a i).shard):=by
   exact rep_read (Σ _:Unit,Production) (fun t=>Shape (t.2.stage.g t.2.shard))
    (fun t=>t.2.Raw t.2.shard) _ z.input.shapes _ _
    (models_push Unit (fun _=>Production) (fixed Production) Prog.empty z.p (fun _=>()) _ models_empty h)
 have hc:=opack_rep z.Pad z.input.shapes (fun _=> z.rawWire.val) _ _
   (fun i _=> (a i).Raw (a i).shard) hi hb.type (fun _ r _ _=> hb.reidx r)
 have hd:=opack_rep z.Pad (fixed GermKit.D) (fun x=> ibox (z.pick x)) _ _
   (fun i x=> ⟨_,(a i).toScenery.pick (a i).shard x⟩) hi (rep_std _ GermKit.D)
   (fun x r y hy=> by
    have t:=pick_rep109 z (h.reidx r) hy
    exact zr (zp (zv t.type) t))
 let W:=fun _:z.Pad=> z.rawWire
 have hw:Legal W:=legal_fun fun J _ _=> legal_auto z.rawWire J
 have hp:Rep j (z.input.many W).val
    (fun i=> Shape.pi (fun _:(a i).Pad=> (a i).Raw (a i).shard)):=by
   rw [z.input.many_base W hw]
   refine Eq.trans (rep_read _ _ _ _ _ _ _ (zp (zp (zv hf) hi) hc))
    (GermKit.pay_eq.mpr (Filter.Eventually.of_forall ?_))
   intro i
   exact dif_pos (inferInstance:Finite (a i).Pad)
 have hm:Rep j (z.input.Map (z.input.many W) z.padWire)
    (fun i=> (Shape.pi (fun _:(a i).Pad=> (a i).Raw (a i).shard)).Hom
     ((a i).Stereo (a i).shard)):=
   rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push Unit (fun _=> FQ.Frame) _ Prog.empty
     z.input.f _ _ models_empty hf) hp) ha)
 let ev:=fun i=> (a i).toScenery.pack (a i).shard
 obtain ⟨g,hg⟩:=hm.exists_represented (fun i=> rev109 (ev i))
 have ht:Rep j (z.input.tuple (w:=W) (a:=z.padWire) z.pick)
    (fun i=> fwd109 (ev i)):=by
   refine Eq.trans (rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp (zp (zv hf) ha) hp) hi) hc) hd))
    (GermKit.pay_eq.mpr (Filter.Eventually.of_forall ?_))
   intro i
   refine (FQ.Input.want_self _ _).trans ?_
   refine ext109 (X:=(a i).Stereo (a i).shard)
    (Y:=Shape.pi (fun _:(a i).Pad=> (a i).Raw (a i).shard)) ?_
   intro x
   funext u
   exact congrArg (fun g:((a i).Stereo (a i).shard).Hom ((a i).Raw (a i).shard)=> g x)
    (FQ.Input.want_self _ ((a i).toScenery.pick (a i).shard u))
 refine ⟨g, ?_, ?_⟩
 · exact inverse109 (K:=z.input) (A:=z.input.many W) (B:=z.padWire)
    hf hp ha (f:=g) (g:=z.input.tuple (w:=W) z.pick) (fun i=> flip109 (ev i)) hg ht
 · exact inverse109 (K:=z.input) (A:=z.padWire) (B:=z.input.many W)
    hf ha hp (f:=z.input.tuple (w:=W) z.pick) (g:=g) ev ht hg
end
set_option synthInstance.maxSize 2048 in
abbrev solo (j:z.Pad):(HX.Hom (z.hall m) (z.booth m)):=(z.hall m).byMap _ (z.pick j)
set_option synthInstance.maxSize 2048 in
abbrev returnTo (j:z.Pad):(HX.Hom (z.booth m) (z.hall m)):=(z.booth m).byMap _ (z.poke j)
set_option synthInstance.maxSize 2048 in
@[simp] theorem solo_return (j) {s} (x:(z.booth m).El s):
  z.solo m j (z.returnTo m j x)= x:=by
 unfold solo returnTo
 rw [← Hom.comp_apply]
 erw [← byMap_comp (z.booth m) (z.hall m) (z.booth m) (z.poke j) (z.pick j),pick_poke,byMap_id]
 exact Hom.id_apply x
set_option synthInstance.maxSize 2048 in
private theorem booth_pick_legal:Legal z.pick:=by
 refine legal_fun fun J _ h=>?_
 apply NSA.Transfer.Prog.plot_read
 exact NSA.Transfer.Prog.plot_push _ _ (legal_auto _ J) h
set_option synthInstance.maxSize 2048 in
private theorem booth_poke_legal:Legal z.poke:=by
 refine legal_fun fun J _ h=>?_
 apply NSA.Transfer.Prog.plot_read
 exact NSA.Transfer.Prog.plot_push _ _ (legal_auto _ J) h
set_option synthInstance.maxSize 2048 in
theorem legal_solo:Legal (z.solo m):=
 legal_fun fun J t ht=>
  Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J)
   (legal_auto (z.hall m) J)) (legal_auto (z.booth m) J)) ((booth_pick_legal z).map ht))
    (plot_proof fun j=> (z.hall m).descends (z.booth m) (z.pick (t j)))
set_option synthInstance.maxSize 2048 in
theorem legal_returnTo:Legal (z.returnTo m):=
 legal_fun fun J t ht=>
  Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J)
   (legal_auto (z.booth m) J)) (legal_auto (z.hall m) J)) ((booth_poke_legal z).map ht))
    (plot_proof fun j=> (z.booth m).descends (z.hall m) (z.poke (t j)))
private theorem whole_bijective109 {G:Scale} {k:HX.Sig G} {C:HX G k}
   (X Y:C.Obj) [X.Whole] [Y.Whole] (f:k.Arr X.wire Y.wire) (g:k.Arr Y.wire X.wire)
   (fg:f.comp g= Knobs.id _) (gf:g.comp f= Knobs.id _):
   (X.byMap Y f).Bijective:=by
 refine Hom.bijective_of_inverse (Y.byMap X g) ?_ ?_
 · intro x
   rw [← Hom.comp_apply, ← byMap_comp X Y X f g,gf,byMap_id]
   exact Hom.id_apply x
 · intro y
   rw [← Hom.comp_apply, ← byMap_comp Y X Y g f,fg,byMap_id]
   exact Hom.id_apply y
set_option maxHeartbeats 500000 in
private theorem family109 {G:Scale} {k:HX.Sig G} {C:HX G k}
  (X Y:C.Obj) [X.Whole] [Y.Whole] {I:NSA.Obj.{0}} [G.Small I]
  (f:I→ k.Arr X.wire Y.wire) (hf:Legal f)
  (hinv: ∃ g,(Knobs.tuple f).comp g= Knobs.id _∧
   g.comp (Knobs.tuple f)= Knobs.id _):
  (Hom.pi (fun i=> X.byMap Y (f i))).Bijective:=by
 obtain ⟨g,hg,gh⟩:=hinv
 have e:X.byMap (HX.Obj.pi (fun _:I=> Y)) (Knobs.tuple f)=
   Hom.pi (fun i=> X.byMap Y (f i)):=
  Descends.hom_tuple (A:=fun _:I=> Y) (f:=f)
   (fun i=> X.descends Y (f i)) (legal_fun fun J _ _=> legal_auto Y J) hf
 rw [← e]
 exact whole_bijective109 X _ _ g hg gh
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
theorem solos_bijective:(Hom.pi (z.solo m)).Bijective:=
 family109 (z.hall m) (z.booth m) (I:=z.Pad) z.pick (booth_pick_legal z) z.inverse_exists
set_option synthInstance.maxSize 2048 in
theorem dims_booth:z.G.res z.pad* (z.booth m).dim= (z.hall m).dim:=by
 rw [(z.solos_bijective m).dim_eq,HX.Obj.dim_pi (fun _:z.Pad=> z.booth m) (legal_fun fun J _ _=> legal_auto (z.booth m) J),Scale.sum_const,card_pad]
private theorem dimFactors9 {G:Scale} {x y:Hy ℝ} (p:1≤ x) (q:1≤ y)
  (m:G.Mod (x* y)):(0< G.res x)∧ G.Mod x∧ G.Mod y:=by
 have mx:=m.of_between (zero_le_one.trans p) (le_mul_of_one_le_right (zero_le_one.trans p) q)
 have my:=m.of_between (zero_le_one.trans q) (le_mul_of_one_le_left (zero_le_one.trans q) p)
 have u:=(Scale.res_le_iff G.mod_one mx).mpr (AlmostLE.of_le p)
 rw [Scale.res_one] at u
 exact ⟨zero_lt_one.trans_le u,mx,my⟩
private theorem boothFactors9:0< z.G.res z.pad∧ z.G.Mod z.pad∧ z.G.Mod z.width:=by
 apply dimFactors9 z.dimensions.1 z.dimensions.2.1
 rw [← volume_eq]
 exact z.dimensions.2.2.2
set_option synthInstance.maxSize 2048 in
theorem pad_pos_res:0< z.G.res z.pad:=(boothFactors9 z).1
set_option synthInstance.maxSize 2048 in
theorem dim_booth:(z.booth m).dim= z.G.res z.width:=by
 apply mul_left_cancel₀ z.pad_pos_res.ne'
 have a:=(boothFactors9 z).2
 rw [dims_booth,dim_hall,volume_eq,Scale.res_mul a.1 a.2]
set_option synthInstance.maxSize 2048 in
theorem solo_epi (j):(z.solo m j).Surjective:=fun _ _=> ⟨_,z.solo_return m j _⟩
set_option synthInstance.maxSize 2048 in
theorem return_mono (j):(z.returnTo m j).Injective:=by
 intro s x y h
 have:=congrArg (fun x=> z.solo m j x) h
 simpa using this
end OAI.NumberTheory.EllipticRank.Casting.Performance
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
variable [Spectrum.WAPI]
structure Theater.House (t:Theater) where
 estate:Estate t.kit
 spirit {D Z:ℝ} (h:0< D) (k:0< Z):
  Apex.Spirit (t.spaceAt h k)
theorem Theater.House.atSpace {t:Theater} (h:t.House) (r:Shard):
  Apex.Spirit (t.space r):=
 h.spirit _ _
def Audience:Prop:= ∀ (t:Script),t.toTheater.House→ Booking t
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
namespace Cab
open ScaleSeq St Filter SQ Eng Collision
variable {F:Cab z} {G:Gear z.rankR} {K:ℝ}
variable {I E:Type} (L:Layout I E) {ε:(fixed Real)}
section
variable (d:Recipe) (q:Strip)
set_option synthInstance.maxSize 2048 in
structure Bank (F:Cab z) (G:Gear z.rankR) (K:ℝ) (R:((z.main.X (q.slot ε))).Flag):Prop where
 invite:Invite d q F none R
 wins (B:((z.main.X (q.slot ε))).Flag) (tap:Tap d q none R B):
  Capped ((z.main.G.ofReal) q.buy* F.score d q G ε none R B)
   (G.charge* d.rush none+ K* (q.blemish+ q.buy* q.loss d)- d.edge G* q.mass)
set_option synthInstance.maxSize 2048 in
lemma Clutch.bank_of (c:F.Clutch G ε K)
  (R:((z.main.X (q.slot ε))).Flag) (i:Invite d q F none R)
  (gain:let X:=F.starting d q G ε none
   ∀ A:((z.main.X (q.slot ε))).Flag,A.Nudged R (ε* std (d.radius q none)/3)→
    Capped ((z.main.G.ofReal) q.buy* tally G ε X X R A)
     (G.charge* d.rush none+ d.pulse none* (K* q.blemish))):
  Bank d q F G K R:=by
 refine ⟨i,fun B t=> ?_⟩
 obtain ⟨A,n,g⟩:=c.tow d q R B i.1 i.2 t
 let X:=F.starting d q G ε none
 have e:F.score d q G ε none R B= tally G ε X X R A+ F.score d q G ε none A B:=by
  unfold score tally X
  rw [← add_div,sub_add_sub_cancel]
 rw [e,mul_add]
 apply ((gain A n).add (g.scale q.buy_pos.le)).mono
 rw [Recipe.pulse,← q.hor_buy]
 have z₀:0≤ K* q.blemish:=mul_nonneg ((by norm_num:(0:ℝ)≤ 3200).trans c.big)
  q.blemish_pos.le
 have z₁:=mul_le_mul_of_nonneg_right c.fuel_bound
  (mul_pos q.buy_pos (q.loss_pos d)).le
 linear_combination 3/4*z₀+ z₁
end
set_option synthInstance.maxSize 2048 in
theorem Clutch.bank [Soundness] [Engine] [Fintype I]
  (leg:L.Legal (airspace z)) (c:F.Clutch G ε K) (i:I× Bool):
  ∃ R,Bank (ε:=ε) L.d (L.slot i) F G K R:=by
 obtain ⟨_,_,R,a⟩:=(c.prize L (L.slot i) none leg).exists
 have mv:(QS 30000).Mod (QS 30000).v:=Scale.le_def.mp le_rfl
 have mt:(QS 30000).Mod 10:=by simpa only [std_ofNat] using (QS 30000).mod_std 10
 refine ⟨R i,c.bank_of L.d (L.slot i) _ ⟨(a.box i).fits (mt.mul mv),a.near i⟩ ?_⟩
 intro X A n
 apply (L.single_covers c.pace G i X (R i) A).capped
 exact ((Capped.refl _).add (L.dot_cap z c.pace K c.fee none i)).down (a.single i A n)
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
namespace Cab
open ScaleSeq St Filter SQ Eng Collision
variable {F:Cab z} {G:Gear z.rankR} {K:ℝ}
variable {I E:Type} (L:Layout I E) {ε:(fixed Real)}
variable [Fintype I] [Fintype E] {ξ:(fixed Real)} (M:Compass F ξ ε)
 (j:L.d.Run) (χ:Window.Color)
set_option synthInstance.maxSize 2048 in
def TourStop:=
 Dividend M L j χ∧
 ∃ r:((L.board z j ε)).Routes z.torque E,
  (∀ i,TestPrime z.E (r.edge i).p)∧
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (std (L.d.load j^ 2* L.reward M.tracks χ)) (
   (r.reward (L.center F j ε) (L.ideals F j ε χ)).val/ ε^ 2)
set_option synthInstance.maxSize 2048 in
structure Tour (G:Gear z.rankR) (K:ℝ) (R:((L.board z j ε)).Flags):Prop where
 invite (i):Invite L.d (L.slot i) F j (R i)
 wins (T:((L.board z j ε)).Flags) (tap: ∀ i,Tap L.d (L.slot i) j (R i) (T i))
   (near: ∀ i,OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (((T i).nd (target L.d (L.slot i) F χ ε j)).val) (ε)):
  Capped ((z.main.G.ofReal) (L.d.tag j)*
   ∑ i,(z.main.G.ofReal) (L.slot i).buy* F.score L.d (L.slot i) G ε j (R i) (T i))
   (G.charge* L.d.rush j+ L.d.pulse j* (K* L.blemish)+
    L.d.load j^ 2* (L.cover+ K* L.error z.E.θ- L.reward M.tracks χ))
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
private lemma debit {x y:(fixed Real)} {s t} (h:Capped (x+y) s) (g:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (std t) (y)):
  Capped x (s-t):=by
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (_) (std s) at h
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (_) (std (_- _))
 rw [std_sub]
 exact almost_shift (a:=x+y) (b:=std s) (c:=std t) (d:=y) h g (by ring)
set_option synthInstance.maxSize 2048 in
theorem Clutch.tour [Soundness] [Engine] [Tight] [Setup.Resonance]
  (leg:L.Legal (airspace z)) (c:F.Clutch G ε K) (d:TourStop L M j χ):
  ∃ R,Tour L M j χ G K R:=by
 obtain ⟨D,r,route,get⟩:=d
 let q:Strip:=⟨0,1/10,1,1,2000,1,by norm_num,le_rfl,zero_lt_one,zero_lt_one,
  by norm_num,Or.inl rfl⟩
 let m:=F.seal L.d q j c.pace.eps
 obtain ⟨ideal,echo⟩:=D.resonance leg (F.dawn_ret (ns_std (G.east 0)))
  ((std_strictMono (zero_lt_one.trans_le G.hm)).le) (grow_std G.m) c.hoard.sectionFloor
 obtain ⟨_,ec,v,R,a⟩:=(echo.and (c.prize L q j leg)).exists
 let X:=m.localFlags (F.lamps (G.east 0) ((L.board z j ε)))
 let S:=m.localFlags (L.ideals F j ε χ)
 have stamp (i):m.atSlot (((L.board z j ε)).s i)= F.mark L.d (L.slot i) (j.val+1) ε _:=by
  unfold m
  rw [main_seal _ _ _ _ _ (L.slot i)]
 have start (i):F.starting L.d (L.slot i) G ε j= X i:=by
  unfold X Marker.localFlags; rw [stamp]; rfl
 have rest (i):F.resting L.d (L.slot i) ε j= m.localFlags (L.center F j ε) i:=by
  unfold Marker.localFlags; rw [stamp]; rfl
 have endpt (i):S i= target L.d (L.slot i) F χ ε j:=by
  unfold S Marker.localFlags; rw [stamp]; rfl
 have mv:(QS 30000).Mod (QS 30000).v:=Scale.le_def.mp le_rfl
 have mt:(QS 30000).Mod 10:=by simpa only [std_ofNat] using (QS 30000).mod_std 10
 refine ⟨R,fun i=> ⟨(a.box i).fits (mt.mul mv),by rw [rest]; exact a.near i⟩,
  fun T t n=> ?_⟩
 have prize:=a.pay r _ S (ideal.mark m v) (ec.mark m v) T
  (fun i=> (t i).eased c.pace) (fun i=> by rw [endpt]; exact n i)
 rw [reward_seal r route] at prize
 simp only [score,ending,start]
 apply (L.play_covers c.pace G j X R T).capped
 have bill:=((Capped.refl (G.charge* L.d.rush j)).add
  (L.echo_bill z c.pace K c.big j)).add (L.dot_bill z c.pace K c.fee j)
 exact (debit (bill.down prize) get).mono (by apply le_of_eq; ring)
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A} {s t:Stamp} {k:ℕ}
set_option synthInstance.maxSize 2048 in
lemma LensMatch.len (h:A.LensMatch s t k) (c:A.Chip):
   c.P.len ((c.room s).lock (c.room t)) ((c.room s).lat⊓ (c.room t).lat)=
    c.P.len ((WPrism.move (c.P.pp^(s.m n)) ((c.room t).lat))) (c.room t).lat:=by
 by_cases l:c.Lit t
 · unfold WPrism.len
   rw [Cabin.lock_vol (h.lt l),(h.on l).2.1]
 · obtain ⟨x,y⟩:=h.off l
   have b:(c.room t).lat= (c.room t).ghost:=by
    rw [Cabin.lat_off y,(c.room t).ghost_off y]
   rw [Cabin.lock_off x y,b,Cabin.ghost_shift,c.P.len_zero le_top,c.P.len_zero le_rfl]
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {z} {s t:Slot} {k:(fixed Nat)}
private theorem dockScale109 (z:Params):z.d≤ z.G:=by
 apply le_trans _ z.rG.le
 exact le_of_not_ge fun h=> z.gaps_d.2 (z.on_r.2.mono h)
private theorem dockNu109 (z:Params) {s:Slot} (l:z.Live s):z.G.Mod s.nu:=by
 apply Scale.Mod.mono _ (dockScale109 z)
 apply Scale.Mod.of_between _ s.nu_pos.le s.nu_bounds.2
 rw [div_eq_mul_inv]
 exact l.mu.2.mul l.mod.2.1
open ShelfModel Transfer Transfer.Prog Filter
private theorem seed109.{u} {A:Type u} {j:Stage} {x:Hy A} {a:Sample→ A}
 (h:Rep j x a):Models j (push Unit (fun _=> A) (fixed A) Prog.empty x)
  (fun i=> ⟨(),a i⟩):=models_push _ _ _ _ _ _ _ models_empty h
private theorem zip109.{u,v} {A:Type u} {B:Type v} {j:Stage}
  {x:Hy A} {y:Hy B} {a:Sample→ A} {b:Sample→ B}
  (h:Rep j x a) (g:Rep j y b):Rep j (zipH x y) (fun i=> (a i,b i)):=
 Lift.rep_map₂ Prod.mk h g
private theorem test109 {j:Stage} {x:Hy Prop} {a:Sample→ Prop}
  (h:Rep j x a):Tr j (Truth x) a:=
 tr_readProp (Sigma (fun _:Unit=> Prop)) (fun r=> r.2) _ _ (seed109 h)
set_option synthInstance.maxSize 2048 in
private theorem at109 {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
  {A:Atlas k₀ p n b} {s t:Stamp} {k:ℕ} (h:A.LensMatch s t k)
  (I:Type) [Finite I] (c:A.Chip):
  Atlas.len (A.joint (I:=I) s t)
    (Atlas.landInf (A.berth s ⟨0,0⟩) (A.berth t ⟨0,0⟩)) c=
  Atlas.len (Atlas.Rod.send (Atlas.Wind.pen (I:=I) (A.ballast (s.m n)))
    (A.berth t ⟨0,0⟩)) (A.berth t ⟨0,0⟩) c:=by
 simp only [Atlas.len,Atlas.inf_apply,Atlas.send_apply,Atlas.wind_apply,Atlas.ballast,
  WPrism.lanes_inf,Atlas.berth,Cabin.berth_zero,Atlas.joint,Cabin.rack,ite_true]
 erw [WPrism.lanes_shift (ι:=I) (c.room t).lat (c.P.pp^ ((s.m n:ℕ):ℤ))]
 rw [WPrism.len_lanes,WPrism.len_lanes,zpow_natCast]
 exact congrArg (fun x:ℝ=> (Nat.card I:ℝ)* x) (h.len c)
private theorem read109.{u,v} {A:Type u} {j:Stage} {s:Hy A} {a:Sample→ A}
  (h:Rep j s a) (F:A→ Type v) (f: ∀ x,F x) {I:NSA.Obj.{v}}
  (e:Rep j I (fun i=> F (a i))):
  Rep j (readH s F f (e.unique (mapH_rep h F))) (fun i=> f (a i)):=
 readH_rep _ _ _ h
private abbrev ctx109 (z:Params) (p:HPrime):=
 push _ (fun q=> ∀ p:Nat.Primes,Atlas q.1.1.1.2 p q.1.2 q.2) _ (
  push _ (fun _=> ℝ) _ (push _ (fun _=> ℕ) _ (push _ (fun _=> Nat.Primes) _
   (push Unit (fun _=> StationField) _ Prog.empty z.k) p) z.n) z.bar) z.maps
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
private theorem lift109 {j:Stage} {K:Sample→ StationField} {P:Sample→ Nat.Primes}
  {N:Sample→ ℕ} {B:Sample→ ℝ}
  {M: ∀ i, ∀ q:Nat.Primes,Atlas (K i) q (N i) (B i)}
  {L:Sample→ Type} {S T:Sample→ Stamp} {D:Sample→ ℕ}
  (hk:Rep j z.k K) (hp:Rep j p P) (hn:Rep j z.n N) (hb:Rep j z.bar B)
  (hm:Rep j z.maps M) (hl:Rep j z.L L) (hs:Rep j s S) (ht:Rep j t T)
  (hd:Rep j k D) (h:z.LensMatch s t p k) (c:z.Cell p):
  z.density (z.joint (p:=p) s t) (z.freejoint s t) c=
  z.density (Params.Wind.blow (z.ballast (s.m z.n)) (z.plain (p:=p) t)) (z.plain t) c:=by
 unfold density
 apply congrArg (fun a=> a/ c.freq/ z.area)
 let A:=fun i=> M i (P i)
 have q:Models j (ctx109 z p) (fun i=> ⟨⟨⟨⟨⟨(),K i⟩,P i⟩,N i⟩,B i⟩,M i⟩):=
  models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (seed109 hk) hp) hn) hb) hm
 have hmatch:Tr j (z.LensMatch s t p k) (fun i=>(A i).LensMatch (S i) (T i) (D i)):=
  tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ q hs) ht) hd)
 have hf:=hmatch.mp h
 have ql:=models_push _ (fun _=>Type) _ _ z.L _ _ q hl
 have hi:Rep j (z.joint (p:=p) s t) (fun i=>(A i).joint (I:=L i) (S i) (T i)):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ ql hs) ht)
 have plainR {a:Slot} {U:Sample→Stamp} (r:Rep j a U):
    Rep j (z.plain (p:=p) a) (fun i=>(A i).berth (I:=L i) (U i) ⟨0,0⟩):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ ql r) (rep_std j (⟨0,0⟩:Gauge)))
 have hr:=plainR ht
 have hv:Rep j (z.freejoint (p:=p) s t) (fun i=> Atlas.landInf
    ((A i).berth (I:=L i) (S i) ⟨0,0⟩) ((A i).berth (T i) ⟨0,0⟩)):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ ql (plainR hs)) hr)
 have hg:Rep j (z.ballast (p:=p) (s.m z.n)) (fun i=> (A i).ballast ((S i).m (N i))):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ q (phnat (α:=ℤ) (Lift.rep_map₂ Stamp.m hs hn)))
 have he:Rep j (Params.Wind.pen (z.ballast (p:=p) (s.m z.n)))
    (fun i=> Atlas.Wind.pen (I:=L i) ((A i).ballast ((S i).m (N i)))):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ ql hg)
 have ho:Rep j (Params.Wind.blow (z.ballast (s.m z.n)) (z.plain (p:=p) t))
    (fun i=> Atlas.Rod.send (Atlas.Wind.pen (I:=L i) ((A i).ballast ((S i).m (N i))))
     ((A i).berth (T i) ⟨0,0⟩)):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ ql hl) he) hr)
 have hc:Rep j (z.chip p) (fun i=> (A i).Chip):=rep_readType _ _ _ _ q
 obtain ⟨r,C,e⟩:=hc.exists_rep c
 have liftE {p:Sample→ Prop} (h: ∀ᶠ i in NSA.base j,p i): ∀ᶠ i in NSA.base r.stage,p (r i):=
  (eventually_congr (r.eqv.mono fun _ h=> iff_of_eq (congrArg p h))).mpr h
 have cell {X Y:z.soil p} {U V: ∀ i,(A i).Land (L i)}
    (x:Rep j X U) (y:Rep j Y V):=
  models_push _ (fun ρ=> Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) _ _ c _ _
    (models_push _ (fun ρ=> Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) _ _ Y _ _
     (models_push _ (fun ρ=> Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ X _ _ (ql.reidx r)
      (x.reidx r)) (y.reidx r)) e
 have measured {X Y:z.soil p} {U V: ∀ i,(A i).Land (L i)}
    (x:Rep j X U) (y:Rep j Y V):=
  rep_read _ (fun _=> ℝ) (fun ρ=> Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℝ)
    (Transfer.Prog.fits _ _ _ _ _ _ (cell x y) (rep_std _ ℝ)) _ (cell x y)
 refine ((measured hi hv).eq_iff (measured ho hr)).mpr ?_
 filter_upwards [liftE hf,liftE ((rep_finite hl).mp z.finite.out)] with i h1 h2
 letI:=h2
 exact at109 h1 (L (r i)) (C i)
namespace Pairing
variable (h:z.Pairing s t p k)
include h
set_option synthInstance.maxSize 2048 in
lemma vol_joint_exact:
  z.vol (z.joint (p:=p) s t) (z.freejoint s t)=
   z.vol ((Params.Wind.blow (z.ballast (s.m z.n)) (z.plain (p:=p) t))) (z.plain t):=by
 unfold vol
 apply congrArg
 funext c
 obtain ⟨j,K,P,hK,hP⟩:=pair_rep_hy z.k p
 obtain ⟨r,N,hN⟩:=(rep_std j ℕ).exists_rep z.n
 obtain ⟨u,B,hB⟩:=(rep_std r.stage ℝ).exists_rep z.bar
 obtain ⟨v,L,hL⟩:=(rep_std u.stage Type).exists_rep z.L
 obtain ⟨w,S,hS⟩:=(rep_std v.stage Stamp).exists_rep s
 obtain ⟨x,T,hT⟩:=(rep_std w.stage Stamp).exists_rep t
 obtain ⟨y,D,hD⟩:=(rep_std x.stage ℕ).exists_rep k
 let e:=u.comp (v.comp (w.comp (x.comp y)))
 let a:=r.comp e
 let b:=v.comp (w.comp (x.comp y))
 have ak:Rep y.stage z.k (fun i=> K (a i)):=hK.reidx a
 have ap:Rep y.stage p (fun i=> P (a i)):=hP.reidx a
 have an:Rep y.stage z.n (fun i=> N (e i)):=hN.reidx e
 have ab:Rep y.stage z.bar (fun i=> B (b i)):=hB.reidx b
 have hM:Rep y.stage z.atlases
   (fun i=> ∀ p:Nat.Primes,Atlas (K (a i)) p (N (e i)) (B (b i))):=
  rep_readType _ _ _ _ (models_push _ (fun _=> ℝ) _ _ z.bar _ _
   (models_push _ (fun _=> ℕ) _ _ z.n _ _ (seed109 ak) an) ab)
 obtain ⟨f,M,hm⟩:=hM.exists_rep z.maps
 have hj:=lift109 (z:=z) (p:=p) (s:=s) (t:=t) (k:=k)
  (ak.reidx f) (ap.reidx f) (an.reidx f)
  (ab.reidx f) hm (hL.reidx (w.comp (x.comp (y.comp f))))
  (hS.reidx (x.comp (y.comp f))) (hT.reidx (y.comp f)) (hD.reidx f) h.fit c
 exact hj
set_option synthInstance.maxSize 2048 in
lemma vol_joint:
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.vol (z.joint (p:=p) s t) (z.freejoint s t)) (s.t* t.nu* p.log)):=by
 have hs:=h.low; have ht:=h.high; have hp:=h.has
 have m:z.G.Mod (z.load (s.m z.n)):=by
  unfold load; rw [hintCast_hnatCast]
  exact AlmostEq.bounded (z.runs_slot s) (hs.mod.2.2.mono (dockScale109 z))
 rw [h.vol_joint_exact,← z.debt_eq (z.ballast_le_nat ..),mul_right_comm]
 exact AlmostEq.trans (z.debt_ballast hp ht m _) (AlmostEq.mul_right (z.ask_approx hp s) (dockNu109 z ht))
end Pairing
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
def Payload (P:Setup F S) (ι:K →+* F) (C:ℝ):=
 ∀ (b:Band),b.b≤ 2*b.a→ ∀ m:ℕ,0< m→
 ∀ w,HR.rad K≤ exp w→ ∀ B,Finset.Nonempty B→ Small w B→
 ∀ g,1≤ g→
  ∃ x:Batch P K,x.Tagged ι b m∧ Uses B x∧
   log B.card- m*b.ell- ((Module.finrank ℚ K:ℕ):ℝ)* m* exp (-g)≤ x.e∧
   x.h≤ m*b.mu* load K C b.ell m w g
theorem Cut.payload [Spectrum.WAPI] [IsGalois ℚ K] [Laws P]
   {ι:K →+* F} {C D:ℝ} (cut:Cut P ι D) (d:1≤ D)
   (c:paint D+ 1≤ C):
   Payload P ι C:=by
 intro b ratio m pos w wide B ne small g hg
 have r:=ell_one b ratio
 obtain ⟨s,t,i,j,o,e,money⟩:=split_band b ratio
   (by positivity:0< exp (-g)/ 2) (load K (paint D) b.ell m w g)
 obtain ⟨x,p⟩:=cut.mask d s i.short _ b.ell_pos r i.length pos wide hg
 obtain ⟨y,q⟩:=cut.mask d t j.short _ b.ell_pos r j.length pos wide hg
 let N:=x.I× y.I
 obtain ⟨v,uses,ve,vh⟩:=full P N B ne
 obtain ⟨u,uu,tag,_,e₁,h₁⟩:=
   (p.copy (x.copy_spread (Equiv.refl N))).dye (v:=v) pos wide hg small uses
 obtain ⟨z,last,tag₂,carry,e₂,h₂⟩:=
   (q.copy (y.copy_spread (Equiv.prodComm x.I y.I))).dye (v:=u) pos wide hg small uu
 refine ⟨z.batch,o.batch (fun l=> (tag l).carry (carry.comp (fun f=> f l))) tag₂,last,?_,?_⟩
 · have start:log B.card= v.batch.e:=
     mul_left_cancel₀ (lane_pos N).ne' (by rw [lanes_e,ve])
   have slack:exp (-g)/2≤ ((Module.finrank ℚ K:ℕ):ℝ)* exp (-g)/2:=by
     apply div_le_div_of_nonneg_right _ (by norm_num)
     exact le_mul_of_one_le_left (exp_pos _).le
      (by exact_mod_cast (show 1≤ finrank ℚ K from Module.finrank_pos))
   linarith only [start,e₁,e₂,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg m),
     mul_le_mul_of_nonneg_left slack (Nat.cast_nonneg m)]
 · have vh₀:v.batch.h= 0:=
     mul_left_cancel₀ (lane_pos N).ne' (by rw [lanes_h,vh,mul_zero])
   have f:load K (paint D) b.ell m w g+ 1≤ load K C b.ell m w g:=
     le_trans (add_le_add le_rfl (by nlinarith [c]))
      (load_slack (by nlinarith [c]) b.ell_pos r hg)
   linarith only [vh₀,h₁,h₂,mul_le_mul_of_nonneg_left money (Nat.cast_nonneg m),
     mul_le_mul_of_nonneg_left f (mul_nonneg (Nat.cast_nonneg m) b.mu_pos.le)]
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Spectrum
namespace Scenery
variable (s:Scenery)
abbrev Page:=
 {U:Set s.wf.M // IsCell U∧ PosBand U}× ℕ
def label (p:s.Page):WLabel s.scene:=
 ⟨s.wf,p.1.val,p.1.property.1,p.1.property.2,p.2⟩
theorem space:FQ.Space 5 s.wf.M:=
 FQ.Space.inj (Wind.mom _) (.arrow .countable .real) (Wind.mom _).injective
def spines:FQ.Spines s.ink:=
 fun _=>
  { Key:=s.Page
    lab:=s.label
    covers:=by
     rintro ⟨f,U,c,p,k⟩ e
     change f= s.wf at e
     subst f
     exact ⟨⟨⟨U,c,p⟩,k⟩,rfl⟩
    space:= .prod (.subtype (.set s.space)) .countable
    val:=fun _=> FQ.Space.ainf _ }
end Scenery
theorem booking [WAPI] (gate:Gate.Audience)
  (p:Program) (house:Nonempty p.theater.House):
  ∃ s:Production,s.toProgram= p∧ s.Inked:=by
 obtain ⟨h⟩:=house
 obtain ⟨x⟩:=gate p.script h
 let P:=x.x.palette x.meets
 have key:Countable P.C.Key:=countable_key _
 have aux:FQ.Space 6 P.C.Aux:=by
  change FQ.Space 6 Empty
  exact .countable
 obtain ⟨r⟩:=FQ.Reader.exists_reader aux p.spines x.contract
 exact ⟨⟨p,x,p.ink,r⟩,rfl,fun _ _=> id⟩
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Spectrum
structure ConcertHost [WAPI] (K:Type) [Field K] [NumberField K] [IsGalois ℚ K] (d:ℕ) where
 scene:Scene
 costs:Config.Costs scene K
 desk:DeskTheory.Proof.Kit costs
 chart:Wind.Chart scene (Housing.Axis d)
 tripods:Sharp.Tripods scene
 estate:DeskTheory.Proof.Estate desk
 spirit {D Z:ℝ} (h:0< D) (k:0< Z):
  Apex.Spirit (ι:=Housing.Axis d) {
   K:=K
   S:=scene
   C:=costs
   kit:=desk
   a:=chart
   D:=D
   D_pos:=h
   Z:=Z
   Z_pos:=k }
def Hospitality [WAPI]:Prop:=
 ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K],(∃ i:K,i^2= -1)→
  ∀ d,Nonempty (ConcertHost K d)
end OAI.NumberTheory.EllipticRank.Casting
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
namespace Cab
open ScaleSeq St Filter SQ Eng Collision
variable {F:Cab z} {G:Gear z.rankR} {K:ℝ}
variable {I E:Type} (L:Layout I E) {ε:(fixed Real)}
variable [Fintype I] [Fintype E] {ξ:(fixed Real)} (M:Compass F ξ ε)
 (χ:Window.Color)
variable [Soundness] [Engine] [Tight] [Setup.Resonance]
set_option synthInstance.maxSize 2048 in
theorem Clutch.race (c:F.Clutch G ε K)
  (leg:L.Legal (airspace z))
  (stops: ∀ j,TourStop L M j χ):
  L.Bound G M.tracks χ (1024*K):=by
 choose B b using c.bank L leg
 choose P t using fun j=> c.tour L M j χ leg (stops j)
 let refs (i):L.d.Reg→ (z.main.X ((L.slot i).slot ε)).Flag:=
  fun j=> Option.elim j (B i) (fun j=> P j i)
 have r (i):Entrance L.d (L.slot i) F (refs i):=by
  intro j
  cases j with
  | none=> exact (b i).invite
  | some j=> exact (t j).invite i
 choose T played using fun i=> c.games L.d (L.slot i) χ _ (r i)
 let scores i j:=F.score L.d (L.slot i) G ε j (refs i j) (T i j)
 have log:L.Ledger G M.tracks χ K scores:={
  net:=fun i=> (played i).2.2
  bank:=fun i=> (b i).wins _ ((played i).1 none)
  pay:=fun j=> (t j).wins (fun i=> T i j)
   (fun i=> (played i).1 j) (fun i=> (played i).2.1 j)
 }
 exact log.bound z.rankR_pos c.charge
set_option synthInstance.maxSize 2048 in
theorem Clutch.budget (c:F.Clutch G ε K)
  (u:Por.Span F ξ ε) (hc:Allowed z χ):
  Budget G M.tracks χ (1024*K):=by
 intro I' E' _ _ L' leg hr
 refine c.race L' M χ leg fun j=>
  ⟨M.rich u L' j χ leg hc hr,M.trips L' leg j,fun i=> clean_test (leg.edges i).1, ?_⟩
 refine M.takes L' leg j χ fun _=>
  M.ticketed _ u _ _ j ?_ ?_ hc hr
 all_goals exact fun rk=> (leg.rank rk).2 _
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
open NumberField
variable {I:Type} [Fintype I]
theorem digit_tag {ι:K →+* F} {b:Band} {m:ℕ}
  {x:Desk P α} {f:α→ ℤ}
  (t:PowerTag ι b m x (fun a=> (f a:𝓞 K))) (j:F →+* F):
  PowerTag j b m x (fun a=> (f a:𝓞 F)):=by
 let v:F→ₐ[ℚ] F:=RingHom.equivRatAlgHom F F j
 let e:=AlgEquiv.ofBijective v ⟨v.injective,
  LinearMap.surjective_of_injective (f:=v.toLinearMap) v.injective⟩
 let k:=e.symm.toAlgHom.toRingHom.comp ι
 have eq:j.comp k= ι:=RingHom.ext fun y=> e.apply_symm_apply _
 simpa [Function.comp_def] using t.map k j eq
def digits (K:Type) [Field K] [NumberField K] (B:Finset ℤ):=
 B.map (⟨Int.cast,Int.cast_injective⟩:ℤ ↪ 𝓞 K)
theorem dig_small (K:Type) [Field K] [NumberField K] {w:ℝ} {B:Finset ℤ}
  (h: ∀ z∈ B, |(z:ℝ)| ≤ exp w):Small w (digits K B):=by
 intro a ha σ
 obtain ⟨z,hz,rfl⟩:=Finset.mem_map.mp ha
 change ‖σ (z:K)‖ ≤ _
 rw [map_intCast]
 simpa using h z hz
theorem recode [Spectrum.WAPI] [IsGalois ℚ K] [Laws P]
   {ι:K →+* F} {b:Band} {m:ℕ} {B:Finset ℤ}
   {x:Batch P K} (t:x.Tagged ι b m) (d:Uses (digits K B) x)
   (v:Basis I ℤ (𝓞 F)):
   ∃ y:Batch P F,(∀ j,y.Tagged j b m)∧
     (∀ a l i,v.repr (y.signal a l) i∈ B)∧
     y.e= ((Module.finrank ℚ F:ℕ):ℝ)* x.e∧ y.h≤ ((Module.finrank ℚ F:ℕ):ℝ)* x.h:=by
 choose f mem eq using show ∀ a l, ∃ z∈ B,(z:𝓞 K)= x.signal a l from
   fun a l=> Finset.mem_map.mp (d a l)
 let Y (a:I→ x.α) (l):=v.equivFun.symm (fun i=> f (a i) l)
 have repr a l i:v.repr (Y a l) i= f (a i) l:=by
   exact congrFun (v.equivFun.apply_symm_apply (fun i=> f (a i) l)) i
 let z (_:I):=x.desk
 let y:Batch.On P F x.I:=⟨_,Desk.pi z,Y,by
   intro a b h
   refine funext fun i=> x.inj (funext fun l=> ?_)
   rw [←eq,←eq,←repr a,←repr b,h]⟩
 have deg:Fintype.card I= finrank ℚ F:=by rw [←finrank_eq_card_basis v,RingOfIntegers.rank]
 refine ⟨y.batch,?_,fun a l i=> (repr a l i).symm ▸ mem _ _,?_,?_⟩
 · intro j l
   change PowerTag j b m (Desk.pi z) (fun a=> Y a l)
   simp_rw [Y,Basis.equivFun_symm_apply,zsmul_eq_mul]
   refine PowerTag.sum (f:=fun i a=> _) (fun i _=> ?_)
   apply PowerTag.mul_const
   apply digit_tag (ι:=ι)
   simp_rw [eq]
   exact (t l).carry ((Desk.carry_pi z i).comp (fun a=> x.signal a l))
 · apply mul_left_cancel₀ (lane_pos x.I).ne'
   rw [lanes_e,mul_left_comm,lane_e]
   simpa [z,deg] using Desk.e_pi z
 · apply le_of_mul_le_mul_left _ (lane_pos x.I)
   rw [lanes_h,mul_left_comm,lane_h]
   simpa [z,deg] using Desk.ht_pi z
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory
structure Score {K:Type} [Field K] [NumberField K] {S}
  (P:Setup K S) (K0:ℝ):Prop where
 laws:Laws P
 harvest:Harvest P
 packets:Sharp.Packets P (K0/ 100000000)
variable [Spectrum.WAPI]
def Uniform (K0:ℝ):Prop:=
 ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K],(∃ i:K,i^2= -1)→
  ∀ {d} (h:ConcertHost K d),Score h.desk.setup K0
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
def lint (K:Type) [Field K] [NumberField K]:=2* (((Module.finrank ℚ K:ℕ):ℝ)+ rdLog K+ HR.rad K)
theorem lint_bound (K:Type) [Field K] [NumberField K]:
  2≤ lint K∧ 2* ((Module.finrank ℚ K:ℕ):ℝ)≤ lint K∧
  2* rdLog K≤ lint K∧ 2* HR.rad K≤ lint K:=by
 unfold lint
 have n:=Nat.cast_nonneg (α:=ℝ) (finrank ℚ K)
 have p:=rdLog_nonneg K
 have h:=HR.one_le_rad K
 exact ⟨by linarith,by linarith,by linarith,by linarith⟩
namespace Payload
variable {C D:ℝ} (pc:1≤ C)
 (pd:C+ 8* lint K+ C* lint K^ 6≤ D)
include pc pd
theorem absorb {m:ℕ} (pos:0< m)
  {ℓ:ℝ} (l:0< ℓ) (r:ℓ≤ 1) (w:ℝ) {g:ℝ}:
  load K C ℓ m (w+lint K) (lint K* g)≤
  w+ m* (D* log (2/ℓ))+ D* g^6/ ℓ:=by
 obtain ⟨a,_,b,_⟩:=lint_bound K
 have val:C* lint K^6≤ D:=by linarith only [pd,pc,a]
 rw [load,mul_pow,←mul_assoc C]
 refine add_le_add ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right val
  (by positivity)) l.le)
 have step:C+ 8*lint K≤ D:=by
  linarith only [pd,show 0≤ C* lint K^ 6 by positivity]
 have rebate:discFactor m* (rdLog K/2)+ C* log (2/ℓ)+ lint K≤ D* log (2/ℓ):=by
  have lo:1/2≤ log (2/ℓ):=by
    apply le_trans _ (log_le_log (by norm_num:(0:ℝ)<2) ((le_div_iff₀ l).mpr (by linarith)))
    linarith only [Real.log_two_gt_d9]
  linarith only [a,b,mul_le_mul_of_nonneg_right (disc m).2 (rdLog_nonneg K),
    mul_le_mul_of_nonneg_right step (show 0≤ log (2/ℓ) by linarith),
    mul_le_mul_of_nonneg_left lo (show 0≤ lint K by linarith)]
 linarith only [mul_le_mul_of_nonneg_left rebate (Nat.cast_nonneg m),
  le_mul_of_one_le_left (show 0≤ lint K by linarith) (show (1:ℝ)≤ m by exact_mod_cast pos)]
theorem packets [Spectrum.WAPI] [IsGalois ℚ K] [Laws P]
   {ι:K →+* F} (root:Payload P ι C) (full: ∀ j:F →+* F,Payload P j C):
   Packets P D:=by
 obtain ⟨a,deg,_,rad⟩:=lint_bound K
 have le:C≤ D:=by linarith only [pd,a,show 0≤ C* lint K^ 6 by positivity]
 constructor
 · intro j b r m pos w wide B ne small g h
   obtain ⟨x,t,u,e,c⟩:=full j b r m pos w wide B ne small g h
   have price:load F C b.ell m w g≤ load F D b.ell m w g:=
     le_trans (le_add_of_nonneg_right (sub_nonneg.mpr le))
      (load_slack le b.ell_pos (ell_one b r) h)
   exact ⟨x,t,u,e,c.trans (mul_le_mul_of_nonneg_left price (mul_nonneg (Nat.cast_nonneg _) b.mu_pos.le))⟩
 intro b r m pos I _ v w nonneg B ne small g h
 obtain ⟨x,t,u,e,c⟩:=root b r m pos (w+ lint K)
   (by linarith only [nonneg,rad,a,add_one_le_exp (w+lint K)])
   (digits K B) ne.map (dig_small K (fun z hz=> (small z hz).trans
     (exp_le_exp.mpr (by linarith only [a]))))
   (lint K*g) (by nlinarith only [a,h])
 obtain ⟨y,tag,use,ey,cy⟩:=recode t u v
 refine ⟨y,tag,use,?_,?_⟩
 · rw [ey]
   rw [digits,Finset.card_map] at e
   apply mul_le_mul_of_nonneg_left (le_trans _ e) (by positivity)
   apply sub_le_sub le_rfl
   have p:(finrank ℚ K:ℝ)≤ exp (lint K*g-g):=by
     linarith only [add_one_le_exp (lint K*g-g),a,deg,
      mul_le_mul_of_nonneg_right (show 1≤ lint K by linarith) (sub_nonneg.mpr h)]
   have q:=mul_le_mul_of_nonneg_right p (exp_pos (-(lint K*g))).le
   rw [← exp_add,show lint K*g-g+ -(lint K*g)= -g by ring] at q
   linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg m)]
 · rw [mul_assoc]
   exact cy.trans (mul_le_mul_of_nonneg_left
     (c.trans (mul_le_mul_of_nonneg_left (absorb pc pd pos b.ell_pos (ell_one b r) _)
      (mul_nonneg (Nat.cast_nonneg m) b.mu_pos.le))) (Nat.cast_nonneg _))
end Payload
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA
open Housing
open Pitch (bell)
variable [Spectrum.WAPI]
structure Scenery.Privileges (s:Scenery):Prop where
 score:Score s.theater.P s.K0
 house:Nonempty s.theater.House
private theorem stockType109.{u} {A:Type u} (x:Hy A) (f:A→ Housing.Env):
  Transfer.Prog.readType ((_:Unit)× Housing.Env) (fun r=> Stock r.2.d)
   (Transfer.Prog.push Unit (fun _=> Housing.Env) (fixed Housing.Env)
    Transfer.Prog.empty (mapH x f))=
   mapH x (fun a=> Stock (f a).d):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 have w:=Transfer.Prog.models_push Unit (fun _=> Housing.Env) (fixed Housing.Env)
  Transfer.Prog.empty (mapH x f) _ _ (@Transfer.Prog.models_empty j) (mapH_rep h f)
 exact (Transfer.Prog.rep_readType _ (fun r=> Stock r.2.d) _ _ w).unique
  (mapH_rep h (fun a=> Stock (f a).d))
structure Premises (s:Hy Scenery):Prop where
 size:StageLimits (snapshot s)
 pitch:Pitch.On (mapH (s) (fun s=> s.dial))
 pad:(mapH (s) (fun s=> s.pad))= padCount
 privileges:(Truth (mapH (s) (fun s=> s.Privileges)))
 veto:Geo.Veto bell (mapH (s) (fun s=> s.dial.toEnv)) (valH s (fun s=> ⟨_,s.stock⟩) (stockType109 s (fun a=> a.dial.toEnv)))
open Filter NSA.Transfer NSA.ShelfModel
private theorem pack109.{u} {A:Type u} {j:Stage} {x:Hy A} {a:Sample→ A}
  (h:Rep j x a):
  Transfer.Prog.Models j (Transfer.Prog.push Unit (fun _=> A) (fixed A)
   Transfer.Prog.empty x) (fun i=> ⟨(),a i⟩):=
 Transfer.Prog.models_push _ _ _ _ _ _ _ Transfer.Prog.models_empty h
private theorem box109.{u} {A B:Type u} {a:A} {b:B} (e:A= B) (h:HEq a b):
  (⟨A,a⟩:GermKit.D)= ⟨B,b⟩:=by
 subst B
 rw [eq_of_heq h]
private theorem cast109.{u} {j:Stage} {I J:Obj.{u}} {x:I}
  {a:Sample→ Type u} {b: ∀ i,a i}
  (e:I= J) (h:Rep j x b):Rep j (cast (congrArg Obj.El e) x) b:=by
 subst J
 exact h
private theorem truth109 {j:Stage} {x:Hy Prop} {a:Sample→ Prop}
  (h:Rep j x a):Tr j (Truth x) a:=
 Transfer.Prog.tr_readProp (Sigma (fun _:Unit=> Prop)) (fun r=> r.2) _ _ (pack109 h)
private theorem inv109 {j:Stage} {x:Hy ℝ} {a:Sample→ ℝ}
  (h:Rep j x a):Rep j x⁻¹ (fun i=> (a i)⁻¹):=by
 rw [← one_div]
 simpa only [one_div] using pd (po j) h
private theorem packPrimes109 {j:Stage} {s:Hy Scenery} {a:Sample→ Scenery}
  (h:Rep j s a):Rep j (snapshot s).primes (fun i=> (a i).primes):=by
 exact Transfer.Prog.rep_read _ _ _ _ _ _ _ (pack109 h)
private theorem like109 {j:Stage} {s:Hy Scenery} {a:Sample→ Scenery}
   (h:Rep j s a) (z:StageData)
   (k:Rep j z.k (fun i=> (a i).toStationField))
   (kit:Rep j z.kit (fun i=> (a i).kit))
   (cost:Rep j z.K0 (fun i=> (a i).K0))
   (n:Rep j z.n (fun i=> (a i).dial.n))
   (bar:Rep j z.bar (fun i=> (a i).bar))
   (L:Rep j z.L (fun i=> (a i).L))
   (primes:Rep j z.primes (fun i=> (a i).primes))
   (q:Rep j z.q (fun i=> (a i).q)):
   (snapshot s).like z:=by
 have hs:=pack109 h
 have hk:Rep j (snapshot s).k (fun i=> (a i).toStationField):=
   Transfer.Prog.rep_read _ _ _ _ _ _ _ hs
 have hf:Rep j (snapshot s).kit (fun i=> (a i).kit):=
   Transfer.Prog.rep_read _ _ _ _ _ _ _ hs
 refine ⟨hk.unique k,?_,?_,?_,?_,?_,(packPrimes109 h).unique primes,?_⟩
 · apply (Transfer.Prog.tr_readProp _ _ _ _ (Transfer.Prog.models_push _ _ _ _ _ _ _
    (Transfer.Prog.models_push _ _ _ _ _ _ _
     (Transfer.Prog.models_push _ _ _ _ _ _ _ (pack109 hk) hf) k) kit)).mpr
   exact Eventually.of_forall fun _=> HEq.rfl
 · exact (Transfer.Prog.rep_read _ _ _ _ _ _ _ hs).unique cost
 · exact (Transfer.Prog.rep_read _ _ _ _ _ _ _ hs).unique n
 · exact (Transfer.Prog.rep_read _ _ _ _ _ _ _ hs).unique bar
 · exact (Transfer.Prog.rep_readType _ _ _ _ hs).unique L
 · exact (Transfer.Prog.rep_read _ _ _ _ _ _ _ hs).unique q
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
theorem premises (geo:Geo.Goal) (host:Hospitality) {K0:ℝ} (uni:Uniform K0)
   (z:Soundstage) (cost:z.K0= (std K0))
   (i:(Truth (mapH (z.k) (fun k=> ∃ u:k.K,u^2= -1)))):
   ∃ s,Premises s∧ snapshot s= z.toStageData:=by
 obtain ⟨x,h⟩:=Pitch.start
 have can:Geo.Can bell (mapH (x) (fun x=> x.toEnv)):=by
   change Geo.Can bell (Lift.map Gate.Dial.toEnv x)
   rw [h.env]
   exact geo _ (Geo.large_Ej _ (by decide))
 obtain ⟨S,fits,veto⟩:=can
 obtain ⟨j,k,xs,kk,xx⟩:=pair_rep_hy z.k x
 have tk:Rep j z.k.kits (fun w=> Kit (k w).K):=
   Transfer.Prog.rep_readType _ _ _ _ (pack109 kk)
 obtain ⟨a,fs,ff⟩:=tk.exists_rep z.kit
 have te:=mapH_rep (xx.reidx a) Gate.Dial.toEnv
 have ts:Rep a.stage (Transfer.Prog.readType _ (fun r=> Stock r.2.d)
     (Transfer.Prog.push Unit (fun _=> Housing.Env) (fixed Housing.Env) Transfer.Prog.empty
       (mapH x Gate.Dial.toEnv))) (fun w=> Stock (xs (a w)).d):=
   Transfer.Prog.rep_readType _ _ _ _ (pack109 te)
 obtain ⟨b,ss,sb⟩:=ts.exists_rep S
 obtain ⟨c,ps,pc⟩:=(rep_hFinset (rep_std b.stage Nat.Primes)).exists_rep z.primes
 obtain ⟨d,qs,qd⟩:=(rep_std c.stage Nat.Primes).exists_rep z.q
 obtain ⟨e,ls,le⟩:=(rep_std d.stage Type).exists_rep z.L
 obtain ⟨f,rs,rf⟩:=(rep_std e.stage ℝ).exists_rep z.bar
 obtain ⟨g,ns,ng⟩:=(rep_std f.stage ℕ).exists_rep padCount
 let r:=a.comp (b.comp (c.comp (d.comp (e.comp (f.comp g)))))
 let u:=b.comp (c.comp (d.comp (e.comp (f.comp g))))
 let v:=c.comp (d.comp (e.comp (f.comp g)))
 let K:=fun w=> k (r w)
 let X:=fun w=> xs (r w)
 let F:=fun w=> fs (u w)
 let D:=fun w=> ss (v w)
 let P:=fun w=> ps (d (e (f (g w))))
 let Q:=fun w=> qs (e (f (g w)))
 let L:=fun w=> ls (f (g w))
 let R:=fun w=> rs (g w)
 have hk:Rep g.stage z.k K:=kk.reidx r
 have hx:Rep g.stage x X:=xx.reidx r
 have hkit:Rep g.stage z.kit F:=ff.reidx u
 have hs:Rep g.stage S D:=sb.reidx v
 have hp:Rep g.stage z.primes P:=pc.reidx (d.comp (e.comp (f.comp g)))
 have hq:Rep g.stage z.q Q:=qd.reidx (e.comp (f.comp g))
 have hl:Rep g.stage z.L L:=le.reidx (f.comp g)
 have hr:Rep g.stage z.bar R:=rf.reidx g
 have hh:=mapH_rep hx Gate.Dial.toEnv
 have hat: ∀ᶠ w in base g.stage,Housing.Fits (X w).toEnv (D w):=
   (Transfer.Prog.tr_readProp _ _ _ _ (Transfer.Prog.models_push _ (fun r=> Stock r.2.d)
     _ _ S _ D (pack109 hh) hs)).mp fits
 have hi:=(truth109 (mapH_rep hk (fun k=> ∃ u:k.K,u^2= -1))).mp i
 have hm:=(HFinset.rep_mem (rep_std _ Nat.Primes) hp hq).mp z.size.q_mem
 have hnz:=(tr_not _ _ (tr_eq _ _ _ _ _ _ ng (pz _))).mp pad_large
 have hfin:=(rep_finite hl).mp z.fin.out
 have hne:=(tr_nonempty _ _ hl).mp z.nonempty
 have hz:Rep g.stage z.padCard (fun w=> (Nat.card (Fin (ns w)× L w× Arch (K w).K):ℝ)):=
   Transfer.Prog.rep_read _ _ _ _ _ _ _
     (Transfer.Prog.models_push _ (fun _=> StationField) (fixed StationField) _ z.k _ K
       (Transfer.Prog.models_push _ (fun _=> Type) (fixed Type) _ z.L _ L (pack109 ng) hl) hk)
 have hlan: ∀ᶠ w in base g.stage,(Nat.card (Fin (ns w)× L w× Arch (K w).K):ℝ)≤ (X w).s⁻¹:=
   (ple hz (inv109 (mapH_rep hx (fun t=> t.s)))).mp (by
     change z.padCard≤ (Lift.map (fun t:Gate.Dial=> t.s) x)⁻¹
     rw [Lift.map_eq]
     exact z.lane_fit h)
 have hpad: ∀ᶠ w in base g.stage,ns w≤ (X w).I.G:=
   (ple ng (mapH_rep hx (fun t=> t.I.G))).mp (by
     change padCount≤ Lift.map (fun t:Gate.Dial=> t.I.G) x
     rw [Lift.map_eq]
     exact Soundstage.pad_fit h)
 have hpr: ∀ᶠ w in base g.stage,(P w).card≤ (X w).I.l:=
   (ple (HFinset.rep_card (rep_std _ Nat.Primes) hp)
     (mapH_rep hx (fun t=> t.I.l))).mp (by
       change HFinset.card z.primes≤ Lift.map (fun t:Gate.Dial=> t.I.l) x
       rw [Lift.map_eq]
       exact z.prime_fit h)
 have hb:=(ple (pz _) hr).mp (z.depth_fit h).1
 have hd: ∀ᶠ w in base g.stage,2* R w≤ (X w).I.B:=by
   have h2:=(z.depth_fit h).2
   rw [two_mul] at h2
   simp only [two_mul]
   exact (ple (pa hr hr) (mapH_rep hx (fun t=> t.I.B))).mp (by
     change z.bar+ z.bar≤ Lift.map (fun t:Gate.Dial=> t.I.B) x
     rw [Lift.map_eq]
     exact h2)
 have good: ∀ᶠ w in base g.stage, ∃ t:Scenery,
     t.toStationField= K w∧ HEq t.kit (F w)∧ t.K0= K0∧ t.bar= R w∧
     t.L= L w∧ t.primes= P w∧ t.q= Q w∧ t.dial= X w∧ t.pad= ns w∧
     t.Privileges∧ HEq (D w) t.stock:=by
   filter_upwards [hat,hi,hm,hnz,hfin,hne,hlan,hpad,hpr,hb,hd] with w fit sq mem nz fin ne lane pad prime lo up
   obtain ⟨H⟩:=host (K w).K sq (X w).d
   let t:Scenery:={
     toStationField:=K w,kit:=F w,L:=L w,finite:=fin,nonempty:=ne
     primes:=P w,q:=Q w,q_mem:=mem,pad:=ns w,pad_pos:=⟨nz⟩
     bar:=R w,K0:=K0,dial:=X w,stock:=D w,fits:=fit
     lane_fit:=lane,pad_fit:=pad,prime_fit:=prime,depth_fit:=⟨lo,up⟩
     scene:=H.scene,costs:=H.costs,desk:=H.desk,chart:=H.chart }
   exact ⟨t,rfl,HEq.rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     ⟨uni (K w).K sq H,⟨H.estate,H.spirit⟩⟩,HEq.rfl⟩
 obtain ⟨q,_,good'⟩:=reindex_of_eventually good
 choose t ht using good'
 obtain ⟨s,st⟩:=(rep_std q.stage Scenery).exists_represented t
 have dial:mapH s Scenery.dial= x:=
   ((mapH_rep st Scenery.dial).eq_iff (hx.reidx q)).mpr
     (Eventually.of_forall fun w=> (ht w).2.2.2.2.2.2.2.1)
 have size:snapshot s= z.toStageData:=by
   apply StageData.match_of_like
   apply like109 st
   · exact (congrArg (fun a=> Rep q.stage z.k a) (funext fun w=> (ht w).1)).mpr (hk.reidx q)
   · have e:(fun w=> (⟨_,(t w).kit⟩:GermKit.D))=
        (fun w=> (⟨_,F (q w)⟩:GermKit.D)):=by
       funext w
       have eq:=(ht w).2.1
       exact box109 (congrArg (fun k:StationField=> Kit k.K) (ht w).1) eq
     change _= GermKit.g q.stage (fun w=> (⟨_,(t w).kit⟩:GermKit.D))
     rw [e]
     exact hkit.reidx q
   · rw [cost]
     simpa only [show (fun w=> (t w).K0)= fun _=> K0 from funext fun w=> (ht w).2.2.1] using rep_std q.stage K0
   · have m:=h.n.trans z.size.n.symm
     rw [← m]
     have hdial:Rep q.stage x (fun i=> (t i).dial):=dial ▸ mapH_rep st Scenery.dial
     exact mapH_rep hdial Gate.Dial.n
   · rw [show (fun w=> (t w).bar)= fun w=> R (q w) from funext fun w=> (ht w).2.2.2.1]
     exact hr.reidx q
   · rw [show (fun w=> (t w).L)= fun w=> L (q w) from funext fun w=> (ht w).2.2.2.2.1]
     exact hl.reidx q
   · rw [show (fun w=> (t w).primes)= fun w=> P (q w) from funext fun w=> (ht w).2.2.2.2.2.1]
     exact hp.reidx q
   · rw [show (fun w=> (t w).q)= fun w=> Q (q w) from funext fun w=> (ht w).2.2.2.2.2.2.1]
     exact hq.reidx q
 refine ⟨s,⟨by rw [size]; exact z.size,dial.symm ▸ h,?_,?_,?_⟩,size⟩
 · exact ((mapH_rep st Scenery.pad).eq_iff (ng.reidx q)).mpr
     (Eventually.of_forall fun w=> (ht w).2.2.2.2.2.2.2.2.1)
 · exact (truth109 (mapH_rep st (fun t=> t.Privileges))).mpr
     (Eventually.of_forall fun w=> (ht w).2.2.2.2.2.2.2.2.2.1)
 · have eq:mapH x Gate.Dial.toEnv= mapH s (fun t=> t.dial.toEnv):=by
     rw [← mapH_comp s Scenery.dial Gate.Dial.toEnv,dial]
   refine @veto_match _ _ _ _ _ (@veto) eq ?_
   have hv:=readH_rep (fun t:Scenery=> Stock t.dial.d) (fun t=> t.stock)
     (stockType109 s (fun t=> t.dial.toEnv)) st
   apply (Transfer.Prog.tr_readProp _ _ _ _ (Transfer.Prog.models_push _ _ _ _ _ _ _
     (Transfer.Prog.models_push _ _ _ _ _ _ _
       (Transfer.Prog.models_push _ _ _ _ _ _ _ (pack109 (hh.reidx q)) (hs.reidx q))
        (mapH_rep st (fun t=> t.dial.toEnv))) hv)).mpr
   exact Eventually.of_forall fun w=> (ht w).2.2.2.2.2.2.2.2.2.2
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
open Analytic NumberField
theorem propagate [Spectrum.WAPI]:Propagate:=by
 obtain ⟨K,_,_,_,sqrt,lift⟩:=common_field
 have:IsTotallyComplex K:=tc_of_i sqrt
 intro C h
 have pc:=Studio.cutRate_pos C h
 let k:=paint (Studio.cutRate C h)+ 1
 have pk:1≤ k:=by unfold k paint; nlinarith [pc]
 have lh:=(lint_bound K).1
 refine ⟨k+ 8* lint K+ k* lint K^ 6,by
  linarith only [pk,lh,show 0≤ k* lint K^ 6 by positivity],?_⟩
 intro F _ _ _ i S P law harvest gauss destruction engines
 have:IsTotallyComplex F:=tc_of_i i
 obtain ⟨ι⟩:=lift i
 have s:Studio P ι C:=⟨h,engines ι⟩
 have f (j:F →+* F):Studio P j C:=⟨h,engines j⟩
 exact ⟨Payload.packets pk le_rfl (s.cut.payload pc le_rfl)
   (fun j=> (f j).cut.payload pc le_rfl),s.calibrate.2⟩
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
end
