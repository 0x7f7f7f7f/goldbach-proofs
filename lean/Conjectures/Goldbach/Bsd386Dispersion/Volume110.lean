import Conjectures.Goldbach.Bsd386Dispersion.Volume109
import Mathlib.Logic.Function.DependsOn
import Mathlib.Algebra.Order.Sub.Prod
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H
open Filter Flat Topology
variable {F:Type} [Field F] [NumberField F] [Places F]
  {Λ A:Type}
lemma cofinite_abs (x:F) : ∀ᶠ v:FPlace F in cofinite,v.abs x≤1:=by
 simpa [FPlace.abs_apply] using FPlace.eventually_norm_le_one x
lemma abs_bound (x:F) : ∃ c:ℝ,0≤c ∧ ∀ v:FPlace F,v.abs x≤Real.exp c:=by
 obtain ⟨b,h⟩:=((eventually_cofinite.mp (cofinite_abs x)).image (fun v => v.abs x)).bddAbove
 refine ⟨max 0 b,le_max_left .., fun v => le_trans ?_ (Real.add_one_le_exp _)⟩
 by_cases e:v.abs x≤1
 · exact e.trans (le_add_of_nonneg_left (le_max_left ..))
 · exact ((h ⟨v,e,rfl⟩).trans (le_max_right ..)).trans (le_add_of_nonneg_right zero_le_one)
variable [Finite Λ]
lemma tiny_lower [Nonempty Λ] (F:Type) [Field F] [NumberField F] [Places F]:
  ∃ c:ℝ, ∀ {K:Type} [Field K] {t:Temp} {p:TF Point K} {ι:F →+* K},Reader t p ι →
   ((-(c/t):ℝ):EReal)≤(1:Factor Point K Λ).price p:=by
 obtain ⟨c,hc,h⟩:=abs_bound ((Nat.card Λ:F)⁻¹)
 have hn:(Nat.card Λ:F)≠0:=Nat.cast_ne_zero.mpr Nat.card_pos.ne'
 refine ⟨c,fun {_} _ t p ι hr => ?_⟩
 have ht:(t:ℝ)≠0:=by positivity
 have hx:=hr.scalar ((Nat.card Λ:F)⁻¹) (c/t) (by positivity)
  (by rw [div_mul_cancel₀ _ ht]; exact h)
 rw [Factor.price_one,coe_le_wbIncl]
 have e:=add_le_add_right hx (p.logVal (ι (Nat.card Λ:F)))
 rw [← p.logVal.map_mul, ← map_mul,mul_inv_cancel₀ hn,map_one,p.logVal.map_one,
   map_natCast] at e
 simpa [add_assoc, ← WithBot.coe_add] using add_le_add_left e ((↑(-(c/t):ℝ)):WithBot ℝ)

section
open Classical in
def DeviceRate (d:Table F A) (t:Temp):ℝ:=
 if ∀ i, |(d.data t).m i| ≤ (Scheme.tab d).rate then (Scheme.tab d).rate
 else (Set.finite_range fun i => |(d.data t).m i|).bddAbove.choose
lemma deviceRate_bound (d:Table F A) (t:Temp) (i:(d.data t).Row):
  |(d.data t).m i| ≤ DeviceRate d t:=by
 rw [DeviceRate]
 split
 · rename_i h; exact h i
 · exact (Set.finite_range fun i => |(d.data t).m i|).bddAbove.choose_spec ⟨i,rfl⟩
def Scheme.current (k:Scheme F A) (t:Temp):ℝ:=match k with
 | .ink _ => k.rate
 | .tab d => DeviceRate d t
lemma Scheme.eventually_rate (k:Scheme F A):
  ∀ᶠ t in (uTemp:Filter Temp),k.current t=k.rate:=by
 cases k with
 | ink _ => exact Eventually.of_forall fun _ => rfl
 | tab d =>
   filter_upwards [d.bounded.choose_spec] with t h
   exact ite_eq_left (fun i => (h i).trans (le_abs_self _))
lemma Scheme.rate_nonneg_aux (k:Scheme F A):0≤k.rate:=by
 cases k with
 | ink _ =>
   exact Finset.sum_nonneg fun i _ => mul_nonneg (Band.mass_pos _).le (Band.pos_b _).le
 | tab _ => exact abs_nonneg _
def Obs.fee (o:Obs F Λ) (t:Temp):=o.2.size*o.1.kind.current t
variable {K:Type} [Field K] {ι:F →+* K} {t:Temp} {p:TF Point K}
  (hr:Reader t p ι)
include hr
lemma Obs.sandwich (o:Obs F Λ):
  Factor.Allow p (Factor.mapCoeff ι (o.factor t)) (Factor.record o.2.center o.1.sym) (o.fee t) ∧
  Factor.Allow p (Factor.record o.2.center o.1.sym) (Factor.mapCoeff ι (o.factor t)) (o.fee t):=by
 rcases o with ⟨⟨A,f,s|d⟩,u⟩
 · exact ⟨s.allow_self hr _ _,(s.allow_record hr _ _).mono
    (mul_nonneg u.size.coe_nonneg (Scheme.ink s).rate_nonneg_aux)⟩
 · let c:=(u.size:ℝ)*DeviceRate d t
   have e (j) : |(u.size:ℝ)*(d.data t).m j| ≤ c:=by
    rw [abs_mul,abs_of_nonneg u.size.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (deviceRate_bound ..) u.size.coe_nonneg
   have h (C:Factor Point K Λ):=
    (d.data t).price_atTest_impl hr d.pos C f u.center u.size
     (fun j => (abs_le.mp (e j)).1) (fun j => (abs_le.mp (e j)).2)
   refine ⟨fun C => (h C).2,fun C => ?_⟩
   rw [← EReal.sub_le_iff_le_add (by simp) (by simp),sub_eq_add_neg, ← EReal.coe_neg]
   exact (h C).1
omit hr in
lemma Obs.equivalent (o:Obs F Λ) (h:o.2.size=0) (t:Temp):
  PF.Equivalent t (o.factor t) (Factor.record o.2.center o.1.sym):=by
 intro _ _ _ _ hr C
 rw [Factor.mapCoeff_record]
 exact le_antisymm (by simpa [fee,h] using (o.sandwich hr).1 C)
  (by simpa [fee,h] using (o.sandwich hr).2 C)
namespace Config
def receipt (W:Config F Λ) (t:Temp):=(W.map fun o => o.fee t).sum
def spread (W:Config F Λ):=
 (W.map fun o => dist 0 o.2.center*Real.log (Nat.card (Set.range o.1.sym))).sum
omit hr [Finite Λ] in
lemma stable (W:Config F Λ):
  ∃ c, ∀ᶠ t in (uTemp:Filter Temp),W.receipt t=c:=by
 unfold receipt
 induction W using Multiset.induction_on with
 | empty => simp
 | cons o W ih =>
   obtain ⟨c,eq⟩:=ih
   use o.2.size*o.1.kind.rate+c
   filter_upwards [o.1.kind.eventually_rate,eq] with t h e
   rw [Multiset.map_cons,Multiset.sum_cons,e,Obs.fee,h]
lemma receipt_le (W:Config F Λ):
  Factor.Allow p 1 (Factor.mapCoeff ι (W.factor t)) (W.receipt t):=by
 unfold receipt
 induction W using Multiset.induction_on with
 | empty => simpa using Factor.Allow.refl p (1:Factor Point K Λ)
 | cons o W ih =>
   have free:Factor.Allow p 1 (Factor.record o.2.center o.1.sym) 0:=by
    intro _; rw [mul_one,EReal.coe_zero,add_zero]
    apply Factor.le_price_record
   simpa using (free.trans (o.sandwich hr).2).mul ih
variable [Nonempty Λ]
private lemma rooted (W:Config F Λ):
  (Factor.record 0 id*Factor.mapCoeff ι (W.factor t)).price p ≤
   ↑(W.spread+W.receipt t):=by
 unfold spread receipt
 induction W using Multiset.induction_on with
 | empty => simp
 | cons o W ih =>
   rw [factor_cons,map_mul,mul_left_comm,mul_comm (Factor.mapCoeff _ (o.factor t))]
   have held:(Factor.record 0 id:Factor Point K Λ).Holds 0 o.1.sym:=
    fun _ _ e => congrArg o.1.sym (Factor.holds_record 0 id e)
   apply ((o.sandwich hr).1 _).trans
   refine (add_le_add (((held.mul _).price_copy hr.realizes hr.large _).trans
    (add_le_add ih le_rfl)) le_rfl).trans_eq ?_
   simp only [← EReal.coe_add,Multiset.map_cons,Multiset.sum_cons]
   congr 1; abel
def tiny (F:Type) [Field F] [NumberField F] [Places F] (Λ:Type) [Finite Λ] [Nonempty Λ]:=
 (tiny_lower (Λ:=Λ) F).choose
lemma sandwich (W:Config F Λ):
  let A:=Factor.mapCoeff ι (W.factor t)
  A.Bdd p∧A.cost p∈Set.Icc (-(tiny F Λ/t)-W.receipt t) (W.spread+W.receipt t):=by
 intro A
 have lo : ↑(-(tiny F Λ/t)-W.receipt t)≤A.price p:=by
  rw [EReal.coe_sub,EReal.sub_le_iff_le_add (by simp) (by simp)]
  exact ((tiny_lower F).choose_spec hr).trans (W.receipt_le hr).here
 have hi:A.price p ≤ ↑(W.spread+W.receipt t):=by
  apply (Factor.le_price_record p _ 0 id).trans
  rw [mul_comm]
  exact W.rooted hr
 have h:A.Bdd p:=⟨((EReal.bot_lt_coe _).trans_le lo).ne',
   (hi.trans_lt (EReal.coe_lt_top _)).ne⟩
 exact ⟨h,h.ge_iff.mp lo,h.le_iff.mp hi⟩
end Config
end
variable [Nonempty Λ]
namespace Config
lemma bdd_geo_impl (W:Config F Λ) (t:Temp):(W.factor t).Bdd (supply F).geo:=by
 simpa [PF.map_id] using (W.sandwich (Reader.geo t)).1
lemma bdd_loc_impl (W:Config F Λ) (v:FPlace F) (t:Temp) (i:(supply F).Ω v t):
  (W.loc v t).Bdd ((supply F).loc v t i):=(W.sandwich (Reader.loc v t i)).1
lemma dom_localCost_impl (W:Config F Λ) (v:FPlace F) (t:Temp):
  Dom (W.localCost v t):=
 Dom.sandwich (Dom.const _) (Dom.const _) (fun i => (W.sandwich (.loc v t i)).2.1)
  (fun i => (W.sandwich (.loc v t i)).2.2)
lemma geo_eq (W:Config F Λ) (t:Temp):
  (W.factor t).price (supply F).geo=W.global t:=(W.bdd_geo_impl t).price_eq
lemma localCost_le_impl (W:Config F Λ) (v:FPlace F) (t:Temp)
  (i:(supply F).Ω v t):W.localCost v t i≤W.global t:=by
 unfold localCost
 rw [← (W.bdd_loc_impl v t i).le_iff, ← geo_eq]
 exact (W.integral v t).le_geo t i
end Config
structure Meter (F:Type) [Field F] [NumberField F] [Places F] (t:Temp) where
 K:Type
 [field:Field K]
 ι:F →+* K
 p:TF Point K
 read:Reader t p ι
 invariant (g:Base → Base) (hg:Isometry g):p.Invariant (Space.map g)
noncomputable instance projection1093L219p1:BsdAux.TypeOf (@Meter.field) := @Meter.field
namespace Meter
def geo (t:Temp):Meter F t:=
 ⟨_,_,_, .geo t,(supply F).geo_invariant⟩
def loc (v:FPlace F) (t:Temp) (i:(supply F).Ω v t):Meter F t:=
 ⟨_,_,_, .loc v t i,(supply F).loc_invariant v t i⟩
def pool (c:Channel F) (t:Temp):Mean (Meter F t):=match c with
 | none => .eval (geo t)
 | some u => (u.mean t).map (loc u.place t)
def signal (W:Config F Λ) {t:Temp} (m:Meter F t):ℝ:=
 (Factor.mapCoeff m.ι (W.factor t)).cost m.p
lemma signal_eq {t:Temp} (m:Meter F t) (W:Config F Λ):
  (Factor.mapCoeff m.ι (W.factor t)).price m.p=m.signal W:=
 (W.sandwich m.read).1.price_eq
lemma dom (t:Temp) (W:Config F Λ):Dom (signal (t:=t) W):=
 Dom.sandwich (Dom.const _) (Dom.const _) (fun m => (W.sandwich m.read).2.1)
  (fun m => (W.sandwich m.read).2.2)
omit [Nonempty Λ] in
lemma pre_eq (c:Channel F) (W:Config F Λ) (t:Temp):
  prePrice c W t=pool c t (signal W):=by
 cases c with
 | none =>
   change _=(Factor.mapCoeff (RingHom.id F) (W.factor t)).cost _
   rw [PF.map_id]; rfl
 | some => rfl
end Meter
open Meter
variable (c:Channel F)
lemma pre_sandwich (W:Config F Λ) (t:Temp):
  prePrice c W t∈Set.Icc (-(Config.tiny F Λ/t)-W.receipt t) (W.spread+W.receipt t):=by
 rw [pre_eq]
 exact ⟨(pool c t).ge (dom _ W) (fun m => (W.sandwich m.read).2.1),
  (pool c t).le (dom _ W) (fun m => (W.sandwich m.read).2.2)⟩
lemma tendsto_price_impl (W:Config F Λ):
  Tendsto (prePrice c W) uTemp (𝓝 (price c W)):=by
 obtain ⟨b,h⟩:=W.stable
 have h':Set.Icc (-1-b) (W.spread+b)∈uTemp.map (prePrice c W):=by
  have ht:Tendsto (fun t:Temp => Config.tiny F Λ/t) uTemp (𝓝 0):=
   tendsto_const_nhds.div_atTop uTemp_real
  refine (h.and (ht.eventually (gt_mem_nhds zero_lt_one))).mono (fun t ⟨e,l⟩ => ?_)
  have hh:=pre_sandwich c W t
  rw [e] at hh
  exact ⟨(sub_le_sub_right (neg_le_neg l.le) _).trans hh.1,hh.2⟩
 obtain ⟨x,_,lim⟩:=isCompact_Icc.ultrafilter_le_nhds' _ h'
 change Tendsto _ _ _ at lim
 rwa [price,lim.limUnder_eq]
lemma price_void (W:Config F Λ) (hs:W.spread=0) (hr : ∀ t,W.receipt t=0):
  price c W=0:=by
 refine tendsto_nhds_unique (tendsto_price_impl c W) ?_
 have ht:Tendsto (fun t:Temp => -(Config.tiny F Λ/t)) uTemp (𝓝 0):=by
  simpa using ((tendsto_const_nhds (x:=Config.tiny F Λ)).div_atTop uTemp_real).neg
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
  (fun t => by simpa [hr] using (pre_sandwich c W t).1)
  (fun t => by simpa [hs,hr] using (pre_sandwich c W t).2)
lemma price_zero_impl:price c (0:Config F Λ)=0:=
 price_void c 0 rfl (fun _ => rfl)
lemma pre_le_global (W:Config F Λ) (t:Temp):
  prePrice c W t≤prePrice none W t:=by
 cases c with
 | none => exact le_rfl
 | some u => exact (u.mean t).le (W.dom_localCost_impl _ _) (W.localCost_le_impl _ _)
lemma price_le_global_impl (W:Config F Λ):price c W≤price none W:=
 le_of_tendsto_of_tendsto' (tendsto_price_impl c W) (tendsto_price_impl none W) (pre_le_global c W)
lemma tendsto_deficit (u:Submean F) (W:Config F Λ):
  Tendsto (fun t => W.global t-prePrice (some u) W t) uTemp (𝓝 (deficit u W)):=
 (tendsto_price_impl none W).sub (tendsto_price_impl _ _)
lemma deficit_le_impl (u:Submean F) (W:Config F Λ):
  deficit u W≤u.bound*deficit (.full u.place) W:=by
 refine le_of_tendsto_of_tendsto' (tendsto_deficit u W)
  ((tendsto_deficit _ W).const_mul _) fun t => ?_
 have:=u.dom t _ ((Dom.const (W.global t)).sub (W.dom_localCost_impl _ _))
  (fun _ => sub_nonneg.mpr (W.localCost_le_impl ..))
 rw [map_sub,map_sub,Mean.const,Mean.const] at this
 exact this
def Meter.scan {t:Temp} (m:Meter F t) (W:Config F Λ):=
 (Factor.mapCoeff m.ι (W.factor t)).price m.p
variable {W V U:Config F Λ} {t:Temp} {r:ℝ}
lemma pre_add_bound (h : ∀ m : Meter F t, m.scan W ≤ m.scan V + r) :
  prePrice c W t≤prePrice c V t+r:=by
 rw [pre_eq,pre_eq, ← (pool c t).const r, ← map_add]
 refine (pool c t).mono (dom _ W) ((dom _ V).add (Dom.const r)) fun m => ?_
 simpa [scan,signal_eq,← EReal.coe_add] using h m
lemma price_add_bound
  (h : ∀ᶠ t in (uTemp : Filter Temp), ∀ m : Meter F t, m.scan W ≤ m.scan V + r) :
  price c W≤price c V+r:=
 le_of_tendsto_of_tendsto (tendsto_price_impl c W)
  ((tendsto_price_impl c V).add_const _) (h.mono fun _ => pre_add_bound c)
lemma price_le_bound (h : ∀ t (m : Meter F t), m.scan W ≤ m.scan V) :
  price c W≤price c V:=by
 rw [← add_zero (price c V)]
 exact price_add_bound c (Eventually.of_forall fun _ _ => by simpa using h ..)
lemma price_eq_bound (h : ∀ t (m:Meter F t),m.scan W=m.scan V):
  price c W=price c V:=
 le_antisymm (price_le_bound c fun _ _ => (h ..).le) (price_le_bound c fun _ _ => (h ..).ge)
lemma pre_interp (hr:r∈Set.Icc (0:ℝ) 1)
  (h:Factor.Interp r (V.factor t) (W.factor t) (U.factor t)):
  prePrice c U t≤(1-r)*prePrice c V t+r*prePrice c W t:=by
 simp only [pre_eq]
 have:=(pool c t).mono (dom _ U) (((dom _ V).smul (1-r)).add ((dom _ W).smul r))
  (fun m => ((h.mapCoeff m.ι).cost_le m.read.realizes hr
   (V.sandwich m.read).1 (W.sandwich m.read).1).2)
 rwa [map_add,map_smul,map_smul] at this
lemma price_linear (hr:r∈Set.Icc (0:ℝ) 1)
  (h : ∀ t,Factor.Interp r (V.factor t) (W.factor t) (U.factor t)):
  price c U≤(1-r)*price c V+r*price c W:=
 le_of_tendsto_of_tendsto' (tendsto_price_impl c U)
  (((tendsto_price_impl c V).const_mul _).add ((tendsto_price_impl c W).const_mul _))
  (fun _ => pre_interp c hr (h _))
variable {Λ':Type} [Finite Λ']
lemma price_equiv_impl (W:Config F Λ) (e:Λ' ≃ Λ):
  price c (W.pull e)=price c W:=by
 have:Nonempty Λ':=Nonempty.map e.symm inferInstance
 apply tendsto_nhds_unique_of_eventuallyEq (tendsto_price_impl c _) (tendsto_price_impl c _)
 refine Eventually.of_forall fun t => ?_
 rw [pre_eq,pre_eq]
 congr 1
 funext m
 rw [← EReal.coe_eq_coe_iff, ← signal_eq, ← signal_eq,Config.factor_pull,
  Factor.mapCoeff_pull,Factor.price_pull_equiv]
lemma price_prod_impl [Nonempty Λ'] (W:Config F Λ) (V:Config F Λ'):
  price c (W.pull Prod.fst+V.pull Prod.snd)=price c W+price c V:=by
 apply tendsto_nhds_unique_of_eventuallyEq (tendsto_price_impl c _)
  ((tendsto_price_impl c W).add (tendsto_price_impl c V))
 refine Eventually.of_forall fun t => ?_
 simp only [pre_eq, ← map_add]
 congr 1
 funext m
 rw [Pi.add_apply, ← EReal.coe_eq_coe_iff,EReal.coe_add,
  ← signal_eq, ← signal_eq, ← signal_eq]
 simp only [Config.factor_add,Config.factor_pull,map_mul,Factor.mapCoeff_pull,Factor.price_prod]
omit [Finite Λ] [Nonempty Λ] in
private lemma Config.factor_sum_aux {ι:Type} (s:Finset ι) (f:ι → Config F Λ) (t:Temp):
  factor (∑ i∈s,f i) t = ∏ i∈s,(f i).factor t:=by
 classical
 induction s using Finset.induction_on <;> simp [*]
lemma price_pi_impl {ι:Type} [Fintype ι] {A:ι → Type} [∀ i,Finite (A i)]
  [∀ i,Nonempty (A i)] (W : ∀ i,Config F (A i)):
  price c (∑ i,(W i).pull (fun l : ∀ i,A i => l i)) = ∑ i,price c (W i):=by
 apply tendsto_nhds_unique_of_eventuallyEq (tendsto_price_impl c _)
  (tendsto_finsetSum _ fun i _ => tendsto_price_impl c (W i))
 refine Eventually.of_forall fun t => ?_
 simp only [pre_eq, ← map_sum]
 congr 1
 funext m
 have coe (s:Finset ι) (f:ι → ℝ):((∑ i∈s,f i:ℝ):EReal) = ∑ i∈s,(f i:EReal):=by
  classical
  induction s using Finset.induction_on <;> simp [*]
 rw [Finset.sum_apply, ← EReal.coe_eq_coe_iff,coe]
 simp only [← signal_eq,Config.factor_sum_aux,Config.factor_pull,
  map_prod,Factor.mapCoeff_pull,Factor.price_pi]
lemma price_shift_impl (W:Config F Λ) (x:Base):
  price c (W.shift x)=price c W:=by
 apply price_eq_bound
 intro _ m
 unfold scan
 rw [Config.factor_shift,Factor.mapCoeff_map,
  Factor.price_invariant (m.invariant _ (isometry_add_right x))]
omit [Nonempty Λ] in
lemma scan_cons (m:Meter F t) (W:Config F Λ) (o:Obs F Λ):
  m.scan (o ::ₘ W) =
   (Factor.mapCoeff m.ι (W.factor t)*Factor.mapCoeff m.ι (o.factor t)).price m.p:=by
 rw [scan,Config.factor_cons,map_mul,mul_comm]
lemma price_collapse_impl (W:Config F Λ) (o:Obs F Λ) (h:o.2.size=0):
  price c (o ::ₘ W)=price c (.record o.2.center o.1.sym ::ₘ W):=by
 apply price_eq_bound
 intro t m
 rw [scan_cons,scan_cons,Obs.factor_record,o.equivalent h t m.read]
lemma price_le_record_impl (W:Config F Λ) (x:Point) (f:Λ → A):
  price c W≤price c (.record x f ::ₘ W):=by
 apply price_le_bound
 intro _ _
 rw [scan_cons,Obs.factor_record,Factor.mapCoeff_record]
 exact Factor.le_price_record ..
lemma Config.Holds.price_record_impl {W:Config F Λ} {x:Point} {f:Λ → A}
  (h:W.Holds x f):price c (.record x f ::ₘ W)=price c W:=by
 apply price_eq_bound
 intro t m
 rw [scan_cons,Obs.factor_record,Factor.mapCoeff_record,
  ((h.factor t).mapCoeff m.ι).mul_record]
 rfl
lemma Config.Holds.price_copy_impl {W:Config F Λ} {x:Point} {f:Λ → A}
  (h:W.Holds x f) (y:Point):
  price c (.record y f ::ₘ W)-price c W ≤
   dist x y*Real.log (Nat.card (Set.range f)):=by
 rw [sub_le_iff_le_add']
 refine price_add_bound c (Eventually.of_forall fun t m => ?_)
 rw [scan_cons,Obs.factor_record,Factor.mapCoeff_record]
 exact ((h.factor t).mapCoeff m.ι).price_copy m.read.realizes m.read.large y
lemma price_triangle_impl {f:Λ → A} {P:Page} {x y:Plane}
  (hx:W.Holds (P.place x) f) (hy:W.Holds (P.place y) f) (z:Plane):
  price c (.record (P.place z) f ::ₘ W)-price c W ≤
   (dist x z+dist y z-dist x y)/2*Real.log (Nat.card (Set.range f)):=by
 rw [sub_le_iff_le_add']
 refine price_add_bound c (Eventually.of_forall fun t m => ?_)
 rw [scan_cons,Obs.factor_record,Factor.mapCoeff_record]
 exact Factor.price_triangle m.read.realizes m.read.large
  (isometry_iff_dist_eq.mpr P.dist_place)
  ((hx.factor t).mapCoeff m.ι) ((hy.factor t).mapCoeff m.ι) z
lemma price_wire_impl (x y:Point):
  price c (.record x id ::ₘ {Obs.record y (id:Λ → Λ)}) =
   dist x y*Real.log (Nat.card Λ):=by
 classical
 refine tendsto_nhds_unique_of_eventuallyEq (tendsto_price_impl c _) tendsto_const_nhds
  (Eventually.of_forall fun t => ?_)
 dsimp only
 rw [pre_eq, ← (pool c t).const (_*_)]
 congr 1
 funext m
 rw [← EReal.coe_eq_coe_iff, ← signal_eq,Config.factor_cons,Config.factor_singleton,
  Obs.factor_record,Obs.factor_record,map_mul,Factor.mapCoeff_record,Factor.mapCoeff_record]
 rcases eq_or_ne x y with rfl | h
 · rw [(Factor.holds_record ..).mul_record]
   simp
 · simpa [h,m.p.width_pair,m.read.realizes x y] using
    (Factor.price_diag (Λ:=Λ) m.p {x,y} (by simp))
lemma price_sensor_move_impl (c:Channel F) (W:Config F Λ) (f:Λ → A)
  (s:Sensor F A) (z:s.I → ℝ) (r:NNReal) (hr:0<r) (hz : ∀ i,0≤z i)
  (hx : ∀ i, -(z i)/(r:ℝ)∈(s.band i).interval):
  let y:=Base.place s.axis.val
  let s':={s with band:=fun i => (s.band i).grow (-(z i)/r)}
  price c ((⟨_,f, .ink s'⟩,⟨y,r⟩) ::ₘ W) ≤
   price c (.record y f ::ₘ (⟨_,f, .ink s⟩,⟨0,r⟩) ::ₘ W) +
    ∑ i,(s.band i).spread (z i):=by
 intro _ _
 refine price_add_bound c (Eventually.of_forall fun t m => ?_)
 rw [scan_cons,scan_cons,Obs.factor_record,Factor.mapCoeff_record,
  Config.factor_cons,map_mul]
 rw [mul_comm _ (Factor.mapCoeff m.ι (W.factor t)),mul_assoc,mul_comm _ (Factor.record _ _)]
 exact s.allow_move m.read f z r hr hz hx _
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD
namespace BSD.H
open Filter Flat Meter Topology
open scoped NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
  {Λ A:Type}
section Dilation
private lemma pose_zero (u:Pose):u.dilate 0=⟨0,0⟩:=by
 obtain ⟨P,⟨x,h⟩,_⟩:=Pages.two u.center u.center
 simp [Pose.dilate, ← h,P.dilate_place (le_refl (0:ℝ))]
private lemma atBase (u:Pose) (a:ℝ≥0) (d:Base):
  (u.dilate a).atBase d=Space.dilate a (u.atBase d):=by
 refine Space.ext ?_ rfl
 simp [Pose.dilate,Pose.atBase,mul_smul]
omit [NumberField F] [Places F] in
private lemma band_factor (b:Band) (e:Axis) (z:Λ → F) (u:Pose) (t:Temp) (a:ℝ≥0):
  b.factor e z (u.dilate a) t =
   Factor.map (Space.dilate a) (Factor.scale a (b.factor e z u t)):=by
 simp [Band.factor,Band.layout,atBase]
 congr 2
 · refine Layout.ext ?_ ?_
   · simp
   funext
   simp [Pose.dilate]
   ring
 · simp [Pose.dilate,mul_assoc]
private lemma obs_factor (o:Obs F Λ) (t:Temp) (a:ℝ≥0):
  (o.dilate a).factor t=Factor.map (Space.dilate a) (Factor.scale a (o.factor t)):=by
 rcases o with ⟨⟨A,f,s|d⟩,u⟩ <;> simp only [Obs.dilate,Obs.factor,Scheme.factor]
 · simp [Sensor.factor,band_factor]; rfl
 · simp [Table.Device.factor,Table.Device.layout,atBase]
   congr 2
   · refine Layout.ext ?_ ?_
     · simp [Pose.dilate]
     funext
     simp [Pose.dilate]
     ring
   · simp [Pose.dilate,mul_assoc]
lemma price_dilate_impl [Finite Λ] [Nonempty Λ] (W:Config F Λ) (a:ℝ≥0):
  price none (W.dilate a)=a*price none W:=by
 rcases eq_or_ne a 0 with rfl | ha
 · rw [NNReal.coe_zero,zero_mul]
   apply price_void
   · simp [Config.spread,Config.dilate,Obs.dilate,pose_zero,Function.comp_def]
   · simp [Config.receipt,Config.dilate,Obs.fee,Obs.dilate,pose_zero,Function.comp_def]
 apply tendsto_nhds_unique_of_eventuallyEq (tendsto_price_impl _ _)
  ((tendsto_price_impl _ _).const_mul _)
 refine Eventually.of_forall fun t => ?_
 have e:(W.dilate a).factor t =
   Factor.map (Space.dilate a) (Factor.scale a (W.factor t)):=by
  unfold Config.dilate
  induction W using Multiset.induction_on <;> simp [*,obs_factor]
 change (W.dilate a).global t=(a:ℝ)*W.global t
 rw [← EReal.coe_eq_coe_iff,EReal.coe_mul, ← Config.geo_eq, ← Config.geo_eq,e]
 exact Factor.price_homogeneous (supply F).geo_homogeneous (by positivity) _
end Dilation
lemma Obs.Interp.factor {r:ℝ} {o p q:Obs F Λ} (h:Interp r o p q)
  (hr:r∈Set.Icc (0:ℝ) 1) (t:Temp):
  Factor.Interp r (o.factor t) (p.factor t) (q.factor t):=by
 rw [Obs.factor,Obs.factor,Obs.factor,h.1,h.2.1]
 rcases q with ⟨⟨A,f,s|d⟩,_⟩
 · exact s.interp f t hr h.2.2
 · exact (d.data t).interpFactor f d.side hr h.2.2
variable [Finite Λ] [Nonempty Λ] (c:Channel F)
lemma price_interp_impl {t:ℝ} (ht:t∈Set.Icc (0:ℝ) 1)
  {ι:Type*} (s:Multiset ι) {x y z:ι → Obs F Λ}
  (h : ∀ i∈s,Obs.Interp t (x i) (y i) (z i)):
  price c (s.map z)≤(1-t)*price c (s.map x)+t*price c (s.map y):=by
 apply price_linear _ ht
 intro _
 induction s using Multiset.induction_on with
 | empty => exact .refl ..
 | cons i s ih =>
   simp only [Multiset.map_cons,Config.factor_cons]
   exact .mul ((h i (by simp)).factor ht _) (ih fun i hi => h i (by simp [hi]))
private lemma extrap {x y a b:ℝ}
  (h : ∀ u:ℝ,1≤u → ∃ w:ℝ,
   y≤(1-1/u)*x+(1/u)*w∧w≤a+u*b):
  y-x≤b:=by
 suffices y-x≤b+0 by simpa
 refine ge_of_tendsto (tendsto_const_nhds.add
  ((tendsto_const_nhds (x:=a-x)).div_atTop tendsto_id)) ?_
 filter_upwards [eventually_ge_atTop 1] with u hu
 obtain ⟨w,hw,hg⟩:=h u hu
 rw [sub_le_iff_le_add]
 apply hw.trans
 have:0<u:=zero_lt_one.trans_le hu
 refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity))).trans_eq ?_
 rw [id_eq]; field_simp; ring
private lemma fraction {u:ℝ} (hu:1≤u):1/u∈Set.Icc (0:ℝ) 1:=
 have h:=zero_lt_one.trans_le hu
 ⟨by positivity,(div_le_one h).mpr hu⟩
lemma deficit_grows (v:Submean F) (W:Config F Λ)
  (a:ℝ≥0) (ha:1≤a):
  deficit v W≤deficit v (W.dilate a):=by
 apply neg_le_neg_iff.mp
 rw [← sub_nonpos]
 refine extrap (a:=0) fun u hu => ?_
 have hpos:=zero_lt_one.trans_le hu
 let b:ℝ≥0:=⟨1+u*((a:ℝ)-1), add_nonneg zero_le_one (mul_nonneg hpos.le (sub_nonneg.mpr ha))⟩

 have e:(a:ℝ)=(1-1/u)+1/u*b:=by rw [show (b:ℝ)=1+u*((a:ℝ)-1) from rfl]; field_simp; ring
 refine ⟨-deficit v (W.dilate b), ?_,by simpa [deficit] using price_le_global_impl (some v) (W.dilate b)⟩
 unfold deficit
 rw [price_dilate_impl,price_dilate_impl]
 have h:price (some v) (W.dilate a) ≤
   (1-1/u)*price (some v) W+(1/u)*price (some v) (W.dilate b):=by
  conv_rhs => lhs; rhs; rw [← Multiset.map_id W]
  apply price_interp_impl _ (fraction hu)
  intro o _
  refine ⟨rfl,rfl,?_⟩
  change Pose.Interp _ o.2 (o.2.dilate b) (o.2.dilate a)
  obtain ⟨P,⟨x,h⟩,_⟩:=Pages.two o.2.center o.2.center
  simp only [Pose.Interp,Pose.dilate, ← h,NNReal.coe_mul,
   P.dilate_place (NNReal.coe_nonneg _)]
  rw [e]
  exact ⟨⟨P,x,_,rfl,rfl,by rw [add_smul,mul_smul]⟩,by ring⟩
 rw [e]
 linarith only [h]
variable (W:Config F Λ) (k:Look F Λ)
private def g (p:Pose):=price c ((k,p) ::ₘ W)
private def recVal (x:Point):=price c (.record x k.sym ::ₘ W)
private lemma convex {r:ℝ} (hr:r∈Set.Icc (0:ℝ) 1) {p q u:Pose} (h:Pose.Interp r p q u):
  g c W k u≤(1-r)*g c W k p+r*g c W k q:=by
 apply price_linear _ hr
 intro t
 simp only [Config.factor_cons]
 exact .mul (Obs.Interp.factor (o:=(k,p)) (p:=(k,q)) (q:=(k,u)) ⟨rfl,rfl,h⟩ hr _) (.refl ..)
private lemma gap (p:Pose) : |g c W k p-recVal c W k p.center| ≤ p.size*k.kind.rate:=by
 have e : ∀ᶠ t in (uTemp:Filter Temp),Obs.fee (k,p) t=p.size*k.kind.rate:=
  k.kind.eventually_rate.mono fun _ h => congrArg ((p.size:ℝ)*·) h
 rw [abs_sub_le_iff]
 constructor <;> rw [sub_le_iff_le_add'] <;> apply price_add_bound <;>
  filter_upwards [e] with t h m <;>
  rw [scan_cons,scan_cons,Obs.factor_record,Factor.mapCoeff_record, ← h]
 · exact (Obs.sandwich m.read (k,p)).1 _
 · exact (Obs.sandwich m.read (k,p)).2 _
private lemma upper (x:Point) (s:ℝ≥0):
  g c W k ⟨x,s⟩≤recVal c W k x+s*k.kind.rate:=
 sub_le_iff_le_add'.mp (abs_le.mp (gap c W k _)).2
private lemma size_aux (x:Point) (s t:ℝ≥0) (hst:s<t):
  |g c W k ⟨x,t⟩-g c W k ⟨x,s⟩| ≤ ((t:ℝ)-s)*k.kind.rate:=by
 rw [abs_sub_le_iff]
 constructor
 · refine extrap (a:=recVal c W k x+s*k.kind.rate) fun u hu => ?_
   have hpos:=zero_lt_one.trans_le hu
   let v:ℝ≥0:=⟨s+u*((t:ℝ)-s), add_nonneg s.coe_nonneg (mul_nonneg hpos.le (sub_nonneg.mpr hst.le))⟩

   have e:(v:ℝ)=s+u*((t:ℝ)-s):=rfl
   refine ⟨g c W k ⟨x,v⟩,convex _ _ _ (fraction hu) (Pose.interpSize _ ?_),
    (upper ..).trans_eq (by rw [e]; ring)⟩
   rw [e]; field_simp; ring
 · have ht:(0:ℝ)<t:=NNReal.coe_pos.mpr (zero_le.trans_lt hst)
   let r:ℝ:=s/t
   have hr:r∈Set.Icc (0:ℝ) 1:=⟨by unfold r; positivity,(div_le_one ht).mpr hst.le⟩
   have e:r*t=(s:ℝ):=div_mul_cancel₀ _ ht.ne'
   have h:=convex c W k hr (p:=⟨x,0⟩) (q:=⟨x,t⟩) (u:=⟨x,s⟩) (Pose.interpSize x (by simp [e]))
   have g₀:g c W k ⟨x,0⟩≤recVal c W k x:=by simpa using upper c W k x 0
   have g₁:recVal c W k x-g c W k ⟨x,t⟩≤t*k.kind.rate:=
    (abs_sub_le_iff.mp (gap c W k ⟨x,t⟩)).2
   rw [← e]
   linarith only [h,mul_le_mul_of_nonneg_left (sub_le_sub_right g₀ _ |>.trans g₁)
    (sub_nonneg.mpr hr.2)]
private lemma center (x y:Point) (s:ℝ≥0):
  g c W k ⟨y,s⟩-g c W k ⟨x,s⟩≤dist x y*Real.log (Nat.card (Set.range k.sym)):=by
 obtain ⟨P,⟨x,rfl⟩,y,rfl⟩:=Pages.two x y
 refine extrap (a:=recVal c W k (P.place x)+s*k.kind.rate) fun u hu => ?_
 have hpos:=zero_lt_one.trans_le hu
 let z:=x+u•(y-x)
 refine ⟨g c W k ⟨P.place z,s⟩,convex _ _ _ (fraction hu) ?_,(upper ..).trans ?_⟩
 · refine ⟨⟨P,x,z,rfl,rfl,?_⟩,by dsimp; ring⟩
   dsimp [z]
   rw [smul_add,smul_smul,div_mul_cancel₀ _ hpos.ne',one_smul,
    ← add_assoc, ← add_smul,sub_add_cancel,one_smul,add_sub_cancel]
 · have ed:dist (P.place x) (P.place z)=u*dist (P.place x) (P.place y):=by
    rw [P.dist_place,P.dist_place,dist_comm x z,dist_comm x y,
     dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hpos.le]
   rw [add_right_comm (recVal _ _ _ (P.place x)), ← mul_assoc, ← ed]
   apply add_le_add_left
   refine price_add_bound c (Eventually.of_forall fun t m => ?_)
   simp only [scan_cons,Obs.factor_record,Factor.mapCoeff_record]
   exact Factor.price_move m.read.realizes m.read.large ..
lemma price_move_impl (p q:Pose):
  |price c ((k,p) ::ₘ W)-price c ((k,q) ::ₘ W)| ≤ k.moveFee p q:=by
 rcases p with ⟨x,s⟩
 rcases q with ⟨y,t⟩
 apply (abs_sub_le _ (g c W k ⟨y,s⟩) _).trans
 apply add_le_add
 · rw [abs_sub_le_iff]
   exact ⟨by rw [dist_comm]; exact center .., center ..⟩
 · dsimp only
   rcases lt_trichotomy t s with h | rfl | h
   · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h.le))]
     exact size_aux c W k y t s h
   · simp [g]
   · rw [abs_sub_comm,abs_sub_comm (s:ℝ),abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h.le))]
     exact size_aux c W k y s t h
lemma price_moves_impl {ι:Type*} (s:Multiset ι) {x y:ι → Obs F Λ}
  (h : ∀ i∈s,(x i).1=(y i).1):
  |price c (s.map x)-price c (s.map y)| ≤
   (s.map (fun i => (x i).1.moveFee (x i).2 (y i).2)).sum:=by
 suffices ∀ B, |price c (B+s.map x)-price c (B+s.map y)| ≤
   (s.map (fun i => (x i).1.moveFee (x i).2 (y i).2)).sum by simpa using this 0
 induction s using Multiset.induction_on with
 | empty => simp
 | cons i s ih =>
   intro B
   simp only [Multiset.map_cons,Multiset.add_cons,Multiset.sum_cons]
   apply (abs_sub_le _ (price c (y i ::ₘ (B+s.map x))) _).trans
   refine add_le_add ?_ (by simpa using ih (fun i hi => h i (by simp [hi])) (y i ::ₘ B))
   have e:=h i (by simp)
   rw [show y i=((x i).1,(y i).2) by rw [e]]
   exact price_move_impl _ _ (x i).1 (x i).2 _
namespace Obs
variable (o:Obs F Λ)
def current (W:Config F Λ) (t:Temp) (k:Scheme F o.1.A):ℝ:=
 (prePrice none (o.change k ::ₘ W) t-prePrice none (o ::ₘ W) t)/o.2.size
lemma tendsto_current (k:Scheme F o.1.A):
  Tendsto (fun t => o.current W t k) uTemp (𝓝 (o.tariff W k)):=
 ((tendsto_price_impl _ _).sub (tendsto_price_impl _ _)).div_const _
lemma current_ok (t:Temp):IsTariff (o.current W t):=by
 rcases eq_or_ne o.2.size 0 with e | h
 · convert isTariff_const 0
   simp [current,e]
 have hp:0<(o.2.size:ℝ):=by positivity
 intro s i
 let cfg x:=o.change (.ink (s.grow i x)) ::ₘ W
 let P x:=prePrice none (cfg x) t
 let b:=s.band i
 refine ⟨⟨convex_Ioo ..,?_⟩,?_⟩
 · intro x hx y hy a r ha hr e
   obtain rfl:a=1-r:=eq_sub_of_add_eq e
   have ht:r∈Set.Icc (0:ℝ) 1:=⟨hr,sub_nonneg.mp ha⟩
   have h:P ((1-r)*x+r*y)≤(1-r)*P x+r*P y:=by
    apply pre_interp _ ht
    simp only [cfg,Config.factor_cons]
    exact .mul (s.interp_grow _ t ht i hx hy rfl _) (.refl ..)
   simp only [Sensor.resp,current,smul_eq_mul, ← mul_div_assoc, ← add_div]
   apply div_le_div_of_nonneg_right _ hp.le
   refine (sub_le_sub_right h _).trans_eq ?_
   dsimp only [P,cfg]; ring
 · have hh {x y δ} (hx:x∈b.interval) (hy:y∈b.interval) (hn:0≤δ)
     (hd:y-x≤δ):
     P y≤P x+o.2.size*(δ*(b.grow y).mass):=by
    apply pre_add_bound
    intro m
    simp only [cfg,scan_cons]
    exact s.allow_grow m.read o.1.sym o.2 i hx hy hn hd _
   intro x hx y hy xy
   unfold Sensor.resp current
   rw [← sub_div,sub_sub_sub_cancel_right]
   constructor
   · apply div_nonneg (sub_nonneg.mpr _) hp.le
     simpa [P,cfg] using hh hy hx le_rfl (sub_nonpos.mpr xy)
   · rw [div_le_iff₀' hp,sub_le_iff_le_add']
     exact hh hx hy (sub_nonneg.mpr xy) le_rfl
lemma isTariff_impl (o:Obs F Λ) (W:Config F Λ):IsTariff (o.tariff W):=
 IsTariff.limit (Eventually.of_forall (o.current_ok W)) fun _ => o.tendsto_current W _
lemma charge_upper:
  UpperLim (fun t => o.1.kind.charge (o.current W t))
   uTemp (o.1.kind.charge (o.tariff W)):=
 o.1.kind.charge_usc (Eventually.of_forall (o.current_ok W)) fun _ => o.tendsto_current W _
lemma tariff_dilate {a:ℝ≥0} (ha:0<a):
  (o.dilate a).tariff (W.dilate a)=o.tariff W:=by
 funext k
 have e (i:Obs F Λ):
   price none (i.dilate a ::ₘ W.dilate a)=a*price none (i ::ₘ W):=by
  simpa [Config.dilate] using price_dilate_impl (i ::ₘ W) a
 unfold tariff
 rw [show (o.dilate a).change k=(o.change k).dilate a from rfl,e,e]
 dsimp only [dilate,Pose.dilate]
 rw [NNReal.coe_mul, ← mul_sub,mul_div_mul_left _ _ (by positivity)]
lemma charge_dilate_aux {a:ℝ≥0} (ha:0<a):
  (o.dilate a).charge (W.dilate a)=o.charge W:=by
 unfold charge
 rw [tariff_dilate _ _ ha]
 simp [dilate,Pose.dilate,ha.ne']
end Obs
lemma Config.charge_dilate_aux {a:ℝ≥0} (ha:0<a):
  (W.dilate a).charge=W.charge:=by
 rw [charge,dilate,markSum_map]
 exact markSum_congr W (fun o B _ => o.charge_dilate_aux B ha)
end BSD.H
namespace BSD.H
open Filter PF Topology
open scoped NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
  {Λ:Type} [Finite Λ]
def Config.Capped (W:Config F Λ):Prop:=
 ∀ s:Finset (FPlace F), ∑ v∈s,wf v*deficit (.full v) W≤W.charge
namespace Obs
def Ready (o:Obs F Λ):Prop:=
 ∀ (W:Config F Λ) (ε:ℝ),0<ε → ∀ᶠ t in (uTemp:Filter Temp),
  Funded t (o.factor t) (W.factor t) (prePrice none (o ::ₘ W) t) (o.charge W+ε)
def Eligible (o:Obs F Λ):Prop := ∀ᶠ r:ℝ≥0 in atTop,(o.dilate r).Ready
def Valid (o:Obs F Λ):Prop:=
 ∀ W:Config F Λ,(∀ o':Obs F Λ,o'.Eligible → Config.Capped (o' ::ₘ W)) →
  Config.Capped (o ::ₘ W)
lemma Eligible.valid {o:Obs F Λ} (h:o.Eligible):o.Valid:=
 fun _ g => g o h
end Obs
variable [Nonempty Λ]
namespace Obs
lemma geo_eq (o:Obs F Λ) (W:Config F Λ) (t:Temp):
  (W.factor t*o.factor t).price (supply F).geo=prePrice none (o ::ₘ W) t:=by
 rw [mul_comm, ← Config.factor_cons,Config.geo_eq]; rfl
lemma ready_zero {o:Obs F Λ} (h:o.2.size=0):o.Ready:=by
 intro W ε he
 refine Eventually.of_forall fun t => ?_
 rw [charge,ite_eq_left h,zero_add]
 refine Funded.subst (o.equivalent h t) ((Funded.record _ _ ?_).mono he.le)
 rw [← Equivalent.geo (o.equivalent h t),geo_eq]
lemma eligible {k:Look F Λ} (K:ℝ)
  (h : ∀ p:Pose,0<(p.size:ℝ) → K≤p.size → Ready (k,p))
  (q:Pose):Eligible (k,q):=by
 rcases eq_or_ne q.size 0 with e | e
 · exact Eventually.of_forall fun _ => ready_zero (by simp [dilate,Pose.dilate,e])
 have hp:0<(q.size:ℝ):=by positivity
 filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (K/(q.size:ℝ)).toNNReal]
  with r hr hk
 refine h (q.dilate r) ?_ ?_ <;> simp only [Pose.dilate,NNReal.coe_mul]
 · positivity
 · exact (div_le_iff₀ hp).mp ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr hk))
end Obs
namespace Config
omit [Nonempty Λ] in
private lemma plus (W:Config F Λ) (b:ℝ):
  markSum W (fun i u => i.charge u+b)=W.charge+Multiset.card W*b:=by
 classical
 rw [charge,markSum_eq,markSum_eq]
 simp
lemma capped_ready (W:Config F Λ) (h : ∀ o∈W,o.Ready):W.Capped:=by
 classical
 intro s
 have lim:Tendsto (fun ε:ℝ => W.charge+Multiset.card W*ε) (𝓝[>] 0) (𝓝 W.charge):=by
  have ct:Continuous (fun ε:ℝ => W.charge+Multiset.card W*ε):=by fun_prop
  simpa [ContinuousWithinAt] using ct.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
 apply ge_of_tendsto lim
 filter_upwards [self_mem_nhdsWithin] with ε he
 have ready : ∀ᶠ t in (uTemp:Filter Temp),
   Funded t (W.factor t) 1 (W.global t) (W.charge+Multiset.card W*ε):=by
  have ho:=(eventually_all_finset W.toFinset).mpr
   (fun i hi => h i (Multiset.mem_toFinset.mp hi) (W.erase i) ε he)
  filter_upwards [ho] with t ht
  rw [← plus]
  refine Funded.multiset _ W _ (by rw [one_mul]; exact (W.geo_eq t).le) ?_
  rintro i u rfl
  rw [one_mul]
  simpa using! ht i (by simp)
 rw [← add_zero (W.charge+_)]
 apply le_of_tendsto_of_tendsto
  (tendsto_finsetSum _ fun _ _ => (tendsto_deficit _ W).const_mul _)
  (tendsto_const_nhds.add ((tendsto_const_nhds (x:=Real.log (Nat.card Λ))).div_atTop uTemp_real))
 filter_upwards [ready] with t ht
 refine ht.cap s (fun v => W.dom_localCost_impl v t)
  (fun v => pre_le_global (some (.full v)) _ _) (W.geo_eq t).ge ?_
 intro v i
 rw [here, ← Factor.price_mapCoeff]
 exact (W.bdd_loc_impl v t i).price_eq.le
lemma capped_eligible (W:Config F Λ) (h : ∀ o∈W,o.Eligible):W.Capped:=by
 classical
 obtain ⟨r,hr,hok⟩:=((eventually_ge_atTop (1:ℝ≥0)).and
  ((eventually_all_finset W.toFinset).mpr fun i hi =>
   h i (Multiset.mem_toFinset.mp hi))).exists
 intro s
 rw [← W.charge_dilate_aux (zero_lt_one.trans_le hr)]
 refine le_trans ?_ (capped_ready (W.dilate r) ?_ s)
 · exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (deficit_grows _ _ _ hr) (wf_pos _).le
 · intro o ho
   obtain ⟨i,hi,rfl⟩:=Multiset.mem_map.mp ho
   exact hok i (Multiset.mem_toFinset.mpr hi)
lemma capped_valid (W:Config F Λ) (h : ∀ o∈W,o.Valid):W.Capped:=by
 suffices ∀ V,(∀ o∈V,o.Eligible) → Capped (W+V) by simpa using this 0 (by simp)
 induction W using Multiset.induction_on with
 | empty => simpa using capped_eligible
 | cons o W ih =>
   intro V hv
   rw [Multiset.cons_add]
   refine h o (by simp) (W+V) fun p hp => ?_
   rw [← Multiset.add_cons]
   apply ih (fun i hi => h i (by simp [hi]))
   simpa [hp] using hv
end Config
lemma Obs.valid_approx {ι:Type*} {l:Filter ι} [l.NeBot] {f:ι → Obs F Λ} {o:Obs F Λ}
  (h : ∀ᶠ i in l,(f i).Eligible)
  (ct : ∀ (c:Channel F) W,
   Tendsto (fun i => price c (f i ::ₘ W)) l (𝓝 (price c (o ::ₘ W))))
  (hc : ∀ W,UpperLim (fun i => (f i).charge W) l (o.charge W)):
  o.Valid:=by
 intro W hw s
 have lim:UpperLim (fun i => Config.charge (f i ::ₘ W)) l (Config.charge (o ::ₘ W)):=by
  simp only [Config.charge,markSum_cons]
  refine (hc W).add (UpperLim.mark_sum _ fun r V _ => ?_)
  unfold Obs.charge
  split
  · exact UpperLim.const _
  apply Scheme.charge_usc _ (Eventually.of_forall fun _ => Obs.isTariff_impl _ _)
  intro _
  unfold Obs.tariff
  simp only [Multiset.cons_swap _ (f _),Multiset.cons_swap _ o]
  exact ((ct _ _).sub (ct _ _)).div_const _
 exact lim.le (tendsto_finsetSum _ fun _ _ => ((ct none W).sub (ct _ W)).const_mul _)
  (h.mono fun i hi => hw _ hi s)
end BSD.H
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
namespace Scales
def high:Ultrafilter ℝ≥0:=Ultrafilter.of atTop
lemma high_le:(high:Filter ℝ≥0)≤atTop:=Ultrafilter.of_le _
def part:ℕ → Ultrafilter Scales
 | 0 => pure 0
 | b+1 => high.bind fun t => (part b).map fun s => s+Pi.single b t
def lex:Ultrafilter Scales:=(Ultrafilter.of atTop).bind part
end Scales
namespace Stock
variable (X:Stock F A)
def through (c:Channel F) (W:Config F A):ℝ:=
 limUnder Scales.lex fun s =>
  price c (X.state.eval s+Config.pull X.sym W)-price c (X.state.eval s)
def entropy (d:Base):ℝ:=X.through none {Obs.record d.place id}
def tariff (o:Obs F A) (W:Config F A) (k:Scheme F o.1.A):ℝ:=
 (X.through none (o.change k ::ₘ W)-X.through none (o ::ₘ W))/o.2.size
def chargeObs (o:Obs F A) (W:Config F A):ℝ:=
 if o.2.size=0 then 0 else o.1.kind.charge (X.tariff o W)
def bill (W:Config F A):ℝ:=
 markSum W X.chargeObs
def Witness (P:Page) (d:Plane):Prop:=
 ∃ i, ∀ s:Scales,
  (X.state.eval s).Holds (P.place ((s i:ℝ)•d)) X.sym
abbrev Also (v:Base):Prop:=
 X.Witness default (Base.plane v)
structure Ready (e:Axis):Prop where
 behind:X.Also (-e.val)
 free_shift (c:Channel F) (W:Config F A) {t:ℝ} (ht:0≤t):
  X.through c (Obs.record (Base.place (t•e.val)) id ::ₘ W.shift (t•e.val)) =
   X.through c W+t*X.entropy e.val
def Step (e:Axis) (Y:Stock F A):Prop:=
 ∃ (k:ℕ) (p:Y.Label → X.Label)
  (d:Coeff Base) (a:Coeff ℝ),
  Function.Surjective p∧Y.sym=X.sym∘p ∧
  d.Supp (Set.Ici (k+X.bound))∧a.Supp (Set.Ici (k+X.bound)) ∧
  ∀ s:Scales,
   ((X.state.eval (fun i => s (k+i))).pull p).shift (-d.eval s)≤Y.state.eval s ∧
   (Y.state.eval s).Holds (Base.place (d.eval s+a.eval s•e.val)) Y.sym
structure Continues (e:Axis) (Y:Stock F A):Prop where
 steps:Relation.ReflTransGen (fun X Y:Stock F A => X.Step e Y) X Y
 le {B:Type} (f:A → B) (d:Base):
  (Y.map f).entropy d≤(X.map f).entropy d
end Stock
def PState.gap [Finite Λ] (S:PState F Λ) (u:Submean F):ℝ:=
 limUnder Scales.lex fun s => deficit u (S.eval s)
namespace DynObs
def eval (o:DynObs F Λ) (s:Scales):Obs F Λ:=(o.1,o.2.eval s)
variable [Finite Λ] (o:DynObs F Λ) (S:PState F Λ)
def tariff (k:Scheme F o.1.A):ℝ:=
 limUnder Scales.lex fun s => (o.eval s).tariff (S.eval s) k
open Classical in
def charge:ℝ:=
 if o.2.size=0 then 0 else o.1.kind.charge (o.tariff S)
end DynObs
namespace PState
variable [Finite Λ] (S:PState F Λ)
def charge:ℝ:=markSum S DynObs.charge
def potential:ℝ:=
 S.charge - ∑' v,wf v*S.gap (.full v)
end PState
namespace HeightGame
structure Box (F:Type) [Field F] [NumberField F] [Places F] where
 A:Type
 X:Stock F A
structure Inputs (F:Type) [Field F] [NumberField F] [Places F] (Λ I:Type) where
 box:I → Box F
 lab : ∀ i,Λ → (box i).X.Label
 bij:Function.Bijective (fun l i => lab i l)
namespace Inputs
variable (u:Inputs F Λ I)
def tuple (l:Λ) (i:I):(u.box i).A:=
 (u.box i).X.sym (u.lab i l)
def Sees (f:Λ → A):Prop := ∀ l l',u.tuple l=u.tuple l' → f l=f l'
variable (del:I → ℕ) (d:I → Coeff Base) (S:PState F Λ)
def batch [Fintype I]:PState F Λ:=
 (∑ i,(((u.box i).X.state.delay (del i)).shift (d i)).pull (u.lab i))+S
structure Valid (b:ℕ):Prop where
 ends (i:I):del i+(u.box i).X.bound≤b
 shift (i:I):(d i).Supp (Set.Ici b)
 supp:S.Supp (Set.Ici b)
 seen : ∀ o∈S,u.Sees o.1.sym
end Inputs
structure Feasible (f:Box F → ℝ):Prop where
 nonneg:0≤f
 bound {Λ I:Type} [Finite Λ] [Nonempty Λ] [Fintype I] (u:Inputs F Λ I)
  {del:I → ℕ} {d:I → Coeff Base} {S:PState F Λ} {b:ℕ} (h:u.Valid del d S b):
  ∑ i,f (u.box i)≤(u.batch del d S).potential
def discount:Box F → ℝ:=Classical.epsilon (Maximal Feasible)
end HeightGame
def Stock.height (X:Stock F A):ℝ:=
 X.state.potential-HeightGame.discount ⟨_,X⟩
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' Λ'' A:Type}
variable [Finite Λ] [Nonempty Λ]
lemma price_sensor_move (c:Channel F) (W:Config F Λ) (f:Λ → A)
  (s:Sensor F A) (z:s.I → ℝ) (r:ℝ≥0) (hr:0<r) (hz : ∀ i,0≤z i)
  (hx : ∀ i, -(z i)/(r:ℝ)∈(s.band i).interval):
  let y:=Base.place s.axis.val
  let s':={s with band:=fun i => (s.band i).grow (-(z i)/r)}
  price c ((⟨_,f, .ink s'⟩,⟨y,r⟩) ::ₘ W) ≤
   price c (.record y f ::ₘ (⟨_,f, .ink s⟩,⟨0,r⟩) ::ₘ W) +
    ∑ i,(s.band i).spread (z i):=by
 exact price_sensor_move_impl c W f s z r hr hz hx
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD
namespace BSD.H.Newton
open Filter
variable {I:Type} [Fintype I]
abbrev Multi (I:Type):=I → ℕ
open Classical in
def e (i:I):Multi I:=Pi.single i 1
omit [Fintype I] in
@[simp] lemma e_self (i:I):e i i=1:=by classical simp [e]
omit [Fintype I] in
@[simp] lemma e_ne {i j:I} (h:j≠i):e i j=0:=by classical simp [e,h]
def wt (w:I → ℝ) (m:Multi I) := ∑ i,w i*m i
@[simp] lemma wt_add (w:I → ℝ) (m n):
  wt w (m+n)=wt w m+wt w n:=by simp [wt,mul_add,Finset.sum_add_distrib]
@[simp] lemma wt_zero (w:I → ℝ):wt w 0=0:=by simp [wt]
@[simp] lemma wt_e (w:I → ℝ) (i):wt w (e i)=w i:=by
 classical
 simp [wt,e,Pi.single_apply]
lemma wf (w:I → ℝ) (hw : ∀ i,0<w i):WellFounded (fun m n => wt w m<wt w n):=by
 let R m n:=wt w m≤wt w n
 have:IsPreorder _ R:={ refl:=fun _ => le_rfl,trans:=fun _ _ _ => le_trans }
 have h:WellQuasiOrdered R:=by
  intro f
  obtain ⟨a,b,hab,he⟩:=wellQuasiOrdered_le f
  exact ⟨a,b,hab,Finset.sum_le_sum fun i _ =>
   mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (he i)) (hw i).le⟩
 exact Subrelation.wf (fun a => ⟨a.le,a.not_ge⟩) h.wellFounded
variable {F:Type} [Field F]
abbrev Vec (I F:Type) [Field F]:=Multi I →₀ F
section
omit [Fintype I]
def shift (i:I):Vec I F →ₗ[F] Vec I F:=Finsupp.lmapDomain F F (· + e i)
@[simp] lemma shift_self (i:I) (T:Vec I F) (m):shift i T (m+e i)=T m:=
 Finsupp.mapDomain_apply_of_injective (add_left_injective _) ..
lemma shift_support {i:I} {T:Vec I F} {n} (h:shift i T n≠0):
  ∃ m,T m≠0∧m+e i=n:=by
 classical
 simpa using Finsupp.mapDomain_support
  (Finsupp.mem_support_iff.mpr h)
def bump (i:I):(Multi I → F) →ₗ[F] (Multi I → F) where
 toFun f m:=if m i=0 then 0 else f (m-e i)
 map_add' _ _:=by ext; simp; split <;> simp
 map_smul' _ _:=by ext; simp
lemma bump_self (i:I) (f:Multi I → F) (m):bump i f (m+e i)=f m:=by simp [bump,show m+e i-e i=m by ext; simp]
lemma bump_zero (i:I) (f:Multi I → F) (m) (h:m i=0):bump i f m=0:=
 ite_eq_left h
lemma e_le (i : I) (m) (h : m i ≠ 0) : e i ≤ m := by
 intro j
 rcases eq_or_ne j i with rfl | g
 · simpa using Nat.one_le_iff_ne_zero.mpr h
 · simp [g]
end
def entry (z:I → F) (m n:Multi I):F:=
 ∏ i,Band.entry (z i) (m i,n i)
def row (z:I → F):Vec I F →ₗ[F] (Multi I → F):=
 Finsupp.linearCombination F (entry z)
open Polynomial in
lemma entry_shift (z:I → F) (i:I) (m):
  entry z (m+e i)=bump i (entry z m)+z i•entry z m:=by
 classical
 let rest (m' n:Multi I) := ∏ j∈Finset.univ.erase i,Band.entry (z j) (m' j,n j)
 have h (u v):entry z u v=Band.entry (z i) (u i,v i)*rest u v:=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
 have hl (n):rest (m+e i) n=rest m n:=
  Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
 have hr (n):rest m (n+e i)=rest m n:=
  Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
 funext n
 rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h,h,hl]
 rcases eq_or_ne (n i) 0 with hn | hn
 · rw [bump_zero _ _ _ hn,hn]
   simp [Band.entry,pow_succ,mul_add]
   ring
 · obtain ⟨w,rfl⟩:=exists_add_of_le (e_le i n hn)
   rw [add_comm (e i) w,bump_self,h,hr]
   simp [Band.entry,pow_succ,mul_add]
   ring
lemma row_shift (z:I → F) (i:I) (T:Vec I F):
  row z (shift i T)=bump i (row z T)+z i•row z T:=by
 induction T using Finsupp.induction_linear with
 | zero => simp
 | add T U ih jh => simp [ih,jh]; abel
 | single => simp [row,shift,entry_shift]; rw [smul_comm]
variable (q:I → I → F)
def step (i:I) (c:F) (T:Vec I F):=
 shift i T-(∑ j,q i j•shift j T)-c•T
lemma row_step (z:I → F) (i:I) (c:F) (T:Vec I F):
  row z (step q i c T) =
   ((z i - ∑ j,q i j*z j)-c)•row z T +
   (bump i (row z T) - ∑ j,q i j•bump j (row z T)):=by
 simp [step,row_shift,sub_smul,mul_smul,Finset.sum_smul,Finset.sum_add_distrib]
 abel
structure Lower (w:I → ℝ) (T:Vec I F) (m:Multi I):Prop where
 diag:T m=1
 lt {n}:n≠m → T n≠0 → wt w n<wt w m
lemma Lower.le {w T} {m:Multi I} (h:Lower (F:=F) w T m) {n} (hn:T n≠0):
  wt w n≤wt w m:=
 if e:n=m then by rw [e] else (h.lt e hn).le
lemma lower_step {w T} {m:Multi I}
  (i:I) (c:F) (hw:0<w i) (hq : ∀ j,q i j≠0 → w j<w i)
  (h:Lower w T m):
  Lower w (step q i c T) (m+e i):=by
 have eq (n) (hn:wt w m+w i≤wt w n):step q i c T n=shift i T n:=by
  have hz:T n=0:=by_contra fun g => ((lt_add_of_pos_right _ hw).trans_le hn).not_ge (h.le g)
  simp only [step,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.finsetSum_apply,hz,smul_zero,sub_zero]
  rw [Finset.sum_eq_zero,sub_zero]
  intro j _
  rw [smul_eq_mul]
  by_contra! hne
  obtain ⟨r,hr,rfl⟩:=shift_support (right_ne_zero_of_mul hne)
  rw [wt_add,wt_e] at hn
  exact (add_lt_add_of_le_of_lt (h.le hr) (hq j (left_ne_zero_of_mul hne))).not_ge hn
 refine ⟨by rw [eq _ (by simp),shift_self,h.diag], ?_⟩
 intro n hn g
 rw [wt_add,wt_e]
 by_contra! hle
 rw [eq n hle] at g
 obtain ⟨r,hr,rfl⟩:=shift_support g
 rw [wt_add,wt_e] at hle
 exact (h.lt (fun e => hn (by rw [e])) hr).not_ge (by linarith only [hle])
variable [NumberField F] [Places F]
lemma abs_sub_le {v:FPlace F} {x y:F} {b:ℝ} (hx:v.abs x≤b) (hy:v.abs y≤b):
  v.abs (x-y)≤b:=by
 rw [sub_eq_add_neg]
 exact (v.isNonarchimedean_abs x (-y)).trans (max_le hx (by simpa))
lemma abs_sum_le {J:Type*} {s:Finset J} {f:J → F} {v:FPlace F} {b:ℝ}
  (hb:0≤b) (h : ∀ j,v.abs (f j)≤b):v.abs (∑ j∈s,f j)≤b:=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa
 | @insert j s hj ih =>
   rw [Finset.sum_insert hj]
   exact (v.isNonarchimedean_abs ..).trans (max_le (h _) ih)
def Safe (v:FPlace F) (w:I → ℝ) (T:Vec I F) (m:Multi I):Prop:=
 ∀ n,v.abs (T n)≤Real.exp (wt w m-wt w n)
lemma safe_step (v:FPlace F) {w T} {m:Multi I}
  (i:I) (c:F) (hc:v.abs c≤Real.exp (w i))
  (hq : ∀ j,v.abs (q i j)≤Real.exp (w i-w j))
  (h:Safe v w T m):
  Safe v w (step q i c T) (m+e i):=by
 intro n
 have hf (j:I):v.abs (shift j T n)≤Real.exp (wt w m+w j-wt w n):=by
  rcases eq_or_ne (shift j T n) 0 with hz | hz
  · rw [hz,map_zero]; positivity
  obtain ⟨r,_,rfl⟩:=shift_support hz
  simpa using h r
 simp only [step,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.finsetSum_apply,
  smul_eq_mul,wt_add,wt_e]
 refine abs_sub_le (abs_sub_le (hf i) (abs_sum_le (by positivity) (fun j => ?_))) ?_
 · rw [map_mul]
   refine (mul_le_mul (hq j) (hf j) (v.abs.nonneg _) (by positivity)).trans_eq ?_
   rw [← Real.exp_add]; ring_nf
 · rw [map_mul]
   refine (mul_le_mul hc (h n) (v.abs.nonneg _) (by positivity)).trans_eq ?_
   rw [← Real.exp_add]; ring_nf
def Mass (σ:IPlace F) (w:I → ℝ) (f:Multi I → F) (b:ℝ):Prop:=
 ∀ s:Finset (Multi I), ∑ n∈s,σ.abs (f n)*Real.exp (wt w n)≤b
namespace Mass
variable {σ:IPlace F} {w:I → ℝ} {f g:Multi I → F} {b c:ℝ}
lemma mono (h:Mass σ w f b) (e:b≤c):Mass σ w f c:=
 fun s => (h s).trans e
lemma add (h:Mass σ w f b) (k:Mass σ w g c):Mass σ w (f+g) (b+c):=by
 intro s
 apply le_trans _ (add_le_add (h s) (k s))
 rw [← Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun n _ => by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (σ.abs.add_le ..) (Real.exp_pos _).le
lemma sub (h:Mass σ w f b) (k:Mass σ w g c):Mass σ w (f-g) (b+c):=by
 rw [sub_eq_add_neg]
 exact h.add (fun s => by simpa using k s)
lemma smul (h:Mass σ w f b) (a:F):Mass σ w (a•f) (σ.abs a*b):=by
 intro s
 simpa [Finset.mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (h s) (σ.abs.nonneg a)
lemma sum {J:Type*} {f:J → Multi I → F} {b:J → ℝ}
  (h : ∀ j,Mass σ w (f j) (b j)) (s:Finset J):
  Mass σ w (∑ j∈s,f j) (∑ j∈s,b j):=by
 classical
 induction s using Finset.induction_on with
 | empty => intro t; simp
 | @insert j s hj ih => simpa [hj] using (h j).add ih
lemma bump_le (h:Mass σ w f b) (i:I):
  Mass σ w (bump i f) (Real.exp (w i)*b):=by
 classical
 intro s
 let t:=s.preimage (· + e i) (add_left_injective _).injOn
 apply le_trans _ (mul_le_mul_of_nonneg_left (h t) (Real.exp_pos _).le)
 rw [Finset.mul_sum]
 apply ge_of_eq
 refine Finset.sum_of_injOn (· + e i) (add_left_injective _).injOn
  (fun _ hx => by simpa [t] using hx) ?_ ?_
 · intro n hn hi
   rw [bump_zero,map_zero,zero_mul]
   by_contra g
   obtain ⟨r,er⟩:=exists_add_of_le (e_le i n g)
   rw [add_comm] at er
   exact hi ⟨r,Finset.mem_preimage.mpr (by rwa [← er]),er.symm⟩
 · intro _ _
   rw [bump_self,wt_add,wt_e,Real.exp_add]
   ring
end Mass
def radius (σ:IPlace F) (w:I → ℝ) (z:I → F) (i:I) (c:F):=
 σ.abs ((z i - ∑ j,q i j*z j)-c) +
  (Real.exp (w i) + ∑ j,σ.abs (q i j)*Real.exp (w j))
lemma mass_step (σ:IPlace F) (w:I → ℝ) (z:I → F) (i:I) (c:F) {T b}
  (h:Mass σ w (row z T) b):
  Mass σ w (row z (step q i c T)) (radius q σ w z i c*b):=by
 rw [row_step,radius,add_mul,add_mul,Finset.sum_mul]
 simp only [mul_assoc]
 exact (h.smul _).add ((h.bump_le i).sub (Mass.sum (fun _ => (h.bump_le _).smul _) _))
lemma radius_ge (σ:IPlace F) (w:I → ℝ) (z:I → F) (i:I) (c:F):
  Real.exp (w i)≤radius q σ w z i c:=
 (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
  mul_nonneg (σ.abs.nonneg _) (Real.exp_pos _).le)).trans
  (le_add_of_nonneg_left (σ.abs.nonneg _))
def waste (v:I → ℝ) (m:Multi I) := ∑ i,if m i=0 then 0 else v i
lemma waste_shift (v:I → ℝ) (m:Multi I) (i:I):
  waste v (m+e i)=waste v m+(if m i=0 then v i else 0):=by
 rw [← sub_eq_iff_eq_add',waste,waste, ← Finset.sum_sub_distrib,Finset.sum_eq_single i]
 · simp; split <;> simp
 · intro j _ hj; simp [hj]
 · simp
variable (B:I → F)
structure Stamp (m:Multi I) (T:Vec I F):Prop where
 lower (w:I → ℝ):(∀ i,0<w i) →
  (∀ i j,q i j≠0 → w j<w i) → Lower w T m
 safe (v:FPlace F) (w:I → ℝ):
  (∀ i,v.abs (B i)≤Real.exp (w i)) →
  (∀ i j,v.abs (q i j)≤Real.exp (w i-w j)) → Safe v w T m
 arch (σ:IPlace F) (u v:I → ℝ) (z:I → F):
  (∀ i,0≤v i) →
  (∀ i,radius q σ u z i 0*radius q σ u z i (B i)≤Real.exp (2*(u i+v i))) →
  Mass σ u (row z T) (Real.exp (wt (u+v) m+waste v m))
lemma stamp_zero:Stamp q B 0 (Finsupp.single 0 1):=by
 classical
 constructor
 · exact fun _ _ _ => ⟨by simp,fun hn h => (h (by simp [hn])).elim⟩
 · intro _ _ _ _ n
   rcases eq_or_ne n 0 with rfl | hn
   · simp
   · simpa [hn] using (Real.exp_pos _).le
 · intro σ u v z _ _ s
   have h n:(row z (Finsupp.single 0 1)) n=if n=0 then 1 else 0:=by
    simp [row,entry,Band.entry,Polynomial.coeff_one,Finset.prod_boole,funext_iff]
   simp [h,waste]
   split <;> simp
lemma stamp_one {m T} (h:Stamp q B m T) (i) (hi:m i=0):
  Stamp q B (m+e i) (step q i 0 T):=by
 constructor
 · exact fun w hw g => lower_step _ _ _ (hw _) (g _) (h.lower w hw g)
 · exact fun v w hw g => safe_step _ _ _ _ (by rw [map_zero]; positivity) (g _)
    (h.safe v w hw g)
 · intro σ u v z hv hg
   have hr:radius q σ u z i 0≤Real.exp (u i+v i+v i):=by
    have lo:=(Real.exp_pos _).le.trans (radius_ge q σ u z i 0)
    apply le_of_mul_le_mul_right _ (Real.exp_pos (u i))
    rw [← Real.exp_add,show u i+v i+v i+u i=2*(u i+v i) by ring]
    exact (mul_le_mul_of_nonneg_left (radius_ge ..) lo).trans (hg i)
   apply (mass_step _ _ _ _ _ _ (h.arch σ u v z hv hg)).mono
   apply (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans_eq
   rw [← Real.exp_add,wt_add,wt_e,Pi.add_apply,waste_shift,ite_eq_left hi]
   ring_nf
lemma stamp_two {m T} (h:Stamp q B m T) (i):
  Stamp q B (m+e i+e i) (step q i (B i) (step q i 0 T)):=by
 constructor
 · exact fun w hw g => lower_step _ _ _ (hw _) (g _)
    (lower_step _ _ _ (hw _) (g _) (h.lower w hw g))
 · exact fun v w hw g => safe_step _ _ _ _ (hw i) (g _)
    (safe_step _ _ _ _ (by rw [map_zero]; positivity) (g _) (h.safe v w hw g))
 · intro σ u v z hv hg
   apply (mass_step _ _ _ _ _ _ (mass_step _ _ _ _ _ _ (h.arch σ u v z hv hg))).mono
   rw [mul_left_comm, ← mul_assoc]
   apply (mul_le_mul_of_nonneg_right (hg i) (Real.exp_pos _).le).trans
   simp only [← Real.exp_add,Real.exp_le_exp,wt_add,wt_e,Pi.add_apply,waste_shift]
   split_ifs <;> linarith only [hv i]
lemma stamp (m:Multi I) : ∃ T,Stamp q B m T:=by
 let w:I → ℝ:=fun _ => 1
 induction m using (wf w (fun _ => zero_lt_one)).induction with
 | h m ih =>
   by_cases h : ∀ i,m i=0
   · obtain rfl:m=0:=funext h
     exact ⟨_,stamp_zero q B⟩
   obtain ⟨i,hi⟩:=not_forall.mp h
   obtain ⟨r,rfl⟩:=exists_add_of_le (e_le i m hi)
   rw [add_comm]
   by_cases hr:r i=0
   · obtain ⟨_,hT⟩:=ih r (by simp [w])
     exact ⟨_,stamp_one q B hT i hr⟩
   obtain ⟨s,rfl⟩:=exists_add_of_le (e_le i r hr)
   obtain ⟨_,hT⟩:=ih s (by
    rw [wt_add,wt_add,wt_e,show w i=1 from rfl]; linarith)
   rw [add_comm (e i) s]
   exact ⟨_,stamp_two q B hT i⟩
omit [NumberField F] [Places F] in
lemma row_expand (T:Vec I F) (z:I → F) (n):
  row z T n = ∑ k∈T.support,T k*entry z k n:=by
 rw [row,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply]; rfl
omit [NumberField F] [Places F] in
lemma row_diag [DecidableEq (Multi I)] (T:Vec I F) (z:I → F) (n m)
  (h:T m=1):
  row z T n=entry z m n + ∑ k∈T.support.erase m,T k*entry z k n:=by
 rw [row_expand, ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.mpr
   (show T m≠0 from h.trans_ne one_ne_zero)),h,one_mul]
lemma row_integral (T:Vec I F) (v:FPlace F) (z:I → F)
  (h : ∀ k,v.abs (T k)≤1) (hz : ∀ i,v.abs (z i)≤1)
  (n):v.abs (row z T n)≤1:=by
 rw [row_expand]
 apply abs_sum_le zero_le_one
 intro k
 rw [map_mul,entry,map_prod]
 exact le_trans (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => v.abs.nonneg _) (h k))
  (Finset.prod_le_one₀ (fun _ _ => v.abs.nonneg _) (fun _ _ => Band.entry_le (hz _) _))
end BSD.H.Newton
namespace BSD.H.Sensor
open Filter Newton Topology PF
variable {F:Type} [Field F] [NumberField F] [Places F]
  {A:Type} (s:Sensor F A)
abbrev M:=Multi s.I
abbrev Pair:=s.M×s.M
def plain (x:A) (r:s.Pair):=entry (fun i => s.z i x) r.1 r.2
abbrev u (σ:IPlace F) (i:s.I):=s.cert.u i σ
abbrev v (σ:IPlace F) (i:s.I):=s.cert.v i σ
def gross (σ:IPlace F) := ∑ i,s.v σ i
def Clean (dye:A → s.Pair → F) (w:s.I → ℝ):Prop:=
 (∀ i,0<w i) ∧
  TriStep 1 (wt w) (fun m (r:A×s.M) => s.plain r.1 (m,r.2))
   (fun m r => dye r.1 (m,r.2))
structure Dye where
 val:A → s.Pair → F
 clean : ∀ᶠ r:ℝ in atTop, ∀ᶠ w in 𝓝 (fun i => r*(s.band i).a),s.Clean val w
 basic : ∀ᶠ v in cofinite, ∀ x,BasicAt v (val x)
 arch (x:A) (σ:IPlace F) (m:s.M):
  Mass σ (s.u σ) (fun n => val x (m,n))
   (Real.exp (wt (s.u σ+s.v σ) m+s.gross σ))
private def rim:=(atTop:Filter ℝ).bind (fun r => 𝓝 (fun i => r*(s.band i).a))
private lemma rim_aux (g:(s.I → ℝ) → ℝ) (hg:Continuous g) {c:ℝ} (hc:0<c)
  (h : ∀ r,g (fun i => r*(s.band i).a)=r*c) (x:F):
  ∀ᶠ w in s.rim,0<g w ∧ ∀ v:FPlace F,v.abs x≤Real.exp (g w):=by
 obtain ⟨b,hb,hx⟩:=abs_bound x
 change ∀ᶠ r:ℝ in atTop, ∀ᶠ w in 𝓝 (fun i => r*(s.band i).a),_
 filter_upwards [eventually_gt_atTop (b/c)] with r hr
 have:b<g (fun i => r*(s.band i).a):=by rw [h]; exact (div_lt_iff₀ hc).mp hr
 exact (hg.continuousAt.eventually (lt_mem_nhds this)).mono fun w hw =>
  ⟨hb.trans_lt hw,fun v => (hx v).trans (Real.exp_le_exp.mpr hw.le)⟩
lemma exists_dye:Nonempty s.Dye:=by
 classical
 obtain ⟨q,B,hq,hg⟩:=s.cert.gauge
 choose T h using stamp q B
 refine ⟨⟨fun x r => row (fun i => s.z i x) (T r.1) r.2, ?_,?_,?_⟩⟩
 · change ∀ᶠ w in s.rim,s.Clean _ w
   have h1:=eventually_all.mpr (fun i => s.rim_aux (fun w => w i)
    (continuous_apply _) (s.band i).pos (fun _ => rfl) (B i))
   have h2:=eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    eventually_all.mpr (fun hij => s.rim_aux (fun w => w i-w j) (by fun_prop)
     (sub_pos.mpr (hq i j hij)) (fun _ => (mul_sub ..).symm) (q i j))))
   filter_upwards [h1,h2] with w hw hq
   have hp i:=(hw i).1
   refine ⟨hp,fun m => ?_⟩
   have low:=(h m).lower w hp (fun i j hij => sub_pos.mp (hq i j hij).1)
   refine ⟨(T m).support.erase m,T m,fun k hk =>
    ⟨low.lt (Finset.mem_erase.mp hk).1
     (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hk).2),fun v => ?_⟩,
    fun _ => row_diag _ _ _ _ low.diag⟩
   rw [one_mul]
   refine (h m).safe v w (fun i => (hw i).2 v) (fun i j => ?_) k
   rcases eq_or_ne (q i j) 0 with e | e
   · rw [e,map_zero]; positivity
   · exact (hq i j e).2 v
 · filter_upwards [eventually_all.mpr (fun i => cofinite_abs (B i)),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => cofinite_abs (q i j)))]
    with v hb hq x r
   refine row_integral _ _ _ (fun k => ?_) (fun _ => s.integral ..) _
   simpa [wt] using (h r.1).safe v 0 (by simpa) (by simpa) k
 · intro x σ m
   have hv i : 0 ≤ s.v σ i := s.cert.nonneg ..
   refine ((h m).arch σ (s.u σ) (s.v σ) _ hv (fun i => by
    simpa [radius] using hg i x σ)).mono ?_
   exact Real.exp_le_exp.mpr (add_le_add le_rfl (Finset.sum_le_sum fun _ _ =>
    by split <;> first | exact le_rfl | exact hv _))
private lemma geometric (δ:ℝ) (hδ:0<δ):
  ∃ C:ℝ,Total (fun m:s.M => Real.exp (-wt (fun _ => δ) m)) (Real.exp C):=by
 have hgeom:=hasSum_geometric_of_lt_one (Real.exp_pos (-δ)).le
  (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
 have h:Total (fun n:ℕ => Real.exp (-(δ*n))) (1-Real.exp (-δ))⁻¹:=by
  simp_rw [mul_comm δ, ← mul_neg,Real.exp_nat_mul]
  have hp : ∀ n:ℕ,0≤Real.exp (-δ)^n:=fun _ => by positivity
  exact ⟨hp,fun t => sum_le_hasSum t (fun _ _ => hp _) hgeom⟩
 have hp:0<(1-Real.exp (-δ))⁻¹:=
  inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ)))
 use ∑ _:s.I,Real.log (1-Real.exp (-δ))⁻¹
 simp only [wt,← Finset.sum_neg_distrib,Real.exp_sum,Real.exp_log hp]
 exact Total.pi (fun _ => h)
def penalty (δ:ℝ) (C:IPlace F → ℝ) (p:s.Pair) (σ:IPlace F):=
 wt (fun i => s.u σ i+(s.v σ i+δ)) p.1-wt (s.u σ) p.2+C σ
lemma Dye.cover {s:Sensor F A} (D:s.Dye) (δ:ℝ) (hδ:0<δ):
  ∃ C, ∀ x,Fits (D.val x) (s.penalty δ C) 1:=by
 classical
 obtain ⟨c,hc⟩:=s.geometric δ hδ
 refine ⟨fun σ => s.gross σ+c,fun x => fit ?_⟩
 intro σ t
 have ht:t⊆(t.image Prod.fst) ×ˢ (t.image Prod.snd):=
  fun _ hp => Finset.mem_product.mpr
   ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
 apply (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ =>
   mul_nonneg (σ.abs.nonneg _) (Real.exp_pos _).le)).trans
 rw [Finset.sum_product, ← Real.exp_zero, ← add_neg_cancel c,Real.exp_add]
 apply le_trans _ (mul_le_mul_of_nonneg_right (hc.bound (t.image Prod.fst)) (Real.exp_pos _).le)
 rw [Finset.sum_mul]
 refine Finset.sum_le_sum fun m _ => ?_
 let z := -wt (fun i => s.u σ i+(s.v σ i+δ)) m-(s.gross σ+c)
 have e (n:s.M):
   -s.penalty δ (fun τ => s.gross τ+c) (m,n) σ=wt (s.u σ) n+z:=by
  dsimp [penalty,z]; ring
 simp_rw [e,Real.exp_add, ← mul_assoc]
 rw [← Finset.sum_mul]
 apply (mul_le_mul_of_nonneg_right (D.arch x σ m _) (Real.exp_pos _).le).trans_eq
 rw [← Real.exp_add, ← Real.exp_add]
 simp [z,wt,add_mul,Finset.sum_add_distrib]
 ring_nf
end BSD.H.Sensor
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H.Scales
open Filter Set
open scoped Topology NNReal
variable {X Y Z:Type*}
def Iterates (l:Filter X) (outer:Filter Y) (inner:Filter Z) (mk:Y → Z → X):Prop:=
 ∀ p:X → Prop,(∀ᶠ x in l,p x) ↔ ∀ᶠ y in outer, ∀ᶠ z in inner,p (mk y z)
namespace Iterates
variable {l:Filter X} {ly:Filter Y} {lz:Filter Z} {mk:Y → Z → X}
  {W:Type*} [TopologicalSpace W] {f:X → W} {g:Y → W} {w:W}
lemma combine (h:Iterates l ly lz mk)
  (hin : ∀ᶠ y in ly,Tendsto (fun z => f (mk y z)) lz (𝓝 (g y)))
  (hout:Tendsto g ly (𝓝 w)):
  Tendsto f l (𝓝 w):=by
 intro U hU
 apply (h _).mpr
 filter_upwards [hin,hout.eventually (eventually_mem_nhds_iff.mpr hU)] with y hy hy'
 exact hy hy'
lemma outer [RegularSpace W] [lz.NeBot] (h:Iterates l ly lz mk)
  (hall:Tendsto f l (𝓝 w))
  (hin : ∀ᶠ y in ly,Tendsto (fun z => f (mk y z)) lz (𝓝 (g y))):
  Tendsto g ly (𝓝 w):=by
 intro U hU
 obtain ⟨T,hT,c,sub⟩:=exists_mem_nhds_isClosed_subset hU
 change ∀ᶠ y in ly,g y∈U
 filter_upwards [hin,(h _).mp (hall.eventually hT)] with y hy hy'
 exact sub (c.mem_of_tendsto hy hy')
end Iterates
variable {b n:ℕ}
lemma part_succ (b):
  Iterates (part (b+1)) high (part b) (fun (r:ℝ≥0) (s:Scales) => s+Pi.single b r):=by
 intro p
 rw [part]
 rfl
lemma lex_def {p:Scales → Prop}:
  (∀ᶠ s in (lex:Filter Scales),p s) ↔
   ∀ᶠ n in (Ultrafilter.of (atTop (α:=ℕ)):Filter ℕ), ∀ᶠ s in (part n:Filter Scales),p s:=Iff.rfl
abbrev early (n:ℕ):Filter Scales:=part n
abbrev stream:Filter Scales:=lex
def First (b : ℕ) (s : Scales) : Prop := ∀ i, b ≤ i → s i = 0
lemma zero_first (b):First b 0:=fun _ _ => rfl
lemma First.add {s t:Scales} (h:First b s) (h':First b t):First b (s+t):=
 fun i hi => by simp [h _ hi,h' _ hi]
lemma First.mono {s} (h:First b s) (le:b≤n):First n s:=fun i hi => h i (le.trans hi)
lemma single_first {i} (h:i<b) (x):First b (Pi.single i x):=by
 intro j hj
 have:j≠i:=by omega
 simp [this]
lemma eventually_first (b) : ∀ᶠ s in early b,First b s:=by
 induction b with
 | zero =>
   rw [early,part]
   exact zero_first _
 | succ b ih =>
   exact (part_succ b _).mpr (.of_forall fun _ =>
    ih.mono fun _ h => (h.mono (Nat.le_succ _)).add (single_first (Nat.lt_succ_self _) _))
def drop (b:ℕ) (s:Scales):Scales:=fun i => s (b+i)
def pad (b:ℕ) (s:Scales):Scales:=fun i => if i<b then 0 else s (i-b)
def splice (b:ℕ) (s t:Scales):Scales:=fun i => if i<b then s i else t i
def clip (b:ℕ) (s:Scales):Scales:=splice b s 0
lemma clip_first (b s):First b (clip b s):=fun _ hi => ite_eq_right (not_lt.mpr hi)
lemma First.clip {s} (h:First b s):clip b s=s:=by
 funext i; dsimp [Scales.clip,splice]
 split; rfl; exact (h _ (by omega)).symm
lemma First.drop {s} (h:First b s):drop b s=0:=
 funext fun i => h (b+i) (by omega)
@[simp] lemma drop_pad (b s):drop b (pad b s)=s:=by
 funext i
 simp [drop,pad]
lemma clip_add (b s t):clip b (s+t)=clip b s+clip b t:=by
 funext i; dsimp [clip,splice]; split <;> simp
@[simp] lemma clip_pad (b s):clip b (pad b s)=0:=by
 funext i; dsimp [clip,splice,pad]; split <;> rfl
@[simp] lemma drop_add (b s t):drop b (s+t)=drop b s+drop b t:=rfl
@[simp] lemma pad_zero (b):pad b 0=0:=by funext; simp [pad]
lemma pad_add (b s t):pad b (s+t)=pad b s+pad b t:=by
 funext i; dsimp [pad]; split <;> simp
lemma pad_single (b i x):pad b (Pi.single i x)=Pi.single (b+i) x:=by
 funext j
 rcases lt_or_ge j b with h|h
 · have:j≠b+i:=by omega
   simp [pad,h,this]
 obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le h
 simp [pad,Pi.single_apply]
lemma splice_eq (b s t):splice b s t=clip b s+pad b (drop b t):=by
 funext i
 dsimp [clip,splice,pad,drop]
 split
 · simp
 · simp [show b+(i-b)=i by omega]
lemma clip_eq (s:Scales) {i} (hi:i<b):clip b s i=s i:=ite_eq_left hi
lemma part_add (b n):
  Iterates (early (b+n)) (early n) (early b) (fun t s => s+pad b t):=by
 induction n with
 | zero =>
   intro p
   change _ ↔ ∀ᶠ t in (part 0:Filter Scales),_
   rw [part]
   change (∀ᶠ s in early b,p s) ↔ ∀ᶠ s in early b,p (s+pad b 0)
   simp
 | succ n ih =>
   intro p
   rw [← Nat.add_assoc,part_succ (b+n),part_succ n]
   simp_rw [pad_add,pad_single,← add_assoc]
   exact eventually_congr (.of_forall fun r => ih _)
lemma part_drop (b n):Tendsto (drop b) (early (b+n)) (early n):=by
 intro p hp
 exact (part_add b n _).mpr ((show ∀ᶠ t in early n,t∈p from hp).mono fun t ht =>
  (eventually_first b).mono fun s hs => show drop b _∈p by simpa [hs.drop])
lemma part_clip (h:b≤n):Tendsto (clip b) (early n) (early b):=by
 obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le h
 intro p hp
 apply (part_add b m _).mpr (.of_forall fun t => ?_)
 change ∀ᶠ s in early b,s∈p at hp
 filter_upwards [eventually_first b,hp] with s hs hp'
 show clip b _∈p
 simpa [clip_add,hs.clip]
lemma lex_of_large (b:ℕ) {p:Scales → Prop}
  (h : ∀ n≥b, ∀ᶠ s in early n,p s):
  ∀ᶠ s in stream,p s:=
 lex_def.mpr (Ultrafilter.of_le _ ((eventually_ge_atTop b).mono h))
lemma lex_clip (b):Tendsto (clip b) stream (early b):=by
 intro p hp
 exact lex_of_large b fun _ hn => part_clip hn hp
lemma drop_clip (b k):Tendsto (fun s => clip b (drop k s)) stream (early b):=by
 intro p hp
 apply lex_of_large (k+b)
 intro n hn
 obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le (show k≤n by omega)
 exact ((part_clip (show b ≤ m by omega)).comp (part_drop k m)) hp
lemma marginal {l:Ultrafilter X} {r:Ultrafilter Y} {f:X → Y}
  (h:Tendsto f l r) {p:Y → Prop}:
  (∀ᶠ x in (l:Filter X),p (f x)) ↔ ∀ᶠ y in (r:Filter Y),p y:=by
 have:l.map f=r:=Ultrafilter.coe_le_coe.mp h
 rw [← this]
 rfl
lemma eventual_dep {p:Scales → Prop} (h:DependsOn p (Iio b)):
  (∀ᶠ s in stream,p s) ↔ ∀ᶠ s in early b,p s:=by
 rw [← marginal (lex_clip b)]
 exact eventually_congr (.of_forall fun s => (h (fun _ hi => clip_eq s hi)).symm.to_iff)
lemma eventual_drop {p:Scales → Prop} (h:DependsOn p (Iio b)) (k):
  (∀ᶠ s in stream,p (drop k s)) ↔ ∀ᶠ s in stream,p s:=by
 rw [eventual_dep h, ← marginal (drop_clip b k)]
 exact eventually_congr (.of_forall fun s => (h (fun _ hi => clip_eq (drop k s) hi)).symm.to_iff)
lemma tendsto_drop {f:Scales → X} (h:DependsOn f (Iio b)) (k) {l:Filter X}:
  Tendsto (fun s => f (drop k s)) stream l ↔ Tendsto f stream l:=by
 rw [tendsto_iff_forall_eventually_mem,tendsto_iff_forall_eventually_mem]
 exact forall_congr' fun p => forall_congr' fun _ =>
  eventual_drop (p:=fun s => f s∈p) (b:=b) (fun s t g => by simp only [h g]) k
lemma lex_splice (b):Iterates stream stream stream (fun t s => splice b s t):=by
 intro p
 rw [lex_def,lex_def (p:=fun t => ∀ᶠ s in stream,p (splice b s t))]
 refine eventually_congr (((eventually_ge_atTop b).filter_mono (Ultrafilter.of_le _)).mono ?_)
 rintro n hn
 obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hn
 simp_rw [splice_eq]
 rw [part_add b m, ← marginal (part_drop b m)]
 exact eventually_congr (.of_forall fun t => (marginal (lex_clip b)).symm)
lemma part_proj_last (b):Tendsto (fun s:Scales => s b) (early (b+1)) high:=by
 intro p hp
 apply (part_succ b _).mpr
 filter_upwards [show ∀ᶠ r in (high:Filter ℝ≥0),r∈p from hp] with r hr
 filter_upwards [eventually_first b] with s hs
 simpa [hs b le_rfl]
lemma part_proj {i:ℕ} (h:i<b):
  Tendsto (fun s:Scales => s i) (early b) high:=
 ((part_proj_last i).comp (part_clip h)).congr (fun s => clip_eq s (Nat.lt_succ_self _))
lemma lex_proj (i:ℕ):Tendsto (fun s:Scales => s i) stream high:=
 fun _ hp => lex_of_large (i+1) fun _ h => part_proj h hp
lemma lex_atTop (i:ℕ):Tendsto (fun s:Scales => s i) stream atTop:=
 (lex_proj i).mono_right high_le
lemma part_large {x:Scales} (hx:First b x):
  ∀ᶠ s in early b, x ≤ s := by
 have : ∀ᶠ s in early b, ∀ i : Fin b, x i ≤ s i :=
  eventually_all.mpr fun i => ((part_proj i.isLt).mono_right high_le).eventually
   (eventually_ge_atTop _)
 refine this.mono fun s hs i => ?_
 rcases lt_or_ge i b with h|h
 · exact hs ⟨i,h⟩
 rw [hx i h]
 exact zero_le
def cons (r:ℝ≥0) (s:Scales):Scales:=(Nat.casesOn · r s)
@[simp] lemma cons_zero (r s):cons r s 0=r:=rfl
@[simp] lemma cons_succ (r s i):cons r s (i+1)=s i:=rfl
@[simp] lemma drop_one_cons (r s):drop 1 (cons r s)=s:=by
 funext i
 rw [drop,add_comm]
 rfl
@[simp] lemma cons_drop (s:Scales):cons (s 0) (drop 1 s)=s:=by
 funext i
 cases i
 · rfl
 simp [drop,add_comm]
lemma cons_add (r t s u):cons (r+t) (s+u)=cons r s+cons t u:=by
 funext i; cases i <;> rfl
lemma cons_smul (c r:ℝ≥0) (s):cons (c*r) (c•s)=c•cons r s:=by
 funext i; cases i <;> rfl
lemma First.drop_left {k n} {s} (h:First (k+n) s):First n (Scales.drop k s):=
 fun i hi => h (k+i) (by omega)
lemma splice_left {f:Scales → X} (h:DependsOn f (Iio b)) (s t):
  f (splice b s t)=f s:=
 h fun _ hi => ite_eq_left hi
lemma splice_right {f:Scales → X} (h:DependsOn f (Ici b)) (s t):
  f (splice b s t)=f t:=
 h fun _ hi => ite_eq_right (not_lt.mpr hi)
@[simp] lemma splice_here (b s t):splice b s t b=t b:=ite_eq_right (lt_irrefl b)
lemma tendsto_marginal {l:Ultrafilter X} {r:Ultrafilter Y} {f:X → Y}
  (h:Tendsto f l r) (g:Y → Z) (k:Filter Z):
  Tendsto (fun x => g (f x)) l k ↔ Tendsto g r k:=by
 have:l.map f=r:=Ultrafilter.coe_le_coe.mp h
 rw [← this,Ultrafilter.coe_map,tendsto_map'_iff]
 rfl
lemma tendsto_fresh [TopologicalSpace X] [RegularSpace X] (b:ℕ)
  {f:Scales → X} {x} (h:Tendsto f stream (𝓝 x)) (g:ℝ≥0 → X)
  (hg : ∀ t,Tendsto (fun s => f (splice b s t)) stream (𝓝 (g (t b)))):
  Tendsto g high (𝓝 x):=
 (tendsto_marginal (lex_proj b) ..).mp ((lex_splice b).outer h (.of_forall hg))
end CurveBSD.BSD.H.Scales
end
section
open Filter
namespace CurveBSD.BSD.H.Scales
open Filter Set
open scoped Topology NNReal
structure Slope (f:ℝ≥0 → ℝ) (m:ℝ):Prop where
 upper (s t:ℝ≥0):f (s+t)≤f s+t*m
 lower : ∃ C:ℝ, ∀ t:ℝ≥0,t*m≤f t+C
namespace Slope
variable {f:ℝ≥0 → ℝ} {m:ℝ}
lemma antitone (h:Slope f m):Antitone (fun t => f t-t*m):=by
 intro s t le
 obtain ⟨t,rfl⟩:=exists_add_of_le le
 push_cast; linarith [h.upper s t]
lemma bdd (h:Slope f m):BddBelow (range (fun t => f t-t*m)):=by
 obtain ⟨C,hC⟩:=h.lower
 exact ⟨-C,forall_mem_range.mpr fun t => by linarith [hC t]⟩
lemma tends (h:Slope f m):
  Tendsto (fun t => f t-t*m) atTop (𝓝 (⨅ t,f t-t*m)):=
 tendsto_atTop_ciInf h.antitone h.bdd
lemma add (h:Slope f m) (s:ℝ≥0):
  Tendsto (fun t => f (t+s)-f t) atTop (𝓝 (s*m)):=by
 have g:=(h.tends.comp
  (tendsto_atTop_mono (fun t => show t≤t+s by simp) tendsto_id
   : Tendsto (· + s) atTop atTop)).sub h.tends
 rw [sub_self] at g
 have g':=g.add_const (s*m)
 rw [zero_add] at g'
 exact g'.congr fun t => by simp only [Function.comp_apply]; push_cast; ring
end Slope
lemma tends_shift (s:ℝ≥0):Tendsto (· - s) atTop atTop:=
 tendsto_atTop.2 fun x =>
  (eventually_ge_atTop (x+s)).mono fun _ ht => le_tsub_of_add_le_right ht
lemma Slope.sub {f m} (h:Slope f m) (s:ℝ≥0):
  Tendsto (fun t => f t-f (t-s)) atTop (𝓝 (s*m)):=by
 refine ((h.add s).comp (tends_shift s)).congr' ?_
 filter_upwards [eventually_ge_atTop s] with t ht
 simp only [Function.comp_apply,tsub_add_cancel_of_le ht]
variable {X Y Z:Type*}
def Short (f:Scales → X):Prop := ∃ n,DependsOn f (Iio n)
lemma Short.map {f:Scales → X} (h:Short f) (g:X → Y):Short (fun s => g (f s)):=by
 obtain ⟨n,hn⟩:=h
 exact ⟨n,fun _ _ h => congrArg g (hn h)⟩
lemma Short.map₂ {f:Scales → X} {g:Scales → Y} (hf:Short f) (hg:Short g) (h:X → Y → Z):
  Short (fun s => h (f s) (g s)):=by
 obtain ⟨n,hn⟩:=hf
 obtain ⟨m,hm⟩:=hg
 refine ⟨max n m,fun s t e => congrArg₂ h ?_ ?_⟩
 · exact hn.mono (Iio_subset_Iio (le_max_left ..)) e
 · exact hm.mono (Iio_subset_Iio (le_max_right ..)) e
structure Regular (p:Scales → ℝ):Prop where
 short:Short p
 add (s t:Scales):p (s+t)≤p s+p t
 smul (a:ℝ≥0) (s:Scales):p (a•s)=a*p s
 lower (y:Scales) : ∃ c, ∀ x,p x≤p (x+y)+c
lemma Regular.zero {p} (h:Regular p):p 0=0:=by simpa using h.smul 0 0
def AddFirst (p:Scales → ℝ) (b:ℕ):Prop:=
 ∀ x y,First b x → First b y → p (x+y)=p x+p y
structure Correction (p:Scales → ℝ) (m:Scales →ₗ[ℝ≥0] ℝ):Prop where
 short:Short m
 le (s):m s≤p s
 tends (x y:Scales):Tendsto (fun s => p (s-x+y)-m (s-x+y)) stream (𝓝 0)
 exact_first (b) (h:AddFirst p b) {s} (hs:First b s):m s=p s
lemma Short.shift {f:Scales → X} (h:Short f) (x y):
  Short (fun s => f (s-x+y)):=by
 obtain ⟨n,h⟩:=h
 exact ⟨n,fun _ _ h' => h (fun i hi => by simp [h' i hi])⟩
lemma Short.tendsto_drop {f:Scales → X} (h:Short f) (k) {l:Filter X}:
  Tendsto (fun s => f (drop k s)) stream l ↔ Tendsto f stream l:=by
 obtain ⟨_,h⟩:=h
 exact Scales.tendsto_drop h k
lemma Short.dropped {f:Scales → X} (h:Short f) (k):
  Short (fun s => f (drop k s)):=by
 obtain ⟨n,h⟩:=h
 exact ⟨k+n,fun _ _ h' => h fun i hi => h' (k+i) (Nat.add_lt_add_left hi k)⟩
lemma cons_first {b s} (h:First b s) (r):First (b+1) (cons r s):=by
 rintro (_|i) hi
 · omega
 · exact h i (by omega)
lemma First.zero {s} (h:First 0 s):s=0:=
 funext fun i => h i (by omega)
namespace Regular
variable {p:Scales → ℝ}
def d (p:Scales → ℝ):=p (cons 1 0)
lemma ray (h:Regular p) (r:ℝ≥0):p (cons r 0)=r*d p:=by
 simpa only [← cons_smul,mul_one,smul_zero,d] using h.smul r (cons 1 0)
lemma slope (h:Regular p) (s:Scales):Slope (fun r => p (cons r s)) (d p) where
 upper r t:=by
  simpa only [← cons_add,add_zero,h.ray] using h.add (cons r s) (cons t 0)
 lower:=by
  obtain ⟨c,hc⟩:=h.lower (cons 0 s)
  exact ⟨c,fun r => by simpa only [← cons_add,add_zero,zero_add,h.ray] using hc (cons r 0)⟩
def q (p:Scales → ℝ) (s:Scales) := ⨅ r,p (cons r s)-r*d p
lemma q_le (h:Regular p) (s r):q p s≤p (cons r s)-r*d p:=
 ciInf_le (h.slope s).bdd r
lemma tendsto_q (h:Regular p) (s):
  Tendsto (fun r => p (cons r s)-r*d p) atTop (𝓝 (q p s)):=
 (h.slope s).tends
lemma q_zero (h:Regular p):q p 0=0:=by simp [q,h.ray]
lemma q_dep {n} (h:DependsOn p (Iio (n+1))):DependsOn (q p) (Iio n):=by
 intro s t he
 unfold q
 refine iInf_congr fun r => congrArg (· - _) (h ?_)
 rintro (_|i) hi
 · rfl
 · exact he i (Nat.lt_of_succ_lt_succ hi)
lemma regular_q (h:Regular p):Regular (q p) where
 short:=by
  obtain ⟨n,hn⟩:=h.short
  exact ⟨n,q_dep (hn.mono (Iio_subset_Iio (Nat.le_succ _)))⟩
 add s t:=by
  refine ge_of_tendsto ((h.tendsto_q s).add (h.tendsto_q t)) (.of_forall fun r => ?_)
  refine (h.q_le _ (r+r)).trans ?_
  rw [cons_add,sub_add_sub_comm, ← add_mul,NNReal.coe_add]
  exact sub_le_sub_right (h.add ..) _
 smul a s:=by
  rcases eq_or_ne a 0 with rfl|ha
  · simp [h.q_zero]
  have u:Tendsto (a * ·) atTop atTop:=
   tendsto_id.const_mul_atTop (pos_of_ne_zero ha)
  refine tendsto_nhds_unique ((h.tendsto_q _).comp u)
   (((h.tendsto_q s).const_mul (a:ℝ)).congr ?_)
  intro r
  simp only [Function.comp_apply,cons_smul,h.smul,NNReal.coe_mul]
  ring
 lower y:=by
  obtain ⟨c,hc⟩:=h.lower (cons 0 y)
  refine ⟨c,fun x => le_of_tendsto_of_tendsto' (h.tendsto_q x)
   ((h.tendsto_q _).add_const c) fun r => ?_⟩
  rw [sub_add_eq_add_sub]
  exact sub_le_sub_right (by simpa only [← cons_add,add_zero] using hc (cons r x)) _
lemma q_eq (h:Regular p) {b} (ha:AddFirst p (b+1)) {s} (hs:First b s) (r):
  q p s=p (cons r s)-r*d p:=by
 have he (t):p (cons t s)-t*d p=p (cons 0 s):=by
  rw [sub_eq_iff_eq_add', ← h.ray,
    ← ha _ _ (cons_first (zero_first b) t) (cons_first hs 0),
    ← cons_add,add_zero,zero_add]
 simp [q,he]
lemma q_first (h:Regular p) {b} (ha:AddFirst p (b+1)):
  AddFirst (q p) b:=by
 intro x y hx hy
 rw [h.q_eq ha (hx.add hy) 0,h.q_eq ha hx 0,h.q_eq ha hy 0]
 simp only [NNReal.coe_zero,zero_mul,sub_zero]
 simpa only [← cons_add,zero_add] using ha _ _ (cons_first hx 0) (cons_first hy 0)
def restore (p:Scales → ℝ) (m:Scales →ₗ[ℝ≥0] ℝ):Scales →ₗ[ℝ≥0] ℝ where
 toFun s:=s 0*d p+m (drop 1 s)
 map_add':=by intros; simp; ring
 map_smul' a s:=by
  change _+m (a•drop 1 s)=_
  simp [NNReal.smul_def]; ring
lemma restore_cons (m) (r s):
  restore p m (cons r s)=r*d p+m s:=by simp [restore]
lemma step (h:Regular p) {m} (hm:Correction (q p) m):
  Correction p (restore p m) where
 short:=
  Short.map₂ (show Short (fun s:Scales => s 0) from ⟨1,fun _ _ h => h 0 Nat.zero_lt_one⟩)
   (hm.short.dropped 1) (fun r a => r*d p+a)
 le s:=by
  rw [← cons_drop s,restore_cons]
  exact le_sub_iff_add_le'.mp ((hm.le _).trans (h.q_le ..))
 exact_first b ha s hs:=by
  cases b with
  | zero => rw [hs.zero,map_zero,h.zero]
  | succ b =>
    have ht:First b (drop 1 s):=First.drop_left (by rwa [Nat.add_comm])
    rw [← cons_drop s,restore_cons,hm.exact_first _ (h.q_first ha) ht,
     h.q_eq ha ht (s 0),add_sub_cancel]
 tends x y:=by
  let g:=fun s:Scales => q p (s-drop 1 x+drop 1 y)-m (s-drop 1 x+drop 1 y)
  have hg:Short g:=
   (h.regular_q.short.map₂ hm.short (· - ·)).shift _ _
  refine (lex_splice 1).combine (.of_forall fun t => ?_) ((hg.tendsto_drop 1).mpr (hm.tends ..))
  let j (s:Scales):=s 0-x 0+y 0
  have hj:Tendsto j stream atTop:=
   tendsto_atTop_mono (fun s => show s 0 - x 0 ≤ s 0 - x 0 + y 0 by simp)
    ((tends_shift (x 0)).comp (lex_atTop 0))
  let u:=drop 1 t-drop 1 x+drop 1 y
  refine (((h.tendsto_q u).comp hj).sub_const (m u)).congr (fun s => ?_)
  have:splice 1 s t-x+y=cons (j s) u:=by
   funext i; cases i
   · rfl
   · simp [splice,u,drop,add_comm]
  rw [this,restore_cons, ← sub_sub]
  rfl
lemma correction (h:Regular p) : ∃ m,Correction p m:=by
 obtain ⟨n,hn⟩:=h.short
 induction n generalizing p with
 | zero =>
   have hp (s):p s=0:=(hn (x:=s) (y:=0) (by simp)).trans h.zero
   exact ⟨0,⟨0,fun _ _ _ => rfl⟩,by simp [hp],
    fun _ _ => by simp [hp],
    by simp [hp]⟩
 | succ _ ih =>
   obtain ⟨m,hm⟩:=ih h.regular_q (q_dep hn)
   exact ⟨_,h.step hm⟩
end Regular
namespace Correction
variable {p:Scales → ℝ} {m:Scales →ₗ[ℝ≥0] ℝ}
lemma tends_zero (h:Correction p m):
  Tendsto (fun s => p s-m s) stream (𝓝 0):=by simpa using h.tends 0 0
lemma tends_sub (h:Correction p m) (x):
  Tendsto (fun s => p (s-x)-m (s-x)) stream (𝓝 0):=by simpa using h.tends x 0
end Correction
lemma Short.cancel {f:Scales → X} (h:Short f) (x y:Scales):
  ∀ᶠ s in stream,f ((s-x)+y+x)=f (s+y):=by
 obtain ⟨n,h⟩:=h
 filter_upwards [(lex_clip n).eventually (part_large (clip_first n x))] with s hs
 refine h fun i hi => ?_
 have hi':=hs i
 rw [clip_eq x hi,clip_eq s hi] at hi'
 change s i-x i+y i+x i=_
 rw [add_right_comm,tsub_add_cancel_of_le hi']
 rfl
lemma Short.cancel' {f:Scales → X} (h:Short f) (x:Scales):
  ∀ᶠ s in stream,f (x+(s-x))=f s:=by
 filter_upwards [h.cancel x 0] with s hs
 simpa [add_comm] using hs
namespace Correction
variable {p:Scales → ℝ} {m:Scales →ₗ[ℝ≥0] ℝ}
lemma increment (h:Correction p m) (x y):
  Tendsto (fun s => p (s-x+y)-p s) stream (𝓝 (m y-m x)):=by
 have g:=((h.tends x y).sub h.tends_zero).add_const (m y-m x)
 rw [sub_zero,zero_add] at g
 refine g.congr' ?_
 filter_upwards [h.short.cancel' x] with s hs
 rw [map_add] at hs ⊢
 linarith
lemma minimal (h:Correction p m) {f:Scales → ℝ} (hf:Short f)
  (recn : ∀ x y,f (x+y)≤f x+p y)
  {a} (ha:Tendsto (fun s => f s-m s) stream (𝓝 a)) (x):
  a≤f x-m x:=by
 have g:=(h.tends_sub x).const_add (f x-m x)
 rw [add_zero] at g
 refine le_of_tendsto_of_tendsto ha g ?_
 filter_upwards [hf.cancel' x,h.short.cancel' x] with s hs hs'
 rw [← hs, ← hs',map_add,sub_add_sub_comm]
 exact sub_le_sub_right (recn ..) _
end Correction
end CurveBSD.BSD.H.Scales
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A:Type}
open Scales Set
namespace Coeff
variable {V:Type*} {J:Set ℕ}
section
variable [Zero V] {u:Coeff V}
lemma Supp.mono (h:u.Supp J) {J'} (hs:J⊆J'):u.Supp J':=
 fun _ hi => h _ (fun hi' => hi (hs hi'))
lemma exists_supp (u:Coeff V) : ∃ b,u.Supp (Iio b):=by
 refine ⟨u.support.sup id+1,fun i hi => Finsupp.notMem_support_iff.mp (fun g => hi ?_)⟩
 exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) g)
@[simp] lemma supp_zero (J):Supp (0:Coeff V) J:=
 fun _ _ => rfl
lemma supp_single {i} (h:i∈J) (x:V):Supp (Finsupp.single i x) J:=by
 intro j hj
 have:i≠j:=by rintro rfl; contradiction
 simp [this]
lemma Supp.delay (h:u.Supp J) (d:ℕ) {J'} (e : ∀ i∈J,d+i∈J'):
  (u.delay d).Supp J':=by
 intro i hi
 rw [Coeff.delay,Finsupp.embDomain_apply]
 split
 · rename_i g
   exact h _ fun hg => hi ((show d+g.choose=i from g.choose_spec) ▸ e _ hg)
 · rfl
end
section
variable [AddCommMonoid V]
lemma Supp.add {u v:Coeff V} (h:u.Supp J) (h':v.Supp J):Supp (u+v) J:=
 fun i hi => by simp [h i hi,h' i hi]
variable [Module ℝ≥0 V]
lemma Supp.dep {u:Coeff V} (h:u.Supp J):DependsOn u.eval J:=
 fun _ _ he => Finset.sum_congr rfl fun i hi => by
  have hi':i∈J:=by
   by_contra e
   exact Finsupp.mem_support_iff.mp hi (h _ e)
  simp only [he _ hi']
@[simp] lemma eval_zero (s):eval (0:Coeff V) s=0:=by simp [eval]
@[simp] lemma eval_single (i) (x:V) (s):eval (Finsupp.single i x) s=s i•x:=by
 simp [eval]
@[simp] lemma eval_unit (u:Coeff V) (i):u.eval (Pi.single i 1)=u i:=by
 simp [eval,Finsupp.sum,Pi.single_apply]
lemma ext_eval {u v:Coeff V} (h : ∀ s,u.eval s=v.eval s):u=v:=
 Finsupp.ext fun i => by rw [← eval_unit,← eval_unit,h]
@[simp] lemma eval_add (u v:Coeff V) (s):
  eval (u+v) s=u.eval s+v.eval s:=
 Finsupp.sum_add_index' (by simp) (by simp [smul_add])
lemma eval_plus (u:Coeff V) (s t):u.eval (s+t)=u.eval s+u.eval t:=by
 simp [eval,add_smul,Finsupp.sum,Finset.sum_add_distrib]
lemma eval_times (u:Coeff V) (a:ℝ≥0) (s):u.eval (a•s)=a•u.eval s:=by
 simp [eval,mul_smul,Finsupp.sum,Finset.smul_sum]
@[simp] lemma eval_delay (u:Coeff V) (d s):(u.delay d).eval s=u.eval (drop d s):=
 Finsupp.sum_embDomain
@[simp] lemma delay_zero (u:Coeff V):u.delay 0=u:=
 ext_eval fun s => by rw [eval_delay,show drop 0 s=s by funext; simp [drop]]
@[simp] lemma delay_delay (u:Coeff V) (d e):
  (u.delay e).delay d=u.delay (d+e):=by
 refine ext_eval fun s => ?_
 simp only [eval_delay]
 exact congrArg u.eval (by funext; simp [drop,add_assoc])
@[simp] lemma delay_eq_zero (u:Coeff V) (d):u.delay d=0 ↔ u=0:=by
 constructor
 · intro h
   exact ext_eval fun s => by simpa using congrArg (fun v => eval v (pad d s)) h
 · rintro rfl; exact Finsupp.embDomain_zero _
end
lemma Supp.neg [AddGroup V] {u:Coeff V} (h:u.Supp J):Supp (-u) J:=
 fun _ hi => by simp [h _ hi]
@[simp] lemma eval_neg [AddCommGroup V] [Module ℝ≥0 V] (u:Coeff V) (s):
  eval (-u) s = -u.eval s:=
 eq_neg_of_add_eq_zero_left (by rw [← eval_add,neg_add_cancel,eval_zero])
lemma Supp.plane {u:Coeff Base} (h:u.Supp J):u.plane.Supp J:=
 fun i hi => by simp [Coeff.plane,h i hi]
@[simp] lemma eval_plane (u:Coeff Base) (s):u.plane.eval s=Base.plane (u.eval s):=by
 rw [eval,plane,Finsupp.sum_mapRange_index (by simp)]
 simp [eval,Finsupp.sum,NNReal.smul_def]
lemma tendsto_eval (u:Coeff ℝ≥0) (hu:u≠0):Tendsto u.eval stream atTop:=by
 obtain ⟨i,hi⟩ : ∃ i,u i≠0:=by
  by_contra! g; exact hu (Finsupp.ext g)
 refine tendsto_atTop_mono ?_ ((lex_atTop i).atTop_mul_const (pos_of_ne_zero hi))
 intro s
 exact Finset.single_le_sum (f:=fun i => s i•u i) (fun _ _ => zero_le)
  (Finsupp.mem_support_iff.mpr hi)
end Coeff
namespace DynPose
variable {J:Set ℕ} {p:DynPose}
lemma Supp.mono (h:p.Supp J) {J'} (hs:J⊆J'):p.Supp J':=
 ⟨h.1.mono hs,h.2.mono hs⟩
lemma exists_supp (p:DynPose) : ∃ b,p.Supp (Iio b):=by
 obtain ⟨b,hb⟩:=p.center.exists_supp
 obtain ⟨c,hc⟩:=p.size.exists_supp
 exact ⟨max b c,hb.mono (Iio_subset_Iio (le_max_left ..)),hc.mono (Iio_subset_Iio (le_max_right ..))⟩
lemma Supp.dep (h:p.Supp J):DependsOn p.eval J:=by
 intro s t e
 simp only [eval,h.1.dep e,h.2.dep e]
lemma Supp.delay (h:p.Supp J) (d) {J'} (e : ∀ i∈J,d+i∈J'):
  (p.delay d).Supp J':=
 ⟨h.1.delay d e,h.2.delay d e⟩
variable (p)
@[simp] lemma eval_delay (d s):(p.delay d).eval s=p.eval (drop d s):=by
 simp [delay,eval]
@[simp] lemma eval_shift (u s):(p.shift u).eval s=(p.eval s).shift (u.eval s):=by
 simp [shift,eval,Pose.shift,Base.plane,Pages.place_add_ofBase]
@[simp] lemma delay_zero:p.delay 0=p:=by simp [delay]
@[simp] lemma delay_delay (d e):(p.delay e).delay d=p.delay (d+e):=by simp [delay]
@[simp] lemma shift_zero:p.shift 0=p:=by simp [shift,Coeff.plane]
lemma shift_add (u v):p.shift (u+v)=(p.shift u).shift v:=by
 refine DynPose.ext rfl (Coeff.ext_eval fun s => ?_) rfl
 simp [shift,add_assoc]
lemma delay_shift (d u):(p.shift u).delay d=(p.delay d).shift (u.delay d):=by
 refine DynPose.ext rfl (Coeff.ext_eval fun s => ?_) rfl
 simp [shift,delay]
lemma eval_times (a:ℝ≥0) (s):p.eval (a•s)=(p.eval s).dilate a:=by
 simp [eval,Coeff.eval_times,Pose.dilate,p.page.dilate_place a.coe_nonneg]
 rfl
end DynPose
@[simp] lemma Pose.eval_ray (p:Pose) (n s):
  (p.ray n).eval s=p.dilate (s n):=by
 unfold Pose.ray DynPose.eval
 let h:=Pages.two p.center p.center
 change Pose.mk (h.choose.place _) _=_
 simp only [Coeff.eval_single]
 refine Pose.ext ?_ rfl
 change _=Space.dilate _ p.center
 conv_rhs => arg 2; rw [← h.choose_spec.1.choose_spec]
 exact (h.choose.dilate_place (s n).coe_nonneg _).symm
namespace DynObs
variable (o:DynObs F Λ)
def pull (p:Λ' → Λ) (o:DynObs F Λ):DynObs F Λ':=(o.1.pull p,o.2)
def delay (d:ℕ) (o:DynObs F Λ):DynObs F Λ:=(o.1,o.2.delay d)
def shift (u:Coeff Base) (o:DynObs F Λ):DynObs F Λ:=(o.1,o.2.shift u)
def change (k:Scheme F o.1.A):DynObs F Λ:=(⟨_,o.1.sym,k⟩,o.2)
lemma short:Short o.eval:=by
 obtain ⟨b,h⟩:=o.2.exists_supp
 exact ⟨b,fun _ _ g => Prod.ext rfl (h.dep g)⟩
@[simp] lemma eval_pull (p:Λ' → Λ) (s):
  (o.pull p).eval s=(o.eval s).pull p:=rfl
@[simp] lemma eval_delay (d s):(o.delay d).eval s=o.eval (drop d s):=Prod.ext rfl (by
 exact o.2.eval_delay ..)
@[simp] lemma eval_shift (u s):(o.shift u).eval s=(o.eval s).shift (u.eval s):=Prod.ext rfl (by
 exact o.2.eval_shift ..)
lemma eval_times (a:ℝ≥0) (s):o.eval (a•s)=(o.eval s).dilate a:=by
 simp [eval,Obs.dilate,DynPose.eval_times]
@[simp] lemma eval_record (u:Coeff Base) (f:Λ → A) (s):
  (record u f).eval s=(Obs.record (u.eval s).place f:Obs F Λ):=by
 simp [record,Obs.record,eval,DynPose.eval,Base.plane,Base.place]
@[simp] lemma pull_record (u:Coeff Base) (f:Λ → A) (p:Λ' → Λ):
  (record u f).pull p=(record u (f∘p):DynObs F Λ'):=rfl
@[simp] lemma shift_record (u v:Coeff Base) (f:Λ → A):
  (record u f).shift v=(record (u+v) f:DynObs F Λ):=by
 exact congrArg (fun c => ((Look.record f,⟨default,c,0⟩):DynObs F Λ))
  (show u.plane+v.plane=(u+v).plane from Finsupp.ext fun _ => (map_add Base.plane _ _).symm)
@[simp] lemma delay_record (u:Coeff Base) (f:Λ → A) (d):
  (record u f).delay d=(record (u.delay d) f:DynObs F Λ):=by
 refine Prod.ext rfl (DynPose.ext rfl (Coeff.ext_eval fun s => ?_) (Finsupp.embDomain_zero _))
 simp [delay,record,DynPose.delay]
end DynObs
def Obs.ray (n:ℕ) (o:Obs F Λ):DynObs F Λ:=(o.1,o.2.ray n)
@[simp] lemma Obs.eval_ray (o:Obs F Λ) (n s):
  (o.ray n).eval s=o.dilate (s n):=by simp [ray,DynObs.eval,dilate]
namespace PState
variable (S T:PState F Λ)
lemma pull_def (p:Λ' → Λ):S.pull p=S.map (DynObs.pull p):=rfl
@[simp] lemma pull_empty (p:Λ' → Λ):pull (0:PState F Λ) p=0:=rfl
@[simp] lemma pull_cons (o) (p:Λ' → Λ):
  pull (o ::ₘ S) p=o.pull p ::ₘ S.pull p:=
 Multiset.map_cons ..
@[simp] lemma pull_singleton (o:DynObs F Λ) (p:Λ' → Λ):
  pull {o} p={o.pull p}:=rfl
@[simp] lemma pull_add_state (p:Λ' → Λ):pull (S+T) p=S.pull p+T.pull p:=
 Multiset.map_add ..
lemma pull_sum {ι:Type*} (a:Finset ι) (S:ι → PState F Λ) (p:Λ' → Λ):
  pull (∑ i∈a,S i) p = ∑ i∈a,(S i).pull p:=by
 classical
 induction a using Finset.induction_on <;> simp [*]
lemma delay_def (d:ℕ):S.delay d=S.map (DynObs.delay d):=rfl
@[simp] lemma delay_empty (d:ℕ):delay (0:PState F Λ) d=0:=rfl
@[simp] lemma delay_cons (o) (d:ℕ):
  delay (o ::ₘ S) d=o.delay d ::ₘ S.delay d:=
 Multiset.map_cons ..
@[simp] lemma delay_singleton (o:DynObs F Λ) (d:ℕ):
  delay {o} d={o.delay d}:=rfl
@[simp] lemma delay_add_state (d:ℕ):delay (S+T) d=S.delay d+T.delay d:=
 Multiset.map_add ..
lemma delay_sum {ι:Type*} (a:Finset ι) (S:ι → PState F Λ) (d:ℕ):
  delay (∑ i∈a,S i) d = ∑ i∈a,(S i).delay d:=by
 classical
 induction a using Finset.induction_on <;> simp [*]
lemma shift_def (u:Coeff Base):S.shift u=S.map (DynObs.shift u):=rfl
@[simp] lemma shift_empty (u:Coeff Base):shift (0:PState F Λ) u=0:=rfl
@[simp] lemma shift_cons (o) (u:Coeff Base):
  shift (o ::ₘ S) u=o.shift u ::ₘ S.shift u:=
 Multiset.map_cons ..
@[simp] lemma shift_singleton (o:DynObs F Λ) (u:Coeff Base):
  shift {o} u={o.shift u}:=rfl
@[simp] lemma shift_add_state (u:Coeff Base):shift (S+T) u=S.shift u+T.shift u:=
 Multiset.map_add ..
lemma shift_sum {ι:Type*} (a:Finset ι) (S:ι → PState F Λ) (u:Coeff Base):
  shift (∑ i∈a,S i) u = ∑ i∈a,(S i).shift u:=by
 classical
 induction a using Finset.induction_on <;> simp [*]
lemma eval_def (s:Scales):S.eval s=S.map (fun o => o.eval s):=rfl
@[simp] lemma eval_empty (s:Scales):eval (0:PState F Λ) s=0:=rfl
@[simp] lemma eval_cons (o) (s:Scales):
  eval (o ::ₘ S) s=o.eval s ::ₘ S.eval s:=
 Multiset.map_cons ..
@[simp] lemma eval_singleton (o:DynObs F Λ) (s:Scales):
  eval {o} s={o.eval s}:=rfl
lemma eval_sum {ι:Type*} (a:Finset ι) (S:ι → PState F Λ) (s:Scales):
  eval (∑ i∈a,S i) s = ∑ i∈a,(S i).eval s:=by
 classical
 induction a using Finset.induction_on <;> simp [*]
lemma exists_supp : ∃ b,S.Supp (Iio b):=by
 induction S using Multiset.induction_on with
 | empty => exact ⟨0,by simp [Supp]⟩
 | @cons o S ih =>
   obtain ⟨b,hb⟩:=o.2.exists_supp
   obtain ⟨c,hc⟩:=ih
   refine ⟨max b c, ?_⟩
   rw [← Multiset.singleton_add,supp_add,supp_singleton]
   exact ⟨hb.mono (Iio_subset_Iio (le_max_left ..)),hc.mono (Iio_subset_Iio (le_max_right ..))⟩
lemma Supp.dep {S:PState F Λ} {J} (h:S.Supp J):DependsOn S.eval J:=
 fun _ _ g => Multiset.map_congr rfl fun o ho => Prod.ext rfl ((h o ho).dep g)
lemma short:Short S.eval:=by
 obtain ⟨_,h⟩:=S.exists_supp; exact ⟨_,h.dep⟩
lemma Supp.pull {S:PState F Λ} {J} (h:S.Supp J) (p:Λ' → Λ):
  (S.pull p).Supp J:=
 (S.supp_pull p J).mpr h
lemma Supp.delay {S:PState F Λ} {J} (h:S.Supp J) (d) {J'} (g : ∀ i∈J,d+i∈J'):
  (S.delay d).Supp J':=by
 intro o hy
 obtain ⟨o,ho,rfl⟩:=Multiset.mem_map.mp hy
 exact (h o ho).delay d g
@[simp] lemma pull_id:S.pull id=S:=by
 rw [pull_def,show DynObs.pull id=(id:DynObs F Λ → _) by rfl,Multiset.map_id]
lemma pull_pull (p:Λ' → Λ) (q:A → Λ'):
  (S.pull p).pull q=S.pull (p∘q):=by simp only [pull,Multiset.map_map]; rfl
@[simp] lemma delay_zero:S.delay 0=S:=by
 simp [delay,Prod.map_def]
@[simp] lemma shift_zero:S.shift 0=S:=by
 simp [shift,Prod.map_def]
@[simp] lemma delay_delay (d e):(S.delay e).delay d=S.delay (d+e):=by
 simp [delay,Prod.map_def]
lemma shift_add (u v):S.shift (u+v)=(S.shift u).shift v:=by
 simp [shift,Prod.map_def,DynPose.shift_add]
lemma delay_shift (d u):(S.shift u).delay d=(S.delay d).shift (u.delay d):=by
 simp [delay,shift,Prod.map_def,DynPose.delay_shift]
lemma pull_delay (d) (p:Λ' → Λ):(S.delay d).pull p=(S.pull p).delay d:=by
 simp only [pull,delay,Multiset.map_map]; rfl
lemma pull_shift (u) (p:Λ' → Λ):(S.shift u).pull p=(S.pull p).shift u:=by
 simp only [pull,shift,Multiset.map_map]; rfl
@[simp] lemma eval_delay (d s):(S.delay d).eval s=S.eval (drop d s):=by
 induction S using Multiset.induction_on <;> simp [*]
lemma eval_shift (u s):(S.shift u).eval s=(S.eval s).shift (u.eval s):=by
 induction S using Multiset.induction_on <;> simp [*]
lemma eval_times (a:ℝ≥0) (s):S.eval (a•s)=(S.eval s).dilate a:=by
 simp [eval_def,DynObs.eval_times,Config.dilate]
lemma ray_def (n) (W:Config F Λ):ray n W=W.map (Obs.ray n):=rfl
lemma eval_ray (n) (W:Config F Λ) (s):(ray n W).eval s=W.dilate (s n):=by
 simp [ray_def,eval_def,Config.dilate]
lemma supp_record {u:Coeff Base} {J} (h:u.Supp J) (f:Λ → A):
  Supp {(DynObs.record u f:DynObs F Λ)} J:=
 (supp_singleton ..).mpr ⟨h.plane,Coeff.supp_zero _⟩
end PState
namespace Stock.CoreImpl
lemma eval_adjoin (X:Stock F A) (W:Config F A) (s:Scales):
  (X.adjoin W).state.eval s=X.state.eval s+Config.pull X.sym (W.dilate (s X.bound)):=by
 simp only [adjoin,PState.eval_add,PState.eval_pull,PState.eval_ray]
lemma eval_promote (X:Stock F A) (e:Axis) (s:Scales):
  (X.promote e).state.eval s =
   (X.state.eval s).shift (-(s X.bound•e.val))+({Obs.record 0 X.sym}:Config F X.Label):=by
 simp [promote,PState.eval_shift,Base.place]
end Stock.CoreImpl
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H.Table
open Filter PF Topology
variable {F:Type} [Field F] [NumberField F] [Places F] {A Λ:Type}
namespace Device
variable (d:Device F A) (side:Base) (f:Λ → A) (u:Pose)
abbrev tune (q:d.Col → ℝ):Device F A:={ d with p:=q }
lemma rows_nonempty (a:A):Nonempty d.Row:=by
 by_contra! h
 obtain ⟨_,_,e,_⟩:=d.split a (Classical.ofNonempty)
 simp at e
lemma partition_add_le {q q':d.Col → ℝ} {H ε:ℝ} (hp:0<H)
  (h : ∀ i,q i≤q' i+ε):
  d.partition H q≤d.partition H q'+ε:=by
 unfold partition
 rw [← mul_div_cancel₀ ε hp.ne', ← mul_add]
 apply mul_le_mul_of_nonneg_left _ hp.le
 rw [← Real.exp_le_exp,Real.exp_add,Real.exp_log (by positivity),
  Real.exp_log (by positivity),Finset.sum_mul]
 exact Finset.sum_le_sum fun i _ => by
  rw [← Real.exp_add, ← add_div,Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (h i) hp.le
abbrev ArrayType:=d.Col → A×d.Row → F
def pack (x:d.ArrayType) (c:d.Col → ℝ) (e:ℝ):Factor Point F Λ:=
 Factor.of ((Layout.leg (u.atBase side) c).prod
  (Layout.leg u.center (fun j => u.size*d.m j))) (fun l ij => x ij.1 (f l,ij.2)) *
   Factor.cash e
variable [Finite Λ]
lemma gauge {x:d.ArrayType} {K:ℝ} {t:Temp}
  (hg:Relation.ReflTransGen (TriStep (K*t) (fun i => -d.p i)) d.vectors x)
  (c:d.Col → ℝ)
  (hc : ∀ i j,d.p i<d.p j →
   max K 0*(d.p j-d.p i)≤c j-c i)
  (e:ℝ):
  Equivalent t (d.pack side f u d.vectors c e) (d.pack side f u x c e):=by
 intro M _ ι p hr
 induction hg with
 | refl => exact .refl _ _
 | @tail x y _ h ih =>
   apply ih.trans
   unfold pack
   rw [map_mul,map_mul]
   apply Factor.EqualRate.right
   let R (j i:d.Col):=d.p i<d.p j
   have wf:WellFounded R:=by
    have:IsTrans _ R:=⟨fun _ _ _ a b => lt_trans b a⟩
    have:Std.Irrefl R:=⟨fun _ => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl R
   apply Factor.Gauges.triangular wf
   intro i
   obtain ⟨s,k,hk,hy⟩:=h i
   refine ⟨s,k,fun j hj => ?_,fun _ _ => hy _⟩
   obtain ⟨hw,hk⟩:=hk j hj
   have hlt:=neg_lt_neg_iff.mp hw
   have gap:=sub_nonneg.mpr hlt.le
   refine ⟨hlt,hr.scalar _ _
    ((mul_nonneg (le_max_right ..) gap).trans (hc i j hlt)) (fun v => ?_)⟩
   refine (hk v).trans (Real.exp_le_exp.mpr ?_)
   rw [neg_sub_neg,mul_right_comm]
   exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (le_max_left ..) gap).trans (hc i j hlt)) (by positivity)
lemma tune_price_bound (s ε x y a b w:ℝ)
  (hs:0 ≤ s) (hb:b≤a+ε) (hq:x-y≤ε):
  s*x+s*w + -(s*a) ≤ s*y+s*w + -(s*b)+s*(2*ε):=by
 linarith only [mul_le_mul_of_nonneg_left hb hs,mul_le_mul_of_nonneg_left hq hs]

lemma tune_changed {M I:Type} [Field M] (ι:F →+* M) (p:Flat.TF Point M)
 (a:Λ → I → F) (P Q:Layout Point I) (b c e:ℝ) (he:P.fmt=Q.fmt)
 (h : ∀ j,P.score j+b≤Q.score j+c+e):
 Factor.Allow p (Factor.mapCoeff ι (Factor.of P a*Factor.cash b))
  (Factor.mapCoeff ι (Factor.of Q a*Factor.cash c)) e:=by
 intro C
 rw [Factor.of_mul_cash,Factor.of_mul_cash,Factor.mapCoeff_of,Factor.mapCoeff_of]
 exact Factor.price_budget p C he h
lemma allow_tune (hp:0 < ‖side‖)
  (q q':d.Col → ℝ) {ε:ℝ} (h : ∀ i, |q i-q' i| ≤ ε)
  {M:Type} [Field M] (ι:F →+* M) (p:Flat.TF Point M):
  Factor.Allow p (Factor.mapCoeff ι ((d.tune q).factor side f u))
   (Factor.mapCoeff ι ((d.tune q').factor side f u)) (u.size*(2*ε)):=by
 unfold factor
 refine tune_changed ι p (fun l j => d.value (f l) (j:d.Col×d.Row).1 j.2)
  ((d.tune q).layout side u) ((d.tune q').layout side u) _ _ _ rfl ?_
 intro j
 have hb:=d.partition_add_le (q:=q') (q':=q) hp
  (fun i => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h i)).2)
 exact tune_price_bound (u.size:ℝ) ε (q j.1) (q' j.1)
  (d.partition ‖side‖ q) (d.partition ‖side‖ q') (d.m j.2)
  u.size.coe_nonneg hb (abs_le.mp (h j.1)).2
variable [Nonempty Λ]
lemma allow_reset (hp:0 < ‖side‖) (q:d.Col → ℝ)
  {Δ:ℝ} (h : ∀ i j,d.m i-d.m j≤Δ):
  Factor.Allow (supply F).geo ((d.tune q).factor side f u)
   (d.factor side f u) (u.size*Δ):=by
 have:=d.rows_nonempty (f (Classical.ofNonempty))
 obtain ⟨i,_,hi⟩:=Finset.exists_min_image Finset.univ d.m Finset.univ_nonempty
 let a:=u.size*d.m i
 have lo (j):a≤u.size*d.m j:=
  mul_le_mul_of_nonneg_left (hi _ (Finset.mem_univ j)) u.size.coe_nonneg
 have hi (j):(u.size:ℝ)*d.m j≤a+u.size*Δ:=by
  rw [show a=u.size*d.m i from rfl, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp (h j i)) u.size.coe_nonneg
 intro C
 have hl:=(d.price_atTest_impl (Reader.geo 1) hp C f u.center u.size lo hi).1
 have hu:=((d.tune q).price_atTest_impl (Reader.geo 1) hp C f u.center u.size lo hi).2
 rw [PF.map_id] at hl hu
 rw [EReal.coe_add, ← add_assoc] at hu
 exact hu.trans (add_le_add hl le_rfl)
variable (t:Temp) (L:d.Col → IPlace F → ℝ)
def move (r:ℝ) (i:d.Col):=u.size*d.p i+r*arch (L i)
def cash (r:ℝ) := -(u.size*d.base side)+r*(d.size/t)
def path (x:d.ArrayType) (r:ℝ):=
 d.pack side f u x (d.move u L r) (d.cash side u t r)
omit [Finite Λ] [Nonempty Λ] in
lemma path_zero:
  d.path side f u t L d.vectors 0=d.factor side f u:=by
 unfold path move cash
 simp
 rfl
lemma pays (hp:0 < ‖side‖) (hu:0<(u.size:ℝ))
  {τ Δ b:ℝ} (h : ∀ i j,d.m i-d.m j≤Δ) (hτ:0<τ)
  (he:Δ+d.partition ‖side‖ (fun i => d.p i+τ*arch (L i))
   - d.partition ‖side‖ d.p≤τ*b)
  (C:Factor Point F Λ) (z:ℝ)
  (hz:(C*d.factor side f u).price (supply F).geo≤(z:EReal)):
  Pays z (b+d.size/t) (fun r => C*d.path side f u t L d.vectors r):=by
 let r:=u.size*τ
 have hr:0<r:=mul_pos hu hτ
 refine Pays.of_chord hr (by simpa [path_zero]) ?_ ?_
 · let q i:=d.p i+τ*arch (L i)
   let bonus:=d.cash side u t r+u.size*d.partition ‖side‖ q
   have e:d.path side f u t L d.vectors r =
     (d.tune q).factor side f u*Factor.cash bonus:=by
    have ec:d.move u L r=fun i => u.size*q i:=by
     funext; dsimp [q,r,move]; ring
    rw [path,ec,pack,factor,mul_assoc, ← Factor.cash_add,
     show (d.tune q).base side=d.partition ‖side‖ q from rfl,
     show -_+bonus=d.cash side u t r by dsimp [bonus]; ring]
    rfl
   rw [e, ← mul_assoc,Factor.price_mul_cash]
   apply (add_le_add ((d.allow_reset side f u hp q h C).trans (add_le_add hz le_rfl)) le_rfl).trans
   rw [← EReal.coe_add, ← EReal.coe_add,EReal.coe_le_coe_iff]
   dsimp [r,q,bonus,cash,base]
   linarith only [mul_le_mul_of_nonneg_left he hu.le]
 · intro s
   refine .mul (.refl ..) (.mul (.of ?_ _) (.cash ?_))
   · refine .prod (.leg (Step.refl ..) (fun i => ?_)) (.refl ..)
     unfold move
     field_simp; ring
   · unfold cash
     field_simp; ring
omit [Nonempty Λ] in
lemma ledger (x:d.ArrayType)
  (h : ∀ i r (σ:IPlace F),σ.abs (x i r)≤Real.exp (t*L i σ)):
  ∃ D:Ledger F Λ t,D.path=d.path side f u t L x:=by
 refine ⟨{
  I:=d.Col×d.Row
  entry l ij:=x ij.1 (f l,ij.2)
  basic:=eventually_all.mpr fun _ => eventually_all.mpr fun _ => cofinite_abs _
  L r:=((Layout.leg (u.atBase side) (d.move u L r)).prod
   (.leg u.center (fun j => u.size*d.m j))).shift (d.cash side u t r)
  point _:=rfl
  pen ij:=(t:ℝ)•L ij.1+(fun _ => d.size)
  sep σ:=Format.Local.asep (p:=u.atBase side) fun ij kl h =>
   congrArg (fun i => t*L i σ+d.size) (h.1 rfl)
  line := ?_
  fits := ?_
 },funext fun _ => (Factor.of_mul_cash ..).symm⟩
 · intro r ij
   simp [move,cash]
   field_simp
   ring
 · intro l σ
   have:=d.rows_nonempty (f l)
   apply Total.finite (fun _ => mul_nonneg (σ.abs.nonneg _) (Real.exp_pos _).le)
   apply le_trans (b := ∑ _:d.Col×d.Row,Real.exp (-d.size))
   · exact Finset.sum_le_sum fun ij _ =>
      (mul_le_mul_of_nonneg_right (h ..) (Real.exp_pos _).le).trans_eq (by
       simp [← Real.exp_add])
   · simp [Real.exp_neg,size,Real.exp_add,Real.exp_log (by positivity:(0:ℝ)<Fintype.card d.Row)]
     rw [Real.exp_log (by positivity)]
     field_simp
     exact le_rfl
lemma funded (hp:0 < ‖side‖)
  {K b:ℝ} (h:d.Test ‖side‖ K t 0 b)
  (hu:max K 0<(u.size:ℝ))
  (C:Factor Point F Λ) (z:ℝ)
  (hz:(C*d.factor side f u).price (supply F).geo≤(z:EReal)):
  Funded t (d.factor side f u) C z (b+d.size/t):=by
 obtain ⟨q,x,L,Δ,τ,hq,hg,ha,hΔ,hτ,he⟩:=h
 obtain rfl:q=d.p:=funext fun i => by simpa [sub_eq_zero] using hq i
 obtain ⟨D,ed⟩:=d.ledger side f u t L x ha
 have gap : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i j,d.p i<d.p j →
   max K 0*(d.p j-d.p i)≤d.move u L r j-d.move u L r i:=by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
   eventually_all.mpr fun h => ?_
  have ct:Continuous (fun r => d.move u L r j-d.move u L r i):=by
   unfold move; fun_prop
  apply ct.continuousAt.eventually
  exact le_mem_nhds (by simpa [move,mul_sub] using
   mul_lt_mul_of_pos_right hu (sub_pos.mpr h))
 have hg : ∀ᶠ r in 𝓝 (0:ℝ),Equivalent t
   (d.path side f u t L d.vectors r) (D.path r):=by
  rw [ed]
  exact gap.mono fun _ h => d.gauge _ _ _ hg _ h _
 refine ⟨D, ?_, ?_⟩
 · rw [← d.path_zero side f u t L]
   exact hg.self_of_nhds
 · refine (d.pays _ _ _ _ L hp ((le_max_right ..).trans_lt hu) hΔ hτ he C z hz).of_le ?_
   exact (hg.filter_mono nhdsWithin_le_nhds).mono fun _ h => (h.geo C).ge
lemma Test.exact {H K t ε b:ℝ} (h:d.Test H K t ε b):
  ∃ q,(∀ i, |q i-d.p i| ≤ ε)∧(d.tune q).Test H K t 0 b:=by
 obtain ⟨q,x,L,Δ,τ,hq,h⟩:=h
 exact ⟨q,hq,q,x,L,Δ,τ,fun _ => by simp,h⟩
lemma Test.relax {H K t ε b:ℝ} (h:d.Test H K t 0 b) (he:0<ε):
  d.Test H K t ε (b+ε):=by
 obtain ⟨q,x,L,Δ,τ,hq,h1,h2,h3,ht,h⟩:=h
 exact ⟨q,x,L,Δ,τ,fun i => (hq i).trans he.le,h1,h2,h3,ht,h.trans
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) ht.le)⟩
end Device
variable [Finite Λ] [Nonempty Λ]
variable (d:Table F A) (f:Λ → A) (u:Pose)
abbrev watch:Obs F Λ:=(⟨_,f,.tab d⟩,u)
def Firm := ∃ K:ℝ, ∀ᶠ t in (uTemp:Filter Temp),
 (d.data t).Test ‖d.side‖ K t 0 d.charge
lemma Firm.eligible (h:d.Firm):(d.watch f u).Eligible:=by
 obtain ⟨K,h⟩:=h
 refine Obs.eligible (max K 0+1) ?_ u
 intro p hp hp' W ε he
 filter_upwards [h,d.small.eventually (gt_mem_nhds he)] with t ht hsmall
 have hk:max K 0<(p.size:ℝ):=(lt_add_one _).trans_le hp'
 refine ((d.data t).funded d.side f p t d.pos ht hk _ _
  ((d.watch f p).geo_eq W t).le).mono ?_
 rw [Obs.charge,ite_eq_right (NNReal.coe_pos.mp hp).ne']
 exact add_le_add le_rfl hsmall.le
lemma approx (ε:ℝ) (he:0<ε):
  ∃ d':Table F A,d'.Firm∧d'.charge=d.charge+ε ∧
   ∀ c W, |price c (d'.watch f u ::ₘ W)-price c (d.watch f u ::ₘ W)| ≤
    u.size*(2*ε):=by
 obtain ⟨K,h⟩:=d.certified ε he
 choose! q hq ht using (fun t (ht:(d.data t).Test ‖d.side‖ K t ε (d.charge+ε)) =>
  Device.Test.exact _ ht)
 let d':Table F A:={
  side:=d.side
  pos:=d.pos
  data t:=(d.data t).tune (q t)
  bounded:=d.bounded
  small:=d.small
  charge:=d.charge+ε
  certified _ hp:=⟨K,h.mono fun t e => Device.Test.relax _ (ht t e) hp⟩
 }
 refine ⟨d',⟨K,h.mono ht⟩,rfl,fun c W => ?_⟩
 rw [abs_sub_le_iff]
 constructor <;> rw [sub_le_iff_le_add'] <;> apply price_add_bound <;>
  filter_upwards [h] with t e m <;> rw [scan_cons,scan_cons]
 · exact (d.data t).allow_tune _ f u d.pos _ _ (hq t e) _ _ _
 · exact (d.data t).allow_tune _ f u d.pos _ _ (fun i => (abs_sub_comm ..).trans_le (hq t e i)) _ _ _
lemma valid:(d.watch f u).Valid:=by
 have:Nonempty (Table F A):=⟨d⟩
 choose! a ha he hc using d.approx f u
 let l:=𝓝[>] (0:ℝ)
 have tid:Tendsto (fun ε:ℝ => ε) l (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 refine Obs.valid_approx (l:=l) (f:= fun ε => (a ε).watch f u) ?_ ?_ ?_
 · filter_upwards [self_mem_nhdsWithin] with ε h using Firm.eligible _ _ _ (ha ε h)
 · intro c W
   have h0:Tendsto (fun ε:ℝ => (u.size:ℝ)*(2*ε)) l (𝓝 0):=by
    simpa using (tid.const_mul 2).const_mul (u.size:ℝ)
   rw [Metric.tendsto_nhds]
   intro δ hδ
   filter_upwards [self_mem_nhdsWithin,h0.eventually (gt_mem_nhds hδ)] with ε hp h
   rw [Real.dist_eq]
   exact (hc ε hp c W).trans_lt h
 · intro W
   change UpperLim (fun ε => if u.size=0 then 0 else (a ε).charge) l
    (if u.size=0 then 0 else d.charge)
   by_cases hu:u.size=0
   · simp only [if_pos hu]; exact .const _
   simp only [if_neg hu]
   have h:Tendsto (fun ε => d.charge+ε) l (𝓝 d.charge):=by
    simpa using tid.const_add d.charge
   refine .of_tendsto (h.congr' ?_)
   filter_upwards [self_mem_nhdsWithin] using fun ε hp => (he ε hp).symm
end CurveBSD.BSD.H.Table
end
section
open Filter
namespace CurveBSD
namespace BSD.H.Sensor
open PF Newton Filter Topology
variable {F:Type} [Field F] [NumberField F] [Places F] {A Λ:Type}
  (s:Sensor F A) (f:Λ → A) (p:Pose) (t:Temp)
abbrev watch:Obs F Λ:=(⟨_,f, .ink s⟩,p)
def tap (a:s.I → ℝ) (r:ℝ) (i:s.I):=p.size*(s.band i).a-r*a i
def back (b:s.I → ℝ) (r:ℝ) (i:s.I):=p.size*(s.band i).b-r*b i
def base := ∑ i,(s.band i).base t
def note (c r:ℝ) := -(p.size*s.base t)+r*(c/t)
def net (a b:s.I → ℝ) (r:ℝ):Layout Point s.Pair:=
 (Layout.leg (p.atBase s.axis) (fun m => -wt (s.tap p a r) m/t)).prod
  (Layout.leg (p.atBase (-s.axis.val)) (fun n => -wt (s.back p b r) n/t))
def path (x:A → s.Pair → F) (a b:s.I → ℝ) (c r:ℝ):Factor Point F Λ:=
 Factor.of (s.net p t a b r) (x∘f)*Factor.cash (s.note p t c r)
abbrev setBands (k:s.I → Band):Sensor F A:={s with band:=k}
lemma path_eq (k:s.I → Band) (a b:s.I → ℝ) (c r e:ℝ)
  (ha : ∀ i,s.tap p a r i=p.size*(k i).a)
  (hb : ∀ i,s.back p b r i=p.size*(k i).b)
  (he:s.note p t c r = -(p.size*∑ i,(k i).base t)+e):
  Factor.record p.center f*s.path f p t s.plain a b c r =
   (s.setBands k).factor f p t*Factor.cash e:=by
 rw [path,Sensor.factor,mul_assoc]
 congr 1
 simp only [setBands,Band.factor,Factor.of_mul_cash,Factor.prod_of]
 apply Factor.of_equiv (Equiv.arrowProdEquivProdArrow ..).symm
 · simp [net,Band.layout,forall_and,funext_iff]
   intros; exact and_congr forall_comm forall_comm
 · intro mn
   simp [net,Band.layout,wt,ha,hb,he,Finset.sum_add_distrib,Finset.mul_sum,
    div_mul_eq_mul_div, ← Finset.sum_div,add_assoc]
 · exact fun _ _ => rfl
lemma path_zero (a b) (c):
  Factor.record p.center f*s.path f p t s.plain a b c 0=s.factor f p t:=by
 simpa [setBands] using s.path_eq f p t s.band a b c 0 0 (by simp [tap]) (by simp [back])
  (by simp [note,base])
variable [Finite Λ] {s f p t}
lemma Clean.equivalent {x a r} (h:s.Clean x (s.tap p a r)) (b:s.I → ℝ) (c:ℝ):
  Equivalent t (s.path f p t s.plain a b c r) (s.path f p t x a b c r):=by
 intro _ _ _ _ hr
 rw [path,path,map_mul,map_mul]
 apply Factor.EqualRate.right
 apply Factor.Gauges.triangular (Newton.wf _ h.1)
 intro m
 obtain ⟨S,c,hc,e⟩:=h.2 m
 refine ⟨S,c,fun k hk => ⟨(hc k hk).1,?_⟩,fun l j => e (f l,j)⟩
 rw [← sub_div,neg_sub_neg]
 apply hr.scalar _ _ (div_nonneg (sub_nonneg.mpr (hc k hk).1.le) (by positivity))
 rw [div_mul_cancel₀ _ (by positivity)]
 simpa using (hc k hk).2
variable (s f p t)
def leak (i:s.I):=arch (s.cert.v i)
def tapPay (δ:ℝ) (i:s.I):=s.fee i+(s.leak i+δ)
omit [Finite Λ] in
lemma penalty_arch (δ C) (m n):
  arch (s.penalty δ C (m,n))=wt (s.tapPay δ) m+wt (-s.fee) n+arch C:=by
 let V i:=s.cert.u i+(s.cert.v i+fun _ => δ)
 have e:s.penalty δ C (m,n) =
   (∑ i,(m i:ℝ)•V i)-(∑ i,(n i:ℝ)•s.cert.u i)+C:=by
  funext
  simp [penalty,u,v,wt,Finset.sum_apply,V,mul_comm,mul_add]
 rw [e]
 simp [V,wt,tapPay,fee,leak,mul_add,mul_comm,sub_eq_add_neg]
omit [Finite Λ] in
lemma wt_direction (x a:s.I → ℝ) (r:ℝ) (m:s.M):
  wt (fun i => x i-r*a i) m=wt x m-r*wt a m:=by
 simp [wt,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
omit [Finite Λ] in
lemma ledger (D:s.Dye) (δ C)
  (h : ∀ x,Fits (D.val x) (s.penalty δ C) 1):
  ∃ L:Ledger F Λ t,L.path=s.path f p t D.val (s.tapPay δ) (-s.fee) (arch C):=by
 refine ⟨{
  I:=s.Pair
  entry:=D.val∘f
  basic:=D.basic.mono fun _ h l => h _
  L r:=(s.net p t (s.tapPay δ) (-s.fee) r).shift (s.note p t (arch C) r)
  point _:=rfl
  pen:=s.penalty δ C
  sep := ?_
  line := ?_
  fits l:=h _
 },funext fun _ => (Factor.of_mul_cash ..).symm⟩
 · intro σ
   unfold penalty
   simp only [sub_eq_add_neg]
   refine Format.ASep.add (Format.ASep.add ?_ ?_) (Format.ASep.const _)
   · exact Format.Local.asep (p:=p.atBase s.axis) fun _ _ h => congrArg _ (h.1 rfl)
   · exact Format.Local.asep (p:=p.atBase (-s.axis.val)) fun _ _ h => congrArg (fun x => -wt (s.u σ) x) (h.2 rfl)
 · rintro r ⟨m,n⟩
   rw [penalty_arch]
   simp only [Layout.shift_score,net,Layout.prod_score,Layout.leg_score]
   unfold note tap back
   rw [s.wt_direction (fun i => p.size*(s.band i).a),
     s.wt_direction (fun i => p.size*(s.band i).b)]
   simp
   ring
variable (W:Config F Λ)
abbrev mark:=prePrice none (s.watch f p ::ₘ W) t
def Budget (a b:s.I → ℝ) (c x:ℝ):Prop:=
 Pays (s.mark f p t W) x (fun r =>
  W.factor t*Factor.record p.center f*s.path f p t s.plain a b c r)
omit [Finite Λ] in
private lemma wt_mid (x a b:s.I → ℝ) (r:ℝ) (m:s.M):
  -wt (fun i => x i-r*((a+b) i)) m/(t:ℝ) =
   (1-1/2)*(-wt (fun i => x i-2*r*a i) m/(t:ℝ)) +
   (1/2)*(-wt (fun i => x i-2*r*b i) m/(t:ℝ)):=by
 rw [s.wt_direction x (a+b),s.wt_direction x a,s.wt_direction x b]
 rw [show wt (a+b) m=wt a m+wt b m by simp [wt,add_mul,Finset.sum_add_distrib]]
 ring
variable {s f p t W}
lemma Budget.add {a b a' b' c c' x y}
  (h:s.Budget f p t W a b c x)
  (k:s.Budget f p t W a' b' c' y):
  s.Budget f p t W (a+a') (b+b') (c+c') (x+y):=by
 refine Pays.add h k (fun r => ?_)
 refine .mul (.refl ..) (.mul (.of ?_ _) (.cash ?_))
 · refine .prod (.leg (Step.refl ..) ?_) (.leg (Step.refl ..) ?_)
   · exact s.wt_mid t (fun i => p.size*(s.band i).a) a a' r
   · exact s.wt_mid t (fun i => p.size*(s.band i).b) b b' r
 · unfold note; ring
variable (s f p t W) [Nonempty Λ]
lemma budget_constant (c:ℝ):
  s.Budget f p t W 0 0 c (c/t):=by
 apply Pays.of_exact
 refine Eventually.of_forall fun r => ?_
 have h:=s.path_eq f p t s.band 0 0 c r (r*(c/t)) (by simp [tap])
  (by simp [back]) rfl
 rw [mul_assoc,h, ← mul_assoc,Factor.price_mul_cash,EReal.coe_add]
 exact add_le_add (Obs.geo_eq (s.watch f p) W t).le le_rfl
variable {s f p t W}
lemma Budget.sum {J:Type*} {a b:J → s.I → ℝ} {x:J → ℝ}
  (h : ∀ j,s.Budget f p t W (a j) (b j) 0 (x j)) (R:Finset J):
  s.Budget f p t W (∑ j∈R,a j) (∑ j∈R,b j) 0 (∑ j∈R,x j):=by
 classical
 induction R using Finset.induction_on with
 | empty => simpa using s.budget_constant f p t W 0
 | @insert j R hj ih => simpa [hj] using (h j).add ih
variable (s f p t W)
open Classical in
def single (i:s.I) (x:ℝ) (j:s.I):=if j=i then x else 0
omit [Finite Λ] [Nonempty Λ] in
lemma path_single (i:s.I) (x y r:ℝ) (b:Band)
  (ha:p.size*(s.band i).a-r*x=p.size*b.a)
  (hb:p.size*(s.band i).b-r*y=p.size*b.b):
  Factor.record p.center f *
   s.path f p t s.plain (s.single i x) (s.single i y) 0 r =
   (s.patch i b).factor f p t *
    Factor.cash (p.size*(b.base t-(s.band i).base t)):=by
 classical
 refine s.path_eq _ _ _ (Function.update s.band i b) _ _ _ _ _ ?_ ?_ ?_
 · intro j
   rcases eq_or_ne j i with rfl | h
   · simpa [single,tap]
   · simp [single,tap,h]
 · intro j
   rcases eq_or_ne j i with rfl | h
   · simpa [single,back]
   · simp [single,back,h]
 have e:(∑ j,(Function.update s.band i b j).base t)-s.base t =
   b.base t-(s.band i).base t:=by
  rw [base, ← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp
 rw [← e,note]; ring
lemma budget_tap (hp:0<(p.size:ℝ)) (i:s.I) (x:ℝ) (hx:0≤x):
  s.Budget f p t W (s.single i x) (s.single i 0) 0 (x/(s.band i).a):=by
 intro D hd
 let w (r:ℝ):=r*x/p.size
 have tw:Tendsto w (𝓝[>] 0) (𝓝 0):=by
  suffices Continuous w from by
   simpa [w,ContinuousWithinAt] using this.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  unfold w; fun_prop
 have ha:=(s.band i).pos
 have ta:Tendsto (fun r => (s.band i).a-w r) (𝓝[>] 0) (𝓝 (s.band i).a):=by
  simpa using tw.const_sub (s.band i).a
 filter_upwards [self_mem_nhdsWithin,ta.eventually (lt_mem_nhds ha),
   (tendsto_const_nhds.div ta ha.ne').eventually (gt_mem_nhds hd)] with r hr hpos hd
 change 0<r at hr
 have hw:0≤w r:=div_nonneg (mul_nonneg hr.le hx) hp.le
 let b:Band:=⟨_,_,hpos,(sub_le_self _ hw).trans_lt (s.band i).lt⟩
 have e:p.size*(s.band i).a-r*x=p.size*b.a:=by
  change _=_*(_-w r)
  unfold w
  rw [mul_sub,mul_div_cancel₀ _ hp.ne']
 have h:=s.allow_tap (Reader.geo t) f p i b hw rfl rfl (W.factor t)
 rw [loaded,loaded,PF.map_id,PF.map_id] at h
 rw [mul_assoc,s.path_single f p t i _ _ _ b e (by rw [mul_zero,sub_zero]),
  ← mul_assoc,Factor.price_mul_cash]
 have ep:(W.factor t*s.factor f p t).price (supply F).geo=s.mark f p t W:=
  Obs.geo_eq (s.watch f p) W t
 rw [ep] at h
 apply (add_le_add h le_rfl).trans
 rw [← EReal.coe_add, ← EReal.coe_add,EReal.coe_le_coe_iff,add_assoc]
 apply add_le_add le_rfl
 change x/b.a<D at hd
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hd.le hr.le)
 unfold w
 exact le_of_eq (by field_simp [hp.ne',b.pos.ne']; ring)
abbrev tariff:=(s.watch f p).current W t
def bid (d:Scheme F A → ℝ) (i:s.I) (x:ℝ):=
 x*(if 0≤x then s.actPlus d i else s.actMinus d i)
private lemma limit_bid {d:Scheme F A → ℝ} (h:s.Admissible d)
  (i:s.I) (x c:ℝ) (hc:0<c):
  Tendsto (fun r => c*(s.resp d i (r*x/c)-d (.ink s))/r)
   (𝓝[>] (0:ℝ)) (𝓝 (s.bid d i x)):=by
 rcases eq_or_ne x 0 with rfl | hx
 · simp [bid]
 have ta:Tendsto (fun r => r*x/c) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  simpa using (((tendsto_id.mono_left
   (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Set.Ioi 0))).mul_const x).div_const c)
 have ts:Tendsto (fun r => (s.resp d i (r*x/c)- d (.ink s))/(r*x/c)) (𝓝[>] (0:ℝ))
   (𝓝 (if 0≤x then s.actPlus d i else s.actMinus d i)):=by
  split
  · refine (h.tendsto_actPlus i).comp (tendsto_nhdsWithin_iff.mpr ⟨ta, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_pos (mul_pos hr (by positivity)) hc
  · rename_i hneg
    refine (h.tendsto_actMinus i).comp (tendsto_nhdsWithin_iff.mpr ⟨ta, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr (lt_of_not_ge hneg)) hc
 apply (ts.const_mul x).congr'
 filter_upwards [self_mem_nhdsWithin] with r hr
 change 0<r at hr
 field_simp
lemma budget_bid (hp:0<(p.size:ℝ)) (i:s.I) (x:ℝ):
  s.Budget f p t W (s.single i x) (s.single i (-x)) 0
   (s.bid (s.tariff f p t W) i x):=by
 intro D hd
 have h:=s.limit_bid ((s.watch f p).current_ok W t s) i x _ hp
 let w (r:ℝ):=r*x/p.size
 have tw:Tendsto w (𝓝[>] 0) (𝓝 0):=by
  suffices Continuous w from by
   simpa [w,ContinuousWithinAt] using this.continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  unfold w; fun_prop
 filter_upwards [self_mem_nhdsWithin,tw (s.band i).interval_mem,h.eventually (gt_mem_nhds hd)]
  with r hr hw h
 change 0<r at hr
 change w r∈(s.band i).interval at hw
 rw [mul_assoc,s.path_single f p t i _ _ r ((s.band i).grow (w r)) ?_ ?_,
  Band.base_grow _ _ hw,sub_self,mul_zero,Factor.cash_zero,mul_one]
 · change (W.factor t*((s.grow i (w r)).watch f p).factor t).price _≤_
   rw [Obs.geo_eq,EReal.coe_le_coe_iff]
   let P:=(s.grow i (w r)).mark f p t W
   let Q:=s.mark f p t W
   change (p.size:ℝ)*((P-Q)/p.size-(Q-Q)/p.size)/r<D at h
   rw [sub_self,zero_div,sub_zero,mul_div_cancel₀ _ hp.ne',div_lt_iff₀' hr] at h
   exact (sub_le_iff_le_add'.mp h.le)
 · rw [Band.grow_a _ hw,mul_sub]
   unfold w; rw [mul_div_cancel₀ _ hp.ne']
 · rw [Band.grow_b _ hw,mul_add,mul_neg,sub_neg_eq_add]
   unfold w; rw [mul_div_cancel₀ _ hp.ne']
def doors := ∑ i,1/(s.band i).a
lemma budget_main (hp:0<(p.size:ℝ)) (δ:ℝ) (hδ:0<δ) (c:ℝ):
  s.Budget f p t W (s.tapPay δ) (-s.fee) c
   (s.charge (s.tariff f p t W)+δ*s.doors+c/t):=by
 classical
 have hv (i : s.I) : 0 ≤ s.leak i :=
  (arch_const 0).symm.trans_le (arch_mono fun _ => s.cert.nonneg i _)
 have h:=((Budget.sum (fun i => s.budget_bid f p t W hp i (s.fee i)) Finset.univ).add
   (Budget.sum (fun i => s.budget_tap f p t W hp i _ (add_nonneg (hv i) hδ.le)) Finset.univ)).add
    (s.budget_constant f p t W c)
 have e (a:s.I → ℝ):(∑ i,s.single i (a i))=a:=by
  ext; simp [Finset.sum_apply,single]
 rw [e,e,e (fun i => -s.fee i),e (fun _ => 0),show (fun _:s.I => (0:ℝ))=0 from rfl] at h
 simpa [tapPay,leak,doors,bid,Sensor.charge,slack,div_eq_mul_inv,add_mul,
  Finset.mul_sum,Finset.sum_add_distrib,add_assoc] using! h
lemma funded (hp:0<(p.size:ℝ)) (D:s.Dye)
  (hclean : ∀ᶠ w in 𝓝 (fun i => (p.size:ℝ)*(s.band i).a),s.Clean D.val w)
  (δ:ℝ) (hδ:0<δ) (C:IPlace F → ℝ)
  (h : ∀ x,Fits (D.val x) (s.penalty δ C) 1):
  Funded t (s.factor f p t) (W.factor t) (s.mark f p t W)
   (s.charge (s.tariff f p t W)+δ*s.doors+arch C /t):=by
 obtain ⟨L,e⟩:=s.ledger f p t D δ C h
 let a:=s.tapPay δ
 let b := -s.fee
 let c:=arch C
 let Y:=s.path f p t s.plain a b c
 have eq : ∀ᶠ r in 𝓝 (0:ℝ),Equivalent t (Y r) (L.path r):=by
  have ht:Tendsto (s.tap p a) (𝓝 (0:ℝ)) (𝓝 (fun i => (p.size:ℝ)*(s.band i).a)):=by
   refine tendsto_pi_nhds.mpr fun i => ?_
   simpa [tap] using tendsto_const_nhds.sub ((tendsto_id (x:=𝓝 (0:ℝ))).mul_const (a i))
  rw [e]
  exact (ht.eventually hclean).mono fun r hr => Clean.equivalent hr b c
 rw [← s.path_zero f p t a b c, ← zero_add (_+arch C/_)]
 apply Funded.mul
 · refine Funded.record _ _ ?_
   rw [mul_right_comm,mul_assoc,path_zero]
   exact ((s.watch f p).geo_eq W t).le
 · refine ⟨L,eq.self_of_nhds, ?_⟩
   apply Pays.of_le (s.budget_main f p t W hp δ hδ c)
   exact (eq.filter_mono nhdsWithin_le_nhds).mono fun r hr => (hr.geo _).ge
lemma eligible:(s.watch f p).Eligible:=by
 obtain ⟨D⟩:=s.exists_dye
 obtain ⟨K,hK⟩:=eventually_atTop.mp D.clean
 refine Obs.eligible K ?_ p
 intro q hq hk W ε he
 have third:0<ε/3:=by positivity
 have lim:Tendsto (fun δ => δ*s.doors) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Set.Ioi 0))).mul_const s.doors
 obtain ⟨δ,hδ,hdoor⟩:=(eventually_mem_nhdsWithin.and (lim.eventually (gt_mem_nhds third))).exists
 change δ*s.doors<ε/3 at hdoor
 obtain ⟨C,h⟩:=D.cover δ hδ
 filter_upwards [(s.watch f q).charge_upper W (lt_add_of_pos_right _ third),
   ((tendsto_const_nhds (x:=arch C)).div_atTop uTemp_real).eventually (gt_mem_nhds third)]
  with t hf hc
 refine (s.funded f q t W hq D (hK _ hk) δ hδ C h).mono ?_
 let m:=s.charge ((s.watch f q).tariff W)
 rw [Obs.charge,ite_eq_right (NNReal.coe_pos.mp hq).ne']
 change _ ≤ m+ε
 change s.charge (s.tariff f q t W) < m+ε/3 at hf
 change arch C/t<ε/3 at hc
 linarith only [hdoor,hf,hc]
end BSD.H.Sensor
namespace BSD.H
variable {F:Type} [Field F] [NumberField F] [Places F] {Λ:Type} [Finite Λ] [Nonempty Λ]
lemma Obs.valid_all (o:Obs F Λ):o.Valid:=by
 rcases o with ⟨⟨_,f,s|d⟩,p⟩
 · exact (s.eligible f p).valid
 · exact d.valid f p
lemma Config.cap_impl (W:Config F Λ):W.Capped:=W.capped_valid (fun o _ => o.valid_all)
end BSD.H
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' Λ'' A:Type}
variable [Finite Λ] [Nonempty Λ]
lemma Config.bdd_loc (W:Config F Λ) (v:FPlace F) (t:Temp) (i:(supply F).Ω v t):
  (W.loc v t).Bdd ((supply F).loc v t i):=by
 exact Config.bdd_loc_impl W v t i
lemma Config.dom_localCost (W:Config F Λ) (v:FPlace F) (t:Temp):
  Dom (W.localCost v t):=by
 exact Config.dom_localCost_impl W v t
lemma tendsto_price (c:Channel F) (W:Config F Λ):
  Tendsto (prePrice c W) uTemp (𝓝 (price c W)):=by
 exact tendsto_price_impl c W
variable (c:Channel F)
@[simp] lemma price_zero:price c (0:Config F Λ)=0:=by
 exact price_zero_impl c
lemma price_equiv [Finite Λ'] (W:Config F Λ) (e:Λ' ≃ Λ):
  price c (W.pull e)=price c W:=by
 exact price_equiv_impl c W e
lemma price_prod [Finite Λ'] [Nonempty Λ'] (W:Config F Λ) (V:Config F Λ'):
  price c (W.pull Prod.fst+V.pull Prod.snd)=price c W+price c V:=by
 exact price_prod_impl c W V
lemma price_pi {ι:Type} [Fintype ι] {A:ι → Type} [∀ i,Finite (A i)]
  [∀ i,Nonempty (A i)] (W : ∀ i,Config F (A i)):
  price c (∑ i,(W i).pull (fun l : ∀ i,A i => l i)) = ∑ i,price c (W i):=by
 exact price_pi_impl c W
lemma price_interp {t:ℝ} (ht:t∈Set.Icc (0:ℝ) 1)
  {ι:Type*} (s:Multiset ι) {x y z:ι → Obs F Λ}
  (h : ∀ i∈s,Obs.Interp t (x i) (y i) (z i)):
  price c (s.map z)≤(1-t)*price c (s.map x)+t*price c (s.map y):=by
 exact price_interp_impl c ht s h
lemma price_moves {ι:Type*} (s:Multiset ι) {x y:ι → Obs F Λ}
  (h : ∀ i∈s,(x i).1=(y i).1):
  |price c (s.map x)-price c (s.map y)| ≤
   (s.map (fun i => (x i).1.moveFee (x i).2 (y i).2)).sum:=by
 exact price_moves_impl c s h
lemma price_move (W:Config F Λ) (k:Look F Λ) (p q:Pose):
  |price c ((k,p) ::ₘ W)-price c ((k,q) ::ₘ W)| ≤ k.moveFee p q:=by
 exact price_move_impl c W k p q
@[simp] lemma price_shift (W:Config F Λ) (x:Base):
  price c (W.shift x)=price c W:=by
 exact price_shift_impl c W x
@[simp] lemma price_dilate (W:Config F Λ) (a:ℝ≥0):
  price none (W.dilate a)=a*price none W:=by
 exact price_dilate_impl W a
lemma price_collapse (W:Config F Λ) (o:Obs F Λ) (h:o.2.size=0):
  price c (o ::ₘ W)=price c (.record o.2.center o.1.sym ::ₘ W):=by
 exact price_collapse_impl c W o h
lemma price_le_record (W:Config F Λ) (x:Point) (f:Λ → A):
  price c W≤price c (.record x f ::ₘ W):=by
 exact price_le_record_impl c W x f
lemma Config.Holds.price_record {W:Config F Λ} {x:Point} {f:Λ → A}
  (h:W.Holds x f):price c (.record x f ::ₘ W)=price c W:=by
 exact Config.Holds.price_record_impl c h
lemma Config.Holds.price_copy {W:Config F Λ} {x:Point} {f:Λ → A}
  (h:W.Holds x f) (y:Point):
  price c (.record y f ::ₘ W)-price c W ≤
   dist x y*Real.log (Nat.card (Set.range f)):=by
 exact Config.Holds.price_copy_impl c h y
lemma price_triangle {W:Config F Λ} {f:Λ → A} {P:Page} {x y:Plane}
  (hx:W.Holds (P.place x) f) (hy:W.Holds (P.place y) f) (z:Plane):
  price c (.record (P.place z) f ::ₘ W)-price c W ≤
   (dist x z+dist y z-dist x y)/2*Real.log (Nat.card (Set.range f)):=by
 exact price_triangle_impl c hx hy z
lemma price_wire (x y:Point):
  price c (.record x id ::ₘ {Obs.record y (id:Λ → Λ)}) =
   dist x y*Real.log (Nat.card Λ):=by
 exact price_wire_impl c x y
lemma price_le_global (W:Config F Λ):price c W≤price none W:=by
 exact price_le_global_impl c W
lemma deficit_le (u:Submean F) (W:Config F Λ):
  deficit u W≤u.bound*deficit (.full u.place) W:=by
 exact deficit_le_impl u W
lemma Obs.isTariff (o:Obs F Λ) (W:Config F Λ):
  IsTariff (o.tariff W):=by
 exact Obs.isTariff_impl o W
lemma Config.cap (W:Config F Λ) (s:Finset (FPlace F)):
  ∑ v∈s,wf v*deficit (.full v) W≤W.charge:=by
 exact Config.cap_impl W s
end CurveBSD.BSD.H
end
end
