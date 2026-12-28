import Conjectures.Goldbach.Bsd386Dispersion.Volume058
import Conjectures.Goldbach.Bsd386Dispersion.Volume063
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Probability.Distributions.Gaussian.Real
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Flat Filter Mat Real
open scoped Topology ENNReal Classical
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
open MeasureTheory Plane Item
variable {e:Axis} {d p:ℝ} {r:Probe m e d A} {s:Probe m e d B}
namespace Contract
lemma cell {u:ℝ} {r':Probe m e u A} {X Y:Contract r} {X':Contract r'}
  (hp:1<p) (he:d/u=p)
  (hX:X.Liquid) (hY:Y.Liquid)
  (base:Y.base=X.base)
  (f:Mat A A K)
  (swap_b:act f X.base.val=X.base.val)
  (swap_n:act f X.num.val=Y.num.val)
  (climb:r'.toTester.Climb r.toTester)
  (short_b:X'.base.val=X.base.val)
  (short_n:X'.num.val=X.num.val)
  (fold : ∀ z,2*r'.double.eval (act (rows 1 f) z)=r'.eval z):
  1+Y.num.worth^p≤(X'.base⊔X'.num).worth+X.credit p:=by
 let b:=X.base
 let x:=X.num
 let y:=Y.num
 let F:Mat (A+A) A K:=rows 1 f
 let g:=act F (b.val⊔x.val)
 let t:=act F b.val⊔act (inr A A K) y.val
 let void:={ X with num:=⊥ }
 let err:=X.diag void
 have dec:t≤g⊔err.num.val:=by
  apply sup_le
  · exact le_sup_of_le_left (act_mono _ le_sup_left)
  · change act _ Y.num.val≤_
    rw [← swap_n,act_act,show (Mat.mm (inr A A K) f)=F + -inl A A K by apply ext_rows <;> simp [F]]
    apply (act_add _ _ _).trans
    rw [act_neg]
    exact sup_le_sup (act_mono _ le_sup_right) le_sup_left
 let incl:={ err with num:=(b⊔x).diag (b⊔y) }
 have hIncl:incl.Liquid:=by
  let L:={ X with num:=b⊔x }
  let R:={ X with num:=b⊔y }
  have hp0:X.par.Liquid:=liquid_flat rfl
  have hL:L.Liquid:=hp0.merge (X'':=L) hX rfl rfl le_rfl
  have hR:R.Liquid:=hp0.merge (X'':=R) hY base.symm rfl le_rfl
  intro p hp; exact hL.diag hR hp
 have bound : g ≤ incl.num.val := by
  rw [show g=act (inl A A K+(Mat.mm (inr A A K) f)) (X.base.val⊔X.num.val) by
   rw [show inl A A K+(Mat.mm (inr A A K) f)=F by apply ext_rows <;> simp [F]]]
  apply (act_add _ _ _).trans
  rw [← act_act f,act_sup f,swap_b,swap_n]
  exact le_rfl
 let graph:={ err with num:=
  ⟨g,ne_top_of_le_ne_top incl.num.fin (r.double.mono bound)⟩ }
 let tri:={ err with num:=
  ⟨t,ne_top_of_le_ne_top (graph.num⊔err.num).fin (r.double.mono dec)⟩ }
 have hgraph:graph.Liquid:=hIncl.mono (X':=graph) rfl (Item.le.mpr bound)
 have v:void.Liquid:=fun _ => (empty _ rfl).1
 have er:err.credit p=X.credit p/2:=by
  rw [show err=X.diag void from rfl,(diagonal (hX hp) (v hp)).2,
   (empty p (X:=void) rfl).2,add_zero]
 let cost:=X'.base⊔X'.num
 have ceil:graph.Ceiling u (cost.worth/2):=by
  have gg:act (rows (1:Mat A A K) f) cost.val=g:=by
   simp [cost,g,b,x,F,short_b,short_n]
  have gg:=(gg ▸ fold cost.val:2*r'.double.eval g=r'.eval cost.val)
  let z:={ X'.diag X' with num:=
   ⟨g,fun h => cost.fin (by rw [← gg,h]; simp)⟩ }
  refine ⟨_,z,climb.double ?_,rfl,congrArg₂ Plane.sum short_b short_b,?_⟩
  · have ud:u<d:=(one_lt_div r'.hd).mp (he ▸ hp)
    simp [← pos_sub,abs_of_pos,sub_pos.mpr ud,r.hd,r'.hd]
  · rw [le_div_iff₀' (by norm_num)]
    have k:=congrArg ENNReal.toReal gg
    rw [ENNReal.toReal_mul] at k
    norm_num at k
    exact k.le
 have pos:0<cost.worth:=lt_of_lt_of_le (by rw [X'.unit]; norm_num)
  (Item.mono le_sup_left)
 have ht:Item.Tri tri.num X.par.num Y.num:=
  ⟨by change act _ t=b.val; simp [t,F],le_sup_right⟩
 have hb:Item.Tri tri.base X.par.base Y.base:=by rw [base]; exact b.diag_tri b
 have h:=pressure (U:=X.par) (T:=tri) hp he (liquid_flat rfl) hY hgraph (hX.diag v)
  (Item.le.mpr dec) rfl rfl ht hb (half_pos pos) ceil
 change (X.base.worth^p+_)/2≤_+err.credit p at h
 rw [er,X.unit,one_rpow] at h
 linarith
end Contract
namespace Probe
variable (r)
private lemma copy (h:m.Near {pos e d} r.deck):
  let p:=pos e d
  let H:=r.deck
  m.Free (H.prod H) ((H.prod H).double p)
   (cols 1 ((Reindex.swap r.col r.col).mat K).tr):=by
 intro p H
 have hn:m.Near {p} (H.prod H):=h.prod h
 have hd:=Hub.band_local hn (hn.double (Set.mem_singleton p))
 have hh:m.Plain (H.prod H):=
  r.plain.prod r.plain
 rw [cols_eq,one_mm]
 have hl:=(hh.inlay ((H.prod H).double_stack p).inl).tr
 have hr:=(hh.inlay ((H.prod H).double_stack p).inr).tr
 exact hd.free_add hl ((hh.inlay (H.inlay_swap H)).tr.mm hr)
lemma fold (h:m.Near {pos e d} r.deck) (z:Plane m (A*A)):
  2*(r.ten r).double.eval (act (rows 1 ((Reindex.swap A A).mat K)) z)
   = (r.ten r).eval z:=by
 apply le_antisymm _ (by
  simpa using (r.ten r).triangle
   (p:=act (rows 1 ((Reindex.swap A A).mat K)) z) (q:=⊥) (by simp))
 induction z using Plane.induction
 rename_i F x
 rw [act_span,double_span,tr_mm,tr_rows,mm_assoc,cols_bidi,tr_one,one_mm,eval_span]
 simp only [ten,Tester.ten]
 have hn:
   (Mat.mm (((Reindex.swap A A).mat K).tr) (Mat.kron r.mat r.mat)) =
    (Mat.mm (Mat.kron r.mat r.mat) (((Reindex.swap r.col r.col).mat K).tr)):=by
  rw [Reindex.tr_mat,Reindex.tr_mat]
  exact Reindex.swap_nat r.mat r.mat
 have k:cols ((Mat.kron r.mat r.mat)) ((Mat.mm (((Reindex.swap A A).mat K).tr) (Mat.kron r.mat r.mat))) =
   (Mat.mm (Mat.kron r.mat r.mat) (cols 1 ((Reindex.swap r.col r.col).mat K).tr)):=by
  rw [mm_cols,mm_one,hn]
 rw [k,← mm_assoc]
 exact (r.copy h).right r.hd _ _
end Probe
namespace Contract
lemma couple {u:ℝ} {t:Probe m e d A} {s:Probe m e u A}
  {X:Contract r} {Y:Contract t} {Z:Contract s}
  (hp:1<p) (he:d/u=p)
  (hX:X.Liquid) (hY:Y.Liquid)
  (xb:X.base.val=Z.base.val)
  (xn:X.num.val=Z.num.val)
  (yb:Y.base.val=Z.base.val)
  (yn:Y.num.val=Z.num.val)
  (cx:s.toTester.Climb r.toTester)
  (cy:s.toTester.Climb t.toTester)
  (h:m.Near {pos e u} s.deck):
  1+Y.num.worth^p≤(Z.base⊔Z.num).worth+X.credit p:=by
 have l:X.par.Liquid:=liquid_flat rfl
 have k:Y.par.Liquid:=liquid_flat rfl
 have b:=cell (X':=Z.ten Z.par) hp he (hX.ten k) (l.ten hY) rfl
  ((Reindex.swap A A).mat K)
  (by simp [ten,par,xb,yb,ten_swap])
  (by simp [ten,par,xb,yb,xn,yn,ten_swap])
  (cx.ten cy)
  (congrArg₂ Plane.ten xb.symm yb.symm)
  (congrArg₂ Plane.ten xn.symm yb.symm)
  (s.fold h)
 rw [swap,ten_flat _ _ rfl] at b
 change 1+(X.base.ten Y.num).worth^p ≤
  (Z.base.ten Z.base⊔Z.num.ten Z.base).worth+_ at b
 rwa [← Item.sup_ten,worth_ten,worth_ten,X.unit,Z.unit,one_mul,mul_one] at b
end Contract
end CurveBSD.BSD.H.Row.Exchange
end
section
open Filter
namespace CurveBSD
namespace BSD.H.Row.Exchange
open Flat Filter Mat Real
open scoped Topology ENNReal Classical
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
open MeasureTheory Plane Item
private structure Pair (m:Hub J K) (e:Axis) (g:Lot J) (A:Shape J) where
 b:Plane m A
 B:Shape J
 col:Col m B
 z:Mat A B K
 opp:Opp e g b (span col z)
 mass:0<g.size m A
namespace Pair
variable {e:Axis} {g:Lot J} (P:Pair m e g A) {s t:ℝ} (hs:0<s) (h:s≤t)
private def price (s:ℝ) (x):=R e s x (span P.col P.z)
private abbrev probe:Probe m e t A where
 normer:=tariff A.card s
 col:=P.B
 deck:=P.col.deck.atPos (pos e s)
 mat:=P.z
 hd:=hs.trans_le h
 plain:=(m.plain_atPos _).mpr P.col.plain
 near:=(P.col.near.atPos _).mono (Set.singleton_subset_iff.mpr (by
  rcases h.eq_or_lt with rfl|h
  · exact right_mem_segment ..
  · exact pos_mem_segment _ hs h))
private lemma climb {v u:ℝ} (hv:0<v) (k:v≤u) (hsv:s≤v):
  (P.probe hs h).toTester.Climb (P.probe hv k).toTester:=by
 intro d hd n B F x
 have z:=m.w_move (n:=n+tariff A.card s) F (P.col.deck.atPos (pos e s))
  hd (pos e (v-s)) x P.z
 rw [Deck.atPos_atPos,norm_pos_vec,abs_of_nonneg (sub_nonneg.mpr hsv), add_assoc, ← pos_add, ← tariff_add,add_sub_cancel] at z

 exact z
private lemma eval (x):(P.probe hs h).eval x =
  rate e A.card s x (span P.col P.z)^(s/t):=by
 induction x using Plane.induction
 rw [Probe.eval_span,rate_span hs,m.w_rpow _ _ hs (hs.trans_le h)]
private lemma cost (y:Item (P.probe hs h)):y.worth=P.price s y.val^(s/t):=by
 rw [worth,eval, ← ENNReal.toReal_rpow]; rfl
private lemma cost_eq (y:Item (P.probe hs le_rfl)):y.worth=P.price s y.val:=by
 simpa [hs.ne'] using P.cost hs le_rfl y
variable {x:Plane m A}
private def good (hx:Good e g x):Item (P.probe hs h):=⟨x,by
 rw [eval]; exact ENNReal.rpow_ne_top_of_nonneg (div_nonneg hs.le (hs.le.trans h))
  (hx.finite_row P.opp.right hs P.mass)⟩
variable (hx:Good e g x)
private abbrev deal:Contract (P.probe hs h):=
 ⟨P.good hs h hx,P.good hs h P.opp.left,by
  rw [cost,price,show (P.good hs h P.opp.left).val=P.b from rfl,P.opp.one P.mass hs,one_rpow]⟩
private lemma liquid:(P.deal hs h hx).Liquid:=by
 apply Contract.liquid
 intro p hp
 have k:=lt_min hs (div_pos (hs.trans_le h) (by linarith:0<p))
 exact ⟨_,_,P.deal k (min_le_right ..) hx,P.climb _ _ _ _ (min_le_left ..),
  rfl,rfl,le_rfl⟩
private lemma premium_eval (v):
  premium (P.deal hs le_rfl hx).fee (v/s)=P.price s (P.b⊔shift v x)-1:=by
 rw [Contract.premium_rule,cost_eq,Item.sup,resize_pos _ (exp_pos _),log_exp,
  mul_div_cancel₀ _ hs.ne']; rfl
private lemma linked (hst:s<t):
  1+P.price s x≤P.price s (P.b⊔x) +
   (P.deal (hs.trans hst) le_rfl hx).credit (t/s):=by
 have ht:=hs.trans hst
 have k:=Contract.couple (Z:=P.deal hs le_rfl hx) ((one_lt_div hs).mpr hst) rfl
  (P.liquid ht le_rfl hx) (P.liquid hs hst.le hx) rfl rfl rfl rfl
  (P.climb _ _ _ _ hst.le) (P.climb _ _ _ _ le_rfl) (P.col.near.atPos _)
 rw [cost_eq,cost,price, ← rpow_mul R_nonneg,show s/t*(t/s)=1 by field_simp,rpow_one] at k
 exact k
private lemma two (hst:s<t):
  P.price s x≤(P.deal (hs.trans hst) le_rfl hx).credit (t/s):=by
 have hp:=(one_lt_div hs).mpr hst
 have ht:=hs.trans hst
 let X:=P.deal ht le_rfl hx
 let Y:=P.deal hs le_rfl hx
 have tail:=Y.profile.expires hp (P.liquid hs le_rfl hx hp)
 rw [← zero_add (X.credit _)]
 refine ge_of_tendsto' ((tail.comp tendsto_exp_atTop).add_const _) fun a => ?_
 dsimp only [Function.comp_apply]
 let v := -a*s
 let X':=P.deal ht le_rfl (hx.shift v)
 have c:X'.credit (t/s)=exp (-a)*X.credit (t/s):=by
  rw [show -a=t/s*(v/t) by unfold v; field_simp]
  exact (Contract.scaled (X':=X') (P.liquid ht le_rfl hx hp) rfl _ (Item.ext (by
   rw [resize_pos _ (exp_pos _),log_exp,mul_div_cancel₀ _ ht.ne']; rfl))).2
 have vs:v/s = -a:=mul_div_cancel_right₀ _ hs.ne'
 have j:=P.premium_eval hs hx v
 rw [vs,premium_eq,neg_neg] at j
 have k:=P.linked hs (hx.shift v) hst
 rw [show P.price s (shift v x)=exp (-a)*P.price s x by
   rw [price,R,rate_shift hs,fire_coe,vs,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos _).le]; rfl] at k
 exact le_of_mul_le_mul_left (by rw [mul_add,j,← c]; linarith) (exp_pos (-a))
end Pair
end BSD.H.Row.Exchange
namespace BSD.H.Row
open MeasureTheory Plane Flat Exchange Real
lemma Opp.swap {J K:Type} [Field K] {A:Shape J} {m:Hub J K}
  {e:Axis} {g:Lot J} {x b z:Plane m A} {t:ℝ}
  (ho:Opp e g b z) (ha:0<g.size m A) (hx:Good e g x) (ht:0<t):
  ∃ μ:Measure ℝ,IsProbabilityMeasure μ∧(∀ᵐ w ∂μ,0≤w) ∧
   Integrable (fun w => w) μ ∧
   (∀ p:ℝ,1<p → Integrable (fun w => w^p) μ) ∧
   (∀ v,R e t (b⊔Plane.shift v x) z = ∫ w,max (Real.exp (v/t)*w) 1 ∂μ) ∧
   ∀ s:ℝ,0<s → s<t → R e s x z ≤ ∫ w,w^(t/s) ∂μ:=by
 induction z using Plane.induction
 rename_i B F y
 let P:Exchange.Pair m e g A:=⟨b,B,F,y,ho,ha⟩
 let X:=P.deal ht le_rfl hx
 have hX:X.Liquid:=P.liquid ht le_rfl hx
 obtain ⟨μ,hμ⟩:=X.profile.sell one_lt_two (hX one_lt_two)
 refine ⟨μ,hμ.prob,hμ.nonneg,hμ.mean,fun p hp => (hμ.moment_eq hp (hX hp)).1,?_,?_⟩
 · intro v
   have k:=P.premium_eval ht hx v
   change premium X.fee _=_ at k
   rw [premium,hμ.price, ← integral_const_mul] at k
   simp only [mul_max_of_nonneg _ _ (exp_pos _).le, ← exp_add, add_neg_cancel,exp_zero] at k

   exact (sub_left_inj.mp k).symm
 · intro s hs hst
   have hp:=(one_lt_div hs).mpr hst
   exact (P.two hs hx hst).trans_eq (hμ.moment_eq hp (hX hp)).2
end BSD.H.Row
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Real Filter Topology MeasureTheory
namespace BSD.H.Row.Laws
variable {s d:ℝ}
private lemma mild_call (s):Ad.Mild (fun x => |x|^2) (call s):=by
 refine .square (by have := @continuous_call; fun_prop) 0 (exp s) (fun x => ?_)
 rw [abs_of_nonneg (call_nonneg ..),zero_add,abs_abs]
 have u:=add_one_le_exp (call s x)
 rw [exp_call] at u
 rcases le_max_iff.mp u with h|h
 · exact le_trans (by linarith:call s x≤0) (by positivity)
 · linarith
private lemma sq_chip (d):(fun x => chip d x^2)=chip (d/2):=by
 funext x
 rw [chip,chip,← Real.rpow_mul_natCast (abs_nonneg _)]
 simp [div_eq_mul_inv,mul_comm]
private lemma sq_abs':(fun x => |x|^2)=chip (1/2):=by simpa using sq_chip 1
variable {ι:Type*}
lemma passage (l:Ultrafilter ι) {t:ι → ℝ} (ht:Tendsto t l atTop)
  (μ:ι → ProbabilityMeasure ℝ)
  (mom : ∀ d,0<d → ∃ B, ∀ᶠ i in l,Integrable (chip d) (μ i)∧(∫ x,chip d x ∂μ i)≤B):
  ∃ ν:ProbabilityMeasure ℝ,
   (∀ d,0<d → Integrable (chip d) ν ∧
    Tendsto (fun i => ∫ x,chip d x ∂μ i) l (𝓝 (∫ x,chip d x ∂ν))) ∧
   (∀ s,Integrable (call s) ν ∧
    Tendsto (fun i => ∫ x,coupon s (t i) x ∂μ i) l (𝓝 (∫ x,call s x ∂ν))):=by
 obtain ⟨B,hb⟩:=mom 1 zero_lt_one
 rw [show chip 1=abs by exact funext chip_one] at hb
 have hcmp:=Ad.isCompact_momentBall continuous_abs (fun x:ℝ => abs_nonneg x)
  (fun r => by simp_rw [abs_le]; exact isCompact_Icc) B
 obtain ⟨ν,-,lim⟩:=hcmp.ultrafilter_le_nhds (l.map μ) (le_principal_iff.mpr hb)
 have weak:Tendsto μ l (𝓝 ν):=lim
 have pass (f:ℝ → ℝ) {d:ℝ} (hd:0<d) (h:Ad.Mild (chip d) f):
   Integrable f ν∧(∀ᶠ i in l,Integrable f (μ i)) ∧
    Tendsto (fun i => ∫ x,f x ∂μ i) l (𝓝 (∫ x,f x ∂ν)):=by
  obtain ⟨_,hb⟩:=mom d hd
  exact ⟨h.integrable (Ad.moment_closed (continuous_chip hd) (chip_nonneg d) weak hb).1,
   hb.mono (fun _ hi => h.integrable hi.1),
   h.tendsto (continuous_chip hd) (chip_nonneg d) weak hb⟩
 refine ⟨ν,fun d hd => ?_,fun s => ?_⟩
 · have mild:=Ad.Mild.square (continuous_chip hd) 0 1
    (g:=chip d) (fun _ => by simp)
   rw [sq_chip] at mild
   obtain ⟨i,-,c⟩:=pass _ (half_pos hd) mild
   exact ⟨i,c⟩
 · have mild:=mild_call s
   rw [sq_abs'] at mild
   obtain ⟨i,j,c⟩:=pass _ (by norm_num) mild
   refine ⟨i,coupon_tendsto ht (B:=max 1 B) (hb.mono fun _ k => ?_) j c⟩
   exact ⟨by simp,k.1,k.2.trans (le_max_right ..)⟩
end BSD.H.Row.Laws
namespace BSD.H.Row.Laws
structure Quote (t:ℝ) (P f:ℝ → ℝ) (μ:ProbabilityMeasure ℝ):Prop where
 int (s):Integrable (coupon s t) μ
 eq (s) : ∫ x,coupon s t x ∂μ=P s
 pay : ∀ d,0<d → d<t → f d ≤ ∫ x,chip d x ∂μ
variable {t:ℝ}
private lemma chip_pow {w:ℝ} (hw:0≤w) (d:ℝ):
  chip d (w^t)=w^(t/d):=by
 rw [chip,abs_of_nonneg (by positivity), ← Real.rpow_mul hw,div_eq_mul_inv]
private lemma coupon_pow (ht:0<t) (s) {w:ℝ} (hw:0≤w):
  coupon s t (w^t)=t*(max (exp (s/t)*w) 1-1):=by
 rcases hw.eq_or_lt with h|h
 · simp [coupon,← h,Real.zero_rpow ht.ne']
 have m (x:ℝ):max x 0/t=max (x/t) (0/t):=
  (show Monotone (· / t) from fun _ _ le => div_le_div_of_nonneg_right le ht.le).map_max
 rw [coupon,call_eq _ (by positivity),abs_of_nonneg (by positivity),log_rpow h,
  m,exp_monotone.map_max,zero_div,exp_zero, add_div,mul_div_cancel_left₀ _ ht.ne',exp_add,exp_log h]

lemma Quote.make (ht:0<t)
  {P f:ℝ → ℝ} (μ:Measure ℝ) [IsProbabilityMeasure μ]
  (nn : ∀ᵐ w ∂μ,0≤w) (hi:Integrable (fun w => w) μ)
  (h : ∀ s,P s=t*((∫ w,max (exp (s/t)*w) 1 ∂μ)-1))
  (pay : ∀ d,0<d → d<t → f d ≤ ∫ w,w^(t/d) ∂μ):
  ∃ ν,Quote t P f ν:=by
 have m:AEMeasurable (fun w:ℝ => w^t) μ:=by fun_prop
 have ma (s):Integrable (fun w => max (exp (s/t)*w) 1) μ:=
  (hi.const_mul _).sup (integrable_const _)
 let ν:ProbabilityMeasure ℝ:=⟨_,(Measure.isProbabilityMeasure_map_iff m).mpr inferInstance⟩
 have mc (s):AEStronglyMeasurable (coupon s t) ν:=by unfold coupon; have := @continuous_call; fun_prop
 refine ⟨ν,?_,?_,?_⟩
 · intro s
   apply (integrable_map_measure (mc s) m).mpr
   exact (((ma s).sub (integrable_const _)).const_mul t).congr
    (nn.mono fun _ hw => (coupon_pow ht s hw).symm)
 · intro s
   refine (integral_map m (mc s)).trans ?_
   rw [integral_congr_ae (nn.mono (fun _ hw => coupon_pow ht s hw)),integral_const_mul,
    integral_sub (ma s) (integrable_const _),h]
   simp
 · intro d hd hdt
   refine (pay d hd hdt).trans_eq (Eq.symm ?_)
   refine (integral_map m (continuous_chip hd).aestronglyMeasurable).trans ?_
   exact integral_congr_ae (nn.mono (fun _ hw => chip_pow hw d))
lemma collect {p:ℝ → ℝ → ℝ} {f l:ℝ → ℝ}
  (q : ∀ t,0<t → ∃ μ,Quote t (p t) f μ)
  (bound : ∀ d t,0<d → d<t → ∀ s,p t s≤d*exp (s/d)*f d)
  (lim : ∀ s,Tendsto (fun t => p t s) atTop (𝓝 (l s))):
  ∃ ν:ProbabilityMeasure ℝ,Reads ν 1 l ∧
   ∀ d,0<d → f d ≤ ∫ x,chip d x ∂ν:=by
 have:Nonempty (ProbabilityMeasure ℝ):=⟨(q 1 zero_lt_one).choose⟩
 choose! μ h using q
 let u:=Ultrafilter.of (atTop:Filter ℝ)
 have le:(u:Filter ℝ)≤atTop:=Ultrafilter.of_le _
 refine Exists.elim (passage u (tendsto_id'.mpr le) μ ?_) (fun ν ⟨mom,calls⟩ => ?_)
 swap
 · refine ⟨ν,⟨by simp,fun s => ⟨(calls s).1,?_⟩⟩,fun d hd => ?_⟩
   · refine tendsto_nhds_unique_of_eventuallyEq (calls s).2 ((lim s).mono_left le) ?_
     filter_upwards [le (eventually_gt_atTop 0)] with t ht
     exact (h t ht).eq s
   · refine ge_of_tendsto (mom d hd).2 ?_
     filter_upwards [le (eventually_gt_atTop d)] with t ht
     exact (h t (hd.trans ht)).pay d hd ht
 · intro d hd
   refine ⟨∫ s,covering d f s, ?_⟩
   filter_upwards [le (eventually_gt_atTop (2*d))] with t ht
   have tp:0<t:=(by positivity:0<2*d).trans ht
   have k:=h t tp
   have i (s):Integrable (call s) (μ t):=by
    refine (k.int s).mono' (by have := @continuous_call; fun_prop) (.of_forall (fun x => ?_))
    rw [Real.norm_of_nonneg (call_nonneg ..)]
    exact call_le_coupon tp s x
   refine bound_moment hd f i (fun r hr rd s => ?_)
   refine (integral_mono (i s) (k.int s) (call_le_coupon tp s)).trans ?_
   exact (k.eq s).trans_le (bound _ _ hr (rd.trans_lt ht) s)
end BSD.H.Row.Laws
namespace BSD.H.Row.Laws
open Flat
open Mat hiding pull pull_one
open Band Plane
open scoped Classical
variable {J K:Type} [Field K] {A B C:Shape J} {m:Hub J K} {g:Lot J} {e:Axis}
variable {p q:Plane m A} {u v:Plane m B} {a:Mat B A K} {d:ℝ}
abbrev l (e:Axis) (g:Lot J) (p:Plane m A) (a:Mat B A K) (u:Plane m B):=
 curve e g (sheet p) a (sheet u)
variable (h:Opp e g u v) (hp:Aligned e g p) (ha:m.Limited a)
include h hp ha
lemma limit (s:ℝ):
  First (fun t => Q e g t (u⊔shift s (act a p)) v) (g.size m B)
   (l e g p a u s):=by
 rw [l,curve,raise_sheet,gain.sheets (hp.shift s).frayed h.aligned.frayed ha,
  act_shift,sub_eq_add_neg,show -V e g u=V (rev e) g v by linarith [h.opposite]]
 exact (separation (h.full.sup ((hp.good.act h.fits ha).shift s)) h.flip.full).first
private lemma law_pos (hn:0<g.size m B):
  ∃ ν:ProbabilityMeasure ℝ,Reads ν 1 (fun s => l e g p a u s/g.size m B) ∧
   ∀ d,0<d → R e d (act a p) v ≤ ∫ x,chip d x ∂ν:=by
 have k:=hp.good.act h.fits ha
 apply collect (p:=fun t s => t*(Q e g t (u⊔shift s (act a p)) v-g.size m B)
  / g.size m B)
 · intro t ht
   obtain ⟨μ,prob,nn,hi,-,rate,pay⟩:=h.swap hn k ht
   refine Quote.make ht μ nn hi (fun s => ?_) pay
   rw [Q_size ht h.fits hn,rate,div_eq_iff hn.ne']
   ring
 · intro d t hd hdt s
   apply (div_le_iff₀ hn).mpr
   refine (Q_move hd hdt.le (h.left.sup (k.shift s)) h.right).trans ?_
   have le:=Q_sup hd h.left (k.shift s) h.right
   rw [Q_shift hd,h.equal hd,Q_size (p:=act a p) (q:=v) hd h.fits hn] at le
   linarith only [mul_le_mul_of_nonneg_left le hd.le]
 · exact fun s => (limit h hp ha s).tendsto.div_const _
lemma law:
  ∃ μ:Measure ℝ,IsFiniteMeasure μ∧Reads μ (g.size m B) (l e g p a u) ∧
   ∀ d,0<d → Q e g d (act a p) v ≤ ∫ x,chip d x ∂μ:=by
 rcases (h.fits.nonneg (m:=m)).eq_or_lt with hn | hn
 · have z (d) (hd:0<d):=Q_null hd (hp.good.act h.fits ha) h.right hn.symm
   refine ⟨0,inferInstance,⟨by simp [← hn],fun s => ⟨by simp,?_⟩⟩,fun d hd => by simp [z d hd]⟩
   rw [integral_zero_measure]
   have le:=curve.sharp hp.frayed h ha zero_lt_one s
   rw [z 1 zero_lt_one,mul_zero] at le
   exact (curve.nonneg hp.frayed.ready h.aligned.frayed.ready ha s).antisymm le
 obtain ⟨ν,k,q⟩:=law_pos h hp ha hn
 let c:NNReal:=⟨_,hn.le⟩
 refine ⟨c•(ν:Measure ℝ),inferInstance,⟨?_,fun s => ?_⟩,fun d hd => ?_⟩
 · have mass:=measureReal_nnreal_smul_apply (μ:=(ν:Measure ℝ)) (s:=Set.univ) c
   rw [probReal_univ (μ:=(ν:Measure ℝ)),mul_one] at mass
   exact mass
 · refine ⟨(k.calls s).1.smul_measure_nnreal,?_⟩
   rw [integral_smul_nnreal_measure,(k.calls s).2,NNReal.smul_def,smul_eq_mul]
   exact mul_div_cancel₀ _ hn.ne'
 · rw [Q_size hd h.fits hn,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul]
   exact mul_le_mul_of_nonneg_left (q d hd) hn.le
lemma ceiling (hd:0<d):
  Q e g d (act a p) v≤earnings e g d (sheet p) a (sheet u):=by
 obtain ⟨μ,fin,r,pay⟩:=law h hp ha
 exact (pay d hd).trans_eq
  (r.moment hd (curve.integrable hp.frayed.ready h.aligned.frayed.ready ha hd)).2
lemma ray {n b c:ℝ}
  (lr : ∀ s : ℝ, 0 ≤ s → l e g p a u s = s*n+b)
  (k:First (fun t => Q e g t (act a p) v) n c):
  c≤b:=by
 obtain ⟨μ,fin,r,pay⟩:=law h hp ha
 exact k.le (r.expand lr (fun _ hd => (r.moment hd
  (curve.integrable hp.frayed.ready h.aligned.frayed.ready ha hd)).1)) pay
end BSD.H.Row.Laws
namespace BSD.H.Row.Laws
open Flat
open Mat hiding pull pull_one
open Band Plane
open scoped Classical
variable {J K:Type} [Field K] {A B C:Shape J} {m:Hub J K} {g:Lot J} {e:Axis}
variable {p q:Plane m A} {u v:Plane m B} {a:Mat B A K} {d:ℝ}
lemma stack (hp:Aligned e g p) (hu:Aligned e g u) (ha:m.Limited a) (s):
  l e g p (rows 1 a) (p.sum u) s =
   max s 0*g.size m A+l e g p a u (min s 0):=by
 have k:=hp.frayed.ready
 have j:=hu.frayed.ready
 unfold l curve
 rw [sheet_sum,
  gain.loss (k.raise _) (k.blocks j) ((m.limited_one _).rows ha),
  pull_rows,pull_one,
  gain.loss (k.raise _) j ha, ← inf_assoc]
 rcases le_total 0 s with h|h
 · rw [min_eq_right h,max_eq_left h,k.raise_zero,
    inf_eq_right.mpr (k.raise_zero.ge.trans (k.raise_le h)),k.value_raise]
   ring
 · rw [min_eq_left h,max_eq_right h,zero_mul,zero_add,
    inf_eq_left.mpr ((k.raise_le h).trans k.raise_zero.le)]
private lemma compare (hp:Opp e g p q) (hu:Opp e g u v) (ha:m.Limited a):
  l e g p a u 0≤l (rev e) g v a.tr q 0:=by
 refine ray (hu.sum hp).flip hu.flip.aligned ((m.limited_one B).rows ha.tr) ?_
  ((limit hu hp.aligned ha 0).congr ?_)
 · intro s hs
   rw [stack hu.flip.aligned hp.flip.aligned ha.tr,max_eq_left hs,min_eq_right hs]
 · intro t ht
   rw [shift_zero,Q_rev ht,Q_act' ht,tr_rows,tr_one,tr_tr]
   simp [Plane.sum]
private lemma cash (hp:Aligned e g p) (s):
  l e g p (m.cash s•a) u 0=l e g p a u s:=by
 rw [l,curve,hp.frayed.ready.raise_zero,gain.cash]
 rfl
lemma transpose (hp:Opp e g p q) (hu:Opp e g u v) (ha:m.Limited a) (s):
  l e g p a u s=l (rev e) g v a.tr q s:=by
 rw [← cash hp.aligned, ← cash hu.flip.aligned, ← tr_smul]
 apply le_antisymm (compare hp hu (ha.cash s))
 simpa using compare hu.flip hp.flip (ha.cash s).tr
lemma merge (hp:Aligned e g p) (hu:Aligned e g u) (ha:m.Limited a)
  (hd:0<d):
  earnings e g d (sheet p) a (sheet u) ≤
   earnings e g d (sheet (u⊔act a p)) 1 (sheet u):=by
 obtain ⟨q,k⟩:=hp
 obtain ⟨v,i⟩:=hu
 have r:=k.aligned.frayed.ready
 have t:=i.aligned.frayed.ready
 have hc:=(m.limited_one B).cols ha
 obtain ⟨μ,fin,rd,-⟩:=law i k.aligned ha
 calc
  _≤earnings e g d (sheet (u.sum p)) (cols 1 a) (sheet u):=by
   refine rd.merge (g:=l e g (u.sum p) (cols 1 a) u) (fun s => ?_) hd
    (curve.integrable r t ha hd)
    (curve.integrable (i.sum k).aligned.frayed.ready t hc hd)
   rw [transpose (i.sum k) i hc,tr_cols,tr_one,
    stack i.flip.aligned k.flip.aligned ha.tr,transpose k i ha]
  _=_:=by
   rw [← one_mm (cols _ _),earnings.out,
    sheet_sum,push_cols,push_one,sheet_sup_act u p ha]
end BSD.H.Row.Laws
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat
open Mat hiding pull pull_one
open scoped Classical
variable {J K:Type} [Field K] {A B C A' B' C' D:Shape J} {m:Hub J K}
variable {g l:Lot J} {e:Axis}
open Band Plane
variable {x y x' y':Band m A} {z w:Band m B}
variable {p q:Plane m A} {u:Plane m B}
open Filter Topology MeasureTheory
variable {a:Mat B A K} {d:ℝ} {v:Plane m B}
private lemma offset (hx:Ready e g x) (hy:Ready e g y):
  Tendsto (fun s => curve e g x 1 y (-s)+s*g.size m A) atBot
   (𝓝 (bill e g x-bill e g y)):=by
 have m1:=m.limited_one A
 have k:=(curve.tendsto hy hx m1).add_const (bill e g x-bill e g y)
 rw [zero_add] at k
 refine k.congr fun s => ?_
 rw [curve, ← gain.raised (-s) (hy.raise s) hx m1,hy.raise_raise,
  neg_add_cancel,hy.raise_zero,gain.one,curve,gain.one,
  hx.value_raise,sup_comm (raise (-s) x) y]
 ring
lemma Opp.constraint (h:Opp e g p q)
  {i:Mat A B K} {r:Mat C A K} (s:m.Split i r):
  bill e g (pull i (sheet p)) = -V (rev e) g (act i.tr q):=by
 have n:=s.left h.fits
 have oh:=Ready.origin (e:=e) (m:=m) n
 have pp:=h.aligned.frayed.ready
 have rr:=pp.restrict s
 have pr:=h.flip.aligned.frayed.proj s.tr
 have t:=offset oh rr
 have k:=offset pr.ready (Ready.origin n)
 rw [bill_blank n,zero_sub] at t
 rw [bill_blank n,sub_zero,pr.value] at k
 apply neg_eq_iff_eq_neg.mp
 refine tendsto_nhds_unique_of_eventuallyEq t k (.of_forall fun w => ?_)
 dsimp only
 rw [curve,gain.loss (oh.raise _) rr (m.limited_one _),pull_one,
  ← gain.loss (oh.raise _) pp s.hi.limited,curve,gain.one, ← s.tr.pushes, ← push_raise]
 exact congrArg (· + _) (Laws.transpose (.origin n) h s.hi.limited (-w))
lemma Opp.ceiling (h:Opp e g u v) (hp:Aligned e g p) (ha:m.Limited a)
  (hd:0<d):
  Q e g d (act a p) v≤earnings e g d (sheet p) a (sheet u):=by
 exact Laws.ceiling h hp ha hd
lemma earnings.merge (hp:Aligned e g p) (hu:Aligned e g u) (ha:m.Limited a)
  (hd:0<d):
  earnings e g d (sheet p) a (sheet u) ≤
   earnings e g d (sheet (u⊔act a p)) 1 (sheet u):=by
 exact Laws.merge hp hu ha hd
end CurveBSD.BSD.H.Row
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Bundles
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory BraidedCategory
open SharedCat
variable {R A:Type u}
 [SmallCategory R] [MonoidalCategory R] [SymmetricCategory R]
 [SmallCategory A] [Abelian A]
 {F:R ⥤ A}
 {X Y Z X' Y' Z':R}
namespace Cyl
variable [Length A] (c:Cyl F)
structure Retains (K : ∀ X:R,Set (Subobject (F.obj X))):Prop where
 closed (X:R):IsClosed (K X)
 bot (X:R):⊥∈K X
 top (X:R):⊤∈K X
 sup {X:R} {a b}:a∈K X → b∈K X → a⊔b∈K X
 inf {X:R} {a b}:a∈K X → b∈K X → a⊓b∈K X
 pull {X Y:R} (f:X ⟶ Y) {b}:b∈K Y → b.pull (F.map f)∈K X
 left {X:R} (Y:R) {a}:a∈K X → c.left Y a∈K _
 len_unit:len (F.obj (𝟙_ R))=1
 size_rect {X Y:R} {a b}:a∈K X → b∈K Y →
  size (c.rect a b)=size a*size b
variable [Preadditive R]
structure Tensorization where
 G:Type u
 [cat:SmallCategory G]
 [abelian:Abelian G]
 [monoidal:MonoidalCategory G]
 [symmetric:SymmetricCategory G]
 [tensorExact:TensorExact G]
 [length:Length G]
 [multiplicative:Length.Multiplicative G]
 [complete:Length.Complete G]
 E:R ⥤ G
 [additive:E.Additive]
 [braided:E.Braided]
 subquot (Z:G) : ∃ (X:R) (W:G) (i:W ⟶ E.obj X) (p:W ⟶ Z),Mono i∧Epi p
 π:G ⥤ A
 [lex:PreservesFiniteLimits π]
 [rex:PreservesFiniteColimits π]
 len_π:π.LenPres
 e:E ⋙ π ≅ F
 compat_left {X:R} (Y:R) (a:Subobject (E.obj X)):
  ((leftCut E Y a).fmap π).push (e.hom.app _) =
   c.left Y ((a.fmap π).push (e.hom.app _))
 compat_right (X:R) {Y:R} (b:Subobject (E.obj Y)):
  ((rightCut E X b).fmap π).push (e.hom.app _) =
   c.right X ((b.fmap π).push (e.hom.app _))
namespace Tensorization
noncomputable instance projection2516L89p1:BsdAux.TypeOf (@cat) := @cat
noncomputable instance projection2516L89p2:BsdAux.TypeOf (@abelian) := @abelian
noncomputable instance projection2516L89p3:BsdAux.TypeOf (@monoidal) := @monoidal
noncomputable instance projection2516L89p4:BsdAux.TypeOf (@symmetric) := @symmetric
noncomputable instance projection2516L89p5:BsdAux.TypeOf (@tensorExact) := @tensorExact
noncomputable instance projection2516L89p6:BsdAux.TypeOf (@length) := @length
noncomputable instance projection2516L89p7:BsdAux.TypeOf (@multiplicative) := @multiplicative
noncomputable instance projection2516L89p8:BsdAux.TypeOf (@complete) := @complete
noncomputable instance projection2516L89p9:BsdAux.TypeOf (@additive) := @additive
noncomputable instance projection2516L89p10:BsdAux.TypeOf (@braided) := @braided
noncomputable instance projection2516L89p11:BsdAux.TypeOf (@lex) := @lex
noncomputable instance projection2516L89p12:BsdAux.TypeOf (@rex) := @rex
variable {c} (T:c.Tensorization)
instance:T.π.Additive:=T.π.additive_of_preserves_binary_products
instance:T.π.Faithful:=T.len_π.faithful
def iso (X:R):T.π.obj (T.E.obj X) ≅ F.obj X:=T.e.app X
lemma iso_naturality (f:X ⟶ Y):
  T.π.map (T.E.map f) ≫ (T.iso Y).hom=(T.iso X).hom ≫ F.map f:=
 T.e.hom.naturality f
lemma iso_naturality_assoc (f:X ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  T.π.map (T.E.map f) ≫ (T.iso Y).hom ≫ BXw=(T.iso X).hom ≫ F.map f ≫ BXw:=by
 apply BX.Follow.two
 apply iso_naturality <;> assumption
lemma len_obj (X:R):len (T.E.obj X)=len (F.obj X):=
 (T.len_π _).symm.trans (len_iso (T.iso X))
def cut (a:Subobject (T.E.obj X)):Subobject (F.obj X):=
 (a.fmap T.π).push (T.iso X).hom
def cuts (X:R):Set (Subobject (F.obj X)):=
 Set.range T.cut
lemma cut_leftCut (Y:R) (a:Subobject (T.E.obj X)):
  T.cut (leftCut T.E Y a)=c.left Y (T.cut a):=
 T.compat_left ..
lemma cut_rightCut (X:R) (b:Subobject (T.E.obj Y)):
  T.cut (rightCut T.E X b)=c.right X (T.cut b):=
 T.compat_right ..
lemma size_cut (a:Subobject (T.E.obj X)):size (T.cut a)=size a:=by
 rw [cut,size_push_of_mono,T.len_π.size_fmap]
@[simp]
lemma cut_top:T.cut (X:=X) ⊤=⊤:=by
 rw [cut,Subobject.fmap_top,Subobject.push_top,Subobject.image_eq_top_iff]
 infer_instance
@[simp]
lemma cut_bot:T.cut (X:=X) ⊥=⊥:=by
 rw [cut,Subobject.fmap_bot,Subobject.push_bot]
lemma cut_inf (a b:Subobject (T.E.obj X)):
  T.cut (a⊓b)=T.cut a⊓T.cut b:=by
 simp only [cut,Subobject.fmap_inf,Subobject.push_inf]
lemma cut_sup (a b:Subobject (T.E.obj X)):
  T.cut (a⊔b)=T.cut a⊔T.cut b:=by
 simp only [cut,Subobject.fmap_sup,Subobject.push_sup]
lemma isometry_cut:Isometry (T.cut (X:=X)):=Isometry.of_dist_eq fun a b => by
 rw [LengthLattice.dist_eq, ← cut_sup, ← cut_inf,size_cut,size_cut,LengthLattice.dist_eq]
lemma cut_injective:Function.Injective (T.cut (X:=X)):=T.isometry_cut.injective
@[simp]
lemma cut_le_cut {a b:Subobject (T.E.obj X)}:T.cut a≤T.cut b ↔ a≤b:=by
 rw [← inf_eq_left, ← cut_inf,T.cut_injective.eq_iff,inf_eq_left]
lemma cut_push (f:X ⟶ Y) (a:Subobject (T.E.obj X)):
  T.cut (a.push (T.E.map f))=(T.cut a).push (F.map f):=by
 rw [cut,Subobject.fmap_push, ← Subobject.push_comp,T.iso_naturality,Subobject.push_comp]
 rfl
variable [HasBinaryBiproducts R]
lemma cut_sumCut (a:Subobject (T.E.obj X)) (b:Subobject (T.E.obj Y)):
  T.cut (sumCut T.E a b)=sumCut F (T.cut a) (T.cut b):=by
 simp only [sumCut,cut_sup,cut_push]
variable [MonoidalPreadditive R] [F.Additive] {D:Decoration R}
def restrict (s:Scheme D F):Scheme D T.E where
 degree {_} x:=
  { toFun:=fun a ↦ s.degree x (T.cut a)
    bot:=by rw [T.cut_bot,Degree.bot]
    top:=by rw [T.cut_top]; exact (s.degree x).top
    bounded:=(s.degree x).bounded.imp (fun _ h a ↦ h (T.cut a))
    supermodular:=fun a b ↦ by
     rw [T.cut_inf,T.cut_sup]
     exact (s.degree x).supermodular ..
    closed:=fun r ↦ ((s.degree x).closed r).preimage T.isometry_cut.continuous }
 sum x y a b:=by
  change s.degree _ (T.cut _)=_
  rw [cut_sumCut,s.sum]
 invariant h a:=by
  change s.degree _ (T.cut _)=_
  rw [cut_push,s.invariant h]
end Tensorization
namespace Tensorization
variable {c} (T:c.Tensorization)
instance:T.π.ReflectsIsomorphisms where
 reflects f _:=
  have:Mono f:=T.π.mono_of_mono_map inferInstance
  have:Epi f:=T.π.epi_of_epi_map inferInstance
  isIso_of_mono_of_epi _
abbrev ratLinear (h : ∀ n:ℕ,n≠0 → IsIso (n•𝟙 (F.obj (𝟙_ R)))):Linear ℚ T.G:=by
 apply SharedCat.ratLinear
 intro n hn Z
 have:=h n hn
 let i:T.π.obj (𝟙_ T.G) ≅ F.obj (𝟙_ R):=
  T.π.mapIso (Functor.Monoidal.εIso T.E) ≪≫ T.iso _
 have:IsIso (T.π.map (n•𝟙 (𝟙_ T.G))):=by
  have eq:T.π.map (n•𝟙 (𝟙_ T.G))=i.hom ≫ (n•𝟙 _) ≫ i.inv:=by
   simp [Functor.map_nsmul]
  rw [eq]
  infer_instance
 have:=isIso_of_reflects_iso (n•𝟙 (𝟙_ T.G)) T.π
 let j:(tensorRight Z).obj (𝟙_ _) ≅ Z:=λ_ Z
 have eq:n•𝟙 Z=j.inv ≫ (tensorRight Z).map (n•𝟙 (𝟙_ _)) ≫ j.hom:=by
  rw [Functor.map_nsmul,(tensorRight Z).map_id]
  simp
 rw [eq]
 infer_instance
instance [Linear ℚ A]:Linear ℚ T.G:=
 T.ratLinear (fun n hn ↦ isIso_nsmul_id n hn _)
end Tensorization
end Cyl
end CurveBSD.BSD.H.Bundles
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Category MonoidalCategory BraidedCategory
namespace BSD.H.Bundles.Cyl.Retains
open SharedCat
variable {R A:Type u}
 [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
 [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
 [SmallCategory A] [Abelian A] [Length A]
 {F:R ⥤ A} [F.Additive]
 {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
 (h:c.Retains K)
 {X Y Z:R}
open CurveBSD.CategoryTheory.Subobject
section
lemma push_retraction
  {R A:Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory A] [Abelian A] [Length A] {F:R ⥤ A} [F.Additive]
  {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
  (h:c.Retains K) {X Y:R}
  {r:X ⟶ Y} {i:Y ⟶ X} (e:i ≫ r=𝟙 _)
  {a} (ha:a∈K X):a.push (F.map r)∈K Y:=by
 rw [← pull_id (a.push (F.map r)), ← F.map_id, ← e,F.map_comp,pull_comp,
  pull_push, ← pull_bot]
 exact h.pull _ (h.sup (h.pull _ (h.bot _)) ha)
lemma push_section
  {R A:Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory A] [Abelian A] [Length A] {F:R ⥤ A} [F.Additive]
  {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
  (h:c.Retains K) {X Y:R}
  {i:X ⟶ Y} {r:Y ⟶ X} (e:i ≫ r=𝟙 _)
  {a} (ha:a∈K X):a.push (F.map i)∈K Y:=by
 let d:=𝟙 _-r ≫ i
 let b:=kernelSubobject (F.map d)
 have s:a.push (F.map i)=a.pull (F.map r)⊓b:=by
  let t:=a.pull (F.map r)⊓b
  have he:i ≫ d=0:=by simp [d, ← assoc,e]
  apply le_antisymm
  · apply le_inf
    · rw [← push_le_iff_le_pull, ← push_comp, ← F.map_comp,e,F.map_id,push_id]
    · rw [show b=(⊥:Subobject _).pull (F.map d) from (pull_bot _).symm,
       ← push_le_iff_le_pull, ← push_comp, ← F.map_comp,he,Functor.map_zero]
      simp
  · refine le_trans ?_ (push_mono (F.map i) (push_le_iff_le_pull.mpr
     (show t≤a.pull (F.map r) from inf_le_left)))
    have:t.arrow=t.arrow ≫ F.map (r ≫ i):=by
     have:=le_kernel_iff.mp (show t≤b from inf_le_right)
     simpa [d,sub_eq_zero] using this
    rw [← push_comp, ← F.map_comp]
    change t ≤ imageSubobject (t.arrow ≫ _)
    exact ((image_arrow t).symm.trans (congrArg (fun f ↦ imageSubobject f) this)).le
 rw [s]
 exact h.inf (h.pull _ ha) (by dsimp [b]; rw [← pull_bot]; exact h.pull _ (h.bot _))
include h
lemma push (f:X ⟶ Y) {a} (ha:a∈K X):a.push (F.map f)∈K Y:=by
 rw [← biprod.inl_desc f (𝟙 _),F.map_comp,push_comp]
 exact h.push_retraction (biprod.inr_desc ..) (h.push_section biprod.inl_fst ha)
lemma right (X) {b} (hb:b∈K Y):c.right X b∈K _:=
 h.push _ (h.left _ hb)
lemma rect {a b} (ha:a∈K X) (hb:b∈K Y):c.rect a b∈K _:=
 h.inf (h.left _ ha) (h.right _ hb)
end
structure Piece (h:c.Retains K) where
 obj:R
 cut:Subobject (F.obj obj)
 mem:cut∈K obj
namespace Piece
variable {h} {S T U:Piece h}
def homGroup (S T:Piece h):AddSubgroup ((S.cut:A) ⟶ (T.cut:A)) :=
 { carrier:={f | ∃ g,f ≫ T.cut.arrow=S.cut.arrow ≫ F.map g}
 , zero_mem':=⟨0,by simp⟩
 , add_mem':=by
    rintro f g ⟨r,u⟩ ⟨s,v⟩
    exact ⟨r+s,by simp [u,v]⟩
 , neg_mem':=by
    rintro f ⟨r,u⟩
    exact ⟨-r,by simp [u]⟩ }
instance:Category (Piece h) where
 Hom S T:=homGroup S T
 id _:=⟨𝟙 _,𝟙 _,by simp⟩
 comp f g:=⟨f.val ≫ g.val,by
  obtain ⟨r,u⟩:=f.property
  obtain ⟨s,v⟩:=g.property
  exact ⟨r ≫ s,by rw [F.map_comp,assoc,v, ← assoc,u,assoc]⟩⟩
 id_comp _:=Subtype.ext (id_comp _)
 comp_id _:=Subtype.ext (comp_id _)
 assoc _ _ _:=Subtype.ext (assoc ..)
instance:AddCommGroup (S ⟶ T):=inferInstanceAs (AddCommGroup (homGroup S T))
instance:Preadditive (Piece h) :=
 { add_comp _ _ _ _ _ _:=Subtype.ext (Preadditive.add_comp ..)
 , comp_add _ _ _ _ _ _:=Subtype.ext (Preadditive.comp_add ..) }
abbrev val (h:c.Retains K):Piece h ⥤ A where
 obj S:=S.cut
 map f:=f.val
 map_id _:=rfl
 map_comp _ _:=rfl
instance:(val h).Additive where
 map_add:=by intros; rfl
instance:(val h).Faithful where
 map_injective:=fun e ↦ Subtype.ext e
def Rep (f:S ⟶ T) (r:S.obj ⟶ T.obj):Prop:=
 (val h).map f ≫ T.cut.arrow=S.cut.arrow ≫ F.map r
lemma exists_rep
  {R A:Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory A] [Abelian A] [Length A] {F:R ⥤ A} [F.Additive]
  {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
  {h:c.Retains K} {S T:Piece h}
  (f:S ⟶ T) : ∃ r,Rep f r:=f.property
namespace Rep
variable {f g:S ⟶ T} {r s:S.obj ⟶ T.obj}
lemma w
  {R A:Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory A] [Abelian A] [Length A] {F:R ⥤ A} [F.Additive]
  {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
  {h:c.Retains K} {S T:Piece h} {f:S ⟶ T} {r:S.obj ⟶ T.obj}
  (p:Rep f r):
  (val h).map f ≫ T.cut.arrow=S.cut.arrow ≫ F.map r:=p
lemma w_assoc {R A:Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R] [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R] [SmallCategory A] [Abelian A] [Length A] {F:R ⥤ A} [F.Additive] {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))} {h:c.Retains K} {S T:Piece h} {f:S ⟶ T} {r:S.obj ⟶ T.obj} (p:Rep f r)
  {BXZ} (BXw:_ ⟶ BXZ):
  (val h).map f ≫ T.cut.arrow ≫ BXw=S.cut.arrow ≫ F.map r ≫ BXw:=by
 apply BX.Follow.two
 apply w <;> assumption
lemma eq (p:Rep f r) (q:Rep g s) (e:r=s):f=g:=
 (val h).map_injective (by rw [← cancel_mono T.cut.arrow,p.w,q.w,e])
lemma id
  {R A:Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory A] [Abelian A] [Length A] {F:R ⥤ A} [F.Additive]
  {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
  {h:c.Retains K}
  (S:Piece h):Rep (𝟙 S) (𝟙 _):=by rw [Rep,(val h).map_id,F.map_id,Category.id_comp,Category.comp_id]
lemma zero
  {R A:Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory A] [Abelian A] [Length A] {F:R ⥤ A} [F.Additive]
  {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
  {h:c.Retains K}
  (S T:Piece h):Rep (0:S ⟶ T) 0:=by simp [Rep]
lemma add (p:Rep f r) (q:Rep g s):Rep (f+g) (r+s):=by rw [Rep,(val h).map_add,F.map_add,Preadditive.add_comp,Preadditive.comp_add,p.w,q.w]
lemma sub (p:Rep f r) (q:Rep g s):Rep (f-g) (r-s):=by rw [Rep,(val h).map_sub,F.map_sub,Preadditive.sub_comp,Preadditive.comp_sub,p.w,q.w]
lemma comp (p:Rep f r) {g:T ⟶ U} {s} (q:Rep g s):Rep (f ≫ g) (r ≫ s):=by
 rw [Rep,Functor.map_comp_assoc,q.w,p.w_assoc,F.map_comp]
lemma mapsTo (p:Rep f r):MapsTo (F.map r) S.cut T.cut:=
 mapsTo_iff_zero.mpr (by rw [← assoc, ← p.w]; simp)
lemma zero_iff (p:Rep f r):f=0 ↔ MapsTo (F.map r) S.cut ⊥:=by
 rw [mapsTo_iff_le_pull,pull_bot,le_kernel_iff, ← p.w,
  ← (val h).map_injective.eq_iff, ← cancel_mono T.cut.arrow]
 simp
lemma eq_iff (p:Rep f r) (q:Rep g s):f=g ↔ MapsTo (F.map (r-s)) S.cut ⊥:=
 sub_eq_zero.symm.trans (p.sub q).zero_iff
end Rep
def restrict (r:S.obj ⟶ T.obj) (m:MapsTo (F.map r) S.cut T.cut):S ⟶ T:=
 ⟨m.restrict,_,m.restrict_arrow⟩
lemma restrict_rep
  {R A:Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory A] [Abelian A] [Length A] {F:R ⥤ A} [F.Additive]
  {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
  {h:c.Retains K} {S T:Piece h}
  (r:S.obj ⟶ T.obj) (m):
  Rep (restrict r m:S ⟶ T) r:=m.restrict_arrow
def iso (i:S.obj ≅ T.obj)
  (e:S.cut.push (F.map i.hom)=T.cut):S ≅ T where
 hom:=restrict i.hom e.le
 inv:=restrict i.inv (by
  rw [MapsTo, ← e, ← push_comp, ← F.map_comp,i.hom_inv_id,F.map_id,push_id])
 hom_inv_id:=((restrict_rep ..).comp (restrict_rep ..)).eq (.id _) i.hom_inv_id
 inv_hom_id:=((restrict_rep ..).comp (restrict_rep ..)).eq (.id _) i.inv_hom_id
abbrev whole (h:c.Retains K):R ⥤ Piece h where
 obj X:=⟨X,⊤,h.top X⟩
 map f:=restrict f (.top ..)
 map_id _:=(restrict_rep ..).eq (.id _) rfl
 map_comp _ _:=(restrict_rep ..).eq ((restrict_rep ..).comp (restrict_rep ..)) rfl
lemma whole_rep (h:c.Retains K) (r:X ⟶ Y):Rep ((whole h).map r) r:=
 restrict_rep ..
instance:(whole h).Additive where
 map_add:=by intros; exact (whole_rep ..).eq ((whole_rep ..).add (whole_rep ..)) rfl
def ι (S:Piece h):S ⟶ (whole h).obj S.obj:=restrict (𝟙 _) (.top ..)
lemma ι_rep (S:Piece h):Rep S.ι (𝟙 _):=restrict_rep ..
instance (S:Piece h):Mono S.ι:=
 (val h).mono_of_mono_map (mono_of_mono_fac S.ι_rep.w)
abbrev ofCut (h:c.Retains K) {a:Subobject (F.obj X)} (ha:a∈K X):Piece h:=
 ⟨X,a,ha⟩
def incl {a:Subobject (F.obj S.obj)} (ha:a∈K _) (le:a≤S.cut):
  ofCut h ha ⟶ S:=
 restrict (𝟙 _) (by rw [F.map_id]; exact .of_le le)
lemma incl_rep {a} (ha) (le:a≤S.cut):
  Rep (incl ha le) (𝟙 _):=restrict_rep ..
instance:HasZeroObject (Piece h):=
 ⟨ofCut h (h.bot (𝟙_ R)),(IsZero.iff_id_eq_zero _).mpr
  ((Rep.id _).zero_iff.mpr (.bot ..))⟩
instance:HasBinaryBiproducts (Piece h):=by
 constructor
 intro S T
 let s:=BinSum.std S.obj T.obj
 refine BinSum.hasBinaryBiproduct {
  pt:=ofCut h (h.sup (h.push s.inl S.mem) (h.push s.inr T.mem))
  fst:=restrict s.fst ?_
  snd:=restrict s.snd ?_
  inl:=restrict s.inl le_sup_left
  inr:=restrict s.inr le_sup_right
  inl_fst:=((restrict_rep ..).comp (restrict_rep ..)).eq (.id _) s.inl_fst
  inl_snd:=((restrict_rep ..).comp (restrict_rep ..)).eq (.zero ..) s.inl_snd
  inr_fst:=((restrict_rep ..).comp (restrict_rep ..)).eq (.zero ..) s.inr_fst
  inr_snd:=((restrict_rep ..).comp (restrict_rep ..)).eq (.id _) s.inr_snd
  total:=(((restrict_rep ..).comp (restrict_rep ..)).add
   ((restrict_rep ..).comp (restrict_rep ..))).eq (.id _) s.total
 }
 all_goals
  rw [MapsTo.sup_left_iff, ← MapsTo.comp_push, ← MapsTo.comp_push]
  simp only [← F.map_comp]
  simp [MapsTo]
variable {f:S ⟶ T} {r:S.obj ⟶ T.obj}
lemma Rep.image (p:Rep f r):
  (imageSubobject ((val h).map f)).push T.cut.arrow=S.cut.push (F.map r):=by
 rw [← image_comp,p.w]
 rfl
lemma Rep.kernel (p:Rep f r):
  (kernelSubobject ((val h).map f)).push S.cut.arrow =
   S.cut⊓kernelSubobject (F.map r):=by
 have e:=congrArg (fun x ↦ kernelSubobject x) p.w
 rw [kernel_comp,kernel_comp,kernel_eq_bot_iff.mpr (show Mono T.cut.arrow from inferInstance),
  pull_bot] at e
 rw [e,push_pull,image_arrow]
instance val_mono_incl {a} (ha) (le:a≤S.cut):
  Mono ((val h).map (incl ha le)):=
 mono_of_mono_fac (incl_rep ha le).w
instance {a} (ha) (le:a≤S.cut):Mono (incl ha le):=
 (val h).mono_of_mono_map inferInstance
lemma kerCut
  {R A:Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory A] [Abelian A] [Length A] {F:R ⥤ A} [F.Additive]
  {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
  {h:c.Retains K}
  (S:Piece h) {Y} (r:S.obj ⟶ Y):
  S.cut⊓kernelSubobject (F.map r)∈K _:=
 h.inf S.mem (by rw [← pull_bot]; exact h.pull _ (h.bot _))
abbrev kerIncl (S:Piece h) {Y} (r:S.obj ⟶ Y):ofCut h (S.kerCut r) ⟶ S:=
 incl _ inf_le_left
lemma Rep.kerIncl_zero (p:Rep f r):S.kerIncl r ≫ f=0:=by
 rw [((incl_rep ..).comp p).zero_iff,id_comp,mapsTo_iff_le_pull,pull_bot]
 exact inf_le_right
def Rep.isKernel (p:Rep f r):IsLimit (KernelFork.ofι _ p.kerIncl_zero):=
 KernelFork.IsLimit.ofι' _ _ fun g hg ↦ Nonempty.some (by
  obtain ⟨s,q⟩:=exists_rep g
  have:=(q.comp p).zero_iff.mp hg
  rw [F.map_comp,MapsTo.comp_pull,pull_bot] at this
  exact ⟨restrict s (MapsTo.inf_right_iff.mpr ⟨q.mapsTo,this⟩),
   ((restrict_rep ..).comp (incl_rep ..)).eq q (comp_id _)⟩)
instance:HasKernels (Piece h) where
 has_limit f:=by obtain ⟨r,p⟩:=exists_rep f; exact ⟨_,p.isKernel⟩
instance:HasFiniteLimits (Piece h):=
 have:HasFiniteProducts (Piece h):=hasFiniteProducts_of_has_binary_and_terminal
 have:HasEqualizers (Piece h):=Preadditive.hasEqualizers_of_hasKernels
 hasFiniteLimits_of_hasEqualizers_and_finite_products
instance:PreservesFiniteLimits (val h):=by
 have : ∀ {S T:Piece h} (f:S ⟶ T),PreservesLimit (parallelPair f 0) (val h):=by
  intro S T f
  obtain ⟨r,p⟩:=exists_rep f
  refine preservesLimit_of_preserves_limit_cone p.isKernel
   ((isLimitMapConeForkEquiv' (val h) _).symm ?_)
  let s:=(ShortComplex.mk _ _ p.kerIncl_zero).map (val h)
  have:Mono s.f:=inferInstanceAs (Mono ((val h).map (S.kerIncl r)))
  refine (s.exact_iff_image_eq_kernel.mpr (push_injective S.cut.arrow ?_)).fIsKernel
  change (imageSubobject ((val h).map (S.kerIncl r))).push _ =
   (kernelSubobject ((val h).map f)).push _
  rw [(incl_rep ..).image,p.kernel,F.map_id,push_id]
 exact Functor.preservesFiniteLimits_of_preservesKernels _
end Piece
end BSD.H.Bundles.Cyl.Retains
end CurveBSD
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Category MonoidalCategory BraidedCategory
namespace BSD.H.Bundles.Cyl.Retains
open SharedCat
variable {R A:Type u}
 [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
 [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
 [SmallCategory A] [Abelian A] [Length A]
 {F:R ⥤ A} [F.Additive]
 {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
 (h:c.Retains K)
 {X Y Z:R}
namespace Piece
open Subobject
variable {h} {S S' T T' U U':Piece h}
abbrev tensor (S T:Piece h):Piece h:=ofCut h (h.rect S.mem T.mem)
lemma Rep.of_diff {f:S ⟶ T} {r} (p:Rep f r) (s)
  (e:MapsTo (F.map (r-s)) S.cut ⊥):Rep f s:=by
 rw [mapsTo_iff_le_pull,pull_bot,le_kernel_iff,F.map_sub,Preadditive.comp_sub,
  sub_eq_zero] at e
 exact p.w.trans e
lemma maps_wl (T:Piece h) {Y} {r:S.obj ⟶ Y} {a} (m:MapsTo (F.map r) S.cut a):
  MapsTo (F.map (T.obj ◁ r)) (tensor T S).cut (c.rect T.cut a):=by
 rw [← id_tensorHom]
 exact c.rect_maps (by rw [F.map_id]; exact .id _) m
lemma wl (T:Piece h) (f:S ⟶ S'):
  ∃ g:tensor T S ⟶ tensor T S', ∀ r,Rep f r → Rep g (T.obj ◁ r):=by
 obtain ⟨r,p⟩:=exists_rep f
 refine ⟨restrict _ (maps_wl T p.mapsTo),fun s q ↦ (restrict_rep ..).of_diff _ ?_⟩
 have:=maps_wl T ((p.eq_iff q).mp rfl)
 rw [show T.obj ◁ (r-s)=_ from (tensorLeft T.obj).map_sub,c.rect_bot] at this
 exact this
lemma maps_wr (T:Piece h) {Y} {r:S.obj ⟶ Y} {a} (m:MapsTo (F.map r) S.cut a):
  MapsTo (F.map (r ▷ T.obj)) (tensor S T).cut (c.rect a T.cut):=by
 rw [← tensorHom_id]
 exact c.rect_maps m (by rw [F.map_id]; exact .id _)
lemma wr (T:Piece h) (f:S ⟶ S'):
  ∃ g:tensor S T ⟶ tensor S' T, ∀ r,Rep f r → Rep g (r ▷ T.obj):=by
 obtain ⟨r,p⟩:=exists_rep f
 refine ⟨restrict _ (maps_wr T p.mapsTo),fun s q ↦ (restrict_rep ..).of_diff _ ?_⟩
 have:=maps_wr T ((p.eq_iff q).mp rfl)
 rw [show (r-s) ▷ T.obj=_ from (tensorRight T.obj).map_sub,c.bot_rect] at this
 exact this
instance:MonoidalCategoryStruct (Piece h) where
 tensorObj:=tensor
 whiskerLeft S _ _ f:=(wl S f).choose
 whiskerRight f S:=(wr S f).choose
 tensorUnit:=(whole h).obj (𝟙_ R)
 associator S T U:=iso (α_ _ _ _) (c.rect_assoc ..)
 leftUnitor S:=iso (λ_ _) (by
  change (c.rect ⊤ S.cut).push _=_
  rw [c.top_rect]; exact c.right_unit _)
 rightUnitor S:=iso (ρ_ _) (by
  change (c.rect S.cut ⊤).push _=_
  rw [c.rect_top]; exact c.left_unit _)
lemma Rep.left {f:S ⟶ S'} {r} (p:Rep f r) (T):
  Rep (T ◁ f) (T.obj ◁ r):=(wl _ _).choose_spec _ p
lemma Rep.right {f:S ⟶ S'} {r} (p:Rep f r) (T):
  Rep (f ▷ T) (r ▷ T.obj):=(wr _ _).choose_spec _ p
lemma Rep.tensor {f:S ⟶ S'} {g:T ⟶ T'} {r s}
  (p:Rep f r) (q:Rep g s):Rep (f ⊗ₘ g) (r ⊗ₘ s):=by
 rw [tensorHom_def]
 exact (p.right T).comp (q.left S')
lemma assoc_rep (S T U:Piece h):
  Rep (α_ S T U).hom (α_ _ _ _).hom:=restrict_rep ..
lemma assocInv_rep (S T U:Piece h):
  Rep (α_ S T U).inv (α_ _ _ _).inv:=restrict_rep ..
lemma left_rep (S:Piece h):
  Rep (λ_ S).hom (λ_ _).hom:=restrict_rep ..
lemma right_rep (S:Piece h):
  Rep (ρ_ S).hom (ρ_ _).hom:=restrict_rep ..
instance:MonoidalCategory (Piece h) where
 tensorHom_def _ _:=rfl
 id_tensorHom_id S T:=
  ((Rep.id S).tensor (.id T)).eq (.id _) (id_tensorHom_id ..)
 tensorHom_comp_tensorHom f g f' g':=by
  obtain ⟨r,p⟩:=exists_rep f
  obtain ⟨s,q⟩:=exists_rep g
  obtain ⟨r',p'⟩:=exists_rep f'
  obtain ⟨s',q'⟩:=exists_rep g'
  exact ((p.tensor q).comp (p'.tensor q')).eq ((p.comp p').tensor (q.comp q'))
   (tensorHom_comp_tensorHom ..)
 whiskerLeft_id _ _:=((Rep.id _).left _).eq (.id _) (whiskerLeft_id ..)
 id_whiskerRight _ _:=((Rep.id _).right _).eq (.id _) (id_whiskerRight ..)
 associator_naturality f g k:=by
  obtain ⟨r,p⟩:=exists_rep f
  obtain ⟨s,q⟩:=exists_rep g
  obtain ⟨t,v⟩:=exists_rep k
  exact (((p.tensor q).tensor v).comp (assoc_rep ..)).eq
   ((assoc_rep ..).comp (p.tensor (q.tensor v))) (associator_naturality ..)
 leftUnitor_naturality f:=by
  obtain ⟨r,p⟩:=exists_rep f
  exact ((p.left _).comp (left_rep _)).eq ((left_rep _).comp p) (leftUnitor_naturality ..)
 rightUnitor_naturality f:=by
  obtain ⟨r,p⟩:=exists_rep f
  exact ((p.right _).comp (right_rep _)).eq ((right_rep _).comp p) (rightUnitor_naturality ..)
 pentagon _ _ _ _:=
  (((assoc_rep ..).right _).comp ((assoc_rep ..).comp ((assoc_rep ..).left _))).eq
   ((assoc_rep ..).comp (assoc_rep ..)) (pentagon ..)
 triangle _ _:=
  ((assoc_rep ..).comp ((left_rep _).left _)).eq ((right_rep _).right _) (triangle ..)
def braid (S T:Piece h):S ⊗ T ≅ T ⊗ S:=
 iso (β_ _ _) (c.rect_braid ..)
lemma braid_rep (S T:Piece h):
  Rep (braid S T).hom (β_ _ _).hom:=restrict_rep ..
instance:SymmetricCategory (Piece h) where
 braiding:=braid
 braiding_naturality_right _ _ _ f:=by
  obtain ⟨r,p⟩:=exists_rep f
  exact ((p.left _).comp (braid_rep ..)).eq
   ((braid_rep ..).comp (p.right _)) (braiding_naturality_right ..)
 braiding_naturality_left f _:=by
  obtain ⟨r,p⟩:=exists_rep f
  exact ((p.right _).comp (braid_rep ..)).eq
   ((braid_rep ..).comp (p.left _)) (braiding_naturality_left ..)
 hexagon_forward _ _ _:=
  ((assoc_rep ..).comp ((braid_rep ..).comp (assoc_rep ..))).eq
   (((braid_rep ..).right _).comp ((assoc_rep ..).comp ((braid_rep ..).left _)))
   (hexagon_forward ..)
 hexagon_reverse _ _ _:=
  ((assocInv_rep ..).comp ((braid_rep ..).comp (assocInv_rep ..))).eq
   (((braid_rep ..).left _).comp ((assocInv_rep ..).comp ((braid_rep ..).right _)))
   (hexagon_reverse ..)
 symmetry _ _:=
  ((braid_rep ..).comp (braid_rep ..)).eq (.id _) (SymmetricCategory.symmetry ..)
open MonoidalPreadditive in
instance:MonoidalPreadditive (Piece h) :=
 { whiskerLeft_zero:=((Rep.zero ..).left _).eq (.zero ..) whiskerLeft_zero
 , zero_whiskerRight:=((Rep.zero ..).right _).eq (.zero ..) zero_whiskerRight
 , whiskerLeft_add f g:=by
    obtain ⟨r,p⟩:=exists_rep f
    obtain ⟨s,q⟩:=exists_rep g
    exact ((p.add q).left _).eq ((p.left _).add (q.left _)) (whiskerLeft_add ..)
 , add_whiskerRight f g:=by
    obtain ⟨r,p⟩:=exists_rep f
    obtain ⟨s,q⟩:=exists_rep g
    exact ((p.add q).right _).eq ((p.right _).add (q.right _)) (add_whiskerRight ..) }
variable (h)
def μIso (X Y:R):
  (whole h).obj X ⊗ (whole h).obj Y ≅ (whole h).obj (X ⊗ Y):=
 iso (.refl _) (by
  change (c.rect ⊤ ⊤).push (F.map (𝟙 (X ⊗ Y)))=⊤
  simp)
lemma μIso_rep (X Y:R):Rep (μIso h X Y).hom (𝟙 (X ⊗ Y)):=
 restrict_rep ..
variable {h}
@[local simp] lemma whole_obj (h:c.Retains K) (X:R):((whole h).obj X).obj=X:=rfl
@[local simp] lemma tensor_obj (S T:Piece h):(S ⊗ T).obj=S.obj ⊗ T.obj:=rfl
@[local simp] lemma unit_obj (h:c.Retains K):(𝟙_ (Piece h)).obj=𝟙_ R:=rfl
variable (h)
instance:(whole h).Monoidal:=Functor.CoreMonoidal.toMonoidal {
 εIso := .refl _
 μIso:=μIso h
 μIso_hom_natural_left f _:=
  (((whole_rep h f).right _).comp (μIso_rep ..)).eq
   ((μIso_rep ..).comp (whole_rep ..)) (by simp)
 μIso_hom_natural_right _ f:=
  (((whole_rep h f).left _).comp (μIso_rep ..)).eq
   ((μIso_rep ..).comp (whole_rep ..)) (by simp)
 associativity _ _ _:=
  (((μIso_rep ..).right _).comp ((μIso_rep ..).comp (whole_rep ..))).eq
   ((assoc_rep ..).comp (((μIso_rep ..).left _).comp (μIso_rep ..))) (by simp)
 left_unitality _:=
  (left_rep _).eq (((Rep.id _).right _).comp ((μIso_rep ..).comp (whole_rep ..))) (by simp)
 right_unitality _:=
  (right_rep _).eq (((Rep.id _).left _).comp ((μIso_rep ..).comp (whole_rep ..))) (by simp)
}
instance:(whole h).Braided:=
 .mk fun _ _ ↦
  ((μIso_rep ..).comp (whole_rep ..)).eq
   ((braid_rep ..).comp (μIso_rep ..)) (by simp)
open Functor.LaxMonoidal
variable {h}
lemma len_tensor (S T:Piece h):
  len ((val h).obj (S ⊗ T))=len ((val h).obj S)*len ((val h).obj T):=
 h.size_rect S.mem T.mem
lemma kernel_tensor (f:S ⟶ T) (U:Piece h):
  size (kernelSubobject ((val h).map (f ▷ U))) =
   size (kernelSubobject ((val h).map f))*len ((val h).obj U):=by
 obtain ⟨r,p⟩:=exists_rep f
 rw [← size_push_of_mono (S ⊗ U).cut.arrow,(p.right U).kernel,
  ← size_push_of_mono S.cut.arrow,p.kernel]
 rw [← c.left_kernel]
 change size (c.rect S.cut U.cut⊓c.left _ (kernelSubobject (F.map r)))=_
 rw [← c.rect_top,c.rect_inf_rect,inf_top_eq]
 exact h.size_rect (S.kerCut r) U.mem
lemma rk_tensor (f:S ⟶ T) (U:Piece h):
  rk ((val h).map (f ▷ U))=rk ((val h).map f)*len ((val h).obj U):=by
 refine add_left_cancel (a:=size (kernelSubobject ((val h).map (f ▷ U)))) ?_
 rw [size_kernel_add_rk,kernel_tensor, ← add_mul,size_kernel_add_rk,len_tensor]
lemma tensor_short (U:Piece h) (s:ShortComplex (Piece h))
  (hs:(s.map (val h)).ShortExact):
  ((s.map (tensorRight U)).map (val h)).ShortExact where
 exact:=by
  have e:rk ((val h).map s.f)+rk ((val h).map s.g)=len ((val h).obj s.X₂):=
   exact_iff_rk_add_rk.mp hs.exact
  apply exact_iff_rk_add_rk.mpr
  change rk ((val h).map (s.f ▷ U))+rk ((val h).map (s.g ▷ U)) =
   len ((val h).obj (_ ⊗ _))
  rw [rk_tensor,rk_tensor, ← add_mul,e,len_tensor]
 mono_f:=by
  change Mono ((val h).map (s.f ▷ U))
  rw [← rk_eq_len_source_iff,rk_tensor,len_tensor,
   (rk_eq_len_source_iff ((val h).map s.f)).mpr hs.mono_f]
 epi_g:=by
  change Epi ((val h).map (s.g ▷ U))
  rw [← rk_eq_len_target_iff,rk_tensor,len_tensor,
   (rk_eq_len_target_iff ((val h).map s.g)).mpr hs.epi_g]
end Piece
end BSD.H.Bundles.Cyl.Retains
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD.H.Bundles.Joint
open H2 Classical
variable {C I:Type} [SmallCategory C] [Preadditive C]
structure Hue (C I:Type) [SmallCategory C] [Preadditive C] where
 atObj:C → I
 nz (A:C):𝟙 A≠0
 same {A B:C} {f:A ⟶ B}:f≠0 → atObj A=atObj B
 frame {A B:C}:atObj A=atObj B → ∃ T,Nonempty (SumFrame A B T)
variable (d:Hue C I)
structure Column where
 row:I → Slot C
 grade (i) (a):d.atObj ((row i).obj a)=i
 finite:Set.Finite {i | (row i).has}
 touched : ∃ i,(row i).has
section
variable {d}
lemma Column.ext {a₁ a₂:Column d}
  (h1:a₁.row=a₂.row):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Column.mk.injEq]
 exact h1
end
namespace Column
variable {d} {X Y Z:Column d} {A B:C}
instance:SmallCategory (Column d) where
 Hom X Y := ∀ i,X.row i ⟶ Y.row i
 id _ _:=𝟙 _
 comp f g i:=f i ≫ g i
 id_comp _:=funext fun _ => Category.id_comp _
 comp_id _:=funext fun _ => Category.comp_id _
 assoc _ _ _:=funext fun _ => Category.assoc ..
instance:Preadditive (Column d) :=
 { homGroup _ _:=Pi.addCommGroup
 , add_comp _ _ _ f g h:=funext fun i => Preadditive.add_comp _ _ _ (f i) (g i) (h i)
 , comp_add _ _ _ f g h:=funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (h i) }
lemma hom_ext {f g:X ⟶ Y} (h : ∀ i,f i=g i):f=g:=funext h
lemma comp_apply (f:X ⟶ Y) (g:Y ⟶ Z) (i):(f ≫ g) i=f i ≫ g i:=rfl
def eval (d:Hue C I) (i:I):Column d ⥤ Slot C where
 obj X:=X.row i
 map f:=f i
instance (i):(eval d i).Additive where map_add:=by intros; rfl
def frame (s : ∀ i,SumFrame (X.row i) (Y.row i) (Z.row i)):
  SumFrame X Y Z where
 fst i:=(s i).fst
 snd i:=(s i).snd
 inl i:=(s i).inl
 inr i:=(s i).inr
 inl_fst:=hom_ext fun i => (s i).inl_fst
 inl_snd:=hom_ext fun i => (s i).inl_snd
 inr_fst:=hom_ext fun i => (s i).inr_fst
 inr_snd:=hom_ext fun i => (s i).inr_snd
 total:=hom_ext fun i => (s i).total
variable (d)
def single (A:C):Column d where
 row i:=⟨d.atObj A=i,fun _ => A⟩
 grade _ a:=a.down
 finite:=(Set.finite_singleton _).subset fun _ h => Set.mem_singleton_iff.mpr (Eq.symm h)
 touched:=⟨_,rfl⟩
lemma has_s (i):((single d A).row i).has ↔ d.atObj A=i:=Iff.rfl
def j:C ⥤ Column d where
 obj:=single d
 map f _ _ _:=f
 map_id _:=rfl
 map_comp {A B T} f g:=by
  apply Column.hom_ext; intro i; apply Slot.hom_ext; intro a c
  erw [comp_apply,Slot.comp_def]
  split
  · rfl
  · next h =>
     have hz:f=0:=not_not.mp fun hn => h ((d.same hn).symm.trans a.down)
     rw [hz,zero_comp]
     rfl
instance:(j d).Additive where map_add:=by intros; rfl
instance:(j d).Faithful where
 map_injective {A B} f g h:=by
  by_cases e:d.atObj A=d.atObj B
  · exact congrArg (fun k:(j d).obj A ⟶ (j d).obj B => k _ ⟨rfl⟩ ⟨e.symm⟩) h
  · have u (k:A ⟶ B):k=0:=not_not.mp (mt d.same e)
    rw [u f,u g]
instance:(j d).Full where
 map_surjective {A B} f:=by
  by_cases e:d.atObj B=d.atObj A
  · refine ⟨f _ ⟨rfl⟩ ⟨e⟩, ?_⟩
    apply Column.hom_ext; intro i; apply Slot.hom_ext; intro a b
    cases (show d.atObj A=i from a.down)
    cases a; cases b
    rfl
  · exact ⟨0,hom_ext fun i => Slot.hom_ext fun a b =>
     (e (Eq.trans b.down (Eq.symm a.down))).elim⟩
private lemma piece (i:I) (x y:Slot C)
  (hx : ∀ a,d.atObj (x.obj a)=i)
  (hy : ∀ a,d.atObj (y.obj a)=i):
  ∃ z:Slot C,(∀ a,d.atObj (z.obj a)=i) ∧
   (z.has ↔ x.has∨y.has)∧Nonempty (SumFrame x y z):=by
 cases x using Slot.cases with
 | zero => exact ⟨y,hy,by simp,⟨(SumFrame.zeroRight y (Slot.empty Slot.not_zero)).swap⟩⟩
 | put A =>
   cases y using Slot.cases with
   | zero => exact ⟨_,hx,by simp,⟨SumFrame.zeroRight _ (Slot.empty Slot.not_zero)⟩⟩
   | put B =>
     specialize hx ⟨trivial⟩
     obtain ⟨T,⟨s⟩⟩:=d.frame (hx.trans (hy ⟨trivial⟩).symm)
     have nz:s.fst≠0:=fun e => d.nz _ (by rw [← s.inl_fst,e,comp_zero])
     exact ⟨.put T,fun _ => (d.same nz).trans hx,by simp,⟨s.image (Slot.incl C)⟩⟩
instance:HasBinaryBiproducts (Column d):=by
 constructor
 intro X Y
 choose z g h s using fun i => piece d i _ _ (X.grade i) (Y.grade i)
 obtain ⟨i,a⟩:=X.touched
 let Z:Column d:=⟨z,g,(X.finite.union Y.finite).subset (fun k => (h k).mp),
  i,(h i).mpr (.inl a)⟩
 exact (frame (Z:=Z) (fun k => (s k).some)).bin.hasBinaryBiproduct
variable {d}
def support (X:Column d):Finset I:=X.finite.toFinset
@[simp] lemma mem_supp (i):i∈X.support ↔ (X.row i).has:=
 X.finite.mem_toFinset
def Apart (X Y:Column d):Prop:=
 ∀ i, ¬ (X.row i).has ∨ ¬ (Y.row i).has
lemma induction (p:Column d → Prop)
  (start : ∀ A,p ((j d).obj A))
  (split : ∀ {X Y Z} (_s:SumFrame X Y Z),Apart X Y → p X → p Y → p Z)
  (X:Column d):p X:=by
 induction X using (measure (fun X:Column d => X.support.card)).wf.induction with
 | h X ih =>
   obtain ⟨i,a⟩:=X.touched
   let A:=(X.row i).obj ⟨a⟩
   have dA:d.atObj A=i:=X.grade ..
   let Y:=(j d).obj A
   have yi:(Y.row i)=X.row i:=
    Slot.ext (iff_of_true dA a) (by rintro ⟨_⟩ ⟨_⟩; rfl)
   have yk {k} (e:k≠i) : ¬ (Y.row k).has:=
    fun t => e ((Eq.symm t).trans dA)
   by_cases h : ∃ k,k≠i∧(X.row k).has
   swap
   · have E:Y=X:=by
      apply Column.ext; funext k
      by_cases e:k=i
      · rw [e,yi]
      · exact Slot.ext (iff_of_false (yk e) (fun u => h ⟨_,e,u⟩))
         (fun b => (yk e b.down).elim)
     rw [← E]; exact start A
   obtain ⟨k,e,u⟩:=h
   let z (j:I):=if j=i then 0 else X.row j
   have sub {j}:(z j).has → (X.row j).has:=by unfold z; split; simp; exact id
   let Z:Column d:=
    ⟨z,by
     intro j; unfold z; by_cases h:j=i
     · rw [ite_eq_left h]; exact fun b => (Slot.not_zero b.down).elim
     · rw [ite_eq_right h]; exact X.grade j,
     X.finite.subset (fun _ => sub),k,by simpa [z,e]⟩
   have zi:Z.row i=0:=ite_eq_left rfl
   have ni : ¬ (Z.row i).has:=by rw [zi]; simp
   have ss:Z.support ⊂ X.support:=
    ⟨fun j v => (mem_supp _).mpr (sub ((mem_supp _).mp v)),
     fun h => ni ((mem_supp _).mp (h ((mem_supp _).mpr a)))⟩
   refine split (X:=Y) (Y:=Z) (frame ?_) ?_ (start _) (ih Z (Finset.card_lt_card ss))
   · intro j
     by_cases ji:j=i
     · rw [ji,yi]; exact .zeroRight _ (Slot.empty ni)
     · have:Z.row j=X.row j:=ite_eq_right ji
       rw [this]
       exact (SumFrame.zeroRight _ (Slot.empty (yk ji))).swap
   · intro j; by_cases ji:j=i
     · rw [ji]; exact .inr ni
     · exact .inl (yk ji)
variable (d)
lemma generates:SharedCat.AdditiveClosure.Generates (j d):=
 fun p start step => induction p (fun _ => start (.refl _)) (fun s _ => step s)
section
variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
open SharedCat.AdditiveClosure SymmetricCategory
noncomputable def tensorExtension:SharedCat.AdditiveClosure.Extension (j d):=(generates d).extend.some
instance:MonoidalCategory (Column d):=(tensorExtension d).mon
instance:MonoidalPreadditive (Column d):=(tensorExtension d).preadd
instance:SymmetricCategory (Column d) where
 toBraidedCategory:=(tensorExtension d).braid
 symmetry:=(tensorExtension d).symmetry symmetry
instance:(j d).Braided:=(tensorExtension d).braided
end
abbrev points (V:C → Type) (X:Column d) := ∀ i,Slot.data V (X.row i)
variable {V W:C → Type} [∀ A,PartialOrder (V A)] [∀ A,PartialOrder (W A)]
 (P:Pred V)
def pred:Pred (points d V) where
 carry x f y := ∀ i,(Slot.pred P).carry (x i) (f i) (y i)
 carry_id:=forall_congr' fun _ => (Slot.pred P).carry_id
 comp h k i:=(Slot.pred P).comp (h i) (k i)
 zero _ _ _:=(Slot.pred P).zero _ _
 add h k i:=(Slot.pred P).add (h i) (k i)
 neg h i:=(Slot.pred P).neg (h i)
def promotion:Pred.Extends P (pred d P) (j d) where
 app {A}:=
  { toFun x _ _:=x
    invFun y:=y _ ⟨rfl⟩
    left_inv _:=rfl
    right_inv y:=funext (fun i => funext (by
     rintro ⟨(a:d.atObj A=i)⟩; subst i; rfl))
    map_rel_iff':=⟨fun h => h _ ⟨rfl⟩,fun h _ _ => h⟩ }
 carry {A B} x f y:=by
  refine ⟨fun h => ?_,fun h _ _ _ => h⟩
  by_cases e:f=0
  · rw [e]; exact P.zero ..
  · exact h _ ⟨d.same e⟩ ⟨rfl⟩
variable {d}
lemma trans_iff {x y} {e:X ≅ Y}:
  (pred d P).Trans x e y ↔ ∀ i,
   (Slot.pred P).Trans (x i) ((eval d i).mapIso e) (y i):=
 ⟨fun h i => ⟨h.hom i,h.inv i⟩,fun h => ⟨fun i => (h i).hom,fun i => (h i).inv⟩⟩
lemma split_iff {x y z} {s:SumFrame X Y Z}:
  (pred d P).Split s x y z ↔ ∀ i,
   (Slot.pred P).Split (s.image (eval d i)) (x i) (y i) (z i):=
 ⟨fun h i => ⟨h.fst i,h.snd i,h.inl i,h.inr i⟩,
  fun h => ⟨fun i => (h i).fst,fun i => (h i).snd,fun i => (h i).inl,fun i => (h i).inr⟩⟩
lemma Apart.clear (h:Apart X Y) (p:P.Flexible) (s:SumFrame X Y Z):
  (pred d P).Clear s:=by
 intro z
 choose x y k using fun i => Slot.clear P d.nz p (s.image (eval d i)) (h i) (z i)
 exact ⟨x,y,(split_iff P).mpr k⟩
variable (d)
lemma flexible (p:P.Flexible):(pred d P).Flexible where
 trans e x:=by
  choose y h using fun i => (Slot.flexible P d.nz p).trans ((eval d i).mapIso e) (x i)
  exact ⟨y,(trans_iff P).mpr h⟩
 split s x y:=by
  choose z h using fun i => (Slot.flexible P d.nz p).split (s.image (eval d i)) (x i) (y i)
  exact ⟨z,(split_iff P).mpr h⟩
lemma promotion_generates (p:P.Flexible):(promotion d P).Generates:=by
 intro r start step
 refine induction _ ?_ ?_
 · intro A y
   obtain ⟨x,rfl⟩:=(promotion d P).app.surjective y
   exact start x
 · intro X Y Z s h a b z
   obtain ⟨x,y,hz⟩:=h.clear P p s z
   exact step s hz (a x) (b y)
variable {d P} {Q:Pred W} {R:Type} [AddCommMonoid R]
lemma support_single (d:Hue C I) (A:C):
  ((j d).obj A).support={d.atObj A}:=
 Finset.ext fun i => (mem_supp i).trans ((has_s ..).trans (eq_comm.trans Finset.mem_singleton.symm))
def pay (w:Weight P Q R) (x:points d V X) (y:points d W X):R:=
 ∑ i∈X.support,Slot.pay w (x i) (y i)
lemma pay_eq (w:Weight P Q R) (x:points d V X) (y:points d W X) {s:Finset I}
  (h:X.support⊆s):
  pay w x y = ∑ i∈s,Slot.pay w (x i) (y i):=
 Finset.sum_subset h fun i _ e => dite_eq_right (mt (mem_supp i).mpr e)
variable (d)
def weight (w:Weight P Q R):Weight (pred d P) (pred d Q) R where
 w:=pay w
 trans h k:=by
  rw [pay_eq _ _ _ Finset.subset_union_left,
   pay_eq _ _ _ Finset.subset_union_right]
  exact Finset.sum_congr rfl (fun i _ =>
   (Slot.weight d.nz w).trans ((trans_iff P).mp h i) ((trans_iff Q).mp k i))
 split h k:=by
  rw [pay_eq _ _ _ Finset.subset_union_left,
   pay_eq _ _ _ (Finset.subset_union_left.trans Finset.subset_union_right),
   pay_eq _ _ _ (Finset.subset_union_right.trans Finset.subset_union_right)]
  exact (Finset.sum_congr rfl (fun i _ =>
   (Slot.weight d.nz w).split ((split_iff P).mp h i) ((split_iff Q).mp k i))).trans
    Finset.sum_add_distrib
lemma pay_single (w:Weight P Q R) (x:V A) (y:W A):
  (weight d w).w ((promotion d P).app x) ((promotion d Q).app y)=w.w x y:=by
 change pay .. = _
 rw [pay,support_single,Finset.sum_singleton,Slot.pay,dite_eq_left]
 · rfl
 · rfl
omit [∀ A,PartialOrder (V A)] in
def mass (l : ∀ {A},V A → ℝ) {X:Column d} (x:points d V X):ℝ:=
 ∑ i∈X.support,Slot.mass l (x i)
variable {l : ∀ {A},V A → ℝ} (P)
lemma mass_single (x:V A):
  mass d l ((promotion d P).app x)=l x:=by
 rw [mass,support_single,Finset.sum_singleton,Slot.mass,dite_eq_left]
 · rfl
 · rfl
variable {d P}
omit [∀ A,PartialOrder (V A)] in
lemma mass_eq (x:points d V X) {s:Finset I} (h:X.support⊆s):
  mass d l x = ∑ i∈s,Slot.mass l (x i):=
 Finset.sum_subset h fun i _ e => dite_eq_right (mt (mem_supp i).mpr e)
variable (d)
lemma ranked [∀ A,BoundedOrder (V A)] (p:P.Ranked l):
  (pred d P).Ranked (mass d l):=by
 let r:=Slot.ranked P p
 exact
  { bot:=fun _ _ _ => r.bot _ _
    top:=fun _ _ _ => r.top _ _
    strictMono:=by
     intro X x y h
     obtain ⟨h,i,e⟩:=Pi.lt_def.mp h
     obtain ⟨_,a,_⟩:=Pi.lt_def.mp e
     exact Finset.sum_lt_sum (fun j _ => r.strictMono.monotone (h j))
      ⟨i,(mem_supp i).mpr a.down,r.strictMono e⟩
    len_bot:=fun _ => Finset.sum_eq_zero (fun _ _ => r.len_bot _)
    sorts:=by
     intro X Y x f y
     choose k j h e using fun i => r.sorts (x i) (f i) (y i)
     refine ⟨k,j,⟨?_,?_⟩,?_⟩
     · intros
       exact (forall_congr' (fun i => (h i).ker)).trans forall_and
     · intros
       exact (forall_congr' (fun i => (h i).im)).trans forall_and
     · let s:=X.support∪Y.support
       have a:X.support⊆s:=Finset.subset_union_left
       have b:Y.support⊆s:=Finset.subset_union_right
       rw [mass_eq _ a,mass_eq _ b,mass_eq _ a,mass_eq _ b,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
       exact Finset.sum_congr rfl (fun i _ => e i) }
omit [∀ A,PartialOrder (V A)] in
def sectionOf (z : ∀ A,V A) (X:Column d):points d V X:=
 fun _ _ => z _
lemma section_carry {z : ∀ A,V A}
  (h : ∀ {A B} (f:A ⟶ B),P.carry (z A) f (z B))
  {X Y:Column d} (f:X ⟶ Y):
  (pred d P).carry (sectionOf d z X) f (sectionOf d z Y):=
 fun _ _ _ => h _
lemma section_single (P:Pred V) (z : ∀ A,V A) (A:C):
  (promotion d P).app (z A)=sectionOf d z ((j d).obj A):=rfl
end Column
end BSD.H.Bundles.Joint
end CurveBSD
end
namespace CurveBSD.BSD.P7
open SharedCat
open scoped BigOperators
section
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
variable {ι:Type*} [Fintype ι]
def objective (h t:ℝ) (K:ι → ℝ → X) (U:X):ℝ:=
 (h-t)*dirDist ⊤ U+𝔼 i, ∫ s in -h..h,dirDist U (K i s)
def cost (h t:ℝ) (K:ι → ℝ → X):ℝ:=
 ⨅ U,objective h t K U
end
universe u
def Arena.bySide {X:Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α:Type} {n:ℝ} (A:Arena X α n) (h:ℝ) {I Y:Type} [Fintype Y]
  (S:I×Y → X) (o:I×Y → Obs α) (i:I):ℝ → A.Z:=
 A.reading h (fun y => S (i,y)) (fun y => o (i,y))
end P7
namespace P2
open H
variable {ι κ:Type} {P:ι → Pencil}
def Table.restrict {X:Type*} (s:Table P X) (f:κ ↪ ι):
  Table (P∘f) X:=
 ⟨s.cut,fun i => s.jet (f i)⟩
def Table.Valid {X:Type*} [CompleteLattice X] [MetricSpace X]
  [SharedCat.LengthLattice X] [CompleteSpace X]
  (s:Table P X) (u:Factorial) (a:ι → ℚ) (w:ℝ):=
 ∀ {κ:Type} [Finite κ] (f:κ ↪ ι),
  (s.restrict f).Models (reference u (P∘f) (a∘f)) w
namespace Tape.Jets
variable {A:Arith} {T:Tape A}
def restrict (J:T.Jets P) (f:κ ↪ ι):T.Jets (P∘f) where
 jet w i:=J.jet w (f i)
def Valid (J:T.Jets P) (u:Factorial) (a:ι → ℚ):=
 ∀ {κ:Type} [Finite κ] (f:κ ↪ ι),
  (J.restrict f).Models (reference u (P∘f) (a∘f))
end Tape.Jets
end CurveBSD.BSD.P2
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
open scoped Classical
variable {P:Pencil}
def outside:=comap AbsPlace.base cofinite
namespace outside
lemma iff {p:AbsPlace → Prop}:(∀ᶠ v in outside,p v) ↔
  ∀ᶠ w in cofinite, ∀ v:AbsPlace,v.base=w → p v:=by
 exact eventually_comap
lemma pole (p:Pole) : ∀ᶠ v in outside,p (.inl v)=0:=by
 rw [iff]
 filter_upwards [p.finite_baseSupport.eventually_cofinite_notMem] with w hw
 rintro v rfl
 exact by_contra fun hn ↦ hw ⟨v,hn,rfl⟩
lemma nonarch : ∀ᶠ v in outside, ¬ v.IsArch:=by
 rw [iff]
 filter_upwards [eventually_cofinite_ne (.infinite ratInf)] with w hw
 rintro v rfl
 exact hw
lemma abs_eq {a:Qbar} (ha:a≠0) : ∀ᶠ v in outside,v.abs a=1:=by
 filter_upwards [pole (Pole.growth a)] with v hv
 rw [Pole.growth_inl] at hv
 rw [← Real.exp_log (v.abs.pos ha),hv,Real.exp_zero]
lemma abs_le (a:Qbar) : ∀ᶠ v in outside,v.abs a≤1:=by
 by_cases ha:a=0
 · simp [ha]
 exact (abs_eq ha).mono fun _ h ↦ h.le
lemma whole (s:P.USec) : ∀ᶠ v in outside,P.WholeAt v s:=by
 have : ∀ᶠ v in outside, ∀ m∈s.uni.support,v.abs (s.uni m)≤1:=
  s.uni.support.finite_toSet.eventually_all.mpr (fun m _ ↦ abs_le _)
 filter_upwards [this] with v hv m
 by_cases hm:s.uni m=0
 · simp [hm]
 exact hv m (Finsupp.mem_support_iff.mpr hm)
lemma primitive {s:P.USec} {k} (hs:P.At k s) (hne:s≠0):
  ∀ᶠ v in outside,P.Primitive v k s:=by
 obtain ⟨m,hm⟩:s.uni.support.Nonempty:=
  Finsupp.support_nonempty_iff.mpr (mt s.uni_eq_zero.mp hne)
 filter_upwards [whole s,abs_eq (Finsupp.mem_support_iff.mp hm)] with v hw he
 exact primitive_of_coeff hs hw m he
lemma unit (x:P.Point) (k:ℕ) (s:P.USec) (hne:P.uVal x s≠0):
  ∀ᶠ v in outside,v.abs (P.nVal v k x s)=1:=by
 filter_upwards [abs_eq hne,abs_le (P.x0 x)] with v ha hx
 simpa [nVal_eq,normalizer,not_lt.mpr hx]
lemma apart {x y:P.Point} (hne:x≠y):
  ∀ᶠ v in outside,P.chord v x y=1:=by
 filter_upwards [pole (P.depth x y)] with v hv
 simp [chord,hne,contact,hv]
end outside
structure Spread (P:Pencil) (v:AbsPlace) (k:ℕ) (s:P.USec):Prop where
 simple:P.Simple k s
 primitive:P.Primitive v k s
 uniq {x y} (hx:x∈s.zeros.support) (hy:y∈s.zeros.support)
  (h:P.chord v x y<1):x=y
variable {v:AbsPlace} {k:ℕ} {s t:P.USec}
lemma outside.spread (h:P.Simple k s):
  ∀ᶠ v in outside,P.Spread v k s:=by
 have : ∀ᶠ v in outside, ∀ x∈s.zeros.support, ∀ y∈s.zeros.support,x≠y → P.chord v x y=1:=by
  refine s.zeros.support.finite_toSet.eventually_all.mpr fun x _ ↦
   s.zeros.support.finite_toSet.eventually_all.mpr fun y _ ↦ ?_
  by_cases hn:x=y
  · exact .of_forall fun _ he ↦ (he hn).elim
  exact (apart hn).mono fun _ he _ ↦ he
 filter_upwards [primitive h.at_ h.ne,this] with v hp ha
 exact ⟨h,hp,fun hx hy he ↦ by_contra fun hn ↦ he.ne (ha _ hx _ hy hn)⟩
lemma MetricLaws.near_chain (h:P.MetricLaws v) {x y z}
  (hxy:P.chord v x y<1) (hyz:P.chord v y z<1):
  P.chord v x z<1:=
 (h.ultra x y z).trans_lt (max_lt hxy hyz)
lemma Spread.persist (h:P.Spread v k s) (m:P.MetricLaws v) (e:P.Endpoint v)
  (ht:P.Primitive v k t)
  (hs : ∀ x∈s.zeros.support,v.abs (P.nVal v k x t)<1):
  P.Spread v k t:=by
 have one (x:s.zeros.support) : ∃ y:t.zeros.support,P.chord v y x<1:=by
  by_contra! bad
  specialize hs x x.property
  rw [e ht,rootProd,Finsupp.prod,Finset.prod_eq_one] at hs
  · exact lt_irrefl _ hs
  · intro y hy
    rw [le_antisymm (P.chord_le_one ..) (bad ⟨y,hy⟩),one_pow]
 choose f hf using one
 have key (x y:s.zeros.support) (hc:P.chord v (f x) (f y)<1):x=y:=by
  apply Subtype.ext
  exact h.uniq x.property y.property (m.near_chain
   (by rw [chord_symm]; exact hf x) (m.near_chain hc (hf y)))
 have inj:Function.Injective f:=fun x y he ↦ key x y (by simp [he])
 have lo:=Fintype.card_le_of_injective _ inj
 have simp:P.Simple k t:=
  At.simple ht.pure ht.ne (by simpa [h.simple.card] using lo)
 refine ⟨simp,ht,?_⟩
 have surj:=((Fintype.bijective_iff_injective_and_card f).mpr
  ⟨inj,by simp [h.simple.card,simp.card]⟩).2
 intro x y hx hy hc
 obtain ⟨a,ha⟩:=surj ⟨x,hx⟩
 obtain ⟨b,hb⟩:=surj ⟨y,hy⟩
 obtain rfl:=key a b (by rw [ha,hb]; exact hc)
 exact congrArg Subtype.val (ha.symm.trans hb)
lemma Primitive.tilt (hv : ¬v.IsArch) (pr:P.Primitive v k s)
  (at_t:P.At k t) (wt:P.WholeAt v t)
  {z:Qbar} (tiny:v.abs z<1):
  P.Primitive v k (s-z•t):=by
 obtain ⟨i,hi⟩:=pr.coeff
 refine primitive_of_coeff (pr.pure.sub (at_t.smul _))
  (pr.wholeAt.sub hv (wt.smul tiny.le)) i ?_
 rw [Sec.uni_sub,Sec.uni_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,
  NA.sub_eq hv,hi]
 rw [map_mul,hi]
 exact (mul_le_of_le_one_right (v.abs.nonneg _) (wt i)).trans_lt tiny
lemma Spread.tilt (h:P.Spread v k s) (m:P.MetricLaws v) (e:P.Endpoint v)
  (ht:P.At k t) (hw:P.WholeAt v t) {a:Qbar} (ha:v.abs a<1):
  P.Spread v k (s-a•t):=by
 apply h.persist m e
 · exact h.primitive.tilt m.nonarch ht hw ha
 · intro x hx
   rw [map_sub,map_smul,smul_eq_mul,(P.nVal_eq_zero ..).mpr ((h.simple.mem _).mp hx),
    zero_sub,AbsoluteValue.map_neg,map_mul]
   exact (mul_le_of_le_one_right (v.abs.nonneg _) (m.whole ht hw x)).trans_lt ha
lemma Mirror.tilt {F:Level} {S:Finset P.Point} (g:P.Mirror F S)
  (m:P.MetricLaws v) (e:P.Endpoint v) (hw:P.WholeAt v g.t)
  {z u:Qbar} (h:P.Spread v P.very (g.form z)) (hu:v.abs (u-z)<1):
  P.Spread v P.very (g.form u):=by
 have he:g.form u=g.form z-(u-z)•g.t:=by unfold form; rw [sub_smul]; abel
 rw [he]
 exact h.tilt m e g.clear.right hw hu
instance:outside.NeBot:=by
 let:Infinite (Place ℚ):=
  Infinite.of_injective (fun q:Nat.Primes ↦ Place.finite (ratPlace q))
   (fun _ _ h ↦ Place.finite.inj h)
 refine Filter.comap_neBot fun _ h ↦ ?_
 obtain ⟨w,hw⟩:=nonempty_of_mem h
 obtain ⟨v,rfl⟩:=AbsPlace.surjective_base w
 exact ⟨v,hw⟩
open Finset Real
abbrev Ban:=Finset (Place ℚ)
lemma exclude {p:AbsPlace → Prop} (h : ∀ᶠ v in outside,p v):
  ∀ᶠ E:Ban in atTop, ∀ v:AbsPlace,v.base∉E → p v:=by
 have fin:=eventually_cofinite.mp (outside.iff.mp h)
 filter_upwards [eventually_ge_atTop fin.toFinset] with E hE v hv
 exact by_contra fun hn ↦ hv (hE (fin.mem_toFinset.mpr (fun g ↦ hn (g v rfl))))
def wall (E:Ban) := ∑ w∈E,Pole.atBase w
lemma wall_inl (E:Ban) (v:AbsPlace):
  wall E (.inl v)=if v.base∈E then 1 else 0:=by simp [wall,Pole.atBase_inl]
lemma wall_pin (E:Ban):(wall E).IsPin:=Pole.IsPin.sum fun _ _ ↦ Pole.isPin_atBase _
def crop (P:Pencil) (E:Ban) (y x:P.Point):Pole:=
 P.depth x y-wall E*P.depth x y
lemma crop_inl (E y x) (v:AbsPlace):
  P.crop E y x (.inl v)=if v.base∈E then 0 else P.contact v x y:=by
 rw [crop,Pole.sub_apply,Pole.mul_apply,wall_inl,contact]
 split <;> simp
lemma crop_pin (E y x):(P.crop E y x).IsPin:=
 (P.pin_depth _ _).sub ((wall_pin _).mul (P.pin_depth _ _))
end CurveBSD.BSD.P2.Pencil
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil.Special
open Grid PowerSeries
open scoped Classical
variable {v:AbsPlace} (A:Air v) {P:Pencil} {n m:ℕ} {s t:P.USec}
structure Branch (v:AbsPlace) (P:Pencil) where
 exp (n:ℕ):P.USec →ₗ[Qbar] Qbar⟦X⟧
 mul (n m:ℕ) (s t:P.USec):exp (n+m) (s*t)=exp n s*exp m t
 integral {n:ℕ} {s:P.USec} (h:P.At n s) (hw:P.WholeAt v s) (i):
  v.abs (coeff i (exp n s))≤1
namespace Air
def shade (n:ℕ) (s:P.USec):P.HMon n → A.k:=A.bar (row P n s)
lemma whole_assemble {x:P.HMon n → Qbar} (hx:Int v x):
  P.WholeAt v (assemble P n x):=by
 intro i
 by_cases he:(assemble P n x).uni i=0
 · simp [he]
 have hi:=At.ws (pure_assemble x) he
 rw [← row_assemble x] at hx; exact hx ⟨i,hi⟩
lemma shade_ne (hs:P.Primitive v n s):A.shade n s≠0:=by
 obtain ⟨i,hi⟩:=hs.coeff
 have ne:s.uni i≠0:=by intro h; simp [h] at hi
 exact fun he ↦ (A.unit (hs.wholeAt i)).mpr hi
  (congrFun he ⟨i,At.ws hs.pure ne⟩)
lemma primitive (hs:P.At n s) (hw:P.WholeAt v s) (ne:A.shade n s≠0):
  P.Primitive v n s:=by
 obtain ⟨i,hi⟩:=Function.ne_iff.mp ne
 exact primitive_of_coeff hs hw i.val ((A.unit (hw _)).mp hi)
lemma lift (z:P.HMon n → A.k):
  ∃ s:P.USec,P.At n s∧P.WholeAt v s∧A.shade n s=z:=by
 obtain ⟨x,hx,rfl⟩:=A.bar_onto z
 exact ⟨_,pure_assemble x,whole_assemble hx,by rw [shade,row_assemble]⟩
def times (z:P.HMon n → A.k) (w:P.HMon m → A.k):P.HMon (n+m) → A.k:=
 A.shade _ ((A.lift z).choose*(A.lift w).choose)
variable (B:Branch v P)
def echo (n:ℕ):(P.HMon n → A.k) →ₗ[A.k] A.k⟦X⟧:=
 Fintype.linearCombination A.k fun i ↦ A.series (B.exp n (P.uMon i.val))
lemma echo_shade (hs:P.At n s) (hw:P.WholeAt v s):
  A.echo B n (A.shade n s)=A.series (B.exp n s):=by
 ext j
 rw [echo,Fintype.linearCombination_apply,map_sum,A.cf]
 have eq:=congrArg (fun x ↦ coeff j (B.exp n x)) hs.sum
 rw [← eq,map_sum,map_sum]
 simp only [map_smul,smul_eq_mul,A.cf]
 have hi (i:P.HMon n):=B.integral (uMon_pure i) (P.whole_uMon v _) j
 rw [A.sum _ _ (fun i ↦ ok_mul (hw _) (hi i))]
 exact Finset.sum_congr rfl (fun i _ ↦ (A.mul (hw _) (hi i)).symm)
lemma echo_mul (hs:P.At n s) (ws:P.WholeAt v s)
  (ht:P.At m t) (wt:P.WholeAt v t):
  A.echo B (n+m) (A.shade _ (s*t)) =
   A.echo B n (A.shade n s)*A.echo B m (A.shade m t):=by
 rw [A.echo_shade B (hs.times ht) (ws.mul A.nonarch wt),A.echo_shade B hs ws,
  A.echo_shade B ht wt,B.mul,A.series_mul (B.integral hs ws) (B.integral ht wt)]
lemma echo_times (z:P.HMon n → A.k) (w:P.HMon m → A.k):
  A.echo B (n+m) (A.times z w)=A.echo B n z*A.echo B m w:=by
 obtain ⟨hz,wz,ez⟩:=(A.lift z).choose_spec
 obtain ⟨hw,ww,ew⟩:=(A.lift w).choose_spec
 rw [times,A.echo_mul B hz wz hw ww,ez,ew]
lemma prod_of_inj (faith : ∀ n,Function.Injective (A.echo B n)):P.ProdLaw v:=by
 intro n m s t hs ht
 apply A.primitive (At.times hs.pure ht.pure) (hs.wholeAt.mul A.nonarch ht.wholeAt)
 rw [← (faith _).ne_iff,A.echo_mul B hs.pure hs.wholeAt ht.pure ht.wholeAt,map_zero]
 exact mul_ne_zero ((map_ne_zero_iff _ (faith _)).mpr (A.shade_ne hs))
  ((map_ne_zero_iff _ (faith _)).mpr (A.shade_ne ht))
end Air
def raw (x:P.Point) (base : ∀ i j,v.abs (coeff j (P.term x i))≤1)
  (h : ¬ v.IsArch):Branch v P where
 exp _:=(P.uExpansion x).toLinearMap
 mul _ _ _ _:=map_mul (P.uExpansion x) _ _
 integral {n s} hs hw j:=by
  obtain ⟨B⟩:=Air.exists_of h
  change v.abs (coeff j (P.uExpansion x s))≤1
  rw [← hs.sum,map_sum,map_sum]
  refine B.ok_sum _ _ fun i ↦ ?_
  rw [map_smul,P.uExpansion_uMon,map_smul]
  exact Air.ok_mul (hw _) (base _ _)
namespace LiftIndex
private def step (P:Pencil) (n a b:ℕ) (h:a+b=1):
  P.HMon n ↪ P.HMon (n+1) where
 toFun i:=⟨i.1.shift a b,by rw [P.weight_shift,i.2,add_assoc,h]⟩
 inj':=fun _ _ he ↦
  Subtype.ext (PencilMon.shift_injective _ _ (congrArg Subtype.val he))
variable (x:P.Point) (base : ∀ i j,v.abs (coeff j (P.term x i))≤1)
private def shift (P:Pencil) (n a b:ℕ) (h:a+b=1):
  (P.HMon n → A.k) →ₗ[A.k] (P.HMon (n+1) → A.k) where
 toFun z:=Function.extend (step P n a b h) z 0
 map_add' z w:=by
  ext i; simp only [Pi.add_apply,Function.extend]
  split <;> simp
 map_smul' c z:=by
  ext i; simp only [Pi.smul_apply,Function.extend]
  split <;> simp
private lemma shift_apply (a b:ℕ) (h:a+b=1) (z:P.HMon n → A.k) (i):
  shift A P n a b h z (step P n a b h i)=z i:=
 (step P n a b h).injective.extend_apply z 0 i
private lemma shift_off (a b:ℕ) (h:a+b=1) (z:P.HMon n → A.k) (j)
  (hj:j∉Set.range (step P n a b h)):shift A P n a b h z j=0:=
 Function.extend_apply' z (0:P.HMon (n+1) → A.k) j hj
private def K (n:ℕ):=(A.echo (raw x base A.nonarch) n).ker
private lemma echo (z:P.HMon n → A.k):
  A.echo (raw x base A.nonarch) n z = ∑ i,z i•A.series (P.term x i.val):=by
 simp only [Air.echo,Fintype.linearCombination_apply,raw]
 exact Finset.sum_congr rfl fun i _ => congrArg (fun t => z i•A.series t) (P.uExpansion_uMon x i.val)
private lemma kernel (a b:ℕ) (h:a+b=1):
  (K A x base n).map (shift A P n a b h)≤K A x base (n+1):=by
 rintro _ ⟨z,hz,rfl⟩
 let t:=P.mOne.shift a b
 change z∈K A x base n at hz
 rw [K,LinearMap.mem_ker] at hz ⊢
 suffices A.echo (raw x base A.nonarch) n z*A.series (P.term x t) =
   A.echo (raw x base A.nonarch) (n+1) (shift A P n a b h z) by
  rw [← this,hz,zero_mul]
 rw [echo,echo,Finset.sum_mul]
 refine Fintype.sum_of_injective _ (step P n a b h).injective _ _ ?_ ?_
 · intro j hj
   rw [shift_off A a b h z j hj,zero_smul]
 · intro i
   rw [shift_apply,smul_mul_assoc, ← A.series_mul (base _) (base t)]
   have he:P.term x (step P n a b h i).val=P.term x i.val*P.term x t:=by
    change P.term x (i.1.shift a b)=_
    rw [P.term_shift,P.term_shift,P.term_mOne,one_mul,mul_assoc]
   rw [he]
open Module
private lemma step_dim (n:ℕ) (h:0<finrank A.k (K A x base n)):
  finrank A.k (K A x base n)<finrank A.k (K A x base (n+1)):=by
 let s:=Finset.univ.filter (fun i:P.HMon n ↦ ∃ z∈K A x base n,z i≠0)
 have mem (i:P.HMon n):i∈s ↔ ∃ z∈K A x base n,z i≠0:=by simp [s]
 obtain ⟨i,hi,hi'⟩:=s.exists_max_image (fun i ↦ i.1.x) (by
  obtain ⟨z,hz,ne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
   (mt Submodule.finrank_eq_zero.mpr h.ne')
  obtain ⟨i,hi⟩:=Function.ne_iff.mp ne
  exact ⟨i,(mem i).mpr ⟨z,hz,hi⟩⟩)
 have inj:Function.Injective (shift A P n 0 1 rfl):=by
  intro z w he
  ext i
  rw [← shift_apply A 0 1 rfl z i,he,shift_apply]
 rw [(Submodule.equivMapOfInjective _ inj (K A x base n)).finrank_eq]
 refine Submodule.finrank_lt_finrank_of_lt
  (lt_of_le_not_ge (kernel A x base 0 1 rfl) ?_)
 intro le
 obtain ⟨z,hz,ne⟩:=(mem i).mp hi
 have:shift A P n 1 0 rfl z∈K A x base (n+1):=
  kernel A x base 1 0 rfl ⟨z,hz,rfl⟩
 obtain ⟨w,hw,e⟩:=le this
 rw [← shift_apply A 1 0 rfl z i, ← e] at ne
 obtain ⟨j,hj⟩:step P n 1 0 rfl i∈Set.range (step P n 0 1 rfl):=
  by_contra fun hh ↦ ne (shift_off A _ _ _ w _ hh)
 rw [← hj,shift_apply] at ne
 have he:j.1.x=i.1.x+1:=congrArg (fun u ↦ u.1.x) hj
 exact (hi' j ((mem j).mpr ⟨w,hw,ne⟩)).not_gt (Nat.lt_of_succ_le he.ge)
lemma grows (h : ¬ Function.Injective (A.echo (raw x base A.nonarch) n)) (m):
  m≤finrank A.k (A.echo (raw x base A.nonarch) m).ker+n:=by
 by_cases hm:m<n
 · omega
 push Not at hm
 suffices m<finrank A.k (K A x base m)+n by exact this.le
 induction m,hm using Nat.le_induction with
 | base =>
   rw [← LinearMap.ker_eq_bot] at h
   have:0<finrank A.k (K A x base n):=
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp h)
   omega
 | succ m hm ih =>
   have:=step_dim A x base m (by omega)
   omega
end LiftIndex
namespace Boot
open Module Filter
private lemma many (B:Branch v P) (d r:ℕ)
  (seed : ∀ j≤r, ∃ z,(A.echo B d z).order=j)
  (k:ℕ) (hk:1≤k):
  k*r+1≤finrank A.k (A.echo B (k*d)).range:=by
 have aux : ∀ j≤k*r, ∃ z,(A.echo B (k*d) z).order=j:=by
  induction k,hk using Nat.le_induction with
  | base => rw [one_mul,one_mul]; exact seed
  | succ k hk ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    intro j hj
    obtain ⟨z,hz⟩:=ih (j-min j r) (by omega)
    obtain ⟨w,hw⟩:=seed _ (min_le_right j r)
    exact ⟨A.times z w,by rw [A.echo_times,order_mul,hz,hw,
     ← Nat.cast_add,Nat.sub_add_cancel (min_le_left ..)]⟩
 rw [← Finset.card_range (k*r+1)]
 apply FiberJets.many_orders (A.echo B (k*d)).range.subtype
 intro j hj
 obtain ⟨z,hz⟩:=aux j (Finset.mem_range_succ_iff.mp hj)
 exact ⟨⟨_,z,rfl⟩,hz⟩
variable (x:P.Point) (base : ∀ i j,v.abs (coeff j (P.term x i))≤1)
private lemma faith {d r:ℕ} (slope:d*P.deg<r+d)
  (seed : ∀ j≤r, ∃ z,(A.echo (raw x base A.nonarch) d z).order=j)
  (n:ℕ):
  Function.Injective (A.echo (raw x base A.nonarch) n):=by
 by_contra hn
 let k:=P.deg+n+1
 have lo:=LiftIndex.grows A x base hn (k*d)
 have hi:=many A _ d r seed k (by unfold k; omega)
 have eq:=(A.echo (raw x base A.nonarch) (k*d)).finrank_range_add_finrank_ker
 rw [finrank_pi] at eq
 have size:=P.card_hMon_upper (k*d)
 rw [add_mul (k*d) 1,mul_assoc k,one_mul] at size
 have:=Nat.mul_le_mul_left k slope
 rw [Nat.mul_succ,Nat.mul_add] at this
 unfold k at *
 omega
lemma order_outside {j:ℕ} (hs:P.At n s)
  (he:(P.uExpansion x s).order=j):
  ∀ᶠ v in outside, ∀ (A:Air v) (base : ∀ i l,v.abs (coeff l (P.term x i))≤1),
   (A.echo (raw x base A.nonarch) n (A.shade n s)).order=j:=by
 rw [order_eq_nat] at he
 filter_upwards [outside.whole s,outside.abs_eq he.1] with v ws h A base
 rw [A.echo_shade _ hs ws]
 change (A.series (P.uExpansion x s)).order=_
 rw [order_eq_nat,A.cf]
 exact ⟨(A.unit h.le).mpr h,fun i hi ↦ by rw [A.cf,he.2 i hi,A.zero]⟩
lemma orders_outside (full:P.IsFull) {d j:ℕ} (hd:j+1+P.jetCost≤d*P.deg):
  ∀ᶠ v in outside, ∀ (A:Air v) (base : ∀ i l,v.abs (coeff l (P.term x i))≤1),
   ∃ z,(A.echo (raw x base A.nonarch) d z).order=j:=by
 obtain ⟨s,hs,e⟩:=full.interpolate d (Finsupp.single x (j+1))
  (by rw [Finsupp.sum_single_index rfl]; exact hd) (fun _ i ↦ if i=j then 1 else 0)
 have jet (i) (hi:i≤j):coeff i (P.uExpansion x s)=(if i=j then 1 else 0):=
  e x i (by simpa using Nat.lt_succ_of_le hi)
 have he:(P.uExpansion x s).order=j:=
  order_eq_nat.mpr ⟨by simp [jet _ le_rfl],fun i hi ↦ by rw [jet i hi.le,ite_eq_right hi.ne]⟩
 filter_upwards [order_outside x hs he] with v h A base
 exact ⟨_,h A base⟩
lemma power [P.IsArith] (full:P.IsFull):
  ∀ᶠ v in outside,P.ProdLaw v:=by
 obtain ⟨x⟩:=(inferInstance:Nonempty P.Point)
 obtain ⟨p,-,-,bound⟩:=P.exists_term_bound x
 let d:=P.jetCost+2
 let r:=d*P.deg-(P.jetCost+1)
 have lo:P.jetCost+1≤d*P.deg:=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ P.deg_pos)
 have hr:=Nat.sub_add_cancel lo
 change r+_=_ at hr
 filter_upwards [outside.pole p,outside.nonarch,
  (Set.finite_Iic r).eventually_all.mpr (fun j (hj:j≤r) ↦
   orders_outside x full (d:=d) (j:=j) (by omega))] with v off na h
 have base : ∀ i j,v.abs (coeff j (P.term x i))≤1:=
  fun i j ↦ by simpa [off] using bound v i j
 obtain ⟨A⟩:=Air.exists_of na
 exact A.prod_of_inj _ (faith A x base (d:=d) (r:=r) (by omega)
  (fun j hj ↦ h j hj A base))
end CurveBSD.BSD.P2.Pencil.Special.Boot
end
section
namespace CurveBSD.BSD.P2.Pencil.Special
open PowerSeries Grid
open scoped Classical
structure Canopy (P:Pencil) (v:AbsPlace) extends Air v where
 sound:P.Sound v
namespace Canopy
variable {P:Pencil} {v:AbsPlace} (R:Canopy P v)
 {n m:ℕ} {s t:P.USec}
lemma exists_of (h:P.Sound v):Nonempty (Canopy P v):=
 (Air.exists_of h.nonarch).map fun a ↦ ⟨a,h⟩
def setoid:Setoid P.Point where
 r x y:=P.chord v x y<1
 iseqv:={
  refl x:=by simp
  symm:=fun h ↦ (R.sound.metric.chord_comm ..).trans_lt h
  trans:=fun h g ↦ (R.sound.metric.ultra ..).trans_lt (max_lt h g)
 }
abbrev Point:=Quotient R.setoid
def pt (x:P.Point):R.Point:=Quotient.mk _ x
instance:Nonempty R.Point:=⟨R.pt (Classical.arbitrary _)⟩
lemma same (x y:P.Point):
  R.pt x=R.pt y ↔ P.chord v x y<1:=
   ⟨Quotient.exact, @Quotient.sound _ R.setoid x y⟩
def specialize (D:P.Point →₀ ℕ):=D.mapDomain R.pt
lemma repr (c:R.Point):R.pt c.out=c:=Quotient.out_eq _
lemma spec_add (D E:P.Point →₀ ℕ):
  R.specialize (D+E)=R.specialize D+R.specialize E:=
 Finsupp.mapDomain_add
lemma spec_mono:Monotone R.specialize:=Finsupp.mapDomain_mono
lemma spec_at (D:P.Point →₀ ℕ) (x):
  D x≤R.specialize D (R.pt x):=by
 have lo:=R.spec_mono (Finsupp.single_le_iff.mpr (le_refl (D x))) (R.pt x)
 simpa only [specialize,Finsupp.mapDomain_single,Finsupp.single_eq_same] using lo
lemma spec_wt (D:P.Point →₀ ℕ):wt (R.specialize D)=wt D:=by
 induction D using peel_induction with
 | zero => simp [specialize]
 | add D x ih =>
   rw [R.spec_add,wt_add,wt_add,ih]
   simp [specialize]
lemma spec_zero (s:P.USec) (x:P.Point):
  R.specialize s.zeros (R.pt x)=nearCount v s x:=by
 rw [specialize,Finsupp.mapDomain,Finsupp.sum_apply,nearCount]
 congr 1
 funext y i
 simp only [Finsupp.single_apply,show R.pt y=R.pt x ↔ _ from
  eq_comm.trans (R.same x y)]
abbrev disk:=R.sound.disk
def localBranch (x:P.Point):Branch v P:=
 ⟨(R.disk x).expansion,(R.disk x).mul,(R.disk x).integral⟩
def germ (n:ℕ) (x:P.Point):=R.echo (R.localBranch x) n
lemma order (hs:P.Primitive v n s) (x:P.Point):
  (R.germ n x (R.shade n s)).order=R.specialize s.zeros (R.pt x):=by
 rw [germ,R.echo_shade _ hs.pure hs.wholeAt,R.spec_zero]
 change (R.series ((R.disk x).expansion n s)).order=_
 obtain ⟨unit,small⟩:=R.sound.near (R.disk x) hs
 rw [order_eq_nat,R.cf]
 exact ⟨(R.unit unit.le).mpr unit,
  fun i hi ↦ by rw [R.cf]; exact (R.vanishes (small i hi).le).mpr (small i hi)⟩
lemma constant (hs:P.At n s) (hw:P.WholeAt v s) (x:P.Point):
  constantCoeff (R.germ n x (R.shade n s))=R.red (P.nVal v n x s):=by
 rw [germ,R.echo_shade _ hs hw]
 change constantCoeff (R.series ((R.disk x).expansion n s))=_
 rw [← coeff_zero_eq_constantCoeff_apply,R.cf,coeff_zero_eq_constantCoeff_apply,
  (R.disk x).constant]
lemma at_unit (hs:P.At n s) (hw:P.WholeAt v s) (x:P.Point)
  (hx:v.abs (P.nVal v n x s)=1):(R.germ n x (R.shade n s)).order=0:=by
 rw [← not_ne_iff,order_ne_zero_iff_constCoeff_eq_zero,R.constant hs hw]
 exact (R.unit hx.le).mpr hx
lemma apart {c c':R.Point} (h:c≠c'):P.chord v c'.out c.out=1:=by
 refine (P.chord_le_one ..).antisymm (le_of_not_gt ?_)
 rwa [← R.same,R.repr,R.repr,eq_comm]
lemma lift_primitive {z:P.HMon n → R.k} (hz:z≠0):
  ∃ s:P.USec,P.Primitive v n s∧R.shade n s=z:=by
 obtain ⟨s,hs,ws,rfl⟩:=R.lift z
 exact ⟨s,R.primitive hs ws hz,rfl⟩
def spire:Spire R.k P.HMon R.Point where
 d:=P.deg
 g:=seedGenus P
 pos:=P.deg_pos
 base:=seedBase P
 lower n:=by
  have lo:=P.card_hMon_lower n
  rw [add_mul,one_mul] at lo
  unfold seedGenus seedBase
  omega
 hilbert:=hilbert P
 exp {n} c:=R.germ n c.out
 mul:=R.toAir.times
 exp_mul _ z w:=R.echo_times _ z w
 zeros ne:=by
  obtain ⟨s,hs,rfl⟩:=R.lift_primitive ne
  exact ⟨_,(R.spec_wt _).trans (hs.pure.zeros_sum hs.ne),
   fun c ↦ (R.order hs c.out).trans (by rw [R.repr])⟩
 pad c n:=by
  obtain ⟨s,hs,hw,he⟩:=R.sound.metric.pad c.out n
  exact ⟨_,R.at_unit hs hw _ (by rw [he,map_one])⟩
 very:=P.very
 tangent c:=by
  let d:=R.disk c.out
  refine ⟨R.shade _ d.T, ?_⟩
  rw [germ,R.echo_shade _ d.at_T d.whole_T]
  change (R.series (d.expansion _ d.T)).order=1
  have eq:R.series X=X:=by
   ext i; rw [R.cf,coeff_X,coeff_X]
   split
   · exact R.one
   · exact R.zero
  rw [d.expansion_T,eq,order_X]
 separate {c c'} ne:=by
  obtain ⟨s,hs,hw,h0,hy⟩:=R.sound.metric.separate c'.out c.out
  refine ⟨_,R.at_unit hs hw _ (hy.trans (R.apart ne)), ?_⟩
  rw [Order.one_le_iff_ne_zero,order_ne_zero_iff_constCoeff_eq_zero,
   R.constant hs hw,(P.nVal_eq_zero ..).mpr h0,R.zero]
lemma z_shade (hs:P.Primitive v n s):
  R.spire.z (R.shade n s)=R.specialize s.zeros:=by
 ext c; rw [← ENat.natCast_inj, ← R.spire.order (R.shade_ne hs)]
 exact (R.order hs c.out).trans (by rw [R.repr])
open Module
variable {D:P.Point →₀ ℕ}
private abbrev Slots (D:P.Point →₀ ℕ):=(x:D.support)×Fin (D x)
private def restrict (n:ℕ) (D:P.Point →₀ ℕ):
  (P.HMon n → Qbar) →ₗ[Qbar] (Slots D → Qbar):=
 LinearMap.pi fun i ↦ (P.uJet i.1 i.2).comp (assemble P n)
private lemma vanishing {u:P.HMon n → Qbar} (hu:u∈(restrict n D).ker)
  (hne:assemble P n u≠0):D≤(assemble P n u).zeros:=by
 intro x
 rw [← ENat.natCast_le_natCast,(pure_assemble u).zeros_eq hne,P.le_order_iff]
 intro j hj
 exact congrFun (LinearMap.mem_ker.mp hu)
  ⟨⟨x,Finsupp.mem_support_iff.mpr (by omega)⟩,j,hj⟩
private lemma low (n:ℕ) (D:P.Point →₀ ℕ):
  Fintype.card (P.HMon n)≤wt D+finrank R.k (R.fiber (restrict n D).ker):=by
 rw [← finrank_pi Qbar, ← (restrict n D).finrank_range_add_finrank_ker]
 refine add_le_add ?_ (R.fiber_dim _)
 refine (Submodule.finrank_le _).trans ?_
 simp [Slots,Fintype.card_sigma,wt,Finsupp.sum,Finset.sum_attach]
private lemma from_fiber {z:P.HMon n → R.k} (hz:z∈R.fiber (restrict n D).ker)
  (ne:z≠0):
  ∃ s : P.USec, P.Primitive v n s ∧ R.shade n s = z ∧ D ≤ s.zeros := by
 obtain ⟨u,hu,iu,eu⟩:=hz
 have e:R.shade n (assemble P n u)=z:=by rwa [Air.shade,row_assemble]
 have hs:=R.primitive (pure_assemble u) (Air.whole_assemble iu) (e ▸ ne)
 exact ⟨_,hs,e,vanishing hu hs.ne⟩
lemma reduction_lift (h:wt D+2*R.spire.g≤n*R.spire.d+1)
  {z:P.HMon n → R.k} (hz:z∈R.spire.thru n (R.specialize D)) (ne:z≠0):
  ∃ s : P.USec, P.Primitive v n s ∧ R.shade n s = z ∧ D ≤ s.zeros := by
 suffices R.fiber (restrict n D).ker=R.spire.thru n (R.specialize D) from
  R.from_fiber (this.symm ▸ hz) ne
 apply Submodule.eq_of_le_of_finrank_le
 · intro u hu
   by_cases he:u=0
   · rw [he]; exact Submodule.zero_mem _
   obtain ⟨s,hs,rfl,hd⟩:=R.from_fiber hu he
   rw [R.spire.mem_iff he,R.z_shade hs]
   exact R.spec_mono hd
 change R.spire.dim _ _≤_
 have hi:=R.spire.rr (n:=n) (D:=R.specialize D) (by rwa [R.spec_wt])
 rw [R.spec_wt] at hi
 have:=R.low n D; have:=R.spire.lower n
 omega
private lemma avoid (E:R.Point →₀ ℕ) (h:wt E+2*R.spire.g≤n*R.spire.d)
  (T:Finset R.Point):
  ∃ z∈R.spire.thru n E,z≠0 ∧ ∀ c∈T,R.spire.z z c=E c:=by
 let a:=Classical.arbitrary R.Point
 let U:=insert a T
 let V:=R.spire.thru n E
 obtain ⟨z,g⟩:=Submodule.exists_forall_notMem_of_forall_ne_top
  (fun c:U ↦ (R.spire.thru n (E+Finsupp.single c.val 1)).comap V.subtype) (by
   intro c eq
   obtain ⟨y,hy,he⟩:=R.spire.hits h c
   apply (R.spire.fail hy c).mpr he
   suffices (⟨y,hy⟩:V) ∈
     (R.spire.thru n (E+Finsupp.single c.val 1)).comap V.subtype from this
   rw [eq]; trivial)
 have step (c) (hc:c∈U):=(R.spire.fail z.prop c).mp (g ⟨c,hc⟩)
 have ne:z.val≠0:=by
  intro he
  simpa [he] using step a (Finset.mem_insert_self a T)
 exact ⟨z,z.prop,ne,fun c hc ↦ ENat.natCast_inj.mp
  ((R.spire.order ne c).symm.trans (step c (Finset.mem_insert_of_mem hc)))⟩
lemma interp:P.Interpolates v (2*R.spire.g):=by
 intro n T D incl hd
 change wt D+2*R.spire.g≤n*R.spire.d at hd
 obtain ⟨z,hz,ne,good⟩:=R.avoid (R.specialize D) (by rwa [R.spec_wt]) (T.image R.pt)
 obtain ⟨s,hs,rfl,lo⟩:=R.reduction_lift (hd.trans (Nat.le_succ _)) hz ne
 rw [R.z_shade hs] at good
 obtain ⟨E,hE⟩:=exists_add_of_le lo
 have eq (x) (hx:x∈T) (y) (he:R.pt x=R.pt y):s.zeros y=D y:=by
  have g:=good _ (Finset.mem_image_of_mem _ hx)
  rw [he,hE,R.spec_add,Finsupp.add_apply] at g
  have:=R.spec_at E y
  rw [hE,Finsupp.add_apply]
  omega
 refine ⟨s,hs,fun x hx ↦ eq x hx x rfl, ?_⟩
 intro x hx y hy hny
 have sep:R.pt x≠R.pt y:=by
  intro he
  apply hny
  exact incl (Finsupp.mem_support_iff.mpr
   ((eq x hx y he) ▸ Finsupp.mem_support_iff.mp hy))
 have one:P.chord v x y=1:=
  (P.chord_le_one ..).antisymm (le_of_not_gt (mt (R.same x y).mpr sep))
 rw [chord,ite_eq_right (ne_of_mem_of_not_mem hx hny),Real.exp_eq_one_iff,
   neg_eq_zero] at one
 exact one
end CurveBSD.BSD.P2.Pencil.Special.Canopy
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open PowerSeries Filter Real
open scoped Classical
namespace Lens
variable {P:Pencil} {e:P.Lens} {v:AbsPlace}
private def Close (v:AbsPlace) (a b:Qbar):Prop:=
 v.abs a≤1∧v.abs b≤1∧v.abs (a-b)<1
private def Shines (v:AbsPlace) (f:e.R):Prop:=
 ∀ x y z,e.Normal x v → e.Normal y v → e.Normal z v →
  P.chord v x y<1 → P.chord v x z<1 →
  Close v (e.value x x f) (e.value y z f)
private lemma close_add (hv : ¬ v.IsArch) {a b c d}
    (h:Close v a b) (k:Close v c d):Close v (a+c) (b+d):=
  ⟨(NA.add hv ..).trans (max_le h.1 k.1),
   (NA.add hv ..).trans (max_le h.2.1 k.2.1),
   by rw [add_sub_add_comm]
      exact (NA.add hv ..).trans_lt (max_lt h.2.2 k.2.2)⟩
private lemma close_mul (hv : ¬ v.IsArch) {a b c d}
  (h:Close v a b) (k:Close v c d):Close v (a*c) (b*d):=
 ⟨by rw [map_mul]; exact (mul_le_of_le_one_left (v.abs.nonneg _) h.1).trans k.1,
  by rw [map_mul]; exact (mul_le_of_le_one_left (v.abs.nonneg _) h.2.1).trans k.2.1,
  (NA.mul_sub hv h.1 k.2.1 (le_max_left ..) (le_max_right ..)).trans_lt
   (max_lt h.2.2 k.2.2)⟩
private lemma shines (full:P.IsFull) (f:e.R):
  ∀ᶠ v in outside,Shines v f:=by
 have key {v:AbsPlace} (hv : ¬ v.IsArch) {x y} (hx:e.Normal x v) (hy:e.Normal y v)
   (h:P.chord v x y<1) (i):Close v (e.c x i) (e.c y i):=by
  rw [hx.c_eq,hy.c_eq]
  exact ⟨P.abs_coord v hv .., P.abs_coord v hv .., (full.lip_coord hv ..).trans_lt h⟩
 induction f using e.R_induction with
 | right i =>
   filter_upwards [outside.nonarch] with v hv x y z hx hy hz _ h
   exact key hv hx hz h i
 | left i =>
   filter_upwards [outside.nonarch] with v hv x y z hx hy hz h _
   rw [value_left,value_left]; exact key hv hx hy h i
 | scalar a =>
   filter_upwards [outside.abs_le a] with v hv x y z hx hy hz h _
   rw [AlgHom.commutes,AlgHom.commutes]
   exact ⟨hv,hv,by simp⟩
 | add f k hf hk =>
   filter_upwards [outside.nonarch,hf,hk] with v hv hf hk x y z hx hy hz h1 h2
   rw [map_add,map_add]
   exact close_add hv (hf _ _ _ hx hy hz h1 h2) (hk _ _ _ hx hy hz h1 h2)
 | mul f k hf hk =>
   filter_upwards [outside.nonarch,hf,hk] with v hv hf hk x y z hx hy hz h1 h2
   rw [map_mul,map_mul]
   exact close_mul hv (hf _ _ _ hx hy hz h1 h2) (hk _ _ _ hx hy hz h1 h2)
private lemma chord_le {x y} (full:P.IsFull) (hv : ¬ v.IsArch) (r:ℝ)
  (h : ∀ i,v.abs (P.coord v x i-P.coord v y i)≤r):
  P.chord v x y≤r:=by
 obtain ⟨a,b,he⟩:=(full.chord_formula hv x y).2
 rw [← he,wedge,mul_comm (P.coord v x b)]
 exact NA.mul_sub hv (P.abs_coord v hv ..) (P.abs_coord v hv ..)
  (h _) (by rw [NA.flip]; exact h _)
private lemma reflects {g:e.Guide} {x i}
  (full:P.IsFull) (hv : ¬ v.IsArch)
  (hx:e.Normal x v) (hi:g.Picked x i v)
  (hB:Shines v (g.B i)) (hS : ∀ j,Shines v (g.S i j))
  {y z} (hy:e.Normal y v) (hz:e.Normal z v)
  (h1:P.chord v x y<1) (h2:P.chord v x z<1):
  e.value y z (g.B i)≠0 ∧
  v.abs (e.c z i-e.c y i)=P.chord v z y:=by
 have hb:=hB x y z hx hy hz h1 h2
 have low:1≤v.abs (g.b x i):=by
  have h:=hi.2
  rwa [Pole.H_inl,ite_eq_right hv,mul_zero,exp_zero,map_inv₀,
   inv_le_one₀ (v.abs.pos hi.1)] at h
 have eq:=NA.eq hv (hb.2.2.trans_le low)
 replace eq:=eq.trans (hb.1.antisymm low)
 refine ⟨fun h ↦ zero_ne_one (by rwa [h,map_zero] at eq),le_antisymm ?_ ?_⟩
 · rw [hz.c_eq,hy.c_eq]; exact full.lip_coord hv ..
 refine chord_le full hv _ (fun j ↦ ?_)
 have e1:=congrArg (v.abs∘e.value y z) (g.relation i j)
 simp only [Function.comp_apply,map_mul,value_delta,eq,one_mul] at e1
 rw [← hz.c_eq, ← hy.c_eq,e1]
 exact mul_le_of_le_one_right (v.abs.nonneg _) (hS j x y z hx hy hz h1 h2).2.1
private lemma charter (full:P.IsFull) (hv : ¬ v.IsArch)
  (g:e.Guide) (a:e.View) (hx:e.Normal a.x v)
  (near : ∀ y,P.chord v a.x y<1 →
   ∃ hy:P.uVal y e.edge≠0,e.Normal ⟨y,hy⟩ v)
  (hi:g.Picked a.x a.i v)
  (hB:Shines v (g.B a.i)) (hS : ∀ j,Shines v (g.S a.i j))
  (whole : ∀ k s,P.At k s → P.WholeAt v s → ∀ j,v.abs (coeff j (a.series k s))≤1):
  Nonempty (P.Disk v a.x):=by
 let T:=e.diff a.x a.i
 have val {z} (hz:e.Normal z v):
   P.nVal v P.very z T=e.c z a.i-e.c a.x a.i:=by
  dsimp only [T,diff]
  rw [map_sub,map_smul, ← hz.constant P.very (e.edge^P.very),raw_pow,map_one,
   smul_eq_mul,mul_one,hz.c_eq]
  rfl
 refine ⟨{
  E:=e.edge
  T:=T
  at_E:=e.at_edge
  at_T:=(P.at_star _).sub ((e.at_pow _).smul _)
  whole_E:=P.whole_uMon v _
  whole_T:=by
   unfold T diff
   rw [hx.c_eq]
   exact (P.whole_uMon v _).sub hv
    (((P.whole_uMon v _).pow hv _).smul (P.abs_coord v hv ..))
  expansion:=a.series
  mul:=a.series_mul
  one:=by simp [View.series_eq,raw_eq]
  expansion_E:=a.series_edge
  expansion_T:=by simp [T,a.series_diff]
  constant:=fun k s ↦ by rw [View.series_eq,View.constant_turn,hx.constant]
  order:=a.order
  integral:=fun h hw ↦ whole _ _ h hw
  cost := ?_
  val_E:=fun y hy ↦ by
   obtain ⟨hy0,h⟩:=near y hy
   exact (e.normal_iff ⟨y,hy0⟩ v).mp h
  isometry:=fun {y z} hy hz ↦ ?_
  simple:=fun {y} hy ↦ ?_
 }⟩
 · obtain ⟨p,hp,F,h⟩:=g.coarse a hi.1
   refine ⟨F,p.pin,p.isPin_pin,?_,fun n j m w ↦ ?_⟩
   · exact Pole.pin_nonneg hp
   · rw [Pole.pin_inl,add_comm (n:ℝ) j]
     exact h n j m w
 · obtain ⟨_,hY⟩:=near y hy
   obtain ⟨_,hZ⟩:=near z hz
   rw [val hY,val hZ,sub_sub_sub_cancel_right]
   exact (reflects full hv hx hi hB hS hZ hY hz hy).2
 · obtain ⟨hy0,hY⟩:=near y hy
   have h:=(reflects full hv hx hi hB hS hY hY hy hy).1
   rw [val hY,sub_smul]
   unfold T diff
   rw [sub_sub_sub_cancel_right]
   exact e.order_diff _ (g.regular full (x:=⟨y,hy0⟩) (i:=a.i) h)
end Lens
open Lens in
lemma lit {P:Pencil} (full:P.IsFull):
  ∀ᶠ v in outside, ∀ x,Nonempty (P.Disk v x):=by
 let g (e:P.Lens):=(e.guide full).some
 obtain ⟨q,_,hq⟩:=sharp g
 have bs : ∀ᶠ v in outside, ∀ e i,Shines v ((g e).B i) ∧
   ∀ j,Shines v ((g e).S i j):=
  eventually_all.mpr fun _ ↦ eventually_all.mpr fun _ ↦
   (shines full _).and (eventually_all.mpr (fun _ ↦ shines full _))
 filter_upwards [outside.nonarch,outside.pole q,bs] with v hv hzero hb x
 obtain ⟨e,hnear⟩:=normal_near full hv x
 obtain ⟨hx,hn⟩:=hnear x (by simp)
 obtain ⟨i,hi⟩:=(g e).pick ⟨x,hx⟩ v
 let a:e.View:=⟨⟨x,hx⟩,i,(g e).regular full hi.1⟩
 refine charter full hv (g e) a hn hnear hi (hb e i).1 (hb e i).2 ?_
 obtain ⟨F,hF,hm⟩:=(hq.and (Level.eventually_mem_all (e.c a.x))).exists
 intro k s hs hw j
 apply (hs.linear_le (coeff j ∘ₗ a.series k) v zero_le_one ?_).trans
 · rw [one_mul]; exact hw.l1_le hv
 · intro m
   simpa [hzero,Pole.H_inl,hv] using (hF _ le_rfl e a v hm hn hi 1 ⟨zero_lt_one,le_rfl⟩ k j m).2
end CurveBSD.BSD.P2.Pencil
end
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
variable {P:Pencil} {v:AbsPlace}
lemma IsFull.sound [P.IsArith] (h:P.IsFull):
  ∀ᶠ v in outside,P.Sound v:=by
 filter_upwards [outside.nonarch,Special.Boot.power h,lit h] with v na prod disks
 exact ⟨h,h.metricLaws na,prod,disks⟩
noncomputable def interpCost (P:Pencil):ℕ:=
 2*Grid.seedGenus P
lemma Sound.interp (h:P.Sound v):P.Interpolates v P.interpCost:=by
 obtain ⟨R⟩:=Special.Canopy.exists_of h
 exact R.interp
end CurveBSD.BSD.P2.Pencil
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
open scoped Classical
variable {P:Pencil}
open Real
namespace Sound
variable {v:AbsPlace} (h:P.Sound v)
include h
lemma log_value {s:P.USec} {n} (hs:P.Primitive v n s)
  {y} (hne:P.uVal y s≠0):
  P.nLog y n s (.inl v) = -s.zeros.sum (fun x j ↦ j*P.contact v x y):=by
 have neq : ∀ x∈s.zeros.support,x≠y:=by
  rintro x hx rfl
  exact hne ((At.mem_zeros_iff hs.pure hs.ne _).mp hx)
 rw [P.nLog_inl v _ n hne,h.endpoint hs y,rootProd,Finsupp.prod,log_prod,Finsupp.sum,
  ← Finset.sum_neg_distrib]
 · refine Finset.sum_congr rfl fun x hx ↦ ?_
   rw [log_pow,chord,ite_eq_right (neq _ hx),log_exp,mul_neg]
 · intro x hx
   exact pow_ne_zero _ (P.chord_pos v (neq _ hx)).ne'
open PowerSeries
variable {x:P.Point} {s:P.USec} {n:ℕ}
lemma unit {T:Finset P.Point} {D:P.Point →₀ ℕ}
  (hx:x∈T) (p:P.Prescribed v n T D s)
  (sep : ∀ y∈T,y≠x → P.contact v x y=0) (d:P.Disk v x):
  v.abs (coeff (D x) (d.expansion n s))=1:=by
 have count:nearCount v s x=D x:=by
  rw [nearCount,Finsupp.sum_eq_single x,p.eq x hx,chord_self,ite_eq_left zero_lt_one]
  · intro y hy ne
    have c:P.contact v x y=0:=by
     by_cases b:y∈T
     · exact sep y b ne
     exact p.avoid x hx y (Finsupp.mem_support_iff.mpr hy) b
    simp [chord,c,Ne.symm ne]
  · simp
 exact count ▸ (h.near d p.toPrimitive).1
variable (d:P.Disk v x)
lemma isolated (j:ℕ) (hj:j+P.interpCost≤n*P.deg):
  ∃ s,P.At n s∧P.WholeAt v s ∧
   (d.expansion n s).order = ↑j∧v.abs (coeff j (d.expansion n s))=1:=by
 obtain ⟨s,p⟩:=h.interp n {x} (Finsupp.single x j)
  Finsupp.support_single_subset (by simpa)
 refine ⟨s,p.pure,p.toPrimitive.wholeAt,?_,?_⟩
 · rw [d.order,← p.pure.zeros_eq p.ne,p.eq x (by simp),Finsupp.single_eq_same]
 · simpa using h.unit (by simp) p (by simp) d
open Finset
lemma interpolant (j:ℕ) (hj:j+P.interpCost≤n*P.deg+1)
  (b:ℕ → Qbar) (hb : ∀ i,v.abs (b i)≤1):
  ∃ s,P.At n s∧P.WholeAt v s ∧ ∀ i<j,coeff i (d.expansion n s)=b i:=by
 induction j with
 | zero => exact ⟨0,Sec.pure_zero _ _,by simp [WholeAt],by simp⟩
 | succ j ih =>
   obtain ⟨s,hs,ws,cs⟩:=ih (by omega)
   obtain ⟨t,ht,wt,ord,unit⟩:=h.isolated (n:=n) d j (by omega)
   let a:=coeff j (d.expansion n t)
   change v.abs a=1 at unit
   have ne:a≠0:=by intro e; simp [e] at unit
   let c:=(b j-coeff j (d.expansion n s))/a
   have hc:v.abs c≤1:=by
    rw [show c=_ from rfl,map_div₀,unit,div_one]
    exact (NA.sub h.nonarch ..).trans (max_le (hb _) (d.integral hs ws j))
   refine ⟨s+c•t,hs.add (ht.smul _),ws.add h.nonarch (wt.smul hc),fun i hi ↦ ?_⟩
   rw [map_add,map_add,map_smul,map_smul,smul_eq_mul]
   rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
   · rw [coeff_of_lt_order _ (show (i:ℕ∞)<(d.expansion n t).order by
       rw [ord]; exact_mod_cast l),mul_zero,add_zero,cs i l]
   · rw [show c=_ from rfl,div_mul_cancel₀ _ ne,add_sub_cancel]
lemma span (j:ℕ) (hj:j+P.interpCost≤n*P.deg+1)
  (f:P.USec →ₗ[Qbar] Qbar)
  (bound : ∀ m:P.HMon n,v.abs (f (P.uMon m.1))≤1)
  (kill : ∀ t,P.At n t → (j:ℕ∞)≤t.order () x → f t=0):
  ∃ c:ℕ → Qbar,(∀ i,v.abs (c i)≤1) ∧ ∀ s,P.At n s →
   f s = ∑ i∈range j,coeff i (d.expansion n s)*c i:=by
 choose t ht wt eq using fun i ↦ h.interpolant d j hj
  (fun r ↦ if i=r then 1 else 0) (by intro r; split <;> simp)
 refine ⟨fun i ↦ f (t i),fun i ↦ (At.linear_le (ht i) f v zero_le_one bound).trans
  (le_trans (mul_le_of_le_one_left ((t i).l1_nonneg _) le_rfl) ((wt i).l1_le h.nonarch)),fun s hs ↦ ?_⟩
 let u := ∑ i∈range j,coeff i (d.expansion n s)•t i
 have hu:P.At n u:=Sec.pure_sum (fun i _ ↦ (ht i).smul _)
 have hi:(j:ℕ∞)≤(s-u).order () x:=by
  rw [← d.order n]
  refine nat_le_order _ _ fun i hi ↦ ?_
  rw [map_sub,map_sub,sub_eq_zero]
  simp [u,map_sum,fun r ↦ eq r i hi,hi]
 have:=kill _ (hs.sub hu) hi
 simpa only [map_sub,sub_eq_zero,u,map_sum,map_smul,smul_eq_mul] using this
lemma comparison (x y:P.Point) (k j:ℕ)
  (hs : P.At n s) (hw : P.WholeAt v s) (ord : ↑k ≤ s.order () y)
  (hj:j+P.interpCost≤n*P.deg)
  (f:P.USec →ₗ[Qbar] Qbar)
  (bound : ∀ m:P.HMon n,v.abs (f (P.uMon m.1))≤1)
  (kill : ∀ t,P.At n t → ↑(j+1:ℕ)≤t.order () x → f t=0):
  v.abs (f s)≤exp (- P.contact v x y*((k:ℝ)-j)):=by
 let l:=P.contact v x y
 have hl:0≤l:=P.contact_nonneg ..
 have g:GaussLB v s x l (k*l):=by
  intro ne
  rw [← hs.zeros_eq ne,ENat.natCast_le_natCast] at ord
  have he:P.cap v x y l=l:=by simp [cap,l]
  have lo:=P.le_gauss v s x y hl
  rw [he] at lo
  exact le_trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ord) hl).trans
   (le_add_of_nonneg_left ((P.root_nonneg_iff v ne).mpr hw))) lo
 obtain ⟨c,hc,eq⟩:=h.span (h.disk x) (j+1) (by omega) f bound kill
 rw [eq s hs]
 refine sum_induction _ (v.abs · ≤ _)
  (fun _ _ a b ↦ (NA.add h.nonarch ..).trans (max_le a b))
  (by rw [map_zero]; positivity) (fun i hi ↦ ?_)
 rw [map_mul]
 refine ((mul_le_of_le_one_right (v.abs.nonneg _) (hc i)).trans
  ((h.value (h.disk x) hs hl).mp g i)).trans ?_
 rw [exp_le_exp]
 have:(i:ℝ)≤j:=by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
 linarith [mul_le_mul_of_nonneg_right this hl]
end Sound
end CurveBSD.BSD.P2.Pencil
end
namespace CurveBSD
section
open MeasureTheory Set
open scoped ENNReal
namespace BSD.P2
namespace Guard
variable {F:Level} {P Q:Rx} {r:ℝ} {c:ℝ≥0∞} {p q:Profile} {A:Pole}
open Rx
section Depth
variable (v:Place F)
@[simp] lemma depth_none:depth v P none=P.x.down F v:=rfl
@[simp] lemma depth_some (x):depth v P (some x)=P.seam.down F x:=rfl
@[simp] lemma depth_zero (x):depth v 0 x=0:=by cases x <;> simp
@[simp] lemma depth_add (x):
  depth v (P+Q) x=depth v P x+depth v Q x:=by cases x <;> simp
@[simp] lemma depth_smul (x):depth v (r•P) x=r*depth v P x:=by cases x <;> simp
lemma depth_mono (h:P≤Q) (x):depth v P x≤depth v Q x:=by
 cases x with
 | none => exact Pole.down_mono P.x Q.x F v h.2.1
 | some x => exact Profile.down_mono F h.1 x
lemma depth_nonneg (hp:0≤P) (x):0≤depth v P x:=by simpa using depth_mono v hp x
@[simp] lemma depth_inf (x):
  depth v (P⊓Q) x=min (depth v P x) (depth v Q x):=by cases x <;> simp
end Depth
section Finite
variable (w:FPlace F)
variable (v:Place F) (O:Set F.Time)
@[simp] lemma weight_none:weight w v P none =
  index w*ENNReal.ofReal (P.x.down F v)/ENNReal.ofReal (period w):=rfl
@[simp] lemma weight_some (x):
  weight w v P (some x)=ENNReal.ofReal (P.seam.down F x):=rfl
lemma weight_mono (h:P≤Q) (x):weight w v P x≤weight w v Q x:=by
 have hh:=depth_mono v h x
 cases x with
 | none =>
   simp only [depth] at hh
   rw [weight,weight]
   gcongr (_*ENNReal.ofReal ?_/_)
 | some x => exact ENNReal.ofReal_le_ofReal hh
lemma weight_pos (x):0<weight w v P x ↔ 0<depth v P x:=by
 cases x <;> simp [ENNReal.div_pos_iff,index_ne_zero]
lemma weight_add (hp:0≤P) (hq:0≤Q) (x):
  weight w v (P+Q) x=weight w v P x+weight w v Q x:=by
 have h:=ENNReal.ofReal_add (depth_nonneg v hp x) (depth_nonneg v hq x)
 cases x <;> simp only [depth] at h <;> simp [h,mul_add,ENNReal.add_div]
lemma weight_smul (hr:0≤r) (x):
  weight w v (r•P) x=ENNReal.ofReal r*weight w v P x:=by
 cases x <;> simp [ENNReal.ofReal_mul hr,div_eq_mul_inv]
 ac_rfl
end Finite
section Arch
variable (w:IPlace F) (g:F.G)
lemma measurable_ray (z):Measurable (ray g P z):=by
 have:Measurable (fun t => P.seam.down F ⟨t,g⟩):=
  (P.seam.measurable_down F).comp ((TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => g) continuous_id continuous_const).measurable:Measurable (fun t => (⟨t,g⟩:F.Time)))
 unfold ray
 fun_prop
def archTest (P:Rx) (x y:Point F):ℝ≥0∞ :=
 ⨅ z∈uIoo (coord g x) (coord g y),archEval w g P z
end Arch
end Guard
end BSD.P2
end
namespace BSD.P2
open Set MeasureTheory
open scoped ENNReal
namespace Guard
variable {F:Level} {P Q P' Q':Rx} {a b c:ℝ≥0∞} {r s:ℝ}
section Common
variable (v:Place F) (S:Set F.Time)
def active (P:Rx):={x∈points S | 0<depth v P x}
lemma active_mono (h:P≤Q):active v S P⊆active v S Q:=
 fun _ hx => ⟨hx.1,hx.2.trans_le (depth_mono v h _)⟩
lemma active_smul (hr:0≤r):active v S (r•P)⊆active v S P:=
 fun _ hx => ⟨hx.1,pos_of_mul_pos_right (depth_smul v _ ▸ hx.2) hr⟩
end Common
section Finite
variable (w:FPlace F) (b:F.Time)
abbrev finPts (P:Rx):=active (b.g•Place.finite w) (orbit w b) P
def peak (Q:Rx) (x:Point F) := ⨆ y∈finPts w b Q,M w x y
def finCharge (P Q:Rx):ℝ≥0∞ :=
 ∑' x:points (orbit w b),weight w (b.g•Place.finite w) P x*peak w b Q x
lemma le_peak {y} (hy:y∈finPts w b Q) (x):M w x y≤peak w b Q x:=le_iSup₂_of_le y hy le_rfl
lemma peak_mono (h:finPts w b Q⊆finPts w b Q') (x):peak w b Q x≤peak w b Q' x:=
 iSup₂_le fun _ hy => le_peak w b (h hy) x
lemma finCharge_mono (hp:P≤P') (hq:Q≤Q'):
  finCharge w b P Q≤finCharge w b P' Q':=
 ENNReal.tsum_le_tsum fun _ => mul_le_mul' (weight_mono _ _ hp _)
  (peak_mono _ _ (active_mono _ _ hq) _)
lemma finCharge_smul (hr : 0 ≤ r) (hs : 0 ≤ s) :
  finCharge w b (r•P) (s•Q)≤ENNReal.ofReal r*finCharge w b P Q:=by
 unfold finCharge
 rw [← ENNReal.tsum_mul_left]
 refine ENNReal.tsum_le_tsum fun x => ?_
 rw [weight_smul _ _ hr, ← mul_assoc]
 exact mul_le_mul' le_rfl (peak_mono _ _ (active_smul _ _ hs) _)
lemma finCharge_pos:0<finCharge w b P Q ↔
  (finPts w b P).Nonempty∧(finPts w b Q).Nonempty:=by
 rw [finCharge,pos_iff_ne_zero,Ne,ENNReal.tsum_eq_zero,not_forall]
 simp only [← Ne.eq_def, ← pos_iff_ne_zero,ENNReal.mul_pos_iff,peak,lt_iSup_iff,weight_pos]
 exact ⟨fun ⟨⟨x,hx⟩,px,y,hy,_⟩ => ⟨⟨x,hx,px⟩,y,hy⟩,
  fun ⟨⟨x,hx,px⟩,y,hy⟩ => ⟨⟨x,hx⟩,px,y,hy,M_pos ..⟩⟩
end Finite
section Arch
variable (w:IPlace F) (g:F.G)
abbrev archPts (P:Rx):=active (g•Place.infinite w) (chart w g) P
structure Splits (P Q:Rx) (f:ℝ → ℝ):Prop where
 lip:LipschitzWith 1 f
 left ⦃x⦄:x∈archPts w g P → 0<f (coord g x)
 right ⦃y⦄:y∈archPts w g Q → f (coord g y)<0
def meter (f:ℝ → ℝ) (P:Rx) (k:F.G) (t:ℝ):ℝ≥0∞ :=
 ENNReal.ofReal (P.seam.down F ⟨t,k⟩)/ENNReal.ofReal |f (coord g (some ⟨t,k⟩))|
def archCharge (f:ℝ → ℝ) (P:Rx):ℝ≥0∞ :=
 ENNReal.ofReal (P.x.down F (g•Place.infinite w))/ENNReal.ofReal |f 0| +
  ((∫⁻ t,meter g f P g t)+(∫⁻ t,meter g f P (g*w.conjOver ℚ) t))/2
variable {f:ℝ → ℝ}
lemma measurable_meter (hf:Continuous f) (k:F.G):Measurable (meter g f P k):=by
 have a:Measurable (fun t => P.seam.down F ⟨t,k⟩):=
  (P.seam.measurable_down F).comp ((TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => k) continuous_id continuous_const).measurable:Measurable (fun t => (⟨t,k⟩:F.Time)))
 have b:Continuous (fun t => coord g (some (⟨t,k⟩:F.Time))):=by
  by_cases e:k=g <;> simp only [coord,e, ↓reduceIte] <;> fun_prop
 exact a.ennreal_ofReal.div (hf.comp b).abs.measurable.ennreal_ofReal
lemma archCharge_neg:archCharge w g (-f) P=archCharge w g f P:=by
 simp [archCharge,meter]
lemma archCharge_mono (h:P≤Q):archCharge w g f P≤archCharge w g f Q:= add_le_add

  (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
   (depth_mono _ h none)) _)
  (ENNReal.div_le_div_right (add_le_add
   (lintegral_mono fun _ => ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
    (Profile.down_mono F (show P.seam≤Q.seam from h.1) _)) _)
   (lintegral_mono fun _ => ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
    (Profile.down_mono F (show P.seam≤Q.seam from h.1) _)) _)) _)
lemma meter_smul (hr:0≤r) (k t):
  meter g f (r•P) k t=ENNReal.ofReal r*meter g f P k t:=by
 simp [meter,ENNReal.ofReal_mul hr,div_eq_mul_inv,mul_assoc]
lemma archCharge_smul (hf:Continuous f) (hr:0≤r):
  archCharge w g f (r•P)=ENNReal.ofReal r*archCharge w g f P:=by
 simp only [archCharge,meter_smul _ hr,Rx.x_smul,Pole.down_smul,
  ENNReal.ofReal_mul hr,lintegral_const_mul _ (measurable_meter _ hf _),div_eq_mul_inv]
 ring
lemma meter_add (hp:0≤P) (hq:0≤Q) (k t):
  meter g f (P+Q) k t=meter g f P k t+meter g f Q k t:=by
 rw [meter,meter,meter,Rx.seam_add,Profile.down_add,
  ENNReal.ofReal_add,ENNReal.add_div]
 · exact Profile.down_mono F (show 0≤P.seam from hp.1) _
 · exact Profile.down_mono F (show 0≤Q.seam from hq.1) _
lemma archCharge_add (hf:Continuous f) (hp:0≤P) (hq:0≤Q):
  archCharge w g f (P+Q)=archCharge w g f P+archCharge w g f Q:=by
 unfold archCharge
 rw [Rx.x_add,Pole.down_add,ENNReal.ofReal_add]
 · simp only [meter_add _ hp hq,lintegral_add_left (measurable_meter _ hf _),ENNReal.add_div]
   ac_rfl
 · exact depth_nonneg _ hp none
 · exact depth_nonneg _ hq none
variable {w g}
lemma Splits.symm (h:Splits w g P Q f):Splits w g Q P (-f):=
 ⟨h.lip.neg,fun _ hx => neg_pos.mpr (h.right hx),fun _ hy => neg_neg_of_pos (h.left hy)⟩
lemma Splits.mono (h:Splits w g P Q f)
  (hl:archPts w g P'⊆archPts w g P) (hr:archPts w g Q'⊆archPts w g Q):
  Splits w g P' Q' f:=⟨h.lip,fun _ hx => h.left (hl hx),fun _ hy => h.right (hr hy)⟩
end Arch
section Combined
def Budget {F:Level} (w:Place F) (P Q:Rx) (c:ℝ≥0∞):Prop:=
 match w with
 | .finite w => ∀ z,finCharge w z P Q+finCharge w z Q P≤c
 | .infinite w => ∀ g,(archPts w g P).Nonempty → (archPts w g Q).Nonempty →
    ∃ f,Splits w g P Q f∧archCharge w g f P+archCharge w g f Q≤c
def Charges {F:Level} (w:Place F) (P Q:Rx) (a b:ℝ≥0∞):Prop:=
 match w with
 | .finite w => ∀ z,finCharge w z P Q≤a∧finCharge w z Q P≤b
 | .infinite w => ∀ g,(archPts w g P).Nonempty → (archPts w g Q).Nonempty →
    ∃ f,Splits w g P Q f∧archCharge w g f P≤a∧archCharge w g f Q≤b
def Unmixed {F:Level} (w:Place F) (P Q:Rx):Prop:=
 match w with
 | .finite w => ∀ z,(finPts w z P).Nonempty → ¬ (finPts w z Q).Nonempty
 | .infinite w => ∀ g,(archPts w g P).Nonempty → ¬ (archPts w g Q).Nonempty
variable {w:Place F}
lemma Budget.symm (h:Budget w P Q c):Budget w Q P c:=by
 cases w with
 | finite => exact fun z => (add_comm _ _).trans_le (h z)
 | infinite w =>
   intro g hq hp
   obtain ⟨f,hf,hc⟩:=h g hp hq
   exact ⟨-f,hf.symm,by rwa [archCharge_neg,archCharge_neg,add_comm]⟩
lemma Budget.mono (h:Budget w P Q c) (hl:P'≤P) (hr:Q'≤Q):
  Budget w P' Q' c:=by
 cases w with
 | finite =>
   exact fun z => le_trans (add_le_add (finCharge_mono _ z hl hr)
    (finCharge_mono _ z hr hl)) (h z)
 | infinite w =>
   intro g hp hq
   obtain ⟨f,hf,hc⟩:=h g (hp.mono (active_mono _ _ hl)) (hq.mono (active_mono _ _ hr))
   exact ⟨f,hf.mono (active_mono _ _ hl) (active_mono _ _ hr),le_trans
    (add_le_add (archCharge_mono _ _ hl) (archCharge_mono _ _ hr)) hc⟩
lemma Charges.budget (h:Charges w P Q a b) (hc:a+b≤c):Budget w P Q c:=by
 cases w with
 | finite => exact fun z => le_trans (add_le_add (h z).1 (h z).2) hc
 | infinite =>
   intro g hp hq
   obtain ⟨f,hf,hl,hr⟩:=h g hp hq
   exact ⟨f,hf,le_trans (add_le_add hl hr) hc⟩
lemma Charges.smul (h : Charges w P Q a b) (hr : 0 ≤ r) (hs : 0 ≤ s) :
  Charges w (r•P) (s•Q) (ENNReal.ofReal r*a) (ENNReal.ofReal s*b):=by
 cases w with
 | finite =>
   exact fun z => ⟨(finCharge_smul _ _ hr hs).trans (mul_le_mul' le_rfl (h z).1),
    (finCharge_smul _ _ hs hr).trans (mul_le_mul' le_rfl (h z).2)⟩
 | infinite =>
   intro g hp hq
   obtain ⟨f,hf,hl,hq⟩:=h g (hp.mono (active_smul _ _ hr)) (hq.mono (active_smul _ _ hs))
   exact ⟨f,hf.mono (active_smul _ _ hr) (active_smul _ _ hs),
    by rw [archCharge_smul _ _ hf.lip.continuous hr]; exact mul_le_mul' le_rfl hl,
    by rw [archCharge_smul _ _ hf.lip.continuous hs]; exact mul_le_mul' le_rfl hq⟩
end Combined
end Guard
end CurveBSD.BSD.P2
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open Finset CategoryTheory CategoryTheory Limits
open scoped Classical
namespace BSD.P2.Detection
open H SharedCat
variable {A:Arith} {X Y:A.C}
lemma deg_yield [Neutral X] (f:X ⟶ Y) [Epi (A.η.map f)]:0≤deg Y:=by
 apply (deg_nonneg_of_epi (factorThruImageSubobject f)).trans
 apply deg_le_of_mono (imageSubobject f).arrow
 rw [← size_liftCut,← pushCut_top,pushCut_top_of_epi,size_top]; rfl
lemma red_bounds (d:Depth A) [Neutral X] [Bundle Y] (f:X ⟶ Y)
  {Q:A.C} [Neutral Q] (q:Q ⟶ Y) [Epi (A.η.map q)]:
  let m:=size (imageSubobject (d.redMap f))
  let r:=size (pushCut f ⊤)
  m ≤ r * d.cost ∧ r * d.cost ≤ m + deg Y := by
 let I:=imageSubobject f
 let U:=liftCut I
 have h:I.push (d.π _)≤d.spec U:=Subobject.push_mono _ (le_sat_liftCut _)
 rw [d.redMap_image,pushCut_top]
 dsimp only
 rw [← d.size_spec (rational_liftCut _)]
 refine ⟨size_mono h, ?_⟩
 have he:=Depth.loss_le I d
 rw [dirDist_eq_size_sup_sub,sup_eq_left.mpr h] at he
 have h1 : 0 ≤ subdeg I := deg_nonneg_of_epi (factorThruImageSubobject f)
 have h2:cutDeg U≤deg Y:=by
  rw [← sub_nonneg]
  change 0≤deg Y-subdeg (sat U)
  rw [← deg_quot]
  refine @deg_yield _ _ _ _ (q ≫ (sat U).proj) ?_
  rw [Functor.map_comp]; infer_instance
 exact sub_le_iff_le_add'.mp (he.trans ((sub_le_self _ h1).trans h2))
private lemma compare_images (d e:Depth A) [Neutral X] [Bundle Y] (f:X ⟶ Y)
  {Q:A.C} [Neutral Q] (q:Q ⟶ Y) [Epi (A.η.map q)]:
  size (imageSubobject (d.redMap f))*e.cost ≤
   (size (imageSubobject (e.redMap f))+deg Y)*d.cost:=by
 apply (mul_le_mul_of_nonneg_right (red_bounds d f q).1 e.cost_nonneg).trans
 rw [mul_right_comm]
 exact mul_le_mul_of_nonneg_right (red_bounds e f q).2 d.cost_nonneg
private lemma image_via [Torsion Y] (f:X ⟶ Y) {P:A.C} [Torsion P] (g:X ⟶ P) (h:P ⟶ Y)
  (he:f=g ≫ h):
  size (imageSubobject f)≤deg P:=by
 rw [he]; apply (size_mono (imageSubobject_comp_le g h)).trans
 rw [size_eq_subdeg]
 exact deg_le_of_epi (factorThruImageSubobject h)
  ((Torsion.mass_zero inferInstance).trans (Torsion.mass_zero inferInstance).symm)
private lemma image_diag [Torsion Y] (f:X ⟶ Y) {P:A.C} (g:X ⟶ P) (h:P ⟶ Y)
  [Epi g] [Mono h] (he:f=g ≫ h):
  size (imageSubobject f)=deg P:=by
 rw [he,Subobject.image_comp_epi,size_eq_subdeg,imageSubobject_mono,subdeg_mk]
variable {I:Type} [Fintype I] {U V:I → A.C}
private lemma matrix_diag (f : ∀ i j,U i ⟶ V j) (h : ∀ i j,i≠j → f i j=0):
  biproduct.matrix f =
   biproduct.map (fun i => factorThruImageSubobject (f i i)) ≫
   biproduct.map (fun i => (imageSubobject (f i i)).arrow):=by
 apply biproduct.hom_ext; intro j
 apply biproduct.hom_ext'; intro i
 rw [biproduct.matrix_π,biproduct.ι_desc,Category.assoc,biproduct.map_π,
  biproduct.map_π_assoc,imageSubobject_arrow_comp]
 by_cases e:i=j
 · subst i; simp
 · simp [e,h i j e]
private lemma matrix_factor (f : ∀ i j,U i ⟶ V j)
  {K:Type} [Fintype K] {Z:K → A.C}
  (l : ∀ i k,U i ⟶ Z k) (r : ∀ k j,Z k ⟶ V j)
  (h : ∀ i j,f i j = ∑ k,l i k ≫ r k j):
  biproduct.matrix f=biproduct.matrix l ≫ biproduct.matrix r:=by
 apply biproduct.hom_ext; intro j
 apply biproduct.hom_ext'; intro i
 rw [biproduct.matrix_π,biproduct.ι_desc,Category.assoc,biproduct.ι_matrix_assoc,
  biproduct.matrix_π,biproduct.lift_desc,h]
variable (d:Depth A)
private def changeRed (X:I → A.C):d.red (⨁ X) ≅ ⨁ (fun i => d.red (X i)):=
 d.R.mapBiproduct X
private lemma red_matrix (f : ∀ i j,U i ⟶ V j):
  d.redMap (biproduct.matrix f) =
   (changeRed d U).hom ≫ biproduct.matrix (fun i j => d.redMap (f i j)) ≫
    (changeRed d V).inv:=by
 rw [← Iso.inv_comp_eq, ← cancel_mono (changeRed d V).hom,Category.assoc,
  Category.assoc,Iso.inv_hom_id,Category.comp_id]
 change (biproduct.desc fun i => d.redMap (biproduct.ι U i)) ≫
   d.redMap (biproduct.matrix f) ≫
   (biproduct.lift fun j => d.redMap (biproduct.π V j))=_
 apply biproduct.hom_ext; intro j
 apply biproduct.hom_ext'; intro i
 rw [Category.assoc,Category.assoc,biproduct.lift_π,biproduct.ι_desc_assoc,
  ← d.redMap_comp,← d.redMap_comp,biproduct.matrix_π,biproduct.ι_desc,
  biproduct.matrix_π,biproduct.ι_desc]
private lemma red_matrix_diag (f : ∀ i j,U i ⟶ V j)
  (h : ∀ i j,i≠j → d.redMap (f i j)=0):
  size (imageSubobject (d.redMap (biproduct.matrix f))) =
   ∑ i,size (imageSubobject (d.redMap (f i i))):=by
 let m:=fun i j => d.redMap (f i j)
 rw [image_diag _ ((changeRed d U).hom ≫
   biproduct.map (fun i => factorThruImageSubobject (m i i)))
   (biproduct.map (fun i => (imageSubobject (m i i)).arrow) ≫
    (changeRed d V).inv) ?_,deg_biproduct]
 · refine sum_congr rfl fun i _ => (size_eq_subdeg _).symm
 · rw [red_matrix,matrix_diag m h]; simp only [Category.assoc]
private lemma red_matrix_factor (f : ∀ i j,U i ⟶ V j)
  {B:ℕ} {Z:A.C} [Bundle Z]
  (l : ∀ i,Fin B → (d.red (U i) ⟶ d.red Z))
  (r:Fin B → ∀ j,d.red Z ⟶ d.red (V j))
  (h : ∀ i j,d.redMap (f i j) = ∑ k,l i k ≫ r k j):
  size (imageSubobject (d.redMap (biproduct.matrix f))) ≤
   B*(P2.H.mass Z*d.cost):=by
 apply (image_via _ ((changeRed d U).hom ≫ biproduct.matrix l)
  (biproduct.matrix r ≫ (changeRed d V).inv) ?_).trans
 · simp [deg_biproduct,d.deg_red]
 · rw [red_matrix,matrix_factor _ l r h]; simp only [Category.assoc]
lemma bus (e:Depth A) [∀ i,Neutral (U i)] [∀ j,Bundle (V j)]
  (f : ∀ i j,U i ⟶ V j) (hd : ∀ i j,i≠j → d.redMap (f i j)=0)
  {Q:I → A.C} [∀ i,Neutral (Q i)] (q : ∀ i,Q i ⟶ V i) [∀ i,Epi (A.η.map (q i))]
  {B:ℕ} {Z:A.C} [Bundle Z]
  (l : ∀ i,Fin B → (e.red (U i) ⟶ e.red Z))
  (r:Fin B → ∀ j,e.red Z ⟶ e.red (V j))
  (h : ∀ i j,e.redMap (f i j) = ∑ k,l i k ≫ r k j):
  (∑ i,size (imageSubobject (d.redMap (f i i))))*e.cost ≤
   (B*(P2.H.mass Z*e.cost) + ∑ j,deg (V j))*d.cost:=by
 rw [← red_matrix_diag d f hd, ← deg_biproduct]
 have:Epi (A.η.map (biproduct.map q)):=by
  constructor; intro R f g eq
  rw [← cancel_epi (A.η.mapBiproduct V).inv]
  apply biproduct.hom_ext'; intro i
  change biproduct.ι _ i ≫ biproduct.desc (fun j => A.η.map (biproduct.ι V j)) ≫ f =
   biproduct.ι _ i ≫ biproduct.desc (fun j => A.η.map (biproduct.ι V j)) ≫ g
  rw [biproduct.ι_desc_assoc,biproduct.ι_desc_assoc,← cancel_epi (A.η.map (q i)),
   ← Functor.map_comp_assoc,← Functor.map_comp_assoc,← biproduct.ι_map,
   Functor.map_comp,Category.assoc,Category.assoc,eq]
 apply (compare_images d e _ (biproduct.map q)).trans
 exact mul_le_mul_of_nonneg_right
  (add_le_add (red_matrix_factor e f l r h) le_rfl) d.cost_nonneg
end BSD.P2.Detection
end CurveBSD
end
namespace CurveBSD.BSD.H.Restrict
open H2 CAT SharedCat ProbabilityTheory
open scoped BigOperators
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
structure Twin (A:Body X wt) (B:Body Y wt) where
 lift:A.C → B.C
 lift_zero:lift 0=0
 dist_lift (c d):dist (lift c) (lift d)=dist c d
 loc (v c d):dist (B.R v (lift c)) (B.R v (lift d))=dist (A.R v c) (A.R v d)
 height (c):B.h (lift c)≤A.h c
 prox (s:Finset V) {c z} (hc:Bound 0 c) (hz:Bound 0 z):
  B.mini s (lift c) (lift z)=lift (A.mini s c z)
 mass:H2.mass B.C=1
 dyadic (k:ℕ) : ∃ g:(Fin (2^k) → A.C) → B.C,
  (∀ c,g (fun _ => c)=lift c) ∧
  (∀ c,disp 0 (g c)=gaussianReal 0 (dist 0 (g c)^2).toNNReal) ∧
  (∀ c d,dist (g c) (g d)^2=𝔼 i,dist (c i) (d i)^2)
namespace Twin
@[simp] theorem rewrite2480L44p1:BsdAux.TypeOf (@lift_zero) := @lift_zero
@[simp] theorem rewrite2480L44p2:BsdAux.TypeOf (@dist_lift) := @dist_lift
variable {A:Body X wt} {B:Body Y wt} (T:Twin A B)
structure Fan (k:ℕ) where
 g:(Fin (2^k) → A.C) → B.C
 diag (c):g (fun _ => c)=T.lift c
 gaussian (c):disp 0 (g c)=gaussianReal 0 (dist 0 (g c)^2).toNNReal
 isom (c d):dist (g c) (g d)^2=𝔼 i,dist (c i) (d i)^2
lemma fan (k):Nonempty (T.Fan k):=
 let ⟨_,d,g,i⟩:=T.dyadic k
 ⟨⟨_,d,g,i⟩⟩
namespace Fan
variable {T} {k:ℕ} (F:T.Fan k)
lemma norm_sq (c):dist 0 (F.g c)^2=𝔼 i,dist 0 (c i)^2:=by
 simpa [F.diag] using F.isom (fun _ => 0) c
lemma g_scale (t:ℝ) (c:Fin (2^k) → A.C):
  F.g (fun i => scale t (c i))=scale t (F.g c):=by
 have ray:Ray (fun s => F.g (fun i => scale s (c i))) (dist 0 (F.g c)):=by
  intro u v hu hv
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [F.isom,mul_pow,F.norm_sq,Finset.mul_expect]
  simp only [ray_scale _ hu hv,mul_pow]
 simpa using ray.eq_scale (by simp [F.diag]) (le_max_right t 0)
lemma g_plus (c d:Fin (2^k) → A.C):
  F.g (fun i => plus (c i) (d i))=plus (F.g c) (F.g d):=by
 simp only [plus,mid,F.g_scale]
 congr 1
 have h:(1/2:ℝ)∈Set.Icc 0 1:=by constructor <;> norm_num
 refine IsMix.eq_mix ⟨?_, ?_⟩ h
 · apply le_of_eq
   apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
   rw [F.isom,mul_pow,F.isom,Finset.mul_expect]
   simp only [(isMix_mix h _ _).left,mul_pow]
 · apply le_of_eq
   apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr h.2) dist_nonneg)).mp
   rw [F.isom,mul_pow,F.isom,Finset.mul_expect]
   simp only [(isMix_mix h _ _).right,mul_pow]
end Fan
lemma lift_scale (t:ℝ) (c):T.lift (scale t c)=scale t (T.lift c):=by
 obtain ⟨F⟩:=T.fan 0
 rw [← F.diag (scale ..), ← F.diag c, ← F.g_scale]
lemma lift_plus (c d):T.lift (plus c d)=plus (T.lift c) (T.lift d):=by
 obtain ⟨F⟩:=T.fan 0
 rw [← F.diag (plus ..), ← F.diag c, ← F.diag d, ← F.g_plus]
@[simp] lemma norm_lift (c):dist 0 (T.lift c)=dist 0 c:=by
 simpa using T.dist_lift 0 c
lemma gaussian (c):
  disp 0 (T.lift c)=gaussianReal 0 (dist 0 c^2).toNNReal:=by
 obtain ⟨F⟩:=T.fan 0
 rw [← F.diag c,F.gaussian,F.diag,T.norm_lift]
end Twin
end CurveBSD.BSD.H.Restrict
end
