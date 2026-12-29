import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D043
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D042
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D041
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Provided by B072Lower
-- Provided by B072Lower
-- Provided by B071Letting
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas NSA.Pin21 NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NSA.Lift Filter
namespace Deck
variable {plain:Bool} {z:Plates plain} [HIdx z.L] (t:Deck z)
set_option synthInstance.maxSize 2048 in
abbrev span:=t.s.m z.n
set_option synthInstance.maxSize 2048 in
lemma weight_nonneg (a:Stencil) (i:a.I):0≤ t.weight a i:=by
 unfold weight
 have h:=t.density_bounds a i
 rw [← z.G.res_zero]
 exact (Scale.res_le_iff z.G.mod_zero (B35.down z.G.mod_one h.1 h.2)).mpr (AlmostLE.of_le h.1)
set_option synthInstance.maxSize 2048 in
private lemma density_sum_std {L:Type} [Fintype L] [Nonempty L]
   (n:ℕ) [Fintype (Fin n)] (b:L→ ℕ) (h: ∀ k,b k< n):
   (∑ i:Fin n,(∑ k,if b k= i then (1:ℝ) else 0)/ Fintype.card L)= 1:=by
 rw [← Finset.sum_div,div_eq_one_iff_eq (by positivity),Finset.sum_comm]
 suffices ∀ k,(∑ i:Fin n,if b k= i then (1:ℝ) else 0)= 1 by simp [this]
 intro k
 rw [Finset.sum_eq_single (⟨b k,h k⟩:Fin n)]
 · simp
 · intros; split; exact False.elim (by simp_all)
   rfl
 · simp
set_option maxHeartbeats 500000 in
private lemma buttonRep62 {j:Stage} {L:Obj.{0}} {w:Line L} {button:Button}
  {A:Sample→Type} {T:∀ i,A i→ℕ} {V:Sample→ℕ→Bool}
  (u:Rep j L A) (v:Rep j w T) (b:Rep j button V):
  Rep j (select w button) (fun i x=>V i (T i x)):=by
 unfold select
 simp only [Pin21.Image.pick,Pin21.ad,Pin21.extend,Pin21.start]
 have e1:=models_push Unit (fun _=>Type) (fixed Type) Prog.empty L (fun _=>()) A (models_empty (j:=j)) u
 have e2:=models_push (Σ _:Unit,Type) (fun x=>x.2→ℕ) (Line L) _ w _ T e1 v
 have e3:=models_push _ (fun _=>ℕ→Bool) Button _ button _ V e2 b
 exact rep_read _ _ _ _ _ _ _ e3
private theorem repImage62 {Γ:Type 1} {C:Context Γ} {j:Stage} {s:Sample→Γ}
  {I:NSA.Obj.{0}} {d:Pin21.Image C I} {f:∀t,d.ty t}
  (h:C.valid j s):Rep j (d.pick f) (fun i=>f (s i)):=
 rep_read _ _ _ _ _ _ s (C.sound h)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
private lemma densityRep62 {j:Stage} {L:Obj.{0}} [HIdx L] {w:Pas.Swatch L}
  {A:Sample→Type} {T:∀ i,A i→Bool} {F:∀ i,Fintype (A i)} {D:∀ i,DecidableEq (A i)}
  (u:Rep j L A) (v:Rep j w T) (f:Rep j (idxFin (I:=L)) F) (d:Rep j (idxDec (I:=L)) D):
  Rep j (density w) (fun i=>letI:=F i; (∑ x,if T i x then (1:ℝ) else 0)/ Fintype.card (A i)):=by
 let C:=ad (ad (ad (ad start L) w) (idxFin (I:=L))) (idxDec (I:=L))
 have m:C.valid j (fun i=>⟨⟨⟨⟨(),A i⟩,T i⟩,F i⟩,D i⟩):=⟨⟨⟨⟨rfl,u⟩,v⟩,f⟩,d⟩
 unfold density
 refine repImage62 (C:=C) (s:=fun i=>⟨⟨⟨⟨(),A i⟩,T i⟩,F i⟩,D i⟩) ?_
 exact m
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 725000 in
lemma weight_sum (a:Stencil) [z.G.Small a.I]:
  Scale.sum (t.weight a)= 1:=by
 unfold weight
 rw [Scale.sum_res (densityPlot72 t a) (fun i=>B35.down z.G.mod_one
  (t.density_bounds a i).1 (t.density_bounds a i).2),← z.G.res_one]
 apply congrArg
 let W:=ad (ad (ad (ad start z.L) t.index) a.bucket) a.n
 let C:=ad (ad W (idxFin (I:=z.L))) (idxDec (I:=z.L))
 obtain ⟨j,s,g⟩:=C.ok
 have u:=g.1.1.1.1.1.2
 have v:=g.1.1.1.1.2
 have b:=g.1.1.1.2
 have n:=g.1.1.2
 have d:=g.1.2
 have e:=g.2
 have zf:=rep_hfin n
 have fi:∀ k,Finite (Fin (s k).1.1.2):=fun _=>inferInstance
 have ne:Nonempty z.L:=z.nonempty
 have bound:∀ i:z.L,a.bucket (t.index i)<a.n:=fun i=>a.bound _
 have ev:=(tr_all _ _ (fun i:z.L=>a.bucket (t.index i)<a.n)
  (fun k i=>(s k).1.1.1.2 ((s k).1.1.1.1.2 i)<(s k).1.1.2) u (by
   intro i r I h
   have q:=rep_ieval (u.reidx r) (rep_std r.stage ℕ) (v.reidx r) h
   exact plt (rep_ieval (rep_std r.stage ℕ) (rep_std r.stage ℕ) (b.reidx r) q) (n.reidx r))).mp bound
 let D (k) (i:Fin (s k).1.1.2):ℝ:=
  letI:Fintype (s k).1.1.1.1.1.2:=(s k).1.2
  (∑ x,if (s k).1.1.1.2 ((s k).1.1.1.1.2 x)=i.val then (1:ℝ) else 0)/
   Fintype.card (s k).1.1.1.1.1.2
 have val:=rep_heval zf (HMeasure.rep_count zf (HFinset.rep_allS zf
   (inferInstance:HFinite a.I).out fi)) (fun i=>density (t.tile a i)) D (by
  intro i r I p
  have btn:Rep r.stage (a.switch i) (fun k x=>decide ((s (r k)).1.1.1.2 x= (I k).val)):=
   rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty (b.reidx r)) (n.reidx r)) p)
  have c:=buttonRep62 (u.reidx r) (v.reidx r) btn
  have t1:=densityRep62 (u.reidx r) c (d.reidx r) (e.reidx r)
  simpa only [D,decide_eq_true_eq] using t1)
 apply (val.eq_iff (po _)).mpr
 filter_upwards [ev,(tr_nonempty _ _ u).mp ne] with k h y
 letI:Fintype (s k).1.1.1.1.1.2:=(s k).1.2
 letI:Nonempty (s k).1.1.1.1.1.2:=y
 rw [FMeasure.eval_count]
 exact @density_sum_std _ _ y _ (Fintype.ofFinite _)
  (fun x=>(s k).1.1.1.2 ((s k).1.1.1.1.2 x)) h
set_option synthInstance.maxSize 2048 in
abbrev spanNorm:=((t.span:(fixed ℝ))+1)/ z.n
set_option synthInstance.maxSize 2048 in
lemma norm_mod:z.G.Mod t.spanNorm:=by
 have n1:(1:Hy ℝ)≤z.n:=by
  rw [← hnatCast_one]
  exact (hnatCast_le (α:=ℝ)).mpr (by
   have p:=z.n_pos
   obtain ⟨j,N,x⟩:=exists_rep_hy z.n
   exact (ple (po _) x).mpr (((plt (pz _) x).mp p).mono fun _ v=>v))
 have nn:(0:Hy ℝ)≤t.span:=by
  rw [← hnatCast_zero]
  obtain ⟨j,N,x⟩:=exists_rep_hy t.span
  exact (hnatCast_le (α:=ℝ)).mpr ((ple (pz _) x).mpr (.of_forall fun _=>Nat.zero_le _))
 refine B35.down ((t.live.mod.2.2.mono (dG72 z)).add (z.G.mod_one.add z.G.mod_one)) (div_nonneg (add_nonneg nn zero_le_one) z.on_n.1.le) ?_
 rw [spanNorm,div_le_iff₀ z.on_n.1]
 unfold span
 linarith only [n1,(t.s.m_bounds z.n).2]
variable (p:Profile t.span) {n:(fixed ℕ)} (hn:0< n)
set_option synthInstance.maxSize 2048 in
lemma mu_width (i:HFin n):
  (t.out (p.high hn) i).mu- (t.out (p.low hn) i).mu≤ t.spanNorm/ n:=by
 unfold out cut Slot.mu Slot.ell
 rw [z.notch_t,z.notch_t,z.notch_I,z.notch_I, ← sub_mul]
 have hw:=p.width hn i
 have npos:0< (n:(fixed ℝ)):=by rw [← hnatCast_zero];exact (hnatCast_lt (α:=ℝ)).mpr hn
 have sn:(0:Hy ℝ)≤(t.span:Hy ℝ)+1:=by
  apply add_nonneg _ zero_le_one
  rw [← hnatCast_zero]
  obtain ⟨j,N,x⟩:=exists_rep_hy t.span
  exact (hnatCast_le (α:=ℝ)).mpr ((ple (pz _) x).mpr (.of_forall fun _=>Nat.zero_le _))
 have pos:0≤ t.spanNorm/ n:=
  div_nonneg (div_nonneg sn z.on_n.1.le) npos.le
 apply le_trans _ (show t.spanNorm/ n* t.s.I.ell≤ t.spanNorm/ n by
  exact mul_le_of_le_one_right pos t.s.ell_lt.le)
 apply mul_le_mul_of_nonneg_right _ t.s.ell_pos.le
 rw [sub_le_iff_le_add, ← min_add_add_left]
 apply min_le_min (by simpa using pos)
 rw [spanNorm,div_right_comm _ (z.n:(fixed ℝ)), ← add_div, ← max_add_add_left]
 exact div_le_div_of_nonneg_right
  (max_le_max (hw.trans_eq (add_comm ..))
   (le_add_of_nonneg_left (div_nonneg sn npos.le)))
  z.on_n.1.le
variable [Pages z]
set_option synthInstance.maxSize 2048 in
omit [Pages z] in
lemma legal_vol_row (a:Stencil):
  Legal (fun i=> (z.B* z.unit)* z.G.res (t.out a i).mu* t.weight a i):=
 legal_fun fun I _ h=>(Scale.legal_mul.map
  ((Scale.legal_mul.map (legal_auto (z.B*z.unit) I)).app ((t.legal_out_mu a).map h))).app
   ((t.legal_weight a).map h)
set_option synthInstance.maxSize 2048 in
lemma width [z.G.Small (p.low hn).I] [z.G.Small (p.high hn).I] (mod:z.G.Mod n)
   (hz:Thin z):
   t.vol (p.high hn)- t.vol (p.low hn)≤
    (z.B* z.unit)* (z.G.res t.spanNorm/ z.G.res n):=by
 rw [t.vol_formula _ hz,t.vol_formula _ hz]
 refine le_trans (Scale.sum_sub (t.legal_vol_row (p.high hn)) (t.legal_vol_row (p.low hn))).ge ?_
 let c:=(z.B* z.unit)* (z.G.res t.spanNorm/ z.G.res n)
 have e:Scale.sum (fun i=> c* t.weight (p.high hn) i)= c:=by
   rw [Scale.sum_mul c (t.legal_weight _),t.weight_sum,mul_one]
 refine le_trans (Scale.sum_mono ?_ (legal_fun fun I _ h=>
   (Scale.legal_mul.map (legal_auto c I)).app ((t.legal_weight (p.high hn)).map h)) ?_) e.le
 · exact legal_fun fun _ _ h=>(Scale.legal_sub.map
    ((t.legal_vol_row (p.high hn)).map h)).app ((t.legal_vol_row (p.low hn)).map h)
 · intro i
   rw [show t.weight (p.low hn) i= t.weight (p.high hn) i from rfl,
    ← sub_mul, ← mul_sub]
   apply mul_le_mul_of_nonneg_right _ (t.weight_nonneg ..)
   apply mul_le_mul_of_nonneg_left _
    (mul_nonneg z.B_pos.le z.unit_nonneg)
   have g:z.Live (t.out (p.high hn) i):=t.cut_live _
   have f:z.Live (t.out (p.low hn) i):=t.cut_live _
   have n1:(1:(fixed ℝ))≤ n:=by
    rw [← hnatCast_one]
    obtain ⟨j,N,x⟩:=exists_rep_hy n
    exact (hnatCast_le (α:=ℝ)).mpr ((ple (po _) x).mpr (((plt (pz _) x).mp hn).mono fun _ v=>v))
   have aux {x y c:(fixed ℝ)} (hx:z.G.Mod x) (hy:z.G.Mod y) (hc:z.G.Mod c)
     (h:x-y≤ c/ n):z.G.res x- z.G.res y≤ z.G.res c/ z.G.res n:=by
    have k:¬z.G.Tiny n:=by
     intro v
     exact v (Grow.of_abs_le (by rw [abs_one];exact n1.trans (le_abs_self _)))
    have q:z.G.Mod (c/n):=by rw [div_eq_mul_inv];exact hc.mul (Scale.mod_inv_of_nontiny k)
    rw [← Scale.res_sub hx hy, ← Scale.res_div hc mod k]
    exact (Scale.res_le_iff (hx.sub hy) q).mpr (AlmostLE.of_le h)
   exact aux (g.mu.2.mono (dG72 z)) (f.mu.2.mono (dG72 z)) t.norm_mod (t.mu_width p hn i)
set_option synthInstance.maxSize 2048 in
private lemma big {G:Scale} (x:G.R):
  ∃ n:(fixed ℕ),0< n∧ G.Mod n∧ x≤ G.res n:=by
 obtain ⟨n,hn,l,u⟩: ∃ n:(fixed ℕ),0< n∧ x.val≤ n∧ (n:(fixed ℝ))≤ max x.val 1+ 1:=by
  generalize x.val= y
  refine (ask (ad start y) _).use ?_
  rintro ⟨_,y⟩
  exact ⟨_,Nat.ceil_pos.mpr (lt_max_of_lt_right zero_lt_one),
    le_trans (le_max_left ..) (Nat.le_ceil (max y 1)),
    (Nat.ceil_lt_add_one (le_max_of_le_right zero_le_one)).le⟩
 have p:(0:Hy ℝ)<n:=by rw [← hnatCast_zero];exact (hnatCast_lt (α:=ℝ)).mpr hn
 have m:G.Mod (max x.val 1):=by
  rcases le_total x.val 1 with r|r
  · rw [max_eq_right r];exact G.mod_one
  rw [max_eq_left r];exact x.mod
 have mod:=B35.down (m.add G.mod_one) p.le u
 exact ⟨n,hn,mod,(Scale.res_val x).ge.trans ((Scale.res_le_iff x.mod mod).mpr (AlmostLE.of_le l))⟩
set_option synthInstance.maxSize 2048 in
lemma fine (hz:Thin z) {ε:z.G.R} (h:0< ε):
  ∃ a b:Stencil, ∃ _:z.G.Small a.I, ∃ _:z.G.Small b.I,
   (∀ k,a.depth k≤ p.target k)∧ (∀ k,p.target k≤ b.depth k)∧
   t.vol b- t.vol a≤ ε:=by
 obtain ⟨k,g,l,v⟩:=big (z.B* z.unit* z.G.res t.spanNorm/ ε)
 have n1:(1:(fixed ℝ))≤ k:=by
   rw [← hnatCast_one]
   obtain ⟨j,N,x⟩:=exists_rep_hy k
   exact (hnatCast_le (α:=ℝ)).mpr ((ple (po _) x).mpr (((plt (pz _) x).mp g).mono fun _ v=>v))
 have pos:0< z.G.res k:=by
  have r:1≤z.G.res k:=(Scale.res_one (G:=z.G)).ge.trans ((Scale.res_le_iff z.G.mod_one l).mpr (AlmostLE.of_le n1))
  exact zero_lt_one.trans_le r
 have la:z.G.Small (p.low g).I:=Scale.small_hFin l
 have lb:z.G.Small (p.high g).I:=Scale.small_hFin l
 refine ⟨_,_,la,lb,p.below g,p.above g,(t.width p g l hz).trans ?_⟩
 rwa [← mul_div_assoc,div_le_iff₀ pos,mul_comm ε, ← div_le_iff₀ h]
end Deck
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
-- Provided by B071Letting
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Pas Collision
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→H.Obj}
set_option maxHeartbeats 750000 in
private lemma prodRoom62 (r:Room g V):Room g (HX.Obj.prod V V):=by
 have n:=Scale.R.val_le.mpr V.dim_nonneg
 refine ⟨r.small,?_,?_⟩
 · rw [dim_prod,Scale.R.val_add]
   exact Grow.trans r.lower (Igneous.bn n (le_add_of_nonneg_right n))
 · rw [dim_prod,Scale.R.val_add]
   exact r.upper.add r.upper
namespace Laminate
variable (a:w.Bundle V V') (q p:G.R) (s:Grain G)
set_option synthInstance.maxSize 2048 in
def price (X F:V.Flag):=p*(X.d F)^2- q*a.dg F
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
lemma legal_price [C.Compact]:Legal (price a q p):=by
 refine legal_fun fun _ _ x=>plot_fun fun J r _ f=>?_
 have d:=((Flag.legal_d.map (legal_auto V J)).app (x.reindex r)).app f
 have b:=((((Curve.Bundle.legal_dg.map (legal_auto V J)).app (a.legal_hot J)).app
  (legal_auto a J)).app f).app (legal_auto t.fast J)
 exact (Scale.legal_sub.map ((Scale.legal_mul.map (legal_auto p J)).app ((Scale.legal_pow 2).map d))).app
  ((Scale.legal_mul.map (legal_auto q J)).app b)
variable [C.Compact]
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxSize 2048 in
lemma optimize {I:NSA.Obj} [Testable I] (x:I→V.Flag) (hx:Legal x):
  ∃ best: ∀ _:I,{F:V.Flag // F.On s},
   Legal best∧(0≤q→ ∀ i F,F.On s→
    price a q p (x i) (best i)≤price a q p (x i) F):=by
 have n:0≤ max q 0:=le_max_right ..
 obtain ⟨best,k,t⟩:=(Flag.stocked_on (fun _:I=>V) (fun _=>s) (legalK _) (legalK _)).min
  (fun i F=>price a (max q 0) p (x i) F.val) (by
   intro J r hr F l
   have v:Petit (fun _:J=>V):=⟨legalK _,Knotted.const _⟩
   have b:Petit (fun _:J=>V'):=⟨legal_fun fun _ _ _=>a.legal_hot _,Knotted.const _⟩
   have c:Petit (fun _:J=>a):=⟨legalK _,Knotted.const _⟩
   have d:Petit (fun _:J=>t.fast):=⟨legalK _,Knotted.const _⟩
   have u:Petit (fun _:J=>V.fine):=⟨legalK _,Knotted.const _⟩
   have xx:=Flag.rich_petit v (hx.petit.pull r hr)
   have xp:=Arena.Obj.rich_project (m:=fun i=>(x (r i)).fits_same) u xx
   have fp:=Arena.Obj.rich_project (m:=fun i=>(F i).val.fits_same) u l.subtype_val
   have price₁:=Arena.Pt.twoway_d_sq xp fp
   exact ((price₁.mul_left (Global.const p)).penalty).sub_reward
    ((Curve.Bundle.reward_dg v b c l.subtype_val d).const_mul n))
 exact ⟨best,k,fun n i F h=>by simpa only [max_eq_left n] using t i ⟨F,h⟩⟩
set_option synthInstance.maxSize 2048 in
def choice (X:V.Flag):{F:V.Flag // F.On s}:=
 (optimize a q p s (fun _:fixed Unit=>X) (legalK _)).choose (std ())
set_option synthInstance.maxSize 2048 in
def value (X:V.Flag):=price a q p X (choice a q p s X)
lemma value_le (n:0≤q) (X) {F:V.Flag} (h:F.On s):value a q p s X≤price a q p X F:=
 (optimize a q p s (fun _:fixed Unit=>X) (legalK _)).choose_spec.2 n (std ()) _ h
lemma legal_value_probe (n:0≤q) {I:NSA.Obj} [Testable I] (x:I→V.Flag) (hx:Legal x):
  Legal (fun i=>value a q p s (x i)):=by
 obtain ⟨best,k,t⟩:=optimize a q p s x hx
 have e:(fun i=>value a q p s (x i))=
   fun i=>price a q p (x i) (best i):=
  funext fun i=>le_antisymm (value_le _ _ _ _ n _ (best i).2)
   (t n i _ (choice a q p s (x i)).2)
 rw [e]
 exact legal_fun fun _ _ m=>((legal_price a q p).map (hx.map m)).app (plot_val (k.map m))
lemma legal_value (n:0≤q) {I:NSA.Obj} (x:I→V.Flag) (hx:Legal x):
  Legal (fun i=>value a q p s (x i)):=by
 apply legal_fun;intro J j hj
 apply plot_iff_legal.mpr
 exact legal_value_probe a q p s n (fun i=>x (j i)) (legal_fun fun _ _ l=>hx.map ((plot_iff_legal.mp hj).map l))
omit [C.Compact] in
lemma raw_square {X Y F:V.Flag} (r:Room g V)
  (h:Dark g X Y) (x:X.Fits g) (y:Y.Fits g) (f:F.Fits g):
  (AlmostEq (G.res g.v) (X.d F^ 2) (Y.d F^ 2)):=by
 have e (Z:V.Flag):Z.d F^ 2=Z.nd F^ 2*V.dim:=by
  rw [Flag.nd_sq, ←r.unit_eq,div_mul_cancel₀ _ V.volumeUnit_pos.ne']
 rw [e,e]
 have gap:(AlmostEq (G.res g.v) (X.nd F) (Y.nd F)):=by
  apply (C38.same r.small.le).mpr
  have l:=D37.td (h.nd r x y) (abs_nonneg _) (X.abs_nd_sub Y F)
  rw [Scale.R.val_abs,Scale.R.val_sub] at l
  exact Grow.trans_much (Grow.of_abs_le (abs_abs _).ge) l
 have xm:(Grow (G.res g.v) (X.nd F) 1):=(C38.changeG r.small.le).mpr (x.nd f)
 have dm:(Grow (G.res g.v) V.dim 1):=(C38.changeG r.small.le).mpr r.upper
 rw [sq,sq]
 exact (gap.mul gap xm xm).mul_right dm
structure Ready (t:Roof G) (g:Scale) (q p:G.R) (s:Grain G):Prop where
 le:g≤t.h
 q_ok:0≤q∧(Grow (G.res g.v) q 1)
 p_ok:0≤p∧(Grow (G.res g.v) p 1)
 mesh:g.Mod s.lo∧g.Mod s.hi
variable [w.Graded]
variable {q p s} (h:Ready t g q p s)
include h
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
lemma value_turn {X Y:V.Flag} (r:Room g V)
  (u:V.Aut) (bu:a.Budget g a u.hom 0)
  (k:Dark g (u• X) Y) (x:X.Fits g) (y:Y.Fits g):
  (AlmostLE (G.res g.v) (value a q p s Y) (value a q p s X)):=by
 let F:=choice a q p s X
 have f:=F.2.within.fits h.mesh.1 h.mesh.2
 refine (AlmostLE.of_le (value_le _ _ _ _ h.q_ok.1 _ (F.2.map u.cutMap))).trans ?_
 change (AlmostLE _ (price a q p Y (u.move F.val)) (price a q p X F.val))
 unfold price
 obtain ⟨A,n,m,b⟩:=f.bound
 have dg:=bu.dg_aut_lower b n m
 rw [mul_zero,add_zero] at dg
 have dg' :=(show (AlmostLE (G.res g.v) (a.dg F.val) (a.dg (u.move F.val)))
  from (C38.pass r.small.le).mpr dg).mul_left_nonneg h.q_ok.1 h.q_ok.2
 have sq:=raw_square r k (x.map u.cutMap) y (f.map u.cutMap)
 change (AlmostEq _ ((u.move X).d (u.move F.val)^2) (Y.d (u.move F.val)^2)) at sq
 simp only [Flag.d_sq_pair,u.pair_move] at sq ⊢
 exact almost_shift (sq.symm.mul_left h.p_ok.2).le dg' (by abel)
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
lemma value_prod (X Y:V.Flag):
   (AlmostEq (G.res g.v) (value (Curve.Bundle.prod a a) q p s (X.prod Y)) (value a q p s X+value a q p s Y)):=by
 have lo:=h.mesh.1.mono h.le
 have hi:=h.mesh.2.mono h.le
 apply AlmostLE.antisymm
 · let F:=choice a q p s X
   let T:=choice a q p s Y
   refine (AlmostLE.of_le (value_le _ _ _ _ h.q_ok.1 _ (F.2.prod T.2))).trans ?_
   change (AlmostLE _ _ (price _ _ _ X F.val+price _ _ _ Y T.val))
   unfold price
   have e:(X.prod Y).d (F.val.prod T.val)^2=X.d F.val^ 2+Y.d T.val^ 2:=by
    simp only [Flag.d_sq_pair,Flag.pair_prod];ring
   rw [e,mul_add]
   have dg:=a.dg_prod a (F.2.within.fits lo hi) (T.2.within.fits lo hi)
   have dg' :(AlmostEq (G.res g.v) ((Curve.Bundle.prod a a).dg (F.val.prod T.val)) (a.dg F.val+a.dg T.val)):=
    (C38.same (h.le.trans t.gaps.2.2.le)).mpr
      (Scale.Tiny.mono ((C38.same t.gaps.2.2.le).mp dg) h.le)
   have b:=dg'.mul_left h.q_ok.2
   rw [mul_add] at b
   exact almost_shift (AlmostLE.refl (g:=G.res g.v) 0) b.symm.le (by abel)
 · let F:=choice (Curve.Bundle.prod a a) q p s (X.prod Y)
   refine (AlmostLE.of_le (add_le_add (value_le _ _ _ _ h.q_ok.1 _ F.2.left)
    (value_le _ _ _ _ h.q_ok.1 _ F.2.right))).trans ?_
   change (AlmostLE _ _ (price _ _ _ _ F.val))
   unfold price
   have e:X.d F.val.left^ 2+Y.d F.val.right^ 2≤(X.prod Y).d F.val^ 2:=by
    simp only [Flag.d_sq_pair,Flag.pair_prod]
    have b:=(X.prod Y).pair_left_right F.val
    rw [Flag.left_prod,Flag.right_prod] at b
    linarith only [b,F.val.pair_self_left_right]
   rw [sub_add_sub_comm, ←mul_add, ←mul_add]
   have dg:=a.dg_left_right a (F.2.within.fits lo hi)
   have dg' :(AlmostLE (G.res g.v) ((Curve.Bundle.prod a a).dg F.val) (a.dg F.val.left+a.dg F.val.right)):=
    (C38.pass (h.le.trans t.gaps.2.2.le)).mpr
      (B35.weaken h.le ((C38.pass t.gaps.2.2.le).mp dg))
   exact almost_shift (AlmostLE.of_le (mul_le_mul_of_nonneg_left e h.p_ok.1))
     (dg'.mul_left_nonneg h.q_ok.1 h.q_ok.2) (by abel)
variable {S:NSA.Obj.{0}} [HIdx S] [Testable S] [Nonempty S] {b:Board S V}
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem value_pack {X:((Arr S S))→V.Flag} (book:Book g b X)
   (r:Venue g b)
   (free: ∀ P,zHt P=0→a.Budget g a (b.seat P) 0) (d):
   (AlmostEq (G.res g.v) (value a q p s (X d)) (rexpect (HDist.unif S) (fun i=>value a q p s (X (iconst S (d i)))))):=by
 have c:=r.seats.covers
 refine pack r.seats.log (legal_value a q p s h.q_ok.1 X book.reg) ?_ ?_ d
 · have l (σ:HPerm S) (d):
     (AlmostLE (G.res g.v) (value a q p s (X (hrotate σ d))) (value a q p s (X d))):=
    value_turn _ h r.toRoom _ (by rw [c.rot_hom];exact free _ (zHt_rot _))
     (book.dark_rotate c σ d) (book.fits _) (book.fits _)
   intro σ d
   exact AlmostLE.antisymm (l σ d) (by
    simpa only [hrotate_symm] using l σ⁻¹ (hrotate σ d))
 · intro sw
   have mask (x):a.Budget g a (b.mask x) 0:=free _ (zHt_mask _)
   have pay:(Curve.Bundle.prod a a).Budget g (Curve.Bundle.prod a a) (c.switchIso sw).hom 0:=by
    simpa only [add_zero] using!
     ((mask (toggle sw)).copair (mask sw)).pair ((mask sw).copair (mask (toggle sw)))
   have room:=prodRoom62 r.toRoom
   have l (d e):
     (AlmostLE (G.res g.v) (value a q p s (X (hsplice sw d e))+value a q p s (X (hsplice sw e d))) (value a q p s (X d)+value a q p s (X e))):=
    (value_prod a h _ _).symm.le.trans
     ((value_turn _ h room _ pay (book.dark_switch c sw d e)
      ((book.fits _).prod (book.fits _)) ((book.fits _).prod (book.fits _))).trans
       (value_prod a h _ _).le)
   intro d e
   exact AlmostLE.antisymm (l d e) (by
    simpa only [hsplice_twice] using l (hsplice sw d e) (hsplice sw e d))
end Laminate
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Archive
open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt
open Sync
set_option synthInstance.maxSize 2048 in
def Forte (z:Archive) [z.Ukulele] [z.Printer]:Prop:=
 ∃ f:Profile,Profiled z.motionPlay z.seed f
end Archive
end OAI.NumberTheory.RankCircuits
end
end
-- Provided by B069Imports
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Igneous Square Tunnel
open NSA.ShelfModel Filter
section
namespace Archive
variable (z:Archive) [z.Printer] [z.Ukulele]
set_option synthInstance.maxSize 2048 in
def shuffleCast (p:HPerm (Actor z.E)) (x:z.Cast):z.Cast:=
 Pas.hrotate p⁻¹ x
omit [z.Ukulele] in
@[simp] theorem shuffleCast_apply (p:HPerm (Actor z.E)) (x:z.Cast) (i):
 z.shuffleCast p x i= x (p⁻¹ i):=Pas.hrotate_apply ..
class Weld:Prop where
 perm (p:HPerm (Actor z.E)) (x:z.Cast):
  z.permActor p (z.enact x)= z.enact (z.shuffleCast p x)
 fixed (x:z.Cast)
   (A:ActorMat z.E) (h:NF.Audition A)
   (s: ∀ i j,A i j≠ 0→ x i= x j):
  z.driveActor A (z.enact x)= z.enact x
end Archive
end
set_option maxHeartbeats 2400000 in
theorem Square.NF.Full.contains_pm {k:NF} {I:Obj.{0}} [i:HFinite I]
  {A:k.mat I I} (h:NF.Full A):
  ∃ p:HPerm I, ∀ j:I,A (p j) j≠ 0:=by
 classical
 obtain ⟨j,K,X,hk,hx⟩:=pair_rep_hy k I
 obtain ⟨r,_,f⟩:=reindex_of_eventually ((rep_finite hx).mp i.out)
 obtain ⟨s,M,m⟩:=(NF.rep_mat (hk.reidx r) (hx.reidx r) (hx.reidx r)).exists_rep A
 have a:=(hk.reidx r).reidx s
 have b:=(hx.reidx r).reidx s
 let e t:=f (s t)
 have u:Tr s.stage (∃ p:HPerm I,∀ x:I,A (p x) x≠ 0)
    (fun t=>∃ p:Equiv.Perm (X (r (s t))),∀ x,M t (p x) x≠ 0):=by
  refine tr_ex _ _ _ (fun t p=>∀ x,M t (p x) x≠ 0) (rep_equiv b b) ?_
  intro p g P w
  refine tr_all _ _ _ (fun t x=>M (g t) (P t x) x≠ 0) (b.reidx g) ?_
  intro x l Y v
  have z:=(a.reidx g).reidx l
  have c:=(b.reidx g).reidx l
  exact tr_not _ _ ((NF.rep_entry z c c ((m.reidx g).reidx l)
    (rep_hevalEq c c (w.reidx l) v) v).eq_iff (NF.rep_fieldZero z))
 apply u.mpr
 filter_upwards [(NF.rep_fullCore a b m i.out e).mp h] with t h
 letI:=e t
 letI:=Fintype.ofFinite (X (r (s t)))
 rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det] at h
 have t:=h.ne_zero
 rw [Matrix.det_apply'] at t
 obtain ⟨p,_,e⟩:=Finset.exists_ne_zero_of_sum_ne_zero t
 exact ⟨p,fun j=> Finset.prod_ne_zero_iff.mp
  (mul_ne_zero_iff.mp e).2 j (Finset.mem_univ j)⟩
namespace Archive
variable (z:Archive) [z.Printer] [z.Ukulele] [z.Weld]
theorem permActor_enact {x y:z.Cast} (p:HPerm (Actor z.E))
  (s: ∀ j,y (p j)= x j):
  z.permActor p (z.enact x)= z.enact y:=by
 rw [Weld.perm]
 refine congrArg z.enact (arr_ext fun i=> ?_)
 rw [shuffleCast_apply, ← s]
 simp
theorem driveActor_enact {x y:z.Cast}
  {A:ActorMat z.E} (h:NF.Audition A)
  (s: ∀ i j,A i j≠ 0→ y i= x j):
  z.driveActor A (z.enact x)= z.enact y:=by
 obtain ⟨p,k⟩:=h.full.contains_pm
 have key (i):=s _ _ (k i)
 have ep:=z.permActor_enact p key
 have e:z.driveActor (z.k.pm p⁻¹* A) (z.enact x)= z.enact x:=by
  refine Weld.fixed x _ ((NF.audition_pm ..).mul h) ?_
  intro i j n
  have q:=NF.pm_mul_apply p⁻¹ A (p i) j
  have r:p⁻¹ (p i)= i:=HPerm.inv_apply_self p i
  rw [r] at q
  rw [← key i]
  exact s _ _ (q ▸ n)
 rw [z.driveActor_mul (NF.audition_pm ..) h,Arena.Obj.Iso.mul_apply,
  ← permActor,permActor_inv] at e
 rw [← ep]
 conv_rhs=> rw [← e]
 simp
end Archive
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
variable (z:Archive) [z.Printer]
open Hearth Tunnel Ramp Harp
class Lacquer where
 satellite:Fuel→ z.Z.Pt
 gala:z.Z.Drop z.High
 stats_seed:z.seed.Fits gS∧ gala z.seed= z.Zdrop z.seed
 satFits (f):(satellite f).Fits gS
 sat_leak {f:Fuel} (ok:f.OK):
  (f.mock z.E).Uses (fun i=>
   (gala (satellite f)).leak
    (z.main.ver hiSlot (z.mainLift (noteMat i))) (gala (satellite f))= 0)
 sat_cost {f:Fuel} (ok:f.OK):
  (satellite f).d z.seed^ 2≤ topS.res (f.debit z.E+ U^1600)
 sat_d {f g:Fuel} (sg:f.Swing g):
  (satellite f).d (satellite g)≤
   topS.res (f.sigma g)+ topS.res (f.sigma g/U^60+ U^530)
 sat_tail {f g:Fuel} (sg:f.Swing g) (t):
  (satellite f).tail (satellite g) t≤
   Normal.rtail (topS.res (f.sigma g)) t+ topS.res (f.sigma g/U^60+ U^530)
export Lacquer (satellite gala stats_seed satFits sat_leak sat_cost sat_d sat_tail)
set_option synthInstance.maxSize 2048 in
example [z.Lacquer] (f):(z.satellite f).Fits gS:=z.satFits f
end OAI.NumberTheory.RankCircuits.Archive
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField
namespace Radio
lemma extendEval {O K α A:Type*} [CommRing O] [Field K] [Finite α]
  [CommRing A] [Algebra K A]
  (ι:O →+* K) (s:(α→ O) →+* A)
  (hs: ∀ x,s (fun _=> x)= algebraMap K A (ι x)):
  ∃ e:(α→ K)→ₐ[K] A, ∀ x:α→ O,e (ι∘ x)= s x:=by
 classical
 let:=Fintype.ofFinite α
 let d (i j:α):O:=if i= j then 1 else 0
 let f (x:α→ K):= ∑ i,x i• s (d i)
 have const (c:K):f (fun _=> c)= algebraMap K A c:=by
  have one: ∑ i,d i= 1:=by ext j; simp [d]
  simp only [f, ← Finset.mul_sum, ← map_sum,one,map_one,Algebra.smul_def,mul_one]
 have eval (x:α→ K) (j:α):f x* s (d j)= x j• s (d j):=by
  have key (i):d i* d j= if i= j then d j else 0:=by
    ext k
    by_cases h:j= k
    · subst k; by_cases g:i= j<;> simp [d,g]
    · split<;> simp [d,h]
  simp [f,Finset.sum_mul, ← map_mul,key,apply_ite s]
 let e:(α→ K)→ₐ[K] A:=
  { toFun:=f
    map_one' :=(const 1).trans (map_one _)
    map_zero' :=(const 0).trans (map_zero _)
    map_add' :=by simp [f,add_smul,Finset.sum_add_distrib]
    map_mul' x y:=by
      change _= f x* ∑ i,y i• s (d i)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _=> ?_)
      rw [mul_smul_comm,eval,smul_smul,Pi.mul_apply,mul_comm (y i)]
    commutes' :=const }
 exact ⟨e,fun x=> by
  have z: ∑ i,(fun _=> x i)* d i= x:=by ext j; simp [d]
  change f _= _
  simp only [f,Function.comp_apply,Algebra.smul_def, ← hs, ← map_mul, ← map_sum,z]⟩
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
 (u:Radio K S p α)
def R:Stage K:=Microscope.lens u.spectrum u.T
def embed:u.B →+* u.R.A:=
 (Microscope.embed u.spectrum u.T).toRingHom.comp u.inc
lemma embed_inj:Function.Injective u.embed:=
 (Microscope.embed_inj _ _).comp u.inc_inj
lemma embed_e (F:Frame S) (U:Set F.M) (x:u.B):
  u.R.p.e F U (u.embed x)= u.embed (u.w.M.oe F U x):=
 (Microscope.embed_e ..).trans (congrArg _ (u.spectrum_inc ..))
lemma embed_ofR (b:𝓞 K):
  u.embed (Over.ofR _ b)= algebraMap K u.R.A (b:K):=by
 change Microscope.embed u.spectrum u.T (u.inc _)= _
 rw [u.inc_ofR]
 exact AlgHom.commutes ..
lemma has_tuner: ∃ e:(α→ K)→ₐ[K] u.R.A,
  ∀ x:α→ 𝓞 K,e (fun a=> x a)= u.embed (u.w.signal x):=
 extendEval (algebraMap (𝓞 K) K) (u.embed.comp u.w.signal)
  (fun x=> (congrArg u.embed (u.w.signal_const x)).trans (u.embed_ofR x))
def tune:=u.has_tuner.choose
def hear:(α→ 𝓞 K) →+* u.R.A:=
 u.tune.toRingHom.comp
  (RingHom.pi fun a=> (algebraMap (𝓞 K) K).comp (Pi.evalRingHom _ a))
lemma tune_eq (x:α→ 𝓞 K):u.tune (fun a=> x a)= u.hear x:=rfl
lemma hear_eq (x:α→ 𝓞 K):u.hear x= u.embed (u.w.signal x):=
 u.has_tuner.choose_spec x
lemma e_hear (F:Frame S) (U:Set F.M) (x:α→ 𝓞 K):
  u.R.p.e F U (u.hear x)= u.embed (u.w.M.oe F U (u.w.signal x)):=by
 rw [hear_eq,embed_e]
lemma hear_const (x:𝓞 K):
  u.hear (fun _=> x)= algebraMap K u.R.A (x:K):=
 (u.tune.commutes (x:K))
lemma hear_smul (c:𝓞 K) (x:α→ 𝓞 K):
  u.hear (fun a=> c* x a)= (c:K)• u.hear x:=by
 rw [Algebra.smul_def, ← hear_const, ← map_mul]
 rfl
lemma tune_rec {β:Type} [Finite β] (f:α→ β) (P:u.R.A→ Prop)
  (zero:P 0)
  (add: ∀ ⦃x y⦄,P x→ P y→ P (x+y))
  (smul: ∀ ⦃x⦄,P x→ ∀ c:K,P (c• x))
  (binary: ∀ g:β→ 𝓞 K,(∀ b,g b= 0∨ g b= 1)→ P (u.hear (g∘ f)))
  (x:β→ K):P (u.tune (x∘ f)):=by
 classical
 let:=Fintype.ofFinite β
 let d (b i:β):𝓞 K:=if b= i then 1 else 0
 have e:x∘ f= ∑ b,x b• (fun a=> (d b (f a):K)):=by ext; simp [d]
 rw [e,map_sum]
 exact Finset.sum_induction _ P add zero fun b _=> by
  rw [map_smul]
  exact smul (binary (d b) (fun i=> by unfold d; split<;> simp)) _
abbrev Coord (K:Type) [Field K] [NumberField K]:=
 Module.Free.ChooseBasisIndex ℤ (𝓞 K)
section
omit [IsGalois ℚ K]
def coeff (i:Coord K):=(RingOfIntegers.basis K).coord i
lemma coeff_ext {x y:𝓞 K} (h: ∀ i,coeff i x= coeff i y):x= y:=
 (RingOfIntegers.basis K).repr.injective (Finsupp.ext h)
end
variable (F:Frame S) (U:Set F.M)
def recd (x:α→ 𝓞 K):u.B:=
 u.w.M.oe F U (u.w.signal x)
def coord (i:Coord K):u.B→ₗ[u.A] u.A:=Over.coord (RingOfIntegers.basis K) i
lemma coord_oe (x:u.B) (i:Coord K):
  u.coord i (u.w.M.oe F U x)= u.w.M.wact.e F U (u.coord i x):=
 u.w.M.coord_oe ..
lemma coord_recd (x:α→ 𝓞 K) (i:Coord K):
  u.coord i (u.recd F U x)= u.w.proj F U (fun a=> coeff i (x a)):=by
 rw [recd,coord_oe,coord,World.coord_signal]
 rfl
lemma ehear_zero (x:α→ 𝓞 K):
  u.R.p.e F U (u.hear x)= 0↔
   ∀ i,u.w.proj F U (fun a=> coeff i (x a))= 0:=by
 simp only [← coord_recd,e_hear,map_eq_zero_iff _ u.embed_inj,recd]
 exact ⟨fun h i=> h ▸ map_zero _,fun h=>
  Over.ext _ fun i=> (h i).trans (map_zero _).symm⟩
lemma ehear_int (x:α→ ℤ)
  (h:u.w.proj F U (fun a=> x a)= 0):
  u.R.p.e F U (u.hear (fun a=> x a))= 0:=by
 rw [ehear_zero]
 intro i
 have e (n:ℤ):coeff i (n:𝓞 K)= coeff i 1* n:=by
  simpa [mul_comm n] using map_zsmul (coeff i) n 1
 simp only [e,Int.cast_mul]
 change u.w.proj F U ((coeff i 1:Ainf p)• (fun a=> (x a:Ainf p)))= _
 rw [map_smul,h,smul_zero]
lemma hear_pos (x:α→ 𝓞 K):u.R.Pos (u.hear x):=by
 intro d hd hd'
 have c: -d< 0:=by simpa using hd
 have e:u.R.below (-d) (u.hear x)= 0:=by
  unfold Stage.below Normal.cut
  erw [ehear_zero]
  intro i
  exact u.pos _ _ (isCell_half _ c.ne) ⟨-d,c,fun q hq=> by
   rw [← Frame.inner_H]
   exact hq⟩ _
 have g:=u.R.split c.ne (u.hear x)
 rw [e,zero_add,Stage.above,neg_neg] at g
 exact ⟨hd',g⟩
lemma tune_pos (x:α→ K):u.R.Pos (u.tune x):=
 u.tune_rec id u.R.Pos u.R.Pos.zero (fun _ _=> Stage.Port.ok.add)
  Stage.ge_scalar (fun _ _=> u.hear_pos _) x
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
namespace Deck
variable {plain:Bool} {z:Plates plain} [HIdx z.L] (t:Deck z)
set_option synthInstance.maxSize 2048 in
def Balance:Prop:=
 ∀ (p:Profile t.span) (a b:Stencil) [z.G.Small a.I] [z.G.Small b.I],
  (∀ k,a.depth k≤ p.target k)→ (∀ k,p.target k≤ b.depth k)→
  t.fee a≤ t.cost b
set_option synthInstance.maxSize 2048 in
lemma wear_of_balance {z:Plates plain} [Pages z] (hz:Thin z)
  (h: ∀ [HIdx z.L] (t:Deck z),t.Balance):Wear z:=by
 intro _ t g M piv lo hi V W sw
 obtain ⟨p,q⟩:=Profile.squeeze t.index lo hi sw.slope sw.bound
 apply le_of_forall_pos_le_add
 intro ε e
 obtain ⟨a,b,l,r,below,above,w⟩:=t.fine p hz e
 exact (t.sleeve_bound a b (fun k=> (below k).trans (above k))
  (h t p a b below above) piv sw
  (fun i=> (below _).trans (q i).2) (fun i=> (q i).1.trans (above _))).trans
   (add_le_add le_rfl w)
set_option synthInstance.maxSize 2048 in
abbrev path (a:Stencil) (i:a.I):=
 z.vertical t.p (z.front (zMask (t.tile a i)))*
  (z.vertical t.p (z.front t.B)* (t.clear* z.atPrime t.p t.back))
section
open NSA.Pin21 NSA.Transfer.Prog NSA.HMatrix Matrix
private theorem maskPath72 {I:Probe} {s:I→ Obj.{0}} {d:∀i,HIdx (s i)} {x:∀i,Pas.Swatch (s i)}
  (u:Plot s) (v:Plot d) (w:Plot x):Plot (fun i=>@zMask (s i) (d i) (x i)):=by
 let C (i:I):=ad (ad (ad (ad start (s i)) (x i)) (@idxFin (s i) (d i))) (@idxDec (s i) (d i))
 let F (t:(d:(c:(b:(_:Unit)× Type)× (b.2→ Bool))× Fintype c.1.2)× DecidableEq d.1.1.2):=
  Matrix t.1.1.1.2 t.1.1.1.2 ℤ
 let f:∀t,F t:=(fun η=> letI:=η.1.2; letI:=η.2; diagonal (fun s=> if η.1.1.2 s then 1 else 0))
 have m (i:I):NSA.Transfer.Prog.Fits _ F f (C i).e (zMat (s i)):=by
  obtain ⟨j,r,h⟩:=(C i).ok
  exact fits _ _ _ _ _ _ ((C i).sound h) ((im (C i) (zMat (s i))).val.get h)
 have g:Plot (fun i=>(C i).e):=by
  dsimp only [C,ad,extend,start]
  exact plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_all _).plot u) w)
   ((legal_idxFin.map u).app v)) ((legal_idxDec.map u).app v)
 exact plot_read _ _ _ (h:=m) g
variable (a:Stencil)
private theorem tilePath72:Legal (t.tile a):=by
 refine legal_fun fun I _ h=> ?_
 have sw:Legal a.switch:=by
  refine legal_fun fun J _ g=> ?_
  unfold Stencil.switch
  exact plot_read _ _ _ (plot_push _ _ (legal_auto _ J) g)
 unfold tile select
 simp only [Pin21.Image.pick,Pin21.ad,Pin21.extend,Pin21.start]
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ I) (sw.map h))
private lemma constPath72 {A B:NSA.Obj.{0}}:Legal (fun x:B=>iconst A x):=by
 refine legal_fun fun I _ u=>?_
 unfold iconst
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ I) u)
set_option maxHeartbeats 310000 in
private lemma mulPath72 (y:z.localMat t.p):Legal (fun x:z.localMat t.p=> x*y):=by
 refine legal_fun fun I _ u=>?_
 exact plot_read _ _ _ (plot_assumeProof _ _
  (plot_push _ _ (plot_push _ _ (legal_auto _ I) u) (legal_auto y I)))
set_option maxHeartbeats 310000 in
set_option synthInstance.maxSize 2048 in
lemma legal_path (a):Legal (t.path a):=by
 refine legal_fun fun I q h=> ?_
 have w:=(tilePath72 t a).map h
 have g:=maskPath72 (s:=fun _:I=> z.L) (d:=fun _=> inferInstance)
  (legal_auto z.L I) (legal_auto _ I) w
 have b:Legal z.squareInt:=by
  refine legal_fun fun J _ k=> ?_
  simp only [Params.squareInt,Pin21.Image.pick,Pin21.ad,Pin21.extend,Pin21.start]
  exact plot_read _ _ _ (plot_push _ _ (legal_auto _ J) k)
 have c:Legal z.fromInt:=by
  refine legal_fun fun J _ k=> ?_
  unfold Params.fromInt
  exact plot_read _ _ _ (plot_push _ _ (legal_auto _ J) k)
 have v:=(constPath72 (A:=z.k.Gal) (B:=z.mat)).map (c.map (b.map g))
 exact (mulPath72 t (z.vertical t.p (z.front t.B)* (t.clear* z.atPrime t.p t.back))).map
  ((constPath72 (A:=z.k.fin t.p) (B:=z.branch)).map v)
end
variable [Pages z]
set_option synthInstance.maxSize 2048 in
lemma path_flies (a) (i):z.Flies t.s t.p .canon .canon (t.path a i):=
 z.flies_mul (t.flies ..)
  (z.flies_mul (t.flies ..) (z.flies_mul (t.flies_R le_rfl)
   (z.flies_from_sub (t.flies_spin ..) (t.flies_change _))))
set_option synthInstance.maxSize 2048 in
lemma fee_fluency (a) [z.G.Small a.I]:
  t.fee a= z.fluency t.s t.p (t.out a) (t.path a):=by
 rw [fee,t.scan_rank]
 have e:t.row a (t.gated t.s)=
   fun i=> z.rayCanon t.s t.p (t.out a i) (t.path a i):=by
  funext i
  unfold row gated tilt hw Plates.brY change
  have h:=z.flies_from_sub (t.flies_spin t.s t.negative) (t.flies_change _)
  have k:=z.flies_mul (t.flies_R le_rfl) h
  rw [z.fly_changeY t.live t.has z.valid_canon z.valid_sep z.valid_sep
    (t.flies_spin ..) (t.flies_change _),
   ← z.fly_mul t.live t.has z.valid_canon z.valid_sep z.valid_canon (t.flies_R le_rfl) h,
   ← z.fly_mul t.live t.has z.valid_canon z.valid_canon z.valid_canon (t.flies ..) k,
   ← z.fly_mul t.live t.has z.valid_canon z.valid_canon z.valid_canon (t.flies ..)
    (z.flies_mul (t.flies ..) k)]
  rfl
 rw [e]
 rfl
end Deck
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
-- Provided by B071Letting
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Pas Collision
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V':HPrime→H.Obj}
namespace Laminate
variable {S:NSA.Obj.{0}} [HIdx S] [Testable S]
private lemma icon62 (A I:NSA.Obj.{0}):Legal (fun v:I=>iconst A v):=by
 open NSA.Transfer.Prog in
  exact legal_fun fun J _ h=>plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
   (legal_all _).plot (legal_auto A J)) (legal_auto I J)) h)
private lemma inv62 {r x:G.R} (h:Grow r 1 x) (p:x≠0):Grow r x⁻¹ 1:=by
 simpa only [one_mul,mul_inv_cancel₀ p] using h.mul (Grow.refl x⁻¹)
private lemma cost62 {r x y e:G.R} (he:0<e) (v:Grow r 1 e)
  (b:AlmostLE r x y):x≤y+e^10:=by
 by_contra! t
 have a:Grow r 1 (e^10):=by simpa only [one_pow] using v.pow 10
 apply b
 apply a.trans
 apply Grow.of_abs_le
 rw [abs_of_pos (pow_pos he _)]
 exact (show e^10≤x-y by linarith only [t]).trans ((le_max_left ..).trans (le_abs_self _))
private lemma one62 {x z:G.R} (h:Much 2 x 1) (l:Grow 2 z 1):x*z≤1:=by
 apply (le_abs_self _).trans
 simpa only [abs_one] using (Much.abs_lt (Much.mul_bounded h l)).le
private lemma prod62 {x y r:G.R} (p:Grow r x 1) (q:Grow r y 1):Grow r (x*y) 1:=by
 simpa only [one_mul] using p.mul q
private lemma pow62 {x r:G.R} (p:Grow r x 1) (n:ℕ):Grow r (x^n) 1:=by
 simpa only [one_pow] using p.pow n
structure Folio (a:w.Bundle V V') (g:Scale)
  (q:G.R) (s:Grain G) (X:((Arr S S))→V.Flag) (y:S→G.R) where
 board:Board S V
 venue:Venue g board
 book:Book g board X
 free: ∀ P,zHt P=0→a.Budget g a (board.seat P) 0
 le:g≤t.h
 q_ok:0≤q∧(Grow (G.res g.v) q 1)
 mesh:g.Mod s.lo∧g.Mod s.hi
 reg:Legal y
variable [C.Compact]
variable (a:w.Bundle V V') (q:G.R) (s:Grain G)
set_option synthInstance.maxSize 2048 in
def proxValue (p:G.R) (X:V.Flag):=
 value a q (p/ V.volumeUnit) s X
omit [C.Compact] in
lemma price_eq (p:G.R) (X F:V.Flag):
  price a q (p/ V.volumeUnit) X F= -(a.dg F)*q+p*F.nd X^ 2:=by
 rw [Flag.nd_comm,Flag.nd_sq,price];ring
lemma proxValue_le (n:0≤q) (p:G.R) (X) {F} (h:F.On s):
  proxValue a q s p X≤ -(a.dg F)*q+p*F.nd X^ 2:=by
 rw [← price_eq];exact value_le _ _ _ _ n _ h
lemma realize (p:G.R) (X):
   ∃ F:V.Flag,F.On s∧
    proxValue a q s p X= -(a.dg F)*q+p*F.nd X^ 2:=
 ⟨_,(choice _ _ _ _ _).property,price_eq ..⟩
variable [w.Graded] [Nonempty S] {a q s}
variable {X:((Arr S S))→V.Flag} {y:S→G.R}
namespace Folio
variable (f:Folio a g q s X y)
include f
omit [w.Graded] [Nonempty S] [Testable S] in
lemma regPV (p):Legal (fun i=>proxValue a q s p (X (iconst S i))):=by
 have lx:Legal X:=f.book.reg
 unfold proxValue
 apply legal_value a q _ s f.q_ok.1 (fun i=>X (iconst S i))
 exact legal_fun fun _ _ l=>lx.map ((icon62 S S).map l)
set_option maxHeartbeats 1350000 in
set_option synthInstance.maxSize 2048 in
lemma bill {p:G.R} (hp:0≤p∧(Grow (G.res g.v) p 1)):
  (AlmostEq (G.res g.v) (proxValue a q s p (X (iid S))- (rexpect (HDist.unif S)) y) ((rexpect (HDist.unif S)) (fun i=>proxValue a q s p (X (iconst S i))- y i))):=by
 have v:=f.venue
 have r:Ready t g q (p/ V.volumeUnit) s:=
  ⟨f.le,f.q_ok,⟨div_nonneg hp.1 V.volumeUnit_pos.le,by
    rw [v.unit_eq]
    rw [div_eq_mul_inv]
    exact prod62 hp.2 (inv62 ((C38.changeG v.small.le).mpr v.lower) (v.unit_eq ▸ V.volumeUnit_pos.ne'))⟩,f.mesh⟩
 rw [rexpect,rexpect,reval_sub (G:=G) _ (f.regPV _) f.reg]
 have e:=value_pack a r f.book v f.free (iid S)
 simp only [iid_apply] at e
 unfold proxValue
 unfold rexpect at e
 exact AlmostEq.sub e (AlmostEq.refl _)
omit [w.Graded] [Nonempty S] [Testable S] in
lemma regSub (p):Legal (fun i=>proxValue a q s p (X (iconst S i))- y i):=by
 have sub (u v:S→G.R) (hu:Legal u) (hv:Legal v):
  Legal (fun i=>u i- v i):=legal_fun fun _ _ r=>(Scale.legal_sub.map (hu.map r)).app (hv.map r)
 exact sub _ _ (f.regPV p) f.reg
set_option maxHeartbeats 1350000 in
set_option synthInstance.maxSize 2048 in
lemma recover {e:G.R} (he:0< e∧(Much 2 e 1)∧(Grow (G.res g.v) 1 e))
   (small:(Grow 2 ((rexpect (HDist.unif S)) y) 1))
   (floor: ∀ F:V.Flag,F.On s→ -1≤ -(a.dg F)*q)
   (lane: ∀ i, ∃ F:V.Flag,F.On s∧
     -(a.dg F)*q≤y i+e^ 10∧F.nd (X (iconst S i))≤e^ 10):
   ∃ F:V.Flag,F.On s∧
     -(a.dg F)*q≤(rexpect (HDist.unif S)) y+e^ 3∧F.nd (X (iid S))≤e^ 3:=by
 let p:=(e^ 8)⁻¹
 have hp:0≤p∧(Grow (G.res g.v) p 1):=by
   have v:Grow (G.res g.v) 1 (e^8):=by simpa only [one_pow] using he.2.2.pow 8
   exact ⟨(inv_pos.mpr (pow_pos he.1 _)).le,inv62 v (pow_ne_zero _ he.1.ne')⟩
 obtain ⟨F,hF,eq⟩:=realize a q s p (X (iid S))
 refine ⟨F,hF,?_⟩
 have b:(AlmostLE (G.res g.v) (proxValue a q s p (X (iid S))- (rexpect (HDist.unif S)) y) (e^ 10+p*(e^ 10)^2)):=by
   refine (f.bill hp).le.trans (AlmostLE.of_le ?_)
   rw [← rexpect_const (HDist.unif S) (e^ 10+p*(e^ 10)^2)]
   unfold rexpect;apply reval_mono
   · exact f.regSub p
   · exact legalK _
   intro i
   obtain ⟨Z,hZ,c,d⟩:=lane i
   have d':=pow_le_pow_left₀ (Z.nd_nonneg _) d 2
   have t:=proxValue_le a q s f.q_ok.1 p (X (iconst S i)) hZ
   have:=hp.1
   linear_combination c+t+p*d'
 rw [eq] at b
 have m:Grow 2 e 1:=Much.grow he.2.1
 have lo:=pow_pos he.1 10
 have ub:e^12≤e^10:=by
   rw [show (12:ℕ)=10+2 by decide,pow_add]
   exact mul_le_of_le_one_right lo.le (by simpa only [sq] using one62 he.2.1 m)
 have t:=cost62 he.1 he.2.2 b
 have pe:p*e^8=1:=inv_mul_cancel₀ (pow_ne_zero _ he.1.ne')
 rw [show p*(e^10)^2=e^12 by linear_combination e^12*pe] at t
 have q:=pow62 m 6
 have err:e^10+e^10+e^10≤e^3:=by
   rw [show e^10+e^10+e^10=e^3*(e*(e^6+e^6+e^6)) by ring]
   exact mul_le_of_le_one_right (pow_pos he.1 _).le (one62 he.2.1 ((q.add q).add q))
 constructor
 · have nn:=mul_nonneg hp.1 (sq_nonneg (F.nd (X (iid S))))
   linarith only [nn,t,ub,err]
 · let z:=(rexpect (HDist.unif S)) y+(e^10+e^10+e^10)+1
   have w:=pow62 m 10
   have mz:Grow 2 z 1:=(small.add ((w.add w).add w)).add (Grow.refl _)
   have nz:p*F.nd (X (iid S))^2≤z:=by
     unfold z
     linarith only [floor F hF,t,ub]
   have l:=mul_le_mul_of_nonneg_right nz (pow_pos he.1 8).le
   rw [mul_right_comm,pe,one_mul] at l
   have bnd:z*e^8≤(e^3)^2:=by
     rw [show z*e^8=(e^3)^2*(e*(z*e)) by ring]
     exact mul_le_of_le_one_right (sq_nonneg _) (one62 he.2.1 (prod62 mz m))
   exact le_of_sq_le_sq (l.trans bnd) (pow_pos he.1 _).le
set_option maxHeartbeats 1350000 in
set_option synthInstance.maxSize 2048 in
lemma lower {e c:G.R} (he:0< e∧(Much 2 e 1)∧(Grow (G.res g.v) 1 e))
  (hc:0≤c∧(Grow 2 c 1))
  (lane: ∀ i (Z:V.Flag),Z.On s→
    y i≤ -(a.dg Z)*q+c*Z.nd (X (iconst S i))+e^ 10)
  {F:V.Flag} (hF:F.On s):
  (rexpect (HDist.unif S)) y≤ -(a.dg F)*q+c*F.nd (X (iid S))+e^ 4:=by
 let d:=F.nd (X (iid S))+e^ 6
 let p:=c/ (2*d)
 have dn:=F.nd_nonneg (X (iid S))
 have hd:0< d∧(Grow (G.res g.v) 1 d):=by
  have t:=pow_pos he.1 6
  have b:Grow (G.res g.v) 1 (e^6):=by simpa only [one_pow] using he.2.2.pow 6
  exact ⟨add_pos_of_nonneg_of_pos dn t,b.trans (Grow.of_abs_le (by
    rw [abs_of_pos t]
    exact (le_add_of_nonneg_left dn).trans (le_abs_self _)))⟩
 have hp:0≤p∧(Grow (G.res g.v) p 1):=by
  have m:Grow (G.res g.v) 1 (2*d):=hd.2.trans (Grow.of_abs_le (by
    rw [abs_of_pos hd.1,two_mul]
    exact (le_add_of_nonneg_left hd.1.le).trans (le_abs_self _)))
  have pos:0<2*d:=mul_pos (by norm_num) hd.1
  unfold p
  rw [div_eq_mul_inv]
  exact ⟨mul_nonneg hc.1 (inv_pos.mpr pos).le,prod62 (Grow.weaken hc.2) (inv62 m pos.ne')⟩
 have pe:p*(2*d)=c:=div_mul_cancel₀ _ (mul_pos (by norm_num) hd.1).ne'
 have b:(AlmostLE (G.res g.v) (-(p*d^2+e^ 10)) (proxValue a q s p (X (iid S))- (rexpect (HDist.unif S)) y)):=by
  refine AlmostLE.trans (AlmostLE.of_le ?_) (f.bill hp).symm.le
  rw [← rexpect_const (HDist.unif S) (-(p*d^2+e^10))]
  unfold rexpect;apply reval_mono
  · exact legalK _
  · exact f.regSub p
  intro i
  obtain ⟨Z,hZ,eq⟩:=realize a q s p (X (iconst S i))
  have:=hp.1
  rw [eq]
  set t:=Z.nd (X (iconst S i))
  linear_combination lane i Z hZ- t*pe+p*sq_nonneg (d-t)
 have t:=proxValue_le a q s f.q_ok.1 p (X (iid S)) hF
 have nd:F.nd (X (iid S))≤d:=le_add_of_nonneg_right (pow_pos he.1 _).le
 have u:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dn nd 2) hp.1
 have eq:p*d^2+p*d^2=c*F.nd (X (iid S))+c*e^6:=by
  rw [←mul_add c]
  change _=c*d
  linear_combination d*pe
 have m:Grow 2 e 1:=Much.grow he.2.1
 have r:=pow62 m 5
 have err:c*e^6+e^10+e^10≤e^4:=by
  rw [show c*e^6+e^10+e^10=e^4*(e*(c*e+e^5+e^5)) by ring]
  exact mul_le_of_le_one_right (pow_pos he.1 _).le (one62 he.2.1 (((prod62 hc.2 m).add r).add r))
 linarith only [cost62 he.1 he.2.2 b,t,u,eq,err]
end Folio
end Laminate
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField
namespace Microscope
variable {K:Type} [Field K] {S:Scene} {A:Type 1} [CommRing A] [Algebra K A]
 {p:Action S K A} {V:AddSubgroup A}
lemma Stable.port_stable (h:Stable p V) (T:Tripods S):(h.port T).Stable:=
 fun F U hu _ hx=> stable_lift _ (fun _=> h F U hu) hx
lemma Stable.univ (h:Stable p V) (g: ∀ x,x∈ V) (T:Tripods S) (x):h.port T x:=by
 induction x using seq_ind
 rw [h.seq_iff]
 exact Filter.Eventually.of_forall (fun _=> g _)
end Microscope
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
 (u:Radio K S p α)
structure Channel where
 I:Ideal u.B
 stable (F:Frame S) U:IsCell U→ ∀ x∈ I,u.w.M.oe F U x∈ I
 sat (n:ℕ):0< n→ ∀ x,n• x∈ I→ x∈ I
namespace Channel
variable {u} (c d f:u.Channel)
lemma regular:Microscope.Stable u.spectrum (u.rational c.I):=by
 intro F U hu
 rintro _ ⟨n,hn,x,hx,e⟩
 exact ⟨n,hn,_,c.stable F U hu x hx,by rw [← map_nsmul,e,u.spectrum_inc]⟩
def port:u.R.Port:=c.regular.port u.T
lemma all:c.port.All:=c.regular.port_all _
lemma port_stable:c.port.Stable:=c.regular.port_stable _
lemma full (h:c.I= ⊤) (x):c.port x:=
 c.regular.univ (by rw [h]; exact u.rational_full) _ x
lemma mono (h:c.I≤ d.I):c.port≤ d.port:=by
 refine Microscope.Stable.mono _ c.regular d.regular ?_
 rintro _ ⟨n,hn,x,hx,e⟩
 exact ⟨n,hn,x,h hx,e⟩
lemma product (h:c.I* d.I≤ f.I):c.port.Product d.port f.port:=
 Microscope.Stable.product _ c.regular d.regular f.regular (fun _ hx _ hy=>
  u.rational_product h hx hy)
lemma ideal:c.port.Ideal:=
 Microscope.Stable.ideal _ c.regular (fun _ hx y=>
  u.rational_product Ideal.mul_le_left hx (u.rational_full y))
lemma at_embed (x):c.port (u.embed x)↔ x∈ c.I:=
 (c.regular.embed_iff _).trans (u.rational_inc c.sat x)
lemma at_hear (F:Frame S) (U:Set F.M) (x:α→ 𝓞 K):
  c.port (u.R.p.e F U (u.hear x))↔ u.recd F U x∈ c.I:=by
 rw [e_hear]
 exact c.at_embed _
lemma on_iff (x:α→ 𝓞 K):
  c.port.On (u.hear x)↔ ∀ F U,IsCell U→ PosBand U→ u.recd F U x∈ c.I:=by
 rw [c.port_stable.on_iff]
 exact forall_congr' fun F=> forall_congr' fun U=>
  forall_congr' fun _=> forall_congr' fun _=> c.at_hear F U x
end Channel
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
namespace Split
variable {z:Plates true} [Rooted z] [HIdx z.L] {r:Rolling z} {b:Span z}
set_option synthInstance.maxSize 2048 in
local instance (r:Rolling z) (b:Span z):HIdx (r.trial b).L:=
 inferInstanceAs (HIdx z.L)
variable (t:Deck (r.trial b).toPlates)
set_option synthInstance.maxSize 2048 in
def side (c:Span z):Deck (r.trial c).toPlates:={ t with }
set_option synthInstance.maxSize 2048 in
def root:Deck z:=
 { t with
   charge:=by
    have le:z.sharp≤ (r.trial b).sharp:=by
     rw [Rooted.sharp]
     exact (r.trial b).sharp_ge
    have g:=t.charge
    exact g.mono le }
variable (a:Stencil) [z.G.Small a.I]
set_option synthInstance.maxSize 2048 in
local instance (r:Rolling z) (b:Span z) (I:NSA.Obj.{0}) [z.G.Small I]:
 (r.trial b).G.Small I:=inferInstanceAs (z.G.Small I)
set_option synthInstance.maxSize 2048 in
omit [HIdx z.L] in
lemma thin (hz:Thin z) (r:Rolling z) (c:Span z):Thin (r.trial c).toPlates:=
 ⟨hz.mod,hz.test⟩
set_option synthInstance.maxSize 2048 in
abbrev tri (G:Scale) (x y z:G.R):=x+y+z
set_option synthInstance.maxSize 2048 in
lemma cost_split (hz:Thin z) (c d:Span z)
  (eq:z.unit= b.amount+ c.amount+ d.amount):
  tri z.G (t.cost a) ((side t c).cost a) ((side t d).cost a)=
   (root t).cost a:=by
 rw [t.cost_formula _ (thin hz ..),(side t c).cost_formula _ (thin hz ..),
  (side t d).cost_formula _ (thin hz ..),(root t).cost_formula _ hz,eq,add_mul,add_mul]
 rfl
set_option synthInstance.maxSize 2048 in
lemma fee_split (split:r.SoundScan):
  ∃ c d:Span z,z.unit= b.amount+ c.amount+ d.amount∧
   tri z.G (t.fee a) ((side t c).fee a) ((side t d).fee a)≤ (root t).fee a:=by
 obtain ⟨c,d,h,k⟩:=split b
 refine ⟨c,d,h,?_⟩
 rw [t.fee_fluency,(side t c).fee_fluency,(side t d).fee_fluency,(root t).fee_fluency]
 exact k t.s t.live t.live t.p t.has a.I ((root t).out a) ((root t).path a)
  ((root t).legal_out a) ((root t).legal_path a) (fun i=> t.cut_le _) ((root t).path_flies _)
  (fun e=> (side t e).path_flies _)
set_option synthInstance.maxSize 2048 in
private lemma peel {G:Scale} {P Q x y z l m n ε:G.R}
  (u:tri G x y z≤ P) (v:tri G l m n= Q)
  (h:m≤ y) (k:n≤ z) (w:P- Q≤ ε):
  x≤ l+ ε:=by
 unfold tri at*
 linarith
set_option synthInstance.maxSize 2048 in
lemma bridge (gz:Gauges z) (hz:Thin z) (split:r.SoundScan)
  (l u:Stencil) [z.G.Small l.I] [z.G.Small u.I]
  (p:Profile t.span)
  (below: ∀ k,l.depth k≤ p.target k)
  (above: ∀ k,p.target k≤ u.depth k)
  {ε:(r.trial b).G.R} (w:(root t).vol u- (root t).vol l≤ ε):
  t.fee u≤ t.cost l+ ε:=by
 obtain ⟨c,d,h,k⟩:=fee_split t u split
 have sib (e:Span z):(side t e).cost l≤ (side t e).fee u:=
  ((side t e).scan_mono l (fun i=> (below i).trans (above i)) _).trans ((side t e).fee_lower u)
 exact peel (G:=z.G) k (cost_split t l hz c d h) (sib c) (sib d)
  (((root t).gauge_bound gz l u (fun i j=> (below i).trans
    ((p.slope i j).trans (add_le_add_left (above j) _)))).trans w)
set_option synthInstance.maxSize 2048 in
lemma balance (gz:Gauges z) (hz:Thin z) (split:r.SoundScan):
  t.Balance:=by
 intro p l u _ _ below above
 apply le_of_forall_pos_le_add
 intro ε h
 obtain ⟨m,n,_,_,low,high,w⟩:=(root t).fine p hz h
 exact (t.scan_mono l (fun i=> (below i).trans (high i)) _).trans
  ((bridge t gz hz split m n p low high w).trans
   (add_le_add (t.scan_mono m (fun i=> (low i).trans (above i)) _) le_rfl))
end Split
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
-- Provided by B071Perch
-- Provided by B071Letting
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq
variable [PlaceAPI] {z:Archive}
section shears
omit [PlaceAPI]
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t} {V:C.Obj}
 {V':HPrime→H.Obj}
variable {b k:(fixed ℝ)} {X Y:V.Flag}
lemma clip_improves (hy:Y.box k) (m:G.Mod k):
  (X.clip k m).nd Y≤X.nd Y:=by
 nth_rw 1 [← hy.clip (mb:=m)]
 unfold Flag.nd Flag.clip Flag.clamp
 simp only [Flag.unitPt_inf,Flag.unitPt_sup]
 exact (Arena.Pt.d_inf ..).trans (Arena.Pt.d_sup ..)
set_option maxHeartbeats 750000 in
set_option synthInstance.maxSize 2048 in
lemma shear_price [C.Compact] [W.Graded]
  (a:W.Bundle V V') (hx:X.box b) (hk:0≤k) (hb:k≤b)
  (mod:t.h.Mod b) (m:G.Mod k):
  ∃ L H:V.Flag,L.box b∧H.box b∧
    (AlmostLE (G.res t.h.v) (a.dg X) (a.dg (X.clip k m)+a.dg L+a.dg H)):=by
 have mb:G.Mod b:=mod.mono t.gaps.2.2.le
 have lo:(V.const (-k) m.neg).box b:=(Flag.within_iff _ _ _ mb.neg mb).mpr
  ⟨Flag.const_mono (neg_le_neg hb),Flag.const_mono (by nlinarith [hk,hb])⟩
 have hi:(V.const k m).box b:=(Flag.within_iff _ _ _ mb.neg mb).mpr
  ⟨Flag.const_mono (by nlinarith [hk,hb]),Flag.const_mono hb⟩
 refine ⟨_,_,hx.inf lo,(hx.sup lo).sup hi,?_⟩
 have p:=a.dg_sort (hx.fits mod) (lo.fits mod)
 have med:(X⊔ V.const (-k) m.neg).box b:=hx.sup lo
 have q:=a.dg_sort (med.fits mod) (hi.fits mod)
 rw [a.dg_const,Scale.res_neg,neg_mul] at p
 rw [a.dg_const] at q
 unfold Flag.clip Flag.clamp
 exact almost_shift p q (by ring)
end shears
namespace CalSlot
open ScaleSeq
variable [SQ.Passage] [SQ.PassagePlus]
variable {s:Slot} {N:Camp.main.G.R} {a:ℝ}
private lemma gap62 {g:Scale} {x y l h b t:Hy ℝ}
 (c:AlmostLE g.v x (y+l+h)) (u:AlmostLE g.v l (b*(4*t))) (v:AlmostLE g.v h (b*(4*t))):
 AlmostLE g.v (x-y) (8*b*t):=
 B35.combine c (B35.plus u v) (le_of_eq (by ring))
private lemma tail62 {g:Scale} {x y t n:Hy ℝ}
 (m:deskScale≤ g) (h:AlmostLE g.v (x-y) t) (p:0<n) (i:g.Mod n⁻¹)
 (r:Much deskScale.v (t*n⁻¹) 1):AlmostLE deskScale.v (-y*n⁻¹) (-x*n⁻¹):=by
 have e:=AlmostLE.mul_right_nonneg h (inv_pos.mpr p).le i
 have w:AlmostLE deskScale.v (t*n⁻¹) 0:=B35.bound (g:=deskScale) r (by rw [sub_zero])
 exact B35.move (B35.seq (B35.weaken m e) w) (le_of_eq (by ring))
private lemma charge62 {b:Hy ℝ} (m:deskScale.Mod b) (h:CalSlot z s N a):
  Much deskScale.v (8*b*z.torque.tax s*N.val⁻¹) 1:=by
 have p:0< N.val:=h.denom.pos
 have v:=B35.unif z.torque.K_bounds.2 deskScale
 have u:deskScale.Mod (8*b*z.torque.K):=((B35.unif (HasSt.ofNat 8).bdd deskScale).mul m).mul v
 have w:Grow deskScale.v (8*b*z.torque.tax s) s.self:=by
  rw [SQ.Fixture.tax,← mul_assoc]
  simpa only [one_mul] using Grow.mul u (Grow.refl s.self)
 intro k
 apply h.tiny
 apply Grow.trans _ w
 have t:=Grow.mul k (Grow.refl N.val)
 rw [one_mul,mul_assoc,inv_mul_cancel₀ p.ne',mul_one] at t
 exact t
set_option maxHeartbeats 925000 in
set_option synthInstance.maxSize 2048 in
lemma prune (h:CalSlot z s N a) {b k:(fixed ℝ)} (hk:0< k) (hb:k≤b)
  (m:deskScale.Mod b)
  {X:(z.main.X s).Flag} (hx:X.box b):
  ∃ Z:(z.main.X s).Flag,
    Z.box k∧
    (AlmostLE deskScale.v ((- (z.torque.body s 0).dg Z/ N).val) ((- (z.torque.body s 0).dg X/ N).val))∧
    ∀ Y:(z.main.X s).Flag,Y.box k→Z.nd Y≤X.nd Y:=by
 have mf:z.torque.f.Mod b:=m.mono (QS_strictMono.monotone (by decide:30000≤500001))
 have fh:z.torque.f≤z.main.h:=QS_strictMono.monotone (by decide:500001≤400000000)
 have km:z.main.G.Mod k:=(B35.down mf hk.le hb).mono (z.torque.fu37.trans z.main.ug35)
 let Z:=X.clip k km
 refine ⟨Z,Flag.clip_box hk.le, ?_,fun _ y=>clip_improves y km⟩
 obtain ⟨L,H,l,t,c⟩:=shear_price (z.torque.body s 0) hx hk.le hb
  (mf.mono fh) km
 let DG:=fun X=>((z.torque.body s 0).dg X).val
 have c':(AlmostLE z.torque.f.v (DG X) (DG Z+DG L+DG H)):=by
  unfold DG Z
  have k:=B35.weaken fh ((C38.pass z.main.on_G.2.1.le).mp c)
  simp only [Scale.R.val_add] at k
  exact k
 have d:(AlmostLE z.torque.f.v (DG X- DG Z) (8*b*z.torque.tax s)):=by
  exact gap62 (g:=z.torque.f) c' (z.torque.body_floor h.good (hk.trans_le hb) mf l)
    (z.torque.body_floor h.good (hk.trans_le hb) mf t)
 have p:0< N.val:=h.denom.pos
 have r:=charge62 m h
 simp only [div_eq_mul_inv,Scale.R.val_neg,Scale.R.val_mul,Scale.R.val_inv]
 exact tail62 (g:=z.torque.f) (QS_strictMono.monotone (by decide:30000≤500001)) d p h.denom.regular r
end CalSlot
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
 (u:Radio K S p α)
def gauge (d:ℝ):Ideal u.A:={
 carrier:={x | ∀ k,W.Deep k d x}
 zero_mem' :=fun _=> W.deep_zero
,add_mem' hx hy k:=(hx k).add (hy k)
 smul_mem' _ _ hx k:=(hx k).mul_left _ }
lemma mem_gauge (d:ℝ) (x:u.A):x∈ u.gauge d↔ ∀ k,W.Deep k d x:=Iff.rfl
lemma gauge_mul (a b:ℝ):
  u.gauge a* u.gauge b≤ u.gauge (a+b):=
 Ideal.mul_le.mpr (fun _ hx _ hy k=> (hx k).mul (hy k))
lemma gauge_sat (d:ℝ) (x:u.A) (n:ℕ) (hn:0< n)
  (h:(n:u.A)*x∈ u.gauge d):x∈ u.gauge d:=by
 induction n using Nat.strong_induction_on with
 | _ n ih=>
  by_cases hd:p.val∣ n
  · obtain ⟨m,rfl⟩:=hd
    rw [Nat.cast_mul,mul_assoc] at h
    have hm:=Nat.pos_of_mul_pos_left hn
    exact ih m (by nlinarith [p.property.one_lt]) hm
     (fun k=> W.deep_p_mul.mp (h (k+1)))
  intro k
  have hp:IsCoprime (p.val:u.A) (n:u.A):=by
    simpa using ((p.property.coprime_iff_not_dvd.mpr hd).isCoprime.map
     (Int.castRingHom u.A))
  obtain ⟨a,b,e⟩:=hp.pow_left (m:=k)
  rw [← one_mul x, ← e,add_mul,mul_assoc,mul_assoc]
  exact ((W.deep_of_p_pow_dvd (dvd_mul_right _ x)).mul_left a).add ((h k).mul_left b)
lemma mem_map_iff (I:Ideal u.A) (x:u.B):
   x∈ Ideal.map (Over.ofL K) I↔ ∀ i,u.coord i x∈ I:=by
 constructor
 · intro hx i
   suffices ∀ y,u.coord i (x*y)∈ I by simpa using this 1
   change x∈ Submodule.span u.B (Over.ofL K '' (I:Set u.A)) at hx
   induction hx using Submodule.span_induction with
   | mem x h=>
    obtain ⟨a,ha,rfl⟩:=h
    intro y
    rw [coord,Over.coord_ofL_mul]
    exact Ideal.mul_mem_right _ _ ha
   | zero=> simp
   | add a b _ _ ha hb=>
    intro y; rw [add_mul,map_add]; exact add_mem (ha y) (hb y)
   | smul a x _ h=>
    intro y; rw [smul_eq_mul,mul_comm a,mul_assoc]; exact h _
 · intro h
   rw [← Over.expand (RingOfIntegers.basis K) x]
   exact sum_mem fun i _=>
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h i))
def digit (d:ℝ):u.Channel where
 I:=Ideal.map (Over.ofL K) (u.gauge d)
 stable F U _ x hx:=by
  rw [u.mem_map_iff] at hx ⊢
  intro i
  rw [coord_oe]
  let f:=u.w.M.wact.e F U
  exact fun k=> (hx i k).apply f.toAddMonoidHom (fun t z=> f.map_smul t z)
 sat n hn x hx:=by
  rw [u.mem_map_iff] at hx ⊢
  exact fun i=> u.gauge_sat d _ n hn (by rw [← nsmul_eq_mul, ← map_nsmul]; exact hx i)
lemma digit_mem (d:ℝ) (x:u.B):
  x∈ (u.digit d).I↔ ∀ i k,W.Deep k d (u.coord i x):=
 u.mem_map_iff _ _
lemma digit_product (a b:ℝ):
  (u.digit a).port.Product (u.digit b).port (u.digit (a+b)).port:=by
 apply Channel.product
 change Ideal.map _ _* Ideal.map _ _≤ _
 rw [← Ideal.map_mul]
 exact Ideal.map_mono (u.gauge_mul ..)
lemma digit_nonpos {a:ℝ} (ha:a≤ 0) (x):(u.digit a).port x:=by
 refine Channel.full _ (top_unique ?_) x
 intro y _
 exact (u.digit_mem ..).mpr (fun _ _=> W.deep_nonpos ha)
def depth (a:ℝ):=
 Stage.Port.meet (fun b:Set.Iio a=> (u.digit b).port)
lemma depth_all (a):(u.depth a).All:=
 fun l _ hx t b=> (u.digit b).all l (hx b) t
lemma depth_ideal (a):(u.depth a).Ideal:=
 fun _ hx y b=> (u.digit b).ideal (hx b) y
lemma depth_stable (a):(u.depth a).Stable:=
 fun F U hu x hx b=> (u.digit b).port_stable F U hu x (hx b)
lemma depth_mono {a b} (h:a≤ b):u.depth b≤ u.depth a:=
 fun _ hx c=> hx ⟨c,lt_of_lt_of_le c.property h⟩
lemma depth_product (a b):
  (u.depth a).Product (u.depth b) (u.depth (a+b)):=by
 rintro x y hx hy ⟨c,hc:c< a+b⟩
 obtain ⟨d,hd,hd'⟩:=exists_between (show c-b< a by nlinarith)
 simpa using u.digit_product d (c-d) (hx ⟨_,hd'⟩) (hy ⟨_,show c-d< b by nlinarith⟩)
lemma depth_zero (x):u.depth 0 x:=
 fun b=> u.digit_nonpos (show b.val< 0 from b.property).le x
def depthTrack (d fee:ℝ):u.R.Track where
 port k r:=u.depth (r*d- k* fee)
 free:=by simpa using u.depth_zero
 all _ _:=u.depth_all _
 scalar _ _:=(u.depth_ideal _).scalar
 prod _ _ _ _:=by
  rw [Nat.cast_add,add_mul,add_mul,add_sub_add_comm]
  exact u.depth_product ..
def Paid (d:ℝ) (x:α→ 𝓞 K):=
 ∀ o:u.R.Point,u.depth (o.r* d) (o.e (u.hear x))
lemma paid_hit (d:ℝ) (x:α→ 𝓞 K):
   u.Paid d x↔
    ∀ i l,u.w.Hit l 0 d (fun a=> coeff i (x a)):=by
 constructor
 · intro hp i l V hV s a ha
   have pos:PosBand V:=by
    obtain ⟨_,_,h,t⟩:=l.pos
    exact ⟨_,_,h,s.trans t⟩
   have e:u.depth a (u.R.p.e l.F V (u.hear x)):=
    (u.depth_stable a).cell hV pos
     (isClosed_le (continuous_const (y:=a)) (continuous_id'.mul continuous_const))
     (fun q hq=> by simpa using ha q hq)
     (fun o ho=> u.depth_mono ho (hp o))
   apply W.deep_of_lt
   intro b hb
   have h:=((u.digit b).at_hear l.F V x).mp (e ⟨b,hb⟩)
   have g:=(u.digit_mem _ _).mp h i l.k
   rw [coord_recd] at g
   exact g
 · rintro h o ⟨a,ha⟩
   have op:IsOpen {r | a< r*d}:=
    isOpen_lt continuous_const (continuous_id'.mul continuous_const)
   obtain ⟨b,lo,hi,hb⟩:=reserve_band o.pos op ha
   let F:Frame S:=Classical.ofNonempty
   have e:(u.digit a).port (u.R.p.e F (F.slab b) (u.hear x)):=by
    rw [Channel.at_hear,digit_mem]
    intro i k
    rw [coord_recd]
    exact h i ⟨F,_,F.slab_cell b,Stage.slab_pos ..,k⟩
     _ (F.slab_cell b) Set.Subset.rfl a
     (fun q hq=> by rw [zero_add]; exact (show a< q.fst*d from hb hq).le)
   exact e.of_band o lo hi
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
 (u:Radio K S p α)
variable [PrismAPI] (v:FinEmb K p)
def tags (n:ℕ):u.Channel where
 I:=W.branch v 0^ n
 stable F U _ x hx:=by
  obtain ⟨P,_⟩:=PrismAPI.fine v 0 1 one_pos
  obtain ⟨y,rfl⟩:=(P.mem_branch_self ⟨0,le_rfl⟩ n x).mp hx
  apply (P.mem_branch_self ⟨0,le_rfl⟩ n _).mpr
  rw [← map_pow,P.overMap_eq,u.w.M.oe_scalar_mul]
  exact dvd_mul_right ..
 sat m hm x hx:=by
  obtain ⟨P,_⟩:=PrismAPI.fine v 0 1 one_pos
  apply (P.mem_branch_self ⟨0,le_rfl⟩ n _).mpr
  refine P.beta_cancel _ m (by rw [map_natCast]; exact_mod_cast hm.ne') n x ?_
  rw [map_natCast, ← nsmul_eq_mul]
  exact (P.mem_branch_self ⟨0,le_rfl⟩ n _).mp hx
lemma tag_free (x):(u.tags v 0).port x:=
 (u.tags v 0).full (show W.branch v 0^ 0= _ by simp) x
def tagTrack:u.R.Track where
 port n _:=(u.tags v n).port
 free:=u.tag_free v
 all n _:=(u.tags v n).all
 scalar n _:=(u.tags v n).ideal.scalar
 prod m n _ _:=Channel.product _ _ _ (pow_add (W.branch v 0) m n).ge
def Tagged (b:Band) (n:ℕ) (x:α→ 𝓞 K):=
 ∀ o:u.R.Point,b.a< o.r→ o.r< b.b→
  (u.tagTrack v).port n o.r (o.e (u.hear x))
lemma tagged_iff (b:Band) (n:ℕ) (x:α→ 𝓞 K):
   u.Tagged v b n x↔
    ∀ F:Frame S, ∀ j:Band,(b.a< j.a∧ j.b< b.b)→
     u.w.Tag F (F.slab j) v n x:=by
 let c:=u.tags v n
 constructor
 · rintro h F j ⟨lo,hi⟩
   exact (c.at_hear ..).mp (c.port_stable.cell
    (F.slab_cell j) (Stage.slab_pos ..) isClosed_Icc
    (fun _ hq=> ⟨hq.1.le,hq.2.le⟩)
    (fun o ho=> h o (lo.trans_le ho.1) (ho.2.trans_lt hi)))
 · intro h o l r
   obtain ⟨a,ha,ha'⟩:=exists_between l
   obtain ⟨d,hd',hd⟩:=exists_between r
   let j:Band:=⟨a,d,b.pos.trans ha,ha'.trans hd'⟩
   exact ((c.at_hear ..).mpr (h Classical.ofNonempty j ⟨ha,hd⟩)).of_band o ha' hd'
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Geo
open Real OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
lemma vol_nonneg (X:Type) [Finite X] [Nonempty X]:0≤ vol X:=
 log_nonneg (by exact_mod_cast Nat.card_pos (α:=X))
lemma level_bound {Q b:ℕ} (hb:b+1≤ Q) {s:ℝ}
  (h:vol (Level Q b)- vol (Level Q (b+1))≤ -s):
  vol (Level Q (b+1))≤ exp (log Q- s)* log Q:=by
 simp only [vol,Nat.card_eq_fintype_card,card_level] at h ⊢
 have hp:(0:ℝ)< Q.choose (b+1):=by exact_mod_cast Nat.choose_pos hb
 have hp' :(0:ℝ)< Q.choose b:=by exact_mod_cast Nat.choose_pos (by omega:b≤ Q)
 refine (log_le_log hp (show _≤ (Q:ℝ)^ (b+1) from by exact_mod_cast Nat.choose_le_pow ..)).trans ?_
 rw [log_pow]
 apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast show 1≤ Q by omega))
 apply (log_le_iff_le_exp (by positivity)).mp
 have he:(Q.choose (b+1):ℝ)* (b+1:ℕ)≤ (Q.choose b:ℝ)* Q:=by
  exact_mod_cast (Nat.choose_succ_right_eq Q b).le.trans
   (Nat.mul_le_mul_left _ (Nat.sub_le ..))
 have hh:=log_le_log (mul_pos hp (by positivity)) he
 rw [log_mul hp.ne' (by positivity),log_mul hp'.ne' (by exact_mod_cast show Q≠ 0 by omega)] at hh
 linarith only [h,hh]
lemma slant {K X:Type} [Field K] (v:AbsoluteValue K ℝ) [Finite X] [Nonempty X]
   {s:ℝ} (h: |s| < vol X):
   ∃ (Y R R' :Type) (_:Fintype Y) (_:Nonempty Y)
     (_:Fintype R) (_:Nonempty R) (_:Fintype R') (_:Nonempty R')
     (f:Cut v X Y R) (g:Cut v X Y R'),
     vol Y≤ exp (vol X- |s|)* vol X∧
     vol R≤ vol Y+ s∧ vol R'≤ vol Y- s∧
     f.eval+ g.eval∘ flipY= tmul (wire X K) (wire Y K):=by
 classical
 let Q:=Nat.card X
 let e:X≃ Fin Q:=Finite.equivFin X
 obtain ⟨b,hb,hp,hm⟩:=exists_level Q Nat.card_pos
   (show abs |s| < 1* log Q from by rw [abs_abs,one_mul]; exact h)
 let Y:=Level Q (b+1)
 let R:=Level Q (b+2)
 let R' :=Level Q b
 rw [one_mul] at hp hm
 have hv:vol Y≤ exp (vol X- |s|)* vol X:=level_bound (by omega) hm
 change vol R- vol Y≤ _ at hp
 change vol R'- vol Y≤ _ at hm
 have:Nonempty Y:=nonempty_Level (by omega)
 have:Nonempty R:=nonempty_Level hb
 have:Nonempty R' :=nonempty_Level (by omega)
 let f:Cut v X Y R:=⟨fun i r k=> create K (e i) k r,
   fun j t k=> contract K (e j) t k,
   fun _ _ _=> v_create ..,fun _ _ _=> v_contract ..⟩
 let g:Cut v X Y R' :=⟨fun i t k=> create K (e i) t k,
   fun j r k=> contract K (e j) k r,
   fun _ _ _=> v_create ..,fun _ _ _=> v_contract ..⟩
 have he:f.eval+ g.eval∘ flipY= tmul (wire X K) (wire Y K):=by
   funext ⟨⟨i,j⟩,r,t⟩
   change (∑ k:R,create K (e i) k r* contract K (e j) t k)+
      (create (b:=b) K (e i)* contract (b:=b) K (e j)) t r= _
   simp_rw [mul_comm (create K (e i) _ r)]
   erw [← Matrix.mul_apply, ← Matrix.add_apply,anticommutator]
   by_cases hij:i= j
   · simp [hij,Matrix.one_apply,wire,eq_comm]
   · simp [hij,wire]
 rcases abs_choice s with hs|hs
 · exact ⟨Y,R,R',inferInstance,inferInstance,inferInstance,inferInstance,
     inferInstance,inferInstance,f,g,hv,by linarith only [hp,hs],by linarith only [hm,hs],he⟩
 · refine ⟨Y,R',R,inferInstance,inferInstance,inferInstance,inferInstance,
     inferInstance,inferInstance,g,f,hv,by linarith only [hm,hs],by linarith only [hp,hs], ?_⟩
   funext ⟨q,r,t⟩
   rw [Pi.add_apply,add_comm]
   simpa [flipY,wire,eq_comm] using congrFun he (q,t,r)
end OAI.NumberTheory.RankCircuits.Geo
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot
variable {S:Type}
def Near (d:S→ S→ ℝ) (site:Knot→ S) (t length h η:ℝ):Prop:=
 ∀ i j, |d (site i) (site j)- |coord t i- coord t j| * length| *
  (1+ |h|)≤ η
variable {t length:ℝ}
private lemma Near.err {d:S→ S→ ℝ} {site:Knot→ S} {h η:ℝ}
  (hn:Near d site t length h η)
  {A v:ℝ} (ha:0≤ A) (hv:0≤ v) (hb:v≤ A* (1+|h|))
  (i j:Knot):
  |v* d (site i) (site j)- v* (|coord t i- coord t j| * length)| ≤ A*η:=by
 rw [← mul_sub,abs_mul,abs_of_nonneg hv]
 refine le_trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) ?_
 rw [mul_assoc,mul_comm (1+ |h|)]
 exact mul_le_mul_of_nonneg_left (hn i j) ha
section
variable {K X Y:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k)
 [Fintype X] [Fintype Y]
def Routes (V:Quad X Y→ K) (site:Knot→ S) (t s e:ℝ) (q:Knot):Prop:=
 ∀ (i j:Knot),j= i∨ j= q→
  p.val ((Layout.wire (site i) (site j) X).prod (Layout.wire (site R) (site L) Y)) V≤
   ↑(p.dist (site R) (site L)* vol Y+ (coord t i- coord t j)* s+ e)
private lemma abs_LR (ht:t∈ Set.Icc 0 1) (i:Knot):
  |coord t L- coord t i| = coord t i∧ |coord t R- coord t i| = 1- coord t i:=by
 simpa [coord,Set.mem_Icc] using coord_mem ht i
private lemma ideal (ht:t∈ Set.Icc 0 1)
   {s r u:ℝ} {q q' :Knot}
   (hq:(q= L∧ q'= R∧ (r-u)*length≤ s)∨
     (q= R∧ q'= L∧ (r-u)*length≤ -s))
   (i j:Knot) (hj:j= i∨ j= q):
   u* (|coord t q'- coord t i| * length+ |coord t q- coord t j| * length)+
      r* (|coord t i- coord t j| * length)≤
     length* u+ (coord t i- coord t j)* s:=by
 rw [abs_sub_comm (coord t i)]
 rcases hj with rfl | rfl
 · rcases hq with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩<;>
     rw [(abs_LR ht _).1,(abs_LR ht _).2,sub_self,abs_zero]<;> exact le_of_eq (by ring)
 · rw [sub_self,abs_zero]
   rcases hq with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩<;>
     rw [(abs_LR ht _).1,(abs_LR ht _).2,coord]
   · linarith only [mul_le_mul_of_nonneg_right h (coord_mem ht i).1]
   · linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (coord_mem ht i).2)]
private lemma by_charge (ht:t∈ Set.Icc 0 1) {s r:ℝ} {q q' :Knot}
  (hq:(q= L∧ q'= R∧ (r-vol Y)*length≤ s)∨
    (q= R∧ q'= L∧ (r-vol Y)*length≤ -s))
  {site:Knot→ S} {h η:ℝ} (hn:Near p.dist site t length h η)
  [Nonempty X] [Nonempty Y]
  {A:ℝ} (ha:0≤ A) (hx:vol X≤ A* (1+|h|)) (hy:vol Y≤ A* (1+|h|))
  (hr0:0≤ r) (hr:r≤ A* (1+|h|))
  {V:Quad X Y→ K}
  (hv: ∀ x y,p.val ((Layout.wire x y X).prod (Layout.wire (site R) (site L) Y)) V≤
    ↑(charge p.dist x y (site q') (site q) x y (vol X) (vol Y) r))
  :Routes p V site t s (6* A* η) q:=by
 intro i j hj
 refine (hv _ _).trans (WithBot.coe_le_coe.mpr ?_)
 have xe (k):=le_of_abs_le (hn.err ha (vol_nonneg _) hx k k)
 simp only [sub_self,abs_zero,zero_mul,mul_zero,sub_zero] at xe
 have ye:=hn.err ha (vol_nonneg _) hy
 have rl:=(abs_le.mp (ye R L)).1
 rw [coord,coord,sub_zero,abs_one,one_mul] at rl
 unfold charge
 linarith only [ideal ht hq i j hj,xe i,xe j,le_of_abs_le (ye q' i),
  le_of_abs_le (ye q j),rl,le_of_abs_le (hn.err ha hr0 hr i j)]
private lemma routes_zero (site:Knot→ S) (t s e:ℝ) (q:Knot):
  Routes p (0:Quad X Y→ K) site t s e q:=by
 intros i j _
 rw [p.val_zero]
 exact bot_le
private lemma routes_id (ht:t∈ Set.Icc 0 1) [Nonempty X] {s:ℝ} {q:Knot}
   (hq:(q= L∧ vol X* length≤ s)∨ (q= R∧ vol X* length≤ -s))
   {site:Knot→ S} {h η:ℝ} (hn:Near p.dist site t length h η)
   {A:ℝ} (ha:0≤ A) (hx:vol X≤ A* (1+|h|)):
   Routes p (tmul (wire X K) (wire Unit K)) site t s (6* A* η) q:=by
 have hu:vol Unit= 0:=by simp [vol]
 apply by_charge p ht (r:=vol X) (q':=if q= L then R else L) _ hn ha hx
   (by rw [hu]; positivity) (vol_nonneg _) hx
 · intro x y
   rw [p.val_tmul,p.val_wire,p.val_wire, ← WithBot.coe_add,WithBot.coe_le_coe]
   unfold charge
   change p.dist _ _* vol X+ _* vol Unit≤ _
   rw [hu]
   linarith only [mul_nonneg (vol_nonneg X) (add_nonneg (p.dist_nonneg x x) (p.dist_nonneg y y))]
 · rcases hq with ⟨rfl,h⟩|⟨rfl,h⟩<;> simp [hu,h]
end
lemma splice (ht:t∈ Set.Icc 0 1) (hl:0≤ length) {C:ℝ} (hc:0≤ C) (c:ℝ):
   ∃ D:ℝ,0≤ D∧ ∀ {S K X:Type} [Field K] {v:AbsoluteValue K ℝ}
    {na:Bool} {k:ℝ} (p:QPrice S v na k) [Fintype X] [Nonempty X]
    {site:Knot→ S} {h η:ℝ},Near p.dist site t length h η→ vol X≤ C+ |h| →
    ∃ (Y:Type) (_:Fintype Y) (_:Nonempty Y) (V V' :Quad X Y→ K),
      V+ V'= tmul (wire X K) (wire Y K)∧
      Routes p V site t (length*h+ c) (D* η) L∧
      Routes p V' site t (length*h+ c) (D* η) R:=by
 let b:=c/ length
 let A:=(1+ exp (C+ |b|))* (C+1)
 have ha:0≤ A:=by unfold A; positivity
 refine ⟨6*A,by positivity, ?_⟩
 intro S K X _ v na k p _ _ site h η hn hx
 have hb:vol X+ exp (C+ |b|)* vol X≤ A* (1+ |h|):=by
   rw [← one_add_mul]
   unfold A
   rw [mul_assoc _ (C+1)]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   linarith only [hx,mul_nonneg hc (abs_nonneg h)]
 have hX:vol X≤ A* (1+ |h|):=
   le_trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (vol_nonneg X))) hb
 rcases le_or_gt (vol X* length) (length*h+c) with he|he
 · exact ⟨Unit,inferInstance,inferInstance,_,0,add_zero _,
    routes_id p ht (.inl ⟨rfl,he⟩) hn ha hX,routes_zero p _ _ _ _ _⟩
 rcases le_or_gt (vol X* length) (-(length*h+c)) with he'|he'
 · exact ⟨Unit,inferInstance,inferInstance,0,_,zero_add _,routes_zero p _ _ _ _ _,
    routes_id p ht (.inr ⟨rfl,he'⟩) hn ha hX⟩
 have hpos:0< length:=
   hl.lt_of_ne (by intro h0; rw [← h0] at he he'; linarith only [he,he'])
 have heq:(h+b)*length= length*h+c:=by
   rw [add_mul,div_mul_cancel₀ _ hpos.ne',mul_comm h]
 rw [← heq] at he he' ⊢
 rw [← neg_mul] at he'
 have hs:=lt_of_mul_lt_mul_right he hl
 have hs' :=lt_of_mul_lt_mul_right he' hl
 obtain ⟨Y,I,J,_,_,_,_,_,_,f,g,hy,hi,hj,he⟩:=slant v (max_lt hs hs')
 have hfee:vol X+ vol Y≤ A* (1+ |h|):=by
   refine le_trans (add_le_add le_rfl (le_trans hy (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr ?_) (vol_nonneg _)))) hb
   have ht: |h| ≤ |h+b| + |b| :=by simpa using abs_add_le (h+b) (-b)
   linarith only [hx,ht]
 have hY:vol Y≤ A* (1+ |h|):=
   le_trans (le_add_of_nonneg_left (vol_nonneg _)) hfee
 refine ⟨Y,inferInstance,inferInstance,_,_,he, ?_, ?_⟩
 · apply by_charge p ht (r:=vol I) (.inl ⟨rfl,rfl,?_⟩) hn ha hX hY
    (vol_nonneg _) (by linarith only [hi,hfee,hs]) (fun x y=> estimate p f ..)
   apply mul_le_mul_of_nonneg_right _ hl
   linarith only [hi]
 · apply by_charge p ht (r:=vol J) (.inr ⟨rfl,rfl,?_⟩) hn ha hX hY
    (vol_nonneg _) (by linarith only [hj,hfee,hs']) (fun x y=> estimate_flip p g ..)
   rw [← neg_mul]
   apply mul_le_mul_of_nonneg_right _ hl
   linarith only [hj]
end OAI.NumberTheory.RankCircuits.Geo
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot
open scoped Classical
variable {J S K:Type}
 [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
lemma leg_vol_le {A X:Type} [Finite A] [Nonempty A] [Finite X]
  (M:Layout S A) (s:S) (g:A→ X)
  (h: ∀ a b,g a= g b→ M.rel s a b):
  vol (M.Leg s)≤ vol X:=by
 apply log_le_log (by exact_mod_cast Nat.card_pos)
 norm_cast
 refine Nat.card_le_card_of_injective (fun x=> g x.out) ?_
 intro x y e
 simpa only [M.coord_out] using (M.coord_eq_iff ..).mpr (h _ _ e)
def place (site:J→ Knot→ S) (z:Grid J):J→ S:=fun j=> site j (z j)
def sched (site:J→ Knot→ S) (z:Grid J):J⊕ S→ S:=Sum.elim (place site z) id
def Controls (p:QPrice S v na k) (site:J→ Knot→ S)
  (cap:J→ ℝ) (F:Grid J→ ℝ) (B:ℝ):Prop:=
 ∀ {A:Type} [Finite A] [Nonempty A] (M' :Layout (J⊕ S) A),
  (∀ j,vol (M'.Leg (.inl j))≤ cap j)→ ∀ (T:A→ K) (r:ℝ),
  (∀ z,p.val (M'.map (sched site z)) T≤ ↑(r+ F z))→
  p.val (M'.map (sched site (fun _=> M))) T≤ ↑(r+B)
variable {p:QPrice S v na k} {site:J→ Knot→ S}
variable {cap:J→ ℝ} {F:Grid J→ ℝ} {B:ℝ}
lemma Controls.mono {B' :ℝ} (h:Controls p site cap F B) (le:B≤ B'):
  Controls p site cap F B' :=by
 intro A _ _ N hN T r hT
 exact (h N hN T r hT).trans (WithBot.coe_le_coe.mpr (by gcongr))
private lemma focus (j:J)
   (h: ∀ {X I:Type} [Fintype X] [Nonempty X] [Finite I] [Nonempty I]
    (N:Layout (J⊕ S) I) (_:Sum.inl j∉ N.supp),
    let M' :=(Layout.atom (.inl j) X).prod N
    vol X≤ cap j→
    (∀ l,vol (M'.Leg (.inl l))≤ cap l)→
    ∀ (T:X× I→ K) (r:ℝ),
    (∀ z,p.val (M'.map (sched site z)) T≤ ↑(r+ F z))→
    p.val (M'.map (sched site (fun _=> M))) T≤ ↑(r+B)):
   Controls p site cap F B:=by
 intro A _ _ M' hM T r hT
 obtain ⟨X,I,_,_,_,N,e,hcard,hj,rfl⟩:=M'.exists_split (.inl j)
 have:Nonempty I:=⟨(e Classical.ofNonempty).2⟩
 let:=Fintype.ofFinite X
 simp_rw [Layout.map_comap] at hT ⊢
 rw [show T= (T∘ e.symm)∘ e by ext; simp] at hT ⊢
 simp_rw [p.val_comap] at hT ⊢
 refine h N hj ?_ ?_ _ _ hT
 · simpa only [vol,hcard] using hM j
 · intro l
   let N' :=(Layout.atom (.inl j) X).prod N
   refine le_trans (leg_vol_le _ _ ((N'.comap e).coord (.inl l)∘ e.symm) ?_) (hM l)
   intro x y he
   have a:=((N'.comap e).coord_eq_iff _ _ _).mp he
   change N'.rel _ (e _) (e _) at a
   simpa only [Equiv.apply_symm_apply] using a
private lemma sched_update {I:Type} (N:Layout (J⊕ S) I)
   (j:J) (hj:Sum.inl j∉ N.supp) (z:Grid J) (q:Knot):
   N.map (sched site (Function.update z j q))= N.map (sched site z):=by
 apply N.map_congr
 rintro (l|s) hs
 · change site l _= site l (z l)
   have ne:l≠ j:=by rintro rfl; contradiction
   rw [Function.update_of_ne ne]
 · rfl
private abbrev child {A:Type} (M' :Layout (J⊕ S) A) (site:J→ Knot→ S) (j:J) (Y:Type):=
 M'.prod (Layout.wire (.inr (site j R)) (.inr (site j L)) Y)
private lemma child_val {A:Type} (N:Layout (J⊕ S) A)
  (j:J) (z:Grid J) (Y:Type):
  (child N site j Y).map (sched site z)=
   (N.map (sched site z)).prod (Layout.wire (site j R) (site j L) Y):=by
 simp only [child,Layout.wire,Layout.map_prod,Layout.map_atom]
 rfl
private lemma on_branch (j:J) {t s e:ℝ} {q:Knot}
   (hq:Controls p site cap (shave t F j s q) B)
   {X Y I:Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
   [Finite I] [Nonempty I]
   (N:Layout (J⊕ S) I) (hj:Sum.inl j∉ N.supp)
   (T:X× I→ K) (r:ℝ)
   (V:Quad X Y→ K) (hV:Routes p V (site j) t s e q):
   let N' :=(Layout.atom (.inl j) X).prod N
   (∀ l,vol (N'.Leg (.inl l))≤ cap l)→
   (∀ z,p.val (N'.map (sched site z)) T≤ ↑(r+ F z))→
   p.val ((child N' site j Y).map (sched site (fun _=> M))) (join T V)≤
     ↑(r+ e+ p.dist (site j R) (site j L)* vol Y+ B):=by
 intro N' hN hT
 refine hq _ ?_ _ _ ?_
 · intro l
   refine le_trans (leg_vol_le _ _ (N'.coord (.inl l)∘ Prod.fst) ?_) (hN l)
   intro x y he
   exact ⟨(N'.coord_eq_iff ..).mp he,by simp [Layout.wire]⟩
 · intro z
   rw [child_val]
   have split (z):N'.map (sched site z)=
      (Layout.atom (site j (z j)) X).prod (N.map (sched site z)):=by
     rw [show N'= (Layout.atom (.inl j) X).prod N from rfl,Layout.map_prod,Layout.map_atom]
     rfl
   simp_rw [split] at hT ⊢
   unfold shave
   rcases min_choice (F z) (F (Function.update z j q)+ (coord t (z j)- coord t q)* s) with hl|hr
   · rw [hl]
     refine (val_join p _ T V _ _ _ _).trans ((add_le_add (hT z) (hV _ _ (.inl rfl))).trans ?_)
     rw [← WithBot.coe_add,WithBot.coe_le_coe]
     exact le_of_eq (by ring)
   · rw [hr]
     have hl:=hT (Function.update z j q)
     rw [sched_update N j hj,Function.update_self] at hl
     refine (val_join p _ T V _ _ _ _).trans ((add_le_add hl (hV _ _ (.inr rfl))).trans ?_)
     rw [← WithBot.coe_add,WithBot.coe_le_coe]
     exact le_of_eq (by ring)
variable [Fintype S]
def toll (p:QPrice S v na k):=p.width Finset.univ* log 2
lemma toll_nonneg (p:QPrice S v na k):0≤ toll p:=
 mul_nonneg (p.width_nonneg _) (log_nonneg (by norm_num))
lemma Controls.split {t s e:ℝ} {j:J}
  (hL:Controls p site cap (shave t F j s L) B)
  (hR:Controls p site cap (shave t F j s R) B)
  (h: ∀ {X:Type} [Fintype X] [Nonempty X],vol X≤ cap j→
   ∃ (Y:Type) (_:Fintype Y) (_:Nonempty Y) (V V' :Quad X Y→ K),
    V+ V'= tmul (wire X K) (wire Y K)∧
    Routes p V (site j) t s e L∧ Routes p V' (site j) t s e R):
  Controls p site cap F (B+ e+ toll p):=by
 have:Nonempty S:=⟨site j M⟩
 apply focus j
 intro X I _ _ _ _ N hj N' hx hN T r hT
 obtain ⟨Y,_,_,V,V',he,hv,hv'⟩:=h hx
 have both:=max_le (on_branch j hL N hj T r V hv hN hT)
  (on_branch j hR N hj T r V' hv' hN hT)
 have u:=le_trans (p.val_add_le Finset.univ_nonempty (by simp) _ _) (add_le_add both le_rfl)
 rw [join_add T he,child_val,p.val_tmul,p.val_wire, ← WithBot.coe_add] at u
 refine WithBot.le_of_add_le_add_right (by simp only [ne_eq,WithBot.coe_ne_bot,not_false_eq_true]) (u.trans ?_)
 rw [← WithBot.coe_add,WithBot.coe_le_coe]
 unfold toll vol
 exact le_of_eq (by ring)
end OAI.NumberTheory.RankCircuits.Geo
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {S:Scene} {a:Chart S ι} {B:Beacon A a} {g:B.Good} {C:B.Coast}
variable {K α:Type} [Field K]
open Mist
namespace Beacon
open scoped Pointwise
variable [NumberField K] [Finite α] [Nonempty α] {P:Cabin C α} {d:ℝ}
variable {H:Config.Costs S K} {v:FinEmb K two} {R:Arena H v}
variable [Fintype A.Wire]
def toll (B:Beacon A a):= ∑ i,B.depth i*(Real.log 2*(A.color i).mass)
def Radar (H:Config.Costs S K) (v:FinEmb K two) (C:B.Coast):=
 ∀ p,B.J.credit- B.toll> p→
 ∃ (d:ℝ) (t:A.Wire→ℝ),0< d∧(∀ i,0≤t i)∧
 ∀ {α:Type} [Finite α] [Nonempty α] (P:Cabin C α) (c:Config S K α),c.Valid→
  P.Shield d c→P.Back t c→
  H.cost (.fin ⟨two,v⟩) (c+P.In K)+p≤H.cost (.fin ⟨two,v⟩) (c+P.Out K)
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace
variable {ι:Type} [Fintype ι] {A:Problem ι}
variable {S:Scene} {a:Chart S ι} {B:Beacon A a} {g:B.Good} {C:B.Coast}
variable {K α:Type} [Field K]
open Mist
namespace Beacon
open scoped Pointwise
def val (z:ZMod 2):Cp two:=z.val
lemma unit_val (z): ‖val z‖ ≤ 1:=by
 rcases show z.val=0∨z.val=1 by fin_cases z<;> decide with h|h<;> rw [val,h]<;> simp
namespace Cabin
def pin (P:Cabin C α) (i):=val∘ P.wire i
lemma unit (P:Cabin C α) (i) (k): ‖P.pin i k‖ ≤ 1:=unit_val _
lemma sound {M:Model.{1} S (Cp two)} (x:M.Symbol α) (P:Cabin C α) (i):
  High 0 (x.val (P.pin i)):=
 .value x fun k=>by simpa [High] using P.unit i k
lemma Shield.pin {P:Cabin C α} {d:ℝ} {c:Config S K α}
  (h:P.Shield d c) (i):c.Holds (S.core 0) (P.pin i):=
 (h.held (.inl i)).comp val
variable [NumberField K] [Finite α] [Nonempty α] {P:Cabin C α} {d:ℝ}
variable {H:Config.Costs S K} {v:FinEmb K two} {R:Arena H v}
variable {M:Model.{1} S (Cp two)} {x:M.Symbol α}
variable {c:Config S K α} {ts:Multiset (ATest S (Cp two) α)}
lemma Shield.clear (h:P.Shield d c) (hd:0< d) (acc:Accepts R c ts x) (ok:Valid c ts)
  (q:C.Port):
  let y:=x.val (val∘ P.send q)
  High (Real.log 2) (y- (M.act.e (frame a)) (halo (C.color q) d) y):=by
 intro y
 let z (f):((frame a)).M:=dual ι (dab (C.color q) d f)
 let U (s:Finset (Face ι)):Set ((frame a)).M:={t | ∀ f∈s,⟪z f,t⟫ < (Real.log 2)}
 have lp:0< (Real.log 2):=by positivity
 have aux (s) (sub:s⊆(C.color q).faces):IsCell (U s)∧High (Real.log 2) (y- (M.act.e (frame a)) (U s) y):=by
  induction s using Finset.cons_induction with
  | empty=>
   rw [show U ∅ = univ by simp [U],M.act.univ,sub_self]
   exact ⟨.univ,.zero⟩
  | cons f s nf ih=>
   obtain ⟨u,i⟩:=ih fun k hk=>sub (Finset.mem_cons.mpr (.inr hk))
   rw [show U (.cons f s nf)=U s∩ half (z f) (Real.log 2) by ext; simp [U,and_comm]]
   by_cases zero:z f=0
   · rw [show half (z f) (Real.log 2)=univ by ext; simp [zero,lp],inter_univ]
     exact ⟨u,i⟩
   have cut:IsCut (U s) (z f) (Real.log 2):=⟨u,zero,fun _=>lp.ne'⟩
   refine ⟨cut.left,?_⟩
   rw [← M.act.cut (frame a) cut,← sub_sub] at i
   refine i.redo (acc.wall ok (fun _=>unit_val _) ((h.held q).comp val) (z f)
     ((h.dry q f (sub (Finset.mem_cons_self ..))).comp val)
     cut.flip.left (fun t ht=> ?_))
   exact (neg_lt_neg_iff.mp ((inner_neg_left ..).symm.trans_lt ht.2)).le
 rw [show halo (C.color q) d=U (C.color q).faces by
  ext t; change _↔ ∀ f∈_,⟪dual ι _,t⟫ < (Real.log 2); simp only [halo_iff _ hd,dual_inner]]
 exact (aux _ (Finset.Subset.refl _)).2
lemma Shield.focal (h:P.Shield d c) (hd:0< d) (acc:Accepts R c ts x) (ok:Valid c ts)
  (i):
  High (Real.log 2) (x.val (P.pin i)- (M.act.e (frame a)) (halo (A.color i) d) (x.val (P.pin i))):=
 h.clear hd acc ok (.inl i)
end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→ Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→ G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→ Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→ Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→ Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za (u:Prog.Env G) (P:G→ Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv (u:Prog.Env G) (A:G→ Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zn (u:Prog.Env G) (F:G→ Type v):=Prog.readType G F u
private abbrev zw (u:Prog.Env G) (P:G→ Prop):=Prog.readProp G P u
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
open Matrix
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open ShelfModel
section
variable {j:Stage} {I J:Obj} [HIdx J] {A B:Sample→Type}
variable {n:fixed ℕ} {N:Sample→ℕ}
private theorem zm63 (h:Rep j n N):Rep j (HZMod n) (fun i=>ZMod (N i)):=by
 unfold HZMod Pin21.obj Pin21.ad
 exact zt (zp zm h)
private theorem wr63 {z:HZMod n} {x:fixed ℝ} {Z:∀i,ZMod (N i)} {X:Sample→ℝ}
 (h:Rep j n N) (k:Rep j z Z) (g:Rep j x X):
 Tr j (Wrap z x) (fun i=>Covers (Z i) (X i)):=by
 unfold Wrap
 exact tr_readProp _ _ _ _ (zp (zp (zp zm h) k) g)
private theorem un63 {z:Arr I (HZMod n)} {Z:∀i,A i→ZMod (N i)}
 (a:Rep j I A) (h:Rep j n N) (k:Rep j z Z):
 Rep j (unwind z) (fun i v=>torLift (Z i v)):=by
 unfold unwind
 exact zr (zp (zp (zp zm a) h) k)
private lemma fi63 (h:Rep j J B) (f:∀i,Fintype (B i)):
 Rep j (idxFin (I:=J)) f:=by
 obtain ⟨x,hx⟩:=(rep_FintObj h).exists_represented f
 have e:x=idxFin (I:=J):=congrArg (@HIdx.idxFin J) (Subsingleton.elim (α:=HIdx J) ⟨x,idxDec⟩ inferInstance)
 exact e ▸ hx
private lemma de63 (h:Rep j J B) (f:∀i,DecidableEq (B i)):
 Rep j (idxDec (I:=J)) f:=by
 obtain ⟨x,hx⟩:=(rep_DecEqObj h).exists_represented f
 have e:x=idxDec (I:=J):=congrArg (@HIdx.idxDec J) (Subsingleton.elim (α:=HIdx J) ⟨idxFin,x⟩ inferInstance)
 exact e ▸ hx
private theorem matrix63 {m:HMatrix I J ℤ} {M:∀i,Matrix (A i) (B i) ℤ}
 (a:Rep j I A) (b:Rep j J B) (h:Rep j m M):
 Rep j (hzm m) (fun i=>Frames.zm (M i)):=by
 exact zr (zp (zp (zp zm a) b) h)
variable [∀i,Fintype (B i)] [∀i,DecidableEq (B i)]
private theorem mv63 {m:HMatrix I J ℝ} {M:∀i,Matrix (A i) (B i) ℝ}
 {v:Arr J (fixed ℝ)} {V:∀i,B i→ℝ}
 (a:Rep j I A) (b:Rep j J B) (h:Rep j m M) (w:Rep j v V):
 Rep j (hmvec m v) (fun i=>M i*ᵥ V i):=by
 exact zr (zp (zp (zp (zp (zp (zp zm a) b) (fi63 b (fun _=>inferInstance)))
  (de63 b (fun _=>inferInstance))) h) w)
private theorem gl63 {m:HGL J ℤ} {M:∀i,GL (B i) ℤ}
 (b:Rep j J B) (h:Rep j m M):
 Rep j (hm m) (fun i=>(M i).val):=by
 exact zr (zp (zp (zp (zp zm b) (fi63 b (fun _=>inferInstance)))
  (de63 b (fun _=>inferInstance))) h)
private theorem inv63 {m:HGL J ℤ} {M:∀i,GL (B i) ℤ}
 (b:Rep j J B) (h:Rep j m M):
 Rep j m⁻¹ (fun i=>(M i)⁻¹):=by
 exact zr (zp (zp (zp (zp zm b) (fi63 b (fun _=>inferInstance)))
  (de63 b (fun _=>inferInstance))) h)
end
section
variable {j:Stage} {I:Obj} {A:Sample→Type} {x y:Arr I (fixed ℝ)}
 {X Y:∀i,A i→ℝ}
private lemma minus63 (a:Rep j I A) (hx:Rep j x X) (hy:Rep j y Y):
 Rep j (x-y) (fun i=>X i- Y i):=by
 have h:Rep j (opack fun k=>(x-y) k) (fun i=>X i-Y i):=by
  refine opack_rep _ _ _ _ _ _ a (rep_std _ ℝ) ?_
  intro k r v e
  rw [Arr.sub_apply]
  exact ps (rep_ieval (a.reidx r) (rep_std _ ℝ) (hx.reidx r) e)
   (rep_ieval (a.reidx r) (rep_std _ ℝ) (hy.reidx r) e)
 have he:x-y=opack fun k=>(x-y) k:=by
  apply arr_ext
  intro k
  obtain ⟨r,v,e⟩:=a.exists_rep k
  rw [Arr.sub_apply]
  exact (ps (rep_ieval (a.reidx r) (rep_std _ ℝ) (hx.reidx r) e)
   (rep_ieval (a.reidx r) (rep_std _ ℝ) (hy.reidx r) e)).unique
   (rep_ieval (a.reidx r) (rep_std _ ℝ) (h.reidx r) e)
 exact he.symm ▸ h
variable {n:fixed ℕ} {N:Sample→ℕ} {v w:Arr I (HZMod n)} {V W:∀i,A i→ZMod (N i)}
private lemma val63 {c:HZMod n} {C:∀i,ZMod (N i)} (h:Rep j n N) (k:Rep j c C):
 Rep j (HZMod.val c) (fun i=>(C i).val):=by
 exact zr (zp (zp zm h) k)
private lemma diff63 (a:Rep j I A) (h:Rep j n N) (hv:Rep j v V) (hw:Rep j w W):
 Rep j (opack fun k=>(HZMod.val (v k):fixed ℝ)-(HZMod.val (w k):fixed ℝ))
 (fun i k=>((V i k).val:ℝ)-((W i k).val:ℝ)):=by
 refine opack_rep _ _ _ _ _ _ a (rep_std _ ℝ) ?_
 intro k r d e
 have b:=a.reidx r
 have u:=h.reidx r
 exact ps (phnat (val63 u (rep_ieval b (zm63 u) (hv.reidx r) e)))
  (phnat (val63 u (rep_ieval b (zm63 u) (hw.reidx r) e)))
end
private abbrev rr63:=ad sx rack
private abbrev rj63 (E:EC.Env):=ad rr63 (job E)
private lemma markV63:Val rr63 Marker (fun i=>i.2.Marker):=
 ⟨fun h=>rep_hfin (Lift.rep_map Rack.markers h.2)⟩
private lemma bitV63:Val rr63 Bit (fun i=>i.2.Bit):=
 ⟨fun h=>rep_prod (rep_hfin (Lift.rep_map Rack.slots h.2))
   (rep_prod (rep_hfin (Lift.rep_map Rack.breadth h.2))
    (rep_prod (rep_hfin (Lift.rep_map Rack.batch h.2)) (rep_std _ Bool)))⟩
private lemma tileV63:Val rr63 Tile (fun i=>i.2.Tile):=(im rr63 Tile).val
private lemma mvV63:Val rr63 Move (fun i=>i.2.Move):=(im rr63 Move).val
private lemma packetV63 (E:EC.Env):Val (rj63 E) (Packet E) (fun i=>i.1.2.Packet i.2):=
 ⟨fun h=>zt (zp (zp zm h.1.2) h.2)⟩
private lemma marksV63 (E:EC.Env):Val (rj63 E) (Marks E) (fun i=>i.1.2.Marks i.2):=
 ⟨fun h=>rep_arr (markV63.get h.1) (zm63 (show Rep _ (masterN E) _ from zr (zp zm h.2)))⟩
private lemma bitsV63 (E:EC.Env):Val rr63 (Bits E) (fun i=>i.2.Bits E):=
 ⟨fun h=>rep_arr (bitV63.get h) (zm63 (show Rep _ (radix E) _ from rep_std _ E.ℓ))⟩
private lemma rowV63:Val rr63 Row (fun i=>i.2.Row):=
 ⟨fun h=>rep_prod (rep_hfin (Lift.rep_map Rack.levels h.2))
   (rep_prod (rep_std _ Bool) (rep_hfin (Lift.rep_map Rack.copies h.2)))⟩
private lemma colV63:Val rr63 Col (fun i=>i.2.Col):=(im rr63 Col).val
variable (E:EC.Env) (g:Move) (b:Tile) (s:(NSA.fixed ℝ)) (x:Packet E)
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
theorem rewrap (y:Marks E):
   let B:=hzg (moveBend g b)
   let e:=haze E g b s x
   let z:=markResid E x y
   let z':=markResid E (movePacket E g b x) (decoded E g b (glow E s x) y)
   (∀ i,Wrap (z' i) ((hmvec (hm B) (unwind z)+ e) i))∧
   ∀ i,Wrap (z i) (hmvec (hm B⁻¹) (unwind z'- e) i):=by
 dsimp only
 rw [← hzg_inv,hm_hzg,hm_hzg]
 unfold haze missing
 generalize glow E s x= d
 let ctx:=(extend (extend (extend (extend (extend (rj63 E) g (prev mvV63)) b (prev (prev tileV63))) x (prev (prev (packetV63 E)))) y (prev (prev (prev (marksV63 E))))) d (prev (prev (prev (prev (prev (bitsV63 E)))))))
 obtain ⟨j,F,h⟩:=ctx.ok
 have hd:=h.2
 have hy:=h.1.2
 have hx:=h.1.1.2
 have hb:=h.1.1.1.2
 have hg:=h.1.1.1.1.2
 have hj:=h.1.1.1.1.1.2
 have hr:=h.1.1.1.1.1.1.2
 let R:=fun i=>(F i).1.1.1.1.1.1.2
 let J:=fun i=>(F i).1.1.1.1.1.2
 let G:=fun i=>(F i).1.1.1.1.2
 let T:=fun i=>(F i).1.1.1.2
 let X:=fun i=>(F i).1.1.2
 let Y:=fun i=>(F i).1.2
 let D:=fun i=>(F i).2
 let P:=fun i=>(G i).paint (T i)
 have mh:Rep j Marker (fun i=>(R i).Marker):=markV63.get h.1.1.1.1.1.1
 have bh:Rep j Bit (fun i=>(R i).Bit):=bitV63.get h.1.1.1.1.1.1
 have ph:Rep j (Packet E) (fun i=>(R i).Packet (J i)):=(packetV63 E).get h.1.1.1.1.1
 have nh:Rep j (masterN E) (fun i=>(J i).d):=zr (zp zm hj)
 have rh:Rep j (radix E) (fun _=>E.ℓ):=zs _
 have GH:Rep j (moveBend g b) (fun i=>(P i).bend):=zr (zp (zp (zp zm hr) hg) hb)
 have DH:Rep j (moveDelta g b) (fun i=>(P i).delta):=zr (zp (zp (zp zm hr) hg) hb)
 have bitsH:Rep j (Igneous.bits x) (fun i=>(X i).2.1):=zr (zp (zp (zp zm hr) hj) hx)
 have mp:Rep j (movePacket E g b) (fun i=>Rack.paintPacket (J i) (P i)):=zr (zp (zp (zp (zp zm hr) hj) hg) hb)
 have dec:Rep j (decoded E g b) (fun i=>relabel (J i) (P i)):=zr (zp (zp (zp (zp zm hr) hj) hg) hb)
 have mark:=rep_arr mh (zm63 nh)
 have xp:=rep_hevalEq ph ph mp hx
 have yp:=rep_hevalEq mark mark (rep_ieval (rep_arr bh (zm63 rh)) (rep_equiv mark mark) dec hd) hy
 have pz:Rep j (markResid E x y) (fun i=>Y i-(X i).1):=zr (zp (zp (zp (zp zm hr) hj) hy) hx)
 have pz':Rep j (markResid E (movePacket E g b x) (decoded E g b d y))
   (fun i=>relabel (J i) (P i) (D i) (Y i)-(Rack.paintPacket (J i) (P i) (X i)).1):=zr (zp (zp (zp (zp zm hr) hj) yp) xp)
 have e:=mv63 mh bh (matrix63 mh bh DH) (diff63 bh rh hd bitsH)
 have w:=mv63 mh mh (matrix63 mh mh (gl63 mh GH)) (un63 mh nh pz)
 have w':=mv63 mh mh (matrix63 mh mh (gl63 mh (inv63 mh GH))) (minus63 mh (un63 mh nh pz') e)
 constructor
 · intro i
   obtain ⟨r,k,q⟩:=mh.exists_rep i
   rw [Arr.add_apply]
   have a:=mh.reidx r
   have n:=nh.reidx r
   have u:=rep_ieval a (zm63 n) (pz'.reidx r) q
   have v:=pa (rep_ieval a (rep_std _ ℝ) (w.reidx r) q) (rep_ieval a (rep_std _ ℝ) (e.reidx r) q)
   exact (wr63 n u v).mpr (Filter.Eventually.of_forall fun l=>
    (covers_relabel (P (r l)) (X (r l)) (D (r l)) (Y (r l))).1 (k l))
 · intro i
   obtain ⟨r,k,q⟩:=mh.exists_rep i
   have a:=mh.reidx r
   have n:=nh.reidx r
   have u:=rep_ieval a (zm63 n) (pz.reidx r) q
   have v:=rep_ieval a (rep_std _ ℝ) (w'.reidx r) q
   exact (wr63 n u v).mpr (Filter.Eventually.of_forall fun l=>
    (covers_relabel (P (r l)) (X (r l)) (D (r l)) (Y (r l))).2 (k l))
end OAI.NumberTheory.RankCircuits.Ramp
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
open ShelfModel
open scoped Classical
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
section Standard
variable {E:EC.Env} {r:Rack} {u:EC.Job E}
def thaw (x:r.Packet u) (y:r.Marks u) (b:r.Bits E):r.Col→ ℝ
 | .inl k=>torLift (y k- x.1 k)
 | .inr j=>(b j).val- ((x.2.1 j).val:ℝ)
theorem signal_covers (x:r.Packet u) (y:r.Marks u) (b:r.Bits E)
   (c:r.Col) {n:ℕ} (dn:n∣ u.d) (z:ZMod n):
   Covers ((Rack.signal y b c- Rack.signal x.1 x.2.1 c)• z)
    (thaw x y b c* torLift z):=by
 rw [zsmul_eq_mul]
 refine Covers.mul ?_ (covers_lift z)
 rcases c with k|j
 · refine ⟨_,?_,rfl⟩
   have:((Rack.signal y b (.inl k)-
     Rack.signal x.1 x.2.1 (.inl k):ℤ):ZMod u.d)
     = ↑(y k- x.1 k).valMinAbs:=by simp [Rack.signal]
   simpa only [map_intCast] using congrArg (ZMod.castHom dn (ZMod n)) this
 · exact ⟨_,rfl,by simp [thaw,Rack.signal]⟩
end Standard
def skewShift {A B:Type} [AddGroup B] (f:A→ B):Equiv.Perm (A× B) where
 toFun y:=(y.1,y.2+ f y.1)
 invFun y:=(y.1,y.2- f y.1)
 left_inv:=by intro; simp
 right_inv:=by intro; simp
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
private theorem shadow_err {E:EC.Env} {r:Rack} {u:EC.Job E}
  (v:r.Row) (n:ℕ)
  (a:r.Letter u v.1 ≃+ (ZMod n× ZMod n))
  (dn:n∣ u.d)
  (c:r.Col) (z:EC.Grid u.d)
  (x:r.Packet u) (b:r.Bits E)
  (y:r.Marks u× (ZMod n× ZMod n)):
  let line:=a (r.chop u v.1 z)
  let x':=Rack.advance (Pi.single (v,c) z) x
  let y':=skewShift (fun m=>Rack.signal m b c• line) y
  let e:=(y'.2- a (x'.2.2.1 v))- (y.2- a (x.2.2.1 v))
  Covers e.1 (thaw x y.1 b c* torLift line.1)∧
  Covers e.2 (thaw x y.1 b c* torLift line.2):=by
 intro line x' y' e
 have eq:e= (Rack.signal y.1 b c- Rack.signal x.1 x.2.1 c)• line:=by
  unfold e x'
  rw [Rack.letter_single,map_add,map_zsmul,sub_smul,
   show y'.2= y.2+ Rack.signal y.1 b c• line by rfl]
  unfold line; abel
 rw [eq]
 exact ⟨signal_covers x y.1 b c dn line.1,signal_covers x y.1 b c dn line.2⟩
variable (E:EC.Env) (r:Row)
set_option synthInstance.maxSize 2048 in
abbrev Joint:=(NSA.ProdObj (Marks E) (Room E (rowLevel r)))
private abbrev ce63 (E:EC.Env) (r:Row):=extend (rj63 E) r (prev rowV63)
private lemma roomV63 (E:EC.Env) (r:Row):Val (ce63 E r) (Room E (rowLevel r))
 (fun t=>ZMod (t.1.1.2.side t.1.2 t.2.1)× ZMod (t.1.1.2.side t.1.2 t.2.1)):=by
 constructor
 intro j s h
 have l:=rep_hfin (Lift.rep_map Rack.levels h.1.1.2)
 have cp:=rep_hfin (Lift.rep_map Rack.copies h.1.1.2)
 have v:=rep_ifst l (rep_prod (rep_std j Bool) cp) h.2
 have n:Rep j (sideN E (rowLevel r)) (fun i=>(s i).1.1.2.side (s i).1.2 (s i).2.1):=
  zr (zp (zp (zp zm h.1.1.2) h.1.2) v)
 exact rep_prod (zm63 n) (zm63 n)
private lemma jointV63 (E:EC.Env) (r:Row):Val (ce63 E r) (Joint E r)
 (fun t=>t.1.1.2.Marks t.1.2× (ZMod (t.1.1.2.side t.1.2 t.2.1)× ZMod (t.1.1.2.side t.1.2 t.2.1))):=
 ⟨fun h=>rep_prod ((marksV63 E).get h.1) ((roomV63 E r).get h)⟩
private lemma ferV63 (E:EC.Env) (r:Row):Val (ce63 E r) (Arr (Bits E) (HPerm (Joint E r)))
 (fun t=>t.1.1.2.Bits E→ Equiv.Perm (t.1.1.2.Marks t.1.2× (ZMod (t.1.1.2.side t.1.2 t.2.1)× ZMod (t.1.1.2.side t.1.2 t.2.1)))):=
 ⟨fun h=>rep_arr ((bitsV63 E).get h.1.1) (rep_equiv ((jointV63 E r).get h) ((jointV63 E r).get h))⟩
private lemma read63 {Γ:Type*} {C:Context Γ} {Y:Obj} {d:Image C Y} {p:∀t,d.ty t}
  {j:Stage} {s:Sample→Γ} (w:C.valid j s):Rep j (d.pick p) (fun l=>p (s l)):=by
 unfold Image.pick
 exact rep_read _ _ _ _ _ _ _ (C.sound w)
section
variable {E:EC.Env} {i:Level} {j:Stage} {R:Sample→Rack} {J:Sample→EC.Job E} {I:∀t,(R t).Level}
variable {a:Arm E i} {z:GridM E} {Z:∀t,EC.Grid (J t).d} {x:Letter E i} {X:∀t,(R t).Letter (J t) (I t)}
variable {A:∀t,(R t).Letter (J t) (I t) ≃+ (ZMod ((R t).side (J t) (I t))× ZMod ((R t).side (J t) (I t)))}
private lemma armType63 (hr:Rep j rack R) (hj:Rep j (job E) J) (hi:Rep j i I):
 Rep j (Arm E i) (fun t=>(R t).Letter (J t) (I t) ≃+ (ZMod ((R t).side (J t) (I t))× ZMod ((R t).side (J t) (I t)))):=by
 let D:=extend (rj63 E) i (prev (show Val rr63 Level (fun t=>t.2.Level) from
  ⟨fun h=>rep_hfin (Lift.rep_map Rack.levels h.2)⟩))
 have w:D.valid j (fun t=>⟨⟨⟨(),R t⟩,J t⟩,I t⟩):=⟨⟨⟨rfl,hr⟩,hj⟩,hi⟩
 have r:=rep_readType _ (fun t=>t.1.1.2.Letter t.1.2 t.2 ≃+
  (ZMod (t.1.1.2.side t.1.2 t.2)× ZMod (t.1.1.2.side t.1.2 t.2))) D.e _ (D.sound w)
 exact r
private lemma chop63 (hr:Rep j rack R) (hj:Rep j (job E) J) (hi:Rep j i I) (hz:Rep j z Z):
 Rep j (chop i z) (fun t=>(R t).chop (J t) (I t) (Z t)):=by
 let D:=extend (rj63 E) i (prev (show Val rr63 Level (fun t=>t.2.Level) from
   ⟨fun h=>rep_hfin (Lift.rep_map Rack.levels h.2)⟩))
 have w:D.valid j (fun t=>⟨⟨⟨(),R t⟩,J t⟩,I t⟩):=⟨⟨⟨rfl,hr⟩,hj⟩,hi⟩
 let C:=extend D z (prev (show Val (rj63 E) (GridM E) (fun t=>EC.Grid t.2.d) from (im (rj63 E) (GridM E)).val))
 have l:Val C (Letter E i) (fun t=>t.1.1.1.2.Letter t.1.1.2 t.1.2):=(im C (Letter E i)).val
 have q:=read63 (C:=C) (d:=⟨_,l⟩) (p:=fun t=>t.1.1.1.2.chop t.1.1.2 t.1.2 t.2)
  (j:=j) (s:=fun t=>⟨⟨⟨⟨(),R t⟩,J t⟩,I t⟩,Z t⟩) ⟨w,hz⟩
 exact q
private lemma letter63 {r:Row} {V:∀t,(R t).Row}
 {y:Letters E} {Y:∀t,(R t).Letters (J t)}
 (hr:Rep j rack R) (hj:Rep j (job E) J) (hy:Rep j y Y) (hv:Rep j r V):
 Rep j (letter E y r) (fun t=>Y t (V t)):=by
 have w:(rj63 E).valid j (fun t=>⟨⟨(),R t⟩,J t⟩):=⟨⟨rfl,hr⟩,hj⟩
 let C:=extend (extend (rj63 E) y (show Val (rj63 E) (Letters E) (fun t=>t.1.2.Letters t.2) from (im (rj63 E) (Letters E)).val)) r (prev (prev rowV63))
 have l:Val C (Letter E (rowLevel r)) (fun t=>t.1.1.1.2.Letter t.1.1.2 t.2.1):=(im C (Letter E (rowLevel r))).val
 have q:=read63 (C:=C) (d:=⟨_,l⟩) (p:=fun t=>t.1.2 t.2)
   (j:=j) (s:=fun t=>⟨⟨⟨⟨(),R t⟩,J t⟩,Y t⟩,V t⟩) ⟨⟨w,hy⟩,hv⟩
 exact q
private lemma coord63 (hr:Rep j rack R) (hj:Rep j (job E) J) (hi:Rep j i I) (ha:Rep j a A) (hx:Rep j x X):
 Rep j (coord a x) (fun t=>A t (X t)):=by
 unfold coord
 exact zr (zp (zp (zp (zp (zp zm hr) hj) hi) ha) hx)
end
private lemma armV63 (E:EC.Env) (r:Row):Val (ce63 E r) (Arm E (rowLevel r))
 (fun t=>t.1.1.2.Letter t.1.2 t.2.1 ≃+
 (ZMod (t.1.1.2.side t.1.2 t.2.1)× ZMod (t.1.1.2.side t.1.2 t.2.1))):=by
 constructor
 intro j s h
 have l:=rep_hfin (Lift.rep_map Rack.levels h.1.1.2)
 have cp:=rep_hfin (Lift.rep_map Rack.copies h.1.1.2)
 have v:=rep_ifst l (rep_prod (rep_std j Bool) cp) h.2
 exact armType63 h.1.1.2 h.1.2 v
private lemma gridV63 (E:EC.Env):Val (rj63 E) (GridM E) (fun t=>EC.Grid t.2.d):=(im (rj63 E) (GridM E)).val
private lemma repSub63 {j:Stage} {n:fixed ℕ} {N:Sample→ℕ} {x y:HZMod n} {X Y:∀i,ZMod (N i)}
 (h:Rep j n N) (hx:Rep j x X) (hy:Rep j y Y):
 Rep j (x-y) (fun i=>X i-Y i):=zr (zp (zp (zp zm h) hx) hy)
private lemma cent63 {j:Stage} {n:fixed ℕ} {N:Sample→ℕ} {x:HZMod n} {X:∀i,ZMod (N i)}
 (h:Rep j n N) (hx:Rep j x X):
 Rep j (center x) (fun i=>torLift (X i)):=zr (zp (zp zm h) hx)
variable (a:Arm E (rowLevel r)) (c:Col) (z:GridM E)
set_option synthInstance.maxSize 2048 in
def stepLine:Room E (rowLevel r):=
 coord a (chop (rowLevel r) z)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 370000 in
def ferry:(NSA.Arr (Bits E) (HPerm (Joint E r))):=by
 refine (im (extend (extend (ce63 E r) c (prev (prev colV63))) (stepLine E r a z) (prev (roomV63 E r))) _ ⟨_,prev (prev (ferV63 E r))⟩).pick ?_
 rintro ⟨⟨⟨⟨⟨_,R⟩,J⟩,v⟩,c⟩,l⟩
 exact fun b=>skewShift (fun m=>Rack.signal m b c• l)
set_option maxHeartbeats 370000 in
set_option synthInstance.maxSize 2048 in
theorem ferry_mark (b:Bits E) (y:Joint E r):
  ifst (ferry E r a c z b y)= ifst y:=by
 let ctx:=(extend (extend (extend (extend (ce63 E r) c (prev (prev colV63))) (stepLine E r a z) (prev (roomV63 E r))) b (prev (prev (prev (prev (bitsV63 E)))))) y (prev (prev (prev (jointV63 E r)))))
 obtain ⟨j,F,h⟩:=ctx.ok
 have hr:=h.1.1.1.1.1.1.2
 let R:=fun i=>(F i).1.1.1.1.1.1.2
 have hj:=h.1.1.1.1.1.2
 let J:=fun i=>(F i).1.1.1.1.1.2
 have hv:=h.1.1.1.1.2
 let V:=fun i=>(F i).1.1.1.1.2
 have hc:=h.1.1.1.2
 let C:=fun i=>(F i).1.1.1.2
 have hl:=h.1.1.2
 let L:=fun i=>(F i).1.1.2
 have hb:=h.1.2
 let B:=fun i=>(F i).1.2
 have hy:=h.2
 let Y:=fun i=>(F i).2
 have lev:Rep j Level (fun i=>(R i).Level):=rep_hfin (Lift.rep_map Rack.levels hr)
 have cp:Rep j Copy (fun i=>Fin (R i).copies):=rep_hfin (Lift.rep_map Rack.copies hr)
 have vi:=rep_ifst lev (rep_prod (rep_std j Bool) cp) hv
 have n:Rep j (sideN E (rowLevel r)) (fun i=>(R i).side (J i) (V i).1):=zr (zp (zp (zp zm hr) hj) vi)
 have room:=rep_prod (zm63 n) (zm63 n)
 have nm:Rep j (masterN E) (fun i=>(J i).d):=zr (zp zm hj)
 have mh:Rep j Marker (fun i=>(R i).Marker):=rep_hfin (Lift.rep_map Rack.markers hr)
 have ma:=rep_arr mh (zm63 nm)
 have joint:=rep_prod ma room
 have bh:Rep j Bit (fun i=>(R i).Bit):=bitV63.get h.1.1.1.1.1.1
 have rh:Rep j (radix E) (fun _=>E.ℓ):=zs _
 have ferr:Rep j (ferry E r a c z)
   (fun i=>fun b:(R i).Bits E=>skewShift (fun m:(R i).Marks (J i)=>Rack.signal m b (C i)• L i)):=
  zr (zp (zp (zp (zp (zp zm hr) hj) hv) hc) hl)
 have e:=rep_ieval (rep_arr bh (zm63 rh)) (rep_equiv joint joint) ferr hb
 have hfst:=rep_ifst ma room hy
 exact (rep_ifst ma room (rep_hevalEq joint joint e hy)).unique hfst
set_option maxHeartbeats 370000 in
set_option synthInstance.maxSize 2048 in
def slip (s:(NSA.fixed ℝ)) (x:Packet E) (y:Marks E):(NSA.fixed ℝ):=by
 refine (im (extend (extend (extend (extend (rj63 E) x (packetV63 E)) y (prev (marksV63 E))) (glow E s x) (prev (prev (prev (bitsV63 E))))) c (prev (prev (prev (prev colV63))))) _ ⟨_,constV⟩).pick ?_
 rintro ⟨⟨⟨⟨_,x⟩,y⟩,b⟩,c⟩
 exact thaw x y b c
set_option maxHeartbeats 370000 in
set_option synthInstance.maxSize 2048 in
theorem slip_mark (k:Marker) (s:(NSA.fixed ℝ)) (x:Packet E) (y:Marks E):
  slip E (markCol k) s x y= markLift E x y k:=by
 let ctx:=(extend (extend (extend (extend (rj63 E) x (packetV63 E)) y (prev (marksV63 E))) (glow E s x) (prev (prev (prev (bitsV63 E))))) k (prev (prev (prev (prev markV63)))))
 obtain ⟨j,F,h⟩:=ctx.ok
 have hr:=h.1.1.1.1.1.2
 let R:=fun i=>(F i).1.1.1.1.1.2
 have hj:=h.1.1.1.1.2
 let J:=fun i=>(F i).1.1.1.1.2
 have hx:=h.1.1.1.2
 let X:=fun i=>(F i).1.1.1.2
 have hy:=h.1.1.2
 let Y:=fun i=>(F i).1.1.2
 have hb:=h.1.2
 let B:=fun i=>(F i).1.2
 have hk:=h.2
 let K:=fun i=>(F i).2
 have nh:Rep j (masterN E) (fun i=>(J i).d):=zr (zp zm hj)
 have mh:Rep j Marker (fun i=>(R i).Marker):=rep_hfin (Lift.rep_map Rack.markers hr)
 have hk':Rep j (markCol k) (fun i=>(Sum.inl (K i):(R i).Col)):=zr (zp (zp zm hr) hk)
 have sl:Rep j (slip E (markCol k) s x y) (fun i=>thaw (X i) (Y i) (B i) (.inl (K i))):=
  zr (zp (zp (zp (zp (zp (zp zm hr) hj) hx) hy) hb) hk')
 have m:Rep j (markResid E x y) (fun i=>Y i-(X i).1):=zr (zp (zp (zp (zp zm hr) hj) hy) hx)
 exact sl.unique (rep_ieval mh (rep_std _ ℝ) (un63 mh nh m) hk)
set_option maxHeartbeats 370000 in
set_option synthInstance.maxSize 2048 in
theorem slip_bit (u:Bit) (s:(NSA.fixed ℝ)) (x:Packet E) (y:Marks E):
  slip E (bitCol u) s x y= missing E s x u:=by
 let ctx:=(extend (extend (extend (extend (rj63 E) x (packetV63 E)) y (prev (marksV63 E))) (glow E s x) (prev (prev (prev (bitsV63 E))))) u (prev (prev (prev (prev bitV63)))))
 obtain ⟨j,F,h⟩:=ctx.ok
 have hr:=h.1.1.1.1.1.2
 let R:=fun i=>(F i).1.1.1.1.1.2
 have hj:=h.1.1.1.1.2
 let J:=fun i=>(F i).1.1.1.1.2
 have hx:=h.1.1.1.2
 let X:=fun i=>(F i).1.1.1.2
 have hy:=h.1.1.2
 let Y:=fun i=>(F i).1.1.2
 have hb:=h.1.2
 let B:=fun i=>(F i).1.2
 have hk:=h.2
 let K:=fun i=>(F i).2
 have bh:Rep j Bit (fun i=>(R i).Bit):=bitV63.get h.1.1.1.1.1
 have rh:Rep j (radix E) (fun _=>E.ℓ):=zs _
 have hk':Rep j (bitCol u) (fun i=>(Sum.inr (K i):(R i).Col)):=zr (zp (zp zm hr) hk)
 have sl:Rep j (slip E (bitCol u) s x y) (fun i=>thaw (X i) (Y i) (B i) (.inr (K i))):=
  zr (zp (zp (zp (zp (zp (zp zm hr) hj) hx) hy) hb) hk')
 have bitsH:Rep j (Igneous.bits x) (fun i=>(X i).2.1):=zr (zp (zp (zp zm hr) hj) hx)
 exact sl.unique (rep_ieval bh (rep_std _ ℝ) (diff63 bh rh hb bitsH) hk)
set_option maxHeartbeats 700000 in
set_option synthInstance.maxSize 2048 in
private theorem err63 (s:fixed ℝ) (x:Packet E) (y:Joint E r)
 {j:Stage} (R:Sample→Rack) (J:Sample→EC.Job E) (V:∀i,(R i).Row)
 (A:∀i,(R i).Letter (J i) (V i).1 ≃+
   (ZMod ((R i).side (J i) (V i).1)× ZMod ((R i).side (J i) (V i).1)))
 (C:∀i,(R i).Col) (Z:∀i,EC.Grid (J i).d) (X:∀i,(R i).Packet (J i)) (B:∀i,(R i).Bits E)
 (Y:∀i,(R i).Marks (J i)× (ZMod ((R i).side (J i) (V i).1)× ZMod ((R i).side (J i) (V i).1)))
 (hr:Rep j rack R) (hj:Rep j (job E) J) (hv:Rep j r V) (ha:Rep j a A)
 (hc:Rep j c C) (hz:Rep j z Z) (hx:Rep j x X) (hb:Rep j (glow E s x) B) (hy:Rep j y Y):
   let v:=shadow E r a x (isnd y)
   let w:=shadow E r a (advance (inset r c z) x)
    (isnd (ferry E r a c z (glow E s x) y))
   let t:=slip E c s x (ifst y)
   let line:=stepLine E r a z
   Wrap (ifst w- ifst v) (t* center (ifst line))∧
   Wrap (isnd w- isnd v) (t* center (isnd line)):=by
 classical
 have lev:Rep j Level (fun i=>(R i).Level):=rep_hfin (Lift.rep_map Rack.levels hr)
 have cp:Rep j Copy (fun i=>Fin (R i).copies):=rep_hfin (Lift.rep_map Rack.copies hr)
 have vi:Rep j (rowLevel r) (fun i=>(V i).1):=rep_ifst lev (rep_prod (rep_std j Bool) cp) hv
 have n:Rep j (sideN E (rowLevel r)) (fun i=>(R i).side (J i) (V i).1):=zr (zp (zp (zp zm hr) hj) vi)
 have room:=rep_prod (zm63 n) (zm63 n)
 have nm:Rep j (masterN E) (fun i=>(J i).d):=zr (zp zm hj)
 have mh:Rep j Marker (fun i=>(R i).Marker):=rep_hfin (Lift.rep_map Rack.markers hr)
 have ma:=rep_arr mh (zm63 nm)
 have joint:=rep_prod ma room
 have bh:Rep j Bit (fun i=>(R i).Bit):=bitV63.get (s:=fun i=>⟨(),R i⟩) ⟨rfl,hr⟩
 have rh:Rep j (radix E) (fun _=>E.ℓ):=zs _
 have ph:Rep j (Packet E) (fun i=>(R i).Packet (J i)):=(packetV63 E).get (s:=fun i=>⟨⟨(),R i⟩,J i⟩) ⟨⟨rfl,hr⟩,hj⟩
 let L:∀i,ZMod ((R i).side (J i) (V i).1)× ZMod ((R i).side (J i) (V i).1):=fun i=>A i ((R i).chop (J i) (V i).1 (Z i))
 have ch:Rep j (chop (rowLevel r) z) (fun i=>(R i).chop (J i) (V i).1 (Z i)):=
   chop63 hr hj vi hz
 have hl:Rep j (stepLine E r a z) L:=coord63 hr hj vi ha ch
 have ferr:Rep j (ferry E r a c z)
    (fun i=>fun b:(R i).Bits E=>skewShift (fun m:(R i).Marks (J i)=>Rack.signal m b (C i)• L i)):=
   zr (zp (zp (zp (zp (zp zm hr) hj) hv) hc) hl)
 have e:=rep_ieval (rep_arr bh (zm63 rh)) (rep_equiv joint joint) ferr hb
 have hy':=rep_hevalEq joint joint e hy
 have fstY:=rep_ifst ma room hy
 have t:Rep j (slip E c s x (ifst y)) (fun i=>thaw (X i) (Y i).1 (B i) (C i)):=
   zr (zp (zp (zp (zp (zp (zp zm hr) hj) hx) fstY) hb) hc)
 let reg:∀i,(R i).Registry (J i):=fun i=>Pi.single (V i,C i) (Z i)
 have ri:Rep j (inset r c z) reg:=by
   unfold inset
   exact zr (zp (zp (zp (zp (zp zm hr) hj) hv) hc) hz)
 have adv:Rep j (advance (inset r c z)) (fun i=>Rack.advance (r:=R i) (u:=J i) (reg i)):=
   zr (zp (zp (zp zm hr) hj) ri)
 have hx':=rep_hevalEq ph ph adv hx
 have look {x:Packet E} {X:∀i,(R i).Packet (J i)} {y:Room E (rowLevel r)}
    {Y:∀i,ZMod ((R i).side (J i) (V i).1)× ZMod ((R i).side (J i) (V i).1)}
    (u:Rep j x X) (v:Rep j y Y):
    Rep j (shadow E r a x y) (fun i=>Y i- A i ((X i).2.2.1 (V i))):=by
   have q:Rep j (letters x) (fun i=>(X i).2.2.1):=zr (zp (zp (zp zm hr) hj) u)
   have l:Rep j (letter E (letters x) r) (fun i=>(X i).2.2.1 (V i)):=letter63 hr hj q hv
   have g:Rep j (glimpse E r a x) (fun i=>A i ((X i).2.2.1 (V i))):=coord63 hr hj vi ha l
   exact zr (zp (zp (zp zm n) v) g)
 have l:=look (X:=X) hx (rep_isnd ma room hy)
 have k:=look hx' (rep_isnd ma room hy')
 have pair (i:Sample):=shadow_err (r:=R i) (u:=J i) (V i) ((R i).side (J i) (V i).1) (A i)
   (dvd_of_mul_right_eq _ (Rack.side_cut (R i) (J i) (V i).1)) (C i) (Z i) (X i) (B i) (Y i)
 have dn:=zm63 n
 constructor
 · exact (wr63 n (repSub63 n (rep_ifst dn dn k) (rep_ifst dn dn l))
    (pm t (cent63 n (rep_ifst dn dn hl)))).mpr (Filter.Eventually.of_forall fun i=>(pair i).1)
 · exact (wr63 n (repSub63 n (rep_isnd dn dn k) (rep_isnd dn dn l))
    (pm t (cent63 n (rep_isnd dn dn hl)))).mpr (Filter.Eventually.of_forall fun i=>(pair i).2)
set_option maxHeartbeats 370000 in
set_option synthInstance.maxSize 2048 in
theorem errand (s:(NSA.fixed ℝ)) (x:Packet E) (y:Joint E r):
  let v:=shadow E r a x (isnd y)
  let w:=shadow E r a (advance (inset r c z) x)
   (isnd (ferry E r a c z (glow E s x) y))
  let t:=slip E c s x (ifst y)
  let line:=stepLine E r a z
  Wrap (ifst w- ifst v) (t* center (ifst line))∧
  Wrap (isnd w- isnd v) (t* center (isnd line)):=by
 let ctx:=(extend (extend (extend (extend (extend (extend (ce63 E r) a (armV63 E r)) c (prev (prev (prev colV63)))) z (prev (prev (prev (gridV63 E))))) x (prev (prev (prev (prev (packetV63 E)))))) (glow E s x) (prev (prev (prev (prev (prev (prev (bitsV63 E)))))))) y (prev (prev (prev (prev (prev (jointV63 E r)))))))
 obtain ⟨j,F,h⟩:=ctx.ok
 have hr:=h.1.1.1.1.1.1.1.1.2
 let R:=fun i=>(F i).1.1.1.1.1.1.1.1.2
 have hj:=h.1.1.1.1.1.1.1.2
 let J:=fun i=>(F i).1.1.1.1.1.1.1.2
 have hv:=h.1.1.1.1.1.1.2
 let V:=fun i=>(F i).1.1.1.1.1.1.2
 have ha:=h.1.1.1.1.1.2
 let A:=fun i=>(F i).1.1.1.1.1.2
 have hc:=h.1.1.1.1.2
 let C:=fun i=>(F i).1.1.1.1.2
 have hz:=h.1.1.1.2
 let Z:=fun i=>(F i).1.1.1.2
 have hx:=h.1.1.2
 let X:=fun i=>(F i).1.1.2
 have hb:=h.1.2
 let B:=fun i=>(F i).1.2
 have hy:=h.2
 let Y:=fun i=>(F i).2
 exact err63 E r a c z s x y R J V A C Z X B Y hr hj hv ha hc hz hx hb hy
end OAI.NumberTheory.RankCircuits.Ramp
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open EC NSA Igneous Ramp ScaleSeq Growth
open ShelfModel NumberField
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open scoped Rack
variable {E:Env}
private lemma spin_bound {J:Job E} {r:Rack}
  (p:Pt ≃+ Pt) (i:r.Level) (z:Grid J.d):
  let y:=Grid.ofPair.symm (drift p (r.chop J i z))
  max |(y.1.valMinAbs:ℝ)| |(y.2.valMinAbs:ℝ)| ≤ J.d* ‖p z‖ :=by
 dsimp only
 rw [← grid_distance]
 change _* ‖p (r.cut J i• (z:Pt))‖ ≤ _
 rw [map_nsmul]
 refine (mul_le_mul_of_nonneg_left (norm_nsmul_le ..) (by positivity)).trans ?_
 rw [←mul_assoc,←Nat.cast_mul,Rack.side_cut]
private lemma hue63 (E:Env):Val (rj63 E) (Hue E) (fun t=>InfinitePlace t.2.K):=⟨fun h=>zt (zp zm h.2)⟩
private lemma lv63:Val rr63 Level (fun t=>t.2.Level):=⟨fun h=>rep_hfin (Lift.rep_map Rack.levels h.2)⟩
private abbrev ri63 (E:Env) (i:Level):=extend (rj63 E) i (prev lv63)
private lemma arm63 (E:Env) (i:Level):Val (ri63 E i) (Arm E i)
 (fun t=>t.1.1.2.Letter t.1.2 t.2 ≃+ (ZMod (t.1.1.2.side t.1.2 t.2)× ZMod (t.1.1.2.side t.1.2 t.2))):=
 ⟨fun h=>zt (zp (zp (zp zm h.1.1.2) h.1.2) h.2)⟩
def ribbon (v:Hue E) (i:Level):Arm E i:=by
 refine (im (extend (ri63 E i) v (prev (hue63 E))) _ ⟨_,prev (arm63 E i)⟩).pick ?_
 rintro ⟨⟨⟨_,J⟩,i⟩,v⟩
 exact (drift (E.auto (J.arch v.embedding))).trans Grid.ofPair.symm
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
lemma ribbon_bound (r:Row) (v:Hue E) (z:GridM E):
  radius (stepLine E r (ribbon v (rowLevel r)) z)≤ ray v z:=by
 let ctx:=(extend (extend (ce63 E r) v (prev (hue63 E))) z (prev (prev (gridV63 E))))
 obtain ⟨j,F,h⟩:=ctx.ok
 have hr:=h.1.1.1.1.2
 let R:=fun i=>(F i).1.1.1.1.2
 have hj:=h.1.1.1.2
 let J:=fun i=>(F i).1.1.1.2
 have hv:=h.1.1.2
 let V:=fun i=>(F i).1.1.2
 have hw:=h.1.2
 let W:=fun i=>(F i).1.2
 have hz:=h.2
 let Z:=fun i=>(F i).2
 have lev:Rep j Level (fun i=>(R i).Level):=rep_hfin (Lift.rep_map Rack.levels hr)
 have cp:Rep j Copy (fun i=>Fin (R i).copies):=rep_hfin (Lift.rep_map Rack.copies hr)
 have vi:Rep j (rowLevel r) (fun i=>(V i).1):=rep_ifst lev (rep_prod (rep_std j Bool) cp) hv
 have n:Rep j (sideN E (rowLevel r)) (fun i=>(R i).side (J i) (V i).1):=zr (zp (zp (zp zm hr) hj) vi)
 have room:=rep_prod (zm63 n) (zm63 n)
 let L:∀i,ZMod ((R i).side (J i) (V i).1)× ZMod ((R i).side (J i) (V i).1):=fun i=>Grid.ofPair.symm (drift (E.auto ((J i).arch (W i).embedding)) ((R i).chop (J i) (V i).1 (Z i)))
 have ch:Rep j (chop (rowLevel r) z) (fun i=>(R i).chop (J i) (V i).1 (Z i)):=
  chop63 hr hj vi hz
 have ar:Rep j (ribbon v (rowLevel r))
   (fun i=>(drift (E.auto ((J i).arch (W i).embedding))).trans Grid.ofPair.symm):=
  read63 (C:=extend (ri63 E (rowLevel r)) v (prev (hue63 E))) (j:=j) (s:=fun i=>⟨⟨⟨⟨(),R i⟩,J i⟩,(V i).1⟩,W i⟩) (d:=(im (extend (ri63 E (rowLevel r)) v (prev (hue63 E))) _ ⟨_,prev (arm63 E (rowLevel r))⟩)) (p:=fun t=>(drift (E.auto (t.1.1.2.arch t.2.embedding))).trans Grid.ofPair.symm) ⟨⟨⟨⟨rfl,hr⟩,hj⟩,vi⟩,hw⟩
 have hl:Rep j (stepLine E r (ribbon v (rowLevel r)) z) L:=
  coord63 (A:=fun i=>(drift (E.auto ((J i).arch (W i).embedding))).trans Grid.ofPair.symm) hr hj vi ar ch
 have rr:Rep j (ray v z) (fun i=>((J i).d:ℝ)* ‖E.auto ((J i).arch (W i).embedding) (Z i)‖):=
  by
   let D:=ad (ad (ad sx (job E)) v) z
   have q:=read63 (C:=D) (d:=⟨_,constV⟩) (p:=fun t=>(t.1.1.2.d:ℝ)* ‖E.auto (t.1.1.2.arch t.1.2.embedding) t.2‖)
    (j:=j) (s:=fun i=>⟨⟨⟨(),J i⟩,W i⟩,Z i⟩) ⟨⟨⟨rfl,hj⟩,hw⟩,hz⟩
   exact q
 have a:=cent63 n (rep_ifst (zm63 n) (zm63 n) hl)
 have b:=cent63 n (rep_isnd (zm63 n) (zm63 n) hl)
 exact (ple (pmax (pmax a (pn a)) (pmax b (pn b))) rr).mpr
  (Filter.Eventually.of_forall fun i=>spin_bound (J:=J i) (r:=R i) (E.auto ((J i).arch (W i).embedding)) (V i).1 (Z i))
set_option maxHeartbeats 650000 in
set_option synthInstance.maxSize 2048 in
lemma shift_inset (r:Row) (i:Col) (z:GridM E):
  shift (ipair r i) z= actorShift (opack fun _=>inset r i z):=by
 classical
 let ctx:=(extend (extend (ce63 E r) i (prev (prev colV63))) z (prev (prev (gridV63 E))))
 obtain ⟨j,F,h⟩:=ctx.ok
 have hr:=h.1.1.1.1.2
 let R:=fun i=>(F i).1.1.1.1.2
 have hj:=h.1.1.1.2
 let J:=fun i=>(F i).1.1.1.2
 have hv:=h.1.1.2
 let V:=fun i=>(F i).1.1.2
 have hc:=h.1.2
 let C:=fun i=>(F i).1.2
 have hz:=h.2
 let Z:=fun i=>(F i).2
 have u:Rep j Row (fun i=>(R i).Row):=rowV63.get h.1.1.1.1
 have c:Rep j Col (fun i=>(R i).Col):=colV63.get h.1.1.1.1
 have T:Rep j Tile (fun i=>(R i).Tile):=tileV63.get h.1.1.1.1
 have P:Rep j (Registry E) (fun i=>(R i).Registry (J i)):=(im (rj63 E) (Registry E)).val.get h.1.1.1
 have ax:=rep_ipair u c hv hc
 have iv:Rep j (inset r i z) (fun k=>(Pi.single (V k,C k) (Z k):(R k).Registry (J k))):=by
  unfold inset
  exact zr (zp (zp (zp (zp (zp zm hr) hj) hv) hc) hz)
 have v:Rep j (opack fun _:Tile=>inset r i z) (fun k (_:(R k).Tile)=>tap (r:=R k) (J:=J k) (V k,C k) (Z k)):=by
  refine opack_rep _ _ _ _ _ _ T P ?_
  intro x q y w
  have he:(fun k=>tap (r:=R k) (J:=J k) (V k,C k) (Z k))=(fun k=>(Pi.single (V k,C k) (Z k):(R k).Registry (J k))):=by
   funext k m
   simp [tap,Pi.single_apply]
  change Rep _ _ (fun k=>tap (r:=R (q k)) (J:=J (q k)) (V (q k),C (q k)) (Z (q k)))
  exact (show Rep j (inset r i z) (fun k=>tap (r:=R k) (J:=J k) (V k,C k) (Z k)) from he.symm ▸ iv).reidx q
 have f:Rep j (shift (ipair r i) z) (fun k=>nudge (r:=R k) (J:=J k) (V k,C k) (Z k)):=by
  have axis:Val (rj63 E) Axis (fun t=>t.1.2.Axis):=(im (rj63 E) Axis).val
  have perm:Val (rj63 E) (HPerm (Actor E)) (fun t=>Equiv.Perm (t.1.2.Actor t.2)):=(im (rj63 E) (HPerm (Actor E))).val
  let D:=extend (extend (rj63 E) (ipair r i) axis) z (prev (gridV63 E))
  have q:=read63 (C:=D) (d:=⟨_,prev (prev perm)⟩) (p:=fun t=>nudge (r:=t.1.1.1.2) (J:=t.1.1.2) t.1.2 t.2)
    (j:=j) (s:=fun k=>⟨⟨⟨⟨(),R k⟩,J k⟩,(V k,C k)⟩,Z k⟩) ⟨⟨⟨⟨rfl,hr⟩,hj⟩,ax⟩,hz⟩
  exact q
 have g:Rep j (actorShift (opack fun _=>inset r i z))
  (fun k=>Rack.actorShift (r:=R k) (u:=J k) (fun _=>tap (r:=R k) (J:=J k) (V k,C k) (Z k))):=by
  have perm:Val (rj63 E) (HPerm (Actor E)) (fun t=>Equiv.Perm (t.1.2.Actor t.2)):=(im (rj63 E) (HPerm (Actor E))).val
  have st:Val (rj63 E) (Stroke E) (fun t=>t.1.2.Stroke t.2):=(im (rj63 E) (Stroke E)).val
  let D:=extend (rj63 E) (opack fun _:Tile=>inset r i z) st
  have q:=read63 (C:=D) (d:=⟨_,prev perm⟩) (p:=fun t=>Rack.actorShift (r:=t.1.1.2) (u:=t.1.2) t.2)
    (j:=j) (s:=fun k=>⟨⟨⟨(),R k⟩,J k⟩,fun _=>tap (r:=R k) (J:=J k) (V k,C k) (Z k)⟩) ⟨⟨⟨rfl,hr⟩,hj⟩,v⟩
  exact q
 exact f.unique g
lemma Flash.quiet {r:Row} {t:(NSA.fixed ℝ)} {v:Hue E} {f:(NSA.Arr (Actor E) (Actor E))}
  (h:Flash r t v f) (b ρ):
  ∃ (i:Col) (z:GridM E),(∀ a,ifst a= b→ ifst (isnd a)= ρ→
   actorShift (opack fun _=>inset r i z) a= f a)∧
   (QS 1000000000).Mod
    (radius (stepLine E r (ribbon v (rowLevel r)) z)^ 2* price E r t i):=by
 obtain ⟨i,z,e,q⟩:=h b ρ
 rw [shift_inset] at e
 have nn:0≤ radius (stepLine E r (ribbon v (rowLevel r)) z):=
  le_max_of_le_left (abs_nonneg _)
 refine ⟨i,z,e,?_⟩
 have a:=(price_pos E r t i).le
 rw [mul_comm] at q
 exact B35.down (K36.pow (VF.N36.mq (by decide:1000000000≤1000000000)) 16)
  (mul_nonneg (sq_nonneg _) a)
  ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn (ribbon_bound r v z) 2) a).trans q)
end OAI.NumberTheory.RankCircuits.Glaze
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- Selected Buttoned and Tight definitions from OAI.NumberTheory.EllipticRank.Oscillator.Buttonhole
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX HX.Obj Glaze
variable {z:Station} (p:z.Scope) {I:Type*}
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Params in
private def readIntEntry {I:NSA.Obj.{0}} (A:gridAt ℤ I) (x y:I):fixed ℤ:=
 Prog.read ((ρ:((ρ:((ρ:((_:PUnit.{1})× (Type 0)))× (Matrix ρ.2 ρ.2 ℤ)))× (ρ.1.2)))× (ρ.1.1.2)) (fun ρ=>ℤ) (fun ρ=>ρ.1.1.2 ρ.1.2 ρ.2) (push _ _ I (push _ _ I (push _ _ (gridAt ℤ I) (push _ _ (fixed (Type 0)) empty I) A) x) y) (fixed ℤ) (by
  obtain ⟨j,aI,hI⟩:=exists_rep_hy I
  obtain ⟨r1,aA,hA⟩:=(rep_gridAt (α:=ℤ) hI).exists_rep A
  obtain ⟨r2,ax,hx⟩:=((hI.reidx r1)).exists_rep x
  obtain ⟨r3,ay,hy⟩:=(((hI.reidx r1).reidx r2)).exists_rep y
  exact Transfer.Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=r3.stage)) (((hI.reidx r1).reidx r2).reidx r3)) ((hA.reidx r2).reidx r3)) (hx.reidx r3)) hy) (rep_std r3.stage ℤ))
instance (q:Params):CoeFun q.intGrid (fun _=>q.coords→ q.coords→ (NSA.fixed ℤ)) where
 coe M i j:=readIntEntry M i j
def Buttoned (key:z.coords→ I) (U:p.tape.Sub):Prop:=
 ∀ M,p.Affordable M→ (∀ i j,M i j≠ 0→ key i= key j)→
  ∀ b,(p.digit b M).image U≤ U
abbrev Tight:=p.Buttoned fun _=>()
def pinTests (f:p.tape.End):Prop:=
 ∃ M b,p.Affordable M∧ f= p.digit b M
variable {p}
theorem tight_iff {u:p.tape.Sub}:
   p.Tight u↔ ∀ f,p.pinTests f→ f.image u≤ u:=by
 constructor
 · rintro h _ ⟨M,b,a,rfl⟩; exact h M a (fun _ _ _=>rfl) b
 · intro h M a _ b; exact h _ ⟨M,b,a,rfl⟩
end OAI.NumberTheory.RankCircuits.Square.Station.Scope
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
namespace ACT
variable {G:Grouping A} {s:Spec ι} {B:Block G}
def Spec.tint (s:Spec ι):Tint:=⟨s.q,s.h,s.δ,0⟩
omit [Fintype ι] in
lemma Spec.Valid.tint (g:s.Valid):s.tint.Good:=
 ⟨g.h_pos,g.h_le,g.δ_pos,(show s.δ≤ s.q by exact g.δ_le.trans (mul_le_of_le_one_right g.q_pos.le (g.h_le.trans (by linarith only [g.q_le])))),
   g.q_le,le_rfl,fun _=>g.δ_le⟩
namespace Grid
variable (L:Grid s B)
def α:=(1-s.q)*dens ι B.Rx* ∏ k,L.wx k
def β:=(1-s.q)*dens ι B.Ry* ∏ k,L.wy k
def chunk:Chunk:=⟨L.l,L.m,Nat.card B.J⟩
def lane:L.chunk.Lane≃ B.J:=(Finite.equivFin _).symm
variable (a:L.Key)
def x (i:B.I) (j:B.J):Spot ι G.X:=
 ⟨L.X a j,B.x i j,B.fx i j,L.sx a j⟩
def y (r:B.R) (i:B.I):Spot ι G.Y:=
 ⟨L.Y a,B.y r i,B.fy r i,L.sy a⟩
def z (r:B.R) (j:B.J):Spot ι G.Z:=
 ⟨L.Z a j,B.z r j,B.fz r j,L.sz a j⟩
def facet:Facet G where
 c:=L.chunk
 r:=Sum.elim (fun _=>L.α) (fun _=>L.β)
 χ:=B.χ
 x i j:=L.x a (L.column a i) (L.lane j)
 y r i:=L.y a (L.line a r) (L.column a i)
 z r j:=L.z a (L.line a r) (L.lane j)
namespace Good
variable {L} (g:L.Good)
include g
lemma gx (i j):Facet.GoodX G s.tint B.χ L.α (L.x a i j):=by
 have small:=g.spec.cashbox
 have rig p (hp:p∈L.X a j):=g.x_dom hp none
 simp_rw [g.block.C_none,g.block.w_none] at rig
 have hi p (hp:p∈L.X a j):1/2< p none:=by linarith only [(abs_le.mp (rig p hp)).1,g.spec.h_le,g.spec.q_le]
 refine ⟨Spot.rect_good (by norm_num) hi (g.block.fx_cont ..) (L.sx_cont ..),
  Spot.rect_money (by norm_num) hi g.wx_pos g.spec.q_pos g.block.Rx_pos
   (fun _ hp=>g.block.radius_x _ _ (g.x_dom hp)),
  fun _ hp=>g.block.cover_x _ _ _ (g.x_dom hp),?_,
  fun h=>(lt_irrefl (0:ℝ) h).elim,fun _=>rig⟩
 intro p hp
 change _≤2*s.q
 linarith only [rig p hp,g.spec.h_le,g.spec.q_pos]
lemma gy (r i):Facet.GoodY G s.tint B.χ L.β (L.y a r i):=by
 have small:=g.spec.cashbox
 have sh p (hp:p∈L.Y a):=g.block.vert_y p (g.y_dom hp)
 have hi p (hp:p∈L.Y a):s.δ/2< p none:=by linarith only [(abs_le.mp (sh p hp)).1,mul_le_mul_of_nonneg_right g.spec.q_le g.spec.δ_pos.le,g.spec.δ_pos]
 refine ⟨Spot.rect_good (by exact half_pos g.spec.δ_pos) hi (g.block.fy_cont ..) (L.sy_cont ..),
  Spot.rect_money (by exact half_pos g.spec.δ_pos) hi g.wy_pos g.spec.q_pos g.block.Ry_pos
   (fun _ hp=>g.block.radius_y _ (g.y_dom hp)),
  fun _ hp=>g.block.cover_y _ _ _ (g.y_dom hp),sh,?_⟩
 intro p hp
 exact (g.block.χ_y p (g.y_dom hp)).trans (show _≤ s.h/2 by linarith only [g.spec.h_pos])
lemma gz (r j):Facet.GoodZ G s.tint (L.z a r j):=by
 have small:=g.spec.cashbox
 have rig p (hp:p∈L.Z a j):=g.z_dom hp none
 simp [g.block.C_none,g.block.D_none,Block.wz,g.spec.axes_none,g.block.w_none] at rig
 have hi p (hp:p∈L.Z a j):1/2< p none:=by linarith only [(abs_le.mp (rig p hp)).1,g.spec.δ_pos,g.spec.h_le,g.spec.q_le]
 refine ⟨Spot.rect_good (by norm_num) hi (g.block.fz_cont ..) (L.sz_cont ..),
   ?_,?_,fun _=>rig⟩
 · intro _ hp
   refine interior_mono ?_ (g.z_interior hp)
   exact fun p=>g.block.cover_z _ _ _
 · intro p hp
   change _≤2*s.q
   have d:=g.spec.δ_le.trans (mul_le_of_le_one_right g.spec.q_pos.le (g.spec.h_le.trans (by linarith only [g.spec.q_le])))
   have h:=abs_le.mp (rig p hp)
   rw [abs_le]
   constructor<;> linarith only [h.1,h.2,d,g.spec.h_le,g.spec.δ_pos]
lemma rate_ratio:L.α=B.load*L.β:=by
 have:=g.block.Rx_pos
 have:=g.block.Ry_pos
 have:=g.block.t_pos
 simp only [α,β,Block.load,dens,wy,Finset.prod_mul_distrib,Finset.prod_const,
  Finset.card_univ,div_pow,dim]
 field_simp
lemma wet:L.chunk.Wet (L.facet a).r s.q:=by
 have hq:0< 1-s.q:=by linarith only [g.spec.q_le]
 have pa:0< L.α:=mul_pos (mul_pos hq (dens_pos _ g.block.Rx_pos))
   (Finset.prod_pos fun _ _=>g.wx_pos _)
 have pb:0< L.β:=mul_pos (mul_pos hq (dens_pos _ g.block.Ry_pos))
   (Finset.prod_pos fun _ _=>g.wy_pos _)
 refine ⟨g.spec.q_pos,by linarith only [g.spec.q_le],?_,fun hn=>
   Or.inr ⟨_,_,pa,pb,fun _ _=>rfl,fun _ _=>rfl,g.size,?_⟩⟩
 · rintro (_ | _)
   · exact pa
   · exact pb
 · rw [g.rate_ratio,add_comm,← one_add_mul,← mul_assoc,mul_comm _ (1+B.load)]
   exact mul_le_mul_of_nonneg_right (g.rows hn) pb.le
lemma facet:(L.facet a).Good s.tint:=
 ⟨g.wet _,fun _ _=>g.gx ..,fun _ _=>g.gy ..,fun _ _=>g.gz ..,
   fun _ _ _=>g.block.match_edge ..,
   fun _ _ _ _ hp _ hq=>
    ⟨add hp hq,g.block.score_eq _ _ _ _ (g.x_dom hp) _ (g.y_dom hq)
      (g.z_dom (add hp hq)),L.add_score ..⟩⟩
end Good
end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
open OAI.NumberTheory.EllipticRank Low
namespace Reduce
variable {z:Plates false} {s:Scope z.toParams} {b:KitParts s.drop} [HIdx z.L]
set_option synthInstance.maxSize 2048 in
local instance (s:Scope z.toParams) (b:KitParts s.drop):HIdx b.out.L:=
 inferInstanceAs (HIdx z.L)
variable (t:Deck b.out)
set_option synthInstance.maxSize 2048 in
def up:Deck z:={ t with }
variable (F:Render z s b)
variable (a:Stencil) [z.G.Small a.I] [b.out.G.Small a.I]
set_option synthInstance.maxSize 2048 in
lemma cost:F.tune.Span ((up t).cost a) (t.cost a):=by
 rw [Deck.cost,Deck.cost,(up t).scan_rank,t.scan_rank]
 let:s.L.Small a.I:=inferInstanceAs (b.out.G.Small a.I)
 refine Portal.pi_rank (a:=F.Y t.s t.p .canon)
  (b:=fun i=>F.Y (t.out a i) t.p .canon) (fun i=> ?_)
  ((up t).legal_spot a) (t.legal_spot a)
  (((up t).legal_row a).app (legal_auto _)) ((t.legal_row a).app (legal_auto _))
 exact (F.resY _ _ _ _).comp ((F.fly _ _ _ _ _).comp (F.fly _ _ _ _ _))
set_option synthInstance.maxSize 2048 in
lemma fee:F.tune.Span ((up t).fee a) (t.fee a):=by
 rw [Deck.fee,Deck.fee,(up t).scan_rank,t.scan_rank]
 let:s.L.Small a.I:=inferInstanceAs (b.out.G.Small a.I)
 refine Portal.pi_rank (a:=F.Y t.s t.p .canon)
  (b:=fun i=>F.Y (t.out a i) t.p .canon) (fun i=> ?_)
  ((up t).legal_spot a) (t.legal_spot a)
  (((up t).legal_row a).app (legal_auto _)) ((t.legal_row a).app (legal_auto _))
 exact (F.resY _ _ _ _).comp
  ((F.fly _ _ _ _ _).comp ((F.fly _ _ _ _ _).comp ((F.fly _ _ _ _ _).comp ((F.fly _ _ _ _ _).comp (F.fly _ _ _ _ _)))))
set_option synthInstance.maxSize 2048 in
include F in
lemma balance (h:(up t).Balance):t.Balance:=by
 intro p lo hi i j below above
 have loS:z.G.Small lo.I:=i.mono s.le
 have hiS:z.G.Small hi.I:=j.mono s.le
 exact (fee t F lo).le (cost t F hi) (h p lo hi below above)
end Reduce
set_option synthInstance.maxSize 2048 in
theorem wear {y:Trial true} (h:History y):Wear y.toPlates:=by
 obtain ⟨z,root,r,span,s,b,F,pages,rfl,gau,split,mod,test⟩:=h
 refine Deck.wear_of_balance (z:=b.out) ⟨mod,test⟩ ?_
 intro idx t
 let:HIdx z.L:=idx
 let:HIdx (r.trial span).L:=idx
 apply Reduce.balance _ F
 exact Split.balance _ gau ⟨mod.mono s.le,test⟩ split
end OAI.NumberTheory.RankCircuits.Square.Shield
end
end
end
