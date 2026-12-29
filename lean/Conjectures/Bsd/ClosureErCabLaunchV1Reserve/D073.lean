import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D072
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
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
variable {K:Type} [Field K] [NumberField K] {N:Type}
variable [Laws P] {t s:Wing} {D ε v:ℝ} {ι:K →+* F} [Fintype N]
variable {z f:Batch.On P K (N× Fin t.L)} {x:Batch.On P K N}
variable [Spectrum.WAPI] [IsGalois ℚ K] [Harvest P]
theorem Wing.discount {x:Batch P K} {w w' d:ℝ} (f:t.Fly ι w' x)
  (p:w≤ w') (tax:w'- w≤ t.L* d)
  (big:4* HR.rad K≤ exp w):
  ∃ h∈ t.lot P ι w,h.x≤ t.cost x∧ h.d≤ t.deficit w x+ d+ 4:=by
 obtain ⟨y,r,c,e⟩:=f.descend p big
 refine ⟨_,⟨y,r,rfl⟩,c,e.trans ?_⟩
 have b:(4* HR.rad K/ exp w+ 3* exp (w-w'))/ t.L≤ 4:=by
  have i:4* HR.rad K/ exp w≤ 1:=(div_le_one (exp_pos _)).mpr big
  have j:exp (w-w')≤ 1:=exp_le_one_iff.mpr (sub_nonpos.mpr p)
  have l:1≤ (t.L:ℝ):=by
   exact_mod_cast (show 1≤ t.L from t.scale.pos.trans_le t.scale.lower)
  rw [div_le_iff₀ (zero_lt_one.trans_le l)]
  linarith only [i,j,l]
 have h:t.fuel K w'- t.fuel K w≤ d:=by
  rw [fuel_sub,div_le_iff₀' (Nat.cast_pos.mpr (t.scale.pos.trans_le t.scale.lower))]
  exact tax
 unfold deficit
 linarith only [b,h]
namespace Gap
omit [Spectrum.WAPI] [IsGalois ℚ K] in
theorem fuel:t.fuel K (t.L*v)≤ s.low.fuel K v+ rdLog K+ 1:=by
 have h:=(t.fuel_bounds (K:=K) (t.L*v)).2
 rw [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (t.scale.pos.trans_le t.scale.lower):(0:ℝ)< t.L).ne'] at h
 have l:=(s.low.fuel_bounds (K:=K) v).1
 rw [show s.low.L= 1 from rfl,Nat.cast_one,div_one] at l
 linarith only [h,l,rdLog_nonneg K]
variable {lag fee:ℝ}
variable (g:Gap t s ε) (gate:Encoder.SeedGate P ι D) (d:1≤ D)
 (budget:delay t D ε+ rdLog K+ 20≤ lag) (cap:12*ε≤ fee)
 (big:4* HR.rad K≤ exp v)
include g gate d budget cap big
theorem match_lanes [Nonempty N]
   (fx:t.Fly ι (t.L*v) x.batch) (fz:s.low.Fly ι v z.batch):
   ∃ h∈ t.lot P ι (t.L*v), ∃ l∈ s.low.lot P ι v, ∃ Δ,
    LP.Exchange lag fee (t.pair (t.L*v) x.batch) (s.low.pair v z.batch) h l Δ:=by
 have pos:0≤ v:=by
   rw [← exp_le_exp,exp_zero]
   linarith only [big,HR.one_le_rad K]
 have one:1≤ (t.L:ℝ):=by
   exact_mod_cast (show 1≤ t.L from t.scale.pos.trans_le t.scale.lower)
 obtain ⟨f,cf,full,hf⟩:=full_cube P (N× Fin t.L) big
 obtain ⟨a⟩:=g.seed gate pos fz cf
 have inc:=a.income g fz.cubic cf big full
 change _≤ t.eu K N* a.rig.y.H a.rig.Y+ _ at inc
 obtain ⟨j⟩:=Swap.make x.desk x.inj a.rig
 obtain ⟨l,lo,lx,ld⟩:=a.recover g fz hf j default
 have nn:=g.delay_nonneg d
 let u:=t.L*v+ t.L* delay t D ε
 have m:t.L*v≤ u:=le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) nn)
 have fits:exp (t.L*v)+ exp u≤ exp (u+1):=by
   refine (add_le_add (exp_le_exp.mpr m) le_rfl).trans ?_
   rw [exp_add u 1, ← two_mul,mul_comm 2]
   exact mul_le_mul_of_nonneg_left (show (2:ℝ)≤ exp 1 by
    linarith only [add_one_le_exp (1:ℝ)]) (exp_pos u).le
 obtain ⟨y,fy,ey,c⟩:=Wing.step fx j (a.bid g hf) a.tag a.cube fits g.pos
 rw [Fintype.sum_unique,zero_mul] at c
 have le:t.L*v≤ u+1:=by nlinarith [m]
 have tax:u+1- t.L*v≤ t.L* (delay t D ε+ 1):=by unfold u; linarith only [one]
 obtain ⟨h,hi,hx,hd⟩:=Wing.discount fy le tax
   (big.trans (exp_le_exp.mpr (le_mul_of_one_le_left pos one)))
 have p:=t.gain_nonneg x a.rig
 unfold Wing.deficit at hd
 refine ⟨h,hi,l,lo,_,p,?_,?_,?_,?_⟩<;> dsimp only [Wing.pair]
 · have rate_bound:s.q+ ε- t.q≤ fee:=
    g.rate.trans (by linarith only [g.pos,cap])
   linarith only [hx,lx,c,mul_le_mul_of_nonneg_right rate_bound p,cap]
 · unfold Wing.deficit
   have b:t.fuel K (t.L*v)≤ s.low.fuel K v+ rdLog K+ 1:=fuel
   linarith only [b,hd,ey,budget,inc,t.gain_lower x a.rig]
 · unfold Wing.deficit
   linarith only [hd,ey,budget,rdLog_nonneg K]
 · linarith only [ld,g.small,budget,nn,rdLog_nonneg K]
theorem exchange (w:ℝ) (hw:w= t.L*v)
   (h) (hy:h∈ t.lot P ι w)
   (l) (ly:l∈ s.low.lot P ι v):
   ∃ h'∈ t.lot P ι w, ∃ l'∈ s.low.lot P ι v, ∃ Δ,
    LP.Exchange lag fee h l h' l' Δ:=by
 subst w
 obtain ⟨x,fx,rfl⟩:=hy
 obtain ⟨z,fz,rfl⟩:=ly
 have cx:=x.copy_spread (Equiv.prodComm z.I x.I)
 have cz:=z.copy_spread (Equiv.prodAssoc z.I x.I (Fin t.L))
 obtain ⟨h,hi,l,lo,Δ,p,c,cp,sh,sl⟩:=
   g.match_lanes gate d budget cap big (fx.copy cx) (fz.copy cz)
 refine ⟨h,hi,l,lo,Δ,p,?_,?_,?_,?_⟩
 · exact c.trans (add_le_add (add_le_add (t.copy cx).2.2 (s.low.copy cz).2.2) le_rfl)
 · simpa only [Wing.pair,Wing.deficit,(s.low.copy cz).1] using cp
 · simpa only [Wing.pair,Wing.deficit,(t.copy cx).1] using sh
 · simpa only [Wing.pair,Wing.deficit,(s.low.copy cz).1] using sl
end Gap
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
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Kite
open Filter Analytic
variable (k:Kite) {D u v:ℝ}
def lag (K:Type) [Field K] [NumberField K] (D:ℝ):=
 (3* D+ rdLog K+ 20)* log (3*k.base.L/k.r)
theorem lag_pos (d:1≤ D):1≤ k.lag K D:=by
 unfold lag
 have L:1≤ (k.base.L:ℝ):=by exact_mod_cast (show 1≤ k.base.L from k.base.scale.pos.trans_le k.base.scale.lower)
 have r:=k.small.1
 have big:3≤ 3*k.base.L/k.r:=(le_div_iff₀ r).mpr (by linarith only [k.price,k.small.2,L])
 have lb:1≤ log (3*k.base.L/k.r):=by
  rw [← exp_le_exp,exp_log (by linarith only [big]:0< 3*k.base.L/k.r)]
  linarith only [Real.exp_one_lt_d9,big]
 exact one_le_mul_of_one_le_of_one_le (by linarith only [d,rdLog_nonneg K]) lb
theorem affordable (d:1≤ D):12* log (3/k.base.p)≤ k.lag K D:=by
 have L:1≤ (k.base.L:ℝ):=by exact_mod_cast (show 1≤ k.base.L from k.base.scale.pos.trans_le k.base.scale.lower)
 have r:=k.small.1
 have big:3≤ 3*k.base.L/k.r:=(le_div_iff₀ r).mpr (by linarith only [k.price,k.small.2,L])
 have lb:1≤ log (3*k.base.L/k.r):=by
  rw [← exp_le_exp,exp_log (by linarith only [big]:0< 3*k.base.L/k.r)]
  linarith only [Real.exp_one_lt_d9,big]
 have hp:=(Protocols.price k.base).1
 have i:log (3/k.base.p)≤ log (3*k.base.L/k.r):=by
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ hp r]
  linarith only [k.small.2,le_mul_of_one_le_left hp.le L,hp]
 have j:0≤ log (3*k.base.L/k.r):=zero_le_one.trans lb
 unfold lag
 exact (mul_le_mul_of_nonneg_left i (by norm_num:(0:ℝ)≤ 12)).trans
  (mul_le_mul_of_nonneg_right (by linarith only [d,rdLog_nonneg K]) j)
theorem widening (lo:0≤ u) (mid:u< v) (hi:v≤ 2):
  Gap (k.wing u) (k.wing v) (k.r*(v-u)):=by
 obtain ⟨l,r⟩:=k.gap lo mid.le hi
 have s:k.r* (v-u)≤ 1:=
  (mul_le_mul_of_nonneg_left (by linarith only [hi,lo]:v-u≤ 2) k.small.1.le).trans
   (by linarith only [k.small.2,k.price])
 exact ⟨rfl,rfl,rfl,mul_pos k.small.1 (sub_pos.mpr mid),s,l.le,r.le,
  by nlinarith [(k.increase lo mid.le hi).2]⟩
theorem budget (d:1≤ D) (lo:0≤ u) (mid:u< v) (hi:v≤ 2):
  delay (k.wing u) D (k.r*(v-u))+ rdLog K+ 20≤ k.lag K D* log (8/(v-u)):=by
 rw [delay,k.L,lag]
 have L:1≤ (k.base.L:ℝ):=by exact_mod_cast (show 1≤ k.base.L from k.base.scale.pos.trans_le k.base.scale.lower)
 have r:=k.small.1
 have big:3≤ 3*k.base.L/k.r:=(le_div_iff₀ r).mpr (by linarith only [k.price,k.small.2,L])
 have lb:1≤ log (3*k.base.L/k.r):=by
  rw [← exp_le_exp,exp_log (by linarith only [big]:0< 3*k.base.L/k.r)]
  linarith only [Real.exp_one_lt_d9,big]
 have gap:0< v-u:=sub_pos.mpr mid
 have a:1≤ log (8/(v-u)):=by
  rw [← exp_le_exp,exp_log (by positivity:0< 8/(v-u))]
  apply (le_trans (by linarith only [Real.exp_one_lt_d9]:exp 1≤ 3))
  rw [le_div_iff₀ gap]
  linarith only [lo,hi]
 have b:=lb
 have i:log (2*k.base.L/(k.r*(v-u)))≤ log (3*k.base.L/k.r)+ log (8/(v-u)):=by
  have lp:=zero_lt_one.trans_le L
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_right (by linarith only [lp]) (by positivity)
 generalize log (3*k.base.L/k.r)= x,log (8/(v-u))= y at*
 have j:x+ y≤ 2*x*y:=by nlinarith [a,b]
 have n:1≤ x*y:=by nlinarith [a,b]
 have dp:=zero_le_one.trans d
 have bp:=add_nonneg (rdLog_nonneg K) (by norm_num:(0:ℝ)≤ 20)
 linarith only [mul_le_mul_of_nonneg_left (i.trans j) dp,
  mul_le_mul_of_nonneg_left n bp,mul_nonneg dp (zero_le_one.trans n)]
theorem seed [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Gaussian P] [Harvest P]
   [Destruction P] {ι:K →+* F} (gate:Encoder.SeedGate P ι D) (d:1≤ D):
   LP.Seed (k.region P ι) (k.starting K) (k.lag K D):=by
 have h:Tendsto (fun w:ℝ=> w/k.base.L) atTop atTop:=
   tendsto_id.atTop_div_const (Nat.cast_pos.mpr (k.base.scale.pos.trans_le k.base.scale.lower))
 filter_upwards [Wing.bounds P ι k.base.m,h.eventually (Wing.bounds P ι 1),
   h.eventually (k.low P ι),h.eventually (broad K)] with w high low start big
 refine ⟨fun v=> (k.wing v).low.lot P ι (w/k.base.L), ?_,?_,?_⟩
 · exact ⟨w/k.base.L,fun u _=> ⟨high (k.wing u) rfl,(k.wing u).zero P ι w⟩⟩
 · intro v hv
   obtain ⟨l,mem,x,e⟩:=start v hv
   exact ⟨low _ rfl,l,mem,x,e.trans (k.affordable d)⟩
 · intro u hu v hv
   exact (k.widening hu.1 hv.1 hv.2).exchange gate d
    (k.budget d hu.1 hv.1 hv.2) (by
     rw [← mul_assoc]
     exact mul_le_of_le_one_left (sub_nonneg.mpr hv.1.le) (by linarith only [k.small.2,k.price]))
    big w (by rw [k.L,mul_div_cancel₀ _ (Nat.cast_pos.mpr (k.base.scale.pos.trans_le k.base.scale.lower)).ne'])
end Kite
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
variable {K:Type} [Field K] [NumberField K] {N:Type}
structure Shape (k:Kite) (t:ℝ):Prop where
 large:10≤ t
 left:k.base.high.a= exp t
 right:k.base.high.b= 1.5* exp t
 width:k.r= exp (-4*t)
theorem Wing.Narrow.price_eq {w:Wing} (n:w.Narrow):
  w.p= w.high.a* w.high.mu:=by
 have l:0< (w.L:ℝ):=Nat.cast_pos.mpr (w.scale.pos.trans_le w.scale.lower)
 rw [p,n.high_a,Wing.high_mu]
 field_simp
theorem shape {t:ℝ} (ht:10≤ t) {m:ℕ} (p:0< m) (dy: ∃ j:ℕ,m= 2^j):
  ∃ k:Kite,Shape k t∧ k.base.m= m∧ k.base.L= m:=by
 let b:Band:=⟨exp t,1.5* exp t,exp_pos _,by linarith only [exp_pos t]⟩
 have short:b.b≤ (3/2)*b.a:=by unfold b; dsimp; nlinarith
 obtain ⟨w,n,e,l,h⟩:=Wing.make b short p dy le_rfl (by omega)
 have price:w.p= 1/3:=by
  rw [n.price_eq,h,Band.mu]
  dsimp [b]
  field_simp; ring
 have size:30000≤ exp (4*t):=by
  calc
    (30000:ℝ)≤ 2^16:=by norm_num
    _≤ (exp 1)^16:=pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
    _= exp ((16:ℕ)* (1:ℝ)):=(exp_nat_mul _ _).symm
    _≤ _:=exp_le_exp.mpr (by push_cast; linarith only [ht])
 have sc:exp (-4*t)≤ w.p/10000:=by
  rw [price,neg_mul,exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith only [size]
 exact ⟨⟨w,n.left,n.short,exp (-4*t),exp_pos _,sc⟩,
  ⟨ht,congrArg Band.a h,congrArg Band.b h,rfl⟩,e,l⟩
namespace Shape
variable {k:Kite} {t:ℝ} (s:Shape k t)
include s
theorem scale:k.base.L* k.base.a= exp t:=by
 rw [←s.left,Wing.high_a,k.left]
theorem ends {u} (h:u∈ Set.Icc (0:ℝ) 1):
   |(k.wing u).high.a- exp t| ≤ exp (-2*t)∧
   |(k.wing u).high.b- 1.5*exp t| ≤ exp (-2*t):=by
 have d:k.base.L* k.drift u≤ exp (-2*t):=by
   rw [k.drift_eq ⟨h.1,h.2.trans (by norm_num)⟩,←mul_assoc,s.scale,s.width]
   rw [← mul_assoc,← exp_add]
   exact (mul_le_of_le_one_right (exp_pos _).le h.2).trans
    (exp_le_exp.mpr (by linarith only [s.large]))
 constructor
 · rw [←s.left,Wing.high_a,Wing.high_a,Kite.L,(k.endpoints _).1]
   rw [mul_sub,sub_right_comm,sub_self,zero_sub,abs_neg,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (k.slow u).1)]
   exact d
 · rw [←s.right,Wing.high_b,Wing.high_b,Kite.L,(k.endpoints _).2]
   rw [mul_add,add_sub_cancel_left,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (k.slow u).1)]
   exact d
theorem excess {u C} (x:Batch P K) (h:(k.wing u).cost x≤ C*t):
  x.excess (k.wing u).high k.base.m≤ C*k.base.L^2*exp (-t)*t:=by
 rw [Wing.cost_eq,k.m,k.L,k.a] at h
 have a:0< k.base.a/ k.base.L:=
  div_pos k.base.scale.freq (Nat.cast_pos.mpr (k.base.scale.pos.trans_le k.base.scale.lower))
 apply le_of_mul_le_mul_left _ a
 rw [div_mul_eq_mul_div]
 apply h.trans_eq
 conv_rhs=> rw [Real.exp_neg,←s.scale]
 have l:0< (k.base.L:ℝ):=Nat.cast_pos.mpr (k.base.scale.pos.trans_le k.base.scale.lower)
 have p:0< k.base.a:=k.base.scale.freq
 field_simp
theorem lag_bound {D A} (d:1≤ D) (a:100*(D+ rdLog K+ 20)≤ A)
  (l:log k.base.L≤ t):
  k.lag K D≤ A*t:=by
 have L:0< (k.base.L:ℝ):=Nat.cast_pos.mpr (k.base.scale.pos.trans_le k.base.scale.lower)
 have b:log (3*k.base.L/k.r)≤ 6*t:=by
  rw [s.width,log_div (by positivity) (exp_pos _).ne',log_mul (by norm_num) L.ne',log_exp]
  linarith only [log_le_sub_one_of_pos (by norm_num:(0:ℝ)< 3),l,s.large]
 unfold Kite.lag
 have p:=rdLog_nonneg K
 exact (mul_le_mul_of_nonneg_left b (by linarith only [d,p]:0≤ 3*D+ rdLog K+ 20)).trans
  (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith only [a,d,p]) (by linarith only [s.large]))
end Shape
theorem Kite.starting_bound (k:Kite):
  k.starting K≤ rdLog K+ 30:=by
 have hp:=(Protocols.price k.base).1
 have b:k.base.p* log (3/k.base.p)≤ 3:=by
  have i:=log_le_sub_one_of_pos (div_pos (by norm_num:(0:ℝ)< 3) hp)
  exact (mul_le_mul_of_nonneg_left (i.trans (sub_le_self _ zero_le_one)) hp.le).trans_eq
   (mul_div_cancel₀ _ hp.ne')
 have p:k.base.p+ 16*k.r≤ 2:=by linarith only [k.price,k.small.2]
 unfold starting
 linarith only [mul_le_mul_of_nonneg_right p (rdLog_nonneg K),b]
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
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
open Kit
variable [WAPI] {k:Kit C}
structure Estate (k:Kit C) where
 arena (v:FinPlace K):Spectrum.Arena C v.2
 lab (v:FinPlace K):k.lab (some v)= hotLab (arena v)
 see {α:Type} (d:Desk k.setup α) (v:FinPlace K):
  (st d).reel.Watches (arena v) (d.world v)
theorem exists_estate (A:Arenas C): ∃ k:Kit C,Nonempty (Estate k):=by
 let arena (v:FinPlace K):Spectrum.Arena C v.2:=A v.1 v.2
 let k:Kit C:=
  { lab:=fun
     | none=> simpleLab C .cold
     | some v=> hotLab (arena v)
    world:=fun d v=> d.ready.world (arena v) }
 exact ⟨k,⟨⟨arena,fun _=> rfl,fun d v=> (st d).ready.watches (arena v)⟩⟩⟩
namespace Estate
variable (E:Estate k)
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
lemma watch (hx:x.Ready) (v:FinPlace K):
  x.Watches (E.arena v) ((k.desk hx).world v):=
 E.see (k.desk hx) v
include E
lemma traffic:k.Traffic where
 inlet hx hy _ h v:=(E.watch hx v).inlet (E.watch hy v) h
 residual hx f:=
  ⟨fun v=> (E.watch hx v).attach (E.watch (hx.residual f) v),
    fun v=> (E.watch (hx.residual f) v).vanish_residual⟩
 flight hx _ hf _ hT v:=
  (E.watch hx v).flight (hx.flight hf hT).toStock (E.watch _ v)
theorem grading:Grading k.setup:=E.traffic.grading
lemma forward (d:Desk k.setup α) (v:FinPlace K):(d.world v).Forward:=
 have:=(st d).ready.toStock.finite
 (E.see d v).forward (st d).ready.behind (Eventually.of_forall fun _=>
  ⟨0,(add_zero _).symm⟩)
end Estate
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Real Filter
namespace Eddy
def stop (b:Band):=(b.a- b.b)/(b.a+b.b)
def L (b:Band) (t:ℝ):=(1+t)/(1+ stop b)
def R (b:Band) (t:ℝ):=(1-t)/(1- stop b)
def energy (b:Band) (t:ℝ):=(1+t)*log (L b t)+ (1-t)*log (R b t)
def pot (b:Band) (t:ℝ):=energy b (max (stop b) t)
variable (b:Band)
lemma stop_mem:stop b∈ Set.Ioo (-1) 0:=by
 have h:=add_pos b.pos b.pos'
 exact ⟨(lt_div_iff₀ h).mpr (by linarith [b.pos]),
  div_neg_of_neg_of_pos (sub_neg.mpr b.lt) h⟩
lemma posL:0< 1+ stop b:=neg_lt_iff_pos_add'.mp (stop_mem b).1
lemma posR:0< 1- stop b:=sub_pos.mpr ((stop_mem b).2.trans zero_lt_one)
lemma pot_bot:pot b (-1)= 0:=by
 rw [pot,max_eq_left (stop_mem b).1.le]
 simp [energy,L,R,(posL b).ne',(posR b).ne']
lemma L_eq (t:ℝ):L b t= (1+t)*(b.a+b.b)/(2*b.a):=by
 have h:1+ stop b= 2*b.a/(b.a+b.b):=by
  unfold stop
  field_simp [(add_pos b.pos b.pos').ne']
  ring
 rw [L,h,div_div_eq_mul_div]
lemma R_eq (t:ℝ):R b t= (1-t)*(b.a+b.b)/(2*b.b):=by
 have h:1- stop b= 2*b.b/(b.a+b.b):=by
  unfold stop
  field_simp [(add_pos b.pos b.pos').ne']
  ring
 rw [R,h,div_div_eq_mul_div]
lemma pot_top:pot b 0= b.rate:=by
 rw [pot,max_eq_right (stop_mem b).2.le,energy,L_eq,R_eq]
 simp only [add_zero,sub_zero,one_mul]
 have:=b.pos
 have:=b.pos'
 rw [← log_mul (by positivity) (by positivity),div_mul_div_comm,Band.rate]
 ring_nf
lemma slope {t:ℝ} (tp:0< 1+t) (tm:0< 1-t):
  log (L b t)- log (R b t)≤ span b t:=by
 have pl:0< L b t:=div_pos tp (posL b)
 have pr:0< R b t:=div_pos tm (posR b)
 have e:L b t/ R b t= b.b/(1-t)/(b.a/(1+t)):=by
  rw [L_eq,R_eq]
  have:=b.pos
  have:=b.pos'
  field_simp
 rw [← log_div pl.ne' pr.ne',e]
 exact le_max_right _ _
lemma bregman {x y c:ℝ} (hx:0< x) (hy:0< y) (hc:0< c):
  x* (log (y/c)- log (x/c))≤ y- x:=by
 rw [← log_div (by positivity) (by positivity),div_div_div_cancel_right₀ hc.ne']
 exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le).trans
  (by rw [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one])
lemma energy_le {s t:ℝ} (hs: -1< s) (st:s≤ t) (ht:t< 1):
  energy b t≤ energy b s+ (t-s)*span b t:=by
 have sl:=neg_lt_iff_pos_add'.mp hs
 have tl:=neg_lt_iff_pos_add'.mp (hs.trans_le st)
 have tr:=sub_pos.mpr ht
 have sr:=sub_pos.mpr (st.trans_lt ht)
 have e:=mul_le_mul_of_nonneg_left (slope b tl tr) (sub_nonneg.mpr st)
 unfold energy
 unfold L R at*
 linarith [bregman sl tl (posL b),bregman sr tr (posR b)]
lemma pot_le {s t:ℝ} (st:s≤ t) (ht:t< 1):
   pot b t≤ pot b s+ (t-s)*span b t:=by
 have p:0≤ span b t:=le_max_left _ _
 unfold pot
 rcases le_total t (stop b) with h|h
 · rw [max_eq_left h,max_eq_left (st.trans h)]
   exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr st) p)
 · rw [max_eq_right h]
   exact (energy_le b ((stop_mem b).1.trans_le (le_max_left _ _))
    (max_le h st) ht).trans
     (add_le_add_right (mul_le_mul_of_nonneg_right
      (by gcongr; exact le_max_right _ _) p) _)
theorem integrate {I:Type} [Fintype I] (b:I→ Band) (p:ℝ→ ℝ)
  (nonneg: ∀ t,0≤ p t)
  (support: ∀ s t,-1< s→ s≤ t→ t≤ 0→
   p s+ (t-s)*(∑ i,span (b i) s)≤ p t):
  ∑ i,(b i).rate≤ p 0:=by
 have tend:Tendsto (fun n:ℕ=> p 0+ (n:ℝ)⁻¹* (∑ i,span (b i) 0)) atTop
   (nhds (p 0)):=by
  simpa using (((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.mul_const
   (∑ i,span (b i) 0)).const_add (p 0))
 apply ge_of_tendsto tend
 filter_upwards [eventually_gt_atTop 0] with n hn
 let h:=(n:ℝ)⁻¹
 have hp:0< h:=by unfold h; positivity
 let t (i:ℕ):= -1+ i* h
 have mono:StrictMono t:=fun i j hij=> add_lt_add_right
  (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hp) _
 have bot:t 0= -1:=by simp [t]
 have top:t n= 0:=by
  have:(n:ℝ)≠ 0:=by positivity
  simp [t,h,this]
 have step: ∀ m,0< m→ m≤ n→
   ∑ i,pot (b i) (t m)≤ p (t m)+ h* ∑ i,span (b i) (t m):=by
  intro m
  induction m with
  | zero=> simp
  | succ m ih=>
   intro _ le
   have st:=(mono (Nat.lt_succ_self m)).le
   have tm:=(mono.monotone le).trans top.le
   have gap:t (m+1)-t m= h:=by simp only [t,Nat.cast_add,Nat.cast_one]; ring
   refine (Finset.sum_le_sum (fun i _=> pot_le (b i) st (tm.trans_lt zero_lt_one))).trans ?_
   rw [Finset.sum_add_distrib,gap,← Finset.mul_sum]
   apply add_le_add_left
   rcases Nat.eq_zero_or_pos m with rfl|hm
   · simpa [bot,pot_bot] using nonneg (t (0+1))
   · exact (ih hm (by omega)).trans
      (by rw [← gap]; exact support _ _ (bot.ge.trans_lt (mono hm)) st tm)
 simpa only [top,pot_top] using step n hn le_rfl
end Eddy
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→ Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→ G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zj:= @Models.reidx j G e s
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→ Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→ Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→ Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev zv (u:Prog.Env G) (A:G→ Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zT (e:Prog.Env G) (F:G→ Type v):=Prog.readType G F e
private abbrev zw (u:Prog.Env G) (P:G→ Prop):=Prog.readProp G P u
end
open OAI.NumberTheory.RankCircuits.NSA renaming fixed → Hf
noncomputable section
namespace OAI.NumberTheory
namespace RankCircuits.Square
section
open NSA Growth NSA.Transfer NSA.Transfer.Prog
open NumberField WPrism
section
variable {k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
local instance {A:Atlas k₀ p n b}{c:A.Chip}{I:Type}:AddCommGroup (c.Vec I):=
 inferInstanceAs (AddCommGroup (I→c.P.F))
local instance {A:Atlas k₀ p n b}{c:A.Chip}{I:Type}:Module c.P.T (c.Vec I):=
 inferInstanceAs (Module c.P.T (I→c.P.F))
abbrev Rod (I J:Type):=∀ c:A.Chip,c.Vec I→ₗ[c.P.T] c.Vec J
variable {A}{I J K:Type}
namespace Rod
def hit (r:A.Rod I J) {c:A.Chip} (x:c.Vec I):c.Vec J:=r c x
def pull (r:A.Rod I J) (Y:A.Land J):A.Land I:=fun c=>(Y c).comap (r c)
def send (r:A.Rod I J) (X:A.Land I):A.Land J:=fun c=>(X c).map (r c)
def comp (t:A.Rod J K) (u:A.Rod I J):A.Rod I K:=
 fun c=>(t c).comp (u c)
def id:A.Rod I I:=fun _=>.id
def zero:A.Rod I J:=0
def add (r s:A.Rod I J):A.Rod I J:=r+s
def sub (r s:A.Rod I J):A.Rod I J:=r-s
end Rod
def time (d:A.Chip→ℕ):A.Rod I I:=
 fun c=>c.P.U^ d c• (LinearMap.id:c.Vec I→ₗ[c.P.T] c.Vec I)
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
open RankCircuits.NSA.ShelfModel
private abbrev eQ (z:Params) (p:HPrime):=(zu (zu (zu (zu (zu Prog.empty (fun ρ=>StationField) z.k) (fun ρ=>Nat.Primes) p) (fun ρ=>ℕ) z.n) (fun ρ=>ℝ) z.bar) (fun ρ=>∀ p₀:Nat.Primes,Atlas ρ.1.1.1.2 p₀ ρ.1.2 ρ.2) z.maps)
private theorem rQ (z:Params) (p:HPrime) {b:Stage}{q:Prop}
  (k:∀ {j s},Models j (eQ z p) s→Need j b q):q:=
 zc (fun _=>zx z.k _ (zs StationField) (fun _ a=>zx p _ (zs Nat.Primes) (fun _ c=>
  zx z.n _ (zs ℕ) (fun _ d=>zx z.bar _ (zs ℝ) (fun _ e=>
  zd z.maps _ (zt (zp (zp (zp zm a) d) e)) (fun r _ f=>
  k (zp (zp (zp (zp (zp zm (zi a r)) (zi c r)) (zi d r)) (zi e r)) f)))))))
variable {I J K:NSA.Obj.{0}}
def rods (p:HPrime) (I J:NSA.Obj.{0}):=
 zT (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Type) J) (fun ρ=>Atlas.Rod ((((ρ.1).1).2) ((((((ρ.1).1).1).1).1).2)) ((ρ.1).2) (ρ.2))
abbrev Rod p I J:=(z.rods p I J).El
abbrev Pen p:=z.Rod p z.L z.L
variable {c:z.Cell p}
def time (d:z.Pulse p):z.Rod p I I:=(zv (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>(Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2))→ℕ) d) (fun ρ=>Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ=>Atlas.time ρ.2) (Params.rods z p I I) (Params.rQ z p (fun mQ=>zd d _ (zt (zp (zp zm (zt mQ)) (zs ℕ))) (fun r17 _ h19=>zx I _ (zs Type) (fun _ h21=>zb (zf (zp (zp (zj mQ r17) h21) h19) (zt (zp (zp (zj mQ r17) h21) h21))))))))
namespace Rod
variable {z} (r:z.Rod p I J) {X:z.Land p I}{Y:z.Land p J}
def hit (x:z.vec c I):z.vec c J:=(zv (zu (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Type) J) (fun ρ=>Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) r) (fun ρ=>Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) c) (fun ρ=>Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) x) (fun ρ=>Atlas.Chip.Vec ρ.1.2 ρ.1.1.1.2) (fun ρ=>Atlas.Rod.hit ρ.1.1.2 ρ.2) (Params.vec z c J) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h21=>zx J _ (zs Type) (fun _ h23=>zd r _ (zt (zp (zp mQ h21) h23)) (fun r24 _ h26=>zd c _ (zt (zj mQ r24)) (fun r27 _ h29=>zd x _ (zt (zp (zp (zj (zj mQ r24) r27) h29) (zi (zi h21 r24) r27))) (fun r30 _ h32=>zb (zf (zp (zp (zp (zp (zp (zj (zj (zj mQ r24) r27) r30) (zi (zi (zi h21 r24) r27) r30)) (zi (zi (zi h23 r24) r27) r30)) (zi (zi h26 r27) r30)) (zi h29 r30)) h32) (zt (zp (zp (zj (zj (zj mQ r24) r27) r30) (zi h29 r30)) (zi (zi (zi h23 r24) r27) r30))))))))))))
def pull (Y:z.Land p J):z.Land p I:=(zv (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Type) J) (fun ρ=>Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) r) (fun ρ=>Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2) Y) (fun ρ=>Atlas.Land (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.2) (fun ρ=>Atlas.Rod.pull ρ.1.2 ρ.2) (Params.parcel z p I) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h20=>zx J _ (zs Type) (fun _ h22=>zd r _ (zt (zp (zp mQ h20) h22)) (fun r23 _ h25=>zd Y _ (zt (zp (zj mQ r23) (zi h22 r23))) (fun r26 _ h28=>zb (zf (zp (zp (zp (zp (zj (zj mQ r23) r26) (zi (zi h20 r23) r26)) (zi (zi h22 r23) r26)) (zi h25 r26)) h28) (zt (zp (zj (zj mQ r23) r26) (zi (zi h20 r23) r26)))))))))))
def send (X:z.Land p I):z.Land p J:=(zv (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Type) J) (fun ρ=>Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) r) (fun ρ=>Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) X) (fun ρ=>Atlas.Land (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.2) (fun ρ=>Atlas.Rod.send ρ.1.2 ρ.2) (Params.parcel z p J) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h20=>zx J _ (zs Type) (fun _ h22=>zd r _ (zt (zp (zp mQ h20) h22)) (fun r23 _ h25=>zd X _ (zt (zp (zj mQ r23) (zi h20 r23))) (fun r26 _ h28=>zb (zf (zp (zp (zp (zp (zj (zj mQ r23) r26) (zi (zi h20 r23) r26)) (zi (zi h22 r23) r26)) (zi h25 r26)) h28) (zt (zp (A:=fun _=>Type) (x:=J) (zj (zj mQ r23) r26) (zi (zi h22 r23) r26)))))))))))
def comp (t:z.Rod p J K) (r:z.Rod p I J):z.Rod p I K:=(zv (zu (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Type) J) (fun ρ=>Type) K) (fun ρ=>Atlas.Rod (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) t) (fun ρ=>Atlas.Rod (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2) r) (fun ρ=>Atlas.Rod (ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.1.2) ρ.1.1.1.1.2 ρ.1.1.2) (fun ρ=>Atlas.Rod.comp ρ.1.2 ρ.2) (Params.rods z p I K) (Params.rQ z p (fun mQ=>zx J _ (zs Type) (fun _ h21=>zx K _ (zs Type) (fun _ h23=>zd t _ (zt (zp (zp mQ h21) h23)) (fun r24 _ h26=>zx I _ (zs Type) (fun _ h28=>zd r _ (zt (zp (zp (zj mQ r24) h28) (zi h21 r24))) (fun r29 _ h31=>zb (zf (zp (zp (zp (zp (zp (zj (zj mQ r24) r29) (zi h28 r29)) (zi (zi h21 r24) r29)) (zi (zi h23 r24) r29)) (zi h26 r29)) h31) (zt (zp (A:=fun _=>Type) (x:=K) (zp (A:=fun _=>Type) (x:=I) (zj (zj mQ r24) r29) (zi h28 r29)) (zi (zi h23 r24) r29))))))))))))
def id:z.Rod p I I:=(zv (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) ρ.2 ρ.2) (fun ρ=>Atlas.Rod.id) (Params.rods z p I I) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h17=>zb (zf (zp mQ h17) (zt (zp (zp mQ h17) h17)))))))
set_option synthInstance.maxSize 2048 in
instance:Zero (z.Rod p I J):=⟨(zv (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Type) J) (fun ρ=>Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ=>Atlas.Rod.zero) (Params.rods z p I J) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h18=>zx J _ (zs Type) (fun _ h20=>zb (zf (zp (zp mQ h18) h20) (zt (zp (zp mQ h18) h20))))))))⟩
set_option synthInstance.maxSize 2048 in
instance:Add (z.Rod p I J):=⟨fun a b=>(zv (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Type) J) (fun ρ=>Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) a) (fun ρ=>Atlas.Rod (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.2) b) (fun ρ=>Atlas.Rod (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2) (fun ρ=>Atlas.Rod.add ρ.1.2 ρ.2) (Params.rods z p I J) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h20=>zx J _ (zs Type) (fun _ h22=>zd a _ (zt (zp (zp mQ h20) h22)) (fun r23 _ h25=>zd b _ (zt (zp (zp (zj mQ r23) (zi h20 r23)) (zi h22 r23))) (fun r26 _ h28=>zb (zf (zp (zp (zp (zp (zj (zj mQ r23) r26) (zi (zi h20 r23) r26)) (zi (zi h22 r23) r26)) (zi h25 r26)) h28) (zt (zp (zp (zj (zj mQ r23) r26) (zi (zi h20 r23) r26)) (zi (zi h22 r23) r26)))))))))))⟩
set_option synthInstance.maxSize 2048 in
instance:Sub (z.Rod p I J):=⟨fun a b=>(zv (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Type) J) (fun ρ=>Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) a) (fun ρ=>Atlas.Rod (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.2) b) (fun ρ=>Atlas.Rod (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2) (fun ρ=>Atlas.Rod.sub ρ.1.2 ρ.2) (Params.rods z p I J) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h20=>zx J _ (zs Type) (fun _ h22=>zd a _ (zt (zp (zp mQ h20) h22)) (fun r23 _ h25=>zd b _ (zt (zp (zp (zj mQ r23) (zi h20 r23)) (zi h22 r23))) (fun r26 _ h28=>zb (zf (zp (zp (zp (zp (zj (zj mQ r23) r26) (zi (zi h20 r23) r26)) (zi (zi h22 r23) r26)) (zi h25 r26)) h28) (zt (zp (zp (zj (zj mQ r23) r26) (zi (zi h20 r23) r26)) (zi (zi h22 r23) r26)))))))))))⟩
private abbrev Row92:=Σ t:(Σ _:(Σ _:(Σ _:(Σ _:Unit,StationField),Nat.Primes),ℕ),ℝ),
 ∀ p:Nat.Primes,Atlas t.1.1.1.2 p t.1.2 t.2
private abbrev frame92 (t:Row92):=t.2 t.1.1.1.2
section
variable {j:Stage} {R:Sample→Row92} {S T W:Sample→Type}
 {U V:∀i,(frame92 (R i)).Land (S i)} {C:∀i,(frame92 (R i)).Chip}
 {x y:z.vec c I} {u v:∀i,(C i).Vec (S i)}
 {F H:∀i,(frame92 (R i)).Rod (S i) (T i)} {s:z.Rod p I J}
 {D:∀i,(frame92 (R i)).Chip→ℕ} {d:z.Pulse p}
variable {r}
private lemma land92 (a:Models j (eQ z p) R) (b:Rep j I S):
  Rep j (z.parcel p I) (fun i=>(frame92 (R i)).Land (S i)):=
 rep_readType _ _ _ _ (zp a b)
private lemma cell92 (a:Models j (eQ z p) R):
 Rep j (z.chip p) (fun i=>(frame92 (R i)).Chip):=rep_readType _ _ _ _ a
private lemma vec92 (a:Models j (eQ z p) R) (b:Rep j I S) (d:Rep j c C):
 Rep j (z.vec c I) (fun i=>(C i).Vec (S i)):=rep_readType _ _ _ _ (zp (zp a d) b)
private lemma nul92 (a:Models j (eQ z p) R) (b:Rep j I S) (d:Rep j c C):
  Rep j (0:z.vec c I) (fun i=>(0:(C i).Vec (S i))):=
 rep_read _ _ _ _ _ _ _ (zp (zp a b) d)
private lemma add92 (a:Models j (eQ z p) R) (b:Rep j I S) (d:Rep j c C) (x0:Rep j x u) (y0:Rep j y v):
  Rep j (x+y) (fun i=>u i+v i):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp a b) d) x0) y0)
private lemma sub92 (a:Models j (eQ z p) R) (b:Rep j I S) (d:Rep j c C) (x0:Rep j x u) (y0:Rep j y v):
  Rep j (x-y) (fun i=>u i-v i):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp a b) d) x0) y0)
private lemma has92 (a:Models j (eQ z p) R) (b:Rep j I S) (d:Rep j c C) (l:Rep j X U) (v:Rep j x u):
  Tr j (Land.Holds X x) (fun i=>u i∈ U i (C i)):=
 tr_readProp _ _ _ _ (zp (zp (zp (zp a b) d) l) v)
private lemma rod92 (a:Models j (eQ z p) R) (b:Rep j I S) (k:Rep j J T):
 Rep j (z.rods p I J) (fun i=>(frame92 (R i)).Rod (S i) (T i)):=
 rep_readType _ _ _ _ (zp (zp a b) k)
private lemma hit92 (a:Models j (eQ z p) R) (b:Rep j I S) (k:Rep j J T)
 (h:Rep j r F) (l:Rep j c C) (q:Rep j x u):
 Rep j (r.hit x) (fun i=>F i (C i) (u i)):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp (zp a b) k) h) l) q)
private lemma zero92 (a:Models j (eQ z p) R) (b:Rep j I S) (k:Rep j J T):
 Rep j (0:z.Rod p I J) (fun i=>(0:(frame92 (R i)).Rod (S i) (T i))):=
 rep_read _ _ _ _ _ _ _ (zp (zp a b) k)
private lemma id92 (a:Models j (eQ z p) R) (b:Rep j I S):
 Rep j (id:z.Rod p I I) (fun i=>(Atlas.Rod.id:(frame92 (R i)).Rod (S i) (S i))):=
 rep_read _ _ _ _ _ _ _ (zp a b)
private lemma plus92 (a:Models j (eQ z p) R) (b:Rep j I S) (k:Rep j J T)
 (h:Rep j r F) (q:Rep j s H):
 Rep j (r+s) (fun i=>F i+H i):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp a b) k) h) q)
private lemma minus92 (a:Models j (eQ z p) R) (b:Rep j I S) (k:Rep j J T)
 (h:Rep j r F) (q:Rep j s H):
 Rep j (r-s) (fun i=>F i-H i):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp a b) k) h) q)
private lemma comp92 {t:z.Rod p J K} {L:∀i,(frame92 (R i)).Rod (T i) (W i)}
 (a:Models j (eQ z p) R) (b:Rep j I S) (k:Rep j J T) (o:Rep j K W)
 (h:Rep j r F) (q:Rep j t L):
 Rep j (t.comp r) (fun i=>Atlas.Rod.comp (L i) (F i)):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp (zp a b) k) o) q) h)
private lemma pull92 {N:∀i,(frame92 (R i)).Land (T i)} (a:Models j (eQ z p) R)
 (b:Rep j I S) (k:Rep j J T) (h:Rep j r F) (q:Rep j Y N):
 Rep j (r.pull Y) (fun i=>Atlas.Rod.pull (F i) (N i)):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp a b) k) h) q)
private lemma send92 (a:Models j (eQ z p) R) (b:Rep j I S) (k:Rep j J T)
 (h:Rep j r F) (q:Rep j X U):
 Rep j (r.send X) (fun i=>Atlas.Rod.send (F i) (U i)):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp a b) k) h) q)
private lemma time92 (a:Models j (eQ z p) R) (b:Rep j I S) (q:Rep j d D):
 Rep j (z.time d:z.Rod p I I) (fun i=>Atlas.time (I:=S i) (D i)):=
 rep_read _ _ _ _ _ _ _ (zp (zp a b) q)
private def lenVal92 (X Y:z.Land p I) (c:z.Cell p):(NSA.fixed ℝ):=
 (zv (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) X) (fun ρ=>Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) Y) (fun ρ=>Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) c) (fun ρ=>ℝ) (fun ρ=>Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (fixed ℝ) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h20=>zd X _ (zt (zp mQ h20)) (fun r21 _ h23=>zd Y _ (zt (zp (Models.reidx mQ r21) (zi h20 r21))) (fun r24 _ h26=>zd c _ (zt (Models.reidx (Models.reidx mQ r21) r24)) (fun r27 _ h29=>zb (zf (zp (zp (zp (zp (Models.reidx (Models.reidx (Models.reidx mQ r21) r24) r27) (zi (zi (zi h20 r21) r24) r27)) (zi (zi h23 r24) r27)) (zi h26 r27)) h29) (zs ℝ)))))))))
private lemma len92 {Z:z.Land p I} (m:Models j (eQ z p) R) (b:Rep j I S)
  (x:Rep j X U) (y:Rep j Z V) (d:Rep j c C):
  Rep j (lenVal92 X Z c) (fun i=>Atlas.len (U i) (V i) (C i)):=
 by
  have q0:=rep_read _ (fun _=>ℝ) (fun ρ=>Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) X) (fun ρ=>Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) Z) (fun ρ=>Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) c) (fixed ℝ) (Params.rQ z p (fun mQ=>zx I _ (zs Type) (fun _ h20=>zd X _ (zt (zp mQ h20)) (fun r21 _ h23=>zd Z _ (zt (zp (Models.reidx mQ r21) (zi h20 r21))) (fun r24 _ h26=>zd c _ (zt (Models.reidx (Models.reidx mQ r21) r24)) (fun r27 _ h29=>zb (zf (zp (zp (zp (zp (Models.reidx (Models.reidx (Models.reidx mQ r21) r24) r27) (zi (zi (zi h20 r21) r24) r27)) (zi (zi h23 r24) r27)) (zi h26 r27)) h29) (zs ℝ)))))))) (fun i=>⟨⟨⟨⟨R i,S i⟩,U i⟩,V i⟩,C i⟩) (zp (zp (zp (zp m b) x) y) d)
  exact q0
end
section
variable (s:z.Rod p I J) (x y:z.vec c I)
set_option maxHeartbeats 680000 in
@[simp] lemma hit_zero:r.hit (0:z.vec c I)=0:=by
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,T,k0⟩:=(rep_std e1.stage Type).exists_rep J
 obtain ⟨e3,F,h0⟩:=(rod92 ((a0.reidx e1).reidx e2) (b0.reidx e2) k0).exists_rep r
 obtain ⟨e4,C,g0⟩:=(cell92 (((a0.reidx e1).reidx e2).reidx e3)).exists_rep c
 have a:=((((a0.reidx e1).reidx e2).reidx e3).reidx e4)
 have b:=(((b0.reidx e2).reidx e3).reidx e4)
 have k:=((k0.reidx e3).reidx e4)
 have h:=(h0.reidx e4)
 have g:=g0
 apply (hit92 a b k h g (nul92 a b g)).eq_iff (nul92 a k g) |>.mpr
 exact Filter.Eventually.of_forall fun i=>map_zero _
set_option maxHeartbeats 680000 in
@[simp] lemma hit_add:r.hit (x+y)=r.hit x+r.hit y:=by
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,T,k0⟩:=(rep_std e1.stage Type).exists_rep J
 obtain ⟨e3,F,h0⟩:=(rod92 ((a0.reidx e1).reidx e2) (b0.reidx e2) k0).exists_rep r
 obtain ⟨e4,C,g0⟩:=(cell92 (((a0.reidx e1).reidx e2).reidx e3)).exists_rep c
 obtain ⟨e5,B,v0⟩:=(vec92 ((((a0.reidx e1).reidx e2).reidx e3).reidx e4) (((b0.reidx e2).reidx e3).reidx e4) g0).exists_rep x
 obtain ⟨e6,A,u0⟩:=(vec92 (((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5) ((((b0.reidx e2).reidx e3).reidx e4).reidx e5) (g0.reidx e5)).exists_rep y
 have a:=((((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have b:=(((((b0.reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have k:=((((k0.reidx e3).reidx e4).reidx e5).reidx e6)
 have h:=(((h0.reidx e4).reidx e5).reidx e6)
 have g:=((g0.reidx e5).reidx e6)
 have v:=(v0.reidx e6)
 have u:=u0
 apply (hit92 a b k h g (add92 a b g v u)).eq_iff (add92 a k g (hit92 a b k h g v) (hit92 a b k h g u)) |>.mpr
 exact Filter.Eventually.of_forall fun i=>map_add _ _ _
set_option maxHeartbeats 680000 in
@[simp] lemma hit_sub:r.hit (x-y)=r.hit x- r.hit y:=by
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,T,k0⟩:=(rep_std e1.stage Type).exists_rep J
 obtain ⟨e3,F,h0⟩:=(rod92 ((a0.reidx e1).reidx e2) (b0.reidx e2) k0).exists_rep r
 obtain ⟨e4,C,g0⟩:=(cell92 (((a0.reidx e1).reidx e2).reidx e3)).exists_rep c
 obtain ⟨e5,B,v0⟩:=(vec92 ((((a0.reidx e1).reidx e2).reidx e3).reidx e4) (((b0.reidx e2).reidx e3).reidx e4) g0).exists_rep x
 obtain ⟨e6,A,u0⟩:=(vec92 (((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5) ((((b0.reidx e2).reidx e3).reidx e4).reidx e5) (g0.reidx e5)).exists_rep y
 have a:=((((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have b:=(((((b0.reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have k:=((((k0.reidx e3).reidx e4).reidx e5).reidx e6)
 have h:=(((h0.reidx e4).reidx e5).reidx e6)
 have g:=((g0.reidx e5).reidx e6)
 have v:=(v0.reidx e6)
 have u:=u0
 apply (hit92 a b k h g (sub92 a b g v u)).eq_iff (sub92 a k g (hit92 a b k h g v) (hit92 a b k h g u)) |>.mpr
 exact Filter.Eventually.of_forall fun i=>map_sub _ _ _
set_option maxHeartbeats 680000 in
@[simp] lemma comp_hit (t:z.Rod p J K):(t.comp r).hit x=t.hit (r.hit x):=by
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,T,k0⟩:=(rep_std e1.stage Type).exists_rep J
 obtain ⟨e3,W,o0⟩:=(rep_std e2.stage Type).exists_rep K
 obtain ⟨e4,F,h0⟩:=(rod92 (((a0.reidx e1).reidx e2).reidx e3) ((b0.reidx e2).reidx e3) (k0.reidx e3)).exists_rep r
 obtain ⟨e5,L,w0⟩:=(rod92 ((((a0.reidx e1).reidx e2).reidx e3).reidx e4) ((k0.reidx e3).reidx e4) (o0.reidx e4)).exists_rep t
 obtain ⟨e6,C,g0⟩:=(cell92 (((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5)).exists_rep c
 obtain ⟨e7,B,v0⟩:=(vec92 ((((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5).reidx e6) (((((b0.reidx e2).reidx e3).reidx e4).reidx e5).reidx e6) g0).exists_rep x
 have a:=(((((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5).reidx e6).reidx e7)
 have b:=((((((b0.reidx e2).reidx e3).reidx e4).reidx e5).reidx e6).reidx e7)
 have k:=(((((k0.reidx e3).reidx e4).reidx e5).reidx e6).reidx e7)
 have o:=((((o0.reidx e4).reidx e5).reidx e6).reidx e7)
 have h:=(((h0.reidx e5).reidx e6).reidx e7)
 have w:=((w0.reidx e6).reidx e7)
 have g:=(g0.reidx e7)
 have v:=v0
 apply (hit92 a b o (comp92 a b k o h w) g v).eq_iff (hit92 a k o w g (hit92 a b k h g v)) |>.mpr
 exact Filter.Eventually.of_forall fun i=>rfl
set_option maxHeartbeats 680000 in
@[simp] lemma id_hit:id.hit x=x:=by
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,C,g0⟩:=(cell92 (a0.reidx e1)).exists_rep c
 obtain ⟨e3,B,v0⟩:=(vec92 ((a0.reidx e1).reidx e2) (b0.reidx e2) g0).exists_rep x
 have a:=(((a0.reidx e1).reidx e2).reidx e3)
 have b:=((b0.reidx e2).reidx e3)
 have g:=(g0.reidx e3)
 have v:=v0
 apply (hit92 a b b (id92 a b) g v).eq_iff (v) |>.mpr
 exact Filter.Eventually.of_forall fun i=>rfl
set_option maxHeartbeats 680000 in
@[simp] lemma zero_hit:(0:z.Rod p I J).hit x=0:=by
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,T,k0⟩:=(rep_std e1.stage Type).exists_rep J
 obtain ⟨e3,C,g0⟩:=(cell92 ((a0.reidx e1).reidx e2)).exists_rep c
 obtain ⟨e4,B,v0⟩:=(vec92 (((a0.reidx e1).reidx e2).reidx e3) ((b0.reidx e2).reidx e3) g0).exists_rep x
 have a:=((((a0.reidx e1).reidx e2).reidx e3).reidx e4)
 have b:=(((b0.reidx e2).reidx e3).reidx e4)
 have k:=((k0.reidx e3).reidx e4)
 have g:=(g0.reidx e4)
 have v:=v0
 apply (hit92 a b k (zero92 a b k) g v).eq_iff (nul92 a k g) |>.mpr
 exact Filter.Eventually.of_forall fun i=>rfl
set_option maxHeartbeats 680000 in
@[simp] lemma add_hit:(r+s).hit x=r.hit x+s.hit x:=by
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,T,k0⟩:=(rep_std e1.stage Type).exists_rep J
 obtain ⟨e3,F,h0⟩:=(rod92 ((a0.reidx e1).reidx e2) (b0.reidx e2) k0).exists_rep r
 obtain ⟨e4,H,q0⟩:=(rod92 (((a0.reidx e1).reidx e2).reidx e3) ((b0.reidx e2).reidx e3) (k0.reidx e3)).exists_rep s
 obtain ⟨e5,C,g0⟩:=(cell92 ((((a0.reidx e1).reidx e2).reidx e3).reidx e4)).exists_rep c
 obtain ⟨e6,B,v0⟩:=(vec92 (((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5) ((((b0.reidx e2).reidx e3).reidx e4).reidx e5) g0).exists_rep x
 have a:=((((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have b:=(((((b0.reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have k:=((((k0.reidx e3).reidx e4).reidx e5).reidx e6)
 have h:=(((h0.reidx e4).reidx e5).reidx e6)
 have q:=((q0.reidx e5).reidx e6)
 have g:=(g0.reidx e6)
 have v:=v0
 apply (hit92 a b k (plus92 a b k h q) g v).eq_iff (add92 a k g (hit92 a b k h g v) (hit92 a b k q g v)) |>.mpr
 exact Filter.Eventually.of_forall fun i=>rfl
set_option maxHeartbeats 680000 in
@[simp] lemma sub_hit:(r-s).hit x=r.hit x- s.hit x:=by
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,T,k0⟩:=(rep_std e1.stage Type).exists_rep J
 obtain ⟨e3,F,h0⟩:=(rod92 ((a0.reidx e1).reidx e2) (b0.reidx e2) k0).exists_rep r
 obtain ⟨e4,H,q0⟩:=(rod92 (((a0.reidx e1).reidx e2).reidx e3) ((b0.reidx e2).reidx e3) (k0.reidx e3)).exists_rep s
 obtain ⟨e5,C,g0⟩:=(cell92 ((((a0.reidx e1).reidx e2).reidx e3).reidx e4)).exists_rep c
 obtain ⟨e6,B,v0⟩:=(vec92 (((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5) ((((b0.reidx e2).reidx e3).reidx e4).reidx e5) g0).exists_rep x
 have a:=((((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have b:=(((((b0.reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have k:=((((k0.reidx e3).reidx e4).reidx e5).reidx e6)
 have h:=(((h0.reidx e4).reidx e5).reidx e6)
 have q:=((q0.reidx e5).reidx e6)
 have g:=(g0.reidx e6)
 have v:=v0
 apply (hit92 a b k (minus92 a b k h q) g v).eq_iff (sub92 a k g (hit92 a b k h g v) (hit92 a b k q g v)) |>.mpr
 exact Filter.Eventually.of_forall fun i=>rfl
end
set_option maxHeartbeats 1200000 in
lemma vol (X:z.Land p I) (Y:z.Land p J):
  z.vol (r.pull Y) X=z.vol Y (r.send X):=by
 unfold Params.vol
 congr 1;funext c
 unfold density
 congr 2
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,T,k0⟩:=(rep_std e1.stage Type).exists_rep J
 obtain ⟨e3,F,h0⟩:=(rod92 ((a0.reidx e1).reidx e2) (b0.reidx e2) k0).exists_rep r
 obtain ⟨e4,U,l0⟩:=(land92 (((a0.reidx e1).reidx e2).reidx e3) ((b0.reidx e2).reidx e3)).exists_rep X
 obtain ⟨e5,N,m0⟩:=(land92 ((((a0.reidx e1).reidx e2).reidx e3).reidx e4) ((k0.reidx e3).reidx e4)).exists_rep Y
 obtain ⟨e6,C,g0⟩:=(cell92 (((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5)).exists_rep c
 have a:=((((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have b:=(((((b0.reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have k:=((((k0.reidx e3).reidx e4).reidx e5).reidx e6)
 have h:=(((h0.reidx e4).reidx e5).reidx e6)
 have l:=((l0.reidx e5).reidx e6)
 have m:=(m0.reidx e6)
 have g:=g0
 let F:=fun i:Sample=>F (e4 (e5 (e6 i)))
 let U:=fun i:Sample=>U (e5 (e6 i))
 let N:=fun i:Sample=>N (e6 i)
 apply (len92 a b (pull92 a b k h m) l g).eq_iff (len92 a k m (send92 a b k h l) g) |>.mpr
 exact Filter.Eventually.of_forall fun i=>congrArg (fun n:ℕ=>Real.log n*(C i).P.factor) (rix_comap (F i (C i)) (U i (C i)) (N i (C i)))
set_option maxHeartbeats 950000 in
@[simp] lemma holds_pull {x:z.vec c I}:(Params.Land.Holds (r.pull Y) x)↔(Params.Land.Holds Y (r.hit x)):=by
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,T,k0⟩:=(rep_std e1.stage Type).exists_rep J
 obtain ⟨e3,F,h0⟩:=(rod92 ((a0.reidx e1).reidx e2) (b0.reidx e2) k0).exists_rep r
 obtain ⟨e4,N,m0⟩:=(land92 (((a0.reidx e1).reidx e2).reidx e3) (k0.reidx e3)).exists_rep Y
 obtain ⟨e5,C,g0⟩:=(cell92 ((((a0.reidx e1).reidx e2).reidx e3).reidx e4)).exists_rep c
 obtain ⟨e6,B,v0⟩:=(vec92 (((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5) ((((b0.reidx e2).reidx e3).reidx e4).reidx e5) g0).exists_rep x
 have a:=((((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have b:=(((((b0.reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have k:=((((k0.reidx e3).reidx e4).reidx e5).reidx e6)
 have h:=(((h0.reidx e4).reidx e5).reidx e6)
 have m:=((m0.reidx e5).reidx e6)
 have g:=(g0.reidx e6)
 have v:=v0
 have q:=has92 a k g m (hit92 a b k h g v)
 exact (has92 a b g (pull92 a b k h m) v).trans (Iff.symm q)
set_option maxHeartbeats 1100000 in
lemma holds_send {y:z.vec c J}:(Params.Land.Holds (r.send X) y)↔∃ x,(Params.Land.Holds X x)∧r.hit x=y:=by
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,T,k0⟩:=(rep_std e1.stage Type).exists_rep J
 obtain ⟨e3,F,h0⟩:=(rod92 ((a0.reidx e1).reidx e2) (b0.reidx e2) k0).exists_rep r
 obtain ⟨e4,U,l0⟩:=(land92 (((a0.reidx e1).reidx e2).reidx e3) ((b0.reidx e2).reidx e3)).exists_rep X
 obtain ⟨e5,C,g0⟩:=(cell92 ((((a0.reidx e1).reidx e2).reidx e3).reidx e4)).exists_rep c
 obtain ⟨e6,A,u0⟩:=(vec92 (((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5) (((k0.reidx e3).reidx e4).reidx e5) g0).exists_rep y
 have a:=((((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have b:=(((((b0.reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have k:=((((k0.reidx e3).reidx e4).reidx e5).reidx e6)
 have h:=(((h0.reidx e4).reidx e5).reidx e6)
 have l:=((l0.reidx e5).reidx e6)
 have g:=(g0.reidx e6)
 have u:=u0
 refine (has92 a k g (send92 a b k h l) u).trans (Iff.symm ?_)
 refine tr_ex _ _ _ _ (vec92 a b g) ?_
 intro x e B v
 exact tr_and _ _ _ _ (has92 (a.reidx e) (b.reidx e) (g.reidx e) (l.reidx e) v)
  ((hit92 (a.reidx e) (b.reidx e) (k.reidx e) (h.reidx e) (g.reidx e) v).eq_iff (u.reidx e))
def Sends (X:z.Land p I) (Y:z.Land p J):=
 ∀ ⦃c:z.Cell p⦄ ⦃x:z.vec c I⦄,(Params.Land.Holds X x)→(Params.Land.Holds Y (r.hit x))
lemma pull_iff:X≤r.pull Y↔r.Sends X Y:=by simp [Land.le_iff,Sends]
lemma send_iff:r.send X≤Y↔r.Sends X Y:=by simp [Land.le_iff,Sends,holds_send]
lemma into (X):r.Sends X (r.send X):=r.send_iff.mp le_rfl
lemma from_pull (Y):r.Sends (r.pull Y) Y:=r.pull_iff.mp le_rfl
lemma adjoint:GaloisConnection r.send r.pull:=
 fun _ _=>r.send_iff.trans r.pull_iff.symm
lemma send_mono:Monotone r.send:=r.adjoint.monotone_l
lemma pull_mono:Monotone r.pull:=r.adjoint.monotone_u
lemma send_sup (X X'):r.send (X⊔ X')=r.send X⊔ r.send X':=r.adjoint.l_sup
lemma pull_inf (Y Y'):r.pull (Y⊓ Y')=r.pull Y⊓ r.pull Y':=r.adjoint.u_inf
variable {r}
lemma Sends.pull (h:r.Sends X Y):X≤r.pull Y:=r.pull_iff.mpr h
lemma Sends.send (h:r.Sends X Y):r.send X≤Y:=r.send_iff.mpr h
lemma Sends.to {Z} (h:r.Sends X Y) (l:Y≤Z):r.Sends X Z:=
 r.send_iff.mp (h.send.trans l)
lemma Sends.on {W} (h:r.Sends X Y) (l:W≤X):r.Sends W Y:=
 r.pull_iff.mp (l.trans h.pull)
end Rod
open Rod
set_option maxHeartbeats 1100000 in
lemma time_sends (d:z.Pulse p) (X:z.Land p I):(z.time d).Sends X X:=by
 intro c x
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,D,n0⟩:=(rep_arr (cell92 (a0.reidx e1)) (rep_std _ ℕ)).exists_rep d
 obtain ⟨e3,U,l0⟩:=(land92 ((a0.reidx e1).reidx e2) (b0.reidx e2)).exists_rep X
 obtain ⟨e4,C,g0⟩:=(cell92 (((a0.reidx e1).reidx e2).reidx e3)).exists_rep c
 obtain ⟨e5,B,v0⟩:=(vec92 ((((a0.reidx e1).reidx e2).reidx e3).reidx e4) (((b0.reidx e2).reidx e3).reidx e4) g0).exists_rep x
 have a:=(((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5)
 have b:=((((b0.reidx e2).reidx e3).reidx e4).reidx e5)
 have n:=(((n0.reidx e3).reidx e4).reidx e5)
 have l:=((l0.reidx e4).reidx e5)
 have g:=(g0.reidx e5)
 have v:=v0
 let U:=fun i:Sample=>U (e4 (e5 i))
 let C:=fun i:Sample=>C (e5 i)
 intro t
 apply (has92 a b g l (hit92 a b b (time92 a b n) g v)).mpr
 filter_upwards [(has92 a b g l v).mp t] with i t
 exact (U i (C i)).smul_mem _ t
set_option maxHeartbeats 1250000 in
lemma time_natural (d:z.Pulse p) (r:z.Rod p I J) (x:z.vec c I):
  r.hit ((z.time d).hit x)=(z.time d).hit (r.hit x):=by
 refine rQ z p (b:=.first) ?_
 intro j R a0
 apply doneBase
 obtain ⟨e1,S,b0⟩:=(rep_std j Type).exists_rep I
 obtain ⟨e2,T,k0⟩:=(rep_std e1.stage Type).exists_rep J
 obtain ⟨e3,F,h0⟩:=(rod92 ((a0.reidx e1).reidx e2) (b0.reidx e2) k0).exists_rep r
 obtain ⟨e4,D,n0⟩:=(rep_arr (cell92 (((a0.reidx e1).reidx e2).reidx e3)) (rep_std _ ℕ)).exists_rep d
 obtain ⟨e5,C,g0⟩:=(cell92 ((((a0.reidx e1).reidx e2).reidx e3).reidx e4)).exists_rep c
 obtain ⟨e6,B,v0⟩:=(vec92 (((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5) ((((b0.reidx e2).reidx e3).reidx e4).reidx e5) g0).exists_rep x
 have a:=((((((a0.reidx e1).reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have b:=(((((b0.reidx e2).reidx e3).reidx e4).reidx e5).reidx e6)
 have k:=((((k0.reidx e3).reidx e4).reidx e5).reidx e6)
 have h:=(((h0.reidx e4).reidx e5).reidx e6)
 have n:=((n0.reidx e5).reidx e6)
 have g:=(g0.reidx e6)
 have v:=v0
 let F:=fun i:Sample=>F (e4 (e5 (e6 i)))
 let C:=fun i:Sample=>C (e6 i)
 apply (hit92 a b k h g (hit92 a b b (time92 a b n) g v)).eq_iff (hit92 a k k (time92 a k n) g (hit92 a b k h g v)) |>.mpr
 exact Filter.Eventually.of_forall fun i=>(F i (C i)).map_smul _ _
end Params
end
section
open NSA Growth NSA.Transfer NSA.Transfer.Prog
open NumberField WPrism
namespace Atlas
variable {k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}{I:Type}
variable (A:Atlas k₀ p n b)
def fee (X Y:A.Land I) (v:FinEmb k₀.K p):=
 ∑ i,(A.g.cell i).mu*len X Y ⟨v,i⟩
def crates (j:ℕ) (I:Type):A.Land I:=
 fun c=>lanes I (c.P.crate j c.D.d)
end Atlas
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
abbrev soil (p):=z.Land p z.L
abbrev yarn (c:z.Cell p):=z.vec c z.L
abbrev Flag (p):=IPred (z.chip p)
section
variable {I:NSA.Obj.{0}}
open DeskTheory
abbrev costs (p:HPrime):=(NSA.Arr (z.k.fin p) ((Hf ℝ)))
def tab (a:z.costs p):(Hf ℝ):=
 (zv (zu (zu (zu (zu (zu Prog.empty (fun ρ=>StationField) z.k) (fun ρ=>Nat.Primes) p) (fun ρ=>(FinEmb (StationField.K ρ.1.2) ρ.2)→ℝ) a) (fun ρ=>Type) z.L) (fun ρ=>ℕ) z.n) (fun ρ=>ℝ) (fun ρ=>(Finset.sum Finset.univ (fun d=>(DeskTheory.wt (StationField.K ρ.1.1.1.1.2))*(ρ.1.1.2 d)))/((((↑(Module.finrank Rat (StationField.K ρ.1.1.1.1.2)):ℝ)*(↑(Nat.card ρ.1.2):ℝ))*(↑ρ.2:ℝ))*(↑ρ.2:ℝ))) (fixed ℝ) (zc (fun _=>zx z.k _ (zs StationField) (fun _ h5=>zx z.L _ (zs Type) (fun _ h7=>zx z.n _ (zs ℕ) (fun _ h9=>zx p _ (zs Nat.Primes) (fun _ h11=>zd a _ (zt (zp (zp zm (zt (zp (zp zm h5) h11))) (zs ℝ))) (fun r12 _ h14=>zb (zf (zp (zp (zp (zp (zp zm (zi h5 r12)) (zi h11 r12)) h14) (zi h7 r12)) (zi h9 r12)) (zs ℝ))))))))))
def crates (j:(Hf ℕ)):z.Land p I:=
 (zv (zu (zu (Params.eQ z p) (fun ρ=>ℕ) j) (fun ρ=>Type) I) (fun ρ=>Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.2) (fun ρ=>Atlas.crates (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Params.parcel z p I) (Params.rQ z p (fun mQ=>zx j _ (zs ℕ) (fun _ h18=>zx I _ (zs Type) (fun _ h20=>zb (zf (zp (zp mQ h18) h20) (zt (zp mQ h20))))))))
open NSA.ShelfModel Filter Rod
section
variable {z} {j:Stage} {K:Sample→StationField} {N:Sample→ℕ} {P:Sample→Nat.Primes} {B:Sample→ℝ}
 {M:∀ i,(q:Nat.Primes)→Atlas (K i) q (N i) (B i)}
private lemma atlas92 (a:Rep j z.k K) (b:Rep j z.n N) (d:Rep j z.bar B):
  Rep j z.atlases (fun i=>(q:Nat.Primes)→Atlas (K i) q (N i) (B i)):=
 rep_readType _ _ _ _ (zp (Pin27.model₂ a b) d)
private lemma model92 (a:Rep j z.k K) (b:Rep j z.n N) (c:Rep j p P) (d:Rep j z.bar B) (e:Rep j z.maps M):
  Models j (eQ z p) (fun i=>⟨⟨⟨⟨⟨(),K i⟩,P i⟩,N i⟩,B i⟩,M i⟩):=
 zp (zp (zp (Pin27.model₂ a c) b) d) e
end
set_option maxHeartbeats 1000000 in
private lemma rows92 (p:HPrime):
  ∃ (j:Stage) (R:Sample→Row92),Models j (eQ z p) R∧
   Rep j z.k (fun i=>(R i).1.1.1.1.2)∧ Rep j p (fun i=>(R i).1.1.1.2)∧ Rep j z.n (fun i=>(R i).1.1.2)∧
   Rep j z.bar (fun i=>(R i).1.2)∧
   Rep j z.maps (fun i=>(R i).2):=by
 obtain ⟨j,K,P,a,c⟩:=pair_rep_hy z.k p
 obtain ⟨r,N,b⟩:=(rep_std j ℕ).exists_rep z.n
 obtain ⟨s,B,d⟩:=(rep_std r.stage ℝ).exists_rep z.bar
 have g:=(a.reidx r).reidx s
 have u:=b.reidx s
 obtain ⟨w,M,e⟩:=(atlas92 (z:=z) g u d).exists_rep z.maps
 have f:=((c.reidx r).reidx s).reidx w
 exact ⟨_,_,model92 (z:=z) (g.reidx w) (u.reidx w) f (d.reidx w) e,
  g.reidx w,f,u.reidx w,d.reidx w,e⟩
private lemma log92 {j:Stage} {P:Sample→Nat.Primes} (q:Rep j p P):Rep j p.log (fun i=>ell (P i)):=
 Lift.rep_map Real.log (NSA.phnat (α:=ℝ) (Lift.rep_map (fun a:Nat.Primes=>a.val) q))
private lemma cloud92 {j:Stage} {R:Sample→Row92} (m:Models j (eQ z p) R):
 Rep j (z.cloud p) (fun i=>(frame92 (R i)).measure):=rep_read _ _ _ _ _ _ _ m
section
variable {z} {j:Stage} {R:Sample→Row92}
private lemma dg92 (k:Rep j z.k (fun i=>(R i).1.1.1.1.2)):
  Rep j z.k.dg (fun i=>(Module.finrank ℚ (R i).1.1.1.1.2.K:ℝ)):=
 Lift.rep_map (fun a:StationField=>(Module.finrank ℚ a.K:ℝ)) k
private lemma threeMap92 {a:fixed ℕ} {b c:fixed ℝ} {A:Sample→ℕ} {B C:Sample→ℝ}
  (f:ℕ→ℝ→ℝ→ℕ) (u:Rep j a A) (v:Rep j b B) (w:Rep j c C):
  Rep j (Pin27.map₃ f a b c) (fun i=>f (A i) (B i) (C i)):=by
 unfold Pin27.map₃
 exact rep_read _ _ _ _ _ _ _ (zp (Pin27.model₂ u v) w)
private lemma master92 (q:Rep j p (fun i=>(R i).1.1.1.2)) (n:Rep j z.n (fun i=>(R i).1.1.2))
  (b:Rep j z.bar (fun i=>(R i).1.2)):
  Rep j (z.countMaster p) (fun i=>(frame92 (R i)).k):=by
 have wide:Rep j z.wideMaster (fun i=>(R i).1.2^2):=pnp 2 b
 exact threeMap92 (fun n l x=>⌈x*n/l⌉₊) n (log92 q) wide
end
section
variable {z} {j:Stage} {R:Sample→Row92} {c:z.Cell p} {C:∀i,(frame92 (R i)).Chip}
set_option maxHeartbeats 530000 in
private lemma lo92 (m:Models j (eQ z p) R) (a:Rep j c C):Rep j c.lo (fun i=>(C i).cell.a):=by
 unfold Cell.lo
 have q0:=rep_read _ (fun _=>ℝ) (fun ρ=>Band.a (Atlas.Chip.cell ρ.2)) (zu (Params.eQ z p) (fun ρ=>Atlas.Chip (ρ.2 ρ.1.1.1.2)) c) (fixed ℝ) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r16 _ h18=>zb (zf (zp (Models.reidx mQ r16) h18) (zs ℝ))))) (fun i=>⟨R i,C i⟩) (zp m a)
 exact q0
set_option maxHeartbeats 530000 in
private lemma freq92 (m:Models j (eQ z p) R) (a:Rep j c C):Rep j c.freq (fun i=>(C i).cell.b):=by
 unfold Cell.freq
 have q0:=rep_read _ (fun _=>ℝ) (fun ρ=>Band.b (Atlas.Chip.cell ρ.2)) (zu (Params.eQ z p) (fun ρ=>Atlas.Chip (ρ.2 ρ.1.1.1.2)) c) (fixed ℝ) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r16 _ h18=>zb (zf (zp (Models.reidx mQ r16) h18) (zs ℝ))))) (fun i=>⟨R i,C i⟩) (zp m a)
 exact q0
set_option maxHeartbeats 530000 in
private lemma tick92 (m:Models j (eQ z p) R) (a:Rep j c C):Rep j c.tick (fun i=>(C i).P.μ):=by
 unfold Cell.tick
 exact rep_read _ _ _ _ _ _ _ (zp m a)
end
lemma crates_master:z.crates (I:=I) (p:=p) (z.countMaster p)=z.sea:=by
 obtain ⟨j,R,m,k,q,n,b,_⟩:=z.rows92 p
 have e:=master92 (z:=z) (R:=R) q n b
 obtain ⟨r,S,a⟩:=(rep_std j Type).exists_rep I
 have t:Rep r.stage (z.crates (I:=I) (p:=p) (z.countMaster p))
   (fun i=>(frame92 (R (r i))).crates (frame92 (R (r i))).k (S i)):=
  rep_read _ _ _ _ _ _ _ (zp (zp (m.reidx r) (e.reidx r)) a)
 have u:Rep r.stage (z.sea:z.Land p I) (fun i=>(frame92 (R (r i))).sea (S i)):=
  rep_read _ _ _ _ _ _ _ (zp (m.reidx r) a)
 exact t.unique u
def req (X Y:z.Land p I):z.costs p:=
 (zv (zu (zu (zu (zu (zu (zu (zu (zu Prog.empty (fun ρ=>StationField) z.k) (fun ρ=>Nat.Primes) p) (fun ρ=>ℕ) z.n) (fun ρ=>ℝ) z.bar) (fun ρ=>Type) I) (fun ρ=>∀ p₀:Nat.Primes,Atlas ρ.1.1.1.1.2 p₀ ρ.1.1.2 ρ.1.2) z.maps) (fun ρ=>Atlas.Land (ρ.2 ρ.1.1.1.1.2) ρ.1.2) X) (fun ρ=>Atlas.Land (ρ.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2) Y) (fun ρ=>(FinEmb (StationField.K ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.1.1.1.2)→ℝ) (fun ρ=>Atlas.fee (ρ.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Params.costs z p) (zc (fun _=>zx z.k _ (zs StationField) (fun _ h8=>zx z.n _ (zs ℕ) (fun _ h10=>zx z.bar _ (zs ℝ) (fun _ h12=>zd z.maps _ (zt (zp (zp (zp zm h8) h10) h12)) (fun r13 _ h15=>zx p _ (zs Nat.Primes) (fun _ h17=>zx I _ (zs Type) (fun _ h19=>zd X _ (zt (zp (zp (zp (zp (zp (zp zm (zi h8 r13)) h17) (zi h10 r13)) (zi h12 r13)) h15) h19)) (fun r20 _ h22=>zd Y _ (zt (zp (zp (zp (zp (zp (zp zm (zi (zi h8 r13) r20)) (zi h17 r20)) (zi (zi h10 r13) r20)) (zi (zi h12 r13) r20)) (zi h15 r20)) (zi h19 r20))) (fun r23 _ h25=>zb (zf (zp (zp (zp (zp (zp (zp (zp (zp zm (zi (zi (zi h8 r13) r20) r23)) (zi (zi h17 r20) r23)) (zi (zi (zi h10 r13) r20) r23)) (zi (zi (zi h12 r13) r20) r23)) (zi (zi h19 r20) r23)) (zi (zi h15 r20) r23)) (zi h22 r23)) h25) (zt (zp (zp zm (zt (zp (zp zm (zi (zi (zi h8 r13) r20) r23)) (zi (zi h17 r20) r23)))) (zs ℝ)))))))))))))))
section
variable {z} {j:Stage} {R:Sample→Row92} {S:Sample→Type} {U V:∀i,(frame92 (R i)).Land (S i)}
 {X Y:z.Land p I} {L:Sample→Type} {A:Sample→ℝ}
private lemma req92 (k:Rep j z.k (fun i=>(R i).1.1.1.1.2)) (q:Rep j p (fun i=>(R i).1.1.1.2))
 (n:Rep j z.n (fun i=>(R i).1.1.2)) (b:Rep j z.bar (fun i=>(R i).1.2)) (d:Rep j z.maps (fun i=>(R i).2))
 (a:Rep j I S) (x:Rep j X U) (y:Rep j Y V):
 Rep j (z.req X Y) (fun i=>(frame92 (R i)).fee (U i) (V i)):=by
 unfold req zv
 exact rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp (zp (zp (Pin27.model₂ k q) n) b) a) d) x) y)
set_option maxHeartbeats 670000 in
private lemma val92 (k:Rep j z.k (fun i=>(R i).1.1.1.1.2)) (q:Rep j p (fun i=>(R i).1.1.1.2))
 (n:Rep j z.n (fun i=>(R i).1.1.2)) (l:Rep j z.L L)
 (f:Rep j (z.req X Y) (fun i=>(frame92 (R i)).fee (U i) (V i))):
 Rep j (z.tab (z.req X Y)) (fun i=>
  (∑ v,wt (R i).1.1.1.1.2.K* (frame92 (R i)).fee (U i) (V i) v)/
  ((Module.finrank ℚ (R i).1.1.1.1.2.K:ℝ)*(Nat.card (L i):ℝ)*(R i).1.1.2*(R i).1.1.2)):=by
 unfold tab zv
 have e:=rep_read _ (fun ρ=>ℝ) (fun ρ=>(Finset.sum Finset.univ (fun d=>(DeskTheory.wt (StationField.K ρ.1.1.1.1.2))*(ρ.1.1.2 d)))/((((↑(Module.finrank Rat (StationField.K ρ.1.1.1.1.2)):ℝ)*(↑(Nat.card ρ.1.2):ℝ))*(↑ρ.2:ℝ))*(↑ρ.2:ℝ))) (zu (zu (zu (zu (zu Prog.empty (fun ρ=>StationField) z.k) (fun ρ=>Nat.Primes) p) (fun ρ=>(FinEmb (StationField.K ρ.1.2) ρ.2)→ℝ) (z.req X Y)) (fun ρ=>Type) z.L) (fun ρ=>ℕ) z.n) (fixed ℝ) (zc (fun _=>zx z.k _ (zs StationField) (fun _ h5=>zx z.L _ (zs Type) (fun _ h7=>zx z.n _ (zs ℕ) (fun _ h9=>zx p _ (zs Nat.Primes) (fun _ h11=>zd (z.req X Y) _ (zt (zp (zp zm (zt (zp (zp zm h5) h11))) (zs ℝ))) (fun r12 _ h14=>zb (zf (zp (zp (zp (zp (zp zm (zi h5 r12)) (zi h11 r12)) h14) (zi h7 r12)) (zi h9 r12)) (zs ℝ))))))))) (fun i=>⟨⟨⟨⟨⟨(),(R i).1.1.1.1.2⟩,(R i).1.1.1.2⟩,(frame92 (R i)).fee (U i) (V i)⟩,L i⟩,(R i).1.1.2⟩) (zp (zp (zp (Pin27.model₂ k q) f) l) n)
 exact e
private lemma eval92 (m:Models j (eQ z p) R) (b:Rep j I S)
 (x:Rep j X U) (y:Rep j Y V) (u:Rep j z.area A):
 Rep j (z.vol X Y) (fun i=>(frame92 (R i)).measure.eval
  (fun c=>Atlas.len (U i) (V i) c/c.cell.b/A i)):=by
 refine rep_heval (cell92 m) (z.cloud92 m) (z.density X Y) _ ?_
 intro c r C d
 exact pd (pd (len92 (m.reidx r) (b.reidx r) (x.reidx r) (y.reidx r) d)
  (freq92 (m.reidx r) d)) (u.reidx r)
end
set_option maxHeartbeats 800000 in
lemma total_req (X Y:z.Land p I):z.tab (z.req X Y)=z.vol X Y:=by
 obtain ⟨j,R,m,k,q,n,b,d⟩:=z.rows92 p
 obtain ⟨r,S,a⟩:=(rep_std j Type).exists_rep I
 obtain ⟨s,U,x⟩:=(land92 (m.reidx r) a).exists_rep X
 obtain ⟨t,V,y⟩:=((land92 (m.reidx r) a).reidx s).exists_rep Y
 obtain ⟨u,L,l⟩:=(rep_std t.stage Type).exists_rep z.L
 let O i:=R (r (s (t (u i))))
 have k':=(((k.reidx r).reidx s).reidx t).reidx u
 have q':=(((q.reidx r).reidx s).reidx t).reidx u
 have n':=(((n.reidx r).reidx s).reidx t).reidx u
 have d':=(((d.reidx r).reidx s).reidx t).reidx u
 have b':=(((b.reidx r).reidx s).reidx t).reidx u
 have m':=(((m.reidx r).reidx s).reidx t).reidx u
 have a':=((a.reidx s).reidx t).reidx u
 have x':=(x.reidx t).reidx u
 have y':=y.reidx u
 have e:=req92 (R:=O) k' q' n' b' d' a' x' y'
 have w:=phnat (α:=ℝ) n'
 have area:=pm (pm (pm (dg92 (z:=z) (R:=O) k') (phnat (α:=ℝ) (rep_hcard l))) w) w
 apply ((val92 (R:=O) k' q' n' l e).eq_iff (eval92 m' a' x' y' area)).mpr
 refine Eventually.of_forall fun h=>?_
 let a₀:=frame92 (O h)
 rw [Atlas.measure_eval,Finset.sum_div]
 refine Finset.sum_congr rfl (fun v _=>?_)
 rw [Atlas.fee,mul_div_assoc,Finset.sum_div]
 congr 1
 refine Finset.sum_congr rfl (fun i _=>?_)
 rw [← mul_div_assoc,mul_comm (a₀.g.cell i).b,mul_assoc _ (a₀.g.cell i).b,
  mul_div_cancel₀ _ (a₀.g.cell i).pos'.ne']
end
variable {z}{K L M N:z.soil p}
variable {c:z.Cell p}
variable {r s t:z.Pen p}
instance:One (z.Pen p):=⟨.id⟩
instance:Mul (z.Pen p):=⟨Rod.comp⟩
namespace Rod
lemma ext (h:∀ (c:z.Cell p) (x:z.yarn c),r.hit x=s.hit x):r=s:=by
 obtain ⟨j,R,a,_,_,_,_,_⟩:=z.rows92 p
 obtain ⟨e,S,b⟩:=(rep_std j Type).exists_rep z.L
 obtain ⟨t,F,g⟩:=(rod92 (a.reidx e) b b).exists_rep r
 obtain ⟨w,H,l⟩:=((rod92 (a.reidx e) b b).reidx t).exists_rep s
 have m:=((a.reidx e).reidx t).reidx w
 have k:=(b.reidx t).reidx w
 have f:=g.reidx w
 have d:Tr w.stage (∀(c:z.Cell p)(x:z.yarn c),r.hit x=s.hit x)
    (fun i=>∀ c,∀ x,F (w i) c x=H i c x):=by
  refine tr_all _ _ _ _ (cell92 m) ?_
  intro c u C q
  refine tr_all _ _ _ _ (vec92 (m.reidx u) (k.reidx u) q) ?_
  intro x v X y
  have o:=(k.reidx u).reidx v
  have n:=(m.reidx u).reidx v
  exact (hit92 n o o ((f.reidx u).reidx v) (q.reidx v) y).eq_iff
   (hit92 n o o ((l.reidx u).reidx v) (q.reidx v) y)
 apply (f.eq_iff l).mpr
 filter_upwards [d.mp h] with i a
 funext c
 exact LinearMap.ext (a c)
@[simp] lemma one_hit (x:z.yarn c):(1:z.Pen p).hit x=x:=id_hit ..
@[simp] lemma mul_hit (r s:z.Pen p) (x:z.yarn c):(r*s).hit x=r.hit (s.hit x):=comp_hit ..
instance:Monoid (z.Pen p) where
 one_mul _:=ext (by simp)
 mul_one _:=ext (by simp)
 mul_assoc _ _ _:=ext (by simp)
lemma sends_one:(1:z.Pen p).Sends K L↔K≤L:=by simp [Sends,Land.le_iff]
lemma Sends.mul (h:r.Sends L M) (k:s.Sends K L):(r*s).Sends K M:=by
 intro _ _ m;rw [mul_hit];exact h (k m)
lemma Sends.add (h:r.Sends K L) (k:s.Sends K L):(r+s).Sends K L:=by
 intro _ _ m;rw [add_hit];exact (h m).add (k m)
lemma Sends.sub (h:r.Sends K L) (k:s.Sends K L):(r-s).Sends K L:=by
 intro _ _ m;rw [sub_hit];exact (h m).sub (k m)
lemma Sends.sup (h:r.Sends K M) (k:r.Sends L M):r.Sends (K⊔ L) M:=
 r.pull_iff.mp (sup_le h.pull k.pull)
lemma Sends.inf (h:r.Sends K L) (k:r.Sends K M):r.Sends K (L⊓ M):=
 r.send_iff.mp (le_inf h.send k.send)
variable (r s)
lemma mul_pull (L):(r*s).pull L=s.pull (r.pull L):=by
 apply le_antisymm<;> simp [Land.le_iff]
lemma mul_send (L):(r*s).send L=r.send (s.send L):=by
 apply eq_of_forall_ge_iff;intro M
 rw [adjoint,adjoint,adjoint,mul_pull]
lemma one_send (L):(1:z.Pen p).send L=L:=
 eq_of_forall_ge_iff (fun _=>(send_iff _).trans sends_one)
lemma one_pull (L):(1:z.Pen p).pull L=L:=
 eq_of_forall_le_iff (fun _=>(pull_iff _).trans sends_one)
end Rod
end Params
end
section
open NSA Growth NSA.Transfer NSA.Transfer.Prog
open NumberField WPrism
open NSA.ShelfModel Filter
section
variable {k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
set_option synthInstance.maxSize 2048 in
instance:Finite A.Chip:=Finite.of_surjective
 (fun c:FinEmb k₀.K p× A.g.Tile=>Chip.mk c.1 c.2)
 (fun c=>⟨⟨c.v,c.i⟩,rfl⟩)
instance:Nonempty A.Chip:=
 ⟨⟨Classical.ofNonempty,⟨0,A.g.pos⟩⟩⟩
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
open Rod
lemma exists_cell (p):∃ _:z.Cell p,True:=by
 obtain ⟨j,R,m,_⟩:=z.rows92 p
 have b:Nonempty (z.Cell p):=(tr_nonempty _ _ (cell92 m)).mpr (Eventually.of_forall fun _=>inferInstance)
 exact ⟨b.some,trivial⟩
variable {d:z.Pulse p}{t:z.G.R}
def Plays (d:z.Pulse p) (t:z.G.R):=
 z.Beats d t.val
lemma plays_of_beats {h:(Hf ℝ)} (k:z.Beats d h) (m:z.G.Mod h):
 z.Plays d (z.G.res h):=fun c=>AlmostEq.trans (k c) (Scale.res_approx m)
variable {z}
section
variable {j:Stage} {R:Sample→Row92} {C:∀i,(frame92 (R i)).Chip} {c:z.Cell p}
 {D:∀i,(frame92 (R i)).Chip→ℕ}
private lemma ht92 (a:Models j (eQ z p) R) (n:Rep j z.n (fun i=>(R i).1.1.2))
 (v:Rep j d D) (q:Rep j c C):
 Rep j (c.height (d c)) (fun i=>(D i (C i):ℝ)*(C i).P.μ/(C i).cell.b/(R i).1.1.2):=
 pd (pd (pm (phnat (α:=ℝ) (rep_ieval (cell92 a) (rep_std _ ℕ) v q))
  (tick92 a q)) (freq92 a q)) (phnat (α:=ℝ) n)
end
lemma Plays.low (h:z.Plays d t):
  ∃ a,0≤a∧z.G.Mod a∧z.G.res a=t∧
   ∀ c:z.Cell p,a*z.n*c.freq≤d c*c.tick:=by
 obtain ⟨w,l⟩: ∃ w:z.Cell p,∀ c,w.height (d w)≤Cell.height c (d c):=by
  obtain ⟨j,R,m,_,_,n,_⟩:=z.rows92 p
  obtain ⟨r,D,v⟩:=(rep_arr (cell92 m) (rep_std _ ℕ)).exists_rep d
  let w (i:Sample) (c:(frame92 (R (r i))).Chip):=(D i c:ℝ)*c.P.μ/c.cell.b/(R (r i)).1.1.2
  have a:=m.reidx r
  have e:=n.reidx r
  have u:Tr r.stage (∃ w:z.Cell p,∀ c:z.Cell p,w.height (d w)≤c.height (d c))
    (fun i=>∃ a,∀ c,w i a≤w i c):=by
   refine tr_ex _ _ _ _ (cell92 a) ?_
   intro b o C l
   refine tr_all _ _ _ _ ((cell92 a).reidx o) ?_
   intro k t T h
   have i:=(a.reidx o).reidx t
   have g:=(e.reidx o).reidx t
   have j:=(v.reidx o).reidx t
   have x:=ht92 i g j (l.reidx t)
   have y:=ht92 i g j h
   exact ple x y
  exact u.mpr (Eventually.of_forall fun i=>Finite.exists_min (w i))
 refine ⟨_,w.height_nonneg (d w),B35.approx (h w) t.mod,Scale.res_eq (h w),fun c=>?_⟩
 rw [← le_div_iff₀ (zero_lt_one.trans_le (c.frequencies.1.trans c.frequencies.2.1)),← le_div_iff₀ z.on_n.1]
 exact l c
lemma Plays.high (h:z.Plays d t):
   ∃ a,0≤a∧z.G.Mod a∧z.G.res a=t∧
    ∀ c:z.Cell p,d c*c.tick≤a*z.n*c.lo:=by
 obtain ⟨w,l⟩: ∃ w:z.Cell p,∀ c,Cell.height c (d c)≤w.height (d w):=by
   obtain ⟨j,R,m,_,_,n,_⟩:=z.rows92 p
   obtain ⟨r,D,v⟩:=(rep_arr (cell92 m) (rep_std _ ℕ)).exists_rep d
   let w (i:Sample) (c:(frame92 (R (r i))).Chip):=(D i c:ℝ)*c.P.μ/c.cell.b/(R (r i)).1.1.2
   have a:=m.reidx r
   have e:=n.reidx r
   have u:Tr r.stage (∃ w:z.Cell p,∀ c:z.Cell p,c.height (d c)≤w.height (d w))
     (fun i=>∃ a,∀ c,w i c≤w i a):=by
    refine tr_ex _ _ _ _ (cell92 a) ?_
    intro b o C l
    refine tr_all _ _ _ _ ((cell92 a).reidx o) ?_
    intro k t T h
    have i:=(a.reidx o).reidx t
    have g:=(e.reidx o).reidx t
    have j:=(v.reidx o).reidx t
    have x:=ht92 i g j (l.reidx t)
    have y:=ht92 i g j h
    exact ple y x
   exact u.mpr (Eventually.of_forall fun i=>Finite.exists_max (w i))
 have l0:=z.dust_fine p
 have e:=l0.2.1.trans l0.2.2
 have q:z.G.Tiny (z.dust p):=Grow.trans_much
   (Grow.of_abs_le ((abs_of_pos l0.1).le.trans (e.trans (le_abs_self _))))
   ((B35.nLarge z.bounds.1 z.bounds.2 (trop_hnatCast _)).mono z.sharp_ge)
 have m:=B35.approx (h w) t.mod
 refine ⟨_,mul_nonneg (w.height_nonneg (d w)) (add_pos one_pos l0.1).le,m.mul (z.G.mod_one.add q.mod),?_,fun c=>?_⟩
 · have j:=q.mul_mod m
   rw [mul_add,mul_one,mul_comm _ (z.dust p),Scale.res_add m j.mod,Scale.res_eq (h w)]
   have u:z.G.res (z.dust p*w.height (d w))=0:=by
    apply Scale.res_eq
    rw [Scale.R.val_zero]
    change z.G.Tiny (_-0)
    rw [sub_zero]
    exact j
   rw [u,add_zero]
 rw [mul_right_comm _ (1+_) _,mul_assoc _ (1+_) _,← c.frequencies.2.2,
   ← div_le_iff₀ (zero_lt_one.trans_le (c.frequencies.1.trans c.frequencies.2.1)),← div_le_iff₀ z.on_n.1]
 exact l c
end Params
section
variable {k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A}{I:Type}
open Classical in
def prune (f:A.Chip→Prop):A.Rod I I:=
 fun c=>if f c then .id else 0
lemma prune_on {f:A.Chip→Prop}{c:A.Chip} (h:f c) (x:c.Vec I):
 Rod.hit (prune f) x=x:=by simp [Rod.hit,prune,h]
lemma prune_off {f:A.Chip→Prop}{c:A.Chip} (h:¬ f c) (x:c.Vec I):
 Rod.hit (prune f) x=0:=by simp [Rod.hit,prune,h]
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
open Rod
def prune (f:z.Flag p):z.Pen p:=(zv (zu (zu (Params.eQ z p) (fun ρ=>Type) z.L) (fun ρ=>(Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2))→Prop) f) (fun ρ=>Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ=>Atlas.prune ρ.2) (Params.rods z p (z.L) (z.L)) (Params.rQ z p (fun mQ=>zd f _ (zt (zp (zp zm (zt mQ)) (zs Prop))) (fun r16 _ h18=>zx z.L _ (zs Type) (fun _ h20=>zb (zf (zp (zp (zj mQ r16) h20) h18) (zt (zp (zp (zj mQ r16) h20) h20))))))))
variable {c:z.Cell p}{f:z.Flag p}
lemma prune_on (h:c∈ f) (x:z.yarn c):(z.prune f).hit x=x:=by
 obtain ⟨j,R,m,_⟩:=z.rows92 p
 obtain ⟨r,L,a⟩:=(rep_std j Type).exists_rep z.L
 obtain ⟨q,F,b⟩:=(rep_arr ((cell92 m).reidx r) (rep_std _ Prop)).exists_rep f
 have e:=(m.reidx r).reidx q
 have k:=a.reidx q
 have v:Rep q.stage (z.prune f) (fun i=>Atlas.prune (I:=L (q i)) (F i)):=
  rep_read _ _ _ _ _ _ _ (zp (zp e k) b)
 obtain ⟨s,C,o⟩:=(cell92 e).exists_rep c
 have l:=e.reidx s
 have w:=k.reidx s
 have t:Tr s.stage (c∈f) (fun i=>F (s i) (C i)):=rep_truth (rep_ieval (cell92 l) (rep_std _ Prop) (b.reidx s) o)
 obtain ⟨u,X,y⟩:=(vec92 l w o).exists_rep x
 have t':Tr u.stage (c∈f) (fun i=>F (s (u i)) (C (u i))):=
  rep_truth (rep_ieval (cell92 (l.reidx u)) (rep_std _ Prop) ((b.reidx s).reidx u) (o.reidx u))
 have g:=hit92 (l.reidx u) (w.reidx u) (w.reidx u) ((v.reidx s).reidx u) (o.reidx u) y
 apply (g.eq_iff y).mpr
 filter_upwards [t'.mp h] with i a
 exact Atlas.prune_on a (X i)
lemma prune_off (h:¬ c∈ f) (x:z.yarn c):(z.prune f).hit x=0:=by
 obtain ⟨j,R,m,_⟩:=z.rows92 p
 obtain ⟨r,L,a⟩:=(rep_std j Type).exists_rep z.L
 obtain ⟨q,F,b⟩:=(rep_arr ((cell92 m).reidx r) (rep_std _ Prop)).exists_rep f
 have e:=(m.reidx r).reidx q
 have k:=a.reidx q
 have v:Rep q.stage (z.prune f) (fun i=>Atlas.prune (I:=L (q i)) (F i)):=
  rep_read _ _ _ _ _ _ _ (zp (zp e k) b)
 obtain ⟨s,C,o⟩:=(cell92 e).exists_rep c
 have l:=e.reidx s
 have w:=k.reidx s
 have t:Tr s.stage (c∈f) (fun i=>F (s i) (C i)):=rep_truth (rep_ieval (cell92 l) (rep_std _ Prop) (b.reidx s) o)
 obtain ⟨u,X,y⟩:=(vec92 l w o).exists_rep x
 have t':Tr u.stage (c∈f) (fun i=>F (s (u i)) (C (u i))):=
  rep_truth (rep_ieval (cell92 (l.reidx u)) (rep_std _ Prop) ((b.reidx s).reidx u) (o.reidx u))
 have g:=hit92 (l.reidx u) (w.reidx u) (w.reidx u) ((v.reidx s).reidx u) (o.reidx u) y
 apply (g.eq_iff (nul92 (l.reidx u) (w.reidx u) (o.reidx u))).mpr
 filter_upwards [(tr_not _ _ t').mp h] with i a
 exact Atlas.prune_off a (X i)
lemma prune_sends (f:z.Flag p) (L:z.soil p):(z.prune f).Sends L L:=by
 intro c _ m
 by_cases h:c∈ f
 · rwa [prune_on _ h]
 · rw [prune_off _ h];simp
def placeFlag (f:IPred (z.k.fin p)):z.Flag p:=(zv (zu (Params.eQ z p) (fun ρ=>(FinEmb (StationField.K ρ.1.1.1.1.2) ρ.1.1.1.2)→Prop) f) (fun ρ=>(Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2))→Prop) (fun ρ=>fun c=>ρ.2 (Atlas.Chip.v c)) (Params.Flag z p) (zc (fun _=>zx z.k _ (zs StationField) (fun _ h6=>zx p _ (zs Nat.Primes) (fun _ h8=>zx z.n _ (zs ℕ) (fun _ h10=>zx z.bar _ (zs ℝ) (fun _ h12=>zd z.maps _ (zt (zp (zp (zp zm h6) h10) h12)) (fun r13 _ h15=>zd f _ (zt (zp (zp zm (zt (zp (zp zm (zi h6 r13)) (zi h8 r13)))) (zs Prop))) (fun r16 _ h18=>zb (zf (zp (zp (zp (zp (zp (zp zm (zi (zi h6 r13) r16)) (zi (zi h8 r13) r16)) (zi (zi h10 r13) r16)) (zi (zi h12 r13) r16)) (zi h15 r16)) h18) (zt (zp (zp zm (zt (zp (zp (zp (zp (zp zm (zi (zi h6 r13) r16)) (zi (zi h8 r13) r16)) (zi (zi h10 r13) r16)) (zi (zi h12 r13) r16)) (zi h15 r16)))) (zs Prop)))))))))))))
end Params
namespace Atlas
variable {k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
variable {A:Atlas k₀ p n b}{I:Type}{c:A.Chip}
def zip (x y:c.Vec I):c.Vec (I⊕ I):=Sum.elim x y
end Atlas
namespace Params
variable (z:Params)
def Strip (x:(Hf ℝ)):=0≤x∧x≤z.bar
theorem Width.strip {z:Params}{x} (h:z.Width x):z.Strip x:=⟨h.1,(B35.far h.2 z.gaps_d.2 z.gaps.2.2.1).le⟩
def twin:=zT (zu Transfer.Prog.empty (fun ρ=>Type) (z.toSettings.12)) (fun ρ=>(ρ.2)⊕ (ρ.2))
private lemma twin92 {j:Stage} {L:Sample→Type} (e:Rep j z.L L):
 Rep j z.twin (fun i=>L i⊕ L i):=rep_readType _ _ _ _ (zp zm e)
set_option synthInstance.maxSize 2048 in
instance:HFinite z.twin:=by
 obtain ⟨j,L,l⟩:=exists_rep_hy z.L
 constructor
 apply (rep_finite (z.twin92 l)).mpr
 filter_upwards [(rep_finite l).mp z.finite.out] with i a
 letI:=a
 infer_instance
lemma multiple_twin:z.multiple z.twin=2:=by
 unfold multiple
 rw [div_eq_iff (zero_lt_one.trans_le z.lge).ne']
 obtain ⟨j,L,l⟩:=exists_rep_hy z.L
 have two:Rep j (2:Hf ℝ) (fun _=>(2:ℝ)):=rep_std j (2:ℝ)
 apply ((phnat (α:=ℝ) (rep_hcard (z.twin92 l))).eq_iff (pm two (phnat (α:=ℝ) (rep_hcard l)))).mpr
 filter_upwards [(rep_finite l).mp z.finite.out] with i a
 letI:=a
 rw [Nat.card_sum]
 push_cast
 ring
lemma modL:z.G.Mod (z.multiple z.L):=by rw [multiple_L];exact z.G.mod_one
lemma modTwin:z.G.Mod (z.multiple z.twin):=by rw [multiple_twin];exact B35.twoMod _
variable [PrismAPI] {p:HPrime}{c:z.Cell p}
abbrev ground (p):=z.Land p z.twin
abbrev bigYarn (c:z.Cell p):=z.vec c z.twin
def zip (u v:z.yarn c):z.bigYarn c:=(zv (zu (zu (zu (zu (Params.eQ z p) (fun ρ=>Type) z.L) (fun ρ=>Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) c) (fun ρ=>Atlas.Chip.Vec ρ.2 ρ.1.2) u) (fun ρ=>Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) v) (fun ρ=>Atlas.Chip.Vec ρ.1.1.2 (ρ.1.1.1.2⊕ ρ.1.1.1.2)) (fun ρ=>Atlas.zip ρ.1.2 ρ.2) (Params.bigYarn z c) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r18 _ h20=>zx z.L _ (zs Type) (fun _ h22=>zd u _ (zt (zp (zp (zj mQ r18) h20) h22)) (fun r23 _ h25=>zd v _ (zt (zp (zp (zj (zj mQ r18) r23) (zi h20 r23)) (zi h22 r23))) (fun r26 _ h28=>zb (zf (zp (zp (zp (zp (zj (zj (zj mQ r18) r23) r26) (zi (zi h22 r23) r26)) (zi (zi h20 r23) r26)) (zi h25 r26)) h28) (zt (zp (zp (zj (zj (zj mQ r18) r23) r26) (zi (zi h20 r23) r26)) (zt (zp zm (zi (zi h22 r23) r26)))))))))))))
end Params
end
section
open NSA Growth NSA.Transfer NSA.Transfer.Prog
open NumberField WPrism
section
variable {k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
def Fog (x y:ℝ) (c:A.Chip):Prop:=
 ∃ j,x< rho p j*(A.g.cell c.i).a∧rho p j*(A.g.cell c.i).b< y
variable {A}{x y r s:ℝ}{c:A.Chip}
lemma Fog.mono (h:A.Fog x y c) (l:r≤x) (u:y≤ s):A.Fog r s c:=
 let ⟨j,a,b⟩:=h
 ⟨j,l.trans_lt a,b.trans_le u⟩
lemma Fog.lt (h:A.Fog x y c):x< y:=
 let ⟨_,a,b⟩:=h
 a.trans ((mul_lt_mul_of_pos_left (A.g.cell _).lt (rho_pos ..)).trans b)
lemma Fog.shift (h:A.Fog x y c) (k:ℤ):
  A.Fog (x*rho p k) (y*rho p k) c:=by
 obtain ⟨j,a,b⟩:=h
 refine ⟨k+j,?_⟩
 rw [rho_add,mul_assoc,mul_assoc,mul_comm x,mul_comm y]
 exact ⟨mul_lt_mul_of_pos_left a (rho_pos ..),mul_lt_mul_of_pos_left b (rho_pos ..)⟩
lemma layer_at (I:Band) (j:ℤ):
  A.g.At I c.i j↔
  I.a< rho p j*(A.g.cell c.i).a∧rho p j*(A.g.cell c.i).b< I.b:=by
 rw [Mesh.At,Band.Inside,Mesh.layer,Band.a_scale _ (rho_pos ..),Band.b_scale _ (rho_pos ..)]
lemma fog_band (I:Band):A.Fog I.a I.b c↔c.i∈ A.g.active I:=by
 simp only [Mesh.mem_active,layer_at,Fog]
lemma fog_prefix {I:Band} (sm:Slim p I) (h:c.i∈ A.g.active I):
   A.Fog I.a y c↔rho p (A.g.lap I c.i)*(A.g.cell c.i).b< y:=by
 refine ⟨?_,fun u=>⟨_,(Mesh.lap_at h).left,u⟩⟩
 rcases le_total I.b y with l|l
 · exact fun _=>(Mesh.lap_at h).right.trans_le l
 rintro ⟨j,a,b⟩
 rwa [((layer_at I _).mpr ⟨a,b.trans_le l⟩).lap sm]
lemma fog_sep {I:Band} (sm:Slim p I) (h:A.Fog x I.b c) (l:I.a≤x):
  ¬ A.Fog I.a x c:=by
 obtain ⟨j,a,b⟩:=h
 have k:=(layer_at I _).mpr ⟨l.trans_lt a,b⟩
 rw [fog_prefix sm k.active,k.lap sm]
 exact not_lt.mpr (a.trans (mul_lt_mul_of_pos_left (A.g.cell _).lt (rho_pos ..))).le
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def fog (x y:(Hf ℝ)):z.Flag p:=(zv (zu (zu (Params.eQ z p) (fun ρ=>ℝ) x) (fun ρ=>ℝ) y) (fun ρ=>(Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2))→Prop) (fun ρ=>Atlas.Fog (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Params.Flag z p) (Params.rQ z p (fun mQ=>zx x _ (zs ℝ) (fun _ h18=>zx y _ (zs ℝ) (fun _ h20=>zb (zf (zp (zp mQ h18) h20) (zt (zp (zp zm (zt mQ)) (zs Prop)))))))))
variable {c:z.Cell p}{x y r s:(Hf ℝ)}
open NSA.ShelfModel Filter Rod
section
variable {z} {j:Stage} {R:Sample→Row92} {Q:Sample→Nat.Primes} {X Y:Sample→ℝ} {C:∀i,(frame92 (R i)).Chip}
private lemma num92 (q:Rep j p Q):Rep j p.num (fun i=>(Q i).val:Sample→ℝ):=
 Lift.rep_map (fun n:ℕ=>(n:ℝ)) (Lift.rep_map (fun p:Nat.Primes=>p.val) q)
private lemma fog92 (m:Models j (eQ z p) R) (a:Rep j x X) (b:Rep j y Y):
 Rep j (z.fog (p:=p) x y) (fun i=>(frame92 (R i)).Fog (X i) (Y i)):=rep_read _ _ _ _ _ _ _ (zp (zp m a) b)
private lemma fogTr92 (m:Models j (eQ z p) R) (a:Rep j x X) (b:Rep j y Y) (d:Rep j c C):
 Tr j (c∈ z.fog x y) (fun i=>(frame92 (R i)).Fog (X i) (Y i) (C i)):=
 rep_truth (rep_ieval (cell92 m) (rep_std _ Prop) (fog92 m a b) d)
end
lemma fog_lt:c∈ z.fog x y→x< y:=by
 intro h
 obtain ⟨j,R,m,_,q92,n92,b92,d92⟩:=z.rows92 p
 obtain ⟨v1,X,h0⟩:=(rep_std j ℝ).exists_rep x
 obtain ⟨v2,Y,h1⟩:=(rep_std v1.stage ℝ).exists_rep y
 obtain ⟨v3,C,h2⟩:=(cell92 ((m.reidx v1).reidx v2)).exists_rep c
 have m:=(((m.reidx v1).reidx v2).reidx v3)
 have hx:=((h0.reidx v2).reidx v3)
 have hy:=(h1.reidx v3)
 have hc:=h2
 apply (plt hx hy).mpr
 filter_upwards [(fogTr92 m hx hy hc).mp h] with i g
 exact g.lt
lemma fog_mono (l:r≤x) (u:y≤ s):c∈ z.fog x y→c∈ z.fog r s:=by
 intro h
 obtain ⟨j,R,m,_,q92,n92,b92,d92⟩:=z.rows92 p
 obtain ⟨v1,X,h0⟩:=(rep_std j ℝ).exists_rep x
 obtain ⟨v2,Y,h1⟩:=(rep_std v1.stage ℝ).exists_rep y
 obtain ⟨v3,R,h2⟩:=(rep_std v2.stage ℝ).exists_rep r
 obtain ⟨v4,S,h3⟩:=(rep_std v3.stage ℝ).exists_rep s
 obtain ⟨v5,C,h4⟩:=(cell92 ((((m.reidx v1).reidx v2).reidx v3).reidx v4)).exists_rep c
 have m:=(((((m.reidx v1).reidx v2).reidx v3).reidx v4).reidx v5)
 have hx:=((((h0.reidx v2).reidx v3).reidx v4).reidx v5)
 have hy:=(((h1.reidx v3).reidx v4).reidx v5)
 have hr:=((h2.reidx v4).reidx v5)
 have hs:=(h3.reidx v5)
 have hc:=h4
 apply (fogTr92 m hr hs hc).mpr
 filter_upwards [(fogTr92 m hx hy hc).mp h,(ple hr hx).mp l,(ple hy hs).mp u] with i g a b
 exact g.mono a b
lemma fog_shift (x y) (k:(Hf ℤ)):
  z.fog (x*p.num^ k) (y*p.num^ k)=z.fog (p:=p) x y:=by
 obtain ⟨j,R,m,_,q92,n92,b92,d92⟩:=z.rows92 p
 obtain ⟨v1,X,h0⟩:=(rep_std j ℝ).exists_rep x
 obtain ⟨v2,Y,h1⟩:=(rep_std v1.stage ℝ).exists_rep y
 obtain ⟨v3,K,h2⟩:=(rep_std v2.stage ℤ).exists_rep k
 have m:=(((m.reidx v1).reidx v2).reidx v3)
 have q92:=(((q92.reidx v1).reidx v2).reidx v3)
 have hx:=((h0.reidx v2).reidx v3)
 have hy:=(h1.reidx v3)
 have hk:=h2
 let X:=fun i:Sample=>X (v2 (v3 i))
 let Y:=fun i:Sample=>Y (v3 i)
 let R:=fun i:Sample=>R (v1 (v2 (v3 i)))
 have v:=Lift.rep_map₂ (fun (a:ℝ) (k:ℤ)=>a^k) (num92 q92) hk
 apply ((fog92 m (pm hx v) (pm hy v)).eq_iff (fog92 m hx hy)).mpr
 refine Eventually.of_forall fun i=>?_
 let p:Nat.Primes:=(R i).1.1.1.2
 let k:=K i
 let x:=X i
 let y:=Y i
 let a₀:=frame92 (R i)
 funext c;apply propext
 refine ⟨fun h=>?_,fun h=>h.shift k⟩
 change a₀.Fog (x*rho p k) (y*rho p k) c at h
 have e:rho p k*rho p (-k)=1:=by rw [← rho_add,add_neg_cancel,rho,zpow_zero]
 have t:a₀.Fog (x*rho p k*rho p (-k)) (y*rho p k*rho p (-k)) c:=h.shift (-k)
 simpa only [mul_assoc,e,mul_one] using t
lemma fog_sep (hx:0< x) (l:x≤y) (u:r≤x*p.num):
   c∈ z.fog y r→c∉ z.fog x y:=by
 intro h a
 have pos:=hx
 obtain ⟨j,R,m,_,q92,n92,b92,d92⟩:=z.rows92 p
 obtain ⟨v1,X,h0⟩:=(rep_std j ℝ).exists_rep x
 obtain ⟨v2,Y,h1⟩:=(rep_std v1.stage ℝ).exists_rep y
 obtain ⟨v3,R,h2⟩:=(rep_std v2.stage ℝ).exists_rep r
 obtain ⟨v4,C,h3⟩:=(cell92 (((m.reidx v1).reidx v2).reidx v3)).exists_rep c
 have m:=((((m.reidx v1).reidx v2).reidx v3).reidx v4)
 have q92:=((((q92.reidx v1).reidx v2).reidx v3).reidx v4)
 have hx:=(((h0.reidx v2).reidx v3).reidx v4)
 have hy:=((h1.reidx v3).reidx v4)
 have hr:=(h2.reidx v4)
 have hc:=h3
 obtain ⟨i,t,v,b,g,w⟩:=(((plt (pz _) hx).mp pos).and (((ple hx hy).mp l).and
  (((ple hr (pm hx (num92 q92))).mp u).and
  (((fogTr92 m hy hr hc).mp h).and ((fogTr92 m hx hy hc).mp a))))).exists
 exact Atlas.fog_sep (I:=⟨_,_,t,v.trans_lt g.lt⟩) (b.trans (mul_comm ..).le) g v w
end Params
end
section
open NSA Growth NSA.Transfer NSA.Transfer.Prog
open NumberField WPrism
section
variable {k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
abbrev Wind:=∀ c:A.Chip,c.P.Fˣ
variable {A}{I:Type}
namespace Wind
def mul (a b:A.Wind):A.Wind:=a*b
def one:A.Wind:=1
def inv (a:A.Wind):A.Wind:=a⁻¹
def pen (a:A.Wind):A.Rod I I:=
 fun c=>(a c:c.P.F)• LinearMap.id
lemma comm (a:A.Wind) (r:A.Rod I I):Rod.comp (pen a) r=Rod.comp r (pen a):=by
 funext c;apply LinearMap.ext;intro x
 exact ((IsLocalization.linearMap_compatibleSMul (.powers c.P.pivot) _ _ _).map_smul
  (r c) (a c:c.P.F) x).symm
end Wind
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def winds (p:HPrime):=zT (Params.eQ z p) (fun ρ=>Atlas.Wind ((ρ.2) ((((ρ.1).1).1).2)))
abbrev Wind (p):=(z.winds p).El
variable {z}
namespace Wind
set_option synthInstance.maxSize 2048 in
instance:One (z.Wind p):=⟨(zv (Params.eQ z p) (fun ρ=>Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ=>Atlas.Wind.one) (Params.winds z p) (Params.rQ z p (fun mQ=>zb (zf mQ (zt mQ)))))⟩
set_option synthInstance.maxSize 2048 in
instance:Mul (z.Wind p):=⟨fun a b=>(zv (zu (zu (Params.eQ z p) (fun ρ=>Atlas.Wind (ρ.2 ρ.1.1.1.2)) a) (fun ρ=>Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) b) (fun ρ=>Atlas.Wind (ρ.1.1.2 ρ.1.1.1.1.1.2)) (fun ρ=>Atlas.Wind.mul ρ.1.2 ρ.2) (Params.winds z p) (Params.rQ z p (fun mQ=>zd a _ (zt mQ) (fun r17 _ h19=>zd b _ (zt (zj mQ r17)) (fun r20 _ h22=>zb (zf (zp (zp (zj (zj mQ r17) r20) (zi h19 r20)) h22) (zt (zj (zj mQ r17) r20))))))))⟩
set_option synthInstance.maxSize 2048 in
instance:Inv (z.Wind p):=⟨fun a=>(zv (zu (Params.eQ z p) (fun ρ=>Atlas.Wind (ρ.2 ρ.1.1.1.2)) a) (fun ρ=>Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ=>Atlas.Wind.inv ρ.2) (Params.winds z p) (Params.rQ z p (fun mQ=>zd a _ (zt mQ) (fun r16 _ h18=>zb (zf (zp (zj mQ r16) h18) (zt (zj mQ r16)))))))⟩
open NSA.ShelfModel Filter Rod
section
variable {j:Stage} {R:Sample→Row92} {a b:z.Wind p} {A B:∀i,(frame92 (R i)).Wind}
private lemma wind92 (m:Models j (eQ z p) R):Rep j (z.winds p) (fun i=>(frame92 (R i)).Wind):=
 rep_readType _ _ _ _ m
private lemma unit92 (m:Models j (eQ z p) R):Rep j (1:z.Wind p) (fun i=>(1:(frame92 (R i)).Wind)):=
 rep_read _ _ _ _ _ _ _ m
private lemma times92 (m:Models j (eQ z p) R) (x:Rep j a A) (y:Rep j b B):
 Rep j (a*b) (fun i=>A i*B i):=rep_read _ _ _ _ _ _ _ (zp (zp m x) y)
private lemma inv92 (m:Models j (eQ z p) R) (x:Rep j a A):
 Rep j a⁻¹ (fun i=>(A i)⁻¹):=rep_read _ _ _ _ _ _ _ (zp m x)
end
instance:CommGroup (z.Wind p) where
 mul_one a:=by
  obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
  obtain ⟨v1,A,h0⟩:=(wind92 m).exists_rep a
  have m:=(m.reidx v1)
  have ha:=h0
  apply (times92 m ha (unit92 m)).eq_iff (ha) |>.mpr
  exact Eventually.of_forall fun i=>mul_one _
 one_mul a:=by
  obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
  obtain ⟨v1,A,h0⟩:=(wind92 m).exists_rep a
  have m:=(m.reidx v1)
  have ha:=h0
  apply (times92 m (unit92 m) ha).eq_iff (ha) |>.mpr
  exact Eventually.of_forall fun i=>one_mul _
 mul_assoc a b c:=by
  obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
  obtain ⟨v1,A,h0⟩:=(wind92 m).exists_rep a
  obtain ⟨v2,B,h1⟩:=(wind92 (m.reidx v1)).exists_rep b
  obtain ⟨v3,C,h2⟩:=(wind92 ((m.reidx v1).reidx v2)).exists_rep c
  have m:=(((m.reidx v1).reidx v2).reidx v3)
  have ha:=((h0.reidx v2).reidx v3)
  have hb:=(h1.reidx v3)
  have hc:=h2
  apply (times92 m (times92 m ha hb) hc).eq_iff (times92 m ha (times92 m hb hc)) |>.mpr
  exact Eventually.of_forall fun i=>mul_assoc _ _ _
 mul_comm a b:=by
  obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
  obtain ⟨v1,A,h0⟩:=(wind92 m).exists_rep a
  obtain ⟨v2,B,h1⟩:=(wind92 (m.reidx v1)).exists_rep b
  have m:=((m.reidx v1).reidx v2)
  have ha:=(h0.reidx v2)
  have hb:=h1
  apply (times92 m ha hb).eq_iff (times92 m hb ha) |>.mpr
  exact Eventually.of_forall fun i=>mul_comm _ _
 inv_mul_cancel a:=by
  obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
  obtain ⟨v1,A,h0⟩:=(wind92 m).exists_rep a
  have m:=(m.reidx v1)
  have ha:=h0
  apply (times92 m (inv92 m ha) ha).eq_iff (unit92 m) |>.mpr
  exact Eventually.of_forall fun i=>inv_mul_cancel _
def pen (a:z.Wind p):z.Pen p:=(zv (zu (zu (Params.eQ z p) (fun ρ=>Type) z.L) (fun ρ=>Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) a) (fun ρ=>Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ=>Atlas.Wind.pen ρ.2) (Params.rods z p (z.L) (z.L)) (Params.rQ z p (fun mQ=>zd a _ (zt mQ) (fun r16 _ h18=>zx z.L _ (zs Type) (fun _ h20=>zb (zf (zp (zp (zj mQ r16) h20) h18) (zt (zp (zp (zj mQ r16) h20) h20))))))))
variable (a b:z.Wind p)
private lemma pen92 {j:Stage} {R:Sample→Row92} {a:z.Wind p} {A:∀i,(frame92 (R i)).Wind}
 {S:Sample→Type} (m:Models j (eQ z p) R) (l:Rep j z.L S) (x:Rep j a A):
 Rep j a.pen (fun i=>Atlas.Wind.pen (I:=S i) (A i)):=
 rep_read _ _ _ _ _ _ _ (zp (zp m l) x)
lemma pen_mul:(a*b).pen=a.pen*b.pen:=by
 obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
 obtain ⟨v1,S,h0⟩:=(rep_std j Type).exists_rep z.L
 obtain ⟨v2,A,h1⟩:=(wind92 (m.reidx v1)).exists_rep a
 obtain ⟨v3,B,h2⟩:=(wind92 ((m.reidx v1).reidx v2)).exists_rep b
 have m:=(((m.reidx v1).reidx v2).reidx v3)
 have hi:=((h0.reidx v2).reidx v3)
 have ha:=(h1.reidx v3)
 have hb:=h2
 let A:=fun i:Sample=>A (v3 i)
 apply (pen92 m hi (times92 m ha hb)).eq_iff (comp92 m hi hi hi (pen92 m hi hb) (pen92 m hi ha)) |>.mpr
 exact Eventually.of_forall fun i=>by
  funext c;apply LinearMap.ext;intro x
  exact mul_smul (A i c:c.P.F) (B i c:c.P.F) x
lemma pen_one:(1:z.Wind p).pen=1:=by
 obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
 obtain ⟨v1,S,h0⟩:=(rep_std j Type).exists_rep z.L
 have m:=(m.reidx v1)
 have hi:=h0
 apply (pen92 m hi (unit92 m)).eq_iff (id92 m hi) |>.mpr
 exact Eventually.of_forall fun i=>by
  funext c;apply LinearMap.ext;intro x
  exact one_smul c.P.F x
lemma comm (r:z.Pen p):a.pen*r=r*a.pen:=by
 obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
 obtain ⟨v1,S,h0⟩:=(rep_std j Type).exists_rep z.L
 obtain ⟨v2,A,h1⟩:=(wind92 (m.reidx v1)).exists_rep a
 obtain ⟨v3,F,h2⟩:=(rod92 ((m.reidx v1).reidx v2) (h0.reidx v2) (h0.reidx v2)).exists_rep r
 have m:=(((m.reidx v1).reidx v2).reidx v3)
 have hi:=((h0.reidx v2).reidx v3)
 have ha:=(h1.reidx v3)
 have hr:=h2
 apply (comp92 m hi hi hi hr (pen92 m hi ha)).eq_iff (comp92 m hi hi hi (pen92 m hi ha) hr) |>.mpr
 exact Eventually.of_forall fun i=>Atlas.Wind.comm ..
end Wind
abbrev Wind.blow (a:z.Wind p) (K:z.soil p):=a.pen.send K
namespace Wind
variable (a b:z.Wind p) (K L:z.soil p) (r:z.Pen p)
lemma send (K):a.pen.send K=(Wind.blow a K):=rfl
lemma mul:(Wind.blow ((a*b)) K)=(Wind.blow a ((Wind.blow b K))):=by rw [blow,pen_mul,Rod.mul_send]
lemma one:(Wind.blow 1 K)=K:=by rw [blow,pen_one,Rod.one_send]
lemma inv:(Wind.blow a⁻¹ ((Wind.blow a K)))=K:=by rw [← mul,inv_mul_cancel,one]
lemma inv':(Wind.blow a ((Wind.blow a⁻¹ K)))=K:=by rw [← mul,mul_inv_cancel,one]
lemma mono:Monotone (blow a):=a.pen.send_mono
lemma le_iff:(Wind.blow a K)≤(Wind.blow a L)↔K≤L:=by
 exact ⟨fun h=>by simpa [inv] using (a⁻¹).mono h,fun h=>a.mono h⟩
lemma le_left:(Wind.blow a K)≤L↔K≤(Wind.blow a⁻¹ L):=by rw [← a.le_iff K,a.inv']
lemma le_right:K≤(Wind.blow a L)↔(Wind.blow a⁻¹ K)≤L:=by rw [← a.le_iff ((Wind.blow a⁻¹ _)),a.inv']
lemma pull:a.pen.pull K=(Wind.blow a⁻¹ K):=by
 apply eq_of_forall_le_iff;intro;rw [← le_left,← send,Rod.adjoint]
lemma sup:(Wind.blow a ((K⊔ L)))=(Wind.blow a K)⊔ (Wind.blow a L):=a.pen.send_sup ..
lemma inf:(Wind.blow a ((K⊓ L)))=(Wind.blow a K)⊓ (Wind.blow a L):=by
 apply eq_of_forall_le_iff;intro;simp only [le_inf_iff,a.le_right]
lemma swap:(Wind.blow a ((Wind.blow b K)))=(Wind.blow b ((Wind.blow a K))):=by rw [← mul,mul_comm,mul]
lemma send_blow:r.send ((Wind.blow a K))=(Wind.blow a (r.send K)):=by
 rw [← send,← Rod.mul_send,← comm,Rod.mul_send]
lemma pull_blow:r.pull ((Wind.blow a K))=(Wind.blow a (r.pull K)):=by
 apply eq_of_forall_le_iff;intro;rw [← Rod.adjoint,le_right,← send_blow,Rod.adjoint,
  ← le_right]
lemma sends:r.Sends ((Wind.blow a K)) ((Wind.blow a L))↔r.Sends K L:=by
 rw [← Rod.send_iff,send_blow,le_iff,Rod.send_iff]
lemma vol:z.vol ((Wind.blow a K)) ((Wind.blow a L))=z.vol K L:=by
 rw [← a.send L,← Rod.vol,pull,inv]
end Wind
end Params
end
section
open NSA Growth
open NumberField WPrism
open HX Filter
variable [PrismAPI]
abbrev Chassis.Bit (z:Chassis) (o:Obs z.G):=z.H.Pin o z.w
set_option synthInstance.maxSize 2048 in
structure Pixel (z:Chassis) (p:HPrime) (o:Obs z.G) where
 cell:z.Cell p
 color:z.Bit o→z.yarn cell
 earth (x):(Square.Params.Land.Holds z.earth (color x))
set_option synthInstance.maxSize 2048 in
structure Buoyant (z:Chassis) where
 master (p:HPrime):z.H.Zone z.w
 hot {p} (X:z.soil p):z.H.Zone z.w
 hotPair {p} (X:z.ground p):z.H.Zone (Knobs.prod z.w z.w)
 legal_master:Legal master
 legal_hot:Legal (@hot)
 legal_hotPair:Legal (@hotPair)
 germ (p o):Filter (Pixel z p o)
set_option synthInstance.maxSize 2048 in
structure Boat extends Plates true where
 keelData:Buoyant toChassis
namespace Boat
variable (z:Boat)
abbrev master:=z.keelData.master
abbrev hot {p}:=@Buoyant.hot _ _ z.keelData p
abbrev hotPair {p}:=@Buoyant.hotPair _ _ z.keelData p
theorem legal_master:Legal z.master:=z.keelData.legal_master
theorem legal_hot:Legal (@hot _ z):=z.keelData.legal_hot
theorem legal_hotPair:Legal (@hotPair _ z):=z.keelData.legal_hotPair
def Sample (p o):=Pixel z.toChassis p o
abbrev Sample.cell {z:Boat}{p o} (ω:z.Sample p o):=Pixel.cell ω
abbrev Sample.color {z:Boat}{p o} (ω:z.Sample p o):
 z.Bit o→z.yarn ω.cell:=Pixel.color ω
abbrev germ (p o):Filter (z.Sample p o):=z.keelData.germ p o
lemma color_earth {p o} (ω:z.Sample p o) (x):(Square.Params.Land.Holds z.earth (ω.color x)):=
 Pixel.earth ω x
end Boat
end
section
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
open Classical
lemma fog_sum (I:Band) (f:A.g.Tile→ℝ):
  A.measure.eval (fun c=>if A.Fog I.a I.b c then f c.i else 0)=
   ∑ i∈ A.g.active I,((A.g.cell i).b*(A.g.cell i).mu)*f i:=by
 simp only [A.fog_band]
 rw [A.measure_vary (fun i=>if i∈ A.g.active I then f i else 0)]
 simp only [mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
lemma fog_bounds {I} (sm:Slim p I):
  let M:=A.measure.eval (fun c=>if A.Fog I.a I.b c then 1 else 0)
  I.ell≤M+2*A.g.err∧M≤I.ell+A.g.err*I.ell:=by
 rw [A.fog_sum _ (fun _=>1)]
 simp only [mul_one]
 have h:=A.g.clip_ell sm
 refine ⟨(sub_le_iff_le_add'.mp h.2).trans (add_le_add
  (Finset.sum_le_sum fun _ _=>A.g.cell_upper _)
  (mul_le_mul_of_nonneg_left A.g.δ_err (by norm_num))),?_⟩
 refine (Finset.sum_le_sum (s:=A.g.active I) (fun _ _=>A.g.cell_over _)).trans ?_
 rw [← Finset.mul_sum,← one_add_mul]
 exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h.1)
  (add_nonneg zero_le_one A.g.err_pos.le)
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {x y:(Hf ℝ)}
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter HMeasure Rod
omit [PrismAPI] in
lemma mod_fog (hp:z.Has p) (hx:0< x) (l:x≤y) (u:y≤x*p.num):
  z.G.Mod (hlog (y/x)):=by
 obtain ⟨a,b⟩:0≤hlog (y/x)∧hlog (y/x)≤ p.log:=by
  obtain ⟨j,X,Y,a,b⟩:=pair_rep_hy x y
  obtain ⟨r,P,q⟩:=(rep_std j Nat.Primes).exists_rep p
  have d:=a.reidx r
  have f:=b.reidx r
  have g:=Lift.rep_map Real.log (pd f d)
  have n:=Lift.rep_map (fun a:ℕ=>(a:ℝ)) (Lift.rep_map (fun a:Nat.Primes=>a.val) q)
  apply (tr_and _ _ _ _ (ple (pz _) g) (ple g (Lift.rep_map Real.log n))).mpr
  filter_upwards [(plt (pz _) d).mp hx,(ple d f).mp l,(ple f (pm d n)).mp u] with i o v w
  have h:=(one_le_div o).mpr v
  exact ⟨Real.log_nonneg h,Real.log_le_log (zero_lt_one.trans_le h)
   ((div_le_iff₀ o).mpr (w.trans (mul_comm ..).le))⟩
 exact Grow.trans (Grow.of_abs_le ((abs_of_nonneg a).le.trans (b.trans (le_abs_self _))))
  ((z.on_p p hp).mono (z.ur.trans z.rG).le)
open Classical
set_option synthInstance.maxSize 2048 in
def shade (f:z.Flag p) (c:z.Cell p):(Hf ℝ):=if c∈ f then 1 else 0
section
variable {z} {j:Stage} {K:Sample→StationField} {N:Sample→ℕ} {P:Sample→Nat.Primes} {B:Sample→ℝ}
 {M:∀ i,(q:Nat.Primes)→Atlas (K i) q (N i) (B i)}
set_option maxHeartbeats 600000 in
private lemma dust92 (a:Rep j z.k K) (b:Rep j z.n N) (c:Rep j p P) (d:Rep j z.bar B) (e:Rep j z.maps M):
  Rep j (z.dust p) (fun i=>(M i (P i)).g.err):=by
 have q0:=rep_read _ (fun _=>ℝ) (fun ρ=>WPrism.Mesh.err (Atlas.g (ρ.2 ρ.1.1.1.1.2))) (zu (zu (zu (zu (zu Prog.empty (fun ρ=>Nat.Primes) p) (fun ρ=>StationField) z.k) (fun ρ=>ℕ) z.n) (fun ρ=>ℝ) z.bar) (fun ρ=>∀ p₀:Nat.Primes,Atlas ρ.1.1.2 p₀ ρ.1.2 ρ.2) z.maps) (fixed ℝ) (zc (fun _=>zx z.k _ (zs StationField) (fun _ h5=>zx z.n _ (zs ℕ) (fun _ h7=>zx z.bar _ (zs ℝ) (fun _ h9=>zd z.maps _ (zt (zp (zp (zp zm h5) h7) h9)) (fun r10 _ h12=>zx p _ (zs Nat.Primes) (fun _ h14=>zb (zf (zp (zp (zp (zp (zp zm h14) (zi h5 r10)) (zi h7 r10)) (zi h9 r10)) h12) (zs ℝ))))))))) (fun i=>⟨⟨⟨⟨⟨(),P i⟩,K i⟩,N i⟩,B i⟩,M i⟩) (zp (zp (zp (Pin27.model₂ c a) b) d) e)
 exact q0
end
omit [PrismAPI] in
private lemma nInv92:z.G.Tiny (z.n:fixed ℝ)⁻¹:=by
 have r:1≤ |(hnatCast z.T:Hy ℝ)| :=by
  simpa only [abs_one] using (Much.abs_lt z.bounds.1).le
 have h:Much z.sharp.v 1 (hnatCast z.n):=
  Grow.trans_much (Grow.of_abs_le (by
   rw [abs_one,abs_pow]
   exact one_le_pow₀ r)) z.on_n.2
 intro k
 apply h
 have u:Grow z.G.v (1*(z.n:fixed ℝ)) ((z.n:fixed ℝ)⁻¹*(z.n:fixed ℝ)):=Grow.mul k (Grow.refl _)
 rw [one_mul,inv_mul_cancel₀ z.on_n.1.ne'] at u
 exact Scale.Mod.mono u z.sharp_ge
section
variable {z} {j:Stage} {R:Sample→Row92} {X Y:Sample→ℝ}
private lemma sh92 (m:Models j (eQ z p) R) (a:Rep j x X) (b:Rep j y Y):
    ∃ g:Arr (z.chip p) (fixed ℝ),Rep j g (fun i c=>if (frame92 (R i)).Fog (X i) (Y i) c then (1:ℝ) else 0)∧
     ∀ c,z.shade (z.fog x y) c=g c:=by
 obtain ⟨g,h⟩:=(rep_arr (cell92 m) (rep_std _ ℝ)).exists_represented
   (fun i c=>if (frame92 (R i)).Fog (X i) (Y i) c then (1:ℝ) else 0)
 refine ⟨g,h,fun c=>?_⟩
 obtain ⟨r,C,d⟩:=(cell92 m).exists_rep c
 have e:=fogTr92 (m.reidx r) (a.reidx r) (b.reidx r) d
 have l:=rep_ieval (cell92 (m.reidx r)) (rep_std _ ℝ) (h.reidx r) d
 unfold shade
 split
 · apply ((po _).eq_iff l).mpr
   filter_upwards [e.mp (by assumption)] with i v
   exact (ite_eq_left v).symm
 · apply ((pz _).eq_iff l).mpr
   filter_upwards [(tr_not _ _ e).mp (by assumption)] with i v
   exact (ite_eq_right v).symm
end
private lemma shadeNative92 (x y:fixed ℝ):Native (z.shade (z.fog (p:=p) x y)):=by
 obtain ⟨j,R,m,k92,q92,n92,b92,d92⟩:=z.rows92 p
 obtain ⟨v1,X,h0⟩:=(rep_std j ℝ).exists_rep x
 obtain ⟨v2,Y,h1⟩:=(rep_std v1.stage ℝ).exists_rep y
 have m:=((m.reidx v1).reidx v2)
 have hx:=(h0.reidx v2)
 have hy:=h1
 obtain ⟨g,_,e⟩:=sh92 m hx hy
 exact ⟨g,e⟩
section
variable {I:Obj.{0}}
private lemma mulArr92 (o:ℝ→ℝ→ℝ) (f g:Arr I (fixed ℝ)) (i:I):
  (arrLift o f g) i=Lift.map₂ o (f i) (g i):=by
 obtain ⟨j,X,x⟩:=exists_rep_hy I
 obtain ⟨r,F,u⟩:=(rep_arr x (rep_std _ ℝ)).exists_rep f
 obtain ⟨t,B,v⟩:=(rep_arr (x.reidx r) (rep_std _ ℝ)).exists_rep g
 obtain ⟨l,k,e⟩:=((x.reidx r).reidx t).exists_rep i
 have p:=((x.reidx r).reidx t).reidx l
 have a:=(u.reidx t).reidx l
 have b:=v.reidx l
 exact (rep_ieval p (rep_std _ ℝ) (rep_arrLift p o a b) e).unique
  (Lift.rep_map₂ o (rep_ieval p (rep_std _ ℝ) a e) (rep_ieval p (rep_std _ ℝ) b e))
private lemma con92 (c:fixed ℝ) (i:I):(iconst I c) i=c:=by
 obtain ⟨j,X,x⟩:=exists_rep_hy I
 obtain ⟨r,F,u⟩:=(rep_std j ℝ).exists_rep c
 obtain ⟨l,k,e⟩:=(x.reidx r).exists_rep i
 have p:=(x.reidx r).reidx l
 exact (rep_ieval p (rep_std _ ℝ) (rep_iconst p (rep_std _ ℝ) (u.reidx l)) e).unique (u.reidx l)
private lemma nativeProduct92 {f:I→fixed ℝ} (d:fixed ℝ) (a:Native f):Native (fun i=>d*f i):=by
 obtain ⟨g,rfl⟩:=a.unpack
 refine ⟨arrLift (fun x y:ℝ=>x*y) (iconst I d) g,fun i=>?_⟩
 rw [mulArr92,con92];rfl
end
set_option maxHeartbeats 640000 in
lemma fog_measure (hp:z.Has p) (hx:0< x) (l:x≤y) (u:y≤x*p.num):
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (heval (z.cloud p) (z.shade (z.fog x y))) (hlog (y/x))):=by
 rcases l.eq_or_lt with rfl|e
 · rw [show (z.shade (z.fog (p:=p) x x))=fun _=>0 by
     funext c;exact ite_eq_right fun h=>lt_irrefl x (z.fog_lt h),
    heval_zero,div_self hx.ne',show hlog 1=0 by exact (Lift.rep_map Real.log (po .first)).unique (by rw [Real.log_one];exact pz _)]
   exact AlmostEq.refl _
 have bounds:let M:=heval (z.cloud p) (z.shade (z.fog x y));
      hlog (y/x)≤M+2*z.dust p∧M≤hlog (y/x)+z.dust p*hlog (y/x):=by
   have pos:=hx
   obtain ⟨j,R,m,k92,q92,n92,b92,d92⟩:=z.rows92 p
   obtain ⟨v1,X,h0⟩:=(rep_std j ℝ).exists_rep x
   obtain ⟨v2,Y,h1⟩:=(rep_std v1.stage ℝ).exists_rep y
   have m:=((m.reidx v1).reidx v2)
   have k92:=((k92.reidx v1).reidx v2)
   have q92:=((q92.reidx v1).reidx v2)
   have n92:=((n92.reidx v1).reidx v2)
   have b92:=((b92.reidx v1).reidx v2)
   have d92:=((d92.reidx v1).reidx v2)
   have hx:=(h0.reidx v2)
   have hy:=h1
   let R:=fun i:Sample=>R (v1 (v2 i))
   obtain ⟨g,h,w⟩:=sh92 m hx hy
   rw [heval_eq_eval (z.cloud p) g (fun i _=>(w i).symm)]
   have a:=rep_eval (cell92 m) (z.cloud92 m) h
   have d:=dust92 (z:=z) k92 n92 q92 b92 d92
   have b:=Lift.rep_map Real.log (pd hy hx)
   apply (tr_and _ _ _ _ (ple b (pa a (pm (rep_std _ (2:ℝ)) d))) (ple a (pa b (pm d b)))).mpr
   filter_upwards [(plt (pz _) hx).mp pos,(plt hx hy).mp e,(ple hy (pm hx (num92 q92))).mp u] with i o v t
   exact (frame92 (R i)).fog_bounds (I:=⟨_,_,o,v⟩) (t.trans (mul_comm ..).le)
 have f:=z.dust_fine p
 have r:z.G.Tiny (z.dust p):=Grow.trans_much (Grow.of_abs_le
   ((abs_of_pos f.1).le.trans ((f.2.1.trans f.2.2).trans (le_abs_self _)))) z.nInv92
 let M:=heval (z.cloud p) (z.shade (z.fog x y))
 change z.G.Tiny (M-hlog (y/x))
 rcases le_total (hlog (y/x)) M with a|a
 · refine Grow.trans_much (Grow.of_abs_le ?_) (r.mul_mod (z.mod_fog hp hx l u))
   rw [abs_of_nonneg (sub_nonneg.mpr a)]
   exact (sub_le_iff_le_add'.mpr bounds.2).trans (le_abs_self _)
 · refine Grow.trans_much (Grow.of_abs_le ?_) (r.mul_mod (B35.twoMod z.G))
   rw [abs_of_nonpos (sub_nonpos.mpr a),neg_sub,mul_comm (z.dust p)]
   exact (sub_le_iff_le_add'.mpr bounds.1).trans (le_abs_self _)
lemma integrate_shade {d:(Hf ℝ)} (hp:z.Has p)
   (hx:0< x) (l:x≤y) (u:y≤x*p.num) (md:z.G.Mod d)
   (f:z.Cell p→(Hf ℝ)) (hf:Native f)
   (on:∀ c∈ z.fog x y,(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (f c) d))
   (off:∀ c∉ z.fog x y,(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (f c) 0)):
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (heval (z.cloud p) f) (d*hlog (y/x))):=by
 let:=z.mod_cloud hp
 have hs:=z.shadeNative92 (p:=p) x y
 refine AlmostEq.trans (eval_aeqNative (s:=z.G.v) (g:=fun c=>d*z.shade (z.fog x y) c)
   (z.cloud p) (z.G.mod_mass (z.cloud p)) hf (nativeProduct92 d hs) (fun c _=>?_)) ?_
 · unfold shade
   split
   · rw [mul_one];exact on _ ‹_›
   · rw [mul_zero];exact off _ ‹_›
 · rw [eval_mulNative _ _ hs]
   exact AlmostEq.mul_left (z.fog_measure hp hx l u) md
end Params
end
section
open NSA Growth NSA.Transfer NSA.Transfer.Prog
open NumberField WPrism
section
variable {k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A}
def gust (d:A.Chip→ℕ):A.Wind:=fun c=>c.P.uu^ d c
def ballast (e:ℤ):A.Wind:=fun c=>c.P.pp^ e
lemma gust_pen {I:Type} (d:A.Chip→ℕ):
  (gust d).pen=(time d:A.Rod I I):=by
 funext c;apply LinearMap.ext;intro x
 change (↑(c.P.uu^ d c):c.P.F)• x=_
 rw [uu_pow];exact algebraMap_smul _ _ x
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def gust (d:z.Pulse p):z.Wind p:=(zv (zu (Params.eQ z p) (fun ρ=>(Atlas.Chip (ρ.2 ρ.1.1.1.2))→ℕ) d) (fun ρ=>Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ=>Atlas.gust ρ.2) (Params.winds z p) (Params.rQ z p (fun mQ=>zd d _ (zt (zp (zp zm (zt mQ)) (zs ℕ))) (fun r16 _ h18=>zb (zf (zp (zj mQ r16) h18) (zt (zj mQ r16)))))))
def ballast (e:(Hf ℤ)):z.Wind p:=(zv (zu (Params.eQ z p) (fun ρ=>ℤ) e) (fun ρ=>Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ=>Atlas.ballast ρ.2) (Params.winds z p) (zc (fun _=>zx e _ (zs ℤ) (fun _ h6=>zx z.k _ (zs StationField) (fun _ h8=>zx p _ (zs Nat.Primes) (fun _ h10=>zx z.n _ (zs ℕ) (fun _ h12=>zx z.bar _ (zs ℝ) (fun _ h14=>zd z.maps _ (zt (zp (zp (zp zm h8) h12) h14)) (fun r15 _ h17=>zb (zf (zp (zp (zp (zp (zp (zp zm (zi h8 r15)) (zi h10 r15)) (zi h12 r15)) (zi h14 r15)) h17) (zi h6 r15)) (zt (zp (zp (zp (zp (zp zm (zi h8 r15)) (zi h10 r15)) (zi h12 r15)) (zi h14 r15)) h17))))))))))))
def dplus (d e:z.Pulse p):z.Pulse p:=(zv (zu (zu (Params.eQ z p) (fun ρ=>(Atlas.Chip (ρ.2 ρ.1.1.1.2))→ℕ) d) (fun ρ=>(Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2))→ℕ) e) (fun ρ=>(Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2))→ℕ) (fun ρ=>ρ.1.2+ρ.2) (Params.Pulse z p) (Params.rQ z p (fun mQ=>zd d _ (zt (zp (zp zm (zt mQ)) (zs ℕ))) (fun r17 _ h19=>zd e _ (zt (zp (zp zm (zt (zj mQ r17))) (zs ℕ))) (fun r20 _ h22=>zb (zf (zp (zp (zj (zj mQ r17) r20) (zi h19 r20)) h22) (zt (zp (zp zm (zt (zj (zj mQ r17) r20))) (zs ℕ)))))))))
open NSA.ShelfModel Filter Wind Rod
section
variable {z} {j:Stage} {R:Sample→Row92} {d e:z.Pulse p} {D E:∀i,(frame92 (R i)).Chip→ℕ}
 {a:Hf ℤ} {A:Sample→ℤ} {r:Hf ℕ} {N:Sample→ℕ}
private lemma gust92 (m:Models j (eQ z p) R) (x:Rep j d D):
 Rep j (z.gust d) (fun i=>Atlas.gust (D i)):=rep_read _ _ _ _ _ _ _ (zp m x)
private lemma ball92 (m:Models j (eQ z p) R) (x:Rep j a A):
 Rep j (z.ballast (p:=p) a) (fun i=>Atlas.ballast (A:=frame92 (R i)) (A i)):=
 rep_read _ _ _ _ _ _ _ (zp m x)
private lemma dp92 (m:Models j (eQ z p) R) (x:Rep j d D) (y:Rep j e E):
 Rep j (z.dplus d e) (fun i=>D i+E i):=rep_read _ _ _ _ _ _ _ (zp (zp m x) y)
private lemma rhy92 (m:Models j (eQ z p) R) (x:Rep j r N):
 Rep j (z.rhythm (p:=p) r) (fun i (c:(frame92 (R i)).Chip)=>N i*c.beat):=
 rep_read _ _ _ _ _ _ _ (zp m x)
end
@[simp] lemma dplus_apply (d e:z.Pulse p) (c):z.dplus d e c=d c+e c:=by
 obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
 obtain ⟨v1,D,h0⟩:=(rep_arr (cell92 m) (rep_std _ ℕ)).exists_rep d
 obtain ⟨v2,E,h1⟩:=(rep_arr (cell92 (m.reidx v1)) (rep_std _ ℕ)).exists_rep e
 obtain ⟨v3,C,h2⟩:=(cell92 ((m.reidx v1).reidx v2)).exists_rep c
 have m:=(((m.reidx v1).reidx v2).reidx v3)
 have hd:=((h0.reidx v2).reidx v3)
 have he:=(h1.reidx v3)
 have hc:=h2
 apply (rep_ieval (cell92 m) (rep_std _ ℕ) (dp92 m hd he) hc).eq_iff (pa (rep_ieval (cell92 m) (rep_std _ ℕ) hd hc) (rep_ieval (cell92 m) (rep_std _ ℕ) he hc)) |>.mpr
 exact Eventually.of_forall fun i=>rfl
lemma gust_dplus (d e:z.Pulse p):z.gust (z.dplus d e)=z.gust d*z.gust e:=by
 obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
 obtain ⟨v1,D,h0⟩:=(rep_arr (cell92 m) (rep_std _ ℕ)).exists_rep d
 obtain ⟨v2,E,h1⟩:=(rep_arr (cell92 (m.reidx v1)) (rep_std _ ℕ)).exists_rep e
 have m:=((m.reidx v1).reidx v2)
 have hd:=(h0.reidx v2)
 have he:=h1
 apply (gust92 m (dp92 m hd he)).eq_iff (times92 m (gust92 m hd) (gust92 m he)) |>.mpr
 exact Eventually.of_forall fun i=>by funext c;exact pow_add ..
lemma gust_pen (d:z.Pulse p):(z.gust d).pen=z.time d:=by
 obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
 obtain ⟨v1,S,h0⟩:=(rep_std j Type).exists_rep z.L
 obtain ⟨v2,D,h1⟩:=(rep_arr (cell92 (m.reidx v1)) (rep_std _ ℕ)).exists_rep d
 have m:=((m.reidx v1).reidx v2)
 have hi:=(h0.reidx v2)
 have hd:=h1
 apply (pen92 m hi (gust92 m hd)).eq_iff (time92 m hi hd) |>.mpr
 exact Eventually.of_forall fun i=>Atlas.gust_pen _
lemma gust_le (d:z.Pulse p) (L:z.soil p):(Wind.blow (z.gust d) L)≤L:=by
 rw [Wind.blow,gust_pen];exact (z.time_sends d L).send
lemma gust_anti {d e:z.Pulse p} (l:∀ c,d c≤e c) (L:z.soil p):
  (Wind.blow (z.gust e) L)≤(Wind.blow (z.gust d) L):=by
 obtain ⟨w,rfl⟩: ∃ w,e=z.dplus d w:=by
  obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
  obtain ⟨v1,D,h0⟩:=(rep_arr (cell92 m) (rep_std _ ℕ)).exists_rep d
  obtain ⟨v2,E,h1⟩:=(rep_arr (cell92 (m.reidx v1)) (rep_std _ ℕ)).exists_rep e
  have m:=((m.reidx v1).reidx v2)
  have hd:=(h0.reidx v2)
  have he:=h1
  let D:=fun i:Sample=>D (v2 i)
  have a:=rep_arr (cell92 m) (rep_std _ ℕ)
  have g:Tr v2.stage (∀ c,d c≤e c) (fun i=>∀ c,D i c≤E i c):=by
   refine tr_all _ _ _ _ (cell92 m) ?_
   intro c r C x
   have b:=cell92 (m.reidx r)
   exact ple (rep_ieval b (rep_std _ ℕ) (hd.reidx r) x) (rep_ieval b (rep_std _ ℕ) (he.reidx r) x)
  have b:Tr v2.stage (∃ w,e=z.dplus d w) (fun i=>∃ w,E i=D i+w):=by
   refine tr_ex _ _ _ _ a ?_
   intro w r W o
   exact (he.reidx r).eq_iff (dp92 (m.reidx r) (hd.reidx r) o)
  apply b.mpr
  filter_upwards [g.mp l] with i h
  exact ⟨E i-D i,funext fun c=>(Nat.add_sub_cancel' (h c)).symm⟩
 rw [gust_dplus,Wind.mul,Wind.le_iff];exact z.gust_le ..
lemma ballast_zero:z.ballast (p:=p) 0=1:=by
 obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
 have u:Rep j (0:Hf ℤ) (fun _=>(0:ℤ)):=rep_std _ (0:ℤ)
 apply (ball92 m u).eq_iff (unit92 m) |>.mpr
 exact Eventually.of_forall fun i=>by funext c;exact zpow_zero _
lemma ballast_add (a b):z.ballast (p:=p) (a+b)=z.ballast a*z.ballast b:=by
 obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
 obtain ⟨v1,A,h0⟩:=(rep_std j ℤ).exists_rep a
 obtain ⟨v2,B,h1⟩:=(rep_std v1.stage ℤ).exists_rep b
 have m:=((m.reidx v1).reidx v2)
 have ha:=(h0.reidx v2)
 have hb:=h1
 apply (ball92 m (pa ha hb)).eq_iff (times92 m (ball92 m ha) (ball92 m hb)) |>.mpr
 exact Eventually.of_forall fun i=>by funext c;exact zpow_add ..
lemma ballast_neg (a):z.ballast (p:=p) (-a)=(z.ballast a)⁻¹:=by
 obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
 obtain ⟨v1,A,h0⟩:=(rep_std j ℤ).exists_rep a
 have m:=(m.reidx v1)
 have ha:=h0
 apply (ball92 m (pn ha)).eq_iff (inv92 m (ball92 m ha)) |>.mpr
 exact Eventually.of_forall fun i=>by funext c;exact zpow_neg ..
lemma ballast_le_nat (a:(Hf ℕ)) (L:z.soil p):(Wind.blow (z.ballast a) L)≤L:=by
 rw [Wind.blow,Rod.send_iff]
 intro c x h
 obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
 obtain ⟨v1,S,h0⟩:=(rep_std j Type).exists_rep z.L
 obtain ⟨v2,A,h1⟩:=(rep_std v1.stage ℕ).exists_rep a
 obtain ⟨v3,l0,h2⟩:=(land92 ((m.reidx v1).reidx v2) (h0.reidx v2)).exists_rep L
 obtain ⟨v4,C,h3⟩:=(cell92 (((m.reidx v1).reidx v2).reidx v3)).exists_rep c
 obtain ⟨v5,X,h4⟩:=(vec92 ((((m.reidx v1).reidx v2).reidx v3).reidx v4) (((h0.reidx v2).reidx v3).reidx v4) h3).exists_rep x
 have m:=(((((m.reidx v1).reidx v2).reidx v3).reidx v4).reidx v5)
 have hi:=((((h0.reidx v2).reidx v3).reidx v4).reidx v5)
 have ha:=(((h1.reidx v3).reidx v4).reidx v5)
 have hL:=((h2.reidx v4).reidx v5)
 have hc:=(h3.reidx v5)
 have hx:=h4
 let A:=fun i:Sample=>A (v3 (v4 (v5 i)))
 let l0:=fun i:Sample=>l0 (v4 (v5 i))
 let C:=fun i:Sample=>C (v5 i)
 have f:=pen92 m hi (ball92 m (phnat (α:=ℤ) ha))
 apply (has92 m hi hc hL (hit92 m hi hi f hc hx)).mpr
 filter_upwards [(has92 m hi hc hL hx).mp h] with i u
 let c:=C i
 change (↑(c.P.pp^ (A i:ℤ)):c.P.F)• X i∈ l0 i c
 rw [zpow_natCast,pp_pow]
 exact algebraMap_smul c.P.F (c.P.pi^ A i) (X i) ▸ (l0 i c).smul_mem _ u
lemma ballast_anti {a b} (l:a≤b) (L:z.soil p):
  (Wind.blow (z.ballast b) L)≤(Wind.blow (z.ballast a) L):=by
 obtain ⟨n,rfl⟩: ∃ n:(Hf ℕ),b=a+n:=by
  obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
  obtain ⟨v1,A,h0⟩:=(rep_std j ℤ).exists_rep a
  obtain ⟨v2,B,h1⟩:=(rep_std v1.stage ℤ).exists_rep b
  have ha:=(h0.reidx v2)
  have hb:=h1
  let A:=fun i:Sample=>A (v2 i)
  have e:Tr v2.stage (∃ n:(Hf ℕ),b=a+n) (fun i=>∃ n:ℕ,B i=A i+n):=by
   refine tr_ex _ _ _ _ (rep_std _ ℕ) ?_
   intro n r N u
   exact (hb.reidx r).eq_iff (pa (ha.reidx r) (phnat (α:=ℤ) u))
  apply e.mpr
  filter_upwards [(ple ha hb).mp l] with i h
  change A i≤ B i at h
  exact ⟨(B i-A i).toNat,by omega⟩
 rw [ballast_add,Wind.mul,Wind.le_iff];exact z.ballast_le_nat ..
abbrev stroke (r:(Hf ℕ)):z.Wind p:=z.gust (z.rhythm r)
lemma stroke_add (r s):z.stroke (p:=p) (r+s)=z.stroke r*z.stroke s:=by
 obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
 obtain ⟨v1,D,h0⟩:=(rep_std j ℕ).exists_rep r
 obtain ⟨v2,S,h1⟩:=(rep_std v1.stage ℕ).exists_rep s
 have m:=((m.reidx v1).reidx v2)
 have hr:=(h0.reidx v2)
 have hs:=h1
 apply (gust92 m (rhy92 m (pa hr hs))).eq_iff (times92 m (gust92 m (rhy92 m hr)) (gust92 m (rhy92 m hs))) |>.mpr
 exact Eventually.of_forall fun i=>by
  funext c
  change c.P.uu^((D (v2 i)+S i)*c.beat)=c.P.uu^(D (v2 i)*c.beat)*c.P.uu^(S i*c.beat)
  rw [add_mul,pow_add]
lemma stroke_anti {r s} (l:r≤ s) (L:z.soil p):
  (Wind.blow (z.stroke s) L)≤(Wind.blow (z.stroke r) L):=
 z.gust_anti (by
  intro c
  obtain ⟨j,R,m,_,_,_,_,_⟩:=z.rows92 p
  obtain ⟨v1,R,h0⟩:=(rep_std j ℕ).exists_rep r
  obtain ⟨v2,S,h1⟩:=(rep_std v1.stage ℕ).exists_rep s
  obtain ⟨v3,C,h2⟩:=(cell92 ((m.reidx v1).reidx v2)).exists_rep c
  have m:=(((m.reidx v1).reidx v2).reidx v3)
  have hr:=((h0.reidx v2).reidx v3)
  have hs:=(h1.reidx v3)
  have hc:=h2
  apply (ple (rep_ieval (cell92 m) (rep_std _ ℕ) (rhy92 m hr) hc)
   (rep_ieval (cell92 m) (rep_std _ ℕ) (rhy92 m hs) hc)).mpr
  filter_upwards [(ple hr hs).mp l] with i h
  exact Nat.mul_le_mul_right _ h) _
end Params
end
section
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {z}{K L M N:z.soil p}
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog HMeasure Filter Rod
section
variable {I:Obj.{0}}
private lemma three92 (X Y Z:z.Land p I):
  ∃ (j:Stage) (R:Sample→Row92) (S:Sample→Type) (U V W:∀i,(frame92 (R i)).Land (S i)),
  Models j (eQ z p) R∧ Rep j I S∧ Rep j X U∧ Rep j Y V∧ Rep j Z W:=by
 refine rQ z p (b:=.first) ?_
 intro j R a
 apply doneBase
 obtain ⟨r,S,b⟩:=(rep_std j Type).exists_rep I
 have m:=a.reidx r
 obtain ⟨d,U,x⟩:=(land92 m b).exists_rep X
 obtain ⟨e,V,y⟩:=(land92 (m.reidx d) (b.reidx d)).exists_rep Y
 obtain ⟨f,W,w⟩:=(land92 ((m.reidx d).reidx e) ((b.reidx d).reidx e)).exists_rep Z
 exact ⟨_,_,_,_,_,_,((m.reidx d).reidx e).reidx f,((b.reidx d).reidx e).reidx f,
  (x.reidx e).reidx f,y.reidx f,w⟩
private lemma link92 {z:Params} {p:HPrime} {I:Obj.{0}} {X Y:z.Land p I}
  {j:Stage} {R:Sample→Row92} {S:Sample→Type} {U V:∀i,(frame92 (R i)).Land (S i)}
  (a:Models j (eQ z p) R) (b:Rep j I S) (x:Rep j X U) (y:Rep j Y V):
  Tr j (z.Link X Y) (fun i=>Atlas.Link (U i) (V i)):=
 tr_readProp _ _ _ _ (zp (zp (zp a b) x) y)
section
variable {j:Stage} {R:Sample→Row92} {S:Sample→Type} {X Y:z.Land p I}
 {U V:∀i,(frame92 (R i)).Land (S i)}
private lemma le92 (a:Models j (eQ z p) R) (b:Rep j I S) (x:Rep j X U) (y:Rep j Y V):
  Tr j (X≤Y) (fun i=>U i≤V i):=
 tr_readProp _ _ _ _ (zp (zp (zp a b) x) y)
end
end
lemma Link.refl (K:z.soil p):z.Link K K:=by
 obtain ⟨j,R,S,U,_,_,a,b,x,_,_⟩:=three92 K K K
 exact (link92 a b x x).mpr (Eventually.of_forall fun _ _=>Linked.refl _)
lemma Link.symm (h:z.Link K L):z.Link L K:=by
 obtain ⟨j,R,S,U,V,_,a,b,x,y,_⟩:=three92 K L L
 apply (link92 a b y x).mpr
 filter_upwards [(link92 a b x y).mp h] with i l
 exact fun c=>(l c).symm
lemma Link.trans (h:z.Link K L) (k:z.Link L M):z.Link K M:=by
 obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three92 K L M
 apply (link92 a b x w).mpr
 filter_upwards [(link92 a b x y).mp h,(link92 a b y w).mp k] with i l r
 exact fun c=>(l c).trans (r c)
variable (z)
set_option synthInstance.maxSize 2048 in
def debt (K L:z.soil p):=z.vol K L- z.vol L K
set_option synthInstance.maxSize 2048 in
def delta (K L:z.soil p) (c):=z.density K L c- z.density L K c
section
variable {I:Obj.{0}}
private def weights92 (X Y:z.Land p I):Arr (z.chip p) (fixed ℝ):=
 zv (zu (zu (zu (zu (eQ z p) (fun _=>Type) I) (fun t=>(frame92 t.1).Land t.2) X)
  (fun t=>(frame92 t.1.1).Land t.1.2) Y) (fun _=>ℝ) z.area)
  (fun t=>(frame92 t.1.1.1.1).Chip→ℝ)
  (fun t c=>Atlas.len t.1.1.2 t.1.2 c/c.cell.b/t.2) (Arr (z.chip p) (fixed ℝ))
  (rQ z p (fun m=>zx I _ (zs Type) (fun _ i=>zd X _ (zt (zp m i)) (fun r _ a=>
   zd Y _ (zt (zp (m.reidx r) (zi i r))) (fun s _ b=>zx z.area _ (zs ℝ)
    (fun _ d=>zb (zf (zp (zp (zp (zp ((m.reidx r).reidx s) (zi (zi i r) s))
     (zi a s)) b) d) (rep_arr (zt ((m.reidx r).reidx s)) (zs ℝ)))))))))
section
variable {z} {j:Stage} {R:Sample→Row92} {S:Sample→Type} {C:∀i,(frame92 (R i)).Chip}
 {X Y:z.Land p I} {U V:∀i,(frame92 (R i)).Land (S i)} {c:z.Cell p} {A:Sample→ℝ}
private lemma weightsRep92 (m:Models j (eQ z p) R) (b:Rep j I S)
  (x:Rep j X U) (y:Rep j Y V) (u:Rep j z.area A):
  Rep j (z.weights92 X Y) (fun i (d:(frame92 (R i)).Chip)=>Atlas.len (U i) (V i) d/d.cell.b/A i):=
 rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp m b) x) y) u)
private lemma densityRep92 (m:Models j (eQ z p) R) (b:Rep j I S)
  (x:Rep j X U) (y:Rep j Y V) (u:Rep j z.area A) (d:Rep j c C):
  Rep j (z.density X Y c) (fun i=>Atlas.len (U i) (V i) (C i)/(C i).cell.b/A i):=by
 exact pd (pd (len92 m b x y d) (freq92 m d)) u
end
private lemma apply92 (X Y:z.Land p I) (c:z.Cell p):
  z.weights92 X Y c=z.density X Y c:=by
 obtain ⟨j,R,S,U,V,W,m,b,x,y,_⟩:=three92 X Y Y
 obtain ⟨r,C,d⟩:=(cell92 m).exists_rep c
 obtain ⟨s,A,a⟩:=(rep_std r.stage ℝ).exists_rep z.area
 have w:=(m.reidx r).reidx s
 have e:=(b.reidx r).reidx s
 have g:=(x.reidx r).reidx s
 have k:=(y.reidx r).reidx s
 exact (rep_ieval (cell92 w) (rep_std _ ℝ) (weightsRep92 w e g k a) (d.reidx s)).unique
  (densityRep92 w e g k a (d.reidx s))
private lemma native92 (X Y:z.Land p I):Native (z.density X Y):=
 ⟨z.weights92 X Y,fun i=>(z.apply92 X Y i).symm⟩
private lemma bin92 (o:ℝ→ℝ→ℝ) (f g:Arr I (fixed ℝ)) (i:I):
  (arrLift o f g) i=Lift.map₂ o (f i) (g i):=by
 obtain ⟨j,X,x⟩:=exists_rep_hy I
 obtain ⟨r,F,u⟩:=(rep_arr x (rep_std _ ℝ)).exists_rep f
 obtain ⟨t,B,v⟩:=(rep_arr (x.reidx r) (rep_std _ ℝ)).exists_rep g
 obtain ⟨l,k,e⟩:=((x.reidx r).reidx t).exists_rep i
 have p:=((x.reidx r).reidx t).reidx l
 have a:=(u.reidx t).reidx l
 have b:=v.reidx l
 exact (rep_ieval p (rep_std _ ℝ) (rep_arrLift p o a b) e).unique
  (Lift.rep_map₂ o (rep_ieval p (rep_std _ ℝ) a e) (rep_ieval p (rep_std _ ℝ) b e))
end
private lemma diff92 (K L:z.soil p):Native (z.delta K L):=by
 refine ⟨arrLift (fun x y:ℝ=>x-y) (z.weights92 K L) (z.weights92 L K),fun c=>?_⟩
 rw [bin92,z.apply92,z.apply92];rfl
lemma debt_eval (K L:z.soil p):z.debt K L=heval (z.cloud p) (z.delta K L):=
 (eval_subNative _ (z.native92 K L) (z.native92 L K)).symm
lemma debt_eq (h:K≤L):z.debt K L=z.vol K L:=by rw [debt,z.vol_zero h,sub_zero]
lemma debt_nonneg (h:K≤L):0≤z.debt K L:=by rw [z.debt_eq h];exact z.vol_nonneg ..
lemma debt_neg (K L:z.soil p):-z.debt K L=z.debt L K:=neg_sub ..
lemma debt_self (K:z.soil p):z.debt K K=0:=sub_self _
lemma delta_eq (h:K≤L) (c):z.delta K L c=z.density K L c:=by
 have u:lenVal92 L K c=0:=by
  obtain ⟨j,R,S,U,V,_,a,b,x,y,_⟩:=three92 K L L
  obtain ⟨r,C,d⟩:=(cell92 a).exists_rep c
  have l:=b.reidx r
  have m:=a.reidx r
  have g:=x.reidx r
  have w:=y.reidx r
  apply ((len92 m l w g d).eq_iff (pz _)).mpr
  filter_upwards [(le92 m l g w).mp h] with i e
  exact (C i).P.len_zero (e (C i))
 change _-lenVal92 L K c/c.freq/z.area=_
 rw [u,zero_div,zero_div,sub_zero]
set_option maxHeartbeats 520000 in
lemma debt_add (h:z.Link K L) (k:z.Link L M):
  z.debt K L+z.debt L M=z.debt K M:=by
 rw [debt_eval,debt_eval,debt_eval,←eval_addNative _ (f:=z.delta K L) (g:=z.delta L M)
  (z.diff92 K L) (z.diff92 L M)]
 apply congrArg (heval (z.cloud p))
 funext (c:z.Cell p)
 change lenVal92 K L c/ c.freq/ z.area- lenVal92 L K c/ c.freq/ z.area+
  (lenVal92 L M c/ c.freq/ z.area- lenVal92 M L c/ c.freq/ z.area)=
  lenVal92 K M c/ c.freq/ z.area- lenVal92 M K c/ c.freq/ z.area
 simp only [←sub_div,←add_div]
 apply congrArg (fun a:Hf ℝ=>a/c.freq/z.area)
 obtain ⟨j,R,S,U,V,W,a,b,x,y,w⟩:=three92 K L M
 obtain ⟨r,C,d⟩:=(cell92 a).exists_rep c
 have l:=b.reidx r
 have m:=a.reidx r
 have g:=x.reidx r
 have u:=y.reidx r
 have v:=w.reidx r
 have q:=ps (len92 m l g u d) (len92 m l u g d)
 have o:=ps (len92 m l u v d) (len92 m l v u d)
 apply ((pa q o).eq_iff (ps (len92 m l g v d) (len92 m l v g d))).mpr
 filter_upwards [(link92 m l g u).mp h,(link92 m l u v).mp k] with i e f
 exact (C i).P.gap_add (e (C i)) (f (C i))
lemma debt_wind (u:z.Wind p) (K L):z.debt ((Wind.blow u K)) ((Wind.blow u L))=z.debt K L:=by
 rw [debt,u.vol,u.vol];rfl
end Params
end
section
open NSA Growth NSA.Transfer NSA.Transfer.Prog
open NumberField WPrism
section
variable {k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
namespace Chip
variable {A} (c:A.Chip)
def Lit (s:Stamp):=c.i∈ A.g.active s.toBand
def index (s:Stamp):Shift A.J:=
 ⟨min (A.g.lap s.toBand c.i) A.J,min_le_right ..⟩
open Classical in
def room (s:Stamp):Cabin c.P:=⟨c.index s,if c.Lit s then s.m n else 0⟩
def freq (s):=rho p (c.room s).j*c.cell.b
lemma freq_pos (s):0< c.freq s:=mul_pos (rho_pos ..) c.cell.pos'
lemma slim (p) (s:Stamp):Slim p s.toBand:=slim_two p s.b_le
variable {c}{s t:Stamp}
lemma fog_lit:A.Fog s.a s.b c↔c.Lit s:=fog_band s.toBand
lemma room_on (h:c.Lit s):(c.room s).m=s.m n:=ite_eq_left h
lemma room_off (h:¬ c.Lit s):(c.room s).m=0:=ite_eq_right h
lemma slot_lap (h:c.Lit s) (l:s.b≤b):
  ((c.room s).j:ℤ)=A.g.lap s.toBand c.i:=
 min_eq_left ((Mesh.lap_at h).bound (l.trans A.window))
lemma at_slot (h:c.Lit s) (l:s.b≤b):A.g.At s.toBand c.i (c.room s).j:=by
 rw [slot_lap h l];exact Mesh.lap_at h
lemma freq_lit (h:c.Lit s) (l:s.b≤b):s.a< c.freq s∧c.freq s< s.b:=
 ⟨(at_slot h l).left.trans (mul_lt_mul_of_pos_left c.cell.lt (rho_pos ..)),(at_slot h l).right⟩
lemma room_bound (c:A.Chip) (s):(c.room s).m≤ s.m n:=by
 by_cases h:c.Lit s
 · exact (room_on h).le
 · rw [room_off h];exact Nat.zero_le _
lemma lap_of_sub (l:t≤ s) (h:c.Lit t):
  A.g.lap s.toBand c.i=A.g.lap t.toBand c.i:=
 ((Mesh.lap_at h).mono l.1).lap (slim ..)
lemma room_part (c:A.Chip) (l:t≤ s):(c.room t).Part (c.room s):=by
 by_cases h:c.Lit t
 · right
   constructor
   · apply Subtype.ext;simp [room,index,lap_of_sub l h]
   · rw [room_on h,room_on (A.g.active_mono l.1 h)]
     exact Nat.ceil_mono (mul_le_mul_of_nonneg_left l.2 (by positivity))
 · exact Or.inl (room_off h)
lemma fog_of_sub (l:t≤ s) (h:c.Lit t) (x):
  A.Fog s.a x c↔A.Fog t.a x c:=by
 rw [fog_prefix (slim ..) (A.g.active_mono l.1 h),fog_prefix (slim ..) h,lap_of_sub l h]
end Chip
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
namespace Cell
variable {z}
def Lit (c:z.Cell p) (s:Slot):=zw (zu (zu (Params.eQ z p) (fun ρ=>Atlas.Chip ((ρ.2) ((((ρ.1).1).1).2))) c) (fun ρ=>Stamp) s) (fun ρ=>Atlas.Chip.Lit ((ρ.1).2) (ρ.2))
def pitch (c:z.Cell p) (s:Slot):=(zv (zu (zu (Params.eQ z p) (fun ρ=>Atlas.Chip (ρ.2 ρ.1.1.1.2)) c) (fun ρ=>Stamp) s) (fun ρ=>ℝ) (fun ρ=>Atlas.Chip.freq ρ.1.2 ρ.2) (fixed ℝ) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r17 _ h19=>zx s _ (zs Stamp) (fun _ h21=>zb (zf (zp (zp (zj mQ r17) h19) h21) (zs ℝ)))))))
def panes (c:z.Cell p) (s:Slot):=(zv (zu (zu (Params.eQ z p) (fun ρ=>Atlas.Chip (ρ.2 ρ.1.1.1.2)) c) (fun ρ=>Stamp) s) (fun ρ=>ℕ) (fun ρ=>Square.Cabin.m (Atlas.Chip.room ρ.1.2 ρ.2)) (fixed ℕ) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r17 _ h19=>zx s _ (zs Stamp) (fun _ h21=>zb (zf (zp (zp (zj mQ r17) h19) h21) (zs ℕ)))))))
open NSA.ShelfModel Filter Rod
section
variable {j:Stage} {R:Sample→Row92} {c:z.Cell p} {C:∀i,(frame92 (R i)).Chip} {s:Slot} {S:Sample→Stamp}
private lemma lit92 (m:Models j (eQ z p) R) (d:Rep j c C) (a:Rep j s S):
 Tr j (c.Lit s) (fun i=>(C i).Lit (S i)):=by
 have w:=tr_readProp _ (fun ρ=>Atlas.Chip.Lit ((ρ.1).2) (ρ.2)) (zu (zu (Params.eQ z p) (fun ρ=>Atlas.Chip ((ρ.2) ((((ρ.1).1).1).2))) c) (fun ρ=>Stamp) s) _ (zp (zp m d) a)
 exact w
private lemma pitch92 (m:Models j (eQ z p) R) (d:Rep j c C) (a:Rep j s S):
 Rep j (c.pitch s) (fun i=>(C i).freq (S i)):=by
 have w:=rep_read _ (fun ρ=>ℝ) (fun ρ=>Atlas.Chip.freq ρ.1.2 ρ.2) (zu (zu (Params.eQ z p) (fun ρ=>Atlas.Chip (ρ.2 ρ.1.1.1.2)) c) (fun ρ=>Stamp) s) (fixed ℝ) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r17 _ h19=>zx s _ (zs Stamp) (fun _ h21=>zb (zf (zp (zp (zj mQ r17) h19) h21) (zs ℝ)))))) _ (zp (zp m d) a)
 exact w
private lemma pane92 (m:Models j (eQ z p) R) (d:Rep j c C) (a:Rep j s S):
 Rep j (c.panes s) (fun i=>((C i).room (S i)).m):=by
 have w:=rep_read _ (fun ρ=>ℕ) (fun ρ=>Square.Cabin.m (Atlas.Chip.room ρ.1.2 ρ.2)) (zu (zu (Params.eQ z p) (fun ρ=>Atlas.Chip (ρ.2 ρ.1.1.1.2)) c) (fun ρ=>Stamp) s) (fixed ℕ) (Params.rQ z p (fun mQ=>zd c _ (zt mQ) (fun r17 _ h19=>zx s _ (zs Stamp) (fun _ h21=>zb (zf (zp (zp (zj mQ r17) h19) h21) (zs ℕ)))))) _ (zp (zp m d) a)
 exact w
private lemma a92 (a:Rep j s S):Rep j s.a (fun i=>(S i).a):=
 Lift.rep_map Band.a (Lift.rep_map Stamp.toBand a)
private lemma bnd92 (a:Rep j s S):Rep j s.b (fun i=>(S i).b):=
 Lift.rep_map Band.b (Lift.rep_map Stamp.toBand a)
end
lemma pitch_pos (c:z.Cell p) (s):0< c.pitch s:=by
 obtain ⟨j,R,m,k92,q92,n92,b92,d92⟩:=z.rows92 p
 obtain ⟨v1,C,h0⟩:=(cell92 m).exists_rep c
 obtain ⟨v2,S,h1⟩:=(rep_std v1.stage Stamp).exists_rep s
 have m:=((m.reidx v1).reidx v2)
 have hc:=(h0.reidx v2)
 have hs:=h1
 apply (plt (pz _) (pitch92 m hc hs)).mpr
 exact Eventually.of_forall fun i=>Atlas.Chip.freq_pos ..
variable {c:z.Cell p}{s t:Slot}
lemma Lit.panes (h:c.Lit s):c.panes s=s.m z.n:=by
 obtain ⟨j,R,m,k92,q92,n92,b92,d92⟩:=z.rows92 p
 obtain ⟨v1,C,h0⟩:=(cell92 m).exists_rep c
 obtain ⟨v2,S,h1⟩:=(rep_std v1.stage Stamp).exists_rep s
 have m:=((m.reidx v1).reidx v2)
 have n92:=((n92.reidx v1).reidx v2)
 have hc:=(h0.reidx v2)
 have hs:=h1
 apply ((pane92 m hc hs).eq_iff (Lift.rep_map₂ Stamp.m hs n92)).mpr
 filter_upwards [(lit92 m hc hs).mp h] with i a
 exact Atlas.Chip.room_on a
lemma panes_off (h:¬ c.Lit s):c.panes s=0:=by
 obtain ⟨j,R,m,k92,q92,n92,b92,d92⟩:=z.rows92 p
 obtain ⟨v1,C,h0⟩:=(cell92 m).exists_rep c
 obtain ⟨v2,S,h1⟩:=(rep_std v1.stage Stamp).exists_rep s
 have m:=((m.reidx v1).reidx v2)
 have hc:=(h0.reidx v2)
 have hs:=h1
 apply ((pane92 m hc hs).eq_iff (pz _)).mpr
 filter_upwards [(tr_not _ _ (lit92 m hc hs)).mp h] with i a
 exact Atlas.Chip.room_off a
lemma Lit.pitch (h:c.Lit s) (hs:z.Live s):
  s.a< c.pitch s∧c.pitch s< s.b:=by
 have l:s.b≤z.bar:=by
  have a:z.u.mid (z.u.mid z.basic)<z.u.mid z.basic:=z.gaps_slotCap.2.2
  have b:z.u.mid z.basic<z.d:=z.gaps_floorWide.2.2
  have w:z.d.Mod z.slotCap:=Scale.le_def.mp (a.trans b).le
  exact hs.1.trans (B35.far w z.gaps_d.2 z.gaps.2.2.1).le
 obtain ⟨j,R,m,k92,q92,n92,b92,d92⟩:=z.rows92 p
 obtain ⟨v1,C,h0⟩:=(cell92 m).exists_rep c
 obtain ⟨v2,S,h1⟩:=(rep_std v1.stage Stamp).exists_rep s
 have m:=((m.reidx v1).reidx v2)
 have b92:=((b92.reidx v1).reidx v2)
 have hc:=(h0.reidx v2)
 have hs:=h1
 have v:=pitch92 m hc hs
 apply (tr_and _ _ _ _ (plt (a92 hs) v) (plt v (bnd92 hs))).mpr
 filter_upwards [(lit92 m hc hs).mp h,(ple (bnd92 hs) b92).mp l] with i a b
 exact Atlas.Chip.freq_lit a b
lemma fog_lit:c∈ z.fog s.a s.b↔c.Lit s:=by
 obtain ⟨j,R,m,k92,q92,n92,b92,d92⟩:=z.rows92 p
 obtain ⟨v1,C,h0⟩:=(cell92 m).exists_rep c
 obtain ⟨v2,S,h1⟩:=(rep_std v1.stage Stamp).exists_rep s
 have m:=((m.reidx v1).reidx v2)
 have hc:=(h0.reidx v2)
 have hs:=h1
 apply (tr_iff _ _ _ _ (fogTr92 m (a92 hs) (bnd92 hs) hc) (lit92 m hc hs)).mpr
 exact Eventually.of_forall fun i=>Atlas.Chip.fog_lit
lemma Lit.fog (h:c.Lit t) (l:t≤ s) (x):
  c∈ z.fog s.a x↔c∈ z.fog t.a x:=by
 obtain ⟨j,R,m,k92,q92,n92,b92,d92⟩:=z.rows92 p
 obtain ⟨v1,C,h0⟩:=(cell92 m).exists_rep c
 obtain ⟨v2,S,h1⟩:=(rep_std v1.stage Stamp).exists_rep s
 obtain ⟨v3,T,h2⟩:=(rep_std v2.stage Stamp).exists_rep t
 obtain ⟨v4,X,h3⟩:=(rep_std v3.stage ℝ).exists_rep x
 have m:=((((m.reidx v1).reidx v2).reidx v3).reidx v4)
 have hc:=(((h0.reidx v2).reidx v3).reidx v4)
 have hs:=((h1.reidx v3).reidx v4)
 have ht:=(h2.reidx v4)
 have hx:=h3
 let S:=fun i:Sample=>S (v3 (v4 i))
 let T:=fun i:Sample=>T (v4 i)
 apply (tr_iff _ _ _ _ (fogTr92 m (a92 hs) hx hc) (fogTr92 m (a92 ht) hx hc)).mpr
 have v:Tr v4.stage (t≤ s) (fun i=>T i≤ S i):=rep_truth (Lift.rep_map₂ (fun t s:Stamp=>t≤ s) ht hs)
 filter_upwards [(lit92 m hc ht).mp h,v.mp l] with i a b
 exact Atlas.Chip.fog_of_sub b a _
end Cell
end Params
end
end RankCircuits.Square
namespace EllipticRank.Casting
section
open RankCircuits Square
open NSA Params
variable [PrismAPI] {z:Params}{p:HPrime}{c:z.Cell p}{I J:NSA.Obj.{0}}
def Same (X:z.Land p I) (x y:z.vec c I):Prop:=
 (Square.Params.Land.Holds X (x- y))
namespace Same
variable {X Y:z.Land p I}{x y x' y':z.vec c I}
lemma diff (h:Same X x y):(Square.Params.Land.Holds X (x- y)):=h
lemma refl:Same X x x:=by simp [Same]
lemma symm (h:Same X x y):Same X y x:=by
 simpa [Same] using Land.holds_zero.sub h.diff
lemma trans (h:Same X x y) (k:Same X y y'):Same X x y':=by
 simpa [Same] using h.diff.add k.diff
lemma mono (h:Same X x y) (l:X≤Y):Same Y x y:=h.diff.mono l
lemma sub (h:Same X x y) (k:Same X x' y'):Same X (x-x') (y-y'):=by
 rw [Same,sub_sub_sub_comm]
 exact h.diff.sub k.diff
lemma hit {r:z.Rod p I J}{V:z.Land p J}
  (h:Same X x y) (l:r.Sends X V):Same V (r.hit x) (r.hit y):=by
 rw [Same,← Rod.hit_sub]
 exact l h.diff
lemma holds (h:Same X x y):(Square.Params.Land.Holds X x)↔(Square.Params.Land.Holds X y):=
 ⟨fun m=>by simpa using h.symm.diff.add m,
  fun m=>by simpa using h.diff.add m⟩
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter Square.Params.Rod
section
variable {j:Stage} {R:Sample→Row92} {S:Sample→Type} {C:∀i,(frame92 (R i)).Chip}
private lemma sea92 (m:Models j (eQ z p) R) (a:Rep j I S):
 Rep j (z.sea:z.Land p I) (fun i=>(frame92 (R i)).sea (S i)):=rep_read _ _ _ _ _ _ _ (zp m a)
private lemma zip92 {x u:z.yarn c} {X U:∀i,(C i).Vec (S i)}
 (m:Models j (eQ z p) R) (a:Rep j z.L S) (d:Rep j c C) (e:Rep j x X) (f:Rep j u U):
 Rep j (z.zip x u) (fun i=>Atlas.zip (X i) (U i)):=rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp m a) d) e) f)
end
lemma zip {x y u v:z.yarn c} (h:Same z.sea x y) (k:Same z.sea u v):
   Same z.sea (z.zip x u) (z.zip y v):=by
 obtain ⟨j,R,m,k92,q92,n92,b92,d92⟩:=z.rows92 p
 obtain ⟨v1,S,h0⟩:=(rep_std j Type).exists_rep z.L
 obtain ⟨v2,C,h1⟩:=(cell92 (m.reidx v1)).exists_rep c
 obtain ⟨v3,X,h2⟩:=(vec92 ((m.reidx v1).reidx v2) (h0.reidx v2) h1).exists_rep x
 obtain ⟨v4,Y,h3⟩:=(vec92 (((m.reidx v1).reidx v2).reidx v3) ((h0.reidx v2).reidx v3) (h1.reidx v3)).exists_rep y
 obtain ⟨v5,U,h4⟩:=(vec92 ((((m.reidx v1).reidx v2).reidx v3).reidx v4) (((h0.reidx v2).reidx v3).reidx v4) ((h1.reidx v3).reidx v4)).exists_rep u
 obtain ⟨v6,V,h5⟩:=(vec92 (((((m.reidx v1).reidx v2).reidx v3).reidx v4).reidx v5) ((((h0.reidx v2).reidx v3).reidx v4).reidx v5) (((h1.reidx v3).reidx v4).reidx v5)).exists_rep v
 have m:=((((((m.reidx v1).reidx v2).reidx v3).reidx v4).reidx v5).reidx v6)
 have hi:=(((((h0.reidx v2).reidx v3).reidx v4).reidx v5).reidx v6)
 have hc:=((((h1.reidx v3).reidx v4).reidx v5).reidx v6)
 have hx:=(((h2.reidx v4).reidx v5).reidx v6)
 have hy:=((h3.reidx v5).reidx v6)
 have hu:=(h4.reidx v6)
 have hv:=h5
 have t:=z.twin92 hi
 have l:=sea92 m hi
 have a:=zip92 m hi hc hx hu
 have b:=zip92 m hi hc hy hv
 apply (has92 m t hc (sea92 m t) (sub92 m t hc a b)).mpr
 filter_upwards [(has92 m hi hc l (sub92 m hi hc hx hy)).mp h.diff,
   (has92 m hi hc l (sub92 m hi hc hu hv)).mp k.diff] with i g w
 apply WPrism.mem_lanes.mpr
 rintro (j|j)
 · exact WPrism.mem_lanes.mp g j
 · exact WPrism.mem_lanes.mp w j
end Same
end
end EllipticRank.Casting
end OAI.NumberTheory
end
end
