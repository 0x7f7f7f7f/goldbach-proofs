import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D025
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D027
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
open Window MeasureTheory
def Return.Accurate (e:Return) (d:Recipe) (θ:Nat.Primes→ℝ) (X U:ℝ):Prop:=
 exp (-e.gap)≤2/exp (U/2+12*X)∧e.error d θ≤2/exp (U/2+12*X)
theorem Return.error_nonneg (e:Return) (d:Recipe) (θ):0≤e.error d θ:=by
 unfold Return.error
 have:0≤(1-e.ζ)/2:=by rcases e.sign with h|h<;>rw [h]<;>norm_num
 exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg this d.jitter.le)
structure Scenario {r} (G:Gear r) (K:ℝ) (S:Scene) (d:Recipe) (U D c:ℝ):Prop where
 regime:S.Regime d
 length:U≤S.X^27
 diagonal:d.N*S.X^10≤D
 target_nonneg:0≤c
 rank:d.rank=true→G.charge-4*G.g≤ -2*c
 test:d.rank=false→c=0
 large:10^20*(K+G.charge+G.g)≤S.X
namespace Picture
variable {I:Type} [Fintype I] {A:Set Nat.Primes} (P:Picture I A)
variable {θ:Nat.Primes→ℝ} {r:ℝ} {G:Gear r} {K D c:ℝ}
private theorem area_pay {a:ℝ} (ha:0≤a) (hb:a≤2/exp (P.U/2+12*P.S.X)):
  a*P.area≤2*10^10*P.reserve:=by
 have hx:=P.S.big
 have hx':0<P.S.X:=by linarith
 calc
  _≤(2/exp (P.U/2+12*P.S.X))*
     (bank P.S.X^2*exp (P.U/2)*P.M^2):=
    mul_le_mul_of_nonneg_left P.area_le ha |>.trans
     (mul_le_mul_of_nonneg_right hb (by positivity))
  _=2*10^10*(P.S.X^8*P.M^2/exp (12*P.S.X)):=by
   unfold bank
   rw [exp_add]
   first
   | (field_simp;done)
   | (field_simp;ring)
  _≤2*10^10*(P.M^2/P.S.X^4):=by
   apply mul_le_mul_of_nonneg_left _ (by norm_num)
   rw [div_le_div_iff₀ (exp_pos _) (pow_pos hx' 4)]
   have p:=power_exp hx 12 (r:=12) (by norm_num)
   nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg P.M)]
  _≤_:=by linarith [P.reserve_terms.2.2]
private theorem stake_pay:P.stake≤10^10*P.reserve:=by
 have h:bank P.S.X^2≤10^10*(P.d.N*P.S.X^9):=by
  unfold bank
  have hn:=P.d.casts
  have hx:=P.S.big
  have h8:P.S.X^8≤P.S.X^9:=pow_le_pow_right₀ hx (by norm_num)
  have h9:0≤P.S.X^9:=by positivity
  nlinarith [mul_le_mul_of_nonneg_right hn h9]
 nlinarith [P.stake_le,P.reserve_terms.2.1,mul_le_mul_of_nonneg_right h P.Q_nonneg]
private theorem round_small (g:P.S.Regime P.d)
  (hm:P.M=P.S.target P.d):
  1/P.d.N≤P.reserve:=by
 have ht:=P.S.target_lb P.d
 have hN:=P.d.casts
 have hx:=P.S.big
 have h:P.S.X^4≤P.d.N*P.M^2:=by
  refine (pow_le_pow_right₀ P.S.big (show 4≤12 by decide)).trans
   (g.budget_pace.trans ?_)
  rw [hm]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  nlinarith
 refine le_trans ?_ P.reserve_terms.2.2
 rw [div_le_div_iff₀ (by linarith) (by positivity)]
 linarith
private theorem core (hr:0<r) (s:Scenario G K P.S P.d P.U D c)
   (hm:P.M=P.S.target P.d):
   G.charge*(1+30/P.d.N)-P.plan.debit G+width^2*c*P.M^2/2≤
    (31*G.charge+4*G.g)*P.reserve:=by
 have hg:=G.hg
 have hch:=G.charge_nonneg hr
 have he:=P.round_small s.regime hm
 have hn:=P.d.casts
 have hr0:=P.reserve_terms.1
 rw [Layout.debit,show P.plan.d=P.d by rfl]
 cases hx:P.d.rank
 · rw [if_neg (by simp),s.test hx]
   have h:(P.d.N:ℝ)=1:=by exact_mod_cast P.d.test hx
   rw [h] at he ⊢
   have h1:=mul_le_mul_of_nonneg_left he (by linarith:(0:ℝ)≤31*G.charge)
   have h2:=mul_nonneg hg.le hr0
   norm_num at h1 ⊢
   nlinarith
 · rw [if_pos rfl]
   have ht:P.M=20:=by simp [hm,Scene.target,hx]
   have hmass:2≤P.plan.mass:=by
    rw [P.mass,ht]
    have:=exp_pos (-P.e.gap/2)
    unfold width
    nlinarith
   rw [ht]
   have hsr:=s.rank hx
   have hw:(width:ℝ)^2=1/100:=by norm_num [width]
   rw [hw]
   have hu0:0<1/(P.d.N:ℝ):=by positivity
   have hu1:1/(P.d.N:ℝ)≤1:=by rw [div_le_one (by linarith)];exact hn
   rw [show (30:ℝ)/P.d.N=30*(1/P.d.N) by ring,show (2:ℝ)/P.d.N=2*(1/P.d.N) by ring]
   set u:=1/(P.d.N:ℝ)
   have k1:=mul_le_mul_of_nonneg_left hmass (mul_nonneg hg.le (sub_nonneg.mpr hu1))
   have k2:=mul_le_mul_of_nonneg_left he (by linarith:(0:ℝ)≤31*G.charge+4*G.g)
   have k3:=mul_nonneg hch hu0.le
   nlinarith
open Classical
variable {R:Tracks A θ} {χ:Color}
private theorem account_raw (hr:0<r) (s:Scenario G K P.S P.d P.U D c)
  (hm:P.M=P.S.target P.d) (ha:P.e.Accurate P.d θ P.S.X P.U)
  (hk:1≤K) (b:P.plan.Bound G R χ K):
  (∑i,∑j,if i=j then 0 else P.pair R χ i j)+width^2*c*P.M^2≤
   P.S.X/100*P.reserve:=by
 have hr₀:=P.reserve_terms.1
 have zb:=P.z_bound
 have hmn (i:I) (x:ℝ):0≤(P.C i).moment P.S x:=
  mul_nonneg (mul_nonneg (P.C i).pos.le (exp_pos _).le) (Cell.factor_nonneg ..)
 have snn:0≤P.stake:=Finset.sum_nonneg fun i _=>mul_nonneg (hmn i _) (hmn i _)
 have ann:0≤P.area:=mul_nonneg (Finset.sum_nonneg fun i _=>hmn i _)
  (Finset.sum_nonneg fun i _=>hmn i _)
 have hs:(2+P.z)*P.stake≤3*10^10*P.reserve:=by
  nlinarith [P.stake_pay,mul_le_mul_of_nonneg_right zb.2 snn]
 have hz:P.z*P.area≤2*10^10*P.reserve:=P.area_pay zb.1 ha.1
 have loss:P.e.error P.d θ*P.plan.cover≤8*10^10*P.reserve:=by
  rw [P.cover]
  have ea:=P.area_pay (P.e.error_nonneg P.d θ) ha.2
  have enn:=P.e.error_nonneg P.d θ
  linarith [mul_le_mul_of_nonneg_left zb.2 (mul_nonneg enn ann)]
 have hcost:P.plan.cost+P.plan.ret.error P.plan.d θ*P.plan.cover≤
   (10^15+8*10^10)*P.reserve:=by
  rw [show P.plan.ret=P.e by rfl,show P.plan.d=P.d by rfl]
  linarith [P.cost_le s.regime s.length hm]
 have hb:P.plan.reward R χ-P.plan.cover+width^2*c*P.M^2/2≤
   (31*G.charge+4*G.g)*P.reserve+K*((10^15+8*10^10)*P.reserve):=by
  unfold Layout.Bound at b
  have h:=P.core hr s hm
  rw [show P.d=P.plan.d by rfl] at h
  have k:=mul_le_mul_of_nonneg_left hcost (by linarith:(0:ℝ)≤K)
  linarith
 have r1:=mul_le_mul_of_nonneg_right s.large hr₀
 have r2:=mul_le_mul_of_nonneg_right hk hr₀
 have r3:=mul_nonneg (G.charge_nonneg hr) hr₀
 have r4:=mul_nonneg G.hg.le hr₀
 have res:=P.residual R χ
 linarith [hb,hs,hz,r1,r2,r3,r4,res]
private theorem spend (s:Scenario G K P.S P.d P.U D c):
  P.S.X/100*P.reserve-(width^2*c-P.S.X⁻¹/4)*P.Q-P.S.X⁻¹/4*P.M^2≤D*P.Q:=by
 have hx:=P.S.big
 have hq:=P.Q_nonneg
 have hx':0<P.S.X:=by linarith
 have h₁:P.S.X/100*(P.M^2/P.S.X^4)≤P.S.X⁻¹/4*P.M^2:=by
  have e1:P.S.X/100*(P.M^2/P.S.X^4)=(P.S.X⁻¹/4*P.M^2)*(1/(25*P.S.X^2)):=by
   field_simp
   ring
  rw [e1]
  have hM:0≤P.S.X⁻¹/4*P.M^2:=by positivity
  have h2:1/(25*P.S.X^2)≤1:=by
   rw [div_le_one (by positivity)]
   nlinarith
  exact mul_le_of_le_one_right hM h2
 have hc:P.d.N*P.S.X^10/100-(width^2*c-P.S.X⁻¹/4)≤D:=by
  have h1:=s.target_nonneg
  have h2:=s.diagonal
  have h3:=one_le_mul_of_one_le_of_one_le P.d.casts (one_le_pow₀ (n:=10) hx)
  have h4:=inv_le_one_of_one_le₀ hx
  have h5:0≤width^2*c:=by positivity
  have h6:0≤P.S.X⁻¹:=by positivity
  nlinarith
 unfold reserve
 have e2:P.S.X/100*(P.d.N*P.S.X^9*P.Q+P.M^2/P.S.X^4)
   =(P.d.N*P.S.X^10/100)*P.Q+P.S.X/100*(P.M^2/P.S.X^4):=by ring
 rw [e2]
 nlinarith [mul_le_mul_of_nonneg_right hc hq]
theorem account (hr:0<r) (s:Scenario G K P.S P.d P.U D c)
  (hm:P.M=P.S.target P.d) (ha:P.e.Accurate P.d θ P.S.X P.U)
  (hk:1≤K) (b:Budget G R χ K) (color:P.d.rank=true→χ=clear):
  (∑i,∑j,if i=j then 0 else P.pair R χ i j+
     (P.C i).m*(P.C j).m*(width^2*c-P.S.X⁻¹/4))
  ≤D*P.Q:=by
 have e (i j):
    (if i=j then 0 else P.pair R χ i j+(P.C i).m*(P.C j).m*(width^2*c-P.S.X⁻¹/4))=
     (if i=j then 0 else P.pair R χ i j)+(P.C i).m*(P.C j).m*(width^2*c-P.S.X⁻¹/4)-
      (if i=j then (P.C i).m^2*(width^2*c-P.S.X⁻¹/4) else 0):=by
  split
  next h=>subst j;ring
  · ring
 simp_rw [e]
 simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,
  Finset.mem_univ,↓reduceIte,←Finset.sum_mul,←Finset.mul_sum]
 have h1:=P.account_raw hr s hm ha hk (b P.plan P.legal color)
 have h2:=P.spend s
 try unfold Picture.M at h1
 try unfold Picture.M at h2
 try unfold Picture.Q at h2
 try unfold Picture.Q
 linarith
end Picture
end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- Selected clearing constructions from OAI.NumberTheory.EllipticRank.Rebase.Worlds
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Lift
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
open OAI.NumberTheory.RankCircuits.HX.Obj Arbor
namespace Plates
variable (z:Plates true) [Rooted z]
set_option synthInstance.maxSize 2048 in
def cleared (s p) (a:z.localMat p):=
 z.air.fly₂ s p (z.vertical p (z.powMat p (z.sepBill s p))*a)
set_option synthInstance.maxSize 2048 in
private lemma clearedAt70 (s p):Legal (z.cleared s p):=by
 refine legal_fun fun I _ a=>?_
 refine ((z.air.legal_fly₂.map (legal_auto s I)).app (legal_auto p I)).app ?_
 exact plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (legal_auto _ I) a))
variable {s p} (hs:z.Live s) (hp:z.Has p)
include hs hp
set_option synthInstance.maxSize 2048 in
theorem cleared_line {a b c} (ha:z.OkLocal a) (hb:z.OkLocal b)
  (hc:z.Flies s p .canon .canon c):
  z.cleared s p (a+c*b)=
   z.cleared s p a+(z.air.fly₂ s p c).comp (z.cleared s p b):=by
 unfold cleared
 rw [z.mul_addL,←z.mul_assocL,z.powComm _ c,z.mul_assocL,
  z.breeze.fly₂_add hs hp (z.flies_cleared ha s) (z.flies_mul hc (z.flies_cleared hb s)),
  z.breeze.fly₂_mul hs hp hc (z.flies_cleared hb s)]
end Plates
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include u hs hp
set_option synthInstance.maxSize 2048 in
theorem cleared_branch {a} (h:z.OkB a):
   (z.cleared s p (z.atPrime p a)).image (z.knot₂ U s p)≤z.knot₂ U s p:=by
 rw [Plates.cleared,Params.vertical,←z.atPrime_mul]
 apply u.branch₂ hs hp
 · exact Params.OkB.mul ((z.okB_vert _).mpr (z.ok_powMat ..)) h
 rw [Plates.FliesB,z.atPrime_mul]
 exact z.flies_cleared (h.okLocal p) s
set_option synthInstance.maxSize 2048 in
theorem cleared_worlds {g} (h:z.OKs g):
   (z.cleared s p g).image (z.knot₂ U s p)≤z.knot₂ U s p:=by
 have:=small z
 have md (t:Fork):z.G.Mod (hval t):=by
   refine B35.down (modest z) ?_ ((hnatCast_le (α:=ℝ)).mpr (P743Read.ltIndex t).le)
   rw [←hnatCast_zero]
   exact (hnatCast_le (α:=ℝ)).mpr (by
    obtain ⟨j,n,u⟩:=exists_rep_hy (hval t)
    exact (ple (pz _) u).mpr (.of_forall fun _=>Nat.zero_le _))
 obtain ⟨f,⟨i,rfl⟩,step⟩:=z.grow depth degree (room z p) h
 let X:=z.knot₂ U s p
 have ca:=Plates.clearedAt70 z s p
 have ll:Legal (fun j=>((z.cleared s p (f j)).image X).leak X):=by
   refine legal_fun fun I _ t=>?_
   have y:=legal_auto (z.Y₂ s p) I
   have x:=legal_auto X I
   have j:=ca.map ((legal_ieval_const f).map t)
   exact ((Sub.legal_leak.map y).app ((((Hom.legal_image.map y).app y).app j).app x)).app x
 rw [←Sub.leak_eq_zero]
 refine le_antisymm (Arbor.zero z (fun j=>((z.cleared s p (f j)).image X).leak X) ?_ i ll)
   (Sub.leak_nonneg _ _)
 intro j
 rcases step j with ⟨a,ha,e⟩|⟨a,b,m,ha,hb,e,c,H⟩
 · rw [e];exact .inl (Sub.leak_eq_zero.mpr (u.cleared_branch hs hp ha)).le
 refine .inr ⟨c,fun t=>(H t).1,?_⟩
 have line:= @Plates.cleared_line z _ s p hs hp a b
 rw [e,line ha.okLocal hb.okLocal (z.flies_mask ..)]
 have lp:Legal (fun t:Fork=>z.cleared s p (f (c t))):=
   legal_fun fun _ _ a=>ca.map ((legal_ieval_const f).map ((legal_ieval_const c).map a))
 simpa only [sub_zero] using Pencil.eval X X (z.cleared s p a) (z.cleared s p b)
   (fun t:Fork=>z.count₂ s p (hval t))
   (fun t=>z.count₂_stable hs hp (md t))
   (fun i j ne=>z.count₂_sub_inj hs hp (md i) (md j)
    (by
     intro w
     apply ne
     obtain ⟨_,_,_,_,u,v,a⟩:=Pin27.bundle₂ Fin degree i j
     exact (v.eq_iff a).mpr (((rep_hval u v).eq_iff (rep_hval u a)).mp w |>.mono fun _ h=>Fin.ext h)))
   (fun t=>z.cleared s p (f (c t))) (fun t=>by
    rw [(H t).2];exact line ha.okLocal hb.okLocal (z.flies_nat ..))
   (z.air.fly₂ s p (z.mask m)) 0
   (fun _ _=>(Sub.leak_eq_zero.mpr (z.breeze.fly₂_mask hs hp _ m)).le) lp
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
set_option synthInstance.maxSize 2048 in
theorem approximate_digit {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
   (v:FinEmb K p) (x:K) (hx: ‖v x‖ ≤1) (e:ℕ):
   ∃y z:K,IsIntegral ℤ y∧ ‖v z‖ ≤1∧x=y+(p.val:K)^e*z:=by
 have nz:(p.val:Cp p)^e≠0:=pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
 obtain ⟨y,a,-⟩:=weak_single v x hx (fun _=> ‖(p.val:Cp p)^e‖)
   (fun _=>norm_pos_iff.mpr nz)
 refine ⟨y,(x-y)/(p.val:K)^e,y.2,?_,?_⟩
 · rw [map_div₀,map_sub,map_pow,map_natCast,norm_div,
    div_le_one (norm_pos_iff.mpr nz),norm_sub_rev]
   exact (a v rfl).le
 · rw [mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero))]
   ring
open FlightRep NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Lift NF Filter
open Classical in
private theorem digitBox70 {K:StationField} {L:Type} {p:Nat.Primes}
  (d:Finite L) (e:ℕ) (a:Box K L p)
  (h:∀ (v:FinEmb K.K p) (σ:K.K≃ₐ[ℚ] K.K) (i j:L),‖v (σ (a v σ i j))‖≤1):
  ∃b c:Box K L p,(∀v σ,Integral (b v σ))∧
   (∀(v:FinEmb K.K p) (σ:K.K≃ₐ[ℚ] K.K) (i j:L),‖v (σ (c v σ i j))‖≤1)∧
   a=b+FlightRep.prod K L p d (fun _ _=>((p.val^e:ℕ):K.K)•(1:Matrix L L K.K)) c:=by
 classical
 letI:=Fintype.ofFinite L
 choose y c g using fun (v:FinEmb K.K p) (σ:K.K≃ₐ[ℚ] K.K) i j=>
  approximate_digit (v.comp σ.toRingEquiv.toRingHom) (a v σ i j) (h v σ i j) e
 refine ⟨fun v σ=>Matrix.of (y v σ),fun v σ=>Matrix.of (c v σ),
  fun v σ i j=>(g v σ i j).1,fun v σ i j=>(g v σ i j).2.1,?_⟩
 funext v σ
 change a v σ=Matrix.of (y v σ)+(((p.val^e:ℕ):K.K)•(1:Matrix L L K.K))*Matrix.of (c v σ)
 rw [Matrix.smul_mul,Matrix.one_mul]
 ext i j
 simpa using (g v σ i j).2.2
namespace Params
variable (z:Params)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1400000 in
theorem approximate {p} {a:z.localMat p} (h:z.OkLocal a) (e:(NSA.fixed ℕ)):
   ∃b c,z.OKs b∧z.OkLocal c∧a=b+z.vertical p (z.powMat p e)*c:=by
 obtain ⟨j,K,L,P,A,_,_,g,l,m,u,_,_,d⟩:=getL z p a a a
 obtain ⟨v,E,w⟩:=(rep_std j ℕ).exists_rep e
 obtain ⟨r,_,b⟩:=reindex_of_eventually ((ol (g.reidx v) (l.reidx v) (m.reidx v) (u.reidx v)).mp h)
 have t:=w.reidx r
 have G:=(g.reidx v).reidx r
 have J:=(l.reidx v).reidx r
 have M:=(m.reidx v).reidx r
 have U:=(u.reidx v).reidx r
 let f:=fun i=>d (v (r i))
 choose B C ok locB eq using fun i=>digitBox70 (f i) (E (r i)) (A (v (r i))) (b i)
 have V:=rep_fin G M
 have T:=rep_Gal G
 have W:=rep_mat G J J
 have Y:=rep_arr V (rep_arr T W)
 obtain ⟨x,aX⟩:=Y.exists_represented B
 obtain ⟨y,aY⟩:=Y.exists_represented C
 refine ⟨x,y,?_,(ol G J M aY).mpr (.of_forall locB),?_⟩
 · apply (tr_all _ _ (fun v=>z.OkB (x v)) (fun i v=>∀ σ,Integral (B i v σ)) V (by
    intro v s V' hv
    have hB:=rep_ieval (V.reidx s) ((rep_arr T W).reidx s) (aX.reidx s) hv
    refine tr_all _ _ _ _ (T.reidx s) ?_
    intro σ r S hS
    have c:=rep_ieval ((T.reidx s).reidx r) ((W.reidx s).reidx r) (hB.reidx r) hS
    exact rep_OK ((G.reidx s).reidx r) ((J.reidx s).reidx r) ((J.reidx s).reidx r) c)).mpr
   exact .of_forall ok
 rw [z.powMat_ofNat]
 have t':=ppow (rep_map (fun p:Nat.Primes=>p.val) M) t
 have n:=rep_iconst V (rep_arr T W) (rep_iconst T W
   (rep_matrixSMul G J J (rep_nn G t') (rep_matrixOne G J)))
 exact (U.eq_iff (addL G J M aX (loc G J M n aY z.finite.out f))).mpr (.of_forall eq)
end Params
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include u hs hp
set_option synthInstance.maxSize 2048 in
theorem cleared {g} (h:z.OkLocal g):
  (z.cleared s p g).image (z.knot₂ U s p)≤z.knot₂ U s p:=by
 obtain ⟨k,-,stop⟩:=z.exists_stop hs hp
 obtain ⟨a,b,x,y,rfl⟩:=z.approximate h (k*z.n)
 rw [z.cleared_line hs hp x.okLocal y (z.flies_pow ..),
  z.air_power hs hp,stop]
 rw [show (0:(HX.Hom (z.Y₂ s p) (_))).comp (z.cleared s p b)=0 by apply Hom.ext;intro v;simp,add_zero]
 exact u.cleared_worlds hs hp x
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:= @Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za (u:Prog.Env G) (P:G→Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv (u:Prog.Env G) (A:G→Type v) (f: ∀t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zn (u:Prog.Env G) (F:G→Type v):=Prog.readType G F u
private abbrev zw (u:Prog.Env G) (P:G→Prop):=Prog.readProp G P u
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems
variable {P:Palette}
def RichAt (E:P.Extra) (d:Coupon P.C P.roll):Prop:=
 ∃S:ℝ, ∃k:P.C.Key, ∃i:(P.C.shape k).Iso d.src,
  P.accept {d with S}∧
  ∀m:P.Menu, ∀p∈E m,
   S≤P.s.L*p.rkey (.seed k)-2*P.s.L*
    d.ask P.C.offer p ((Bundle.single P.C.tokens (.seed k)).turn i)
    -P.cost (.key k)+P.s.dust
def Rich (E:P.Extra) (eligible:P.C.Key→Prop):Prop:=
 ∀(src:Shape.Code P.g) (dst:P.roll.Ω→Shape.Code P.g) (n:ℕ) (ks:Fin n→P.C.Key),
  let l:=SlotList.ofFamily ks
  let fog:=l.bundle P.C
  src.shape.vol≤P.s.G→fog.vol≤P.s.G→(∀t,(dst t).shape.vol≤P.s.G)→
  n≤P.s.G→(∀i,eligible (ks i))→
  ∀test,RichAt E ⟨src.shape,fog,l.wrap P.C,fun t=>(dst t).shape,test,0⟩
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 2048 in
def Frame.smallMenu (F:Frame):F.toPalette.Menu:=
 ⟨∅,by simp,by simp⟩
set_option synthInstance.maxSize 2048 in
def Frame.Good (F:Frame) (w:Oracle.World):=
 Inv.Palette.Prices F.extra F.smallMenu (F.reader.table w)
namespace Input
variable (z:Input)
set_option synthInstance.maxSize 2048 in
def Tickets:NSA.Obj.{1}:=Transfer.Prog.readType ((_:PUnit.{1})×Frame) (fun ρ=>Inv.Palette.Ticket (ρ.2).toPalette) (Transfer.Prog.push PUnit.{1} (fun ρ=>Frame) (fixed Frame) Transfer.Prog.empty (z.2))
set_option synthInstance.maxSize 2048 in
def Needs (t:z.Tickets):Prop:=
 Transfer.Prog.readProp ((ρ:(_:PUnit.{1})×Frame)×Inv.Palette.Ticket (ρ.2).toPalette) (fun ρ=>Requested ((ρ.1).2).book (ρ.2)) (Transfer.Prog.push ((_:PUnit.{1})×Frame) (fun ρ=>Inv.Palette.Ticket
  (ρ.2).toPalette) (Tickets z) (Transfer.Prog.push PUnit.{1} (fun ρ=>Frame) (fixed Frame) Transfer.Prog.empty (z.2)) t)
set_option synthInstance.maxSize 2048 in
def Done (t:z.Tickets) (w:Oracle.Worlds):Prop:=
 Transfer.Prog.readProp ((ρ:(_:(_:PUnit.{1})×Frame)×Oracle.World)×Inv.Palette.Ticket ((ρ.1).2).toPalette) (fun ρ=>Inv.Palette.Holds (((ρ.1).1).2).extra
  ((((ρ.1).1).2).reader.table ((ρ.1).2)) ((((ρ.1).1).2).reader.fee ((ρ.1).2)) (ρ.2)) (Transfer.Prog.push ((_:(_:PUnit.{1})×Frame)×Oracle.World) (fun ρ=>
  Inv.Palette.Ticket ((ρ.1).2).toPalette) (Tickets z) (Transfer.Prog.push ((_:PUnit.{1})×Frame) (fun ρ=>Oracle.World) Oracle.Worlds (Transfer.Prog.push PUnit.{1} (fun ρ=>Frame) (fixed Frame) Transfer.Prog.empty
  (z.2)) w) t)
set_option synthInstance.maxSize 2048 in
def Good (w:Oracle.Worlds):Prop:=
 Transfer.Prog.readProp ((_:(_:PUnit.{1})×Frame)×Oracle.World) (fun ρ=>Frame.Good ((ρ.1).2) (ρ.2)) (Transfer.Prog.push ((_:PUnit.{1})×Frame) (fun ρ=>Oracle.World) Oracle.Worlds
  (Transfer.Prog.push PUnit.{1} (fun ρ=>Frame) (fixed Frame) Transfer.Prog.empty (z.2)) w)
set_option synthInstance.maxSize 2048 in
def emptyTicket:z.Tickets:=Transfer.Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>Inv.Palette.Ticket (ρ.2).toPalette) (fun ρ=>Inv.Palette.Ticket.menu (Frame.smallMenu (ρ.2))) (Transfer.Prog.push PUnit.{1} (fun ρ=>
 Frame) (fixed Frame) Transfer.Prog.empty (z.2)) (Tickets z)
  (zc (fun _=>zx z.f _ (zs Frame) (fun _ h=>zb (zf (zp zm h) (zt (zp zm h))))))
open ShelfModel Filter Transfer Lift
set_option maxHeartbeats 1100000 in
private theorem ticketWitness {j:Stage} {b:Hy ℝ} {B:Sample→ℕ}
  (hb:Rep j b (fun i=>(B i:ℝ))) (le:Oracle.width≤b)
  {a:Hy Oracle.Ticket} {X:Sample→Oracle.Ticket} (ha:Rep j a X)
  {w:Oracle.Worlds} {W:Sample→Oracle.World} (hw:Rep j w W)
  (h:Oracle.Good (Oracle.oneSet a) w):
  ∀ᶠ i in base j,(W i).card≤B i∧X i∈W i:=by
 have hc:=(ple (Oracle.card_rep hw) hb).mp (h.1.trans le)
 have hs:=(Oracle.subSet_rep (rep_map (fun x:Oracle.Ticket=>({x}:Oracle.World)) ha) hw).mp h.2
 filter_upwards [hc,hs] with i r s
 exact ⟨Nat.cast_le.mp r,Finset.singleton_subset_iff.mp s⟩
open Transfer.Prog
private theorem ticketsRep {j:Stage} {F:Sample→Frame} (hf:Rep j z.f F):
  Rep j z.Tickets (fun i=>Inv.Palette.Ticket (F i).toPalette):=
 zt (zp zm hf)
private theorem needsRep {j:Stage} {F:Sample→Frame} (hf:Rep j z.f F)
  {t:z.Tickets} {T: ∀i,Inv.Palette.Ticket (F i).toPalette} (ht:Rep j t T):
  Tr j (z.Needs t) (fun i=>Requested (F i).book (T i)):=
 tr_readProp _ _ _ _ (zp (zp zm hf) ht)
private theorem doneRep {j:Stage} {F:Sample→Frame} (hf:Rep j z.f F)
  {t:z.Tickets} {T: ∀i,Inv.Palette.Ticket (F i).toPalette} (ht:Rep j t T)
  {w:Oracle.Worlds} {W:Sample→Oracle.World} (hw:Rep j w W):
  Tr j (z.Done t w) (fun i=>Inv.Palette.Holds (F i).extra
    ((F i).reader.table (W i)) ((F i).reader.fee (W i)) (T i)):=
 tr_readProp _ _ _ _ (zp (zp (zp zm hf) hw) ht)
private theorem emptyRep {j:Stage} {F:Sample→Frame} (hf:Rep j z.f F):
  Rep j z.emptyTicket (fun i=>Inv.Palette.Ticket.menu (F i).smallMenu):=
 zr (zp zm hf)
set_option synthInstance.maxSize 2048 in
theorem good_iff (w:Oracle.Worlds):
  z.Good w↔z.Done z.emptyTicket w:=by
 obtain ⟨j,F,W,hf,hw⟩:=pair_rep_hy z.f w
 have g:Tr j (z.Good w) (fun i=>Frame.Good (F i) (W i)):=
  tr_readProp _ _ _ _ (zp (zp zm hf) hw)
 exact Iff.trans g (Iff.symm (z.doneRep hf (z.emptyRep hf) hw))
set_option synthInstance.maxSize 2048 in
theorem needs_empty:z.Needs z.emptyTicket:=by
 obtain ⟨j,F,hf⟩:=exists_rep_hy z.f
 exact (z.needsRep hf (z.emptyRep hf)).mpr (Eventually.of_forall fun _=>by trivial)
variable (ω:Oracle.Eye)
set_option synthInstance.maxSize 2048 in
theorem honored {t} (ht:z.Needs t):
  ∃s,Oracle.Fits s∧ ∀w,Oracle.Good s w→z.Done t w:=by
 obtain ⟨j,F,hf⟩:=exists_rep_hy z.f
 obtain ⟨r,T,hT⟩:=(z.ticketsRep hf).exists_rep t
 obtain ⟨k,_,H⟩:=reindex_of_eventually ((z.needsRep (hf.reidx r) hT).mp ht)
 choose X hX using fun i=>(F (r (k i))).reader.honors (T (k i)) (H i)
 obtain ⟨a,ha⟩:=(rep_std k.stage Oracle.Ticket).exists_represented X
 refine ⟨_,Oracle.fits_singleton a,fun w hw=> ?_⟩
 obtain ⟨l,W,hW⟩:=(rep_std k.stage Oracle.World).exists_rep w
 have u:=((hf.reidx r).reidx k).reidx l
 apply (z.doneRep u ((hT.reidx k).reidx l) hW).mpr
 have v:=ticketWitness (B:=fun i=>(F (r (k (l i)))).s.M)
  (rep_map (fun f:Frame=>(f.s.M:ℝ)) u) z.width (ha.reidx l) hW hw
 exact v.mono fun i m=>hX (l i) (W i) m.1 m.2
variable {f g:Oracle.Read}
private theorem largeBound {G:Scale} {x y:fixed ℝ} (h:G.Mod x)
  (hy:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much G.v 1 y) (p:0≤y):x≤y:=
 le_of_not_gt fun k=>hy (Grow.trans (Grow.of_abs_le (by
  rw [abs_of_nonneg p,abs_of_nonneg (p.trans k.le)]
  exact k.le)) h)
private theorem largeOne {G:Scale} {x y:fixed ℝ} (p:0≤x)
  (b:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much G.v 1 x) (h:x≤y):1≤y:=
 (largeBound G.mod_one b p).trans h
private theorem optInv {G:Scale} {M x y:fixed ℝ}
  (hM:0<M) (hu:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much G.v 1 M)
  (p:x-M⁻¹<y):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE G.v x y:=by
 intro b
 have le: |max (x-y) 0| ≤ |M⁻¹| :=by
  rw [abs_of_nonneg (le_max_right ..),abs_of_pos (inv_pos.mpr hM)]
  exact max_le (by linarith) (inv_pos.mpr hM).le
 have v:Grow G.v 1 M⁻¹:=Grow.trans b (Grow.of_abs_le le)
 apply hu
 simpa [hM.ne'] using Grow.mul v (Grow.refl (g:=G.v) M)
private theorem minusOpt {G:Scale} {x y:fixed ℝ}
  (u:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE G.v (-x) (-y)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE G.v y x:=by
 unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE at*
 rwa [show-x- -y=y-x by ring] at u
set_option synthInstance.maxSize 2048 in
theorem optimistic_on {t} (ht:z.Needs t) (hf:Oracle.Bounded f):
  ∃w,z.Done t w∧(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (ω.eval f) (f w)):=by
 obtain ⟨s,hs,g⟩:=z.honored ht
 have hpos:0<z.M:=zero_lt_one.trans_le (largeOne (G:=z.G) z.g_size.1 z.g_large z.g_size.2.2)
 let c:=ω.eval f-z.M⁻¹
 have: ∃w,z.Done t w∧c< f w:=by
  by_contra! b
  have u:=ω.eval_mono_on z.ready hs hf (Oracle.bounded_const c) (fun w h=>by
   rw [iconst_apply];exact b w (g w h))
  rw [Oracle.Observer.eval_const] at u
  dsimp [c] at u
  exact (sub_lt_self _ (inv_pos.mpr ‹_›)).not_ge u
 obtain ⟨w,h,j⟩:=this
 dsimp [c] at j
 have bound: |z.Gbig| ≤ |z.M| :=by
  rw [abs_of_nonneg z.g_size.1,abs_of_pos hpos]
  exact z.g_size.2.2
 exact ⟨w,h,optInv (G:=z.G) hpos (fun k=>z.g_large (Grow.trans (Grow.of_abs_le bound) k)) j⟩
set_option synthInstance.maxSize 2048 in
theorem eval_on {t} (ht:z.Needs t)
  (hf:Oracle.Bounded f) (hg:Oracle.Bounded g)
  (h: ∀w,z.Done t w→(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (f w) (g w))):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (ω.eval f) (ω.eval g)):=by
 obtain ⟨w,d,l⟩:=z.optimistic_on ω ht (hf.sub hg)
 rw [Oracle.Observer.eval_sub,Arr.sub_apply] at l
 exact almost_shift l (h w d) (by ring)
set_option synthInstance.maxSize 2048 in
theorem eval_mono (hf:Oracle.Bounded f) (hg:Oracle.Bounded g)
  (h: ∀w,z.Good w→(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (f w) (g w))):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (ω.eval f) (ω.eval g)):=
 z.eval_on ω z.needs_empty hf hg fun w d=>h w ((z.good_iff w).mpr d)
set_option synthInstance.maxSize 2048 in
theorem optimistic (hf:Oracle.Bounded f):
  ∃w,z.Good w∧(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (ω.eval f) (f w)):=by
 obtain ⟨w,d,u⟩:=z.optimistic_on ω z.needs_empty hf
 exact ⟨_,(z.good_iff w).mpr d,u⟩
set_option synthInstance.maxSize 2048 in
theorem pessimistic (hf:Oracle.Bounded f):
  ∃w,z.Good w∧(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (f w) (ω.eval f)):=by
 obtain ⟨w,d,u⟩:=z.optimistic ω hf.neg
 rw [Oracle.Observer.eval_neg,Arr.neg_apply] at u
 exact ⟨_,d,minusOpt (G:=z.G) u⟩
set_option synthInstance.maxSize 2048 in
theorem eval_le (hf:Oracle.Bounded f) {c}
  (h: ∀w,z.Good w→(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (f w) c)):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (ω.eval f) c):=by
 obtain ⟨w,d,u⟩:=z.optimistic ω hf
 exact AlmostLE.trans u (h w d)
set_option synthInstance.maxSize 2048 in
theorem le_eval (hf:Oracle.Bounded f) {c}
  (h: ∀w,z.Good w→(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v c (f w))):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v c (ω.eval f)):=by
 obtain ⟨w,d,u⟩:=z.pessimistic ω hf
 exact AlmostLE.trans (h w d) u
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
namespace Aperture
set_option synthInstance.maxSize 2048 in
def Backlit (r:Aperture) (z:Station) (g:Scale) (s:Slot):=
 r.Fits z s∧g≤z.u∧g.Mod r.w∧g.Mod r.h∧
 (pinEq g.v s.mu (r.w*r.mass))
variable {z:Station} {g f:Scale} {r:Aperture} {s:Slot}
set_option synthInstance.maxSize 2048 in
private theorem placeFin37 (a q p:ℝ) (h:0<a∧0<q∧1<p):
  ∃k:ℤ,a*p^k≤q∧q≤a*p^k*p∧0<p^k:=by
 obtain ⟨ha,hq,hp⟩:=h
 obtain ⟨k,h₁,h₂⟩:=exists_mem_Ico_zpow (div_pos hq ha) hp
 refine ⟨k,(le_div_iff₀' ha).mp h₁, ?_,zpow_pos (zero_lt_one.trans hp) _⟩
 simpa only [zpow_add_one₀ (zero_lt_one.trans hp).ne',mul_assoc]
  using (div_le_iff₀' ha).mp h₂.le
set_option synthInstance.maxSize 2048 in
private def slotKey37 (b:ℝ×ℝ) (p:ℝ):ℤ:=
 if h:0<b.1∧0<b.2∧1<p then Classical.choose (placeFin37 b.1 b.2 p h) else 0
private theorem place (a q p:(fixed ℝ)) (ha:0<a) (hq:0<q) (hp:1< p):
  ∃k:(fixed ℤ),a*p^k≤q∧q≤a*p^k*p∧0< p^k:=by
 refine ⟨Lift.map₂ slotKey37 (Lift.map₂ Prod.mk a q) p,?_⟩
 revert ha hq hp
 refine (ask (ad (ad (ad sx a) q) p) _).use ?_
 rintro ⟨⟨⟨_,a⟩,q⟩,p⟩ ha hq hp
 have h:0<a∧0<q∧1<p:=⟨ha,hq,hp⟩
 simpa only [slotKey37,dif_pos h] using Classical.choose_spec (placeFin37 a q p h)
set_option maxHeartbeats 850000 in
theorem OK.backlight (h:r.OK z) (gf:g< f) (fu:f≤z.u)
   (pm:g.Mod r.p.num) (wm:g.Mod r.w) (wn: ¬g.Tiny r.w)
   (hm:g.Mod r.h) (rm: ¬g.Tiny r.mass) (narrow:r.b≤2*r.a):
   ∃s:Slot,s.Good f∧r.Backlit z g s:=by
 obtain ⟨k,low,high,pos⟩:=place r.a f.v⁻¹ r.p.num h.pos (inv_pos.mpr f.v_pos) (one_lt_two.trans_le r.p.num_two_le)
 have ab:r.a<r.b:=by
   apply h.le.lt_of_ne
   intro e
   apply rm
   rw [Aperture.mass, ←e,div_self h.pos.ne']
   have:hlog 1=0:=by refine (ask sx _).use ?_;exact fun _=>Real.log_one
   rw [this]
   simpa using g.tiny_zero
 have wp:0<r.w:=h.width.1.lt_of_ne (fun e=>wn (e ▸ g.tiny_zero))
 have hp:0≤r.h:=h.2.2.2.2.2.2.1
 let I:=HB.mk (r.a*r.p.num^k) (r.b*r.p.num^k)
   (mul_pos h.pos pos) (mul_lt_mul_of_pos_right ab pos)
 let s:=Slot.mk I ((r.w+r.h*I.b)/r.p.log)
   (div_pos (add_pos_of_pos_of_nonneg wp (mul_nonneg hp I.b_pos.le)) r.p.log_pos)
   (by simp only [I,HB.a_mk,HB.b_mk];rw [←mul_assoc];exact mul_le_mul_of_nonneg_right narrow pos.le)
 have sa:s.a=r.a*r.p.num^k:=by simp [Slot.a,s,I]
 have sb:s.b=r.b*r.p.num^k:=by simp [Slot.b,s,I]
 have al:r.Aligned s:=⟨k,sa,sb⟩
 have eq:s.t=(r.w+r.h*s.b)/r.p.log:=by simp [s,Slot.b]
 rw [←sa] at low high
 have l:=r.p.log_pos
 have ml:g.Mod r.p.log:=pm.of_between l.le r.p.log_bounds.2
 have il:g.Mod r.p.log⁻¹:=by
   apply (B35.twoMod g).of_between (inv_pos.mpr l).le
   rw [inv_le_comm₀ l zero_lt_two,←one_div]
   exact r.p.log_bounds.1
 have mm:g.Mod r.mass:=g.mod_one.of_between h.mass.1 h.mass.2
 have sm:g.Tiny s.a:=Grow.trans_much (Grow.of_abs_le (by
   rw [abs_of_pos s.a_pos,abs_of_pos (inv_pos.mpr f.v_pos)];exact low)) (B35.bigInv (Scale.lt_def.mp gf))
 have bm:g.Tiny s.b:=Grow.trans_much (Grow.of_abs_le (by
   rw [abs_of_pos s.b_pos,abs_of_pos (mul_pos s.a_pos zero_lt_two),mul_comm];exact s.b_le))
   (sm.mul_mod (B35.twoMod g))
 have tm:g.Mod s.t:=by
   rw [eq,div_eq_mul_inv]
   exact (wm.add (hm.mul bm.mod)).mul il
 have ia:f.Mod s.a⁻¹:=by
   apply ((B35.selfMod f).mul (pm.mono gf.le)).of_between (inv_pos.mpr s.a_pos).le
   rw [←one_div,div_le_iff₀ s.a_pos]
   rw [←one_div,div_le_iff₀ f.v_pos] at high
   exact high.trans_eq (by ring)
 have it:g.Mod s.t⁻¹:=by
   apply (ml.mul (Scale.mod_inv_of_nontiny wn)).of_between (inv_pos.mpr s.t_pos).le
   rw [←one_div,div_le_iff₀ s.t_pos,eq]
   have p:=wp;have v:=mul_nonneg hp s.b_pos.le
   field_simp
   linarith
 have ie:g.Mod s.ell⁻¹:=by
   have m:=(Scale.mod_inv_of_nontiny rm).mul il
   rw [al.mass,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm r.p.log,mul_assoc,mul_inv_cancel₀ l.ne',mul_one] at m
   exact m
 have good:s.Good f:=⟨⟨sm.mod.mono gf.le,ia,tm.mono gf.le⟩,it.mono gf.le,ie.mono gf.le⟩
 refine ⟨s,good,⟨h,z.live (Slot.later35 good.1 fu),al, ?_⟩,gf.le.trans fu,wm,hm, ?_⟩
 · rw [eq,div_mul_cancel₀ _ l.ne']
 · rw [Slot.mu,eq,al.mass]
   change g.Tiny _
   rw [show (r.w+r.h*s.b)/r.p.log*s.ell-r.w*(s.ell/r.p.log)=s.b*r.h*r.mass by
    rw [al.mass];ring]
   exact (bm.mul_mod hm).mul_mod mm
namespace Backlit
set_option synthInstance.maxSize 2048 in
theorem fits (h:r.Backlit z g s):r.Fits z s:=h.1
set_option synthInstance.maxSize 2048 in
theorem crop (h:r.Backlit z g s) {t} (t0:0≤ t) (tr:t≤r.h):
  (r.crop r.w t).Backlit z g s:=by
 have c:r.CanTrim z r.w t:=⟨h.1.1,h.1.1.width.1,le_rfl,t0,tr⟩
 have m:g.Mod t:=h.2.2.2.1.of_between t0 tr
 exact ⟨c.crop_fits h.1,h.2.1,h.2.2.1,m,h.2.2.2.2⟩
set_option synthInstance.maxSize 2048 in
theorem dim (h:r.Backlit z g s):
  (pinEq (z.G.res g.v) ((r.chamber z).dim) (r.depth z*(z.X s).dim)):=by
 have hmb:=h.fits.ok.mass
 rw [h.fits.ok.dim,h.fits.ok.depth,z.dim_X h.fits.live]
 obtain ⟨-,gu,wm,hm,e⟩:=h
 have u:=gu.trans z.ug35
 have v:=wm.mul (g.mod_one.of_between hmb.1 hmb.2)
 have m:=B35.approx e v
 rw [←Scale.res_mul (hm.mono u) (m.mono u)]
 apply (C38.same u).mpr
 have a:=Scale.res_approx ((hm.mul v).mono u)
 have b:=Scale.res_approx ((hm.mul m).mono u)
 have w:=AlmostEq.mul_left e hm
 exact AlmostEq.trans (AlmostEq.symm (AlmostLE.antisymm (B35.left u a) (B35.right u a)))
  (AlmostEq.trans (AlmostEq.symm w) (AlmostLE.antisymm (B35.left u b) (B35.right u b)))
set_option synthInstance.maxSize 2048 in
private lemma capDim37 {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {a b x y g:K} (h:pinEq g a b) (l:x≤y) (u:a-x≤b-y):pinEq g x y:=by
 have e:|x-y|≤|a-b|:=by
  rw [abs_of_nonpos (sub_nonpos.mpr l)]
  exact le_trans (by linarith only [u]: -(x-y)≤ -(a-b)) (neg_le_abs _)
 exact Grow.trans_much (Grow.of_abs_le e) h
set_option maxHeartbeats 510000 in
theorem φCut_dim (h:r.Backlit z g s) (U):
  (pinEq (z.G.res g.v) ((r.φCut z s U).dim) (r.depth z*U.dim)):=by
 have x:=h.fits.φCut_leak U ⊥
 have y:=h.fits.φCut_leak ⊤ U
 have top:r.φCut z s ⊤ = ⊤ :=h.fits.φMap.top
 have bot:r.φCut z s ⊥ = ⊥ :=h.fits.φMap.bot
 rw [top,Obj.Sub.top_leak,Obj.Sub.top_leak] at y
 rw [bot,Obj.Sub.leak_bot,Obj.Sub.leak_bot] at x
 rw [mul_sub] at y
 exact capDim37 h.dim x y
end Backlit
end Aperture
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
namespace Prism
variable {L H u v:Slot} {P ξ:(fixed ℝ)} {p:HPrime}
namespace Dilates
variable (d:Dilates u v P)
include d
set_option synthInstance.maxSize 2048 in
theorem scale:v.a/u.a=P:=by rw [d.1,mul_div_cancel_right₀ _ u.a_pos.ne']
set_option synthInstance.maxSize 2048 in
theorem pos:0<P:=d.scale ▸ div_pos v.a_pos u.a_pos
set_option synthInstance.maxSize 2048 in
theorem ratio:v.b/v.a=u.b/u.a:=by
 rw [d.2.1,d.1,mul_div_mul_left _ _ d.pos.ne']
set_option synthInstance.maxSize 2048 in
theorem ell:v.ell=u.ell:=by
 have h:=d.ratio
 revert h
 refine (ask (ad (ad sx v) u) _).use ?_
 rintro ⟨⟨_,v⟩,u⟩ h
 exact congrArg Real.log h
set_option synthInstance.maxSize 2048 in
theorem mu:v.mu=P*u.mu:=by rw [Slot.mu,d.ell,d.2.2,mul_assoc,Slot.mu]
set_option synthInstance.maxSize 2048 in
theorem nu:v.nu=u.nu:=by
 rw [Slot.nu,d.1,d.2.1,d.2.2,Slot.nu]
 field_simp [d.pos.ne']
end Dilates
namespace Cell
variable (c:Cell ξ L H u v)
include c
set_option synthInstance.maxSize 2048 in
theorem left:u.RadSub L:=c.1
set_option synthInstance.maxSize 2048 in
theorem right:v.RadSub H:=c.2.1
set_option synthInstance.maxSize 2048 in
theorem lo:ξ≤u.ell:=c.2.2.1
set_option synthInstance.maxSize 2048 in
theorem hi:u.ell≤2*ξ:=c.2.2.2.1
set_option synthInstance.maxSize 2048 in
theorem ratio:Dilates u v (H.a/L.a):=c.2.2.2.2
set_option synthInstance.maxSize 2048 in
theorem dilates (d:Dilates L H P):Dilates u v P:=d.scale ▸ c.ratio
set_option synthInstance.maxSize 2048 in
theorem ell:v.ell=u.ell:=c.ratio.ell
set_option synthInstance.maxSize 2048 in
theorem bond (d:Bond p L H):Bond p u v:=by
 obtain ⟨k,b,e⟩:=d
 exact ⟨k,b,c.dilates e⟩
end Cell
namespace Bond
variable (b:Bond p u v)
include b
set_option synthInstance.maxSize 2048 in
theorem ratio:Dilates u v (v.a/u.a):=by
 obtain ⟨k,-,d⟩:=b
 rw [d.scale];exact d
set_option synthInstance.maxSize 2048 in
theorem le:u.a≤v.a:=by
 obtain ⟨k,o,d⟩:=b
 rw [d.1];exact le_mul_of_one_le_left u.a_pos.le o
set_option synthInstance.maxSize 2048 in
omit b in
private theorem ofNat (p:HPrime) (k:(fixed ℤ)) (e:1≤ p.num^k):
  ∃i:(fixed ℕ),p.num^k= p.num^i:=by
 have h:1< p.num:=one_lt_two.trans_le p.num_two_le
 refine ⟨Lift.map Int.toNat k,?_⟩
 revert e h
 refine (ask (ad (ad sx p.num) k) _).use ?_
 rintro ⟨⟨_,p⟩,k⟩ e h
 have z:0≤k:=(zpow_right_strictMono₀ h).le_iff_le.mp (by rwa [zpow_zero])
 change p^k=p^k.toNat
 rw [←zpow_natCast,Int.toNat_of_nonneg z]
set_option synthInstance.maxSize 2048 in
theorem characterized:
  ∃k:(fixed ℕ),Dilates u v (p.num^k):=by
 obtain ⟨k,o,d⟩:=b
 obtain ⟨i,e⟩:=ofNat p k o
 exact ⟨i,e ▸ d⟩
set_option synthInstance.maxSize 2048 in
omit b in
theorem create {k:(fixed ℕ)} (d:Dilates u v (p.num^k)):Bond p u v:=by
 have e:p.num^(k:(fixed ℤ))= p.num^k:=by
  refine (ask (ad (ad sx p.num) k) _).use ?_
  rintro ⟨⟨_,p⟩,k⟩;exact zpow_natCast ..
 refine ⟨k,?_,by simpa only [e]⟩
 rw [e]
 have a:1≤ p.num:=one_le_two.trans p.num_two_le
 revert a;refine (ask (ad (ad sx p.num) k) _).use ?_
 rintro ⟨⟨_,p⟩,k⟩ a;exact one_le_pow₀ a
variable {z:Station}
set_option synthInstance.maxSize 2048 in
theorem pairing (lt:u.a<v.a) (lo:z.Live u) (hi:z.Live v) (hp:z.Has p):
  ∃k,z.Pairing u v p k:=by
 obtain ⟨k,d⟩:=b.characterized
 refine ⟨k,lo,hi,hp,?_,d.1,d.2.1⟩
 by_contra! hk
 have a:p.num^k=1:=by
  revert hk;refine (ask (ad (ad sx p.num) k) _).use ?_
  rintro ⟨⟨_,p⟩,k⟩ hk
  rw [Nat.eq_zero_of_le_zero hk,pow_zero]
 rw [d.1,a,one_mul] at lt
 exact lt.false
set_option synthInstance.maxSize 2048 in
theorem fits {w:(fixed ℝ)} (wp:0≤w) (cap:w≤u.t*p.log)
   (lo:z.Live u) (hi:z.Live v) (hp:z.Has p)
   (wbar:w≤z.d.v^4) (hbar:(u.t*p.log-w)/u.b≤z.bar):
   (aperture p w u).Fits z u∧(aperture p w u).Fits z v:=by
 have band:u.b≤u.a*p.num:=by
   rw [mul_comm];exact u.b_le.trans
     (mul_le_mul_of_nonneg_right p.num_two_le u.a_pos.le)
 have ok:(aperture p w u).OK z:=
   ⟨hp,u.a_pos,u.lt.le,band,wp,wbar,
     div_nonneg (sub_nonneg.mpr cap) u.b_pos.le,hbar⟩
 have p0:p.num^(0:(fixed ℤ))=1:=by
   refine (ask (ad sx p.num) _).use ?_
   rintro ⟨_,p⟩;exact zpow_zero _
 obtain ⟨k,o,d⟩:=b
 have eq:w+(aperture p w u).h*u.b=u.t*p.log:=by
   dsimp only [aperture]
   rw [div_mul_cancel₀ _ u.b_pos.ne']
   ring
 refine ⟨⟨ok,lo,⟨0,?_,?_⟩,eq.le⟩,⟨ok,hi,⟨k,?_,?_⟩,?_⟩⟩
 · simp [aperture,p0]
 · simp [aperture,p0]
 · rw [d.1,mul_comm];rfl
 · rw [d.2.1,mul_comm];rfl
 · rw [d.2.1,d.2.2,mul_assoc]
   change w+(aperture p w u).h*_≤ p.num^k*(u.t*p.log)
   rw [←eq,mul_add,mul_left_comm (p.num^k) (aperture p w u).h]
   exact add_le_add (le_mul_of_one_le_left wp o) le_rfl
end Bond
end Prism
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open NSA.Transfer.Prog
namespace Station
open Params Chassis Sheets Plates Trial Factory
set_option synthInstance.maxSize 2048 in
def Radix (z:Station) (p:HPrime) (w y x:(fixed ℝ)):=
 z.Has p∧z.Width w∧z.Width y∧x=w+y
variable {z:Station} {p:HPrime} {w y x:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
def shiftCode (z:Station) (p:HPrime) (w:(fixed ℝ)):=z.powMat p (z.step p w)
set_option synthInstance.maxSize 2048 in
theorem legal_shiftCode:Legal z.shiftCode:=by
 refine legal_fun fun _ P b=>plot_fun fun I r W h=>?_
 have m:=b.reindex r
 have l:=Lift.plot_map Real.log (Lift.plot_map (fun i:ℕ=>(i:ℝ))
   (Lift.plot_map (fun p:Nat.Primes=>p.val) m))
 have st:Plot (fun i=>z.step (P (r i)) (W i)):=by
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) l) h)
 have n:=Lift.plot_map (fun i:ℕ=>(i:ℤ)) st
 have q:Plot (fun i=>z.k.primePow (P (r i)) (z.step (P (r i)) (W i))):=by
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) m) n)
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) q) (legal_auto _ _))
namespace Radix
variable (r:z.Radix p w y x)
include r
set_option synthInstance.maxSize 2048 in
theorem has:z.Has p:=r.1
set_option synthInstance.maxSize 2048 in
theorem head:z.Width w:=r.2.1
set_option synthInstance.maxSize 2048 in
theorem tail:z.Width y:=r.2.2.1
set_option synthInstance.maxSize 2048 in
theorem sum:x=w+y:=r.2.2.2
set_option synthInstance.maxSize 2048 in
theorem width:z.Width x:=by
 rw [r.sum];exact ⟨add_nonneg r.head.1 r.tail.1,r.head.2.add r.tail.2⟩
set_option synthInstance.maxSize 2048 in
theorem headPass:z.Pass w x 1:=r.head.pass r.width (AlmostLE.of_le (by rw [r.sum];exact le_add_of_nonneg_right r.tail.1))
set_option synthInstance.maxSize 2048 in
theorem tailPass:z.Pass y x (z.shiftCode p w):=
 ⟨r.tail,r.width,z.ok_powMat _ _,by
   rw [r.sum,add_comm w]
   exact AlmostLE.add (AlmostLE.refl y)
    ((AlmostLE.of_le (z.ht_powMat ..)).trans (AlmostEq.le (z.step_sharp r.has r.head.1)))⟩
set_option synthInstance.maxSize 2048 in
omit r in
theorem fullPow (z:Station) (p:HPrime) (e:(fixed ℤ)):z.Full (z.powMat p e):=by
 exact z.full_turn p e
set_option synthInstance.maxSize 2048 in
theorem copair:((z.vx w x 1).copair (z.vx y x (z.shiftCode p w))).Bijective:=by
 rw [shiftCode,z.powMat_ofNat]
 apply z.vx_radix r.head r.tail r.width _ (by rw [r.sum];exact AlmostEq.refl _)
 · rw [z.logSize_power]
   exact z.step_sharp r.has r.head.1
 · generalize z.step p w=e
   refine (ask (ad (ad sx p) e) _).use ?_
   rintro ⟨⟨_,p⟩,e⟩
   exact pow_pos p.prop.pos _
set_option synthInstance.maxSize 2048 in
theorem tail_injective:(z.vx y x (z.shiftCode p w)).Injective:=by
 intro s u v eq
 have:=r.copair.1 (x:=HX.Obj.El.pair 0 u) (x' :=HX.Obj.El.pair 0 v) (by simp [eq])
 simpa using congrArg HX.Obj.El.snd this
set_option synthInstance.maxSize 2048 in
theorem tail_injective_hot (h):
  ((z.vy p y x (z.shiftCode p w)).bar h).Injective:=
 (z.vy_inj r.has r.tailPass r.tail_injective).quo_prefix h
  (z.free_Vy r.has r.tail) (z.free_Vy r.has r.width)
set_option synthInstance.maxSize 2048 in
theorem cut_head:(z.cut p x w).comp (z.vy p w x 1)=Hom.id _:=
 z.cut_vy r.has r.head r.width (AlmostLE.of_le (by rw [r.sum];exact le_add_of_nonneg_right r.tail.1))
set_option synthInstance.maxSize 2048 in
theorem cut_tail:(z.cut p x w).comp (z.vy p y x (z.shiftCode p w))=0:=
 z.cut_shift_zero r.has r.tail r.width (by
  rw [r.sum,add_comm w]
  exact AlmostLE.add (AlmostLE.refl y) (AlmostEq.le (z.step_sharp r.has r.head.1)))
  r.head (AlmostEq.le (AlmostEq.symm (z.step_sharp r.has r.head.1)))
variable {h:z.G.R}
set_option synthInstance.maxSize 2048 in
theorem cut_leak (hn:0≤h) (hb:h≤z.B) (U T):
  ((z.sec w).barRed p h U).leak (((z.cut p x w).bar h).image ((z.sec x).barRed p h T))
   ≤h*((z.vx w x 1).image U).leak T:=by
 have a:=((z.sec_arrow r.headPass).spec r.has).barRed_leak hn hb U T
 apply le_trans _ a
 have e:=((z.cut p x w).bar h).leak_image_le
  (((z.vy p w x 1).bar h).image ((z.sec w).barRed p h U)) ((z.sec x).barRed p h T)
 rwa [←Hom.image_comp, ←Hom.bar_comp,r.cut_head,Hom.bar_id,Aperture.Screen.image_id] at e
set_option synthInstance.maxSize 2048 in
theorem cut_dim (hn:0≤h) (hb:h≤z.B) (T V):
  (((z.cut p x w).bar h).image ((z.sec x).barRed p h T)).dim
   ≤h*(T.dim-V.dim+((z.vx y x (z.shiftCode p w)).image V).leak T):=by
 let R:=((z.vy p y x (z.shiftCode p w)).bar h).image ((z.sec y).barRed p h V)
 have sub:R≤((z.cut p x w).bar h).ker:=by
  unfold R
  rw [←Hom.preimage_bot, ←Hom.image_le, ←Hom.image_comp,
   ←Hom.bar_comp,r.cut_tail,Hom.bar_zero]
  rw [Hom.image_le]
  intro i u hu
  simp
 rw [←Obj.Sub.leak_bot,Hom.leak_image,Hom.preimage_bot]
 apply (Obj.Sub.leak_anti_right _ sub).trans
 have a:=((z.sec_arrow r.tailPass).spec r.has).barRed_leak hn hb V T
 have rd:R.dim=h*V.dim:=
  ((r.tail_injective_hot h).dim_image _).trans ((z.sec y).barRed_free r.has hn hb V).dim
 rw [Obj.Sub.leak_eq,rd,sup_comm]
 change R.leak _≤_ at a
 rw [Obj.Sub.leak_eq,((z.sec x).barRed_free r.has hn hb T).dim] at a
 rw [mul_add,mul_sub]
 nlinarith [a]
end Radix
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pinMuch
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Prism.Reel
open Filter
open scoped Whisk
variable {z:Station}
variable {p:HPrime} {s:Reel z p} {l h:Side z} {ε ξ η c:(fixed ℝ)}
open HX.Obj
private lemma div37 {I:Probe} {G:Scale} {x:I→G.R} (a:Plot x) (y:G.R):
  Plot (fun i=>x i/y):=by
 simp only [div_eq_mul_inv]
 exact (Scale.legal_mul.map a).app (legal_all _).plot
private lemma eq37 {I:Probe} {G:Scale} (hg:⊥<G) {x:I→G.R} (a:Plot x):
  Plot (fun i=>Whisk.Test.mk (fun q=>OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq q (x i).val 0)):=by
 simp only [Whisk.Test.mk_eq]
 have b:=(Whisk.legal_res hg).map a
 have c:=Whisk.legal_flake.map (legal_auto (0:Hy ℝ) I)
 exact (Whisk.Test.legal_both.map ((Whisk.Test.legal_le.map b).app c)).app ((Whisk.Test.legal_le.map c).app b)
private lemma le37 {I:Probe} {G:Scale} (hg:⊥<G) {x:I→G.R} {y:I→Hy ℝ} (a:Plot x) (b:Plot y):
  Plot (fun i=>Whisk.Test.mk (fun q=>OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE q (x i).val (y i))):=by
 simp only [Whisk.Test.mk_le]
 exact (Whisk.Test.legal_le.map ((Whisk.legal_res hg).map a)).app (Whisk.legal_flake.map b)
private lemma both37 {I:Probe} {x y:I→Hy ℝ→Prop}
  (a:Plot (fun i=>Whisk.Test.mk (x i))) (b:Plot (fun i=>Whisk.Test.mk (y i))):
  Plot (fun i=>Whisk.Test.mk (fun q=>x i q∧y i q)):=by
 simp only [Whisk.Test.mk_and]
 exact (Whisk.Test.legal_both.map a).app b
set_option maxHeartbeats 1300000 in
private lemma side37 {I:Probe} (e:Side z) (ε:Hy ℝ) {u:I→Slot} {r:I→Aperture}
  {X C:∀i,((r i).chamber z).Flag} (a:Plot u) (b:Plot r) (x:Plot X) (c:Plot C):
  Plot (fun i=>Whisk.Test.mk (fun q=>e.Test q ε (r i) (u i) (X i) (C i))):=by
 have hg:⊥<z.G:=lt_of_le_of_lt bot_le z.rG
 have t:=(Aperture.legal_chamber z).map b
 have d:=z.legal_X.map a
 have l:=e.legal_base.map a
 have k:=e.legal_vote.map a
 have v:=(e.legal_castVote.map b).app a
 have h:=Scale.legal_pow (G:=z.G) 2
 let w:=z.G.res ε
 have a1:=eq37 hg (div37 ((Scale.legal_sub.map ((Flag.legal_ntr.map d).app k)).app
  ((Flag.legal_ntr.map d).app l)) w)
 have a2:=eq37 hg (div37 ((Scale.legal_sub.map ((Flag.legal_ntr.map t).app c)).app
  ((Flag.legal_ntr.map t).app x)) w)
 have pl:=PV.log (PV.castN (Lift.plot_map (fun q:Nat.Primes=>q.val) (Aperture.legal_p.map b)))
 have a3:=le37 hg (div37 ((((Flag.legal_nowe.map t).app v).app c).app (legal_auto (0:z.G.R) I)) w)
  (PV.mul (legal_auto (e.d/ε) I) (PV.div (Aperture.legal_w.map b) (PV.mul (Lift.plot_map Stamp.t a) pl)))
 have a4:=eq37 hg (div37 ((((Flag.legal_ntail.map t).app x).app c).app (legal_auto (-e.ρ) I)) w)
 have a5:=eq37 hg (div37 ((((Flag.legal_ntail.map t).app c).app x).app (legal_auto (-e.ρ) I)) w)
 have a6:=le37 hg (div37 ((Scale.legal_sub.map (h.map (((Flag.legal_nd.map d).app l).app k))).app
  (h.map (((Flag.legal_nd.map t).app x).app c))) (w^2)) (legal_auto (0:Hy ℝ) I)
 exact both37 a1 (both37 a2 (both37 a3 (both37 a4 (both37 a5 a6))))
set_option maxHeartbeats 1400000 in
private lemma tests37 {I:Probe} (l h:Side z) (ε η:Hy ℝ) {u v:I→Slot} {r:I→Aperture}
  {Y A B P:∀i,((r i).chamber z).Flag} (a:Plot u) (b:Plot v) (pr:Plot r)
  (y:Plot Y) (d:Plot A) (e:Plot B) (f:Plot P):
  Plot (fun i=>Whisk.Test.mk (fun q=>Tests l h q ε η (r i) (u i) (v i) (Y i) (A i) (B i) (P i))):=by
 have hg:⊥<z.G:=lt_of_le_of_lt bot_le z.rG
 have t:=(Aperture.legal_chamber z).map pr
 have g:=(((Flag.legal_seg.map t).app d).app e).app (legal_auto (mix l h) I)
 have j:=((Flag.legal_add.map t).app y).app f
 have pow:=Scale.legal_pow (G:=z.G) 2
 let k:=z.G.res (mix l h)
 have d1:=(Scale.legal_mul.map (legal_auto (1-k) I)).app (pow.map (((Flag.legal_nd.map t).app y).app d))
 have d2:=(Scale.legal_mul.map (legal_auto k I)).app (pow.map (((Flag.legal_nd.map t).app y).app e))
 have d3:=(Scale.legal_mul.map (legal_auto (k*(1-k)) I)).app (pow.map (((Flag.legal_nd.map t).app d).app e))
 have d4:=pow.map (((Flag.legal_nd.map t).app y).app g)
 have val:=(Scale.legal_sub.map ((Scale.legal_sub.map ((Scale.legal_add.map d1).app d2)).app d3)).app d4
 exact both37 (side37 l ε a pr y d) (both37 (side37 h ε b pr y e) (both37
  (eq37 hg (div37 val ((z.G.res ε)^2)))
  (le37 hg (div37 (((Flag.legal_nd.map t).app g).app j) (z.G.res ε))
    (legal_auto (η*min l.d h.d/ ε) I))))
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
theorem uniformize
  (d: ∀w,0<w→w≤c→(Grow 2 ε w)→s.Diagnostic l h 2 ε ξ η w):
  ∀ᶠ q in Swell, ∀w,0<w→w≤c→(Grow q ε w)→s.Diagnostic l h q ε ξ η w:=by
 unfold Diagnostic
 suffices ∀ᶠ q in Swell, ∀w u v,0<w→w≤c→(Grow q ε w)→
    Cell ξ l.s h.s u v→
     Tests l h q ε η (aperture p w u) u v (l.shot (aperture p w u) u)
      (s.A w u v) (s.B w u v) (s.P w u v) from
  this.mono (fun _ k w a b c u v=>k w u v a b c)
 apply swPair
 apply swPair
 apply swIntro
 intro f
 refine Whisk.overspill ?_ (fun i b c n=>d _ b c n _ _)
 rw [Whisk.Test.mk_all]
 apply (Whisk.Test.legal_all.app (legal_auto ShelfGrid)).app (legal_auto (inferInstance:Testable ShelfGrid)) |>.app
 simp only [Whisk.Test.mk_imp,Whisk.Test.neg_const,Whisk.Test.mk_ngrow,Whisk.Test.mk_much]
 refine legal_fun fun I i hi=>?_
 have x:=(legal_ieval_const f).map hi
 have w:=legal_ifst.map (legal_ifst.map x)
 have a:=legal_isnd.map (legal_ifst.map x)
 have b:=legal_isnd.map x
 have r:=((legal_aperture.map (legal_auto p I)).app w).app a
 have cel:=((((legal_cell.map (legal_auto ξ I)).app (legal_auto l.s I)).app (legal_auto h.s I)).app a).app b
 have pos:=legal_truth.map (Lift.plot_map (fun x:ℝ=>0<x) w)
 have le:=legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y) w (legal_auto c I))
 have y:=(l.legal_shot.map r).app a
 have ts:=tests37 l h ε η a b r y (((s.legalA.map w).app a).app b)
   (((s.legalB.map w).app a).app b) (((s.legalP.map w).app a).app b)
 have k:=(Whisk.Test.legal_either.map (Whisk.Test.legal_const.map (legal_not.map cel))).app ts
 have j:=(Whisk.Test.legal_either.map ((Whisk.Test.legal_much.map w).app (legal_auto ε I))).app k
 have g:=(Whisk.Test.legal_either.map (Whisk.Test.legal_const.map (legal_not.map le))).app j
 exact (Whisk.Test.legal_either.map (Whisk.Test.legal_const.map (legal_not.map pos))).app g
end Prism.Reel
namespace Prism
open Filter
variable {z:Station}
set_option synthInstance.maxSize 2048 in
def Illuminated (p:HPrime) (m:Scale) (l h:Side z) (q ε ξ η w:(fixed ℝ)):=
 ∃s:Reel z p,s.Diagnostic l h q ε ξ η w∧s.Safe m l h ξ w
set_option synthInstance.maxSize 2048 in
theorem Demonstrated.swell {p:HPrime} {m:Scale} {l h:Side z} {ε ξ η:(fixed ℝ)}
  (dem:Demonstrated p m l h ε ξ η)
  (hp:0< ε) (ht:(pinMuch 2 ε 1)) (hm:m.Mod ε⁻¹):
  ∀ᶠ q in Swell,Illuminated p m l h q ε ξ η (ε/q):=by
 obtain ⟨s,c,cpos,lo,d,safe⟩:=dem
 have hbot:⊥ < m:=by
  apply bot_lt_iff_ne_bot.mpr
  intro e
  subst m
  unfold Scale.Mod at hm
  rw [Scale.v_bot] at hm
  apply ht
  simpa [hp.ne'] using Grow.mul hm (Grow.refl ε)
 filter_upwards [swell_pos,swell_inf,swell_lt m hbot,Reel.uniformize d] with q qp qi qm ok
 have wp:=div_pos hp qp
 have mn:m.Mod q:=Grow.base_of_le (le_of_not_ge fun a=>qm (Grow.base_of_le a))
 have wm:m.Mod (ε/q)⁻¹:=by rw [inv_div,div_eq_mul_inv];exact mn.mul hm
 have g:Grow q ε (ε/q):=by
  have b:Grow q q 1:=Grow.base_of_le le_rfl
  simpa only [mul_comm q,div_mul_cancel₀ _ qp.ne',one_mul] using Grow.mul b (Grow.refl (ε/q))
 have wc:ε/q≤c:=by
  have r:Grow 2 (ε/c) 1:=by
   simpa only [div_eq_mul_inv,mul_inv_cancel₀ cpos.ne'] using Grow.mul lo (Grow.refl c⁻¹)
  have k: |ε/c| < |q| :=lt_of_not_ge fun a=>qi (Grow.trans (Grow.of_abs_le a) r)
  rw [abs_of_pos (div_pos hp cpos),abs_of_pos qp] at k
  exact (div_le_iff₀ qp).mpr (by rw [mul_comm];exact ((div_lt_iff₀ cpos).mp k).le)
 exact ⟨s,ok _ wp wc g,safe _ wp wc wm⟩
end Prism
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
open HX.Obj
set_option synthInstance.maxSize 2048 in
structure Twins {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} (g:Scale) (X Y:V.Flag):Prop where
 left:X.Fits g
 right:Y.Fits g
 tiny:g.Tiny (X.d₁ Y)
namespace Twins
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {g:Scale} {X Y Z W:V.Flag}
set_option synthInstance.maxSize 2048 in
theorem fine (h:Twins g X Y):g.Tiny (X.finePt.d₁ Y.finePt):=by
 rw [Flag.d₁_finePt];exact h.tiny
set_option synthInstance.maxSize 2048 in
theorem symm (h:Twins g X Y):Twins g Y X:=
 ⟨h.right,h.left,by rw [←Flag.d₁_finePt,Arena.Pt.d₁_comm];exact h.fine⟩
set_option synthInstance.maxSize 2048 in
theorem refl (x:X.Fits g):Twins g X X:=
 ⟨x,x,by rw [←Flag.d₁_finePt,Arena.Pt.d₁_self,Scale.R.val_zero];exact g.tiny_zero⟩
set_option synthInstance.maxSize 2048 in
theorem trans (h:Twins g X Y) (k:Twins g Y Z):Twins g X Z:=
 ⟨h.left,k.right,by
   rw [←Flag.d₁_finePt]
   apply D37.td _ (X.finePt.d₁_nonneg Z.finePt) (X.finePt.d₁_triangle Y.finePt Z.finePt)
   rw [Scale.R.val_add];exact h.fine.add k.fine⟩
set_option synthInstance.maxSize 2048 in
theorem of_cut (x:X.Fits g) (y:Y.Fits g)
   (e: ∀t,HX.EqAt (Scale.eye g G) (X.cut t) (Y.cut t)):Twins g X Y:=
 ⟨x,y,Flag.SoftVia.tiny_d₁ (.of_cut x y (by intro;rw [Aperture.Screen.image_id];exact (e _).1))
   (.of_cut y x (by intro;rw [Aperture.Screen.image_id];exact (e _).2))⟩
set_option synthInstance.maxSize 2048 in
theorem owe (h:Twins g X Y) (k:Twins g Z W) (a):
  (pinEq g.v ((X.owe Z a).val) ((Y.owe W a).val)):=by
 have v:=X.finePt.abs_owe_sub Z.finePt Y.finePt W.finePt a
 have r:=Scale.R.val_le.mpr v
 rw [Scale.R.val_abs,Scale.R.val_sub,Scale.R.val_add] at r
 exact (h.fine.add k.fine).entry24 r
open Trailing in
set_option synthInstance.maxSize 2048 in
theorem d_sq (h:Twins g X Y) (k:Twins g Z W):
  (pinEq g.v ((X.d Z^2).val) ((Y.d W^2).val)):=
 (trails_d h.left k.left).aeq (trails_d h.right k.right)
  (fun t _ _=>by
   rw [Scale.R.val_add,Scale.R.val_add]
   exact AlmostEq.add (h.owe k t) (k.owe h t))
end Twins
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
open HX.Obj
section
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z:C.Obj}
set_option synthInstance.maxSize 2048 in
structure Fork (f:CutMap Z X) (g:CutMap Z Y):Prop where
 dim (U):(f U).dim+(g U).dim=U.dim
namespace Fork
variable {f:CutMap Z X} {g:CutMap Z Y} (h:Fork f g) (U V:Z.Flag)
include h
set_option synthInstance.maxSize 2048 in
theorem leak (S T):
  (f S).leak (f T)+(g S).leak (g T)≤ S.leak T:=by
 have F:f S⊔f T≤ f (S⊔T):=
  sup_le (f.mono le_sup_left) (f.mono le_sup_right)
 have H:g S⊔g T≤ g (S⊔T):=
  sup_le (g.mono le_sup_left) (g.mono le_sup_right)
 rw [Sub.leak_eq,Sub.leak_eq,Sub.leak_eq]
 nlinarith [Sub.dim_mono F,Sub.dim_mono H,h.dim T,h.dim (S⊔T)]
end Fork
variable {f:CutMap Z X} {g:CutMap Z Y} (h:Fork f g) (U V:Z.Flag)
include h
set_option synthInstance.maxSize 2048 in
theorem Fork.over:
  (f.map U).over (f.map V)+(g.map U).over (g.map V)≤U.over V:=by
 simp only [Flag.over_layer]
 rw [←Piece.integral_add]
 with_reducible_and_instances apply Piece.Layer.both
 intro t
 simp only [Piece.Layer.Rule.Goal,Piece.add_val,Flag.overDensity_val,CutMap.cut_map]
 exact h.leak ..
namespace Fork
set_option synthInstance.maxSize 2048 in
theorem tr:(f.map U).tr+(g.map U).tr=U.tr:=by
 unfold Flag.tr
 simp only [Flag.lift_layer _ _ (Sub.legal_dim.app (legal_auto _))]
 rw [←Piece.integral_add]
 with_reducible_and_instances apply Piece.Layer.both
 intro t
 simp only [Piece.Layer.Rule.Goal,Piece.add_val,Flag.density_val]
 rw [←f.map_zero,←g.map_zero]
 simp only [CutMap.cut_map]
 nlinarith [h.dim (U.cut t),h.dim ((0:Z.Flag).cut t)]
set_option synthInstance.maxSize 2048 in
theorem owe (b):
  (f.map U).owe (f.map V) b+(g.map U).owe (g.map V) b≤U.owe V b:=by
 rw [Flag.owe_eq_val,Flag.owe_eq_val,Flag.owe_eq_val,←f.map_shift,←g.map_shift]
 exact h.over ..
open Trailing in
set_option synthInstance.maxSize 2048 in
theorem d_sq:
  (f.map U).d (f.map V)^2+(g.map U).d (g.map V)^2≤U.d V^2:=by
 have:=((trails_d (f.map U).fits_same (f.map V).fits_same).add
  (trails_d (g.map U).fits_same (g.map V).fits_same)).ale (trails_d U.fits_same V.fits_same)
  (fun t _ _=>by
   rw [add_add_add_comm]
   exact AlmostLE.of_le (Scale.R.val_le.mpr (add_le_add (h.owe U V t) (h.owe V U t))))
 have lift37 (a b:G.R) (u:AlmostLE G.v a.val b.val):a≤b:=by
  simpa only [Scale.res_val] using (Scale.res_le_iff a.mod b.mod).mpr u
 exact lift37 _ _ this
end Fork
end
namespace Station.Radix
variable {z:Station} {p:HPrime} {w y x:(fixed ℝ)}
variable (r:z.Radix p w y x)
set_option synthInstance.maxSize 2048 in
abbrev front (_r:z.Radix p w y x):=z.vx w x 1
set_option synthInstance.maxSize 2048 in
abbrev rear (_r:z.Radix p w y x):=z.vx y x (z.shiftCode p w)
set_option synthInstance.maxSize 2048 in
theorem exhausted (U):r.front.pass ⊤ (r.rear.pass ⊤ U)= ⊤ :=by
 unfold Hom.pass
 rw [Hom.image_top,Hom.image_top]
 rw [eq_top_iff]
 intro i v _
 obtain ⟨t,rfl⟩:=r.copair.2 v
 rw [Hom.copair_apply]
 have L:r.rear.range≤r.rear.range⊔U:=le_sup_left
 refine Sub.mem_sup.mpr ⟨_,r.front.apply_mem_range _,_,L (r.rear.apply_mem_range _),rfl⟩
set_option synthInstance.maxSize 2048 in
theorem length (U):
  (r.front.preimage (r.rear.pass ⊤ U)).dim+(r.rear.preimage U).dim=U.dim:=by
 have a:=r.rear.dim_stop_pass ⊤ U
 have b:=r.front.dim_stop_pass ⊤ (r.rear.pass ⊤ U)
 rw [r.exhausted] at b
 simp only [Hom.stop,top_inf_eq,Sub.dim_top] at a b
 have wg {u} (h:z.Width u):z.G.Mod u:=by
  refine h.2.mono ?_
  have bound {g:Scale} (a:Much g.v 1 z.bar):g≤z.G:=by
   have b:Grow g.v g.v 1:=Scale.le_def.mp le_rfl
   have l:g≤z.r:=Scale.le_def.mpr ((Grow.of_abs_le (b.trans_much a).abs_lt.le).trans z.on_r.2)
   exact l.trans (z.on_h.2.le.trans z.on_G.2.1.le)
  exact bound z.gaps_d.2
 have h:(z.V x).dim=(z.V w).dim+(z.V y).dim:=by
  rw [z.dim_V r.width,z.dim_V r.head,z.dim_V r.tail,r.sum,
   Scale.res_add (wg r.head) (wg r.tail)]
 nlinarith [a,b,h]
set_option synthInstance.maxSize 2048 in
def headGrade:CutMap (z.V x) (z.V w) where
 toFun U:=r.front.preimage (r.rear.pass ⊤ U)
 mono _ _ le:=r.front.preimage_mono (r.rear.pass_mono le_rfl le)
 legal:=by
  have a:=((Hom.legal_preimage.app (legal_auto (z.V w))).app (legal_auto (z.V x))).app (legal_auto r.front)
  have b:=(((Hom.legal_pass.app (legal_auto (z.V y))).app (legal_auto (z.V x))).app (legal_auto r.rear)).app (legal_auto ⊤)
  exact legal_fun fun _ _ h=>a.map (b.map h)
 top:=by rw [Hom.pass,sup_top_eq,Hom.preimage_top]
 bot:=by
  have h:=r.length ⊥
  rw [Sub.dim_bot,add_eq_zero_iff_of_nonneg (Sub.dim_nonneg _) (Sub.dim_nonneg _)] at h
  exact Sub.dim_eq_zero.mp h.1
set_option synthInstance.maxSize 2048 in
def tailGrade:CutMap (z.V x) (z.V y):=r.tail_injective.cutMap
set_option synthInstance.maxSize 2048 in
theorem fork:Fork r.headGrade r.tailGrade:=⟨r.length⟩
set_option synthInstance.maxSize 2048 in
theorem legal_headGrade:
  Legal (fun p w y x (r:z.Radix p w y x)=>r.headGrade):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ rw _ w=>plot_fun fun _ ry _ y=>
  plot_fun fun _ rx _ x=>plot_fun fun _ re _ e=>?_
 have W:=(w.reindex ry).reindex rx |>.reindex re
 have Y:=(y.reindex rx).reindex re
 have X:=x.reindex re
 have P:=(((p.reindex rw).reindex ry).reindex rx).reindex re
 have a:=((z.legal_vx.map W).app X).app (legal_auto (1:z.mat) _)
 have b:=((z.legal_vx.map Y).app X).app ((z.legal_shiftCode.map P).app W)
 have u:=((Hom.legal_preimage.map (z.legal_V.map W)).app (z.legal_V.map X)).app a
 have h:=(((Hom.legal_pass.map (z.legal_V.map Y)).app (z.legal_V.map X)).app b).app (Sub.legal_top.map (z.legal_V.map Y))
 exact plot_fun fun _ l _ d=>(u.reindex l).app ((h.reindex l).app d)
set_option synthInstance.maxSize 2048 in
theorem legal_tailGrade:
  Legal (fun p w y x (r:z.Radix p w y x)=>r.tailGrade):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ rw _ w=>plot_fun fun _ ry _ y=>
  plot_fun fun _ rx _ x=>plot_fun fun _ re _ e=>?_
 have W:=(w.reindex ry).reindex rx |>.reindex re
 have Y:=(y.reindex rx).reindex re
 have X:=x.reindex re
 have P:=(((p.reindex rw).reindex ry).reindex rx).reindex re
 have b:=((z.legal_vx.map Y).app X).app ((z.legal_shiftCode.map P).app W)
 exact ((Hom.legal_preimage.map (z.legal_V.map Y)).app (z.legal_V.map X)).app b
set_option synthInstance.maxSize 2048 in
theorem headGrade_apply (U):r.headGrade U=r.front.preimage (r.rear.pass ⊤ U):=rfl
set_option synthInstance.maxSize 2048 in
theorem tailGrade_apply (U):r.tailGrade U=r.rear.preimage U:=rfl
end Station.Radix
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pinMuch
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Aperture
set_option synthInstance.maxSize 2048 in
def Solid (r:Aperture) (z:Station) (m:Scale):=
 r.OK z∧m.Mod r.p.num∧m.Mod r.w∧ ¬m.Tiny r.w∧
  m.Mod r.h∧ ¬m.Tiny r.h∧ ¬m.Tiny r.mass
set_option synthInstance.maxSize 2048 in
theorem Solid.ok {z:Station} {r:Aperture} {m:Scale} (h:r.Solid z m):
 r.OK z:=h.1
end Aperture
namespace Prism
variable {z:Station} {m:Scale} {ε ξ:(fixed ℝ)} {p:HPrime}
set_option synthInstance.maxSize 2048 in
def Photo (z:Station) (m:Scale) (p:HPrime) (ε ξ:(fixed ℝ)):=
 m≤z.u∧z.Has p∧(Grow 2 p.num 1)∧
 0< ε∧(pinMuch 2 ε 1)∧m.Mod ε⁻¹∧
 0< ξ∧(pinMuch 2 ξ 1)∧m.Mod ξ⁻¹
set_option synthInstance.maxSize 2048 in
def Sized (ε l:(fixed ℝ)) (s:Slot):=
 (Grow 2 1 s.a)∧(Grow 2 s.a 1)∧(Grow 2 ε s.t)∧(Grow 2 s.t ε)∧(Grow 2 l s.ell)∧(Grow 2 s.ell l)
variable {L H u v:Slot}
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open NSA.Transfer.Prog
private lemma up37 {a b:Hy ℝ} (n:0≤a) (h:a≤b):Grow 2 a b:=
 Grow.of_abs_le ((abs_of_nonneg n).le.trans (h.trans (le_abs_self _)))
private lemma rev37 {a b:Hy ℝ} (p:0<a) (q:0<b) (h:Grow 2 a b):Grow 2 b⁻¹ a⁻¹:=by
 have k:=h.mul (show Grow 2 (a⁻¹*b⁻¹) (a⁻¹*b⁻¹) from Grow.refl _)
 rwa [show a*(a⁻¹*b⁻¹)=b⁻¹ by field_simp,show b*(a⁻¹*b⁻¹)=a⁻¹ by field_simp] at k
private lemma times37 {a b c:Hy ℝ} (h:Grow 2 a b) (k:Grow 2 c 1):
 Grow 2 (a*c) b:=by simpa only [mul_one] using h.mul k
private lemma dt37:Grow (2:Hy ℝ) 2 1:=Grow.base_of_le le_rfl
private lemma inv37 {a b:Hy ℝ} (p:0<a) (q:0<b) (m:Scale) (h:Grow 2 a b)
 (r:m.Mod a⁻¹):m.Mod b⁻¹:=(Grow.weaken (rev37 p q h)).trans r
private lemma timesInv37 {a:Hy ℝ} (p:0<a) (m:Scale) (r:m.Mod a⁻¹):¬m.Tiny a:=by
 intro k
 apply k
 have v:=Grow.mul r (show Grow m.v a a from Grow.refl _)
 simpa only [inv_mul_cancel₀ p.ne',one_mul] using v
private lemma sizeB37 {s:Slot} {l} (h:Sized ε l s):Grow 2 s.b 1:=
 (up37 s.b_pos.le s.b_le).trans (by simpa only [one_mul] using dt37.mul h.2.1)
private lemma sizeI37 {s:Slot} {l} (h:Sized ε l s):Grow 2 s.b⁻¹ 1:=by
 simpa only [inv_one] using rev37 zero_lt_one s.b_pos (h.1.trans (up37 s.a_pos.le s.lt.le))
private lemma tiny37 {x:Hy ℝ} (p:0<x) (h:pinMuch 2 x 1):Grow 2 x 1:=
 Grow.of_abs_le h.abs_lt.le
private lemma good37p {l} (h:Sized ε l u) (p:0<ε) (q:pinMuch 2 ε 1)
  (i:m.Mod ε⁻¹) (b:0<l) (d:m.Mod l⁻¹):u.Good m:=by
 refine ⟨⟨Grow.weaken h.2.1,?_,Grow.weaken (h.2.2.2.1.trans (tiny37 p q))⟩,
  inv37 p u.t_pos m h.2.2.1 i,inv37 b u.ell_pos m h.2.2.2.2.1 d⟩
 exact inv37 zero_lt_one u.a_pos m h.1 (by rw [inv_one];exact m.mod_one)
private lemma width37 {x y:Hy ℝ} (p:0<x) (h:Grow 2 x y) (k:pinMuch 2 y 1):x≤1:=by
 have d:=(h.trans_much k).abs_lt
 simpa only [abs_of_pos p,abs_one] using d.le
set_option synthInstance.maxSize 2048 in
theorem Sized.rad {l} (s:Sized ε l L) (a:u.RadSub L)
   (lo:(Grow 2 ξ u.ell)) (hi:(Grow 2 u.ell ξ)):Sized ε ξ u:=by
 refine ⟨s.1.trans (up37 L.a_pos.le a.1),(up37 u.a_pos.le (u.lt.le.trans a.2.1)).trans (sizeB37 s),
   ?_,?_,lo,hi⟩<;>rw [a.2.2]
 · exact s.2.2.1
 · exact s.2.2.2.1
set_option synthInstance.maxSize 2048 in
theorem Cell.sizes (c:Cell ξ L H u v) (l:Sized ε 1 L) (h:Sized ε 1 H):
  Sized ε ξ u∧Sized ε ξ v:=by
 have lo:(Grow 2 ξ u.ell):=up37 (by linarith [u.ell_pos,c.hi]) c.lo
 have hi:(Grow 2 u.ell ξ):=by
  refine (up37 u.ell_pos.le c.hi).trans ?_
  simpa only [one_mul] using dt37.mul (show Grow 2 ξ ξ from Grow.refl _)
 exact ⟨l.rad c.left lo hi,h.rad c.right (by rwa [c.ell]) (by rwa [c.ell])⟩
set_option synthInstance.maxSize 2048 in
def SafeWidth (p:HPrime) (u:Slot) (m:Scale) (w:(fixed ℝ)):=
 0<w∧m.Mod w⁻¹∧w≤u.t*p.log/2
set_option synthInstance.maxSize 2048 in
theorem Cell.safeWidth {w} (c:Cell ξ L H u v) (s:SafeWidth p L m w):
 SafeWidth p u m w:=by simpa only [SafeWidth,c.left.t]
namespace Photo
variable (t:Photo z m p ε ξ)
include t
set_option synthInstance.maxSize 2048 in
theorem parent (u₁:Sized ε 1 L):L.Good m:=
 good37p u₁ t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 zero_lt_one (by rw [inv_one];exact m.mod_one)
theorem good (u₁:Sized ε ξ u):u.Good m:=
 good37p u₁ t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2
private lemma logBound37:Grow 2 p.log 1:=(up37 p.log_pos.le p.log_bounds.2).trans t.2.2.1
private lemma logLow37:Grow 2 1 p.log:=by
 have i:Grow 2 p.log⁻¹ 1:=(up37 (inv_pos.mpr p.log_pos).le
  ((inv_le_comm₀ p.log_pos zero_lt_two).mpr (by simpa only [one_div] using p.log_bounds.1))).trans dt37
 simpa only [inv_one,inv_inv] using rev37 (inv_pos.mpr p.log_pos) zero_lt_one i
private lemma core37 {l} (d:Sized ε l u):Grow 2 ε (u.t*p.log)∧Grow 2 (u.t*p.log) ε:=
 ⟨by simpa using d.2.2.1.mul t.logLow37,times37 d.2.2.2.1 t.logBound37⟩
theorem horizon (u₁:Sized ε 1 L):0<L.t*p.log/2∧
  (Grow 2 ε (L.t*p.log/2))∧(Grow 2 (L.t*p.log/2) ε):=by
 have e:=t.core37 u₁
 have a:=mul_pos L.t_pos p.log_pos
 refine ⟨div_pos a zero_lt_two,?_,(up37 (div_pos a zero_lt_two).le (div_le_self a.le one_le_two)).trans e.2⟩
 have g:=times37 (show Grow 2 (L.t*p.log/2) (L.t*p.log/2) from Grow.refl _) dt37
 rw [div_mul_cancel₀ _ two_ne_zero] at g
 exact e.1.trans g
variable {w:(fixed ℝ)} (u₁:Sized ε ξ u) (s:SafeWidth p u m w)
include u₁ s
set_option synthInstance.maxSize 2048 in
theorem width:(Grow 2 w ε):=
 (up37 s.1.le (s.2.2.trans (div_le_self (mul_pos u.t_pos p.log_pos).le one_le_two))).trans (t.core37 u₁).2
set_option synthInstance.maxSize 2048 in
theorem depth:
   0<(aperture p w u).h∧(Grow 2 ((aperture p w u).h) ε)∧(Grow 2 ε ((aperture p w u).h)):=by
 dsimp only [aperture]
 have a:=mul_pos u.t_pos p.log_pos
 have b:=s.2.2
 have c:0<u.t*p.log-w:=by linarith
 have d:=div_pos c u.b_pos
 have j:=t.core37 u₁
 refine ⟨d,?_,j.1.trans ?_⟩
 · rw [div_eq_mul_inv]
   exact times37 ((up37 c.le (sub_le_self _ s.1.le)).trans j.2) (sizeI37 u₁)
 · have e:=times37 (show Grow 2 (u.t*p.log-w) (u.t*p.log-w) from Grow.refl _) dt37
   have v:=times37 (show Grow 2 ((u.t*p.log-w)/u.b) ((u.t*p.log-w)/u.b) from Grow.refl _) (sizeB37 u₁)
   rw [div_mul_cancel₀ _ u.b_pos.ne'] at v
   exact (up37 a.le (by linarith:u.t*p.log≤(u.t*p.log-w)*2)).trans (e.trans v)
set_option synthInstance.maxSize 2048 in
theorem fits (v₁:Sized ε ξ v) (b:Bond p u v):
  (aperture p w u).Fits z u∧(aperture p w u).Fits z v:=by
 have e:=t.2.2.2.2.1
 have k:=t.depth u₁ s
 exact b.fits s.1.le (s.2.2.trans (div_le_self (mul_pos u.t_pos p.log_pos).le one_le_two))
  (z.live (Slot.later35 (t.good u₁).1 t.1)) (z.live (Slot.later35 (t.good v₁).1 t.1)) t.2.1
  ((width37 s.1 (t.width u₁ s) e).trans (one_le_pow₀ (one_le_two.trans z.d.two_le)))
  (B35.far (show z.d.Mod (aperture p w u).h from Grow.weaken (k.2.1.trans (tiny37 t.2.2.2.1 e)))
   z.gaps_d.2 z.gaps.2.2.1).le
set_option synthInstance.maxSize 2048 in
theorem low:(aperture p w u).Fits z u:=
 (t.fits u₁ s u₁ (Bond.create (k:=0) (by
  have e:p.num^(0:(fixed ℕ))=1:=by
   refine (ask (ad sx p) _).use ?_
   rintro ⟨_,p⟩
   exact pow_zero _
  simp [Dilates,e]))).1
set_option synthInstance.maxSize 2048 in
theorem mass:
   (aperture p w u).mass=u.ell/p.log∧
   (Grow 2 ((aperture p w u).mass) ξ)∧(Grow 2 ξ ((aperture p w u).mass)):=by
 rw [(t.low u₁ s).aligned.mass];dsimp only [aperture]
 have a:=u₁.2.2.2.2
 constructor
 · rfl
 constructor
 · rw [div_eq_mul_inv]
   exact times37 a.2 (by simpa only [inv_one] using rev37 zero_lt_one p.log_pos t.logLow37)
 · have k:=times37 (show Grow 2 (u.ell/p.log) (u.ell/p.log) from Grow.refl _) t.logBound37
   rw [div_mul_cancel₀ _ p.log_pos.ne'] at k
   exact a.1.trans k
set_option synthInstance.maxSize 2048 in
theorem solid:(aperture p w u).Solid z m:=by
 refine ⟨(t.low u₁ s).ok, ?_⟩
 change m.Mod p.num∧m.Mod w∧ ¬m.Tiny w∧_
 have e:=t.2.2.2.2.2.1
 have g:=tiny37 t.2.2.2.1 t.2.2.2.2.1
 have d:=t.depth u₁ s
 have a:=t.mass u₁ s
 have b:0<(aperture p w u).mass:=by rw [a.1];exact div_pos u.ell_pos p.log_pos
 exact ⟨Grow.weaken t.2.2.1,Grow.weaken ((t.width u₁ s).trans g),timesInv37 s.1 m s.2.1,
  Grow.weaken (d.2.1.trans g),timesInv37 d.1 m (inv37 t.2.2.2.1 d.1 m d.2.2 e),
  timesInv37 b m (inv37 t.2.2.2.2.2.2.1 b m a.2.2 t.2.2.2.2.2.2.2.2)⟩
end Photo
set_option synthInstance.maxSize 2048 in
theorem ratio (u:Slot):0≤u.b/u.a-1∧u.b/u.a-1≤2*u.ell:=by
 have d:u.a⁻¹-u.b⁻¹≤u.ell/u.a:=by
  have h:=u.nu_bounds.2
  rw [Slot.nu,Slot.mu,mul_div_assoc] at h
  exact le_of_mul_le_mul_left h u.t_pos
 have i:1≤u.b/u.a∧u.b/u.a≤2:=
  ⟨(le_div_iff₀ u.a_pos).mpr (by simpa using u.lt.le),
    (div_le_iff₀ u.a_pos).mpr u.b_le⟩
 have j:u.b/u.a-1≤u.b/u.a*u.ell:=by
  have s:=mul_le_mul_of_nonneg_left d u.b_pos.le
  rw [mul_sub,mul_inv_cancel₀ u.b_pos.ne', ←div_eq_mul_inv] at s
  exact s.trans_eq (by ring)
 exact ⟨sub_nonneg.mpr i.1,j.trans (mul_le_mul_of_nonneg_right i.2 u.ell_pos.le)⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 830000 in
theorem Photo.capacity {w} (t:Photo z m p ε ξ)
   (u₁:Sized ε ξ u) (s:SafeWidth p u m w):
   let c:=(aperture p w u).h*(aperture p w u).mass
   c≤u.nu∧(Grow 2 u.nu c)∧
   (Grow 2 ((u.nu-c)/u.nu) (ξ+w/ε)):=by
 have eq:(aperture p w u).h*(aperture p w u).mass=
     u.mu/u.b*(1-w/(u.t*p.log)):=by
   rw [(t.mass u₁ s).1,Slot.mu]
   dsimp only [aperture]
   have p0:0< p.log:=p.log_pos
   field_simp [p0.ne',u.b_pos.ne',u.t_pos.ne']
 have tp:=mul_pos u.t_pos p.log_pos
 have l:0≤w/(u.t*p.log)∧w/(u.t*p.log)≤1/2:=
   ⟨(div_pos s.1 tp).le,(div_le_iff₀ tp).mpr (by linarith only [s.2.2])⟩
 have e:u.mu/u.a=u.mu/u.b+u.mu/u.b*(u.b/u.a-1):=by
   field_simp [u.a_pos.ne',u.b_pos.ne']
   <;>ring
 have b:=div_pos u.mu_pos u.b_pos
 have c:=u.nu_bounds.1
 have d:=u.nu_bounds.2
 have j:=mul_le_mul_of_nonneg_left (ratio u).2 b.le
 have k:=mul_le_mul_of_nonneg_right c u.ell_pos.le
 have i:=mul_le_mul_of_nonneg_left
   ((div_le_iff₀ u.a_pos).mpr u.b_le) b.le
 have qr:=mul_le_mul_of_nonneg_right c l.1
 have qn:=mul_nonneg b.le l.1
 have qh:=mul_le_mul_of_nonneg_left l.2 b.le
 dsimp only
 rw [eq]
 have lower:u.mu/u.b*(1-w/(u.t*p.log))≤u.nu:=by
   rw [mul_sub,mul_one]
   exact (sub_le_self _ qn).trans c
 refine ⟨lower,?_,?_⟩
 · have h:u.nu≤u.mu/u.b*(1-w/(u.t*p.log))*(2*2):=by
     linarith only [d,e,i,qh]
   exact (up37 u.nu_pos.le h).trans
      (times37 (Grow.refl _) (by simpa using dt37.mul dt37))
 · have h:(u.nu-u.mu/u.b*(1-w/(u.t*p.log)))/u.nu≤2*u.ell+w/(u.t*p.log):=by
     apply (div_le_iff₀ u.nu_pos).mpr
     linarith only [d,e,j,k,qr]
   apply (up37 (div_nonneg (sub_nonneg.mpr lower) u.nu_pos.le) h).trans
   have ep:=t.2.2.2.1
   have a:=up37 t.2.2.2.2.2.2.1.le (le_add_of_nonneg_right (div_pos s.1 ep).le)
   have v:=up37 (div_pos s.1 ep).le (le_add_of_nonneg_left t.2.2.2.2.2.2.1.le)
   refine Grow.add ?_ ?_
   · apply Grow.trans _ a
     simpa only [one_mul] using dt37.mul u₁.2.2.2.2.2
   · apply Grow.trans _ v
     rw [div_eq_mul_inv,div_eq_mul_inv]
     exact (show Grow 2 w w from Grow.refl _).mul (rev37 ep tp (t.core37 u₁).1)
end Prism
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA HX Growth Square HX.Obj
set_option synthInstance.maxSize 2048 in
def Spacious {G:Scale} {κC:HX.Sig G} {C:HX G κC}
  (V:C.Obj) (m:Scale):=
 m.Mod V.dim.val∧ ¬m.Tiny V.dim.val∧V.volumeUnit=V.dim
end OAI.NumberTheory.RankCircuits.HX.Obj
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Aperture
open HX.Obj
variable {z:Station} {m:Scale} {r:Aperture} {s:Slot}
private lemma r37 {g G:Scale} {x:Hy ℝ} (e:g≤G) (m:g.Mod x) (n:¬g.Tiny x):
  ¬g.Tiny (G.res x).val:=by
 intro h
 have k:=Scale.Tiny.mono (Scale.res_approx (m.mono e)) e
 exact n (by simpa only [sub_add_cancel] using k.add h)
private lemma prod37 {g:Scale} {x y:Hy ℝ} (m:¬g.Tiny x) (n:¬g.Tiny y):¬g.Tiny (x*y):=by
 have u:Grow g.v 1 x:=not_not.mp m
 have v:Grow g.v 1 y:=not_not.mp n
 exact fun h=>h (by simpa only [one_mul] using u.mul v)
private lemma upper37 (p:m≤z.u):m<z.G:=lt_of_le_of_lt p (lt_of_lt_of_le z.gaps_d.1 z.dg35)
private lemma invDim37 {G:Scale} {κC:Sig G} {C:HX G κC} {V:C.Obj}
  (h:V.Spacious m) (u:m≤G):Grow (G.res m.v) V.dim⁻¹ 1:=by
 apply (C38.changeG u).mpr
 rw [Scale.R.val_inv,Scale.R.val_one]
 exact Scale.mod_inv_of_nontiny h.2.1
private lemma dimNZ37 {G:Scale} {κC:Sig G} {C:HX G κC} {V:C.Obj}
  (h:V.Spacious m):V.dim≠0:=by
 rw [←h.2.2]
 exact V.volumeUnit_pos.ne'
private lemma root37 {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y g:K}
   (h:AlmostLE g (x^2) (y^2)) (p:0≤y):AlmostLE g x y:=by
 intro k
 apply h
 have w:Grow g 1 (max (x-y) 0):=k
 have u:=w.mul w
 rw [one_mul] at u
 refine u.trans (Grow.of_abs_le ?_)
 rw [abs_of_nonneg (mul_self_nonneg _),abs_of_nonneg (le_max_right _ _)]
 rcases le_total x y with a|a
 · rw [max_eq_right (sub_nonpos.mpr a),zero_mul]
   exact le_max_right _ _
 · rw [max_eq_left (sub_nonneg.mpr a)]
   exact le_trans (by nlinarith only [mul_nonneg p (sub_nonneg.mpr a)]:_≤x^2-y^2) (le_max_left _ _)
set_option synthInstance.maxSize 2048 in
theorem Solid.spacious (a:r.Solid z m) (h:m≤z.u):
  (r.chamber z).Spacious m:=by
 have ⟨_,_,_w,nw,_h,nh,nm⟩:=a
 have k:=a.ok.mass
 have v:=_h.mul (_w.mul (m.mod_one.of_between k.1 k.2))
 have u:=upper37 h
 have n:=r37 u.le v (prod37 nh (prod37 nw nm))
 have x:¬m.Tiny (r.chamber z).dim.val:=by rw [a.ok.dim];exact n
 refine ⟨?_,x,Obj.volumeUnit_eq _ (C38.unit u (r.chamber z).dim_nonneg x)⟩
 rw [a.ok.dim]
 exact B35.resMod u.le v
set_option synthInstance.maxSize 2048 in
theorem Fits.φFits (f:r.Fits z s) {X} (x:X.Fits m):
 (r.φ z s X).Fits m:=by rw [f.φ_eq];exact x.map _
namespace Backlit
variable (b:r.Backlit z m s)
include b
set_option synthInstance.maxSize 2048 in
theorem tr {X} (x:X.Fits m):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res m.v) ((r.φ z s X).tr) (r.depth z*X.tr):=by
 rw [b.fits.φ_eq]
 unfold Flag.tr
 simp only [Flag.lift_layer _ _ (Sub.legal_dim.app (legal_auto _)),←Piece.integral_smul]
 refine Piece.Layer.both (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res m.v)) ?_
 intro t
 simp only [Piece.Layer.Rule.Goal,Flag.density_val,Piece.smul_val]
 rw [←b.fits.φMap.map_zero,CutMap.cut_map,CutMap.cut_map]
 by_cases h:m.Mod t
 · right
   rw [mul_sub]
   exact ⟨AlmostEq.sub (b.φCut_dim (X.cut t)) (b.φCut_dim ((0:(z.X s).Flag).cut t)),
    C38.rise (b.2.1.trans z.ug35) h⟩
 · left
   rw [x.far h]
   simp only [sub_self,mul_zero]
set_option synthInstance.maxSize 2048 in
theorem slot (a:r.Solid z m):(z.X s).Spacious m:=by
 have u:=upper37 b.2.1
 have k:=a.ok.mass
 have w:=b.2.2.1.mul (m.mod_one.of_between k.1 k.2)
 have e:=b.2.2.2.2
 have v:=B35.approx e w
 have d:¬m.Tiny s.mu:=by
  intro j
  have y:m.Tiny (s.mu-r.w*r.mass):=e
  exact prod37 a.2.2.2.1 a.2.2.2.2.2.2 (by simpa only [sub_sub_cancel] using j.sub y)
 have l:¬m.Tiny (z.X s).dim.val:=by rw [z.dim_X b.fits.live];exact r37 u.le v d
 refine ⟨?_,l,Obj.volumeUnit_eq _ (C38.unit u (z.X s).dim_nonneg l)⟩
 rw [z.dim_X b.fits.live]
 exact B35.resMod u.le v
set_option synthInstance.maxSize 2048 in
theorem tr_rate (v:(z.X s).Spacious m) {X} (x:X.Fits m):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res m.v) ((r.φ z s X).tr) ((r.chamber z).dim*X.ntr):=by
 have e:X.tr=(z.X s).dim*X.ntr:=by
  rw [Flag.ntr_eq,←v.2.2,mul_div_cancel₀ _ (z.X s).volumeUnit_pos.ne']
 refine AlmostEq.trans (b.tr x) ?_
 rw [e,←mul_assoc]
 have l:Grow (z.G.res m.v) X.ntr 1:=(C38.changeG (b.2.1.trans z.ug35)).mpr
  (by rw [Scale.R.val_one];exact x.ntr)
 exact AlmostEq.mul_right (AlmostEq.symm b.dim) l
set_option synthInstance.maxSize 2048 in
theorem ntr (a:r.Solid z m) {X} (x:X.Fits m):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res m.v) ((r.φ z s X).ntr) (X.ntr):=by
 have v:=a.spacious b.2.1
 rw [Flag.ntr_eq,v.2.2]
 have l:=AlmostEq.mul_left (b.tr_rate (b.slot a) x) (invDim37 v (b.2.1.trans z.ug35))
 rw [inv_mul_cancel_left₀ (dimNZ37 v),←div_eq_inv_mul] at l
 exact l
end Backlit
set_option synthInstance.maxSize 2048 in
theorem Fits.φ_nd (f:r.Fits z s) (X Y):
  (r.φ z s X).nd (r.φ z s Y)^2≤
   (r.depth z*(z.X s).volumeUnit/(r.chamber z).volumeUnit)*X.nd Y^2:=by
 have p:=(r.chamber z).volumeUnit_pos
 have q:=(z.X s).volumeUnit_pos
 have d:0≤r.depth z:=r.depth_nonneg z
 have h (X Y t):
   (r.φ z s X).nowe (r.φ z s Y) t≤
    (r.depth z*(z.X s).volumeUnit/(r.chamber z).volumeUnit)*X.nowe Y t:=by
  rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val,
    f.φ_eq, ←CutMap.map_shift, ←f.φ_eq]
  rw [div_mul_eq_mul_div,mul_assoc,mul_div_cancel₀ _ q.ne']
  exact div_le_div_of_nonneg_right (f.φ_over ..) p.le
 exact Arena.Pt.d_sq_le_of_owe_le_mul _ _ _ _ (by positivity)
  (fun _ _=>h ..) (fun _ _=>h ..)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 630000 in
theorem Backlit.nd (b:r.Backlit z m s) (a:r.Solid z m)
  {X Y} (x:X.Fits m) (y:Y.Fits m):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res m.v) ((r.φ z s X).nd (r.φ z s Y)) (X.nd Y):=by
 have g:=b.2.1
 have v:=a.spacious g
 have p:=b.fits.φ_nd X Y
 rw [v.2.2,(b.slot a).2.2] at p
 have i:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res m.v) (r.depth z*(z.X s).dim/(r.chamber z).dim) (1):=by
  have l:=AlmostEq.mul_right (AlmostEq.symm b.dim) (invDim37 v (g.trans z.ug35))
  rw [mul_inv_cancel₀ (dimNZ37 v),←div_eq_mul_inv] at l
  exact l
 have j:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res m.v) ((r.φ z s X).nd (r.φ z s Y)^2) (X.nd Y^2):=by
  have u:Grow (z.G.res m.v) (X.nd Y) 1:=(C38.changeG (g.trans z.ug35)).mpr
    (by rw [Scale.R.val_one];exact x.nd y)
  have k:Grow (z.G.res m.v) (X.nd Y^2) 1:=by simpa only [one_pow] using u.pow 2
  have w:=AlmostEq.mul_right i k
  rw [one_mul] at w
  exact AlmostLE.trans (AlmostLE.of_le p) (AlmostEq.le w)
 exact root37 j (X.nd_nonneg Y)
end Aperture
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → pinLE
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Station.Radix
open HX.Obj Aperture Curve Curve.Bundle
variable {z:Station} {p:HPrime} {w y x:(fixed ℝ)}
variable (r:z.Radix p w y x) (h:(fixed ℝ))
set_option synthInstance.maxSize 2048 in
include r in
theorem cutSurj:
  ((z.cut p x w).bar (barLength z h)).Surjective:=by
 apply Aperture.epi_outer (f:=(z.vy p w x 1).bar (barLength z h))
 rw [←Hom.bar_comp,r.cut_head,Hom.bar_id]
 exact fun _ u=>⟨u,by simp⟩
set_option synthInstance.maxSize 2048 in
def contact:CutMap (z.V x) (fieldOf z p w h):=
 (r.cutSurj h).cutMap.comp ((z.sec x).barDye r.has (barLength z h))
set_option synthInstance.maxSize 2048 in
theorem legal_contact:Legal (fun p w y x (r:z.Radix p w y x)=>r.contact):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ rw _ w=>plot_fun fun _ ry _ y=>
  plot_fun fun _ rx _ x=>plot_fun fun _ re _ e=>plot_fun fun _ rh _ h=>?_
 have X:=(x.reindex re).reindex rh
 have W:=(((w.reindex ry).reindex rx).reindex re).reindex rh
 have P:=((((p.reindex rw).reindex ry).reindex rx).reindex re).reindex rh
 have v:=(z.legal_Vy.map X).app P
 have u:=(z.legal_Vy.map W).app P
 have m:=(legal_barLength (z:=z)).map h
 have f:=((z.legal_cut.map P).app X).app W
 have br:=((((Curve.Bundle.legal_barRed (w:=z.curve)).map (z.legal_V.map X)).app
  (z.legal_Vy.map X)).app (z.legal_sec.map X)).app P
 have k:=(((Hom.legal_bar.map v).app u).app f).app m
 have i:=((Hom.legal_image.map ((Obj.legal_bar.map v).app m)).app ((Obj.legal_bar.map u).app m)).app k
 exact plot_fun fun _ r _ b=>(i.reindex r).app (((br.app m).reindex r).app b)
set_option synthInstance.maxSize 2048 in
theorem contact_apply (U):
 r.contact h U=((z.cut p x w).bar (barLength z h)).image
  ((z.sec x).barRed p (barLength z h) U):=rfl
set_option synthInstance.maxSize 2048 in
theorem turnout (U):
  (z.sec w).barRed p (barLength z h) (r.headGrade U)≤r.contact h (r.rear.pass ⊤ U):=by
 rw [contact_apply]
 have q:=r.cut_leak (bl_nn (h:=h)) bl_le (r.headGrade U) (r.rear.pass ⊤ U)
 have s:(z.vx w x 1).image (r.headGrade U)≤r.rear.pass ⊤ U:=Hom.image_le.mpr le_rfl
 rw [Sub.leak_eq_zero.mpr s,mul_zero] at q
 exact Sub.leak_eq_zero.mp (le_antisymm q (Sub.leak_nonneg ..))
set_option synthInstance.maxSize 2048 in
theorem shortfall (U):
  barLength z h*(r.headGrade U).dim-(r.contact h U).dim≤
   (z.sec y).rebate (z.sec x) r.rear ⊤ U:=by
 apply le_trans _ ((z.sec y).refund_le (z.sec x) r.rear ⊤ U (p:=p) r.has)
 let T:=((z.cut p x w).bar (barLength z h)).comp ((z.Vy x p).toBar _)
 have key (V):T.image ((z.sec x).red p V)=r.contact h V:=
  Hom.image_comp ..
 have bot:T.image ((z.vy p y x (z.shiftCode p w)).image ((z.sec y).red p ⊤))= ⊥ :=by
  unfold T
  rw [Hom.bar_comp_toBar,←Hom.image_comp,Hom.comp_assoc,r.cut_tail]
  rw [eq_bot_iff,Hom.image_le];intro i u hu;simp
 have spec:(z.sec y).Spec (z.sec x) p r.rear (z.vy p y x (z.shiftCode p w)):=
  (z.sec_arrow r.tailPass).spec r.has
 rw [spec.refund_eq]
 apply le_trans _ (T.leak_image_le _ _)
 rw [key,Hom.pass,Hom.pass,Hom.image_sup,bot,key,bot_sup_eq]
 have turnout:=Sub.dim_mono (r.turnout h U)
 rw [((z.sec w).barRed_free r.has bl_nn bl_le _).dim] at turnout
 exact sub_le_iff_le_add'.mpr
  (turnout.trans (Sub.dim_le_add_leak _ _))
set_option synthInstance.maxSize 2048 in
private lemma charge37 {G g:Scale} {a c d u v k:G.R} (l:g≤G)
  (p:pinLE g.v ((0:G.R)+a+d).val (u+c).val)
  (q:pinLE g.v ((0:G.R)+c).val (v+0).val)
  (j:k≤d):pinLE (G.res g.v) (a+k) (u+v):=by
 apply (C38.pass l).mpr
 simp only [Scale.R.val_add,Scale.R.val_zero] at p q ⊢
 exact B35.combine p q (by linarith only [Scale.R.val_le.mpr j])
set_option maxHeartbeats 660000 in
theorem charge (U) (m:z.r.Mod ((z.sec x).d U)):
  (pinLE (z.G.res z.r.v) ((z.sec x).d U+(barLength z h*(r.headGrade U).dim-(r.contact h U).dim)) ((z.sec y).d (r.tailGrade U)+(z.sec w).d (r.headGrade U))):=by
 have rear:(z.sec y).Arrow (z.sec x) r.rear _:=z.sec_arrow r.tailPass
 have front:(z.sec w).Arrow (z.sec x) r.front _:=z.sec_arrow r.headPass
 have a:=rear.grade_rebate ⊤ U (by rw [d_top,z.sec_vol,Scale.R.val_zero];exact z.r.mod_zero) m
 have b:=front.grade ⊤ (r.rear.pass ⊤ U)
 rw [d_top,z.sec_vol,Hom.stop,top_inf_eq] at a b
 rw [r.exhausted,d_top,z.sec_vol] at b
 rw [←r.tailGrade_apply] at a
 rw [←r.headGrade_apply] at b
 exact charge37 (c:=(z.sec x).d (r.rear.pass ⊤ U)) z.rG.le a
  (B35.weaken z.on_h.2.le b) (r.shortfall h U)
set_option synthInstance.maxSize 2048 in
include r in
theorem contactVol:
  (fieldOf z p w h).dim=barLength z h*(z.V w).dim:=by
 have e:=((z.sec w).barRed_free r.has (bl_nn (h:=h)) bl_le ⊤).dim
 rw [Curve.Bundle.barRed,(z.sec w).red_top r.has,Hom.image_top,(toBar_surjective _ _).range,
   Sub.dim_top,Sub.dim_top] at e
 exact e
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 660000 in
theorem charge_height (U:(z.V x).Flag) (box:U.Fits z.r)
   (m: ∀t,z.r.Mod ((z.sec x).d (U.cut t))):
   (pinLE (z.G.res z.r.v) ((z.sec x).dg U+(barLength z h*(r.headGrade.map U).tr-((r.contact h).map U).tr)) ((z.sec y).dg (r.tailGrade.map U)+(z.sec w).dg (r.headGrade.map U))):=by
 unfold Bundle.dg Flag.tr
 simp only [Flag.lift_layer _ _ ((z.sec x).ld38 _),Flag.lift_layer _ _ ((z.sec y).ld38 _),
   Flag.lift_layer _ _ ((z.sec w).ld38 _),Flag.lift_layer _ _ (Sub.legal_dim.app (legal_auto _)),
   ←Piece.integral_add,←Piece.integral_sub,←Piece.integral_smul]
 refine Piece.Layer.both (R:=pinLE (z.G.res z.r.v)) ?_
 intro t
 simp only [Piece.Layer.Rule.Goal,Flag.density_val,Piece.add_val,Piece.sub_val,Piece.smul_val]
 rw [←r.headGrade.map_zero,←(r.contact h).map_zero,←r.tailGrade.map_zero]
 by_cases mt:z.r.Mod t
 · right;refine ⟨?_,C38.rise z.rG.le mt⟩
   simp only [CutMap.cut_map,Flag.cut_zero]
   split
   · simp only [CutMap.top,d_top,z.sec_vol,sub_zero,Sub.dim_top]
     rw [mul_sub,r.contactVol,sub_sub_sub_cancel_right]
     exact r.charge _ _ (m t)
   · simpa only [CutMap.bot,d_bot,Sub.dim_bot,sub_zero] using r.charge h _ (m t)
 · left
   have far:=box.far mt
   simp only [CutMap.cut_map,far,Flag.cut_zero]
   split<;> simp
end Station.Radix
namespace Aperture.Fits
variable {z:Station}
variable {s:Slot} {r:Aperture} (f:r.Fits z s)
variable {x:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
theorem shutterBar_ey {a} (ha:r.depth z≤a)
  (hx:z.Width x) (hw:(pinLE z.sharp.v r.w x)):
  (f.shutterBar ha).comp ((z.ey s r.p x).bar a)=
   (f.ok.panelBar ha).comp ((z.cut r.p x r.w).bar a):=by
 apply cancel_epi ((z.Vy x r.p).toBar_surjective a)
 rw [Hom.comp_assoc,Hom.bar_comp_toBar,←Hom.comp_assoc,f.shutterBar_toBar,
   Hom.comp_assoc (f.ok.panelBar ha),Hom.bar_comp_toBar,←Hom.comp_assoc,
   f.ok.panelBar_toBar,f.shutter_ey hx hw]
set_option synthInstance.maxSize 2048 in
theorem aperture_leak {a} (ha:r.depth z≤a) (hb:a≤z.B)
  (hx:z.Width x) (hw:(pinLE z.sharp.v r.w x)) (U V):
  ((f.ok.panelBar ha).image (((z.cut r.p x r.w).bar a).image ((z.sec x).barRed r.p a U))).leak
    (r.φCut z s V)≤a*((z.ev s x).image U).leak V:=by
 rw [←Hom.image_comp,←f.shutterBar_ey ha hx hw,Hom.image_comp,
   ←f.shutterBar_image ha]
 apply (Hom.leak_image_le _ _ _).trans
 exact (z.slot_spec_ev f.live f.ok.has hx 0).barRed_leak
  ((r.depth_nonneg z).trans ha) hb U V
set_option synthInstance.maxSize 2048 in
theorem contact_leak {y h} (d:z.Radix r.p r.w y x)
  (ha:r.depth z≤barLength z h) (U V):
  ((f.ok.panelBar ha).image (d.contact h U)).leak (r.φCut z s V)≤
   barLength z h*((z.ev s x).image U).leak V:=
 f.aperture_leak ha bl_le d.width (AlmostLE.of_le (by rw [d.sum];exact le_add_of_nonneg_right d.tail.1)) U V
set_option synthInstance.maxSize 2048 in
include f in
theorem plate_leak (U V):
  (r.plateCut z U).leak (r.φCut z s V)≤
   r.depth z*((z.ev s r.w).image U).leak V:=by
 have:=f.aperture_leak le_rfl (r.depth_le z) f.ok.width (AlmostLE.refl _) U V
 rwa [cut_self f.ok.has f.ok.width,Hom.bar_id,Screen.image_id,f.ok.panelBar_image] at this
end Aperture.Fits
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Prism
open NSA HX Growth
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
set_option synthInstance.maxSize 2048 in
def Lax (e x y:K):Prop:=x≤y∨OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (x-y) (e)
namespace Lax
variable {e f x y z u v:K}
omit [IsStrictOrderedRing K] in
set_option synthInstance.maxSize 2048 in
theorem of_le (h:x≤y):OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (x) (y):= .inl h
set_option synthInstance.maxSize 2048 in
theorem trans (h:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (x) (y)) (i:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (y) (z)):OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (x) (z):=by
 rcases h with h|h<;>rcases i with i|i
 · exact .inl (le_trans h i)
 · by_cases v:x≤z
   · exact .inl v
   · exact .inr ((Grow.of_abs_le (by rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge v))];exact (sub_le_sub_right h z).trans (le_abs_self _))).trans_much i)
 · by_cases v:x≤z
   · exact .inl v
   · exact .inr ((Grow.of_abs_le (by rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge v))];exact (sub_le_sub_left i x).trans (le_abs_self _))).trans_much h)
 · right
   rw [show x-z=x-y+(y-z) by abel]
   exact Much.add h i
set_option synthInstance.maxSize 2048 in
theorem weaken (h:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (x) (y)) (i:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (e) (f)):OAI.NumberTheory.RankCircuits.Square.Prism.Lax (f) (x) (y):=by
 exact h.imp_right (fun k=>Much.trans_grow k i)
set_option synthInstance.maxSize 2048 in
theorem add (h:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (x) (y)) (i:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (u) (v)):OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (x+u) (y+v):=by
 rcases h with h|h<;>rcases i with i|i
 · exact .inl (add_le_add h i)
 · by_cases v' :x+u≤y+v
   · exact .inl v'
   · right
     apply Grow.trans_much _ i
     apply Grow.of_abs_le
     rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge v'))]
     exact le_trans (by linarith:x+u-(y+v)≤u-v) (le_abs_self _)
 · by_cases v' :x+u≤y+v
   · exact .inl v'
   · right
     apply Grow.trans_much _ h
     apply Grow.of_abs_le
     rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge v'))]
     exact le_trans (by linarith:x+u-(y+v)≤x-y) (le_abs_self _)
 · right
   rw [show x+u-(y+v)=x-y+(u-v) by abel]
   exact Much.add h i
set_option synthInstance.maxSize 2048 in
theorem mul (h:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (x) (y)) (p:0≤z) (m:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (z*e) (f)):OAI.NumberTheory.RankCircuits.Square.Prism.Lax (f) (z*x) (z*y):=by
 rcases h with h|h
 · exact .inl (mul_le_mul_of_nonneg_left h p)
 by_cases n:z=0
 · exact .inl (by simp [n])
 right
 rw [←mul_sub]
 intro a
 have l:Grow 2 z⁻¹ z⁻¹:=Grow.refl _
 apply h
 simpa only [inv_mul_cancel_left₀ n] using (l.mul (m.trans a))
set_option synthInstance.maxSize 2048 in
theorem mul_bounded (h:OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (x) (y)) (p:0≤z) (m:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (z) (1)):OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (z*x) (z*y):=by
 apply h.mul p
 simpa only [one_mul] using m.mul (show Grow 2 e e from Grow.refl _)
set_option synthInstance.maxSize 2048 in
theorem sum {I:Type*} (s:Finset I) {f g:I→K}
  (h: ∀i∈ s,OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (f i) (g i)):
  OAI.NumberTheory.RankCircuits.Square.Prism.Lax (e) (∑i∈ s,f i) (∑i∈ s,g i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>exact of_le (by simp)
 | @insert i s hi ih=>
  rw [Finset.sum_insert hi,Finset.sum_insert hi]
  exact add (h i (Finset.mem_insert_self ..)) (ih (fun _ m=>h _ (Finset.mem_insert_of_mem m)))
end Lax
end OAI.NumberTheory.RankCircuits.Square.Prism
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
structure Scroll (k:Setup z) (p:HPrime) (w:(NSA.fixed ℝ)) where
 has:z.Has p
 pos:0<w
 small:k.f.Mod w
 regular:k.f.Mod w⁻¹
 n:(NSA.fixed ℕ)
 fills:k.LongSpan (n*w)
namespace Scroll
variable {p:HPrime} {w:(NSA.fixed ℝ)} (u:Scroll k p w)
open ShelfModel NSA.Transfer NSA.Transfer.Prog
section
private lemma floor63 {j:Stage} {x:fixed ℝ} {a:Sample→ℝ} (h:Rep j x a):
  Rep j (hnfloor x) (fun i=>⌊a i⌋₊):=by
 unfold hnfloor
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
theorem exists_scroll (p':z.Has p) (pos:0<w) (small:k.f.Mod w)
  (regular:k.f.Mod w⁻¹):Nonempty (Scroll k p w):=by
 let b:=k.W.v/w
 obtain ⟨n,lo,hi⟩: ∃n:(NSA.fixed ℕ),(n:(NSA.fixed ℝ))≤b∧b<n+1:=by
  have bp:0≤b:=div_nonneg k.W.v_pos.le pos.le
  obtain ⟨j,A,e⟩:=exists_rep_hy b
  have t:=phnat (α:=ℝ) (floor63 e)
  exact ⟨hnfloor b,(ple t e).mpr (((ple (pz j) e).mp bp).mono fun _ p=>Nat.floor_le p),
   (plt e (pa t (po j))).mpr (Filter.Eventually.of_forall fun _=>Nat.lt_floor_add_one _)⟩
 unfold b at lo hi
 have m:=B35.far ((B35.twoMod k.f).mul small) (Scale.lt_def.mp k.fw38) k.W.v_pos
 have e:=(div_lt_iff₀ pos).mp hi
 refine ⟨p',pos,small,regular,n,⟨mul_nonneg (trop_hnatCast n) pos.le,(le_div_iff₀ pos).mp lo⟩,?_⟩
 rw [add_mul,one_mul] at e
 linarith only [m,e]
theorem npos:0<u.n:=by
 apply (hnatCast_lt (α:=ℝ)).mp
 rw [hnatCast_zero]
 by_contra! e
 have m:=mul_nonpos_of_nonpos_of_nonneg e u.pos.le
 linarith only [m,u.fills.2,k.W.v_pos]
theorem nmod:k.W.Mod u.n:=by
 have a:=B35.down (B35.selfMod k.W) u.fills.1.1 u.fills.1.2
 have b:=a.mul (u.regular.mono k.fw38.le)
 rwa [mul_inv_cancel_right₀ u.pos.ne'] at b
def v (i:(NSA.fixed ℕ)):(NSA.fixed ℝ):=((min i u.n:(NSA.fixed ℕ)):(NSA.fixed ℝ))*w
def turn (i:(NSA.fixed ℕ)):=z.powMat p (((u.n-i)*z.step p w:(NSA.fixed ℕ)):(NSA.fixed ℤ))
theorem legal_v:Legal u.v:=by
 exact legal_fun fun J i hi=>Lift.plot_map₂ (·*·) (Lift.plot_map (fun i:ℕ=>(i:ℝ))
  (Lift.plot_map₂ min hi (legal_auto u.n J))) (legal_auto w J)
set_option synthInstance.maxSize 2048 in
theorem legal_turn:Legal u.turn:=by
 refine legal_fun fun J i hi=>?_
 have n:=Lift.plot_map (fun t:ℕ=>(t:ℤ)) (Lift.plot_map₂ (·*·)
  (Lift.plot_map₂ (·-·) (legal_auto u.n J) hi) (legal_auto (z.step p w) J))
 have q:Plot (fun j=>z.k.primePow p (((u.n-i j)*z.step p w:fixed ℕ):fixed ℤ)):=by
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) (legal_auto p J)) n)
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ _) q) (legal_auto _ _))
theorem v_last:u.v u.n=(u.n:(NSA.fixed ℝ))*w:=by rw [v,min_self]
theorem span:k.LongSpan (u.v u.n):=u.v_last.symm ▸ u.fills
theorem v_first:u.v 0=0:=by rw [v,min_eq_left u.npos.le,hnatCast_zero,zero_mul]
theorem filament (i):k.Filament (u.v i):=by
 rw [v]
 have:(0:(NSA.fixed ℝ))≤((min i u.n:(NSA.fixed ℕ)):(NSA.fixed ℝ))∧
   ((min i u.n:(NSA.fixed ℕ)):(NSA.fixed ℝ))≤u.n:=by
  exact ⟨trop_hnatCast _,hnatCast_le.mpr (min_le_right ..)⟩
 exact ⟨mul_nonneg this.1 u.pos.le,(mul_le_mul_of_nonneg_right this.2 u.pos.le).trans u.fills.1.2⟩
theorem step {i} (hi:i<u.n):z.Radix p w (u.v i) (u.v (i+1)):=by
 refine ⟨u.has,⟨u.pos.le,u.small.mono (k.fw38.le.trans k.wd38)⟩,(u.filament i).width,?_⟩
 have le:i+1≤u.n:=hnat_lt.mp hi
 rw [v,v,min_eq_left hi.le,min_eq_left le,hnatCast_add,hnatCast_one]
 ring
private theorem fare_mul (z:Station) (p:HPrime) (i e:(NSA.fixed ℕ)):
  z.fare p ((i*e:(NSA.fixed ℕ)):(NSA.fixed ℤ))=(i:(NSA.fixed ℝ))*z.fare p e:=by
 rw [Square.Params.fare,Square.Params.fare,hintCast_hnatCast,hintCast_hnatCast,hnatCast_mul]
 ring
private theorem fare (i:(NSA.fixed ℕ)):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.sharp.v) (z.fare p (((u.n-i)*z.step p w:(NSA.fixed ℕ)):(NSA.fixed ℤ))) (u.v u.n-u.v i)):=by
 have e:((u.n-i:(NSA.fixed ℕ)):(NSA.fixed ℝ))=u.n-((min i u.n:(NSA.fixed ℕ)):(NSA.fixed ℝ)):=by
  rw [eq_sub_iff_add_eq,←hnatCast_add,hnatCast_inj]
  rcases le_total i u.n with h|h
  · rw [min_eq_left h,tsub_add_cancel_of_le h]
  rw [min_eq_right h,tsub_eq_zero_of_le h,zero_add]
 have m:z.sharp.Mod ((u.n-i:(NSA.fixed ℕ)):(NSA.fixed ℝ)):=by
  exact B35.down (u.nmod.mono (k.wg38.trans z.sharp_ge)) (trop_hnatCast _)
    (hnatCast_le.mpr tsub_le_self)
 rw [fare_mul,v_last,v,←sub_mul,←e]
 have l:=Scale.Tiny.mul_mod (G:=z.sharp) (x:=z.fare p (z.step p w)-w) (z.step_sharp u.has u.pos.le) m
 rw [mul_comm,mul_sub] at l
 exact l
private theorem cover63 (i):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.sharp.v
   (u.v i+z.fare p (((u.n-i)*z.step p w:fixed ℕ):fixed ℤ)) (u.v u.n):=by
 exact B35.move (B35.left le_rfl (u.fare i)) (by apply le_of_eq;abel)
theorem pass (i):z.Pass (u.v i) (u.v u.n) (u.turn i):=
 ⟨(u.filament i).width,u.span.1.width,z.ok_powMat ..,by
   unfold turn
   exact B35.seq (B35.le (add_le_add_right (z.ht_powMat ..) _)) (u.cover63 i)⟩
theorem price (i):k.W.Mod (z.price (u.turn i)):=by
 unfold turn
 have lo:=B35.down (B35.selfMod k.W) (u.filament i).1 (u.filament i).2
 have hi:=B35.down (B35.selfMod k.W) u.span.1.1 u.span.1.2
 have h:=B35.approx (g:=k.W) (Scale.Tiny.mono (G:=z.sharp) (u.fare i) (k.wg38.trans z.sharp_ge)) (hi.sub lo)
 exact B35.down h.abs (z.price_nonneg _) (z.price_powMat ..)
theorem turn_step {i} (hi:i<u.n):u.turn (i+1)*z.shiftCode p w=u.turn i:=by
 rw [turn,Station.shiftCode,←z.powMat_add,turn,←hnatCast_add]
 have s:u.n-(i+1)+1=u.n-i:=by
  rw [←tsub_tsub,tsub_add_cancel_of_le]
  exact (le_tsub_iff_right hi.le).mpr ((add_comm _ _).trans_le (hnat_lt.mp hi))
 rw [←s,add_mul,one_mul]
theorem turn_last:u.turn u.n=1:=by
 have e:u.n-u.n=0:=tsub_self _
 rw [turn,e,zero_mul,hnatCast_zero,z.powMat_zero]
end
def embed (i:(NSA.fixed ℕ)):=z.vx (u.v i) (u.v u.n) (u.turn i)
set_option maxHeartbeats 860000 in
theorem embed_inj (i):(u.embed i).Injective:=by
 rw [embed,turn,z.powMat_ofNat]
 apply z.vx_nat_inj (u.filament i).width u.span.1.width
 · generalize ((_-_)*_:(NSA.fixed ℕ))=e
   open NSA.Pin21 hiding im ad ask in
    open NSA.Pin25 in
     refine (ask (ad (ad sx p) e) _).use ?_
   rintro ⟨⟨_,p⟩,e⟩
   exact pow_pos p.prop.pos _
 · rw [z.logSize_power]
   exact u.cover63 i
def draw (i):CutMap k.space (z.V (u.v i)):=
 (u.embed_inj i).cutMap.comp u.span.1.cutMap
theorem legal_embed:Legal u.embed:=by
 exact legal_fun fun J i hi=>((z.legal_vx.map (u.legal_v.map hi)).app
  (legal_auto (u.v u.n) J)).app (u.legal_turn.map hi)
theorem legal_draw:Legal u.draw:=by
 refine legal_fun fun J i hi=>?_
 have a:=z.legal_V.map (u.legal_v.map hi)
 have b:=legal_auto (z.V (u.v u.n)) J
 have e:=(((Hom.Injective.legal_cutMap.map a).app b).app (u.legal_embed.map hi)).app
  (plot_proof fun j=>u.embed_inj (i j))
 exact ((((CutMap.legal_comp.map (legal_auto k.space J)).app b).app a).app e).app
  (legal_auto u.span.1.cutMap J)
theorem draw_apply (i U):
 u.draw i U=(u.embed i).preimage (k.source (u.v u.n) U):=rfl
theorem tail {i} (hi:i<u.n) (U):
  (u.step hi).tailGrade (u.draw (i+1) U)=u.draw i U:=by
 rw [(u.step hi).tailGrade_apply,u.draw_apply,u.draw_apply,←Hom.preimage_comp]
 unfold embed Station.Radix.rear
 rw [←z.vx_mul (u.pass (i+1)) (u.step hi).tailPass,u.turn_step hi]
theorem tail_map {i} (hi:i<u.n) (Z):
  (u.step hi).tailGrade.map ((u.draw (i+1)).map Z)=(u.draw i).map Z:=by
 exact HX.Obj.Flag.ext (fun t=>u.tail hi (Z.cut t))
theorem last (Z):(u.draw u.n).map Z=u.span.1.cutMap.map Z:=by
 apply HX.Obj.Flag.ext;intro t
 rw [CutMap.cut_map,u.draw_apply,embed,u.turn_last,z.vx_one u.span.1.width,u.span.1.cut]
 apply HX.Obj.Sub.ext;intro x;simp
end Scroll
end OAI.NumberTheory.RankCircuits.SQ.Setup
namespace OAI.NumberTheory.RankCircuits.HX
section
open NSA Growth
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y:C.Obj} {s:Obs G} {U V:X.Sub}
theorem LeAt.im (h:(HX.LeAt (s) (U) (V))) (f:(HX.Hom (X) (Y))):(HX.LeAt (s) (f.image U) (f.image V)):=
 Hom.image_leAt.mpr (h.trans (Hom.image_leAt.mp (LeAt.refl _)))
theorem LeAt.pre (h:(HX.LeAt (s) (U) (V))) (f:(HX.Hom (Y) (X))):(HX.LeAt (s) (f.preimage U) (f.preimage V)):=
 Hom.image_leAt.mp ((Hom.image_leAt.mpr (LeAt.refl _)).trans h)
theorem EqAt.im (h:(HX.EqAt (s) (U) (V))) (f:(HX.Hom (X) (Y))):(HX.EqAt (s) (f.image U) (f.image V)):=
 ⟨h.1.im f,h.2.im f⟩
theorem EqAt.pre (h:(HX.EqAt (s) (U) (V))) (f:(HX.Hom (Y) (X))):(HX.EqAt (s) (f.preimage U) (f.preimage V)):=
 ⟨h.1.pre f,h.2.pre f⟩
end
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
namespace Scroll
variable {p:HPrime} {w:(NSA.fixed ℝ)} (u:Scroll k p w)
variable {U:k.space.Sub} {C:(NSA.fixed ℝ)}
theorem fixedTurn (i) (h:k.Fixed U):
  (HX.EqAt (NSA.Scale.eye (k.J) _) ((z.ver k.B (u.turn i)).preimage U) (U)):=by
 have a:(HX.LeAt (NSA.Scale.eye (k.J) _) ((z.ver k.B (u.turn i)).image U) (U)):=
  h _ (show k.J.Mod (z.price (u.turn i)) from (u.price i).mono k.wj38)
 have inj:=(z.ver_full k.live_B (show z.Cheap (u.turn i) from (u.price i).mono k.wd38)
  (Station.Radix.fullPow ..)).1
 have b:=a.eq_of_approx_dim (by rw [inj.dim_image];exact B35.le le_rfl)
 have c:=b.pre (z.ver k.B (u.turn i))
 rw [inj.preimage_image] at c
 exact c.symm
theorem restart (i) (h:k.Fixed U):
  (HX.EqAt (NSA.Scale.eye (k.J) _) (u.draw i U) (k.source (u.v i) U)):=by
 rw [draw_apply,embed,k.source_preimage (u.pass i)]
 exact (u.fixedTurn i h).pre _
theorem land [Soundness] [Tight] (i) (h:k.Clean C U)
  {s:Slot} (hs:s.Good k.f) {V} (v:k.Depicts s U V):
  (HX.LeAt (NSA.Scale.eye (k.f) _) ((z.ev s (u.v i)).image (u.draw i U)) (V)):=
 (((u.restart i h.fixed).1.weaken_eye (k.ft37.trans k.tj37)).im _).trans
  (v.ev_source hs h (u.filament i).1 (u.filament i).2)
private theorem moderate63 {G g:Scale} {a b c:G.R} (ma:g.Mod a.val)
  (step:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g.v ((0:G.R)+a).val (b+c).val)
  (sb:b≤0) (sc:c≤0):g.Mod b.val:=by
 have u:=Scale.R.val_le.mpr sb
 have v:=Scale.R.val_le.mpr sc
 rw [Scale.R.val_zero] at u v
 simp only [Scale.R.val_add,Scale.R.val_zero,zero_add] at step
 exact B35.bounded ma g.mod_zero (B35.seq step (B35.le (add_le_of_nonpos_right v))) (B35.le u)
set_option maxHeartbeats 940000 in
open Curve.Bundle in
theorem moderate [Tight] (i) (h:k.Clean C U):
  z.r.Mod ((z.sec (u.v i)).d (u.draw i U)):=by
 let V:=k.source (u.v u.n) U
 have arrow:(z.sec (u.v i)).Arrow (z.sec _) (u.embed i) _:=z.sec_arrow (u.pass i)
 have a:=arrow.grade ⊤ V
 rw [d_top,z.sec_vol,Hom.stop,top_inf_eq] at a
 have m:k.W.Mod ((z.sec (u.v u.n)).d V):=u.span.1.mod_degree h
 rw [draw_apply]
 change z.r.Mod ((z.sec (u.v i)).d ((u.embed i).preimage V))
 exact moderate63 (m.mono (k.wt38.trans k.tr37)) (B35.weaken z.on_h.2.le a)
  (z.sec_upper ((u.embed i).preimage V)) (z.sec_upper ((u.embed i).pass ⊤ V))
theorem read (h:k.Fixed U) {i} (hi:i<u.n):
  (HX.LeAt (NSA.Scale.eye (k.J) _) (k.source w U) ((u.step hi).headGrade (u.draw (i+1) U))):=by
 have eq:=k.source_one (u.step hi).head (u.step hi).width (by rw [(u.step hi).sum];exact le_add_of_nonneg_right (u.filament i).1) U
 rw [←eq,(u.step hi).headGrade_apply]
 exact ((u.restart _ h).2.trans (LeAt.of_le le_sup_right)).pre _
end Scroll
structure Pilot (k:Setup z) (w:(NSA.fixed ℝ)) (X:k.space.Flag) (A:(z.V w).Flag):Prop where
 fixed:k.FixedFlag X
 paid (t):k.W.Tiny (k.debt (X.cut t))
 fits:A.Fits k.f
 cut (t):(HX.EqAt (NSA.Scale.eye (k.f) _) (A.cut t) (k.source w (X.cut t)))
namespace Scroll
variable {p:HPrime} {w:(NSA.fixed ℝ)} (u:Scroll k p w)
include u in
theorem fwidth:k.Filament w:=⟨u.pos.le,(B35.far u.small (Scale.lt_def.mp k.fw38) k.W.v_pos).le⟩
variable [Tight] {X:k.space.Flag} {A:(z.V w).Flag}
theorem centerHead (h:k.Pilot w X A) {i} (hi:i<u.n) (t):
  (HX.EqAt (NSA.Scale.eye (k.f) _) (A.cut t) ((u.step hi).headGrade (u.draw (i+1) (X.cut t)))):=by
 let U:=X.cut t
 let ρ:=U.dim/z.G.res k.len
 have src {v} (hv:k.Filament v):
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res k.W.v) ((k.source v U).dim) (z.G.res v* ρ)):=by
  have m:k.W.Tiny (k.loss v U):=hv.lossTiny (h.fixed.cut t) (h.paid t)
  have e:k.loss v U=z.G.res v* ρ-(k.source v U).dim:=k.loss_eq hv.width U
  rw [e,Scale.R.val_sub] at m
  apply (C38.same k.wg38).mpr
  exact D37.flip m
 have d (i):(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res k.W.v) ((u.draw i U).dim) (z.G.res (u.v i)* ρ)):=by
  have e:=u.restart i (show k.Fixed U from h.fixed.cut t)
  apply (C38.same k.wg38).mpr
  exact AlmostEq.trans (Scale.Tiny.mono e.approx_dim k.wj38) ((C38.same k.wg38).mp (src (u.filament i)))
 refine (h.cut t).trans ?_
 have l:=u.read (show k.Fixed U from h.fixed.cut t) hi
 apply (l.weaken_eye (k.ft37.trans k.tj37)).eq_of_approx_dim
 have s:=(u.step hi).fork.dim (u.draw (i+1) U)
 rw [u.tail hi] at s
 have t:z.G.res (u.v (i+1))* ρ=z.G.res w* ρ+z.G.res (u.v i)* ρ:=by
  rw [(u.step hi).sum,Scale.res_add (u.small.mono (k.ft37.trans k.tg37)) ((u.filament i).width.2.mono z.dg35),add_mul]
 have p:=d (i+1)
 rw [←s,t] at p
 have q:=B35.left k.fw38.le ((C38.same k.wg38).mp p)
 rw [Scale.R.val_add,Scale.R.val_add] at q
 have a:=B35.right k.fw38.le ((C38.same k.wg38).mp (d i))
 have b:=B35.right k.fw38.le ((C38.same k.wg38).mp (src u.fwidth))
 exact B35.combine q (B35.plus b a) (by apply le_of_eq;abel)
end Scroll
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z}
namespace Scroll
variable {p:HPrime} {w:(NSA.fixed ℝ)} (u:Scroll k p w)
def score (c:z.G.R) (X Z:k.space.Flag) (i:(NSA.fixed ℕ)):z.G.R:=
 let Q:=(u.draw i).map X
 let F:=(u.draw i).map Z;
 -(z.sec (u.v i)).dg F+c*F.d Q^2-F.tr
set_option maxHeartbeats 860000 in
theorem legal_score:Legal u.score:=by
 refine legal_fun fun _ _ c=>plot_fun fun _ r _ x=>plot_fun fun _ s _ b=>plot_fun fun J t i a=>?_
 have v:=u.legal_v.map a
 have d:=z.legal_V.map v
 have l:=((CutMap.legal_map.map (legal_auto k.space J)).app d).app (u.legal_draw.map a)
 have q:=l.app ((x.reindex s).reindex t)
 have f:=l.app (b.reindex t)
 have de:=(((Curve.Bundle.legal_dg (W:=z.curve)).map d).app (z.legal_Vy.map v)).app (z.legal_sec.map v)
 have h:=(Scale.legal_pow 2).map (((HX.Obj.Flag.legal_d.map d).app f).app q)
 exact (Scale.legal_sub.map ((Scale.legal_add.map (Scale.legal_neg.map
  ((de.app f).app (legal_auto _ J)))).app ((Scale.legal_mul.map (((c.reindex r).reindex s).reindex t)).app h))).app
   ((HX.Obj.Flag.legal_tr.map d).app f)
theorem score_zero (c X Z):u.score c X Z 0=0:=by
 have e:=z.dim_V (u.filament 0).width
 have b: ∀U:(z.V (u.v 0)).Sub,U= ⊥ :=by
  intro U;apply Sub.dim_eq_zero.mp
  exact le_antisymm (U.dim_le.trans (by rw [e,u.v_first,Scale.res_zero])) U.dim_nonneg
 have f (F:(z.V (u.v 0)).Flag):F=0:=by
  exact HX.Obj.Flag.ext fun _=>(b _).trans (b _).symm
 unfold score
 rw [f ((u.draw 0).map Z),f ((u.draw 0).map X)]
 simp [Curve.Bundle.dg,Flag.d]
variable [Tight]
variable {X Z:k.space.Flag} {A:(z.V w).Flag} {C:(NSA.fixed ℝ)} {c:z.G.R}
variable (center:k.Pilot w X A) (clean:k.CleanFlag C Z)
variable (cn:0≤c) (cm:k.f.Mod c)
include center clean cn cm
theorem score_last:
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res k.f.v) (u.score c X Z u.n/z.G.res (u.v u.n)) (k.height Z+c*Z.nd X^2-Z.ntr)):=by
 have debt (t):k.f.Mod (k.debt (X.cut t)):=((center.paid t).mono k.fw38.le).mod
 unfold score
 rw [u.last Z,u.last X]
 dsimp only
 rw [sub_div,add_div,mul_div_assoc]
 have f:=k.ft37.trans k.tg37
 have a:=(C38.pass f).mp (u.span.height clean)
 have b:=(C38.pass f).mp (u.span.d_sq clean center.fixed debt)
 have r:=(C38.same f).mp (u.span.tr clean)
 apply (C38.pass f).mpr
 simp only [Scale.R.val_sub,Scale.R.val_add,Scale.R.val_mul]
 exact B35.combine (B35.plus a (B36.scale b (D37.lo cn) cm)) (B35.right le_rfl r)
  (by apply le_of_eq;abel)
theorem score_slope:
  ∃i,i<u.n∧
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res k.f.v) ((u.score c X Z (i+1)-u.score c X Z i)/z.G.res w) (k.height Z+c*Z.nd X^2-Z.ntr)):=by
 have n:z.G.Mod u.n:=u.nmod.mono k.wg38
 have l:Legal (u.score c X Z):=((u.legal_score.app (legal_auto c)).app (legal_auto X)).app (legal_auto Z)
 obtain ⟨i,hi,e⟩:=l.nat_step u.npos n
 refine ⟨i,hi,?_⟩
 rw [u.score_zero,sub_zero] at e
 have np:0<z.G.res u.n:=by
  have h:(1:(NSA.fixed ℝ))≤u.n:=by
   have l:=hnat_lt.mp u.npos
   rw [zero_add] at l
   simpa only [hnatCast_one] using (hnatCast_le (α:=ℝ)).mpr l
  exact zero_lt_one.trans_le (by simpa only [Scale.res_one] using B35.res z.G.mod_one n h)
 have vp:0<z.G.res (u.v u.n):=by rw [←u.span.unit];exact volumeUnit_pos _
 have b:=div_le_div_of_nonneg_right e vp.le
 have a:z.G.res (u.v u.n)=z.G.res u.n*z.G.res w:=by
  rw [u.v_last,Scale.res_mul n (u.small.mono (k.ft37.trans k.tg37))]
 nth_rw 1 [a] at b
 rw [mul_div_mul_left _ _ np.ne'] at b
 exact AlmostLE.trans (AlmostLE.of_le b) (u.score_last center clean cn cm)
theorem score_step {i} (hi:i<u.n):
  let V:=(u.draw (i+1)).map Z
  let F:=(u.step hi).headGrade.map V
  let I:=((u.step hi).contact 1).map V;
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res k.f.v) (-(z.sec w).dg F+c*F.d A^2-I.tr) (u.score c X Z (i+1)-u.score c X Z i)):=by
 dsimp only
 have mod (t):z.r.Mod ((z.sec _).d (((u.draw (i+1)).map Z).cut t)):=
  u.moderate _ (clean.cut t)
 have rfit:Z.Fits z.r:=by
  obtain ⟨b,m,box⟩:=clean.fits;exact ⟨_,m.mono (k.ft37.trans k.tr37),box⟩
 have a:=(u.step hi).charge_height 1 _ (rfit.map _) mod
 have one:barLength z 1=1:=by
  have l:1≤z.bar:=one_le_two.trans (B35.far (B35.twoMod z.u) z.gaps.2.1 z.gaps.2.2.1).le
  rw [barLength,Scale.res',max_eq_right zero_le_one,min_eq_right l,Scale.res_one]
 rw [one,one_mul,u.tail_map hi Z] at a
 have d:=mul_le_mul_of_nonneg_left
  ((u.step hi).fork.d_sq ((u.draw (i+1)).map Z) ((u.draw (i+1)).map X)) cn
 rw [u.tail_map hi Z,u.tail_map hi X,mul_add] at d
 have t:=(u.step hi).fork.tr ((u.draw (i+1)).map Z)
 rw [u.tail_map hi Z] at t
 have e:Twins k.f A ((u.step hi).headGrade.map ((u.draw (i+1)).map X)):=
  Twins.of_cut center.fits ((center.fixed.fits.map _).map _) (u.centerHead center hi)
 have tr:=(Twins.refl ((clean.fits.map (u.draw (i+1))).map (u.step hi).headGrade)).d_sq e
 have f:=k.ft37.trans k.tg37
 have j:=B35.weaken (k.ft37.trans k.tr37) ((C38.pass z.rG.le).mp a)
 have r:=B36.scale (B35.left (le_refl k.f) tr) (D37.lo cn) cm
 have d':=Scale.R.val_le.mpr d
 have t':=congrArg Scale.R.val t
 unfold score;dsimp only
 apply (C38.pass f).mpr
 simp only [Scale.R.val_sub,Scale.R.val_add,Scale.R.val_mul,Scale.R.val_neg] at d' t' j ⊢
 exact B35.combine j r (by linarith only [d',t'])
end Scroll
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Stage Real
variable {K:Type} [Field K]
structure Resolution where
 p:ℝ
 big:32≤p
namespace Resolution
variable (r:Resolution)
def gap:=exp (-256*r.p)
def radius:=exp (10^7*r.p)
def eta:=exp (-(10^9)*r.p)
lemma gap_pos:0<r.gap:=exp_pos _
lemma eta_pos:0<r.eta:=exp_pos _
lemma eta_small:r.eta≤r.gap:=exp_le_exp.mpr (by linarith only [r.big])
lemma gap_le:r.gap≤1:=exp_le_one_iff.mpr (by linarith only [r.big])
lemma radius_big:100≤r.radius:=by unfold radius;linarith only [r.big,add_one_le_exp (10^7*r.p)]
def coarse:Mesh:=⟨r.gap,exp (256*r.p),r.gap_pos,exp_le_exp.mpr (by linarith only [r.big])⟩
def fine:Mesh:=⟨r.eta,r.radius,r.eta_pos,exp_le_exp.mpr (by linarith only [r.big])⟩
def out:Mesh:=⟨r.eta,8*r.radius,r.eta_pos,by linarith only [r.eta_small,r.gap_le,r.radius_big]⟩
lemma room:3*r.coarse.rad+4≤r.radius:=by
 change 3*exp (256*r.p)+_≤_
 have a:1≤exp (256*r.p):=one_le_exp_iff.mpr (by linarith only [r.big])
 have b:8*exp (256*r.p)≤r.radius:=by
  exact (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 7]:(8:ℝ)≤exp 7)
   (exp_pos _).le).trans (by rw [←exp_add];exact exp_le_exp.mpr (by linarith only [r.big]))
 linarith only [a,b]
lemma coarse_size:Fintype.card r.coarse.I≤exp (600*r.p):=by
 refine r.coarse.short.trans ?_
 dsimp only [coarse]
 rw [gap,←exp_sub]
 refine (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 5]:(6:ℝ)≤exp 5)
  (exp_pos _).le).trans ?_
 rw [←exp_add];exact exp_le_exp.mpr (by linarith only [r.big])
lemma fine_size:Fintype.card r.fine.I≤exp (10^10*r.p):=by
 refine r.fine.short.trans ?_
 dsimp only [fine]
 rw [radius,eta,←exp_sub]
 refine (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 5]:(6:ℝ)≤exp 5)
  (exp_pos _).le).trans ?_
 rw [←exp_add];exact exp_le_exp.mpr (by linarith only [r.big])
lemma out_size:Fintype.card r.out.I≤exp (10^10*r.p):=by
 refine r.out.short.trans ?_
 dsimp only [out]
 rw [radius,eta,mul_div_assoc,←mul_assoc,←exp_sub]
 refine (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 48]:(6:ℝ)*8≤exp 48)
  (exp_pos _).le).trans ?_
 rw [←exp_add];exact exp_le_exp.mpr (by linarith only [r.big])
variable {R:Stage K}
def After (f:R.A→R.A) (l:Line) (a:ℝ) (x:R.A):=
 ∀p:R.Point,R.Mark l (a*p.r) (f (p.e x))
def Small (axis:Axis) (f:R.A→R.A) (x:R.A):=
 ∀m:Line,m.axis=axis→After f m (-r.radius) x
structure Prepared (axis:Axis) (x:R.A):Prop where
 first:R.Bounded (Line.base axis) r.coarse.rad x
 bin k:r.Small axis (R.box (Line.base axis) (r.coarse.label k) (r.coarse.right k)) x
 sign (l:Line):l.axis=axis→
  After (R.high l 0) l (2*r.gap) x∧r.Small axis (R.high l 0) x
variable {r} {f:R.A→R.A} {l:Line} {a:ℝ} {x y:R.A} {axis:Axis}
lemma after_iff (h:R.Matches f x y):After f l a x↔R.Slope l a y:=by
 unfold After Slope;exact forall_congr' fun p=>by rw [h p]
lemma Small.bound (g:r.Small axis f x) (h:R.Matches f x y) (hl:l.axis=axis):
   R.Bounded l r.radius y:=
 ⟨(after_iff h).mp (g _ hl),(after_iff h).mp (g (-l) hl)⟩
lemma After.keep (g:After f l a x) {u:Cuts} {i}
  (h:R.Matches (u.act R) x y) (hu:u.Over i) (hi:l.axis≠i)
  (e:Function.Commute f (u.act R)):
  After f l a y:=by
 intro p
 rw [h p,e _]
 exact hu.mark hi (g p)
lemma Prepared.take (g:r.Prepared axis x) {u:Cuts} {i}
  (h:R.Matches (u.act R) x y) (hu:u.Over i) (hi:axis≠i):
  r.Prepared axis y where
 first:=
  ⟨fun p=>by rw [h p];exact hu.mark hi (g.first.lo p),
   fun p=>by rw [h p];exact hu.mark hi (g.first.hi p)⟩
 bin k m hm:=(g.bin k m hm).keep h hu (hm ▸ hi) (hu.comm_box hi _ _)
 sign l hl:=
  let e:=hu.comm (R:=R) (l:=l) (hl ▸ hi) 0
  ⟨(g.sign l hl).1.keep h hu (hl ▸ hi) e,
   fun m hm=>((g.sign l hl).2 m hm).keep h hu (hm ▸ hi) e⟩
end Resolution
namespace Game
open Resolution
private lemma lines {G:Game K} {P:Line→G.Scope→Prop} {g}
  (h: ∀l,G.Get g (P l)):
  G.Get (g-8) (fun U=> ∀l,P l U):=by
 let:=Fintype.ofFinite Line
 refine Get.batch h _ ?_
 have n:=Fintype.card_le_of_injective (fun l:Line=>(l.axis,l.fst,l.snd))
  (by rintro ⟨i,r,s,h⟩ ⟨j,t,u,f⟩ e;cases e;rfl)
 simp only [Axis,Fintype.card_prod,Fintype.card_fin] at n
 rw [show g-(g-8)=8 by ring]
 have q:(Fintype.card Line:ℝ)≤7*(3*3):=by exact_mod_cast n
 have k:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2)
  (show (2:ℝ)≤exp 1 by linarith only [add_one_le_exp 1]) 8
 rw [←exp_nat_mul] at k
 norm_num at k
 linarith only [q,k]
variable (G:Game K) [G.Live] {r:Resolution} {x:G.Signal}
private lemma bound (hx:Integer (100000*r.p) x):
  G.Get (50000*r.p) (fun U=> ∀w∈U,∀l,w.Slope l (-r.radius) x):=by
 have hr:=r.big
 refine (lines (Live.compact (by linarith only [hr]) hx)).use (by linarith only [hr]) ?_
 exact fun _ h w hw l=>(h l w hw).lower (neg_le_neg (exp_le_exp.mpr (by linarith only [hr])))
private lemma sign (hx:Integer r.p x) (axis) (l:Line):
  G.Get (3*r.p) (fun U=> ∀w∈U,
   After (w.R.high l 0) l (2*r.gap) (w.e x)∧r.Small axis (w.R.high l 0) (w.e x)):=by
 have hr:=r.big
 refine (G.scatter (show 1≤4*r.p by linarith only [hr]) (hx.mono (by linarith only [hr])) l).bind (by linarith only [hr]) ?_
 rintro U ⟨y,_,hy,h⟩
 refine (G.bound (r:=r) ((hy false).mono (by linarith only [hr]))).use (by linarith only [hr]) ?_
 intro V g sub w hw
 obtain ⟨e,s⟩:=h w (sub hw) false
 exact ⟨(after_iff e).mpr (s.lower (by
  refine (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]:(2:ℝ)≤exp 1)
   r.gap_pos.le).trans ?_
  rw [gap,←exp_add];exact exp_le_exp.mpr (by linarith only [hr]))),
  fun m _=>(after_iff e).mpr (g w hw m)⟩
private lemma cell (hx:Integer r.p x) (axis) (k:r.coarse.I):
  G.Get (900*r.p) (fun U=> ∀w∈U,r.Small axis
   (w.R.box (Line.base axis) (r.coarse.label k) (r.coarse.right k)) (w.e x)):=by
 have hr:=r.big
 have h:=G.take_int (show 1≤1000*r.p by linarith only [hr]) (hx.mono (by linarith only [hr])) (Line.base axis)
 refine (h (r.coarse.label k)).bind (by linarith only [hr]) ?_
 rintro U ⟨y,hy,f⟩
 refine (h (r.coarse.right k)).bind (by linarith only [hr]) ?_
 rintro V ⟨z,hz,g⟩
 refine (G.bound (r:=r) ((hy.sub hz).mono (by linarith only [hr]))).use (by linarith only [hr]) ?_
 intro W t sv su w hw m _
 have b:=t w hw m
 rw [Watch.Slope,map_sub] at b
 exact (after_iff ((f w (su hw)).diff (g w (sv hw)))).mpr b
theorem prepare (hx:Integer r.p x) (axis):
  G.Get (2*r.p) (fun U=> ∀w∈U,r.Prepared axis (w.e x)):=by
 have hr:=r.big
 have f:=lines (Live.compact (G:=G) (show 1≤4*r.p by linarith only [hr]) (hx.mono (by linarith only [hr])))
 have s:=lines (G.sign hx axis)
 have c:=Get.batch (G.cell hx axis) (10*r.p) (r.coarse_size.trans (exp_le_exp.mpr (by linarith only [hr])))
 refine (((f.both s (c:=2*r.p+1) (by linarith only [hr]) (by linarith only [hr]))).both c le_rfl (by linarith only [hr])).map ?_
 rintro U ⟨⟨first,sg⟩,bin⟩ w hw
 have e': -r.coarse.rad≤ -exp (32*(4*r.p)):=neg_le_neg (exp_le_exp.mpr (by linarith only [hr]))
 exact ⟨⟨(first _ w hw).lower e',(first _ w hw).lower e'⟩,
  fun k=>bin k w hw,fun l _=>sg l w hw⟩
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow
variable {W W' :Type*} {α:W→Type} {β:W'→Type} {ι:Type}
namespace SlotList
variable {V:Type*} [AddCommMonoid V] (l l' :SlotList W)
theorem size_ofFamily [Fintype ι] (f:ι→W):
 (ofFamily f).size= Fintype.card ι:=rfl
theorem size_nil:(nil W).size=0:=Fintype.card_empty
theorem size_single (w:W):(single w).size=1:=Fintype.card_unit
theorem size_prod:(l.prod l').size=l.size+l'.size:=Fintype.card_sum
theorem size_pi [Fintype ι] (d:ι→SlotList W):
 (pi d).size= ∑i,(d i).size:=Fintype.card_sigma
theorem size_map (f:W→W'):(l.map f).size=l.size:=rfl
theorem total_ofFamily [Fintype ι] (f:ι→W) (g:W→V):
 (ofFamily f).total g= ∑i,g (f i):=rfl
theorem total_nil (g:W→V):(nil W).total g=0:=
 Fintype.sum_empty (fun i:Empty=>g (Empty.elim i))
theorem total_single (w:W) (g:W→V):(single w).total g= g w:=
 Fintype.sum_unique (fun _:Unit=>g w)
theorem total_prod (g:W→V):(l.prod l').total g=l.total g+l'.total g:=
 Fintype.sum_sum_type _
theorem total_pi [Fintype ι] (d:ι→SlotList W) (g:W→V):
  (pi d).total g= ∑i,(d i).total g:=
 Fintype.sum_sigma _
theorem total_map (f:W→W') (g:W'→V):
 (l.map f).total g=l.total (fun w=>g (f w)):=rfl
theorem total_const (v:V):l.total (fun _=>v)=l.size•v:=by
 simp [total,size]
theorem total_add (f g:W→V):
  l.total (fun w=>f w+g w)=l.total f+l.total g:=
 Finset.sum_add_distrib
theorem all_ofFamily [Fintype ι] (f:ι→W) (p:W→Prop):
 (ofFamily f).All p↔ ∀i,p (f i):= .rfl
theorem all_nil {p:W→Prop}:(nil W).All p:=
 fun i=>Empty.elim i
theorem all_single (w:W) (p:W→Prop):
   (single w).All p↔p w:=
 ⟨fun h=>h (),fun h _=>h⟩
theorem all_prod (p:W→Prop):
  (l.prod l').All p↔l.All p∧l'.All p:=
 Sum.forall
theorem all_pi [Fintype ι] (d:ι→SlotList W) (p:W→Prop):
  (pi d).All p↔ ∀i,(d i).All p:=
 Sigma.forall
theorem all_map (f:W→W') (p:W'→Prop):
 (l.map f).All p↔l.All (fun w=>p (f w)):= .rfl
def bag:Multiset W:=l.total fun w=>{w}
theorem bag_nil:(nil W).bag=0:=total_nil _
theorem bag_single (w:W):(single w).bag={w}:=total_single _ _
theorem bag_prod:(l.prod l').bag=l.bag+l'.bag:=total_prod _ _ _
theorem bag_pi [Fintype ι] (d:ι→SlotList W):
 (pi d).bag= ∑i,(d i).bag:=total_pi _ _
theorem bag_eq_map:l.bag= Finset.univ.val.map l.slot:=by
 symm
 rw [←Multiset.sum_map_singleton (Finset.univ.val.map l.slot),Multiset.map_map]
 rfl
theorem bag_map (f:W→W'):
 (l.map f).bag=l.bag.map f:=by rw [bag_eq_map,bag_eq_map,Multiset.map_map];rfl
theorem card_bag:l.bag.card=l.size:=by
 simp [bag_eq_map,size]
theorem total_bag (f:W→V):l.total f=(l.bag.map f).sum:=by
 rw [bag_eq_map,Multiset.map_map];rfl
theorem mem_bag {w:W}:w∈l.bag↔ ∃i,l.slot i=w:=by simp [bag_eq_map]
theorem slot_mem (i:l.I):l.slot i∈l.bag:=l.mem_bag.mpr ⟨i,rfl⟩
theorem all_bag (p:W→Prop):l.All p↔ ∀w∈l.bag,p w:=by simp [mem_bag,All]
theorem fiber_card [DecidableEq W] (w:W) [Fintype {i // l.slot i=w}]:
  Fintype.card {i // l.slot i=w}=l.bag.count w:=by
 rw [Fintype.card_subtype,bag_eq_map,Multiset.count_map]
 simp_rw [@eq_comm _ _ w]
 rfl
theorem bag_eq_iff:l.bag=l'.bag↔ ∃e:l.I≃l'.I, ∀i,l.slot i=l'.slot (e i):=by
 constructor
 · classical
   intro he
   let f (w:W):{i // l.slot i=w}≃{i // l'.slot i=w}:=
    Fintype.equivOfCardEq (by rw [fiber_card,fiber_card,he])
   exact ⟨Equiv.ofFiberEquiv f,fun i=>(Equiv.ofFiberEquiv_map f i).symm⟩
 · rintro ⟨e,h⟩
   unfold bag total
   exact Fintype.sum_equiv e _ _ (fun i=>by rw [h])
theorem bag_onto:Function.Surjective (@bag W):=by
 intro b
 induction b using Multiset.induction_on with
 | empty=>exact ⟨_,bag_nil⟩
 | @cons w b ih=>
  obtain ⟨d,rfl⟩:=ih
  exact ⟨(single w).prod d,by simp [SlotList.size_ofFamily,SlotList.size_nil,SlotList.size_single,SlotList.size_prod,SlotList.size_pi,SlotList.size_map,SlotList.total_ofFamily,SlotList.total_nil,SlotList.total_single,SlotList.total_prod,SlotList.total_pi,SlotList.total_map,SlotList.all_ofFamily,SlotList.all_nil,SlotList.all_single,SlotList.all_prod,SlotList.all_pi,SlotList.all_map,SlotList.bag_nil,SlotList.bag_single,SlotList.bag_prod,SlotList.bag_pi,SlotList.bag_map,SlotList.card_bag]⟩
def ofBag (b:Multiset W):SlotList W:=(bag_onto b).choose
theorem bag_ofBag (b:Multiset W):(ofBag b).bag=b:=(bag_onto b).choose_spec
variable {l l'}
theorem total_congr {f g:W→V} (h:l.All fun w=>f w= g w):
  l.total f=l.total g:=
 Finset.sum_congr rfl (fun i _=>h i)
theorem total_le [PartialOrder V] [IsOrderedAddMonoid V]
  {f g:W→V} (h:l.All fun w=>f w≤ g w):
  l.total f≤l.total g:=
 Finset.sum_le_sum (fun i _=>h i)
theorem total_nn [PartialOrder V] [IsOrderedAddMonoid V]
  {f:W→V} (h:l.All fun w=>0≤ f w):0≤l.total f:=
 Finset.sum_nonneg (fun i _=>h i)
theorem total_bound {f:W→ℝ} {r:ℝ} (h:l.All fun w=>f w≤r):
  l.total f≤l.size*r:=
 (total_le h).trans_eq (by rw [total_const,nsmul_eq_mul])
theorem All.imp {p q:W→Prop} (hp:l.All p) (h: ∀w,p w→q w):
  l.All q:=
 fun i=>h _ (hp i)
theorem All.sub {p:W→Prop} (hp:l.All p) (h:l'.bag≤l.bag):
  l'.All p:=
 fun i=>l.all_bag p |>.mp hp _ (Multiset.mem_of_le h (l'.slot_mem i))
theorem size_mono (h:l'.bag≤l.bag):l'.size≤l.size:=by
 simpa only [card_bag] using Multiset.card_le_card h
end SlotList
end OAI.NumberTheory.EllipticRank.Gems
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow
variable {W W' :Type*} {α:W→Type} {β:W'→Type} {ι:Type}
variable [Fintype ι]
namespace SlotList
variable (f:W→W')
theorem ofFamily_congr {x y:ι→W} (h: ∀i,x i=y i):
  ofFamily x=ofFamily y:=
 congrArg ofFamily (funext h)
theorem map_nil:(nil W).map f=nil _:=
 ofFamily_congr fun i=>Empty.elim i
theorem map_single (w:W):(single w).map f= single (f w):=rfl
theorem map_prod (l m:SlotList W):
  (l.prod m).map f=(l.map f).prod (m.map f):=
 ofFamily_congr (by rintro (_|_)<;>rfl)
theorem map_pi (l:ι→SlotList W):
 (pi l).map f= pi (fun i=>(l i).map f):=rfl
theorem map_map {V:Type*} (g:W'→V) (l:SlotList W):
 (l.map f).map g=l.map (fun w=>g (f w)):=rfl
theorem map_congr {f g:W→W'} {l:SlotList W} (h:l.All fun w=>f w= g w):
 l.map f=l.map g:=ofFamily_congr h
theorem slots_ctx (l:SlotList W):(l.ctx α).toSlotList=l:=rfl
end SlotList
namespace Ctx
theorem slots_single (w:W):(single α w).toSlotList= .single w:=rfl
theorem slots_ofFamily (t:ι→W):
 (ofFamily α t).toSlotList= .ofFamily t:=rfl
theorem slots_prod (c d:Ctx α):
 (c.prod d).toSlotList=c.toSlotList.prod d.toSlotList:=rfl
theorem slots_pi (t:ι→Ctx α):
 (pi t).toSlotList= .pi (fun i=>(t i).toSlotList):=rfl
end Ctx
theorem Rename.slots_ctx (ρ:Rename α β) (c:Ctx α):
 (ρ.ctx c).toSlotList=c.toSlotList.map ρ.slot:=rfl
variable {P:Ports}
namespace Block
theorem slots_nil:(nil:Block α P).slots= .nil _:=rfl
theorem slots_noop (c:Ctx α):
 (noop (P:=P) c).slots=c.toSlotList:=rfl
theorem slots_mk (c:Ctx α) (s) (t:Test P c.Ω):
 (mk c s t).slots=c.toSlotList:=rfl
theorem slots_prod (A B:Block α P):
 (A.prod B).slots=A.slots.prod B.slots:=rfl
theorem slots_pi (A:ι→Block α P):
 (pi A).slots= .pi (fun i=>(A i).slots):=rfl
theorem slots_map (ρ:Rename α β) (A:Block α P):
 (A.map ρ).slots=A.slots.map ρ.slot:=rfl
theorem slots_c (A:Block α P):A.c.toSlotList=A.slots:=rfl
end Block
variable {g:Grid} {X Y:Shape g} {C:Catalog g}
namespace Bundle
variable (x:Bundle C X)
theorem slots_eq:x.slots=x.l.map .key:=rfl
theorem l_prod (y:Bundle C Y):(x.prod y).l=x.l.prod y.l:=rfl
theorem l_pi {Z:ι→Shape g} (z: ∀i,Bundle C (Z i)):
 (pi z).l= .pi (fun i=>(z i).l):=rfl
theorem l_single (k:C.Key):(single C k).l= .single k:=rfl
theorem l_nil:(nil C).l= .nil _:=rfl
theorem l_turn (e:X.Iso Y):(x.turn e).l=x.l:=rfl
theorem slots_ctx:x.ctx.toSlotList=x.slots:=rfl
theorem slots_proj (b:Bundle C (X.prod Y)) (s d:ℝ):
 (b.proj (P:=P) s d).slots=b.slots:=rfl
theorem slots_read {Λ:Type} (d:ℝ) (f:X.Label→Λ):
 (x.read (P:=P) d f).slots=x.slots:=rfl
theorem slots_prod (y:Bundle C Y):
 (x.prod y).slots=x.slots.prod y.slots:=SlotList.map_prod ..
theorem slots_pi {Z:ι→Shape g} (z: ∀i,Bundle C (Z i)):
 (pi z).slots= .pi (fun i=>(z i).slots):=rfl
end Bundle
theorem SlotList.l_wrap (l:SlotList C.Key):(l.wrap C).l=l:=rfl
theorem Catalog.Fork.l_input {C:Catalog.{0,0} g} (f:C.Fork):
 f.input.l= f.src:=rfl
theorem Catalog.Slot.all_key (k:C.Key) (p:C.Key→Prop):
 Catalog.Slot.All p (.key k)↔p k:= .rfl
theorem Catalog.Slot.all_aux (a:C.Aux) (p:C.Key→Prop):
 Catalog.Slot.All p (.aux a):=trivial
example (x:Bundle C X) (k:C.Key):
  ((x.prod (.single C k)).proj (P:=P) 0 1).slots.size=x.l.size+1:=by
 simp only [SlotList.size_ofFamily,SlotList.size_nil,SlotList.size_single,SlotList.size_prod,SlotList.size_pi,SlotList.size_map,SlotList.total_ofFamily,SlotList.total_nil,SlotList.total_single,SlotList.total_prod,SlotList.total_pi,SlotList.total_map,SlotList.all_ofFamily,SlotList.all_nil,SlotList.all_single,SlotList.all_prod,SlotList.all_pi,SlotList.all_map,SlotList.bag_nil,SlotList.bag_single,SlotList.bag_prod,SlotList.bag_pi,SlotList.bag_map,SlotList.card_bag,SlotList.bag_ofBag,SlotList.map_nil,SlotList.map_single,SlotList.map_prod,SlotList.map_pi,SlotList.map_map,SlotList.slots_ctx,Ctx.slots_single,Ctx.slots_ofFamily,Ctx.slots_prod,Ctx.slots_pi,Rename.slots_ctx,Block.slots_nil,Block.slots_noop,Block.slots_mk,Block.slots_prod,Block.slots_pi,Block.slots_map,Block.slots_c,Bundle.slots_eq,Bundle.l_prod,Bundle.l_pi,Bundle.l_single,Bundle.l_nil,Bundle.l_turn,Bundle.slots_ctx,Bundle.slots_proj,Bundle.slots_read,SlotList.l_wrap,Catalog.Fork.l_input,Catalog.Slot.all_key,Catalog.Slot.all_aux]
example (x:Bundle C X) (y:Bundle C Y) (f:C.Slot→ℝ):
  (x.prod y).ctx.toSlotList.total f=x.slots.total f+y.slots.total f:=by
 simp only [SlotList.size_ofFamily,SlotList.size_nil,SlotList.size_single,SlotList.size_prod,SlotList.size_pi,SlotList.size_map,SlotList.total_ofFamily,SlotList.total_nil,SlotList.total_single,SlotList.total_prod,SlotList.total_pi,SlotList.total_map,SlotList.all_ofFamily,SlotList.all_nil,SlotList.all_single,SlotList.all_prod,SlotList.all_pi,SlotList.all_map,SlotList.bag_nil,SlotList.bag_single,SlotList.bag_prod,SlotList.bag_pi,SlotList.bag_map,SlotList.card_bag,SlotList.bag_ofBag,SlotList.map_nil,SlotList.map_single,SlotList.map_prod,SlotList.map_pi,SlotList.map_map,SlotList.slots_ctx,Ctx.slots_single,Ctx.slots_ofFamily,Ctx.slots_prod,Ctx.slots_pi,Rename.slots_ctx,Block.slots_nil,Block.slots_noop,Block.slots_mk,Block.slots_prod,Block.slots_pi,Block.slots_map,Block.slots_c,Bundle.slots_eq,Bundle.l_prod,Bundle.l_pi,Bundle.l_single,Bundle.l_nil,Bundle.l_turn,Bundle.slots_ctx,Bundle.slots_proj,Bundle.slots_read,SlotList.l_wrap,Catalog.Fork.l_input,Catalog.Slot.all_key,Catalog.Slot.all_aux]
end OAI.NumberTheory.EllipticRank.Gems
end
end
end
