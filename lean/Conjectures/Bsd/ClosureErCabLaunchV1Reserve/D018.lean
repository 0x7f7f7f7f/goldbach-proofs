import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B030
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B010
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D012
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B021
import Mathlib.Basic.Real.Basic
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B076Row
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
lemma Model.mon_ratio (E:Model) {g:ℂ ≃+* ℂ} {d:ℕ} (i:Weight d) (x:E.Match g):
  g (E.T.mon d i (E.first x))=
   E.ratio x^ d* E.T.mon d i (E.second x):=by
 obtain ⟨h,k⟩:=mem_weights.mp i.property
 simp only [Theta.mon,map_mul,map_pow,sigma_ratio,X_ratio,Y_ratio,mul_pow]
 rw [mul_mul_mul_comm ((E.ratio x)^ _) _ ((_^ _)^ _),
  mul_mul_mul_comm (_*_) _ ((_^ _)^ _), ←pow_mul, ←pow_mul,
  ←pow_add, ←pow_add,add_assoc,weight_eq k,Nat.sub_add_cancel h]
namespace Job.Detector
variable {E:Env} (J:Job E)
lemma X_mem {z} (hz:pr z∈ J.full):E.T.X z∈ J.S:=by
 by_cases h:pr z= 0
 · rw [E.T.X_period h]
   exact J.S.one_mem
 rw [E.T.X_of_ne h]
 exact J.S.mul_mem (J.S.pow_mem (J.sigma_mem hz) _) (J.x_mem hz)
lemma Y_mem {z} (hz:pr z∈ J.full):E.T.Y z∈ J.S:=by
 by_cases h:pr z= 0
 · rw [E.T.Y_period h]
   rcases sq_eq_one_iff.mp (eps_sq h) with a|a<;> simp [a]
 rw [E.T.Y_of_ne h]
 exact J.S.mul_mem (J.S.pow_mem (J.sigma_mem hz) _) (J.y_mem hz)
lemma mon_mem {z} (hz:pr z∈ J.full) (d i:ℕ):E.T.mon d i z∈ J.S:=
 J.S.mul_mem (J.S.mul_mem (J.S.pow_mem (J.sigma_mem hz) _)
  (J.S.pow_mem (X_mem J hz) _)) (J.S.pow_mem (Y_mem J hz) _)
lemma coeff_mem {d:ℕ} {c:Weight d→ ℂ}
  (h: ∀ z,pr z∈ J.full→ (∑ i,c i* E.T.mon d i z)∈ J.S) (i):
  c i∈ J.S:=by
 apply J.mem_of_fixed
 intro g hg
 let c' :=fun i=> g (c i)
 suffices c'= c from congrFun this i
 obtain ⟨s,ss,card⟩:=E.infinite_of_seeds.exists_subset_card_eq (d+1)
 apply (E.T.monMap_bijective d).injective
 refine Subtype.ext (Theta.Sec.ext_finset (E.T.monMap d c').property
  (E.T.monMap d c).property s (by omega) ?_)
 intro P hp
 obtain ⟨z,rfl⟩:=pr_surjective P
 refine ⟨_,rfl,?_⟩
 have hz:pr z∈ J.full:=E.seed_le_level _ (ss hp)
 rw [Theta.monMap_apply,Theta.monMap_apply,←hg _ (h z hz),map_sum]
 exact Finset.sum_congr rfl fun j _=> by rw [map_mul,hg _ (mon_mem J hz d j)]
end Job.Detector
end OAI.NumberTheory.RankCircuits.EC
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Job.Detector
variable {E:Env} (J:Job E) (x:Grid J.d)
lemma exists_tau: ∃ z,pr z∈ grid 2∧ pr z≠ 0:=by
 obtain ⟨P,h⟩:=exists_order 2 (by decide)
 obtain ⟨z,rfl⟩:=pr_surjective P
 exact ⟨z,by rw [mem_grid,←h,addOrderOf_nsmul_eq_zero],
  fun e=> by simp [e] at h⟩
def tau:Z:=exists_tau.choose
lemma grid_tau:pr tau∈ grid 2:=exists_tau.choose_spec.1
lemma tau_ne:pr tau≠ 0:=exists_tau.choose_spec.2
lemma tau_full:pr tau∈ J.full:=E.grid_level _ (grid_mono
 (dvd_mul_of_dvd_left (by decide:2∣ 32) _) grid_tau)
lemma x_full:pr x.up∈ J.full:=
 E.grid_level _ (grid_mono (J.d_dvd.trans J.main_dvd) x.up_mem)
def W (y:Z):ℂ:=
 (E.T.psi (x.up+ tau) (J.d• y)* E.T.psi (-tau) (J.d• y))*
  phase (-(J.d• x.up)) y^ 2
abbrev deg:ℕ:=2*J.d^2
def detect (y:Z):=W J x y/ E.T.X (J.d• y)
lemma shift (t:Grid J.d) (y):
  detect J x (t.up+y)= Grid.chi J.d x t* detect J x y:=by
 have h:pr (J.d• t.up)= 0:=by rw [map_nsmul]; exact t.up_mem
 unfold detect W
 rw [smul_add,E.T.psi_period h,E.T.psi_period h,E.T.sec_X.per h,phase.add_right,
  phase.neg_left,phase.nsmul_left,phase_swap x.up t.up,Grid.chi_def,pow_mul]
 rw [inv_pow,inv_inv,mul_pow,mul_mul_mul_comm (mult _ _) _ (mult _ _),←sq]
 simp only [zpow_ofNat]
 rw [mul_assoc,mul_div_mul_left _ _ (pow_ne_zero 2 (mult_ne _ _)),←mul_div_assoc]
 rw [mul_left_comm (E.T.psi _ _* E.T.psi _ _) _ _]
lemma W_sec:E.T.Sec (deg J) 0 (W J x):=by
 have h:pr (-(J.d• x.up))= 0:=by
  rw [map_neg,map_nsmul,mem_grid.mp x.up_mem,neg_zero]
 exact ((((E.T.sec_psi _).mul (E.T.sec_psi _)).pull_nat J.d).mul
  (E.T.sec_phase_sq h)).adjust
   (by unfold deg; push_cast; ring) (by simp)
lemma W_mem {y} (h:pr y∈ J.full):W J x y∈ J.S:=by
 have hd:pr (J.d• y)∈ J.full:=by rw [map_nsmul]; exact J.full.nsmul_mem h _
 exact J.S.mul_mem (J.S.mul_mem
   (J.psi_mem (by rw [map_add]; exact J.full.add_mem (x_full J x) (tau_full J)) hd)
   (J.psi_mem (by rw [map_neg]; exact J.full.neg_mem (tau_full J)) hd))
  (J.S.pow_mem (J.phase_mem (by
   rw [map_neg,map_nsmul]
   exact J.full.neg_mem (J.full.nsmul_mem (x_full J x) _)) h) _)
lemma detect_mem {y} (h:pr y∈ J.full):detect J x y∈ J.S:=
 J.S.div_mem (W_mem J x h) (X_mem J (by rw [map_nsmul]; exact J.full.nsmul_mem h _))
variable (e:ℂ ≃+* Cp E.ell)
lemma W_v (y):
  (World.v (World.fin e)) (W J x y)/ E.weight (World.fin e) (deg J) 0 y=
   E.delta (World.fin e) (J.d• pr y+ (pr x.up+ pr tau))* E.delta (World.fin e) (J.d• pr y+ -pr tau):=by
 have b:=torsion_of_grid grid_tau
 have a:=(torsion_of_grid x.up_mem).add b
 rw [W,map_mul,map_pow,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_phase,one_pow,mul_one,map_mul,E.v_psi,E.v_psi,
  map_add,map_neg,map_nsmul,E.logN_add_tors (World.fin e) _ a,E.logN_add_tors (World.fin e) _ b.neg,
  E.logN_nsmul,E.weight_zero,deg]
 push_cast
 rw [div_eq_iff (by positivity),mul_mul_mul_comm,←Real.exp_add]
 ring_nf
lemma W_bound (y):(World.v (World.fin e)) (W J x y)/ E.weight (World.fin e) (deg J) 0 y≤ 1:=by
 rw [W_v]
 rw [E.delta_good e E.ell_good,E.delta_good e E.ell_good]
 exact mul_le_one₀ (E.rho_basic _ _).2.1 (E.rho_basic _ _).1 (E.rho_basic _ _).2.1
lemma X_unit {z} (h:pr z∈ E.seed):(World.v (World.fin e)) (E.T.X z)= 1:=by
 have xb:=E.X_bounds (World.fin e) z
 dsimp only at xb
 rw [E.metric,E.fin_seed e _ h,E.slack_good e E.ell_good,mul_zero,Real.exp_zero,
  mul_one,one_mul,one_mul] at xb
 have d:=E.ell_seed e _ h
 have pos:=E.delta_nonneg (World.fin e) (pr z)
 exact le_antisymm ((le_max_right _ _).trans xb.2)
  ((le_max_iff.mp xb.1).resolve_left (by nlinarith))
lemma weight_unit {y} (h:pr y∈ E.level J.d):
  E.weight (World.fin e) (deg J) 0 y= 1:=by
 rw [E.weight_zero,E.logN_fin e h,mul_zero,Real.exp_zero]
lemma detect_unit {y} (h:pr y∈ E.level J.d):(World.v (World.fin e)) (detect J x y)= 1:=by
 rw [detect,map_div₀,X_unit e (by rw [map_nsmul]; exact h),div_one]
 have vb:=E.rho_grid_unit (World.fin e) ((World.v_nat_unit e 2).mpr
  (Nat.not_dvd_of_pos_of_lt (by decide) ((by decide:2< 11).trans_le E.ell_large)))
  grid_tau tau_ne
 have a:=E.rho_nsmul_le (World.fin e) J.d (pr x.up+ pr tau)
 have db:J.d• pr tau= pr tau:=by
  obtain ⟨k,hk⟩:=J.d_odd
  rw [hk,add_smul,mul_comm,mul_smul,mem_grid.mp grid_tau,smul_zero,one_smul,zero_add]
 rw [smul_add,mem_grid.mp x.up_mem,db,zero_add,vb] at a
 have d:=E.ell_seed e (J.d• pr y) h
 rw [E.delta_good e E.ell_good] at d
 have one (P) (u:1≤E.rho (World.fin e) P):
   E.delta (World.fin e) (J.d• pr y+ P)= 1:=by
  rw [E.delta_good e E.ell_good]
  apply le_antisymm (E.rho_basic _ _).2.1
  have m:=E.rho_ultra (World.fin e) (J.d• pr y+ P) (-(J.d• pr y))
  rw [add_right_comm,add_neg_cancel,zero_add,E.rho_neg] at m
  exact (le_max_iff.mp (u.trans m)).resolve_right (not_le.mpr d)
 have b:=W_v J x e y
 rw [weight_unit J e h,div_one,one _ a,one _ (by rw [E.rho_neg,vb]),one_mul] at b
 exact b
lemma mon_bound (i:Weight (deg J)) {y} (h:pr y∈ E.level J.d):
  (World.v (World.fin e)) (E.T.mon (deg J) i y/ E.T.X (J.d• y))≤ 1:=by
 rw [map_div₀,X_unit e (by rw [map_nsmul]; exact h),div_one]
 simpa only [one_pow,one_mul,E.slack_good e E.ell_good,weight_unit J e h] using E.mon_bound (World.fin e) i.property y
end OAI.NumberTheory.RankCircuits.EC.Job.Detector
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open EC
namespace EC.Job.Detector
variable {E:Env} (J:Job E)
lemma mon_exact (i:Weight (deg J)) (g:ℂ ≃+* ℂ) (y:E.Match g):
  g (E.T.mon (deg J) i (E.first y)/ E.T.X (J.d• E.first y))=
   E.T.mon (deg J) i (E.second y)/ E.T.X (J.d• E.second y):=by
 rw [map_div₀,E.mon_ratio,←map_nsmul,E.X_ratio,map_nsmul,E.ratio_nsmul,
  ←pow_mul,mul_comm (J.d^ 2) 2]
 exact mul_div_mul_left _ _ (pow_ne_zero _ (E.ratio_ne y))
variable (S:Subring (J.Gal→ J.K))
 (k: ∀ a:J.K,(∀ v:FinEmb J.K E.ell, ‖v a‖ ≤ 1)→
  (fun _=> a)∈ S∧ (fun σ=> σ.symm a)∈ S)
include k
lemma lift_drift (x:Grid J.d) {P} (h:P∈ E.level J.d):
   (fun σ:J.Gal=> J.bow x (J.drift σ⁻¹ P))∈ S:=by
 obtain ⟨y,rfl⟩:=pr_surjective P
 obtain ⟨c,expansion⟩:=(W_sec J x).expansion
 let t:=(detect J x y)⁻¹
 let m (i:Weight (deg J)):=E.T.mon (deg J) i y/ E.T.X (J.d• y)
 have full:pr y∈ J.full:=E.level_mono (J.d_dvd.trans J.main_dvd) h
 have cm (i):c i∈ J.S:=coeff_mem J
   (fun z hz=> by rw [←expansion]; exact W_mem J x hz) i
 have mm (i):m i∈ J.S:=J.S.div_mem (mon_mem J full _ _)
   (X_mem J (by rw [map_nsmul]; exact J.full.nsmul_mem full _))
 have tm:t∈ J.S:=J.S.inv_mem (detect_mem J x full)
 have nz:detect J x y≠ 0:=by
   obtain ⟨e⟩:=(inferInstance:Nonempty (ℂ ≃+* Cp E.ell))
   intro z
   simpa [z] using detect_unit J x e h
 have target:(fun σ:J.Gal=> J.bow x (J.drift σ⁻¹ (pr y)))=
     (fun _=> J.read t)* ∑ i,(fun _=> J.read (c i))*
      (fun σ:J.Gal=> σ.symm (J.read (m i))):=by
   funext σ
   let r:=J.drift σ⁻¹ (pr y)
   have eq:E.auto (J.act σ⁻¹) (pr y)= pr (r.up+y):=by simp [r,J.drift_val _ h]
   apply J.incl.injective
   rw [incl_bow,Pi.mul_apply,Finset.sum_apply,map_mul,map_sum,J.incl_read tm]
   change Grid.chi J.d x r= (detect J x y)⁻¹* _
   rw [eq_inv_mul_iff_mul_eq₀ nz,mul_comm,←shift,detect,expansion,Finset.sum_div]
   refine Finset.sum_congr rfl fun i _=> ?_
   have exactm:J.act σ⁻¹ (m i)=
      E.T.mon (deg J) i (r.up+y)/ E.T.X (J.d• (r.up+y)):=
     mon_exact J i _ ⟨(y,r.up+y),eq⟩
   rw [Pi.mul_apply,map_mul,J.incl_read (cm i),mul_div_assoc,←exactm,
     ←J.act_read _ (mm i)]
   rfl
 rw [target]
 refine S.mul_mem (k _ fun v=> ?_).1 (S.sum_mem fun i _=>
   S.mul_mem (k _ fun v=> ?_).1 (k _ fun v=> ?_).2)
 · rw [J.fin_read v tm,←World.v_fin]
   unfold t
   rw [map_inv₀,detect_unit J x _ h,inv_one]
 · rw [J.fin_read v (cm i),←World.v_fin]
   apply (E.coeff_bound _ c (A:=1) ?_ i).trans
   · rw [E.slack_good _ E.ell_good,one_pow,one_mul]
   · intro z; rw [←expansion]; exact W_bound J x _ z
 · rw [J.fin_read v (mm i)]
   exact mon_bound J (J.fin v) i h
lemma lift_strain (x y:Grid J.d):
  (fun σ:J.Gal=> J.bow x (J.strain σ⁻¹ y))∈ S:=by
 have h:=E.grid_level _ y.property
 have eq:(fun σ:J.Gal=> J.bow x (J.strain σ⁻¹ y))=
   (fun σ=> J.bow x (J.drift σ⁻¹ y.val))* (fun _=> J.bow x y):=by
  funext σ
  have z:J.strain σ⁻¹ y= J.drift σ⁻¹ y.val+ y:=
   Subtype.ext (by rw [J.coe_strain,AddSubgroup.coe_add,J.drift_val _ h,sub_add_cancel])
  rw [z,Pi.mul_apply,Bichar.add_right]
 rw [eq]
 refine S.mul_mem (lift_drift J S k x h) (k _ fun v=> ?_).1
 rw [←J.fin_incl,←World.v_fin,incl_bow,Grid.chi_def,map_pow,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_phase,one_pow]
end EC.Job.Detector
namespace Igneous.Freeze.Keys
open EC.Job.Detector
theorem tensorLift_chip_gauge {E:Env} (J:Job E) (y:Fin E.r→ Z)
  (h: ∀ i,pr (y i)∈ E.level J.d) (p:Board J)
  (S:Subring (J.Gal→ J.K))
  (k: ∀ a:J.K,(∀ v:FinEmb J.K E.ell, ‖v a‖ ≤ 1)→
   (fun _=> a)∈ S∧ (fun σ=> σ.symm a)∈ S):
  (fun σ=> chip J (gauge J y σ) p)∈ S:=by
 have eq:(fun σ=> chip J (gauge J y σ) p)=
   (∏ i,fun σ=> J.bow (pad J p i) (J.drift σ⁻¹ (pr (y i))))*
   (∏ i,fun σ=> J.bow (p (.inr i)) (J.strain σ⁻¹ (J.strut i))):=by
  funext σ
  rw [chip,gauge,tone_join,Pi.mul_apply,Finset.prod_apply,Finset.prod_apply]
  rfl
 rw [eq]
 exact S.mul_mem
  (S.prod_mem fun i _=> lift_drift J S k _ (h i))
  (S.prod_mem fun _ _=> lift_strain J S k _ _)
end Igneous.Freeze.Keys
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Pas
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V W U:C.Obj}
variable {S:NSA.Obj.{0}}
structure File (g:Scale) (b:Board S V) (X:V.Flag):Prop where
 fits:X.Fits g
 hears ⦃P⦄ :zHt P= 0→ Hears g X (b.seat P) X
structure Book (g:Scale) (b:Board S V) (X:((Arr S S))→ V.Flag):Prop where
 reg:Legal X
 fits (d):(X d).Fits g
 hears ⦃d e P⦄ :zHt P= 0→ Fits P d e→ Hears g (X d) (b.seat P) (X e)
variable {b:Board S V}
lemma File.book {X:V.Flag} (h:File g b X):Book g b (fun _=> X):=
 ⟨legal_fun fun I _ _=> legal_all X I,fun _=> h.fits,fun _ _ _ hp _=> h.hears hp⟩
lemma File.scale {X:V.Flag} (h:File g b X) {a ma} (ha:g.Mod a):
   File g b (X.scale a ma):=
 ⟨h.fits.scale ha,fun _ hp=> (h.hears hp).scale ha⟩
namespace Book
open NSA.Transfer.Prog
variable {X Y:((Arr S S))→ V.Flag} (h:Book g b X)
include h
lemma get (i):File g b (X (iconst S i)):=
 ⟨h.fits _,fun _ hp=> h.hears hp (Fits.const _ _)⟩
lemma reindex (u:(Arr S S)):Book g b (fun d=> X (icomp u d)):=
 have lx:Legal X:=h.reg
 ⟨legal_fun fun I _ v=> lx.map (by
   unfold icomp
   apply plot_read
   repeat' first | exact v | exact legal_all _ I | apply plot_push),fun _=> h.fits _,fun _ _ _ hp hf=> h.hears hp (hf.map _)⟩
lemma shift {a ma} (ha:g.Mod a):Book g b (fun d=> (X d).shift a ma):=
 have lx:Legal X:=h.reg
 ⟨legal_fun fun I _ v=> (((Flag.legal_shift.map (legal_all V I)).app (lx.map v)).app (legal_all a I)).app (plot_proof _),fun d=> (h.fits d).shift ha,fun _ _ _ hp hf=> (h.hears hp hf).shift a ma⟩
lemma scale {a ma} (ha:g.Mod a):Book g b (fun d=> (X d).scale a ma):=
 have lx:Legal X:=h.reg
 ⟨legal_fun fun I _ v=> (((Flag.legal_scale.map (legal_all V I)).app (lx.map v)).app (legal_all a I)).app (plot_proof _),fun d=> (h.fits d).scale ha,fun _ _ _ hp hf=> (h.hears hp hf).scale ha⟩
lemma add (k:Book g b Y):Book g b (fun d=> X d+ Y d):=
 have lx:Legal X:=h.reg
 ⟨legal_fun fun I _ v=> ((Flag.legal_add.map (legal_all V I)).app (lx.map v)).app (k.reg.map v),fun d=> (h.fits d).add (k.fits d),
   fun _ _ _ hp hf=> (h.hears hp hf).add (k.hears hp hf)⟩
lemma seg (k:Book g b Y) (t):Book g b (fun d=> (X d).seg (Y d) t):=
 have lx:Legal X:=h.reg
 ⟨legal_fun fun I _ v=> (((Flag.legal_seg.map (legal_all V I)).app (lx.map v)).app (k.reg.map v)).app (legal_all t I),fun d=> (h.fits d).seg (k.fits d) t,
   fun _ _ _ hp hf=> (h.hears hp hf).seg (k.hears hp hf) t⟩
lemma inf (k:Book g b Y):Book g b (fun d=> X d⊓ Y d):=
 have lx:Legal X:=h.reg
 ⟨legal_fun fun I _ v=> ((Flag.legal_inf.map (legal_all V I)).app (lx.map v)).app (k.reg.map v),fun d=> (h.fits d).inf (k.fits d),
   fun _ _ _ hp hf=> (h.hears hp hf).inf (k.hears hp hf)⟩
lemma sup (k:Book g b Y):Book g b (fun d=> X d⊔ Y d):=
 have lx:Legal X:=h.reg
 ⟨legal_fun fun I _ v=> ((Flag.legal_sup.map (legal_all V I)).app (lx.map v)).app (k.reg.map v),fun d=> (h.fits d).sup (k.fits d),
   fun _ _ _ hp hf=> (h.hears hp hf).sup (k.hears hp hf)⟩
lemma smul {u:((Arr S S))→ V.Aut} (lu:Legal u)
   (hu: ∀ ⦃d e P⦄,zHt P= 0→ Fits P d e→
    SemiconjBy (b.seat P) (u d).hom (u e).hom):
   Book g b (fun d=> u d• X d):=
 ⟨legal_fun fun I _ v=> ((Flag.legal_smul.map (legal_all V I)).app (lu.map v)).app (h.reg.map v),fun d=> (h.fits d).map (u d).cutMap,
   fun _ _ _ hp hf=> (h.hears hp hf).smul (hu hp hf)⟩
end Book
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Pas
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V W U:C.Obj}
variable {S:NSA.Obj.{0}}
set_option synthInstance.maxSize 2048 in
lemma moment_kernel {f:(Hom V W)} (p:f.Surjective) (X:V.Flag):
  X.moment f.ker= X.tr- (p.push X).tr:=by
 unfold Flag.moment
 unfold Flag.tr
 have d:=Sub.legal_dim.app (legal_all V)
 have e:=Sub.legal_dim.app (legal_all W)
 have l:=(Sub.legal_inf.app (legal_all V)).app (legal_all f.ker)
 rw [Flag.lift_layer X (fun b=> (f.ker⊓ b).dim) (legal_fun fun _ _ v=> d.map (l.map v)),
  Flag.lift_layer _ _ d,Flag.lift_layer _ _ e,← Piece.integral_sub]
 apply congrArg Piece.integral
 apply Piece.ext
 intro t
 simp only [Piece.sub_val,Flag.density_val]
 rw [p.cut_push,← p.push_zero,p.cut_push]
 rw [inf_comm f.ker,inf_comm f.ker]
 linarith [f.dim_inf_ker_add_image (X.cut t),
  f.dim_inf_ker_add_image ((0:V.Flag).cut t)]
lemma push_move {f:(Hom V W)} (p:f.Surjective) (X:V.Flag)
  {a:V.Aut} {b:W.Aut} (e:f.comp a.hom= b.hom.comp f):
  p.push (a• X)= b• p.push X:=by
 apply Obj.Flag.ext; intro; rw [Flag.smul_eq,Flag.smul_eq,p.cut_push,Iso.cut_move,Iso.cut_move,p.cut_push,
  ← Hom.image_comp,e,Hom.image_comp]
set_option synthInstance.maxSize 2048 in
lemma Hears.push {T:C.Obj} {f:(Hom V W)} {X:V.Flag} {Y:W.Flag}
  (h:Hears g X f Y)
  {l:(Hom V U)} {r:(Hom W T)} {f':(Hom U T)}
  (p:l.Surjective) (q:r.Surjective) (e:r.comp f= f'.comp l):
  Hears g (p.push X) f' (q.push Y):=by
 unfold Hears
 rw [p.leak_push,← e]
 exact h.trans (via (q.via_push Y))
lemma Book.push {b:Board S V} {c:Board S W}
   {X} (h:Book g b X) {f:(Hom V W)} (p:f.Surjective)
   (e: ∀ M,zHt M= 0→ f.comp (b.seat M)= (c.seat M).comp f):
   Book g c (fun r=> p.push (X r)):=
 ⟨legal_fun fun I _ v=> ((((Hom.Surjective.legal_push.map (legal_all V I)).app
   (legal_all W I)).app (legal_all f I)).app (plot_proof _)).app (h.reg.map v),fun r=> (h.fits r).map _,
   fun _ _ _ hm hf=> (h.hears hm hf).push p p (e _ hm)⟩
set_option synthInstance.maxSize 2048 in
lemma Hears.split {X:V.Flag} {Y:W.Flag} {f:(Hom V W)} {l:(Hom W V)}
  (h:Hears g X f Y) (k:Hears g Y l X)
  (p:f.Surjective) (e:f.comp l= Hom.id _):
  g.Tiny ((p.push X).d₁ Y):=by
 have a:=k.trans (via (p.via_push X))
 unfold Hears at a; rw [e,Flag.leak_id] at a
 rw [Flag.d₁,p.over_push_eq]
 exact Scale.Tiny.add h a
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Stairs ScaleSeq
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V W U:C.Obj}
lemma some_cell (G:Scale):Nonempty (grid G).cell:=
 ⟨(grid G).cellAt 0 ⟨by rw [lo]; norm_num,by rw [hi]; norm_num⟩⟩
lemma some_average (f:(grid G).cell→ G.R) (l:Legal f:=by solve_by_elim [legal_auto]):
  ∃ i, |avg f| ≤ |f i| :=by
 letI:=some_cell G
 letI:=Scale.Small.testable G (grid G).cell
 have h:Legal (fun i=> |f i|):=legal_fun fun _ _ u=>Scale.legal_abs.map (l.map u)
 obtain ⟨i,h⟩:=h.exists_max
 exact ⟨i,avg_abs h l⟩
lemma frac_inv (h₁:QS 400000≤ g) (h₂:g≤ G) (i:(grid G).cell):
  g.Mod (frac i)⁻¹:=by
 have bounds:=(frac_spec i).2
 have m:g.Mod (Q 400000):=Scale.Mod.mono (QS_cmp 400000).2 h₁
 rw [step_of G (m.mono h₂)] at bounds
 have p:=div_pos (inv_pos.mpr (Q_pos 400000)) (show (0:Hy ℝ)<2 from zero_lt_two)
 have d:=inv_anti₀ p bounds.1
 rw [inv_div,div_eq_mul_inv,inv_inv] at d
 exact B35.down ((B35.twoMod g).mul m) (inv_pos.mpr (part i).1).le d
variable {tail:(fixed ℝ)→ V.Sub} {P:V.Flag}
lemma neutral (F:Follows tail P) (X:V.Flag)
  (h: ∀ i,g.Tiny (profile tail X i)):g.Tiny (P.pair X):=by
 obtain ⟨i,e⟩:=some_average _ (F.profile_legal X)
 rw [F.pair]
 exact Grow.trans_much (Grow.of_abs_le (by rwa [← Scale.R.val_abs,← Scale.R.val_abs,Scale.R.val_le])) (h i)
lemma neutral_diff (F:Follows tail P) (X Y:V.Flag)
  (h: ∀ i,g.Tiny (profile tail X i- profile tail Y i:G.R)):
  g.Tiny (P.pair X- P.pair Y:G.R):=by
 have lx:Legal (profile tail X):=F.profile_legal X
 have ly:Legal (profile tail Y):=F.profile_legal Y
 obtain ⟨i,e⟩:=some_average (fun i=> profile tail X i- profile tail Y i)
  (legal_fun fun _ _ a=>(Scale.legal_sub.map (lx.map a)).app (ly.map a))
 rw [F.pair,F.pair,← avg_sub _ _ lx ly]
 exact Grow.trans_much (Grow.of_abs_le (by rwa [← Scale.R.val_abs,← Scale.R.val_abs,Scale.R.val_le])) (h i)
lemma profile_kernel (X:V.Flag) (i:(grid G).cell)
  {f:(OAI.NumberTheory.RankCircuits.HX.Hom V W)} (p:f.Surjective) (e:tail (frac i)= f.ker):
  profile tail X i= G.res (frac i)*X.tr- (p.push X).tr:=by
 rw [profile,e,moment_kernel p,wish_eq]
 ring
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Stairs
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
structure Slope (V:C.Obj) where
 tail:(fixed ℝ)→V.Sub
 legal:Legal tail
 nested:Nested tail
 fair {r}:StairFrac r→(tail r).dim=(1-G.res r)*V.dim
namespace Slope
variable (S:Slope V)
abbrev flag:=ramp S.tail S.legal
lemma fairFlag:Fair S.tail S.flag:=S.nested.fair (fun _=>S.fair) S.legal
lemma follows:Follows S.tail S.flag:=S.fairFlag.toFollows
lemma box:S.flag.box (1/2):=S.follows.box
lemma ntr:S.flag.ntr=0:=by rw [Flag.ntr_eq,S.fairFlag.tr,zero_div]
lemma norm_sq (v:V.volumeUnit=V.dim):S.flag.nnorm^2=spread G:=by
 rw [← Flag.npair_self,Flag.npair_eq,S.fairFlag.spread,
  ← v,mul_div_cancel_right₀ _ V.volumeUnit_pos.ne']
lemma via (R:Slope W) {f:(HX.Hom V W)}
 (h: ∀ r,StairFrac r→f.image (S.tail r)≤R.tail r):
 S.flag.Via f R.flag:=S.follows.via R.follows h
abbrev index (G:Scale):=(grid G).cell
def signal (X:V.Flag) (i:index G):=
 profile S.tail X i*V.volumeUnit⁻¹
theorem legal_signal:Legal S.signal:=by
 refine legal_fun fun _ _ x=>plot_fun fun I r _ i=>?_
 have u:=x.reindex r
 have g:=legal_auto (grid G) I
 have a:=PV.add (PV.div (PV.add (Grain.plot_left g i) (Grain.plot_right g i)) (legal_auto (2:Hy ℝ) I))
  (legal_auto (1/2:Hy ℝ) I)
 have m:=((Obj.Flag.legal_moment.map (legal_auto V I)).app u).app (S.legal.map a)
 have t:=(Scale.legal_mul.map (legal_wish.map i)).app ((Obj.Flag.legal_tr.map (legal_auto V I)).app u)
 exact (Scale.legal_mul.map ((Scale.legal_sub.map m).app t)).app (legal_auto V.volumeUnit⁻¹ I)
lemma signal_readout (X:V.Flag) (i:index G)
  (v:V.volumeUnit=V.dim) (w:W.volumeUnit=W.dim)
  {f:(HX.Hom V W)} (p:f.Surjective) (e:S.tail (frac i)=f.ker):
  S.signal X i=G.res (frac i)*(X.ntr-(p.push X).ntr):=by
 have d:W.volumeUnit=G.res (frac i)*V.volumeUnit:=by
  have h:=S.fair (part i)
  rw [e,ker_dim p] at h
  rw [v,w]
  linear_combination-h
 rw [signal,profile_kernel X i p e,Flag.ntr_eq,Flag.ntr_eq]
 field_simp [W.volumeUnit_pos.ne',V.volumeUnit_pos.ne']
 rw [d]
 ring
end Slope
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Stairs
namespace Slope
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
set_option synthInstance.maxSize 2048 in
lemma delay (A:Slope V) (B:Slope W) {f:(OAI.NumberTheory.RankCircuits.HX.Hom V W)} {d s:(fixed ℝ)}
   (p:0≤ d) (l:d+ step G≤ s) (m:G.Mod s)
   (h: ∀ x y,StairFrac x→ StairFrac y→ d+ y≤ x→
     f.image (A.tail x)≤ B.tail y):
   A.flag.Via f (B.flag.shift s m):=by
 intro t
 rw [Flag.cut_shift]
 have pos:0<step G:=inv_pos.mpr (zero_lt_one.trans_le (count_spec G).1)
 have e:=point_mono G (show t- s≤ t from sub_le_self _ ((add_nonneg p pos.le).trans l))
 rcases B.follows.cases (t-s) with ⟨_,b⟩ | ⟨q,b⟩ | ⟨q,b⟩
 · rw [b]; exact le_top
 · rcases A.follows.cases t with ⟨r,_⟩ | ⟨_,a⟩ | ⟨r,_⟩
   · exfalso; exact one_ne_zero (le_antisymm (q ▸ r ▸ e) zero_le_one)
   · rw [a,Hom.image_bot]; exact bot_le
   exfalso; exact r.2.not_ge (q ▸ e)
 rcases A.follows.cases t with ⟨r,_⟩ | ⟨_,a⟩ | ⟨r,a⟩
 · exfalso; exact q.1.not_ge (r ▸ e)
 · rw [a,Hom.image_bot]; exact bot_le
 rw [a,b]
 exact h _ _ r q (by linarith only [l,(point_speed G t).1 r.2,(point_speed G _).2 q.1])
end Slope
end OAI.NumberTheory.RankCircuits.Collision
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio
open scoped Rack
section
variable {r:Rack} {E:EC.Env} {j:EC.Job E}
set_option synthInstance.maxSize 2048 in
def loftPerm (p:Equiv.Perm (r.Ear j)):Equiv.Perm (r.Actor j):=
 (Rack.stationSeat _ _).permCongr
  (.prodCongr (.refl _) (.prodCongr (.refl _) (.prodCongr (.refl _) p)))
set_option synthInstance.maxSize 2048 in
theorem loft_seat (p:Equiv.Perm (r.Ear j)) (t ρ d i):
  loftPerm p (r.stationSeat j (t,ρ,d,i))=r.stationSeat j (t,ρ,d,p i):=by
 simp [loftPerm]
set_option synthInstance.maxSize 2048 in
theorem seat_seen (t ρ d) (i:r.Ear j):
  Rack.seen (r.stationSeat j (t,ρ,d,i))=i:=
 Rack.seen_satActor ..
private theorem loftIdentity (r:Rack) (j:EC.Job E):
  loftPerm (1:Equiv.Perm (r.Ear j))= 1:=by
 apply Equiv.ext
 intro a
 obtain ⟨⟨t,ρ,d,i⟩,rfl⟩:=(Rack.stationSeat r j).surjective a
 rw [loft_seat]
 rfl
private theorem loftCompose (p q:Equiv.Perm (r.Ear j)):
  loftPerm (p*q)= loftPerm p* loftPerm q:=by
 apply Equiv.ext
 intro a
 obtain ⟨⟨t,ρ,d,i⟩,rfl⟩:=(Rack.stationSeat r j).surjective a
 rw [Equiv.Perm.mul_apply,loft_seat,loft_seat,loft_seat]
 rfl
private theorem loftObserve (p:Equiv.Perm (r.Ear j)) (a:r.Actor j):
  Rack.seen (loftPerm p a)= p (Rack.seen a):=by
 obtain ⟨⟨t,ρ,d,i⟩,rfl⟩:=(Rack.stationSeat r j).surjective a
 rw [loft_seat,seat_seen,seat_seen]
end
variable {E:EC.Env}
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
open NSA.Transfer.Prog
private abbrev base75 (E:EC.Env):=ad (ad start Igneous.rack) (Igneous.job E)
set_option synthInstance.maxSize 2048 in
def loft (p:HPerm (Ear E)):HPerm (Actor E):=by
 refine (im (ad (base75 E) p) _).pick ?_
 rintro ⟨_,p⟩
 exact loftPerm p
set_option synthInstance.maxSize 2048 in
theorem loft_one:loft (E:=E) 1=1:=by
 exact (ask (base75 E) _).use fun t=> loftIdentity t.1.2 t.2
set_option synthInstance.maxSize 2048 in
theorem loft_mul (p q:HPerm (Ear E)):loft (p*q)=loft p*loft q:=by
 refine (ask (ad (ad (base75 E) p) q) _).use ?_
 rintro ⟨⟨_,p⟩,q⟩
 exact loftCompose p q
set_option synthInstance.maxSize 2048 in
theorem loft_seen (p:HPerm (Ear E)) (a):seen (loft p a)=p (seen a):=by
 refine (ask (ad (ad (base75 E) p) a) _).use ?_
 rintro ⟨⟨_,p⟩,a⟩
 exact loftObserve p a
set_option synthInstance.maxSize 2048 in
def action (z:Archive) [z.Ukulele]:HPerm (Ear z.E) →* z.Z.Aut where
 toFun p:=z.permActor (loft p)
 map_one':=by rw [loft_one,permActor_one]
 map_mul' p q:=by rw [loft_mul,permActor_mul]
theorem legal_action [z.Ukulele]:Legal (fun p=>action z p):=by
 change Legal (fun p=>z.permActor (loft p))
 exact legal_fun fun W _ h=> z.legal_permActor.map (plot_read _ _ _ (plot_push _ _
  (plot_push _ _ (plot_push _ _ (legal_auto empty W) (legal_auto Igneous.rack W))
   (legal_auto (Igneous.job z.E) W)) h))
end OAI.NumberTheory.RankCircuits.Bisque
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow renaming mul → gmul26, add → gadd26, zero → gz26, refl → gr26, eq_zero → gzero26, of_abs_le → gle26, trans → gt26, trans_much → gtm26
open Much renaming add → madd26, grow → mg26
namespace Foggy
lemma nn (x:(fixed ℂ)):0≤ hnorm x:=by refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩; exact norm_nonneg _
lemma sum (x y:(fixed ℂ)):hnorm (x+y)≤ hnorm x+ hnorm y:=by refine (ask (ad (ad start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩; exact norm_add_le ..
lemma mul (x y:(fixed ℂ)):hnorm (x*y)= hnorm x* hnorm y:=by refine (ask (ad (ad start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩; exact norm_mul ..
lemma sub (x y:(fixed ℂ)):hnorm (x-y)≤ hnorm x+ hnorm y:=by refine (ask (ad (ad start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩; exact norm_sub_le ..
lemma diff (x y:(fixed ℂ)): |hnorm x- hnorm y| ≤ hnorm (x-y):=by
 refine (ask (ad (ad start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩; exact abs_norm_sub_norm_le ..
lemma zero:hnorm (0:(fixed ℂ))= 0:=by refine (ask start _).use ?_;rintro _; simp
lemma one:hnorm (1:(fixed ℂ))= 1:=by refine (ask start _).use ?_;rintro _; simp
lemma neg (x:(fixed ℂ)):hnorm (-x)= hnorm x:=by refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩; simp
lemma inv (x:(fixed ℂ)):hnorm x⁻¹= (hnorm x)⁻¹:=by refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩; simp
lemma real (x:(fixed ℝ)):hnorm (x:(fixed ℂ))= |x| :=by refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩; simp [abs_eq_max_neg]
lemma zero_iff (x:(fixed ℂ)):hnorm x= 0↔ x= 0:=by refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩; simp
end Foggy
private lemma grow26 {r a b:Hy ℝ} (h:0≤a) (e:a≤b):Grow r a b:=
 gle26 ((abs_of_nonneg h).le.trans (e.trans (le_abs_self _)))
private lemma times26 {r a b:Hy ℝ} (h:Grow r a 1) (k:Grow r b 1):Grow r (a*b) 1:=by
 simpa only [one_mul] using gmul26 h k
def NearSide (r:(fixed ℝ)) (x y:(fixed ℂ)):Prop:=
 Grow (r) (hnorm y) (1)∧ Much (r) (hnorm (x-y)) (1)
variable {x y z w:(fixed ℂ)} {r:(fixed ℝ)}
lemma NearSide.left (h:NearSide r x y):Grow (r) (hnorm x) (1):=by
 have t:Grow r (hnorm x-hnorm y) 1:=gt26 (gle26 ((Foggy.diff x y).trans (le_abs_self _))) (mg26 h.2)
 simpa only [sub_add_cancel] using gadd26 t h.1
lemma NearSide.refl (h:Grow (r) (hnorm x) (1)):NearSide r x x:=by
 unfold NearSide;rw [sub_self,Foggy.zero];exact ⟨h,fun e=>one_ne_zero (gzero26 e)⟩
lemma NearSide.zero:NearSide r 0 0:= .refl (by rw [Foggy.zero];exact gz26 _)
lemma NearSide.one:NearSide r 1 1:= .refl (by rw [Foggy.one];exact gr26 _)
lemma NearSide.neg (h:NearSide r x y):NearSide r (-x) (-y):=by
 unfold NearSide
 rw [show-x- -y= -(x-y) by ring]
 rw [Foggy.neg,Foggy.neg];exact h
lemma NearSide.add (h:NearSide r x y) (k:NearSide r z w):
  NearSide r (x+z) (y+w):=by
 unfold NearSide
 rw [show x+z-(y+w)=(x-y)+(z-w) by ring]
 exact ⟨gt26 (grow26 (Foggy.nn _) (Foggy.sum ..)) (gadd26 h.1 k.1),
  gtm26 (grow26 (Foggy.nn _) (Foggy.sum ..)) (madd26 h.2 k.2)⟩
lemma NearSide.mul (h:NearSide r x y) (k:NearSide r z w):
  NearSide r (x*z) (y*w):=by
 unfold NearSide
 rw [show x*z-y*w=x*(z-w)+(x-y)*w by ring]
 rw [Foggy.mul]
 refine ⟨times26 h.1 k.1,gtm26 (grow26 (Foggy.nn _) (Foggy.sum ..)) ?_⟩
 rw [Foggy.mul,Foggy.mul,mul_comm (hnorm x)]
 exact madd26 (Much.mul_bounded k.2 h.left) (Much.mul_bounded h.2 k.1)
end OAI.NumberTheory.RankCircuits.Crystal.Deck
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth
open NSA.Pin21 NSA.ShelfModel
section
universe u v w z y
variable {Γ:Type u} {C:Context Γ}
private theorem repSub26 {A:NSA.Obj.{v}} {j:Stage} {a:Sample→Type v}
  (h:Rep j A a) (e:∀ i,Subsingleton (a i)) (x:A) (f:∀ i,a i):Rep j x f:=by
 obtain ⟨y,b⟩:=h.exists_represented f
 suffices x=y by rwa [this]
 obtain ⟨r,Z,k⟩:=h.exists_rep x
 exact (k.eq_iff (b.reidx r)).mpr (Filter.Eventually.of_forall fun i=> (e (r i)).elim ..)
private lemma fin26 {α:Type v} [Fintype α] [DecidableEq α]:
   Val C (idxFin (I:=fixed α)) (a:=fun _=> Fintype α) (fun _=>inferInstance):=
 ⟨fun _=>repSub26 (rep_FintObj (rep_std _ α)) (fun _=>inferInstance) _ _⟩
private lemma dec26 {α:Type v} [Fintype α] [DecidableEq α]:
   Val C (idxDec (I:=fixed α)) (a:=fun _=> DecidableEq α) (fun _=>inferInstance):=
 ⟨fun _=>repSub26 (rep_DecEqObj (rep_std _ α)) (fun _=>inferInstance) _ _⟩
private abbrev turns26 (C:Context Γ):Image C Turns:=
 glImage24 ℝ (s:=fun _=>Fin 2) constV fin26 dec26
private abbrev clocks26 (C:Context Γ):Image C Clocks:=
 ⟨fun _=>ℝ× ℝ,⟨fun _=>rep_prod (rep_std _ ℝ) (rep_std _ ℝ)⟩⟩
variable {A:NSA.Obj.{v}} {a:Γ→Type v}
private lemma hereTwo26 {x:A} {h:Val C A a} {J:Obj.{w}} {y:J}
  {b:Sigma a→ Type w} {g:Val (extend C x h) J b} {K:Obj.{z}} {k:K}
  {c:Sigma b→ Type z} {l:Val (extend (extend C x h) y g) K c}
  {d:Sigma c→ Type v} {m:∀ t,d t}
  (e:(fun t:Sigma c=> a t.1.1.1)=d) (p:HEq (fun t:Sigma c=>t.1.1.2) m):
  Val (extend (extend (extend C x h) y g) k l) x m:=by
 subst d
 obtain rfl:=eq_of_heq p
 exact here2
private lemma arr26 {R:Type w} {S:Type z} {T:Type y} {op:R→S→T}
   {x:Arr A (fixed R)} {b:Arr A (fixed S)}
   {f:∀ t,a t→R} {l:∀ t,a t→S} (r:Val C A a)
   (h:Val C x (a:=fun t=>a t→R) f) (k:Val C b (a:=fun t=>a t→S) l):
   Val C (arrLift op x b) (a:=fun t=>a t→T) (fun t i=>op (f t i) (l t i)):=
 ⟨fun q=>rep_arrLift (r.get q) op (h.get q) (k.get q)⟩
private lemma icon26 {R:Type w} {x:Hy R} {f:Γ→R}
   (r:Val C A a) (h:Val C x (a:=fun _=>R) f):
   Val C (iconst A x) (a:=fun t=>a t→R) (fun t _=>f t):=
 ⟨fun q=>rep_iconst (r.get q) (rep_std _ R) (h.get q)⟩
private abbrev askFix26 (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  repeat' first
   | apply here | apply hereD | apply here1 | apply here1D | apply here2 | apply hereTwo26
   | (solve | repeat' first | apply here | apply hereD | apply here1 | apply here1D | apply backV | rfl)
   | apply constV | apply fin26 | apply dec26 | apply emptyV | apply pushV | apply typeV | apply dataD
   | apply arr26 | apply icon26 | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
   | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV | apply everyV | apply someV
   | (intro;apply laterV) | (dsimp+instances only [im,Sigma.casesOn];rfl) | rfl
  all_goals try rfl
  all_goals try (simp only [Sigma.casesOn];rfl)):=d
end
private abbrev mat26 {Γ:Type*} (R:Type) (C:Context Γ):Image C (HMatrix Legs Legs R):=
 HMatrix.matImage R (s:=fun _=>Fin 2) (r:=fun _=>Fin 2) constV constV
private abbrev vec26 {Γ:Type*} (C:Context Γ):Image C (Arr Legs (fixed ℂ)):=
 HMatrix.vecImage ℂ (s:=fun _=>Fin 2) constV
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow renaming mul → gmul26, add → gadd26, zero → gz26, refl → gr26, eq_zero → gzero26, of_abs_le → gle26, trans → gt26, trans_much → gtm26
open Much renaming add → madd26, grow → mg26
variable {x y z w:Hy ℂ} {r:Hy ℝ}
abbrev RealM:=HMatrix Legs Legs ℝ
abbrev PlaneM:=HMatrix Legs Legs ℂ
def Mesh (r:(fixed ℝ)) (X Y:PlaneM):Prop:=
 ∀ i j,NearSide r (X i j) (Y i j)
variable {X Y Z V:PlaneM}
lemma Mesh.refl (h: ∀ i j,Grow (r) (hnorm (X i j)) (1)):Mesh r X X:=
 fun i j=> .refl (h i j)
lemma Mesh.mul (h:Mesh r X Y) (k:Mesh r Z V):
  Mesh r (X*Z) (Y*V):=by
 intro i j
 have e (X Y:PlaneM):(X*Y) i j= X i 0* Y 0 j+ X i 1* Y 1 j:=by
  refine (askFix26 (ad (ad (ad (ad start X (mat26 ℂ _)) Y (mat26 ℂ _)) i ⟨_,constV⟩) j ⟨_,constV⟩) _).use ?_;rintro ⟨⟨⟨⟨_,X⟩,Y⟩,i⟩,j⟩;change ((X:Matrix (Fin 2) (Fin 2) ℂ)*Y) i j=X i 0*Y 0 j+X i 1*Y 1 j;rw [Matrix.mul_apply,Fin.sum_univ_two]
 rw [e,e]
 exact ((h _ _).mul (k _ _)).add ((h _ _).mul (k _ _))
lemma Mesh.smul (h:Mesh r X Y) (k:NearSide r x y):
  Mesh r (x• X) (y• Y):=by
 intro i j
 rw [HMatrix.smul_apply,HMatrix.smul_apply]
 exact k.mul (h ..)
lemma Mesh.descend {s} (h:Mesh r X Y) (d:Mesh s Y Y)
  (h' :Grow (r) (s) (1)):Mesh s X Y:=by
 intro i j
 exact ⟨(d i j).1,fun e=>(h i j).2 (Grow.change e h')⟩
abbrev PlaneV:=Arr Legs (fixed ℂ)
def incM (A:RealM):PlaneM:=by
 refine (im (ad start A (mat26 ℝ _)) _ (mat26 ℂ _)).pick ?_
 rintro ⟨_,A⟩;exact A.map Complex.ofRealHom
lemma incM_apply (A:RealM) (i j):incM A i j= A i j:=by refine (askFix26 (ad (ad (ad start A (mat26 ℝ _)) i ⟨_,constV⟩) j ⟨_,constV⟩) _).use ?_;rintro ⟨⟨⟨_,A⟩,i⟩,j⟩; rfl
lemma incM_mul (A B:RealM):incM (A*B)= incM A* incM B:=by
 refine (askFix26 (ad (ad start A (mat26 ℝ _)) B (mat26 ℝ _)) _).use ?_;rintro ⟨⟨_,A⟩,B⟩; exact Matrix.map_mul ..
lemma incM_one:incM 1= 1:=by refine (askFix26 start _).use ?_;rintro _; exact Matrix.map_one _ (map_zero _) (map_one _)
lemma det_incM (A:RealM):hdet (incM A)= hdet A:=by
 refine (askFix26 (ad start A (mat26 ℝ _)) _).use ?_;rintro ⟨_,A⟩; exact (RingHom.map_det ..).symm
def diagM (u:PlaneV):PlaneM:=by
 refine (im (ad start u (vec26 _)) _ (mat26 ℂ _)).pick ?_
 rintro ⟨_,u⟩;exact Matrix.diagonal u
lemma diagM_left (u:PlaneV) (X:PlaneM) (i j):
 (diagM u* X) i j= u i* X i j:=by refine (askFix26 (ad (ad (ad (ad start u (vec26 _)) X (mat26 ℂ _)) i ⟨_,constV⟩) j ⟨_,constV⟩) _).use ?_;rintro ⟨⟨⟨⟨_,u⟩,X⟩,i⟩,j⟩; exact Matrix.diagonal_mul ..
lemma diagM_right (X:PlaneM) (u:PlaneV) (i j):
 (X* diagM u) i j= X i j* u j:=by refine (askFix26 (ad (ad (ad (ad start X (mat26 ℂ _)) u (vec26 _)) i ⟨_,constV⟩) j ⟨_,constV⟩) _).use ?_;rintro ⟨⟨⟨⟨_,X⟩,u⟩,i⟩,j⟩; exact Matrix.mul_diagonal ..
lemma diagM_comm (u v:PlaneV):Commute (diagM u) (diagM v):=by
 change _* _= _* _
 refine (askFix26 (ad (ad start u (vec26 _)) v (vec26 _)) _).use ?_;rintro ⟨⟨_,u⟩,v⟩
 simp [mul_comm]
def recipV (u:PlaneV):PlaneV:=(ipack (fun i=> (u i)⁻¹))
lemma recipV_apply (u:PlaneV) (i):recipV u i= (u i)⁻¹:=by
 exact ipack_apply (f:=fun i=> (u i)⁻¹) (legal_fun fun _ _ h=>
  Lift.plot_map (fun x:ℂ=>x⁻¹) ((legal_ieval_const u).map h)) i
set_option maxHeartbeats 450000 in
lemma diagM_cancel {u:PlaneV} (h: ∀ i,u i≠ 0):
  diagM u* diagM (recipV u)= 1:=by
 have e (u v:PlaneV) (k:∀ i,u i*v i=1):diagM u* diagM v=1:=by
  revert k;refine (askFix26 (ad (ad start u (vec26 _)) v (vec26 _)) _).use ?_;rintro ⟨⟨_,u⟩,v⟩ k
  change ∀ i:Fin 2,(u i:ℂ)*v i=1 at k
  change Matrix.diagonal (u:Fin 2→ℂ)*Matrix.diagonal v=1
  rw [Matrix.diagonal_mul_diagonal]
  simp [k]
 exact e _ _ (fun i=>by rw [recipV_apply,mul_inv_cancel₀ (h i)])
lemma diagM_cancel' {u:PlaneV} (h: ∀ i,u i≠ 0):
 diagM (recipV u)* diagM u= 1:=by rw [(diagM_comm ..).eq,diagM_cancel h]
lemma Mesh.diag {u v:PlaneV} (h: ∀ i,NearSide r (u i) (v i)):
   Mesh r (diagM u) (diagM v):=by
 intro i j
 by_cases e:i=j
 · subst j
   have e (u:PlaneV):diagM u i i= u i:=by refine (askFix26 (ad (ad start u (vec26 _)) i ⟨_,constV⟩) _).use ?_;rintro ⟨⟨_,u⟩,i⟩; simp
   rw [e,e]; exact h i
 · have e (u:PlaneV):diagM u i j= 0:=by revert e;refine (askFix26 (ad (ad (ad start u (vec26 _)) i ⟨_,constV⟩) j ⟨_,constV⟩) _).use ?_;rintro ⟨⟨⟨_,u⟩,i⟩,j⟩ e;simp [e]
   rw [e,e]; exact .zero
def wrap (u v:PlaneV) (X:PlaneM):PlaneM:=
 diagM u* X* diagM (recipV v)
variable {u v s t:PlaneV}
lemma wrap_apply (u v X i j):
  wrap u v X i j= (u i/ v j)* X i j:=by
 rw [wrap,diagM_right,diagM_left,recipV_apply]; ring
lemma wrap_comm (u v s t X):
  wrap u v (wrap s t X)= wrap s t (wrap u v X):=by
 apply HMatrix.ext; intro i j
 simp only [wrap_apply]
 ring
lemma wrap_smul (u v X) (x:(fixed ℂ)):wrap u v (x• X)= x• wrap u v X:=by
 apply HMatrix.ext; intro i j
 simp only [wrap_apply,HMatrix.smul_apply]
 ring
lemma wrap_mul (h: ∀ i,v i≠ 0):
  wrap u v X* wrap v t Y= wrap u t (X*Y):=by
 simp only [wrap,mul_assoc]
 rw [← mul_assoc (diagM (recipV v)),diagM_cancel' h,one_mul]
lemma wrap_det (u v X):
  hdet (wrap u v X)= u 0* u 1/ (v 0* v 1)* hdet X:=by
 have e (u t:PlaneV) (X:PlaneM):hdet (diagM u*X*diagM t)=u 0*u 1*(t 0*t 1)*hdet X:=by
  refine (askFix26 (ad (ad (ad start u (vec26 _)) t (vec26 _)) X (mat26 ℂ _)) _).use ?_;rintro ⟨⟨⟨_,u⟩,t⟩,X⟩
  change (Matrix.diagonal (u:Fin 2→ℂ)*(X:Matrix (Fin 2) (Fin 2) ℂ)*Matrix.diagonal t).det=
   u 0*u 1*(t 0*t 1)*(X:Matrix (Fin 2) (Fin 2) ℂ).det
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
   Fin.prod_univ_two,Fin.prod_univ_two]
  ring
 rw [wrap,e,recipV_apply,recipV_apply]
 simp [div_eq_mul_inv,mul_comm]
lemma wrap_cancel (hu: ∀ i,u i≠ 0) (hv: ∀ i,v i≠ 0):
  wrap u v (wrap (recipV u) (recipV v) X)= X:=by
 have e:recipV (recipV v)=v:=by
  apply arr_ext;intro i;rw [recipV_apply,recipV_apply,inv_inv]
 simp only [wrap,e,mul_assoc]
 rw [← mul_assoc,diagM_cancel hu,one_mul,diagM_cancel hv,mul_one]
def Pearl (r:(fixed ℝ)) (x:(fixed ℂ)):Prop:=
 Grow (r) (hnorm x) (1)∧ Grow (r) (1) (hnorm x)
lemma Pearl.ne (h:Pearl r x):x≠ 0:=
 (Foggy.zero_iff x).not.mp (fun e=>one_ne_zero (gzero26 (e ▸ h.2)))
def Strand (r:(fixed ℝ)) (u:PlaneV):Prop:=
 ∀ i,Pearl r (u i)
lemma Strand.ne (h:Strand r u) (i):u i≠ 0:=(h i).ne
lemma Strand.recip (h:Strand r u):Strand r (recipV u):=by
 intro i;rw [recipV_apply];unfold Pearl;rw [Foggy.inv]
 refine ⟨Grow.inv_bounded (h i).2,?_⟩
 have p:hnorm (u i)≠0:=(Foggy.zero_iff _).not.mpr (h.ne i)
 simpa only [mul_inv_cancel₀ p,one_mul] using gmul26 (h i).1 (gr26 (g:=r) (hnorm (u i))⁻¹)
lemma Mesh.wrap (h:Mesh r X Y) (hu:Strand r u) (hv:Strand r v):
  Mesh r (wrap u v X) (wrap u v Y):=
 .mul (.mul (.diag fun i=> .refl (hu i).1) h)
  (.diag fun i=> .refl (hv.recip i).1)
lemma Mesh.grow {s} (h:Mesh r X X) (h' :Grow (s) (r) (1)):Mesh s X X:=
 .refl fun i j=>Grow.change (h i j).1 h'
def slant (x:(fixed ℂ)):PlaneM:=by
 refine (im (ad start x ⟨_,constV⟩) _ (mat26 ℂ _)).pick ?_
 rintro ⟨_,x⟩;exact !![1,0;x,1]
lemma slant_00 (x):slant x 0 0= 1:=by refine (askFix26 (ad start x ⟨_,constV⟩) _).use ?_;rintro ⟨_,x⟩; rfl
lemma slant_01 (x):slant x 0 1= 0:=by refine (askFix26 (ad start x ⟨_,constV⟩) _).use ?_;rintro ⟨_,x⟩; rfl
lemma slant_10 (x):slant x 1 0= x:=by refine (askFix26 (ad start x ⟨_,constV⟩) _).use ?_;rintro ⟨_,x⟩; rfl
lemma slant_11 (x):slant x 1 1= 1:=by refine (askFix26 (ad start x ⟨_,constV⟩) _).use ?_;rintro ⟨_,x⟩; rfl
lemma wrap_slant (hu: ∀ i,u i≠ 0):
  wrap u u (slant x)= slant (u 1/ u 0* x):=by
 apply HMatrix.ext; intro i j
 rcases legs_cases i with rfl|rfl<;> rcases legs_cases j with rfl|rfl<;>
  simp [wrap_apply,slant_00,slant_01,slant_10,slant_11,hu]
lemma Mesh.slant (h:NearSide r x y):Mesh r (slant x) (slant y):=by
 intro i j
 rcases legs_cases i with rfl|rfl<;> rcases legs_cases j with rfl|rfl<;>
   simp only [slant_00,slant_01,slant_10,slant_11]
 · exact .one
 · exact .zero
 · exact h
 · exact .one
end OAI.NumberTheory.RankCircuits.Crystal.Deck
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
namespace Tin
open Flow Real
variable {F:Flow} {A B I:Type} [AddCommGroup A] [AddCommGroup B]
def Small (f:A →+ (I→ ℤ)) (w:ℝ) (d:Deck F A):=
 ∀ a∈ d.support, ∀ i, |(f a i:ℝ)| ≤ w
variable {f:A →+ (I→ ℤ)} {w z:ℝ} {d e:Deck F A}
namespace Small
theorem mono (h:Small f w d) (l:w≤ z):Small f z d:=
 fun _ m i=> (h _ m i).trans l
theorem map {g:B →+ (I→ ℤ)} {p:A →+ B} (h:Small (g.comp p) w d):
  Small g w (d.map p):=by
 intro a m; rw [Deck.support_map] at m
 obtain ⟨b,m,rfl⟩:=m
 exact h b m
theorem of_map {g:B →+ (I→ ℤ)} {p:A →+ B} (h:Small g w (d.map p)):
  Small (g.comp p) w d:=
 fun _ m=> h _ (by rw [Deck.support_map]; exact ⟨_,m,rfl⟩)
theorem zero (f:A →+ (I→ ℤ)):Small f 0 (0:Deck F A):=by
 simp [Small]
theorem add (h:Small f w d) (k:Small f z e):Small f (w+z) (d+e):=by
 intro a m i; rw [Deck.support_add] at m
 obtain ⟨x,m,y,n,rfl⟩:=m
 rw [map_add,Pi.add_apply,Int.cast_add]
 exact (abs_add_le ..).trans (add_le_add (h _ m i) (k _ n i))
theorem both (h:Small f (exp w) d) (k:Small f (exp z) e):
  Small f (exp (max w z+ 1)) (d+e):=by
 apply (h.add k).mono
 rw [exp_add]
 nlinarith [exp_le_exp.mpr (le_max_left w z),exp_le_exp.mpr (le_max_right w z),
  exp_pos (max w z),add_one_le_exp 1]
theorem nsmul (h:Small f w d) (n:ℕ):Small f (n*w) (n• d):=by
 induction n with
 | zero=> simpa using zero f
 | succ _ ih=> simpa [add_mul,add_smul] using ih.add h
theorem expand (h:Small f (exp w) d) {n:ℕ} {x:ℝ} (nx:n≤ exp x):
  Small f (exp (w+x)) (n• d):=by
 rw [add_comm,exp_add]
 exact (h.nsmul _).mono (by gcongr)
theorem ent_le [Flow.Laws F] [Finite I] (h:Small f (exp w) d) (hw:0≤ w)
  (inj:Function.Injective f):
  d.ent≤ Nat.card I* (w+2):=by
 have:=d.support_nonempty.coe_sort
 have:=d.support_finite.to_subtype
 exact d.ent_le_log.trans (log_card_le hw (inj.comp Subtype.val_injective) (fun a=> h _ a.2))
end Small
section
variable (e:A ≃+ (I→ ℤ)) (w:ℝ)
def embed (b:I→ X w):=e.symm (fun i=> put (b i))
theorem injective:Function.Injective (embed e w):=
 fun _ _ h=> funext fun _=> inj_put w (congrFun (e.symm.injective h) _)
def Box (a:A):= ∀ i,In w (e a i)
theorem box_embed (b:I→ X w):Box e w (embed e w b):=by
 intro i; simpa [embed] using in_put (b i)
theorem box_iff (a:A):Box e w a↔ ∃ b,embed e w b= a:=by
 refine ⟨fun h=> ?_,by rintro ⟨_,rfl⟩; apply box_embed⟩
 choose b g using fun i=> (h i).surj
 exact ⟨b,e.symm_apply_eq.mpr (funext g)⟩
variable (F) [Finite I] [Good F]
def cube:Packet F A:=
 let p:=(Good.fresh (F:=F) (I→ X w)).choose
 ⟨p.desk,embed e w∘ p.signal,(injective ..).comp p.inj⟩
theorem budget_cube:(cube F e w).deck.Budget 0:=
 (Packet.budget _).mono (Good.fresh (F:=F) (I→ X w)).choose_spec.2.1.le
theorem ent_cube:(cube F e w).deck.ent= Nat.card I* log (side w):=by
 rw [Packet.ent_deck]
 refine (Good.fresh (F:=F) (I→ X w)).choose_spec.2.2.trans ?_
 simp [X,Nat.card_fun,log_pow]
theorem ent_cube_lo:Nat.card I* w≤ (cube F e w).deck.ent:=by
 rw [ent_cube]; gcongr; exact log_side_lo w
theorem support_cube {a}:a∈ (cube F e w).deck.support↔ Box e w a:=by
 rw [Packet.support_deck,box_iff]
 have h:=(Good.fresh (F:=F) (I→ X w)).choose_spec.1
 constructor
 · rintro ⟨_,rfl⟩; exact ⟨_,rfl⟩
 · rintro ⟨b,rfl⟩; obtain ⟨_,rfl⟩:=h b; exact ⟨_,rfl⟩
theorem small_cube:Small e.toAddMonoidHom (exp w) (cube F e w).deck:=
 fun _ m i=> ((support_cube ..).mp m i).abs.le
end
end Tin
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- Auxiliary estimates for the two meshes in Assembly.Pendant
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
open St ScaleSeq
variable {G:Scale}
lemma railMin71 {δ:G.R} (p:0<δ) (d:Grow 2 1 δ):
   HasSt (min δ 1) (sts (min δ 1))∧ 0<sts (min δ 1):=by
 have h:HasSt (min δ 1) (sts (min δ 1)):=has_sts (Grow.of_abs_le (by
   rw [abs_of_pos (lt_min p zero_lt_one),abs_one]
   exact min_le_right ..))
 refine ⟨h,(HasSt.zero.lt h).mpr fun e=>?_⟩
 change Much 2 (max (min δ 1-0) 0) 1 at e
 rw [sub_zero,max_eq_left (lt_min p zero_lt_one).le] at e
 apply e
 rcases le_total δ 1 with l|l
 · rwa [min_eq_left l]
 · rw [min_eq_right l]; exact Grow.refl _
lemma railBound71 {x:fixed ℝ} (h:Grow 2 x 1) (g:Scale):Grow 2 (g.res x) 1:=by
 have a:AlmostEq 2 x (g.res x).val:=fun r=>Scale.res_approx (B35.unif h g) r.weaken
 rw [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one]
 exact AlmostEq.bounded a.symm h
lemma railCoeff71 {x:fixed ℝ} (h:Grow 2 x 1) (g:Scale) (r b:ℝ):
  Grow 2 (g.ofReal r*g.res x^2*g.ofReal b) 1:=by
 have e:Grow 2 (g.res x^2) 1:=by simpa only [one_pow] using (railBound71 h g).pow 2
 simpa only [one_mul] using Grow.mul (Grow.mul (estimates g r).1 e) (estimates g b).1
lemma railTiny71 (gt:⊥<G):AlmostLE 2 (G.res G.v⁻¹) 0:=by
 have m:G.Mod G.v⁻¹:=B35.down G.mod_one (inv_pos.mpr G.v_pos).le
  (inv_le_one_of_one_le₀ (one_le_two.trans G.two_le))
 have e:AlmostEq 2 G.v⁻¹ (G.res G.v⁻¹).val:=fun r=>Scale.res_approx m r.weaken
 have b:AlmostEq 2 G.v⁻¹ 0:=by
  have t:=B35.bigInv (Scale.lt_def.mp gt)
  unfold Scale.Tiny at t
  rw [Scale.v_bot] at t
  unfold AlmostEq
  rwa [sub_zero]
 intro r
 rw [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one,Scale.R.val_max,
  Scale.R.val_sub,Scale.R.val_zero] at r
 exact AlmostEq.le (AlmostEq.trans e.symm b) r
lemma railSlack71 {ε:fixed ℝ} (n:0<ε) (t:Much 2 ε 1) (g:Much ε⁻¹ 1 G.v)
  {a:G.R} (h:AlmostLE (G.res ε⁻¹) a 0):a≤G.res ε^10:=by
 have m:G.Mod ε:=B35.unif t.grow G
 have i:G.Mod ε⁻¹:=Grow.base_of_le (le_of_not_gt (fun u=>g (Grow.base_of_le u.le)))
 have e:G.res ε⁻¹*G.res ε=1:=by
  rw [← Scale.res_mul i m,inv_mul_cancel₀ n.ne',Scale.res_one]
 have w:Grow (G.res ε⁻¹) 1 (G.res ε):=by
  have x:Grow (G.res ε⁻¹) (G.res ε⁻¹) 1:=Grow.base_of_le le_rfl
  simpa only [e,one_mul] using Grow.mul x (Grow.refl (G.res ε))
 have v:Grow (G.res ε⁻¹) 1 (G.res ε^10):=by simpa only [one_pow] using w.pow 10
 by_contra! l
 apply h
 rw [sub_zero]
 apply v.trans
 apply Grow.of_abs_le
 rw [abs_of_nonneg (Even.pow_nonneg (by decide:Even 10) _)]
 exact l.le.trans ((le_max_left ..).trans (le_abs_self _))
lemma railPhase71:Legal (fun j:fixed ℤ=>phase 1 j):=by
 refine legal_fun fun I _ hj=>?_
 exact Lift.plot_map₂ (fun x y:ℝ=>x/y)
  (Lift.plot_map₂ (fun x y:ℝ=>x/y) (Lift.plot_map (fun i:ℤ=>(i:ℝ)) hj)
   (legal_auto shearBase I)) (legal_auto (hsqrt 1) I)
lemma railClip71:Legal (fun j:fixed ℤ=>if |phase 1 j|≤1 then j else 0):=by
 refine legal_fun fun I _ hj=>plot_ite ?_ hj (legal_auto _ I)
 exact legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤y)
  (NSA.legal_abs.map (railPhase71.map hj)) (legal_auto (1:fixed ℝ) I))
variable {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {W:Curve C H t} {V:C.Obj} {U:HPrime→H.Obj}
variable {I:NSA.Obj.{3}}
set_option maxHeartbeats 580000 in
lemma railRent71 [C.Compact] (a:W.Bundle V U) (b:G.R) (p:0≤b)
  {x:I→V.Flag} (h:Richly x):Penalty (fun j=> -(a.dg (x j))*b):=by
 have m:Petit (fun _:I=>U):=⟨legal_fun fun _ _ _=>a.legal_hot.plot,Knotted.const _⟩
 have w:Reward (fun j=>a.dg (x j)):=Curve.Bundle.reward_dg
  (A:=fun _:I=>V) (x:=fun _=>a) (k:=fun _=>t.fast)
  ⟨legalK _,Knotted.const _⟩ m ⟨legalK _,Knotted.const _⟩ h ⟨legalK _,Knotted.const _⟩
 exact w.penalty_neg.mul_right (.const _) (fun _=>p)
set_option maxHeartbeats 580000 in
lemma railDist71 [C.Wealth] {x y:I→V.Flag} (h:Richly x) (l:Petit y):
  Penalty (fun j=>(x j).nd (y j)):=by
 have a:Petit (fun _:I=>V.unitView):=⟨legalK _,Knotted.const _⟩
 have b:Richly (fun j=>(x j).unitPt):=Arena.Obj.rich_project
  (v:=fun _:I=>V.unitView) (x:=x) (m:=fun j=>(x j).fits_same) a h
 have r:Richly y:=Flag.rich_petit (v:=fun _:I=>V) ⟨legalK _,Knotted.const _⟩ l
 have c:Richly (fun j=>(y j).unitPt):=Arena.Obj.rich_project
  (v:=fun _:I=>V.unitView) (x:=y) (m:=fun j=>(y j).fits_same) a r
 exact Arena.Pt.penalty_d b c
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star
open OAI.NumberTheory.RankCircuits
def Goal:Prop:=scene.ModularPrices
def tip (i:ℕ) (r:Ray):Grove:=Finsupp.single i (Hub.ray r 1)
@[simp] theorem branch_one (i:ℕ) (r s:Ray):branch i r s 1= tip i r:=by
 norm_num [branch,Hub.line,tip]
@[simp] theorem branch_neg_one (i:ℕ) (r s:Ray):branch i r s (-1)= tip i s:=by
 norm_num [branch,Hub.line,tip]
@[simp] theorem branch_zero (i:ℕ) (r s:Ray):branch i r s 0= 0:=by simp [branch]
def tripodsOn (e:Sharp.Axis ↪ ℕ):Sharp.Tripods scene where
 ray i:=tip (e i)
 line i r s h:=⟨⟨_,flat_branch (e i) h⟩,branch_one _ _ _,branch_neg_one _ _ _⟩
 pair i j hij r s r' s' h h' :=by
  have p:=(flat_branch (e i) h).prod (flat_branch (e j) h')
   (on_branch _ _ _) (on_branch _ _ _)
   (Set.disjoint_singleton.mpr (e.injective.ne hij))
  let E:=WithLp 2 (ℝ× ℝ)
  let a:scene.Apt E:=⟨_,p⟩
  let x:E:=WithLp.toLp _ (1,0)
  let y:E:=WithLp.toLp _ (0,1)
  have hx:x≠ 0:=fun g=> one_ne_zero (congrArg WithLp.fst g:(1:ℝ)= 0)
  have hy:y≠ 0:=fun g=> one_ne_zero (congrArg WithLp.snd g:(1:ℝ)= 0)
  refine ⟨Spectrum.Frame.ofApt a,x,y,hx,hy, ?_⟩
  change a.y x= tip (e i) r∧ a.y (-x)= tip (e i) s∧
   a.y y= tip (e j) r'∧ a.y (-y)= tip (e j) s'
  simp [a,x,y,E,zero_overlay,overlay_zero]
def tripods:Sharp.Tripods scene:=tripodsOn ⟨Fin.val,Fin.val_injective⟩
end OAI.NumberTheory.EllipticRank.Star
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
structure Watch (K:Type) [Field K] (Ω:Type) where
 R:Stage K
 e:(Ω→ K)→ₐ[K] R.A
 pos x:R.Pos (e x)
 root x:R.Rooted (e x)
structure Game (K:Type) [Field K] where
 Ω:Type
 State:Type 1
 sees:State→ Set (Watch K Ω)
 Step:State→ State→ ℝ→ Prop
 narrower {s t c}:Step s t c→ sees t⊆ sees s
 refl s:Step s s 0
 mono {s t b c}:Step s t b→ b≤ c→ Step s t c
 add {s t u b c}:Step s t b→ Step t u c→ Step s u (b+c)
open Real
namespace Game
variable {K:Type} [Field K] {G:Game K}
abbrev Signal (G:Game K):=G.Ω→ K
abbrev Scope (G:Game K):=Set (Watch K G.Ω)
def Win (G:Game K) (c:ℝ) (P:G.Scope→ Prop):=
 ∀ s:G.State, ∃ t:G.State,G.Step s t c∧ ∀ U⊆ G.sees t,P U
def Get (G:Game K) (g:ℝ):=G.Win (exp (-g))
variable {P Q:G.Scope→ Prop} {a b c:ℝ}
namespace Win
lemma pure (hc:0≤ c) (h: ∀ U,P U):G.Win c P:=
 fun s=> ⟨s,G.mono (G.refl s) hc,fun U _=> h U⟩
lemma weaken (h:G.Win a P) (e:a≤ b):G.Win b P:=by
 intro s
 obtain ⟨t,k,u⟩:=h s
 exact ⟨t,G.mono k e,u⟩
lemma map (h:G.Win a P) (f: ∀ U,P U→ Q U):G.Win a Q:=by
 intro s
 obtain ⟨t,k,u⟩:=h s
 exact ⟨t,k,fun V hv=> f V (u V hv)⟩
lemma bind (h:G.Win a P) (e:a+b≤ c)
  (f: ∀ U,P U→ G.Win b (fun V=> V⊆ U→ Q V)):
  G.Win c Q:=by
 intro s
 obtain ⟨t,k,u⟩:=h s
 obtain ⟨t',k',u'⟩:=f _ (u _ Set.Subset.rfl) t
 exact ⟨t',G.mono (G.add k k') e,fun V hv=> u' V hv (hv.trans (G.narrower k'))⟩
lemma both (hp:G.Win a P) (hq:G.Win b Q):
  G.Win (a+b) (fun U=> P U∧ Q U):=by
 intro s
 obtain ⟨t,k,u⟩:=hp s
 obtain ⟨t',k',u'⟩:=hq t
 exact ⟨t',G.add k k',fun V hv=> ⟨u V (hv.trans (G.narrower k')),u' V hv⟩⟩
lemma batchOn {I:Type*} {cost:I→ ℝ} {P:I→ G.Scope→ Prop} {s:Finset I}
  (h: ∀ i∈ s,G.Win (cost i) (P i)):
  G.Win (∑ i∈ s,cost i) (fun U=> ∀ i∈ s,P i U):=by
 classical
 induction s using Finset.induction with
 | empty=> simp only [Finset.sum_empty]; exact pure le_rfl (by simp)
 | @insert i s hi ih=>
  rw [Finset.sum_insert hi]
  refine ((h i (by simp)).both (ih (fun j hj=> h j (Finset.mem_insert_of_mem hj)))).map ?_
  intro U h j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact h.1
  · exact h.2 _ hj
lemma batch {I:Type*} [Fintype I] {cost:I→ ℝ} {P:I→ G.Scope→ Prop}
  (h: ∀ i,G.Win (cost i) (P i)):
  G.Win (∑ i,cost i) (fun U=> ∀ i,P i U):=
 (batchOn (fun i _=> h i)).map (fun _ f i=> f i (Finset.mem_univ _))
end Win
namespace Get
lemma win (h:G.Get a P):G.Win (exp (-a)) P:=h
lemma pure (h: ∀ U,P U):G.Get a P:=
 Win.pure (exp_pos _).le h
lemma map (h:G.Get a P) (f: ∀ U,P U→ Q U):G.Get a Q:=
 Win.map h f
lemma weaken (h:G.Get a P) (e:b≤ a):G.Get b P:=
 Win.weaken h (exp_le_exp.mpr (neg_le_neg e))
lemma use (h:G.Get a P) (e:b≤ a) (f: ∀ U,P U→ Q U):G.Get b Q:=
 (h.weaken e).map f
lemma pair_cost (c:ℝ):exp (-(c+1))+ exp (-(c+1))≤ exp (-c):=by
 rw [← two_mul]
 have t:(2:ℝ)≤ exp 1:=by linarith only [add_one_le_exp 1]
 exact (mul_le_mul_of_nonneg_right t (exp_pos _).le).trans_eq
  (by rw [← exp_add]; congr 1; ring)
lemma bind (h:G.Get a P) (e:c+1≤ a)
  (f: ∀ U,P U→ G.Get (c+1) (fun V=> V⊆ U→ Q V)):
  G.Get c Q:=
 Win.bind (h.weaken e) (pair_cost _) f
lemma both (hp:G.Get a P) (hq:G.Get b Q) (e:c+1≤ a) (g:c+1≤ b):
  G.Get c (fun U=> P U∧ Q U):=
 Win.weaken (Win.both (hp.weaken e) (hq.weaken g)) (pair_cost _)
variable {I:Type*}
lemma batch_cost {n:ℕ} (h:n≤ exp (a-b)):
  n• exp (-a)≤ exp (-b):=by
 rw [nsmul_eq_mul]
 exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq
  (by rw [← exp_add]; congr 1; ring)
lemma batchOn {P:I→ G.Scope→ Prop} {s:Finset I}
  (h: ∀ i∈ s,G.Get a (P i)) (b:ℝ) (hc:s.card≤ exp (a-b)):
  G.Get b (fun U=> ∀ i∈ s,P i U):=
 (Win.batchOn (fun i hi=> (h i hi).win)).weaken
  (by rw [Finset.sum_const]; exact batch_cost hc)
lemma batch [Fintype I] {P:I→ G.Scope→ Prop}
  (h: ∀ i,G.Get a (P i)) (b:ℝ) (hc:Fintype.card I≤ exp (a-b)):
  G.Get b (fun U=> ∀ i,P i U):=
 (Win.batch (fun i=> (h i).win)).weaken
  (by rw [Finset.sum_const]; exact batch_cost hc)
lemma pair {P:Bool→ G.Scope→ Prop} (h: ∀ i,G.Get a (P i)):
  G.Get (a-1) (fun U=> ∀ i,P i U):=
 batch h _ (by rw [Fintype.card_bool]; push_cast; rw [show a-(a-1)= 1 by ring]; linarith only [add_one_le_exp 1])
lemma fraction [Fintype I] {P:I→ G.Scope→ Prop} {c:I→ ℝ}
  (hc: ∑ i,exp (-c i)≤ 1) (h: ∀ i,G.Get (a+c i) (P i)):
  G.Get a (fun U=> ∀ i,P i U):=by
 apply (Win.batch (fun i=> (h i).win)).weaken
 simp only [neg_add,exp_add, ← Finset.mul_sum]
 exact mul_le_of_le_one_right (exp_pos _).le hc
end Get
end Game
variable {K:Type} [Field K] {Ω:Type} {x y:Ω→ K} {a b c:ℝ}
def Integer (w:ℝ) (x:Ω→ K):Prop:=
 ∀ i, ∃ z:ℤ,x i= z∧ |(z:ℝ)| ≤ exp w
namespace Integer
lemma mono (hx:Integer a x) (h:a≤ b):Integer b x:=by
 intro i
 obtain ⟨z,e,g⟩:=hx i
 exact ⟨z,e,g.trans (exp_le_exp.mpr h)⟩
lemma zero:Integer a (0:Ω→ K):=
 fun _=> ⟨0,by simp,by simpa using (exp_pos a).le⟩
lemma neg (hx:Integer a x):Integer a (-x):=by
 intro i
 obtain ⟨z,e,g⟩:=hx i
 exact ⟨-z,by simp [e],by simpa⟩
lemma sub (hx:Integer a x) (hy:Integer a y):Integer (a+1) (x-y):=by
 intro i
 obtain ⟨z,e,g⟩:=hx i
 obtain ⟨t,f,h⟩:=hy i
 refine ⟨z-t,by simp [e,f],?_⟩
 rw [Int.cast_sub,exp_add]
 refine (abs_sub _ _).trans ((add_le_add g h).trans ?_)
 rw [← mul_two]
 exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1]) (exp_pos _).le
lemma mul (hx:Integer a x) (hy:Integer b y):Integer (a+b) (x*y):=by
 intro i
 obtain ⟨z,e,g⟩:=hx i
 obtain ⟨t,f,h⟩:=hy i
 refine ⟨z*t,by simp [e,f],?_⟩
 rw [Int.cast_mul,abs_mul,exp_add]
 exact mul_le_mul g h (abs_nonneg _) (exp_pos _).le
lemma sum {I:Type*} {s:Finset I} {x:I→ Ω→ K} (h: ∀ i∈ s,Integer a (x i))
   (b:ℝ) (hs:s.card≤ exp (b-a)):
   Integer b (∑ i∈ s,x i):=by
 intro j
 choose! z hz hw using fun i hi=> h i hi j
 refine ⟨∑ i∈ s,z i, ?_,?_⟩
 · rw [Int.cast_sum,Finset.sum_apply]; exact Finset.sum_congr rfl hz
 rw [Int.cast_sum]
 refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum hw).trans ?_)
 rw [Finset.sum_const,nsmul_eq_mul]
 exact (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans_eq
   (by rw [← exp_add,sub_add_cancel])
lemma sum_bool {x:Bool→ Ω→ K} (h: ∀ i,Integer a (x i)):
  Integer (a+1) (∑ i,x i):=
 sum (fun i _=> h i) _ (by rw [Finset.card_univ,Fintype.card_bool]; push_cast; rw [show a+1-a= 1 by ring]; linarith only [add_one_le_exp 1])
end Integer
abbrev Watch.Slope (w:Watch K Ω) (l:Line) (a:ℝ) (x:Ω→ K):=
 w.R.Slope l a (w.e x)
namespace Game
class Live (G:Game K):Prop where
 compact {g:ℝ} {s:G.Signal} (hg:1≤ g) (hs:Integer g s) (l:Line):
  G.Get g (fun U=> ∀ w∈ U,w.Slope l (-exp (32*g)) s)
 split {g:ℝ} {s:G.Signal} (hg:1≤ g) (hs:Integer g s) (l:Line) (t:ℝ):
  G.Get g (fun U=>
   ∃ u v,u+ v= s∧
    Integer (32*g) u∧ Integer (32*g) v∧
    ∀ w∈ U,w.Slope l (t+ exp (-32*g)) u∧ w.Slope (-l) (-t+ exp (-32*g)) v)
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
structure Knife where
 t:ℝ
 eta:ℝ
 pos:0< eta
 left:eta< t
 right:t+ eta< 1
namespace Knife
open Real Filter Stage
variable (d:Knife)
def g (k:ℤ):=exp (k*(d.eta/8))
lemma g_pos (k):0< d.g k:=exp_pos _
lemma g_mono:StrictMono d.g:=
 fun _ _ h=> exp_lt_exp.mpr (mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) (div_pos d.pos (by norm_num)))
lemma g_step (k):d.g k≤ d.g (k+1):=d.g_mono.monotone (by omega)
lemma g_upper (k):d.g (k+1)≤ d.g k+ d.eta/4* d.g k:=by
 have e:exp (d.eta/8)≤ 1+ d.eta/4:=by
  have e:=add_one_le_exp (-(d.eta/8))
  rw [exp_neg] at e
  have he:=exp_pos (d.eta/8)
  have h:=mul_le_mul_of_nonneg_right e he.le
  rw [inv_mul_cancel₀ he.ne'] at h
  apply le_of_mul_le_mul_left _ (show 0< -(d.eta/8)+1 by linarith [d.left,d.right])
  exact h.trans (by nlinarith only [d.pos,d.left,d.right])
 unfold g
 rw [Int.cast_add,Int.cast_one,add_mul,one_mul,exp_add]
 exact (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans_eq (by ring)
def threshold (k j:ℤ):=d.t* d.g k- (1-d.t)* d.g j
def lo (r:ℝ):=(d.t-d.eta)*r
def hi (r:ℝ):=(d.t+d.eta)*r
variable {a b r:ℝ}
lemma lo_pos (hr:0< r):0< d.lo r:=mul_pos (sub_pos.mpr d.left) hr
lemma sep (hr:0< r):d.lo r< d.hi r:=mul_lt_mul_of_pos_right (by linarith only [d.pos]) hr
lemma hi_pos (hr:0< r):0< d.hi r:=(d.lo_pos hr).trans (d.sep hr)
lemma room (hr:0< r):d.hi r< r:=mul_lt_of_lt_one_left hr d.right
lemma threshold_lt (hr:0< r) (ha:0≤ a) (hb:0≤ b) (e:a+b=r)
  (h:d.hi r≤ a) (k j):
  d.threshold k j* r< d.g k* a+ -d.g (j+1)* b:=by
 subst r
 unfold hi at h
 unfold threshold
 have ge:=mul_nonneg d.pos.le (d.g_pos j).le
 linarith only [mul_le_mul_of_nonneg_right h (d.g_pos k).le,
  mul_le_mul_of_nonneg_right h (d.g_pos j).le,
  mul_le_mul_of_nonneg_right (d.g_upper j) hb,
  mul_pos (mul_pos d.pos (d.g_pos k)) hr,mul_nonneg ge ha,mul_nonneg ge hb]
lemma threshold_gt (hr:0< r) (ha:0≤ a) (hb:0≤ b) (e:a+b=r)
  (h:a≤ d.lo r) (k j):
  -(-d.g (k+1)* a+ d.g j* b)< d.threshold k j* r:=by
 subst r
 unfold lo at h
 unfold threshold
 have ge:=mul_nonneg d.pos.le (d.g_pos k).le
 linarith only [mul_le_mul_of_nonneg_right h (d.g_pos k).le,
  mul_le_mul_of_nonneg_right h (d.g_pos j).le,
  mul_le_mul_of_nonneg_right (d.g_upper k) ha,
  mul_pos (mul_pos d.pos (d.g_pos j)) hr,mul_nonneg ge ha,mul_nonneg ge hb]
def north:=(Line.base spindle).turn
def south (u:Bool):=(north u).away
def line (u:Bool):=(north u).meet
@[simp] lemma axis_north (u):(north u).axis= spindle:=by simp [north]
@[simp] lemma axis_south (u v):(south u v).axis= spindle:=by simp [south]
@[simp] lemma axis_line (u v):(line u v).axis= spindle:=by simp [line]
def board (N:ℕ):=Finset.Ico (-(N:ℤ)) (N:ℤ)
lemma board_mono:Monotone board:=
 fun _ _ h=> Finset.Ico_subset_Ico (by omega) (by omega)
variable {K:Type} [Field K]
section
variable (R:Stage K)
def partX (u v:Bool) (k:ℤ) (x:R.A):=
 R.box (line u v) (d.g k) (d.g (k+1)) (R.high (north u) 0 x)
def partY (u v:Bool) (j:ℤ) (y:R.A):=
 R.box (-line u v) (d.g j) (d.g (j+1)) (R.high (south u v) 0 y)
def gate (u v:Bool) (k j:ℤ) (x y:R.A):=
 R.high (line u v) (d.threshold k j) (x*y)
def geo (N:ℕ) (x y:R.A):=
 ∑ u, ∑ v, ∑ k∈ board N, ∑ j∈ board N,
  d.gate R u v k j (d.partX R u v k x) (d.partY R u v j y)
lemma partX_blade (u v k):R.Blade (d.partX R u v k):=
 (blade_box (axis_line u v) _ _).comp (.high (axis_north u) _)
lemma partY_blade (u v j):R.Blade (d.partY R u v j):=
 (blade_box (l:= -line u v) (by simp) _ _).comp (.high (axis_south u v) _)
lemma gate_form (u v k j):R.Form (d.gate R u v k j):=
 Form.mul.post (.high (axis_line _ _) _)
lemma geo_form (N):R.Form (d.geo R N):=
 Form.sum (fun _=> Form.sum (fun _=> Form.sum (fun _=> Form.sum (fun _=>
  (d.gate_form ..).pre (d.partX_blade ..) (d.partY_blade ..)) _) _) _) _
end
variable {R:Stage K}
def select (N:ℕ) (p:R.Point) (x y:R.A):=
 p.e (
  R.above (d.hi p.r) x* y
  + d.geo R N (R.above (d.lo p.r) x- R.above (d.hi p.r) x) y)
variable (N:ℕ) (p:R.Point) {x:R.A}
lemma form:R.Form (d.select N p):=by
 have l:=Blade.above (R:=R) (d.lo_pos p.pos).ne'
 have h:=Blade.above (R:=R) (d.hi_pos p.pos).ne'
 exact ((Form.mul.pre h .id).plus ((d.geo_form R N).pre (l.minus h) .id)).post (.slice p.i)
lemma rate (x y):R.Rate p.r (d.select N p x y):=p.loc _
lemma top (h:R.Gt (d.hi p.r) x) (y:R.A):d.select N p x y= p.e (x*y):=by
 have l:=(h.ge (d.hi_pos p.pos).ne').gt (d.sep p.pos)
 rw [select,l.above_eq (d.lo_pos p.pos).ne',h.above_eq (d.hi_pos p.pos).ne',sub_self,
  (d.geo_form R N).zero1,add_zero]
lemma bottom (h:R.Lt (d.lo p.r) x) (y:R.A):d.select N p x y= 0:=by
 have g:=(h.le (d.lo_pos p.pos).ne').lt (d.sep p.pos)
 rw [select,h.above_zero (d.lo_pos p.pos).ne',g.above_zero (d.hi_pos p.pos).ne',sub_self,
  (d.geo_form R N).zero1,zero_mul,add_zero,map_zero]
lemma middle (l:R.Gt (d.lo p.r) x) (h:R.Lt (d.hi p.r) x) (y:R.A):
  d.select N p x y= p.e (d.geo R N x y):=by
 rw [select,l.above_eq (d.lo_pos p.pos).ne',h.above_zero (d.hi_pos p.pos).ne',sub_zero,
  zero_mul,zero_add]
lemma raw (hx:R.Rate a x) (h:d.hi p.r< a) (y):d.select N p x y= p.e (x*y):=
 d.top N p (hx.ge.gt h) y
lemma zero (hx:R.Rate a x) (h:a< d.lo p.r) (y):d.select N p x y= 0:=
 d.bottom N p (hx.le.lt h) y
private lemma side {i:R.I} {c:ℝ} (hi:R.At i a) (hc:c≠ 0) (z:R.A):
   (a≤ c∧ R.Lt c (R.slice i z))∨ (c≤ a∧ R.Gt c (R.slice i z)):=by
 rcases lt_trichotomy a c with h|rfl|h
 · exact .inl ⟨h.le,(hi.le z).lt h⟩
 · exact (R.decides i a hc).imp
    (fun g=> ⟨le_rfl,fun _=> (g z).eq⟩) (fun g=> ⟨le_rfl,fun _=> (g z).eq⟩)
 · exact .inr ⟨h.le,(hi.ge z).gt h⟩
lemma cases_slice {i:R.I} (hi:R.At i a) (x y):
   (d.hi p.r≤ a∧ d.select N p (R.slice i x) y= p.e (R.slice i x* y))∨
   (a≤ d.lo p.r∧ d.select N p (R.slice i x) y= 0)∨
   (d.lo p.r≤ a∧ a≤ d.hi p.r∧
    d.select N p (R.slice i x) y= p.e (d.geo R N (R.slice i x) y)):=by
 rcases side hi (d.lo_pos p.pos).ne' x with ⟨ha,h⟩|⟨ha,h⟩
 · exact .inr (.inl ⟨ha,d.bottom N p h y⟩)
 rcases side hi (d.hi_pos p.pos).ne' x with ⟨ha',g⟩|⟨ha',g⟩
 · exact .inr (.inr ⟨ha,ha',d.middle N p h g y⟩)
 · exact .inl ⟨ha',d.top N p g y⟩
lemma double {x y:R.A} (hx:R.Pos x) (hy:R.Pos y):
  R.Double p.r (fun i j=> d.select N p (R.slice i x) (R.slice j y))
   (d.select N p x y):=
 (d.form N p).double (d.rate N p) hx hy
lemma unit (hx:R.Pos x):d.select N p x 1= p.e x:=by
 apply Eq.trans (b:=p.e (x*1)) _ (by rw [mul_one])
 refine (d.double N p hx R.rate_one.ge).eq_of
   ((Form.mul.post (.slice p.i)).double (fun _ _=> p.loc _) hx R.rate_one.ge) ?_
 intro i j a b h
 change d.select _ _ _ _= p.e (R.slice i x* R.slice j 1)
 by_cases hz:R.slice j 1= 0
 · rw [hz,(d.form N p).zero2,mul_zero,map_zero]
 · have e:=(h.right 1).unique (R.rate_one.slice j) hz
   exact d.raw N p (h.left x) (by linarith only [h.eq,d.room p.pos,e]) _
def Cuts (x y z:R.A):=
 ∀ᶠ n in atTop, ∀ p:R.Point,p.e z= d.select n p x y
end Knife
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Knife
open Stage Filter
variable {K:Type} [Field K] {R:Stage K}
structure Range (d:Knife) (n:ℕ) (l:Line) (x:R.A) (f:ℤ→ R.A):Prop where
 pos k:R.Pos (f k)
 root k:R.Rooted (f k)
 cut k:R.Matches (R.box l (d.g k) (d.g (k+1))) x (f k)
 off k:k∉ board n→ f k= 0
 sum: ∑ k∈ board n,f k= x
structure Scatter (l:Line) (x:R.A) (f:Bool→ R.A):Prop where
 cut u:R.Matches (R.high (l.turn u) 0) x (f u)
 sum: ∑ u,f u= x
variable {n:ℕ} {d:Knife}
namespace Range
variable {l:Line} {x:R.A} {f:ℤ→ R.A} {a:ℝ} {i:R.I}
lemma low (h:d.Range n l x f) (hi:R.At i a) (ha:0≤ a) (k):
  R.Mark l (d.g k*a) (R.slice i (f k)):=
 ((h.cut k).low (d.g_step k)).slice (h.root k) hi ha
lemma upper (h:d.Range n l x f) (hi:R.At i a) (ha:0≤ a) (k):
  R.Mark (-l) (-d.g (k+1)*a) (R.slice i (f k)):=
 ((h.cut k).upper (d.g_step k)).slice (h.root k) hi ha
end Range
structure Prep (d:Knife) (n:ℕ) (x y:R.A) where
 X:Bool→ R.A
 Y:Bool→ Bool→ R.A
 F:Bool→ Bool→ ℤ→ R.A
 G:Bool→ Bool→ ℤ→ R.A
 xs:Scatter (Line.base spindle) x X
 ys u:Scatter (north u).other y (Y u)
 xb u v:d.Range n (line u v) (X u) (F u v)
 yb u v:d.Range n (-line u v) (Y u v) (G u v)
variable {x y:R.A}
namespace Prep
variable (w:d.Prep n x y)
lemma xcut (p:R.Point) (u v k):
  p.e (w.F u v k)= d.partX R u v k (p.e x):=
 (w.xs.cut u).trans ((w.xb u v).cut k) p
lemma ycut (p:R.Point) (u v k):
  p.e (w.G u v k)= d.partY R u v k (p.e y):=
 ((w.ys u).cut v).trans ((w.yb u v).cut k) p
lemma raw_sum (i j:R.I):
  (∑ u, ∑ v, ∑ k∈ board n, ∑ m∈ board n,
   R.slice i (w.F u v k)* R.slice j (w.G u v m))=
  R.slice i x* R.slice j y:=by
 simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum,(w.xb _ _).sum,(w.yb _ _).sum,
  w.xs.sum,(w.ys _).sum]
def ideal:=
 ∑ u, ∑ v, ∑ k∈ board n, ∑ m∈ board n,
  d.gate R u v k m (w.F u v k) (w.G u v m)
def pairTerm (i j:R.I):=
 ∑ u, ∑ v, ∑ k∈ board n, ∑ m∈ board n,
  d.gate R u v k m (R.slice i (w.F u v k)) (R.slice j (w.G u v m))
lemma double (p:R.Point):
  R.Double p.r (fun i j=> p.e (w.pairTerm i j)) (p.e w.ideal):=by
 simp only [pairTerm,ideal,map_sum]
 apply Double.sum; intro u
 apply Double.sum; intro v
 apply Double.sum; intro k
 apply Double.sum; intro m
 exact ((d.gate_form ..).post (.slice p.i)).double (fun _ _=> p.loc _)
  ((w.xb u v).pos k) ((w.yb u v).pos m)
variable {i j:R.I} {a b r:ℝ}
lemma top (h:R.Join i j a b r) (hr:0< r) (ha:d.hi r≤ a):
  w.pairTerm i j= R.slice i x* R.slice j y:=by
 unfold pairTerm
 rw [← w.raw_sum]
 refine Finset.sum_congr rfl fun u _=> Finset.sum_congr rfl fun v _=>
  Finset.sum_congr rfl fun k _=> Finset.sum_congr rfl fun m _=> ?_
 have yhi:=(w.yb u v).upper h.right h.nn2 m
 rw [neg_neg] at yhi
 exact ((h.left _).mul (h.right _)).high_eq
  (mark_prod ((w.xb u v).low h.left h.nn1 k) yhi)
  (by rw [h.eq]; exact d.threshold_lt hr h.nn1 h.nn2 h.eq ha k m)
lemma bottom (h:R.Join i j a b r) (hr:0< r) (ha:a≤ d.lo r):
  w.pairTerm i j= 0:=by
 refine Finset.sum_eq_zero fun u _=> Finset.sum_eq_zero fun v _=>
  Finset.sum_eq_zero fun k _=> Finset.sum_eq_zero fun m _=> ?_
 exact ((h.left _).mul (h.right _)).high_zero
  (mark_prod ((w.xb u v).upper h.left h.nn1 k) ((w.yb u v).low h.right h.nn2 m))
  (by rw [h.eq]; exact d.threshold_gt hr h.nn1 h.nn2 h.eq ha k m)
lemma middle (i j:R.Point) (N:ℕ) (hn:n≤ N):
   w.pairTerm i.i j.i= d.geo R N (i.e x) (j.e y):=by
 unfold geo pairTerm
 simp only [← w.xcut i, ← w.ycut j]
 change (∑ u, ∑ v, ∑ k∈ board n, ∑ m∈ board n,
   d.gate R u v k m (i.e (w.F u v k)) (j.e (w.G u v m)))= _
 refine Finset.sum_congr rfl fun u _=> Finset.sum_congr rfl fun v _=>
   Finset.sum_subset_zero_on_sdiff (board_mono hn) ?_ ?_
 · intro k hk
   exact Finset.sum_eq_zero fun m _=> by
    rw [(w.xb u v).off k (Finset.mem_sdiff.mp hk).2,map_zero,(d.gate_form ..).zero1]
 · intro k _
   exact Finset.sum_subset (board_mono hn) fun m _ hm=> by
    rw [(w.yb u v).off m hm,map_zero,(d.gate_form ..).zero2]
theorem cuts_ideal (hx:R.Pos x) (hy:R.Pos y):d.Cuts x y w.ideal:=by
 filter_upwards [eventually_ge_atTop n] with N hn
 intro p
 refine (w.double p).eq_of (d.double N p hx hy) ?_
 intro i j a b h
 rcases d.cases_slice N p h.left x (R.slice j y) with
   ⟨ha,e⟩ | ⟨ha,e⟩ | ⟨alo,ahi,e⟩
 · rw [e,w.top h p.pos ha]
 · rw [e,w.bottom h p.pos ha,map_zero]
 · rw [e]
   exact congrArg p.e (w.middle
     ⟨i,a,(d.lo_pos p.pos).trans_le alo,h.left⟩
     ⟨j,b,by linarith only [h.eq,d.room p.pos,ahi],h.right⟩ N hn)
theorem cuts (hx:R.Pos x) (hy:R.Pos y) (z:Bool→ Bool→ ℤ→ ℤ→ R.A)
  (hz: ∀ u v, ∀ k∈ board n, ∀ m∈ board n,
   R.Matches (R.high (line u v) (d.threshold k m)) (w.F u v k* w.G u v m) (z u v k m)):
  d.Cuts x y (∑ u, ∑ v, ∑ k∈ board n, ∑ m∈ board n,z u v k m):=by
 filter_upwards [w.cuts_ideal hx hy] with N h
 intro p
 rw [← h p]
 simp only [ideal,map_sum]
 refine Finset.sum_congr rfl fun u _=> Finset.sum_congr rfl fun v _=>
  Finset.sum_congr rfl fun k hk=> Finset.sum_congr rfl fun m hm=>
   (hz u v k hk m hm p).trans (R.high_slice ..)
end Prep
theorem Cuts.sum {I J:Type} [Fintype I] [Fintype J] {x:I→ R.A} {y:J→ R.A}
  {z:I→ J→ R.A} (h: ∀ i j,d.Cuts (x i) (y j) (z i j)) (a:I→ K) (b:J→ K):
  d.Cuts (∑ i,a i• x i) (∑ j,b j• y j) (∑ i, ∑ j,(a i* b j)• z i j):=by
 unfold Cuts at*
 filter_upwards [eventually_all.mpr (fun i=> eventually_all.mpr (h i))] with n hn
 intro p
 simp only [map_sum,map_smul,(d.form n p).sum1,(d.form n p).sum2,
  (d.form n p).smul1,(d.form n p).smul2,hn,smul_smul]
end Knife
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
variable {K:Type} [Field K] {Ω:Type}
abbrev Watch.Take (w:Watch K Ω) (l:Line) (a:ℝ) (x y:Ω→ K):=
 w.R.Matches (w.R.high l a) (w.e x) (w.e y)
abbrev Watch.Box (w:Watch K Ω) (l:Line) (a b:ℝ) (x y:Ω→ K):=
 w.R.Matches (w.R.box l a b) (w.e x) (w.e y)
namespace Game
open Real
variable (G:Game K) [G.Live] {g:ℝ} {x:G.Signal}
theorem take_int (hg:1≤ g) (hx:Integer g x) (l:Line) (t:ℝ):
  G.Get g (fun U=> ∃ y,Integer (32*g) y∧ ∀ w∈ U,w.Take l t x y):=by
 refine (Live.split (G:=G) hg hx l t).map ?_
 rintro U ⟨u,v,rfl,hu,_,h⟩
 refine ⟨u,hu,?_⟩
 intro w hw
 unfold Watch.Take
 rw [map_add]
 exact Stage.matches_split (h w hw).1 (h w hw).2 (lt_add_of_pos_right _ (exp_pos _)) (by linarith only [exp_pos (-32*g)])
theorem scatter (hg:1≤ g) (hx:Integer g x) (l:Line):
   G.Get g (fun U=> ∃ f:Bool→ G.Signal,(∑ u,f u)= x∧
     (∀ u,Integer (32*g) (f u))∧
     ∀ w∈ U, ∀ u,w.Take (l.turn u) 0 x (f u)∧
      w.Slope (l.turn u) (exp (-32*g)) (f u)):=by
 refine (Live.split (G:=G) hg hx l 0).map ?_
 rintro U ⟨u,v,rfl,hu,hv,h⟩
 simp only [neg_zero,zero_add] at h
 refine ⟨fun a=> if a then v else u,by simp [add_comm], ?_, ?_⟩
 · rintro (_|_)
   · exact hu
   · exact hv
 intro w hw
 obtain ⟨hu,hv⟩:=h w hw
 unfold Watch.Take
 rw [map_add]
 rintro (_|_)
 · exact ⟨Stage.matches_split hu hv (exp_pos _) (neg_neg_of_pos (exp_pos _)),hu⟩
 · rw [add_comm]
   exact ⟨Stage.matches_split (b:=exp (-32*g)) hv (by rwa [Line.turn_true,neg_neg]) (exp_pos _) (neg_neg_of_pos (exp_pos _)),hv⟩
lemma telescope {A:Type*} [AddCommGroup A] (f:ℤ→ A) {a b:ℤ} (h:a≤ b):
  ∑ k∈ Finset.Ico a b,(f k- f (k+1))= f a- f b:=by
 induction b,h using Int.leInduction with
 | base=> simp
 | succ b hb ih=>
  have e:Finset.Ico a (b+1)= insert b (Finset.Ico a b):=by
   ext; simp; omega
  rw [e,Finset.sum_insert (by simp),ih,add_comm,sub_add_sub_cancel]
lemma bin (hg:1≤ g) (hx:Integer g x) (l:Line)
   (t:ℤ→ ℝ) (ht:Monotone t) (a b:ℤ) (e:a< b)
   (cnt:(b:ℝ)-a≤ exp g):
   G.Get g (fun U=>
    ∃ f:ℤ→ G.Signal,
      (∑ k∈ Finset.Ico a b,f k)= x∧
      (∀ k,k∉ Finset.Ico a b→ f k= 0)∧
      (∀ k,Integer (65*g) (f k))∧
      ∀ w∈ U, ∀ s r,t a< s→ -r< t b→
       w.Slope l s x→ w.Slope (-l) r x→
       ∀ k,w.Box l (t k) (t (k+1)) x (f k)):=by
 refine (Get.batchOn (s:=Finset.Ico a b)
   (fun k _=> G.take_int (show 1≤ 2*g by linarith only [hg]) (hx.mono (by linarith only [hg])) l (t k))
   g ?_).map ?_
 · rw [Int.card_Ico,show 2*g-g=g by ring]
   have w:(((b-a).toNat:ℕ):ℝ)= (b:ℝ)-a:=by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega:0≤ b-a),Int.cast_sub]
   exact w.le.trans cnt
 intro U h
 choose! y hy cut using h
 let z k:=if k≤ a then x else if b≤ k then 0 else y k
 refine ⟨fun k=> z k- z (k+1), ?_, ?_, ?_, ?_⟩
 · simpa [z,e.not_ge] using telescope z e.le
 · intro k hk
   simp only [Finset.mem_Ico] at hk
   apply sub_eq_zero.mpr
   dsimp [z]
   split_ifs<;> first | rfl | omega
 · have hz k:Integer (32*(2*g)) (z k):=by
    dsimp [z]
    split_ifs
    · exact hx.mono (by linarith only [hg])
    · exact .zero
    exact hy k (Finset.mem_Ico.mpr (by omega))
   exact fun k=> ((hz _).sub (hz _)).mono (by linarith only [hg])
 · intro w hw s r hs hr hl hu
   have hz k:w.Take l (t k) x (z k):=by
    dsimp [z]
    split_ifs with ha hb
    · exact hl.all ((ht ha).trans_lt hs)
    · unfold Watch.Take
      rw [map_zero]
      exact hu.none (hr.trans_le (ht hb))
    exact cut k (Finset.mem_Ico.mpr (by omega)) w hw
   intro k
   change w.Box _ _ _ _ (_- _)
   unfold Watch.Box
   rw [map_sub]
   exact (hz k).diff (hz (k+1))
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
abbrev Trio (α:Type*):=Fin 3→ α
def tray {α:Type*} (a b c:α):Trio α:= ![a,b,c]
section
variable {α:Type*}
@[simp] lemma tray0 (a b c:α):tray a b c 0= a:=rfl
@[simp] lemma tray1 (a b c:α):tray a b c 1= b:=rfl
@[simp] lemma tray2 (a b c:α):tray a b c 2= c:=rfl
lemma tray_eta (x:Trio α):tray (x 0) (x 1) (x 2)= x:=by
 funext i; fin_cases i<;> rfl
lemma in_tray {a b c:α} {P:α→ Prop} (ha:P a) (hb:P b) (hc:P c):
   ∀ j,P (tray a b c j):=by
 intro j; fin_cases j
 · exact ha
 · exact hb
 · exact hc
lemma three {P:Fin 3→ Prop} (a:P 0) (b:P 1) (c:P 2): ∀ i,P i:=by
 intro i; fin_cases i
 · exact a
 · exact b
 · exact c
def Trio.total [Add α] (x:Trio α):=x 0+ (x 1+ x 2)
def Trio.shift (j:Fin 3) (x:Trio α):Trio α:=fun i=> x (j+i)
@[simp] lemma Trio.total_shift [AddCommMonoid α] (j) (x:Trio α):
   (x.shift j).total= x.total:=by
 unfold total shift
 simp only [← add_assoc]
 refine three (P:=fun j=> x (j+0)+x (j+1)+x (j+2)= _) rfl ?_ ?_ j
 · exact (add_rotate _ _ _).symm
 · exact add_rotate _ _ _
end
def Trio.avg (t x:Trio ℝ):=t 0* x 0+ (t 1* x 1+ t 2* x 2)
structure Interior (t:Trio ℝ):Prop where
 nonneg i:0≤ t i
 upper i:t i≤ 0.95
 total:t.total= 1
variable {K:Type} [Field K]
namespace Stage
def corner:Knife:=⟨0.9,0.01,by norm_num,by norm_num,by norm_num⟩
variable {R:Stage K} (n:ℕ) (p:R.Point)
def tri (X:Trio R.A):=
 p.e (X 0* (X 1* X 2))-
  (corner.select n p (X 0) (X 1* X 2)+
   (corner.select n p (X 1) (X 2* X 0)+
    corner.select n p (X 2) (X 0* X 1)))
namespace tri
lemma sign {x:R.A} (hx:R.Pos x) (sq:x*x= 1):
  tri n p (fun _=> x)= (-2:K)• p.e x:=by
 rw [tri,sq,mul_one,corner.unit _ _ hx,neg_smul,two_smul K]; abel
lemma tray_eq (X:Trio R.A):tri n p (tray (X 0) (X 1) (X 2))= tri n p X:=rfl
lemma cycle (x y z):tri n p (tray y z x)= tri n p (tray x y z):=by
 simp only [tri,tray0,tray1,tray2,mul_comm,mul_left_comm,
  (add_comm),add_left_comm]
lemma shift (X): ∀ j,tri n p (Trio.shift j X)= tri n p X:=
 three rfl (cycle n p (X 0) (X 1) (X 2)) (cycle n p (X 2) (X 0) (X 1)).symm
lemma lin1 (y z):R.Lin (fun x=> tri n p (tray x y z)):=by
 have f:=corner.form n p
 exact ((Lin.slice p.i).comp (Lin.right (y*z))).minus
  ((f.lin1 (y*z)).plus (((f.lin2 y).comp (Lin.left z)).plus
   ((f.lin2 z).comp (Lin.right y))))
lemma lin2 (x z):R.Lin (fun y=> tri n p (tray x y z)):=by
 simp_rw [← cycle n p x]
 exact lin1 n p z x
lemma lin3 (x y):R.Lin (fun z=> tri n p (tray x y z)):=by
 simp_rw [fun z=> cycle n p z x y]
 exact lin1 n p x y
variable {X Y:Trio R.A}
lemma diff (X Y:Trio R.A):
  tri n p X- tri n p Y=
   tri n p (tray (X 0- Y 0) (X 1) (X 2))+
   tri n p (tray (Y 0) (X 1- Y 1) (X 2))+
   tri n p (tray (Y 0) (Y 1) (X 2- Y 2)):=by
 have a:=(lin1 n p (X 1) (X 2)).sub (X 0) (Y 0)
 have b:=(lin2 n p (Y 0) (X 2)).sub (X 1) (Y 1)
 have c:=(lin3 n p (Y 0) (Y 1)).sub (X 2) (Y 2)
 rw [a,b,c,tray_eq,tray_eq,sub_add_sub_cancel,sub_add_sub_cancel]
lemma rate (X):R.Rate p.r (tri n p X):=by
 have add: ∀ {x y},R.Rate p.r x→ R.Rate p.r y→ R.Rate p.r (x+y):=
  fun a b=> ⟨a.ge.add b.ge,a.le.add b.le⟩
 have sub: ∀ {x y},R.Rate p.r x→ R.Rate p.r y→ R.Rate p.r (x-y):=
  fun a b=> ⟨a.ge.sub b.ge,a.le.sub b.le⟩
 exact sub (p.loc _) (add (corner.rate ..) (add (corner.rate ..) (corner.rate ..)))
lemma grade {M:Type*} [AddCommMonoid M] {B:M→ R.Port}
  (st: ∀ a,(B a).Hardy) (mul: ∀ {a b},(B a).Product (B b) (B (a+b)))
  {d:Trio M} (hx: ∀ i,B (d i) (X i)):
  B d.total (tri n p X):=by
 have s i j k (e:d i+ (d j+ d k)= d.total):
    B d.total (corner.select n p (X i) (X j* X k)):=by
  rw [← e]
  exact (corner.form n p).pass (st _) (st _) (st _) mul (hx i) (mul (hx j) (hx k))
 exact ((mul (hx 0) (mul (hx 1) (hx 2))).slice p.i).sub
  ((s 0 1 2 rfl).add
    ((s 1 2 0 (d.total_shift 1)).add (s 2 0 1 (d.total_shift 2))))
variable {d:Trio ℝ} {l:Line}
lemma ge (hx: ∀ i,R.Ge (d i) (X i)):R.Ge d.total (tri n p X):=
 grade n p (B:=R.Ge) (fun _=> ge_all.hardy) (fun {_ _}=> ge_prod) hx
lemma graded (hx: ∀ i,R.Rate (d i) (X i)):R.Rate d.total (tri n p X):=
 ⟨ge n p (fun i=> (hx i).ge),
  grade n p (B:=R.Le) (fun _=> le_all.hardy) (fun {_ _}=> le_prod) (fun i=> (hx i).le)⟩
lemma mark (hl:l.axis≠ spindle) (hx: ∀ i,R.Mark l (d i) (X i)):
  R.Mark l d.total (tri n p X):=
 grade n p (B:=R.Mark l) (fun _=> mark_hardy hl) (fun {_ _}=> mark_prod) hx
lemma track {T:R.Track} {k:Trio ℕ} (hx: ∀ i,T.port (k i) (d i) (X i)):
  T.port k.total d.total (tri n p X):=
 grade n p (B:=fun e:ℕ× ℝ=> T.port e.1 e.2)
  (fun _=> (T.all _ _).hardy) (fun {_ _}=> T.prod _ _ _ _)
  (d:=fun i=> (k i,d i)) hx
lemma ink1 {h:R.Hue} {x} (hx:h.ink x) (y z):
  h.ink (tri n p (tray x y z)):=by
 have f:=corner.form n p
 have t:=h.all.hardy
 have u:=Port.top_all (R:=R) |>.hardy
 have m:=h.ideal.product_top
 exact ((h.ideal hx (y*z)).slice p.i).sub
  ((f.pass t u t m hx trivial).add
   ((f.pass u t t m.symm (x:=y) trivial (m.symm (x:=z) trivial hx)).add
    (f.pass u t t m.symm (x:=z) trivial (h.ideal hx y))))
lemma ink {h:R.Hue} (e: ∀ i,h.ink (X i- Y i)):
  h.ink (tri n p X- tri n p Y):=by
 rw [diff, ← cycle n p (Y 0) (X 1- Y 1),cycle n p (X 2- Y 2)]
 exact ((ink1 n p (e 0) ..).add (ink1 n p (e 1) ..)).add (ink1 n p (e 2) ..)
lemma exclude (hx: ∀ i,R.Rate (d i) (X i)) (h: ∀ i,0≤ d i) (e:d.total= p.r)
  (t:0.95* p.r< d 0):
  tri n p X= 0:=by
 rw [tri,corner.raw n p (hx 0),corner.zero n p (hx 1),corner.zero n p (hx 2),
   (add_zero),add_zero,sub_self]
 all_goals
  simp only [Knife.lo,Knife.hi,corner]
  unfold Trio.total at e
  linarith only [p.pos,h 1,h 2,e,t]
end tri
def diced (i:Trio R.I) (X:Trio R.A):Trio R.A:=
 fun j=> R.slice (i j) (X j)
namespace tri
variable {X:Trio R.A} {i:Trio R.I}
lemma locate0 (hx: ∀ j,R.Pos (X j))
   (hne:tri n p (diced i X)≠ 0):
   ∃ a,0≤ a∧ R.At (i 0) a:=by
 let Y:=diced i X
 refine input (hx 0) ?_ (rate n p Y) hne ?_
 · intro e
   change Y 0= 0 at e
   exact hne (by rw [← tray_eq n p Y,e]; exact (lin1 n p _ _).zero)
 intro c hc
 have z (j):R.Pos (Y j):=(hx j).slice _
 simpa only [Trio.total,tray0,tray1,tray2,add_zero] using
   ge n p (X:=Y) (d:=tray c 0 0) (three hc (z 1) (z 2))
lemma locate (hx: ∀ j,R.Pos (X j)) (hne:tri n p (diced i X)≠ 0) (j):
  ∃ a,0≤ a∧ R.At (i j) a:=by
 have e:=locate0 (X:=X.shift j) (i:=i.shift j) n p (fun _=> hx _)
  (by change tri n p ((diced i X).shift j)≠ 0; rwa [shift])
 simpa [Trio.shift] using e
lemma shape (hx: ∀ j,R.Pos (X j)) (hne:tri n p (diced i X)≠ 0):
   ∃ t,Interior t∧ ∀ j,R.At (i j) (t j* p.r):=by
 choose d hd hi using locate n p hx hne
 let Y:=diced i X
 have hy j:R.Rate (d j) (Y j):=hi j _
 have e:=(graded n p hy).unique (rate n p _) hne
 refine ⟨fun j=> d j/ p.r,⟨?_,?_,?_⟩,fun j=> ?_⟩
 · exact fun j=> div_nonneg (hd j) p.pos.le
 · intro j
   rw [div_le_iff₀ p.pos]
   by_contra! h
   apply hne
   rw [← shift n p Y j]
   exact exclude (d:=Trio.shift j d) n p (fun _=> hy _) (fun _=> hd _)
    (by rwa [Trio.total_shift]) (by simpa [Trio.shift])
 · unfold Trio.total
   dsimp only
   rw [← add_div,← add_div]
   exact (div_eq_one_iff_eq p.pos.ne').mpr e
 · rw [div_mul_cancel₀ _ p.pos.ne']; exact hi _
end tri
def Triple (R:Stage K) (d:Trio R.I→ R.A) (x:R.A):=
 ∃ g, ∃ h:R.I→ _,R.Tot g x∧ (∀ i,R.Tot (h i) (g i))∧
  ∀ i j,R.Tot (fun k=> d (tray i j k)) (h i j)
lemma tri.triple (X:Trio R.A):
   R.Triple (fun i=> tri n p (diced i X)) (tri n p X):=
 ⟨_,(fun i j=> tri n p (tray (R.slice i (X 0)) (R.slice j (X 1)) (X 2))),
   (lin1 n p (X 1) (X 2)).tot (R.slices (X 0)),
   fun _=> (lin2 n p _ _).tot (R.slices (X 1)),
   fun i j=> (lin3 n p (R.slice i (X 0)) (R.slice j (X 1))).tot (R.slices (X 2))⟩
namespace Triple
variable {d d' :Trio R.I→ R.A} {x y:R.A}
lemma port (hx:R.Triple d x) {P:R.Port} (h: ∀ i,P (d i)):P x:=by
 obtain ⟨_,_,a,b,c⟩:=hx
 exact a.port fun i=> (b i).port fun j=> (c i j).port fun _=> h _
lemma map (hx:R.Triple d x) {f} (hf:R.Regular f):
  R.Triple (fun i=> f (d i)) (f x):=by
 obtain ⟨_,g,a,b,c⟩:=hx
 exact ⟨_,(fun i j=> f (g i j)),hf a,fun i=> hf (b i),fun i j=> hf (c i j)⟩
lemma sub (hx:R.Triple d x) (hy:R.Triple d' y):
  R.Triple (fun i=> d i- d' i) (x-y):=by
 obtain ⟨_,g,a,b,c⟩:=hx
 obtain ⟨_,g',u,v,w⟩:=hy
 exact ⟨_,g-g',a.sub u,fun i=> (b i).sub (v i),fun i j=> (c i j).sub (w i j)⟩
end Triple
end Stage
namespace Watch
variable {Ω:Type} (w:Watch K Ω) (n:ℕ) (p:w.R.Point)
abbrev triple (X:Trio (Ω→ K)):Trio w.R.A:=fun j=> w.e (X j)
abbrev tri (X:Trio (Ω→ K)):=Stage.tri n p (w.triple X)
lemma tri_shift (X:Trio (Ω→ K)) (j):w.tri n p (X.shift j)= w.tri n p X:=
 Stage.tri.shift n p (w.triple X) j
lemma tri_eta (X:Trio (Ω→ K)):w.tri n p (tray (X 0) (X 1) (X 2))= w.tri n p X:=rfl
lemma tri_tray (x y z):
 w.tri n p (tray x y z)= Stage.tri n p (tray (w.e x) (w.e y) (w.e z)):=rfl
variable {I:Type*} [Fintype I]
lemma tri_sum1 {x:I→ Ω→ K} {a} (e: ∑ i,x i= a) (y z):
  ∑ i,w.tri n p (tray (x i) y z)= w.tri n p (tray a y z):=by
 simp only [tri_tray, ← e,map_sum]
 exact ((Stage.tri.lin1 n p (w.e y) (w.e z)).sum _ (fun i=> w.e (x i))).symm
lemma tri_sum2 {y:I→ Ω→ K} {a} (e: ∑ i,y i= a) (x z):
  ∑ i,w.tri n p (tray x (y i) z)= w.tri n p (tray x a z):=by
 simp only [tri_tray, ← e,map_sum]
 exact ((Stage.tri.lin2 n p (w.e x) (w.e z)).sum _ (fun i=> w.e (y i))).symm
lemma tri_sum3 {z:I→ Ω→ K} {a} (e: ∑ i,z i= a) (x y):
  ∑ i,w.tri n p (tray x y (z i))= w.tri n p (tray x y a):=by
 simp only [tri_tray, ← e,map_sum]
 exact ((Stage.tri.lin3 n p (w.e x) (w.e y)).sum _ (fun i=> w.e (z i))).symm
lemma tri_sum {J:Type*} [Fintype J] {X:Trio (Ω→ K)}
  {x y:I→ Ω→ K} {z:I→ I→ J→ Ω→ K}
  (ex: ∑ i,x i= X 0) (ey: ∑ i,y i= X 1) (ez: ∀ i j, ∑ k,z i j k= X 2):
  ∑ a:I× I× J,w.tri n p (tray (x a.1) (y a.2.1) (z a.1 a.2.1 a.2.2))=
    w.tri n p X:=by
 simp only [Fintype.sum_prod_type,w.tri_sum3 n p (ez _ _),
  w.tri_sum2 n p ey,w.tri_sum1 n p ex,tri_eta]
end Watch
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real NumberField Encoder
variable {K:Type} [Field K] {Ω:Type}
structure Width (z:Zoom K) (w:ℝ) (x:Ω→ K):Prop where
 finite:(Set.range x).Finite
 integral i:z.integral (x i)
 norm i σ:z.active σ→ ‖σ (x i)‖ ≤ exp w
namespace Encoder.Zoom
def ring (z:Zoom K):Subring K:=
 match z with
 | .wide=> (integralClosure ℤ K).toSubring
 | .focus _=> Half.ring K
lemma mem_ring {z:Zoom K} {x:K}:x∈ z.ring↔ z.integral x:=by
 cases z with
 | wide=>
  exact ⟨fun h=> ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
 | focus=> exact Iff.rfl
end Encoder.Zoom
namespace Width
variable {z:Zoom K} {x y:Ω→ K} {a b c:ℝ}
def ring (z:Zoom K) (Ω:Type):Subring (Ω→ K):={
 carrier:={x | (Set.range x).Finite∧ ∀ i,x i∈ z.ring}
 zero_mem' :=⟨Set.finite_range_const,fun _=> z.ring.zero_mem⟩
 one_mem' :=⟨Set.finite_range_const,fun _=> z.ring.one_mem⟩
,add_mem' {x y} hx hy:=
  ⟨(hx.1.add hy.1).subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,_,⟨i,rfl⟩,rfl⟩),
    fun i=> z.ring.add_mem (hx.2 i) (hy.2 i)⟩
 mul_mem' {x y} hx hy:=
  ⟨(hx.1.mul hy.1).subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,_,⟨i,rfl⟩,rfl⟩),
    fun i=> z.ring.mul_mem (hx.2 i) (hy.2 i)⟩
 neg_mem' {x} hx:=
  ⟨(hx.1.image Neg.neg).subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩),
    fun i=> z.ring.neg_mem (hx.2 i)⟩ }
lemma mem (h:Width z a x):x∈ ring z Ω:=
 ⟨h.finite,fun i=> Zoom.mem_ring.mpr (h.integral i)⟩
lemma build (h:x∈ ring z Ω)
   (e: ∀ i σ,z.active σ→ ‖σ (x i)‖ ≤ exp a):Width z a x:=
 ⟨h.1,fun i=> Zoom.mem_ring.mp (h.2 i),e⟩
lemma mono (h:Width z a x) (e:a≤ b):Width z b x:=
 build h.mem (fun i σ hσ=> (h.norm i σ hσ).trans (exp_le_exp.mpr e))
lemma zero:Width z a (0:Ω→ K):=
 build (ring _ _).zero_mem (fun i _ _=> by simpa using (exp_pos a).le)
lemma one:Width z 0 (1:Ω→ K):=
 build (ring _ _).one_mem (by simp)
lemma neg (h:Width z a x):Width z a (-x):=
 build ((ring ..).neg_mem h.mem) (fun i σ hσ=> by simpa using h.norm i σ hσ)
lemma mul (h:Width z a x) (g:Width z b y):Width z (a+b) (x*y):=by
 refine build ((ring ..).mul_mem h.mem g.mem) ?_
 intro i σ hσ
 rw [Pi.mul_apply,map_mul,norm_mul,exp_add]
 exact mul_le_mul (h.norm i σ hσ) (g.norm i σ hσ) (norm_nonneg _) (exp_pos _).le
lemma plus (h:Width z a x) (g:Width z b y) (e:exp a+ exp b≤ exp c):
  Width z c (x+y):=by
 refine build ((ring ..).add_mem h.mem g.mem) ?_
 intro i σ hσ
 rw [Pi.add_apply,map_add]
 exact (norm_add_le ..).trans ((add_le_add (h.norm i σ hσ) (g.norm i σ hσ)).trans e)
lemma add (h:Width z a x) (g:Width z a y):Width z (a+1) (x+y):=
 h.plus g (by
  rw [← mul_two,exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1]) (exp_pos _).le)
lemma sub (h:Width z a x) (g:Width z a y):Width z (a+1) (x-y):=by
 rw [sub_eq_add_neg]; exact h.add g.neg
lemma const_mem {c:K} (h:z.integral c):(fun _=> c)∈ ring z Ω:=
 ⟨Set.finite_range_const,fun _=> Zoom.mem_ring.mpr h⟩
lemma const {c:K} (h:z.Bound a c):Width z a (fun _:Ω=> c):=
 ⟨Set.finite_range_const,fun _=> h.integral,fun _=> h.norm⟩
lemma smul (h:Width z a x) {c:K} (hc:z.Bound b c):Width z (b+a) (c• x):=
 (const hc).mul h
lemma smul_mem (h:Width z a x) {c:K} (hc:z.integral c):
  c• x∈ ring z Ω:=
 (ring ..).mul_mem (const_mem hc) h.mem
lemma total {I:Type} {x:I→ Ω→ K} {s:Finset I}
  (h: ∀ i∈ s,x i∈ ring z Ω)
  (g: ∀ t σ,z.active σ→ ∑ i∈ s, ‖σ (x i t)‖ ≤ exp a):
  Width z a (∑ i∈ s,x i):=by
 refine build ((ring z Ω).sum_mem h) ?_
 intro t σ hσ
 rw [Finset.sum_apply,map_sum]
 exact (norm_sum_le ..).trans (g t σ hσ)
lemma sum {I:Type} {x:I→ Ω→ K} {s:Finset I}
  (h: ∀ i∈ s,Width z a (x i)) (e:s.card≤ exp (b-a)):
  Width z b (∑ i∈ s,x i):=by
 refine total (fun i hi=> (h i hi).mem) ?_
 intro t σ hσ
 refine (Finset.sum_le_sum (fun i hi=> (h i hi).norm t σ hσ)).trans ?_
 rw [Finset.sum_const,nsmul_eq_mul]
 exact (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans_eq
  (by rw [← exp_add,sub_add_cancel])
lemma pull (h:Width z a x) {Ω' :Type} (f:Ω'→ Ω):
   Width z a (x∘ f):=
 ⟨h.finite.subset (Set.range_comp_subset_range ..),fun _=> h.integral _,fun _=> h.norm _⟩
lemma bound (h:Width z a x) (i):z.Bound a (x i):=⟨h.integral i,h.norm i⟩
end Width
lemma Integer.finite {a:ℝ} {x:Ω→ K} (hx:Integer a x):
  (Set.range x).Finite:=by
 refine ((Set.finite_Icc (-⌊exp a⌋) ⌊exp a⌋).image (Int.cast (R:=K))).subset ?_
 rintro _ ⟨t,rfl⟩
 obtain ⟨k,h,e⟩:=hx t
 refine ⟨k,⟨?_,Int.le_floor.mpr ((le_abs_self _).trans e)⟩,h.symm⟩
 rw [neg_le]
 apply Int.le_floor.mpr
 rw [Int.cast_neg]
 exact (neg_le_abs _).trans e
lemma Integer.width {a:ℝ} {x:Ω→ K} (hx:Integer a x) (z:Zoom K):Width z a x where
 finite:=hx.finite
 integral t:=by
  obtain ⟨k,e,_⟩:=hx t
  rw [e]
  exact Zoom.mem_ring.mp (intCast_mem _ _)
 norm t σ _:=by
  obtain ⟨k,e,g⟩:=hx t
  simpa [e] using g
namespace Encoder.Digits
variable {z:Zoom K} {a D H:ℝ} {s:Finset K} (d:Digits z H D a s)
def chunk (x:Ω→ K) (i:d.I) (t:Ω):K:=
 d.bit i (x t)
lemma small (x:Ω→ K) (i):Integer 0 (d.chunk x i):=by
 intro t
 refine ⟨_,rfl,?_⟩
 rcases d.bits i (x t) with h|h<;> simp [h]
lemma combine {x:d.I→ Ω→ K} (b:ℝ)
  (h: ∀ i,Width z (b+ H*d.cost i) (x i)):
  Width z (D+a+b) (∑ i,d.coeff i• x i):=by
 refine Width.total (fun i _=> (h i).smul_mem (d.integral i)) ?_
 intro t σ hσ
 rw [exp_add]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (d.weighted σ hσ) (exp_pos _).le)
 rw [Finset.sum_mul]
 apply Finset.sum_le_sum
 intro i _
 rw [Pi.smul_apply,smul_eq_mul,map_mul,norm_mul,mul_assoc,← exp_add,add_comm _ b]
 exact mul_le_mul_of_nonneg_left ((h i).norm t σ hσ) (norm_nonneg _)
end Encoder.Digits
lemma Width.digits {z:Zoom K} {a H D:ℝ} {x:Ω→ K} (hx:Width z a x)
  (hd:Digitizes z H D):
  ∃ s, ∃ d:Digits z H D a s, ∑ i,d.coeff i• d.chunk x i= x:=by
 let s:=hx.finite.toFinset
 obtain ⟨d⟩:=hd a s
 refine ⟨_,d, ?_⟩
 funext t
 rw [Finset.sum_apply]
 exact d.repr (x t) (hx.finite.mem_toFinset.mpr ⟨t,rfl⟩) (hx.bound t)
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Stage
variable {K:Type} [Field K]
namespace Stage
variable {R:Stage K} {x y:R.A} {l:Line} {a b c H:ℝ}
structure Bounded (R:Stage K) (l:Line) (H:ℝ) (x:R.A):Prop where
 lo:R.Slope l (-H) x
 hi:R.Slope (-l) (-H) x
structure Near (R:Stage K) (l:Line) (ε a:ℝ) (x:R.A):Prop where
 lo:R.Slope l (a-ε) x
 hi:R.Slope (-l) (-(a+ε)) x
variable {ε δ:ℝ}
lemma Near.mono (h:R.Near l ε a x) (e:ε≤ δ):R.Near l δ a x:=
 ⟨h.lo.lower (by linarith only [e]),h.hi.lower (by linarith only [e])⟩
lemma Near.keep (h:R.Near l ε a x) (e:ε< δ):
  R.Matches (R.box l (a-δ) (a+δ)) x x:=by
 intro p
 rw [box_def,h.lo.high_eq (by linarith only [e]),h.hi.high_zero (by linarith only [e]),sub_zero]
lemma Near.flip (h:R.Near l ε a x):R.Near (-l) ε (-a) x:=
 ⟨h.hi.lower (by linarith),by rw [neg_neg]; exact h.lo.lower (by linarith)⟩
lemma Near.clip (h:R.Near l ε a x) (hs:R.Slope l b x) (he:0≤ ε):
   R.Near l ε (max a b) x:=by
 rcases le_total b a with e|e
 · rwa [max_eq_left e]
 rw [max_eq_right e]
 exact ⟨hs.lower (sub_le_self _ he),h.hi.lower (by linarith only [e])⟩
lemma Matches.keep (h:R.Matches (R.box l a b) x y) {m} (e:m.Compatible l)
  (hx:R.Slope m c x):R.Slope m c y:=by
 intro p; rw [h p]; exact (hx p).box (mark_safe e) _ _
end Stage
structure Mesh where
 step:ℝ
 rad:ℝ
 pos:0< step
 room:step≤ rad
namespace Mesh
variable (m:Mesh)
def n:ℤ:= ⌈m.rad/ m.step⌉ + 1
def tick (i:ℤ):=i* m.step
lemma tick_mono:Monotone m.tick:=by
 intro _ _ e
 exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr e) m.pos.le
lemma tick_add (i:ℤ):m.tick (i+1)= m.tick i+ m.step:=by
 simp [tick,add_mul]
lemma edges:
  m.tick (-m.n)< -m.rad∧ m.rad< m.tick m.n∧ m.tick m.n≤ 3*m.rad:=by
 have l:=(div_le_iff₀ m.pos).mp (Int.le_ceil (m.rad/ m.step))
 have h:=mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (m.rad/ m.step)) m.pos
 rw [add_mul,div_mul_cancel₀ _ m.pos.ne',one_mul] at h
 simp only [tick,n,Int.cast_neg,Int.cast_add,Int.cast_one,neg_mul,add_mul,one_mul]
 exact ⟨by linarith only [l,m.pos],by linarith only [l,m.pos],
  by linarith only [h,m.room]⟩
lemma length: -m.n< m.n:=by
 have q:0≤ ⌈m.rad/ m.step⌉ :=
  Int.ceil_nonneg (div_nonneg (m.pos.le.trans m.room) m.pos.le)
 unfold n
 omega
abbrev I:= ↥(Finset.Ico (-m.n) m.n)
lemma size:(Fintype.card m.I:ℝ)= m.n- (-m.n:ℤ):=by
 rw [Fintype.card_coe,Int.card_Ico]
 rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr m.length.le),Int.cast_sub]
lemma short:Fintype.card m.I≤ 6* (m.rad/ m.step):=by
 rw [m.size]
 simp only [n,Int.cast_neg,Int.cast_add,Int.cast_one]
 linarith only [Int.ceil_lt_add_one (m.rad/ m.step),(one_le_div m.pos).mpr m.room]
def label (i:m.I):=m.tick i
def right (i:m.I):=m.label i+ m.step
lemma bound (i:m.I): |m.label i| ≤ 3*m.rad:=by
 have h:=Finset.mem_Ico.mp i.property
 have l:=m.tick_mono h.1
 rw [tick,Int.cast_neg,neg_mul] at l
 exact abs_le.mpr ⟨(neg_le_neg m.edges.2.2).trans l,
  (m.tick_mono h.2.le).trans m.edges.2.2⟩
lemma order (i:m.I):m.label i≤ m.right i:=le_add_of_nonneg_right m.pos.le
lemma near {R:Stage K} {x y:R.A} {l:Line} {i:m.I}
   (h:R.Matches (R.box l (m.label i) (m.right i)) x y):
   R.Near l m.step (m.label i) y:=
 ⟨(h.low (m.order i)).lower (sub_le_self _ m.pos.le),h.upper (m.order i)⟩
end Mesh
namespace Game
variable (G:Game K) [G.Live] {g:ℝ} {x:G.Signal}
lemma mesh (m:Mesh) (hg:1≤ g) (cnt:Fintype.card m.I≤ exp g)
  (hx:Integer g x) (l:Line):
  G.Get g (fun U=> ∃ f:m.I→ G.Signal,(∑ i,f i)= x∧
   (∀ i,Integer (65*g) (f i))∧
   ∀ w∈ U,w.R.Bounded l m.rad (w.e x)→
    ∀ i,w.Box l (m.label i) (m.right i) x (f i)):=by
 rw [m.size] at cnt
 refine (G.bin hg hx l _ m.tick_mono _ _ m.length cnt).map ?_
 rintro U ⟨f,e,_,sm,h⟩
 refine ⟨fun i=> f i,(Finset.sum_attach _ f).trans e,fun i=> sm i, ?_⟩
 intro w hw hb i
 simpa only [m.tick_add,Mesh.right,Mesh.label] using
  h w hw _ (-m.rad) m.edges.1 (by rw [neg_neg]; exact m.edges.2.1) hb.lo hb.hi i
end Game
namespace Mesh
lemma cover (m:Mesh) {R:Stage K} {r:ℝ} (hr:0< r)
  {x:R.A} (hx:R.Rate r x) {l:Line}
  (lo:R.Mark l (-m.rad*r) x) (hi:R.Mark (-l) (-m.rad*r) x):
  ∑ i,R.box l (m.label i) (m.right i) x= x:=by
 simp only [box_def,right,label, ← tick_add]
 refine (Finset.sum_attach _ (fun i=> R.high l (m.tick i) x- R.high l (m.tick (i+1)) x)).trans ?_
 rw [Game.telescope (fun i=> R.high l (m.tick i) x) m.length.le,
    hx.high_eq lo (mul_lt_mul_of_pos_right m.edges.1 hr),
    hx.high_zero hi (by rw [neg_mul,neg_neg]; exact mul_lt_mul_of_pos_right m.edges.2.1 hr),sub_zero]
end Mesh
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Knife
open Real
variable {K:Type} [Field K] {G:Game K} [G.Live]
 {d:Knife} {x y:G.Signal} {p:ℝ}
private def n (p:ℝ):= ⌈exp (4*p)⌉₊
private lemma count (hp:32≤ p):2*(n p:ℝ)≤ exp (5*p):=by
 have h:4*exp (4*p)≤ exp (5*p):=by
  rw [show 5*p= p+4*p by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [hp,add_one_le_exp p]) (exp_pos _).le
 unfold n
 linarith only [h,Nat.ceil_lt_add_one (exp_pos (4*p)).le,hp,add_one_le_exp (4*p)]
private lemma card (hp:32≤ p):(board (n p)).card≤ exp (5*p):=by
 rw [board,Int.card_Ico]
 rw [← Int.cast_natCast,Int.toNat_of_nonneg (show 0≤ (n p:ℤ)- -(n p:ℤ) by omega)]
 push_cast
 linarith only [count hp]
private lemma reach (hp:32≤ p) (hd:exp (-p)≤ d.eta):
  d.g (-(n p:ℤ))< exp (-32*(2*p))∧ exp (32*(100*p))< d.g (n p):=by
 have h:32*(100*p)< (n p)*(d.eta/8):=by
  have e:(25600:ℝ)≤ exp p:=calc
   _≤ (2:ℝ)^16:=by norm_num
   _≤ (exp 1)^16:=pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 1]) _
   _= exp (16* 1):=by rw [← exp_nat_mul]; norm_num
   _≤ exp p:=exp_le_exp.mpr (by linarith only [hp])
  have b:=mul_le_mul (Nat.le_ceil (exp (4*p))) hd (exp_pos _).le (by positivity)
  rw [← exp_add,show 4*p+ -p= p+ 2*p by ring,exp_add] at b
  have h' :=mul_le_mul e (add_one_le_exp (2*p)) (by linarith only [hp]) (exp_pos _).le
  unfold n
  linarith only [b,h',hp]
 constructor<;> apply exp_lt_exp.mpr<;> push_cast<;> linarith only [h,hp]
private lemma makeRange (hp:32≤ p) (hd:exp (-p)≤ d.eta)
   (hx:Integer (32*(2*p)) x) (l:Line):
   G.Get (90*p) (fun U=>
     ∃ f:ℤ→ G.Signal,(∀ k,Integer (65*(100*p)) (f k))∧
      ∀ w∈ U,w.Slope l (exp (-32*(2*p))) x→
       d.Range (n p) l (w.e x) (fun k=> w.e (f k))):=by
 have hn:0< n p:=by unfold n; positivity
 have hg:1≤ 100*p:=by linarith only [hp]
 have hx' :Integer (100*p) x:=hx.mono (by linarith only [hp])
 refine ((G.bin hg hx' l d.g d.g_mono.monotone (-(n p:ℤ)) (n p) (by omega)
   (by push_cast; linarith only [count hp,exp_le_exp.mpr (show 5*p≤ 100*p by linarith only [hp])])).both (Game.Live.compact (G:=G) hg hx' (-l))
     (by linarith only [hp]) (by linarith only [hp])).map ?_
 rintro U ⟨⟨f,sum,off,size,box⟩,up⟩
 refine ⟨f,size,fun w hw low=>
   ⟨fun _=> w.pos _,fun _=> w.root _,?_,?_,?_⟩⟩
 · exact box w hw _ _ (reach hp hd).1 (by rw [neg_neg]; exact (reach hp hd).2)
     low (up w hw)
 · exact fun k hk=> by rw [off k hk,map_zero]
 · rw [← map_sum]; exact congrArg _ sum
private lemma calls (hp:32≤ p)
  (u v:Bool) {f g:ℤ→ G.Signal}
  (hf: ∀ k,Integer (65*(100*p)) (f k))
  (hg: ∀ k,Integer (65*(100*p)) (g k))
  (d:Knife):
  G.Get (1000*p) (fun U=>
   ∀ k∈ board (n p), ∀ j∈ board (n p),
    ∃ z,Integer (32*(20000*p)) z∧
     ∀ w∈ U,w.Take (line u v) (d.threshold k j) (f k* g j) z):=
 Game.Get.batchOn (fun k _=> Game.Get.batchOn (fun j _=>
  G.take_int (show 1≤ 20000*p by linarith only [hp]) (((hf k).mul (hg j)).mono (by linarith only [hp])) _ _)
  (2000*p) ((card hp).trans (exp_le_exp.mpr (by linarith only [hp]))))
  _ ((card hp).trans (exp_le_exp.mpr (by linarith only [hp])))
theorem small (hp:32≤ p) (hd:exp (-p)≤ d.eta)
   (hx:Integer p x) (hy:Integer p y):
   G.Get p (fun U=>
     ∃ z:G.Signal,Integer (1000000*p) z∧
      ∀ w∈ U,d.Cuts (w.e x) (w.e y) (w.e z)):=by
 have h2:1≤ 2*p:=by linarith only [hp]
 refine (G.scatter h2 (hx.mono (by linarith only [hp])) (Line.base spindle)).bind (by linarith only [hp]) ?_
 rintro Ux ⟨X,sx,wx,cx⟩
 refine (Game.Get.pair (fun u=>
   G.scatter h2 (hy.mono (by linarith only [hp])) (north u).other)).bind (by linarith only [hp]) ?_
 intro Uy h
 choose Y sy wy cy using h
 refine (Game.Get.pair (fun u=> Game.Get.pair (fun v=>
   makeRange hp hd (wx u) (line u v)))).bind (by linarith only [hp]) ?_
 intro Uf h
 choose f wf cf using h
 refine (Game.Get.pair (fun u=> Game.Get.pair (fun v=>
   makeRange hp hd (wy u v) (-line u v)))).bind (by linarith only [hp]) ?_
 intro Ug h
 choose g wg cg using h
 refine (Game.Get.pair (fun u=> Game.Get.pair (fun v=>
   calls hp u v (wf u v) (wg u v) d))).use (by linarith only [hp]) ?_
 intro U h ug uf uy ux
 choose! z wz cz using h
 refine ⟨∑ u, ∑ v, ∑ k∈ board (n p), ∑ j∈ board (n p),z u v k j, ?_,?_⟩
 · exact (Integer.sum_bool (fun u=> Integer.sum_bool (fun v=>
     Integer.sum (fun k hk=>
      Integer.sum (fun j hj=> wz u v k hk j hj) (700000*p) ((card hp).trans (exp_le_exp.mpr (by linarith only [hp]))))
      (800000*p) ((card hp).trans (exp_le_exp.mpr (by linarith only [hp])))))).mono (by linarith only [hp])
 intro w hw
 let w' :d.Prep (n p) (w.e x) (w.e y):=
   { X:=fun u=> w.e (X u)
     Y:=fun u v=> w.e (Y u v)
     F:=fun u v k=> w.e (f u v k)
     G:=fun u v k=> w.e (g u v k)
     xs:=⟨fun u=> (cx w (ux hw) u).1,by rw [← map_sum,sx]⟩
     ys:=fun u=> ⟨fun v=> (cy u w (uy hw) v).1,by rw [← map_sum,sy]⟩
     xb:=fun u v=> cf u v w (uf hw)
      ((cx w (ux hw) u).2.fork ((north u).fork_meet v))
     yb:=fun u v=> cg u v w (ug hw)
      ((cy u w (uy hw) v).2.fork ((north u).fork_away v)) }
 simp only [map_sum]
 refine w'.cuts (w.pos x) (w.pos y) (fun u v k j=> w.e (z u v k j)) ?_
 intro u v k hk j hj
 have:=cz u v k hk j hj w hw
 unfold Watch.Take at this
 rw [map_mul] at this
 exact this
end Knife
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Encoder Real NumberField
variable {K:Type} [Field K]
structure Fuel (z:Zoom K) (C:ℝ):Prop where
 big:1≤ C
 digits: ∃ D:ℝ,1≤ D∧ 1000000+ D≤ C∧ Digitizes z 1000000 D
lemma fuel_supply (h:DigitSupply):
  ∃ C:ℝ,1≤ C∧
   ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K],
   (∀ σ:Arch K,Fuel (.focus σ) C)∧
   (∃ D,Fuel (.wide (K:=K)) D):=by
 obtain ⟨C,hC,h⟩:=h 1000000 (by norm_num)
 refine ⟨1000000+C,by linarith only [hC], ?_⟩
 intro K _ _ _ _
 obtain ⟨hf,D,hD,hw⟩:=h K
 exact ⟨fun σ=> ⟨by linarith only [hC],C,hC,le_rfl,hf σ⟩,1000000+D,by linarith only [hD],D,hD,le_rfl,hw⟩
namespace Game
variable (G:Game K) [G.Live] {z:Zoom K} {C g a b:ℝ} {x y:G.Signal}
theorem take (hf:Fuel z C) (hg:32≤ g)
  (hx:Width z a x) (l:Line) (t:ℝ):
  G.Get g (fun U=>
   ∃ v:G.Signal,Width z (a+C*g) v∧
    ∀ w∈ U,w.Take l t x v):=by
 obtain ⟨D,hD,hC,dig⟩:=hf.digits
 obtain ⟨_,d,dx⟩:=hx.digits dig
 have hi i:1≤ g+ d.cost i:=by linarith only [hg,d.nonneg i]
 refine (Get.fraction d.total (fun i=>
  G.take_int (hi i) ((d.small x i).mono (by linarith only [hi i])) l t)).map ?_
 intro U h
 choose v hv hc using h
 refine ⟨∑ i,d.coeff i• v i,
  (d.combine (32*g) (fun i=> ((hv i).width z).mono (by linarith only [d.nonneg i]))).mono
   (by linarith only [hg,hD,mul_le_mul_of_nonneg_right hC (by linarith:0≤ g),
    mul_le_mul_of_nonneg_left hg (by linarith:0≤ D)]),
  ?_⟩
 intro w hw p
 conv_rhs=> rw [←dx]
 simp only [map_sum,map_smul]
 exact Finset.sum_congr rfl fun i _=> by rw [hc i w hw p]
theorem selector (hf:Fuel z C) {d:Knife} (hg:32≤ g)
   (hd:exp (-g)≤ d.eta) (hx:Width z a x) (hy:Width z b y):
   G.Get g (fun U=>
    ∃ v:G.Signal,Width z (a+b+C*g) v∧
     ∀ w∈ U,d.Cuts (w.e x) (w.e y) (w.e v)):=by
 obtain ⟨D,hD,hC,dig⟩:=hf.digits
 obtain ⟨_,e,ex⟩:=hx.digits dig
 obtain ⟨_,f,fy⟩:=hy.digits dig
 have sm i j:g≤ g+ e.cost i+ f.cost j:=by linarith only [e.nonneg i,f.nonneg j]
 refine (Get.fraction e.total (fun i=>
   Get.fraction f.total (fun j=>
    Knife.small (G:=G) (hg.trans (sm i j))
     ((exp_le_exp.mpr (neg_le_neg (sm i j))).trans hd)
     ((e.small x i).mono (by linarith only [hg,sm i j]))
     ((f.small y j).mono (by linarith only [hg,sm i j]))))).map ?_
 intro U h
 choose v hv hc using h
 refine ⟨∑ i,e.coeff i• ∑ j,f.coeff j• v i j, ?_, ?_⟩
 · exact (e.combine (D+b+1000000*g) (fun i=>
    (f.combine (1000000*(g+e.cost i))
     (fun j=> ((hv i j).width z).mono (by linarith))).mono (by linarith))).mono
     (by linarith only [hD,mul_le_mul_of_nonneg_right hC (by linarith:0≤ g),
      mul_le_mul_of_nonneg_left hg (by linarith:0≤ D)])
 · intro w hw
   rw [← ex, ← fy]
   simp only [map_sum,map_smul,Finset.smul_sum,smul_smul]
   exact Knife.Cuts.sum (fun i j=> hc i j w hw) _ _
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLE
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Prism
open HX.Obj
open Aperture
variable {z:Station}
set_option synthInstance.maxSize 2048 in
def Dilates (u v:Slot) (P:(fixed ℝ)):=
 v.a= P*u.a∧ v.b= P*u.b∧ v.t= P*u.t
set_option synthInstance.maxSize 2048 in
def Bond (p:HPrime) (L H:Slot):=
 ∃ k:(fixed ℤ),let P:=p.num^ k; 1≤ P∧ Dilates L H P
set_option synthInstance.maxSize 2048 in
def Cell (r:(fixed ℝ)) (L H u v:Slot):=
 u.RadSub L∧ v.RadSub H∧ r≤ u.ell∧ u.ell≤ 2*r∧ Dilates u v (H.a/ L.a)
set_option synthInstance.maxSize 2048 in
def aperture (p:HPrime) (w:(fixed ℝ)) (u:Slot):Aperture:=
 ⟨p,u.a,u.b,w,(u.t*p.log- w)/u.b⟩
set_option synthInstance.maxSize 2048 in
private lemma pa37 {I:Probe} {s:I→Slot} (h:Plot s):Plot (fun i=>(s i).a):=
 Lift.plot_map Band.a (Lift.plot_map Stamp.toBand h)
private lemma pb37 {I:Probe} {s:I→Slot} (h:Plot s):Plot (fun i=>(s i).b):=
 Lift.plot_map Band.b (Lift.plot_map Stamp.toBand h)
private lemma pt37 {I:Probe} {s:I→Slot} (h:Plot s):Plot (fun i=>(s i).t):=
 Lift.plot_map Stamp.t h
private lemma pn37 {I:Probe} {x y:I→Hy ℝ} (p:Plot x) (q:Plot y):
  Plot (fun i=>x i≤ y i):=
 legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b) p q)
private lemma pe37 {I:Probe} {x y:I→Hy ℝ} (p:Plot x) (q:Plot y):
  Plot (fun i=>x i= y i):=
 ((legal_internal_eq.map (legal_all (fixed ℝ)).plot).app p).app q
private lemma and37 {I:Probe} {x y:I→Prop} (p:Plot x) (q:Plot y):
 Plot (fun i=>x i∧ y i):=(legal_and.map p).app q
private lemma rad37 {I:Probe} {x y:I→Slot} (p:Plot x) (q:Plot y):
  Plot (fun i=>(x i).RadSub (y i)):=
 and37 (pn37 (pa37 q) (pa37 p)) (and37 (pn37 (pb37 p) (pb37 q)) (pe37 (pt37 p) (pt37 q)))
set_option maxHeartbeats 850000 in
theorem legal_cell:Legal Cell:=by
 refine legal_fun fun _ _ h=>plot_fun fun _ a _ l=>plot_fun fun _ b _ k=>
  plot_fun fun _ c _ u=>plot_fun fun _ d _ v=>?_
 have r:=(((h.reindex a).reindex b).reindex c).reindex d
 have L:=((l.reindex b).reindex c).reindex d
 have H:=(k.reindex c).reindex d
 have x:=u.reindex d
 have ell:=Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand x)
 have scale:=PV.div (pa37 H) (pa37 L)
 exact and37 (rad37 x L) (and37 (rad37 v H) (and37 (pn37 r ell)
  (and37 (pn37 ell (PV.mul (legal_all (2:Hy ℝ)).plot r))
   (and37 (pe37 (pa37 v) (PV.mul scale (pa37 x)))
    (and37 (pe37 (pb37 v) (PV.mul scale (pb37 x))) (pe37 (pt37 v) (PV.mul scale (pt37 x))))))))
set_option maxHeartbeats 650000 in
theorem legal_aperture:Legal aperture:=by
 refine legal_fun fun _ _ h=>plot_fun fun _ r _ w=>plot_fun fun _ v _ u=>?_
 have p:=(h.reindex r).reindex v
 have s:=w.reindex v
 have a:=PV.log (PV.castN (Lift.plot_map (fun q:Nat.Primes=>q.val) p))
 exact ⟨p,pa37 u,pb37 u,s,PV.div (PV.sub (PV.mul (pt37 u) a) s) (pb37 u)⟩
set_option synthInstance.maxSize 2048 in
structure Side (z:Station) where
 s:Slot
 d:(fixed ℝ)
 y:(z.X s).Flag
 L:(z.X s).Flag
set_option synthInstance.maxSize 2048 in
abbrev Side.ρ (e:Side z):=z.G.res e.d
set_option synthInstance.maxSize 2048 in
abbrev Side.base (e:Side z) (u:Slot):=z.arcFlags e.s u e.y
set_option synthInstance.maxSize 2048 in
abbrev Side.vote (e:Side z) (u:Slot):=z.arcFlags e.s u e.L
set_option synthInstance.maxSize 2048 in
abbrev Side.shot (e:Side z) (r:Aperture) (u:Slot):=
 r.φ z u (e.base u)
set_option synthInstance.maxSize 2048 in
abbrev Side.castVote (e:Side z) (r:Aperture) (u:Slot):=
 r.φ z u (e.vote u)
set_option synthInstance.maxSize 2048 in
theorem Side.legal_base (e:Side z):Legal e.base:=by
 refine legal_fun fun _ _ u=>?_
 exact ((z.legal_arcFlags.map (legal_all e.s).plot).app u).app (legal_all e.y).plot
set_option synthInstance.maxSize 2048 in
theorem Side.legal_vote (e:Side z):Legal e.vote:=by
 refine legal_fun fun _ _ u=>?_
 exact ((z.legal_arcFlags.map (legal_all e.s).plot).app u).app (legal_all e.L).plot
set_option synthInstance.maxSize 2048 in
theorem Side.legal_shot (e:Side z):Legal e.shot:=by
 refine legal_fun fun _ _ h=>plot_fun fun _ v _ u=>?_
 exact (((Aperture.legal_φ z).map (h.reindex v)).app u).app (e.legal_base.map u)
set_option synthInstance.maxSize 2048 in
theorem Side.legal_castVote (e:Side z):Legal e.castVote:=by
 refine legal_fun fun _ _ h=>plot_fun fun _ v _ u=>?_
 exact (((Aperture.legal_φ z).map (h.reindex v)).app u).app (e.legal_vote.map u)
set_option synthInstance.maxSize 2048 in
def Side.Test (e:Side z) (q ε:(fixed ℝ)) (r:Aperture) (u:Slot) (Y C:(r.chamber z).Flag):=
 (pinEq q ((((e.vote u).ntr- (e.base u).ntr)/ z.G.res ε).val) 0)∧
 (pinEq q (((C.ntr- Y.ntr)/ z.G.res ε).val) 0)∧
 (pinLE q (((e.castVote r u).nowe C 0/ z.G.res ε).val) ((e.d/ε)* (r.w/ (u.t*r.p.log))))∧
 (pinEq q ((Y.ntail C (-e.ρ)/ z.G.res ε).val) 0)∧
 (pinEq q ((C.ntail Y (-e.ρ)/ z.G.res ε).val) 0)∧
 (pinLE q ((((e.base u).nd (e.vote u)^ 2- Y.nd C^ 2)/ (z.G.res ε)^2).val) 0)
set_option synthInstance.maxSize 2048 in
def mix (l h:Side z):=l.d/ (l.d+ h.d)
set_option synthInstance.maxSize 2048 in
def gap {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
  (Y A B:V.Flag) (t:(fixed ℝ)):G.R:=
 (1-G.res t)* Y.nd A^ 2+ G.res t* Y.nd B^ 2-
  G.res t* (1-G.res t)* A.nd B^ 2- Y.nd (A.seg B t)^ 2
set_option synthInstance.maxSize 2048 in
def Tests (l h:Side z) (q ε η:(fixed ℝ)) (r:Aperture) (u v:Slot)
  (Y A B P:(r.chamber z).Flag):=
 l.Test q ε r u Y A∧ h.Test q ε r v Y B∧
 (pinEq q ((gap Y A B (mix l h)/ (z.G.res ε)^2).val) 0)∧
 (pinLE q (((A.seg B (mix l h)).nd (Y+ P)/ z.G.res ε).val) (η* min l.d h.d/ ε))
set_option synthInstance.maxSize 2048 in
def Suffix (m:Scale) (r:Aperture) (P:(r.chamber z).Flag):=
 P.Fits m∧ m.Tiny P.ntr.val∧ ∀ t, ∃ a,P.cut t= (r.chamber z).rollIm a
set_option synthInstance.maxSize 2048 in
structure Reel (z:Station) (p:HPrime) where
 A: ∀ w (u _v:Slot),((aperture p w u).chamber z).Flag
 B: ∀ w (u _v:Slot),((aperture p w u).chamber z).Flag
 P: ∀ w (u _v:Slot),((aperture p w u).chamber z).Flag
 legalA:Legal A
 legalB:Legal B
 legalP:Legal P
variable {p:HPrime}
set_option synthInstance.maxSize 2048 in
def Reel.Diagnostic (s:Reel z p) (l h:Side z) (q ε ξ η w:(fixed ℝ)):=
 ∀ u v,Cell ξ l.s h.s u v→
  Tests l h q ε η (aperture p w u) u v (l.shot (aperture p w u) u)
   (s.A w u v) (s.B w u v) (s.P w u v)
set_option synthInstance.maxSize 2048 in
def Reel.Safe (s:Reel z p) (m:Scale) (l h:Side z) (ξ w:(fixed ℝ)):=
 ∀ u v,Cell ξ l.s h.s u v→
  Suffix m (aperture p w u) (s.P w u v)
set_option synthInstance.maxSize 2048 in
def Demonstrated (p:HPrime) (m:Scale) (l h:Side z) (ε ξ η:(fixed ℝ)):=
 ∃ (s:Reel z p) (c:(fixed ℝ)),0< c∧ (Grow 2 ε c)∧
  (∀ w,0< w→ w≤ c→ (Grow 2 ε w)→ s.Diagnostic l h 2 ε ξ η w)∧
  (∀ w,0< w→ w≤ c→ m.Mod w⁻¹→ s.Safe m l h ξ w)
end Prism
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Aperture
open HX.Obj
variable {z:Station} {p:HPrime} {w h a b x:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
def Screen (z:Station) (p:HPrime) (w h:(fixed ℝ)):=
 z.Has p∧ 0≤ w∧ w≤ z.d.v^4∧ 0≤ h∧ h≤ z.bar
set_option synthInstance.maxSize 2048 in
theorem Screen.ok (s:Screen z p w h) (ab:Shell p a b):
   OK ⟨p,a,b,w,h⟩ z:=
 ⟨s.1,ab.1,ab.2.1,ab.2.2,s.2⟩
set_option synthInstance.maxSize 2048 in
theorem OK.screen {r:Aperture} (h:r.OK z):Screen z r.p r.w r.h:=
 ⟨h.1,h.2.2.2.2⟩
set_option synthInstance.maxSize 2048 in
theorem Screen.width (s:Screen z p w h):z.Width w:=
 ⟨s.2.1,((B35.selfMod z.d).pow 4).of_between s.2.1 s.2.2.1⟩
private lemma sliceMod37 (z:Station) (h:Hy ℝ):z.G.Mod (min z.bar (max 0 h)):=
 (z.on_r.2.mono z.rG.le).of_between (le_min z.gaps.2.2.1.le (le_max_left ..)) (min_le_left ..)
set_option synthInstance.maxSize 2048 in
def barLength (z:Station) (h:(fixed ℝ)):z.G.R:=
 z.G.res' (min z.bar (max 0 h)) (sliceMod37 z h)
set_option synthInstance.maxSize 2048 in
theorem legal_barLength:Legal (barLength z):=by
 exact legal_fun fun I x a=> (z.G.legal_res'.map (PV.lo (legal_all z.bar).plot
  (PV.hi (legal_all (0:Hy ℝ)).plot a))).app (plot_proof fun i=>sliceMod37 z (x i))
set_option synthInstance.maxSize 2048 in
theorem bl_nn:0≤ barLength z h:=B35.nonneg (sliceMod37 z h) (le_min z.gaps.2.2.1.le (le_max_left ..))
set_option synthInstance.maxSize 2048 in
theorem bl_le:barLength z h≤ z.B:=B35.res (sliceMod37 z h) (z.on_r.2.mono z.rG.le) (min_le_left ..)
set_option synthInstance.maxSize 2048 in
theorem Screen.bl (s:Screen z p w h):barLength z h= z.G.res h:=by
 unfold barLength Scale.res'
 rw [max_eq_right s.2.2.2.1,min_eq_right s.2.2.2.2]
set_option synthInstance.maxSize 2048 in
abbrev fieldOf (z:Station) (p:HPrime) (w h:(fixed ℝ)):=(z.Vy w p).bar (barLength z h)
set_option synthInstance.maxSize 2048 in
def viewer (r:Aperture) (z:Station):(OAI.NumberTheory.RankCircuits.HX.Hom (fieldOf z r.p r.w r.h) (r.chamber z)):=
 (r.panel z).barDesc (r.panel_roll z)
set_option synthInstance.maxSize 2048 in
def focus (z:Station) (p:HPrime) (w h a b:(fixed ℝ)):(OAI.NumberTheory.RankCircuits.HX.Hom (fieldOf z p w h) (fieldOf z p w h)):=
 (z.arc p w a b).bar (barLength z h)
set_option synthInstance.maxSize 2048 in
theorem legal_fieldOf:Legal (fieldOf z):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ r _ w=>plot_fun fun _ v _ h=>?_
 exact (Obj.legal_bar.map ((z.legal_Vy.map (w.reindex v)).app ((p.reindex r).reindex v))).app
  ((legal_barLength (z:=z)).map h)
set_option synthInstance.maxSize 2048 in
theorem legal_viewer:Legal (fun r=> viewer r z):=by
 refine legal_fun fun _ R a=>?_
 have w:=(z.legal_Vy.map (legal_w.map a)).app (legal_p.map a)
 exact ((((Hom.legal_barDesc.map w).app ((legal_chamber z).map a)).app ((legal_depth z).map a)).app
  ((legal_panel z).map a)).app (plot_proof fun i=>(R i).panel_roll z)
set_option synthInstance.maxSize 2048 in
theorem legal_focus:Legal (focus z):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ r _ w=>plot_fun fun _ v _ h=>
  plot_fun fun _ k _ a=>plot_fun fun _ l _ b=>?_
 have i:=(((p.reindex r).reindex v).reindex k).reindex l
 have j:=((w.reindex v).reindex k).reindex l
 have X:=(z.legal_Vy.map j).app i
 have f:=(((z.legal_arc.map i).app j).app (a.reindex l)).app b
 exact (((Hom.legal_bar.map X).app X).app f).app
  ((legal_barLength (z:=z)).map ((h.reindex k).reindex l))
variable (r:Aperture) (z)
set_option synthInstance.maxSize 2048 in
theorem viewer_toBar:
  (r.viewer z).comp ((z.Vy r.w r.p).toBar _)= r.panel z:=by
 apply Hom.ext
 intro x
 rw [Hom.comp_apply]
 exact Hom.barDesc_toBar (r.panel z) (r.panel_roll z) x
set_option synthInstance.maxSize 2048 in
theorem viewer_surj:(r.viewer z).Surjective:=by
 apply epi_outer (f:=(z.Vy r.w r.p).toBar _)
 rw [viewer_toBar]
 exact r.panel_surj z
set_option synthInstance.maxSize 2048 in
theorem viewer_ker:(r.viewer z).ker= (focus z r.p r.w r.h r.a r.b).ker:=by
 let T:=(z.Vy r.w r.p).toBar (barLength z r.h)
 have eq:T.preimage (r.viewer z).ker= T.preimage (focus z r.p r.w r.h r.a r.b).ker:=by
  dsimp only [T]
  rw [←Hom.preimage_bot, ←Hom.preimage_bot, ←Hom.preimage_comp, ←Hom.preimage_comp,
   viewer_toBar,Hom.preimage_bot,panel_ker,focus,Hom.bar_comp_toBar,Hom.preimage_comp,
   Hom.preimage_bot,toBar_ker]
  rfl
 have surj:T.Surjective:=toBar_surjective ..
 have:=congrArg T.image eq
 rwa [surj.image_preimage,surj.image_preimage] at this
set_option synthInstance.maxSize 2048 in
theorem viewer_dim (U):((r.viewer z).image U).dim= ((focus z r.p r.w r.h r.a r.b).image U).dim:=by
 rw [←Sub.leak_bot,Hom.leak_image,Hom.preimage_bot,viewer_ker]
 rw [←Sub.leak_bot,Hom.leak_image,Hom.preimage_bot]
variable {r z}
namespace Screen
variable (s:Screen z p w h)
include s
set_option synthInstance.maxSize 2048 in
theorem focus_full (ha:0< a):
  focus z p w h a (a*p.num)= Hom.id _:=by
 rw [focus,(z.arc_on s.1 s.width ha).right,Hom.bar_id]
set_option synthInstance.maxSize 2048 in
theorem focus_step (ab:Shell p a b) (ax:a≤ x) (xb:x≤ b):
  focus z p w h a b= focus z p w h a x+ focus z p w h x b:=by
 unfold focus
 rw [←Hom.bar_add, ←z.arc_step s.1 s.width ab.1 ax xb ab.2.2]
 rw [RadialView.slice,add_sub_cancel]
set_option synthInstance.maxSize 2048 in
theorem focus_both (ab:Shell p a b) (ax:a≤ x) (xb:x≤ b) (U):
  (focus z p w h a b).image U≤
   (focus z p w h a x).image U⊔ (focus z p w h x b).image U:=by
 rw [s.focus_step ab ax xb,Hom.image_le]
 intro i y hy
 rw [Hom.mem_preimage,Hom.add_apply]
 exact Sub.mem_sup.mpr ⟨_,Hom.mem_image_of_mem _ hy,_,Hom.mem_image_of_mem _ hy,rfl⟩
set_option synthInstance.maxSize 2048 in
theorem dim_image_step (ab:Shell p a b) (ax:a≤ x) (xb:x≤ b) (U):
  ((focus z p w h a b).image U).dim≤
   ((focus z p w h a x).image U).dim+ ((focus z p w h x b).image U).dim:=by
 refine (Sub.dim_mono (s.focus_both ab ax xb U)).trans ?_
 rw [←Sub.dim_inf_add_sup]
 exact le_add_of_nonneg_left (Sub.dim_nonneg _)
set_option synthInstance.maxSize 2048 in
theorem chamber_dim (ab:Shell p a b):
  ((mk p a b w h).chamber z).dim= z.G.res (h* (w* fraction p a b)):=
 (s.ok ab).dim
set_option synthInstance.maxSize 2048 in
theorem focus_dim (ab:Shell p a b):
  (focus z p w h a b).range.dim= z.G.res (h* (w* fraction p a b)):=by
 have e:=viewer_dim z ⟨p,a,b,w,h⟩ ⊤
 rw [Hom.image_top,(viewer_surj z _).range,Sub.dim_top,Hom.image_top,s.chamber_dim ab] at e
 exact e.symm
set_option synthInstance.maxSize 2048 in
theorem chamber_dim_step (ab:Shell p a b) (ax:a≤ x) (xb:x≤ b):
  ((mk p a b w h).chamber z).dim=
   ((mk p a x w h).chamber z).dim+ ((mk p x b w h).chamber z).dim:=by
 have l:=ab.left ax xb
 have r:=ab.right ax xb
 have m:=(z.on_r.2.mono z.rG.le).of_between s.2.2.2.1 s.2.2.2.2
 have j:=s.width.2.mono z.dg35
 have k {a b:Hy ℝ} (v:Shell p a b):z.G.Mod (h*(w*fraction p a b)):=
  m.mul (j.mul (B35.unit z.G v.fraction_bounds.1 v.fraction_bounds.2))
 rw [s.chamber_dim ab,s.chamber_dim l,s.chamber_dim r,
  ab.fraction_add ax,mul_add,mul_add,Scale.res_add
   (k l) (k r)]
set_option synthInstance.maxSize 2048 in
omit s in
theorem image_id {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} (U:V.Sub):(Hom.id V).image U= U:=by
 apply Sub.ext
 intro x
 simp [Hom.mem_image]
set_option synthInstance.maxSize 2048 in
theorem field_dim:(fieldOf z p w h).dim= z.G.res (h*w):=by
 have t:=s.focus_dim (Shell.full p zero_lt_one)
 rw [s.focus_full zero_lt_one, ←Hom.image_top,image_id,Sub.dim_top,Shell.fraction_full p zero_lt_one,
  mul_one] at t
 exact t
end Screen
set_option synthInstance.maxSize 2048 in
theorem OK.viewer_barRed (ho:r.OK z) (U):
  (r.viewer z).image ((z.sec r.w).barRed r.p (barLength z r.h) U)= r.plateCut z U:=
 ho.panelBar_image le_rfl U
set_option synthInstance.maxSize 2048 in
theorem OK.viewer_push (ho:r.OK z) (F):
  (r.viewer_surj z).push ((z.sec r.w).barDy r.p (barLength z r.h) F)= r.plate z F:=
 ho.panelBar_push le_rfl F
end Aperture
end OAI.NumberTheory.RankCircuits.Square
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
open Stage Encoder
variable {K:Type} [Field K] {R:Stage K} {l:Line}
inductive Cuts
 | high (l:Line) (a:ℝ)
 | box (l:Line) (a b:ℝ)
 | thenDo (u v:Cuts)
namespace Cuts
def length:Cuts→ℕ
 | .thenDo u v=>u.length+v.length
 | .high .. | .box .. => 1
lemma pos (u:Cuts):1≤u.length:=by
 induction u<;> unfold length<;> omega
def Over:Cuts→Axis→Prop
 | .high l _,i | .box l _ _,i=>l.axis=i
 | .thenDo u v,i=>u.Over i∧v.Over i
def act (R:Stage K):Cuts→(R.A→ₗ[K] R.A)
 | .high l a=>R.high l a
 | .box l a b=>R.box l a b
 | .thenDo u v=>(v.act R).comp (u.act R)
variable (u:Cuts) {x:R.A}
lemma lin:R.Lin (u.act R):=by
 induction u with
 | high=>exact .high _ _
 | box=>exact lin_box _ _ _
 | thenDo _ _ h g=>exact g.comp h
lemma port {P:R.Port} (h:P.All): ∀ {x},P x→P (u.act R x):=by
 induction u with
 | high=>exact fun hx=>hx.high (h _) _
 | box=>exact fun hx=>hx.box (h _) _ _
 | thenDo _ _ f g=>exact fun hx=>g (f hx)
lemma rate {r} (hx:R.Rate r x):R.Rate r (u.act R x):=
 ⟨u.port ge_all hx.ge,u.port le_all hx.le⟩
variable {u:Cuts} {i:Axis}
lemma Over.mark (hu:u.Over i) (hi:l.axis≠i) {a}:
  ∀ {x},R.Mark l a x→R.Mark l a (u.act R x):=by
 induction u with
 | high m a=>
  have hl:l.axis≠m.axis:=fun e=>hi (e.trans hu)
  exact fun {_} hx=>hx.high (mark_safe (.diff hl)) _
 | box m a b=>
  have hl:l.axis≠m.axis:=fun e=>hi (e.trans hu)
  exact fun {_} hx=>hx.box (mark_safe (.diff hl)) _ _
 | thenDo _ _ f g=>exact fun hx=>g hu.2 (f hu.1 hx)
lemma Over.comm (hu:u.Over i) (hi:l.axis≠i) (t):
  Function.Commute (R.high l t) (u.act R):=by
 induction u with
 | high=>exact R.high_high (.diff (fun e=>hi (e.trans hu))) _ _
 | box m a b=>
  have h:l.Compatible m:= .diff (fun e=>hi (e.trans hu))
  intro x
  rw [act,box_def,box_def,map_sub,R.high_high h _ _ _,R.high_high h _ _ _]
 | thenDo _ _ f g=>exact (g hu.2).comp_right (f hu.1)
lemma Over.comm_box (hu:u.Over i) (hi:l.axis≠i) (a b):
  Function.Commute (R.box l a b) (u.act R):=by
 intro x
 rw [box_def,box_def,map_sub,hu.comm hi a _,hu.comm hi b _]
end Cuts
namespace Watch
variable {Ω:Type}
abbrev Reads (w:Watch K Ω) (u:Cuts) (x y:Ω→K):=
 w.R.Matches (u.act w.R) (w.e x) (w.e y)
variable {w:Watch K Ω} {u v:Cuts} {x y z:Ω→K}
lemma Reads.chain (h:w.Reads u x y) (g:w.Reads v y z):
  w.Reads (.thenDo u v) x z:=
 fun p=>(g p).trans (congrArg (v.act _) (h p))
lemma Reads.mark (h:w.Reads u x y) {i} (hu:u.Over i) (hi:l.axis≠i) {a}
  (hx:w.Slope l a x):w.Slope l a y:=by
 intro p; rw [h p]; exact hu.mark hi (hx p)
end Watch
namespace Game
variable (G:Game K) [G.Live] {z:Zoom K} {C g a:ℝ} {x:G.Signal}
theorem read (hf:Fuel z C) (hg:32≤g) (hx:Width z a x) (u:Cuts):
  G.Get g (fun U=>
   ∃ y:G.Signal,Width z (a+C*(g+u.length+1)*u.length) y∧
    ∀ w∈U,w.Reads u x y):=by
 have hC:=hf.big
 induction u generalizing g a x with
 | high l t=>
  refine (G.take hf hg hx l t).map ?_
  rintro U ⟨y,hy,h⟩
  exact ⟨y,hy.mono (by rw [Cuts.length]; push_cast; linarith only [hC]),h⟩
 | box l s t=>
  have hg':32≤g+1:=by linarith only [hg]
  refine ((G.take hf hg' hx l s).both (G.take hf hg' hx l t) le_rfl le_rfl).map ?_
  rintro U ⟨⟨y,hy,h⟩,y',hy',h'⟩
  refine ⟨y-y',(hy.sub hy').mono (by rw [Cuts.length]; push_cast; linarith only [hC]),?_⟩
  intro w hw
  rw [Watch.Reads,map_sub]; exact (h w hw).diff (h' w hw)
 | thenDo u v ih jh=>
  have hg':32≤g+1:=by linarith only [hg]
  refine (ih hg' hx).bind le_rfl ?_
  rintro U ⟨y,hy,h⟩
  refine (jh hg' hy).map ?_
  rintro V ⟨d,hd,t⟩ sub
  exact ⟨d,hd.mono (by
   rw [Cuts.length,Nat.cast_add]
   have hu:(1:ℝ)≤u.length:=by exact_mod_cast u.pos
   have hv:(1:ℝ)≤v.length:=by exact_mod_cast v.pos
   have c:0≤C:=by linarith only [hC]
   linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg c (Nat.cast_nonneg v.length)),
    mul_le_mul_of_nonneg_left hv (mul_nonneg c (Nat.cast_nonneg u.length))]),
   fun w hw=>(h w (sub hw)).chain (t w hw)⟩
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
end
end
