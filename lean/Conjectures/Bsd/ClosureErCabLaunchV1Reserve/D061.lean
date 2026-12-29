import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D060
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- B001 brings in the tower, archive, rational and zeta dependencies.
-- The five owner modules supply the public declarations.
-- Check compatibility of evaluation and direct image across the two imports.
namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits HX
variable {z:Input} {r:Zoom z} {m:Mill z} {M:Mill r.high}
variable {c:Chute r m M} {X:M.C.Obj} {x:m.C.Obj}
variable {I:NSA.Obj.{0}} [z.G.Small I]
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
private theorem send_eval_image (p:Shuttle c X x) (i:I) (U:X.Sub):
  letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  p.send ((Hom.eval (fun _=> X) i).image (U.pow I))=
   (Hom.eval (fun _=> x) i).image ((p.send U).pow I):=by
 have:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
 exact ((Shuttle.Knot.eval p i).image (U.pow I)).trans
  (congrArg (Hom.eval (fun _=> x) i).image (p.send_pow U))
end OAI.NumberTheory.EllipticRank.FQ
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer and legality terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology
variable {S:Scene} {F:Fleet} {C:Frame S}
open Momentum MeasureTheory
open scoped RealInnerProductSpace
structure Cage (D:F.Slot→ Set C.M) where
 gates:F.Slot→ Gates C
 path (s):Virtual.Path (D s) (gates s)
 r:ℝ
 pos:0< r
 warm (s):west C r∈ gates s
lemma Cage.nonempty {D:F.Slot→ Set C.M} (h: ∀ s,C.Window (D s)):
  Nonempty (Cage D):=by
 choose b hb using fun s=> (h s).bounded
 obtain ⟨r,pos,low⟩: ∃ r,0< r∧ ∀ s,r≤ (b s).a:=
  ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ)): ∀ᶠ x in 𝓝[>] (0:ℝ),0< x).and
   (eventually_all.mpr fun s=> eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (b s).pos))).exists
 choose g hg using fun s=> Virtual.path (h s).cell
 exact ⟨⟨fun s=> insert (west C r) (g s),fun s=> (hg s).append _
  (fun _ hk=> (west_side ..).mpr ((low s).trans_lt (hb s hk).1)),
  r,pos,fun _=> Finset.mem_insert_self ..⟩⟩
namespace Cage
variable {D:F.Slot→ Set C.M} (c:Cage D)
variable (C) in
def center (a:ℝ):Pair C.M:=⟨0,a⟩
variable (n:ℕ)
def walls (s:F.Slot):=
 insert (center C 0) ((c.gates s).image (fun f=> f.line 0 0 n))
lemma higher: ∃ a:ℝ,(n:ℝ)< a∧ ∀ s p,p∈ c.walls n s→ p.score< a:=
 ((eventually_gt_atTop _).and (eventually_all.mpr fun s=>
  (eventually_all_finset (c.walls n s)).mpr fun _ _=> eventually_gt_atTop _)).exists
def row:Pair C.M:=
 ⟨(-(c.higher n).choose/ c.r)• C.H,(c.higher n).choose⟩
lemma high:(n:ℝ)< (c.row n).score:=(c.higher n).choose_spec.1
variable (s:F.Slot)
def book:Book C.M where
 row:=c.row n
 other:=c.walls n s
 strict:=(c.higher n).choose_spec.2 s
lemma center_mem:center C 0∈ (c.book n s).pairs:=
 Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
lemma wall_mem (f) (h:f∈ c.gates s):
  f.line 0 0 n∈ (c.book n s).pairs:=
 Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
def cut:Split C.M where
 B:=c.book n s
 lo:=center C 0
 strict:=(Nat.cast_nonneg n).trans_lt (c.high n)
lemma nonneg (k:C.M):0≤ (c.book n s).profile k:=by
 change 0≤ (c.book n s).pairs.sup' _ (fun p=> p.profile k)
 have h:0≤ (center C 0).profile k:=by simp [center,Pair.profile]
 exact h.trans (Finset.le_sup' (fun p=> p.profile k) (c.center_mem n s))
lemma zero (k:C.M) (hk:k∈ D s):(c.book n s).profile k= 0:=by
 rw [←(c.path s).eq] at hk
 refine le_antisymm (Finset.sup'_le _ _ (fun p hp=> ?_)) (c.nonneg n s k)
 rcases Finset.mem_insert.mp hp with rfl|h
 · have lo:=(west_side ..).mp (hk _ (c.warm s))
   change (c.row n).profile k≤ 0
   simp only [row,Pair.profile,real_inner_smul_left,Frame.inner_H]
   have ep:=c.pos
   have hp:0< (c.higher n).choose:=lt_of_le_of_lt (Nat.cast_nonneg _) (c.higher n).choose_spec.1
   field_simp
   nlinarith only [mul_le_mul_of_nonneg_left lo.le hp.le]
 · rcases Finset.mem_insert.mp h with rfl|h
   · simp [Pair.profile,center]
   obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp h
   rw [Fence.line_profile]
   have: ⟪f.u,k⟫ < f.b:=hk _ hf
   linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) (sub_nonpos.mpr this.le)]
lemma grow (k:C.M) (f) (hf:f∈ c.gates s) (h:f.b< ⟪f.u,k⟫):
  Tendsto (fun z=> (c.book z.1 s).profile z.2) (atTop×ˢ 𝓝 k) atTop:=
 tendsto_atTop_mono (fun z=> Finset.le_sup' (fun p=> p.profile z.2)
  (c.wall_mem z.1 s f hf)) (escapes _ _ _ h)
variable (a:ℝ)
lemma good (ha:a≤ n):TapGood C (c.book n s) (center C a):=
 ⟨⟨_,c.center_mem n s,rfl⟩,ha.trans_lt (c.high n)⟩
lemma bill (ha:0≤ a):
   Tendsto (fun i=> tapBill C (c.book i s) (center C a)) atTop (𝓝 (a*C.mass (D s))):=by
 have eq:a*C.mass (D s)= ∫ k,(D s).indicator (fun _=> a) k ∂Λ C.M:=by
   rw [integral_indicator (c.path s).cell.isOpen.measurableSet,
     setIntegral_const,smul_eq_mul,mul_comm]
   rfl
 rw [eq]
 simp only [tapBill,Pair.profile,center,inner_zero_left,add_zero]
 have near:=(c.grow s 0 _ (c.warm s) (by
   rw [inner_zero_right]
   exact neg_neg_of_pos c.pos)).eventually (eventually_ge_atTop a)
 obtain ⟨u,hu,v,hv,h⟩:=eventually_prod_iff.mp near
 obtain ⟨r,rp,ball⟩:=Metric.eventually_nhds_iff.mp hv
 let Tail:={k:C.M | r/2< ‖k‖}
 refine tendsto_integral_filter_of_dominated_convergence
   (Tail.indicator (fun _=> a))
   (.of_forall fun _=> (continuous_const.max
     (continuous_const.sub (book_cont _))).aestronglyMeasurable) ?_ ?_ ?_
 · refine hu.mono fun i hi=> .of_forall fun k=> ?_
   by_cases hk:k∈ Tail
   · rw [indicator_of_mem hk]; rw [Real.norm_of_nonneg (le_max_left _ _)]
     exact max_le ha (sub_le_self _ (c.nonneg i s k))
   · have hk' :dist k 0< r:=by rw [dist_zero_right]; exact (not_lt.mp hk).trans_lt (half_lt_self rp)
     have:a≤ (c.book i s).profile k:=h hi (ball hk')
     rw [indicator_of_notMem hk]; rw [max_eq_left (sub_nonpos.mpr this),norm_zero]
 · exact (integrable_indicator_iff
     (measurableSet_lt measurable_const measurable_norm)).mpr
     (integrableOn_const (Λ_tail_lt_top _ (half_pos rp)).ne)
 · filter_upwards [clean (c.gates s)] with k hk
   refine tendsto_const_nhds.congr' ?_
   by_cases hD:k∈ D s
   · exact .of_forall fun i=> by dsimp only; rw [indicator_of_mem hD,c.zero i s k hD,sub_zero,max_eq_right ha]
   obtain ⟨f,hf,ge⟩: ∃ f∈ c.gates s,f.b≤ ⟪f.u,k⟫ :=by
     by_contra! all
     apply hD
     rw [←(c.path s).eq]; exact all
   have high: ∀ᶠ i in atTop,a≤ (c.book i s).profile k:=
     ((c.grow s k f hf (ge.lt_of_ne (hk f hf).symm)).comp
      (tendsto_id.prodMk tendsto_const_nhds)).eventually (eventually_ge_atTop a)
   filter_upwards [high] with i hi
   rw [indicator_of_notMem hD,max_eq_left (sub_nonpos.mpr hi)]
end Cage
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Gate Housing
namespace Huge
variable (e:Dial)
open ACT
namespace Target
variable {e} {Z:Sector (I e)} (T:Target e Z)
def cert:Cert (problem e T.fuel Z) where
 G:=T.G
 s:=spec e
 Key:=T.Key
 B:=T.B
private theorem jumpBounds88 {ε s:ℝ} {d:ℕ}
   (b:ε≤ s^ 1000000∧ 0< ε∧ ε≤ 1/1000000∧ s≤ 1/1000000∧ 0< s)
   (dl:ε⁻¹^ 4000≤ (d:ℝ)):
   s⁻¹^ 100≤ ε⁻¹^ 10∧ ε^ 4/ 8≤ s^ 20∧
    (ε⁻¹^ 10)^200* (Nat.card Unit:ℝ)* ε⁻¹^ 100≤ (Nat.card (Fin d):ℝ):=by
 obtain ⟨a,p,q,r,t⟩:=b
 have s1:s≤ 1:=r.trans (by norm_num)
 have e1:ε≤ 1:=q.trans (by norm_num)
 refine ⟨?_,?_,?_⟩
 · have g:ε≤ s^ 10:=a.trans (pow_le_pow_of_le_one t.le s1 (by decide))
   calc
    _= ((s^ 10)⁻¹)^10:=by rw [← inv_pow,← pow_mul]
    _≤ _:=pow_le_pow_left₀ (by positivity) (inv_anti₀ p g) _
 · exact (div_le_self (pow_nonneg p.le _) (by norm_num)).trans
    ((pow_le_of_le_one p.le e1 (by decide:(4:ℕ)≠ 0)).trans
     (a.trans (pow_le_pow_of_le_one t.le s1 (by decide))))
 · rw [show Nat.card Unit= 1 by simp,Nat.cast_one,mul_one,Nat.card_fin]
   rw [← pow_mul, ← pow_add]
   exact (pow_le_pow_right₀ ((one_le_inv₀ p).mpr e1) (by decide)).trans dl
set_option maxRecDepth 4096 in
theorem block (k:T.Key):(T.B k).Valid (spec e) (e.eps⁻¹^ 100) where
 match_edge _ _ _:=rfl
 t_pos:=t_pos e
 t_le:=(jumpBounds88 (eps_small e) (l_lower e)).1
 w_pos:=by
  rintro (_|i)
  · exact (spec_ok e).h_pos
  · exact mul_pos (trim40 e) (T.side_pos i)
 C_none _:=rfl
 D_none:=rfl
 w_none:=rfl
 Rx_pos:=over_pos _
 Ry_pos:=over_pos _
 radius_x _ _ hp:=xrad hp
 radius_y _ hp:=yrad hp
 χ_y p hp:=by
  change |(δ e)⁻¹* p none- 1| ≤ h e/ 8
  rw [mul_comm, ← div_eq_mul_inv]
  exact ylevel hp
 vert_y _ hp:=(yhigh hp).trans (mul_le_mul_of_nonneg_right
  (jumpBounds88 (eps_small e) (l_lower e)).2.1 (δ_pos e).le)
 cover_x _ _ _ hp:=⟨_,rfl,xcover hp⟩
 cover_y _ _ _ hp:=⟨_,rfl,ycover hp⟩
 cover_z _ _ _ hp:=⟨_,rfl,zcover hp⟩
 cols:=(jumpBounds88 (eps_small e) (l_lower e)).2.2
 rows _:=by
  change (1-q e)* (Nat.card (Fin (l e)))* (1+t e)^(spec e).axes.card* (1+T.A k)≤
    (Nat.card (Fin (T.rows k)):ℝ)
  simpa [spec] using T.rows_ge k
 fx_cont _ _:=show Continuous (T.fee k) by unfold fee tangent; fun_prop
 fy_cont _ _:=show Continuous (T.dot k) by unfold dot; fun_prop
 fz_cont _ _:=show Continuous (T.fee k) by unfold fee tangent; fun_prop
 score_eq _ _ _ _ _ _ _ _:=T.charge _ _ _
theorem valid:T.cert.Valid (e.eps⁻¹^ 100) where
 range:=T.range_problem
 spec:=spec_ok e
 grouping _ _ _:=Iff.rfl
 block _:=T.block _
 chi _ _ _ _ _ _ _ _ _ _:=⟨rfl,rfl⟩
 select:=by
  intro a b c i j r i' r' j' edge p hp p' _ _ h
  change (T.rowMap ⟨b,r⟩,i')= (T.rowMap ⟨c,r'⟩,i) at edge
  have eq:=T.rowMap.injective (Prod.mk.inj edge).1
  obtain rfl:b= c:=congrArg Sigma.fst eq
  change T.fee a p+ T.dot b p'≤ T.fee b (p+p') at h
  rw [← T.charge b p p',add_le_add_iff_right] at h
  obtain rfl:a= b:=x_select hp b h
  exact ⟨rfl,rfl,heq_of_eq (Prod.mk.inj edge).2.symm,(Sigma.mk.inj eq).2,HEq.rfl⟩
theorem claim (k:T.Key):
  ((1-e.s^30)^2*l e)* (T.tile k).mass≤ (T.B k).claim:=by
 change _≤ Nat.card (Fin (l e))* (Nat.card Unit:ℝ)* dens (I e) (T.Rx k)*
  ∏ i,((1-e.s^40)*T.side i)
 calc
  _= l e* ((1-e.s^30)* ((1-e.s^30)* (T.tile k).mass)):=by ring
  _≤ l e* ((1-e.s^40)^Fintype.card (I e)* (dens (I e) (T.Rx k)* ∏ i,T.side i)):=
   mul_le_mul_of_nonneg_left
    (mul_le_mul (trim e (card_lt e)) (T.tile_mass k).2
     (mul_nonneg (trim30 e).le (T.tile k).mass_pos.le) (pow_nonneg (trim40 e).le _))
    (Nat.cast_nonneg _)
  _= _:=by simp [Finset.prod_mul_distrib]; ring
private theorem losses:
  0≤ 1-10^4*q e∧ 1-e.s^10≤ (1-10^4*q e)*(1-e.s^30)^2:=by
 have u:e.s≤ 1:=e.s_small.trans (by norm_num)
 have v:e.s^10≤ e.s:=by
  simpa only [pow_one] using pow_le_pow_of_le_one e.s_pos.le u (by decide:1≤ 10)
 have r:e.s^20≤ e.s:=by
  simpa only [pow_one] using pow_le_pow_of_le_one e.s_pos.le u (by decide:1≤ 20)
 have h:0≤ 1-10^4*q e:=by
  unfold q
  linarith only [r,e.s_small]
 refine ⟨h,le_trans ?_ (mul_le_mul_of_nonneg_left
  (show 1-2*e.s^30≤ (1-e.s^30)^2 by nlinarith only [sq_nonneg (e.s^30)]) h)⟩
 have a:2*10^4*q e≤ e.s^10:=by
  have z:2*10^4*e.s^10≤ 1:=by linarith only [v,e.s_small]
  have m:=mul_le_mul_of_nonneg_right z (pow_nonneg e.s_pos.le 10)
  rw [mul_assoc,←pow_add,one_mul] at m
  exact m
 have b:4*e.s^30≤ e.s^10:=by
  have z:4*e.s^20≤ 1:=by linarith only [r,e.s_small]
  have m:=mul_le_mul_of_nonneg_right z (pow_nonneg e.s_pos.le 10)
  rw [mul_assoc,←pow_add,one_mul] at m
  exact m
 linarith only [a,b,mul_nonneg (show 0≤ q e by unfold q; positivity) (pow_nonneg e.s_pos.le 30)]
theorem good:Good e T.fuel Z where
 range:=T.range_problem
 act:=by
  refine ⟨T.cert,T.valid, ?_⟩
  have ln:0≤ Real.log 2:=Real.log_nonneg (by norm_num)
  calc
   _≤ ((1-10^4*q e)*(1-e.s^30)^2)* l e* (source e).mass* Real.log 2:=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_right losses.2 (Nat.cast_nonneg _)) (source e).mass_pos.le) ln
   _= (1-10^4*q e)* Real.log 2* (((1-e.s^30)^2*l e)* (source e).mass):=by ring
   _≤ _:=by
    change _≤ (1-10^4*q e)* Real.log 2* ∑ᶠ k,(T.B k).claim
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg losses.1 ln)
    refine (mul_le_mul_of_nonneg_left T.tiles_lower (by positivity)).trans ?_
    rw [Finset.mul_sum,finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun k _=> T.claim k
end Target
theorem exists_good (Z) (T:Target e Z): ∃ Y,Good e Y Z:=⟨_,T.good⟩
end Huge
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
variable {z:FQ.Input}
open Quote Stamp
section
variable (F:Frame) {a b c:Shape F.g}
set_option synthInstance.maxSize 2048 in
def white (a:Shape F.g) (y:Bundle F.C b) (g:b.Hom c):ℝ:=
 bid F y (a:=a) (c:=a.prod c)
  (fun _=> (LinearMap.fst _ _ _).prod (g.comp (LinearMap.snd _ _ _)))
set_option synthInstance.maxSize 2048 in
def predict (d:Dye F a):ℝ:=
 (white F a d.batch d.lock+ white F a d.batch (c:=a.prod d.trap)
  (d.out.prod d.lock))/ 2-
 bid F d.batch (a:=a) (c:=a.prod d.trap) (fun _=>
  ((LinearMap.fst _ _ _)+ d.out.comp (LinearMap.snd _ _ _)).prod
   (d.lock.comp (LinearMap.snd _ _ _)))
end
section
open Filter NSA.ShelfModel NSA.Transfer.Prog
private theorem dataF88.{u,v} {J:NSA.ShelfModel.Stage} {Γ:Type u} {A:Γ→ Type v} {f: ∀ t,A t}
  {e:NSA.Transfer.Prog.Env Γ} {I:NSA.Obj.{v}} {h:NSA.Transfer.Prog.Fits Γ A f e I}
  {s:Sample→ Γ} {T:Sample→ Type v} {y: ∀ i,T i}
  (t:Models J e s) (eq:GermKit.pay J (fun i=> f (s i))= GermKit.pay J y):
  Rep J (NSA.Transfer.Prog.read Γ A f e I h) y:=
 (rep_read _ _ _ _ _ h _ t).trans eq
private theorem realF88.{u} {J:NSA.ShelfModel.Stage} {Γ:Type u} {f:Γ→ ℝ}
  {e:NSA.Transfer.Prog.Env Γ} {s:Sample→ Γ} {y:Sample→ ℝ}
  (t:Models J e s) (eq:(fun i=> f (s i))= y):
  Rep J (NSA.Transfer.Prog.read Γ (fun _=> ℝ) f e (fixed ℝ)
    (fits Γ (fun _=> ℝ) f e (fixed ℝ) s t (rep_std J ℝ))) y:=by
 subst y
 exact rep_read Γ (fun _=> ℝ) f e (fixed ℝ)
  (fits Γ (fun _=> ℝ) f e (fixed ℝ) s t (rep_std J ℝ)) s t
private theorem typeF88.{u,v} {J:NSA.ShelfModel.Stage} {Γ:Type u} {A:Γ→ Type v} {e:NSA.Transfer.Prog.Env Γ}
  {s:Sample→ Γ} {T:Sample→ Type v}
  (t:Models J e s) (eq:(fun i=> A (s i))= T):Rep J (readType Γ A e) T:=by
 subst T
 exact rep_readType _ _ _ _ t
end
private lemma constant88 {A:NSA.Obj.{0}} {B:NSA.Obj.{0}} (y:B):
  opack (fun _:A=> y)= iconst A y:=
 arr_ext fun x=> (ipack_apply_of_internal (isInternal_const A y) x).trans (iconst_apply ..).symm
open NSA.ShelfModel in
private theorem repPack88 {j:Stage} {A:NSA.Obj.{0}} {a:Sample→ Type}
  (ha:Rep j A a) {B:NSA.Obj.{0}} {b:Sample→ Type} (hb:Rep j B b)
  {y:B} {u: ∀ i,b i} (hu:Rep j y u):
  Rep j (opack (fun _:A=> y)) (fun i=> fun _:a i=> u i):=by
 rw [constant88]
 exact rep_iconst ha hb hu
open NSA.Transfer.Prog in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2300000 in
theorem prediction (m:Mill z) (r:Pool z):r.Prediction m:=by
 have:=r.small
 refine ⟨(Transfer.Prog.read ((_:PUnit.{1})× Frame) (fun ρ=> (x:Shape (ρ.2).g)→ Dye (ρ.2) x→ ℝ) (fun ρ x=> predict (ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ=> Frame) (fixed Frame) Transfer.Prog.empty
  (z.2)) (Transfer.Prog.readType ((_:PUnit.{1})× Frame) (fun ρ=> (B:Shape (ρ.2).g)→ Dye (ρ.2) B→ ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ=> Frame) (fixed Frame) Transfer.Prog.empty (z.2))) (by
          (
           have q8:=fun (q1:ShelfModel.Stage)=> have q6:=(fun (q2:ShelfModel.Sample→ Frame) (q3:Rep q1 z.f q2)=> have q4:=(Transfer.Prog.models_push _ (fun ρ=> Frame) (fixed Frame) _ z.f _ q2
            (@Transfer.Prog.models_empty q1) q3:); have q5:=(Transfer.Prog.fits _ (fun ρ=> (x:Shape ρ.2.g)→ Dye ρ.2 x→ ℝ) (fun ρ x=> predict ρ.2) _ (Transfer.Prog.readType ((_:PUnit.{1})× Frame) (fun ρ=>
            (B:Shape ρ.2.g)→ Dye ρ.2 B→ ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ=> Frame) (fixed Frame) Transfer.Prog.empty z.f)) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ q4):); (Transfer.doneBase q1 _ q5:):);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q6:)
           exact Transfer.doneClose _ _ q8))), ?_⟩
 intro B d v
 let f:(NSA.Arr (z.Ω) (z.Map d.src B)):=opack (fun _=> d.out)
 let g:(NSA.Arr (z.Ω) (z.Map d.src d.trap)):=opack (fun _=> d.lock)
 have vv:v= ink d.batch f g:=by
  obtain ⟨t,F,rF⟩:=exists_rep_hy z.f
  have rg:Rep t z.g (fun i=> (F i).g):=Lift.rep_map (fun d:Frame=> d.g) rF
  have rs:Rep t z.shapes (fun i=> Shape (F i).g):=by
   apply typeF88
   · solve_by_elim only [models_push,models_empty,rg,rF]
   · rfl
  obtain ⟨e,a,ra⟩:=rs.exists_rep B.val
  obtain ⟨u,b,rb⟩:=(rs.reidx e).exists_rep d.src.val
  obtain ⟨p,c,rc⟩:=((rs.reidx e).reidx u).exists_rep d.trap.val
  have q:=((rF.reidx e).reidx u).reidx p
  have qg:=((rg.reidx e).reidx u).reidx p
  have qs:=((rs.reidx e).reidx u).reidx p
  have qa:=(ra.reidx u).reidx p
  have qb:=rb.reidx p
  have ro:Rep p.stage (z.Ore d.src) (fun i=> Bundle (F (e (u (p i)))).C (b (p i))):=by
   apply typeF88
   · solve_by_elim (maxDepth:=20) only [models_push,models_empty,q,qb,qg,qs,rep_readType]
   · rfl
  have rm:Rep p.stage (z.Map d.src B) (fun i=> Shape.Hom (b (p i)) (a (u (p i)))):=by
   apply typeF88
   · solve_by_elim (maxDepth:=20) only [models_push,models_empty,q,qb,qa,qg,qs,rep_readType]
   · rfl
  have rl:Rep p.stage (z.Map d.src d.trap) (fun i=> Shape.Hom (b (p i)) (c i)):=by
   apply typeF88
   · solve_by_elim (maxDepth:=20) only [models_push,models_empty,q,qb,rc,qg,qs,rep_readType]
   · rfl
  obtain ⟨j,x,rx⟩:=ro.exists_rep d.batch
  obtain ⟨k,y,ry⟩:=(rm.reidx j).exists_rep d.out
  obtain ⟨n,w,rw'⟩:=((rl.reidx j).reidx k).exists_rep d.lock
  have frame:=((q.reidx j).reidx k).reidx n
  have grid:=((qg.reidx j).reidx k).reidx n
  have shapes:=((qs.reidx j).reidx k).reidx n
  have hA:=((qa.reidx j).reidx k).reidx n
  have hB:=((qb.reidx j).reidx k).reidx n
  have hC:=((rc.reidx j).reidx k).reidx n
  have batch:=(rx.reidx k).reidx n
  have outlet:=ry.reidx n
  let price:=fun i=> predict (F (e (u (p (j (k (n i)))))))
   (a:=a (u (p (j (k (n i)))))) ⟨b (p (j (k (n i)))),x (k (n i)),c (j (k (n i))),y (n i),w i⟩
  have lift:Rep n.stage v price:=by
   apply dataF88
   · solve_by_elim (maxDepth:=72) only [models_push,models_empty,frame,grid,shapes,
       hA,hB,hC,batch,outlet,rw',rep_read,rep_readType,rep_std]
   · rfl
  let aa:=fun i=> a (u (p (j (k (n i)))))
  let bb:=fun i=> b (p (j (k (n i))))
  let cc:=fun i=> c (j (k (n i)))
  let ff:=fun i=> F (e (u (p (j (k (n i))))))
  let ab:=fun i=> Shape.prod (aa i) (bb i)
  let ac:=fun i=> Shape.prod (aa i) (cc i)
  let aac:=fun i=> Shape.prod (aa i) (ac i)
  let ab' :=z.pair B d.src
  let ac' :=z.pair B d.trap
  let aac' :=z.pair B ac'
  let pr:=Knobs.fst (K:=z.knobs) B d.src
  let sc:=Knobs.snd (K:=z.knobs) B d.src
  let one:=Knobs.id (K:=z.knobs) B
  let ls:=Knobs.Arr.comp (K:=z.knobs) d.lock sc
  let os:=Knobs.Arr.comp (K:=z.knobs) d.out sc
  let fs:=Knobs.Arr.comp (K:=z.knobs) one pr
  let xx:=Knobs.Arr.pair (K:=z.knobs) d.out d.lock
  let xs:=Knobs.Arr.comp (K:=z.knobs) xx sc
  have rab:Rep n.stage (ab'.val) (fun i=> ab i):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,hA,hB]
   · rfl
  have rac:Rep n.stage (ac'.val) (fun i=> ac i):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,hA,hC]
   · rfl
  have raac:Rep n.stage (aac'.val) (fun i=> aac i):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,hA,rac]
   · rfl
  have rpr:Rep n.stage (pr) (fun i=> (LinearMap.fst _ _ _:Shape.Hom (ab i) (aa i))):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,hA,hB]
   · rfl
  have rsc:Rep n.stage (sc) (fun i=> (LinearMap.snd _ _ _:Shape.Hom (ab i) (bb i))):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,hA,hB]
   · rfl
  have rone:Rep n.stage (one) (fun i=> (LinearMap.id:Shape.Hom (aa i) (aa i))):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,hA]
   · rfl
  have rls:Rep n.stage (ls) (fun i=> ((w i).comp (LinearMap.snd _ _ _):Shape.Hom (ab i) (cc i))):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,rab,hB,hC,rw',rsc]
   · rfl
  have ros:Rep n.stage (os) (fun i=> ((y (n i)).comp (LinearMap.snd _ _ _):Shape.Hom (ab i) (aa i))):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,rab,hB,hA,outlet,rsc]
   · rfl
  have rfs:Rep n.stage (fs) (fun i=> (LinearMap.fst _ _ _:Shape.Hom (ab i) (aa i))):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,rab,hA,rone,rpr]
   · rfl
  have rxx:Rep n.stage (xx) (fun i=> (y (n i)).prod (w i)):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,hB,hA,hC,outlet,rw']
   · rfl
  have rxs:Rep n.stage (xs) (fun i=> (((y (n i)).prod (w i)).comp (LinearMap.snd _ _ _):Shape.Hom (ab i) (ac i))):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,rab,hB,rac,rxx,rsc]
   · rfl
  have rpl:Rep n.stage (pr+ os) (fun i=> (LinearMap.fst _ _ _+ (y (n i)).comp (LinearMap.snd _ _ _):Shape.Hom (ab i) (aa i))):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,rab,hA,rpr,ros]
   · rfl
  have rt:Rep n.stage (Knobs.Arr.pair (K:=z.knobs) fs ls) (fun i=> ((LinearMap.fst _ _ _:Shape.Hom (ab i) (aa i))).prod ((w i).comp (LinearMap.snd _ _ _))):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,rab,hA,hC,rfs,rls]
   · rfl
  have ru:Rep n.stage (Knobs.Arr.pair (K:=z.knobs) fs xs) (fun i=> ((LinearMap.fst _ _ _:Shape.Hom (ab i) (aa i))).prod (((y (n i)).prod (w i)).comp (LinearMap.snd _ _ _))):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,rab,hA,rac,rfs,rxs]
   · rfl
  have rv:Rep n.stage (throwMap (kx:=z.sig) d.out d.lock) (fun i=> ((LinearMap.fst _ _ _+ (y (n i)).comp (LinearMap.snd _ _ _):Shape.Hom (ab i) (aa i))).prod ((w i).comp (LinearMap.snd _ _ _))):=by
   apply dataF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,rab,hA,hC,rpl,rls]
   · rfl
  have rroll:Rep n.stage (z.Ω) (fun i=> (ff i).roll.Ω):=by
   apply typeF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,grid]
   · rfl
  have rt1:Rep n.stage (z.Map ab' ac') (fun i=> Shape.Hom (ab i) (ac i)):=by
   apply typeF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,rab,rac]
   · rfl
  have rt2:Rep n.stage (z.Map ab' aac') (fun i=> Shape.Hom (ab i) (aac i)):=by
   apply typeF88
   · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,rab,raac]
   · rfl
  have t1:=repPack88 rroll rt1 rt
  have t2:=repPack88 rroll rt2 ru
  have t3:=repPack88 rroll rt1 rv
  have joined (i:z.Ω):joint f g i= xx:=by
   have e:(fun j=> Knobs.Arr.pair (K:=z.knobs) (f j) (g j))= fun _:z.Ω=> xx:=by
     funext a
     rw [show f a= d.out from ipack_apply_of_internal (isInternal_const _ d.out) a,
       show g a= d.lock from ipack_apply_of_internal (isInternal_const _ d.lock) a]
   unfold joint
   rw [e]
   exact ipack_apply_of_internal (isInternal_const _ xx) i
  have cost:Rep n.stage (ink d.batch f g) price:=by
   simp only [ink,blank,test,joined]
   simp only [f,g,constant88,iconst_apply]
   unfold price predict white
   refine ps (pd (pa ?_ ?_) (rep_std _ (2:ℝ))) ?_
   · apply realF88
     · apply models_push
       · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,hA,hB,rac,batch]
       · exact t1
     · rfl
   · apply realF88
     · apply models_push
       · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,hA,hB,raac,batch]
       · exact t2
     · rfl
   · apply realF88
     · apply models_push
       · solve_by_elim (maxDepth:=22) only [models_push,models_empty,frame,hA,hB,rac,batch]
       · exact t3
     · rfl
  exact (lift.eq_iff cost).mpr (Filter.Eventually.of_forall fun _=> rfl)
 rw [vv]
 have he:Eligible d.batch r:=d.allowed
 obtain ⟨sm,ok⟩:=aware d.batch f g m r d.fine he
 have e:mist d.batch f g m= fun _=> d.read m:=by
  funext i
  rw [mist,show f i= d.out from ipack_apply_of_internal (isInternal_const _ d.out) i,
   show g i= d.lock from ipack_apply_of_internal (isInternal_const _ d.lock) i]
  rfl
 rw [e] at ok
 obtain ⟨W,hW⟩:=ok.lower
 rw [meanRoll_const,Zone.travel_comm] at hW
 exact ⟨sm,(m.ht_change (d.read m) W).trans hW,
  by simpa [meanRoll_const] using ok.upper (d.read m)⟩
end OAI.NumberTheory.EllipticRank.Flux
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
section
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z' :C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom (X) (Y))} {f' :(HX.Hom (X') (Y'))}
set_option synthInstance.maxSize 2048 in
theorem Frames.rank_stripe (h:Frames r L U)
  (zero: ∀ {x:X.El ⊤} {x'},Match r x x'→ f x= 0→ f' x'= 0):
  f'.rank≤ U.leak f.ker- L.leak f.ker:=by
 have i:r.down f.ker≤ f'.ker:=by
  rw [Sub.le_iff]
  intro _ a
  obtain ⟨_,k,m⟩:=mem_down.mp a
  exact Hom.mem_ker.mpr (zero m (Hom.mem_ker.mp k))
 rw [← h.cost]
 unfold Hom.rank
 linarith [Sub.dim_mono i,f'.dim_ker_add_range]
end
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
set_option synthInstance.maxSize 2048 in
theorem current {s p} (hs:z.Live s) (hp:z.Has p) {I:NSA.Obj.{0}} [z.G.Small I]
  {t:I→ Slot} {A:I→ z.localMat p}
  (lt:Legal t) (la:Legal A) (le: ∀ i,t i≤ s)
  (f: ∀ i,z.Flies s p .canon .canon (A i)):
  @Plates.fluency _ b.paper s p I ‹_› t A≤
    b.spread (Hom.pi (fun i=> z.rayCanon s p (t i) (A i))).ker:=by
 refine (b.fy hs hp .canon).rank_stripe ?_
 intro x x' m k
 have ley (u:Plates false):Legal (fun i=> u.Y (t i) p Mode.canon):=
  legal_fun fun J _ v=> ((u.legal_Y.map (lt.map v)).app (legal_auto p J)).app (legal_auto Mode.canon J)
 have lz:Legal (fun i=> z.Y (t i) p Mode.canon):=
  legal_fun fun J _ v=> ((z.legal_Y.map (lt.map v)).app (legal_auto p J)).app (legal_auto Mode.canon J)
 have lm:Legal (fun i=> z.rayCanon s p (t i) (A i)):=
  legal_fun fun J _ v=> ((((z.legal_rayCanon.map (legal_auto s J)).app (legal_auto p J)).app (lt.map v)).app (la.map v))
 have lr:Legal (fun i=> b.paper.rayCanon s p (t i) (A i)):=
  legal_fun fun J _ v=> ((((b.paper.legal_rayCanon.map (legal_auto s J)).app (legal_auto p J)).app (lt.map v)).app (la.map v))
 letI:b.paper.G.Small I:=(inferInstance:z.G.Small I)
 apply El.pi_ext
 intro i
 erw [Hom.eval_pi (ley b.paper) lr,El.eval_zero]
 have d:=b.paper.valid_canon
 have e:=(b.sends_resY hs hp (le i) d).comp (b.sends_fly hs hp d d (f i))
 apply e.target.eq (e.sends m)
 erw [← Plates.rayCanon, ← Hom.eval_pi (f:=fun i=> z.rayCanon s p (t i) (A i)) (i:=i) lz lm,k,El.eval_zero]
 exact Match.zero
set_option synthInstance.maxSize 2048 in
theorem fill:
   ∃ c d:Span z,z.unit= b.amount+ c.amount+ d.amount∧
    ∀ {s p} {Y:z.H.Obj} (f:(HX.Hom (z.Y s p .canon) (Y))),
     b.spread f.ker+ c.spread f.ker+ d.spread f.ker≤ f.rank:=by
 obtain ⟨V,v,all⟩:=Rooted.top (z:=z)
 refine ⟨⟨⊥,b.L,bot_le,z.empty_sync,b.syncL⟩,⟨b.U,V,all _,b.syncU,v⟩,?_,?_⟩
 · have t:z.restrict V 1= ⊤ :=by
    apply top_unique
    rw [← Sub.zone_le,z.zone_restrict]
    exact le_inf (all _) le_rfl
   have w:z.mass V= z.unit:=by
    rw [Sheets.mass,t,Sub.dim_top,z.dim_V_mass (x:=1) ⟨zero_le_one,z.d.mod_one⟩,Scale.res_one,mul_one]
   simp only [amount,z.mass_bottom,w]
   ring
 intro s p Y f
 have i:=Sub.leak_mono_left (show z.knot V s p .canon≤ ⊤ from le_top) f.ker
 rw [Sub.top_leak] at i
 simp only [spread,Hom.rank]
 linarith [Sub.leak_nonneg (z.knot ⊥ s p .canon) f.ker,f.dim_ker_add_range]
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Plates
variable (z:Plates true)
variable {X Y Z:z.C.Obj}
set_option synthInstance.maxSize 2048 in
theorem spell_rule {f:(HX.Hom (X) (Y))} (p:Spell f) (U:X.Sub) (V:Y.Sub):
  z.height (U⊓ f.preimage V).zone+ z.height (f.image U⊔ V).zone≤
   z.height U.zone+ z.height V.zone:=by
 obtain ⟨u,h,rfl⟩:=p
 rw [Sub.zone_inf,Sub.zone_sup,h.zone_image,h.zone_preimage]
 have e:U.zone⊓ X.num.whereIn u V.zone= U.zone.whereIn u V.zone:=by
  apply Zone.ext
  intro x
  simp
  exact fun hx _=> U.hi hx
 rw [sup_assoc,sup_eq_right.mpr V.lo,e]
 exact z.Q.ht_whereIn_plain ..
set_option synthInstance.maxSize 2048 in
theorem segment_rule {f:(HX.Hom (X) (Z))} {g:(HX.Hom (Y) (Z))} {i:(HX.Hom (X) (Y))}
  (p:Spell i) (e:g.comp i= f) {L U:Z.Sub} (h:L≤ U)
  {B:X.Sub} (r:f.image B= U):
  z.height (f.preimage L⊓ B).zone- z.height B.zone≤
    z.height (g.preimage L).zone- z.height (g.preimage U).zone:=by
 have gen:i.image B⊔ g.preimage L= g.preimage U:=by
  refine le_antisymm (sup_le ?_ (g.preimage_mono h)) ?_
  · rw [← Hom.image_le,← Hom.image_comp,e,r]
  · rw [← r,← e,Hom.image_comp,Hom.preimage_image,sup_comm g.ker]
    exact sup_le_sup le_rfl (g.ker_le_preimage _)
 have s:=z.spell_rule p B (g.preimage L)
 rw [gen, ← Hom.preimage_comp,e,inf_comm] at s
 linarith
set_option synthInstance.maxSize 2048 in
theorem columns_rule {f:(HX.Hom (X) (Z))} {g:(HX.Hom (X) (Z))} {i:(HX.Hom (X) (X))}
  (p:Spell i) (e:g.comp i= f) (r:f.Surjective) {L U:Z.Sub}
  (w:Z.Sub) (h:w≤ L):
  z.height (g.preimage L).zone- z.height (g.preimage U).zone≤
   z.height (f.preimage L).zone- z.height (f.preimage U).zone+
   (z.height (g.preimage w).zone- z.height (f.preimage w).zone):=by
 have a:=z.segment_rule p e h (r.image_preimage L)
 rw [inf_eq_left.mpr (f.preimage_mono h)] at a
 have b:=z.segment_rule p e (le_top (a:=U)) (r.image_preimage _)
 rw [Hom.preimage_top,Hom.preimage_top,inf_top_eq] at b
 linarith
variable [z.G.Small Quota]
variable (c:Quote) (f:z.Cart)
set_option synthInstance.maxSize 2048 in
abbrev emitCart:=z.emitCols c.s c.x c.y f
set_option synthInstance.maxSize 2048 in
theorem emitCart_last:
  (z.emitCart c f).comp (Hom.inr ..)= z.ev c.s c.y:=by
 apply Hom.ext; intro
 simp [emitCart,emitCols]
set_option synthInstance.maxSize 2048 in
theorem emitCart_surj [Rooted z] (hs:z.Live c.s) (hy:z.Wide c.y):
  (z.emitCart c f).Surjective:=by
 intro _ x
 obtain ⟨y,rfl⟩:=z.ev_surj hs hy.width (AlmostLE.of_le (hs.lt.le.trans hy.2)) x
 rw [← z.emitCart_last c f]
 exact ⟨_,(Hom.comp_apply ..).symm⟩
end Plates
namespace Span
variable {z:Plates true} [z.G.Small Quota] [Rooted z] (b:Span z)
set_option synthInstance.maxSize 2048 in
theorem guard_cart {c:Quote} (hs:z.Live c.s) (hy:z.Wide c.y) (f:z.Cart):
  z.height (b.guard c.s c.y).zone≤ z.costCart c f b.L- z.costCart c f b.U:=by
 have s:=z.segment_rule (Spell.ofDesc (Descends.inr ..)) (z.emitCart_last c f)
  (z.restrict_mono b.le _) (b.syncU.ev_eq hs hy.width (AlmostLE.of_le (hs.lt.le.trans hy.2)))
 rw [b.syncU.flat_restrict,sub_zero] at s
 exact s
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
variable (g:GridAction z.toSheets) (h:b.Grid g)
set_option synthInstance.maxSize 2048 in
def grid (g:GridAction z.toSheets) (h:b.Grid g):GridAction b.sheets where
 strut:=g.strut
 legal_strut:=g.legal_strut
 strut_one:=g.strut_one
 strut_add:=g.strut_add
 strut_mul:=g.strut_mul
 strut_track:=g.strut_track
 den_img M:=(h M).1
 image_strut {M x y u} cheap hx hy cov:=by
  rw [(b.ax (b.slim hx)).hi,(b.ax (b.slim hy)).hi,z.zone_restrict,z.zone_restrict]
  intro _ _ t
  obtain ⟨_,s,rfl⟩:=Zone.mem_image.mp t
  obtain ⟨_,i,_,d,rfl⟩:=Zone.mem_sup.mp s
  obtain ⟨j,k⟩:=Zone.mem_inf.mp i
  erw [act_add]
  exact Zone.mem_sup.mpr ⟨_,Zone.mem_inf.mpr
   ⟨(h M).2 (Zone.act_mem_image _ j),
     g.image_strut cheap (b.width hx) (b.width hy) (b.near_le cov) (Zone.act_mem_image _ k)⟩,
   _,(h M).1 (Zone.act_mem_image _ d),rfl⟩
set_option synthInstance.maxSize 2048 in
theorem bounded {W} (l:RadixSync g W b.L) (u:RadixSync g W b.U):
  Bounded b.paper (b.grid g h) W b.U where
 v_le _:=sup_le inf_le_left b.le
 zero:=u.ht
 den_track:=l.track
 top_track:=u.track
 top_strut:=u.strut
 dimension:=by
  change b.U.dim- b.L.dim= b.amount* z.G.res W
  erw [u.dim,l.dim,amount, ← mul_sub,mul_comm]
section
variable {T} (s:Sync z T) (l:b.L≤ T) (u:T≤ b.U)
include l u
set_option synthInstance.maxSize 2048 in
theorem zone_stripe {x} (hx:b.paper.Width x):
  (b.paper.restrict T x).zone= (z.restrict T x).zone⊔ b.L:=by
 rw [b.paper.zone_restrict_of l]
 change T⊓ b.sheets.v x= _
 rw [(b.ax (b.slim hx)).hi,z.zone_restrict,z.zone_restrict]
 change T⊓ (b.U⊓ z.v x⊔ b.L)= _
 rw [← inf_sup_assoc_of_le _ l,← inf_assoc,inf_eq_left.mpr u]
set_option synthInstance.maxSize 2048 in
theorem stripe {x} (hx:b.paper.Width x):
  b.paper.restrict T x= (b.rx x).down (z.restrict T x):=by
 apply Sub.zone_injective
 rw [b.zone_stripe l u hx]
 exact ((b.ax (b.slim hx)).down_zone _).trans (by
  rw [inf_eq_right.mpr (Sub.zone_le.mpr (z.restrict_mono u x))]; rfl) |>.symm
set_option synthInstance.maxSize 2048 in
theorem stripe_dim {x} (hx:b.paper.Width x):
  (b.paper.restrict T x).dim= (z.restrict T x).dim- (z.restrict b.L x).dim:=by
 rw [b.stripe l u hx]
 exact ((b.fx (b.slim hx)).dim_down _).trans (by
  rw [inf_eq_left.mpr (z.restrict_mono u x),inf_eq_right.mpr (z.restrict_mono l x)])
set_option synthInstance.maxSize 2048 in
theorem stripe_mass:b.paper.mass T= z.mass T- z.mass b.L:=
 b.stripe_dim l u (x:=1) ⟨zero_le_one,b.paper.d.mod_one⟩
include s
set_option synthInstance.maxSize 2048 in
theorem stripe₂ {x p} (hx:b.paper.Width x) (hp:z.Has p):
  b.paper.onDouble p (b.paper.restrict T x)= (b.rf₂ x p).down (z.bind₂ T p x):=by
 have fl:z.height (z.restrict T x).zone= 0:=by
  rw [z.zone_restrict]
  exact z.Q.ht_zero_inf s.ht (z.ht_v x)
 apply Sub.zone_injective
 rw [b.paper.zone_onDouble,b.zone_stripe l u hx]
 exact (z.Q.red_sup fl b.syncL.ht hp).trans <| Eq.symm <|
  ((b.af₂ (b.slim hx) hp).down_zone _).trans (by
   rw [inf_eq_right.mpr (Sub.zone_le.mpr (z.bind₂_mono u p x)),
    Plates.bind₂,z.zone_onDouble]; rfl)
set_option synthInstance.maxSize 2048 in
theorem stripe_vy {x p} (hx:b.paper.Width x) (hp:z.Has p):
  b.paper.onMiddle p (b.paper.restrict T x)= (b.rf x p).down (z.bind T p x):=by
 rw [Plates.onMiddle,b.stripe₂ s l u hx hp]
 exact (b.slice (b.slim hx) hp).2.drip_down (b.ff₂ (b.slim hx) hp)
  (z.bind₂_mono l p x) (z.bind₂_mono u p x)
end
set_option synthInstance.maxSize 2048 in
theorem cuts {W T} (s:RadixSync g W T) (l:b.L≤ T) (u:T≤ b.U):
  GoodCut b.paper (b.grid g h) T where
 den_le:=l
 ht:=s.ht
 track:=s.track
 strut:=s.strut
 dim_restrict hx:=by
  rw [b.stripe_dim l u hx,b.stripe_mass l u,s.dim_restrict (b.width hx),
   b.syncL.dim_restrict (b.width hx),← sub_mul]
  rfl
 ev hs hx:=by
  rw [b.stripe l u hx,b.stripe l u hs.mu]
  exact le_trans ((b.sends_ev hs hx).down_le _) (down_mono _ (s.ev hs (b.width hx)))
 br hs a:=by
  rw [b.stripe l u hs.mu]
  exact le_trans ((b.sends_br hs a).down_le _) (down_mono _ (s.br hs (b.cheapB a)))
 ey_image_dim {t p x} hs hp hx:=by
  have live:z.Live t:=hs
  have good:z.Has p:=hp
  have wide:=b.wide hx
  let d:=z.u.mid (z.u.mid z.basic)
  have ud:z.u< d:=z.gaps_slotCap.2.1
  have md:d.Mod t.t:=by
   refine Grow.trans (Grow.of_abs_le ?_) (show d.Mod z.slotCap from le_refl d)
   rw [abs_of_pos t.t_pos,abs_of_pos (one_pos.trans z.gaps_slotCap.1)]
   exact live.2.2
  have mt:=md.mul ((z.on_p _ good).mono ud.le)
  have bound:t.t* p.log≤ z.floorWide:=by
   apply le_of_not_gt
   intro h
   apply z.gaps_slotCap.2.2
   refine Grow.trans (Grow.of_abs_le ?_) mt
   have a:=one_pos.trans z.gaps_floorWide.1
   rw [abs_of_pos a,abs_of_pos (a.trans h)]
   exact h.le
  erw [b.stripe_mass l u,b.stripe_vy s.toSync l u hx.width hp,
   (b.sends_ey hs hp hx.width).image_down (b.ff (b.slim hx.width) hp) (z.bind_mono u p x),
   s.ey_eq live good wide.width (AlmostLE.of_le (bound.trans wide.2))]
  exact ((b.fy hs hp .canon).dim_down _).trans (by
   rw [inf_eq_left.mpr (z.knot_mono u ..),inf_eq_right.mpr (z.knot_mono l ..),
    (s.free_knot live good _).dim,(b.syncL.free_knot live good _).dim,← mul_sub,← sub_mul]; rfl)
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S A B C K:Type} {W:Finset S→ ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
namespace Device
variable [CommRing A] [Algebra K A]
abbrev flat (L:A→ₗ[K] K):Reader S K A:=pure L
lemma bill_flat (L:A→ₗ[K] K) (D:Device S A):
  bill P (flat L) D= (D.map L).price P:=by
 unfold bill
 refine price_eq P (.punitProd _) (fun _ _ _ h=> h.2)
  (fun _=> rfl) (fun _=> zero_add _)
variable {P}
lemma Le.price {D E:Device S K} (h:Le P D E):D.price P≤ E.price P:=by
 have:=h.test (flat LinearMap.id)
 rw [bill_flat,bill_flat] at this
 exact this
lemma Same.price {D E:Device S K} (h:Same P D E):D.price P= E.price P:=
 h.le.price.antisymm h.ge.price
variable (P)
structure Scalar (D:Device S A) (c:EReal):Prop where
 bill: ∀ R,Device.bill P R D= Device.bill P R (pure 1)+ c
lemma scalar_one:Scalar P (pure (1:A)) 0:=
 ⟨fun _=> (add_zero _).symm⟩
lemma scalar_map (D:Device S K):
   Scalar P (D.map (algebraMap K A)) (D.price P):=by
 refine ⟨fun R=> ?_⟩
 unfold bill
 rw [← price_prod]
 let e:(R.X× D.X)≃ (R.X× Unit)× D.X:=
   Equiv.prodCongr (Equiv.prodPUnit _).symm (.refl _)
 refine price_eq P e (fun _ _ _ h=> ⟨⟨h.1,trivial⟩,h.2⟩) ?_ ?_
 · rintro ⟨i,x⟩
   change R.val i (algebraMap K A (D.val x))= R.val i 1* D.val x
   simpa [Algebra.smul_def,mul_comm] using map_smul (R.val i) (D.val x) (1:A)
 · rintro ⟨i,x⟩
   exact (congrArg (· + D.w x) (add_zero (R.w i))).symm
variable {P} {D E:Device S A} {a b:EReal}
lemma Scalar.right (h:Scalar P D a) (R) (E:Device S A):
  Device.bill P R (E.prod D)= Device.bill P R E+ a:=by
 rw [bill_prod,h.bill, ← bill_prod,(prod_one ..).test]
lemma Scalar.left (h:Scalar P D a) (R) (E:Device S A):
  Device.bill P R (D.prod E)= Device.bill P R E+ a:=by
 rw [(prod_comm ..).test,h.right]
lemma Scalar.prod (h:Scalar P D a) (i:Scalar P E b):
  Scalar P (D.prod E) (a+b):=by
 exact ⟨fun _=> by rw [i.right,h.bill,add_assoc]⟩
lemma Scalar.same (h:Scalar P D a) (i:Same P D E):Scalar P E a:=
 ⟨fun _=> by rw [← i.test,h.bill]⟩
lemma Scalar.map [CommRing B] [Algebra K B] (h:Scalar P D a) (f:A→ₐ[K] B):
  Scalar P (D.map f) a:=by
 refine ⟨fun R=> ?_⟩
 rw [← (show Same P ((pure 1).map f) (pure 1) from
  same_equiv (.refl _) (fun _ _ _ h=> h) (fun _=> map_one f) (fun _=> rfl)).test]
 exact h.bill (R.map fun l=> l.comp f.toLinearMap)
end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} {X Y Z:Cabin P}
variable [IsGalois ℚ K]
set_option synthInstance.maxSize 2048 in
lemma frob_power (v:FinEmb K p) (k:ℕ):
  ∀ x, ‖v x‖ ≤ 1→ ‖v ((frobeniusAt v^ k) x)- v x^ p.val^ k‖ < 1:=by
 rw [← padAV_smul_pow _ _ _ (pow_ne_zero _ p.property.ne_zero)]
 intro x; rw [← Ideal.Quotient.eq,map_pow]; exact pad_frob_iter _ _ _
set_option synthInstance.maxSize 2048 in
lemma collide_val {α:Type} {a b:Gal(K/ℚ)→ α} {k:ℕ} {i j:Node K J}
  (h:j.1.val= i.1.val+ k)
  (cb: ∀ g σ,IsInertia v g→ b (g*σ)= b σ)
  (e: ∀ σ,a σ= b (frobeniusAt v^ k* σ))
  (c:0< P.c i j):a i.2= b j.2:=by
 have m:IsInertia v (frobeniusAt v^ k* i.2* j.2⁻¹):=by
  intro x hx
  let y:=j.2.symm x
  have t:j.2 y= x:=by simp [y]
  have l: ‖v (i.2 y)‖ ≤ 1:=by rwa [← P.c_norm c,t]
  have r:=P.c_residue c k h y l
  rw [t,norm_sub_rev] at r
  change ‖v ((frobeniusAt v^ k) (i.2 y))- v x‖ < 1
  rw [← sub_add_sub_cancel _ (v (i.2 y)^ p.val^ k)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (frob_power v k _ l) r)
 rw [e, ← cb _ j.2 m,inv_mul_cancel_right]
variable [PrismAPI]
variable {ι:Type} [Fintype ι]
set_option synthInstance.maxSize 2048 in
lemma common {a b:Gal(K/ℚ)→ Matrix ι ι K} {k:ℕ}
  (h:X.m= 0∧ Y.m= 0∨ X.j≠ Y.j∧ Y.j.val= X.j.val+ k)
  (ia: ∀ (σ:Gal(K/ℚ)) i j, ‖v (σ (a σ i j))‖ ≤ 1)
  (ib: ∀ (σ:Gal(K/ℚ)) i j, ‖v (σ (b σ i j))‖ ≤ 1)
  (ca: ∀ g σ,IsInertia v g→ a (g*σ)= a σ)
  (cb: ∀ g σ,IsInertia v g→ b (g*σ)= b σ)
  (e: ∀ σ,a σ= b (frobeniusAt v^ k* σ)):
  ∃ r,X.Letter r a∧ Y.Letter r b∧ lanes ι P.O≤ (lanes ι P.O).comap r:=by
 have point (i j:ι):
    ∃ t:P.T,P.Represents X.j X.m (P.ι t) (fun σ=> a σ i j)∧
      P.Represents Y.j Y.m (P.ι t) (fun σ=> b σ i j):=by
  rcases h with ⟨x,y⟩|⟨ne,w⟩
  · rw [x,y]
    refine ⟨0,fun σ=> ?_,fun σ=> ?_⟩<;> rw [B,pow_zero,atX_one,atX_one]
  let g:Gal(K/ℚ)⊕ Gal(K/ℚ)→ Node K J:=
    Sum.elim (fun σ=> (X.j,σ)) (fun σ=> (Y.j,σ))
  have inj:Function.Injective g:=by
    rintro (σ|σ) (τ|τ)<;> simp [g,ne,Ne.symm ne]
  have co (u v) (c:0< P.c (g u) (g v)):Sum.elim a b u= Sum.elim a b v:=by
    rcases u with σ|σ<;> rcases v with τ|τ
    · exact collide_val (k:=0) (a:=a) (by simp [g]) ca (by simp) c
    · exact collide_val (k:=k) (by simpa [g]) cb e c
    · rw [P.c_symm] at c; exact (collide_val (k:=k) (by simpa [g]) cb e c).symm
    · exact collide_val (k:=0) (a:=b) (by simp [g]) cb (by simp) c
  obtain ⟨t,q⟩:=P.interpolate (s:=Finset.univ) (y:=fun u=> Sum.elim a b u i j)
    inj.injOn (by rintro (σ|σ) _; exact ia ..; exact ib ..)
    (fun u _ v _ c=> by rw [co u v c])
    (Sum.elim (fun _=> X.m) (fun _=> Y.m))
  exact ⟨t,fun σ=> q (.inl σ) (by simp),fun σ=> q (.inr σ) (by simp)⟩
 choose t x y using point
 let A:=Matrix.of (fun i j=> P.ι (t i j))
 exact ⟨penNib A,⟨A,rfl,x⟩,⟨A,rfl,y⟩,(penNib_le ..).mpr (fun _ _=> scale_ι _ _)⟩
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} {X Y Z:Cabin P}
set_option synthInstance.maxSize 2048 in
lemma lock_coat (h:X.j< Y.j) {d g:ℕ}
  (l:d+ P.e Y.j* (X.m+ Y.m)≤ P.e Y.j* g):
  (WPrism.move (P.pp^g) (X.lock Y))≤ (WPrism.move (P.uu^d) (X.lock Y)):=by
 have b:P.pi∈ box (P.U^ P.e Y.j) (P.X Y.j):=by
  rw [box_comm]; exact P.pi_in Y.j
 have a:P.pi∈ box (P.U^ P.e Y.j) (P.X X.j):=by
  rw [box_comm]
  exact box_mono dvd_rfl (pow_dvd_pow _ (P.e_anti h.le)) (P.pi_in X.j)
 obtain ⟨k,dk,mk⟩:=room_left (P.e_pos _) l
 rw [lock, ← P.cut_shift _ (P.pp_pow g), ← P.cut_shift _ (P.uu_pow d)]
 apply P.cut_order
 rw [box_comm]
 refine box_mono (pow_dvd_pow _ dk) dvd_rfl ?_
 rw [pow_mul]
 exact (coat_pow b _).ins_pow _ a k g (by omega)
variable [IsGalois ℚ K] {f n:ℕ}
set_option synthInstance.maxSize 2048 in
lemma slit_upper (h:X.j< Y.j) (s:P.e Y.j* f≤ P.e X.j) (l:Y.m≤ f* n):
  (WPrism.move (P.pp^(X.m+ n)) Y.lat)≤ Y.slit X:=by
 rw [lat, ← P.cut_shift _ (P.pp_pow _)]
 apply P.cut_order
 refine box_mono (pow_dvd_pow _ l) dvd_rfl ?_
 rw [pow_mul]
 exact box_pow (by rw [P.box_hi h f s]; exact box_right _ _) (by omega)
set_option synthInstance.maxSize 2048 in
lemma slit_lower (h:X.j< Y.j) (s:P.e Y.j* f≤ P.e X.j) (l:Y.m≤ f* n):
   Y.slit X≤ (WPrism.move (P.pp^(X.m- n)) Y.lat):=by
 rcases le_total X.m n with mn|mn
 · rw [Nat.sub_eq_zero_of_le mn,pow_zero,shift_one]
   exact P.cut_lat ..
 rw [lat, ← P.cut_shift _ (P.pp_pow _)]
 apply P.cut_order
 refine box_mono (pow_dvd_pow _ l) dvd_rfl ?_
 rw [pow_mul]
 exact box_pow (by rw [← P.box_hi h f s]; exact box_right _ _) (by omega)
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
section
variable {K:Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
 {a b x y:K}
private lemma change88 (h:OAI.NumberTheory.RankCircuits.Growth.Grow b a 1) (e:OAI.NumberTheory.RankCircuits.Growth.Grow a x y):OAI.NumberTheory.RankCircuits.Growth.Grow b x y:=by
 obtain ⟨m,hm⟩:=h
 obtain ⟨n,hn⟩:=e
 rw [abs_one,mul_one] at hm
 have t:2≤ max 2 |b| :=le_max_left _ _
 have r:1≤ max 2 |b| :=one_le_two.trans t
 have p:max 2 |a| ≤ max 2 |b| ^ (m+1):=by
  exact max_le (t.trans (le_self_pow₀ r (Nat.succ_ne_zero _)))
   (hm.trans (pow_le_pow_right₀ r (Nat.le_succ _)))
 refine ⟨(m+1)*n,hn.trans ?_⟩
 rw [pow_mul]
 exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
  ((abs_nonneg a).trans (le_max_right _ _)) p n) (abs_nonneg _)
private lemma eq88 (h:OAI.NumberTheory.RankCircuits.Growth.Grow b a 1) (e:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq b x y):OAI.NumberTheory.RankCircuits.Growth.AlmostEq a x y:=
 fun r=> e (change88 h r)
private lemma le88 (h:OAI.NumberTheory.RankCircuits.Growth.Grow b a 1) (e:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE b x y):OAI.NumberTheory.RankCircuits.Growth.AlmostLE a x y:=
 fun r=> e (change88 h r)
end
section
variable {G g:Scale}
private lemma modBetween88 {f:Scale} {x y r:NSA.fixed ℝ}
  (l:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE f.v x (y+r)) (u:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE f.v y (x+r))
  (mx:f.Mod x) (mr:f.Mod r):f.Mod y:=by
 have a:f.Tiny (max (x-(y+r)) 0):=l
 have b:f.Tiny (max (y-(x+r)) 0):=u
 refine Grow.trans (Grow.of_abs_le ?_) (((mx.abs.add mr.abs).add a.mod).add b.mod)
 refine le_trans ?_ (le_abs_self _)
 apply abs_le.mpr
 have t:=le_max_left (x-(y+r)) 0
 have v:=le_max_left (y-(x+r)) 0
 have t0:=le_max_right (x-(y+r)) 0
 have v0:=le_max_right (y-(x+r)) 0
 constructor<;> linarith only [t,v,t0,v0,le_abs_self x,neg_le_abs x,le_abs_self r]
private lemma edge88 (h:g≤ G):g.Mod (G.res g.v).val:=
 edge_res h (show g≤ g from le_rfl)
private lemma grow88 (h:g≤ G) {x:G.R} (m:g.Mod x.val):
  OAI.NumberTheory.RankCircuits.Growth.Grow (G.res g.v) x 1:=by
 obtain ⟨n,l⟩:=Scale.mod_iff.mp m
 have r:G.Mod g.v:=h
 have k:=(Scale.res_le_iff x.mod.abs (r.pow n)).mpr (AlmostLE.of_le l)
 rw [Scale.res_abs x.mod,Scale.res_val,Scale.res_pow r] at k
 refine ⟨n,?_⟩
 rw [abs_one,mul_one]
 exact k.trans (pow_le_pow_left₀ (edge_pos h).le
  ((le_abs_self _).trans (le_max_right _ _)) _)
private lemma shift88 (h:g≤ G):OAI.NumberTheory.RankCircuits.Growth.Grow g.v (G.res g.v).val 1:=
 edge88 h
private lemma leVal88 (h:g≤ G) {x y:G.R} (e:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g.v x.val y.val):
  OAI.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) x y:=by
 have t:=le88 (shift88 h) e
 exact t
private lemma growTwo88 (g:Scale):g.Mod 2:=by
 simpa only [one_add_one_eq_two] using g.mod_one.add g.mod_one
private lemma taxMod88 {z:Station} (k:SQ.Fixture z) {s:Slot} (h:s.Mod g):
  g.Mod (k.tax s):=by
 rw [k.tax_eq]
 refine Scale.Mod.mul (Grow.weaken k.K_bounds.2) ?_
 refine Grow.trans (Grow.of_abs_le ?_) (h.2.2.mul ((h.2.2.mul (growTwo88 g)).mul h.2.1))
 rw [abs_of_pos s.self_pos]
 exact s.self_bounds.2.trans (by rw [div_eq_mul_inv]; exact le_abs_self _)
private lemma muMod88 {s:Slot} (hs:s.Good g):g.Mod s.mu∧ g.Mod s.mu⁻¹:=by
 have ell:g.Mod s.ell:=by
  refine ⟨0,?_⟩
  simpa only [abs_of_pos s.ell_pos,abs_one,pow_zero,one_mul] using s.ell_lt.le
 refine ⟨hs.1.2.2.mul ell,?_⟩
 rw [Slot.mu,mul_inv_rev]
 exact hs.2.2.mul hs.2.1
private lemma muNotTiny88 {s:Slot} (hs:s.Good g) (h:g≤ G):
  ¬ G.Tiny s.mu:=by
 intro t
 have v:=t.mul_mod ((muMod88 hs).2.mono h)
 rw [mul_inv_cancel₀ s.mu_pos.ne'] at v
 exact v G.mod_one
end
variable [PlaceAPI]
variable {z:Archive} {s t:Slot} {x y:(NSA.fixed ℝ)} {p:HPrime} {o:Output z}
open Square.Curve
namespace Dawn
variable (d:Dawn o)
include d
variable [SQ.Soundness] [SQ.Tight]
variable {k k' :SQ.Setup z.main} {c v:z.main.G.R}
set_option synthInstance.maxSize 2048 in
lemma stable_strong
  (p:Post z k) (p' :Post z k') (gap:k.Ω≤ k'.f)
  (hs:s.Good k.f)
  (c0:0≤ c) (cm:k.f.Mod c.val) (vm:k.f.Mod v.val):
  ∃ U,z.main.Stable s k.Ω U∧
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.res k.f.v) ((z.main.sec s.mu).pressure (o.K s.mu) c v U) ((z.main.sec s.mu).peak (o.K s.mu) c v)):=by
 have g:k.f≤ k'.f:=by
  obtain ⟨_,_,a,b,c,d,e,_⟩:=p.range
  exact a.le.trans (b.le.trans (c.le.trans (d.le.trans (e.le.trans gap))))
 obtain ⟨U,st,mx⟩:=d.stable_peak p' (s:=s)
  ⟨⟨hs.1.1.mono g,hs.1.2.1.mono g,hs.1.2.2.mono g⟩,hs.2.1.mono g,hs.2.2.mono g⟩ c0 (cm.mono g) (vm.mono g)
 exact ⟨U,st.weaken gap,eq88 (grow88 p'.fG ((edge88 p.fG).mono g)) mx⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1250000 in
omit d [SQ.Tight] in
lemma sec_degree
  (p:Post z k) (hs:s.Good k.f) {U}
  (st:z.main.Stable s k.Ω U)
  (paid:k.f.Mod ((z.main.sec s.mu).d U).val):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res k.f.v) ((z.main.sec s.mu).d U) ((k.body s 0).d U+ z.main.G.res (k.tax s))):=by
 have g:=p.f_gS.trans (gS_u z)
 have gu:s.Mod z.main.u:=⟨hs.1.1.mono g,hs.1.2.1.mono g,hs.1.2.2.mono g⟩
 have e:=(k.toFixture.sec_base gu).change U
 have i:=(k.toFixture.base_sec gu).change U
 have m:k.f.Mod (k.tax s):=taxMod88 k.toFixture hs.1
 have le:=k.toFixture.vol_tax s
 have hi:=(le88 (show z.main.u.Mod k.f.v from g) e).trans
  (AlmostLE.of_le (add_le_add_right le _))
 have lo:=le88 (show z.main.u.Mod k.f.v from g) i
 have a:k.f.Mod ((z.main.slot s 0 k.base).d U).val:=
  modBetween88 hi lo paid m
 have j:=AlmostEq.le (AlmostEq.symm (k.body_strong hs k.f.mod_zero st a))
 have v:=le88 (show z.main.G.Mod k.f.v from p.fG) (Scale.res_approx (m.mono p.fG)).le
 apply leVal88 p.fG
 rw [Scale.R.val_add]
 exact hi.trans (j.add v)
set_option synthInstance.maxSize 2048 in
lemma slot_peak_ge
  (p:Post z k) (p' :Post z k') (gap:k.Ω≤ k'.f)
  (hs:s.Good k.f)
  (c0:0≤ c) (cm:k.f.Mod c.val) (vm:k.f.Mod v.val):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res k.f.v) ((z.main.sec s.mu).peak (o.K s.mu) c v) ((k.body s 0).peak (o.Y s) c v+ z.main.G.res (k.tax s))):=by
 obtain ⟨U,st,mx⟩:=d.stable_strong p p' gap hs c0 cm vm
 have paid:=d.sec_affordable p hs cm vm (U:=U)
  ((AlmostLE.of_le ((z.main.sec s.mu).peak_nonneg (o.K s.mu) c v)).trans (AlmostEq.le (AlmostEq.symm mx)))
 have e:=sec_degree p hs st paid
 have m:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.res k.f.v) ((o.K s.mu).moment U) ((o.Y s).moment U)):=by
  exact eq88 (grow88 (gS_G z) ((edge88 p.fG).mono p.f_gS)) (d.critical_moment (p.good hs) U)
 have l:=(k.body s 0).pressure_le (o.Y s) c v U
 unfold Bundle.pressure at l mx
 have m' :=AlmostEq.mul_left m (z:=2*c) (grow88 p.fG ((growTwo88 k.f).mul cm))
 refine (AlmostEq.le (AlmostEq.symm mx)).trans ?_
 rw [sub_eq_add_neg]
 refine ((AlmostLE.add e m'.le).add (AlmostLE.refl _)).trans (AlmostLE.of_le ?_)
 linarith only [l]
set_option synthInstance.maxSize 2048 in
omit d [SQ.Soundness] [SQ.Tight] in
lemma inv_mu (p:Post z k) (hs:s.Good k.f):
  0< z.main.G.res s.mu∧
   (OAI.NumberTheory.RankCircuits.Growth.Grow (z.main.G.res k.f.v) ((z.main.G.res s.mu)⁻¹) (1))∧
   k.f.Mod ((z.main.G.res s.mu)⁻¹).val:=by
 obtain ⟨m,i⟩:=muMod88 hs
 have M:=m.mono p.fG
 have I:=i.mono p.fG
 have hi:(z.main.G.res s.mu)⁻¹= z.main.G.res s.mu⁻¹:=
  (Scale.res_inv M (muNotTiny88 hs p.fG)).symm
 have nn:0≤ z.main.G.res s.mu:=by
  rw [← z.main.G.res_zero]
  exact (Scale.res_le_iff z.main.G.mod_zero M).mpr (AlmostLE.of_le s.mu_pos.le)
 have ne:z.main.G.res s.mu≠ 0:=by
  intro e
  have w:=Scale.res_mul M I
  rw [mul_inv_cancel₀ s.mu_pos.ne',Scale.res_one,e,zero_mul] at w
  exact one_ne_zero w
 rw [hi]
 exact ⟨lt_of_le_of_ne nn (Ne.symm ne),grow88 p.fG (edge_res p.fG i),edge_res p.fG i⟩
set_option synthInstance.maxSize 2048 in
lemma slot_npeak_ge
   (p:Post z k) (p' :Post z k') (gap:k.Ω≤ k'.f)
   (hs:s.Good k.f)
   (c0:0≤ c) (cm:k.f.Mod c.val) (vm:k.f.Mod v.val) (rx:Regular x):
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res k.f.v) ((z.main.sec x).peak (o.K x) c v/ (z.main.V x).volumeUnit) ((k.body s 0).peak (o.Y s) c v/ (z.main.X s).volumeUnit+
    z.main.G.res (k.tax s)/ z.main.G.res s.mu)):=by
 rw [sec_unit z rx,slot_unit z (p.good hs)]
 have w:=d.peak_width rx (regular_slot (p.good hs)) v c0 (cm.mono p.f_gS)
 have a:=d.slot_peak_ge p p' gap hs c0 cm vm
 rw [← add_div]
 apply AlmostLE.trans (y:=(z.main.sec s.mu).peak (o.K s.mu) c v/ z.main.G.res s.mu)
 · exact AlmostEq.le (eq88 (grow88 (gS_G z) ((edge88 p.fG).mono p.f_gS)) w)
 have h:=inv_mu p hs
 simpa only [div_eq_mul_inv] using AlmostLE.mul_right_nonneg a (inv_nonneg.mpr h.1.le) h.2.1
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology
variable {S:Scene} {F:Fleet} {C:Frame S}
variable {D:F.Slot→ Set C.M} {K L α:Type} [Field K] [NormedField L]
def Fleet.emit (F:Fleet) {A:Type*} [CommRing A] (w:F.Slot→ A) (e:F.Entry):=
 ∑ i,w (F.x e.1 i e.2.2)* w (F.y e.1 e.2.1 i)
def rodTap (z:Sig S L α) (a:ℝ):Tape S L α:=
 {Extra.tap z (rod (S.core 0) a)}
namespace Cage
variable (c:Cage D) (f:F.Slot→ Row S L)
def starter (s:F.Slot):Tape S L α:=
 {Extra.split (f s) 0 (fun n=> (c.cut n s).map C.site)}
def ignite:Tape S L α:= ∑ s,c.starter f s
def spawn (s:F.Slot):Sig S L α:=
 -variableAt (f s)
def flash (a:ℝ) (h:F.I→ ℝ):Tape S L α:=
 (∑ s,rodTap (spawn f s) a)+
  ∑ j,rodTap (F.emit (spawn f) j) (2*a+h j.1)
end Cage
structure Hydro {v:K →+* L} (E:Engine S (Row S L) v):Prop where
 blank {α:Type} [Finite α] [Nonempty α] (x:Config S K α) (t:Tape S L α)
  {r:Row S L} (fresh:r∉ used t) (s:Shape S.Site):
  E.cost x (t+ {.split r 0 s})= E.cost x t
 earn {F:Fleet} {C:Frame S} {D:F.Slot→ Set C.M}
  {R:F.Slot→ ℝ} {q:ℝ} (wet:F.Wet R q) (rate: ∀ s,R s< C.mass (D s))
  {a:ℝ} (ha:1≤ a) {h:F.I→ ℝ} (hn: ∀ i,0≤ h i)
  {α:Type} [Finite α] [Nonempty α] (x:Config S K α) (t:Tape S L α)
  (c:Cage D) (f:F.Slot→ Row S L) (inj:Function.Injective f)
  (fresh: ∀ s,f s∉ used t):
  E.cost x t+ ↑((∑ s,a*C.mass (D s))+ F.payoff R q h)≤
    E.cost x (t+ c.ignite f+ Cage.flash f a h)
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Gate Housing
namespace Huge
variable (e:Dial)
def targetCell {x:Housing.Cell e.d} (hx:GoodCell e.toEnv x):
  Target e (cellSector e.toEnv x) where
 c:=x.center
 w:=x.width e.toEnv 0
 eq:=hx.sector e.valid
 far:=hx.center_far e.valid
 bounded:=hx.center_bdd e.valid
 range:=hx.width_range e.valid
end Huge
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
private lemma ejSelf88:OAI.NumberTheory.RankCircuits.Growth.Grow (Ej 12) (Ej 12) 1:=by
 refine ⟨1,?_⟩
 rw [pow_one,abs_one,mul_one]
 exact le_max_right _ _
private lemma slackMod88 (j:ℕ):OAI.NumberTheory.RankCircuits.Growth.Grow (Ej 12) (Slack j) 1:=by
 refine Grow.trans (Grow.of_abs_le ?_) ejSelf88
 rw [abs_of_pos (Slack_positive j),abs_of_pos (zero_lt_two.trans_le (Ej_two_le 12))]
 exact (Slack_growth j).2.2.1.trans (by
  rw [Slack_zero,← Ej_zero]
  exact (Ej_trigger 12).1)
private lemma ejMod88 (z:Plates true) [Rooted z]:z.G.Mod (Ej 12):=by
 rw [Rooted.mid (z:=z)]
 refine Grow.trans (Grow.of_abs_le ?_) (EjS_cmp 17).2
 apply le_of_not_gt
 intro h
 exact Ej_gap (by decide:12< 17) (Grow.trans (Grow.of_abs_le h.le) ejSelf88)
private lemma floor88 {c:Quote} (z:Plates true) [Rooted z] (hc:z.Client c):
  OAI.NumberTheory.RankCircuits.Growth.Grow (Ej 12) c.floor 1:=by
 obtain ⟨l,h⟩:=(Rooted.mesh (z:=z)).law.floor hc
 refine Grow.trans (Grow.of_abs_le ?_) (slackMod88 580000000)
 rw [abs_of_nonneg l,abs_of_pos (Slack_positive _)]
 exact h
private lemma resMod88 (z:Plates true) [Rooted z] {x:NSA.fixed ℝ}
  (m:OAI.NumberTheory.RankCircuits.Growth.Grow (Ej 12) x 1):OAI.NumberTheory.RankCircuits.Growth.Grow (Ej 12) (z.G.res x).val 1:=by
 have a:=(Scale.res_approx (show z.G.Mod x from VF.change88 (ejMod88 z) m)).symm
 have l: |(z.G.res x).val-x| < |(1:NSA.fixed ℝ)| :=
  lt_of_not_ge fun h=> a (Grow.of_abs_le h)
 have d:OAI.NumberTheory.RankCircuits.Growth.Grow (Ej 12) ((z.G.res x).val-x) 1:=Grow.of_abs_le l.le
 simpa only [sub_add_cancel] using d.add m
set_option synthInstance.maxSize 2048 in
theorem Span.amount_le {z:Plates true} [Rooted z] (b:Span z):
  b.amount≤ z.unit:=by
 rw [Span.amount]
 refine (sub_le_self _ (z.mass_nonneg _)).trans ?_
 refine le_trans (Sub.dim_mono le_top) ?_
 rw [Sub.dim_top,z.dim_V_mass (x:=1) ⟨zero_le_one,z.d.mod_one⟩,Scale.res_one,mul_one]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 490000 in
theorem Watered.gainLaw {z:Plates true} [z.G.Small Quota] (w:Watered z):GainLaw z:=by
 have:=w.rooted
 intro b c f hc _
 have m:=(Rooted.mesh (z:=z)).law
 have hy:=(m.width Rooted.roomy hc).2
 have h:=b.guard_cart hc.1 hy f
 have g:z.G.res c.floor* _≤ _:=b.guard_floor hc.1 hy
 have r:0≤ z.rate:=z.Q.δ_nonneg
 unfold Span.gain
 rcases le_total (z.G.res c.floor* b.amount) (z.height (b.guard c.s c.y).zone) with t|t
 · apply AlmostLE.of_le
   simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr (sub_nonneg.mpr (t.trans h))
 have u:0≤ z.height (b.guard c.s c.y).zone:=z.Q.ht_nonneg _
 rw [add_mul,one_mul] at g
 have am:OAI.NumberTheory.RankCircuits.Growth.Grow (Ej 12) b.amount.val 1:=by
   have ub:=b.amount_le
   rw [w.unit] at ub
   refine Grow.trans (Grow.of_abs_le ?_) (resMod88 z ejSelf88)
   have q:=Scale.R.val_le.mpr b.amount_nonneg
   rw [Scale.R.val_zero] at q
   rw [abs_of_nonneg q,abs_of_nonneg (q.trans (Scale.R.val_le.mpr ub))]
   exact Scale.R.val_le.mpr ub
 have fm:=resMod88 z (floor88 z hc)
 have hm:OAI.NumberTheory.RankCircuits.Growth.Grow (Ej 12) (z.height (b.guard c.s c.y).zone).val 1:=by
   have ma:=fm.mul am
   rw [one_mul] at ma
   refine Grow.trans (Grow.of_abs_le ?_) ma
   have a:=Scale.R.val_le.mpr t
   have b0:=Scale.R.val_le.mpr u
   rw [Scale.R.val_zero] at b0
   rw [Scale.R.val_mul] at a
   rw [abs_of_nonneg b0,abs_of_nonneg (b0.trans a)]
   exact a
 have loss:max (0- ((z.costCart c f b.L- z.costCart c f b.U-
     z.G.res c.floor* b.amount).val)) 0≤
     z.rate.val* (z.height (b.guard c.s c.y).zone).val:=by
   apply max_le
   · have a:=Scale.R.val_le.mpr h
     have j:=Scale.R.val_le.mpr g
     simp only [Scale.R.val_sub,Scale.R.val_mul,Scale.R.val_add] at a j ⊢
     linarith only [a,j]
   · have a:=Scale.R.val_le.mpr r
     have j:=Scale.R.val_le.mpr u
     rw [Scale.R.val_zero] at a j
     exact mul_nonneg a j
 intro bad
 apply w.rebate
 have d:=(Grow.refl (g:=Ej 12) z.rate.val).mul hm
 rw [mul_one] at d
 refine Grow.trans bad (Grow.trans (Grow.of_abs_le ?_) d)
 rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg ((le_max_right _ _).trans loss)]
 exact loss
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
variable [PlaceAPI]
variable {z:Archive} {s t:Slot} {x y:(NSA.fixed ℝ)} {p:HPrime} {o:Output z}
open Square.Curve
private lemma total88 {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {g v w a b c x y z:K}
  (hv:AlmostLE g v w) (ha:AlmostEq g x a) (hb:AlmostEq g y b) (hc:AlmostEq g z c):
  AlmostLE g (v+ a+ b+ c- (x+ y+ z)) w:=by
 have l:=((hv.add ha.symm.le).add hb.symm.le).add hc.symm.le
 rw [sub_eq_add_neg]
 refine (l.add (AlmostLE.refl (-(x+ y+ z)))).trans (AlmostLE.of_le ?_)
 exact le_of_eq (by rw [add_assoc w,add_assoc w,add_assoc w,add_neg_cancel,add_zero])
namespace Dawn
variable (d:Dawn o)
include d
variable [SQ.Soundness]
variable {k k' :SQ.Setup z.main} {c b:z.main.G.R}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1450000 in
lemma prologue_bound (p:Post z k) (hs:s.Good k.f)
  (cm:k.f.Mod c.val) (b0:0≤ b) (bm:k.f.Mod b.val) (rx:Regular x):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res k.f.v) ((k.body s 0).prologue (o.Y s) c b-
   (z.main.sec x).prologue (o.K x) c b) (
    b* (z.main.G.res (k.tax s)/ z.main.G.res s.mu)):=by
 have gs:=p.good hs
 have v:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res k.f.v) ((k.body s 0).vol) (z.main.G.res (k.tax s)):=by
  have m:k.f.Mod (k.tax s):=taxMod88 k.toFixture hs.1
  apply leVal88 p.fG
  have l:=k.body_vol_upper hs k.f.mod_zero
  rw [zero_mul,add_zero] at l
  exact AlmostLE.trans l (le88 (show z.main.G.Mod k.f.v from p.fG) (Scale.res_approx (m.mono p.fG)).le)
 have dist:=d.distKY rx gs
 unfold Bundle.prologue
 have sz:OAI.NumberTheory.RankCircuits.Growth.Grow (z.main.G.res gS.v) (z.main.G.res k.f.v) (1):=by
  exact grow88 (gS_G z) ((edge88 p.fG).mono p.f_gS)
 have cm' :OAI.NumberTheory.RankCircuits.Growth.Grow (z.main.G.res k.f.v) (c) (1):=grow88 p.fG cm
 have bm' :OAI.NumberTheory.RankCircuits.Growth.Grow (z.main.G.res k.f.v) (b) (1):=grow88 p.fG bm
 have ym:OAI.NumberTheory.RankCircuits.Growth.Grow (z.main.G.res k.f.v) ((o.Y s).nnorm) (1):=by
  exact grow88 p.fG ((d.boxY s).fits p.amp).nnorm
 have n:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.res k.f.v) ((o.K x).nnorm^ 2) ((o.Y s).nnorm^ 2):=by
  exact ((eq88 sz dist.nnorm).symm.pow ym 2).symm
 rw [z.main.sec_vol,zero_div,mul_zero,zero_add]
 have vr:OAI.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res k.f.v) (b*((k.body s 0).vol/ (z.main.X s).volumeUnit)) (
    b*(z.main.G.res (k.tax s)/ z.main.G.res s.mu)):=by
  have ht:=inv_mu p hs
  rw [slot_unit z gs]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact (AlmostLE.mul_right_nonneg v (inv_nonneg.mpr ht.1.le) ht.2.1).mul_left_nonneg b0 bm'
 have n:=AlmostEq.mul_left n cm'
 have mt:k.f.Mod (2*c*b).val:=by
  rw [Scale.R.val_mul,Scale.R.val_mul,Scale.R.val_ofNat]
  exact ((growTwo88 k.f).mul cm).mul bm
 have mu:k.f.Mod (c*b^2).val:=by
  rw [Scale.R.val_mul,Scale.R.val_pow]
  exact cm.mul (bm.pow 2)
 have tr:=(eq88 sz dist.ntr).mul_left (grow88 (x:=2*c*b) p.fG mt)
 have u:=(eq88 sz dist.unit).mul_left (grow88 (x:=c*b^2) p.fG mu)
 exact total88 vr tr n u
variable [SQ.Tight]
set_option synthInstance.maxSize 2048 in
theorem post_moreau (p:Post z k) (p' :Post z k') (gap:k.Ω≤ k'.f)
  (hs:s.Good k.f) (rx:Regular x)
  {c cap:(NSA.fixed ℝ)} (c0:0≤ c) (cm:k.f.Mod c) (cap0:0≤ cap) (capm:k.f.Mod cap)
  {F} (box:Obj.Flag.box F cap):
  ∃ T,Obj.Flag.box T cap∧
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res k.f.v) (
      -(k.body s 0).dg T/ z.main.G.res s.mu+ z.main.G.res c* T.nd (o.Y s)^2) (
      sectionCost z x F+ z.main.G.res c* F.nd (o.K x)^2+
     z.main.G.res (3*cap*k.tax s/s.mu)):=by
 have c₁:0≤ z.main.G.res c:=by
  rw [← z.main.G.res_zero]
  exact (Scale.res_le_iff z.main.G.mod_zero (cm.mono p.fG)).mpr (AlmostLE.of_le c0)
 have b₁:0≤ z.main.G.res cap:=by
  rw [← z.main.G.res_zero]
  exact (Scale.res_le_iff z.main.G.mod_zero (capm.mono p.fG)).mpr (AlmostLE.of_le cap0)
 have ug:=slot_unit z (p.good hs)
 have dm:k.f.Mod (z.main.X s).dim.val:=by
  change k.f.Mod (z.main.V s.mu).dim.val
  rw [z.main.dim_V ((regular_slot (p.good hs)).width z)]
  exact mu_edge p hs
 have gh:k.f< k.roof.h:=by
  have ur:z.main.u< z.main.r:=
    lt_of_not_ge fun le=> z.main.on_u.2 (z.main.on_r.2.mono le)
  exact (p.f_gS.trans (gS_u z)).trans_lt (ur.trans z.main.on_h.2)
 obtain ⟨T,t,e⟩:=(k.body s 0).peak_transfer (z.main.sec x) gh
  (o.Y s) (o.K x) _ c₁ (edge_res p.fG cm) _ cap0 capm dm
  (by rw [ug]; exact (inv_mu p hs).2.2)
  ((d.boxY _).fits (p.amp.mono gh.le)) _
  (fun w wm=> d.slot_npeak_ge p p' gap hs c₁ (edge_res p.fG cm) wm rx)
  F box
 refine ⟨T,t,?_⟩
 have pro:=d.prologue_bound p hs (edge_res p.fG cm) b₁ (edge_res p.fG capm) rx
 rw [ug,sec_unit z rx,mul_assoc] at e
 have fee:z.main.G.res (3*cap*k.tax s/s.mu)=
    3*(z.main.G.res cap*(z.main.G.res (k.tax s)/z.main.G.res s.mu)):=by
  have mc:=capm.mono p.fG
  have mt:=(taxMod88 k.toFixture hs.1).mono p.fG
  have my:=(muMod88 hs).1.mono p.fG
  have mn:=muNotTiny88 hs p.fG
  have md:z.main.G.Mod (k.tax s/ s.mu):=by
    rw [div_eq_mul_inv]
    exact mt.mul ((muMod88 hs).2.mono p.fG)
  have three:z.main.G.Mod 3:=by
    rw [show (3:NSA.fixed ℝ)= 2+1 by norm_num]
    exact (growTwo88 _).add z.main.G.mod_one
  rw [mul_assoc,mul_div_assoc,mul_div_assoc,Scale.res_mul three (mc.mul md),
    Scale.res_mul mc md,Scale.res_div mt my mn,Scale.res_ofNat]
 rw [fee,sectionCost]
 refine AlmostLE.trans e ((((AlmostLE.refl _).add pro).add (AlmostLE.refl _)).trans (AlmostLE.of_le ?_))
 exact le_of_eq (by ring)
set_option synthInstance.maxSize 2048 in
theorem moreau (hs:s.Good z.torque.f) (rx:Regular x)
  {c cap:(NSA.fixed ℝ)} (c0:0≤ c) (cm:z.torque.f.Mod c)
  (cap0:0≤ cap) (capm:z.torque.f.Mod cap)
  {F} (box:Obj.Flag.box F cap):
  ∃ T,Obj.Flag.box T cap∧
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res z.torque.f.v) (
      -(z.torque.body s 0).dg T/ z.main.G.res s.mu+ z.main.G.res c* T.nd (o.Y s)^2) (
      sectionCost z x F+ z.main.G.res c* F.nd (o.K x)^2+
     z.main.G.res (3*cap*z.torque.tax s/s.mu)):=
 d.post_moreau (torquePost z) (vbPost z) (QS_strictMono.monotone (by decide:500000+6≤ 900000+1))
  hs rx c0 cm cap0 capm box
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
section
variable {G:Scale} {κ:Sig G} {C:HX G κ}
variable {I:NSA.Obj.{0}} [G.Small I]
variable {X Y Z:C.Obj}
set_option synthInstance.maxSize 2048 in
def unplug (X:C.Obj) (i:I):=
 Hom.id (HX.Obj.pi (fun _:I=> X))+ -((Hom.single _ i).comp (Hom.eval _ i))
set_option synthInstance.maxSize 2048 in
def plugOff (X Y:C.Obj) (i:I):
  (HX.Hom (((HX.Obj.prod ((HX.Obj.pi (fun _:I=> X))) (Y)))) (((HX.Obj.prod ((HX.Obj.pi (fun _:I=> X))) (Y))))):=
 ((unplug X i).comp (Hom.fst ..)).pair (Hom.snd ..)
set_option synthInstance.maxSize 2048 in
def plugSpell (X Y:C.Obj) (i:I):Spell (plugOff X Y i):=
 let s:Spell (unplug X i):= .add (.id _) (.neg (.comp (.single _ i (legalK X)) (.eval _ i)))
 .pair (.comp s (.fst ..)) (.snd ..)
set_option synthInstance.maxSize 2048 in
theorem off_eq {i:I} {f g:I→ ((HX.Hom (X) (Z)))}
  (lf:Legal f) (lg:Legal g) (h:f i= 0) (e: ∀ j,i≠ j→ g j= f j)
  (v:(HX.Hom (Y) (Z))):
  ((-(Hom.copi g)).copair v).comp (plugOff _ _ i)=
    (-(Hom.copi f)).copair v:=by
 have d:(Hom.copi g).comp (unplug X i)= Hom.copi f:=by
  refine Hom.pi_left_ext (hA:=by exact fun I_1=> plot_fun fun J r x a=> legal_auto X J) ?_
  intro j
  apply Hom.ext; intro p4_2
  by_cases hj:i= j
  · subst j
    exact of_eq_true
     (Eq.trans
      (congr
       (congrArg Eq
        (Eq.trans
         (Hom.comp_apply
          (Hom.comp (Hom.copi g)
           (Hom.id (pi fun x=> X)+
            -Hom.comp (Hom.single (fun i=> X) i) (Hom.eval (fun i=> X) i)))
          (Hom.single (fun i=> X) i) p4_2)
         (Eq.trans
          (Hom.comp_apply (Hom.copi g)
           (Hom.id (pi fun x=> X)+
            -Hom.comp (Hom.single (fun i=> X) i) (Hom.eval (fun i=> X) i))
           (Hom.apply (Hom.single (fun i=> X) i) p4_2))
          (Eq.trans
           (congrArg (Hom.apply (Hom.copi g))
            (Eq.trans
             (Hom.add_apply (Hom.id (pi fun x=> X))
              (-Hom.comp (Hom.single (fun i=> X) i) (Hom.eval (fun i=> X) i))
              (Hom.apply (Hom.single (fun i=> X) i) p4_2))
             (Eq.trans
              (congr
               (congrArg HAdd.hAdd
                (Hom.id_apply (Hom.apply (Hom.single (fun i=> X) i) p4_2)))
               (Eq.trans
                (Hom.neg_apply
                 (Hom.comp (Hom.single (fun i=> X) i) (Hom.eval (fun i=> X) i))
                 (Hom.apply (Hom.single (fun i=> X) i) p4_2))
                (congrArg Neg.neg
                 (Eq.trans
                  (Hom.comp_apply (Hom.single (fun i=> X) i) (Hom.eval (fun i=> X) i)
                   (Hom.apply (Hom.single (fun i=> X) i) p4_2))
                  (congrArg (Hom.apply (Hom.single (fun i=> X) i))
                   (Hom.eval_single_self
                    (id fun I_1=> plot_fun fun J r x a=> legal_auto X J)))))))
              (add_neg_cancel (Hom.apply (Hom.single (fun i=> X) i) p4_2)))))
           (Hom.apply_zero (Hom.copi g))))))
       (Eq.trans
        (congrFun'
         (congrFun
          (congrArg Hom.apply
           (Eq.trans
            (Hom.copi_comp_single (id fun I_1=> plot_fun fun J r x a=> legal_auto X J)
             (id fun I=> lf I))
            h))
          ⊤)
         p4_2)
        (Hom.zero_apply p4_2)))
      (eq_self 0))
  · have p4hX:Legal (fun _:I.El=> X):=fun I_1=> plot_fun fun J r x a=> legal_auto X J
    simp (disch:=(try unfold autoParam); with_unfolding_all first | apply p4hX | apply lg | apply lf) [unplug,e _ hj]
    rw [Hom.eval_single_of_ne (hA:=by exact fun I_1=> plot_fun fun J r x a=> legal_auto X J) hj,Hom.apply_zero]
 apply Hom.ext; intro
 rw [← d]
 simp [plugOff]
end
section
open Filter NSA.ShelfModel NSA.Transfer.Prog
private theorem data88.{u,v} {J:NSA.ShelfModel.Stage} {Γ:Type u} {A:Γ→ Type v} {f: ∀ t,A t}
  {e:NSA.Transfer.Prog.Env Γ} {I:NSA.Obj.{v}} {h:NSA.Transfer.Prog.Fits Γ A f e I}
  {s:Sample→ Γ} {T:Sample→ Type v} {y: ∀ i,T i}
  (t:Models J e s) (eq:GermKit.pay J (fun i=> f (s i))= GermKit.pay J y):
  Rep J (NSA.Transfer.Prog.read Γ A f e I h) y:=
 (rep_read _ _ _ _ _ h _ t).trans eq
private theorem type88.{u,v} {J:NSA.ShelfModel.Stage} {Γ:Type u} {A:Γ→ Type v} {e:NSA.Transfer.Prog.Env Γ}
  {s:Sample→ Γ} {T:Sample→ Type v}
  (t:Models J e s) (eq:(fun i=> A (s i))= T):Rep J (readType Γ A e) T:=by
 subst T
 exact rep_readType _ _ _ _ t
end
section
open NSA.Transfer.Prog
set_option maxHeartbeats 490000 in
private theorem update88 (z:Params) (f:z.Cart) (i j:Quota) (A:z.branch):
   (j= i→ z.replace f i A j= A)∧ (j≠ i→ z.replace f i A j= f j):=by
 obtain ⟨t,k,l,hk,hl⟩:=pair_rep_hy z.k z.L
 obtain ⟨r,n,hn⟩:=(@Transfer.tr_std t Type ℕ).exists_rep (EjN 14)
 have a:=hk.reidx r
 have b:=hl.reidx r
 let C:=fun w=> ((k (r w)).K≃ₐ[ℚ] (k (r w)).K)→
   Matrix (l (r w)) (l (r w)) (k (r w)).K
 have hC:Rep r.stage z.branch C:=by
   apply type88
   · solve_by_elim (maxDepth:=20) only [models_push,models_empty,a,b,rep_readType]
   · rfl
 have Q:Rep r.stage Quota (fun w=> Fin (n w)):=by
   apply type88
   · solve_by_elim only [models_push,models_empty,hn]
   · rfl
 have q:Rep r.stage z.Cart (fun w=> Fin (n w)→ C w):=by
   apply type88
   · solve_by_elim only [models_push,models_empty,Q,hC]
   · rfl
 obtain ⟨e,x,hx⟩:=q.exists_rep f
 obtain ⟨u,y,hy⟩:=(Q.reidx e).exists_rep i
 obtain ⟨v,p,hp⟩:=((Q.reidx e).reidx u).exists_rep j
 obtain ⟨w,d,hd⟩:=(((hC.reidx e).reidx u).reidx v).exists_rep A
 have aa:=(((a.reidx e).reidx u).reidx v).reidx w
 have bb:=(((b.reidx e).reidx u).reidx v).reidx w
 have nn:=(((hn.reidx e).reidx u).reidx v).reidx w
 have hB:=(((hC.reidx e).reidx u).reidx v).reidx w
 have hQ:=(((Q.reidx e).reidx u).reidx v).reidx w
 have hF:=(((q.reidx e).reidx u).reidx v).reidx w
 have hf:=((hx.reidx u).reidx v).reidx w
 have hi:=(hy.reidx v).reidx w
 have hj:=hp.reidx w
 let I:=fun s=> y (v (w s))
 let P:=fun s=> p (w s)
 let X:=fun s=> x (u (v (w s)))
 have h1:Rep w.stage (z.replace f i A) (fun s=> Function.update (X s) (I s) (d s)):=by
   classical
   unfold Params.replace
   refine opack_rep _ _ _ _ _ _ hQ hB ?_
   intro a r u hu
   by_cases hh:a= i
   · subst a
     rw [Function.update_self]
     refine (hd.reidx r).trans (GermKit.pay_eq.mpr ?_)
     filter_upwards [(hu.eq_iff (hi.reidx r)).mp rfl] with c hc
     change u c= I (r c) at hc
     rw [hc,Function.update_self]
   · rw [Function.update_of_ne hh]
     refine (rep_ieval (hQ.reidx r) (hB.reidx r) (hf.reidx r) hu).trans (GermKit.pay_eq.mpr ?_)
     filter_upwards [(Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ hu (hi.reidx r))).mp hh] with c hc
     exact (Function.update_of_ne hc _ _).symm
 have h2:=rep_ieval hQ hB h1 hj
 have h3:=rep_ieval hQ hB hf hj
 constructor
 · intro h
   apply (h2.eq_iff hd).mpr
   filter_upwards [(hj.eq_iff hi).mp h] with s he
   change p (w s)= I s at he
   rw [he,Function.update_self]
 · intro h
   apply (h2.eq_iff h3).mpr
   have e:=(Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ hj hi)).mp h
   filter_upwards [e] with s he
   exact Function.update_of_ne he _ _
end
set_option synthInstance.maxSize 2048 in
theorem Params.replace_self (z:Params) (f:z.Cart) (i A):z.replace f i A i= A:=
 (update88 z f i i A).1 rfl
namespace Plates
variable (z:Plates true)
variable [z.G.Small Quota]
set_option synthInstance.maxSize 2048 in
theorem emitCart_one (c:Quote) (f:z.Cart) (i:Quota):
  (z.emitCart c f).comp
   (((Hom.single _ i).comp (Hom.fst ..)).pair (Hom.snd ..))=
   z.row c.s c.x c.y (f i):=by
 apply Hom.ext; intro p4_2
 exact of_eq_true
    (Eq.trans
     (congr
      (congrArg Eq
       (Eq.trans
        (Hom.comp_apply
         (Hom.copair
          (-Hom.copi fun i=>
            Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c)))
          (ev z (Quote.s c) (Quote.y c)))
         (Hom.pair
          (Hom.comp (Hom.single (fun x=> Sheets.V z.toSheets (Quote.x c)) i)
           (Hom.fst (Sheets.V z.toSheets (Quote.x c)) (Sheets.V z.toSheets (Quote.y c))))
          (Hom.snd (Sheets.V z.toSheets (Quote.x c)) (Sheets.V z.toSheets (Quote.y c))))
         p4_2)
        (Eq.trans
         (Eq.trans
          (congrArg
           (Hom.apply
            (Hom.copair
             (-Hom.copi fun i=>
               Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c)))
             (ev z (Quote.s c) (Quote.y c))))
           (Eq.trans
            (Hom.pair_apply
             (Hom.comp (Hom.single (fun x=> Sheets.V z.toSheets (Quote.x c)) i)
              (Hom.fst (Sheets.V z.toSheets (Quote.x c)) (Sheets.V z.toSheets (Quote.y c))))
             (Hom.snd (Sheets.V z.toSheets (Quote.x c)) (Sheets.V z.toSheets (Quote.y c)))
             p4_2)
            (congr
             (congrArg El.pair
              (Eq.trans
               (Hom.comp_apply (Hom.single (fun x=> Sheets.V z.toSheets (Quote.x c)) i)
                (Hom.fst (Sheets.V z.toSheets (Quote.x c))
                 (Sheets.V z.toSheets (Quote.y c)))
                p4_2)
               (congrArg
                (Hom.apply (Hom.single (fun x=> Sheets.V z.toSheets (Quote.x c)) i))
                (Hom.fst_apply p4_2))))
             (Hom.snd_apply p4_2))))
          (Hom.copair_apply
           (-Hom.copi fun i=>
             Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c)))
           (ev z (Quote.s c) (Quote.y c))
           (El.pair
            (Hom.apply (Hom.single (fun x=> Sheets.V z.toSheets (Quote.x c)) i)
             (El.fst p4_2))
            (El.snd p4_2))))
         (congr
          (congrArg HAdd.hAdd
           (Eq.trans
            (Eq.trans
             (congrArg
              (Hom.apply
               (-Hom.copi fun i=>
                 Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c))))
              (El.fst_pair
               (Hom.apply (Hom.single (fun x=> Sheets.V z.toSheets (Quote.x c)) i)
                (El.fst p4_2))
               (El.snd p4_2)))
             (Hom.neg_apply
              (Hom.copi fun i=>
               Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c)))
              (Hom.apply (Hom.single (fun x=> Sheets.V z.toSheets (Quote.x c)) i)
               (El.fst p4_2))))
            (congrArg Neg.neg
             (Eq.trans
              (Hom.copi_single
               (id fun I=>
                plot_fun fun J r x a=> legal_auto (Sheets.V z.toSheets (Quote.x c)) J)
               (id fun I=>
                plot_fun fun J r x a=>
                 Plot.app
                  (Plot.app
                   (Plot.app
                    (Plot.app
                     (Plot.app (Hom.legal_comp J)
                      (legal_auto (Sheets.V z.toSheets (Quote.x c)) J))
                     (legal_auto (Sheets.X z.toSheets (Quote.s c)) J))
                    (legal_auto (Sheets.X z.toSheets (Quote.s c)) J))
                   (Plot.app (Plot.app (legal_br z J) (legal_auto (Quote.s c) J))
                    (Plot.app (legal_ieval_const f J) a)))
                  (legal_auto (ev z (Quote.s c) (Quote.x c)) J)))
              (Hom.comp_apply (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c))
               (El.fst p4_2))))))
          (congrArg (Hom.apply (ev z (Quote.s c) (Quote.y c)))
           (El.snd_pair
            (Hom.apply (Hom.single (fun x=> Sheets.V z.toSheets (Quote.x c)) i)
             (El.fst p4_2))
            (El.snd p4_2)))))))
      (Eq.trans
       (Hom.copair_apply (-Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c)))
        (ev z (Quote.s c) (Quote.y c)) p4_2)
       (congrFun'
        (congrArg HAdd.hAdd
         (Eq.trans
          (Hom.neg_apply
           (Hom.comp (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c)))
           (El.fst p4_2))
          (congrArg Neg.neg
           (Hom.comp_apply (br z (Quote.s c) (ieval f i)) (ev z (Quote.s c) (Quote.x c))
            (El.fst p4_2)))))
        (Hom.apply (ev z (Quote.s c) (Quote.y c)) (El.snd p4_2)))))
     (eq_self
      (-Hom.apply (br z (Quote.s c) (ieval f i))
         (Hom.apply (ev z (Quote.s c) (Quote.x c)) (El.fst p4_2))+
       Hom.apply (ev z (Quote.s c) (Quote.y c)) (El.snd p4_2))))
set_option synthInstance.maxSize 2048 in
theorem emitCart_replace [Rooted z] {c:Quote} (hs:z.Live c.s)
   {f:z.Cart} {i:Quota} (h:f i= 0) (A):
   (z.emitCart c (z.replace f i A)).comp (plugOff _ _ i)= z.emitCart c f:=by
 apply off_eq (by exact fun I=> plot_fun fun J r x a=> Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Sheets.V z.toSheets (Quote.x c)) J)) (legal_auto (Sheets.X z.toSheets (Quote.s c)) J)) (legal_auto
      (Sheets.X z.toSheets (Quote.s c)) J)) (Plot.app (Plot.app (legal_br z J) (legal_auto (Quote.s c) J)) (Plot.app (legal_ieval_const f J) a))) (legal_auto (ev z (Quote.s c) (Quote.x c)) J))
   (by exact fun I=> plot_fun fun J r x a=> Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Sheets.V z.toSheets (Quote.x c)) J)) (legal_auto (Sheets.X z.toSheets (Quote.s c)) J)) (legal_auto
     (Sheets.X z.toSheets (Quote.s c)) J)) (Plot.app (Plot.app (legal_br z J) (legal_auto (Quote.s c) J)) (Plot.app (legal_ieval_const (Params.replace z.toParams f i A) J) a))) (legal_auto (ev z (Quote.s c) (Quote.x c)) J))
 · rw [h,z.br_zero hs]
   apply Hom.ext; intro; simp
 · intro j hj
   rw [(update88 z.toParams f i j A).2 (Ne.symm hj)]
end Plates
namespace Span
variable {z:Plates true} (b:Span z)
set_option synthInstance.maxSize 2048 in
def helm (c:Quote) (A:z.branch):=
 (z.row c.s c.x c.y A).preimage (z.restrict b.L c.s.mu)⊓
  (z.restrict b.U c.x).prod (z.restrict b.U c.y)
variable [Rooted z] [z.G.Small Quota]
set_option synthInstance.maxSize 2048 in
theorem helm_cart {c:Quote} (hs:z.Live c.s) (hx:z.Width c.x) (hy:z.Wide c.y)
  {f:z.Cart} {i:Quota} (h:f i= 0) {A} (a:z.CheapB A):
  z.height (b.helm c A).zone≤
    z.costCart c f b.L- z.costCart c f b.U+
    (z.costCart c (z.replace f i A) ⊥ - z.costCart c f ⊥):=by
 refine le_trans ?_ (z.columns_rule (plugSpell _ _ _) (z.emitCart_replace hs h A)
  (z.emitCart_surj _ _ hs hy) (L:=z.restrict b.L _) (U:=z.restrict b.U _)
    _ (z.restrict_mono bot_le _))
 have k:=z.emitCart_one c (z.replace f i A) i
 rw [z.replace_self] at k
 have r:=z.segment_rule (.pair (.comp (.single _ i (legalK (z.V c.x))) (.fst ..)) (.snd ..)) k
  (z.restrict_mono b.le _) (b.syncU.row hs hx hy a)
 have d:z.height ((z.restrict b.U c.x).prod (z.restrict b.U c.y)).zone= 0:=
  (z.Q.ht_prod _ _).trans ((congrArg₂ _ (b.syncU.flat_restrict _) (b.syncU.flat_restrict _)).trans
    (add_zero _))
 rw [d,sub_zero] at r
 exact r
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 490000 in
theorem helm_paid {c:Quote} (hc:z.Client c) (pos:0< b.amount)
  (big:(OAI.NumberTheory.RankCircuits.Growth.Grow (Ej 12) (1) (b.amount.val))) (paid:b.Paid c) {A} (a:z.Buys c A)
  {v:z.G.R} (h:v≤ z.height (b.helm c A).zone):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (Slack 600000000) ((v/ b.amount).val) (z.limit c)):=by
 obtain ⟨f,⟨_,i,e,k⟩,p⟩:=paid
 have m:=(Rooted.mesh (z:=z)).law
 obtain ⟨x,y⟩:=m.width Rooted.roomy hc
 have g:=h.trans (b.helm_cart hc.1 x.width y e (m.cheap Rooted.roomy hc a))
 have u:v/ b.amount≤ b.gain c f/ b.amount+ z.G.res c.floor+
    (z.costCart c (z.replace f i A) ⊥ - z.costCart c f ⊥)/ b.amount:=by
  rw [gain,sub_div,mul_div_cancel_right₀ _ pos.ne',sub_add_cancel, ← add_div]
  exact div_le_div_of_nonneg_right g pos.le
 have v:c.floor+ 50* z.target c≤ z.limit c:=by
  unfold Quote.floor Params.target Params.limit
  rw [sub_mul]
  have a0:0≤ z.K0:=le_trans (by norm_num) (Rooted.mesh (z:=z)).large
  linarith only [mul_nonneg a0 c.s.self_pos.le,mul_nonneg c.s.mu_pos.le c.s.nu_pos.le]
 have pp:=Scale.R.val_lt.mpr pos
 rw [Scale.R.val_zero] at pp
 have inv:OAI.NumberTheory.RankCircuits.Growth.Grow (Ej 12) (b.amount.val)⁻¹ 1:=by
  obtain ⟨n,e⟩:=big
  rw [abs_one,abs_of_pos pp] at e
  refine ⟨n,?_⟩
  rw [abs_of_pos (inv_pos.mpr pp),abs_one,mul_one,inv_le_iff_one_le_mul₀ pp]
  simpa only [mul_comm] using e
 have j:=AlmostLE.add (k A a) (AlmostLE.refl (-(z.costCart c f ⊥).val))
 rw [← sub_eq_add_neg,← sub_eq_add_neg,sub_self] at j
 have t:=j.mul_right_nonneg (inv_pos.mpr pp).le inv
 rw [zero_mul,← div_eq_mul_inv] at t
 have sm:=slackMod88 600000000
 have dt:=VF.le88 sm t
 have me:=ejMod88 z
 have fc:=Scale.res_approx (show z.G.Mod c.floor from VF.change88 me (floor88 z hc))
 have fe:=VF.le88 (VF.change88 me sm) fc.symm.le
 have l:=Scale.R.val_le.mpr u
 simp only [Scale.R.val_add,Scale.R.val_div,Scale.R.val_sub] at l
 apply (AlmostLE.of_le l).trans
 have v' :=(AlmostLE.add p fe).add dt
 simp only [Scale.R.val_div] at v'
 exact v'.trans (AlmostLE.of_le (by rw [add_zero,add_comm]; exact v))
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage}{p:Prop}{G:Type u}{A:G→ Type v}{I:Obj.{v}}{e:Prog.Env G}
variable {s:Sample→ G}{y:∀ i,A (s i)}{x:I}{f:∀ t,A t}
private abbrev zm:=@models_empty j
private abbrev zp:=@models_push j G A I e x s y
private abbrev zt:=@rep_readType j G A e s
private abbrev zf:=@Prog.fits j G A f e I s
private abbrev zx (w:I) (a:Type v):=@dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:=@rep_std j C
private abbrev zu (u:Prog.Env G) (F:G→ Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev zv (u:Prog.Env G) (A:G→ Type v) (f:∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zT (e:Prog.Env G) (F:G→ Type v):=Prog.readType G F e
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
private def mouthEquiv86 (U P B W:Obj.{0}):HEquiv
 (ProdObj (ProdObj U P) (ProdObj B W)) (ProdObj (ProdObj B U) (ProdObj P W)):=
  zv (zu (zu (zu (zu Prog.empty (fun _=>Type) U) (fun _=>Type) P) (fun _=>Type) B) (fun _=>Type) W)
   (fun ρ=>((ρ.1.1.1.2× ρ.1.1.2)× (ρ.1.2× ρ.2))≃ ((ρ.1.2× ρ.1.1.1.2)× (ρ.1.1.2× ρ.2)))
   (fun ρ=>⟨fun x=>((x.2.1,x.1.1),x.1.2,x.2.2),
    fun y=>((y.1.2,y.2.1),y.1.1,y.2.2),fun _=>rfl,fun _=>rfl⟩)
   (zT (zu (zu Prog.empty (fun _=>Type) (ProdObj (ProdObj U P) (ProdObj B W))) (fun _=>Type) (ProdObj (ProdObj B U) (ProdObj P W))) (fun ρ=>ρ.1.2≃ ρ.2)) (zc (fun _=>zx U _ (zs Type) (fun _ hU=>zx P _ (zs Type) (fun _ hP=>zx B _ (zs Type) (fun _ hB=>zx W _ (zs Type) (fun _ hW=>zb (zf (zp (zp (zp (zp zm hU) hP) hB) hW) (zt (zp (zp zm (rep_prod (rep_prod hU hP) (rep_prod hB hW))) (rep_prod (rep_prod hB hU) (rep_prod hP hW)))))))))))
private def perm86 (V U B K D:Obj.{0}):(zT (zu (zu Prog.empty (fun _=>Type) (ProdObj (ProdObj V (ProdObj U (ProdObj (ProdObj B K) D))) B)) (fun _=>Type) (ProdObj (ProdObj V (ProdObj U (ProdObj (ProdObj B K) D))) B)) (fun ρ=>ρ.1.2≃ ρ.2)):=
 zv (zu (zu (zu (zu (zu Prog.empty (fun _=>Type) V) (fun _=>Type) U) (fun _=>Type) B) (fun _=>Type) K) (fun _=>Type) D)
  (fun ρ=>((ρ.1.1.1.1.2× (ρ.1.1.1.2× ((ρ.1.1.2× ρ.1.2)× ρ.2)))× ρ.1.1.2)≃ ((ρ.1.1.1.1.2× (ρ.1.1.1.2× ((ρ.1.1.2× ρ.1.2)× ρ.2)))× ρ.1.1.2))
  (fun ρ=>⟨fun ((v,u,((b,k),r)),a)=>((v,u,((a,k),r)),b),
   fun ((v,u,((b,k),r)),a)=>((v,u,((a,k),r)),b),
   fun _=>rfl,fun _=>rfl⟩)
  (zT (zu (zu Prog.empty (fun _=>Type) (ProdObj (ProdObj V (ProdObj U (ProdObj (ProdObj B K) D))) B)) (fun _=>Type) (ProdObj (ProdObj V (ProdObj U (ProdObj (ProdObj B K) D))) B)) (fun ρ=>ρ.1.2≃ ρ.2)) (zc (fun _=>zx V _ (zs Type) (fun _ hV=>zx U _ (zs Type) (fun _ hU=>zx B _ (zs Type) (fun _ hB=>zx K _ (zs Type) (fun _ hK=>zx D _ (zs Type) (fun _ hD=>zb (zf (zp (zp (zp (zp (zp zm hV) hU) hB) hK) hD) (zt (zp (zp zm (rep_prod (rep_prod hV (rep_prod hU (rep_prod (rep_prod hB hK) hD))) hB)) (rep_prod (rep_prod hV (rep_prod hU (rep_prod (rep_prod hB hK) hD))) hB)))))))))))
private def lanes86 (V U B W S D:Obj.{0}):(zT (zu (zu Prog.empty (fun _=>Type) (ProdObj V (ProdObj U (ProdObj (ProdObj B (ProdObj W S)) D)))) (fun _=>Type) (ProdObj (ProdObj U (ProdObj B W)) (ProdObj S (ProdObj V D)))) (fun ρ=>ρ.1.2≃ ρ.2)):=
 zv (zu (zu (zu (zu (zu (zu Prog.empty (fun _=>Type) V) (fun _=>Type) U) (fun _=>Type) B) (fun _=>Type) W) (fun _=>Type) S) (fun _=>Type) D)
  (fun ρ=>(ρ.1.1.1.1.1.2× (ρ.1.1.1.1.2× ((ρ.1.1.1.2× (ρ.1.1.2× ρ.1.2))× ρ.2)))≃ ((ρ.1.1.1.1.2× (ρ.1.1.1.2× ρ.1.1.2))× (ρ.1.2× (ρ.1.1.1.1.1.2× ρ.2))))
  (fun ρ=>⟨fun (v,u,((b,w,s),d))=>((u,b,w),s,v,d),
  fun ((u,b,w),s,v,d)=>(v,u,((b,w,s),d)),
  fun _=>rfl,fun _=>rfl⟩)
  (zT (zu (zu Prog.empty (fun _=>Type) (ProdObj V (ProdObj U (ProdObj (ProdObj B (ProdObj W S)) D)))) (fun _=>Type) (ProdObj (ProdObj U (ProdObj B W)) (ProdObj S (ProdObj V D)))) (fun ρ=>ρ.1.2≃ ρ.2)) (zc (fun _=>zx V _ (zs Type) (fun _ hV=>zx U _ (zs Type) (fun _ hU=>zx B _ (zs Type) (fun _ hB=>zx W _ (zs Type) (fun _ hW=>zx S _ (zs Type) (fun _ hS=>zx D _ (zs Type) (fun _ hD=>zb (zf (zp (zp (zp (zp (zp (zp zm hV) hU) hB) hW) hS) hD) (zt (zp (zp zm (rep_prod hV (rep_prod hU (rep_prod (rep_prod hB (rep_prod hW hS)) hD)))) (rep_prod (rep_prod hU (rep_prod hB hW)) (rep_prod hS (rep_prod hV hD))))))))))))))
end
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → PE86,AlmostLE → PL86,Much → PM86
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → Gr86
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
open scoped Classical
variable {z:Station}{p:z.Scope}{n:(NSA.fixed ℕ)}
namespace Pier
variable {m:(NSA.fixed ℕ)}{A R T:NSA.Obj.{0}}
 (r:Pier z n A ((NSA.ProdObj (HFin m) (R))))
 (tag:(NSA.Arr (A) (T)))
def pocketKey (i):=
 ipair (tag (r.addr i)) (ifst (r.guest i))
def safe:IPred z.coords:=
 (ppred fun i=>hcard A≤ hval (ifst (isnd (r.loc i))))
private lemma mem86 {I:NSA.Obj.{0}}{p:I→Prop} (f:IPred I)
  (h:∀ i,Truth (f i)↔ p i) (i:I):i∈ppred p↔ p i:=by
 have a:IsInternal (fun i=>std (p i)):=⟨f,funext fun j=>truth_ext ((truth_std _).trans (h j).symm)⟩
 change Truth (ipack (fun i=>std (p i)) i)↔ p i
 rw [ipack_apply_of_internal a,truth_std]
private lemma safeMem86 (x:z.coords):x∈r.safe↔ hcard A≤hval (ifst (r.guest x)):=by
 obtain ⟨t,X,U,hX,hU⟩:=pair_rep_hy z.coords A
 obtain ⟨y,Y,hY⟩:=(rep_std t Type).exists_rep R
 obtain ⟨u,N,hN⟩:=(rep_std y.stage ℕ).exists_rep m
 have i:=(hX.reidx y).reidx u
 have a:=(hU.reidx y).reidx u
 have b:=hY.reidx u
 have l:=rep_hfin hN
 obtain ⟨k,g,hg⟩:=(rep_equiv i (rep_prod a (rep_prod l b))).exists_rep r.loc
 obtain ⟨f,hf⟩:=(rep_arr (i.reidx k) (rep_std k.stage Prop)).exists_represented
  (fun j w=>Nat.card (U (y (u (k j))))≤ (g j w).2.1.val)
 refine mem86 (p:=fun x=>hcard A≤hval (ifst (r.guest x))) f ?_ x
 intro j
 obtain ⟨w,q,hq⟩:=(i.reidx k).exists_rep j
 have v:=(i.reidx k).reidx w
 have aa:=(a.reidx k).reidx w
 have bb:=(b.reidx k).reidx w
 have ll:=(l.reidx k).reidx w
 have h:=rep_isnd aa (rep_prod ll bb)
  (rep_hevalEq v (rep_prod aa (rep_prod ll bb)) (hg.reidx w) hq)
 exact (rep_truth (rep_ieval v (rep_std _ Prop) (hf.reidx w) hq)).trans
  (ple (rep_hcard aa) (rep_hval ((hN.reidx k).reidx w) (rep_ifst ll bb h))).symm
variable [HFinite A][HFinite R][Testable (Dice n)]
set_option synthInstance.maxSize 2048 in
omit [HFinite R][Testable (Dice n)] in
open NSA.Pin21 hiding im ad ask in
open NSA.Pin25 in
set_option maxHeartbeats 2400000 in
theorem sorting (d:(NSA.fixed ℕ)) (h:m≤ 2^d):
   ∃ (π:HPerm z.coords) (q:(NSA.Arr ((NSA.fixed ℕ)) (HPerm z.coords))),
     (∀ i,r.addr (π i)= r.addr i)∧ q 0= 1∧
     (∀ k,∃ α:HPerm A,(∀ a,tag (α a)= tag a)∧ ∀ i,
       q (k+1) i= q k i∨ q (k+1) i= r.boost α (q k i))∧
     (∀ i j,i∈ r.safe→ r.pocketKey tag i= r.pocketKey tag j→
      r.addr (q d (π i))= r.addr (q d (π j))):=by
 obtain ⟨j,X,U,i,a⟩:=pair_rep_hy z.coords A
 obtain ⟨b,Y,u⟩:=(rep_std j Type).exists_rep R
 obtain ⟨c,V,v⟩:=(rep_std b.stage Type).exists_rep T
 obtain ⟨f,M,o⟩:=(rep_std c.stage ℕ).exists_rep m
 obtain ⟨g,D,y⟩:=(rep_std f.stage ℕ).exists_rep d
 have ix:=(((i.reidx b).reidx c).reidx f).reidx g
 have ax:=(((a.reidx b).reidx c).reidx f).reidx g
 have rx:=((u.reidx c).reidx f).reidx g
 have tx:=(v.reidx f).reidx g
 have mx:=o.reidx g
 obtain ⟨k,E,p⟩:=(rep_equiv ix (rep_prod ax (rep_prod (rep_hfin mx) rx))).exists_rep r.loc
 obtain ⟨l,F,q⟩:=(rep_arr (ax.reidx k) (tx.reidx k)).exists_rep tag
 have fin:=(rep_finite ((ax.reidx k).reidx l)).mp (show IsHFinite A from Fact.out)
 have bit:=(ple ((mx.reidx k).reidx l) (ppow (rep_std _ (2:ℕ)) ((y.reidx k).reidx l))).mp h
 obtain ⟨s,_,ok⟩:=reindex_of_eventually (fin.and bit)
 let I (t:Sample):=X (b (c (f (g (k (l (s t)))))))
 let J (t:Sample):=U (b (c (f (g (k (l (s t)))))))
 have ai:=((ix.reidx k).reidx l).reidx s
 have aa:=((ax.reidx k).reidx l).reidx s
 have ar:=((rx.reidx k).reidx l).reidx s
 have am:=((mx.reidx k).reidx l).reidx s
 have ad:=((y.reidx k).reidx l).reidx s
 have atg:=((tx.reidx k).reidx l).reidx s
 have ae:=(p.reidx l).reidx s
 have af:=q.reidx s
 letI:∀ t,Finite (J t):=fun t=>(ok t).1
 choose P Q pre start layer last using
   fun t:Sample=>Sorter.path (E (l (s t))) (F (s t)) (D (k (l (s t)))) (ok t).2
 obtain ⟨π,hp⟩:=(rep_equiv ai ai).exists_represented P
 obtain ⟨q,hq⟩:=(rep_arr (rep_std s.stage ℕ) (rep_equiv ai ai)).exists_represented Q
 refine ⟨π,q,?_,?_,?_,?_⟩
 · intro x
   obtain ⟨w,B,t⟩:=ai.exists_rep x
   have z:=ai.reidx w
   have a:=aa.reidx w
   have o:=rep_prod (rep_hfin (am.reidx w)) (ar.reidx w)
   have u:=rep_prod a o
   have e:=ae.reidx w
   exact ((rep_ifst a o (rep_hevalEq z u e (rep_hevalEq z z (hp.reidx w) t))).eq_iff
     (rep_ifst a o (rep_hevalEq z u e t))).mpr (Eventually.of_forall fun j=>pre (w j) _)
 · apply HEquiv.ext
   intro x
   rw [HPerm.one_apply]
   obtain ⟨w,B,t⟩:=ai.exists_rep x
   have z:=ai.reidx w
   have u:=rep_ieval (rep_std _ ℕ) (rep_equiv z z) (hq.reidx w) (rep_std _ (0:ℕ))
   refine ((rep_hevalEq z z u t).eq_iff t).mpr (Eventually.of_forall fun j=>?_)
   exact DFunLike.congr_fun (start (w j)) (B j)
 · intro n
   obtain ⟨w,N,t⟩:=(rep_std s.stage ℕ).exists_rep n
   choose G key move using fun i=>layer (w i) (N i)
   have a:=aa.reidx w
   obtain ⟨α,ha⟩:=(rep_equiv a a).exists_represented G
   refine ⟨α,?_,?_⟩
   · intro x
     obtain ⟨o,B,b⟩:=a.exists_rep x
     have u:=a.reidx o
     have y:=(atg.reidx w).reidx o
     have g:=(af.reidx w).reidx o
     exact ((rep_ieval u y g (rep_hevalEq u u (ha.reidx o) b)).eq_iff
       (rep_ieval u y g b)).mpr (Eventually.of_forall fun j=>key (o j) _)
   · intro x
     obtain ⟨o,B,b⟩:=(ai.reidx w).exists_rep x
     have z:=(ai.reidx w).reidx o
     have u:=a.reidx o
     have h:=rep_prod (rep_hfin ((am.reidx w).reidx o)) ((ar.reidx w).reidx o)
     have e:=(ae.reidx w).reidx o
     have g:=(hq.reidx w).reidx o
     have r1:=rep_hevalEq z z (rep_ieval (rep_std _ ℕ) (rep_equiv z z) g (t.reidx o)) b
     have r2:=rep_hevalEq z z (rep_ieval (rep_std _ ℕ) (rep_equiv z z) g (pa (t.reidx o) (po _))) b
     have r3:=rep_hevalEq z (rep_prod u h) e r1
     have r4:=rep_hevalEq z (rep_prod u h) e r2
     have dx:=rep_hevalEq u u (ha.reidx o) (rep_ifst u h r3)
     suffices d:q (n+1) x=q n x∨ r.loc (q (n+1) x)=ipair (α (r.addr (q n x))) (r.guest (q n x)) by
      refine d.imp_right fun g=>r.ext_coord ?_ ?_
      · rw [addr_boost];unfold addr;rw [g,ifst_ipair];rfl
      · rw [guest_boost];unfold guest;rw [g,isnd_ipair];rfl
     refine (tr_or _ _ _ _ (r2.eq_iff r1) (r4.eq_iff (rep_ipair u h dx (rep_isnd u h r3)))).mpr
       (Eventually.of_forall fun j=>?_)
     refine (move (o j) (B j)).imp_right fun hh=>?_
     rw [hh]
     exact (E (l (s (w (o j))))).apply_symm_apply _
 · intro x y hx he
   obtain ⟨w,B,b⟩:=ai.exists_rep x
   obtain ⟨o,C,c⟩:=(ai.reidx w).exists_rep y
   have z:=(ai.reidx w).reidx o
   have u:=(aa.reidx w).reidx o
   have m:=(am.reidx w).reidx o
   have r':=(ar.reidx w).reidx o
   have t:=(atg.reidx w).reidx o
   have m':=rep_hfin m
   have h:=rep_prod m' r'
   have a:=rep_prod u h
   have e:=(ae.reidx w).reidx o
   have f:=(af.reidx w).reidx o
   have pi:=(hp.reidx w).reidx o
   have qd:=rep_ieval (rep_std _ ℕ) (rep_equiv z z) ((hq.reidx w).reidx o) ((ad.reidx w).reidx o)
   have xi:=b.reidx o
   have xx:=rep_hevalEq z a e xi
   have yy:=rep_hevalEq z a e c
   have vx:=rep_ifst m' r' (rep_isnd u h xx)
   have vy:=rep_ifst m' r' (rep_isnd u h yy)
   have kx:=rep_ieval u t f (rep_ifst u h xx)
   have ky:=rep_ieval u t f (rep_ifst u h yy)
   have l:=(ple (rep_hcard u) (rep_hval m vx)).mp ((safeMem86 r x).mp hx)
   have g:=((rep_ipair t m' kx vx).eq_iff (rep_ipair t m' ky vy)).mp he
   have ex:=rep_ifst u h (rep_hevalEq z a e (rep_hevalEq z z qd (rep_hevalEq z z pi xi)))
   have ey:=rep_ifst u h (rep_hevalEq z a e (rep_hevalEq z z qd (rep_hevalEq z z pi c)))
   refine (ex.eq_iff ey).mpr ?_
   filter_upwards [l,g] with j a eq
   exact last (w (o j)) _ _ a (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
set_option synthInstance.maxSize 2048 in
omit [Testable (Dice n)] in
set_option maxHeartbeats 880000 in
theorem safe_solid (p:z.Scope)
  (l:hcard A≤ m)
  (wide:(PE86 (z.G.v) ((hcard A:(NSA.fixed ℝ))/ m) (0))):
  p.Solid r.safe:=by
 have ne:Nonempty (HFin m):=⟨ifst (r.guest (Classical.choice z.coords_nonempty))⟩
 let n':=m- hcard A
 have dense:(PE86 (z.G.v) ((hcard (HFin n'):(NSA.fixed ℝ))/ (hcard (HFin m):(NSA.fixed ℝ))) (1)):=by
  have v:(hcard (HFin n'):(NSA.fixed ℝ))/ (hcard (HFin m):(NSA.fixed ℝ))=
     1- (hcard A:(NSA.fixed ℝ))/ m:=by
    rw [hcard_hFin,hcard_hFin]
    obtain ⟨j,a,b,ha,hb⟩:=pair_rep_hy m (hcard A)
    obtain ⟨r,x,_⟩:=(rep_hfin ha).exists_rep (Classical.choice ne)
    have h:=ha.reidx r
    have g:=hb.reidx r
    refine ((pd (phnat (α:=ℝ) (ps h g)) (phnat h)).eq_iff
     (ps (po _) (pd (phnat g) (phnat h)))).mpr ?_
    filter_upwards [(ple g h).mp l] with i hi
    have u:=Fin.pos (x i)
    rw [Nat.cast_sub hi,sub_div,div_self (by positivity)]
  rw [v]
  have w:=(AlmostEq.refl 1).sub wide
  rw [sub_zero] at w
  exact w
 obtain ⟨e,g⟩: ∃ e:HEquiv z.coords ((NSA.ProdObj (HFin m) (((NSA.ProdObj (A) (R)))))),
    ∀ i,hcard A≤ hval (ifst (e i))→ i∈ r.safe:=by
  obtain ⟨t,X,U,hX,hU⟩:=pair_rep_hy z.coords A
  obtain ⟨y,Y,hY⟩:=(rep_std t (Type 0)).exists_rep R
  obtain ⟨u,N,hN⟩:=(rep_std y.stage ℕ).exists_rep m
  have i:=(hX.reidx y).reidx u
  have a:=(hU.reidx y).reidx u
  have b:=hY.reidx u
  have l:=rep_hfin hN
  obtain ⟨k,f,hf⟩:=(rep_equiv i (rep_prod a (rep_prod l b))).exists_rep r.loc
  let sw (s):X (y (u (k s)))≃ (Fin (N (k s))× U (y (u (k s)))× Y (u (k s))):=
    (f s).trans ⟨fun q=>(q.2.1,q.1,q.2.2),fun q=>(q.2.1,q.1,q.2.2),fun _=>rfl,fun _=>rfl⟩
  obtain ⟨e,he⟩:=(rep_equiv (i.reidx k) (rep_prod (l.reidx k)
    (rep_prod (a.reidx k) (b.reidx k)))).exists_represented sw
  refine ⟨e,fun x h=>(safeMem86 r x).mpr ?_⟩
  obtain ⟨w,q,hq⟩:=(i.reidx k).exists_rep x
  have s:=(i.reidx k).reidx w
  have aa:=(a.reidx k).reidx w
  have bb:=(b.reidx k).reidx w
  have ll:=(l.reidx k).reidx w
  have v:=rep_ifst ll (rep_prod aa bb) (rep_hevalEq s (rep_prod ll (rep_prod aa bb)) (he.reidx w) hq)
  have d:=rep_ifst ll bb (rep_isnd aa (rep_prod ll bb) (rep_hevalEq s (rep_prod aa (rep_prod ll bb)) (hf.reidx w) hq))
  unfold guest
  rw [← v.unique d]
  exact h
 obtain ⟨u,a,b⟩: ∃ u:(NSA.Arr (HFin n') (HFin m)),
    Function.Injective u∧ ∀ x,hcard A≤ hval (u x):=by
  obtain ⟨j,a,b,ha,hb⟩:=pair_rep_hy m (hcard A)
  let v (i) (x:Fin (a i- b i)):Fin (a i):=⟨b i+ x.val,by omega⟩
  have n:=rep_hfin (ps ha hb)
  have m':=rep_hfin ha
  obtain ⟨f,hf⟩:=(rep_arr n m').exists_represented v
  refine ⟨f,?_,?_⟩
  · intro x y h
    obtain ⟨r,u,hu⟩:=n.exists_rep x
    obtain ⟨t,w,hw⟩:=(n.reidx r).exists_rep y
    have e:=(n.reidx r).reidx t
    have g:=(m'.reidx r).reidx t
    have k:=(hf.reidx r).reidx t
    apply ((hu.reidx t).eq_iff hw).mpr
    filter_upwards [((rep_ieval e g k (hu.reidx t)).eq_iff (rep_ieval e g k hw)).mp h] with i hi
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hi))
  · intro x
    obtain ⟨r,u,hu⟩:=n.exists_rep x
    have t:=rep_ieval (n.reidx r) (m'.reidx r) (hf.reidx r) hu
    exact (ple (hb.reidx r) (rep_hval (ha.reidx r) t)).mpr
     (Filter.Eventually.of_forall fun _=>Nat.le_add_right _ _)
 refine solid_chunk e u a dense fun i ⟨x,q⟩=>g i ?_
 rw [← q];exact b x
variable (P:r.Loom p) (F:Inkpot p A)
 (factor:∀ a b,tag a= tag b→ F.val.val a= F.val.val b)
include factor
theorem play (σ:HPerm z.coords) (α:HPerm A)
  (h:∀ a,tag (α a)= tag a)
  (k:∀ i,σ i= i∨ σ i= r.boost α i):
  (p.tint σ).image (r.pave P F)≤ r.pave P F:=by
 let s:IPred z.coords:=(ppred fun i=>σ i= i)
 have ms (i):i∈s↔ σ i=i:=by
  obtain ⟨j,X,h⟩:=exists_rep_hy z.coords
  obtain ⟨r,f,u⟩:=(rep_equiv h h).exists_rep σ
  have t:=h.reidx r
  obtain ⟨g,l⟩:=(rep_arr t (rep_std r.stage Prop)).exists_represented (fun j x=>f j x=x)
  refine mem86 (p:=fun x=>σ x=x) g ?_ i
  intro x
  obtain ⟨k,w,e⟩:=t.exists_rep x
  have v:=t.reidx k
  exact (rep_truth (rep_ieval v (rep_std _ Prop) (l.reidx k) e)).trans
   ((rep_hevalEq v v (u.reidx k) e).eq_iff e).symm
 have go (t) (τ:HPerm z.coords) (e:∀ i,i∈ t→ σ i= τ i)
   (a:(p.tint τ).image (r.pave P F)= r.pave P F):
   (p.tint σ).image ((p.shade t).image (r.pave P F))≤ r.pave P F:=by
  rw [(r.solid p).slice σ τ t (fun i g _=>e i g)]
  exact ((p.tint τ).hom.image_mono ((r.pave_addr P F).shade_le t)).trans_eq a
 refine split_test s (go s 1 (fun i b=>by rw [HPerm.one_apply];exact (ms i).mp b)
  (by simp)) (go _ (r.boost α) (fun i b=>(k i).resolve_left (by rwa [other_mem,ms] at b))
   (r.pave_boost P α fun a=>factor _ _ (h a).symm))
theorem pocket (d:(NSA.fixed ℕ))
  (hd:z.G.Mod d) (bits:m≤ 2^d)
  (l:hcard A≤ m) (wide:(PE86 (z.G.v) ((hcard A:(NSA.fixed ℝ))/ m) (0))):
  p.Buttoned (r.pocketKey tag) (r.pave P F):=by
 obtain ⟨π,q,pre,start,layer,last⟩:=r.sorting tag d bits
 let U:=r.pave P F
 let τ:=q d* π
 have a:=r.pave_addr P F
 have inv:(p.tint τ).image U= U:=by
  dsimp only [τ]
  rw [tint_mul,Iso.image_mul,a.tint_fix π pre]
  apply Sub.eq_of_le_of_dim_ge _ ((p.tint _).dim_image _).ge
  refine follow_image hd (fun j=>p.tint (q j)) (fun _=>U)
   (by rw [start,tint_one]) fun j _=>?_
  obtain ⟨α,h,k⟩:=layer j
  refine ⟨p.tint (q (j+1)* (q j)⁻¹),by rw [← tint_mul,inv_mul_cancel_right],
   r.play tag P F factor _ α h (fun i=>?_)⟩
  simpa using k ((q j)⁻¹ i)
 have w:p.Buttoned (fun i=>r.addr (τ i)) ((p.tint τ⁻¹).image U):=
  a.tint_key _ (fun i j h=>by simpa using h)
 rw [← inv,tint_inv,Iso.inv_image_image] at w
 exact w.onGood (r.safe_solid p l wide) fun i j g _ e=>by
  rw [show τ= q d* π from rfl,HPerm.mul_apply,HPerm.mul_apply]
  exact last i j g e
end Pier
end OAI.NumberTheory.RankCircuits.Butterfly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
open Station.Scope Butterfly HX.Swatch
variable (z:Archive)
def mouth:(NSA.Arr (Addr z.E) (Span z.E)):=
 (opack fun x=>ipair (ifst (isnd x)) (ifst (ifst x)))
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
private lemma mouthAux86 (x:Addr z.E):
 (mouthEquiv86 (Actor z.E) (Leaf.EPR z.E) (Facade z.E) (Extra z.E)) x=(ipair (ipair (ifst (isnd x)) (ifst (ifst x))) (ipair (isnd (ifst x)) (isnd (isnd x)))):=by
 obtain ⟨ra,_,ha⟩:=(rep_std .first Type).exists_rep (Actor z.E)
 obtain ⟨rb,_,hb⟩:=(rep_std ra.stage Type).exists_rep (Leaf.EPR z.E)
 obtain ⟨rc,_,hc⟩:=(rep_std rb.stage Type).exists_rep (Facade z.E)
 obtain ⟨rd,_,hd⟩:=(rep_std rc.stage Type).exists_rep (Extra z.E)
 have ua:=(((ha.reidx rb).reidx rc).reidx rd)
 have ub:=((hb.reidx rc).reidx rd)
 have uc:=(hc.reidx rd)
 have ud:=hd
 obtain ⟨r,X,h⟩:=(rep_prod (rep_prod ua ub) (rep_prod uc ud)).exists_rep x
 have ua:=ua.reidx r
 have ub:=ub.reidx r
 have uc:=uc.reidx r
 have ud:=ud.reidx r
 have w1:=rep_ifst (rep_prod ua ub) (rep_prod uc ud) h
 have w11:=rep_ifst ua ub w1
 have w12:=rep_isnd ua ub w1
 have w2:=rep_isnd (rep_prod ua ub) (rep_prod uc ud) h
 have w21:=rep_ifst uc ud w2
 have w22:=rep_isnd uc ud w2
 have eval86:NSA.Rep r.stage (mouthEquiv86 (Actor z.E) (Leaf.EPR z.E) (Facade z.E) (Extra z.E)) _:=rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp zm ua) ub) uc) ud)
 have w:=rep_hevalEq (rep_prod (rep_prod ua ub) (rep_prod uc ud)) (rep_prod (rep_prod uc ua) (rep_prod ub ud)) eval86 h
 exact w.unique (rep_ipair (rep_prod uc ua) (rep_prod ub ud) (rep_ipair uc ua w21 w11) (rep_ipair ub ud w12 w22))
private theorem mouthAt86 (x:Addr z.E):
 z.mouth x=ipair (ifst (isnd x)) (ifst (ifst x)):=
 opack_apply (f:=fun x:Addr z.E=>ipair (ifst (isnd x)) (ifst (ifst x)))
  (legal_fun fun _ _ h=>(legal_ipair.map (legal_ifst.map (legal_isnd.map h))).app
   (legal_ifst.map (legal_ifst.map h))) x
theorem mouth_avg {f:Span z.E→z.main.G.R} (h:Legal f):
  ravg (fun x=>f (z.mouth x))=ravg f:=by
 let e:HEquiv (Addr z.E) ((NSA.ProdObj (Span z.E) ((NSA.ProdObj (Leaf.EPR z.E) (Extra z.E))))):=
  mouthEquiv86 (Actor z.E) (Leaf.EPR z.E) (Facade z.E) (Extra z.E)
 have l (x):z.mouth x=ifst (e x):=by
  dsimp only [e]
  rw [mouthAt86,z.mouthAux86,ifst_ipair]
 simp_rw [l]
 have k:Legal (fun y:ProdObj (Span z.E) (ProdObj (Leaf.EPR z.E) (Extra z.E))=>f (ifst y)):=
  legal_fun fun _ _ a=>h.map (legal_ifst.map a)
 rw [OAI.NumberTheory.EllipticRank.SAM.ravg_equiv e _ k,ravg_prod k]
 simp
def taw:HPerm z.main.coords:=
 perm86 z.Spect (Active z.E) (Facade z.E) (ProdObj (Extra z.E) Scratch) Radix
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
private lemma berth86 (x:z.main.coords):
 z.berth x=(ipair (ipair (ifst (isnd (ifst x))) (ipair (ifst (ifst (isnd (isnd (ifst x))))) (ifst (isnd (ifst (isnd (isnd (ifst x)))))))) (ipair (isnd (isnd (ifst (isnd (isnd (ifst x)))))) (ipair (ifst (ifst x)) (ipair (isnd (isnd (isnd (ifst x)))) (isnd x))))):=by
 obtain ⟨ra,_,ha⟩:=(rep_std .first Type).exists_rep z.Spect
 obtain ⟨rb,_,hb⟩:=(rep_std ra.stage Type).exists_rep (Active z.E)
 obtain ⟨rc,_,hc⟩:=(rep_std rb.stage Type).exists_rep (Facade z.E)
 obtain ⟨rd,_,hd⟩:=(rep_std rc.stage Type).exists_rep (Extra z.E)
 obtain ⟨re,_,he⟩:=(rep_std rd.stage Type).exists_rep Scratch
 obtain ⟨rf,_,hf⟩:=(rep_std re.stage Type).exists_rep Radix
 have ua:=(((((ha.reidx rb).reidx rc).reidx rd).reidx re).reidx rf)
 have ub:=((((hb.reidx rc).reidx rd).reidx re).reidx rf)
 have uc:=(((hc.reidx rd).reidx re).reidx rf)
 have ud:=((hd.reidx re).reidx rf)
 have ue:=(he.reidx rf)
 have uf:=hf
 obtain ⟨r,X,h⟩:=(rep_prod (rep_prod ua (rep_prod ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf))) uc).exists_rep x
 have ua:=ua.reidx r
 have ub:=ub.reidx r
 have uc:=uc.reidx r
 have ud:=ud.reidx r
 have ue:=ue.reidx r
 have uf:=uf.reidx r
 have w1:=rep_ifst (rep_prod ua (rep_prod ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf))) uc h
 have w11:=rep_ifst ua (rep_prod ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf)) w1
 have w12:=rep_isnd ua (rep_prod ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf)) w1
 have w121:=rep_ifst ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf) w12
 have w122:=rep_isnd ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf) w12
 have w1221:=rep_ifst (rep_prod uc (rep_prod ud ue)) uf w122
 have w12211:=rep_ifst uc (rep_prod ud ue) w1221
 have w12212:=rep_isnd uc (rep_prod ud ue) w1221
 have w122121:=rep_ifst ud ue w12212
 have w122122:=rep_isnd ud ue w12212
 have w1222:=rep_isnd (rep_prod uc (rep_prod ud ue)) uf w122
 have w2:=rep_isnd (rep_prod ua (rep_prod ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf))) uc h
 have eval86:NSA.Rep r.stage z.berth _:=rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp (zp (zp zm ua) ub) uc) ud) ue) uf)
 have w:=rep_hevalEq (rep_prod (rep_prod ua (rep_prod ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf))) uc) (rep_prod (rep_prod ub (rep_prod uc ud)) (rep_prod ue (rep_prod ua (rep_prod uf uc)))) eval86 h
 exact w.unique (rep_ipair (rep_prod ub (rep_prod uc ud)) (rep_prod ue (rep_prod ua (rep_prod uf uc))) (rep_ipair ub (rep_prod uc ud) w121 (rep_ipair uc ud w12211 w122121)) (rep_ipair ue (rep_prod ua (rep_prod uf uc)) w122122 (rep_ipair ua (rep_prod uf uc) w11 (rep_ipair uf uc w1222 w2))))
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
private lemma taw86 (x:z.main.coords):
 z.taw x=(ipair (ipair (ifst (ifst x)) (ipair (ifst (isnd (ifst x))) (ipair (ipair (isnd x) (isnd (ifst (isnd (isnd (ifst x)))))) (isnd (isnd (isnd (ifst x))))))) (ifst (ifst (isnd (isnd (ifst x)))))):=by
 obtain ⟨ra,_,ha⟩:=(rep_std .first Type).exists_rep z.Spect
 obtain ⟨rb,_,hb⟩:=(rep_std ra.stage Type).exists_rep (Active z.E)
 obtain ⟨rc,_,hc⟩:=(rep_std rb.stage Type).exists_rep (Facade z.E)
 obtain ⟨rd,_,hd⟩:=(rep_std rc.stage Type).exists_rep (ProdObj (Extra z.E) Scratch)
 obtain ⟨re,_,he⟩:=(rep_std rd.stage Type).exists_rep Radix
 have ua:=((((ha.reidx rb).reidx rc).reidx rd).reidx re)
 have ub:=(((hb.reidx rc).reidx rd).reidx re)
 have uc:=((hc.reidx rd).reidx re)
 have ud:=(hd.reidx re)
 have ue:=he
 obtain ⟨r,X,h⟩:=(rep_prod (rep_prod ua (rep_prod ub (rep_prod (rep_prod uc ud) ue))) uc).exists_rep x
 have ua:=ua.reidx r
 have ub:=ub.reidx r
 have uc:=uc.reidx r
 have ud:=ud.reidx r
 have ue:=ue.reidx r
 have w1:=rep_ifst (rep_prod ua (rep_prod ub (rep_prod (rep_prod uc ud) ue))) uc h
 have w11:=rep_ifst ua (rep_prod ub (rep_prod (rep_prod uc ud) ue)) w1
 have w12:=rep_isnd ua (rep_prod ub (rep_prod (rep_prod uc ud) ue)) w1
 have w121:=rep_ifst ub (rep_prod (rep_prod uc ud) ue) w12
 have w122:=rep_isnd ub (rep_prod (rep_prod uc ud) ue) w12
 have w1221:=rep_ifst (rep_prod uc ud) ue w122
 have w12211:=rep_ifst uc ud w1221
 have w12212:=rep_isnd uc ud w1221
 have w1222:=rep_isnd (rep_prod uc ud) ue w122
 have w2:=rep_isnd (rep_prod ua (rep_prod ub (rep_prod (rep_prod uc ud) ue))) uc h
 have eval86:NSA.Rep r.stage z.taw _:=rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp (zp zm ua) ub) uc) ud) ue)
 have w:=rep_hevalEq (rep_prod (rep_prod ua (rep_prod ub (rep_prod (rep_prod uc ud) ue))) uc) (rep_prod (rep_prod ua (rep_prod ub (rep_prod (rep_prod uc ud) ue))) uc) eval86 h
 exact w.unique (rep_ipair (rep_prod ua (rep_prod ub (rep_prod (rep_prod uc ud) ue))) uc (rep_ipair ua (rep_prod ub (rep_prod (rep_prod uc ud) ue)) w11 (rep_ipair ub (rep_prod (rep_prod uc ud) ue) w121 (rep_ipair (rep_prod uc ud) ue (rep_ipair uc ud w2 w12212) w1222))) w12211)
private theorem twice86 (i:z.main.coords):z.taw (z.taw i)=i:=by
 simp only [taw86,ifst_ipair,isnd_ipair,ipair_eta]
set_option maxHeartbeats 750000 in
private theorem scr86 {I:NSA.Obj.{0}} (tag:Arr (Span z.E) I) (i:z.main.coords):
 z.scrKey tag i=ipair (tag (ipair (isnd i) (ifst (ifst (isnd (ifst i))))))
  (isnd (isnd (ifst (isnd (isnd (ifst i)))))):=by
 unfold scrKey
 apply opack_apply
 refine legal_fun fun _ _ h=>?_
 have a:=legal_isnd.map (legal_ifst.map h)
 exact (legal_ipair.map ((legal_ieval_const tag).map
   ((legal_ipair.map (legal_isnd.map h)).app (legal_ifst.map (legal_ifst.map a))))).app
   (legal_isnd.map (legal_isnd.map (legal_ifst.map (legal_isnd.map a))))
set_option maxHeartbeats 700000 in
private theorem actor86 (i:Span z.E):actorTag z.E i=isnd i:=by
 exact opack_apply legal_isnd _
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
private theorem string86 {I:NSA.Obj.{0}} (tag:Arr (Actor z.E) I) (i:z.lanes):
 z.stringKey tag i=ipair (tag (ifst (ifst (isnd i)))) (isnd (isnd (ifst (isnd (isnd i))))):=by
 unfold stringKey
 apply opack_apply
 refine legal_fun fun _ _ h=>?_
 have a:=legal_isnd.map h
 exact (legal_ipair.map ((legal_ieval_const tag).map (legal_ifst.map (legal_ifst.map a)))).app
  (legal_isnd.map (legal_isnd.map (legal_ifst.map (legal_isnd.map a))))
variable (p:z.main.Scope)
abbrev Ferry:=Inkpot p (Span z.E)
def fleet (F:z.Ferry p):Inkpot p (Addr z.E):=
 ⟨⟨fun x=>F.val.val (z.mouth x),legal_fun fun _ _ a=>F.val.property.map ((legal_ieval_const z.mouth).map a)⟩,fun _=>F.property _⟩
theorem legal_fleet:Legal (z.fleet p):=by
 refine legal_fun fun _ F a=>?_
 change Plot (fun i x=>(F i).val.val (z.mouth x))
 exact plot_fun fun _ r _ k=>((plot_val (plot_val a)).reindex r).app ((legal_ieval_const z.mouth).map k)
variable [z.main.C.FullStock]
def loom:z.marina.Loom p:=Classical.choice (z.marina.wing p).has_press
def armada (F:z.Ferry p):=z.marina.pave (z.loom p) (z.fleet p F)
def canal (F:z.Ferry p):=(p.tint z.taw).image (z.armada p F)
theorem legal_canal:Legal (z.canal p):=by
 refine legal_fun fun I _ h=>?_
 have a:=legal_auto p.tape I
 exact (((Hom.legal_image.map a).app a).app (legal_auto (p.tint z.taw).hom I)).app
  ((z.marina.legal_pave (z.loom p)).map ((z.legal_fleet p).map h))
theorem canal_flat (x:p.tape.Sub) (t:p.Tight x):
  z.canal p (Inkpot.flat _ x t)=x:=by
 have e:z.armada p (Inkpot.flat _ x t)=x:=z.marina.pave_flat (z.loom p) x t
 rw [canal,e];exact t.tint_fix _ (fun _=>rfl)
theorem canal_dim (F:z.Ferry p):(z.canal p F).dim=F.val.vol:=by
 rw [canal,HX.Obj.Iso.dim_image,armada,Pier.pave_dim]
 exact z.mouth_avg (f:=fun x=>(F.val.val x).dim) (legal_fun fun _ _ h=>(HX.Obj.Sub.legal_dim.map (legal_auto p.tape).plot).app (F.val.property.map h))
theorem canal_leak (F H:z.Ferry p):(z.canal p F).leak (z.canal p H)=F.val.loss H.val:=by
 rw [canal,canal,HX.Obj.Iso.leak_image,armada,armada,Pier.pave_leak]
 exact z.mouth_avg (f:=fun x=>(F.val.val x).leak (H.val.val x)) (legal_fun fun _ _ h=>((HX.Obj.Sub.legal_leak.map (legal_auto p.tape).plot).app (F.val.property.map h)).app (H.val.property.map h))
theorem canal_button (F:z.Ferry p) {I:NSA.Obj.{0}} (tag:(NSA.Arr (Span z.E) (I)))
  (e:∀ i j,tag i=tag j→F.val.val i=F.val.val j):
  p.Buttoned (z.scrKey tag) (z.canal p F):=by
 obtain ⟨d,hd,bits⟩:=z.marina_short
 let k:(NSA.Arr (Addr z.E) (I)):=(icomp tag z.mouth)
 have h (a):k a=tag (z.mouth a):=icomp_apply _ _ _
 have g:=z.marina.pocket k (z.loom p) (z.fleet p F)
  (fun i j a=>e _ _ (by rwa [← h,← h])) d hd bits z.marina_wide.1 z.marina_wide.2
 refine g.tint_key z.taw fun i j c=>?_
 simp only [Pier.pocketKey,h,Pier.addr,Pier.guest]
 change ipair (tag (z.mouth (ifst (z.berth i)))) (ifst (isnd (z.berth i)))=
  ipair (tag (z.mouth (ifst (z.berth j)))) (ifst (isnd (z.berth j)))
 simp only [scr86,taw86,berth86,mouthAt86,ifst_ipair,isnd_ipair] at c ⊢
 exact c
theorem canal_eq (F:z.Ferry p)
  (e:∀ i j,isnd i=isnd j→F.val.val i=F.val.val j):
  z.canal p F=z.armada p F:=by
 have h:=z.canal_button p F (actorTag z.E)
  (fun i j a=>e i j (by rwa [actor86,actor86] at a))
 have g:=h.tint_fix z.taw⁻¹ (by
  intro i
  have eq:z.taw⁻¹ i=z.taw i:=by
   apply (HEquiv.equiv z.taw).injective
   exact (HPerm.apply_inv_self _ _).trans (z.twice86 i).symm
  rw [eq,scr86,scr86,actor86,actor86]
  simp only [taw86,ifst_ipair,isnd_ipair])
 rw [← g,tint_inv,canal,HX.Obj.Iso.inv_image_image]
end OAI.NumberTheory.RankCircuits.Archive
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
open Station.Scope Butterfly HX.Obj
variable (z:Archive) [z.Ukulele]
def pep (f:HPerm (Actor z.E)):HPerm z.lanes:=
 pprod 1 (pprod (pprod f 1) 1)
theorem pep_act (f:HPerm (Actor z.E)):
   z.pilotZ (awaken z.E (z.k.pm f))=z.scope.tint (pprod (z.pep f) 1):=by
 rw [awaken,z.k.strand_pm]
 apply Iso.hom_injective
 rw [z.pilotZ_hom (z.k.audition_pm _)]
 have hs:=z.main_slots
 refine Eq.trans ?_ (z.main.play_pm hs _)
 have e:z.mainLift (z.k.pm (pprod f 1))=z.k.pm (z.pep f):=by
   rw [mainLift,z.k.strand_pm,z.k.ditto_pm];rfl
 rw [← e]
 apply Hom.ext
 apply z.packed_eq_ver
 · rw [Obs.top_q,Obs.top_unit,Scale.R.val_one]
   exact (Slot.mu35 hs.1).mono z.main.ug35
 · rw [Obs.top_q,NF.price_pm,zero_div]
   rintro ⟨n,b⟩
   rw [abs_zero,mul_zero] at b
   exact (abs_pos.mpr hiSlot.mu_pos.ne').not_ge b
variable [z.main.C.FullStock]
private lemma prod86 {A B:NSA.Obj.{0}} (f:HPerm A) (g:HPerm B) (x:ProdObj A B):
 pprod f g x=ipair (f (ifst x)) (g (isnd x)):=by
 rw [←ipair_eta x,pprod_pair,ifst_ipair,isnd_ipair]
set_option maxHeartbeats 1150000 in
theorem canal_perm (F H:z.Ferry z.scope) (f:HPerm (Actor z.E))
  (e:∀ a i,H.val.val (ipair a (f i))=F.val.val (ipair a i)):
  (z.pilotZ (awaken z.E (z.k.pm f))).image (z.canal z.scope F)=
    z.canal z.scope H:=by
 let α:HPerm (Addr z.E):=pprod (pprod f 1) 1
 have g:pprod (z.pep f) 1*z.taw=z.taw*z.marina.boost α:=by
  apply HEquiv.ext
  intro i
  rw [HPerm.mul_apply,HPerm.mul_apply]
  suffices a:z.taw (pprod (z.pep f) 1 (z.taw i))=z.marina.boost α i by
    rw [←a,twice86]
  apply z.marina.ext_coord
  · rw [Pier.addr_boost]
    change ifst (z.berth _)=α (ifst (z.berth i))
    simp only [pep,α,berth86,taw86,prod86,ifst_ipair,isnd_ipair,HPerm.one_apply,ipair_eta]
  · rw [Pier.guest_boost]
    change isnd (z.berth _)=isnd (z.berth i)
    simp only [pep,berth86,taw86,prod86,ifst_ipair,isnd_ipair,HPerm.one_apply,ipair_eta]
 rw [pep_act,canal,canal,← Iso.image_mul,← tint_mul,g,tint_mul,Iso.image_mul]
 congr 1
 refine z.marina.pave_boost _ _ fun x=>?_
 obtain ⟨a,i,j,k⟩: ∃ a i,z.mouth x=ipair a i∧z.mouth (α x)=ipair a (f i):=by
  refine ⟨ifst (isnd x),ifst (ifst x),z.mouthAt86 x,?_⟩
  simp only [mouthAt86,α,prod86,isnd_ipair,ifst_ipair,HPerm.one_apply]
 change F.val.val (z.mouth x)=H.val.val (z.mouth (α x))
 rw [j,k,e]
theorem canal_drive (s:z.HasStrings) (F:z.Ferry z.scope)
  {I:NSA.Obj.{0}} (tag:(NSA.Arr (Actor z.E) (I)))
  (e:∀ i j,tag (isnd i)=tag (isnd j)→F.val.val i=F.val.val j)
  {A:ActorMat z.E} (a:NF.Audition A)
  (supp:∀ i j,A i j≠ 0→tag i=tag j):
  (z.pilotZ (awaken z.E A)).image (z.canal z.scope F)=z.canal z.scope F:=by
 apply Sub.eq_of_le_of_dim_ge _ ((z.pilotZ _).dim_image _).ge
 rw [z.pilotZ_hom a.awaken]
 refine s tag _ ?_ _ a supp
 intro B h b
 refine Buttoned.pass ?_ h b
 let t:(NSA.Arr (Span z.E) (I)):=(opack fun x=>tag (isnd x))
 have u (i):t i=tag (isnd i):=opack_apply (f:=fun x:Span z.E=>tag (isnd x))
  (legal_fun fun _ _ h=>(legal_ieval_const tag).map (legal_isnd.map h)) i
 refine (z.canal_button z.scope F t (fun i j g=>e i j (by rwa [u,u] at g))).refineKey ?_
 intro i j h
 simp only [string86,scr86,u,isnd_ipair] at h ⊢
 exact h
end OAI.NumberTheory.RankCircuits.Archive
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
open Station.Scope Butterfly HX.Obj
variable (z:Archive)
def fittings:
  HEquiv z.lanes ((NSA.ProdObj (Addr z.E) ((NSA.ProdObj (Scratch) ((NSA.ProdObj (z.Spect) (Radix))))))):=
 lanes86 z.Spect (Active z.E) (Facade z.E) (Extra z.E) Scratch Radix
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
private lemma fit86 (x:z.lanes):
 z.fittings x=(ipair (ipair (ifst (isnd x)) (ipair (ifst (ifst (isnd (isnd x)))) (ifst (isnd (ifst (isnd (isnd x))))))) (ipair (isnd (isnd (ifst (isnd (isnd x))))) (ipair (ifst x) (isnd (isnd (isnd x)))))):=by
 obtain ⟨ra,_,ha⟩:=(rep_std .first Type).exists_rep z.Spect
 obtain ⟨rb,_,hb⟩:=(rep_std ra.stage Type).exists_rep (Active z.E)
 obtain ⟨rc,_,hc⟩:=(rep_std rb.stage Type).exists_rep (Facade z.E)
 obtain ⟨rd,_,hd⟩:=(rep_std rc.stage Type).exists_rep (Extra z.E)
 obtain ⟨re,_,he⟩:=(rep_std rd.stage Type).exists_rep Scratch
 obtain ⟨rf,_,hf⟩:=(rep_std re.stage Type).exists_rep Radix
 have ua:=(((((ha.reidx rb).reidx rc).reidx rd).reidx re).reidx rf)
 have ub:=((((hb.reidx rc).reidx rd).reidx re).reidx rf)
 have uc:=(((hc.reidx rd).reidx re).reidx rf)
 have ud:=((hd.reidx re).reidx rf)
 have ue:=(he.reidx rf)
 have uf:=hf
 obtain ⟨r,X,h⟩:=(rep_prod ua (rep_prod ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf))).exists_rep x
 have ua:=ua.reidx r
 have ub:=ub.reidx r
 have uc:=uc.reidx r
 have ud:=ud.reidx r
 have ue:=ue.reidx r
 have uf:=uf.reidx r
 have w1:=rep_ifst ua (rep_prod ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf)) h
 have w2:=rep_isnd ua (rep_prod ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf)) h
 have w21:=rep_ifst ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf) w2
 have w22:=rep_isnd ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf) w2
 have w221:=rep_ifst (rep_prod uc (rep_prod ud ue)) uf w22
 have w2211:=rep_ifst uc (rep_prod ud ue) w221
 have w2212:=rep_isnd uc (rep_prod ud ue) w221
 have w22121:=rep_ifst ud ue w2212
 have w22122:=rep_isnd ud ue w2212
 have w222:=rep_isnd (rep_prod uc (rep_prod ud ue)) uf w22
 have eval86:NSA.Rep r.stage z.fittings _:=rep_read _ _ _ _ _ _ _ (zp (zp (zp (zp (zp (zp zm ua) ub) uc) ud) ue) uf)
 have w:=rep_hevalEq (rep_prod ua (rep_prod ub (rep_prod (rep_prod uc (rep_prod ud ue)) uf))) (rep_prod (rep_prod ub (rep_prod uc ud)) (rep_prod ue (rep_prod ua uf))) eval86 h
 exact w.unique (rep_ipair (rep_prod ub (rep_prod uc ud)) (rep_prod ue (rep_prod ua uf)) (rep_ipair ub (rep_prod uc ud) w21 (rep_ipair uc ud w2211 w22121)) (rep_ipair ue (rep_prod ua uf) w22122 (rep_ipair ua uf w1 w222)))
def mast (k:(NSA.fixed ℕ)):IPred z.lanes:=
 (ppred fun x=>Dice.plain (z.marina.back (ifst (z.fittings x))) k)
def sway (x:Dice addrBits):HPerm z.lanes:=
 (hetrans (hetrans z.fittings (pprod (z.marina.extendBits (Dice.tumbler x)) 1)) (hsymm z.fittings))
variable {s:Slot} (a:s.Good z.main.u)
abbrev rigAt:=(z.marina.wing (z.main.windowScope a)).rig
theorem rig_mask (k):
  (z.rigAt a).mask k= (z.main.windowScope a).shade (z.main.role (z.mast k)):=by
 change (z.main.windowScope a).shade ((z.marina.wing _).tag k)= _
 congr 1
 apply ipred_ext
 intro i
 rw [Wing.mem_tag]
 change Dice.plain (z.marina.code i) k↔ Truth (icomp (z.mast k) (ipack ifst) i)
 rw [Pier.code_read,icomp_apply,ipack_apply legal_ifst]
 let w:=z.marina.wing (z.main.windowScope a)
 let b:Facade z.E:=isnd i
 let f:IPred z.lanes:=opack fun t=>w.tag k (ipair t b)
 have u (t):Truth (f t)↔Dice.plain (z.marina.back (ifst (z.fittings t))) k:=by
  rw [show f t=w.tag k (ipair t b) from opack_apply (f:=fun t:z.lanes=>w.tag k (ipair t b))
   (legal_fun fun I _ h=>(legal_ieval_const (w.tag k)).map
    ((legal_ipair.map h).app (legal_auto b I))) t]
  refine (w.mem_tag _ _).trans ?_
  change Dice.plain (z.marina.code _) _↔ _
  rw [Pier.code_read]
  change Dice.plain (z.marina.back (ifst (z.berth _))) _↔ _
  simp only [berth86,fit86,ifst_ipair,isnd_ipair]
 change _↔ ifst i∈z.mast k
 rw [mast,Butterfly.Pier.mem86 f u]
 change Dice.plain (z.marina.back (ifst (z.berth _))) _↔ _
 simp only [berth86,fit86,ifst_ipair,isnd_ipair]
set_option maxHeartbeats 900000 in
theorem rig_lane (x):
   (z.rigAt a).xorLane x= (z.main.windowScope a).tint (pprod (z.sway x) 1):=by
 change (z.main.windowScope a).tint (z.marina.board _)= _
 congr 1
 rw [Pier.board_eq]
 apply HEquiv.ext
 intro i
 let f:=z.marina.extendBits (Dice.tumbler x)
 have h:z.fittings (z.sway x (ifst i))=pprod f 1 (z.fittings (ifst i)):=by
   simp only [sway,f,hetrans_apply,happly_symm_apply]
 have m (u:z.main.coords):z.berth u=ipair (ifst (z.fittings (ifst u)))
    (ipair (ifst (isnd (z.fittings (ifst u)))) (ipair (ifst (isnd (isnd (z.fittings (ifst u)))))
     (ipair (isnd (isnd (isnd (z.fittings (ifst u))))) (isnd u)))):=by
   simp only [berth86,fit86,ifst_ipair,isnd_ipair]
 apply z.marina.ext_coord
 · rw [Pier.addr_boost]
   change f (ifst (z.berth _))=ifst (z.berth _)
   simp only [m,prod86,ifst_ipair,isnd_ipair,HPerm.one_apply,h]
 · rw [Pier.guest_boost]
   change isnd (z.berth _)=isnd (z.berth _)
   simp only [m,prod86,ifst_ipair,isnd_ipair,HPerm.one_apply,h]
theorem mask_is_ver (k):
  (z.rigAt a).mask k= z.main.ver s (z.k.panelMask (z.mast k)):=
 (z.rig_mask ..).trans (z.main.play_panel ..).symm
theorem lane_is_ver (x):
  ((z.rigAt a).xorLane x).hom= z.main.ver s (z.k.pm (z.sway x)):=by
 rw [z.rig_lane]
 exact (z.main.play_pm ..).symm
abbrev craft:=z.Ferry (z.main.windowScope a)
abbrev wake (F:z.craft a):=(z.marina.castOff (z.fleet _ F)).val
theorem win [z.main.C.FullStock] (F:z.craft a):
  (z.rigAt a).Impression (z.wake a F) (z.armada _ F):=
 (z.loom _).win _
end OAI.NumberTheory.RankCircuits.Archive
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
open Station.Scope Butterfly XTR
variable (z:Archive)
def avenueFerry (u:Span z.E→z.rawDeck.Sub) (h:PinArray z.scope.pinTests u):
 z.Ferry z.scope:=⟨⟨u,h.legal⟩,fun i=>tight_iff.mpr (h.pinned i)⟩
theorem legal_avenueFerry:Legal z.avenueFerry:=legal_fun fun _ _ h=>plot_fun fun _ r _ _=>h.reindex r
variable [z.main.C.FullStock]
def avenue:z.Paver where
 pins:=z.scope.pinTests
 PureCut:=z.Unblemished
 pave u h:=z.canal z.scope (z.avenueFerry u h)
 pave_legal:=legal_fun fun _ _ a=>plot_fun fun _ r _ h=>(z.legal_canal z.scope).map (((z.legal_avenueFerry.map a).reindex r).app h)
local instance (a:Archive) [a.main.C.FullStock]:a.Paver:=avenue a
theorem avenue_album {c:Concert} [Testable (Lane c.I XTR.lanes)] (d:Album z.main c):
  Nonempty (z.CutRecord c):=by
 obtain ⟨b,t⟩:=z.transferredAlbum d
 exact ⟨b,t⟩
theorem avenue_OK [z.Ukulele] (s:z.HasStrings) {c} (r:z.CutRecord c):z.PaverOK where
 pinned:=by
  rintro _ ⟨_,h,rfl⟩;exact tight_iff.mp (tight_restrict h (p:=z.scope))
 pure_top:=by
  have a:=r.pure (tempZero _) (Classical.arbitrary _) 0
  rwa [r.book.zero,HX.Obj.Flag.cut_zero,ite_eq_left le_rfl] at a
 pure_bot:=by
  have a:=r.pure (tempZero _) (Classical.arbitrary _) 1
  rwa [r.book.zero,HX.Obj.Flag.cut_zero,ite_eq_right (not_le.mpr zero_lt_one)] at a
 pave_const x h:=z.canal_flat z.scope x (tight_iff.mpr (h.pinned (Classical.arbitrary _)))
 pave_dim u h:=z.canal_dim z.scope (z.avenueFerry u h)
 pave_leak u v h g:=z.canal_leak z.scope (z.avenueFerry u h) (z.avenueFerry v g)
 perm {u v h g} f e:=z.canal_perm (z.avenueFerry u h) (z.avenueFerry v g) f e
 drive {u h} _ t e _ a b:=z.canal_drive s (z.avenueFerry u h) t e a b
 project {u h} _ t e _ a b:=
  (z.canal_button z.scope (z.avenueFerry u h) t e).project a (fun i j n=>by
   by_contra c;exact n (b i j c))
end OAI.NumberTheory.RankCircuits.Archive
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
open Station.Scope Butterfly HX.Obj ScaleSeq
variable (z:Archive)
def Afloat {s:Slot} (a:s.Good z.main.u) (F:z.craft a):Prop:=
 ∀ i,∃ U,z.main.FineCut U∧z.main.restrict U s.mu=F.val.val i
theorem mastHigh:hiSlot.Good z.main.u:=z.main_slots
theorem mastLow {s} (l:Low s):s.Good z.main.u:=
 Slot.good37 l.good (ScaleSeq.QS_strictMono.monotone (by decide:20000000≤200000000))
theorem nesting (U) {s} (l:Low s):
  z.main.restrict (z.main.restrict U hiSlot.mu).zone s.mu=z.main.restrict U s.mu:=by
 have f:=z.main.gaps_d.1.le
 have e:=z.main.v_mono (x:=s.mu) (y:=hiSlot.mu) ⟨s.mu_pos.le,(Slot.mu35 (z.mastLow l).1).mono f⟩
  ⟨hiSlot.mu_pos.le,(Slot.mu35 z.mastHigh.1).mono f⟩ (AlmostLE.of_le (by
    have w:0<wickRatio:=inv_pos.mpr (Q_pos _)
    have d:wickRatio≤hsqrt wickRatio:=by
     obtain ⟨p,b⟩:=trop_hsqrt wickRatio
     rw [max_eq_left w.le] at b
     have j:wickRatio≤1:=inv_le_one_of_one_le₀ (VF.N36.one _)
     nlinarith
    have b:2*wickRatio≤(Q 3000000)⁻¹:=by
     rw [wickRatio,←div_eq_mul_inv,div_le_iff₀ (Q_pos _),inv_mul_eq_div,le_div_iff₀ (Q_pos _)]
     exact (K36.cap (by simpa only [mul_one] using Grow.mul (g:=Q 3000000) (Grow.weaken B35.twice) (K36.same _)) (Q_gap (by decide:3000000<10000000)) (Q_pos _)).le
    refine (mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans (l.2.2.2.2.trans ?_)
    change _≤hiSlot.t*hiSlot.I.ell
    rw [hiSlot_eq.2.1,hiSlot_eq.2.2,sq,←mul_assoc,mul_comm]
    exact mul_le_mul d b (mul_pos zero_lt_two w).le (w.le.trans d)))
 apply Sub.zone_injective
 change ((U⊓ z.main.v _⊔ ⊥)⊓ z.main.v _⊔ ⊥)=(U⊓ z.main.v _⊔ ⊥)
 rw [sup_bot_eq,sup_bot_eq,sup_bot_eq,inf_assoc,inf_eq_right.mpr e]
theorem lower (H:z.craft z.mastHigh) (a:z.Afloat z.mastHigh H) {s} (l:Low s):
  ∃ F:z.craft (z.mastLow l),z.Afloat (z.mastLow l) F∧
   ∀ i,∃ U,z.main.FineCut U∧z.main.restrict U s.mu=F.val.val i∧
    z.main.restrict U hiSlot.mu=H.val.val i:=by
 let f i:=z.main.restrict (H.val.val i).zone s.mu
 have b i:∃ U,z.main.FineCut U∧z.main.restrict U s.mu=f i∧
   z.main.restrict U hiSlot.mu=H.val.val i:=by
  obtain ⟨U,u,e⟩:=a i
  exact ⟨_,u,by dsimp only [f];rw [← e,z.nesting _ l],e⟩
 refine ⟨⟨⟨f,legal_fun fun I _ h=>
  (z.main.legal_restrict.map ((Sub.legal_zone.map (legal_auto _ I)).app (H.val.property.map h))).app (legal_auto s.mu I)⟩,fun i=>?_⟩,fun i=>
  (b i).imp (fun _ c=>⟨c.1,c.2.1⟩),b⟩
 change Tight (z.main.windowScope (z.mastLow l)) (f i)
 obtain ⟨U,u,e,_⟩:=b i
 rw [← e]
 exact tight_restrict u
end OAI.NumberTheory.RankCircuits.Archive
end
end
