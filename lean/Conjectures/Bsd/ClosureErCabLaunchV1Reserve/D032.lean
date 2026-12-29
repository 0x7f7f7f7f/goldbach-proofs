import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D028
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D030
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D029
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
namespace ACT.Grid
variable {G:Grouping A} {s:Spec ι} {B:Block G}
variable (L:Grid s B)
abbrev Key:=Square s L.H (L.U*L.V)
def wx:Mom ι:=fun k=>L.r*(if k∈s.axes then B.w k/L.U else B.w k)
def wy:Mom ι:=fun k=>B.t*L.wx k
def wz:Mom ι:=fun k=>(1+B.t)*L.wx k
variable (a:L.Key)
def dx:Mom ι:=fun k=>if h:k∈s.axes then
 knot (B.w k) (Ink.x (a ⟨k,h⟩)) else 0
def dz:Mom ι:=fun k=>if h:k∈s.axes then
 knot (B.w k) (Ink.z (a ⟨k,h⟩)) else 0
def X (j:B.J):=rect (B.C j+L.dx a) L.wx
def Y:=rect (B.D+L.dz a-L.dx a) L.wy
def Z (j:B.J):=rect (B.C j+B.D+L.dz a) L.wz
variable {L a} {j:B.J} {p q:Mom ι}
lemma add (hp:p∈L.X a j) (hq:q∈L.Y a):p+q∈L.Z a j:=by
 intro k
 have h:=hp k
 have h':=hq k
 simp only [Pi.add_apply,Pi.sub_apply,wy,wz,abs_le] at h h' ⊢
 constructor<;> linarith
namespace Good
variable (g:L.Good)
include g
lemma facts (k):
   0<s.P∧s.P≤L.V∧(1+B.t)*L.V≤L.U∧
   0<B.t∧0<L.r∧L.r<1∧0<B.w k:=
 ⟨g.spec.P_pos,g.v,g.u,g.block.t_pos,g.r_pos,g.r_lt,g.block.w_pos k⟩
lemma wx_pos (k):0<L.wx k:=by unfold wx;split<;> (have:=g.block.w_pos k;have:=g.r_pos;have:=g.spec.P_pos.trans_le g.v;have:=(mul_pos (add_pos zero_lt_one g.block.t_pos) this).trans_le g.u;positivity)
lemma wy_pos (k):0<L.wy k:=mul_pos g.block.t_pos (g.wx_pos _)
lemma x_pin (hp:p∈L.X a j) (k:s.axes):
  |p k-B.C j k-knot (B.w k) (Ink.x (a k))| < B.w k/L.U/2:=by
 have h:=hp k
 simp [dx,wx,← sub_sub] at h
 have up:=(mul_pos (add_pos zero_lt_one g.block.t_pos) (g.spec.P_pos.trans_le g.v)).trans_le g.u
 exact h.trans_lt (div_lt_div_of_pos_right (mul_lt_of_lt_one_left (div_pos (g.block.w_pos k) up) g.r_lt) (by norm_num))
lemma wfit (k):
  (1+B.t)*(L.r*(B.w k/L.U))<B.w k/L.V∧
  B.t*(L.r*(B.w k/L.U))<B.w k/L.V:=by
 have f:=g.facts k
 have wp:0<B.w k:=g.block.w_pos k
 have up:0<(L.U:ℝ):=by exact (mul_pos (add_pos zero_lt_one g.block.t_pos) (g.spec.P_pos.trans_le g.v)).trans_le g.u
 have vp:0<(L.V:ℝ):=by exact g.spec.P_pos.trans_le g.v
 constructor<;> field_simp<;> (have l:=mul_lt_of_lt_one_left (mul_pos (add_pos zero_lt_one g.block.t_pos) vp) g.r_lt;have u:=l.trans_le g.u;have v:=mul_lt_mul_of_pos_left u wp;have y:=mul_pos g.r_pos vp;linarith only [v,y,u])
lemma z_pin (hp:p∈L.Z a j) (k:s.axes):
  |p k-(B.C j k+B.D k)-knot (B.w k) (Ink.z (a k))| < B.w k/L.V/2:=by
 have h:=hp k
 simp [dz,wz,wx] at h
 rw [sub_sub]
 refine h.trans_lt ?_
 exact (div_lt_div_iff_of_pos_right (by norm_num:(0:ℝ)<2)).mpr (g.wfit k).1
lemma x_dom (hp:p∈L.X a j):p∈B.bx j:=by
 intro k
 by_cases hk:k∈s.axes
 · have vp:=g.x_pin hp ⟨k,hk⟩
   have w:=abs_knot_add (g.block.w_pos k) (Ink.x (a ⟨k,hk⟩))
   dsimp only at vp
   rw [abs_lt] at vp
   have h:=abs_le.mp (show |knot (B.w k) (Ink.x (a ⟨k,hk⟩))| ≤ B.w k/2-B.w k/L.U/2 from le_sub_iff_add_le.mpr w)
   rw [abs_le]
   constructor<;> linarith only [vp.1,vp.2,h.1,h.2]
 · have h:=hp k
   simp [dx,wx,hk] at h
   linarith only [h,mul_lt_of_lt_one_left (g.block.w_pos k) g.r_lt]
lemma z_interior (hp:p∈L.Z a j):p∈interior (B.bz s j):=by
 refine rect_interior.mpr fun k=> ?_
 by_cases hk:k∈s.axes
 · have vp:=g.z_pin hp ⟨k,hk⟩
   have w:=abs_knot_add (g.block.w_pos k) (Ink.z (a ⟨k,hk⟩))
   dsimp only at vp
   simp [Block.wz,hk]
   rw [abs_lt] at vp
   have h:=abs_le.mp (show |knot (B.w k) (Ink.z (a ⟨k,hk⟩))| ≤ B.w k/2-B.w k/L.V/2 from le_sub_iff_add_le.mpr w)
   rw [abs_lt]
   constructor<;> linarith only [vp.1,vp.2,h.1,h.2]
 · have h:=hp k
   simp [dz,wz,wx,Block.wz,hk] at h ⊢
   linarith only [h,mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left (g.block.w_pos k) g.r_lt) (add_pos zero_lt_one g.block.t_pos)]
lemma z_dom (hp:p∈L.Z a j):p∈B.bz s j:=
 interior_subset (g.z_interior hp)
lemma y_dom (hp:p∈L.Y a):p∈B.by' s:=by
 intro k
 have h:=hp k
 have f:=g.facts k
 by_cases hk:k∈s.axes
 · have d:=Ink.close (a ⟨k,hk⟩) (g.block.w_pos k)
   simp [dz,dx,wy,wx,Block.wy,hk] at h ⊢
   have:=g.wfit k
   have vp:B.w k/L.V≤B.w k/s.P:=by exact div_le_div_of_nonneg_left (g.block.w_pos k).le g.spec.P_pos g.v
   have up:B.w k/L.U≤B.w k/s.P:=by
    exact div_le_div_of_nonneg_left (g.block.w_pos k).le g.spec.P_pos (g.v.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right g.block.t_pos.le)).trans g.u))
   replace this:=this.2.trans_le vp
   rw [mul_div_assoc]
   rw [abs_le] at h d ⊢
   constructor<;> linarith only [vp,up,this,h,d]
 · simp [dz,dx,wy,wx,Block.wy,hk] at h ⊢
   linarith only [h,mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left (g.block.w_pos k) g.r_lt) g.block.t_pos]
end Good
end ACT.Grid
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
namespace Hop.Cert
variable (C:Cert A)
open Filter Topology
def shift (i:C.I) (h:ℝ):=
 h• dir (A.sz (C.z i)).solid.choose
lemma shift_in (i:C.I) {h} (hh:0<h):
  C.shift i h∈interior (A.sz (C.z i)).cone:=
 Sector.smul_interior hh ((Sector.dir_mem_interior_cone _).mpr
  (A.sz (C.z i)).solid.choose_spec)
structure Works (h:ℝ):Prop where
 cert:C.Valid 1
 pos:0<h
 le:h≤C.q
 mix: ∀ i,∀ p∈cuff (C.K i) 0 (1-C.δ) h,∀ r∈cuff (A.sy (C.y i)) 0 C.δ h,
  p+r∈cuff (A.sz (C.z i)) (C.shift i h) 1 h
variable {C}
lemma Valid.works (g:C.Valid 1): ∃ h,C.Works h:=by
 refine Eventually.exists (f:=𝓝[>] 0) ?_
 have q:=g.δ_pos.trans_le g.δ_le
 suffices ∀ᶠ h in 𝓝[>] 0,
     ∀ i,∀ p∈cuff (C.K i) 0 (1-C.δ) h,∀ r∈cuff (A.sy (C.y i)) 0 C.δ h,
      p+r∈cuff (A.sz (C.z i)) (C.shift i h) 1 h by
   filter_upwards [Ioc_mem_nhdsGT q,this] with h hh e
   exact ⟨g,hh.1,hh.2,e⟩
 refine eventually_all.mpr fun i=> ?_
 let X:=(C.K i:Set (Slope ι))
 let Y:=(A.sy (C.y i):Set (Slope ι))
 let U:=interior (A.sz (C.z i)).cone
 have tube: ∀ᶠ s:ℝ×ℝ×ℝ in 𝓝 (0,1-C.δ,C.δ),∀ w∈X×ˢ Y,
     s.2.1• dir w.1+s.2.2• dir w.2-C.shift i s.1∈U:=by
   refine ((C.K i).compact.prod (A.sy (C.y i)).compact)
     |>.eventually_forall_of_forall_eventually fun w hw=>
      (isOpen_interior.preimage (by unfold shift;have hd:=continuous_dir (ι:=ι);fun_prop)).mem_nhds ?_
   rw [mem_preimage]
   simp only [shift,zero_smul,sub_zero]
   rw [← dir_mix (by ring),Sector.dir_mem_interior_cone]
   exact g.mix i _ hw.1 _ hw.2
 obtain ⟨ε,hε,H⟩:=Metric.eventually_nhds_iff.mp tube
 filter_upwards [Ioo_mem_nhdsGT hε] with h hh
 intro p hp r hr
 have a:=cuff_vert hp
 have b:=cuff_vert hr
 constructor
 · simp
   rw [abs_le] at a b
   constructor<;> linarith only [a,b]
 obtain ⟨x,_,u,hu,rfl⟩:=cuff_cone (Sector.zero_mem_cone _) hp
 obtain ⟨y,_,v,hv,rfl⟩:=cuff_cone (Sector.zero_mem_cone _) hr
 have d:dist (h,x,y) ((0:ℝ),1-C.δ,C.δ)<ε:=by
   simp at a b
   simp only [Prod.dist_eq]
   simp only [max_lt_iff,Real.dist_eq]
   have dh:=mul_pos g.δ_pos hh.1
   have dh':=mul_le_mul_of_nonneg_right (g.δ_le.trans g.q_le) hh.1.le
   refine ⟨?_,?_,?_⟩
   · simpa [abs_of_pos hh.1] using hh.2
   · convert (show |x-(1-C.δ)| < ε by linarith only [a,dh,hh.1,hh.2]) using 1
   · linarith only [b,dh',hh.1,hh.2]
 rw [mem_ofPred_eq]
 exact interior_subset (H d (u,v) ⟨hu,hv⟩)
end Hop.Cert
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
abbrev I:=Axis e.d
def U:ℝ:=e.s⁻¹^20
lemma U_pos:0<U e:=pow_pos (inv_pos.mpr e.s_pos) _
def source:Sector (I e):=
 Sector.ofRect 0 (fun _=>2*U e) (fun _=>mul_pos zero_lt_two (U_pos _))
def l:ℕ:= ⌈e.eps⁻¹^4000⌉₊
def m (Z:Sector (I e)):ℕ:= ⌈l e/Z.mass⌉₊
def q:ℝ:=e.s^20
def δ:ℝ:=e.eps^6
def problem (Y Z:Sector (I e)):Problem (I e) where
 X:=Fin (l e)
 Y:=Fin (m e Z)×Fin (l e)
 Z:=Fin (m e Z)
 sx _:=source e
 sy _:=Y
 sz _:=Z
 edge x y z:=y=(z,x)
structure Target (Z:Sector (I e)) where
 c:I e→ℝ
 w:I e→ℝ
 eq:(Z:Set (Slope (I e)))=rect c w
 far: ∃ i,e.s⁻¹^500≤ c i
 bounded (i): |c i| ≤ e.eps⁻¹
 range (i):w i∈Set.Icc e.eps 1
structure Good (Y Z:Sector (I e)):Prop where
 range:(problem e Y Z).Range ((1-q e)*δ e) ((1+q e)*δ e)
 act:ACT.Activates (problem e Y Z) (e.eps⁻¹^100)
  ((1-e.s^10)*l e*(source e).mass*Real.log 2)
theorem l_lower:e.eps⁻¹^4000≤(l e:ℝ):=Nat.le_ceil _
theorem m_lower (Z):(l e:ℝ)≤ m e Z*Z.mass:=
 (div_le_iff₀ Z.mass_pos).mp (Nat.le_ceil _)
instance:NeZero (l e):=⟨by
 have:(0:ℝ)<l e:=(pow_pos (inv_pos.mpr e.eps_pos) _).trans_le (l_lower e)
 exact_mod_cast this.ne'⟩
instance (Z):NeZero (m e Z):=⟨by
 intro h
 have:=m_lower e Z
 rw [h,Nat.cast_zero,zero_mul] at this
 exact this.not_gt (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (l e)))⟩
theorem eps_small:e.eps≤e.s^1000000∧0<e.eps∧e.eps≤1/1000000∧
   e.s≤1/1000000∧0<e.s:=
 ⟨e.eps_s,e.eps_pos,by
    have hh:e.s^1000000≤e.s^1:=
     pow_le_pow_of_le_one e.s_pos.le (e.s_small.trans (by norm_num)) (by decide)
    rw [pow_one] at hh
    exact e.eps_s.trans (hh.trans e.s_small),e.s_small,e.s_pos⟩
set_option maxRecDepth 4096 in
theorem l_upper:(l e:ℝ)≤2*e.eps⁻¹^4000:=by
 have hi:1≤e.eps⁻¹:=(one_le_inv₀ e.eps_pos).mpr (by linarith only [(eps_small e).2.2.1])
 have hh (u:ℝ) (hu:1≤u):(⌈u⌉₊:ℝ)≤2*u:=by
  linarith only [hu,Nat.ceil_lt_add_one (zero_le_one.trans hu)]
 exact hh _ (one_le_pow₀ hi)
set_option maxRecDepth 4096 in
theorem m_upper (Z):m e Z*Z.mass≤(1+e.s^10)*l e:=by
 have hi:1≤e.eps⁻¹:=(one_le_inv₀ e.eps_pos).mpr (by linarith only [(eps_small e).2.2.1])
 have hh:e.s^1000000≤e.s^1:=
  pow_le_pow_of_le_one e.s_pos.le (e.s_small.trans (by norm_num)) (by decide)
 rw [pow_one] at hh
 have hm:e.eps^10≤e.s^10:=pow_le_pow_left₀ e.eps_pos.le (e.eps_s.trans hh) _
 have he:e.eps⁻¹^10≤e.eps⁻¹^4000:=pow_le_pow_right₀ hi (by norm_num)
 have hone:(1:ℝ)≤e.s^10*l e:=by
  have h:=mul_le_mul hm (he.trans (l_lower e)) (pow_pos (inv_pos.mpr e.eps_pos) _).le
   (pow_pos e.s_pos _).le
  rwa [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ e.eps_pos.ne')] at h
 have hc:=Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg (α:=ℝ) (l e)) Z.mass_pos.le)
 have hh:=mul_le_mul_of_nonneg_right hc.le Z.mass_pos.le
 rw [add_mul,div_mul_cancel₀ _ Z.mass_pos.ne',one_mul] at hh
 unfold m
 linarith only [hh,Z.mass_le,hone]
set_option maxRecDepth 4096 in
theorem m_bdd (Z) (h:e.eps^100≤Z.mass):(m e Z:ℝ)≤e.eps⁻¹^5000:=by
 have hi:4≤e.eps⁻¹:=by
  rw [← one_div]
  exact (le_div_iff₀ e.eps_pos).mpr (by linarith only [(eps_small e).2.2.1])
 have h1:1≤e.eps⁻¹:=by linarith
 have hs:e.s^10≤1:=pow_le_one₀ e.s_pos.le (by linarith [e.s_small])
 have h4:4≤e.eps⁻¹^900:=hi.trans (by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1≤(900:ℕ) by decide))
 apply le_of_mul_le_mul_right _ (pow_pos e.eps_pos 100)
 calc
  _≤ m e Z*Z.mass:=mul_le_mul_of_nonneg_left h (by positivity)
  _≤(1+e.s^10)*l e:=m_upper e Z
  _≤2*(2*e.eps⁻¹^4000):=mul_le_mul (by linarith) (l_upper e) (by positivity) (by norm_num)
  _=4*e.eps⁻¹^4000:=by ring
  _≤e.eps⁻¹^900*e.eps⁻¹^4000:=mul_le_mul_of_nonneg_right h4 (by positivity)
  _=_:=by
   rw [← pow_add,show 5000=(900+4000)+100 by norm_num,pow_add _ (900+4000) 100,
    mul_assoc,inv_pow _ 100,inv_mul_cancel₀ (pow_ne_zero _ e.eps_pos.ne'),mul_one]
end Huge
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
open MeasureTheory OAI.NumberTheory.RankCircuits.Momentum
variable {γ:Type} {a:ℝ} {c w:Mom ι} {b:γ} {s t:Mom ι→ℝ}
lemma Spot.rect_good (ha:0<a) (h: ∀ p∈rect c w,a<p none)
  (cs:Continuous s) (ct:Continuous t):
  Spot.Good ⟨rect c w,b,s,t⟩:=by
 refine ⟨rect_compact ..,?_,cs,ct⟩
 change Cell (interior (rect c w))
 rw [← inter_eq_self_of_subset_right (s:={p:Mom ι | a<p none})
  (show interior (rect c w)⊆_ from fun p hp=>h p (interior_subset hp)),
  show interior (rect c w)= ⋂ k,{p | |p k-c k| < w k/2} by
   ext;simp [rect_interior]]
 exact (Cell.away ha).iInter fun k=>
  (Cell.away ha).ribbon (coord k) _ _ (fun hp=>ha.asymm hp)
lemma Spot.rect_money {R q:ℝ}
  (ha:0<a) (h: ∀ p∈rect c w,a<p none)
  (hw: ∀ k,0<w k)
  (hq:0<q) (hr:0<R) (hrad: ∀ p∈rect c w,radius p≤R):
  Spot.Offers ⟨rect c w,b,s,t⟩ ((1-q)*dens ι R* ∏ k,w k):=by
 change _<Λ (Space ι) (mom ι ⁻¹' interior (rect c w))
 rw [lambda_set isOpen_interior.measurableSet
  (fun hp=>ha.asymm (h 0 (interior_subset hp)))]
 have cv:Convex ℝ (rect c w):=by
  rw [rect_Icc]
  exact convex_Icc _ _
 have d:=dens_pos ι hr
 have v:0< ∏ k,w k:=Finset.prod_pos fun _ _=>hw _
 calc
  _<ENNReal.ofReal (dens ι R* ∏ k,w k):=
   (ENNReal.ofReal_lt_ofReal_iff (mul_pos d v)).mpr
    (mul_lt_mul_of_pos_right ((mul_lt_iff_lt_one_left d).mpr (by linarith)) v)
  _= ∫⁻ _ in interior (rect c w),ENNReal.ofReal (dens ι R):=by
   rw [setLIntegral_const,measure_interior_of_null_frontier (cv.addHaar_frontier _),
    ENNReal.ofReal_mul d.le,← volume_rect c w (fun _=>(hw _).le),
    ofReal_measureReal (rect_compact c w).measure_lt_top.ne]
  _≤_:=setLIntegral_mono' isOpen_interior.measurableSet fun p hp=>
   ENNReal.ofReal_le_ofReal (dens_antitone _
    ((ha.trans (h p (interior_subset hp))).trans_le
     ((le_abs_self _).trans (abs_le_radius p none)))
    (hrad p (interior_subset hp)))
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate.Stage
open Gems Housing
open scoped Classical
def taps {g:Grid} (S:Shape g) {I:Type} [Finite I]
  (read:S.slot→I→S.slot) (m:S.slot→I→ℤ)
  (h: ∀ z i,m z i≠0→S.cell z=S.cell (read z i)):S.Hom S where
 toFun x:=S.coord.symm fun z=> ∑ᶠ i,m z i• S.coord x (read z i)
 map_add' x y:=by
  let:=Fintype.ofFinite I
  apply S.coord.injective;funext z
  simp only [map_add,AddEquiv.apply_symm_apply,Pi.add_apply,smul_add,
    finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
 map_smul' a x:=by
  let:=Fintype.ofFinite I
  apply S.coord.injective;funext z
  simp only [AddEquiv.apply_symm_apply,S.coord_smul,RingHom.id_apply,finsum_eq_sum_of_fintype,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hh:m z i=0
  · simp [hh]
  · rw [h z i hh,smul_comm]
variable (t:Stage) (r:Shard)
def trim (s:t.stock.Scalar):t.stock.Scalar:=
 fun z x=>if t.stock.color z=t.stock.color x then s z x else 0
def slotMul (s:t.stock.Scalar):(t.S r).Hom (t.S r):=
 taps _ (fun z i=>(i,z.2)) (fun z=>t.trim s z.1) fun z i h=>by
  exact (show t.stock.color z.1=t.stock.color i by by_contra h';simp [trim,h'] at h)
def laneMul (a:t.D→t.D→ℤ):(t.S r).Hom (t.S r):=
 taps _ (fun z j=>(z.1,j)) (fun z=>a z.2) fun _ _ _=>rfl
theorem slotMul_trim (s:t.stock.Scalar) (x:(t.S r).Sig) (z j):
  (t.S r).coord (t.slotMul r s x) (z,j)=
   ∑ᶠ i,t.trim s z i• (t.S r).coord x (i,j):=by
 simp [slotMul,taps]
theorem trim_eq {s:t.stock.Scalar} (h:Scalar t.stock s):t.trim s=s:=by
 funext z i
 by_cases e:s z i=0
 · simp [trim,e]
 simp [trim,h.color e]
theorem slotMul_coord {s:t.stock.Scalar} (h:Scalar t.stock s) (x:(t.S r).Sig) (z j):
  (t.S r).coord (t.slotMul r s x) (z,j)=
   ∑ᶠ i,s z i• (t.S r).coord x (i,j):=by
 rw [slotMul_trim,trim_eq t h]
theorem laneMul_coord (a) (x:(t.S r).Sig) (z j):
  (t.S r).coord (t.laneMul r a x) (z,j)=
   ∑ᶠ k,a j k• (t.S r).coord x (z,k):=by
 simp [laneMul,taps]
theorem slot_lane_comm (s a):
  (t.slotMul r s).comp (t.laneMul r a)=(t.laneMul r a).comp (t.slotMul r s):=by
 let:=Fintype.ofFinite t.stock.slot
 let:=Fintype.ofFinite t.D
 apply LinearMap.ext
 intro x;apply (t.S r).coord.injective
 funext b;obtain ⟨z,j⟩:=b
 simp-proj only [LinearMap.comp_apply,slotMul_trim,laneMul_coord,finsum_eq_sum_of_fintype,
  Finset.smul_sum]
 rw [Finset.sum_comm]
 exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>smul_comm ..
theorem slotMul_identity:
  t.slotMul r t.stock.identity=LinearMap.id:=by
 let:=Fintype.ofFinite t.stock.slot
 have h z i:t.trim t.stock.identity z i=if z=i then 1 else 0:=by
  by_cases e:z=i<;> simp [trim,Stock.identity,e]
 apply LinearMap.ext
 intro x;apply (t.S r).coord.injective
 funext b;obtain ⟨z,j⟩:=b
 rw [slotMul_trim,finsum_eq_sum_of_fintype]
 simp [h,ite_smul]
theorem slotMul_add (s q):
  t.slotMul r (s+q)=t.slotMul r s+t.slotMul r q:=by
 let:=Fintype.ofFinite t.stock.slot
 have h z i:t.trim (s+q) z i=t.trim s z i+t.trim q z i:=by
  unfold trim;split<;> simp
 apply LinearMap.ext
 intro x;apply (t.S r).coord.injective
 funext b;obtain ⟨z,j⟩:=b
 simp-proj only [LinearMap.add_apply,map_add,Pi.add_apply,slotMul_trim,h,add_smul,
  finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
theorem slotMul_mul {s q} (hs:Scalar t.stock s) (hq:Scalar t.stock q)
  (hm:Scalar t.stock (t.stock.mul s q)):
  t.slotMul r (t.stock.mul s q)=(t.slotMul r s).comp (t.slotMul r q):=by
 let:=Fintype.ofFinite t.stock.slot
 apply LinearMap.ext
 intro x;apply (t.S r).coord.injective
 funext b;obtain ⟨z,j⟩:=b
 rw [slotMul_coord _ _ hm,LinearMap.comp_apply,slotMul_coord _ _ hs]
 simp only [slotMul_coord _ _ hq,Stock.mul,finsum_eq_sum_of_fintype,Finset.smul_sum,
  Finset.sum_smul,mul_smul]
 exact Finset.sum_comm
end OAI.NumberTheory.EllipticRank.Gate.Stage
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
namespace FSum
variable {I J M:Type*} [Finite I] [Finite J]
lemma le {f g:I→ℝ} (h: ∀ i,f i≤g i): ∑ᶠ i,f i≤ ∑ᶠ i,g i:=by
 cases nonempty_fintype I
 simp only [finsum_eq_sum_of_fintype]
 exact Finset.sum_le_sum fun i _=>h i
lemma const (c:ℝ): ∑ᶠ _:I,c=Nat.card I*c:=by
 cases nonempty_fintype I
 simp [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
omit [Finite I] in
lemma div (f:I→ℝ) (c:ℝ): ∑ᶠ i,f i/c=(∑ᶠ i,f i)/c:=by
 simp only [div_eq_mul_inv,finsum_mul]
lemma upper {f:I→ℝ} (c) (h: ∀ i,f i≤ c): ∑ᶠ i,f i≤Nat.card I*c:=by
 rw [← const]
 exact le h
lemma lower {f:I→ℝ} (c) (h: ∀ i,c≤f i):Nat.card I*c≤ ∑ᶠ i,f i:=by
 rw [← const]
 exact le h
variable [AddCommMonoid M]
lemma equiv (e:I≃J) {f:I→M} {g:J→M} (h: ∀ i,f i=g (e i)):
  ∑ᶠ i,f i= ∑ᶠ j,g j:=by
 cases nonempty_fintype I;cases nonempty_fintype J
 simp only [finsum_eq_sum_of_fintype]
 exact Fintype.sum_equiv e f g h
lemma prod (f:I×J→M):
  ∑ᶠ p,f p= ∑ᶠ i,∑ᶠ j,f (i,j):=by
 cases nonempty_fintype I;cases nonempty_fintype J
 simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type]
lemma comm (f:I→J→M):
  ∑ᶠ i,∑ᶠ j,f i j= ∑ᶠ j,∑ᶠ i,f i j:=by
 cases nonempty_fintype I;cases nonempty_fintype J
 simp only [finsum_eq_sum_of_fintype]
 rw [Finset.sum_comm]
end FSum
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank.Wind Set
theorem zoneOf_eq {ι:Type} [Fintype ι] {P:Mom ι→Prop} {K:Sector ι}
  (h: ∀ p,p∈K.cone↔P p):
  zoneOf P=K:=by
 have hz: ∀ p,p∈(zoneOf P).cone↔P p:=by
  have g: ∃ K:Sector ι,∀ p,p∈K.cone↔P p:=⟨K,h⟩
  unfold zoneOf
  rw [dite_eq_left g]
  exact g.choose_spec
 apply SetLike.ext
 intro s
 rw [← Sector.dir_mem_cone,hz,← h,Sector.dir_mem_cone]
def Cell.center {d} (x:Cell d):Slope (Axis d):=Sum.elim x.box.c x.tag
def Cell.width (e:Env) (x:Cell e.d) (t:ℝ:=0):Axis e.d→ℝ:=
 Sum.elim x.box.w (fun _=>(1-t)*e.eps)
variable {e:Env} {x:Cell e.d} {p:Momentum e.d} {s t:ℝ}
theorem cellCone_iff:
   CellCone e x p t↔0≤p none∧
    ∀ i,|p (some i)-p none*x.center i| ≤ p none*x.width e t i/2:=by
 simp only [mul_div_assoc]
 constructor
 · intro h
   exact ⟨h.r0,fun | .inl i=>h.ball i | .inr i=>h.tags i⟩
 · exact fun h=>⟨h.1,fun i=>h.2 (.inr i),fun i=>h.2 (.inl i)⟩
namespace Cell.Solid
variable (h:x.Solid) (v:e.Valid) (ht:t<1)
include h v ht
theorem width_pos (i):0<x.width e t i:=by
 cases i with
  | inl i=>exact h i
  | inr i=>exact mul_pos (sub_pos.mpr ht) v.eps_pos
theorem sector:
  (cellSector e x t:Set (Slope (Axis e.d)))=rect x.center (x.width e t):=by
 have eq:cellSector e x t=Sector.ofRect x.center _ (h.width_pos v ht):=by
  apply zoneOf_eq
  intro q
  exact (Sector.cone_rect (Sector.coe_ofRect ..)).trans cellCone_iff.symm
 rw [eq,Sector.coe_ofRect]
theorem mem_sector {q:Slope (Axis e.d)}:
  q∈cellSector e x t↔ ∀ i,|q i-x.center i| ≤ x.width e t i/2:=
 SetLike.mem_coe.symm.trans (Set.ext_iff.mp (h.sector v ht) q)
theorem center_mem:x.center∈cellSector e x t:=by
 rw [h.mem_sector v ht]
 intro i
 rw [sub_self,abs_zero]
 exact div_nonneg (h.width_pos v ht i).le zero_le_two
theorem cone:p∈(cellSector e x t).cone↔CellCone e x p t:=
 (Sector.cone_rect (h.sector v ht)).trans cellCone_iff.symm
theorem volume:
  MeasureTheory.volume.real (cellSector e x t:Set (Slope (Axis e.d)))=
   x.box.vol*((1-t)*e.eps)^6:=by
 rw [h.sector v ht,volume_rect _ _ (fun i=>(h.width_pos v ht i).le)]
 simp [Axis,Cell.width,Rect.vol,Tag,Fintype.prod_sum_type]
end Cell.Solid
theorem CellCone.of_core (hp:CellCone e (x.core s) p t)
   (h:x.Solid) (v:e.Valid) (hs:0≤ s) {u:ℝ} (htu:u≤t):
   CellCone e x p u:=by
 refine ⟨hp.r0,fun i=>(hp.tags i).trans ?_,fun i=>(hp.ball i).trans ?_⟩
 · have:=hp.r0
   have:=v.eps_pos
   gcongr
 · have:=hp.r0
   gcongr
   change (1-s)*_≤x.box.w i
   exact mul_le_of_le_one_left (h i).le (by linarith [hs])
theorem Cell.Solid.core_le (h:x.Solid) (v:e.Valid)
  (hs:s∈Ico (0:ℝ) 1) (ht:t∈Ico (0:ℝ) 1):
  cellSector e (x.core s) t≤cellSector e x:=by
 intro q hq
 rw [← Sector.dir_mem_cone] at hq ⊢
 rw [(h.core hs.2).cone v ht.2] at hq
 exact (h.cone v zero_lt_one).mpr (hq.of_core h v hs.1 ht.1)
namespace Env.Valid
variable {e:Env} (v:e.Valid)
include v
private theorem md_sq:(e.d:ℝ)^2≤ e.s⁻¹:=
 by rw [←one_div]; exact (le_div_iff₀ v.s_pos).mpr v.s_hi
private theorem md_ds:(e.d:ℝ)≤ e.s⁻¹:=
 (le_self_pow₀ ((by norm_num:(1:ℝ)≤ 1000).trans v.d_lo) (by decide:(2:ℕ)≠0)).trans v.md_sq
private theorem md_low:1000≤ e.s⁻¹:=v.d_lo.trans v.md_ds
private theorem md_pow (a b:ℕ) (h:a≤b):e.s⁻¹^a≤e.s⁻¹^b:=
 pow_le_pow_right₀ ((by norm_num:(1:ℝ)≤1000).trans v.md_low) h
set_option maxRecDepth 8192 in
private theorem md_z:e.s⁻¹^1000≤ e.zmin:=by
 rw [inv_pow,←one_div]
 exact v.z_lo
private theorem md_dM:(e.d:ℝ)≤e.M:=
 v.md_ds.trans ((by simpa only [pow_one] using v.md_pow 1 1000 (by decide):
  e.s⁻¹≤ e.s⁻¹^1000).trans (v.md_z.trans v.m_lo))
private theorem md_big:1000≤e.M:=v.d_lo.trans v.md_dM
private theorem md_dust:e.dust≤1:=by
 have l:e.s≤1:=(one_le_inv₀ v.s_pos).mp ((by norm_num:(1:ℝ)≤1000).trans v.md_low)
 exact pow_le_one₀ v.s_pos.le l
set_option maxRecDepth 8192 in
private theorem md_extent:e.s⁻¹^500+e.dust≤e.zmin:=by
 have k:1000≤e.s⁻¹^500:=v.md_low.trans (by simpa only [pow_one] using v.md_pow 1 500 (by decide))
 refine le_trans ?_ v.md_z
 rw [show (1000:ℕ)=500+500 from rfl,pow_add]
 nlinarith only [k,v.md_dust]
private theorem md_eps2:2*e.M≤e.eps⁻¹:=by
 have b:1≤e.M:=(by norm_num:(1:ℝ)≤1000).trans v.md_big
 apply le_trans (b:=e.M^2) (by nlinarith only [v.md_big])
 exact (pow_le_pow_right₀ b (by decide:(2:ℕ)≤10)).trans
  (by rw [←one_div]; exact (le_div_iff₀ v.eps_pos).mpr (by rw [mul_comm]; exact v.eps_hi))
private theorem md_epsM:e.eps≤1/e.M:=by
 rw [one_div]
 exact (le_inv_comm₀ v.eps_pos v.M_pos).mpr ((by linarith only [v.md_big]:e.M≤2*e.M).trans v.md_eps2)
private theorem md_eps1:e.eps≤1:=
 v.md_epsM.trans ((div_le_one v.M_pos).mpr ((by norm_num:(1:ℝ)≤1000).trans v.md_big))
end Env.Valid
namespace GoodCell
variable (hx:GoodCell e x) (v:e.Valid)
include hx v
theorem sector:
  (cellSector e x:Set (Slope (Axis e.d)))=rect x.center (x.width e 0):=
 (hx.solid v).sector v zero_lt_one
theorem cone:p∈(cellSector e x).cone↔CellCone e x p:=
 (hx.solid v).cone v zero_lt_one
theorem guard_cone:p∈(cellSector e x e.guard).cone↔CellCone e x p e.guard:=
 (hx.solid v).cone v v.guard_lt
theorem guard_le:cellSector e x e.guard≤cellSector e x:=by
 simpa only [Cell.core_zero] using
  (hx.solid v).core_le v ⟨le_refl _,zero_lt_one⟩ ⟨v.guard_pos.le,v.guard_lt⟩
variable {q:Slope (Axis e.d)}
theorem center_mem:x.center∈cellSector e x:=
 (hx.solid v).center_mem v zero_lt_one
theorem mem_ball (hq:q∈cellSector e x) (i):
  |q (.inl i)-x.box.c i| ≤ x.box.w i/2:=
 ((hx.solid v).mem_sector v zero_lt_one).mp hq (.inl i)
theorem mem_tag (hq:q∈cellSector e x) (i):
  |q (.inr i)-x.tag i| ≤ e.eps/2:=by
 simpa [Cell.width,Cell.center] using
  ((hx.solid v).mem_sector v zero_lt_one).mp hq (.inr i)
theorem slope_tag (hq:q∈cellSector e x) (i): |q (.inr i)| ≤ 2*e.d:=by
 have he:e.eps≤1:=by exact v.md_eps1
 rw [abs_le];constructor<;> linarith only [(abs_le.mp (hx.mem_tag v hq i)).1,
  (abs_le.mp (hx.mem_tag v hq i)).2,(abs_le.mp (hx.tag_bdd i)).1,(abs_le.mp (hx.tag_bdd i)).2,he,v.d_lo]
theorem slope_ball (hq:q∈cellSector e x) (i): |q (.inl i)-x.z| ≤ 2*e.dust:=by
 rw [abs_le];constructor<;> linarith only [(abs_le.mp (hx.mem_ball v hq i)).1,
  (abs_le.mp (hx.mem_ball v hq i)).2,(abs_le.mp (hx.near i)).1,(abs_le.mp (hx.near i)).2,hx.hi i]
theorem slope_all (hq:q∈cellSector e x) (i): |q i| ≤ 2*e.M:=by
 cases i with
  | inl i=>
   have hd:2*e.dust≤e.M:=by linarith only [v.md_dust,v.md_big]
   rw [abs_le];constructor<;> linarith only [hd,(abs_le.mp (hx.slope_ball v hq i)).1,
    (abs_le.mp (hx.slope_ball v hq i)).2,hx.z_hi,hx.z_pos v]
  | inr i=>exact (hx.slope_tag v hq i).trans (by linarith only [v.md_dM])
theorem center_far: ∃ i,e.s⁻¹^500≤x.center i:=by
 let j:Fin e.d:=⟨0,v.d_pos⟩
 refine ⟨.inl j,?_⟩
 change _≤x.box.c j
 linarith only [v.md_extent,(abs_le.mp (hx.near j)).1,hx.z_lo]
theorem center_bdd (i): |x.center i| ≤ e.eps⁻¹:=by
 exact (hx.slope_all v (hx.center_mem v) i).trans v.md_eps2
theorem width_range (i):x.width e 0 i∈Icc e.eps 1:=by
 cases i with
  | inl i=>
   change x.box.w i∈_
   constructor
   · exact v.md_epsM.trans (hx.lo i)
   · exact (hx.hi i).trans v.md_dust
  | inr i=>
   simp [Cell.width]
   exact v.md_eps1
theorem apart {y:Cell e.d} (hy:GoodCell e y) (ha:x.box.Apart y.box):
  Disjoint (interior (cellSector e x:Set (Slope (Axis e.d))))
   (interior (cellSector e y:Set (Slope (Axis e.d)))):=by
 obtain ⟨i,h⟩:=ha
 rw [hx.sector v,hy.sector v,Set.disjoint_left]
 intro r h₁ h₂
 replace h₁: |r (.inl i)-x.box.c i| < x.box.w i/2:=
  rect_interior.mp h₁ (.inl i)
 replace h₂: |r (.inl i)-y.box.c i| < y.box.w i/2:=
  rect_interior.mp h₂ (.inl i)
 exact (not_lt_of_ge h) (abs_lt.mpr (by
  constructor<;> linarith only [(abs_lt.mp h₁).1,(abs_lt.mp h₁).2,
   (abs_lt.mp h₂).1,(abs_lt.mp h₂).2]))
end GoodCell
end OAI.NumberTheory.EllipticRank.Housing
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
namespace ACT.Grid
variable {G:Grouping A} {s:Spec ι} {B:Block G}
variable (L:Grid s B)
variable (a:L.Key)
def column (i:Fin L.l):=L.col (fun k=>Ink.left (a k),i)
def line (r:Fin L.m):=L.row (fun k=>Ink.right (a k),r)
def sx (j:B.J) (p:Mom ι):=
 ∑ k:s.axes,Ink.score (a k) (B.w k) (p k-B.C j k)
def sy (p:Mom ι):=
 ∑ k:s.axes,(Ink.slope (a k) (B.w k)*(p k-B.D k)+Ink.fee (a k) (B.w k))
def sz (j:B.J) (p:Mom ι):=
 ∑ k:s.axes,Ink.slope (a k) (B.w k)*(p k-(B.C j k+B.D k))
lemma sx_cont (j):Continuous (L.sx a j):=by unfold sx Ink.score;fun_prop
lemma sy_cont:Continuous (L.sy a):=by unfold sy;fun_prop
lemma sz_cont (j):Continuous (L.sz a j):=by unfold sz;fun_prop
lemma add_score (j p q):
  L.sx a j p+L.sy a q=L.sz a j (p+q):=by
 rw [sx,sy,sz,← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun k _=> ?_
 rw [Ink.score,Pi.add_apply]
 ring
variable {L a}
lemma Good.select (g:L.Good) {b c:L.Key} {j:B.J}
  {i i':Fin L.l} {r r':Fin L.m}
  (e:L.column a i=L.column b i') (f:L.line b r=L.line c r')
  {p q} (hp:p∈L.X a j) (hq:q∈L.Y b) (hz:p+q∈L.Z c j)
  (h:L.sx a j p+L.sy b q≤L.sz c j (p+q)):
  a=c∧b=c∧i=i'∧ r=r':=by
 obtain ⟨e1,e2⟩:=Prod.mk.inj (L.col.injective e)
 obtain ⟨f1,f2⟩:=Prod.mk.inj (L.row.injective f)
 rw [show L.sz c j (p+q)=L.sz b j (p+q) by
  refine Finset.sum_congr rfl fun k _=> ?_
  rw [Ink.slope_eq (congrFun f1 k)],
  ← L.add_score b j,add_le_add_iff_right] at h
 have ab:a=b:=by
  have pick (k:s.axes):=Ink.select (congrFun e1 k) (g.x_pin hp k)
  funext k
  apply (pick k).2
  by_contra ne
  exact h.not_gt (Finset.sum_lt_sum (fun i _=>(pick i).1)
    ⟨k,Finset.mem_univ k,lt_of_le_of_ne (pick k).1 ne⟩)
 subst a
 have bc:b=c:=by
  funext k
  exact Ink.right_ext (congrFun f1 k)
    (knot_unique (g.z_pin (add hp hq) k) (g.z_pin hz k).le)
 exact ⟨bc,bc,e2,f2⟩
end ACT.Grid
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
namespace Hop.Cert
variable (C:Cert A)
def grouping (A:Problem ι):Grouping A where
 X:=A.X
 Y:=A.Y
 Z:=A.Z
 gx:=id
 gy:=id
 gz:=id
 E:=A.edge
variable (h:ℝ)
def tint:Tint:=⟨C.q,h,C.δ,(1-C.δ)/C.δ⟩
def χ:Face ι:=C.δ⁻¹• coord none
abbrev fiber (y:A.Y):={i // C.y i=y}
def chunk (y:A.Y):Chunk:=⟨1,1,Nat.card (C.fiber y)⟩
def lane (y:A.Y):(C.chunk y).Lane≃C.fiber y:=(Finite.equivFin _).symm
def idAt {y} (j:(C.chunk y).Lane):=(C.lane y j).val
def X (i:C.I):=spot (C.K i) 0 (1-C.δ) h (C.x i)
def Y (y:A.Y):=spot (A.sy y) 0 C.δ h y
def Z (i:C.I):=spot (A.sz (C.z i)) (C.shift i h) 1 h (C.z i)
def a (i:C.I):=(1-4*C.q)*h*(C.K i).mass
def b (y:A.Y):=(1-4*C.q)*h/C.δ*(A.sy y).mass
def facet (y:A.Y):Facet (grouping A) where
 c:=C.chunk y
 r:=Sum.elim (fun p=>C.a h (C.idAt p.2)) (fun _=>C.b h y)
 χ:=C.χ
 x _ j:=C.X h (C.idAt j)
 y _ _:=C.Y h y
 z _ j:=C.Z h (C.idAt j)
namespace Works
variable {C h} (g:C.Works h)
include g
lemma tiny:0<C.δ∧C.δ≤C.q∧C.q≤1/10^6∧0<h∧h≤C.q:=
 ⟨g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le⟩
lemma pos_w:0<(C.tint h).w:=by dsimp only [tint];exact div_pos (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.cert.δ_pos
lemma hue:(C.tint h).Good:=
 ⟨g.pos,g.le,g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos_w.le,
   fun e=>(g.pos_w.ne' e).elim⟩
lemma gx (i:C.I):
   Facet.GoodX (grouping A) (C.tint h) C.χ (C.a h i) (C.X h i):=by
 have t:=g.tiny
 refine ⟨spot_good (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) (Sector.zero_mem_cone _),
   spot_offers (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.pos g.le (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le])
    (by
     unfold a
     apply mul_le_mul_of_nonneg_right _ (C.K i).mass_pos.le
     rw [le_div_iff₀ (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le])]
     exact mul_le_of_le_one_right
      (mul_nonneg (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.pos.le) (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le])),?_,?_,?_,fun e=>(g.pos_w.ne' e).elim⟩
 · exact fun _ hp=>⟨_,rfl,Sector.cone_mono (g.cert.subset i)
    (cuff_cone (Sector.zero_mem_cone _) hp)⟩
 · intro p hp
   dsimp only [tint]
   have u:=abs_le.mp (cuff_vert hp)
   rw [abs_le]
   constructor<;> linarith only [u,g.cert.δ_le,g.cert.δ_pos,g.le,g.pos,mul_pos g.cert.δ_pos g.pos]
 · intro _ p hp
   simp [χ,tint]
   have d:=g.cert.δ_pos
   have u:=abs_le.mp (cuff_vert hp)
   rw [abs_le]
   constructor<;> field_simp<;> linarith only [u]
lemma gy (y:A.Y):
   Facet.GoodY (grouping A) (C.tint h) C.χ (C.b h y) (C.Y h y):=by
 have t:=g.tiny
 refine ⟨spot_good (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) (Sector.zero_mem_cone _),
   spot_offers (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.pos g.le (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) le_rfl,
   fun _ hp=>⟨_,rfl,cuff_cone (Sector.zero_mem_cone _) hp⟩,?_,?_⟩
 · intro p hp
   dsimp only [tint]
   exact (cuff_vert hp).trans (by linarith only [mul_le_mul_of_nonneg_left g.le g.cert.δ_pos.le,mul_pos g.cert.δ_pos g.pos])
 · intro p hp
   simp [χ,tint]
   have d:=g.cert.δ_pos
   have u:=abs_le.mp (cuff_vert hp)
   rw [abs_le]
   constructor<;> field_simp<;> linarith only [u]
lemma gz (i:C.I):
   Facet.GoodZ (grouping A) (C.tint h) (C.Z h i):=by
 have t:=g.tiny
 have v:=C.shift_in i g.pos
 refine ⟨spot_good zero_lt_one (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) (interior_subset v),?_,?_,
   fun e=>(g.pos_w.ne' e).elim⟩
 · intro p hp
   have h1:p∈interior (A.sz (C.z i)).cone:=by
    simpa using Sector.interior_add v hp.2
   refine interior_mono ?_ h1
   exact fun _ h=>⟨_,rfl,h⟩
 · intro p hp
   dsimp only [tint]
   linarith only [cuff_vert hp,g.le,g.pos]
omit g in
lemma row (y:A.Y):
  (∑ j:(C.chunk y).Lane,C.a h (C.idAt j))=
   ∑ᶠ i:C.fiber y,C.a h i.1:=by
 rw [← finsum_eq_sum_of_fintype]
 exact finsum_comp_equiv (C.lane y) (f:=fun i=>C.a h i.1)
lemma wet (y:A.Y):
   (C.chunk y).Wet (C.facet h y).r C.q:=by
 have t:=g.tiny
 refine ⟨by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le],by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le],?_,fun _=>Or.inl ⟨rfl,rfl,fun i k=> ?_⟩⟩
 · rintro (⟨i,j⟩|⟨k,i⟩)
   · change 0<C.a h (C.idAt j)
     exact mul_pos (mul_pos (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.pos) (C.K (C.idAt j)).mass_pos
   · change 0<C.b h y
     exact mul_pos (div_pos (mul_pos (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.pos) g.cert.δ_pos) (A.sy y).mass_pos
 · change (∑ j:(C.chunk y).Lane,C.a h (C.idAt j))≤_*C.b h y
   rw [row]
   unfold a
   rw [← mul_finsum]
   have k:=g.cert.load y
   rw [one_mul] at k
   refine (mul_le_mul_of_nonneg_left k (mul_nonneg (by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]) g.pos.le)).trans ?_
   unfold b
   have d:=g.cert.δ_pos
   have mq:=(A.sy y).mass_pos
   have q:0<C.q:=d.trans_le g.cert.δ_le
   have hq:0<1-4*C.q:=by linarith only [g.cert.δ_pos,g.cert.δ_le,g.cert.q_le,g.pos,g.le]
   have:=g.pos
   field_simp
   <;> norm_num
omit g in
lemma location {y:A.Y} (j:(C.chunk y).Lane):
 C.y (C.idAt j)=y:=(C.lane y j).property
lemma facet_good (y:A.Y):
   (C.facet h y).Good (C.tint h):=by
 refine ⟨g.wet y,fun _ _=>g.gx _,fun _ _=>g.gy _,fun _ _=>g.gz _,?_,?_⟩
 · intro _ _ j
   have e:=g.cert.match_edge (C.idAt (y:=y) j)
   rw [show C.y (C.idAt (y:=y) j)=y from (C.lane y j).property] at e
   exact e
 · intro _ _ j p hp r hr
   have m:=g.mix (C.idAt (y:=y) j) p hp r
   rw [show C.y (C.idAt (y:=y) j)=y from (C.lane y j).property] at m
   exact ⟨m hr,zero_add _,zero_add _⟩
end Works
end Hop.Cert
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
set_option maxRecDepth 8192 in
def t:=e.s⁻¹^100
set_option maxRecDepth 8192 in
theorem t_pos:0<t e:=pow_pos (inv_pos.mpr e.s_pos) _
set_option maxRecDepth 8192 in
theorem double_pos:0<2*U e:=mul_pos zero_lt_two (U_pos e)
set_option maxRecDepth 8192 in
theorem ssmall:0<e.s∧e.s≤1/1000000:=⟨e.s_pos,e.s_small⟩
set_option maxRecDepth 8192 in
theorem dim_le:(dim (I e):ℝ)+1≤e.s⁻¹:=by
 simp [dim,I,Axis,Tag]
 have h:(e.d:ℝ)^2≤e.s⁻¹:=by rw [←one_div]; exact (le_div_iff₀ e.s_pos).mpr e.valid.s_hi
 nlinarith only [h,e.d_large]
set_option maxRecDepth 8192 in
theorem trim {n:ℕ} (hn:n≤dim (I e)+1):
  1-e.s^30≤(1-e.s^40)^n:=by
 have b:e.s≤1:=e.s_small.trans (by norm_num)
 have w:e.s^40≤1:=pow_le_one₀ e.s_pos.le b
 refine le_trans (b:=1+(n:ℝ)*(-e.s^40)) ?_
  (one_add_mul_le_pow (by linarith only [w]) n)
 have a:(n:ℝ)≤e.s⁻¹:=le_trans (by exact_mod_cast hn) (dim_le e)
 have c:=mul_le_mul_of_nonneg_right a (pow_pos e.s_pos 40).le
 rw [mul_neg,←sub_eq_add_neg]
 exact sub_le_sub_left (c.trans (by
  rw [show (40:ℕ)=39+1 from rfl,pow_succ,mul_left_comm e.s⁻¹ (e.s^39) e.s,
   inv_mul_cancel₀ e.s_pos.ne',mul_one]
  exact pow_le_pow_of_le_one e.s_pos.le b (by decide))) _
namespace Target
variable {e} {Z:Sector (I e)} (T:Target e Z)
set_option maxRecDepth 8192 in
def n (i:I e):= ⌈2*U e*(1+t e)/T.w i⌉₊
set_option maxRecDepth 8192 in
abbrev Key:= ∀ i:I e,Fin (T.n i)
set_option maxRecDepth 8192 in
def side (i):=2*U e/T.n i
set_option maxRecDepth 8192 in
def center (k:T.Key) (i):=knot (2*U e) (k i)
set_option maxRecDepth 8192 in
theorem w_pos (i):0<T.w i:=e.eps_pos.trans_le (T.range i).1
set_option maxRecDepth 8192 in
theorem n_pos (i):0<T.n i:=
 Nat.ceil_pos.mpr <| div_pos (mul_pos (double_pos e) (by linarith [t_pos e])) (T.w_pos i)
set_option maxRecDepth 8192 in
theorem side_pos (i):0<T.side i:=
 div_pos (double_pos e) (by exact_mod_cast T.n_pos i)
set_option maxRecDepth 8192 in
theorem side_upper (i):(1+t e)*T.side i≤T.w i:=by
 have h:2*U e*(1+t e)/T.w i≤T.n i:=Nat.le_ceil _
 rw [div_le_iff₀ (T.w_pos i)] at h
 rw [side,← mul_div_assoc,div_le_iff₀ (by exact_mod_cast T.n_pos i)]
 simpa [mul_comm] using h
set_option maxRecDepth 8192 in
theorem side_small (i):T.side i≤e.s^100:=by
 have h:t e*T.side i≤1:=by linarith only [T.side_upper i,(T.range i).2,T.side_pos i]
 rw [t,inv_pow,inv_mul_le_iff₀ (pow_pos e.s_pos 100),mul_one] at h
 exact h
set_option maxRecDepth 8192 in
theorem side_lower (i):(1-e.s^40)*T.w i≤t e*T.side i:=by
 have h:(T.n i:ℝ)*T.w i≤2*U e*(1+t e)+T.w i:=by
  have x:=T.w_pos i
  have z:=t_pos e
  have u:=U_pos e
  have b:=Nat.ceil_lt_add_one (by positivity:0≤2*U e*(1+t e)/T.w i)
  have p:=mul_le_mul_of_nonneg_right b.le x.le
  rw [add_mul,div_mul_cancel₀ _ x.ne',one_mul] at p
  exact p
 rw [side,← mul_div_assoc,le_div_iff₀ (by exact_mod_cast T.n_pos i),mul_assoc,
  mul_comm (T.w i)]
 have u:e.s≤1:=e.s_small.trans (by norm_num)
 refine (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (pow_le_one₀ e.s_pos.le u))).trans ?_
 have a:3≤e.s^40*t e:=by
  rw [t,inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos e.s_pos _)]
  rw [show (100:ℕ)=40+60 from rfl,pow_add,mul_left_comm]
  refine mul_le_of_le_one_right (pow_pos e.s_pos _).le ?_
  have b:e.s^60≤e.s:=pow_le_of_le_one e.s_pos.le u (by decide)
  linarith only [b,e.s_small]
 have b:1≤U e:=one_le_pow₀ ((one_le_inv₀ e.s_pos).mpr u)
 have s:=pow_pos e.s_pos 40
 linarith only [b,(T.range i).2,mul_le_mul_of_nonneg_left a (U_pos e).le,mul_pos s (U_pos e),mul_pos s (T.w_pos i)]
set_option maxRecDepth 8192 in
theorem side_eps (i):e.eps^2≤T.side i:=by
 have a:e.eps/2≤t e*T.side i:=by
  have u:e.s^40≤e.s:=pow_le_of_le_one e.s_pos.le (e.s_small.trans (by norm_num)) (by decide)
  have:1/2≤1-e.s^40:=by linarith only [u,e.s_small]
  linarith only [mul_le_mul this (T.range i).1 e.eps_pos.le (by linarith only [this]),T.side_lower i]
 rw [t,inv_pow,le_inv_mul_iff₀ (pow_pos e.s_pos _)] at a
 have b:e.eps≤e.s^101:=e.eps_s.trans (pow_le_pow_of_le_one e.s_pos.le
   (e.s_small.trans (by norm_num)) (by decide:(101:ℕ)≤1000000))
 rw [pow_succ] at b
 have w:2*e.eps≤e.s^100:=by
  linarith only [b,mul_le_mul_of_nonneg_left (show e.s≤1/2 from e.s_small.trans (by norm_num))
   (pow_pos e.s_pos 100).le]
 exact le_trans (by linarith only [mul_le_mul_of_nonneg_right w e.eps_pos.le]) a
set_option maxRecDepth 8192 in
theorem bound (k:T.Key) (i): |T.center k i| + T.side i/2≤U e:=by
 simpa [center,side] using abs_knot_add (double_pos e) (k i)
set_option maxRecDepth 8192 in
theorem center_le (k:T.Key) (i): |T.center k i| ≤ U e:=by
 linarith [T.bound k i,T.side_pos i]
set_option maxRecDepth 8192 in
def tile (k:T.Key):=Sector.ofRect (T.center k) T.side T.side_pos
open Set MeasureTheory
set_option maxRecDepth 8192 in
theorem cover:
  (source e:Set (Slope (I e)))⊆ ⋃ k,(T.tile k:Set (Slope (I e))):=by
 intro x hx
 choose k hk using fun i=>knot_cover (double_pos e) (T.n_pos i)
  (x:=x i) (by simpa using hx i)
 exact mem_iUnion.mpr ⟨k,hk⟩
set_option maxRecDepth 8192 in
theorem tiles_lower:(source e).mass≤ ∑ k,(T.tile k).mass:=
 (measureReal_mono T.cover).trans (measureReal_iUnion_fintype_le _)
set_option maxRecDepth 8192 in
theorem apart:Pairwise (Function.onFun Disjoint
  (fun k=>interior (T.tile k:Set (Slope (I e))))):=by
 intro k j h
 rw [Function.onFun,Set.disjoint_left]
 intro x hx hy
 apply h
 have hx':x∈interior (rect (T.center k) T.side):=hx
 funext i
 exact knot_unique (rect_interior.mp hx' i) (interior_subset hy i)
set_option maxRecDepth 8192 in
theorem tiles_upper:(∑ k,(T.tile k).mass)≤1:=by
 have mass_int (K:Sector (I e)):
   K.mass=(angular _).real (interior (K:Set (Slope (I e)))):=by
  rw [Sector.mass,measureReal_def,measureReal_def,
   measure_interior_of_null_frontier (angular_frontier K.convex)]
 simp_rw [mass_int]
 rw [← measureReal_iUnion_fintype T.apart (fun _=>isOpen_interior.measurableSet)]
 exact measureReal_le_one
end Target
end Huge
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank.Wind MeasureTheory Set
@[simp] theorem axis_card (d:ℕ):Fintype.card (Axis d)=d+6:=by
 simp [Axis,Tag]
@[simp] theorem axis_dim (d:ℕ):dim (Axis d)=d+7:=by
 simp [dim,Nat.add_assoc]
variable {e:Env} {x:Cell e.d} {p:Momentum e.d} {z:ℝ}
namespace Env.Valid
variable (v:e.Valid)
include v
private lemma sm51:e.s≤1/1000000:=by
 rw [le_div_iff₀ (by norm_num)]
 have h:(1000000:ℝ)≤(e.d:ℝ)^2:=by nlinarith only [v.d_lo]
 rw [mul_comm]
 exact (mul_le_mul_of_nonneg_right h v.s_pos.le).trans v.s_hi
private lemma less51:e.s≤1:=v.sm51.trans (by norm_num)
private lemma down51 {i j:ℕ} (q:i≤j):e.s^j≤e.s^i:=
 pow_le_pow_of_le_one v.s_pos.le v.less51 q
private lemma one51 (i:ℕ):e.s^i≤1:=pow_le_one₀ v.s_pos.le v.less51
private lemma dec51 {i j:ℕ} {c:ℝ} (q:i<j) (l:0≤c) (u:c≤(e.d:ℝ)^2):
 c*e.s^j≤e.s^i:=by
 calc
  _≤c*e.s^(i+1):=mul_le_mul_of_nonneg_left (v.down51 q) l
  _=c*e.s*e.s^i:=by rw [pow_succ];ring
  _≤1*e.s^i:=mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right u v.s_pos.le).trans v.s_hi) (pow_pos v.s_pos _).le
  _=_:=one_mul _
private lemma dim51 {i j:ℕ} (q:i<j):
 (10*(e.d:ℝ)+100)*e.s^j≤e.s^i:=
 v.dec51 q (by positivity) (by nlinarith only [v.d_lo])
private lemma double51 {i j:ℕ} (q:i<j):2*e.s^j≤e.s^i:=
 v.dec51 q (by norm_num) (by nlinarith only [v.d_lo])
set_option maxRecDepth 8192 in
private lemma rad51 (hz:e.s^50*e.zmin≤z):2*e.s⁻¹^10≤e.s^500*z:=by
 have w:2*e.s⁻¹^10≤e.s^550*e.zmin:=by
  have a:2*e.s⁻¹^10≤e.s⁻¹^450:=by
   exact (mul_le_mul_of_nonneg_right ((by norm_num:(2:ℝ)≤1000).trans v.md_low)
    (pow_pos (inv_pos.mpr v.s_pos) _).le).trans (by
     rw [←pow_succ'];exact v.md_pow _ _ (by decide))
  refine a.trans ?_
  rw [←div_le_iff₀' (pow_pos v.s_pos 550),div_eq_mul_inv,←inv_pow,←pow_add]
  exact v.md_z
 rw [show (550:ℕ)=500+50 from rfl,pow_add,mul_assoc] at w
 exact w.trans (mul_le_mul_of_nonneg_left hz (pow_pos v.s_pos _).le)
private lemma tag51:2*(e.d:ℝ)≤e.s⁻¹^10:=by
 apply le_trans _ (v.md_pow 2 10 (by decide))
 rw [sq]
 exact mul_le_mul ((by norm_num:(2:ℝ)≤1000).trans v.md_low) v.md_ds v.d_real_pos.le (inv_pos.mpr v.s_pos).le
private lemma sqrt51:Real.sqrt e.d≤e.M:=by
 apply le_trans _ v.md_dM
 exact (Real.sqrt_le_iff.mpr ⟨v.d_real_pos.le,by nlinarith only [v.d_lo]⟩)
end Env.Valid
set_option maxRecDepth 8192 in
theorem radius_abs (v:e.Valid) (hz:e.s^50*e.zmin≤z)
  (hb: ∀ i,|p (some (.inl i))-z| ≤ e.s⁻¹^10)
  (ht: ∀ i,|p (some (.inr i))| ≤ e.s⁻¹^10)
  (hn: |p none| ≤ e.s⁻¹^10):
  |radius p-Real.sqrt e.d*z| ≤ e.s^500*(Real.sqrt e.d*z):=by
 let c:Momentum e.d
  | none=>0
  | some (.inl _)=>z
  | some (.inr _)=>0
 have hz0:0<z:=by exact (mul_pos (pow_pos v.s_pos _) v.z_pos).trans_le hz
 have he:radius c=Real.sqrt e.d*z:=by
  have hs:radius c^2=e.d*z^2:=by
   simp [radius_sq,Fintype.sum_option,Axis,Fintype.sum_sum_type,c]
  apply (sq_eq_sq₀ (radius_nonneg c) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),hs]
 rw [←he]
 have h: |radius p-radius c| ≤ radius (p-c):=
  abs_norm_sub_norm_le (WithLp.toLp 2 p) (WithLp.toLp 2 c)
 apply h.trans
 rw [he]
 have hsq:radius (p-c)^2≤(e.d+7)*(e.s⁻¹^10)^2:=by
  rw [radius_sq]
  calc
   _≤ ∑ _:Option (Axis e.d),(e.s⁻¹^10)^2:=by
    apply Finset.sum_le_sum
    intro i _
    rw [←sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    cases i with
    | none=>simpa [c] using hn
    | some i=>
     cases i with
     | inl i=>exact hb i
     | inr i=>simpa [c] using ht i
   _=_:=by simp [add_assoc]
 have hs:=v.s_pos
 apply le_of_sq_le_sq _ (by positivity)
 apply hsq.trans
 have hd:(e.d:ℝ)+7≤4*e.d:=by linarith only [v.d_lo]
 rw [mul_left_comm,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
 apply (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans
 rw [mul_comm 4,mul_assoc,show (4:ℝ)=2^2 by norm_num,← mul_pow]
 exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (v.rad51 hz) 2) (Nat.cast_nonneg _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem GoodCell.radius (hx:GoodCell e x) (v:e.Valid)
   {q:Slope (Axis e.d)} (hq:q∈cellSector e x):
   |Wind.radius (dir q)-Real.sqrt e.d*x.z| ≤ e.s^500*(Real.sqrt e.d*x.z):=by
 apply radius_abs v
 · exact (mul_le_of_le_one_left v.z_pos.le (v.one51 _)).trans hx.z_lo
 · intro i
   rw [dir_some]
   exact (hx.slope_ball v hq i).trans ((mul_le_mul_of_nonneg_left
    (v.md_dust.trans ((by norm_num:(1:ℝ)≤1000).trans v.d_lo)) (by norm_num:(0:ℝ)≤2)).trans v.tag51)
 · intro i
   rw [dir_some]
   exact (hx.slope_tag v hq i).trans v.tag51
 · rw [dir_none,abs_one]
   exact (by linarith only [v.d_lo]:(1:ℝ)≤2*e.d).trans v.tag51
def Env.factor (e:Env):ℝ:=dens (Axis e.d) (Real.sqrt e.d)*e.eps^6
theorem Env.Valid.factor_pos (v:e.Valid):0<e.factor:=
 mul_pos (dens_pos _ (Real.sqrt_pos.mpr v.d_real_pos)) (pow_pos v.eps_pos _)
theorem factor_eq (e:Env) (z V:ℝ):
  e.factor*(V/z^(e.d+8))=
   dens (Axis e.d) (Real.sqrt e.d*z)*(V*e.eps^6):=by
 unfold Env.factor dens
 rw [axis_dim,mul_pow]
 simp only [Nat.add_assoc,div_eq_mul_inv,mul_inv_rev]
 ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem dens_close (v:e.Valid) {r R:ℝ} (h: |r-R| ≤ e.s^500*R):
  Close (e.s^498) (dens (Axis e.d) r) (dens (Axis e.d) R):=by
 have hc:Close (e.s^499) r R:=by
  have hR:=nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) (pow_pos v.s_pos 500)
  refine Close.of_abs hR (pow_nonneg v.s_pos.le _) (v.one51 _) (h.trans ?_)
  exact mul_le_mul_of_nonneg_right
   (by linarith only [v.double51 (by decide:499<500)]) hR
 unfold dens
 rw [axis_dim,div_eq_mul_inv,div_eq_mul_inv]
 exact ((hc.pow _).inv.mul_left (normalizer_nonneg _)).widen (by
  push_cast;linarith only [v.dim51 (by decide:498<499),
  mul_nonneg v.d_real_pos.le (pow_pos v.s_pos 499).le,pow_pos v.s_pos 499])
private theorem mass_of_close {ι:Type} [Fintype ι] (K:Sector ι) {a M:ℝ}
   (h: ∀ q∈K,
    Close a (dens ι (radius (dir q))*volume.real (K:Set (Slope ι))) M):
   Close a K.mass M:=by
 have hr:ContinuousOn (fun q=>radius (dir q)) (K:Set (Slope ι)):=
   (continuous_radius.comp continuous_dir).continuousOn
 have hp (q:Slope ι):=zero_lt_one.trans_le (one_le_radius_dir q)
 constructor
 · obtain ⟨q,hq,l⟩:=K.compact.exists_isMinOn K.nonempty hr
   exact (h q hq).up.of_left K.mass_pos.le (angular_upper K.compact.measurableSet
    K.compact.measure_lt_top.ne _ (hp q) (fun _ g=>l g))
 · obtain ⟨q,hq,u⟩:=K.compact.exists_isMaxOn K.nonempty hr
   exact (h q hq).down.trans_le (angular_lower K.compact.measurableSet
    _ (hp q) (fun _ g=>u g))
namespace GoodCell
variable (hx:GoodCell e x) (v:e.Valid)
include hx v
theorem mass_close:Close (e.s^498) (cellSector e x).mass (e.factor*x.payload):=by
 apply mass_of_close
 intro q hq
 rw [Cell.payload,factor_eq,(hx.solid v).volume v zero_lt_one,sub_zero,one_mul]
 exact (dens_close v (hx.radius v hq)).mul_right
  (mul_nonneg (hx.vol_pos v).le (pow_pos v.eps_pos _).le)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem mass:
  |(cellSector e x).mass-e.factor*x.payload| ≤ e.s^490*(e.factor*x.payload):=
 (hx.mass_close v).abs (pow_pos v.s_pos _).le (v.one51 _) (by linarith only [v.double51 (by decide:490<498)])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem core_mass {s t:ℝ} (hs:s∈Icc (0:ℝ) e.guard) (ht:t∈Icc (0:ℝ) e.guard):
  (1-e.s^3)*(cellSector e x).mass≤(cellSector e (x.core s) t).mass:=by
 have hs':=hs.2.trans_lt v.guard_lt
 have ht':=ht.2.trans_lt v.guard_lt
 have hclose:
   Close (e.s^4) (cellSector e (x.core s) t).mass (e.factor*x.payload):=by
  apply mass_of_close
  intro q hq
  have hc:=dens_close v (hx.radius v
   ((hx.solid v).core_le v ⟨hs.1,hs'⟩ ⟨ht.1,ht'⟩ hq))
  have tr {t:ℝ} (h:t∈Icc (0:ℝ) e.guard):Close (2*e.guard) (1-t) 1:=
   .of_unit (by linarith only [v.double51 (by decide:0<5),show e.guard=e.s^5 from rfl,pow_zero e.s]) (by rw [abs_le];constructor<;> linarith only [h.1,h.2])
  rw [Cell.payload,factor_eq,((hx.solid v).core hs').volume v ht']
  change Close _ (_*((x.box.core s).vol*_)) _
  rw [Rect.core_vol]
  have H:=hc.mul ((((tr hs).pow e.d).mul_right (hx.vol_pos v).le).mul
   (((tr ht).mul_right v.eps_pos.le).pow 6))
  rw [one_pow,one_mul,one_mul] at H
  exact H.widen (by
   unfold Env.guard;norm_num;linarith only [v.dim51 (by decide:4<5),v.down51 (by decide:5≤498),
   mul_nonneg v.d_real_pos.le (pow_pos v.s_pos 5).le,pow_pos v.s_pos 5])
 exact (((hx.mass_close v).up.trans hclose.down).widen (by linarith only [v.down51 (by decide:4≤498),v.double51 (by decide:3<4)])).lower
theorem guard_mass:(1-e.s^3)*(cellSector e x).mass≤(cellSector e x e.guard).mass:=by
 simpa only [Cell.core_zero] using
  hx.core_mass v ⟨le_refl _,v.guard_pos.le⟩ ⟨v.guard_pos.le,le_refl _⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem mass_lower (h:e.M^(100000*e.d)≤e.eps⁻¹):
  e.eps^100≤(cellSector e x).mass:=by
 have powest {a:ℝ} {n:ℕ} (ha:0<a) (ham:a≤e.M) (hn:n≤100000*e.d):
    0<a^n∧a^n≤e.eps⁻¹:=
  ⟨pow_pos ha _,(pow_le_pow_left₀ ha.le ham _).trans
    ((pow_le_pow_right₀ (by exact le_trans (by norm_num:(1:ℝ)≤1000) v.md_big) hn).trans h)⟩
 have hplus:e.d+8≤100000*e.d:=by have:=v.d_pos;omega
 have hz:=powest (hx.z_pos v) hx.z_hi hplus
 have hw:e.eps≤x.box.vol:=by
  have hprod:(e.M^e.d)⁻¹≤x.box.vol:=by
    rw [←inv_pow,←one_div]
    simpa [Rect.vol] using
     Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _=>(one_div_pos.mpr v.M_pos).le)
      (fun i _=>hx.lo i)
  apply le_trans _ hprod
  exact le_inv_of_le_inv₀ (pow_pos v.M_pos _) (powest v.M_pos le_rfl (Nat.le_add_right e.d 8 |>.trans hplus)).2
 have hp:e.eps^2≤x.payload:=by
  rw [Cell.payload,div_eq_mul_inv,sq]
  exact mul_le_mul hw (le_inv_of_le_inv₀ hz.1 hz.2) v.eps_pos.le (v.eps_pos.le.trans hw)
 have hn:e.eps≤normalizer (e.d+7):=by
  apply le_trans _ (normalizer_lower _)
  rw [one_div,inv_pow]
  have hten:=powest (a:=10) (by norm_num) (by linarith only [v.md_big]) hplus
  change e.eps≤(10^(e.d+8))⁻¹
  exact le_inv_of_le_inv₀ hten.1 hten.2
 have hf:e.eps^8≤e.factor:=by
  have hr:=powest (Real.sqrt_pos.mpr v.d_real_pos) (by exact v.sqrt51) hplus
  rw [Env.factor,dens,axis_dim]
  change e.eps^8≤_/_^(e.d+8)*_
  rw [div_eq_mul_inv,show 8=2+6 by decide,pow_add e.eps,sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hn (le_inv_of_le_inv₀ hr.1 hr.2) v.eps_pos.le (v.eps_pos.le.trans hn))
    (pow_pos v.eps_pos _).le
 apply le_trans _ (hx.mass_close v).down.lower
 have ha:e.eps≤1-e.s^498:=by
  have:=v.md_epsM.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) v.md_big)
  linarith only [this,v.sm51,v.down51 (by decide:1≤498),pow_one e.s]
 apply le_trans (pow_le_pow_of_le_one v.eps_pos.le v.md_eps1 (by decide:11≤(100:ℕ)))
 rw [show 11=1+(8+2) by decide,pow_add e.eps 1,pow_add e.eps 8,pow_one]
 exact mul_le_mul ha (mul_le_mul hf hp (pow_pos v.eps_pos _).le v.factor_pos.le)
  (by have:=v.eps_pos;positivity) (v.eps_pos.le.trans ha)
end GoodCell
end OAI.NumberTheory.EllipticRank.Housing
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
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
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
private abbrev zi {C:Sample→Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → gr53
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas
variable [PlaceAPI] {z:Archive} {s:Slot}
namespace Assembly.Cab
def PortEnd (F:Cab z):Prop:=
 ∀ (s:Slot),s.Good gS→OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (s.ell) (1)→
 ∀ (q:HParam),NS q→ ∃ S,Pas.Pool S∧
 ∀ p:HPrime,p∈S→
 ∀ (e:(fixed ℕ)),gr53 (Q 2000000) (p.num*e) (pencilWidth)→
 gr53 (Q 20000000) (1) (z.main.fare p e)→
 ∀ (x:(fixed ℝ)) (j:(fixed ℤ)),gr53 (2) (x) (hsqrt s.a)→
 (p.nat:(fixed ℤ))∣j→
 OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((j/shearBase-x)) (hsqrt s.a)→
 OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((z.main.engrave s p e (F.move s x q)).nd
  (z.main.engrave s p e (F.torch.gun s (iconst _ j)• F.lamp s q))) (1)
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly.Cab
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj Pas
variable [PlaceAPI]
 {z:Archive} (F:Cab z) {p:HPrime} {X:z.main.H.Obj}
def Rooted (K:Deck z p X) (Y:X.Flag):Prop:=
 ∃ (s:Slot) (d:Landing z s p .canon) (e:(fixed ℕ))
  (f:(OAI.NumberTheory.RankCircuits.HX.Hom (z.main.Y s p .canon) X)) (hf:f.Surjective)
  (b:(fixed ℝ)) (m:z.main.G.Mod b) (q:HParam),
  s.Good gS∧gr53 (Q 20000000) (p.log) (1)∧
  d.deck.Link K f∧
  e≤volLong∧gr53 (Q 20000000) (1) (z.main.fare p e)∧
  gr53 (2) (z.main.G.res (z.main.fare p e*s.nu)) (X.dim)∧K.depth e=0∧
  NS q∧gr53 (Q 1000) (b) (1)∧
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (Y.nd ((hf.push (z.main.dyHome s p .canon (F.lamp s q))).scale b m)) (1)
def strike (K:Deck z p X) (w:ℤ→(fixed ℝ)) (n:ℤ) (i:Fin 12) (x:(fixed ℝ)):X.Aut:=
 (K.retag (std (-n))).swing F.torch (F.air.long (std i)) (iconst _ (x*w n))
section
variable (K:Deck z p X) (w:ℤ→(fixed ℝ))
def Pulses (Y:X.Flag) (C:ℝ):Prop:=
 ∀ n (x:(fixed ℝ)),gr53 (2) (x) (1)→
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (((F.strike K w) n 2 x• Y).nd Y) (z.main.G.ofReal C* |z.main.G.res x|)
structure Beats (Y:X.Flag) (C θ:ℝ):Prop where
 wobble (n m:ℤ) {i j:Fin 12} (hi:i<8) (hj:j<8) {x y:(fixed ℝ)} {u:ℝ} (hx:HasSt x u) (hy:HasSt y u):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (((F.strike K w) n i x• Y).nd ((F.strike K w) m j y• Y)) (
    z.main.G.ofReal (Roll.wobble θ (4*C) u (-m) (-n)))
 formula (n:ℤ) {i:Fin 12} (hi:i<8) {x a b:(fixed ℝ)} {u:ℝ} (hx:HasSt x u)
   (ha:HasSt a (Roll.va θ ((-n:ℤ)*θ)*u)) (hb:HasSt b (Roll.vb θ ((-n:ℤ)*θ)*u)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (((F.strike K w) n i x• Y).nd ((F.strike K w) 0 0 a• (F.strike K w) (-1) 1 b• Y)) (1)
 add (n) (i) {x y:(fixed ℝ)} (hx:gr53 (2) (x) (1)) (hy:gr53 (2) (y) (1)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (((F.strike K w) n i x• (F.strike K w) n i y• Y).nd ((F.strike K w) n i (x+y)• Y)) (1)
 comm (n m) {i j} (h:n=m∨i≠j) {x y:(fixed ℝ)} (hx:gr53 (2) (x) (1)) (hy:gr53 (2) (y) (1)):
  Commute ((F.strike K w) n i x) ((F.strike K w) m j y)
end
def Pulse:Prop:=
 ∀ {p:Nat.Primes} {X:z.main.H.Obj} (K:Deck z (std p) X) (w:ℤ→(fixed ℝ))
  (_hw: ∀ n,0<w n∧gr53 (Q 1000) (w n) (1)∧gr53 (Q 1000) (1) (w n))
  (_step: ∀ n,w (n+1)=hsqrt (std (p.val:ℝ))*w n)
  (Y:X.Flag) (_hr:F.Rooted K Y)
  (C:ℝ) (_hc:0≤C),
  F.Pulses K w Y C→F.Beats K w Y C (z.E.θ p)
end OAI.NumberTheory.RankCircuits.Assembly.Cab
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq Square HX HX.Obj Igneous VF
def PriceRate (r:(fixed ℝ)):=
 Q 10000000^(18:ℕ)≤r∧r≤Q 10000000^(20:ℕ)
def widthBill (r:(fixed ℝ)):=r*hlog (Q 10000001)
def shallow (r:(fixed ℝ)) (p:HPrime):(fixed ℕ):=
 (Prog.read _ (fun ρ=>ℕ) (fun ρ=>Nat.ceil ((ρ.1.1.2*ρ.1.2)/((↑8:ℝ)*(↑ρ.2.1:ℝ)))) (zu (fun ρ=>Nat.Primes) (zu (fun ρ=>ℝ) (zu (fun ρ=>ℝ) Prog.empty r) (ScaleSeq.Q 1000000000)) p) (fixed ℕ) (zc (fun _=>zx r _ (zs ℝ) (fun _ h4=>zx (ScaleSeq.Q 1000000000) _ (zs ℝ) (fun _ h6=>zx p _ (zs Nat.Primes) (fun _ h8=>zb (zf (zp (zp (zp zm h4) h6) h8) (zs ℕ))))))))
open NSA.Pin21
set_option maxHeartbeats 800000 in
theorem shallow_est (r:(fixed ℝ)) (p:HPrime):
  let x:=r*pencilWidth/(8*p.num)
  x≤ shallow r p∧(shallow r p:(fixed ℝ))≤ max x 0+1:=by
 dsimp only [shallow,pencilWidth]
 refine (ask (ad (ad (ad start r) (Q 1000000000)) p) _).use ?_
 rintro ⟨⟨⟨_,r⟩,w⟩,p⟩
 exact ⟨Nat.le_ceil _,le_trans (Nat.cast_le.mpr (Nat.ceil_mono (le_max_left _ 0)))
   (Nat.ceil_lt_add_one (le_max_right _ 0)).le⟩
variable [PlaceAPI]
structure Ticket (z:Archive) (s:Slot) (r:(fixed ℝ)) where
 src:Output z
 tgt:Output z
 dawnSrc:Dawn src
 dawnTgt:Dawn tgt
 f:(z.main.X s).Aut
 stable: ∀ t,z.main.Stable s pin ((f• src.Y s).cut t)
 cost:(z.main.slot s 0 z.fixture.base).Budget z.main.u
  (z.main.slot s (widthBill r) z.fixture.base) f.hom (Q 10000000)
namespace Ticket
variable {z:Archive} {s:Slot} {r:(fixed ℝ)} (a:Ticket z s r)
def cold:=(a.f• a.src.Y s).ntail (a.tgt.Y s) 0
def hot (p:HPrime):=
 let D:=z.main.engrave s p (shallow r p)
 (D (a.f• a.src.Y s)).ntail (D (a.tgt.Y s)) 0
theorem legal_hot:Legal a.hot:=by
 have sh:Legal (shallow r):=by
  refine legal_fun fun I _ h=>?_
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I)
   (legal_auto r I)) (legal_auto (Q 1000000000) I)) h)
 refine legal_fun fun I _ h=>?_
 have t:=sh.map h
 have X:=((z.main.legal_vault.map (legal_auto s I)).app h).app t
 have D:=((z.main.legal_engrave.map (legal_auto s I)).app h).app t
 exact (((HX.Obj.Flag.legal_ntail.map X).app (D.app (legal_auto (a.f• a.src.Y s) I))).app
  (D.app (legal_auto (a.tgt.Y s) I))).app (legal_auto (0:z.main.G.R) I)
end Ticket
def Relative (z:Archive):Prop:=
 ∀ {s:Slot},s.Good gS→OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (s.ell) (1)→ ∀ {r},PriceRate r→
 ∀ (a b:Ticket z s r),∀ {S},Pool S→
  ∃ p∈S,∃ u:z.main.G.R,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (u) (1)∧
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (u*(a.cold^2+b.cold^2)) (a.hot p^2+b.hot p^2)
end OAI.NumberTheory.RankCircuits.Pas
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Arena HX HX.Obj
section
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
private lemma cut53 {x y:K} (a:0≤x) (b:x≤y):Grow 2 x y:=
 Grow.of_abs_le ((abs_of_nonneg a).le.trans (b.trans (le_abs_self _)))
private lemma root53 {x y:K} (h:Grow 2 (x^2) (y^2)):Grow 2 x y:=by
 rcases le_or_gt |x| |y| with l|l
 · exact Grow.of_abs_le l
 obtain ⟨n,h⟩:=h
 refine ⟨n,le_of_mul_le_mul_right ?_ ((abs_nonneg y).trans_lt l)⟩
 rw [abs_pow,abs_pow,sq,sq] at h
 rw [mul_assoc]
 exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l.le (abs_nonneg y))
   (pow_nonneg (scale_pos _).le _))
private lemma ratio53 {a b x y:K} (p:0<a) (q:0<b) (vol:Grow 2 a b)
  (u:0≤x) (v:x≤y):Grow 2 (x^2/b) (y^2/a):=by
 refine Grow.trans (cut53 (div_nonneg (sq_nonneg _) q.le)
  (div_le_div_of_nonneg_right (pow_le_pow_left₀ u v 2) q.le)) ?_
 have k:=Grow.mul vol (Grow.refl (y^2/(a*b)))
 rwa [show a*(y^2/(a*b))=y^2/b by field_simp,
   show b*(y^2/(a*b))=y^2/a by field_simp] at k
end
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κC':HX.Sig G} {C':HX G κC'} {X:C.Obj} {Y:C'.Obj}
lemma tails_zero (A B:X.Flag):
  A.ntail B 0^2+B.ntail A 0^2=A.nd B^2:=by
 simpa only [neg_zero,Pt.shift_zero] using! A.unitPt.tail_sum B.unitPt 0
def Gentle (f:CutMap X Y):Prop:=
 ∀ (A B:X.Flag) t,Grow (2) ((f.map A).ntail (f.map B) t) (A.ntail B t)
variable {f:CutMap X Y}
variable {S:Focus X.unitView} {T:Focus Y.unitView}
lemma Gentle.dist (g:Gentle f) (A B:X.Flag):
  Grow (2) ((f.map A).nd (f.map B)) (A.nd B):=by
 apply root53
 rw [← tails_zero,← tails_zero]
 exact Grow.add (Grow.trans (Grow.pow (g A B 0) 2)
  (cut53 (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))))
  (Grow.trans (Grow.pow (g B A 0) 2)
  (cut53 (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _))))
lemma Gentle.uiTail (g:Gentle f) {A B} (h:Pt.UITail (Flag.unitPt A) (Flag.unitPt B)):
  (f.map A).unitPt.UITail (f.map B).unitPt:=by
 intro t p l; exact Grow.trans_much (g A B (-t)) (h p l)
lemma Gentle.ui (g:Gentle f) {A B} (h:Pt.UI (Flag.unitPt A) (Flag.unitPt B)):
 (f.map A).unitPt.UI (f.map B).unitPt:=⟨g.uiTail h.pos,g.uiTail h.neg⟩
structure Carries (f:CutMap X Y) {S:Focus X.unitView} {T:Focus Y.unitView}
  (F:S.Tang→T.Tang):Prop where
 zero:F 0=0
 seen {x:S.Tang} {A:X.Flag}:x.Seen A.unitPt→(F x).Seen (f.map A).unitPt
lemma Gentle.carry (g:Gentle f) {A:X.Flag} (s:(0:S.Tang).Seen A.unitPt)
  (t:(0:T.Tang).Seen (f.map A).unitPt):
  ∃ F:S.Tang→T.Tang,Carries f F:=by
 have ex (x:S.Tang): ∃ y:T.Tang,∀ B:X.Flag,x.Seen B.unitPt→y.Seen (f.map B).unitPt:=by
  obtain ⟨B,b⟩:=Car.flag_of_tang x
  have h:=T.seen_proj ((g.ui (b.ui₂ s)).trans t.ui)
  exact ⟨_,fun K k=>h.of_tiny (Grow.trans_much (g.dist K B) (k.tiny b))⟩
 choose F h using ex
 exact ⟨F,(h 0 A s).unique t,fun k=>h _ _ k⟩
variable {F:S.Tang→T.Tang}
lemma Carries.add (h:Carries f F) (x) (t:ℝ):
  F (shift x t)=shift (F x) t:=by
 obtain ⟨A,a⟩:=Car.flag_of_tang x
 have k:=h.seen (A:=A.shift (std t) (G.mod_std t)) (x:=shift x t)
  (by rw [A.unitPt_shift,G.res_std]; exact a.shift t)
 rw [f.map_shift,Flag.unitPt_shift,G.res_std] at k
 exact k.unique ((h.seen a).shift t)
lemma le_of_seen {x y:S.Tang} {A B:X.Flag}
  (a:x.Seen A.unitPt) (b:y.Seen B.unitPt) (l:A≤B):x≤y:=by
 rw [← sup_eq_right]
 have h:=a.sup b
 rw [← A.unitPt_sup,sup_eq_right.mpr l] at h
 exact h.unique b
lemma Carries.mono (h:Carries f F):Monotone F:=by
 intro x y l
 obtain ⟨A,a⟩:=Car.flag_of_tang x
 obtain ⟨B,b⟩:=Car.flag_of_tang y
 have k:=a.sup b
 rw [sup_eq_right.mpr l,← A.unitPt_sup] at k
 exact le_of_seen (h.seen a) (h.seen k) (f.map_mono le_sup_left)
section Epi
variable {Y:C.Obj} {u:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)} (e:u.Surjective)
lemma push_owe (A B:X.Flag) (t:G.R):
  (e.push A).owe (e.push B) t≤A.owe B t:=by
 rw [Flag.owe_eq_val,Flag.owe_eq_val,← e.push_shift]
 exact e.over_push_le ..
lemma push_tail (A B:X.Flag) (t:G.R):
  (e.push A).tail (e.push B) t≤A.tail B t:=
 Pt.tail_le_of_owe_le _ _ _ _ _ fun _ _=>push_owe e ..
lemma push_d (A B:X.Flag):
  (e.push A).d (e.push B)≤A.d B:=
 Pt.d_le_of_owe_le _ _ _ _ (fun _ _=>push_owe e ..) (fun _ _=>push_owe e ..)
lemma push_gentle (vol:Grow (2) (X.volumeUnit) (Y.volumeUnit)):Gentle e.cutMap:=by
 intro A B t
 change Grow (2) ((e.push A).ntail (e.push B) t) (_)
 apply root53
 rw [A.ntail_sq B t,(e.push A).ntail_sq (e.push B) t]
 exact ratio53 X.volumeUnit_pos Y.volumeUnit_pos vol (Pt.tail_nonneg ..) (push_tail e A B t)
lemma push_seg (A B:X.Flag) (t:(fixed ℝ)):
  e.push (A.seg B t)≤(e.push A).seg (e.push B) t:=by
 unfold Flag.seg
 rw [← e.push_scale A,← e.push_scale B]
 exact e.push_add_le _ _
lemma Carries.lax {T:Focus Y.unitView} {F:S.Tang→T.Tang}
  (h:Carries e.cutMap F):Lax F where
 zero:=h.zero
 sup x y:=by
  obtain ⟨A,a⟩:=Car.flag_of_tang x
  obtain ⟨B,b⟩:=Car.flag_of_tang y
  have k:=a.sup b
  rw [← A.unitPt_sup] at k
  have r:(F (x⊔ y)).Seen (e.push (A⊔ B)).unitPt:=h.seen k
  rw [e.push_sup,Flag.unitPt_sup] at r
  exact r.unique ((h.seen a).sup (h.seen b))
 add:=h.add
 segment x y t _:=by
  obtain ⟨A,a⟩:=Car.flag_of_tang x
  obtain ⟨B,b⟩:=Car.flag_of_tang y
  refine le_of_seen ?_ ?_ (push_seg e A B (std t))
  · exact h.seen (by rw [A.unitPt_seg B (G.mod_std t),G.res_std]; exact a.seg b t)
  · rw [Flag.unitPt_seg _ _ (G.mod_std t),G.res_std]
    exact (h.seen a).seg (h.seen b) t
end Epi
end OAI.NumberTheory.RankCircuits.Por
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
namespace Stage
open Classical
variable {X Y:V.Flag}{s:Stage X Y}
variable {A B:V.Flag}{f g:Fn}{a b:V.Sub}{p q:Pred}
theorem Eval.over (h:s.Eval A f)(k:s.Eval B g):
  s.Val (A.over B) (fun x y=>max (f x y- g x y) 0):=by
 rw [Flag.over_eq]
 exact ((h.sup k).tr.sub k.tr).congr _ (by intros; grind)
theorem Eval.d₁ (h:s.Eval A f)(k:s.Eval B g):
  s.Val (A.d₁ B) (fun x y=> |f x y- g x y|):=by
 unfold Flag.d₁
 exact ((h.over k).add (k.over h)).congr _ (by intros; grind)
set_option synthInstance.maxSize 2048 in
theorem Eval.owe (h:s.Eval A f)(k:s.Eval B g){a t}(m:Scalar a t):
  s.Val (A.owe B a) (fun x y=>max (f x y+ t- g x y) 0):=by
 rw [m.2,Flag.owe_eq _ _ m.1]
 exact (h.shift ..).over k
theorem Eval.d (h:s.Eval A f)(k:s.Eval B g):
  s.Val (A.d B^ 2) (fun x y=>(f x y- g x y)^2):=by
 rw [Flag.d_sq_pair]
 exact (((h.pair h).add (k.pair k)).sub ((h.pair k).mul_l (scalar_default _))).congr _
  (by intros; simp; ring)
theorem Eval.norm (h:s.Eval A f):
  s.Val (A.norm^ 2) (fun x y=>(f x y)^2):=by
 rw [← Flag.d_zero]
 exact (h.d (.zero _)).congr _ (by simp)
set_option synthInstance.maxSize 2048 in
theorem Eval.tail (h:s.Eval A f)(k:s.Eval B g){a t}(m:Scalar a t):
  s.Val (A.tail B a^ 2) (fun x y=>max (f x y+ t- g x y) 0^ 2):=by
 have e:A.tail B a= (A.shift t m.1⊔ B).d B:=by
  rw [Flag.d,Flag.finePt_sup,Flag.finePt_shift,m.2]; rfl
 rw [e]
 apply (((h.shift ..).sup k).d k).congr
 intro x y
 congr 1; grind
example:X.d Y^ 2= X.pair X+ Y.pair Y- 2* X.pair Y:=by
 exact Flag.d_sq_pair X Y
example (t) (m:G.Mod t) (hx:X.box t) (hy:Y.box t):
  |(X+ Y).tr| ≤ 2* (G.res' t m* V.dim):=by
 let w:=stageOf X Y
 have u:=Eval.x w
 have v:=Eval.y w
 have two:Scalar (2:G.R) (2:fixed ℝ):=by
  have o:Scalar (1:G.R) (1:fixed ℝ):=⟨G.mod_one,Scale.res_one.symm⟩
  refine ⟨by simpa only [one_add_one_eq_two] using G.mod_one.add G.mod_one,?_⟩
  · rw [←one_add_one_eq_two,←one_add_one_eq_two,Scale.res_add G.mod_one G.mod_one,Scale.res_one]
 have b:w.Val (2*(G.res' t m*V.dim)) (fun _ _=>2*(t*1)):=(dim.mul_l (scalar_rep t m)).mul_l two
 have g:=goal_abs (u.add v).tr b
 apply finish w (usingHyp w (usingHyp w g (u.box_iff t).hyp hx) (v.box_iff t).hyp hy)
 intro x y _ _ by' bx
 rw [mul_one,two_mul]
 exact (abs_add_le _ _).trans (add_le_add bx by')
example:(X.cut 1).leak (Y.cut 0)≤ X.owe Y 0:=by
 let w:=stageOf X Y
 have u:=Eval.x w
 have v:=Eval.y w
 have z:Scalar (0:G.R) (0:fixed ℝ):=⟨G.mod_zero,Scale.res_zero.symm⟩
 apply finish w (le ((u.cut 1).leak (v.cut 0)) (u.owe v z))
 intro x y _ _
 split_ifs with h
 · exact le_max_of_le_left (by linarith [h.1,lt_of_not_ge h.2])
 · exact le_max_right ..
set_option synthInstance.maxSize 2048 in
theorem Scalar.add {a b:G.R}{t u}(m:Scalar a t)(n:Scalar b u):
  Scalar (a+ b) (t+ u):=by
 refine ⟨m.1.add n.1,?_⟩
 rw [Scale.res_add m.1 n.1,m.2,n.2]
set_option synthInstance.maxSize 2048 in
theorem Scalar.sub {a b:G.R}{t u}(m:Scalar a t)(n:Scalar b u):
  Scalar (a- b) (t- u):=by
 refine ⟨m.1.sub n.1,?_⟩
 rw [Scale.res_sub m.1 n.1,m.2,n.2]
set_option synthInstance.maxSize 2048 in
theorem Scalar.mul {a b:G.R}{t u}(m:Scalar a t)(n:Scalar b u):
  Scalar (a* b) (t* u):=by
 refine ⟨m.1.mul n.1,?_⟩
 rw [Scale.res_mul m.1 n.1,m.2,n.2]
set_option synthInstance.maxSize 2048 in
theorem Scalar.max {a b:G.R}{t u}(m:Scalar a t)(n:Scalar b u):
  Scalar (max a b) (max t u):=by
 refine ⟨m.1.max n.1,?_⟩
 rw [Scale.res_max m.1 n.1,m.2,n.2]
set_option synthInstance.maxSize 2048 in
theorem Scalar.min {a b:G.R}{t u}(m:Scalar a t)(n:Scalar b u):
  Scalar (min a b) (min t u):=by
 refine ⟨m.1.min n.1,?_⟩
 rw [Scale.res_min m.1 n.1,m.2,n.2]
theorem Scalar.pow {a:G.R}{t}(m:Scalar a t)(n:ℕ):
  Scalar (a^ n) (t^ n):=by
 refine ⟨m.1.pow _,?_⟩
 rw [Scale.res_pow m.1,m.2]
theorem Scalar.neg {a:G.R}{t}(m:Scalar a t):
  Scalar (-a) (-t):=by
 refine ⟨m.1.neg,?_⟩
 rw [Scale.res_neg,m.2]
end Stage
end OAI.NumberTheory.RankCircuits.HX.Obj
end
end
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
noncomputable section
namespace Fermion
open Finset LaurentPolynomial
private theorem sum_fock_modes {N:ℕ} (S:FockState N) (g:ℕ→ LaurentPolynomial ℤ):
  (∑ r:Fin N,if r.val∈ S.val then g r.val else 0)= ∑ r∈ S.val,g r:=by
 rw [Fin.sum_univ_eq_sum_range (fun r:ℕ↦ if r∈ S.val then g r else 0),← Finset.sum_filter]
 congr 1
 exact Finset.filter_mem_eq_inter.trans (inter_eq_right.mpr (mem_powerset.mp S.property))
theorem normal_matrix_apply (N:ℕ) (l:List FieldLabel) (α β:FockState N):
  normal (LaurentPolynomial ℤ)
    (creationField N) (annihilationField N)
    l α β= mixedNormal l α.val β.val:=by
 change normal (LaurentPolynomial ℤ)
  (fun f↦ ∑ r:Fin N,creationCoeff f r• creation (LaurentPolynomial ℤ) r)
  (fun f↦ ∑ r:Fin N,annihilationCoeff f r• annihilation (LaurentPolynomial ℤ) r)
  l α β= _
 induction l generalizing α β with
 | nil=> simp only [normal,mixedNormal,Matrix.one_apply,Subtype.ext_iff]
 | cons f l ih=>
  simp only [normal,mixedNormal,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,
    Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,
    creation_mul_apply,mul_annihilation_apply,mul_ite,mul_zero,ih,FockState.erase]
  rw [← sum_fock_modes α,← sum_fock_modes β]
  congr 1
  · apply sum_congr rfl
    intro r _
    simp [mul_assoc]
  · apply sum_congr rfl
    intro r _
    simp [mul_left_comm,mul_comm]
def fieldWord (side:Bool) (I:State):List FieldLabel:=
 (I.sort (· ≤ ·)).map (Prod.mk side)
def fieldMatrix (N:ℕ) (side:Bool) (I:State):
  Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ):=
 normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (fieldWord side I)
theorem fieldMatrix_apply (N:ℕ) (side:Bool) (I:State) (α β:FockState N):
  fieldMatrix N side I α β=
   C (blockMode I (modeDegree (I.sort (· ≤ ·)) α.val β.val) α.val β.val)*
    T (fieldExponent side (modeDegree (I.sort (· ≤ ·)) α.val β.val)):=by
 rw [fieldMatrix,normal_matrix_apply,fieldWord,mixedNormal_one_variable]
 rfl
end Fermion
end
end
section
noncomputable section
namespace Fermion
theorem supercommutator_apply_eq_sum (N:ℕ) (l r:List FieldLabel) (α β:FockState N):
  let n:=normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N)
  (n l* n r- (-1:LaurentPolynomial ℤ)^ (l.length* r.length)• (n r* n l)) α β=
   ∑ p:Matching l r,
    (p.weight (contractionPolynomial N)- p.weight (fun x y↦ -contractionPolynomial N y x))*
     mixedNormal p.residual α.val β.val:=by
 let n:=normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N)
 have h lr rr:n lr* n rr= wickSum (contractionPolynomial N) n lr rr:=
  finite_normal_mul_normal N lr rr
 have hrev:=wickSum_reverse _ _ (creationField_anticommute N) (annihilationField_anticommute N)
  (contractionPolynomial N) r l
 rw [Nat.mul_comm r.length l.length] at hrev
 change (n l* n r- _• (n r* n l)) α β= _
 rw [h,h,← hrev]
 simp only [wickSum,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
  ← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro p _
 change _* n p.residual α β- _* n p.residual α β= _
 rw [← sub_mul,show n p.residual α β= mixedNormal p.residual α.val β.val from normal_matrix_apply ..]
theorem fieldMatrix_commutator_apply (N:ℕ) (i j:State) (α β:FockState N):
  (fieldMatrix N false i* fieldMatrix N true j) α β-
    (-1:LaurentPolynomial ℤ)^ (i.card* j.card)*
     (fieldMatrix N true j* fieldMatrix N false i) α β=
   ∑ p:Matching (fieldWord false i) (fieldWord true j),
    (p.weight (contractionPolynomial N)- p.weight (fun x y↦ -contractionPolynomial N y x))*
     mixedNormal p.residual α.val β.val:=by
 have word_length (s:Bool) (I:State):(fieldWord s I).length= I.card:=by
  simp [fieldWord]
 simpa only [fieldMatrix,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,word_length] using
  supercommutator_apply_eq_sum N (fieldWord false i) (fieldWord true j) α β
end Fermion
end
end
section
namespace Fermion
open scoped BigOperators
variable {α k:Type*} [CommRing k]
def fullContractions (κ:α→ α→ k) (l r:List α):k:=
 ∑ p:Matching l r,if p.residual.isEmpty then p.weight κ else 0
theorem fullContractions_cons (κ:α→ α→ k) (x:α) (l r:List α):
  fullContractions κ (x::l) r=
   ∑ j:Fin r.length,((-1:k)^ l.length* ((-1:k)^ j.val* κ x r[j.val]))*
    fullContractions κ l (r.eraseIdx j.val):=by
 unfold fullContractions
 change (∑ p:Matching l r⊕ (Σ j:Fin r.length,Matching l (r.eraseIdx j.val)),_)= _
 rw [Fintype.sum_sum_type,Fintype.sum_sigma]
 simp [Matching.residual,Matching.weight,Finset.mul_sum,mul_ite]
private theorem eraseIdx_ofFn {n:ℕ} (r:Fin (n+1)→ α) (j:Fin (n+1)):
   (List.ofFn r).eraseIdx j.val= List.ofFn (fun t↦ r (j.succAbove t)):=by
 have hj:j.val< (List.ofFn r).length:=by simpa using j.isLt
 apply List.ext_getElem
 · rw [List.length_eraseIdx_of_lt hj,List.length_ofFn,List.length_ofFn]; omega
 · intro i hi hi'
   have hin:i< n:=by simpa using hi'
   let t:Fin n:=⟨i,hin⟩
   by_cases h:i< j.val
   · rw [List.getElem_eraseIdx_of_lt hi h]
     simp only [List.getElem_ofFn]
     exact congrArg r (j.succAbove_of_castSucc_lt t h).symm
   · rw [List.getElem_eraseIdx_of_ge hi (Nat.le_of_not_gt h)]
     simp only [List.getElem_ofFn]
     exact congrArg r (j.succAbove_of_le_castSucc t (Nat.le_of_not_gt h)).symm
private theorem fullContractions_step (κ:α→ α→ k) {n:ℕ}
  (l r:Fin (n+1)→ α):
  fullContractions κ (List.ofFn l) (List.ofFn r)=
   ∑ j:Fin (n+1),((-1:k)^n* ((-1:k)^j.val* κ (l 0) (r j)))*
    fullContractions κ (List.ofFn (fun t↦ l t.succ)) (List.ofFn (fun t↦ r (j.succAbove t))):=by
 rw [List.ofFn_succ (f:=l),fullContractions_cons]
 apply Fintype.sum_equiv (finCongr (List.length_ofFn (f:=r)))
 intro j
 let s:Fin (n+1):=⟨j.val,by simpa using j.isLt⟩
 simp only [List.length_ofFn,List.getElem_ofFn]
 rw [show (List.ofFn r).eraseIdx j.val= List.ofFn (fun t↦ r (s.succAbove t)) from
  eraseIdx_ofFn r s]
 rfl
theorem fullContractions_eq_det (κ:α→ α→ k) (n:ℕ) (l r:Fin n→ α):
  fullContractions κ (List.ofFn l) (List.ofFn r)=
   (-1:k)^ n.choose 2* (Matrix.of (fun i j↦ κ (l i) (r j))).det:=by
 induction n with
 | zero=>
  rw [Matrix.det_isEmpty,Nat.choose_eq_zero_of_lt (by decide:0< 2),pow_zero,mul_one]
  change (∑ _:Unit,(1:k))= 1
  simp
 | succ n ih=>
  rw [fullContractions_step,Matrix.det_succ_row_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ih,Nat.choose_succ_succ]
  simp only [Nat.choose_one_right,pow_add,Matrix.of_apply]
  rw [show (Matrix.of (fun i j↦ κ (l i) (r j))).submatrix Fin.succ j.succAbove=
   Matrix.of (fun i s↦ κ (l i.succ) (r (j.succAbove s))) from rfl]
  ring
private theorem sorted_ofFn (S:Finset ℕ) {n:ℕ} (h:S.card= n):
   S.sort (· ≤ ·)= List.ofFn (S.orderEmbOfFin h):=by
 apply List.ext_getElem
 · simp [h]
 · intro i hi hi'
   simp [Finset.orderEmbOfFin_apply]
theorem fullContractions_kernelNumerator (I J:Finset ℕ) (h:J.card= I.card):
  fullContractions kernelNumerator (I.sort (· ≤ ·)) (J.sort (· ≤ ·))= pairing I J:=by
 rw [sorted_ofFn I rfl,sorted_ofFn J h,fullContractions_eq_det]
 let A:Matrix (Fin I.card) (Fin I.card) ℤ:=
  Matrix.of (fun i j↦ ((I.orderEmbOfFin rfl i+ J.orderEmbOfFin h j).choose
   (I.orderEmbOfFin rfl i):ℤ))
 let v (i:Fin I.card):ℤ:=(-1)^ I.orderEmbOfFin rfl i
 change _* (Matrix.of (fun i j↦ v i* A i j)).det= _
 rw [Matrix.det_mul_column,pairing,stateMinor,dite_eq_left h,pairingSign,pow_add]
 have hs:(∑ i:Fin I.card,I.orderEmbOfFin rfl i)= ∑ i∈ I,i:=by
  conv_rhs=> rw [← I.map_orderEmbOfFin_univ rfl]
  rw [Finset.sum_map]; rfl
 change _* ((∏ i,(-1:ℤ)^ I.orderEmbOfFin rfl i)* A.det)= _* A.det
 rw [Finset.prod_pow_eq_pow_sum,hs,mul_assoc]
end Fermion
end
section
namespace Fermion
theorem fullContractions_map {α β R:Type*} [CommRing R] (κ:β→ β→ R)
  (f g:α→ β) (l r:List α):
  fullContractions κ (l.map f) (r.map g)=
   fullContractions (fun x y↦ κ (f x) (g y)) l r:=by
 induction l generalizing r with
 | nil=>
  change (∑ _:Unit,if (r.map g).isEmpty then (1:R) else 0)=
   ∑ _:Unit,if r.isEmpty then (1:R) else 0
  simp
 | cons x l ih=>
  simp only [List.map_cons,fullContractions_cons]
  apply Fintype.sum_equiv (finCongr (List.length_map (f:=g)))
  intro j
  simp only [List.length_map,List.getElem_map,List.eraseIdx_map,ih]
  rfl
theorem fullContractions_tagged_kernelNumerator (I J:Finset ℕ) (h:J.card= I.card)
  (first second:Bool):
  fullContractions (fun f g:Bool× ℕ↦ kernelNumerator f.2 g.2)
   ((I.sort (· ≤ ·)).map (fun i↦ (first,i)))
   ((J.sort (· ≤ ·)).map (fun j↦ (second,j)))= pairing I J:=by
 rw [fullContractions_map]
 exact fullContractions_kernelNumerator I J h
end Fermion
end
section
namespace Fermion
open Filter LaurentPolynomial
open scoped BigOperators
theorem wordWeight_fieldWord (i:State) (b:Bool):
  wordWeight Prod.snd (fieldWord b i)= weight i:=by
 simp only [wordWeight,fieldWord,List.map_map]
 change (Multiset.map (fun t:ℕ↦ 2*t+1) (i.sort (· ≤ ·):Multiset ℕ)).sum= _
 rw [Finset.sort_eq]
 rfl
theorem eventually_cleared_wick_sum (i j α β:State) (hij:i.card= j.card)
  (s:ℤ) (L:ℕ)
  (hterm: ∀ p:Matching (fieldWord false i) (fieldWord true j),
   ∀ᶠ N:ℕ in atTop,
    ((1- T 1)^L* (p.weight (contractionPolynomial N)* mixedNormal p.residual α β)).coeff s-
    ((1- T 1)^L* (p.weight (fun f g↦ -(contractionPolynomial N g f))*
     mixedNormal p.residual α β)).coeff s=
    (if p.residual.isEmpty then p.weight (fun f g↦ kernelNumerator f.2 g.2) else 0)*
     (if α= β then 1 else 0)):
  ∀ᶠ N:ℕ in atTop,
   ((1- T 1)^L* (∑ p:Matching (fieldWord false i) (fieldWord true j),
    (p.weight (contractionPolynomial N)- p.weight (fun f g↦ -(contractionPolynomial N g f)))*
     mixedNormal p.residual α β)).coeff s= pairing i j* (if α= β then 1 else 0):=by
 filter_upwards [eventually_all.mpr hterm] with N hN
 rw [← fullContractions_tagged_kernelNumerator i j hij.symm false true]
 simp only [fullContractions,Finset.sum_mul,Finset.mul_sum,sub_mul,mul_sub,
  AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_sub,Finsupp.finsetSum_apply,Finsupp.sub_apply]
 exact Finset.sum_congr rfl (fun p _↦ hN p)
end Fermion
end
section
namespace Fermion
open Filter LaurentPolynomial
def LaurentCrossingIdentity:Prop:=
 ∀ (i j a b:State),i.Nonempty→ i.card= j.card→ weight a= weight b→ ∀ s:ℤ,
  ∀ᶠ N:ℕ in atTop,∀ (α β:FockState N),α.val= a→ β.val= b→
   (((1- T 1)^ order (weight i) (weight j))*
    ((fieldMatrix N false i* fieldMatrix N true j) α β-
     (-1:LaurentPolynomial ℤ)^(i.card*j.card)*
      ((fieldMatrix N true j* fieldMatrix N false i) α β))).coeff s=
    pairing i j* (if a= b then 1 else 0)
end Fermion
end
section
namespace Fermion
open Filter LaurentPolynomial
theorem laurentCrossingIdentity:LaurentCrossingIdentity:=by
 intro i j a b hi hij _ s
 have hl {x:State} (c:Bool):(fieldWord c x).length= x.card:=by simp [fieldWord]
 have htag (x:State) (c:Bool): ∀ f∈ fieldWord c x,f.1= c:=by
  intro f hf
  obtain ⟨t,_,rfl⟩:=List.mem_map.mp hf
  rfl
 have hne:fieldWord false i≠ []:=by
  intro h
  have h':=hl (x:=i) false
  rw [h,List.length_nil] at h'
  exact hi.card_pos.ne h'
 have het:=eventually_cleared_wick_sum i j a b hij s (order (weight i) (weight j)) fun p↦ by
  have h:=p.eventually_clear_term (by simpa only [hl] using hij) hne (htag i false)
   (htag j true) a b s
  by_cases hp:p.residual= []<;> simpa [hp,wordWeight_fieldWord] using h
 filter_upwards [het] with N hN
 intro α β ha hb
 rw [fieldMatrix_commutator_apply N i j α β]
 simpa only [ha,hb] using hN
end Fermion
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial
private lemma coeff_pair (f g:ℤ→ ℤ) (d e B w:ℤ)
   (hf: ∀ b,f b≠ 0→ d= b) (hg: ∀ b,g b≠ 0→ e= b)
   (hs:f d≠ 0→ g e≠ 0→ d+ e= B):
   (C (f d)* (C (g e)* T e):LaurentPolynomial ℤ).coeff w=
     f (B-w)* g w:=by
 rw [← mul_assoc,← map_mul,← single_eq_C_mul_T]
 rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
 by_cases he:e= w
 · subst w
   rw [ite_eq_left rfl]
   by_cases hg0:g e= 0
   · simp [hg0]
   by_cases hd:d= B-e
   · rw [hd]
   have hfd:f d= 0:=by
     by_contra hn
     have:=hs hn hg0
     omega
   have hfb:f (B-e)= 0:=by
     by_contra hn
     exact hd (hf _ hn)
   simp [hfd,hfb]
 · rw [ite_eq_right he]
   have hgw:g w= 0:=by
     by_contra hn
     exact he (hg _ hn)
   simp [hgw]
theorem coeff_field_pair {N:ℕ} (i j:State) (α β γ δ:FockState N) (L:ℕ) (w:ℤ)
   (hw:(weight α.val:ℤ)- weight β.val+ (weight γ.val- weight δ.val)= 0)
   (hL:2*(L:ℤ)+2= (weight i:ℤ)+weight j):
   (fieldMatrix N false i α β* fieldMatrix N true j γ δ).coeff w=
    blockMode i (-1-L-w) α.val β.val* blockMode j w γ.val δ.val:=by
 rw [fieldMatrix_apply,fieldMatrix_apply]
 simp only [fieldExponent,Bool.false_eq_true,↓reduceIte,T_zero,mul_one]
 let di:=modeDegree (i.sort (· ≤ ·)) α.val β.val
 let dj:=modeDegree (j.sort (· ≤ ·)) γ.val δ.val
 apply coeff_pair (fun b↦ blockMode i b α.val β.val) (fun b↦ blockMode j b γ.val δ.val)
   di dj (-1-L) w
 · exact fun _ hn↦ modeDegree_of_listMode_ne_zero hn
 · exact fun _ hn↦ modeDegree_of_listMode_ne_zero hn
 · intro h₁ h₂
   have h₃:=weight_eq_of_blockMode_ne_zero h₁
   have h₄:=weight_eq_of_blockMode_ne_zero h₂
   omega
end Fermion
end
end
section
noncomputable section
namespace Fermion
open Finset Filter LaurentPolynomial
private theorem coeff_sign_mul (n:ℕ) (p:LaurentPolynomial ℤ) (w:ℤ):
  (((-1:LaurentPolynomial ℤ)^n)* p).coeff w= ((-1:ℤ)^n)* p.coeff w:=by
 rw [show (-1:LaurentPolynomial ℤ)^n= C ((-1:ℤ)^n) by simp,
  ← single_eq_C,AddMonoidAlgebra.coeff_single_mul_apply]
 simp
private theorem coeff_supercomm {N:ℕ} (i j:State) (hi:i.Nonempty)
   (hij:i.card= j.card) (α β:FockState N) (hαβ:weight α.val= weight β.val)
   (s:ℤ):
   (((1- T 1)^ order (weight i) (weight j))*
      ((fieldMatrix N false i* fieldMatrix N true j) α β-
       (-1:LaurentPolynomial ℤ)^(i.card*j.card)*
        ((fieldMatrix N true j* fieldMatrix N false i) α β))).coeff s=
     truncatedRhs i j α.val β.val s N:=by
 rw [coeff_clear_pow_multiplier]
 apply sum_congr rfl
 intro a _
 congr 1
 simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_sign_mul,Matrix.mul_apply,
   AddMonoidAlgebra.coeff_sum,Finset.sum_apply']
 let L:=order (weight i) (weight j)
 have hL:=two_mul_order_add hi hij
 have hb: -1-(L:ℤ)-(s-a)= -s-1-L+a:=by ring
 congr 1
 · trans ∑ k:FockState N,blockMode i (-s-1-L+a) α.val k.val*
     blockMode j (s-a) k.val β.val
   · apply sum_congr rfl
     intro k _
     rw [coeff_field_pair i j α k k β L (s-a) (by omega) hL,hb]
   · exact sum_coe_sort (range N).powerset (fun k↦
      blockMode i (-s-1-L+a) α.val k* blockMode j (s-a) k β.val)
 · congr 1
   trans ∑ k:FockState N,blockMode j (s-a) α.val k.val*
     blockMode i (-s-1-L+a) k.val β.val
   · apply sum_congr rfl
     intro k _
     rw [mul_comm (fieldMatrix N true j α k),
      coeff_field_pair i j k β α k L (s-a) (by omega) hL,hb,mul_comm]
   · exact sum_coe_sort (range N).powerset (fun k↦
      blockMode j (s-a) α.val k* blockMode i (-s-1-L+a) k β.val)
private theorem eventually_fits (a:State): ∀ᶠ N:ℕ in atTop,a∈ (range N).powerset:=by
 filter_upwards [eventually_ge_atTop (weight a)] with N hN
 exact mem_powerset.mpr fun i hi↦ mem_range.mpr ((mode_lt_weight hi).trans_le hN)
theorem truncatedIdentity_of_laurent (h:LaurentCrossingIdentity):TruncatedIdentity:=by
 intro i j a b hi hij s
 change ∀ᶠ N:ℕ in atTop,pairing i j* (if a= b then 1 else 0)= truncatedRhs i j a b s N
 by_cases hab:weight a= weight b
 · filter_upwards [h i j a b hi hij hab s,eventually_fits a,eventually_fits b] with N hN ha hb
   let α:FockState N:=⟨a,ha⟩
   let β:FockState N:=⟨b,hb⟩
   exact (hN α β rfl rfl).symm.trans (coeff_supercomm i j hi hij α β hab s)
 · exact Eventually.of_forall fun N↦ by
    rw [truncatedRhs_eq_zero_of_weight_ne hi hij hab]
    simp [show a≠ b from fun he↦ hab (congrArg weight he)]
end Fermion
end
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas.Board
open NSA Growth HX HX.Obj IPred
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {S:NSA.Obj.{0}} [HIdx S]
variable {V:C.Obj}
variable {b:Board S V} {ok}
open NSA.Pin21
open Classical in
set_option maxHeartbeats 800000 in
def select {I:NSA.Obj} (f:Arr S I) (p:IPred I):Swatch S:=by
 refine (im (ad (ad (ad (ad start S) I) p) f) _).pick ?_
 rintro ⟨⟨⟨⟨_,S⟩,I⟩,p⟩,f⟩
 exact fun i=>decide (p (f i))
open Classical in
set_option maxHeartbeats 800000 in
def mark {I:NSA.Obj} (f:Arr S I) (x:I):Swatch S:=by
 refine (im (ad (ad (ad (ad start S) I) f) x) _).pick ?_
 rintro ⟨⟨⟨⟨_,S⟩,I⟩,f⟩,x⟩
 exact fun i=>decide (f i=x)
set_option maxHeartbeats 1200000 in
private lemma plotSel45 {I:NSA.Obj.{0}} (f:Arr S I):Legal (select f):=by
 refine legal_fun fun J _ h=>?_
 simp only [select,Image.pick,ad,extend,start]
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (legal_auto empty J) (legal_auto S J)) (legal_auto I J)) h) (legal_auto f J))
omit [HIdx S] in
lemma mark_value {I:NSA.Obj} (f:Arr S I) (x i):
  mark f x i= std true↔ f i= x:=by
 refine (ask (ad (ad (ad (ad (ad start S) I) f) x) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,S⟩,I⟩,f⟩,x⟩,i⟩
 simp
private lemma eq_of_iff45 {u v:Hy Bool} (h:u=std true↔ v=std true):u=v:=by
 revert h
 refine (ask (ad (ad start u) v) _).use ?_
 rintro ⟨⟨_,u⟩,v⟩ h
 cases u<;> cases v<;> simp_all
namespace Covers
variable (h:b.Covers ok)
include h
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1800000 in
lemma select_plus {I:NSA.Obj} (f:(Arr S I)) {p:IPred I} {x:I} (hx:x∉ p):
   b.mask (select f (plus x p))= b.mask (select f p)+ b.mask (mark f x):=by
 classical
 unfold mask
 rw [← h.add (h.ok_mask _) (h.ok_mask _)]
 congr 1
 revert hx
 refine (ask (ad (ad (ad (ad (ad (ad (ad start S) I) f) p) x) (HIdx.idxFin (I:=S))) (HIdx.idxDec (I:=S))) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,I⟩,f⟩,p⟩,x⟩,fi⟩,de⟩ hx
 letI:=fi
 letI:=de
 change ¬p x at hx
 apply Matrix.ext
 intro i j
 by_cases e:i= j
 · subst j
   by_cases b:f i= x<;> simp [b,hx]
 · simp [e]
set_option maxHeartbeats 1400000 in
lemma detect {I:NSA.Obj.{0}} [G.Small I]
  (f:(Arr S I)) {U D:V.Sub}
  (sense: ∀ x,(b.mask (mark f x)).image U≤ D):U≤ D:=by
 have k:=ipred_telescope
  (fun p=> ((b.mask (select f p)).image U⊔ D).dim)
  (by
   intro p x hx
   rw [h.select_plus f hx]
   refine Sub.dim_mono (sup_le ?_ le_sup_right)
   intro _ y hy
   obtain ⟨z,hz,rfl⟩:=Hom.mem_image.mp hy
   exact Sub.mem_sup.mpr ⟨_,Hom.mem_image_of_mem _ hz,
    _,sense x (Hom.mem_image_of_mem _ hz),(Hom.add_apply ..).symm⟩)
  (by
   refine legal_fun fun J _ w=>?_
   have a:=legal_auto V J
   have k:=((((legal_mask.map a).app (legal_auto S J)).app
    (legal_auto (inferInstance:HIdx S) J)).app (legal_auto b J)).app ((plotSel45 f).map w)
   have j:=(((Hom.legal_image.map a).app a).app k).app (legal_auto U J)
   exact (Sub.legal_dim.map a).app (((Sub.legal_sup.map a).app j).app (legal_auto D J)))
 rw [show select f fullP= iconst S (std true) by
    refine (ask (ad (ad (ad start S) I) f) _).use ?_
    rintro ⟨⟨⟨_,S⟩,I⟩,f⟩; funext i; simp,
  show select f emptyP= iconst S (std false) by
    refine (ask (ad (ad (ad start S) I) f) _).use ?_
    rintro ⟨⟨⟨_,S⟩,I⟩,f⟩; funext i; simp,
  h.mask_true,h.mask_false] at k
 rw [show Hom.image (1:(OAI.NumberTheory.RankCircuits.HX.Hom V V)) U= U by apply Sub.ext; intro x; rw [Hom.mem_image]; simp,
  show Hom.image (0:(OAI.NumberTheory.RankCircuits.HX.Hom V V)) U= ⊥ from bot_unique (by
   intro _ y hy; obtain ⟨_,_,rfl⟩:=Hom.mem_image.mp hy; simp),
  bot_sup_eq] at k
 exact sup_eq_right.mp (Sub.eq_of_le_of_dim_ge le_sup_right k).symm
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1400000 in
lemma detect_print [Nonempty S] {f:Paint S} (pf:Printable G f)
  {X Y:V.Flag} (sense: ∀ x,G.Mod x→ X.Via (b.mask (mark f x)) Y):
  X≤ Y:=by
 let s:=printGrain f pf
 have sf (i):f i∈ s.points:=
  mem_specks.mpr ⟨i,rfl⟩
 obtain ⟨u,e⟩: ∃ u:(Arr S s.index),∀ i,f i= ival (u i):=by
  obtain ⟨j,U,l⟩:=exists_rep_hy S
  obtain ⟨a,F,x⟩:=(rep_arr l (rep_std _ ℝ)).exists_rep f
  have rp:Rep a.stage (HFinset (fixed ℝ)) (fun _=>Finset ℝ):=
    rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_std _ ℝ))
  obtain ⟨r,T,y⟩:=rp.exists_rep s.points
  have z:=(l.reidx a).reidx r
  have g:=x.reidx r
  have k:Tr r.stage (∀i,f i∈ s.points) (fun i=>∀w,F (r i) w∈T i):=by
    refine tr_all _ _ _ _ z ?_
    intro i u X e
    exact HFinset.rep_mem (rep_std _ ℝ) (y.reidx u)
     (rep_ieval (z.reidx u) (rep_std _ ℝ) (g.reidx u) e)
  obtain ⟨o,_,m⟩:=reindex_of_eventually (k.mp sf)
  have q:=HFinset.rep_pred (rep_std _ ℝ) (y.reidx o)
  have n:=rep_isubtype (rep_std _ ℝ) q
  obtain ⟨v,e⟩:=(rep_arr (z.reidx o) n).exists_represented (fun i w=>⟨_,m i w⟩)
  refine ⟨v,fun i=>?_⟩
  obtain ⟨w,X,u⟩:=(z.reidx o).exists_rep i
  have Z:=(z.reidx o).reidx w
  exact (rep_ieval Z (rep_std _ ℝ) ((g.reidx o).reidx w) u).unique
    (rep_ival (rep_std _ ℝ) (q.reidx w) (rep_ieval Z (n.reidx w) (e.reidx w) u))
 intro t
 refine h.detect u fun i=> ?_
 rw [show mark u i= mark f (s.weight i) by
  apply arr_ext
  intro j
  apply eq_of_iff45
  rw [mark_value,mark_value,e]
  exact ⟨fun v=>congrArg ival v,fun v=>ival_inj v⟩]
 exact sense _ (Grain.weight_mod i) t
end Covers
set_option synthInstance.maxSize 2048 in
def Match (b:Board S V) (c:Swatch S) (X Y:V.Flag):=
 X.Via (b.mask c) Y∧ Y.Via (b.mask c) X
variable {c:Swatch S} {X Y Z W:V.Flag}
set_option synthInstance.maxSize 2048 in
lemma Match.symm (k:b.Match c X Y):b.Match c Y X:=And.symm k
set_option synthInstance.maxSize 2048 in
lemma Match.trans (h:b.Covers ok) (k:b.Match c X Y) (l:b.Match c Y Z):
  b.Match c X Z:=by
 have e:(b.mask c).comp (b.mask c)= b.mask c:=h.mask_idem c
 exact ⟨e ▸ k.1.comp l.1,e ▸ l.2.comp k.2⟩
lemma Match.plus (k:b.Match c X Y) (l:b.Match c Z W):
   b.Match c (X+Z) (Y+W):=
 ⟨k.1.plus l.1,k.2.plus l.2⟩
lemma Match.shift (k:b.Match c X Y) (x mx):
   b.Match c (X.shift x mx) (Y.shift x mx):=
 ⟨fun _=> by rw [Flag.cut_shift,Flag.cut_shift]; exact k.1 _,
  fun _=> by rw [Flag.cut_shift,Flag.cut_shift]; exact k.2 _⟩
set_option synthInstance.maxSize 2048 in
def Split (b:Board S V) (X:V.Flag):=
 ∀ c,X.Via (b.mask c) X
lemma Split.match_self (k:b.Split X) (c):b.Match c X X:=
 ⟨k c,k c⟩
lemma Split.zero (b:Board S V):b.Split 0:=by
 intro c t
 rw [Flag.cut_zero]
 split
 · exact le_top
 · simp
lemma Split.plus (k:b.Split X) (l:b.Split Y):
 b.Split (X+Y):=fun c=> (k c).plus (l c)
lemma Striped.agree (h:b.Covers ok) {f g:Paint S}
   (k:b.Striped f X) (l:b.Striped g Y)
   (same: ∀ i,c i= std true→ f i= g i):
   b.Match c X Y:=
 ⟨k.image h l (h.ok_mask c) (fits_mask same),
   l.image h k (h.ok_mask c) (fits_mask (fun i a=> (same i a).symm))⟩
lemma Striped.split (h:b.Covers ok) {f} (k:b.Striped f X):
 b.Split X:=fun _=> (k.agree h k (fun _ _=> rfl)).1
namespace Covers
variable (h:b.Covers ok) [Nonempty S] {f:Paint S}
include h
set_option synthInstance.maxSize 2048 in
lemma patch_const (pf:Printable G f) {x:(fixed ℝ)} (m:G.Mod x):
  b.Match (mark f x) (b.stripe f) (V.const x m):=
 (h.stripe pf).agree h h.stripe_const
  (fun i e=> by rw [iconst_apply]; exact (mark_value ..).mp e)
lemma patch_shift (k:b.Split X) (pf:Printable G f)
  {x:(fixed ℝ)} (m:G.Mod x):
  b.Match (mark f x) (X+ b.stripe f) (X.shift x m):=by
 rw [←Flag.plus_const]
 exact (k.match_self _).plus (h.patch_const pf m)
lemma ext_print (pf:Printable G f)
  (sense: ∀ x,G.Mod x→ b.Match (mark f x) X Y):
  X= Y:=
 le_antisymm (h.detect_print pf fun x m=> (sense x m).1)
  (h.detect_print pf fun x m=> (sense x m).2)
lemma add_stripe (k:b.Split X) (l:b.Split Y)
  (pf:Printable G f):
  (X+b.stripe f)+Y= (X+Y)+b.stripe f:=by
 refine h.ext_print pf fun x m=> ?_
 have a:=(h.patch_shift k pf m).plus (l.match_self _)
 rw [Flag.shift_add] at a
 exact a.trans h (h.patch_shift (k.plus l) pf m).symm
omit h [Nonempty S] in
set_option synthInstance.maxSize 2048 in
lemma map_split {κH:HX.Sig G} {H:HX G κH} {U:H.Obj} (d:Board S U)
  (φ:CutMap V U)
  (ax: ∀ {c u v},(b.mask c).image u≤ v→
   (d.mask c).image (φ u)≤ φ v)
  (k:b.Split X):d.Split (φ.map X):=
 fun _ _=> ax (k _ _)
set_option synthInstance.maxSize 2048 in
lemma map_stripe {κH:HX.Sig G} {H:HX G κH} {U:H.Obj} {d:Board S U} {ok'}
  (i:d.Covers ok') (φ:CutMap V U)
  (ax: ∀ {c u v},(b.mask c).image u≤ v→
   (d.mask c).image (φ u)≤ φ v)
  (k:b.Split X) (pf:Printable G f):
  φ.map (X+ b.stripe f)= φ.map X+ d.stripe f:=by
 refine i.ext_print pf fun x m=> ?_
 refine Match.trans i ?_
  (i.patch_shift (map_split d φ ax k) pf m).symm
 rw [←CutMap.map_shift]
 exact ⟨fun _=> ax ((h.patch_shift k pf m).1 _),
  fun _=> ax ((h.patch_shift k pf m).2 _)⟩
end Covers
end OAI.NumberTheory.RankCircuits.Pas.Board
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas.Board
open NSA HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable {S:NSA.Obj.{0}} [HIdx S] {b:Board S V}
variable {ok} (hb:b.Covers ok)
include hb
lemma Striped.via_mask {c d:Paint S} {X Y:V.Flag}
  (x:b.Striped c X) (y:b.Striped d Y)
  {P Q:V.Flag} {f:V.End} {e:(fixed ℝ)} {me:G.Mod e}
  (pass: ∀ i t j u,j+ u+ e≤ i+ t→
    (b.mask (toggle (patch d j))* f* b.mask (patch c i)).image (P.cut t)≤ Q.cut u):
  (X+ P).Via f ((Y+ Q).shift e me):=by
 intro z
 rw [Hom.image_le,Flag.cut_add_le]
 intro i t h
 rw [← Hom.image_le,Flag.cut_shift,Flag.le_cut_add_test]
 intro j u k
 rw [x,y,Hom.image_le_iff]
 intro v hv
 obtain ⟨r,p⟩:=Sub.mem_inf.mp hv
 have e:b.mask (patch c i) v= v:=by
  obtain ⟨w,rfl⟩:=Hom.mem_range.mp r
  rw [← Hom.mul_apply,hb.mask_idem]
 have q:=Hom.map_mem (pass i t j u (by linarith)) p
 rw [Hom.mul_apply,e,Hom.mul_apply] at q
 refine Sub.mem_sup.mpr ⟨_,Hom.apply_mem_range _ (f v),_,q,?_⟩
 rw [← Hom.add_apply,hb.mask_add_toggle,Hom.one_apply]
end OAI.NumberTheory.RankCircuits.Pas.Board
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth ScaleSeq Stairs HX HX.Obj
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station) (s:Slot)
set_option synthInstance.maxSize 2048 in
def teeth (r:fixed ℝ):=hnceil (z.n*(r*s.t))
open Transfer Transfer.Prog ShelfModel Lift
private lemma tc {j:Stage} {x:Hy ℝ} {a:Sample→ℝ} (h:Rep j x a):
 Rep j (hnceil x) (fun i=>⌈a i⌉₊):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
@[simp] lemma teeth_zero:z.teeth s 0=0:=by
 rw [teeth,zero_mul,mul_zero]
 exact ((tc (pz .first)).eq_iff (pz _)).mpr (.of_forall fun _=>by simp)
@[simp] lemma teeth_one:z.teeth s 1=s.m z.n:=by
 rw [teeth,one_mul]
 obtain ⟨_,_,_,h,k⟩:=pair_rep_hy z.n s
 exact Rep.unique (tc (pm (phnat h) (rep_map Stamp.t k))) (rep_map₂ Stamp.m k h)
lemma teeth_mono:Monotone (z.teeth s):=by
 intro r q e
 apply (show Monotone hnceil by
  intro a b l
  obtain ⟨_,_,_,h,k⟩:=pair_rep_hy a b
  exact (ple (tc h) (tc k)).mpr (((ple h k).mp l).mono fun _ i=>Nat.ceil_mono i))
 exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e s.t_pos.le) z.on_n.1.le
lemma teeth_ceil {r} (hr:0≤ r):
 z.n*(r*s.t)≤(z.teeth s r:fixed ℝ)∧
   (z.teeth s r:fixed ℝ)< z.n*(r*s.t)+1:=by
 obtain ⟨_,_,h⟩:=exists_rep_hy ((z.n:fixed ℝ)*(r*s.t))
 have b:=phnat (α:=ℝ) (tc h)
 have l:=mul_nonneg z.on_n.1.le (mul_nonneg hr s.t_pos.le)
 exact ⟨(ple h b).mpr (.of_forall fun _=>Nat.le_ceil _),
  (plt b (pa h (po _))).mpr (((ple (pz _) h).mp l).mono fun _ i=>Nat.ceil_lt_add_one i)⟩
lemma thin_teeth {r} (hr:StairFrac r):
 s.thin r≤z.notch s (z.teeth s r):=by
  rw [Slot.le_def,s.thin_I,notch_I,HB.subset]
  refine ⟨⟨le_rfl,le_rfl⟩,?_⟩
  rw [s.thin_t hr,z.notch_t,le_min_iff,le_div_iff₀' z.on_n.1]
  exact ⟨mul_le_of_le_one_left s.t_pos.le hr.2.le,
   (z.teeth_ceil s hr.1.le).1.trans (le_max_left ..)⟩
private lemma te {s t:Slot} (h:z.Live s) (l:t≤ s):z.res s t=z.ev t s.mu:=by
 rw [←z.res_ev h l h.mu,z.ev_self h,Hom.comp_id]
private lemma ts {s t:Slot} (h:z.Live s) (l:t≤ s):(z.res s t).Surjective:=by
 intro _ a
 have e:=z.res_ev h l (h.mono l).mu
 rw [z.ev_self (h.mono l)] at e
 exact ⟨_,by simpa using Hom.congr e a⟩
private lemma dg:z.d≤z.G:=by
 by_contra! l
 exact z.gaps_d.2 (Scale.Mod.mono z.on_r.2 (z.rG.trans l).le)
variable {s} (hs:z.Live s)
include hs
lemma thin_teeth_mu {r} (hr:StairFrac r):
 z.G.res (s.thin r).mu=z.G.res (z.notch s (z.teeth s r)).mu:=by
 have l:=((Slot.le_def ..).mp (z.thin_teeth s hr)).2
 have u:(z.notch s (z.teeth s r)).t≤(s.thin r).t+1/z.n:=by
  rw [z.notch_t]
  refine le_trans (min_le_right ..) ?_
  rw [div_le_iff₀' z.on_n.1,mul_add,mul_div_cancel₀ _ z.on_n.1.ne',s.thin_t hr]
  exact max_le (z.teeth_ceil s hr.1.le).2.le
   (le_add_of_nonneg_left (mul_nonneg z.on_n.1.le (mul_nonneg hr.1.le s.t_pos.le)))
 have m:=(hs.mono (s.thin_le r)).mod.2.2.mono z.dg
 have n:=(hs.mono (z.notch_le s (z.teeth s r))).mod.2.2.mono z.dg
 have w:z.G.Tiny (z.n:fixed ℝ)⁻¹:=by
  by_contra a
  have b:=(Scale.mod_inv_of_nontiny a).mono z.sharp_ge
  rw [inv_inv] at b
  have q:=Much.abs_lt z.bounds.1
  rw [abs_one] at q
  apply z.bounds.2
  refine Grow.trans b (.of_abs_le ?_)
  rw [abs_pow,abs_one]
  exact one_le_pow₀ q.le
 have e:=(Scale.res_eq_iff m n).mpr (Grow.trans_much (Grow.of_abs_le (by
  rw [abs_of_nonpos (sub_nonpos.mpr l),abs_of_pos (inv_pos.mpr z.on_n.1)]
  rw [one_div] at u
  linarith)) w)
 have k:=z.G.mod_one.of_between s.I.ell_pos.le s.ell_lt.le
 simp only [Slot.mu,Slot.ell,s.thin_I,notch_I]
 rw [Scale.res_mul m k,Scale.res_mul n k,e]
lemma suffixX_teeth {r} (hr:StairFrac r):
 z.suffixX s r=(z.res s (z.notch s (z.teeth s r))).ker:=by
 have d:=z.thin_teeth s hr
 have e:=z.notch_le s (z.teeth s r)
 symm
 refine HX.Obj.Sub.eq_of_le_of_dim_ge (ker_le (g:=z.res _ (s.thin r)) ?_) ?_
 · rw [z.te hs e,z.te hs (d.trans e)]
   exact z.res_ev (hs.mono e) d hs.mu
 rw [z.suffixX_dim hs hr,ker_dim (z.ts hs e),z.dim_X hs,z.dim_X (hs.mono e),
  ←z.thin_teeth_mu hs hr,s.res_thin hr (hs.mu.2.mono z.dg)]
 exact le_of_eq (by ring)
lemma rampX_cut (x:fixed ℝ):
 (z.rampX s).cut x=(z.res s (z.notch s (z.teeth s (point z.G x)))).ker:=by
  rcases (z.rampX_follows hs).cases x with ⟨e,k⟩|⟨e,k⟩|⟨e,k⟩
  · rw [k,e,z.teeth_zero]
    symm
    apply HX.Obj.Sub.eq_of_le_of_dim_ge le_top
    rw [ker_dim (z.ts hs (z.notch_le s 0)),z.dim_X (hs.mono (z.notch_le s 0)),z.notch_zero_mu]
    simp
  · rw [k,e,z.teeth_one,z.notch_full _ le_rfl,z.te hs le_rfl,z.ev_self hs];apply Sub.ext;intro x;simp
  · rw [k,z.suffixX_teeth hs e]
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
open Pas
variable {z:Station}
variable {S:NSA.Obj.{0}} [HIdx S] (w:Hawser z S)
variable {s:Slot}
namespace Pas.Hawser
lemma raw_seat (hs:s.Mod z.u) {M} (hm:z.Worn M) {P:zMat S}
  {c:(fixed ℝ)} (m:z.u.Mod c) (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (z.ht (w.map P)) (c)):
  (z.slot s 0 M).Budget z.u (z.slot s 0 M) ((w.cold s).seat P) (c*s.nu):=by
 have f:=z.slot_ver hs (x:=0) z.u.mod_zero m hm hm (w.ok P) (by simpa only [zero_add] using h)
  (fun _ _=> w.flies ..)
 have g:=z.slot_price_width (s:=s) (z.live hs) m (y:=0) z.u.mod_zero hm
 have a:=g.comp f
 rw [Hom.id_comp] at a
 refine a.relax ?_
 rw [zero_add,sub_zero]
 apply AlmostLE.mul_right_nonneg _ s.nu_pos.le (Slot.nu35 hs)
 exact AlmostLE.max_lub ((AlmostLE.of_le (z.ht_nonneg _)).trans h) (AlmostLE.of_le le_rfl)
set_option synthInstance.maxSize 2048 in
lemma raw_mask (hs:s.Mod z.u) {M} (hm:z.Worn M) (d:Pas.Swatch S):
  (z.slot s 0 M).Budget z.u (z.slot s 0 M) ((w.cold s).mask d) 0:=by
 simpa only [zero_mul,Board.mask] using w.raw_seat hs hm (P:=zMask d) (c:=0) z.u.mod_zero
  (B35.le (by simpa only [zHt_mask,zero_div] using w.ht (zMask d)))
end Pas.Hawser
namespace SQ.Fixture
lemma striped_lower (k:Fixture z) (hs:s.Mod z.u)
  {F:(z.X s).Flag} (hf:F.box 1)
  {f} (d:(w.cold s).Striped f F):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (-(7*k.tax s)) ((k.bank s).dg F):=by
 apply k.bank_window hs hf
 intro x
 rw [d x]
 exact k.range_lower hs _ (w.raw_mask hs k.worn_base _)
end SQ.Fixture
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- Sector estimates for Assembly.Zeal
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous VF ScaleSeq
open NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog
open Filter
private theorem ceilRep71 {j:Stage} {x:Hy ℝ} {a:Sample→ℝ} (h:Rep j x a):
  Rep j (hnceil x) (fun i=>⌈a i⌉₊):=
 rep_read _ (fun _:(_:PUnit.{1})× ℝ=> ℕ) (fun ρ=>⌈ρ.2⌉₊) _
  (fixed ℕ) _ _ (models_push _ (fun _=>ℝ) (fixed ℝ) _ x _ _ models_empty h)
private theorem ceil71 (x:Hy ℝ) (hx:0<x):
  x≤(hnceil x:Hy ℝ)∧ (hnceil x:Hy ℝ)≤x+1:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 have t:=phnat (α:=ℝ) (ceilRep71 h)
 exact ⟨(ple h t).mpr (Eventually.of_forall fun _=>Nat.le_ceil _),
  (ple t (pa h (po j))).mpr (((plt (pz j) h).mp hx).mono fun i hi=>
   (Nat.ceil_lt_add_one hi.le).le)⟩
private theorem members71 {n:fixed ℕ} (p:0<(n:fixed ℝ)):Nonempty (HFin n):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy n
 apply (tr_nonempty _ _ (rep_hfin h)).mpr
 filter_upwards [(plt (pz j) (phnat (α:=ℝ) h)).mp p] with i v
 exact ⟨⟨0,by exact_mod_cast v⟩⟩
lemma ratio71 (s:Slot):1-s.a/s.b≤ s.ell:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy s.I
 apply (ple (ps (po j) (pd (rep_map Band.a h) (rep_map Band.b h))) (rep_map Band.ell h)).mpr
 apply Eventually.of_forall
 intro i
 simpa only [Band.ell,inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos (a i).pos' (a i).pos)
private theorem tinyThread71 {x:fixed ℝ} (m:(QS 90000).Mod x⁻¹) (p:0<x):thread≤x:=by
 have l:Much (QS 90000).v 1 (Q 100000):=fun v=>
  Q_gap (by decide:90000<100000) (Grow.change v (QS_cmp _).1)
 have a:=inv_anti₀ (inv_pos.mpr p) (B35.far m l (Q_pos _)).le
 rwa [inv_inv] at a
private lemma twiceGrowth71 {x y g:fixed ℝ} (p:0≤x) (q:0≤y) (h:x≤2*y):Grow g x y:=by
 have b:Grow g x (y+y):=Grow.of_abs_le (by
  rw [abs_of_nonneg p,abs_of_nonneg (add_nonneg q q),←two_mul]
  exact h)
 exact b.trans (Grow.add (Grow.refl _) (Grow.refl _))
set_option maxHeartbeats 680000 in
lemma weave71 {s:Slot} {w:fixed ℝ} (a:s.Good (QS 90000)) (b:Much 2 s.ell 1)
   (l:Grow w s.a 1) (r:Grow w 1 s.a):
   ∃ n:fixed ℕ,Nonempty (HFin n)∧ gS.Mod n∧ ∀ i:HFin n,
    (Grow w (s.sector i).a 1∧ Grow w 1 (s.sector i).a)∧
    Grow 2 (s.sector i).ell thread∧ Grow 2 thread (s.sector i).ell∧ thread≤(s.sector i).t:=by
 have ep:=s.ell_pos
 have tp:0<thread:=inv_pos.mpr (Q_pos _)
 have et:=tinyThread71 a.2.2 ep
 let n:=hnceil (s.ell/thread)
 have k:s.ell/thread≤(n:fixed ℝ)∧ (n:fixed ℝ)≤ s.ell/thread+1:=ceil71 _ (div_pos ep tp)
 have np:0<(n:fixed ℝ):=(div_pos ep tp).trans_le k.1
 have q:gS.Mod (s.ell/thread):=by
   rw [thread,div_inv_eq_mul]
   exact (B35.unif b.grow _).mul (N36.mq (by decide:100000≤1000000))
 have m:gS.Mod n:=B35.down (q.add gS.mod_one) np.le k.2
 refine ⟨n,members71 np,m,?_⟩
 intro i
 have d:=s.sector_posn i
 have u:Grow w (s.sector i).a s.a:=twiceGrowth71 (s.sector i).a_pos.le s.a_pos.le
   ((s.sector i).lt.le.trans (d.2.trans s.b_le))
 have v:Grow w s.a (s.sector i).a:=Grow.of_abs_le (by
   rw [abs_of_pos s.a_pos,abs_of_pos (s.sector i).a_pos]
   exact d.1)
 refine ⟨⟨u.trans l,r.trans v⟩,?_⟩
 rw [s.sector_ell,s.sector_t]
 have j:=(div_le_iff₀ tp).mp k.1
 refine ⟨Grow.of_abs_le ?_,twiceGrowth71 tp.le (div_pos ep np).le ?_,tinyThread71 a.2.1 s.t_pos⟩
 · rw [abs_of_pos (div_pos ep np),abs_of_pos tp,div_le_iff₀ np,mul_comm]
   exact j
 rw [←mul_div_assoc,le_div_iff₀ np,mul_comm thread,two_mul]
 have f:=mul_le_mul_of_nonneg_right k.2 tp.le
 rw [add_mul,div_mul_cancel₀ _ tp.ne',one_mul] at f
 exact f.trans (add_le_add le_rfl et)
lemma sectorsMean71 [PlaceAPI] {z:Archive} {s:Slot} {n:fixed ℕ}
  {A B:∀ u,(z.main.X u).Flag} (a:Silhouette z A) (b:Silhouette z B):
  Legal (fun i:HFin n=>(A (s.sector i)).nd (B (s.sector i))^2):=by
 refine legal_fun fun _ _ h=>?_
 have k:=(sector52 s n).map h
 exact (Scale.legal_pow 2).map (((Flag.legal_nd.map (z.main.legal_X.map k)).app
  (a.legal.map k)).app (b.legal.map k))
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Igneous Square HX Leaf
open scoped Rack
namespace Tunnel
end Tunnel
namespace Ramp
def visor:topS.R:=topS.res (Q 999)
end Ramp
namespace Leaf
abbrev pressS:=QS 1010000
end Leaf
namespace Igneous
variable {E:EC.Env} {B C:NSA.Obj.{0}}
set_option synthInstance.maxSize 2048 in
abbrev Strokesheet (E:EC.Env):=IPred ((ProdObj (Packet E) (Packet E)))
set_option synthInstance.maxSize 2048 in
def strokesheet (X:(Arr (Packet E) B)):Strokesheet E:=
 (Prog.read _ (fun ρ=> ((Igneous.Rack.Packet ρ.1.1.1.2 ρ.1.1.2)× (Igneous.Rack.Packet ρ.1.1.1.2 ρ.1.1.2))→ Prop) (fun ρ=> fun i=> (ρ.2 i.1)= (ρ.2 i.2)) (Prog.push _ (fun ρ=> (Igneous.Rack.Packet ρ.1.1.2 ρ.1.2)→ ρ.2) _ (Prog.push _ (fun ρ=> Type) _ (Prog.push _ (fun ρ=> EC.Job E) _ (Prog.push Unit (fun ρ=> Igneous.Rack) _ Prog.empty Igneous.rack) (Igneous.job E)) B) X) (Igneous.Strokesheet E) (doneClose _ _ (fun j3=> dischargeFixed _ _ _ Igneous.rack _ (rep_std _ Igneous.Rack) (fun y4 h5=> dischargeFixed _ _ _ (Igneous.job E) _ (rep_std _ (EC.Job E)) (fun y6 h7=> dischargeFixed _ _ _ B _ (rep_std _ Type) (fun y8 h9=> discharge _ _ _ X _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7))) h9)) (fun r10 y11 h12=> doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r10)) (Rep.reidx h7 r10)) (Rep.reidx h9 r10)) h12) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r10)) (Rep.reidx h7 r10)))) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r10)) (Rep.reidx h7 r10)))))) (rep_std _ Prop)))))))))))
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
set_option maxHeartbeats 1900000 in
theorem strokesheet_same {X:(Arr (Packet E) B)} {Y:(Arr (Packet E) C)} (h:hSame X Y):
  strokesheet X= strokesheet Y:=by
 revert h
 refine (ask (ad (ad (ad (ad (ad (ad start rack) (job E)) B) C) X) Y) _).use ?_
 rintro ⟨⟨⟨⟨_,B⟩,C⟩,X⟩,Y⟩ h
 funext i
 exact propext ⟨fun e=>h.2 e,fun e=>h.1 e⟩
set_option synthInstance.maxSize 2048 in
def Sends (p:HPerm (Packet E)) (X:(Arr (Packet E) B)) (Y:(Arr (Packet E) C)):Prop:=
 ∀ x y,Y (p x)= Y (p y)↔ X x= X y
end Igneous
namespace Archive
open Ramp
variable (z:Archive)
class Printer where
 pigmentType:NSA.Obj.{0}
 value:pigmentType→ z.Z.Pt
 legal_value:Legal value
 plant:((Arr (Actor z.E) pigmentType))→ z.Z.Pt
 legal_plant:Legal plant
 d_plant (f g):(plant f).d (plant g)^ 2=
  ravg fun a=> (value (f a)).d (value (g a))^ 2
 box_plant (f):(plant f).box visor
 light:(Arr (Strokesheet z.E) (Arr (Ear z.E) pigmentType))
 dark:(Arr (Strokesheet z.E) (Arr (Ear z.E) pigmentType))
 beacon:(Arr Tile (Arr (Ear z.E) pigmentType))
 mask:(Arr (IPred Bit) (Arr Tile (Arr (Ear z.E) pigmentType)))
 ignition:(Arr Tile (Arr (Ear z.E) pigmentType))
 light_eq {B C:NSA.Obj.{0}} {X:(Arr (Packet z.E) B)} {Y:(Arr (Packet z.E) C)} {p}
  (bin:Binned p) (s:Sends p X Y) (ω):
  light (strokesheet Y) (hitEar p ω)= light (strokesheet X) ω
 dark_eq {B C:NSA.Obj.{0}} {X:(Arr (Packet z.E) B)} {Y:(Arr (Packet z.E) C)} {p}
  (bin:Binned p) (s:Sends p X Y) (ω):
  dark (strokesheet Y) (hitEar p ω)= dark (strokesheet X) ω
 beacon_eq {p} (bin:Binned p) (b ω):beacon b (hitEar p ω)= beacon b ω
 mask_eq {p} (bin:Binned p) (h b ω):mask h b (hitEar p ω)= mask h b ω
 ignition_eq {p} (bin:Binned p) (s:Sends p (letterbook z.E) (letterbook z.E))
  (b ω):ignition b (hitEar p ω)= ignition b ω
variable [z.Printer]
abbrev Ink:=Printer.pigmentType z
abbrev Cast:=(Arr (Actor z.E) z.Ink)
def pigment:z.Ink→ z.Z.Pt:=Printer.value
def enact:z.Cast→ z.Z.Pt:=Printer.plant
theorem legal_pigment:Legal z.pigment:=Printer.legal_value
theorem legal_enact:Legal z.enact:=Printer.legal_plant
theorem d_enact (f g:z.Cast):(z.enact f).d (z.enact g)^ 2=
  ravg fun a=> (z.pigment (f a)).d (z.pigment (g a))^ 2:=
 Printer.d_plant f g
theorem box_enact_one (f:z.Cast):(z.enact f).box visor:=
 Printer.box_plant f
theorem box_enact (f:z.Cast):(z.enact f).box (visor+ visor):=
 (z.box_enact_one f).mono (le_add_of_nonneg_right (by
  have m:topS.Mod (Q 999):=(Scale.of_le (h:=Q_below 999)).mp
   (QS_strictMono.monotone (by decide:999≤1260000))
  rw [←topS.res_zero]
  exact (Scale.res_le_iff topS.mod_zero m).mpr (AlmostLE.of_le (Q_pos _).le)))
end Archive
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Archive
open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt
open scoped Rack
open Leaf
variable (z:Archive) [z.Printer]
variable {B C:Obj.{0}}
open Transfer Transfer.Prog
private lemma eyes62:Legal (@Igneous.seen z.E):=by
 exact legal_fun fun W _ h=>plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (legal_auto Prog.empty W) (legal_auto rack W)) (legal_auto (job z.E) W)) h)
private lemma pack62 {I J K:Obj.{0}} [Testable I] {f:I→J} (l:Legal f):
  Legal (fun v:Arr J K=>opack fun i=>v (f i)):=by
 refine legal_fun fun W v h=>plot_opack (legal_auto I W) (legal_auto K W) ?_
 exact plot_fun fun R r i hi=>(((legal_ieval.map (legal_auto J R)).app (legal_auto K R)).app
  (h.reindex r)).app (l.map hi)
set_option maxHeartbeats 900000 in
private lemma sheet62:Legal (fun (B:Obj.{0}) (X:Arr (Packet z.E) B)=>strokesheet X):=by
 refine legal_fun fun _ _ a=>plot_fun fun W r _ b=>?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (legal_auto Prog.empty W) (legal_auto rack W)) (legal_auto (job z.E) W)) (a.reindex r)) b)
private lemma pigment62 (w:Arr Tile (Arr (Ear z.E) z.Ink)):
  Legal (fun a:Actor z.E=>w (ifst a) (seen a)):=by
 refine legal_fun fun W a h=>?_
 exact (((legal_ieval.map (legal_auto (Ear z.E) W)).app (legal_auto z.Ink W)).app
  ((legal_ieval_const w).map (legal_ifst.map h))).app ((eyes62 z).map h)
set_option synthInstance.maxSize 2048 in
def penRay (X:(Arr (Packet z.E) B)):(Arr (Ear z.E) z.Ink):=
 Printer.light (strokesheet X)
set_option synthInstance.maxSize 2048 in
def rayCast (X:(Arr (Packet z.E) B)):z.Cast:=
 opack fun a=> z.penRay X (seen a)
set_option synthInstance.maxSize 2048 in
def ray (X:(Arr (Packet z.E) B)):=z.enact (z.rayCast X)
theorem legal_ray:Legal (fun B x=> z.ray (B:=B) x):=by
 refine legal_fun fun _ _ h=>plot_fun fun _ t _ k=>?_
 exact z.legal_enact.map ((pack62 (K:=z.Ink) (eyes62 z)).map
  ((legal_ieval_const (Printer.light)).map (((sheet62 z).map (h.reindex t)).app k)))
theorem box_ray (X:(Arr (Packet z.E) B)):(z.ray X).box visor:=
 z.box_enact_one _
set_option synthInstance.maxSize 2048 in
@[simp] theorem rayCast_apply (X:(Arr (Packet z.E) B)) (a):
  z.rayCast X a= z.penRay X (seen a):=by
 apply opack_apply;exact legal_fun fun _ _ h=>(legal_ieval_const (z.penRay X)).map ((eyes62 z).map h)
theorem penRay_eq {X:(Arr (Packet z.E) B)} {Y:(Arr (Packet z.E) C)} {p}
  (bin:Binned p) (s:Sends p X Y)
  (ω):
  z.penRay Y (hitEar p ω)= z.penRay X ω:=
 Printer.light_eq bin s ω
set_option synthInstance.maxSize 2048 in
def penBack (X:(Arr (Packet z.E) B)):(Arr (Ear z.E) z.Ink):=
 Printer.dark (strokesheet X)
set_option synthInstance.maxSize 2048 in
def backCast (X:(Arr (Packet z.E) B)):z.Cast:=
 opack fun a=> z.penBack X (seen a)
set_option synthInstance.maxSize 2048 in
def back (X:(Arr (Packet z.E) B)):=z.enact (z.backCast X)
theorem legal_back:Legal (fun B x=> z.back (B:=B) x):=by
 refine legal_fun fun _ _ h=>plot_fun fun _ t _ k=>?_
 exact z.legal_enact.map ((pack62 (K:=z.Ink) (eyes62 z)).map
  ((legal_ieval_const (Printer.dark)).map (((sheet62 z).map (h.reindex t)).app k)))
theorem box_back (X:(Arr (Packet z.E) B)):(z.back X).box visor:=
 z.box_enact_one _
set_option synthInstance.maxSize 2048 in
@[simp] theorem backCast_apply (X:(Arr (Packet z.E) B)) (a):
  z.backCast X a= z.penBack X (seen a):=by
 apply opack_apply;exact legal_fun fun _ _ h=>(legal_ieval_const (z.penBack X)).map ((eyes62 z).map h)
theorem penBack_eq {X:(Arr (Packet z.E) B)} {Y:(Arr (Packet z.E) C)} {p}
  (bin:Binned p) (s:Sends p X Y)
  (ω):
  z.penBack Y (hitEar p ω)= z.penBack X ω:=
 Printer.dark_eq bin s ω
set_option synthInstance.maxSize 2048 in
def penMT (b:Tile):(Arr (Ear z.E) z.Ink):=
 Printer.beacon b
set_option synthInstance.maxSize 2048 in
def mtCast:z.Cast:=
 opack fun a=> z.penMT (ifst a) (seen a)
set_option synthInstance.maxSize 2048 in
def mt:=z.enact z.mtCast
theorem box_mt:z.mt.box visor:=
 z.box_enact_one _
set_option synthInstance.maxSize 2048 in
@[simp] theorem mtCast_apply (a):
  z.mtCast a= z.penMT (ifst a) (seen a):=by
 apply opack_apply;exact pigment62 z Printer.beacon
theorem penMT_eq {p}
  (bin:Binned p)
  (b:Tile) (ω):
  z.penMT b (hitEar p ω)= z.penMT b ω:=
 Printer.beacon_eq bin b ω
set_option synthInstance.maxSize 2048 in
def penShadow (h:IPred Bit) (b:Tile):(Arr (Ear z.E) z.Ink):=
 Printer.mask h b
set_option synthInstance.maxSize 2048 in
def shadowCast (h:IPred Bit):z.Cast:=
 opack fun a=> z.penShadow h (ifst a) (seen a)
set_option synthInstance.maxSize 2048 in
def shadowMT (h:IPred Bit):=z.enact (z.shadowCast h)
theorem legal_shadowMT:Legal z.shadowMT:=by
 refine legal_fun fun W _ h=>z.legal_enact.map (plot_opack (legal_auto (Actor z.E) W) (legal_auto z.Ink W) ?_)
 refine plot_fun fun R r a ha=>?_
 have p:=(((legal_ieval.map (legal_auto Tile R)).app (legal_auto (Arr (Ear z.E) z.Ink) R)).app
  ((legal_ieval_const Printer.mask).map (h.reindex r))).app (legal_ifst.map ha)
 exact (((legal_ieval.map (legal_auto (Ear z.E) R)).app (legal_auto z.Ink R)).app p).app ((eyes62 z).map ha)
theorem box_shadowMT (h:IPred Bit):(z.shadowMT h).box visor:=
 z.box_enact_one _
set_option synthInstance.maxSize 2048 in
@[simp] theorem shadowCast_apply (h:IPred Bit) (a):
  z.shadowCast h a= z.penShadow h (ifst a) (seen a):=by
 apply opack_apply;exact pigment62 z (Printer.mask h)
theorem penShadow_eq {p}
  (bin:Binned p)
  (h:IPred Bit) (b:Tile) (ω):
  z.penShadow h b (hitEar p ω)= z.penShadow h b ω:=
 Printer.mask_eq bin h b ω
set_option synthInstance.maxSize 2048 in
def penSeed (b:Tile):(Arr (Ear z.E) z.Ink):=
 Printer.ignition b
set_option synthInstance.maxSize 2048 in
def seedCast:z.Cast:=
 opack fun a=> z.penSeed (ifst a) (seen a)
set_option synthInstance.maxSize 2048 in
def seed:=z.enact z.seedCast
theorem box_seed:z.seed.box (visor+ visor):=
 z.box_enact _
set_option synthInstance.maxSize 2048 in
@[simp] theorem seedCast_apply (a):
  z.seedCast a= z.penSeed (ifst a) (seen a):=by
 apply opack_apply;exact pigment62 z Printer.ignition
theorem penSeed_eq {p}
  (bin:Binned p) (s:Sends p (letterbook z.E) (letterbook z.E))
  (b:Tile) (ω):
  z.penSeed b (hitEar p ω)= z.penSeed b ω:=
 Printer.ignition_eq bin s b ω
variable {X:(Arr (Packet z.E) B)} {Y:(Arr (Packet z.E) C)}
theorem ray_congr (h:hSame X Y):z.ray X= z.ray Y:=by
 unfold ray; apply congrArg; apply arr_ext
 intro a; rw [rayCast_apply,rayCast_apply,penRay,penRay,strokesheet_same h]
theorem back_congr (h:hSame X Y):z.back X= z.back Y:=by
 unfold back; apply congrArg; apply arr_ext
 intro a; rw [backCast_apply,backCast_apply,penBack,penBack,strokesheet_same h]
set_option synthInstance.maxSize 2048 in
def Hum (f g:Ear z.E→ z.Ink):=
 pressS.Tiny (ravg fun ω=> (z.pigment (f ω)).d (z.pigment (g ω))^ 2).val
theorem near_enact (x y:z.Cast)
  (h: ∀ b ρ d,z.Hum (fun ω=> x (satActor b ρ d ω)) (fun ω=> y (satActor b ρ d ω))):
  (z.enact x).Near pressS (z.enact y):=by
 suffices pressS.Tiny ((z.enact x).d (z.enact y)^ 2).val by
  intro ht
  apply this
  rw [Scale.R.val_pow]
  simpa only [one_pow] using (Grow.pow ht 2)
 rw [d_enact]
 refine tiny_actor _ h (QS_strictMono.monotone (by decide:1010000≤1260000)) ?_
 exact legal_fun fun I _ t=>(Scale.legal_pow 2).map (((Arena.Pt.legal_d.map (legal_all z.Z).plot).app
  (z.legal_pigment.map ((legal_ieval_const x).map t))).app (z.legal_pigment.map ((legal_ieval_const y).map t)))
end Archive
end OAI.NumberTheory.RankCircuits
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Igneous
open NSA Growth ScaleSeq
open scoped Rack
variable {E:EC.Env}
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
open Classical in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
def partialCodon (E:EC.Env) (hide:IPred Bit):
  (Arr (Packet E) ((ProdObj (Marks E) (Bits E)))):=
 by
  refine (im (ad (ad (ad start rack) (job E)) hide) _).pick ?_
  rintro ⟨_,h⟩ p
  exact (p.1,fun j=>if h j then 0 else p.2.1 j)
set_option maxHeartbeats 2500000 in
theorem partialCodon_iff (hide:IPred Bit) (p q:Packet E):
  partialCodon E hide p= partialCodon E hide q↔
  marks p= marks q∧ ∀ j,j∉ hide→ bits p j= bits q j:=by
 refine (ask (ad (ad (ad (ad (ad start rack) (job E)) hide) p) q) _).use ?_
 rintro ⟨⟨⟨_,hide⟩,p⟩,q⟩
 classical
 simp only [Prod.mk.injEq]
 apply and_congr Iff.rfl
 rw [funext_iff]
 apply forall_congr'; intro j
 by_cases h:hide j<;> simp [h]
end Igneous
namespace Archive
open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt Leaf
open scoped Rack
variable (z:Archive) [z.Printer]
structure Songbook where
 catalog:IPred (HPerm (Packet z.E))
 size:info (ISub catalog)≤ Q 40000
 capture: ∀ p,Terse p→ p∈ catalog
 budget:Budget
 includes:terseBudget≤ budget
 scale:budget.q= QS 100000
 brief:Brief budget catalog
 ray {B C:Obj.{0}} {X:(Arr (Packet z.E) B)} {Y:(Arr (Packet z.E) C)} {p}
  (s:Sends p X Y) (bp:Brief budget p) (x:ThinArrow X) (y:ThinArrow Y):
  z.Hum (fun ω=> z.penRay Y (hitEar p ω)) (z.penRay X)
 back {B C:Obj.{0}} {X:(Arr (Packet z.E) B)} {Y:(Arr (Packet z.E) C)} {p}
  (s:Sends p X Y) (bp:Brief budget p) (x:ThinArrow X) (y:ThinArrow Y):
  z.Hum (fun ω=> z.penBack Y (hitEar p ω)) (z.penBack X)
 mt (b) {p:HPerm (Packet z.E)}
  (s: ∀ w,codon z.E (p w)= codon z.E w) (bp:Brief budget p):
  z.Hum (fun ω=> z.penMT b (hitEar p ω)) (z.penMT b)
 shadow (h b) {p:HPerm (Packet z.E)}
  (s: ∀ w,partialCodon z.E h (p w)= partialCodon z.E h w) (bp:Brief budget p):
  z.Hum (fun ω=> z.penShadow h b (hitEar p ω)) (z.penShadow h b)
class PrinterOK:Prop where
 book:Nonempty z.Songbook
 ray_nested {B C:Obj.{0}} {X:(Arr (Packet z.E) B)} {Y:(Arr (Packet z.E) C)}
  (h:hFactors X Y) (x:ThinArrow X) (y:ThinArrow Y):
  (AlmostEq pressS.v (((z.ray X).pair (z.ray Y)).val) (Igneous.W* hH X))
 ray_joint {B C:Obj.{0}} {X:(Arr (Packet z.E) B)} {Y:(Arr (Packet z.E) C)}
  (h:hIndep X Y) (x:ThinArrow X) (y:ThinArrow Y):
  (z.ray (Leaf.joint X Y)).Near pressS (z.ray X+ z.ray Y)
 ray_opposite {B C:Obj.{0}} {X:(Arr (Packet z.E) B)} {Y:(Arr (Packet z.E) C)}
  (h:hIndep X Y) (j:hSeparate X Y) (x:ThinArrow X) (y:ThinArrow Y):
  (z.ray X+ z.back Y).Near pressS 0
 ray_nil:z.ray (nilRead (Packet z.E))= 0
 ray_ray_nonneg {B C:Obj.{0}} (X:(Arr (Packet z.E) B)) (Y:(Arr (Packet z.E) C))
  (x:ThinArrow X) (y:ThinArrow Y):
  (AlmostLE pressS.v 0 (((z.ray X).pair (z.ray Y)).val))
 seed_eq:z.seed= z.mt+ z.ray (letterbook z.E)
 mt_ray_nonneg {B:Obj.{0}} (X:(Arr (Packet z.E) B)) (x:ThinArrow X):
  (AlmostLE pressS.v 0 ((z.mt.pair (z.ray X)).val))
 seed_back_nonneg {B:Obj.{0}} {X:(Arr (Packet z.E) B)}
  (h:hFactors (codon z.E) X) (f:hFactors (letterbook z.E) X) (x:ThinArrow X):
  (AlmostLE pressS.v 0 ((z.seed.pair (z.back X)).val))
 shadowMT_ray {B:Obj.{0}} {X:(Arr (Packet z.E) B)} {hide:IPred Bit}
  (h:hIndep (partialCodon z.E hide) X) (x:ThinArrow X):
  (AlmostEq pressS.v (((z.shadowMT hide).pair (z.ray X)).val) 0)
 seed_distance:(Much 2 ((z.seed.d z.mt).val) (Q 451))
 shadow_distance (hide:IPred Bit) (s:BitSlot)
  (h: ∀ j,j∈ hide→ bitSlot j= s):
  (AlmostEq pressS.v ((z.mt.d (z.shadowMT hide)).val^ 2) (temp (tau s)^2* (hcard (ISub hide)* primeLog z.E)))
export PrinterOK (ray_nested ray_joint ray_opposite ray_nil ray_ray_nonneg seed_eq mt_ray_nonneg
 seed_back_nonneg shadowMT_ray seed_distance shadow_distance)
variable [z.PrinterOK]
set_option synthInstance.maxSize 2048 in
def songbook:z.Songbook:=Classical.choice PrinterOK.book
theorem ray_sq {B:Obj.{0}} (X:(Arr (Packet z.E) B)) (x:ThinArrow X):
  (AlmostEq pressS.v ((z.ray X).norm.val^ 2) (Igneous.W* hH X)):=by
 have h:=z.ray_nested (hFactors.refl X) x x
 rw [pair_self] at h
 simpa only [Scale.R.val_pow] using h
end Archive
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA.Transfer
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → gg47
open OAI.NumberTheory.RankCircuits.HX renaming Hom → hh47
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → eq47
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square
namespace Render
variable {z:Plates false} {ρ:Scope z.toParams} {o:KitParts ρ.drop}
variable (F:Render z ρ o)
include F
variable [Pages z]
set_option maxHeartbeats 300000 in
theorem getSectionPage (crew:Crew o.out):SectionPage o.out where
 unit_nonneg:=by rw [F.one];exact zero_le_one
 dim_V_mass:=by
  intro x h1
  have e:z.d< z.r:=by
   by_contra! l
   exact z.gaps_d.2 (Scale.Mod.mono z.on_r.2 l)
  have hx:ρ.L.Mod x:=h1.2.mono (e.trans (z.on_h.2.trans ρ.bigger)).le
  exact ((F.V x).dim).eq (F.unit_mul (F.tune.fix_res hx))
   (@SectionPage.dim_V_mass false z _ x h1)
 dim_V_bound_mass:=by
  intro x
  exact ((F.V x).dim).le (F.unit_mul F.fix_B)
   (@SectionPage.dim_V_bound_mass false z _ x)
 ht_v:=crew.ht_v
 ht_den:=by have:=o.out.g_small;exact o.out.Q.ht_isWeight.bot
 vx_desc:=crew.vx_desc
 vy₂_desc:=crew.vy₂_desc
 slice_vy:=by
  intro p x y A h k
  change Mounts (o.out.vy₂ p x y A) (o.out.vy p x y A) (o.out.slice x p) (o.out.slice y p)
  have m:Mounts (z.vy₂ p x y A) (z.vy p x y A) (z.slice x p) (z.slice y p):=
   z.slice_vy h (F.pass k)
  exact Rules.mounts (F.film x p) (F.film y p) (F.vy₂ p x y A) (F.vy p x y A)
   (F.slice x p) (F.slice y p) m
 vx_radix:=by
  intro x y w m h1 h2 h3 h4 h5 h6
  exact ((F.vx x w 1).copair (F.vx y w (z.natMat m))).bij
   (@SectionPage.vx_radix false z _ x y w m h1 h2 h3 h4 h5 h6)
open NSA.ShelfModel NSA.Lift
omit F [Pages z] in
private theorem muLeg47:Legal Slot.mu:=by
 have w:Rep Stage.first (opack Slot.mu)
   (fun _ (s:Stamp)=>s.t* s.toBand.ell):=by
  refine opack_rep (fixed Stamp) (fixed ℝ) _ _ _ _ (rep_std _ Stamp) (rep_std _ ℝ) ?_
  intro i l I h
  exact pm (rep_map Stamp.t h) (rep_map Band.ell (rep_map Stamp.toBand h))
 apply IsInternal.legal
 refine ⟨opack Slot.mu,funext ?_⟩
 intro i
 obtain ⟨e,I,d⟩:=(rep_std Stage.first Stamp).exists_rep i
 exact (pm (rep_map Stamp.t d) (rep_map Band.ell (rep_map Stamp.toBand d))).unique
  (rep_ieval (rep_std _ Stamp) (rep_std _ ℝ) (w.reidx e) d)
set_option maxHeartbeats 1600000 in
theorem getColdPage:ColdPage o.out where
 ev_self:=by
  intro s h1
  exact ((F.ev s s.mu).eq (F.V s.mu).id)
   (@ColdPage.ev_self false z _ s h1)
 ev_pi_dim_mass:=by
  intro x I _ s hx ls hs apart
  have:z.G.Small I:=F.tune.obs.small I
  have e:z.d< z.r:=by
   by_contra! l
   exact z.gaps_d.2 (Scale.Mod.mono z.on_r.2 l)
  have v:z.d≤ ρ.L:=(e.trans (z.on_h.2.trans ρ.bigger)).le
  have lm:Legal (fun i=>(s i).mu):=legal_fun fun _ _ k=>muLeg47.map (ls.map k)
  have a:Legal (fun i=>z.X (s i)):=legal_fun fun _ _ k=>z.legal_X.map (ls.map k)
  have b:Legal (fun i=>o.out.X (s i)):=legal_fun fun _ _ k=>o.out.legal_X.map (ls.map k)
  have c:Legal (fun i=>z.ev (s i) x):=legal_fun fun _ _ k=>
   (z.legal_ev.map (ls.map k)).app (legal_auto x _)
  have d:Legal (fun i=>o.out.ev (s i) x):=legal_fun fun _ _ k=>
   (o.out.legal_ev.map (ls.map k)).app (legal_auto x _)
  exact (Portal.pi_rank (fun i=>F.ev (s i) x) a b c d).eq
   (F.unit_mul ((F.tune.fix_res (a:=x) (hx.2.mono v)).min
    (F.tune.fix_sum_res lm (fun i=>(hs i).mu.2.mono v))))
   (z.ev_pi_dim_mass hx ls hs apart)
 br_one:=by
  intro s h1
  exact ((F.br s 1).eq (F.V s.mu).id)
   (@ColdPage.br_one false z _ s h1)
 br_add:=by
  intro s A B h1 h2 h3
  exact ((F.br s (A+B)).eq ((F.br s A).add (F.br s B)))
   (@ColdPage.br_add false z _ s A B h1 h2 h3)
 br_mul:=by
  intro s A B h1 h2 h3
  exact ((F.br s (A*B)).eq ((F.br s A).comp (F.br s B)))
   (@ColdPage.br_mul false z _ s A B h1 h2 h3)
 br_full:=by
  intro s A h1 h2 h3
  exact (F.br s A).bij
   (@ColdPage.br_full false z _ s A h1 h2 h3)
 ev_vx:=by
  intro s x y A h1 h2
  exact (((F.ev s y).comp (F.vx x y A)).eq ((F.br s _).comp (F.ev s x)))
   (@ColdPage.ev_vx false z _ s x y A h1 (F.pass h2))
 res_ev:=by
  intro s t x h1 h2 h3
  exact (((F.res s t).comp (F.ev s x)).eq (F.ev t x))
   (@ColdPage.res_ev false z _ s t x h1 h2 h3)
 res_br:=by
  intro s t A h1 h2 h3
  exact (((F.res s t).comp (F.br s A)).eq ((F.br t A).comp (F.res s t)))
   (@ColdPage.res_br false z _ s t A h1 h2 h3)
 rad_on:=by
  intro s h1
  exact sends_on (F.V s.mu) (P:=z.rad s) (p:=o.out.rad s) (F.rad s)
   (o.out.legal_rad.app (legal_auto s)) (@ColdPage.rad_on false z _ s h1)
 rad_rank_mass:=by
  intro s l r h1 h2
  have e:z.d< z.r:=by
   by_contra! w
   exact z.gaps_d.2 (Scale.Mod.mono z.on_r.2 w)
  have m:ρ.L.Mod s.mu:=h1.mu.2.mono (e.trans (z.on_h.2.trans ρ.bigger)).le
  have v:ρ.L.Mod (s.muOn l r):=
   m.of_between (s.muOn_nonneg h2.2.1) ((le_abs_self _).trans (s.abs_muOn l r))
  exact ((F.rad s r).sub (F.rad s l)).range.dim.eq (F.unit_mul (F.tune.fix_res v))
   (@ColdPage.rad_rank_mass false z _ s l r h1 h2)
 res_rad:=by
  intro s t h1 h2 a
  exact (((F.res s t).comp (F.rad s a)).eq ((F.rad t a).comp (F.res s t)))
   (@ColdPage.res_rad false z _ s t h1 h2 a)
 rad_br:=by
  intro s A h1 h2 a
  exact (((F.rad s a).comp (F.br s A)).eq ((F.br s A).comp (F.rad s a)))
   (@ColdPage.rad_br false z _ s A h1 h2 a)
end Render
end OAI.NumberTheory.EllipticRank.Low
end
end
end
