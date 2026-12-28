import Conjectures.Goldbach.Bsd386Dispersion.Volume062
import Conjectures.Goldbach.Bsd386Dispersion.Volume068
import Conjectures.Goldbach.Bsd386Dispersion.Volume069
import Conjectures.Goldbach.Bsd386Dispersion.Volume070
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Topology.Order.Lattice
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Packet
open scoped RealInnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory
namespace Sector
def Stable (C:Frame → Sector):Prop:=
 ∀ v, ∀ᵐ q ∂stdGaussian Plane, ∀ᶠ w in 𝓝 v,q∈(C w).region ↔ q∈(C v).region
lemma Stable.const (c:Sector):Stable (fun _ => c):=
 fun _ => .of_forall fun _ => .of_forall fun _ => Iff.rfl
lemma Stable.cut {C} (h:Stable C) {d:Frame → Base}
  (hd:Continuous d) (ne : ∀ v,d v≠0):
  Stable (fun v => (C v).cut (d v)):=by
 intro v
 filter_upwards [h v,gaussian_ae_ne_zero (ne v)] with q hq u
 have t:Continuous (fun v => ⟪Base.plane (d v),q⟫):=by fun_prop
 rcases u.lt_or_gt with l|r
 · filter_upwards [hq,t.continuousAt.eventually (gt_mem_nhds l)] with w hw a
   simp only [mem_cut,hw,a.le,l.le]
 · filter_upwards [hq,t.continuousAt.eventually (lt_mem_nhds r)] with w hw a
   simp only [mem_cut,hw,a.not_ge,r.not_ge]
lemma Stable.share {C} (h:Stable C) (e) (fixed : ∀ v,(C v).axis=e):
  Continuous (fun v => (C v).share):=by
 classical
 simp_rw [share_eq]
 apply continuous_const.mul
 refine continuous_iff_continuousAt.mpr fun v => continuousAt_of_dominated
  (.of_forall fun w => (C w).integrable_weight.aestronglyMeasurable)
  ?_ (IsGaussian.integrable_dual _ (horizontal e)).norm ?_
 · exact .of_forall fun w => .of_forall fun q => by
    rw [weight,fixed]
    exact norm_indicator_le_norm_self ..
 · filter_upwards [h v] with q s
   refine tendsto_const_nhds.congr' ?_
   filter_upwards [s] with w sw
   simp only [weight,fixed,Set.indicator,sw]
lemma meet_slab (c:Sector) (e z:Axis) (l r:ℝ):
  c.meet (slab e z l r) =
   (c.cut (l•e.val-z.val)).cut (z.val-r•e.val):=by
 refine Sector.ext rfl ?_
 ext
 simp only [mem_dirs_meet,mem_dirs_slab,mem_dirs_cut]
 tauto
lemma Stable.slab {C} (h:Stable C) {e z:Frame → Axis}
  (he:Continuous e) (hz:Continuous z) {l r} (hl : |l| < 1) (hr : |r| < 1):
  Stable (fun v => (C v).meet (slab (e v) (z v) l r)):=by
 simp only [meet_slab]
 have ne (v) {a:ℝ} (ha : |a| < 1):a•(e v).val≠(z v).val:=by
  intro eq
  have:=congrArg norm eq
  rw [norm_smul,(e v).prop,(z v).prop,mul_one] at this
  exact ha.ne this
 exact (h.cut (by fun_prop) (fun v => sub_ne_zero.mpr (ne v hl))).cut
  (by fun_prop) (fun v => sub_ne_zero.mpr (ne v hr).symm)
lemma share_mono' {c d:Sector} {a:ℝ}
  (h : ∀ q∈c.region,q∈d.region∧a*horizontal c.axis q≤horizontal d.axis q):
  a*c.share≤d.share:=by
 rw [c.share_eq,d.share_eq,mul_left_comm, ← integral_const_mul]
 refine mul_le_mul_of_nonneg_left (integral_mono
  (c.integrable_weight.const_mul _) d.integrable_weight ?_) (by positivity)
 intro q
 dsimp only
 by_cases m:q∈c.region
 · simpa [weight,m,(h q m).1] using (h q m).2
 · rw [weight,Set.indicator_of_notMem m,mul_zero]
   exact d.weight_nonneg q
end Sector
namespace Dial
variable (τ:Dial) (x:ℝ) (c d:Sector)
def Hits:Prop:=
 ∀ q∈d.region,q∈c.region ∧
  horizontal c.axis q∈Set.Icc (τ.lo x*horizontal d.axis q)
   (τ.hi x*horizontal d.axis q)
def clip:=
 (c.meet d).meet (.slab d.axis c.axis (τ.lo x) (τ.hi x))
lemma mem_clip (q:Plane):
  q∈(τ.clip x c d).region ↔
   q∈c.region ∧
   (∀ v∈d.dirs,⟪Base.plane v,q⟫≤0) ∧
   horizontal c.axis q∈Set.Icc (τ.lo x*horizontal d.axis q)
    (τ.hi x*horizontal d.axis q):=by
 simp only [Sector.region,Set.mem_ofPred,show (τ.clip x c d).axis=c.axis from rfl]
 simp only [clip,Sector.mem_dirs_meet,Sector.mem_dirs_slab,or_imp,
  forall_and,forall_eq,map_sub,map_smul,inner_sub_left,real_inner_smul_left,
  Set.mem_Icc,horizontal_apply,sub_nonpos,and_assoc]
lemma clip_high:(τ.clip x c d).share≤d.share:=by
 refine Sector.share_mono (fun q h => ?_)
 obtain ⟨l,r,-,u⟩:=(τ.mem_clip x c d q).mp h
 have hd:=pos_of_mul_pos_right (l.1.trans_le u) (τ.hi_pos x).le
 exact ⟨⟨hd,r⟩,u.trans (mul_le_of_le_one_left hd.le (by linarith [τ.hi_high x]))⟩
lemma clip_low (hit:τ.Hits x c d):τ.lo x*d.share≤(τ.clip x c d).share:=
 Sector.share_mono' (fun q h => by
  obtain ⟨m,b⟩:=hit q h
  exact ⟨(τ.mem_clip x c d q).mpr ⟨m,h.2,b⟩,b.1⟩)
end Dial
lemma Port.turn {τ:Dial} (p:Port τ) (S:Surface) {a} (ha:0<a)
  (Y:Aspect) {x:ℝ} {c d:Sector}
  (close:(τ.lo x-τ.η)*d.share≤(τ.clip x c d).share):
  p.bill S a (τ.T/10) Y.target d ≤
   p.bill S a (τ.T/2) (τ.source Y x) c+300000*S.d*p.vol d:=by
 have t:=τ.pos
 have e:=τ.η_pos
 have pos:=τ.hi_pos x
 have w:=d.share_nonneg
 obtain ⟨mass,len⟩:=τ.comparable Y x
 let f:=τ.clip x c d
 have relay:p.Relay p (τ.source Y x) Y.target f d 1 (1/τ.hi x):=by
  refine ⟨τ.mild Y x,Y.mild,one_pos,by positivity,mass,len,
   le_add_of_nonneg_right (by positivity),?_,?_⟩
  · rw [one_mul,one_div,le_inv_mul_iff₀ pos]
    have eq:τ.hi x=τ.lo x+20*τ.η:=by rw [Dial.hi,Dial.lo]; ring
    have hi:21≤10000*τ.hi x:=by linarith [τ.hi_low x]
    unfold Port.vol f
    linear_combination (p.m:ℝ)*close+((p.m:ℝ)*d.share)*eq+((p.m:ℝ)*d.share*τ.η)*hi
  · unfold Port.vol f
    linear_combination (p.m:ℝ)*τ.clip_high x c d+(p.m:ℝ)*w
 have toll:=p.toll S ha (half_pos t).le (τ.mild Y x)
 have charge:τ.T/10*(1/τ.hi x)≤τ.T/2:=by
  rw [← mul_div_assoc,div_le_iff₀ pos]
  nlinarith only [τ.hi_low x,t]
 refine le_trans (relay.transfer S ha (by positivity) (by linarith) charge ?_) ?_
 · intro q h
   have dirs:d.dirs⊆f.dirs:=fun _ m => Sector.mem_dirs_meet.mpr
    (Or.inl (Sector.mem_dirs_meet.mpr (Or.inr m)))
   have mp:=mul_pos p.pos ha
   have ha':(p.band a (τ.source Y x)).a≤τ.lo x*(p.band a Y.target).a:=by
    simp only [Port.band,stretch_a mp,Dial.source,Aspect.target]
    exact le_of_eq (by ring)
   have hb':τ.hi x*(p.band a Y.target).b≤(p.band a (τ.source Y x)).b:=by
    simp only [Port.band,stretch_b mp,Dial.source,Aspect.target]
    exact le_of_eq (by ring)
   obtain ⟨u,g,ep,b⟩:=S.turn h dirs (τ.lo_pos x) (τ.lo_hi x)
    (Sector.mem_dirs_meet.mpr (Or.inr (Sector.mem_dirs_slab.mpr (Or.inl rfl))))
    (Sector.mem_dirs_meet.mpr (Or.inr (Sector.mem_dirs_slab.mpr (Or.inr rfl))))
    ha' hb'
   refine ⟨u,g,b.trans_eq (one_mul _).symm,?_⟩
   rw [one_mul,one_div]
   have sd:=S.pos
   have dv:=p.vol_nonneg d
   exact ((inv_mul_le_iff₀ pos).mpr ep).trans (le_add_of_nonneg_right (by positivity))
 · rw [one_mul]
   exact add_le_add ((toll.meet_le ..).trans (toll.meet_le ..)) le_rfl
structure Slit (τ:Dial) where
 e:Axis
 z:Axis
 orth:⟪e.val,z.val⟫=0
 l:ℝ
 r:ℝ
 low:l≤0
 high:0≤r
 lt:l<r
 narrow:r-l≤τ.η/1000
namespace Slit
variable {τ:Dial} (s:Slit τ)
def δ:=s.r-s.l
lemma pos:0<s.δ:=sub_pos.mpr s.lt
lemma small:s.δ≤τ.η/1000:=s.narrow
lemma abs_l : |s.l| < 1:=abs_lt.mpr (by constructor <;> linarith [s.low,s.high,s.narrow,τ.tiny])
lemma abs_r : |s.r| < 1:=abs_lt.mpr (by constructor <;> linarith [s.low,s.high,s.narrow,τ.tiny])
def atFrame (v:Frame):=Sector.slab (v.turn s.e) (v.turn s.z) s.l s.r
def share:=(Sector.slab s.e s.z s.l s.r).share
lemma share_at (v):(s.atFrame v).share=s.share:=by
 have orth:⟪(v.turn s.e).val,(v.turn s.z).val⟫=0:=(v.inner_map_map ..).trans s.orth
 rw [share,atFrame,Sector.share_slab orth,Sector.share_slab s.orth]
lemma share_ge : s.δ / 16 ≤ s.share :=
 Sector.share_slab_ge s.orth s.lt.le (abs_lt.mp s.abs_l).1.le (abs_lt.mp s.abs_r).2.le
lemma share_pos:0<s.share:=
 (div_pos s.pos (by norm_num)).trans_le s.share_ge
lemma around {v x c} (hit:τ.Hits x c (s.atFrame v)):
  ∀ᶠ w in 𝓝 v,(τ.lo x-τ.η)*(s.atFrame w).share ≤
   (τ.clip x c (s.atFrame w)).share:=by
 have lo : |τ.lo x| < 1:=by
  rw [abs_of_pos (τ.lo_pos x)]
  linarith [τ.lo_hi x,τ.hi_high x]
 have hi : |τ.hi x| < 1:=by
  rw [abs_of_pos (τ.hi_pos x)]
  linarith [τ.hi_high x]
 have h:Sector.Stable (fun w => τ.clip x c (s.atFrame w)):=
  ((Sector.Stable.const c).slab (Frame.continuous_turn s.e) (Frame.continuous_turn s.z)
   s.abs_l s.abs_r).slab (Frame.continuous_turn s.e) continuous_const lo hi
 have cont:=h.share c.axis fun _ => rfl
 have low:=τ.clip_low _ _ _ hit
 rw [s.share_at] at low
 have lt:=(mul_lt_mul_of_pos_right (sub_lt_self _ τ.η_pos) s.share_pos).trans_le low
 simp only [s.share_at]
 exact cont.continuousAt.eventually (le_mem_nhds lt)
end CurveBSD.BSD.H.Packet.Slit
end
section
namespace CurveBSD.BSD.H.Packet
open scoped RealInnerProductSpace
open Real Set
private lemma spin {a b:Base} (eq : ‖a‖ = ‖b‖):
  ∃ g:Frame,g a=b ∧ ∀ x,⟪x,a⟫=⟪x,b⟫ → g x=x:=by
 refine ⟨_,Submodule.reflection_sub eq,?_⟩
 intro x h
 apply Submodule.reflection_mem_subspace_eq_self
 rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,h,sub_self]
private lemma match_frame {a b:Base} {e n:Axis}
  (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (orth:⟪a,b⟫=0)
  (perp:⟪e.val,n.val⟫=0):
  ∃ v:Frame,v a=e.val∧v b=n.val:=by
 obtain ⟨g,ga,-⟩:=spin (ha.trans e.prop.symm)
 obtain ⟨k,kb,fix⟩:=spin ((g.norm_map b).trans (hb.trans n.prop.symm))
 refine ⟨g.trans k,?_,?_⟩
 · rw [LinearIsometryEquiv.trans_apply,ga]
   refine fix _ ?_
   rw [perp, ← ga,g.inner_map_map,orth]
 · rw [LinearIsometryEquiv.trans_apply]
   exact kb
def cosine (t):=(SlopeLaw.root t)⁻¹
lemma cosine_pos (t):0<cosine t:=inv_pos.mpr (SlopeLaw.root_pos t)
lemma cosine_eq (t):cosine t^2*(1+t^2)=1:=by
 rw [cosine, ← SlopeLaw.root_sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (SlopeLaw.root_pos t).ne')]
lemma root_one (t):1≤SlopeLaw.root t:=by
 nlinarith [SlopeLaw.root_pos t,SlopeLaw.root_sq t]
lemma cosine_unit (t):cosine t≤1:=inv_le_one_of_one_le₀ (root_one t)
lemma cosine_near {t u η} (ht:1≤t) (htu:t≤u) (hu:u≤2)
  (near:u≤t+η):
  cosine u∈Icc (cosine t-2*η) (cosine t):=by
 have rt:=root_one t
 have ru:=root_one u
 have le:SlopeLaw.root t≤SlopeLaw.root u:=by
  nlinarith [SlopeLaw.root_sq t,SlopeLaw.root_sq u]
 have gap:SlopeLaw.root u-SlopeLaw.root t≤2*η:=by
  have sq:=mul_le_mul (show u-t≤η by linarith)
   (show u+t≤4 by linarith) (by linarith) (by linarith)
  nlinarith only [sq,SlopeLaw.root_sq t,SlopeLaw.root_sq u,
   mul_le_mul_of_nonneg_left (add_le_add ru rt) (sub_nonneg.mpr le)]
 unfold cosine
 refine ⟨?_,inv_anti₀ (SlopeLaw.root_pos t) le⟩
 rw [sub_le_comm,inv_sub_inv (SlopeLaw.root_pos t).ne' (SlopeLaw.root_pos u).ne']
 exact (div_le_self (sub_nonneg.mpr le) (one_le_mul_of_one_le_of_one_le rt ru)).trans gap
lemma broad (τ:Dial) (x₀:ℝ):
  ∃ t:ℝ,1≤t∧t+τ.η≤2∧cosine t=ratio x₀:=by
 have ct:Continuous cosine:=by
  unfold cosine
  apply Continuous.inv₀ _ (fun t => (SlopeLaw.root_pos t).ne')
  unfold SlopeLaw.root
  fun_prop
 have low:cosine 1.9≤0.5:=by nlinarith [cosine_eq 1.9]
 have high:0.501≤cosine 1:=by nlinarith [cosine_eq 1,cosine_pos 1]
 obtain ⟨t,⟨l,r⟩,eq⟩:=intermediate_value_Icc' (by norm_num:(1:ℝ)≤1.9)
  ct.continuousOn ⟨low.trans (ratio_low x₀),(ratio_high x₀).trans high⟩
 exact ⟨t,l,by linarith [τ.tiny],eq⟩
namespace Slit
variable {τ:Dial} (s:Slit τ)
private lemma geometry {t x} (ht:t∈Icc (1:ℝ) 2)
  (gap : |cosine t-ratio x| ≤ 4*τ.η)
  {E Z H N:ℝ} (pos:0<E) (m:Z/E∈Icc s.l s.r)
  (left:H=cosine t*(E-t*Z))
  (right:N=cosine t*(t*E+Z)):
  (0<H∧N/H∈Icc (t-50*s.δ) (t+50*s.δ)) ∧
   H∈Icc (τ.lo x*E) (τ.hi x*E):=by
 have small : |Z| ≤ s.δ*E:=
  (div_le_iff₀ pos).mp (by
   rw [← abs_of_pos pos, ← abs_div,abs_le,δ]
   constructor <;> linarith [m.1,m.2,s.low,s.high])
 have a:=s.pos
 have t0:=one_pos.trans_le ht.1
 have cq:=cosine_pos t
 have prod:=mul_le_mul (cosine_unit t) ht.2 t0.le zero_le_one
 have d : |H-cosine t*E| ≤ (1*2)*(τ.η*E):=by
  rw [left,mul_sub,sub_right_comm,sub_self,zero_sub,abs_neg, ← mul_assoc,abs_mul,abs_of_pos (mul_pos cq t0)]
  exact mul_le_mul prod (small.trans (mul_le_mul_of_nonneg_right
   (by linarith [s.small]) pos.le)) (abs_nonneg _) (by norm_num)
 rw [abs_le] at gap d
 have ratio:H∈Icc (τ.lo x*E) (τ.hi x*E):=by
  unfold Dial.lo Dial.hi
  have e:=τ.η_pos.le
  constructor
  · linear_combination E*gap.1+d.1+(4*E)*e
  · linear_combination E*gap.2+d.2+(4*E)*e
 have high:0.1*E≤H:=(mul_le_mul_of_nonneg_right
  (by linarith [τ.lo_low x]) pos.le).trans ratio.1
 have hp:0<H:=by linarith only [high,pos]
 have slope : |N-t*H| ≤ 50*s.δ*H:=calc
  _ = |cosine t*(1+t^2)*Z| := by rw [left,right]; congr 1; ring
  _≤(1*5)*(s.δ*E):=by
   rw [abs_mul,abs_of_pos (by positivity:0<cosine t*(1+t^2))]
   exact mul_le_mul (mul_le_mul (cosine_unit t) (by nlinarith only [ht.2,t0])
    (by positivity) zero_le_one) small (abs_nonneg _) (by norm_num)
  _≤_:=by linear_combination (50*s.δ)*high
 refine ⟨⟨hp,?_⟩,ratio⟩
 rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
 constructor <;> linarith only [abs_le.mp slope]
lemma aim {n:Axis} (perp:⟪s.e.val,n.val⟫=0)
  {A B t} (ht:t∈Icc (1:ℝ) 2)
  (low:A≤t-50*s.δ) (high:t+50*s.δ≤B):
  ∃ v:Frame, ∀ u:Frame, ∀ x, |cosine t-ratio x| ≤ 4*τ.η →
   τ.Hits x (.slab (u.turn s.e) (u.turn n) A B) (s.atFrame (u*v)):=by
 let a:=cosine t•(s.e.val-t•s.z.val)
 let b:=cosine t•(t•s.e.val+s.z.val)
 have ortho:=s.orth
 have rev:=(real_inner_comm ..).trans ortho
 have aa : ‖a‖ = 1 ∧ ‖b‖ = 1∧⟪a,b⟫=0:=by
  have iff (x:Base) : ‖x‖ = 1 ↔ ⟪x,x⟫=1:=by
   rw [real_inner_self_eq_norm_sq]
   constructor
   · intro h; rw [h,one_pow]
   · intro h; nlinarith only [h,norm_nonneg x]
  rw [iff,iff b]
  simp only [a,b,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
   real_inner_smul_left,real_inner_smul_right,ortho,rev,(iff _).mp s.e.prop,
   (iff _).mp s.z.prop]
  refine ⟨?_,?_,?_⟩
  · linear_combination cosine_eq t
  · linear_combination cosine_eq t
  · ring
 obtain ⟨v,va,vb⟩:=match_frame aa.1 aa.2.1 aa.2.2 perp
 refine ⟨v,?_⟩
 intro u x gap q hq
 rw [atFrame,Sector.mem_slab] at hq
 obtain ⟨⟨pos,m⟩,r⟩:=s.geometry ht gap hq.1 hq.2
  (H:=horizontal (u.turn s.e) q) (N:=horizontal (u.turn n) q)
  (by
   rw [horizontal_fst,Frame.turn_val, ← va]
   simp only [a,map_sub,map_smul,real_inner_smul_left,inner_sub_left,horizontal_fst]
   rfl)
  (by
   rw [horizontal_fst,Frame.turn_val, ← vb]
   simp only [b,map_add,map_smul,real_inner_smul_left,inner_add_left,horizontal_fst]
   rfl)
 exact ⟨Sector.mem_slab.mpr ⟨pos,Icc_subset_Icc low high m⟩,r⟩
def k := ⌊τ.η/(100*s.δ)⌋₊
lemma k_high:(s.k:ℝ)*(100*s.δ)≤τ.η:=by
 have:=s.pos
 have:=τ.η_pos
 exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
lemma k_low : τ.η ≤ s.k * (3200 * s.share) := by
 have a:=s.pos
 have hi:τ.η≤((s.k:ℝ)+1)*(100*s.δ):=
  ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)).le
 have b : τ.η ≤ s.k * (200*s.δ) := by linarith [s.small]
 linear_combination b+(3200*(s.k:ℝ))*s.share_ge
lemma k_pos:(0:ℝ)<s.k:=
 pos_of_mul_pos_left (τ.η_pos.trans_le s.k_low) (by have:=s.share_pos; positivity)
lemma grid {x₀ x₁:ℝ} (hx₀:0≤x₀) (hx:x₀≤x₁)
  (hx₁:x₁≤1) (near:x₁≤x₀+τ.η):
  ∃ f:ℕ → ℝ,Monotone f∧1≤f 0∧f s.k=f 0+τ.η ∧
   ∀ n:Axis,⟪s.e.val,n.val⟫=0 →
   ∀ i:Fin s.k, ∃ v:Frame, ∀ u:Frame, ∀ x∈Icc x₀ x₁,
    τ.Hits x (.slab (u.turn s.e) (u.turn n) (f i) (f (i.val+1))) (s.atFrame (u*v)):=by
 obtain ⟨t,lo,hi,eq⟩:=broad τ x₀
 let w:=τ.η/s.k
 let f (i:ℕ):=t+i*w
 have wp:0<w:=div_pos τ.η_pos s.k_pos
 have wide:100*s.δ≤w:=(le_div_iff₀' s.k_pos).mpr s.k_high
 have zero:f 0=t:=by simp [f]
 have last:f s.k=t+τ.η:=congrArg (t+·) (mul_div_cancel₀ _ s.k_pos.ne')
 have mono:Monotone f:=fun _ _ h => add_le_add le_rfl
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) wp.le)
 refine ⟨f,mono,zero.symm ▸ lo,last.trans (by rw [zero]),?_⟩
 intro n perp i
 let c:=f i+w/2
 have succ:f (i.val+1)=f i+w:=by simp [f]; ring
 have tc:t≤c:=(zero.ge.trans (mono (Nat.zero_le i.val))).trans
  (le_add_of_nonneg_right (by positivity))
 have ct:c≤t+τ.η:=by
  apply le_trans _ ((mono i.isLt).trans_eq last)
  rw [succ]
  unfold c
  linarith only [wp]
 obtain ⟨v,hv⟩:=s.aim perp ⟨lo.trans tc,ct.trans hi⟩
  (A:=f i) (B:=f (i.val+1))
  (by unfold c; linarith only [wide])
  (by rw [succ]; unfold c; linarith only [wide])
 refine ⟨v,fun u x m => hv u x ?_⟩
 have d:=cosine_near lo tc (ct.trans hi) ct
 rw [eq,ratio_eq ⟨hx₀,hx.trans hx₁⟩] at d
 rw [ratio_eq ⟨hx₀.trans m.1,m.2.trans hx₁⟩,abs_le]
 constructor <;> linarith only [m.1,m.2,d.1,d.2,near]
end CurveBSD.BSD.H.Packet.Slit
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter
namespace BSD.H.Mat
open P2 P2.H
universe u
open Category BSD.SharedCat
variable {σ:Speed} {F:Level} {a b:ℕ → F} {r:Rate} {M N:Family F r}
 {A:Arith.{u}}
lemma Tag.one:Tag σ (1:ℕ → F):=by
 rw [Tag,map_one]; exact .one
lemma Tag.mul (h:Tag σ a) (k:Tag σ b):Tag σ (a*b):=by
 rw [Tag,map_mul]; exact Eligible.mul h k
lemma times_comm (M:Family F r) (a:ℕ → F):
  M*times r a=times r a*M:=by
 funext n; change M n*Matrix.scalar _ (a n)=Matrix.scalar _ (a n)*M n
 ext i j
 simp [Matrix.scalar,mul_comm]
structure Den (σ:Speed) (a:ℕ → F):Prop where
 tag:Tag σ a
 nat : ∀ n, ∃ m : ℕ, 0 < m ∧ a n = m
lemma Den.one:Den σ (1:ℕ → F):=
 ⟨Tag.one,fun _ => ⟨1,by simp⟩⟩
lemma Den.mul (h:Den σ a) (k:Den σ b):Den σ (a*b):=
 ⟨h.tag.mul k.tag,fun n =>
  let ⟨m,mp,me⟩:=h.nat n
  let ⟨l,lp,le⟩:=k.nat n
  ⟨_,Nat.mul_pos mp lp,by simp [me,le]⟩⟩
lemma over_prime (F:Level) (p:Nat.Primes) : ∃ v:FPlace F,v.p=p:=
 let ⟨v,h⟩:=FPlace.below_surjective ℚ F (ratPlace p)
 ⟨v,v.below_rat.symm.trans h⟩
lemma prime_norm (v:FPlace F) (p:Nat.Primes) (h:v.p=p):
  ‖(p.val:v.Completion)‖ = (p.val:ℝ)⁻¹:=by
 subst p
 rw [← map_natCast (algebraMap ℚ_[v.p] v.Completion),norm_algebraMap',Padic.norm_p]
lemma tag_nat_iff (d:ℕ → ℕ):
  Tag σ (F:=F) (fun n => d n) ↔
  ∃ t, ∀ᶠ n in σ.u.toFilter,d n≤radial n t:=by
 simp [Tag,times_label_iff]
 intro _ _; exact Eventually.of_forall fun n => isIntegral_natCast (R:=ℤ) _
lemma Tag.nat_of_le {d e:ℕ → ℕ} (hd:Tag σ (F:=F) (fun n => d n)) (le : ∀ n,e n≤d n):
  Tag σ (F:=F) (fun n => e n):=by
 rw [tag_nat_iff] at *
 obtain ⟨t,h⟩:=hd
 exact ⟨t,h.mono fun n hn => (Nat.cast_le.mpr (le n)).trans hn⟩
namespace Input
variable (i:Input A F)
lemma zero {r:Rate}:i.act (0:Family F r)=0:=by
 simpa using (i.add (M:=(0:Family F r)) .zero .zero).symm
lemma sub (h:Eligible i.speed M) (k:Eligible i.speed N):
  i.act (M-N)=i.act M-i.act N:=by
 rw [eq_sub_iff_add_eq,sub_eq_add_neg, ← i.add (h.add k.neg) k]
 simp
private lemma ne_one {v:FPlace F} {t:ℝ} (ht:0<t)
  (ha:Tag i.speed a) (h:Deep i.speed a v t):
  i.act (times 1 a)≠𝟙 _:=by
 intro eq
 have top:=i.lands ha 1 (v:=v) (t:=t) (fun s hs =>
  h.mono fun n hn => hn.trans (radial_mono _ (neg_le_neg hs.le)))
  (𝟙 _) (𝟙 _) (by rw [eq,comp_id])
 rw [Subobject.image_eq_top_iff.mpr inferInstance,top_le_iff] at top
 have deg:=Depth.subdeg_down (i.place v t) (i.obj 1)
 rw [top,subdeg_top,i.rank,one_mul,Shift.cost_apply _ ht.le] at deg
 linarith [mul_pos (i.place v).weight_pos ht]
private lemma iso_prime (p:Nat.Primes) (d:ℕ → ℕ) (cp : ∀ n,(d n).Coprime p.val)
  (hd:Tag i.speed (F:=F) (fun n => d n)) (r:Rate):
  IsIso (i.act (times r (fun n => d n))):=by
 let a (n):F:=d n
 have p1:1<(p.val:ℝ):=by exact_mod_cast p.prop.one_lt
 obtain ⟨v,hp⟩:=over_prime F p
 choose x hx he using fun n => Nat.exists_mul_mod_eq_one_of_coprime
  ((cp n).pow_right (n+1)) (one_lt_pow₀ p.prop.one_lt (by omega))
 have xb:Tag i.speed (F:=F) (fun n => x n):=by
  rw [tag_nat_iff]
  refine ⟨Real.log p.val,Eventually.of_forall fun n => ?_⟩
  rw [radial,Real.exp_nat_mul,Real.exp_log (by linarith)]
  exact_mod_cast (hx n).le
 let b (n):F:=x n
 have htag:Tag i.speed (1-a*b):=by
  rw [Tag,map_sub,map_one,sub_eq_add_neg]
  exact Eligible.one.add (hd.mul xb).neg
 have h:Deep i.speed (1-a*b) v (Real.log p.val):=by
  apply Eventually.of_forall
  intro n
  let q:=d n*x n/p.val^(n+1)
  have hq:1+p.val^(n+1)*q=d n*x n:=by
   simpa only [he n] using Nat.mod_add_div (d n*x n) (p.val^(n+1))
  have hr:(1-a*b) n = -(p.val^(n+1)*(q:F)):=by
   change 1-(d n:F)*x n=_
   rw [← (show (1:F)+p.val^(n+1)*q=d n*(x n:F) by exact_mod_cast hq)]; ring
  rw [hr,map_neg,map_mul,map_pow,map_natCast,map_natCast,norm_neg,norm_mul,norm_pow,
   prime_norm v p hp,radial,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by linarith)]
  exact mul_le_of_le_one_right (by positivity)
   (IsUltrametricDist.norm_natCast_le_one _ _)
 have ne:i.act (times 1 a)≠0:=by
  intro f
  apply i.ne_one (Real.log_pos p1) htag h
  rw [map_sub,map_mul,map_one,i.sub .one (Eligible.mul hd xb),i.mul hd xb,
   f,comp_zero,sub_zero,i.one]
 rw [i.compatible _ hd]
 refine @isIso_byScalar _ _ (isIso_scalar fun e => ne ?_) _
 rw [← cancel_mono (A.η.map i.unit.hom), ← cancel_epi (A.η.map i.unit.inv)]
 exact e.trans (by simp)
lemma iso_den (r:Rate) (h:Den i.speed a):
  IsIso (i.act (times r a)):=by
 choose d hd he using h.nat
 have eq:=funext he
 subst a
 choose k x odd e using fun n => Nat.exists_eq_pow_mul_and_not_dvd
  (hd n).ne' 2 (by decide)
 let y (n):=2^k n
 have hy:=h.tag.nat_of_le (e:=y) fun n =>
  Nat.le_of_dvd (hd n) (Dvd.intro _ (e n).symm)
 have hx:=h.tag.nat_of_le (e:=x) fun n =>
  Nat.le_of_dvd (hd n) (Dvd.intro _ ((mul_comm ..).trans (e n).symm))
 rw [show (fun n => (d n:F))=(fun n => (y n:F))*(fun n => (x n:F)) from
   funext fun n => by rw [e,Nat.cast_mul]; rfl,
  map_mul,i.mul (hy.times r) (hx.times r)]
 have:=i.iso_prime ⟨3,by decide⟩ y
  (fun n => (show Nat.Coprime 2 3 by decide).pow_left _) hy r
 have:=i.iso_prime ⟨2,Nat.prime_two⟩ x
  (fun n => (Nat.prime_two.coprime_iff_not_dvd.mpr (odd n)).symm) hx r
 infer_instance
lemma act_times_comm (h:Tag i.speed a) (f:GenHom (i.obj r) (i.obj r)):
  i.act (times r a) ≫ f=f ≫ i.act (times r a):=by
 rw [i.compatible _ h,byScalar_comm]
lemma act_times_comm_assoc (h:Tag i.speed a) (f:GenHom (i.obj r) (i.obj r))
  {BXZ} (BXw:_ ⟶ BXZ):
  i.act (times r a) ≫ f ≫ BXw=f ≫ i.act (times r a) ≫ BXw:=by
 apply BX.Follow.two
 apply act_times_comm <;> assumption
end Input
def Paid (σ:Speed) (M:Family F r):Prop:=
 ∃ a,Den σ a∧Eligible σ (times r a*M)
lemma Paid.congr (h:Paid σ M) (eq : ∀ᶠ n in σ.u.toFilter,M n=N n):
  Paid σ N:=by
 obtain ⟨a,d,k⟩:=h
 refine ⟨a,d,k.congr ?_⟩
 filter_upwards [eq] with n e
 rw [Pi.mul_apply,Pi.mul_apply,e]
lemma times_mul_mul (a b:ℕ → F) (M N:Family F r):
  times r (a*b)*(M*N)=(times r a*M)*(times r b*N):=by
 rw [map_mul,mul_assoc,mul_assoc,← mul_assoc M,
  times_comm,mul_assoc]
lemma Paid.mul (h:Paid σ M) (k:Paid σ N):
  Paid σ (M*N):=by
 obtain ⟨a,d,x⟩:=h
 obtain ⟨b,e,y⟩:=k
 exact ⟨a*b,d.mul e,by rw [times_mul_mul]; exact x.mul y⟩
lemma Paid.common (h:Paid σ M) (k:Paid σ N):
  ∃ a,Den σ a∧Eligible σ (times r a*M)∧Eligible σ (times r a*N):=by
 obtain ⟨a,d,x⟩:=h
 obtain ⟨b,e,y⟩:=k
 refine ⟨a*b,d.mul e,?_,?_⟩
 · rw [mul_comm a b,map_mul,mul_assoc]; exact (e.tag.times r).mul x
 · rw [map_mul,mul_assoc]; exact (d.tag.times r).mul y
namespace Input
variable (i:Input A F)
lemma exists_rent (M:Family F r):
  ∃ f:GenHom (i.obj r) (i.obj r),
   ∀ a,Den i.speed a → Eligible i.speed (times r a*M) →
    f ≫ i.act (times r a)=i.act (times r a*M):=by
 by_cases h:Paid i.speed M
 · obtain ⟨b,d,y⟩:=h
   have:=i.iso_den r d
   refine ⟨i.act (times r b*M) ≫ inv (i.act (times r b)), ?_⟩
   intro a e x
   rw [← cancel_mono (i.act (times r b)),assoc,i.act_times_comm e.tag,assoc,
    IsIso.inv_hom_id_assoc,← i.mul (e.tag.times r) y,← i.mul (d.tag.times r) x,
    ← mul_assoc,← mul_assoc,← map_mul,← map_mul,mul_comm a b]
 · exact ⟨0,fun a d x => (h ⟨a,d,x⟩).elim⟩
def rent (M:Family F r):GenHom (i.obj r) (i.obj r):=
 (i.exists_rent M).choose
lemma rent_times_act (h:Den i.speed a) (k:Eligible i.speed (times r a*M)):
  i.rent M ≫ i.act (times r a)=i.act (times r a*M):=
 (i.exists_rent M).choose_spec a h k
lemma rent_times_act_assoc (h:Den i.speed a) (k:Eligible i.speed (times r a*M))
  {BXZ} (BXw:_ ⟶ BXZ):
  i.rent M ≫ i.act (times r a) ≫ BXw=i.act (times r a*M) ≫ BXw:=by
 apply BX.Follow.one
 apply rent_times_act <;> assumption
lemma rent_act (h:Eligible i.speed M):i.rent M=i.act M:=by
 simpa [i.one] using i.rent_times_act (M:=M) Den.one (by simpa)
lemma rent_one:i.rent (1:Family F r)=𝟙 _:=(i.rent_act .one).trans i.one
lemma rent_zero:i.rent (0:Family F r)=0:=(i.rent_act .zero).trans i.zero
lemma rent_congr (h:Paid i.speed M) (eq : ∀ᶠ n in i.speed.u.toFilter,M n=N n):
  i.rent M=i.rent N:=by
 obtain ⟨a,d,x,y⟩:=h.common (h.congr eq)
 have:=i.iso_den r d
 rw [← cancel_mono (i.act (times r a)),i.rent_times_act d x,i.rent_times_act d y]
 apply i.congr x
 filter_upwards [eq] with n e
 rw [Pi.mul_apply,Pi.mul_apply,e]
lemma rent_add (h:Paid i.speed M) (k:Paid i.speed N):
  i.rent (M+N)=i.rent M+i.rent N:=by
 obtain ⟨a,d,x,y⟩:=h.common k
 have:=i.iso_den r d
 rw [← cancel_mono (i.act (times r a)),i.rent_times_act d,Preadditive.add_comp,
  i.rent_times_act d x,i.rent_times_act d y,mul_add,i.add x y]
 rw [mul_add]; exact x.add y
lemma rent_mul (h:Paid i.speed M) (k:Paid i.speed N):
  i.rent (M*N)=i.rent N ≫ i.rent M:=by
 obtain ⟨a,d,x⟩:=h
 obtain ⟨b,e,y⟩:=k
 have:=i.iso_den r (d.mul e)
 rw [← cancel_mono (i.act (times r (a*b))),i.rent_times_act (d.mul e),
  times_mul_mul,i.mul x y,map_mul,i.mul (d.tag.times r) (e.tag.times r),assoc,
  ← i.act_times_comm_assoc e.tag,i.rent_times_act d x,i.rent_times_act_assoc e y]
 rw [times_mul_mul]; exact x.mul y
def cash (a:ℕ → F):Scalar A:=
 A.η.map i.unit.inv ≫ i.rent (times 1 a) ≫ A.η.map i.unit.hom
lemma rent_times (h:Paid i.speed (times 1 a)) (r:Rate):
  i.rent (times r a)=byScalar (i.cash a) (i.obj r):=by
 obtain ⟨b,d,x⟩:=h
 have y:Tag i.speed (b*a):=by rw [Tag,map_mul]; exact x
 have:=i.iso_den r d
 rw [← cancel_mono (i.act (times r b)),i.rent_times_act d,← map_mul,i.compatible r y,
  i.compatible r d.tag,byScalar_comp,cash,
  assoc,assoc, ← Functor.map_comp_assoc,Iso.hom_inv_id,A.η.map_id,id_comp,
  i.rent_times_act_assoc d x,map_mul]
 rw [← map_mul]
 exact y.times r
lemma rent_times_carries (h:Paid i.speed (times 1 a)) (r:Rate)
  {d e:Depth A} (k:Carries d e (i.rent (times 1 a))):
  Carries d e (i.rent (times r a)):=by
 rw [i.rent_times h]
 exact carries_byScalar ((Carries.map _).comp (k.comp (Carries.map _))) _
end Input
end BSD.H.Mat
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Category MonoidalCategory BraidedCategory
namespace BSD.H.Bundles.Cyl
open SharedCat Subobject
section
variable {G:Type*} [Category* G] [Abelian G] [MonoidalCategory G]
 [TensorRightExact G]
 {U X X' V Y Y':G} {i:U ⟶ X} {p:X ⟶ X'}
 {j:V ⟶ Y} {q:Y ⟶ Y'}
omit [MonoidalCategory G] [TensorRightExact G] in
private lemma rex (h:IsSES i p)
  (F:G ⥤ G) [F.Additive] [PreservesFiniteColimits F]:
  imageSubobject (F.map i)=kernelSubobject (F.map p):=
 (h.sc.map F).exact_iff_image_eq_kernel.mp
  ((F.preservesFiniteColimits_iff_forall_exact_map_and_epi).mp inferInstance
   _ h.shortExact).1
lemma ker_tensor (h:IsSES i p) (k:IsSES j q):
  kernelSubobject (p ⊗ₘ q) =
   imageSubobject (i ▷ Y)⊔imageSubobject (X ◁ j):=by
 have:=h.epi
 have e:(imageSubobject (X ◁ j)).push (p ▷ Y)=kernelSubobject (X' ◁ q):=by
  rw [← image_comp,whisker_exchange,image_comp,image_eq_top_iff.mpr inferInstance,push_top]
  exact rex k (tensorLeft X')
 have d:imageSubobject (i ▷ Y)=kernelSubobject (p ▷ Y):=rex h (tensorRight Y)
 rw [tensorHom_def,kernel_comp, ← e,pull_push,d]
lemma num_exact [BraidedCategory G] [Length G]
  (h : ∀ (x y:G),len (x ⊗ y)=len x*len y):TensorExact G where
 flat y:=by
  have:PreservesFiniteLimits (tensorRight y):=by
   rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
   intro s hs
   let t:=s.map (tensorRight y)
   obtain ⟨e,hg⟩:=((tensorRight y).preservesFiniteColimits_iff_forall_exact_map_and_epi).mp
    inferInstance _ hs
   refine ⟨e,(rk_eq_len_source_iff t.f).mp ?_⟩
   have w:len t.X₂=len t.X₁+len t.X₃:=by
    change len (s.X₂ ⊗ y)=len (s.X₁ ⊗ y)+len (s.X₃ ⊗ y)
    rw [h,h,h,len_shortExact hs,add_mul]
   change Epi t.g at hg
   rw [← exact_iff_rk_add_rk.mp (show t.Exact from e),
    rk_of_epi t.g] at w
   exact add_right_cancel w
  exact ⟨preservesFiniteLimits_of_natIso (tensorLeftIsoTensorRight y).symm,this⟩
end
namespace Hull
open Retains Retains.Piece
@[local simp] theorem rewrite2523L88p1:BsdAux.TypeOf (@whole_obj) := @whole_obj
@[local simp] theorem rewrite2523L88p2:BsdAux.TypeOf (@Piece.tensor_obj) := @Piece.tensor_obj
@[local simp] theorem rewrite2523L88p3:BsdAux.TypeOf (@unit_obj) := @unit_obj
universe u
variable {R A:Type u}
variable [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
variable [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
variable [SmallCategory A] [Abelian A] [Length A]
variable {F:R ⥤ A} [F.Additive]
variable {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
variable {h:c.Retains K}
variable (H:Hull (Piece.val h))
variable {S T:Piece h}
def incl (S:Piece h):H.π.obj (H.j.obj S) ⟶ F.obj S.obj:=
 H.val.hom.app S ≫ S.cut.arrow
instance (S:Piece h):Mono (H.incl S):=by unfold incl; infer_instance
lemma image_incl (S:Piece h):imageSubobject (H.incl S)=S.cut:=by
 rw [incl,image_comp,image_eq_top_iff.mpr inferInstance,push_arrow_top]
lemma rep_incl {f:S ⟶ T} {r} (p:Rep f r):
  H.π.map (H.j.map f) ≫ H.incl T=H.incl S ≫ F.map r:=by
 unfold incl
 rw [← Functor.comp_map,H.val.hom.naturality_assoc,p.w,assoc]
lemma rep_incl_assoc {f:S ⟶ T} {r} (p:Rep f r)
  {BXZ} (BXw:_ ⟶ BXZ):
  H.π.map (H.j.map f) ≫ H.incl T ≫ BXw=H.incl S ≫ F.map r ≫ BXw:=by
 apply BX.Follow.two
 apply rep_incl <;> assumption
def read (a:Subobject (H.j.obj S)):Subobject (F.obj S.obj):=
 (a.fmap H.π).push (H.incl S)
lemma read_sup (a b:Subobject (H.j.obj S)):
  H.read (a⊔b)=H.read a⊔H.read b:=by
 simp only [read,fmap_sup,push_sup]
lemma read_inf (a b:Subobject (H.j.obj S)):
  H.read (a⊓b)=H.read a⊓H.read b:=by
 simp only [read,fmap_inf,push_inf]
lemma read_le (a:Subobject (H.j.obj S)):H.read a≤S.cut:=
 (push_le_image ..).trans (H.image_incl S).le
lemma read_size (a:Subobject (H.j.obj S)):size (H.read a)=size a:=by
 rw [read,size_push_of_mono,H.len_π.size_fmap]
lemma isometry:Isometry (H.read (S:=S)):=Isometry.of_dist_eq fun a b => by
 rw [LengthLattice.dist_eq, ← read_sup, ← read_inf,read_size,read_size,
  LengthLattice.dist_eq]
lemma read_image {f:S ⟶ T} {r} (p:Rep f r):
  H.read (imageSubobject (H.j.map f))=S.cut.push (F.map r):=by
 rw [read,fmap_image, ← image_comp,H.rep_incl p,image_comp,image_incl]
lemma read_piece {a:Subobject (F.obj S.obj)} (ha:a∈K S.obj) (le:a≤S.cut):
  H.read (imageSubobject (H.j.map (Piece.incl ha le)))=a:=by
 rw [H.read_image (incl_rep ..),F.map_id,push_id]
lemma mono_piece {a} (ha) (le:a≤S.cut):Mono (H.j.map (Piece.incl ha le)):=
 H.π.mono_of_mono_map (mono_of_mono_fac (H.rep_incl (incl_rep ..)))
lemma mono_ι (S:Piece h):Mono (H.j.map S.ι):=
 H.π.mono_of_mono_map (mono_of_mono_fac (H.rep_incl S.ι_rep))
lemma read_mem (a:Subobject (H.j.obj S)):H.read a∈K S.obj:=by
 obtain ⟨T,p,f,ep,e⟩:=H.spans a.arrow
 obtain ⟨r,q⟩:=exists_rep f
 have b:=H.read_image q
 rw [← e,image_comp,image_eq_top_iff.mpr ep,push_arrow_top] at b
 rw [b]
 exact h.push _ T.mem
abbrev realize (a:Subobject (H.j.obj S)):Piece h:=ofCut h (H.read_mem a)
def into (a:Subobject (H.j.obj S)):H.realize a ⟶ S:=
 Piece.incl _ (H.read_le a)
lemma into_rep (a:Subobject (H.j.obj S)):Rep (H.into a) (𝟙 _):=
 incl_rep ..
lemma image_into (a:Subobject (H.j.obj S)):
  imageSubobject (H.j.map (H.into a))=a:=
 H.isometry.injective (H.read_piece ..)
lemma cover (X:H.G) : ∃ (S:Piece h) (p:H.j.obj S ⟶ X),Epi p:=by
 obtain ⟨S,p,_,e,_⟩:=H.spans (0:X ⟶ H.j.obj (𝟙_ _))
 exact ⟨S,p,e⟩
lemma len_j (S:Piece h):
  BSD.SharedCat.len (H.j.obj S)=size S.cut:=
 (H.len_π _).symm.trans (len_iso (H.val.app S))
lemma complete [Length.Complete A]:Length.Complete H.G:=by
 apply Length.Complete.of_completeSpace
 intro X
 obtain ⟨S,p,ep⟩:=H.cover X
 have:CompleteSpace (Subobject (H.j.obj S)):=by
  apply H.isometry.isUniformInducing.completeSpace
  have e:Set.range (H.read (S:=S))=K S.obj∩Set.Iic S.cut:=
   Set.Subset.antisymm
    (Set.range_subset_iff.mpr fun a ↦ ⟨H.read_mem a,H.read_le a⟩)
    (fun _ ht ↦ ⟨_,H.read_piece ht.1 ht.2⟩)
  rw [e]
  exact ((h.closed _).inter isClosed_Iic).isComplete
 apply (Isometry.of_dist_eq (dist_pull_of_epi p)).isUniformInducing.completeSpace
 have e:Set.range (Subobject.pull p)=Set.Ici (kernelSubobject p):=
  Set.Subset.antisymm
   (Set.range_subset_iff.mpr fun _ ↦ kernel_le_pull ..)
   (fun _ le ↦ ⟨_,pull_push_of_le le⟩)
 rw [e]
 exact isClosed_Ici.isComplete
lemma present {X:H.G} (p:H.j.obj S ⟶ X) [Epi p]:
  IsSES (H.j.map (H.into (kernelSubobject p))) p:=by
 have e:=H.image_into (kernelSubobject p)
 exact ⟨⟨image_le_kernel_iff.mp e.le,
  (ShortComplex.exact_iff_image_eq_kernel _).mpr e⟩,
  H.mono_piece .., inferInstance⟩
lemma len_quot {X:H.G} (p:H.j.obj S ⟶ X) [Epi p]:
  len X=size S.cut-size (H.read (kernelSubobject p)):=by
 rw [read_size, ← len_j, ← size_kernel_add_rk p,rk_of_epi,add_sub_cancel_left]
open Functor.LaxMonoidal
private lemma read_left (a:Subobject (H.j.obj S)) (T:Piece h):
  H.read ((imageSubobject (H.j.map (H.into a) ▷ H.j.obj T)).push (μ H.j S T)) =
   c.rect (H.read a) T.cut:=by
 rw [← image_comp,μ_natural_left,image_comp,
  image_eq_top_iff.mpr inferInstance,push_top,
  H.read_image ((H.into_rep a).right T),id_whiskerRight]
 change (c.rect (H.read a) T.cut).push (F.map (𝟙 (S.obj ⊗ T.obj)))=_
 rw [F.map_id,push_id]
private lemma read_right (S:Piece h) (b:Subobject (H.j.obj T)):
  H.read ((imageSubobject (H.j.obj S ◁ H.j.map (H.into b))).push (μ H.j S T)) =
   c.rect S.cut (H.read b):=by
 rw [← image_comp,μ_natural_right,image_comp,
  image_eq_top_iff.mpr inferInstance,push_top,
  H.read_image ((H.into_rep b).left S),whiskerLeft_id]
 change (c.rect S.cut (H.read b)).push (F.map (𝟙 (S.obj ⊗ T.obj)))=_
 rw [F.map_id,push_id]
private lemma rectangles (a:Subobject (H.j.obj S)) (b:Subobject (H.j.obj T)):
  size (c.rect (H.read a) T.cut⊔c.rect S.cut (H.read b)) =
   size (H.read a)*size T.cut+size S.cut*size (H.read b) -
    size (H.read a)*size (H.read b):=by
 have e:=size_inf_add_size_sup (c.rect (H.read a) T.cut) (c.rect S.cut (H.read b))
 rw [c.rect_inf_rect,inf_eq_left.mpr (H.read_le a),inf_eq_right.mpr (H.read_le b),
  h.size_rect (H.read_mem a) (H.read_mem b),h.size_rect (H.read_mem a) T.mem,
  h.size_rect S.mem (H.read_mem b)] at e
 rw [← e,add_sub_cancel_left]
lemma len_tensor (X Y:H.G):len (X ⊗ Y)=len X*len Y:=by
 obtain ⟨S,p,hp⟩:=H.cover X
 obtain ⟨T,q,hq⟩:=H.cover Y
 have e:=size_kernel_add_rk (p ⊗ₘ q)
 rw [rk_of_epi,len_iso (asIso (μ H.j S T)),H.len_j,
  ← size_push_of_mono (μ H.j S T), ← H.read_size,ker_tensor (H.present p) (H.present q),
  push_sup,H.read_sup,H.read_left,H.read_right,H.rectangles] at e
 rw [H.len_quot p,H.len_quot q, ← sub_eq_iff_eq_add'.mpr e.symm]
 rw [show size (S ⊗ T).cut=_ from h.size_rect S.mem T.mem]
 ring
instance:TensorExact H.G:=num_exact H.len_tensor
abbrev E:=whole h ⋙ H.j
lemma incl_iso (X):IsIso (H.incl ((whole h).obj X)):=by
 have:Epi (H.incl ((whole h).obj X)):=image_eq_top_iff.mp (H.image_incl _)
 exact isIso_of_mono_of_epi _
noncomputable local instance projection2523L267p1:BsdAux.TypeOf (@incl_iso) := @incl_iso
def e:H.E ⋙ H.π ≅ F:=NatIso.ofComponents
 (fun X ↦ asIso (H.incl ((whole h).obj X)))
 (fun _ ↦ H.rep_incl (whole_rep ..))
lemma subquot (Y:H.G):
  ∃ (X:R) (W:H.G) (i:W ⟶ H.E.obj X) (p:W ⟶ Y),Mono i∧Epi p:=by
 obtain ⟨S,p,e⟩:=H.cover Y
 exact ⟨S.obj,_,_,p,H.mono_ι S,e⟩
instance:Length.Multiplicative H.G:=
 ⟨H.len_tensor,(len_iso (asIso (ε H.E))).trans <|
  (H.len_π _).symm.trans ((len_iso (H.e.app _)).trans h.len_unit)⟩
lemma read_push {f:S ⟶ T} {r} (p:Rep f r) (a:Subobject (H.j.obj S)):
  H.read (a.push (H.j.map f))=(H.read a).push (F.map r):=by
 simp only [read,fmap_push, ← push_comp,H.rep_incl p]
abbrev see {X:R} (a:Subobject (H.E.obj X)):Subobject (F.obj X):=
 H.read (S:=(whole h).obj X) a
lemma see_μ (X Y) (a:Subobject (H.E.obj X ⊗ H.E.obj Y)):
  H.see (a.push (μ H.E X Y))=H.read (a.push (μ H.j ((whole h).obj X) ((whole h).obj Y))):=by
 rw [comp_μ,push_comp,see]
 have p:Rep (μ (whole h) X Y) (𝟙 _):=μIso_rep ..
 rw [H.read_push p,F.map_id,push_id]
private lemma image_same (a:Subobject (H.j.obj S)) (T:H.G ⥤ H.G)
  [T.PreservesEpimorphisms]:
  imageSubobject (T.map a.arrow)=imageSubobject (T.map (H.j.map (H.into a))):=by
 rw [← fmap_image, ← fmap_image,image_arrow,image_into]
lemma left {X} (Y) (a:Subobject (H.E.obj X)):
  H.see (leftCut H.E Y a)=c.left Y (H.see a):=by
 have e:imageSubobject (a.arrow ▷ H.E.obj Y) =
   imageSubobject (H.j.map (H.into (S:=(whole h).obj X) a) ▷ H.E.obj Y):=
  H.image_same _ (tensorRight _)
 rw [leftCut,image_comp,e,H.see_μ]
 exact (H.read_left ..).trans (c.rect_top ..)
lemma right (X) {Y} (b:Subobject (H.E.obj Y)):
  H.see (rightCut H.E X b)=c.right X (H.see b):=by
 have e:imageSubobject (H.E.obj X ◁ b.arrow) =
   imageSubobject (H.E.obj X ◁ H.j.map (H.into (S:=(whole h).obj Y) b)):=
  H.image_same _ (tensorLeft _)
 rw [rightCut,image_comp,e,H.see_μ]
 exact (H.read_right ..).trans (c.top_rect ..)
lemma finish_tensor [Length.Complete A] (H:Hull (Piece.val h)):
  ∃ T:c.Tensorization,T.cuts=K:=by
 refine ⟨{
  G:=H.G
  complete:=H.complete
  E:=H.E
  subquot:=H.subquot
  π:=H.π
  len_π:=H.len_π
  e:=H.e
  compat_left:=H.left
  compat_right:=H.right
 }, ?_⟩
 funext X
 change Set.range (H.read (S:=(whole h).obj X))=_
 exact Set.Subset.antisymm (Set.range_subset_iff.mpr H.read_mem)
  (fun _ hx ↦ ⟨_,H.read_piece hx le_top⟩)
end Hull
section
open CurveBSD.BSD.H.Bundles.Cyl.Hull
open Retains Retains.Piece
universe u
variable {R A:Type u}
variable [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
variable [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
variable [SmallCategory A] [Abelian A] [Length A]
variable {F:R ⥤ A} [F.Additive]
variable {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
variable {h:c.Retains K}
variable (H:Hull (Piece.val h))
variable {S T:Piece h}
open Functor.LaxMonoidal
lemma Retains.tensorize_impl [Length.Complete A] (h:c.Retains K):
  ∃ T:c.Tensorization,T.cuts=K:=
 finish_tensor (Hull.exists_of (F:=Piece.val h) (fun X s ↦ Piece.tensor_short X s)).some
end
namespace Hull
open Retains Retains.Piece
universe u
variable {R A:Type u}
variable [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
variable [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
variable [SmallCategory A] [Abelian A] [Length A]
variable {F:R ⥤ A} [F.Additive]
variable {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))}
variable {h:c.Retains K}
variable (H:Hull (Piece.val h))
variable {S T:Piece h}
open Functor.LaxMonoidal
end Hull
end BSD.H.Bundles.Cyl
end CurveBSD
end
section
universe u
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Bundles
open CategoryTheory CategoryTheory Limits MonoidalCategory BraidedCategory
open SharedCat
variable {R A:Type u}
 [SmallCategory R] [MonoidalCategory R] [SymmetricCategory R]
 [SmallCategory A] [Abelian A]
 {F:R ⥤ A}
 {X Y Z X' Y' Z':R}
namespace Cyl
lemma Retains.tensorize [Preadditive R] [HasBinaryBiproducts R] [MonoidalPreadditive R]
  [Length A] [Length.Complete A] [F.Additive]
  {c:Cyl F} {K : ∀ X:R,Set (Subobject (F.obj X))} (h:c.Retains K):
  ∃ T:c.Tensorization,T.cuts=K:=by
 exact h.tensorize_impl
end Cyl
end CurveBSD.BSD.H.Bundles
end
section
open Filter
namespace CurveBSD
open Set Filter Topology
namespace BSD.H.Restrict.Microscope
open SharedCat P2 P2.Score
structure Mesh (X Y:Type)
  [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
  (ω D:ℝ) where
 r:ℝ → X → Y
 mass:0≤ω
 dur:0≤D
 mono {a} (ha:a∈Icc 0 D):Monotone (r a)
 size_r {a} (ha:a∈Icc 0 D) (x):size (r a x)=ω*a*size x
 crop {a b} (ha:0≤a) (hab:a≤b) (hb:b≤D) (x):
  r b x⊓r a ⊤=r a x
namespace Mesh
variable {X Y:Type}
  [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
  {ω D:ℝ} (M:Mesh X Y ω D)
  {a b:ℝ}
lemma inc (ha:0≤a) (hab:a≤b) (hb:b≤D) (x):M.r a x≤M.r b x:=by
 rw [← M.crop ha hab hb x]; exact inf_le_left
lemma bot (ha:a∈Icc 0 D):M.r a ⊥=⊥:=
 size_eq_zero.mp (by simp [M.size_r ha])
lemma zero (x):M.r 0 x=⊥:=
 size_eq_zero.mp (by rw [M.size_r ⟨le_rfl,M.dur⟩]; ring)
lemma dist_le (ha:a∈Icc 0 D) (x y):dist (M.r a x) (M.r a y)≤ω*a*dist x y:=by
 rw [LengthLattice.dist_eq,LengthLattice.dist_eq,mul_sub, ← M.size_r ha, ← M.size_r ha]
 exact sub_le_sub
  (size_mono (sup_le (M.mono ha le_sup_left) (M.mono ha le_sup_right)))
  (size_mono (le_inf (M.mono ha inf_le_left) (M.mono ha inf_le_right)))
lemma continuous (ha:a∈Icc 0 D):Continuous (M.r a):=
 (LipschitzWith.of_dist_le_mul (K:=⟨_,mul_nonneg M.mass ha.1⟩) (M.dist_le ha)).continuous
def gen (b:ℝ) (f:Score X):Y:=
 ⨆ t∈Ioc 0 b,M.r t (f.strict t)
lemma into {t:ℝ} (ht:0<t) (htb:t≤b) (f):M.r t (f.strict t)≤M.gen b f:=
 le_iSup₂ (f:=fun t _ => M.r t (f.strict t)) t ⟨ht,htb⟩
lemma bound (hb:b≤D) (f):M.gen b f≤M.r b ⊤:=
 iSup₂_le fun _ ht => (M.inc ht.1.le ht.2 hb _).trans
  (M.mono ⟨ht.1.le.trans ht.2,hb⟩ le_top)
lemma gen_mono (hab:a≤b) (f):M.gen a f≤M.gen b f:=
 iSup₂_le fun _ ht => M.into ht.1 (ht.2.trans hab) f
lemma late (ha:0≤a) (hab:a≤b) (hb:b≤D) (f):
  M.gen b f≤M.gen a f⊔M.r b (f.strict a):=by
 refine iSup₂_le fun t ht => ?_
 rcases le_total t a with h | h
 · exact (M.into ht.1 h f).trans le_sup_left
 · exact (M.inc ht.1.le ht.2 hb _).trans
    ((M.mono ⟨ha.trans hab,hb⟩ (f.antitone_strict h)).trans le_sup_right)
lemma last (ha:0≤a) (f):M.r a (f.strict a)≤M.gen a f:=by
 rcases ha.eq_or_lt with h|h
 · rw [← h,M.zero]; exact bot_le
 · exact M.into h le_rfl f
lemma gen_crop (ha:0≤a) (hab:a≤b) (hb:b≤D) (f):
  M.gen b f⊓M.r a ⊤=M.gen a f:=by
 have h:=M.bound (hab.trans hb) f
 refine le_antisymm ((inf_le_inf (M.late ha hab hb f) le_rfl).trans ?_)
  (le_inf (M.gen_mono hab f) h)
 rw [sup_inf_assoc_of_le _ h,M.crop ha hab hb]
 exact sup_le le_rfl (M.last ha _)
private lemma step (ha:0≤a) (hab:a≤b) (hb:b≤D) (f):
  size (M.gen b f)-size (M.gen a f) ∈
  Icc (ω*((b-a)*size (f.strict b))) (ω*((b-a)*size (f.strict a))):=by
 have eq (x) (hx:x≤f.strict a):
   size (M.gen a f⊔M.r b x)-size (M.gen a f)=ω*((b-a)*size x):=by
  have e:M.gen a f⊓M.r b x=M.r a x:=by
   refine le_antisymm ?_ (le_inf
    ((M.mono ⟨ha,hab.trans hb⟩ hx).trans (M.last ha f)) (M.inc ha hab hb x))
   rw [← M.crop ha hab hb,inf_comm]
   exact inf_le_inf le_rfl (M.bound (hab.trans hb) f)
  have p:=size_inf_add_size_sup (M.gen a f) (M.r b x)
  rw [e,M.size_r ⟨ha,hab.trans hb⟩,M.size_r ⟨ha.trans hab,hb⟩] at p
  linarith only [p]
 rw [← eq _ le_rfl,← eq _ (f.antitone_strict hab)]
 exact ⟨sub_le_sub_right (size_mono (sup_le (M.gen_mono hab f)
  (M.last (ha.trans hab) f))) _,sub_le_sub_right (size_mono (M.late ha hab hb f)) _⟩
private lemma mesh_error {b:ℝ} (hb:0≤b) (g e:ℝ → ℝ)
  (h : ∀ x y,0≤x → x≤y → y≤b → |e y-e x| ≤ (y-x)*(g x-g y)):
  e b=e 0:=by
 have hn (n:ℕ) (x y) (hx:0≤x) (hxy:x≤y) (hy:y≤b):
   |e y-e x| ≤ ((y-x)*(g x-g y))/2^n:=by
  induction n generalizing x y with
  | zero => simpa using h x y hx hxy hy
  | succ n ih =>
    let z:=(x+y)/2
    have l:x≤z:=by unfold z; linarith
    have r:z≤y:=by unfold z; linarith
    refine (abs_sub_le _ (e z) _).trans ((add_le_add
     (ih z y (hx.trans l) r hy) (ih x z hx l (r.trans hy))).trans ?_)
    unfold z; exact le_of_eq (by ring)
 exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto'
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)))
  (fun n => hn n 0 b le_rfl hb le_rfl)))
lemma size_gen [CompleteSpace X] (hb:b∈Icc 0 D) {f:Score X}
  (hf:0≤f) (hl:f.L1):
  size (M.gen b f)=ω*(f⊓const b).trace:=by
 have hz:M.gen 0 f=⊥:=by
  simpa [M.zero] using M.bound M.dur f
 let e t:=size (M.gen t f)+ω*f.call t
 suffices e b=e 0 by
  unfold e at this
  rw [hz,size_bot,call_low hf,call_via_inf hl] at this
  linarith only [this]
 apply mesh_error hb.1 (fun t => ω*size (f.strict t))
 intro x y hx hxy hy
 rcases hxy.eq_or_lt with rfl | hxy
 · simp
 obtain ⟨hu,hv⟩:=M.step hx hxy.le (hy.trans hb.2) f
 obtain ⟨cl,ch⟩:=call_slope_bounds hl hxy
 have h:=mul_le_mul_of_nonneg_left ((le_div_iff₀' (sub_pos.mpr hxy)).mp
  ((size_mono (f.strict_le_level y)).trans cl)) M.mass
 have k:=mul_le_mul_of_nonneg_left ((div_le_iff₀' (sub_pos.mpr hxy)).mp ch) M.mass
 rw [abs_le]
 unfold e
 constructor <;> linarith only [hu,hv,h,k]
def shed (b:ℝ) (k:X) (f:Score X):Y:=
 M.r b k ⊔ ⨆ t∈Ioc 0 b,M.r t (k⊔f.strict t)
def net (b:ℝ) (k x:X) (f:Score X):ℝ:=
 size (M.r b x⊓M.shed b k f)-size (M.r b k)
def diff (b:ℝ) (k x:X) (f:Score X):ℝ:=
 size (M.r b x⊓M.gen b f)-size (M.r b k⊓M.gen b f)
variable {k x:X}
private lemma diff_proj (hx:k≤x) (hb:b∈Icc 0 D) (f):
  M.diff b k x f=size (M.r b x⊓(M.r b k⊔M.gen b f))-size (M.r b k):=by
 have h:=M.mono hb hx
 rw [show M.r b x⊓(M.r b k⊔M.gen b f)=M.r b k⊔M.r b x⊓M.gen b f by
  rw [inf_comm,sup_inf_assoc_of_le _ h,inf_comm]]
 have e:=size_inf_add_size_sup (M.r b k) (M.r b x⊓M.gen b f)
 rw [← inf_assoc,inf_eq_left.mpr h] at e
 unfold diff
 linarith only [e]
lemma diff_trim (ha:0≤a) (hab:a≤b) (hb:b≤D)
  (hx:k≤x) {f:Score X} (hf:f.strict a≤k):
  M.diff b k x f=M.diff a k x f:=by
 have H:b∈Icc 0 D:=⟨ha.trans hab,hb⟩
 have h:M.r b k⊔M.gen b f=M.r b k⊔M.gen a f:=by
  refine le_antisymm (sup_le le_sup_left ((M.late ha hab hb f).trans
   (sup_le le_sup_right ?_))) (sup_le_sup le_rfl (M.gen_mono hab f))
  exact (M.mono H hf).trans le_sup_left
 have e (x):M.r b x⊓M.gen a f=M.r a x⊓M.gen a f:=by
  rw [← M.crop ha hab hb,inf_assoc,inf_eq_right.mpr (M.bound (hab.trans hb) f)]
 rw [M.diff_proj hx H,h,inf_comm,sup_inf_assoc_of_le _ (M.mono H hx),inf_comm,diff]
 have h':=size_inf_add_size_sup (M.r b k) (M.r b x⊓M.gen a f)
 rw [← inf_assoc,inf_eq_left.mpr (M.mono H hx)] at h'
 rw [← e, ← e k]
 linarith only [h']
lemma shed_of {t:ℝ} (ht:0<t) (htb:t≤b) (k f):
  M.r t (k⊔f.strict t)≤M.shed b k f:=by
 refine le_trans ?_ le_sup_right
 exact le_iSup₂ (f:=fun t _ => M.r t (k⊔f.strict t)) t ⟨ht,htb⟩
lemma boost [CompleteSpace X] [CompleteSpace Y]
  (hb:b∈Icc 0 D) (hx:k≤x) {g:Score X} (hg:g.strict 0=k)
  (f:Score X):
  Tendsto (fun n:ℕ => M.diff b k x (g.scale (n+1)⊔f))
   atTop (𝓝 (M.net b k x f)):=by
 simp_rw [M.diff_proj hx hb]
 let p (n:ℕ):=M.r b k⊔M.gen b (g.scale (n+1)⊔f)
 have hp:Monotone p:=by
  intro i j hij
  refine sup_le_sup le_rfl (iSup₂_mono fun t ht =>
   M.mono ⟨ht.1.le,ht.2.trans hb.2⟩ ?_)
  rw [strict_sup,strict_sup,strict_scale _ (by positivity),strict_scale _ (by positivity)]
  exact sup_le_sup (g.antitone_strict
   (div_le_div_of_nonneg_left ht.1.le (by positivity) (by gcongr))) le_rfl
 suffices (⨆ n,p n)=M.shed b k f by
  rw [net, ← this]
  exact (((continuous_size.tendsto _).comp
   (tendsto_const_nhds.inf_nhds (tendsto_atTop_iSup hp))).sub_const _)
 apply le_antisymm
 · refine iSup_le fun n => sup_le le_sup_left (iSup₂_le fun t ht =>
    (M.mono ⟨ht.1.le,ht.2.trans hb.2⟩ ?_).trans (M.shed_of ht.1 ht.2 k f))
   rw [strict_sup,strict_scale _ (by positivity)]
   exact sup_le_sup ((g.antitone_strict (div_nonneg ht.1.le (by positivity))).trans hg.le) le_rfl
 · refine sup_le (le_trans le_sup_left (le_iSup p 0)) (iSup₂_le fun t ht => ?_)
   have h:Tendsto (fun n:ℕ => t/(n+1:ℝ)) atTop (𝓝[>] 0):=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
     (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
     .of_forall fun n => div_pos ht.1 (show (0:ℝ)<(n:ℝ)+1 by positivity)⟩
   have h':=(g.tendsto_strict_right 0).comp h
   rw [hg] at h'
   refine le_of_tendsto' (((M.continuous ⟨ht.1.le,ht.2.trans hb.2⟩).tendsto _).comp
    (h'.sup_nhds tendsto_const_nhds)) (fun n => ?_)
   refine le_trans ?_ (le_iSup p n)
   dsimp only [Function.comp_apply]
   rw [← strict_scale _ (by positivity), ← strict_sup]
   exact (M.into ht.1 ht.2 _).trans le_sup_right
lemma shed_le (hb:b∈Icc 0 D) (hx:k≤x)
  {f:Score X} (h : ∀ t∈Ioc 0 b,M.r t (k⊔f.strict t)≤M.r t x):
  M.shed b k f≤M.r b x:=
 sup_le (M.mono hb hx) (iSup₂_le fun _ ht =>
  (h _ ht).trans (M.inc ht.1.le ht.2 hb.2 x))
lemma full (hb:b∈Icc 0 D) (hx:k≤x) (f:Score X):
  M.net b k x f=M.net b k ⊤ f ↔
   ∀ t∈Ioc 0 b,M.r t (k⊔f.strict t)≤M.r t x:=by
 have ht:M.shed b k f≤M.r b ⊤:=
  M.shed_le hb le_top fun _ ht => M.mono ⟨ht.1.le,ht.2.trans hb.2⟩ le_top
 rw [net,net,inf_eq_right.mpr ht,sub_left_inj]
 refine ⟨fun h t ht => ?_,fun h => by rw [inf_eq_right.mpr (M.shed_le hb hx h)]⟩
 have e:=inf_eq_right.mp (eq_of_le_of_size_le inf_le_right h.ge)
 rw [← M.crop ht.1.le ht.2 hb.2 x]
 exact le_inf ((M.shed_of ht.1 ht.2 k f).trans e)
  (M.mono ⟨ht.1.le,ht.2.trans hb.2⟩ le_top)
lemma zero_net (hb:b∈Icc 0 D) (hx:k≤x) {y:X} (hy:k≤y)
  (f:Score X) (hf:f.strict 0≤y) (h:M.r b x⊓M.r b y≤M.r b k):
  M.net b k x f=0:=by
 have e:M.shed b k f≤M.r b y:=
  M.shed_le hb hy fun _ ht => M.mono ⟨ht.1.le,ht.2.trans hb.2⟩
   (sup_le hy ((f.antitone_strict ht.1.le).trans hf))
 rw [net,le_antisymm ((inf_le_inf le_rfl e).trans h) (le_inf (M.mono hb hx) le_sup_left),sub_self]
lemma of_zero (hb:b∈Icc 0 D) (hx:k≤x)
  {f:Score X} (h:M.net b k x f=0) {t} (ht:t∈Ioc 0 b):
  M.r t x⊓M.r t (k⊔f.strict t)≤M.r t k:=by
 have e:M.r b k=M.r b x⊓M.shed b k f:=
  eq_of_le_of_size_le (le_inf (M.mono hb hx) le_sup_left) (sub_nonpos.mp h.le)
 rw [← M.crop ht.1.le ht.2 hb.2 k,e]
 exact le_inf (inf_le_inf (M.inc ht.1.le ht.2 hb.2 x) (M.shed_of ht.1 ht.2 k f))
  (inf_le_left.trans (M.mono ⟨ht.1.le,ht.2.trans hb.2⟩ le_top))
end Mesh
end BSD.H.Restrict.Microscope
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Opposite MonoidalCategory Functor.LaxMonoidal
namespace BSD.H.Bundles
open SharedCat CAT H2 P2.H
variable {P:H2.Places} {R:Rig}
structure Horizontal (S:HeightSystem P R)
  (h : ∀ {X:R},S.gen.pt X → WithTop ℝ)
  (A:Arith.{0}) where
 F:(R:Type)ᵒᵖ ⥤ A.C
 [additive:F.Additive]
 [braided:F.Braided]
 neutral' (X:(R:Type)ᵒᵖ):Neutral (F.obj X)
 mass_obj (X:R):P2.H.mass (F.obj (op X))=wt X
 Matches {X:R}:S.gen.pt X → Cut (F.obj (op X)) → Prop
 exists_matches {X:R} {x:S.gen.pt X}:IsInd x → h x≠⊤ → ∃ U,Matches x U
 ind' {X:R} {x:S.gen.pt X} {U} (hx:Matches x U):IsInd x
 rational' {X:R} {x:S.gen.pt X} {U} (hx:Matches x U):Rational U
 size_cut' {X:R} {x:S.gen.pt X} {U} (hx:Matches x U):
   size U=wt X*(1-vol x)
 price' {X:R} {x:S.gen.pt X} {U} (hx:Matches x U) {r:ℝ} (hh:h x ≤ ↑r):
   -cutDeg U≤wt X*r
 carry_iff' {X Y:R} {x:S.gen.pt X} {U} (hx:Matches x U)
   {y:S.gen.pt Y} {V} (hy:Matches y V) (f:X ⟶ Y):
   Raw.Carry x f y ↔ V.MapsTo (A.η.map (F.map f.op)) U
 inf' {X:R} {x y:S.gen.pt X} {U V}
   (hx:Matches x U) (hy:Matches y V):Matches (x⊓y) (U⊔V)
 sup' {X:R} {x y:S.gen.pt X} {U V}
   (hx:Matches x U) (hy:Matches y V):Matches (x⊔y) (U⊓V)
 act' {X Y:R} {x:S.gen.pt X} {U}
   (hx:Matches x U) (e:X ≅ Y):
   Matches ((BSD.H2.Device.act _ e x)) (pushCut (F.map e.inv.op) U)
 blk' {X Y Z:R} {x:S.gen.pt X} {y:S.gen.pt Y} {U V}
   (hx:Matches x U) (hy:Matches y V) (s:SumFrame X Y Z):
   Matches (BSD.H2.Raw.blk _ s x y)
    (pushCut (F.map s.fst.op) U⊔pushCut (F.map s.snd.op) V)
 left' {X:R} {x:S.gen.pt X} {U}
   (hx:Matches x U) (Y:R):
   Matches ((BSD.H2.Device.ten _ x (0:S.gen.pt Y)))
    (pushCut (μ F (op X) (op Y)) ((BSD.P2.H.tensorCut U ⊤)))
 right' {Y:R} {y:S.gen.pt Y} {V}
   (hy:Matches y V) (X:R):
   Matches ((BSD.H2.Device.ten _ (0:S.gen.pt X) y))
    (pushCut (μ F (op X) (op Y)) ((BSD.P2.H.tensorCut ⊤ V)))
 matches_zero (X:R):Matches (0:S.gen.pt X) ⊤
 matches_one (X:R):Matches (shift 1 (0:S.gen.pt X)) ⊥
noncomputable instance projection2482L77p1:BsdAux.TypeOf (@Horizontal.additive) := @Horizontal.additive
noncomputable instance projection2482L77p2:BsdAux.TypeOf (@Horizontal.braided) := @Horizontal.braided
noncomputable instance projection2482L77p3:BsdAux.TypeOf (@Horizontal.neutral') := @Horizontal.neutral'
structure Realization (S:HeightSystem P R)
  (h : ∀ {X:R},S.gen.pt X → WithTop ℝ)
  (A:Arith.{0}) extends Horizontal S h A where
 place:P → Shift A
 weight (v:P):(place v).weight=P.weight v
 coprm {v w:P}:v≠w → (place v).Coprm (place w)
 dirDist_spec_sup {X:R} {x y k:S.gen.pt X} {U V K}:
  Matches x U → Matches y V → Matches k K → ∀ (v:P) {t:ℝ},0≤t →
  dirDist ((place v t).spec K) ((place v t).spec U⊔(place v t).spec V) =
  wt X*P.weight v *
   gap (S.R v (scale t x)⊓S.R v (scale t y)) (S.R v (scale t k))
variable {S:HeightSystem P R} {h : ∀ {X:R},S.gen.pt X → WithTop ℝ} {A:Arith.{0}}
namespace Horizontal.Matches
variable {r:Horizontal S h A}
lemma ind {X:R} {x:S.gen.pt X} {U} (hx:r.Matches x U):IsInd x:=
 r.ind' hx
lemma rational {X:R} {x:S.gen.pt X} {U} (hx:r.Matches x U):Rational U:=
 r.rational' hx
lemma size_cut {X:R} {x:S.gen.pt X} {U} (hx:r.Matches x U):
  size U=wt X*(1-vol x):=
 r.size_cut' hx
lemma price {X:R} {x:S.gen.pt X} {U} (hx:r.Matches x U) {a:ℝ} (hh:h x ≤ ↑a):
  -cutDeg U≤wt X*a:=
 r.price' hx hh
lemma carry_iff {X Y:R} {x:S.gen.pt X} {U} (hx:r.Matches x U)
  {y:S.gen.pt Y} {V} (hy:r.Matches y V) (f:X ⟶ Y):
  Raw.Carry x f y ↔ V.MapsTo (A.η.map (r.F.map f.op)) U:=
 r.carry_iff' hx hy f
lemma inf {X:R} {x y:S.gen.pt X} {U V}
  (hx:r.Matches x U) (hy:r.Matches y V):r.Matches (x⊓y) (U⊔V):=
 r.inf' hx hy
lemma sup {X:R} {x y:S.gen.pt X} {U V}
  (hx:r.Matches x U) (hy:r.Matches y V):r.Matches (x⊔y) (U⊓V):=
 r.sup' hx hy
lemma act {X Y:R} {x:S.gen.pt X} {U}
  (hx:r.Matches x U) (e:X ≅ Y):
  r.Matches ((BSD.H2.Device.act _ e x)) (pushCut (r.F.map e.inv.op) U):=
 r.act' hx e
lemma blk {X Y Z:R} {x:S.gen.pt X} {y:S.gen.pt Y} {U V}
  (hx:r.Matches x U) (hy:r.Matches y V) (s:SumFrame X Y Z):
  r.Matches (BSD.H2.Raw.blk _ s x y)
   (pushCut (r.F.map s.fst.op) U⊔pushCut (r.F.map s.snd.op) V):=
 r.blk' hx hy s
lemma left {X:R} {x:S.gen.pt X} {U}
  (hx:r.Matches x U) (Y:R):
  r.Matches ((BSD.H2.Device.ten _ x (0:S.gen.pt Y)))
   (pushCut (μ r.F (op X) (op Y)) ((BSD.P2.H.tensorCut U ⊤))):=
 r.left' hx Y
lemma right {Y:R} {y:S.gen.pt Y} {V}
  (hy:r.Matches y V) (X:R):
  r.Matches ((BSD.H2.Device.ten _ (0:S.gen.pt X) y))
   (pushCut (μ r.F (op X) (op Y)) ((BSD.P2.H.tensorCut ⊤ V))):=
 r.right' hy X
variable {X:R} {x y:S.gen.pt X} {U V:Cut (r.F.obj (op X))}
lemma le_iff (hx:r.Matches x U) (hy:r.Matches y V):
  U≤V ↔ y≤x:=by
 simpa [Raw.carry_id,Subobject.MapsTo.id_iff] using (hy.carry_iff hx (𝟙 X)).symm
lemma eq_iff (hx:r.Matches x U) (hy:r.Matches y V):
  U=V ↔ x=y:=by
 rw [le_antisymm_iff,hx.le_iff hy,hy.le_iff hx, ← le_antisymm_iff]
 exact eq_comm
lemma uniq (hx:r.Matches x U) (hy:r.Matches x V):U=V:=
 (hx.eq_iff hy).mpr rfl
lemma clear (hx:r.Matches x U) (hh:h x≤0):Clear U:=by
 refine ⟨hx.rational,le_antisymm (Neutral.deg_sub (sat U)) ?_⟩
 simpa using hx.price (a:=0) hh
end Horizontal.Matches
namespace Realization
variable (r:Realization S h A)
variable {X:R} {x y:S.gen.pt X} {U V:Cut (r.F.obj (op X))}
lemma dirDist_spec (hx:r.Matches x U) (hy:r.Matches y V)
  (v:P) {t:ℝ} (ht:0≤t):
  dirDist ((r.place v t).spec U) ((r.place v t).spec V) =
  wt X*P.weight v*gap (S.R v (scale t y)) (S.R v (scale t x)):=by
 simpa only [sup_idem,inf_idem] using r.dirDist_spec_sup hy hy hx v ht
lemma spec_le (hx:r.Matches x U) (hy:r.Matches y V)
  (v:P) {t:ℝ} (ht:0≤t) (h:S.R v (scale t y)≤S.R v (scale t x)):
  (r.place v t).spec U≤(r.place v t).spec V:=by
 rw [← dirDist_eq_zero,r.dirDist_spec hx hy v ht,gap,sup_eq_right.mpr h,
  sub_self,mul_zero]
lemma spec_eq (hx:r.Matches x U) (hy:r.Matches y V)
  (v:P) {t:ℝ} (ht:0≤t) (h:S.R v (scale t x)=S.R v (scale t y)):
  (r.place v t).spec U=(r.place v t).spec V:=
 le_antisymm (r.spec_le hx hy v ht h.ge) (r.spec_le hy hx v ht h.le)
end Realization
end BSD.H.Bundles
end CurveBSD
end
namespace CurveBSD.BSD.H.Row.Pinboard
section
open Pulse Mat
open scoped Classical
variable {J K I:Type} [Field K] {m:Hub J K} {r:Pulse m}
 {P Q R P' Q':Slot} {A B C D:Shape J}
 {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
namespace Sheet
abbrev withOld {c} (h:r.FiniteBid F G c) (x:Sheet r I P):Sheet r I P:=
 ⟨_,_,fun s => (Mat.kron c (x s)),h.cross x.sound⟩
@[simp] theorem withOld_cl {c} (h:r.FiniteBid F G c) (x:Sheet r I P):
  (withOld h x).cl=(old h).cl*x.cl:=by
 rw [← cl_join]; symm
 refine align _ _ (Slot.erase P) (Slot.erase P)
  (Col.free_one _) (Col.free_one _) (by simp) (by simp) ?_
 intro; rw [Stitch.cat_zero,join_cat,one_mm,tr_one,mm_one]
end Sheet
namespace Strip
open Sheet
inductive Priced:Strip r I → ℝ → Prop
 | get {A B:_} {F:Col m A} {G:Col m B} {a} (h:r.FiniteBid F G a):
   Priced (old h).cl (r.val F G a)
variable {x y:Strip r I} {v w:ℝ}
lemma Priced.old (h:Priced x v):x.degree=0:=by cases h; simp
lemma price_unit:Priced (1:Strip r I) 1:=
 r.val_unit ▸ (show Priced (1:Strip r I) (r.val _ _ _) from .get r.finite_unit)
lemma Priced.mul (h:Priced x v) (k:Priced y w):Priced (x*y) (v*w):=by
 obtain ⟨h⟩:=h; obtain ⟨k⟩:=k
 rw [← withOld_cl,← h.val_kron k]
 exact Priced.get (h.kron k)
lemma Priced.add (h:Priced x v) (k:Priced y w):
  ∃ z,Priced z (v+w)∧Stair x y z:=by
 obtain ⟨h⟩:=h; obtain ⟨k⟩:=k; rw [← h.val_bidi k]
 exact ⟨_,.get (h.bidi k),.of ..⟩
lemma degree_of_le (h:x≤y):x.degree=y.degree:=by
 induction x using Strip.ind; induction y using Strip.ind; exact Cut.card h
inductive Blank:Strip r I → Prop
 | of {P:Slot} (x:Sheet r I P) (h : ∀ s,x s=0):Blank x.cl
lemma Blank.le (h:Blank x) (e:x.degree=y.degree):x≤y:=by
 obtain ⟨x,h⟩:=h
 induction y using Strip.ind
 let a:=Fintype.equivOfCardEq (show Fintype.card _=Fintype.card _ from e)
 exact cut.mpr (.route a.symm a.symm (Col.free_zero ..) (Col.free_zero ..) (by simp [h]))
lemma Blank.eq (h:Blank x) (k:Blank y) (e:x.degree=y.degree):x=y:=
 le_antisymm (h.le e) (k.le e.symm)
lemma Blank.mul (h:Blank x) (y):Blank (x*y):=by
 obtain ⟨x,h⟩:=h
 induction y using Strip.ind
 rw [← cl_join]; constructor; intro s
 by_contra k; obtain ⟨_,_,_,n,_⟩:=support _ _ k
 exact n (h _)
lemma price_blank : ∃ x:Strip r I,Priced x 0∧Blank x:=by
 rw [← r.val_zero (root m) (root m)]
 exact ⟨_,.get (r.finite_zero ..),.of _ (fun _ => rfl)⟩
end Strip
open Sheet Strip
def supply (r:Pulse m) (I:Type):Stock (Strip r I) where
 deg:=degree
 deg_le:=degree_of_le
 deg_mul:=degree_mul
 Price:=Priced
 nn h:=by cases h; exact r.val_nonneg ..
 old:=Priced.old
 one:=price_unit
 mul:=Priced.mul
 diag:=Stair
 same h:=by cases h; exact ⟨rfl,rfl⟩
 distrib:=Stair.times
 pack:=by
  intro x y z a b t u w h ht hu hx hy
  obtain ⟨v,hv,p⟩:=ht.add hu
  rw [mul_comm w] at hx hy
  exact ⟨v,hv,by rw [mul_comm]; exact h.mono (p.times w) hx hy⟩
abbrev Make (g:Strip r I):=(supply r I).Reach g
lemma degree_pow (g:Strip r I) (n:ℕ):(g^n).degree=n*g.degree:=by
 induction n with
 | zero => simp [price_unit.old]
 | succ n ih => rw [pow_succ,degree_mul,ih,Nat.succ_mul]
variable {g:Strip r I}
lemma make_blank (hg:g.degree=1) {x} (h:Blank x):Make g x:=
 ⟨_,_,price_unit,by
  rw [mul_one]
  exact h.le (by change _=(g^x.degree).degree; rw [degree_pow,hg,mul_one])⟩
abbrev Sheet.dot {a} (h:r.FiniteBid F G a) (s:Stitch I P):Sheet r I P:=
 ⟨F,G,fun t => if t=s then a else 0,⟨by intro; split; exact h; exact r.finite_zero ..⟩⟩
abbrev leaf (r:Pulse m) (i:I):Sheet r I 1:=
 dot r.finite_unit (.line (fun _ => i))
private lemma dot_cat {a b} (h:r.FiniteBid F G a) (k:r.FiniteBid H L b)
  (s:Stitch I P) (t:Stitch I Q) (u):
  (dot h s).join (dot k t) u=if u=s.cat t then (Mat.kron a b) else 0:=by
 by_cases e : ∃ s t,Stitch.cat s t=u
 · obtain ⟨_,_,rfl⟩:=e; rw [join_cat]; simp [ite_and]; split_ifs <;> simp
 rw [join_zero _ _ e,ite_eq_right (fun p => e ⟨_,_,p.symm⟩)]
private lemma make_dot (gen : ∀ i,Make g (leaf r i).cl)
  {a} (h:r.FiniteBid F G a) (s:Stitch I P) (n:ℕ) (card:Fintype.card P=n):
  Make g (dot h s).cl:=by
 induction n generalizing P with
 | zero =>
   let e:P ≃ (0:Slot):=Fintype.equivOfCardEq (by simp [card])
   have:(dot h s).cl=(old h).cl:=by
    refine align _ _ e e F.free_one G.free_one (by simp) (by simp) ?_
    intro t; simp [Subsingleton.elim t (s.via e.symm e.symm)]
   rw [this]; exact (supply r I).reach_price (Priced.get h)
 | succ n ih =>
   let Q:Slot:=⟨Fin n⟩
   have q:Fintype.card Q=n:=Fintype.card_fin _
   let e:(1+Q:Slot) ≃ P:=Fintype.equivOfCardEq (by
    rw [show Fintype.card (1+Q:Slot)=Fintype.card (1:Slot)+Fintype.card Q from
     Fintype.card_sum]; simp [q,card,add_comm])
   let f:=e.trans s.wire
   let i:=s.color (e (.inl ()))
   let t:Stitch I Q := .line fun c => s.color (e (.inr c))
   have cat:(Stitch.line (P:=1) (fun _ => i)).cat t=s.via e f:=by
    refine Stitch.ext (Equiv.ext ?_) (funext ?_) <;> intro c
    · have:(s.via e f).wire c=c:=f.symm_apply_apply c
      rw [this]; cases c <;> rfl
    · cases c <;> rfl
   have:(leaf r i).cl*(dot h t).cl=(dot h s).cl:=by
    rw [← cl_join]
    refine perm _ _ e f _ _ (F.free_unitL _) (G.free_unitL _) ?_
    intro u; rw [dot_cat,cat]
    simp [Stitch.via_eq]
    split <;> simp [Reindex.unitL_nat]
   rw [← this]
   exact Stock.Reach.mul (gen i) (ih t q)
lemma make [Finite I] (hg:g.degree=1) (gen : ∀ i,Make g (leaf r i).cl)
  (x:Strip r I):Make g x:=by
 induction x using Strip.ind; rename_i P x
 let:=Fintype.ofFinite (Stitch I P)
 suffices ∀ s:Finset (Stitch I P), ∀ x:Sheet r I P,(∀ t,t∉s → x t=0) →
   Make g x.cl from this Finset.univ x (by simp)
 intro s; induction s using Finset.induction_on with
 | empty => intro x h; exact make_blank hg (.of x (fun t => h t (by simp)))
 | @insert t s ht ih =>
   intro x h
   let d:=dot (x.sound.at_i t) t
   let y:Sheet r I P:=⟨x.F,x.G,_,x.sound.add d.sound.neg⟩
   have md:=make_dot gen (x.sound.at_i t) t _ rfl
   have my:Make g y.cl:=by
    refine ih _ (fun s hs => ?_)
    by_cases e:s=t
    · simp [e,y,d]
    simp [y,d,e,h s (by simp [e,hs])]
   refine Stock.Reach.mono (Stock.Reach.diag md my (Stair.of d y)) (cut.mpr ?_)
   refine .plain (x.F.free_one.cols x.F.free_one) (x.G.free_one.rows x.G.free_one) ?_
   simp [y]
end
section
open Pulse Mat
open scoped Classical
variable {J K I:Type} [Field K] {m:Hub J K} {r:Pulse m}
 {P Q R P' Q':Slot} {A B C D:Shape J}
 {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
open Strip
structure Score (r:Pulse m) (I:Type) where
 val:Strip r I → ℝ
 mono:Monotone val
 nn x:0≤val x
 add {x y z}:Stair x y z → val z≤val x+val y
 mul x y:val (x*y)=val x*val y
 old {x p}:Priced x p → val x=p
instance:CoeFun (Score r I) (fun _ => Strip r I → ℝ):=⟨Score.val⟩
@[simp] theorem Score.one (q:Score r I):q 1=1:=q.old price_unit
@[simp] theorem Score.pow (q:Score r I) (x) (n:ℕ):q (x^n)=q x^n:=by
 induction n with
 | zero => simp
 | succ n ih => rw [pow_succ,q.mul,ih,pow_succ]
def Mark (y z x:Strip r I) (n:ℕ) (k:ℤ):=
 ∀ i j p t:ℕ,k+i=p → n-k+j=t →
  ∃ a c,Priced a c∧x*(y^i*z^j)=a*(y^p*z^t)
namespace Mark
variable {y z x x' d:Strip r I} {n:ℕ} {k:ℤ}
lemma unit:Mark y z 1 0 0:=by
 simp only [Mark,Nat.cast_zero,sub_self,zero_add,Nat.cast_inj]
 rintro i j p t rfl rfl; exact ⟨_,_,price_unit,rfl⟩
lemma blank (e:y.degree=z.degree) (b:Blank x) (h:x.degree=0):
  Mark y z x 0 k:=by
 obtain ⟨a,c,w⟩:=price_blank (r:=r) (I:=I)
 intro i j p t hi hj
 refine ⟨_,_,c,(b.mul _).eq (w.mul _) ?_⟩
 simp only [degree_mul,degree_pow,h,c.old,e,← add_mul,show i+j=p+t by omega]
lemma left (h:Mark y z x n (k-1)):Mark y z (x*y) (n+1) k:=by
 intro i j p t hi hj
 rw [mul_assoc, ← mul_assoc y, ← pow_succ']
 exact h _ _ _ _ (by omega) (by omega)
lemma right (h:Mark y z x n k):Mark y z (x*z) (n+1) k:=by
 intro i j p t hi hj
 rw [mul_assoc,mul_left_comm z, ← pow_succ']
 exact h _ _ _ _ (by omega) (by omega)
lemma pair (h:Mark y z x n k) (h':Mark y z x' n k)
  (s:Stair x x' d) (q:Score r I) (hy:0<q y) (hz:0<q z):
  Mark y z d n k∧q d=q x+q x':=by
 have step (i j p t:ℕ) (hi:k+i=p) (hj:n-k+j=t):
   (∃ a c,Priced a c∧d*(y^i*z^j)=a*(y^p*z^t))∧q d=q x+q x':=by
  obtain ⟨a,c,w,e⟩:=h i j p t hi hj
  obtain ⟨a',c',w',e'⟩:=h' i j p t hi hj
  obtain ⟨b,v,r⟩:=w.add w'
  have u:=s.times (y^i*z^j)
  rw [e,e'] at u
  have f:=u.unique (r.times _)
  refine ⟨⟨_,_,v,f⟩,?_⟩
  have pos:0<q (y^i*z^j):=by rw [q.mul,q.pow,q.pow]; positivity
  apply mul_right_cancel₀ pos.ne'
  rw [add_mul, ← q.mul, ← q.mul, ← q.mul,e,e',f,q.mul,q.old v,
   q.mul a,q.old w,q.mul a',q.old w',add_mul]
 exact ⟨fun _ _ _ _ hi hj => (step _ _ _ _ hi hj).1,
  (step (-k).toNat (k-n).toNat k.toNat (n-k).toNat (by omega) (by omega)).2⟩
end Mark
structure Tile (x:Sheet r I P) where
 {a:Shape J}
 {b:Shape J}
 F:Col m a
 G:Col m b
 row:Mat a x.a K
 col:Mat x.b b K
 rl:F.Free x.F row
 rc:x.G.Free G col
namespace Tile
variable {x:Sheet r I P} {w:Sheet r I Q} {t t':Tile x} {u u':Tile w}
abbrev sheet (t:Tile x):Sheet r I P:=
 ⟨_,_,fun s => (Mat.mm t.row ((Mat.mm (x s) t.col))),(x.sound.right t.rc).left t.rl⟩
abbrev read (t:Tile x):=t.sheet.cl
lemma le (t:Tile x):t.read≤x.cl:=
 cut.mpr (.plain t.rl t.rc (fun _ => rfl))
def gap (t u:Tile x) := ∀ s,(Mat.mm t.row ((Mat.mm (x s) u.col)))=0
abbrev pair (t u:Tile x):Tile x:=
 ⟨_,_,_,_,t.rl.rows u.rl,t.rc.cols u.rc⟩
abbrev join (t:Tile x) (u:Tile w):Tile (x.join w):=
 ⟨_,_,_,_,t.rl.kron u.rl,t.rc.kron u.rc⟩
lemma stair (a:gap t t') (b:gap t' t):Stair t.read t'.read (t.pair t').read:=by
 convert Stair.of t.sheet t'.sheet using 1
 refine Sheet.align _ _ (.refl _) (.refl _) (Col.free_one _) (Col.free_one _)
  (by simp) (by simp) ?_
 intro s
 apply ext_rows <;> apply ext_cols <;> simp [a s,b s]
lemma pair_gap {v v':Tile x} (a:gap t t') (b:gap t v') (c:gap v t') (d:gap v v'):
  gap (t.pair v) (t'.pair v'):=by
 intro s
 apply ext_rows <;> apply ext_cols <;> simp [a s,b s,c s,d s]
lemma join_gap (a:gap t t'∨gap u u'):gap (t.join u) (t'.join u'):=by
 intro s
 by_cases h : ∃ b c,Stitch.cat b c=s
 · obtain ⟨b,c,rfl⟩:=h; rcases a with a|a
   · simp [kron_mm,a b]
   · simp [kron_mm,a c]
 rw [Sheet.join_zero _ _ h,zero_mm,mm_zero]
lemma read_join (t:Tile x) (u:Tile w):(t.join u).read=t.read*u.read:=by
 unfold read
 rw [← Sheet.cl_join]
 refine Sheet.align _ _ (.refl _) (.refl _) (Col.free_one _) (Col.free_one _)
  (by simp) (by simp) ?_
 intro s; rw [one_mm,tr_one,mm_one,Stitch.via_refl]
 change _=(Mat.mm _ ((Mat.mm (x.join w s) _)))
 by_cases h : ∃ b c,Stitch.cat b c=s
 · obtain ⟨b,c,rfl⟩:=h; simp [kron_mm]
 rw [Sheet.join_zero _ _ h,Sheet.join_zero _ _ h,zero_mm,mm_zero]
abbrev all (x:Sheet r I P):Tile x:=⟨_,_,_,_,x.F.free_one,x.G.free_one⟩
lemma read_all (x:Sheet r I P):(all x).read=x.cl:=
 Sheet.align _ _ (.refl _) (.refl _) (Col.free_one _) (Col.free_one _)
  (by simp) (by simp) (by simp)
abbrev empty (x:Sheet r I P):Tile x:=
 ⟨x.F,x.G,_,_,Col.free_zero ..,Col.free_zero ..⟩
lemma empty_gap (t:Tile x):gap (empty x) t:=by intro; simp
lemma gap_empty (t:Tile x):gap t (empty x):=by intro; simp
lemma blank_empty (x:Sheet r I P):Blank (empty x).read := .of _ (by simp)
end Tile
end
section
open Pulse Mat
open scoped Classical
variable {J K I:Type} [Field K] {m:Hub J K} {r:Pulse m}
 {P Q R P' Q':Slot} {A B C D:Shape J}
 {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
open Tile Strip
namespace Score
private def mass (f:ℤ → ℝ) (n:ℕ) := ∑ i∈Finset.range (n+1),f i
private lemma mass_next {n:ℕ} {a b:ℝ} {f g:ℤ → ℝ} (ha:0<a) (hb:0<b)
  (hf : ∀ i, 0 ≤ f i) (h : (a+b)^n ≤ mass f n)
  (e : ∀ k,g k=f (k-1)*a+f k*b):
  (a+b)^(n+1) ≤ mass g (n+1) := by
 rw [pow_succ]
 apply (mul_le_mul_of_nonneg_right h (add_pos ha hb).le).trans
 simp only [mass,e,mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
 refine add_le_add (mul_le_mul_of_nonneg_right ?_ ha.le) (mul_le_mul_of_nonneg_right ?_ hb.le)
 · conv_rhs => rw [Finset.sum_range_succ']
   simp [hf]
 · conv_rhs => rw [Finset.sum_range_succ]
   exact le_add_of_nonneg_right (hf _)
variable (q:Score r I)
 {x:Sheet r I P} {y z:Tile x}
private lemma hist (h:gap y z) (hy:0<q y.read) (hz:0<q z.read) (n:ℕ):
  ∃ (Q:Slot) (w:Sheet r I Q) (t:ℤ → Tile w),
   w.cl = x.cl ^ n ∧ (∀ i j, j < i → gap (t i) (t j)) ∧
   (∀ k,Mark y.read z.read (t k).read n k) ∧
   (q y.read + q z.read)^n ≤ mass (fun k => q (t k).read) n := by
 induction n with
 | zero =>
   refine ⟨0,1,(fun k => if k=0 then all 1 else empty 1),by simp,?_,?_,?_⟩
   · intro i j l; dsimp only; split_ifs <;> first | apply empty_gap | apply gap_empty | omega
   · intro k; dsimp only
     split
     · subst k; rw [read_all,Sheet.cl_one]; exact Mark.unit
     · exact Mark.blank rfl (blank_empty _) (by simp)
   · simp [mass,read_all]
 | succ n ih =>
   obtain ⟨Q,w,t,e,g,m,b⟩:=ih
   let t' k:=((t (k-1)).join y).pair ((t k).join z)
   have p (k):Stair ((t (k-1)).read*y.read) ((t k).read*z.read) (t' k).read:=by
    rw [← read_join,← read_join]
    exact stair (join_gap (.inr h)) (join_gap (.inl (g _ _ (by omega))))
   have mk (k):=(m (k-1)).left.pair (m k).right (p k) q hy hz
   refine ⟨_,_,t',by rw [Sheet.cl_join,pow_succ,e],?_,fun k => (mk k).1,
    mass_next hy hz (fun _ => q.nn _) b (fun k => by rw [(mk k).2,q.mul,q.mul])⟩
   intro i j l
   exact pair_gap (join_gap (.inl (g _ _ (by omega)))) (join_gap (.inr h))
    (join_gap (.inl (g _ _ (by omega)))) (join_gap (.inl (g _ _ l)))
private lemma roots {a b:ℝ} (hb:0≤b) (h : ∀ n:ℕ,a^n≤(n+1:ℝ)*b^n):
  a≤b:=by
 by_contra! l
 have ha:=hb.trans_lt l
 have k (i):=tendsto_pow_const_mul_const_pow_of_lt_one i (div_nonneg hb ha.le)
  ((div_lt_one ha).mpr l)
 have:(1:ℝ)≤0+0:=by
  apply ge_of_tendsto' ((k 1).add (k 0))
  intro n
  rw [← add_mul,pow_one,pow_zero,div_pow,← mul_div_assoc]
  exact (one_le_div (pow_pos ha _)).mpr (h n)
 norm_num at this
lemma triangle (h:gap y z):
  q y.read+q z.read≤q x.cl:=by
 rcases (q.nn y.read).eq_or_lt with e|hy
 · rw [← e,zero_add]; exact q.mono z.le
 rcases (q.nn z.read).eq_or_lt with e|hz
 · rw [← e,add_zero]; exact q.mono y.le
 refine roots (q.nn _) (fun n => ?_)
 obtain ⟨Q,w,t,e,-,-,b⟩:=q.hist h hy hz n
 rw [← q.pow,← e]
 apply b.trans
 simpa [mass] using Finset.sum_le_sum (s:=Finset.range (n+1))
  (fun i _ => q.mono (t i).le)
lemma stair_eq {a b c} (h:Stair a b c):q c=q a+q b:=by
 apply le_antisymm (q.add h)
 obtain ⟨x,z⟩:=h
 let t:Tile (x.pair z):=⟨_,_,_,_,x.F.free_fst _,x.G.free_inl _⟩
 let u:Tile (x.pair z):=⟨_,_,_,_,x.F.free_snd _,x.G.free_inr _⟩
 have tx:t.read=x.cl:=
  Sheet.align _ _ (.refl _) (.refl _) x.F.free_one x.G.free_one
   (by simp) (by simp) (by simp [t])
 have uz:u.read=z.cl:=
  Sheet.align _ _ (.refl _) (.refl _) z.F.free_one z.G.free_one
   (by simp) (by simp) (by simp [u])
 rw [← tx, ← uz]; exact q.triangle (by simp [gap,t,u])
end Score
lemma score {g p:Strip r I} {c} (h:(supply r I).Generates g p c):
  ∃ q:Score r I,q g≤1∧c≤q p:=by
 obtain ⟨q,k,m,b⟩:=h.build
 exact ⟨⟨q,k.mono,k.nonneg,k.add,m,k.price⟩,b⟩
end
end CurveBSD.BSD.H.Row.Pinboard
section
open Filter
namespace CurveBSD.BSD.H.Model
open Ink P2 Count Filter
variable {σ:Scale} {p:Nat.Primes} {D E:CountCat σ}
structure Trace (p:Nat.Primes) (D:CountCat σ) where
 val : ∀ n,Profile p (D n)
 dies : ∀ n,Dies p (D n)
 bounded : ∃ t, ∀ᶠ n in σ.f,(val n).Cap t
namespace Trace
variable (f g:Trace p D)
def Cap (t:ℝ):Prop := ∀ᶠ n in σ.f,(f.val n).Cap t
variable {f} in
lemma Cap.mono {s t:ℝ} (h:f.Cap s) (hst:s≤t):f.Cap t:=
 Eventually.mono h fun _ hn => hn.mono hst
lemma exists_cap : ∃ t,0≤t∧f.Cap t:=by
 obtain ⟨t,h⟩:=f.bounded
 exact ⟨_,posPart_nonneg t,Cap.mono h (le_posPart t)⟩
def ker (n):=(f.val n).ker (σ.k n)
def empty (h : ∀ n,Dies p (D n)):Trace p D:=
 ⟨fun _ => .empty,h,0,Eventually.of_forall fun _ => Profile.cap_empty _⟩
@[simp] lemma ker_empty (h : ∀ n,Dies p (D n)) (n) (r:ℝ):
  (empty h).ker n r=⊤:=Profile.ker_empty _ _
@[simp] lemma cap_empty (h : ∀ n,Dies p (D n)) (t:ℝ):
  (empty h).Cap t:=Eventually.of_forall fun _ => Profile.cap_empty _
def concat:Trace p D where
 val n:=(f.val n).concat (g.val n)
 dies:=f.dies
 bounded:=by
  obtain ⟨s,hs⟩:=f.bounded
  obtain ⟨t,ht⟩:=g.bounded
  refine ⟨max s t, ?_⟩
  filter_upwards [hs,ht] with n h k
  rw [Profile.cap_concat]
  exact ⟨h.mono (le_max_left ..),k.mono (le_max_right ..)⟩
@[simp] lemma ker_concat (n) (r:ℝ):
  (f.concat g).ker n r=f.ker n r⊓g.ker n r:=Profile.ker_concat ..
@[simp] lemma cap_concat (t:ℝ):(f.concat g).Cap t ↔ f.Cap t∧g.Cap t:=by
 simp [concat,Cap,eventually_and]
def comp (h : ∀ n,Dies p (E n)) (e : ∀ n,E n →+ D n):Trace p E where
 val n:=(f.val n).comp (e n)
 dies:=h
 bounded:=f.bounded
@[simp] lemma ker_comp (h : ∀ n,Dies p (E n)) (e : ∀ n,E n →+ D n) (n) (r:ℝ):
  (f.comp h e).ker n r=(f.ker n r).comap (Bits.map p (e n)):=Profile.ker_comp ..
@[simp] lemma cap_comp (h : ∀ n,Dies p (E n)) (e : ∀ n,E n →+ D n) (t:ℝ):
  (f.comp h e).Cap t ↔ f.Cap t:=Iff.rfl
def prod (g:Trace p E):Trace p (D.prod E):=
 let h : ∀ n,Dies p ((D.prod E) n):=fun n => (f.dies n).prod (g.dies n)
 (f.comp h fun _ => .fst ..).concat (g.comp h fun _ => .snd ..)
@[simp] lemma cap_prod (g:Trace p E) (t:ℝ):
  (f.prod g).Cap t ↔ f.Cap t∧g.Cap t:=by simp [prod]; rfl
def full (h : ∀ n,Dies p (D n)) (t:ℝ):Trace p D:=
 ⟨fun _ => .full p _ t,h,t,Eventually.of_forall fun _ => Profile.cap_full t⟩
lemma ker_full (h : ∀ n,Dies p (D n)) (t:ℝ) (n) {r} (hr:r∈belt p):
  (full h t).ker n r=slide (σ.k n*r*t) ⊤:=Profile.ker_full (h n) hr ..
@[simp] lemma cap_full (h : ∀ n,Dies p (D n)) (t:ℝ):
  (full h t).Cap t:=Eventually.of_forall fun _ => Profile.cap_full _
def shift (t:ℝ):Trace p D where
 val n:=(f.val n).shift t
 dies:=f.dies
 bounded:=by
  obtain ⟨s,hs,h⟩:=f.exists_cap
  exact ⟨_,Eventually.mono h fun _ hn => hn.shift hs t⟩
lemma ker_shift (t:ℝ) (n) {r} (hr:r∈belt p):
  (f.shift t).ker n r=slide (σ.k n*r*t) (f.ker n r):=
 Profile.ker_shift _ (f.dies n) (Nat.cast_nonneg _) hr _
end Trace
end CurveBSD.BSD.H.Model
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory OrderDual
namespace BSD.H2.Atlas
open SharedCat P2 P2.Primary
variable {L:Type*} [Category* L] [Preadditive L] {V:Type} {wt:V → ℝ}
variable (A:Atlas L wt)
abbrev Emit (X:L):=(A.gen.Cut X)ᵒᵈ
abbrev LocalEmit (v:V) (t:ℝ) (X:L):=((A.loc v t).Cut X)ᵒᵈ
variable {X Y:L}
def reduce (v:V) (t:ℝ) (y:A.Emit X):A.LocalEmit v t X:=
 toDual (A.red v t y.ofDual)
def carry (a:X ⟶ Y) (y:A.Emit Y):A.Emit X:=
 toDual (A.gen.pull a y.ofDual)
def travel (v:V) (t:ℝ) (a:X ⟶ Y) (y:A.LocalEmit v t Y):A.LocalEmit v t X:=
 toDual ((A.loc v t).pull a y.ofDual)
structure Rate (f:Score (A.Emit X)) (C:ℝ):Prop where
 nn:0≤C
 nonneg:0≤f
 le:f≤Score.const 1
 bound (s : ℝ) (hs : 0 ≤ s) : A.ht (f.strict s).ofDual ≤ ENNReal.ofReal (size (f.strict s) * C)
structure Over (a:X ⟶ Y) (f:Score (A.Emit X)) (g:Score (A.Emit Y)):Prop where
 small : ∃ C,A.Rate f C
 large : ∃ C,A.Rate g C
 carries (s : ℝ) (hs : 0 ≤ s) : A.carry a (g.strict s) ≤ f.strict s
 equal (s : ℝ) (hs : 0 ≤ s) : size (f.strict s) = size (g.strict s)
structure Relay (v:V) (α η:ℝ)
  (a:X ⟶ Y) (f g:Score (A.Emit X)) (f' g':Score (A.Emit Y)) (y:A.Emit Y):Prop where
 left:A.Over a f f'
 right:A.Over a g g'
 pos:0<size (⊤:A.Emit X)
 dur:0<α
 nn:0≤η
 equal (s : ℝ) (hs : 0 ≤ s) : size (f'.strict s) = size (g'.strict s)
 compare (s t:ℝ) (ht:0≤t) (hts:t<s) (hs:s≤1):
  A.reduce v (α*(s-t)) (f'.strict s)≤A.reduce v (α*(s-t)) (g'.strict t)
 carrier:f'.strict 0≤y
 deficit:
  4*(α*size y-size (A.travel v α a (A.reduce v α y))) ≤
   size (⊤:A.Emit X)*α*η^2
structure Panel (j:V → ℝ) (e:Effects (A.Emit X) V):Prop where
 weight (v:V):e.weight v=wt v
 jump (v:V):e.jump v=j v
 cheap {f C}:A.Rate f C → e.cheap f C
 similar {v α η} {Y:L} {a:X ⟶ Y} {f g f' g' y}:
  A.Relay v α η a f g f' g' y → e.similar f g v α η
end BSD.H2.Atlas
end CurveBSD
end
namespace CurveBSD.BSD.P2.Primary.Adapt
section
open NumberField CurveBSD.BSD.P2.Count Pole Real
open scoped Classical
variable {F:Shire}
section
open NumberField.Units dirichletUnitTheorem
private lemma balance_scores (F:Shire):
  ∃ K:ℝ, ∀ t:InfinitePlace F → ℝ,
   ∃ u:(𝓞 F)ˣ, ∀ v w,t v+log (v (u:F))≤t w+log (w (u:F))+K:=by
 choose f hf using exists_unit F
 let b (w v:InfinitePlace F):=log (v (f w:F))
 obtain ⟨K,hK⟩:=(Set.finite_range fun w ↦ b w w).bddAbove
 let step (p:InfinitePlace F×InfinitePlace F):=if p.2=p.1 then 1 else-b p.1 p.2
 obtain ⟨p,hstep⟩:=Finite.exists_min step
 have hpos:0<step p:=by
  unfold step
  split
  · exact one_pos
  exact neg_pos.mpr (hf _ _ ‹_›)
 refine ⟨K+step p,fun t ↦ ?_⟩
 let score (u:(𝓞 F)ˣ) (v:InfinitePlace F):=t v+log (v (u:F))
 choose i hi using (fun u ↦ Finite.exists_max (score u))
 let M:=Set.range fun u ↦ score u (i u)
 have bd:BddBelow M:=by
  obtain ⟨v,hv⟩:=Finite.exists_min t
  refine ⟨t v, ?_⟩
  rintro _ ⟨u,rfl⟩
  by_contra! h
  have : ∑ w:InfinitePlace F,w.mult*log (w (u:F))<0:=by
   refine Finset.sum_neg (fun w _ ↦ mul_neg_of_pos_of_neg ?_ ?_) Finset.univ_nonempty
   · exact_mod_cast w.mult_pos
   · have:score u w<t w:=(hi u w).trans_lt (h.trans_le (hv w))
     exact (add_lt_iff_neg_left (t w)).mp this
  exact this.ne (sum_mult_mul_log u)
 obtain ⟨_,⟨u,rfl⟩,hu⟩:=exists_lt_of_csInf_lt (s:=M) (Set.range_nonempty _)
  (lt_add_of_pos_right _ hpos)
 refine ⟨u,fun v w ↦ (hi u v).trans ?_⟩
 change score u (i u) ≤ score u w + _
 have low : sInf M ≤ score (u * f w) (i (u * f w)) := csInf_le bd (Set.mem_range_self _)
 generalize i (u*f w)=j at low
 have e:score (u*f w) j=score u j+b w j:=by
  simp [score,b,log_mul,add_assoc]
 rw [e] at low
 by_cases eq:j=w
 · subst j
   have:b w w≤K:=hK (Set.mem_range_self _)
   linarith
 · have g:step p ≤ - b w j:=by simpa [step,eq] using hstep (w,j)
   linarith [hi u j]
end
def Target (S:Finset (FPlace F)) (v:AbsPlace):Prop:=
 ∃ w∈S,F.sub v = .finite w
structure Gauge (S:Finset (FPlace F)) (D:ℕ) (K:ℝ)
  (x:Place F → Qbar) (d:Qbar):Prop where
 mem:d∈F.K
 ne:d≠0
 upper (v:AbsPlace) (h : ¬v.IsArch):v.abs (d/x (F.sub v))≤1
 lower (v:AbsPlace) (h : ¬v.IsArch):v.abs D≤v.abs (d/x (F.sub v))
 tight (v:AbsPlace) (h:Target S v):v.abs (d/x (F.sub v))=1
 arch (v w:AbsPlace) (hv:v.IsArch) (hw:w.IsArch):
  log (v.abs (d/x (F.sub v)))≤log (w.abs (d/x (F.sub w)))+K
def Calibrates (S:Finset (FPlace F)) (D:ℕ) (K:ℝ):Prop:=
 ∀ x:Place F → Qbar,(Set.range x).Finite → (∀ w,x w∈F.K) →
  (∀ w,x w≠0) → ∃ d,Gauge S D K x d
lemma calibrate (S:Finset (FPlace F)):
  ∃ D:ℕ,0<D ∧ ∃ K,Calibrates S D K:=by
 obtain ⟨D,pos,cov⟩:=Swatch.covers S
 obtain ⟨K,hK⟩:=balance_scores F
 refine ⟨D,pos,K,fun x fin mem ne ↦ ?_⟩
 let t:Swatch F:=⟨_,finite_comp fin F.get,fun w h ↦ ne w (by
  rw [← Shire.coe_get (mem w),h]; rfl)⟩
 obtain ⟨d,hd,fit,low⟩:=cov t
 let i:=IPlace.equivInfinite (K:=F)
 let score (w:InfinitePlace F):=log (w (d/t.x (.infinite (i.symm w))))
 obtain ⟨u,hu⟩:=hK score
 let b:F:=d*u
 have eq (v:AbsPlace):
   v.abs ((b:Qbar)/x (F.sub v)) =
    ‖algebraMap F (F.sub v).Completion ((d/t.x (F.sub v))*u)‖ := by
  have e:(t.x (F.sub v):Qbar)=x _:=Shire.coe_get (mem _)
  rw [← F.abs v,div_mul_eq_mul_div, ← e]
  rfl
 have finite {v} {w:FPlace F} (e:F.sub v = .finite w):
   v.abs ((b:Qbar)/x (F.sub v))=w.abs d/t.val w:=by
  rw [eq,e]
  change w.abs (_*_)=_
  have h:w.abs u=1:=le_antisymm (w.abs_le_one _) (calc
   1=w.abs u*w.abs (u⁻¹:(𝓞 F)ˣ):=by rw [← map_mul]; simp
   _≤_:=mul_le_of_le_one_right (w.abs.nonneg _) (w.abs_le_one _))
  rw [map_mul,h,mul_one,map_div₀]; rfl
 have infinite {v} {w:IPlace F} (e:F.sub v = .infinite w):
   log (v.abs ((b:Qbar)/x (F.sub v)))=score (i w)+log (i w u):=by
  rw [eq,e]
  change log ‖algebraMap F w.Completion _‖ = _
  rw [IPlace.norm_eq]
  change log (i w _)=_
  simp [score,log_mul,hd,t.ne]
 refine ⟨b,b.property,?_,fun v h ↦ ?_,fun v h ↦ ?_, ?_,fun v w hv hw ↦ ?_⟩
 · simp [b,hd]
 · obtain ⟨w,e⟩:=F.finite h
   rw [finite e,div_le_one (t.pos _)]
   exact (fit w).1
 · obtain ⟨w,e⟩:=F.finite h
   rw [finite e,le_div_iff₀ (t.pos _),show (D:Qbar)=((D:F):Qbar) by simp,F.abs v,e]
   exact low w
 · rintro v ⟨w,hw,e⟩
   rw [finite e,(fit _).2 hw,div_self (t.pos _).ne']
 · obtain ⟨v',e⟩:=F.infinite hv
   obtain ⟨w',g⟩:=F.infinite hw
   rw [infinite e,infinite g]
   exact hu ..
lemma Gauge.bound {S:Finset (FPlace F)} {D:ℕ} {K:ℝ} {x:Place F → Qbar} {d:Qbar}
  (h:Gauge S D K x d) (pos:0<D) (ne : ∀ w,x w≠0)
  (p:Pole) (hp:p.IsPin) (g : ∀ v:AbsPlace,v.abs ((x (F.sub v))⁻¹)≤exp (p (.inl v)))
  (v:AbsPlace) (hv:v.IsArch):
  v.abs (d/x (F.sub v))≤exp (p.width+(K+log D)):=by
 let score (w:AbsPlace):=log (w.abs (d/x (F.sub w)))
 let a:=score v-(K+log D)
 have e:growth D+a•H≤growth d+p:=by
  rintro (w|w)
  · apply le_trans (b:=score w)
    · rw [add_apply,growth_inl,Pole.smul_apply,H_inl]
      split
      · rw [mul_one,AbsPlace.IsArch.abs_natCast ‹_›]
        have : score v ≤ score w + K := h.arch _ _ hv ‹_›
        unfold a
        linarith
      · rw [mul_zero,add_zero]
        exact Real.log_le_log (w.abs.pos (by exact_mod_cast pos.ne')) (h.lower _ ‹_›)
    · rw [add_apply,growth_inl]
      unfold score
      rw [div_eq_mul_inv,map_mul,log_mul (w.abs.pos h.ne).ne'
       (w.abs.pos (inv_ne_zero (ne _))).ne']
      exact add_le_add le_rfl ((log_le_iff_le_exp (w.abs.pos (inv_ne_zero (ne _)))).mpr (g w))
  · rw [((isPin_growth _).add (isPin_H.smul _)) w,((isPin_growth _).add hp) w]
 rw [← log_le_iff_le_exp (v.abs.pos (div_ne_zero h.ne (ne _))), ← sub_le_iff_le_add]
 change a≤_
 simpa using width_le_width e
end
section
open Matrix Real Pole
open scoped Classical
private lemma recur {I X:Type} {r:I → I → Prop} (wr:WellFounded r)
  (P : ∀ i,(∀ j,r j i → X) → X → Prop)
  (step : ∀ i f, ∃ x,P i f x) : ∃ f:I → X, ∀ i,P i (fun j _ ↦ f j) (f i):=by
 choose next h using step
 refine ⟨wr.fix next,fun i ↦ ?_⟩
 conv => rhs; rw [WellFounded.fix_eq]
 exact h _ _
variable {I:Type} [Fintype I] {key:I → ℕ}
variable {F:Shire} {r:ℝ}
lemma Lower.mul {A B:Matrix I I Qbar} (h:Lower key A) (g:Lower key B):
  Lower key (A*B):=by
 intro i j hij
 rw [Matrix.mul_apply]
 refine Finset.sum_eq_zero fun k _ ↦ ?_
 rcases lt_or_ge (key i) (key k) with hi|hi
 · rw [h _ _ hi,zero_mul]
 · rw [g _ _ (hi.trans_lt hij),mul_zero]
lemma Lower.mul_diag {A B:Matrix I I Qbar} (h:Lower key A) (g:Lower key B)
  (hk:Function.Injective key) (i):(A*B) i i=A i i*B i i:=by
 rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
 intro k _ hn
 rcases lt_or_gt_of_ne (hk.ne hn) with e|e
 · rw [g _ _ e,mul_zero]
 · rw [h _ _ e,zero_mul]
structure Shear (key:I → ℕ) (r:ℝ) (v:AbsPlace) (W:Matrix I I Qbar):Prop where
 low:Lower key W
 diag (i):W i i=1
 bound (i j):v.abs (W i j)≤exp (r*H (.inl v))
lemma glue (hr:0≤r) (round:Round F r) (hk:Function.Injective key)
  (V:Place F → Matrix I I Qbar) (fin:(Set.range V).Finite) (aboveData : ∀ w,Defined F.K (V w))
  (low : ∀ w,Lower key (V w)) (d:I → Qbar) (diag : ∀ w j,V w j j=d j)
  (ne : ∀ i,d i≠0):
  ∃ U:Matrix I I Qbar,Defined F.K U∧Lower key U∧(∀ i,U i i=d i) ∧
   ∀ v:AbsPlace, ∃ W,Shear key r v W∧W*V (F.sub v)=U:=by
 let w₀:Place F := .finite Classical.ofNonempty
 have mem (i):d i∈F.K:=diag w₀ i ▸ aboveData w₀ i i
 let X:={x:Matrix I I Qbar → Qbar // ∀ w,x (V w)∈F.K}
 let tail j (f : ∀ k,key j<key k → X) m:=
  ∑ k,if h:key j<key k then (f k h).1 m*m k j else 0
 let P i j (f : ∀ k,key j<key k → X) (x:X):=
  (∀ w,key i<key j → x.1 (V w)=0)∧(∀ w,i=j → x.1 (V w)=1) ∧
  (∀ v:AbsPlace,v.abs (x.1 (V (F.sub v)))≤exp (r*H (.inl v))) ∧
  (key j<key i → ∃ a, ∀ w,x.1 (V w)*d j+tail j f (V w)=a)
 have step (i j f) : ∃ x,P i j f x:=by
  by_cases h:key j<key i
  · let cost m:=tail j f m/d j
    have hc w:cost (V w)∈F.K:=by
     refine div_mem (sum_mem fun k _ ↦ ?_) (mem _)
     split
     · exact mul_mem ((f k ‹_›).2 _) (aboveData ..)
     · exact zero_mem _
    obtain ⟨c,hc',b⟩:=round _ (finite_comp fin cost) hc
    refine ⟨⟨fun m ↦ c-cost m,fun w ↦ sub_mem hc' (hc _)⟩,fun _ e ↦ (asymm h e).elim,
     fun _ e ↦ (h.ne (congrArg _ e.symm)).elim,b,fun _ ↦ ⟨c*d j,fun w ↦ ?_⟩⟩
    change (c-_/d j)*_+_=_
    rw [sub_mul,div_mul_cancel₀ _ (ne _),sub_add_cancel]
  by_cases e:i=j
  · subst j
    exact ⟨⟨fun _ ↦ 1,fun _ ↦ one_mem _⟩,fun _ g ↦ (h g).elim,fun _ _ ↦ rfl,
     fun v ↦ (v.abs.map_one).trans_le (one_le_exp (mul_nonneg hr (H_nonneg _))),
     fun g ↦ (h g).elim⟩
  exact ⟨⟨fun _ ↦ 0,fun _ ↦ zero_mem _⟩,fun _ _ ↦ rfl,fun _ g ↦ (e g).elim,
   fun v ↦ (v.abs.map_zero).trans_le (exp_nonneg _),fun g ↦ (h g).elim⟩
 have wf:WellFounded (fun i j ↦ key j<key i):=
  @Finite.wellFounded_of_trans_of_irrefl _ _ _ ⟨fun _ _ _ h g ↦ lt_trans g h⟩ ⟨fun _ ↦ lt_irrefl _⟩
 choose f hf using (fun i ↦ recur wf (P i) (step i))
 let W w:Matrix I I Qbar:=of fun i j ↦ (f i j).1 (V w)
 have lw w:Lower key (W w):=fun i j ↦ (hf i j).1 w
 have dw w i:W w i i=1:=(hf i i).2.1 w rfl
 have l w:=(lw w).mul (low w)
 have g w i:(W w*V w) i i=d i:=by rw [(lw w).mul_diag (low w) hk,dw,one_mul,diag]
 have ow:Defined F.K (W w₀):=fun i j ↦ (f i j).2 _
 refine ⟨_,ow.mul (aboveData w₀),l _,g _,fun v ↦ ⟨_,⟨lw _,dw _,fun i j ↦ (hf i j).2.2.1 v⟩,?_⟩⟩
 ext i j
 rcases lt_trichotomy (key i) (key j) with h | h | h
 · rw [l _ _ _ h,l _ _ _ h]
 · rw [hk h,g,g]
 obtain ⟨a,ha⟩:=(hf i j).2.2.2 h
 have ha' w:(W w*V w) i j=a:=by
  rw [Matrix.mul_apply, ← ha w, ← diag w j, ← sub_eq_iff_eq_add,
    show (f i j).1 (V w)=W w i j from rfl]
  unfold tail
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro k _ ne
    split
    · exact sub_self _
    · rw [low _ _ _ (lt_of_le_of_ne (le_of_not_gt ‹_›) (hk.ne ne)),mul_zero,sub_self]
 rw [ha',ha']
end
section
open Matrix Real
open scoped Classical
variable {I:Type} [DecidableEq I] [Fintype I]
variable {F:Shire}
structure Robust (S:Finset (FPlace F)) (D:ℕ) (J:Matrix I I Qbar):Prop where
 aboveData:Defined F.K J
 ne:J.det≠0
 whole (v:AbsPlace) (hv : ¬v.IsArch):Whole v J
 denominator (v:AbsPlace) (hv : ¬v.IsArch):Whole v ((D:Qbar)•J⁻¹)
 unit (v:AbsPlace) (t:Target S v):v.abs J.det=1
def rowFee (A:Matrix I I Qbar) (key:I → ℕ) (i:I) (b:ℝ):Prop:=
 ∃ p:Pole,p.IsPin∧p.width≤b ∧
  ∀ (v:AbsPlace) (c),(∀ j,v.abs (c j)≤1) →
   (∀ j,key j<key i → (A *ᵥ c) j=0) → v.abs ((A *ᵥ c) i)≤exp (p (.inl v))
structure Temper (S:Finset (FPlace F)) (D:ℕ) (R:ℝ)
  (A:Matrix I I Qbar) (key:I → ℕ) (J:Matrix I I Qbar):Prop
  extends Robust S D J where
 lower : ∃ U,Lower key U∧J=U*A
 bound (i j:I) (b:ℝ) (fees : ∀ k,key k≤key i → rowFee A key k b)
  (v:AbsPlace) (hv:v.IsArch):
  v.abs (J i j)≤exp (b+R+log (Fintype.card I))
private lemma finite_ratio {S:Finset (FPlace F)} {v:AbsPlace} (hv : ¬v.IsArch)
  {key:I → ℕ} (hk:Function.Injective key)
  {A T W:Matrix I I Qbar} (ht:Settle A key F (F.sub v) T) {r}
  (hw:Shear key r v W) {D:ℕ} (pos:0<D)
  {f:I → Qbar} (lo : ∀ i,v.abs D≤v.abs (f i)) (hi : ∀ i,v.abs (f i)≤1)
  (un:Target S v → ∀ i,v.abs (f i)=1):
  let J:=W*(diagonal f*(T*A))
  Whole v J∧Whole v ((D:Qbar)•J⁻¹)∧(Target S v → v.abs J.det=1):=by
 have wt:=ht.whole
 have dt:=ht.det hk hv
 have ww:Whole v W:=fun i j ↦ by simpa [Pole.H_inl,hv] using hw.bound i j
 have dw:v.abs W.det=1:=by simp [hw.low.det hk,hw.diag]
 have p i:0<v.abs (f i):=(v.abs.pos (by exact_mod_cast pos.ne')).trans_le (lo i)
 refine ⟨ww.mul (Whole.mul (fun i j ↦ ?_) wt hv) hv, ?_,fun t ↦ ?_⟩
 · rw [diagonal_apply]; split
   · exact hi _
   · simp
 · rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev, ← Matrix.smul_mul, ← Matrix.mul_smul]
   refine ((wt.inv hv dt).mul ?_ hv).mul (ww.inv hv dw) hv
   have e:(diagonal f)⁻¹=diagonal f⁻¹:=by
    apply inv_eq_right_inv
    ext i j
    by_cases h:i=j
    · subst i
      simp [v.abs.pos_iff.mp (p j),Matrix.one_apply]
    · simp [h,Matrix.one_apply]
   intro i j
   rw [e,Matrix.smul_apply,smul_eq_mul,diagonal_apply]
   split
   · rw [Pi.inv_apply, ← div_eq_mul_inv,map_div₀,div_le_one (p _)]
     exact lo _
   · simp
 · rw [det_mul,det_mul,map_mul,map_mul,dw,dt,det_diagonal,map_prod]
   simp [un t]
lemma temper (S:Finset (FPlace F)):
  ∃ D:ℕ,0<D ∧ ∃ R:ℝ,
  ∀ {I:Type} [DecidableEq I] [Fintype I] (A:Matrix I I Qbar) (key:I → ℕ),
  Defined F.K A → A.det≠0 → Function.Injective key → ∃ J,Temper S D R A key J:=by
 obtain ⟨D,pos,K,cal⟩:=calibrate S
 obtain ⟨r,hr,round⟩:=round F
 refine ⟨D,pos,K+log D+r, ?_⟩
 intro I dec fin A key oa da hk
 obtain ⟨T,ft,ht⟩:=settle key oa da
 choose d gauge using fun i ↦ cal _ (finite_comp ft (fun M ↦ M i i))
  (fun w ↦ (ht w i).mem _) (fun w ↦ (ht w i).ne)
 let f w i:=d i/T w i i
 let V w:=diagonal (f w)*T w
 have ov w:Defined F.K (V w):=by
  intro i j; unfold V; rw [diagonal_mul]
  exact mul_mem (div_mem (gauge _).mem ((ht w i).mem _)) ((ht w i).mem _)
 have lv w:Lower key (V w):=by
  intro i j e; unfold V; rw [diagonal_mul,(ht w i).low _ e,mul_zero]
 have dv w i:V w i i=d i:=by simp [V,f,(ht w i).ne]
 have nd i:=(gauge i).ne
 obtain ⟨U,ou,lu,du,h⟩:=glue hr round hk V
  (finite_comp ft (fun M ↦ diagonal (fun i ↦ d i/M i i)*M)) ov lv d dv nd
 let J:=U*A
 have e (v:AbsPlace) : ∃ W,Shear key r v W ∧
   J=W*(diagonal (f (F.sub v))*(T (F.sub v)*A)):=by
  obtain ⟨W,hw,ew⟩:=h v
  exact ⟨W,hw,by unfold J; rw [← ew]; simp [V,mul_assoc]⟩
 have ff (v:AbsPlace) (hv : ¬v.IsArch):
   Whole v J∧Whole v ((D:Qbar)•J⁻¹)∧(Target S v → v.abs J.det=1):=by
  obtain ⟨W,hw,ew⟩:=e v
  rw [ew]
  exact finite_ratio hv hk (ht _) hw pos (fun i ↦ (gauge i).lower v hv)
   (fun i ↦ (gauge i).upper v hv) (fun t i ↦ (gauge i).tight v t)
 refine ⟨J,⟨ou.mul oa,?_,fun v hv ↦ (ff v hv).1,fun v hv ↦ (ff v hv).2.1,?_⟩,
  ⟨U,lu,rfl⟩,?_⟩
 · simp [J,lu.det hk,du,Finset.prod_eq_zero_iff,nd,da]
 · intro v t
   obtain ⟨w,_,ew⟩:=t
   exact (ff v (Shire.nonarch ew)).2.2 ⟨w,‹_›,ew⟩
 intro i j b fees v hv
 obtain ⟨W,hw,ew⟩:=e v
 have:Nonempty I:=⟨i⟩
 rw [ew,Matrix.mul_apply,exp_add,exp_log (by positivity),mul_comm,
  ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
 refine (v.abs.sum_le ..).trans (Finset.sum_le_sum fun k _ ↦ ?_)
 rcases lt_or_ge (key i) (key k) with gt | le
 · rw [hw.low _ _ gt,zero_mul,map_zero]; positivity
 obtain ⟨p,hp,bp,g⟩:=fees k le
 have low (w:AbsPlace):w.abs ((T (F.sub w) k k)⁻¹)≤exp (p (.inl w)):=by
  obtain ⟨c,bnd,van,lead⟩:=(ht _ k).pivot w rfl
  rw [← lead]
  exact g w c bnd van
 have bw:v.abs (W i k)≤exp r:=by simpa [Pole.H_inl,hv] using hw.bound i k
 rw [diagonal_mul,map_mul,map_mul, ← add_assoc b,add_comm _ r,exp_add]
 refine mul_le_mul bw ?_ (mul_nonneg (v.abs.nonneg _) (v.abs.nonneg _)) (exp_nonneg _)
 apply (mul_le_of_le_one_right (v.abs.nonneg _) ((ht _).whole k j)).trans
 exact ((gauge k).bound pos (fun w ↦ (ht w k).ne) p hp low v hv).trans
  (exp_le_exp.mpr (add_le_add bp le_rfl))
end
end CurveBSD.BSD.P2.Primary.Adapt
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Adapt
open Matrix Filter Real Grid Pencil Lens PowerSeries
open scoped Classical
variable {P:Pencil} {d:ℕ} {e:P.Lens}
def extract (a:e.View) (d:ℕ):Square P d:=
 of fun i m ↦ coeff (rung a.x.val i) (a.series d (P.uMon m.1))
lemma extract_read (a:e.View) (i) (c:Row P d):
  (extract a d *ᵥ c) i=coeff (rung a.x.val i) (a.series d (assemble P d c)):=by
 rw [assemble_eq_sum,map_sum,map_sum]
 exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul,map_smul,smul_eq_mul,mul_comm]; rfl
lemma extract_flag (a:e.View) (d):Flag a.x.val (extract a d):=by
 refine ⟨fun r c ↦ ?_⟩
 simp only [extract_read]
 constructor
 · intro h i hi
   exact coeff_of_lt_order _ (by rw [a.order]; exact (Nat.cast_lt.mpr hi).trans_le h)
 · intro h
   by_contra hv
   have hc:c≠0:=fun e ↦ hv (by simp [van_iff,e])
   obtain ⟨j,hj,he⟩:=has_hit (x:=a.x.val) hc
   obtain ⟨i,rfl⟩:=(mem_hits.mp hj).exists_rung
   rw [van,he,Nat.cast_le,not_le] at hv
   exact (order_eq_nat.mp ((a.order ..).trans he)).1 (h i hv)
def home (x:P.Point):IntermediateField ℚ Qbar:=
 IntermediateField.adjoin ℚ (Set.range fun ij:P.Ray×P.Ray ↦
  P.embeddingVec x ij.1/P.embeddingVec x ij.2)
lemma home_le {x:P.Point} {L:Level} (h:P.Based x L):
  home x≤L.toIntermediateField:=
 IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr
  (fun _ ↦ div_mem (h.embeddingVec _) (h.embeddingVec _)))
lemma coord_home (x:P.Point) (v:AbsPlace) (i):P.coord v x i∈home x:=by
 obtain ⟨j,hj⟩:=P.coord_one v x
 apply IntermediateField.subset_adjoin
 refine ⟨(i,j),?_⟩
 dsimp
 rw [P.embedding_coord v,P.embedding_coord v,hj,mul_one]
 exact mul_div_cancel_left₀ _ (pow_ne_zero _ (P.normalizer_ne v x))
private def Prepared (x:P.Point) (K:IntermediateField ℚ Qbar) (q:Pole):=
 ∀ v:AbsPlace, ∃ (e:P.Lens) (a:e.View),
  a.x.val=x∧e.Normal a.x v∧a.Valid v (q (.inl v)) K
private lemma prepare_prices (full:P.IsFull):
  ∃ (q:Pole),q.IsPin∧0≤q.width ∧ ∃ E:Level,
   ∀ x:P.Point, ∀ K≥E.toIntermediateField⊔home x,Prepared x K q:=by
 let g:=fun e:P.Lens ↦ (guide e full).some
 obtain ⟨q,nq,h⟩:=sharp g
 obtain ⟨E,hE⟩:=h.exists
 refine ⟨q.pin,q.isPin_pin,Pole.width_nonneg (Pole.pin_nonneg nq),E,
  fun x K hk v ↦ ?_⟩
 obtain ⟨e,hx,norm⟩:=exists_normal v x
 obtain ⟨i,hi⟩:=(g e).pick ⟨x,hx⟩ v
 let a:e.View:=⟨⟨x,hx⟩,i,(g e).regular full hi.1⟩
 refine ⟨e,a,rfl,norm,hE K (le_sup_left.trans hk) e a v (fun j ↦ ?_) norm hi⟩
 rw [(show e.Normal a.x v from norm).c_eq]
 exact hk ((show home x≤_ from le_sup_right) (coord_home x v j))
open Pole (H isPin_H)
private def localCost (d j:ℕ) (q:Pole) (δ:ℝ):=
 q+(j:ℝ)•(q-log δ•H)+(d:ℝ)•(δ•H)
private def fiber (x:P.Point) (d j:ℕ):=
 (d:ℝ)•P.baseGrow x+(j:ℝ)•P.beta x
def logRank (P:Pencil) (d:ℕ):=log (Fintype.card (P.HMon d))
variable {x:P.Point} {q:Pole} {K:IntermediateField ℚ Qbar} {δ:ℝ}
private lemma intrinsic (hp:Prepared x K q) (hδ:δ∈Set.Ioc (0:ℝ) 1)
  (v:AbsPlace) (i:P.HMon d) (c:Row P d)
  (b : ∀ m,v.abs (c m)≤1) (hc:van x (rung x i) c):
  let j:=rung x i
  v.abs (P.uJet x j (assemble P d c)) ≤
   exp ((fiber x d j+(localCost d j q δ+logRank P d•H)) (.inl v)):=by
 obtain ⟨e,a,rfl,h,ha⟩:=hp v
 intro j
 rw [a.lead d _ j hc,map_mul,Pole.add_apply,exp_add]
 refine mul_le_mul ?_ ?_ (v.abs.nonneg _) (exp_nonneg _)
 · rw [View.factor,map_mul,map_pow,map_pow,fiber,Pole.add_apply,Pole.smul_apply,Pole.smul_apply,
    P.baseGrow_inl,← h,exp_add,exp_nat_mul,exp_nat_mul,exp_log (v.abs.pos (e.ne_scale _))]
   exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (v.abs.nonneg _) (h.deriv_le _) _) (pow_nonneg (v.abs.nonneg _) _)
 have bound (m):
   v.abs (extract a d i m*c m)≤exp (localCost d j q δ (.inl v)):=by
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.abs.nonneg _) (b m)).trans ?_
  simpa [extract,localCost,j,add_assoc] using (ha δ hδ d j m).2
 rw [← extract_read]
 rw [Pole.add_apply,Pole.smul_apply,Pole.H_inl]
 split
 · have:Nonempty (P.HMon d):=⟨i⟩
   rw [mul_one,exp_add,logRank,exp_log (by positivity),mul_comm,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
   exact (v.abs.sum_le ..).trans (Finset.sum_le_sum fun m _ ↦ bound m)
 · rw [mul_zero,add_zero]
   exact AbsPlace.abs_sum_le_of_not_isArch ‹_› (exp_nonneg _) fun m _ ↦ bound m
def principal (x:P.Point) (C:ℝ) (d:ℕ) (t δ:ℝ):=
 (d:ℝ)*P.deg*P.ht x+t*((P.omegaHt x)⁺ + C-log δ)+(d:ℝ)*δ
private lemma fee (a:e.View) (pin:q.IsPin) (nq:0≤q.width)
  (hp:Prepared a.x.val K q) (hδ:δ∈Set.Ioc (0:ℝ) 1)
  (i:P.HMon d) {t:ℝ} (hi:rung a.x.val i≤t):
  rowFee (extract a d) (rung a.x.val) i
   (principal a.x.val q.width d t δ+logRank P d+q.width):=by
 let x:=a.x.val
 let j:=rung x i
 refine ⟨fiber x d j+(localCost d j q δ+logRank P d•H)-Pole.growth (a.factor d j),
  ?_,?_,fun v c b hc ↦ ?_⟩
 · have f:(fiber x d j).IsPin:=
    ((P.baseGrow_pin x).smul _).add ((P.pin_beta x).smul _)
   have g:(localCost d j q δ).IsPin:=
    (pin.add ((pin.sub (isPin_H.smul _)).smul _)).add ((isPin_H.smul _).smul _)
   exact (f.add (g.add (isPin_H.smul _))).sub (Pole.isPin_growth _)
 · have u:(j:ℝ)*(P.omegaHt x+q.width-log δ) ≤
     t*((P.omegaHt x)⁺ + q.width-log δ):=by
    have:0≤(P.omegaHt x)⁺ + q.width-log δ:=
     sub_nonneg.mpr ((log_nonpos hδ.1.le hδ.2).trans (add_nonneg (posPart_nonneg _) nq))
    refine (mul_le_mul_of_nonneg_left
     (sub_le_sub_right (add_le_add (le_posPart _) le_rfl) _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hi this)
   simp [fiber,localCost,principal,P.baseGrow_width]
   rw [← omegaHt]
   linarith
 · have vc:=((extract_flag a d).ker ..).mpr hc
   rw [Pole.sub_apply,Pole.growth_inl,exp_sub,
    exp_log (v.abs.pos (a.factor_ne d j)),le_div_iff₀' (v.abs.pos (a.factor_ne d j)),
    extract_read, ← map_mul, ← a.lead d _ _ vc]
   exact intrinsic hp hδ v i c b vc
structure Engraved (x:P.Point) (C:ℝ) {F:Shire} (S:Finset (FPlace F))
  (D:ℕ) (R:ℝ) (J:Square P d):Prop extends Robust S D J,Flag x J where
 price (i m:P.HMon d) (v:AbsPlace) (hv:v.IsArch)
   (t:ℝ) (hi:rung x i≤t) (δ:ℝ) (hδ:δ∈Set.Ioc (0:ℝ) 1):
   v.abs (J i m)≤exp (principal x C d t δ+2*logRank P d+R)
structure Etalon (P:Pencil) (E:Level) (C:ℝ):Prop where
 nonneg:0≤C
 engrave (F:Shire) (S:Finset (FPlace F)):
  ∃ (D:ℕ) (R:ℝ),0<D ∧ ∀ x:P.Point,
   E.toIntermediateField⊔home x≤F.K →
   ∀ d, ∃ J:Square P d,Engraved x C S D R J
lemma prices (full:P.IsFull) : ∃ E C,Etalon P E C:=by
 obtain ⟨q,pin,nq,E,hp⟩:=prepare_prices full
 refine ⟨E,q.width,nq,fun F S ↦ ?_⟩
 obtain ⟨D,pos,R,burn⟩:=temper S
 refine ⟨D,q.width+R,pos,fun x hk d ↦ ?_⟩
 specialize hp x F.K hk
 obtain ⟨e,a,rfl,_,ha⟩:=hp Classical.ofNonempty
 have base:Defined F.K (extract a d):=
  fun _ m ↦ (ha 1 ⟨zero_lt_one,le_rfl⟩ d _ m).1
 obtain ⟨J,hJ⟩:=burn _ _ base (extract_flag a d).ne (rung_injective a.x.val)
 refine ⟨J,hJ.toRobust,?_,?_⟩
 · obtain ⟨U,hU,rfl⟩:=hJ.lower
   exact (extract_flag a d).change hU hJ.ne
 · intro i m v hv t hi δ hδ
   have p:=hJ.bound i m _ (fun j le ↦ fee a pin nq hp hδ j ((Nat.cast_le.mpr le).trans hi)) v hv
   exact p.trans (le_of_eq (by unfold logRank; ring_nf))
end CurveBSD.BSD.P2.Primary.Adapt
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits BSD.SharedCat
universe v u w
namespace BSD.H2.Pred
variable {L:Type u} [Category.{v} L] [Preadditive L]
 {X:L → Type w} [∀ A,PartialOrder (X A)] [∀ A,BoundedOrder (X A)]
 {P:Pred X}
 {l : ∀ {A},X A → ℝ} {hb:P.Bounded}
open Piece
variable {C:Type*} [SmallCategory C] [Abelian C] [Length C]
structure Represent (l : ∀ {A},X A → ℝ) (J:Piece hb ⥤ C):Prop where
 ranked:P.Ranked l
 len_obj (S):len (J.obj S)=l S.x
 spans {Y S} (f:Y ⟶ J.obj S):
  ∃ (T:Piece hb) (p:J.obj T ⟶ Y) (g:T ⟶ S),Epi p∧p ≫ f=J.map g
namespace Represent
variable [HasFiniteLimits (Piece hb)]
 {J:Piece hb ⥤ C} [PreservesFiniteLimits J] [J.Additive]
 (h:Represent l J) {S T:Piece hb} {A B:L}
include h
lemma rk_hom {f hf} {i:X T.A} (hi:P.Push S.x f i):
  rk (J.map (S.hom T f hf))=l i:=by
 have he:=len_kernel_add_rk (J.map (S.hom T f hf))
 rw [← len_iso (PreservesKernel.iso J _),h.len_obj,h.len_obj,
  h.ranked.rank_nullity hf hi] at he
 exact add_left_cancel he
lemma epi_iff {f hf}:
  Epi (J.map (S.hom T f hf)) ↔ P.Push S.x f T.x:=by
 rw [← rk_eq_len_target_iff,h.len_obj]
 refine ⟨fun he => ?_,h.rk_hom⟩
 obtain ⟨_,i,hi,_⟩:=h.ranked.sorts S.x f ⊥
 have hi:=hi.push hb
 rw [h.rk_hom hi] at he
 rcases (hi.le_iff.mpr hf).eq_or_lt with h' | h'
 · rwa [← h']
 · exact False.elim ((h.ranked.strictMono h').ne he)
private lemma carry_aux (f:S.A ⟶ T.A)
  {U:Piece hb} (a:U ⟶ S) (b:U ⟶ T)
  (w:a ≫ S.ι ≫ (whole hb).map f=b ≫ T.ι)
  (ha:Epi (J.map a)):P.carry S.x f T.x:=by
 obtain ⟨g,hg,rfl⟩:=hom_surj a
 obtain ⟨g',hg',rfl⟩:=hom_surj b
 simp only [ι,incl,whole,comp_hom,hom_eq,Category.comp_id,Category.id_comp] at w
 rw [h.epi_iff] at ha
 rw [ha]
 simpa using P.add (P.right w bot_le) hg'
lemma carry_of_factors (f:S.A ⟶ T.A) (g:J.obj S ⟶ J.obj T)
  (w:g ≫ J.map T.ι=J.map (S.ι ≫ (whole hb).map f)):
  P.carry S.x f T.x:=by
 have pb:=IsPullback.of_hasPullback (S.ι ≫ (whole hb).map f) T.ι
 obtain ⟨_,ha,_⟩:=(pb.map J).exists_lift (𝟙 _) g (by rw [w,Category.id_comp])
 exact h.carry_aux _ _ _ pb.w (epi_of_epi_fac ha)
lemma carry_iff {f:S.A ⟶ T.A}:
  P.carry S.x f T.x ↔
   (Subobject.mk (J.map S.ι)).push (J.map ((whole hb).map f)) ≤
   Subobject.mk (J.map T.ι):=by
 rw [← imageSubobject_mono (J.map S.ι), ← Subobject.image_comp, ← J.map_comp]
 constructor
 · intro hf
   refine imageSubobject_le_mk _ _ (J.map (S.hom T f hf)) ?_
   rw [← J.map_comp,hom_ι]
 · intro hf
   exact h.carry_of_factors f (factorThruImageSubobject _ ≫ Subobject.ofLEMk _ _ hf) (by simp)
def embed (h:Represent l J) (A:L):
  X A ↪o Subobject (J.obj ((whole hb).obj A)):=
 OrderEmbedding.ofMapLEIff (fun x => Subobject.mk (J.map (of hb x).ι)) (by
  intro x y
  simpa [Piece.of] using
   (h.carry_iff (S:=of hb x) (T:=of hb y) (f:=𝟙 A)).symm)
lemma size_embed (x:X A):size (h.embed A x)=l x:=
 (size_mk _).trans (h.len_obj _)
lemma surjective (A:L):Function.Surjective (h.embed A):=by
 intro M
 obtain ⟨S,p,g,_,hw⟩:=h.spans M.arrow
 obtain ⟨f,hf,rfl⟩:=hom_surj g
 change S.A ⟶ A at f
 obtain ⟨_,i,hi,_⟩:=h.ranked.sorts S.x f ⊥
 have hi:=hi.push hb
 let a:=S.hom (of hb i) f hi.carry
 have w:p ≫ M.arrow=J.map a ≫ J.map (of hb i).ι:=by
  rw [hw, ← J.map_comp,show a=S.hom _ _ _ from rfl,hom_ι]
  simp only [ι,incl,whole,comp_hom]
  exact J.congr_map (hom_congr (Category.id_comp _).symm)
 have:Epi (J.map a):=h.epi_iff.mpr hi
 refine ⟨i, ?_⟩
 change Subobject.mk (J.map (of hb i).ι)=M
 rw [← imageSubobject_mono, ← Subobject.image_comp_epi (J.map a),
  ← w,Subobject.image_comp_epi,imageSubobject_mono,Subobject.mk_arrow]
def chart (h:Represent l J):P.Chart (whole hb ⋙ J) where
 sub := .ofSurjective _ (h.surjective _)
 carry_iff {_ _ x _ y}:=h.carry_iff (S:=of hb x) (T:=of hb y)
omit [HasFiniteLimits (Piece hb)] [PreservesFiniteLimits J] [J.Additive] in
lemma exists_epi [Nonempty L] (Y:C) : ∃ (S:Piece hb) (p:J.obj S ⟶ Y),Epi p:=by
 obtain ⟨_,p,_,hp,_⟩:=h.spans (0:Y ⟶ J.obj ((whole hb).obj (Classical.arbitrary L)))
 exact ⟨_,p,hp⟩
def model [Nonempty L] (h:Represent l J):P.Model l where
 C:=C
 F:=whole hb ⋙ J
 chart:=h.chart
 size_sub x:=h.size_embed x
 generates Y:=by
  obtain ⟨S,p,hp⟩:=h.exists_epi Y
  exact ⟨_,_,J.map S.ι,p,inferInstanceAs (Mono (J.map S.ι)),hp⟩
end Represent
namespace Ranked
variable [HasFiniteLimits (Piece hb)] [HasFiniteBiproducts (Piece hb)]
lemma represent_fp (hr:P.Ranked l) (Q:FP (Piece hb) ⥤ C)
  [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] [Q.EssSurj]
  (hq:Q.SubobjectSurjective)
  (hl : ∀ S,len (Q.obj ((FP.y _).obj S))=l S.x):
  Represent l (FP.y _ ⋙ Q) where
 ranked:=hr
 len_obj:=hl
 spans {Y S} f:=by
  change Y ⟶ Q.obj ((FP.y _).obj S) at f
  let e:=Q.objObjPreimageIso Y
  obtain ⟨Z,s,g,_,hw⟩:=hq.exists_roof (e.hom ≫ f)
  obtain ⟨a,ha⟩:=(FP.y _).map_surjective (Z.π ≫ g)
  let p:=Q.map Z.π ≫ Q.map s ≫ e.hom
  refine ⟨_,p,a,inferInstanceAs (Epi p), ?_⟩
  change p ≫ f=Q.map ((FP.y _).map a)
  rw [ha,Q.map_comp, ← hw]
  simp only [p,Category.assoc]
noncomputable local instance projection2284L186p1:BsdAux.TypeOf (@HasBinaryBiproducts.of_hasBinaryProducts) := @HasBinaryBiproducts.of_hasBinaryProducts
lemma admissible (hr:P.Ranked l):
  FP.Admissible (fun S:Piece hb => l S.x) where
 iso:=hr.iso
 add _ _:=hr.add _ _
 kernel:=hr.kernel_bound
end Ranked
private lemma len_quotient {D:Type u} [Category.{v} D] [Abelian D] (L:Len D ℝ):
  ∃ (C:Type u) (_:Category.{max u v} C) (_:Abelian C) (_:Length C)
   (Q:D ⥤ C) (_:PreservesFiniteLimits Q) (_:PreservesFiniteColimits Q),
   Q.EssSurj∧Q.SubobjectSurjective ∧ ∀ S,len (Q.obj S)=L S:=
 ⟨_,_,_,Length.ofLen _ L.quotient_null_faithful,L.null.isoModSerre.Q,inferInstance,
  inferInstance,inferInstance,Serre.subobjectSurjective _,L.quotient_obj _ _⟩
lemma Ranked.realize_aux [Nonempty L] (hr:P.Ranked l) (hs:P.Sums):
  Nonempty (Model.{max u v w} P l):=by
 have:=hr.hasFiniteLimits (hb:=hr.toBounded) hs
 have:=Piece.hasFiniteBiproducts (hb:=hr.toBounded) hs
 have ha:=hr.admissible (hb:=hr.toBounded)
 obtain ⟨_,_,_,_,Q,_,_,_,hq,hl⟩:=len_quotient ha.len
 have h:=hr.represent_fp Q hq (fun S => (hl _).trans (ha.len_y S))
 have:=comp_preservesFiniteLimits (FP.y _) Q
 have:=Q.additive_of_preserves_binary_products
 exact ⟨h.model⟩
end BSD.H2.Pred
namespace BSD.SharedCat
open Filter Topology
private lemma complete_retract_aux {X Y:Type*} [UniformSpace X] [UniformSpace Y] [CompleteSpace Y]
  {f:X → Y} {g:Y → X} (hf:UniformContinuous f) (hg:Continuous g)
  (h:Function.LeftInverse g f):CompleteSpace X where
 complete {F} hF:=by
  obtain ⟨y,hy⟩:=CompleteSpace.complete (hF.map hf)
  have:map g (map f F)≤𝓝 (g y):=(map_mono hy).trans (hg.tendsto y)
  rw [map_map,h.id,map_id] at this
  exact ⟨_,this⟩
variable {C:Type*} [Category C] [Abelian C] [Length C] {A B:C}
lemma completeSpace_of_mono (f:A ⟶ B) [Mono f] [CompleteSpace (Subobject B)]:
  CompleteSpace (Subobject A):=
 complete_retract_aux (lipschitzWith_push f).uniformContinuous
  (lipschitzWith_pull f).continuous (Subobject.pull_push_of_mono f)
lemma completeSpace_of_epi (f:A ⟶ B) [Epi f] [CompleteSpace (Subobject A)]:
  CompleteSpace (Subobject B):=
 complete_retract_aux (lipschitzWith_pull f).uniformContinuous
  (lipschitzWith_push f).continuous (Subobject.push_pull_of_epi f)
lemma completeSpace_of_orderIso {X Y:Type*}
  [Lattice X] [MetricSpace X] [ContinuousInf X] [ContinuousSup X] [CompleteSpace X]
  [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  (e:X ≃o Y) (hc:Continuous (fun x => size (e x)))
  (hy : ∀ {ε:ℝ},0<ε → ∃ δ>0,
   ∀ x y:X,x≤y → size (e y)-size (e x)<δ → dist x y<ε):
  CompleteSpace Y:=by
 refine complete_retract_aux (f:=e.symm) (g:=e) ?_ ?_ e.apply_symm_apply
 · refine Metric.uniformContinuous_iff.mpr (fun ε he => ?_)
   obtain ⟨δ,hδ,h⟩:=hy (half_pos he)
   refine ⟨δ,hδ, ?_⟩
   intro a b hab
   rw [LengthLattice.dist_eq] at hab
   refine (dist_triangle _ (e.symm (a⊔b)) _).trans_lt ?_
   rw [dist_comm _ (e.symm b), ← add_halves ε]
   apply add_lt_add
   · refine h _ _ (e.symm.monotone le_sup_left) ?_
     simpa using (sub_le_sub_left (size_mono inf_le_left) _).trans_lt hab
   · refine h _ _ (e.symm.monotone le_sup_right) ?_
     simpa using (sub_le_sub_left (size_mono inf_le_right) _).trans_lt hab
 · refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
   simp only [LengthLattice.dist_eq, ← e.map_sup, ← e.map_inf]
   have:Continuous fun y => size (e (y⊔x))-size (e (y⊓x)):=
    (hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))
   simpa using this.tendsto x
end BSD.SharedCat
namespace BSD.H2.Pred
variable {L:Type u} [Category.{v} L] [Preadditive L]
lemma Model.complete_aux {X:L → Type w}
  [∀ A,Lattice (X A)] [∀ A,MetricSpace (X A)] [∀ A,CompleteSpace (X A)]
  [∀ A,ContinuousInf (X A)] [∀ A,ContinuousSup (X A)]
  {P:Pred X} {l : ∀ {A},X A → ℝ}
  (M:P.Model l) (h : ∀ A,Continuous (l (A:=A)))
  (hy : ∀ (A:L) {ε:ℝ},0<ε → ∃ δ>0,
   ∀ x y:X A,x≤y → l y-l x<δ → dist x y<ε):
  Length.Complete M.C:=by
 refine .of_completeSpace (fun Y => ?_)
 obtain ⟨A,Z,i,p,_,_⟩:=M.generates Y
 have:CompleteSpace (Subobject (M.F.obj A)):=by
  apply completeSpace_of_orderIso M.chart.sub
  · simp only [M.size_sub]
    exact h A
  · simp only [M.size_sub]
    exact @hy A
 have:=completeSpace_of_mono i
 exact completeSpace_of_epi p
end BSD.H2.Pred
end CurveBSD
end
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits BSD.SharedCat
universe t v u w
namespace BSD.H2.Pred
variable {L:Type u} [Category.{v} L] [Preadditive L]
lemma Ranked.realize [Nonempty L]
  {X:L → Type w} [∀ A,PartialOrder (X A)] [∀ A,BoundedOrder (X A)]
  {P:Pred X} {l : ∀ {A},X A → ℝ}
  (hr:P.Ranked l) (hs:P.Sums):
  Nonempty (Model.{max u v w} P l):=by
 exact hr.realize_aux hs
lemma Model.complete {X:L → Type w}
  [∀ A,Lattice (X A)] [∀ A,MetricSpace (X A)] [∀ A,CompleteSpace (X A)]
  [∀ A,ContinuousInf (X A)] [∀ A,ContinuousSup (X A)]
  {P:Pred X} {l : ∀ {A},X A → ℝ}
  (M:P.Model l) (h : ∀ A,Continuous (l (A:=A)))
  (hy : ∀ (A:L) {ε:ℝ},0<ε → ∃ δ>0,
   ∀ x y:X A,x≤y → l y-l x<δ → dist x y<ε):
  Length.Complete M.C:=by
 exact M.complete_aux h hy
end BSD.H2.Pred
end CurveBSD
end
noncomputable section
section
open CategoryTheory
namespace CurveBSD.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device
variable {G:Rig} {X:Raw G} {S:Allows G}
variable {A B C Z W T Z' W':G}
namespace Bud
lemma slots_sum (s:SumFrame A B C) (Z W:G):
  ((s.right Z).right W).mapIso ((s.right W).right Z)
   (slots A (β_ Z W)) (slots B (β_ Z W))=slots C (β_ Z W):=by
 apply SumFrame.mapIso_eq <;>
  simp [slots,SumFrame.right_inl,SumFrame.right_inr]
 all_goals
  refine Token.Generates.ext (.tensor (.tensor .atom .atom) .atom) ?_
  rintro ⟨⟨bxA,bxB⟩,bxC⟩
  simp
lemma shard_sum (s:SumFrame A B C) (D Z W:G):
  ((s.right Z).right (D ⊗ W)).mapIso ((s.right D).right (Z ⊗ W))
   (shuffle4 A Z D W) (shuffle4 B Z D W)=shuffle4 C Z D W:=by
 apply SumFrame.mapIso_eq <;>
  simp [SumFrame.right_inl,SumFrame.right_inr]
 all_goals
  refine Token.Generates.ext (.tensor (.tensor .atom .atom) (.tensor .atom .atom)) ?_
  rintro ⟨⟨bxA,bxB⟩,⟨bxC,bxD⟩⟩
  simp
variable (s:SumFrame A B C)
variable {u:Bud S X A} {v:Bud S X B} {w:Bud S X C}
variable {x:X.pt (A ⊗ Z)} {y:X.pt (B ⊗ Z)} {z:X.pt (C ⊗ Z)}
def blockKit (u:Bud S X A) (v:Bud S X B):=
 binary (fun Z => X.blk (s.right Z)) (by
  intro _ _ _ _ _ _ h k
  unfold Agree at *
  rw [Raw.blk_ten,Raw.blk_ten, ← slots_sum s,Raw.act_mapIso_blk,h,k]) u v
def block (u:Bud S X A) (v:Bud S X B):=(blockKit s u v).val
lemma Rep.block (h:u.Rep x) (k:v.Rep y):
  (u.block s v).Rep ((Raw.blk _ (s.right Z) x y)):=(blockKit ..).2 h k
def projKit (w:Bud S X C):=
 unary (fun Z => X.proj (s.right Z)) (by
  intro Z W x y h
  unfold Agree at *
  rw [← slots_sum s] at h
  have:=congrArg (X.proj ((s.right W).right Z)) h
  simpa using this) w
def proj (w:Bud S X C):=(projKit s w).val
lemma Rep.proj (h:w.Rep z):(w.proj s).Rep (X.proj (s.right Z) z):=
 (projKit ..).2 h
def restrKit (w:Bud S X C):=
 unary (fun Z => X.restr (s.right Z)) (by
  intro Z W x y h
  unfold Agree at *
  rw [← slots_sum s] at h
  have:=congrArg (X.restr ((s.right W).right Z)) h
  simpa using this) w
def restr (w:Bud S X C):=(restrKit s w).val
lemma Rep.restr (h:w.Rep z):(w.restr s).Rep (X.restr (s.right Z) z):=
 (restrKit ..).2 h
def raw (S:Allows G) (X:Raw G):Raw G where
 toDevice:=device S X
 zero A:=(inferInstance:Zero (Bud S X A))
 lattice A:=(inferInstance:Lattice (Bud S X A))
 shifted A:=(inferInstance:Shifted (Bud S X A))
 loose A:=(inferInstance:Loose (Bud S X A))
 based A:=(inferInstance:Based (Bud S X A))
 mass_eq _:=rfl
 act_zero:=act_zero
 act_sup:=act_sup
 act_shift:=act_shift
 ten_zero_zero:=join_zero
 sup_ten:=sup_join
 inf_ten:=inf_join
 shift_ten:=shift_join
 blk:=block
 proj:=proj
 restr:=restr
 blk_zero {A _ _} _:=
  ((zero_rep A).block _ (zero_rep A)).eq (zero_rep A) (Raw.blk_zero ..)
 blk_sup s u v w r:=by
  obtain ⟨_,_,_,_,_,a,b,c,d⟩:=four u v w r
  exact ((a.sup b).block s (c.sup d)).eq ((a.block s c).sup (b.block s d))
   (Raw.blk_sup ..)
 blk_inf s u v w r:=by
  obtain ⟨_,_,_,_,_,a,b,c,d⟩:=four u v w r
  exact ((a.inf b).block s (c.inf d)).eq ((a.block s c).inf (b.block s d))
   (Raw.blk_inf ..)
 blk_shift s t u v:=by
  obtain ⟨_,_,_,a,b⟩:=two u v
  exact ((a.shift t).block s (b.shift t)).eq ((a.block s b).shift t)
   (Raw.blk_shift ..)
 dist_blk_sq s u w v r:=by
  obtain ⟨_,_,_,_,_,a,b,c,d⟩:=four u v w r
  erw [(a.block s c).dist (b.block s d),a.dist b,c.dist d,Raw.dist_blk_sq]
  simp only [share_tensor_right]
 blk_swap s u v:=by
  obtain ⟨_,_,_,a,b⟩:=two u v
  exact (a.block s.swap b).eq (b.block s a) (X.blk_swap (s.right _) _ _)
 blk_assoc s l r u v w:=by
  obtain ⟨_,_,_,_,a,b,c⟩:=three u v w
  refine (a.block (s.assoc l r) (b.block r c)).eq ((a.block l b).block s c) ?_
  simp only [SumFrame.right,SumFrame.image_assoc]
  exact Raw.blk_assoc ..
 act_mapIso_blk s t e f u v:=by
  obtain ⟨Z,_,_,a,b⟩:=two u v
  refine ((a.block s b).act (s.mapIso t e f)).eq ((a.act e).block t (b.act f)) ?_
  have h:s.mapIso t e f ▷ᵢ Z =
    (s.right Z).mapIso (t.right Z) (e ▷ᵢ Z) (f ▷ᵢ Z):=
   (s.image_mapIso t e f (tensorRight Z)).symm
  rw [h,Raw.act_mapIso_blk]
 blk_ten s u v w:=by
  obtain ⟨_,_,_,_,a,b,c⟩:=three u v w
  refine ((a.block s b).join c).eq ((a.join c).block (s.right _) (b.join c)) ?_
  unfold shard
  rw [Raw.blk_ten, ← shard_sum s,Raw.act_mapIso_blk]
 shear_id s:=by
  intro u v h
  obtain ⟨Z,_,_,a,b⟩:=two u v
  refine ((a.block s b).act (s.shearIso _)).eq (a.block s b) ?_
  have e:s.shearIso (𝟙 _) ▷ᵢ Z=(s.right Z).shearIso (𝟙 _):=by
   have e:=s.map_shearIso (𝟙 _) (tensorRight Z)
   rw [(tensorRight Z).map_id] at e
   exact e
  rw [e]
  exact Raw.shear_id _ _ ((a.le b).mp h)
 le_upper s w:=by
  obtain ⟨Z,_,a⟩:=one w
  exact (a.le ((a.proj s).block s (a.proj s.swap))).mpr (X.le_upper (s.right Z) _)
 upper_le s w u:=by
  obtain ⟨Z,_,_,a,b⟩:=two w u
  exact (((a.proj s).block s (a.proj s.swap)).le (a.sup (b.block s (a.proj s.swap)))).mpr
   (X.upper_le (s.right Z) ..)
 lower_le s w:=by
  obtain ⟨Z,_,a⟩:=one w
  exact (((a.restr s.swap).block s (a.restr s)).le a).mpr (X.lower_le (s.right Z) _)
 le_lower s w u:=by
  obtain ⟨Z,_,_,a,b⟩:=two w u
  exact ((a.inf ((a.restr s.swap).block s b)).le ((a.restr s.swap).block s (a.restr s))).mpr
   (X.le_lower (s.right Z) ..)
def embedding (S:Allows G) (X:Raw G):X.Embedding (raw S X) (𝟭 _) 1 where
 pos:=zero_lt_one
 map:=plant S
 dist_map {A} x y:=((plant_rep S x A).dist (plant_rep S y A)).trans (by simp)
 map_zero _:=rfl
 map_sup {A} x y:=(plant_rep S _ A).eq ((plant_rep ..).sup (plant_rep ..)) (X.sup_ten ..)
 map_inf {A} x y:=(plant_rep S _ A).eq ((plant_rep ..).inf (plant_rep ..)) (X.inf_ten ..)
 map_shift {A} t x:=by
  rw [one_mul]
  exact (plant_rep S _ A).eq ((plant_rep ..).shift _) (X.shift_ten ..)
 map_act {A _} e x:=(plant_rep S _ A).eq ((plant_rep ..).act e) (by simp)
 map_ten x y:=(plant_join ..).trans (((raw S X).act_refl _).symm)
 map_blk {A _ _} s x y:=
  (plant_rep S _ A).eq ((plant_rep ..).block s (plant_rep ..)) (X.blk_ten ..)
end Bud
structure Growth (S:Allows G) (X Y:Raw G) where
 base:X.Embedding Y (𝟭 _) 1
 owns_base {A:G} (u:Y.pt A):
  ∃ Z,S.ok Z ∧ ∃ x:X.pt (A ⊗ Z),(Device.ten _ u (0:Y.pt Z))=base.map x
 descends_base {Z:G} (ok:S.ok Z) {A:G} {x:X.pt (A ⊗ Z)}:
  Agree x x → ∃ u:Y.pt A,(Device.ten _ u (0:Y.pt Z))=base.map x
namespace Growth
variable {Y:Raw G} (g:Growth S X Y)
def map (x:X.pt A):Y.pt A:=g.base.map x
@[simp] lemma map_ten (x:X.pt A) (y:X.pt B):
  g.map ((Device.ten _ x y))=(Device.ten _ (g.map x) (g.map y)):=
 (g.base.map_ten ..).trans (Y.act_refl _)
@[simp] lemma map_act (e:A ≅ B) (x:X.pt A):
  g.map ((Device.act _ e x))=(Device.act _ e (g.map x)):=
 g.base.map_act ..
@[simp] lemma map_zero (A:G):g.map (0:X.pt A)=0:=g.base.map_zero _
@[simp] lemma map_sup (x y:X.pt A):
  g.map (x⊔y)=g.map x⊔g.map y:=
 g.base.map_sup ..
@[simp] lemma map_inf (x y:X.pt A):
  g.map (x⊓y)=g.map x⊓g.map y:=
 g.base.map_inf ..
@[simp] lemma map_shift (t:ℝ) (x:X.pt A):
  g.map (shift t x)=shift t (g.map x):=
 (g.base.map_shift ..).trans (by rw [one_mul]; rfl)
@[simp] lemma dist_map (x y:X.pt A):dist (g.map x) (g.map y)=dist x y:=
 (g.base.dist_map ..).trans (one_mul _)
@[simp] lemma vol_map (x:X.pt A):vol (g.map x)=vol x:=
 (g.base.vol_map ..).trans (one_mul _)
@[simp] lemma map_blk (s:SumFrame A B C) (x y):g.map (Raw.blk _ s x y)=(Raw.blk _ s (g.map x) (g.map y)):=
 g.base.map_blk ..
@[simp] lemma map_inj (x y:X.pt A):g.map x=g.map y ↔ x=y:=
 g.base.map_inj ..
@[simp] lemma agree_map (x:X.pt (A ⊗ Z)) (y:X.pt (A ⊗ W)):
  Agree (g.map x) (g.map y) ↔ Agree x y:=by
 unfold Agree
 rw [← g.map_inj ((Device.act _ _ (((Device.ten _ x _)))))]
 simp
lemma owns (u:Y.pt A):
  ∃ Z,S.ok Z ∧ ∃ x:X.pt (A ⊗ Z),(Device.ten _ u 0)=g.map x:=g.owns_base _
lemma descends (ok:S.ok Z) {x:X.pt (A ⊗ Z)} (h:Agree x x):
  ∃ u:Y.pt A,(Device.ten _ u 0)=g.map x:=g.descends_base ok h
end Growth
def Bud.growth (S:Allows G) (X:Raw G):Growth S X (raw S X) where
 base:=embedding S X
 owns_base u:=by
  obtain ⟨_,ok,_,h⟩:=occupied u
  exact ⟨_,ok,_,h.absorb⟩
 descends_base {_} ok {_ _} h:=⟨_,(of_rep ok _ h).absorb⟩
end Stab
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device
open CAT Bud
variable {G:Rig} {S:Allows G} {X:Raw G} {A B Z W T R:G}
variable (a:X.pt (A ⊗ Z)) (b:X.pt (B ⊗ W)) (x:X.pt (A ⊗ B))
lemma shard_iso (e:Z ≅ T) (f:W ≅ R):
  shard ((Device.act _ (A ◁ᵢ e) a)) ((Device.act _ (B ◁ᵢ f) b)) =
   (Device.act _ (((A ⊗ B) ◁ᵢ (e ⊗ᵢ f))) (shard a b)):=by
 refine gem_test (.tensor (.tensor .atom .atom) (.tensor .atom .atom)) ?_
 rintro ⟨⟨bxA,bxB⟩,⟨bxC,bxD⟩⟩
 simp [shard]
lemma shard_pad (T R:G):
  shard (pad T a) (pad R b) =
   (Device.act _ (((A ⊗ B) ◁ᵢ shuffle4 Z W T R)) (pad (T ⊗ R) (shard a b))):=by
 refine gem_test (.tensor (.tensor .atom .atom) (.tensor (.tensor .atom .atom) (.tensor .atom .atom))) ?_
 rintro ⟨⟨bxA,bxB⟩,⟨⟨bxC,bxD⟩,⟨bxE,bxF⟩⟩⟩
 simp [pad,shard]
 ac_rfl
lemma pad_cyl (r:X.pt (Z ⊗ W)) (T:G):
  pad T ((Device.ten _ x r))=(Device.ten _ x (Device.ten _ r 0)):=by simp [pad]
def flipPad:X.pt (A ⊗ Z ⊗ Z):=
 (Device.act _ (A ◁ᵢ β_ Z Z) (pad Z a))
lemma agree_self_iff:Agree a a ↔ flipPad a=pad Z a:=by
 simp only [Agree,slots,act_trans]
 rw [act_eq_iff]
 rfl
lemma shard_copies (r:X.pt (Z ⊗ W)) (h:shard a b=(Device.ten _ x r)):
  shard (pad Z a) (pad W b)=(Device.ten _ x ((Device.act _ (shuffle4 Z W Z W) (((Device.ten _ r 0)))))) ∧
  shard (flipPad a) (flipPad b)=(Device.ten _ x ((Device.act _ (shuffle4 Z W Z W) (((Device.ten _ 0 r)))))):=by
 have e:=shard_pad a b Z W
 rw [h,pad_cyl,act_whiskerLeft] at e
 refine ⟨e, ?_⟩
 rw [flipPad,flipPad,shard_iso,e,act_whiskerLeft]
 congr 1
 refine gem_test (.tensor (.tensor .atom .atom) (.tensor .atom .atom)) ?_
 rintro ⟨⟨bxA,bxB⟩,⟨bxC,bxD⟩⟩
 simp [mul_comm]
lemma shard_swap (h:Swap x):
  shard x ((Device.act _ (β_ A B) x))=(Device.ten _ x ((Device.act _ (β_ A B) x))):=by
 refine gem_test (.tensor (.tensor .atom .atom) (.tensor .atom .atom)) ?_
 rintro ⟨⟨i,j⟩,⟨j',i'⟩⟩
 simp [shard]
 exact (swap_iff_gem _).mp h ..
lemma pad_dist (a':X.pt (A ⊗ Z)) (T:G):dist (pad T a) (pad T a')=dist a a':=by
 simp [pad]
def mismatch (x:X.pt (A ⊗ B)) (a:X.pt (A ⊗ Z)) (b:X.pt (B ⊗ W)):ℝ:=
 dist ((Device.ten _ x 0)) (shard a b)
lemma mismatch_pad (T R:G):
  mismatch x (pad T a) (pad R b)=mismatch x a b:=by
 unfold mismatch
 rw [shard_pad, ← pad_dist ((Device.ten _ x 0)) (shard a b) (T ⊗ R),
  ← dist_act _ ((A ⊗ B) ◁ᵢ shuffle4 Z W T R) (pad _ _) _]
 simp [pad_cyl]
lemma mismatch_iso (e:Z ≅ T) (f:W ≅ R):
  mismatch x ((Device.act _ (A ◁ᵢ e) a)) ((Device.act _ (B ◁ᵢ f) b))=mismatch x a b:=by
 unfold mismatch
 rw [shard_iso, ← dist_act _ ((A ⊗ B) ◁ᵢ (e ⊗ᵢ f)) _ (shard a b)]
 simp
variable [X.Geo]
lemma cyl_centered (u:X.pt A) (T:G):
  Centered ((Device.ten _ u (0:X.pt T))) ↔ Centered u:=by
 rw [Centered, ← Raw.ten_zero_zero,cross_ten_left,cross_ten_right]
 simp [Centered]
lemma pad_centered (T:G):Centered (pad T a) ↔ Centered a:=by
 rw [pad,centered_act,cyl_centered]
lemma dist_shard {a a':X.pt (A ⊗ Z)} (ha:Centered a) (ha':Centered a')
  (b b':X.pt (B ⊗ W)):
  dist (shard a b) (shard a' b')^2=dist a a'^2+dist b b'^2:=by
 rw [shard,shard,dist_act,ha.dist_ten ha']
lemma agree_of_shard (ha:Centered a) (e:shard a b=(Device.ten _ x 0)):
  Agree a a∧Agree b b:=by
 obtain ⟨h,k⟩:=shard_copies _ _ _ _ e
 have ha₁:Centered (pad Z a):=(pad_centered ..).mpr ha
 have ha₂:Centered (flipPad a):=ha₁.act _
 have d:=dist_shard ha₂ ha₁ (flipPad b) (pad W b)
 rw [h,k,dist_self] at d
 rw [agree_self_iff,agree_self_iff]
 constructor <;> apply dist_eq_zero.mp <;> nlinarith only [d]
lemma park_one (ha:Centered a) (p:Parks X Z T):
  ∃ a':X.pt (A ⊗ T),Centered a' ∧ ∃ e:Z ⊗ T ≅ T ⊗ Z,
   (Device.act _ (A ◁ᵢ e) (pad T a))=pad Z a':=by
 obtain ⟨e,k⟩:=p
 obtain ⟨a',h⟩:=k A a
 rw [slots,act_trans,act_trans,act_eq_iff] at h
 change (Device.act _ _ (pad T a))=pad Z a' at h
 refine ⟨a', ?_,e,h⟩
 rw [← pad_centered a' Z, ← h,centered_act,pad_centered]
 exact ha
lemma park_both (ha:Centered a) (hb:Centered b)
  (p:Parks X Z T) (q:Parks X W R):
  ∃ (a':X.pt (A ⊗ T)) (b':X.pt (B ⊗ R)),
   Centered a'∧Centered b'∧mismatch x a' b'=mismatch x a b:=by
 obtain ⟨_,c,_,h⟩:=park_one a ha p
 obtain ⟨_,d,_,k⟩:=park_one b hb q
 refine ⟨_,_,c,d, ?_⟩
 rw [← mismatch_pad _ _ _ Z W, ← h, ← k,mismatch_iso,mismatch_pad]
lemma damp (r:X.pt T) (h:Centered r):
  dist 0 (mid ((Device.ten _ r 0)) ((Device.ten _ 0 r)))^2≤dist 0 r^2/2:=by
 refine (dist_mid_sq_le ..).trans ?_
 rw [h.dist_ten centered_zero, ← Raw.ten_zero_zero,dist_ten_left,dist_ten_right,
  dist_comm r]
 exact le_of_eq (by ring)
lemma approx (p:S.ok A) (q:S.ok B) (c:Centered x) (h:Swap x) (n:ℕ):
  ∃ (Z W:G) (a:X.pt (A ⊗ Z)) (b:X.pt (B ⊗ W)) (r:X.pt (Z ⊗ W)),
   S.ok Z∧S.ok W∧Centered a∧Centered b∧Centered r ∧
   shard a b=(Device.ten _ x r)∧dist 0 r^2≤(1/2)^n*dist 0 x^2:=by
 induction n with
 | zero =>
    refine ⟨B,A,_,_,_,q,p,c,c.act _,c.act _,shard_swap _ h,?_⟩
    rw [← X.act_zero (β_ A B),dist_act]
    simp
 | succ n ih =>
    obtain ⟨Z,W,a,b,r,s,t,ca,cb,cr,k,d⟩:=ih
    obtain ⟨k₁,k₂⟩:=shard_copies _ _ _ _ k
    let e:=shuffle4 Z W Z W
    refine ⟨_,_,mid (pad Z a) (flipPad a),mid (pad W b) (flipPad b),
     (Device.act _ e (mid ((Device.ten _ r 0)) ((Device.ten _ 0 r)))),S.ten s s,S.ten t t, ?_, ?_, ?_, ?_, ?_⟩
    · have z:=(pad_centered a Z).mpr ca
      exact z.mix (z.act _) _
    · have z:=(pad_centered b W).mpr cb
      exact z.mix (z.act _) _
    · exact ((cr.ten centered_zero).mix (centered_zero.ten cr) _).act _
    · rw [shard,Raw.ten_mid,Raw.act_mid, ← shard, ← shard,k₁,k₂,Raw.act_mid,
       ← Raw.ten_mid,mid_self]
    · rw [← X.act_zero e,dist_act,pow_succ _ n]
      exact (damp _ cr).trans (by linarith only [d])
open Filter Filter Topology
lemma closes (a:ℕ → X.pt (A ⊗ Z)) (b:ℕ → X.pt (B ⊗ W))
  (ha : ∀ n,Centered (a n)) (hb : ∀ n,Centered (b n))
  (d : ∀ n,mismatch x (a n) (b n)^2≤(1/2)^n*dist 0 x^2):
  ∃ (s:X.pt (A ⊗ Z)) (t:X.pt (B ⊗ W)),Centered s∧Centered t∧shard s t=(Device.ten _ x 0):=by
 have h:Tendsto (fun n => shard (a n) (b n)) atTop (𝓝 ((Device.ten _ x 0))):=by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hp:0<dist 0 x^2+1:=by nlinarith only
  obtain ⟨m,hm⟩:=exists_pow_lt_of_lt_one (div_pos (pow_pos hε 2) hp)
   (show (1/2:ℝ)<1 by norm_num)
  refine ⟨m,fun n hn => ?_⟩
  have hh:=(lt_div_iff₀ hp).mp (lt_of_le_of_lt
   (pow_le_pow_of_le_one (by norm_num:(0:ℝ)≤1/2) (by norm_num) hn) hm)
  rw [dist_comm]
  change mismatch x (a n) (b n)<ε
  nlinarith only [hh,hε,d n,pow_nonneg (by norm_num:(0:ℝ)≤1/2) n]
 have both (ε:ℝ) (hε:0<ε):
   ∃ N, ∀ m≥N, ∀ n≥N,dist (a m) (a n)<ε∧dist (b m) (b n)<ε:=by
  obtain ⟨N,k⟩:=Metric.cauchySeq_iff.mp h.cauchySeq ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  have e:=sq_lt_sq' (by
   exact lt_of_lt_of_le (neg_neg_of_pos hε) dist_nonneg) (k m hm n hn)
  rw [dist_shard (ha m) (ha n)] at e
  constructor <;> nlinarith only [e,hε]
 have ca:CauchySeq a:=Metric.cauchySeq_iff.mpr fun ε hε =>
  (both ε hε).imp fun _ k m hm n hn => (k m hm n hn).1
 have cb:CauchySeq b:=Metric.cauchySeq_iff.mpr fun ε hε =>
  (both ε hε).imp fun _ k m hm n hn => (k m hm n hn).2
 obtain ⟨s,hs⟩:=cauchySeq_tendsto_of_complete ca
 obtain ⟨t,ht⟩:=cauchySeq_tendsto_of_complete cb
 refine ⟨s,t,isClosed_centered.mem_of_tendsto hs (Eventually.of_forall ha),
  isClosed_centered.mem_of_tendsto ht (Eventually.of_forall hb),
  tendsto_nhds_unique ?_ h⟩
 exact (((X.continuous_act _).comp (X.continuous_ten ..)).tendsto (s,t)).comp
  (hs.prodMk_nhds ht)
lemma split_somewhere (ample:Ample S X) (p:S.ok A) (q:S.ok B)
  (c:Centered x) (h:Swap x):
  ∃ (Z W:G) (a:X.pt (A ⊗ Z)) (b:X.pt (B ⊗ W)),
   S.ok Z∧S.ok W∧Centered a∧Centered b∧shard a b=(Device.ten _ x 0):=by
 choose Z W a b r s t ca cb cr k d using approx x p q c h
 obtain ⟨T,u,g⟩:=ample Z s
 obtain ⟨R,v,f⟩:=ample W t
 choose a' b' ca' cb' e using fun n => park_both _ _ x (ca n) (cb n) (g n) (f n)
 have l:=closes x a' b' ca' cb' (fun n => by
  rw [e,mismatch,k,dist_ten_left]
  exact d n)
 obtain ⟨_,_,j⟩:=l
 exact ⟨_,_,_,_,u,v,j⟩
namespace Growth
variable {Y:Raw G} [Y.Geo]
omit [X.Geo] [Y.Geo] in
@[simp] lemma centered_map (g:Growth S X Y) (a:X.pt A):Centered (g.map a) ↔ Centered a:=
 g.base.centered_map _
lemma split (g:Growth S X Y) (ample:Ample S X) (p:S.ok A) (q:S.ok B)
  {x:X.pt (A ⊗ B)} (c:Centered x) (h:Swap x):
  ∃ (u:Y.pt A) (v:Y.pt B),Centered u∧Centered v∧g.map x=(Device.ten _ u v):=by
 obtain ⟨Z,W,a,b,s,t,ca,cb,k⟩:=split_somewhere x ample p q c h
 obtain ⟨h₁,h₂⟩:=agree_of_shard a b x ca k
 obtain ⟨u,r⟩:=g.descends s h₁
 obtain ⟨v,e⟩:=g.descends t h₂
 refine ⟨u,v,?_,?_,?_⟩
 · rw [← cyl_centered u Z,r,centered_map]
   exact ca
 · rw [← cyl_centered v W,e,centered_map]
   exact cb
 · have z:=congrArg g.map k.symm
   rw [map_ten,map_zero,shard,map_act,map_ten, ← r, ← e] at z
   apply (ten_right_inj _ _ (0:Y.pt (Z ⊗ W))).mp
   simpa using z
end Growth
end Stab
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H2.Atlas
open CategoryTheory CategoryTheory SharedCat H.Restrict
variable {L:Type*} [Category* L] [Preadditive L] {V:Type} {wt:V → ℝ}
variable (A:Atlas.{0} L wt) (B : ∀ X,Body (A.Emit X) wt)
structure Link where
 ht {X} (x:A.Emit X):A.ht x.ofDual=Cost.enn ((B X).cost x)
 loc (v:V) {D:ℝ} (h:0≤D) {X} (x:A.LocalEmit v D X):(B X).L v
 loc_mem (v:V) {D} (h:0≤D) {X} (x:A.LocalEmit v D X):
  loc v h x∈Set.Icc 0 (shift D 0)
 loc_le (v:V) {D} (h:0≤D) {X} {x y:A.LocalEmit v D X}:
  loc v h x≤loc v h y ↔ x≤y
 onto (v:V) {D} (h:0≤D) {X} {z:(B X).L v}:
  z∈Set.Icc 0 (shift D 0) → ∃ x,loc v h x=z
 vol_loc (v:V) {D} (h:0≤D) {X} (x:A.LocalEmit v D X):
  vol (loc v h x)=size x
 loc_reduce (v:V) {D} (h:0≤D) {X} (x:A.Emit X):
  loc v h (A.reduce v D x)=(B X).red v D x
 scalar (v:V) {D} (h:0≤D) {X Y} (a:X ⟶ Y) {d:ℝ} (hd:d∈Set.Icc 0 D)
  {y : A.LocalEmit v D Y} (hy : loc v h y ≤ shift d 0) :
  loc v h (A.travel v D a y) ≤ shift d 0
namespace Link
variable {A B}
variable {L':Type*} [Category* L'] [Preadditive L']
def precomp (s:A.Link B) (F:L' ⥤ L) [F.Additive]:
  (A.precomp F).Link (fun X => B (F.obj X)) where
 ht _:=s.ht _
 loc v _ h _:=s.loc v h
 loc_mem v _ h _:=s.loc_mem v h
 loc_le v _ h:=s.loc_le v h
 onto v _ h:=s.onto v h
 vol_loc v _ h _:=s.vol_loc v h
 loc_reduce v _ h _:=s.loc_reduce v h
 scalar v _ h _ _ a:=s.scalar v h (F.map a)
end Link
end CurveBSD.BSD.H2.Atlas
end
end
