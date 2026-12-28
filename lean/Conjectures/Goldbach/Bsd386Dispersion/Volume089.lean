import Conjectures.Goldbach.Bsd386Dispersion.Volume076
import Conjectures.Goldbach.Bsd386Dispersion.Volume085
import Conjectures.Goldbach.Bsd386Dispersion.Volume086
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Edges.Opp.Stage
open SharedCat
variable {O:H.Arith}
section Budget
variable {S:Stage O}
structure Wire (S:Stage O) where
 room:ℝ → Glass O
 factor:ℝ
 cyl {w}:Cut (S.T w) → Cut (room w)
 rad {w w':ℝ}:w≤w' → Drop (room w') (room w)
 top (w):cyl (⊤:Cut (S.T w))=⊤
 bot (w):cyl (⊥:Cut (S.T w))=⊥
 sup {w} (x y:Cut (S.T w)):cyl (x⊔y)=cyl x⊔cyl y
 sz {w} (x:Cut (S.T w)):size (cyl x)=size x*factor
 natural {w w':ℝ} (e:w≤w') (x):pre (rad e) (cyl x)=cyl (pre (S.rad e) x)
namespace Wire
def bare (S:Stage O):Wire S:=
 ⟨S.T,1,fun x => x,fun e => S.rad e,fun _ => rfl,fun _ => rfl,
  fun _ _ => rfl,fun _ => (mul_one _).symm,fun _ _ => rfl⟩
def west (S:Stage O) [S.Laws] (b:ℝ):Wire S where
 room w:=(pair (S.T w) (S.T b))
 factor:=dim (S.T b)
 cyl x:=lc x _
 rad e:=(pairDrop (S.rad e) (S.rad le_rfl))
 top _:=lc_top
 bot _:=lc_bot
 sup _ _:=lc_sup ..
 sz _:=size_lc ..
 natural _ _:=by simp [lc,pre_pair_plus]
def east (S:Stage O) [S.Laws] (b:ℝ):Wire S where
 room w:=(pair (S.T b) (S.T w))
 factor:=dim (S.T b)
 cyl x:=rc _ x
 rad e:=(pairDrop (S.rad le_rfl) (S.rad e))
 top _:=rc_top
 bot _:=rc_bot
 sup _ _:=rc_sup ..
 sz _:=(size_rc ..).trans (mul_comm ..)
 natural _ _:=by simp [rc,pre_pair_plus]
variable (u:Wire S)
lemma fin {w} (f:ℕ → Cut (S.T w)) (n:ℕ):
  u.cyl ((Finset.range n).sup f)=(Finset.range n).sup fun i => u.cyl (f i):=by
 induction n with
 | zero => simp [u.bot]
 | succ n ih => rw [Finset.range_add_one,Finset.sup_insert,Finset.sup_insert,u.sup,ih]
abbrev atSlot (w:ℝ) (p:Profile):=u.cyl (S.slot w p)
variable [S.Laws]
lemma pre_at {w w':ℝ} (e:w≤w') {p} (h:0≤p):
  pre (u.rad e) (u.atSlot w p)=u.atSlot w' p⊔pre (u.rad e) ⊥:=by
 rw [← u.bot,atSlot,u.natural,u.natural,S.pre_slot e h,u.sup]
lemma width {w} (hw:0<w):dim (u.room w)=w*u.factor:=by
 simpa [u.top,hw.le] using u.sz (⊤:Cut (S.T w))
end Wire
variable [S.Laws] [Gigs O]
structure Meter (S:Stage O) [S.Laws] [Gigs O] (c:ℝ) where
 x:Wire S
 y:Wire S
 L {w a}:Split w a c → Link (x.room w) (y.room a) (Gigs.limit O)
 sends {w a} (s:Split w a c) {p:Profile} (hp:p.Phase S.F):
  (L s).Sends (x.atSlot w p) (y.atSlot a p)
 square {w a w' a'} (s:Split w a c) (s':Split w' a' c)
  (hw:w≤w') (ha:a≤a'):
  (L s).Square (L s') (x.rad hw) (y.rad ha)
namespace Meter
variable {w a c:ℝ} (M:Meter S c) (s:Split w a c)
def loss (p):=(M.L s).defc (M.x.atSlot w p) (M.y.atSlot a p)
lemma loss_eq {p:Profile} (hp:p.Phase S.F) (e:p.mu≤a):
  M.loss s p=p.mu*M.y.factor-(M.L s).img (M.x.atSlot w p):=by
 rw [loss,(M.sends s hp).defc]
 congr 1
 exact (M.y.sz _).trans (by rw [S.size_slot_of_le hp.nonneg e])
lemma same {w' a'} (s':Split w' a' c) (hw:w≤w') (ha:a≤a')
  {p:Profile} (hp:p.Phase S.F) (e:p.mu≤a):
  M.loss s p=M.loss s' p:=by
 refine (M.square s s' hw ha).defc (M.sends s hp) (M.sends s' hp)
  (M.x.pre_at _ hp.nonneg) (M.y.pre_at _ hp.nonneg) ?_
 simp only [Wire.atSlot,M.y.sz,S.size_slot_of_le hp.nonneg e,
  S.size_slot_of_le hp.nonneg (e.trans ha)]
lemma budget (p:ℕ → Profile) (hp : ∀ i,(p i).Phase S.F) {t:ℝ}
  (hm : ∀ i,(p i).mu=t) (apart : ∀ i j,i<j → p i⊓p j=0)
  (tp:0<t) (ta:t≤a) (k:ℕ):
  ∑ i∈Finset.range k,M.loss s (p i)≤c*M.y.factor:=by
 obtain ⟨n,kn,hw⟩:=((eventually_ge_atTop k).and
  ((tendsto_natCast_atTop_atTop.atTop_mul_const tp).eventually
   (eventually_ge_atTop w))).exists
 let u:=n*t
 change w≤u at hw
 have ha:a≤u-c:=le_sub_iff_add_le.mpr (s.eq.ge.trans hw)
 have s':=Split.make (sub_add_cancel u c).symm (s.left.trans_le ha) s.right
 have bound:=(M.L s').img_fin (Finset.range n) (fun i => M.x.atSlot u (p i))
 rw [show (Finset.range n).sup (fun i => M.x.atSlot u (p i))=⊤ by
  unfold Wire.atSlot
  rw [← M.x.fin,S.spans_range p (fun i => (hp i).nonneg)
   hm apart n le_rfl,M.x.top],
  Link.img_top,M.y.width s'.left] at bound
 calc
  _ ≤ ∑ i∈Finset.range n,M.loss s (p i):=
   Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono kn)
    (fun _ _ _ => Link.defc_nonneg ..)
  _ = ∑ i∈Finset.range n,(t*M.y.factor-(M.L s').img (M.x.atSlot u (p i))):=by
   refine Finset.sum_congr rfl fun i _ => ?_
   have e:=(hm i).le.trans ta
   rw [M.same s s' hw ha (hp i) e,M.loss_eq s' (hp i) (e.trans ha),hm i]
  _≤_:=by
   rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
   unfold u at bound ⊢
   linarith only [bound]
end Meter
def band (n:ℕ):=zz (-((n:ℝ)^2))
lemma Meter.summable {w a c} (M:Meter S c) (s:Split w a c)
  {p:Profile} (hp:p.Phase S.F) (e:p.mu≤a):
  Summable fun j => M.loss s (p.right (band j)):=by
 rcases hp.mu_nonneg.eq_or_lt with z|z
 · convert summable_zero with n
   refine le_antisymm ?_ (Link.defc_nonneg ..)
   rw [M.loss_eq s (hp.right _) (by simpa),Profile.mu_right, ← z,
    zero_mul,sub_nonpos]
   exact Link.img_nonneg ..
 obtain ⟨B,g⟩:=hp.compact
 obtain ⟨N,hN⟩:=exists_nat_gt B
 refine (summable_nat_add_iff N).mp (summable_of_sum_range_le
  (fun _ => Link.defc_nonneg ..) (M.budget s _ (fun i => hp.right _) (fun _ => Profile.mu_right ..)
   ?_ z e))
 intro i j h
 refine le_antisymm ?_ (le_inf (hp.right _).nonneg (hp.right _).nonneg)
 intro x
 change _⊓_≤(0:ℝ)
 by_contra! k
 rw [lt_inf_iff] at k
 have a:=(abs_le.mp (g _ k.1.ne')).1
 have b:=(abs_le.mp (g _ k.2.ne')).2
 simp only [TimeType.mul_t,TimeType.inv_t,band,t_zz,Nat.cast_add] at a b
 have h':(i:ℝ)+N+1≤j+(N:ℝ):=
  by exact_mod_cast show i+N+1≤j+N from by omega
 linarith only [a,b,hN,pow_le_pow_left₀ (by positivity) h' 2,Nat.cast_nonneg (α:=ℝ) i]
end Budget
variable {w v a b c e:ℝ}
variable {S:Stage O} [S.Laws] [S.Local] {p:Profile}
omit [S.Local] in
lemma Shift.fin_sup {U:Glass O} {ι:Type*} {z:TimeAxis}
  (f g:ι → Cut U) (h : ∀ i,S.Shift z (f i) (g i)) (s:Finset ι):
  S.Shift z (s.sup f) (s.sup g):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using S.shift_bot z (U:=U)
 | insert _ _ _ ih =>
   rw [Finset.sup_insert,Finset.sup_insert]
   exact (h _).sup ih
variable [Gigs O]
namespace Horizontal
variable (H:S.Horizontal c) (s:Split w a c)
def meter:Meter S c:=
 ⟨.bare S,.bare S,H.L,fun s => H.sends_slot s,fun s s' => H.square s s'⟩
variable {r:ℝ}
private lemma panel_defect (ha:r≤a) (v) (i:S.Panel p r):
  Tendsto (fun n => (H.W s (S.T v)).defc
   (S.panel v w (i.right (band n))) (S.panel v a (i.right (band n)))) atTop (𝓝 0):=by
 have h:=(H.meter.summable s i.hg (i.small_g.le.trans ha)).tendsto_atTop_zero.const_mul
  (dim (S.T v))
 rw [mul_zero] at h
 refine squeeze_zero (fun _ => Link.defc_nonneg ..) ?_ h
 intro n
 rw [panel,panel,(H.spect s _).rect_defc _ (H.sends_slot s (i.right _).hg)]
 exact mul_le_mul_of_nonneg_right (size_le _) (Link.defc_nonneg ..)
variable (hp:p.Phase S.F)
include hp
private lemma fin_bound (ha:r≤a) (g:Finset (S.Panel p r)):
  (H.W s (S.T v)).defc (S.tri v w p) (S.tri v a p) ≤
   dirDist (S.tri v a p) (g.sup (S.panel v a)):=by
 let f t u (i:S.Panel p r):=S.panel v u (i.right (band t))
 have h:=(tendsto_finsetSum g (fun i _ => H.panel_defect s ha v i)).const_add
  (dirDist (S.tri v a p) (g.sup (S.panel v a)))
 rw [Finset.sum_const_zero,add_zero] at h
 refine ge_of_tendsto' h fun t => ?_
 let L:=H.W s (S.T v)
 apply (L.defc_right _ _ (g.sup (f t a))).trans
 have sh:=Shift.fin_sup _ (f t a) (fun i => S.shift_panel v a i (band t)) g
 rw [(S.shift_free _ (S.free_tri _ _ hp.nonneg)).dirDist_eq sh]
 have hl:g.sup (f t w)≤S.tri v w p:=
  Finset.sup_le fun i _ => (i.right (band t)).le v w
 exact add_le_add le_rfl ((L.defc_anti hl _).trans (L.defc_fin_sup ..))
lemma onto_tri (hv:0<v):
  (H.W s (S.T v)).Onto (S.tri v w p) (S.tri v a p):=by
 rw [(H.sends_tri s hv hp).onto_iff]
 apply le_antisymm _ (Link.defc_nonneg ..)
 let r:=min a v
 have b:=tendsto_finset_sup (fun i:S.Panel p r => S.panel v a i)
 rw [S.panel_gen hp (lt_min s.left hv)] at b
 have b':=continuous_dirDist.continuousAt.tendsto.comp
  ((tendsto_const_nhds (x:=S.tri v a p)).prodMk_nhds b)
 exact (ge_of_tendsto' b' (fun g => H.fin_bound s hp (min_le_left ..) g)).trans_eq
  (dirDist_self _)
end Horizontal
namespace Two
variable (s:Split w a c) (t:Split v b e)
variable (H:S.Two c e)
def west:Meter S c:=
 ⟨.west S v,.west S b,fun s => H.L s t,fun s => H.left s t,
  fun s s' hw ha => H.square s t s' t hw le_rfl ha le_rfl⟩
def east:Meter S e:=
 ⟨.east S w,.east S a,fun t => H.L s t,fun t => H.right s t,
  fun t t' hv hb => H.square s t s t' le_rfl hv le_rfl hb⟩
variable {f g:Profile}
lemma sends (hf:f.Phase S.F) (hg:g.Phase S.F):
  (H.L s t).Sends ((plus (S.slot w f) (S.slot v g))) ((plus (S.slot a f) (S.slot b g))):=by
 rw [plus_cyl,plus_cyl]
 exact (H.left s t hf).sup (H.right s t hg)
lemma defect (hf:f.Phase S.F) (hg:g.Phase S.F) (ha:f.mu≤a) (hb:g.mu≤b):
  Tendsto (fun r => (H.L s t).defc ((plus (S.slot w (f.right (band r))) (S.slot v (g.right (band r)))))
   ((plus (S.slot a (f.right (band r))) (S.slot b (g.right (band r)))))) atTop (𝓝 0):=by
 have h:=((H.west t).summable s hf ha).tendsto_atTop_zero.add
  ((H.east s).summable t hg hb).tendsto_atTop_zero
 rw [zero_add] at h
 refine squeeze_zero (fun _ => Link.defc_nonneg ..) ?_ h
 intro r
 rw [plus_cyl,plus_cyl]
 exact Link.defc_sup ..
end Two
end BSD.P2.Edges.Opp.Stage
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Edges.Opp
open SharedCat
variable {O:H.Arith}
namespace Stage
structure Patch (S:Stage O) where
 f:Profile
 g:Profile
 hf:f.Phase S.F
 hg:g.Phase S.F
 x:ℝ
 y:ℝ
 hx:0<x
 hy:0<y
namespace Patch
variable {S:Stage O} (P:S.Patch)
def a:=P.x+P.f.mu
def b:=P.y+P.g.mu
def c:=P.f.nu+P.g.nu
def joint (i j:ℝ):=(plus (S.slot i P.f) (S.slot j P.g))
def J (l:Profile):=S.tri P.a P.b l⊓P.joint P.a P.b
lemma a_gt:P.f.mu<P.a:=lt_add_of_pos_left _ P.hx
lemma b_gt:P.g.mu<P.b:=lt_add_of_pos_left _ P.hy
lemma a_pos:0<P.a:=P.hf.mu_nonneg.trans_lt P.a_gt
lemma b_pos:0<P.b:=P.hg.mu_nonneg.trans_lt P.b_gt
lemma c_nn:0≤P.c:=add_nonneg P.hf.nu_nonneg P.hg.nu_nonneg
variable [S.Laws] [S.Local] {l:Profile} {i j d e:ℝ}
lemma rat_joint (i j):Ratl (P.joint i j):=
 (S.rat_slot _ P.hf).plus (S.rat_slot _ P.hg)
lemma rat_J (hl:0≤l):Ratl (P.J l):=
 (S.free_tri _ _ hl).rat.inf (P.rat_joint ..)
variable [Gigs O]
omit [S.Local] [Gigs O] in
private lemma translated (z:TimeAxis) (i j):
  S.Shift z (P.joint i j) ((plus (S.slot i (P.f.right z)) (S.slot j (P.g.right z)))):=
 (S.shift_slot _ _ P.hf).plus (S.shift_slot _ _ P.hg)
lemma upper_cost (s:Split P.a i d) (t:Split P.b j e)
  (hl:l.Phase S.F) (h:0<cod (S.tri d e l))
  (hi : P.f.mu ≤ i) (hj : P.g.mu ≤ j) :
  cost (P.J l)+cost (P.joint i j)≤cost (P.joint P.a P.b):=by
 obtain ⟨H,hk⟩:=Two.through_tri s.right t.right hl h
 have r:=(tendsto_nhdsWithin_iff (s:=Set.Ici 0)).mpr
  ⟨H.defect s t P.hf P.hg hi hj,Eventually.of_forall (fun _ => Link.defc_nonneg ..)⟩
 suffices cost (P.J l)-cost (P.joint P.a P.b)+cost (P.joint i j)≤0 by
  linarith only [this]
 refine ge_of_tendsto ((polygon_small ⊥ (P.joint i j)).comp r) (Eventually.of_forall fun n => ?_)
 let z:=band n
 have x:=P.translated z P.a P.b
 have y:=P.translated z i j
 have fr:=S.free_tri P.a P.b hl.nonneg
 have b:=(H.integral s t).bound (x.rat (P.rat_joint ..)) fr (H.kill s t hl hk)
  (y.rat (P.rat_joint ..)) (H.sends s t (P.hf.right _) (P.hg.right _)) z.R_pos
  ((S.shift_bot z).sigma_scale y (P.rat_joint i j).band_bot)
 rw [((S.shift_free _ fr).inf x).cost_eq (P.rat_J hl.nonneg),x.cost_eq (P.rat_joint ..),
  y.cost_eq (P.rat_joint ..), ← mul_sub,← mul_add,mul_div_cancel_left₀ _ z.R_pos.ne'] at b
 exact b
variable [S.Affine]
omit [Gigs O] in
theorem cost_joint (hi : P.f.mu < i) (hj : P.g.mu < j) :
  cost (P.joint i j)=(i-P.f.mu)*(j-P.g.mu)*P.c +
   (j-P.g.mu)*S.E P.f+(i-P.f.mu)*S.E P.g:=by
 rw [joint,cost_plus (S.rat_slot _ P.hf) (S.rat_slot _ P.hg),
  S.cost_slot P.hf hi,S.cost_slot P.hg hj,
  S.cod_slot _ P.hf.nonneg,S.cod_slot _ P.hg.nonneg,
  posPart_of_nonneg (sub_nonneg.mpr hi.le),posPart_of_nonneg (sub_nonneg.mpr hj.le),c]
 ring
lemma upper (hl:l.Phase S.F) (hd:0<d) (he:0<e)
  (hx:d<P.x) (hy:e<P.y) (h:0<cod (S.tri d e l)):
  cost (P.J l)≤P.c*(P.x*e+P.y*d-d*e)+e*S.E P.f+d*S.E P.g:=by
 have i:P.f.mu<P.a-d:=by unfold a; linarith only [hx]
 have j:P.g.mu<P.b-e:=by unfold b; linarith only [hy]
 have le:=P.upper_cost
  (Split.make (sub_add_cancel ..).symm (P.hf.mu_nonneg.trans_lt i) hd)
  (Split.make (sub_add_cancel ..).symm (P.hg.mu_nonneg.trans_lt j) he) hl h i.le j.le
 rw [P.cost_joint i j,P.cost_joint P.a_gt P.b_gt] at le
 unfold a b at *
 linear_combination le
def w (z:TimeAxis):=P.a+z.R*P.b
def merged (z:TimeAxis):=S.slot (P.w z) (combine z P.f P.g)
omit [Gigs O] [S.Affine] in
lemma rat_merged (z:TimeAxis):Ratl (P.merged z):=S.rat_slot _ (phase_combine z P.hf P.hg)
omit [S.Local] [Gigs O] [S.Laws] in
lemma cost_merged (z:TimeAxis):
  cost (P.merged z)=P.c*(P.x+z.R*P.y)+S.E (combine z P.f P.g):=by
 have eq:P.w z-(combine z P.f P.g).mu=P.x+z.R*P.y:=by
  rw [w,a,b,mu_combine]; ring
 have pos:=add_pos P.hx (mul_pos z.R_pos P.hy)
 rw [merged,S.cost_slot (phase_combine z P.hf P.hg) (sub_pos.mp (eq.symm ▸ pos)),eq,
  nu_combine,c,mul_comm]
variable {z:TimeAxis} (N:S.Needle z)
abbrev Room:=(pair (S.T P.a) (S.T P.b))
omit [S.Affine] in
lemma lower_pulse {C:Series P.Room}
  (hc : ∀ n,P.J (N.pulse n)≤C n)
  (small:Tendsto (fun n => dirDist (C n) (P.J (N.pulse n))/N.m n) atTop (𝓝 0))
  {r:ℝ} (low : ∀ n,Ratl (C n)∧cost (C n)/N.m n≤r):
  cost (P.merged z)≤r:=by
 let F:=N.frame P.a P.b
 let x (_:ℕ):=P.joint P.a P.b
 have eq:res F C=res F x:=by
  refine le_antisymm (dirDist_nonpos.mp ?_) (F.le_res (Eventually.of_forall hc))
  refine (F.dr C x).le (show N.m.Goes _ _ from small.mono_left ultra_le) ?_
  exact Eventually.of_forall fun n =>
   (dirDist_mono_left inf_le_right _).trans (dirDist_anti_right _ inf_le_right)
 have s:Spread z (P.w z) P.a P.b:=⟨P.a_pos,P.b_pos,rfl⟩
 rw [← (N.dup s).pure.pay (P.rat_merged z),merged,
  N.chart_slot s P.hf P.hg P.a_gt P.b_gt]
 change cost (res F x)≤r
 rw [← eq]
 exact (cost_res F C r (Eventually.of_forall fun n =>
  ⟨(low n).1,(div_le_iff₀' (N.m.pos n)).mp (low n).2⟩)).2
end Patch
end Stage
end BSD.P2.Edges.Opp
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Edges.Opp.Stage
open SharedCat
variable {O:H.Arith}
def endSize (S:Stage O) (X:S.Family):ℝ:=
 limUnder atTop (fun w => size (X w))
def edge (S:Stage O) (p:Profile) (v:ℝ) {b:ℝ} (x:Cut (S.T b)):
  Cut ((pair (S.T v) (S.T b))):=
 S.tri v b p⊓rc (S.T v) x
variable {S:Stage O} [S.Laws] [S.Local] {w a b c:ℝ}
variable (S) in
omit [S.Local] in
lemma width (hw:0<w):dim (S.T w)=w:=by
 rw [S.dim_T,posPart_of_nonneg hw.le]
variable [Gigs O]
namespace Fan
variable {s:Split w a c} {x:Cut (S.T w)} {y:Cut (S.T a)} {z:Cut (S.T c)}
variable {u:Cut (S.T w)} (h:S.Fan s x y z) (hu:S.Sync u) (hz:S.Sync z)
include h hu hz
lemma pad {t ε:ℝ} (ht:0<t) (htu:t<cod u) (htz:t<cod z) (hε:0<ε):
  ∃ q:Profile,q.Phase S.F∧q.mu=t∧size (S.slot w q)=t ∧
   size (u⊓S.slot w q)<ε ∧
   ∃ H:S.Horizontal c,(H.L s).Sends x y∧(H.L s).Sends (S.slot w q) ⊥:=by
 have hw:=htu.trans_le ((cod_le u).trans (S.width s.pos).le)
 obtain ⟨q,hq,he,hi⟩:=S.transverse_slot hu ht htu.le hw hε
 refine ⟨q,hq,he,(S.size_slot_of_le hq.nonneg (he.le.trans hw.le)).trans he,hi,?_⟩
 have hc:0<cod (z⊔S.slot c q):=by
  have g:=size_sup_le z (S.slot c q)
  rw [S.size_slot _ hq.nonneg,he] at g
  unfold cod at *
  linarith only [g,htz,min_le_right c⁺ t]
 obtain ⟨H,hk⟩:=Horizontal.exists_through s.right
  (hz.sup (S.sync_slot hq s.right) s.right) hc
 exact ⟨H,H.sends_of s h (hk.mono le_sup_left),H.kill s hq (hk.mono le_sup_right)⟩
lemma budget (inc:x≤u) (hu':size u≤a) (hz':size z<c):
  size x ≤ size y + size z := by
 refine le_of_forall_pos_le_add fun ε hε => ?_
 obtain ⟨t,l,r⟩:=exists_between (max_lt (sub_pos.mpr hz')
  (sub_lt_self (c-size z) (half_pos hε)))
 obtain ⟨tp,l⟩:=max_lt_iff.mp l
 have tu:t<cod u:=by
  rw [cod,S.width s.pos]
  linarith only [r,size_nonneg z,hu',s.eq]
 obtain ⟨q,-,-,e,i,H,g,k⟩:=h.pad hu hz tp tu (by rwa [cod,S.width s.right]) (half_pos hε)
 have b:=g.budget k
 rw [e,S.width s.pos,S.width s.left] at b
 linarith only [b,(size_mono (inf_le_inf inc le_rfl)).trans_lt i,s.eq,l]
end Fan
namespace Stable
variable {X Y Z:S.Family}
variable (hx:S.Stable X)
include hx
theorem anti (h : a < w) (ha : 0 < a) (hb : size (X w) ≤ a) : size (X w) ≤ size (X a) := by
 have s:=Split.make (add_sub_cancel a w).symm ha (sub_pos.mpr h)
 refine le_of_forall_pos_le_add fun ε hε => ?_
 obtain ⟨q,hq,e,i⟩:=S.transverse_slot (hx.sync s.pos) s.right
  (by rw [cod,S.width s.pos]; exact sub_le_sub_left hb _) (sub_lt_self _ ha) hε
 obtain ⟨H,k⟩:=Horizontal.slot_kernel s hq e
 have d:=(H.sends s (hx.left s)).img_le
 rw [k.kernel_img,dirDist] at d
 linarith only [d,i]
lemma tendsto:Tendsto (fun w => size (X w)) atTop (𝓝 (S.endSize X)):=by
 obtain ⟨M,hM⟩:=hx.bound
 obtain ⟨B,hB⟩:=exists_gt (max 0 M)
 rw [max_lt_iff] at hB
 have ha:Antitone (fun w => size (X (max B w))):=by
  intro a w h
  rcases (max_le_max_left B h).eq_or_lt with e | h
  · exact (congrArg (fun a => size (X a)) e).ge
  have ha:=hB.1.trans_le (le_max_left B a)
  exact hx.anti h ha (((hM _ (ha.trans h)).trans hB.2.le).trans (le_max_left ..))
 have lim:=(tendsto_atTop_ciInf ha ⟨0,Set.forall_mem_range.mpr fun _ => size_nonneg _⟩).congr'
  (f₂:=fun w => size (X w))
  ((eventually_ge_atTop B).mono fun a h => by rw [max_eq_right h])
 rw [endSize,lim.limUnder_eq]
 exact lim
lemma nonneg:0≤S.endSize X:=ge_of_tendsto' hx.tendsto fun _ => size_nonneg _
variable (hy:S.Stable Y) (hz:S.Stable Z)
include hy hz
lemma fan_subadd (s:Split w a c):
  S.Fan s (X w⊓(Y w⊔Z w)) (X a⊓Y a) (X c⊓Z c):=by
 have h:S.Fan s (X w⊓(Y w⊔Z w)) (Y a) (Z c):=
  ((hy.left s).sup (hz.right s)).mono inf_le_right (by simp) (by simp)
 intro N
 let D:=N.frame a c
 have g:=le_inf (hx.left s N) (hx.right s N)
 rw [Frame.cap,Frame.cap,← res_inf] at g
 have e:=le_inf (((N.dup s).chart.mono inf_le_left).trans g) (h N)
 rw [Frame.cap,← res_inf] at e
 refine e.trans (D.mono (Eventually.of_forall fun _ => ?_))
 change (((rect (X a) (X c)))⊓((plus (Y a) (Z c))))≤_
 rw [rect_inf_plus]
 exact sup_le (rect_le_plus_of_left le_rfl) (rect_le_plus_of_right le_rfl)
lemma subadd:
  S.endSize (X⊓(Y⊔Z))≤S.endSize (X⊓Y)+S.endSize (X⊓Z):=by
 have hd:=hx.inf (hy.sup hz)
 have hr:=hx.inf hz
 have ht:Tendsto (fun w:ℝ => w+w) atTop atTop:=tendsto_id.atTop_add_atTop tendsto_id
 refine le_of_tendsto_of_tendsto (hd.tendsto.comp ht)
  ((hx.inf hy).tendsto.add hr.tendsto) ?_
 obtain ⟨M,hM⟩:=hx.bound
 obtain ⟨B,hB⟩:=hr.bound
 filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop M,eventually_gt_atTop B]
  with w hw hm hb
 have s:=Split.make (Eq.refl _) hw hw
 exact (hx.fan_subadd hy hz s).budget (hx.sync s.pos) (hr.sync hw) inf_le_left
  ((hM _ s.pos).trans hm) ((hB _ hw).trans_lt hb)
end Stable
variable {p:Profile}
lemma Horizontal.edge_compare {H:S.Horizontal c} {s:Split w a c}
  {x:Cut (S.T w)} {y:Cut (S.T a)}
  (h:(H.L s).Sends x y) (v:ℝ)
  (o:(H.W s (S.T v)).Onto (S.tri v w p) (S.tri v a p)):
  dirDist (S.tri v w p) (rc (S.T v) x)-dirDist (S.tri v a p) (rc (S.T v) y)
   ∈ Set.Icc 0 (dim (S.T v)*(cod x-cod y)):=by
 have hs:=(H.spect s (S.T v)).rc_sends h
 rw [mul_sub, ← cod_rc, ← cod_rc]
 exact hs.compare o
namespace Stable
variable {X:S.Family} (hx:S.Stable X) (hp:p.Phase S.F)
include hx hp
private lemma joint {t a δ v:ℝ} (hv:0<v)
  (s:Split (b+t) a c) (hb:0<b) (ht:0<t)
  (hx':t<cod (X (b+t))) (hz:t<cod (X c)) (hδ:0<δ):
  |dirDist (S.tri v b p) (rc (S.T v) (X b))-size (S.tri v a p)| ≤
   dim (S.T v)*(max (c-t) (size (X b))-size (X (b+t))+δ):=by
 obtain ⟨q,hq,he,e,i,H,g,k⟩:=
  (hx.right s).pad (hx.sync s.pos) (hx.sync s.right) ht hx' hz hδ
 have sum:=g.sup k
 rw [sup_idem] at sum
 have c1:=Horizontal.edge_compare sum v (H.onto_tri s hp hv)
 rw [rc_bot,dirDist_bot,cod_bot,S.width s.left] at c1
 have s':=Split.make rfl hb ht
 obtain ⟨H',k'⟩:=Horizontal.slot_kernel s' hq he
 have d:=Horizontal.edge_compare ((H'.sends s' (hx.left s')).sup k'.sends) v
  (H'.onto_tri_slot s' hq he k' hv hp)
 rw [sup_bot_eq] at d
 have h:=size_mod (X (b+t)) (S.slot (b+t) q)
 rw [abs_sub_le_iff]
 constructor
 · refine (sub_le_sub_right (sub_nonneg.mp d.1) _).trans (c1.2.trans
    (mul_le_mul_of_nonneg_left ?_ (dim_nonneg _)))
   rw [cod,S.width s.pos]
   linarith only [s.eq,h,e,i,le_max_left (c-t) (size (X b))]
 · refine (sub_le_sub_right (sub_nonneg.mp c1.1) _).trans (d.2.trans
    (mul_le_mul_of_nonneg_left ?_ (dim_nonneg _)))
   rw [cod,cod,S.width s.pos,S.width hb]
   linarith only [h,e,i,le_max_right (c-t) (size (X b))]
lemma edge_limit {v:ℝ} (hv:p.nu<v):
  Tendsto (fun b => size (S.edge p v (X b))) atTop (𝓝 (S.endSize X*p.nu)):=by
 let F:Filter (ℝ×ℝ):=atTop.curry atTop
 let c := @Prod.fst ℝ ℝ
 let b := @Prod.snd ℝ ℝ
 have cb:Tendsto c F atTop:=fun _ h =>
  eventually_curry_iff.mpr (Eventually.mono h fun _ hc => Eventually.of_forall fun _ => hc)
 have bb:Tendsto b F atTop:=fun _ h =>
  eventually_curry_iff.mpr (Eventually.of_forall fun _ => h)
 let g z:=size (X (c z))+(c z)⁻¹
 let t z:=c z-g z
 let a z:=b z-g z
 have gap:Tendsto g F (𝓝 (S.endSize X)):=by
  simpa using (hx.tendsto.comp cb).add (tendsto_inv_atTop_zero.comp cb)
 have ab:Tendsto a F atTop:=by
  simpa only [a,sub_eq_add_neg] using bb.atTop_add gap.neg
 have tb:Tendsto t F atTop:=by
  simpa only [t,sub_eq_add_neg] using cb.atTop_add gap.neg
 have close:Tendsto (fun z =>
   dirDist (S.tri v (b z) p) (rc (S.T v) (X (b z)))-size (S.tri v (a z) p)) F (𝓝 0):=by
  have hb:=((gap.max (hx.tendsto.comp bb) |>.sub
   (hx.tendsto.comp (bb.atTop_add_atTop tb))).add (tendsto_inv_atTop_zero.comp cb)).const_mul
    (dim (S.T v))
  rw [max_self,sub_self,add_zero,mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  obtain ⟨M,hM⟩:=hx.bound
  filter_upwards [ab.eventually (eventually_gt_atTop 0),tb.eventually (eventually_gt_atTop 0),
   cb.eventually (eventually_gt_atTop 0),bb.eventually (eventually_gt_atTop (max 0 M))]
   with z ha ht hc h
  obtain ⟨h,h'⟩:=max_lt_iff.mp h
  have s:Split (b z+t z) (a z) (c z):=Split.make (by unfold t a; ring) ha hc
  dsimp only [Function.comp_apply]
  rw [show g z=c z-t z by rw [show t z=c z-g z from rfl,sub_sub_cancel]]
  refine hx.joint hp (hp.nu_nonneg.trans_lt hv) s h ht ?_ ?_ (inv_pos.mpr hc)
  · rw [cod,S.width s.pos]
    linarith only [h',hM _ s.pos]
  · rw [cod,S.width hc]
    exact sub_lt_sub_left (lt_add_of_pos_right _ (inv_pos.mpr hc)) _
 suffices Tendsto (fun z => size (S.edge p v (X (b z)))) F
   (𝓝 (S.endSize X*p.nu)) by
  intro _ u
  obtain ⟨_,g⟩:=(eventually_curry_iff.mp (this u)).exists
  exact g
 have h:=S.edge_tendsto hp hv.le
 have h':=(((h.comp bb).sub (h.comp ab)).add (gap.mul_const p.nu)).sub close
 rw [sub_self,zero_add,sub_zero] at h'
 refine h'.congr fun b => ?_
 simp only [Function.comp_apply,dirDist,edge,a]
 ring
end Stable
def stripe (S:Stage O) (p f:Profile) (w b:ℝ):=
 S.tri w b p⊓lc (S.slot w f) (S.T b)
def corner (S:Stage O) (p f:Profile) (w:ℝ) {b:ℝ} (x:Cut (S.T b)):=
 size (S.stripe p f w b⊓rc (S.T w) x)
section Square
private def vertex {U:Glass O} (T X P:Cut U):=
 (T⊔P)⊓(X⊔P)
omit [Gigs O] in
private lemma square_bound {U:Glass O} (T X H V:Cut U):
  dirDist (vertex T X V⊓(V⊔H)) V ≤
   size (T⊓H)+dirDist (vertex T X V) ((T⊓X)⊔V) +
   dirDist (vertex T X H⊓(H⊔V)) H:=by
 let E:=T⊓X
 let A:=vertex T X H
 let B:=vertex T X V
 have eh:E≤A:=inf_le_inf le_sup_left le_sup_left
 rw [dirDist_chain_right _ (show V≤E⊔V from le_sup_right)]
 have d:=dirDist_mono_left (show B⊓(V⊔H)≤B from inf_le_left) (E⊔V)
 let Y:=E⊓(V⊔H)
 have l : dirDist (B ⊓ (V ⊔ H) ⊓ (E ⊔ V)) V ≤ size Y := by
  apply (dirDist_mono_left (inf_le_inf inf_le_right le_rfl) _).trans
  rw [inf_comm,sup_comm E,sup_inf_assoc_of_le _ le_sup_left,sup_dirDist_left]
  exact dirDist_le_size ..
 have k : size (Y ⊓ H) ≤ size (T ⊓ H) :=
  size_mono (inf_le_inf (inf_le_left.trans inf_le_left) le_rfl)
 have i:dirDist Y H≤dirDist (A⊓(H⊔V)) H:=by
  rw [sup_comm H]
  exact dirDist_mono_left (inf_le_inf eh le_rfl) H
 rw [dirDist] at i
 linarith only [d,l,k,i]
variable {f g:Profile}
variable (hp:p.Phase S.F) (hf:f.Phase S.F)
include hp hf
lemma stripe_size (s:Split w a f.mu) (hb:0<b):
  size (S.stripe p f w b)=size (S.tri w b p)-size (S.tri a b p):=by
 obtain ⟨H,h⟩:=Horizontal.slot_kernel s hf rfl
 have e:=((H.spect s _).rc_kernel h).kernel_img (swap (S.tri w b p))
 rw [← swap_lc,dirDist_swap,S.swap_tri w b hp,(H.onto_tri_slot s hf rfl h hb hp.transpose).img,
  ← S.swap_tri a b hp,size_swap,dirDist] at e
 rw [stripe,e,sub_sub_cancel]
lemma stripe_limit (s:Split w a f.mu) (ha:p.nu≤a):
  Tendsto (fun b => size (S.stripe p f w b)) atTop
   (𝓝 (S.edgeNum w p-S.edgeNum a p)):=by
 have l:=(S.edge_tendsto hp (ha.trans s.le)).sub (S.edge_tendsto hp ha)
 exact l.congr' ((eventually_gt_atTop 0).mono fun b hb =>
  (sub_sub_sub_cancel_right ..).trans (stripe_size hp hf s hb).symm)
variable (hg:g.Phase S.F) (hd:f⊓g=0)
include hg hd
private lemma leg (s:Split w a f.mu) (hb:0<b) (x:Cut (S.T b)):
  let P:=lc (S.slot w f) (S.T b)
  let Q:=lc (S.slot w g) (S.T b)
  let A:=vertex (S.tri w b p) (rc _ x) P
  dirDist A P=size (S.edge p a x) ∧
   dirDist (A⊓(P⊔Q)) P=S.corner p g a x:=by
 intro P Q A
 obtain ⟨H,h⟩:=Horizontal.slot_kernel s hf rfl
 let L:=H.W s (S.T b)
 have sp:=H.spect s (S.T b)
 have j:=sp.rc_back (H.joint_slot s hf hg rfl h hd)
 have k:=sp.rc_kernel h
 have bp:L.Back (swap P) ⊥:=by simpa [P] using k
 have bj:L.Back (swap (P⊔Q)) (swap (lc (S.slot a g) (S.T b))):=by
  simpa [P,Q] using j
 have z:L.Back (swap A) (swap (S.edge p a x)):=by
  simp only [A,P,vertex,edge,swap_inf,swap_sup,S.swap_tri _ _ hp,swap_rc,swap_lc]
  exact (H.back_tri s hf rfl h hb hp.transpose).inf ((sp.lc_onto x).back k)
 constructor
 · simpa using z.dr bp
 · rw [corner,stripe,inf_right_comm]
   exact (dirDist_swap ..).symm.trans (by
    rw [swap_inf,(z.inf bj).dr bp,dirDist_bot, ← swap_inf,size_swap]
    rfl)
lemma square {v:ℝ} (s:Split w a f.mu) (t:Split w v g.mu) (hb:0<b)
  (x:Cut (S.T b)):
  S.corner p f v x ≤ size (S.stripe p f w b) +
   (size (S.edge p v x)-size (S.edge p w x)+S.corner p g w x) +
   S.corner p g a x:=by
 have horiz:=leg hp hf hg hd s hb x
 have vert:=leg hp hg hf (by rwa [inf_comm]) t hb x
 rw [← vert.2,← horiz.2]
 refine (square_bound ..).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
 let E:=S.edge p w x
 let V:=lc (S.slot w g) (S.T b)
 let B:=vertex (S.tri w b p) (rc _ x) V
 have l:E≤B:=inf_le_inf le_sup_left le_sup_left
 have h:=vert.1
 rw [dirDist_chain_left l,dirDist.eq_def E] at h
 change _ ≤ size (S.edge p v x) - size E + _
 rw [← h,corner,stripe,inf_right_comm]
 exact le_of_eq (by unfold E edge; ring)
end Square
end BSD.P2.Edges.Opp.Stage
end CurveBSD
end
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Bundles.ALimit.Receipt
open SharedCat P2.H
open CategoryTheory CategoryTheory Limits
section
variable {C:Type*} [Category* C] [Abelian C]
  {U U' V W W':C} {f:U ⟶ V} {g:V ⟶ W}
private lemma left_iso {f':U' ⟶ V} (h:IsSES f g) (k:IsSES f' g):
  ∃ e:U ≅ U',e.hom ≫ f'=f:=by
 have:=h.mono
 have:=k.mono
 refine ⟨⟨k.lift _ h.zero,h.lift _ k.zero, ?_, ?_⟩,k.lift_f ..⟩
 · rw [← cancel_mono f,Category.assoc,h.lift_f,k.lift_f,Category.id_comp]
 · rw [← cancel_mono f',Category.assoc,k.lift_f,h.lift_f,Category.id_comp]
private lemma right_iso {g':V ⟶ W'} (h:IsSES f g) (k:IsSES f g'):
  ∃ e:W ≅ W',g ≫ e.hom=g':=by
 obtain ⟨e,he⟩:=left_iso k.op h.op
 exact ⟨e.unop,Quiver.Hom.op_inj he⟩
end
universe v
variable {I:Type v} {A:I → Arith.{v}} {u:Ultrafilter I}
 [CountablyIncomplete u] [∀ i,FrameCompat (A i)] (r:Receipt A u)
 {X:Fam A u} {U V:r.arith.C}
lemma represent_ses [Bundle V] {f:U ⟶ r.F.obj X} {g:r.F.obj X ⟶ V}
  (h:IsSES f g):
  ∃ (Y Z:Fam A u) (a:Y ⟶ X) (b:X ⟶ Z)
   (i:r.F.obj Y ≅ U) (p:r.F.obj Z ≅ V),
   r.F.map a=i.hom ≫ f∧r.F.map b ≫ p.hom=g:=by
 obtain ⟨Y,Z,a,b,k,e⟩:=presented (saturated_kernel g)
 have m:IsSES (r.F.map a) g:=⟨imker.mpr e,k.mono,h.epi⟩
 obtain ⟨i,hi⟩:=left_iso m h
 obtain ⟨p,hp⟩:=right_iso k m
 exact ⟨Y,Z,a,b,i,p,hi.symm,hp⟩
lemma represent (B:r.arith.C) [Bundle B]:
  ∃ X,Nonempty (r.F.obj X ≅ B):=by
 obtain ⟨X,M,i,p,_,_,_⟩:=r.span B
 obtain ⟨Y,_,_,_,e,_,_⟩:=r.represent_ses (.cokernel i)
 obtain ⟨_,Z,_,_,_,k,_⟩:=r.represent_ses (.kernel (e.hom ≫ p))
 exact ⟨Z,⟨k⟩⟩
lemma represent_out [Bundle V] (f:r.F.obj X ⟶ V):
  ∃ (Y:Fam A u) (a:X ⟶ Y) (e:r.F.obj Y ≅ V),r.F.map a ≫ e.hom=f:=by
 obtain ⟨T,⟨i⟩⟩:=r.represent V
 let s:=BinSum.std X T
 let t:=s.image r.F
 have:Epi (t.inr ≫ t.desc f i.hom):=by rw [t.inr_desc]; infer_instance
 have:=epi_of_epi t.inr (t.desc f i.hom)
 obtain ⟨_,Y,_,b,_,e,_,h⟩:=r.represent_ses (.kernel (t.desc f i.hom))
 exact ⟨Y,s.inl ≫ b,e,by rw [r.F.map_comp,Category.assoc,h]; exact t.inl_desc ..⟩
private lemma split {B:Arith} {C D:B.C} [Bundle D] {f:C ⟶ D} (g:D ⟶ C)
  (h:f ≫ g=𝟙 _):Mono f∧Bundle (cokernel f):=by
 let k:=cokernel.desc f (𝟙 D-g ≫ f) (by rw [Preadditive.comp_sub,Category.comp_id,
  ← Category.assoc,h,Category.id_comp,sub_self])
 have hk:k ≫ cokernel.π f=𝟙 _:=by
  rw [← cancel_epi (cokernel.π f)]
  simp [k]
 have:Mono (k ≫ cokernel.π f):=by rw [hk]; infer_instance
 have:Mono (f ≫ g):=by rw [h]; infer_instance
 have:=mono_of_mono k (cokernel.π f)
 exact ⟨mono_of_mono f g,Bundle.of_mono k inferInstance⟩
lemma represent_in [Bundle U] (f:U ⟶ r.F.obj X):
  ∃ (Y:Fam A u) (a:Y ⟶ X) (e:r.F.obj Y ≅ U),r.F.map a=e.hom ≫ f:=by
 obtain ⟨T,⟨i⟩⟩:=r.represent U
 let s:=BinSum.std X T
 let t:=s.image r.F
 have:Bundle t.pt:=inferInstanceAs (Bundle (r.F.obj s.pt))
 obtain ⟨_,_⟩:=split (t.snd ≫ i.hom) (f:=t.lift f i.inv) (by erw [← Category.assoc,t.lift_snd,i.inv_hom_id])
 obtain ⟨Y,_,a,_,e,_,h,_⟩:=r.represent_ses (.cokernel (t.lift f i.inv))
 exact ⟨Y,a ≫ s.fst,e,by rw [r.F.map_comp,h,Category.assoc, ← show t.fst=r.F.map s.fst from rfl,t.lift_fst]⟩
end CurveBSD.BSD.H.Bundles.ALimit.Receipt
end
noncomputable section
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Bundles.ALimit
open SharedCat P2.H
open CategoryTheory CategoryTheory Limits
open Filter Topology
section
variable {B:Arith} {X Y:B.C}
structure Linked (X Y:B.C):Prop where
 mass_eq:mass X=mass Y
 h0 (a:ℝ):dist (H0 X a) (H0 Y a)≤dist (deg X) (deg Y)
 h1 (a:ℝ):dist (H1 X a) (H1 Y a)≤dist (deg X) (deg Y)
lemma Linked.symm (h:Linked X Y):Linked Y X:=
 ⟨h.mass_eq.symm,fun a => by rw [dist_comm,dist_comm (deg _)]; exact h.h0 _,
  fun a => by rw [dist_comm,dist_comm (deg _)]; exact h.h1 _⟩
lemma linked_of_iso [Bundle X] (f:X ⟶ Y) [IsIso (B.η.map f)]:
  Linked X Y:=by
 have hm:mass X=mass Y:=len_iso (asIso (B.η.map f))
 have:=(mono_generic_iff f).mp inferInstance
 refine ⟨hm,fun a => ?_,fun a => ?_⟩
 · rw [dist_comm,dist_comm (deg _),Real.dist_eq,Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (H0_le_of_mono f a))]
   linarith only [H0_le_add_deg_sub f a,le_abs_self (deg Y-deg X)]
 · rw [dist_comm (deg _),Real.dist_eq,Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (H1_le_of_genEpi f a)),H1,H1,chi,chi,hm]
   linarith only [H0_le_of_mono f a,le_abs_self (deg Y-deg X)]
end
universe v
private lemma small {I:Type v} {u:Filter I} [u.NeBot] {s:ℕ → ℝ} {d:ℝ}
  (hs:Tendsto s atTop (𝓝 d)) {S:ℕ → I → ℝ → ℝ} {t:ℕ → ℝ → ℝ}
  (tail : ∀ n,Tail u (S n))
  (lim : ∀ n a,Tendsto (fun i => S n i a) u (𝓝 (t n a)))
  (bound : ∀ n m, n ≤ m → ∀ a, dist (t n a) (t m a) ≤ dist (s n) (s m))
  {ε:ℝ} (hε:0<ε):
  ∃ a, ∀ᶠ m in atTop,t m a<ε:=by
 obtain ⟨n,h⟩:=Metric.cauchySeq_iff.mp hs.cauchySeq _ (half_pos hε)
 obtain ⟨a,ha⟩:=tail n _ (half_pos hε)
 have ht:=le_of_tendsto (lim n a) (ha.mono fun _ => le_of_lt)
 refine ⟨a,(eventually_ge_atTop n).mono fun m hm => ?_⟩
 have hb:=(bound n m hm a).trans_lt (h n le_rfl m hm)
 rw [Real.dist_eq,abs_lt] at hb
 linarith only [hb,ht]
variable {I:Type v} {A:I → Arith.{v}} {u:Ultrafilter I}
private lemma select [CountablyIncomplete u] (p:ℕ → I → ℕ → Prop)
  (hp : ∀ k, ∀ᶠ n in atTop, ∀ᶠ i in u,p k i n):
  ∃ m:I → ℕ, ∀ k, ∀ᶠ i in u,p k i (m i):=by
 apply CountablyIncomplete.realize
 intro k
 obtain ⟨n,hn⟩:=((eventually_all_finite (Set.finite_Iic k)).mpr fun j _ => hp j).exists
 exact ((eventually_all_finite (Set.finite_Iic k)).mpr hn).mono fun i hi => ⟨n,hi⟩
structure Diagonal (X:ℕ → Fam A u) where
 m:I → ℕ
 large:Tendsto m u atTop
 mass_bound : ∃ M, ∀ᶠ i in u,mass ((X (m i)).rep i)≤M
 h0:Tail u (fun i => H0 ((X (m i)).rep i))
 h1:Tail u (fun i => H1 ((X (m i)).rep i))
abbrev Diagonal.obj {X:ℕ → Fam A u} (D:Diagonal X):Fam A u where
 rep i:=(X (D.m i)).rep i
 bundle _:=inferInstance
 bound:=D.mass_bound
 h0:=D.h0
 h1:=D.h1
lemma Receipt.diagonal [CountablyIncomplete u] [∀ i,FrameCompat (A i)]
  (r:Receipt A u) (X:ℕ → Fam A u)
  (h : ∀ n m, n ≤ m → Linked (r.F.obj (X n)) (r.F.obj (X m)))
  {d:ℝ} (hd:Tendsto (fun n => deg (r.F.obj (X n))) atTop (𝓝 d))
  (w:ℕ → I → ℝ) (hw : ∀ n,Tendsto (w n) u (𝓝 0)):
  ∃ D:Diagonal X,deg (r.F.obj D.obj)=d∧Tendsto (fun i => w (D.m i) i) u (𝓝 0):=by
 obtain ⟨δ,hpos,hδ⟩ : ∃ δ:ℕ → ℝ,(∀ k,0<δ k)∧(∀ ε>0, ∃ k,δ k≤ε):=by
  obtain ⟨δ,_,hp,ht⟩:=exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  exact ⟨δ,fun k => (hp k).1,fun _ hε => (ht.eventually (ge_mem_nhds hε)).exists⟩
 choose a ha using fun k => small hd (fun n => (X n).h0) (fun n => r.tendsto_H0 _)
  (fun _ _ hle => (h _ _ hle).h0) (hpos k)
 choose b hb using fun k => small hd (fun n => (X n).h1) (fun n => r.tendsto_H1 _)
  (fun _ _ hle => (h _ _ hle).h1) (hpos k)
 obtain ⟨M,hM⟩:=exists_gt (mass (r.F.obj (X 0)))
 let p (k:ℕ) (i:I) (n:ℕ):=
  k≤n∧mass ((X n).rep i)≤M∧H0 ((X n).rep i) (a k)<δ k ∧
  H1 ((X n).rep i) (b k)<δ k ∧
  dist (deg ((X n).rep i)) d<δ k∧dist (w n i) 0<δ k
 obtain ⟨m,hm⟩:=select p (fun k => by
  filter_upwards [eventually_ge_atTop k,ha k,hb k,
   Metric.tendsto_nhds.mp hd _ (hpos k)] with n hn ha hb hd
  rw [(h 0 n (Nat.zero_le _)).mass_eq] at hM
  filter_upwards [(r.tendsto_mass (X n)).eventually (ge_mem_nhds hM),
   (r.tendsto_H0 _ _).eventually (gt_mem_nhds ha),(r.tendsto_H1 _ _).eventually (gt_mem_nhds hb),
   (r.tendsto_deg _).eventually (Metric.isOpen_ball.mem_nhds hd),
   Metric.tendsto_nhds.mp (hw n) _ (hpos k)] with i hi a' b' d' w'
  exact ⟨hn,hi,a',b',d',w'⟩)
 let D:Diagonal X:={
  m:=m
  large:=tendsto_atTop.2 fun k => (hm k).mono fun _ hi => hi.1
  mass_bound:=⟨M,(hm 0).mono fun _ hi => hi.2.1⟩
  h0:=by
   intro ε hε
   obtain ⟨k,hk⟩:=hδ _ hε
   exact ⟨a k,(hm k).mono fun _ hi => hi.2.2.1.trans_le hk⟩
  h1:=by
   intro ε hε
   obtain ⟨k,hk⟩:=hδ _ hε
   exact ⟨b k,(hm k).mono fun _ hi => hi.2.2.2.1.trans_le hk⟩ }
 refine ⟨D,tendsto_nhds_unique (r.tendsto_deg _) (Metric.tendsto_nhds.mpr ?_),
  Metric.tendsto_nhds.mpr ?_⟩
 · intro ε hε
   obtain ⟨k,hk⟩:=hδ _ hε
   exact (hm k).mono fun _ hi => hi.2.2.2.2.1.trans_le hk
 · intro ε hε
   obtain ⟨k,hk⟩:=hδ _ hε
   exact (hm k).mono fun _ hi => hi.2.2.2.2.2.trans_le hk
end CurveBSD.BSD.H.Bundles.ALimit
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Bundles.ALimit
open SharedCat P2.H
open CategoryTheory CategoryTheory
open Filter Topology
universe v
namespace Chain
private inductive Dir | inc | dec
variable {d:Dir}
section
variable {C D:Type v} [SmallCategory C] [SmallCategory D] {X Y Z:C}
private def Step (d:Dir) (X Y:C):=match d with
 | .inc => X ⟶ Y
 | .dec => Y ⟶ X
private def step (d:Dir) (e:X ≅ Y):Step d X Y:=match d with
 | .inc => e.hom
 | .dec => e.inv
private def Step.map (F:C ⥤ D):Step d X Y → Step d (F.obj X) (F.obj Y):=match d with
 | .inc => F.map
 | .dec => F.map
private def Step.comp:Step d X Y → Step d Y Z → Step d X Z:=match d with
 | .inc => fun f g => f ≫ g
 | .dec => fun f g => g ≫ f
private lemma Step.map_comp (F:C ⥤ D) (f:Step d X Y) (g:Step d Y Z):
  (f.comp g).map F=(f.map F).comp (g.map F):=by
 cases d <;> exact F.map_comp ..
private lemma Step.map_step (F:C ⥤ D) (e:X ≅ Y):(step d e).map F=step d (F.mapIso e):=by
 cases d <;> rfl
private lemma Step.assoc {W:C} (f:Step d W X) (g:Step d X Y) (h:Step d Y Z):
  (f.comp g).comp h=f.comp (g.comp h):=by
 cases d
 · exact Category.assoc ..
 · exact (Category.assoc ..).symm
private local instance bxStepZero [Preadditive C]:Zero (Step d X Y):=by
 cases d <;> unfold Step <;> dsimp only <;> infer_instance
end
section
variable {B:Arith} {X Y Z:B.C}
private def Step.Good:Step d X Y → Prop:=match d with
 | .inc => fun f => IsIso (B.η.map f)
 | .dec => fun f => IsIso (B.η.map f)
private lemma Step.good_step (e:X ≅ Y):(step d e).Good:=by
 cases d <;> simp only [Good,step] <;> infer_instance
private lemma Step.Good.comp_iff {f:Step d X Y} {g:Step d Y Z} (h:f.Good):
  (f.comp g).Good ↔ g.Good:=by
 cases d with
 | inc =>
   change (X ⟶ Y) at f
   change (Y ⟶ Z) at g
   simp only [Good,Step.comp,Functor.map_comp] at *
   simp
 | dec =>
   change (Y ⟶ X) at f
   change (Z ⟶ Y) at g
   simp only [Good,Step.comp,Functor.map_comp] at *
   simp
private lemma Step.Good.linked {f:Step d X Y} [Bundle X] [Bundle Y] (h:f.Good):
  Linked X Y:=by
 cases d <;> simp only [Good] at h
 · exact linked_of_iso f
 · exact (linked_of_iso f).symm
private def Step.rnk:Step d X Y → ℝ:=match d with
 | .inc => fun f => rk (B.η.map f)
 | .dec => fun f => rk (B.η.map f)
private def Step.loss (f:Step d X Y):=dist (mass X) f.rnk+dist (mass Y) f.rnk
private lemma Step.loss_zero (f:Step d X Y):f.loss=0 ↔ f.Good:=by
 rw [loss,add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg,dist_eq_zero,dist_eq_zero,
  eq_comm (a:=mass X),eq_comm (a:=mass Y)]
 cases d <;>
  simp only [Good,rnk,mass,rk_eq_len_source_iff,rk_eq_len_target_iff,
   isIso_iff_mono_and_epi,and_comm]
end
variable {I:Type v} {A:I → Arith.{v}} {u:Ultrafilter I} [CountablyIncomplete u]
 [∀ i,FrameCompat (A i)] (r:Receipt A u)
section
variable {X Y:Fam A u}
private lemma map_congr {f g:Step d X Y}
  (h : ∀ᶠ i in u,f.map (Fam.ev A u i)=g.map (Fam.ev A u i)):
  f.map r.F=g.map r.F:=by
 cases d <;> exact r.map_congr h
omit [CountablyIncomplete u] [∀ i,FrameCompat (A i)] in
private lemma realize (s : ∀ i,Step d (X.rep i) (Y.rep i)):
  ∃ f:Step d X Y, ∀ i,f.map (Fam.ev A u i)=s i:=by
 cases d <;> exact ⟨⟨s⟩,fun _ => rfl⟩
private lemma rank_lim (f:X ⟶ Y):
  Tendsto (fun i => rk ((A i).η.map (f.rep i))) u
   (𝓝 (rk (r.arith.η.map (r.F.map f)))):=by
 rw [r.generic_map]
 exact Ultra.std_tendsto_rk X.gen Y.gen _
private lemma loss (f:Step d X Y):
  Tendsto (fun i => (f.map (Fam.ev A u i)).loss) u (𝓝 (f.map r.F).loss):=by
 have t:Tendsto (fun i => (f.map (Fam.ev A u i)).rnk) u (𝓝 (f.map r.F).rnk):=by
  cases d <;> exact rank_lim r f
 exact ((r.tendsto_mass X).dist t).add ((r.tendsto_mass Y).dist t)
end
section
variable (X:ℕ → Fam A u) (f : ∀ n,Step d (X n) (X (n+1)))
private def path {m n : ℕ} (hle : n ≤ m) : Step d (X n) (X m) :=
 Nat.decreasingInduction (motive:=fun n _ => Step d (X n) (X m))
  (fun n _ => (f n).comp) (step d (Iso.refl _)) hle
omit [CountablyIncomplete u] [∀ i,FrameCompat (A i)] in
private lemma path_next {m n : ℕ} (h : n+1 ≤ m) :
  path X f (Nat.le_of_succ_le h)=(f n).comp (path X f h):=by
 unfold path
 rw [Nat.decreasingInduction_succ_left]
private lemma path_good (hg : ∀ n, ((f n).map r.F).Good) {m n : ℕ} (h : n ≤ m) :
  ((path X f h).map r.F).Good:=by
 induction h using Nat.decreasingInduction with
 | self =>
   rw [path,Nat.decreasingInduction_self,Step.map_step]
   exact Step.good_step _
 | of_succ n h ih =>
   rw [path_next X f h,Step.map_comp,(hg n).comp_iff]
   exact ih
private lemma completed (hg : ∀ n,((f n).map r.F).Good)
  {a:ℝ} (ha:Tendsto (fun n => deg (r.F.obj (X n))) atTop (𝓝 a)):
  ∃ Y:r.arith.C,Bundle Y∧deg Y=a ∧
   ∃ k : ∀ n,Step d (r.F.obj (X n)) Y,(∀ n,(k n).Good) ∧
    ∀ n,((f n).map r.F).comp (k (n+1))=k n:=by
 let w n i:=((path X f (Nat.zero_le n)).map (Fam.ev A u i)).loss
 obtain ⟨D,he,hw⟩:=r.diagonal X (fun _ _ h => (path_good r X f hg h).linked)
  ha w (fun n => by
   have t:=loss r (path X f (Nat.zero_le n))
   rwa [Step.loss_zero _ |>.mpr (path_good r X f hg _)] at t)
 choose k hk using fun n => realize (d:=d) (X:=X n) (Y:=D.obj)
  (fun i => if h:n≤D.m i then (path X f h).map (Fam.ev A u i) else (@Zero.zero _ bxStepZero))
 have comp (n):((f n).map r.F).comp ((k (n+1)).map r.F)=(k n).map r.F:=by
  rw [← Step.map_comp]
  apply map_congr
  filter_upwards [D.large.eventually (eventually_ge_atTop (n+1))] with i hi
  rw [Step.map_comp,hk,hk,dite_eq_left hi,dite_eq_left (Nat.le_of_succ_le hi),
   path_next X f hi,Step.map_comp]
 refine ⟨_,inferInstance,he,fun n => (k n).map r.F, ?_,comp⟩
 intro n
 induction n with
 | zero =>
   rw [← Step.loss_zero]
   refine tendsto_nhds_unique (loss r _) (hw.congr fun i => ?_)
   rw [hk,dite_eq_left (Nat.zero_le _)]
 | succ n ih => exact (hg n).comp_iff.mp ((comp n).symm ▸ ih)
end
private lemma lift {X Y:r.arith.C} [Bundle Y] (f:Step d X Y)
  (T:Fam A u) (i:X ≅ r.F.obj T):
  ∃ (U:Fam A u) (j:Y ≅ r.F.obj U) (g:Step d T U),
    (step d i).comp (g.map r.F)=f.comp (step d j):=by
 cases d with
 | inc =>
   change (X ⟶ Y) at f
   obtain ⟨U,g,e,h⟩:=r.represent_out (i.inv ≫ f)
   refine ⟨U,e.symm,g, ?_⟩
   change i.hom ≫ r.F.map g=f ≫ e.inv
   rw [← cancel_mono e.hom,Category.assoc,h,Iso.hom_inv_id_assoc,
    Category.assoc,Iso.inv_hom_id,Category.comp_id]
 | dec =>
   change (Y ⟶ X) at f
   obtain ⟨U,g,e,h⟩:=r.represent_in (f ≫ i.hom)
   refine ⟨U,e.symm,g, ?_⟩
   change r.F.map g ≫ i.inv=e.hom ≫ f
   rw [h,Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
private lemma complete (X:ℕ → r.arith.C) [∀ n,Bundle (X n)] (f : ∀ n,Step d (X n) (X (n+1)))
  (hg : ∀ n,(f n).Good) {a:ℝ} (ha:Tendsto (fun n => deg (X n)) atTop (𝓝 a)):
  ∃ Y:r.arith.C,Bundle Y∧deg Y=a ∧
   ∃ k : ∀ n,Step d (X n) Y,(∀ n,(k n).Good) ∧
    ∀ n,(f n).comp (k (n+1))=k n:=by
 obtain ⟨T,⟨i⟩⟩:=r.represent (X 0)
 choose U j g' h using fun n => lift r (f n)
 let p : ∀ n,Σ W,X n ≅ r.F.obj W:=Nat.rec ⟨T,i.symm⟩ fun n x => ⟨_,j n x.1 x.2⟩
 let s n:=step d (p n).2
 let g (n):Step d (p n).1 (p (n+1)).1:=g' n _ (p n).2
 have hs n:(s n).Good:=Step.good_step _
 have fac n:(s n).comp ((g n).map r.F)=(f n).comp (s (n+1)):=h n _ _
 obtain ⟨Y,b,e,k,hk,c⟩:=completed r _ g (fun n => (hs n).comp_iff.mp (by
  rw [fac,(hg n).comp_iff]; exact hs _)) (ha.congr fun n => deg_iso (p n).2)
 refine ⟨Y,b,e,fun n => (s n).comp (k n),fun n => (hs n).comp_iff.mpr (hk n),fun n => ?_⟩
 rw [← Step.assoc, ← fac,Step.assoc,c]
end Chain
lemma Receipt.chainComplete {I:Type v} {A:I → Arith.{v}} {u:Ultrafilter I}
  [CountablyIncomplete u] [∀ i,FrameCompat (A i)] (r:Receipt A u):
  ChainComplete r.arith:=by
 constructor
 · intro X _ f hf a h
   obtain ⟨Y,b,e,g,hg,comp⟩:=Chain.complete (d := .inc) r X f hf h
   exact ⟨Y,b,e,g,comp,hg⟩
 · intro X _ f hf a h
   obtain ⟨Y,b,e,g,hg,comp⟩:=Chain.complete (d := .dec) r X f hf h
   exact ⟨Y,b,e,g,comp,hg⟩
end CurveBSD.BSD.H.Bundles.ALimit
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Bundles.ALimit
open CurveBSD
open SharedCat P2.H
open CategoryTheory CategoryTheory Limits MonoidalCategory
open Filter Topology
universe v
variable {I:Type v} {A:I → Arith.{v}} {u:Ultrafilter I}
namespace Construction
section
variable {C:I → Type v} [∀ i,SmallCategory (C i)] [∀ i,Abelian (C i)]
 [∀ i,Length (C i)] {V:Ultra C} {X Y Z:V.UL}
 {l:Subobject X → Subobject Z} {r:Subobject Y → Subobject Z}
 {ls : ∀ i,Subobject (X.rep i) → Subobject (Z.rep i)}
 {rs : ∀ i,Subobject (Y.rep i) → Subobject (Z.rep i)}
private lemma lifts (hl : ∀ x,l (V.cut X x)=V.cut Z (fun i => ls i (x i)))
  {w:I → ℝ} (hw:V.ScaledBy w) (p:Tilt (Subobject X)):
  ∃ q,Tilt.Fits w X q p∧Tilt.Fits w Z (fun i => (q i).via (ls i)) (p.via l):=by
 induction p with
 | nil => exact ⟨fun _ => [],Tilt.fits_nil,Tilt.fits_nil⟩
 | cons i p ih =>
   obtain ⟨x,a⟩:=i
   obtain ⟨S,rfl⟩:=V.cut_surjective X x
   obtain ⟨q,hq,h⟩:=ih
   rw [Tilt.via_cons,hl]
   exact ⟨_,hq.cons hw S a,h.cons hw _ _⟩
variable [∀ i,Length.Complete (C i)]
  {D:Degree (Subobject X)} {E:Degree (Subobject Y)} {P:Degree (Subobject Z)}
  {Ds : ∀ i,Degree (Subobject (X.rep i))}
  {Es : ∀ i,Degree (Subobject (Y.rep i))}
  {Ps : ∀ i,Degree (Subobject (Z.rep i))}
private lemma callLimit {w:I → ℝ} (h:Relaxed w X Ds D):
  Degree.CallLimit V.u w Ds D:=by
 refine ⟨h.scaled.mono fun _ hi => hi.1, ?_,h.tendsto_top,h.tendsto_call⟩
 simpa only [V.cut_top] using h.scaled.tendsto_size X (fun _ => ⊤)
private lemma frame [CountablyIncomplete V.u]
  (hd:Relaxed (fun _ => 1) X Ds D)
  (he:Relaxed (fun _ => 1) Y Es E)
  (hp:Relaxed (fun _ => 1) Z Ps P)
  (hl : ∀ x,l (V.cut X x)=V.cut Z (fun i => ls i (x i)))
  (hr : ∀ x,r (V.cut Y x)=V.cut Z (fun i => rs i (x i)))
  (h : ∀ i,Frame (Ds i) (Es i) (Ps i) (ls i) (rs i)):
  Frame D E P l r where
 upper p q s:=by
  obtain ⟨p',bp,bp'⟩:=lifts hl hd.scaled p
  obtain ⟨q',bq,bq'⟩:=lifts hr hd.scaled q
  refine le_of_tendsto_of_tendsto' ((hp.tilt (bp'.append bq')).tendsto_call s)
   ((callLimit (hd.tilt bp)).conv (callLimit (he.tilt bq)) s) (fun i => ?_)
  simpa only [one_mul] using (h i).upper (p' i) (q' i) s
 lower_l x hx:=by
  obtain ⟨S,rfl,hs,t⟩:=hd.recover hx
  rw [hl]
  refine hp.le _ ((t.mul (callLimit he).mass).add
   ((hd.scaled.tendsto_size X S).mul he.tendsto_top)) ?_
  filter_upwards [hs] with i hi
  simpa only [one_mul] using Degree.coe_le_iff.mp ((h i).lower_l _ hi)
 lower_r x hx:=by
  obtain ⟨S,rfl,hs,t⟩:=he.recover hx
  rw [hr]
  refine hp.le _ ((hd.tendsto_top.mul (he.scaled.tendsto_size Y S)).add
   ((callLimit hd).mass.mul t)) ?_
  filter_upwards [hs] with i hi
  simpa only [one_mul] using Degree.coe_le_iff.mp ((h i).lower_r _ hi)
 rect x y:=by
  obtain ⟨S,rfl⟩:=V.cut_surjective X x
  obtain ⟨T,rfl⟩:=V.cut_surjective Y y
  rw [hl,hr,← V.cut_inf]
  refine tendsto_nhds_unique (hd.scaled.tendsto_size _ _) ?_
  exact ((hd.scaled.tendsto_size X S).mul (hd.scaled.tendsto_size Y T)).congr
   fun i => by rw [(h i).rect,one_mul,one_mul,one_mul]
 l_inf x y:=by
  obtain ⟨S,rfl⟩:=V.cut_surjective _ x
  obtain ⟨T,rfl⟩:=V.cut_surjective _ y
  rw [← V.cut_inf,hl,hl,hl, ← V.cut_inf]
  exact congrArg _ (funext fun i => (h i).l_inf ..)
 l_sup x y:=by
  obtain ⟨S,rfl⟩:=V.cut_surjective _ x
  obtain ⟨T,rfl⟩:=V.cut_surjective _ y
  rw [← V.cut_sup,hl,hl,hl, ← V.cut_sup]
  exact congrArg _ (funext fun i => (h i).l_sup ..)
 r_inf x y:=by
  obtain ⟨S,rfl⟩:=V.cut_surjective _ x
  obtain ⟨T,rfl⟩:=V.cut_surjective _ y
  rw [← V.cut_inf,hr,hr,hr, ← V.cut_inf]
  exact congrArg _ (funext fun i => (h i).r_inf ..)
 r_sup x y:=by
  obtain ⟨S,rfl⟩:=V.cut_surjective _ x
  obtain ⟨T,rfl⟩:=V.cut_surjective _ y
  rw [← V.cut_sup,hr,hr,hr, ← V.cut_sup]
  exact congrArg _ (funext fun i => (h i).r_sup ..)
 l_top:=by
  rw [← V.cut_top X,hl, ← V.cut_top Z]
  exact congrArg _ (funext fun i => (h i).l_top)
 r_top:=by
  rw [← V.cut_top Y,hr, ← V.cut_top Z]
  exact congrArg _ (funext fun i => (h i).r_top)
end
section
variable {B:Arith} {X Y:B.C}
private lemma degree_iso (f:X ⟶ Y) [IsIso f] (P:Cut X):
  cutDegree (pushCut f P)=cutDegree P:=by
 have rat:Rational (pushCut f P) ↔ Rational P:=by
  refine ⟨fun h => ?_,fun h => h.push _⟩
  exact (pullCut_pushCut_of_mono f P) ▸ h.pull f
 unfold cutDegree
 by_cases h:Rational P
 · simp [rat,h,h.cutDeg_push_iso]
 · simp [rat,h]
private lemma degree_sum (s:BinSum X Y) (P:Cut X) (Q:Cut Y):
  cutDegree (X:=s.pt) ((s.image B.η).subobj P Q)=cutDegree P+cutDegree Q:=by
 let S:Cut s.pt:=(s.image B.η).subobj P Q
 have e:S=pullCut s.fst P⊓pullCut s.snd Q:=(s.image B.η).subobj_eq_pull ..
 have rat:Rational S ↔ Rational P∧Rational Q:=by
  refine ⟨fun h => ⟨?_, ?_⟩,fun h => e.symm ▸ ((h.1.pull _).inf (h.2.pull _))⟩
  · rw [show P=pushCut s.fst S from ((s.image B.η).push_fst ..).symm]
    exact h.push _
  · rw [show Q=pushCut s.snd S from ((s.image B.η).push_snd ..).symm]
    exact h.push _
 change cutDegree S=_
 unfold cutDegree
 by_cases h:Rational P
 · by_cases k:Rational Q
   · rw [ite_eq_left (rat.mpr ⟨h,k⟩),ite_eq_left h,ite_eq_left k, ← WithBot.coe_add,WithBot.coe_eq_coe]
     rw [cutDeg,e,(h.pull s.fst).sat_inf (k.pull _),h.sat_pull,k.sat_pull,
       ← s.subobj_eq_pull]
     exact (deg_iso ((s.subSum (sat P) (sat Q)).iso (BinSum.std ..))).trans (deg_biprod ..)
   · simp [rat,k]
 · simp [rat,h]
end
variable [∀ i,FrameCompat (A i)]
private abbrev evG (A:I → Arith.{v}) (u:Ultrafilter I) (i:I):
  Fam A u ⥤ (A i).G:=
 Fam.ev A u i ⋙ (A i).η
private abbrev deco (A:I → Arith.{v}) (u:Ultrafilter I) [∀ i,FrameCompat (A i)]:=
 Decoration.trivial (Fam A u)
private abbrev mark (X:Fam A u):(deco A u).Mark X:=
 PUnit.unit
private def component (A:I → Arith.{v}) (u:Ultrafilter I) [∀ i,FrameCompat (A i)] (i:I):
  Scheme (deco A u) (evG A u i) where
 degree {X} _:=cutD (X.rep i)
 sum {X Y} _ _:=degree_sum ((BinSum.std X Y).image (Fam.ev A u i))
 invariant {_ _ _ _ e} _:=degree_iso (B:=A i) ((Fam.ev A u i).mapIso e).hom
omit [∀ i,FrameCompat (A i)] in
private lemma lands:(U A u).Lands (evG A u):=
 fun X => X.gen.2
private abbrev generic (A:I → Arith.{v}) (u:Ultrafilter I):=
 (U A u).into (evG A u) lands
open Functor.LaxMonoidal
private lemma ε_generic:
  ε (generic A u)=(U A u).arrow (𝟙_ _) (𝟙_ (Fam A u)).gen (fun i => ε (A i).η):=by
 refine ((U A u).into_ε _ lands).trans (congrArg _ (funext fun i => ?_))
 erw [comp_ε,Fam.ev_ε,(A i).η.map_id,Category.comp_id]
private lemma μ_generic (X Y:Fam A u):
  μ (generic A u) X Y=(U A u).arrow (X.gen ⊗ Y.gen) (X ⊗ Y).gen
   (fun i => μ (A i).η (X.rep i) (Y.rep i)):=by
 refine ((U A u).into_μ _ lands _ _).trans (congrArg _ (funext fun i => ?_))
 erw [comp_μ,Fam.ev_μ,(A i).η.map_id,Category.comp_id]
private lemma tensor (X Y:Fam A u) (P : ∀ i,Cut (X.rep i)) (Q : ∀ i,Cut (Y.rep i)):
  (((U A u).cut X.gen P).tensor ((U A u).cut Y.gen Q)).push (μ (generic A u) X Y) =
   (U A u).cut (X ⊗ Y).gen (fun i => (BSD.P2.H.tensorCut (P i) (Q i))):=by
 erw [μ_generic, ← Ultra.cut_tensor, ← Ultra.cut_push]
 exact congrArg _ (funext fun i => (tensorCut_eq_push (P i) (Q i)).symm)
private lemma left (X Y:Fam A u) (P : ∀ i,Cut (X.rep i)):
  leftCut (generic A u) (X:=X) Y ((U A u).cut X.gen P) =
   (U A u).cut (X ⊗ Y).gen (fun i => cylL (P i) (Y.rep i)):=by
 refine Eq.trans ?_ (tensor X Y P (fun _ => ⊤))
 rw [leftCut,Ultra.cut_top,Subobject.tensor_top,Subobject.image_comp]
 rfl
private lemma right (X Y:Fam A u) (Q : ∀ i,Cut (Y.rep i)):
  rightCut (generic A u) X (Y:=Y) ((U A u).cut Y.gen Q) =
   (U A u).cut (X ⊗ Y).gen (fun i => cylR (X.rep i) (Q i)):=by
 refine Eq.trans ?_ (tensor X Y (fun _ => ⊤) Q)
 rw [rightCut,Ultra.cut_top,Subobject.top_tensor,Subobject.image_comp]
 rfl
private abbrev Sch (A:I → Arith.{v}) (u:Ultrafilter I) [∀ i,FrameCompat (A i)]:=
 Scheme (deco A u) (generic A u)
private def Good (s:Sch A u):Prop:=
 ∀ X:Fam A u,Relaxed (fun _ => 1) X.gen (fun i => cutD (X.rep i)) (s.degree (mark X))
omit [∀ i,FrameCompat (A i)] in
private lemma ui (X:Fam A u):
  SlopeUI u (fun _ => 1) (fun i => cutD (X.rep i)):=by
 constructor
 · intro ε hε
   obtain ⟨a,h⟩:=X.h1 _ hε
   exact ⟨-a,by simpa [put_cutD] using h⟩
 · intro ε hε
   obtain ⟨b,k⟩:=X.h0 _ hε
   exact ⟨-b,by simpa [call_cutD] using k⟩
variable [CountablyIncomplete u]
private lemma exists_good : ∃ s:Sch A u,Good s:=by
 obtain ⟨s,h⟩:=Scheme.exists_relaxed lands (component A u) Ultra.std_scaledBy
  (fun {X} _ => ui X)
 exact ⟨s,fun X => h (mark X)⟩
private lemma framed {s:Sch A u} (h:Good s):s.Framed:=by
 intro X Y x y
 exact frame (X:=X.gen) (Y:=Y.gen) (Z:=(X ⊗ Y).gen)
  (ls:=fun i (P:Cut (X.rep i)) => cylL P (Y.rep i))
  (rs:=fun i (Q:Cut (Y.rep i)) => cylR (X.rep i) Q)
  (h X) (h Y) (h (X ⊗ Y)) (left X Y) (right X Y)
  (fun i => FrameCompat.frame (X.rep i) (Y.rep i))
variable {s:Sch A u} (m:s.Model)
private abbrev pattern (A:I → Arith.{v}) (u:Ultrafilter I)
  [∀ i,FrameCompat (A i)]:
  (deco A u).Pattern (𝟭 (Fam A u)) where
 mark:=mark
 shear _:=trivial
 tensor _ _:=trivial
 unit:=trivial
private abbrev F:=m.functor (pattern A u)
private def setup:Setup A u where
 category:=m.category
 aboveData:=m.structureOver
 fiber X:=m.fiber (mark X)
 map:=(F m).map
 map_id:=(F m).map_id
 map_comp:=(F m).map_comp
private lemma generic_map {X Y:Fam A u} (f:X ⟶ Y):
  m.arith.η.map ((F m).map f) =
   (U A u).arrow X.gen Y.gen (fun i => (A i).η.map (f.rep i)):=
 m.generic_map _ _
private lemma generic_ε:
  ε m.arith.η ≫ m.arith.η.map (ε (F m)) =
   (U A u).arrow (𝟙_ _) (𝟙_ (Fam A u)).gen (fun i => ε (A i).η):=by
 rw [m.generic_ε]
 simp
 exact ε_generic
private lemma generic_μ (X Y:Fam A u):
  μ m.arith.η ((F m).obj X) ((F m).obj Y) ≫ m.arith.η.map (μ (F m) X Y) =
   (U A u).arrow (X.gen ⊗ Y.gen) (X ⊗ Y).gen
    (fun i => μ (A i).η (X.rep i) (Y.rep i)):=by
 rw [m.generic_μ]
 simp
 exact μ_generic ..
private lemma relaxed (h:Good s) (X:Fam A u):
  Relaxed (fun _ => 1) X.gen (fun i => cutD (X.rep i)) (@cutD m.arith (m.obj (mark X)) (m.bundle_obj (mark X))):=by
 erw [m.cutD_obj (mark X)]
 exact h X
private def receipt (h:Good s):Receipt A u where
 r:=setup m
 frameCompat':=m.frameCompat
 additive':=inferInstanceAs (F m).Additive
 braided':=inferInstanceAs (F m).Braided
 bundle' X:=m.bundle_obj (mark X)
 span' B h:=by
  have:Bundle (A:=m.arith) B:=h
  obtain ⟨X,_,M,i,p,t⟩:=m.exists_interval B
  exact ⟨X,M,i,p,t⟩
 relaxed':=relaxed m h
 generic_map':=generic_map m
 generic_ε':=generic_ε m
 generic_μ':=generic_μ m
lemma exists_receipt (A:I → Arith.{v}) (u:Ultrafilter I)
  [CountablyIncomplete u] [∀ i,FrameCompat (A i)]:
  Nonempty (Receipt A u):=by
 obtain ⟨s,h⟩:=exists_good (A:=A) (u:=u)
 obtain ⟨m⟩:=s.exists_model (framed h)
 exact ⟨receipt m h⟩
end Construction
end CurveBSD.BSD.H.Bundles.ALimit
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Row
open H2
section
variable {G:Rig} {S:Raw G} [S.Geo] {A B:G}
lemma cross_le_gap (x:S.pt A) {a b:S.pt B} {t}
  (h : a ≤ b) (k : b ≤ shift t a) :
  cross 0 x a b≤t*gap x 0:=
 calc
  _≤cross 0 (x⊔0) a b:=by
   rw [← add_cross_left 0 x (x⊔0)]
   exact le_add_of_nonneg_right (cross_nonneg le_sup_left h)
  _≤cross 0 (x⊔0) a (shift t a):=by
   rw [← add_cross_right _ _ a b (shift t a)]
   exact le_add_of_nonneg_right (cross_nonneg le_sup_right k)
  _=_:=by rw [cross_comm,cross_shift,cross_self_left,zero_add];rfl
lemma pure_of_upper [S.AllTight] (x:S.pt A)
  (h : ∀ {B : G} {a b : S.pt B} {t : ℝ}, 0 ≤ t → a ≤ b → b ≤ shift t a →
   cross 0 x a b≤vol x*(vol b-vol a)):PureMean x:=by
 have eq {B : G} {a b : S.pt B} {t : ℝ} (ht : 0 ≤ t) (hab : a ≤ b) (k : b ≤ shift t a) :
   cross 0 x a b=vol x*(vol b-vol a):=by
  refine (h ht hab k).antisymm ?_
  have hc:=h ht k (shift_mono le_rfl hab)
  rw [vol_shift,Raw.mass_eq] at hc
  have r:=add_cross_right 0 x a b (shift t a)
  rw [cross_comm _ _ a (shift t a),cross_shift,cross_self_left,vol_zero] at r
  linarith
 rw [pureMean_iff]
 intro B a b
 refine (isClosed_eq (f:=cross 0 x a) (g:=fun w => vol x*(vol w-vol a))
    (CurveBSD.Continuous.hCross continuous_const continuous_const continuous_const continuous_id')
    (continuous_const.mul (continuous_vol.sub continuous_const))).closure_subset_iff.mpr ?_ (near a b)
 intro w hw
 change cross 0 x a w=_
 obtain ⟨r,hr,hl,hu⟩:=hw
 have hs : a ≤ shift r a := by simpa using shift_mono hr (le_refl a)
 have hw' : shift r a ≤ shift (2*r) w := by
  have hh:=shift_mono (le_refl (2*r)) hl
  rwa [shift_shift,show 2*r + -r=r by ring] at hh
 have k:=add_cross_right 0 x a w (shift r a)
 rw [eq hr hs le_rfl,eq (by positivity) hu hw'] at k
 linarith
lemma pure_restr {C:G} (s:SumFrame A B C) {z:S.pt C}
  (h:PureMean z) (k:PureMean ((BSD.H2.Raw.proj _) s z)):PureMean ((BSD.H2.Raw.restr _) s z):=by
 rw [pureMean_iff]
 intro V a b
 have t:=cross_grade s z a b
 rw [k.eq,h.eq,← Raw.vol_grade s z] at t
 apply mul_left_cancel₀ (share_pos B A).ne'
 linarith
end
open Flat H2 CategoryTheory MonoidalCategory
open Mat hiding pull pull_one
open Band
open scoped Classical
variable {I J K R:Type} [Nonempty I] [Field K] {M:Menu I} [CommRing R] [CharZero R]
 {X Y Z W X' Y' Z':M.rig R}
namespace Venue
variable (v:Venue J K M R)
instance:v.raw.AllTight:=⟨fun _ => inferInstance⟩
open Plane hiding shift
open Filter Filter Topology
variable {v} {p:Plane v.hub (v.shape X)} {s:v.raw.pt X}
 {a b:v.raw.completion.pt Y} {t:ℝ}
private lemma gap_origin {d} (hd:0<d) (hp:Frayed v.axis (v.lot X) p)
  (hq:Q v.axis (v.lot X) d p (base _ _)≤wt X)
  (hs:Holds s (sheet p)):gap (v.raw.cmp s) 0≤d:=by
 have k:=curve.sharp hp (Opp.origin (v.fits X)) (v.hub.limited_one _) hd 0
 rw [zero_div,Real.exp_zero,mul_one,Plane.act_one,curve,hp.ready.raise_zero] at k
 rw [gap,← v.raw.cmp_zero X,← v.raw.cmp_sup,Raw.vol_cmp,Raw.vol_cmp,← gap,
  hs.gap (v.holds_zero _),div_le_iff₀ (wt_pos X)]
 exact k.trans (mul_le_mul_of_nonneg_left hq hd.le)
private lemma nonpos {d} (hd:0<d) (hp:Frayed v.axis (v.lot X) p)
  (hq:Q v.axis (v.lot X) d p (base _ _)≤wt X)
  (hs : Holds s (sheet p)) (ht : 0 ≤ t) (h : a ≤ b) (k : b ≤ shift t a) :
  cross 0 (v.raw.cmp s) a b≤0:=by
 have bound (n:ℕ):2^n*cross 0 (v.raw.cmp s) a b≤t*d:=by
  induction n generalizing X with
  | zero =>
    rw [pow_zero,one_mul]
    exact (cross_le_gap _ h k).trans (mul_le_mul_of_nonneg_left (gap_origin hd hp hq hs) ht)
  | succ n ih =>
    have ss:Holds ((BSD.H2.Device.ten _ s s)) (sheet (p.ten p)):=by
     rw [← bind_sheet]
     exact hs.ten hs
    have q:Q v.axis (v.lot X*v.lot X) d (p.ten p) (base v.hub (v.shape X*v.shape X)) ≤
      wt (X ⊗ X):=by
     rw [← ten_base,wt_tensor,Q_ten hd hp.full.good (.origin (v.fits X))
      hp.full.good (.origin (v.fits X))]
     exact mul_le_mul hq hq Q_nonneg (wt_pos _).le
    have r:=ih (X:=X ⊗ X) (hp.ten hp) q ss
    rw [Raw.cmp_ten,← v.raw.completion.ten_zero_zero X X,cross_ten_left,← two_mul] at r
    rwa [pow_succ,mul_assoc]
 by_contra! hg
 obtain ⟨n,r⟩:=pow_unbounded_of_one_lt
  (t*d/cross 0 (v.raw.cmp s) a b) (show (1:ℝ)<2 by norm_num)
 exact ((div_lt_iff₀ hg).mp r).not_ge (bound n)
lemma pure_frayed (hp:Frayed v.axis (v.lot X) p) (hs:Holds s (sheet p)):
  PureMean (v.raw.cmp s):=by
 apply pure_of_upper
 intro Y a b t ht h k
 rw [Raw.vol_cmp]
 apply ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
  (s:=Set.Ioi (vol s)) tendsto_id).mul_const _)
 filter_upwards [self_mem_nhdsWithin] with r hr
 have hv:V v.axis (v.lot X) p + -r*(v.lot X).size v.hub (v.shape X)<0:=by
  change vol s<r at hr
  rw [hs.vol,total,hp.value,div_lt_iff₀ (wt_pos _)] at hr
  rw [v.size_wt]
  linarith
 obtain ⟨d,hd,hd'⟩:=((eventually_gt_atTop (0:ℝ)).and
  ((hp.full.origin_limit.shift (-r)).slope_lim.eventually (gt_mem_nhds hv))).exists
 have q:Q v.axis (v.lot X) d (Plane.shift (-r) p) (base _ _)≤wt X:=by
  unfold slope at hd'
  rw [v.size_wt] at hd'
  exact (sub_neg.mp (neg_of_mul_neg_right hd' hd.le)).le
 have hh:=hs.shift (-r)
 rw [raise_sheet] at hh
 have g:=nonpos hd (hp.shift _) q hh ht h k
 rw [Raw.cmp_shift,cross_shift] at g
 rw [id_eq]
 linarith only [g]
lemma find_reg {A:Shape J} (ha:(v.lot X).Whole A):
  ∃ Y,Gd X Y∧Nonempty (Reindex A (v.shape Y)):=by
 obtain ⟨_,h,ha⟩:=ha
 obtain ⟨Y,g,e⟩:=gd_count X _ h
 exact ⟨Y,g,Reindex.of_card_eq fun j => by rw [v.card,ha,e,← v.lot_eq g]⟩
lemma witness {x:v.Bands X} (h:v.Valid X x):
  ∃ Y,Gd X Y ∧ ∃ p:Plane v.hub (v.shape X+v.shape Y),
   Frayed v.axis (v.lot X) p∧pull (inl _ _ K) (sheet p)=x:=by
 obtain ⟨C,p,hp,rfl⟩:=h.out
 obtain ⟨D,hd⟩:=hp.fits.right.pad
 obtain ⟨Y,g,⟨e⟩⟩:=find_reg hd
 have hp':=hp.sum (Aligned.origin hd.fits.right).frayed
 have r:=((v.hub.parts_left (v.shape X) C).incl
  (v.hub.parts_left _ D)).frame.symm.basis
 have b:=((v.hub.frame_one (v.shape X)).bidi (v.hub.frame_mat e)).basis
 refine ⟨Y,g,_,(hp'.basis r).basis b,?_⟩
 rw [b.sheet_pull,pull_pull,bidi_inl,mm_one,r.sheet_pull,pull_pull,cols_inl,
   ← pull_pull,sheet_sum,inl_blockSum]
lemma pure_seat (s:v.raw.pt X):PureMean (v.raw.cmp s):=by
 obtain ⟨x,hx⟩:=Seat.exists_rep s
 obtain ⟨Y,g,p,hp,rfl⟩:=witness hx.ok
 let Z:=Menu.sum X Y g
 let r:SumFrame Y X Z:=(Menu.frame g).swap
 let u:v.raw.pt Z:=v.usher Z hp.ready
 have hu:Holds u (sheet p):=v.holds_usher Z _
 have hr:(BSD.H2.Raw.restr _) r u=s:=(hu.restr r).eq hx (by
  change pull (v.mat (Menu.frame g).inl) _=_
  erw [v.mat_inl g])
 rw [← hr,Raw.cmp_restr]
 refine pure_restr r (pure_frayed hp hu) ?_
 rw [← Raw.cmp_proj]
 have ht:=hu.proj r
 have parts:=(v.parts r).swap
 rw [parts.split.pushes] at ht
 apply pure_frayed _ ht
 exact Frayed.proj (by rw [← v.lot_eq g]; exact hp) parts.split
instance:v.raw.Factor:=by
 constructor
 intro X Y x x' y y'
 have h:=(pure_seat x).between (pure_seat x') (v.raw.cmp y) (v.raw.cmp y')
 simpa [cross,← Raw.cmp_ten] using h
end Venue
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level} {C:Casting} {ω:Sample}
open Classical in
def recolor (F:Level) (v:IPlace L) (x:F.Time):L.Time:=
 ⟨x.t,if x.g=1 then 1 else v.conjOver ℚ⟩
variable {v:IPlace L}
lemma recolor_one:recolor F v 1=1:=TimeType.ext rfl (by simp [recolor])
lemma recolor_g (x):(recolor F v x).g=1 ↔ x.g=1:=by
 simp [recolor,conj_distinct]
lemma recolor_meas:Measurable (recolor F v):=by
 classical
 have c:Continuous (recolor F v):=
  TimeType.continuous_mk TimeType.continuous_t
   ((continuous_of_discreteTopology (f:=fun g => if g=1 then 1 else v.conjOver ℚ)).comp
    TimeType.continuous_g)
 exact c.measurable
lemma recolor_gamma (w:IPlace F) (v:IPlace L) (I:Set L.Time):
  gamma F (.infinite w) (recolor F v ⁻¹' I)=gamma L (.infinite v) I:=by
 simp [gamma_infinite_apply,recolor,conj_distinct]
lemma Scene.recolor_xi (S:C.Scene ω) (hv:C.Lit ω (.infinite v))
  {I:Set L.Time} (hi:MeasurableSet I) (ne:1∉I) (F:Level):
  C.xi F ω (recolor F v ⁻¹' I)=C.xi L ω I:=by
 have f:F≤F⊔L:=le_sup_left
 have l:L≤F⊔L:=le_sup_right
 obtain ⟨_ | w,hw,e⟩:=hv.lift l
 · cases e
 have ev:Level.belowI l w=v:=Place.infinite.inj e
 rw [← S.project f _ (hi.preimage recolor_meas) (by simpa [recolor_one]),
  ← S.project l _ hi ne]
 apply measure_congr
 filter_upwards [S.support _ _ hw] with x hx
 apply Iff.of_eq
 change (recolor F v (Level.restrTime f x)∈I)=(Level.restrTime l x∈I)
 suffices h:recolor F v (Level.restrTime f x)=Level.restrTime l x from congrArg (· ∈ I) h
 refine TimeType.ext rfl ?_
 rw [Place.smul_infinite] at hx
 classical
 change (if Level.restr f x.g=1 then 1 else v.conjOver ℚ)=Level.restr l x.g
 rcases IPlace.smul_eq_iff.mp (Place.infinite.inj hx) with c|c
 · simp [c]
 · rw [c,Level.restr_conjOver f w,Level.restr_conjOver l w,ite_eq_right (conj_distinct _),ev]
def shadow (F:Level) (u:Place ℚ):=box F (window u)∩{x | x.g≠1}
lemma shadow_meas (F u):MeasurableSet (shadow F u):=
 (box_meas (window_meas u)).inter ((measurableSet_singleton _).compl.preimage
  TimeType.continuous_g.measurable)
lemma Scene.shadow_eq (S:C.Scene ω) (hv:C.Lit ω (.infinite v)) (F:Level) (u):
  C.xi F ω (shadow F u)=C.xi L ω (shadow L u):=by
 rw [← S.recolor_xi hv (shadow_meas L u) (fun m => m.2 rfl) F]
 congr 1
 ext
 simp [shadow,recolor_g]
 exact fun _ => Iff.rfl
lemma Scene.recolor_clear (S:C.Scene ω) (hv:C.Lit ω (.infinite v))
  {w:IPlace F} {r} (cl:C.Clear ω (.infinite w) r):
  C.Clear ω (.infinite v) r:=by
 apply Agree.ext (box_meas clean_meas)
 intro I hi sub
 rw [← S.recolor_xi hv hi (fun m => lt_irrefl (0:ℝ) (sub m).1) F,
  Agree.apply (t:=recolor F v ⁻¹' I) cl (fun _ hx => sub hx),Measure.smul_apply,recolor_gamma]
 rfl
end CurveBSD.BSD.P2.Wild.Casting
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level}
structure Pair (F:Level) where
 D {L:Level} (h:F≤L) (x:Place L):Measure L.G
 mass:ℝ≥0∞
 fin:mass≠⊤
 total {L:Level} (h:F≤L) : ∑' x,D h x univ=mass
 consistent {L M:Level} (h:F≤L) (k:L≤M) (x:Place L) (s:Set L.G):
  D h x s = ∑' y:{y | Level.below k y=x},
   D (h.trans k) y.val ((Level.restr k) ⁻¹' s)
 fixed {L:Level} (h:F≤L) (x:Place L):D h x {g | g•x≠x}=0
 nontrivial : ∃ L, ∃ h:F≤L, ∑' x,D h x {1}=0
namespace Pair
variable (P:Pair F)
def cell (x:Place L) (s:Set L.G):Set (GQ×AbsPlace):=
 (L.res ⁻¹' s) ×ˢ {v | v.res L=x}
lemma cl_color (s:Set L.G):IsClopen (L.res ⁻¹' s):=
 (isClopen_discrete _).preimage L.continuous_res
lemma cl_cell (x:Place L) (s):IsClopen (cell x s):=
 (cl_color _).prod (AbsPlace.isClopen_res _ _)
lemma extend:
  ∃ π:Measure (GQ×AbsPlace), ∀ {L:Level} (h:F≤L) (x:Place L) (s),
   π (cell x s)=P.D h x s:=by
 let lift (L:Level) (x:Place L) (g:L.G):=((L.surjective_res g).choose,L.above x)
 let μ (i:Ici F):=Measure.sum fun x => (P.D i.property x).map (lift _ x)
 have hm i:μ i univ=P.mass:=by
  simp only [μ,Measure.sum_apply _ MeasurableSet.univ,Measure.map_apply
   (measurable_of_countable _) MeasurableSet.univ,preimage_univ,P.total]
 obtain ⟨π,hπ⟩:=extension (l:=atTop) P.fin hm
 refine ⟨π,fun {L} h x s => hπ (cell x s) ((cl_color _).isClosed.isCompact.prod
  (AbsPlace.isCompact_res _ _)) (cl_cell x s) _ ?_⟩
 filter_upwards [eventually_ge_atTop (⟨L,h⟩:Ici F)] with i k
 obtain ⟨M,hM⟩:=i
 change L≤M at k
 rw [P.consistent h k,tsum_subtype _ (fun y => P.D hM y _),
  Measure.sum_apply _ (cl_cell _ _).isClosed.measurableSet]
 apply tsum_congr
 intro y
 rw [Measure.map_apply (measurable_of_countable _) (cl_cell _ _).isClosed.measurableSet]
 have eq:lift M y ⁻¹' cell x s =
   {g | Level.restr k g∈s∧Level.below k y=x}:=by
  ext g
  simp only [cell,lift,mem_preimage,mem_prod,Set.mem_ofPred]
  rw [← Level.restr_res k,(M.surjective_res g).choose_spec, ← AbsPlace.below_res _ k,
   Level.res_above]
 rw [eq]
 by_cases e:Level.below k y=x
 · simp [e,preimage]
 · simp [e]
def π:=P.extend.choose
lemma π_cell (h:F≤L) (x:Place L) (s):P.π (cell x s)=P.D h x s:=
 P.extend.choose_spec h x s
lemma π_color (h:F≤L) (s:Set L.G):
  P.π {p | L.res p.1∈s} = ∑' x,P.D h x s:=by
 rw [show {p:GQ×AbsPlace | L.res p.1∈s} = ⋃ x,cell x s by ext; simp [cell],
  measure_iUnion _ (fun x => (cl_cell _ _).isClosed.measurableSet)]
 · exact tsum_congr fun x => P.π_cell h x s
 · rintro x y ne
   exact disjoint_left.mpr fun _ hx hy => ne (hx.2.symm.trans hy.2)
instance:IsFiniteMeasure P.π:=⟨by
 simpa [P.total,P.fin.lt_top] using (P.π_color le_rfl univ).trans_lt (by
  rw [P.total]; exact P.fin.lt_top)⟩
lemma π_nontrivial : ∀ᵐ p ∂P.π,p.1≠1:=by
 obtain ⟨L,h,hL⟩:=P.nontrivial
 rw [← P.π_color] at hL
 simp only [Ne,ae_iff,not_not]
 exact measure_mono_null (by rintro ⟨_,_⟩ (rfl:_=(1:GQ)); simp) hL
lemma abs_ext {x y:AbsPlace} (h : ∀ L,F≤L → x.res L=y.res L):x=y:=by
 refine AbsPlace.ext fun L => ?_
 obtain ⟨M,hM,k⟩:=exists_ge_ge F L
 rw [← AbsPlace.below_res x k, ← AbsPlace.below_res y k,h M hM]
lemma π_fixed : ∀ᵐ p ∂P.π,p.1•p.2=p.2:=by
 have h (L) (h:F≤L) (x:Place L):
   ∀ᵐ p ∂P.π,p.2.res L=x → L.res p.1•x=x:=by
  rw [ae_iff]; push Not
  exact measure_mono_null (by exact fun _ hp => ⟨hp.2,hp.1⟩) ((P.π_cell h _ _).trans (P.fixed h x))
 simp only [← ae_all_iff] at h
 filter_upwards [h] with p hp
 exact abs_ext (F:=F) fun L k => hp L k _ rfl
end Pair
end CurveBSD.BSD.P2.Wild.Casting
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level}
def key (h:F≤L) (w:Place F):Set L.G:=
 {g | ∃ x:Place L,Level.below h x=w∧g•x=x}
namespace Pair
lemma unique {x y:AbsPlace} {σ:GQ} (ne:σ≠1) (hx:σ•x=x)
  (hy:σ•y=y):x=y:=by
 refine AbsPlace.ext fun F => ?_
 by_contra hw
 apply ne; ext z
 obtain ⟨K,hK⟩:=Level.exists_mem z
 obtain ⟨M,k,h⟩:=exists_ge_ge K F
 have hm:x.res M≠y.res M:=by
  rw [← x.below_res h, ← y.below_res h] at hw
  exact ne_of_apply_ne _ hw
 obtain ⟨L,j,hL⟩:=((eventually_ge_atTop M).and (Level.eventually_of_smul hm)).exists
 have r:=hL j _ _ (L.res σ) (x.below_res j) (y.below_res j)
  (congrArg (·.res L) hx) (congrArg (·.res L) hy)
 rw [Level.restr_res] at r
 let t:M:=⟨z,Level.le_iff.mp k hK⟩
 rw [show z=(t:Qbar) from rfl, ← M.coe_res,r]
 rfl
variable (w:Place F)
def candidates (σ:GQ) (i:Ici F):Set AbsPlace:=
 {x | x.res F=w}∩{x | (σ•x).res i=x.res i}
lemma compact (σ:GQ) (i):IsCompact (candidates w σ i):=
 (AbsPlace.isCompact_res F w).inter_right <| isClosed_eq
  ((AbsPlace.continuous_res i).comp (continuous_const_smul σ))
  (AbsPlace.continuous_res i)
lemma anti (σ):Antitone (candidates w σ):=by
 rintro i j hij x ⟨hx,e⟩
 exact ⟨hx,by simpa only [AbsPlace.below_res,Set.mem_ofPred] using congrArg (Level.below hij) e⟩
lemma has (i:Ici F) (σ):i.val.res σ∈key i.property w ↔ (candidates w σ i).Nonempty:=by
 constructor
 · rintro ⟨x,hx,e⟩
   obtain ⟨v,rfl⟩:=AbsPlace.surjective_res i x
   exact ⟨v,by simpa using hx,e⟩
 · rintro ⟨x,hx,e⟩; exact ⟨x.res i,by simpa using hx,e⟩
lemma iff_fixed {σ:GQ} (ne:σ≠1) {x:AbsPlace} (hx:σ•x=x):
  (∀ i:Ici F,i.val.res σ∈key i.property w) ↔ x.res F=w:=by
 simp only [has]
 constructor
 · intro h
   obtain ⟨y,hy⟩:=IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    _ (anti w σ).directed_ge h (compact w σ) (fun i => (compact w σ i).isClosed)
   rw [mem_iInter] at hy
   rw [unique ne hx (show σ•y=y from
    abs_ext (F:=F) fun L k => (hy ⟨L,k⟩).2)]
   exact (hy ⊥).1
 · exact fun h i => ⟨x,h,congrArg (fun x:AbsPlace => x.res i) hx⟩
lemma recover (P:Pair F):
  Tendsto (fun i:Ici F => ∑' x,P.D i.property x (key i.property w)) atTop
   (𝓝 (P.D le_rfl w univ)):=by
 let s (i:Ici F):={p:GQ×AbsPlace | i.val.res p.1∈key i.property w}
 have anti':Antitone s:=by
  intro i j hij p hp
  exact (has ..).mpr (((has w j p.1).mp hp).mono (anti _ _ hij))
 have eq:P.π (⋂ i,s i)=P.D le_rfl w univ:=by
  rw [← P.π_cell]
  refine measure_congr ?_
  filter_upwards [P.π_nontrivial,P.π_fixed] with p ne hp
  rw [mem_iInter]
  exact (iff_fixed w ne hp).trans (by simp [cell])
 simp only [← P.π_color, ← eq]
 exact tendsto_measure_iInter_atTop (fun i =>
  ((cl_color (key i.property w)).preimage continuous_fst).isClosed.measurableSet.nullMeasurableSet)
  anti' ⟨⊥,measure_ne_top _ _⟩
end Pair
end CurveBSD.BSD.P2.Wild.Casting
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level} {C:Casting} {ω:Sample}
def trail (z:F.Time) (h:F≤L) (s:Set L.G):Set L.Time:=
 TimeType.g ⁻¹' s∩Level.restrTime h ⁻¹' {z}
def Free (z:F.Time):Prop:=
 z≠1 ∧ ∃ L, ∃ h:F≤L,gammaTotal L (trail z h {1})=0
variable {z:F.Time}
lemma trail_t (h:F≤L) {s} {y} (hy:y∈trail z h s):y.t=z.t:=
 congrArg TimeType.t (show Level.restrTime h y=z from hy.2)
lemma trail_good (ne:z≠1) (h:F≤L) (s):Good (trail z h s):=by
 refine ⟨(finite_range (fun g:L.G => (⟨z.t,g⟩:L.Time))).subset ?_ |>.isCompact, ?_⟩
 · exact fun y hy => ⟨y.g,TimeType.ext (trail_t _ hy).symm rfl⟩
 · intro hp
   exact ne (by simpa using (show Level.restrTime h 1=z from hp.2).symm)
lemma trail_base (z:F.Time):trail z le_rfl univ={z}:=by ext; simp [trail]
def Follow (z:F.Time) (w:Place F) (m:ℝ≥0∞):Prop:=
 Tendsto (fun i:Ici F => gammaTotal i (trail z i.property (key i.property w)))
  atTop (𝓝 m)
lemma Free.recover (hz:Free z) (d : ∀ L:Level,Place L → Measure L.Time)
  (proj : ∀ {L M:Level} (h:L≤M) (x:Place L) (I),MeasurableSet I → 1∉I →
   d L x I = ∑' y:{y | Level.below h y=x},d M y (Level.restrTime h ⁻¹' I))
  (fix : ∀ L x, ∀ᵐ y ∂d L x,y.g•x=x)
  (marg : ∀ {L} (h:F≤L) (s), ∑' x,d L x (trail z h s)=gammaTotal L (trail z h s))
  (w:Place F):Follow z w (d F w {z}):=by
 let D {L} (h:F≤L) (x:Place L):=
  ((d L x).restrict (Level.restrTime h ⁻¹' {z})).map TimeType.g
 have eq {L} (h:F≤L) (x:Place L) (s):D h x s=d L x (trail z h s):=by
  have hs:MeasurableSet s:=(to_countable s).measurableSet
  rw [Measure.map_apply TimeType.measurable_g hs,
   Measure.restrict_apply (hs.preimage TimeType.measurable_g)]
  rfl
 let P:Pair F:={
  D:=D
  mass:=gammaTotal F {z}
  fin:=(gammaTotal_lt_top _ isCompact_singleton hz.1.symm).ne
  total:=fun h => by
   simp only [eq,marg]
   rw [trail,preimage_univ,univ_inter]
   exact gammaTotal_preimage_restr h (measurableSet_singleton _) hz.1.symm
  consistent:=fun h k x s => by
   have hg:=trail_good hz.1 h s
   have e:trail z (h.trans k) (Level.restr k ⁻¹' s)=Level.restrTime k ⁻¹' trail z h s:=by
    ext; simp [trail,Level.restrTime_trans]
   simp only [eq,e]
   exact proj k x _ hg.1.measurableSet hg.2
  fixed:=fun h x => by
   rw [eq]
   exact measure_mono_null inter_subset_left (ae_iff.mp (fix _ x))
  nontrivial:=by
   simp only [eq,marg]
   exact hz.2
 }
 simpa only [Follow,P,eq,marg,trail_base] using P.recover w
lemma Free.follow (hz:Free z) (w:Place F):
  Follow z w (ENNReal.ofReal (F.mass w)*gamma F w {z}):=by
 refine hz.recover (fun L x => ENNReal.ofReal (L.mass x)•gamma L x) ?_ ?_ ?_ w
 · intro L M h x I hi ne
   simp only [Measure.smul_apply,smul_eq_mul,
    gamma_preimage_restr _ _ h hi ne]
   rw [← Level.tsum_ofReal_mass_below h x, ← ENNReal.tsum_mul_right]
   exact tsum_congr fun y => by rw [show Level.below h y=x from y.property]
 · intro L x
   rw [ae_iff,Measure.smul_apply,ae_iff.mp (ae_gamma_smul _ _),smul_zero]
 · exact fun _ _ => (gammaTotal_apply _ _).symm
lemma Law.disintegrate (hc:C.Law) (hz:Free z)
  (dark : ∀ᵐ ω ∂C.P,ω∈C.residual → C.xi F ω {z}=0)
  (w:Place F):
  Paid C.P ((C.event F w).indicator fun ω => C.xi F ω {z})
   (ENNReal.ofReal (F.mass w)*gamma F w {z}):=by
 let d (L:Level) (x:Place L):=(C.P.restrict (C.event L x)).bind (C.xi L)
 have eq {L:Level} (x:Place L) {I} (hi:MeasurableSet I):
   d L x I = ∫⁻ ω,(C.event L x).indicator (fun ω => C.xi L ω I) ω ∂C.P:=by
  rw [Measure.bind_apply hi (C.xi L).aemeasurable,
   lintegral_indicator (C.measurable_event ..)]
 have m {L:Level} (x:Place L) {I} (hi:MeasurableSet I):
   Measurable ((C.event L x).indicator fun ω => C.xi L ω I):=
  ((C.xi L).measurable_coe hi).indicator (C.measurable_event ..)
 refine ⟨(m _ (measurableSet_singleton _)).aemeasurable, ?_⟩
 rw [← eq _ (measurableSet_singleton _)]
 refine tendsto_nhds_unique (hz.recover d ?_ ?_ ?_ w) (hz.follow w)
 · intro L M h x I hi ne
   have hj:MeasurableSet (Level.restrTime h ⁻¹' I):=hi.preimage (Level.continuous_restrTime h).measurable
   simp only [eq _ hi,eq _ hj]
   rw [← lintegral_tsum (fun _ => (m _ hj).aemeasurable)]
   refine lintegral_congr_ae ?_
   filter_upwards [hc.project h] with ω p
   by_cases l:ω∈C.event L x
   · obtain ⟨y,k,rfl⟩:=Lit.lift l h
     rw [tsum_eq_single (⟨y,rfl⟩:{z | Level.below h z=Level.below h y})]
     · rw [indicator_of_mem l,indicator_of_mem k,p I hi ne]
     · intro z ne
       exact indicator_of_notMem (fun b => ne (Subtype.ext (Lit.unique b k))) _
   · rw [indicator_of_notMem l]
     refine (ENNReal.tsum_eq_zero.mpr fun y => indicator_of_notMem (fun k => ?_) _).symm
     exact l ((show Level.below h y=x from y.prop) ▸ Lit.below k h)
 · intro L x
   have meas:MeasurableSet {y:L.Time | ¬ y.g•x=x}:=
    (to_countable {g:L.G | ¬ g•x=x}).measurableSet.preimage TimeType.measurable_g
   rw [ae_iff,eq _ meas,lintegral_eq_zero_iff (m _ meas)]
   filter_upwards [hc.support L x] with ω s
   by_cases k:ω∈C.event L x
   · rw [indicator_of_mem k]
     exact ae_iff.mp (s k)
   · exact indicator_of_notMem k _
 · intro L h s
   have meas:=(trail_good hz.1 h s).1.measurableSet
   simp only [eq _ meas]
   rw [← lintegral_tsum (fun _ => (m _ meas).aemeasurable), ← C.lintegral_xi _ meas]
   refine lintegral_congr_ae ?_
   filter_upwards [hc.project h,dark] with ω p d0
   rcases C.case ω L with b|⟨x,k⟩
   · have van:C.xi L ω (trail z h s)=0:=
      measure_mono_null inter_subset_right ((p _ (measurableSet_singleton _) hz.1.symm).trans (d0 b))
     exact (ENNReal.tsum_eq_zero.mpr fun x => indicator_of_notMem (b x) _).trans van.symm
   · rw [tsum_eq_single x]
     · exact indicator_of_mem k _
     · exact fun y ne => indicator_of_notMem (fun b => ne (Lit.unique b k)) _
end CurveBSD.BSD.P2.Wild.Casting
end
section
open Filter
namespace CurveBSD
namespace BSD.P2.Wild
open Real Filter Finset
open scoped Topology
structure Pulse where
 δ:ℝ
 pos:0<δ
 lt:δ<1/2
 θ:ℝ
 posθ:0<θ
 ltθ:θ<1
namespace Pulse
variable (r:Pulse)
def span:=(1-r.θ)*r.δ
lemma span_pos:0<r.span:=
 mul_pos (sub_pos.mpr r.ltθ) r.pos
lemma span_lt:r.span<r.δ:=
 mul_lt_of_lt_one_left r.pos (by linarith [r.posθ])
def count (A:ℝ):ℕ := ⌊A/r.δ⌋₊
def time (k:ℕ):ℝ:=k*r.δ
lemma time_nonneg (k):0≤r.time k:=mul_nonneg (by positivity) r.pos.le
@[simp] lemma time_zero:r.time 0=0:=by simp [time]
lemma time_mono:Monotone r.time:=
 fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) r.pos.le
lemma time_succ (k):r.time (k+1)=r.time k+r.δ:=by
 simp [time,add_mul]
lemma time_gap {i j} (h:i<j):r.time i+r.δ≤r.time j:=by
 rw [← time_succ]; exact r.time_mono h
variable {A b:ℝ}
lemma time_le (hA:1<A):r.time (r.count A)≤A:=
 (le_div_iff₀ r.pos).mp (Nat.floor_le (div_nonneg (by linarith) r.pos.le))
lemma time_gt (A):A<r.time (r.count A)+r.δ:=by
 simpa [count,time,add_mul] using (div_lt_iff₀ r.pos).mp (Nat.lt_floor_add_one (A/r.δ))
def rest (A:ℝ) (k:ℕ):ℝ:=1+A-r.time k
lemma rest_lb (hA:1<A) {k} (h:k≤r.count A):1≤r.rest A k:=by
 unfold rest; linarith [r.time_mono h,r.time_le hA]
lemma rest_succ (A k):r.rest A (k+1)=r.rest A k-r.δ:=by
 unfold rest; rw [time_succ]; ring
def peak (b A:ℝ):ℝ:=b/log A
lemma peak_pos (hb:0<b) (hA:1<A):0<peak b A:=div_pos hb (log_pos hA)
lemma tendsto_peak (b):Tendsto (peak b) atTop (𝓝 0):=
 tendsto_const_nhds.div_atTop tendsto_log_atTop
def height (b A:ℝ) (k:ℕ):ℝ:=peak b A/r.rest A k
lemma height_pos (hb:0<b) (hA:1<A) {k} (h:k≤r.count A):
  0<r.height b A k:=
 div_pos (peak_pos hb hA) (one_pos.trans_le (r.rest_lb hA h))
lemma height_mono (hb:0<b) (hA:1<A) {i j} (h:i≤j) (hj:j≤r.count A):
  r.height b A i≤r.height b A j:=
 div_le_div_of_nonneg_left (peak_pos hb hA).le
  (one_pos.trans_le (r.rest_lb hA hj)) (sub_le_sub_left (r.time_mono h) _)
lemma height_peak (hb:0<b) (hA:1<A) {k} (h:k≤r.count A):
  r.height b A k≤peak b A:=
 div_le_self (peak_pos hb hA).le (r.rest_lb hA h)
def beat (b A:ℝ):ℝ := ∑ k∈range (r.count A),r.height b A k*r.δ
private lemma log_sub_le {x y:ℝ} (hx:0<x) (hy:0<y):
  log x-log y≤(x-y)/y:=by
 rw [← log_div hx.ne' hy.ne',sub_div,div_self hy.ne']
 exact log_le_sub_one_of_pos (div_pos hx hy)
private lemma compare (hA:1<A):
  let S := ∑ k∈range (r.count A),r.δ/r.rest A k
  log A-1≤S∧S≤log A+1:=by
 have h0:0<A:=by linarith
 have hf:=r.rest_lb hA le_rfl
 constructor
 · refine le_trans (b := ∑ k∈range (r.count A),
     (log (r.rest A k+r.δ)-log (r.rest A (k+1)+r.δ))) ?_ ?_
   · rw [sum_range_sub' (fun k => log (r.rest A k+r.δ))]
     refine sub_le_sub (log_le_log h0 ?_) ?_
     · unfold rest; rw [time_zero]; linarith [r.pos]
     · refine (log_le_sub_one_of_pos (by linarith [r.pos])).trans ?_
       unfold rest; linarith [r.time_gt A,r.lt]
   · refine sum_le_sum fun k hk => ?_
     rw [rest_succ,sub_add_cancel]
     have g:=one_pos.trans_le (r.rest_lb hA (mem_range.mp hk).le)
     simpa using log_sub_le (add_pos g r.pos) g
 · refine le_trans (b := ∑ k∈range (r.count A),
     (log (r.rest A k)-log (r.rest A (k+1)))) ?_ ?_
   · refine sum_le_sum fun k hk => ?_
     have h:=mem_range.mp hk
     have u:=log_sub_le (one_pos.trans_le (r.rest_lb hA h))
      (one_pos.trans_le (r.rest_lb hA h.le))
     rw [show r.rest A (k+1)-r.rest A k = -r.δ by rw [rest_succ]; ring,neg_div] at u
     linarith
   · rw [sum_range_sub' (fun k => log (r.rest A k))]
     have:=log_nonneg hf
     have h:log (r.rest A 0)-log A≤1:=by
      unfold rest; rw [time_zero]
      refine (log_sub_le (by linarith) h0).trans ((div_le_one h0).mpr ?_)
      linarith
     linarith
lemma beat_error (hb:0<b) (hA:1<A):
  |r.beat b A-b| ≤ peak b A:=by
 let S := ∑ k∈range (r.count A),r.δ/r.rest A k
 have h : |S-log A| ≤ 1:=by
  obtain ⟨_,_⟩:=r.compare hA
  rw [abs_le]
  unfold S; constructor <;> linarith
 have he:r.beat b A-b=peak b A*(S-log A):=by
  have e:peak b A*log A=b:=div_mul_cancel₀ _ (log_pos hA).ne'
  unfold S beat height
  rw [mul_sub,e,mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by ring
 rw [he,abs_mul,abs_of_pos (peak_pos hb hA)]
 exact mul_le_of_le_one_right (peak_pos hb hA).le h
lemma tendsto_beat (hb:0<b):Tendsto (r.beat b) atTop (𝓝 b):=by
 apply tendsto_iff_dist_tendsto_zero.mpr
 refine squeeze_zero' (.of_forall (fun _ => dist_nonneg)) ?_ (tendsto_peak b)
 filter_upwards [eventually_gt_atTop 1] with A hA
 rw [Real.dist_eq]; exact r.beat_error hb hA
def jump (b A:ℝ):ℕ → ℝ
 | 0 => r.height b A 0
 | k+1 => r.height b A (k+1)-r.height b A k
lemma jump_nonneg (hb:0<b) (hA:1<A) {k} (h:k≤r.count A):
  0≤r.jump b A k:=by
 cases k
 · exact (r.height_pos hb hA h).le
 · exact sub_nonneg.mpr (r.height_mono hb hA (Nat.le_succ _) h)
lemma jump_sum (b A) (k):
  ∑ j∈range (k+1),r.jump b A j=r.height b A k:=by
 induction k with
 | zero => simp [jump]
 | succ k ih => rw [sum_range_succ,ih,jump]; ring
lemma jump_sum_le (hb:0<b) (hA:1<A):
  ∑ k∈range (r.count A),r.jump b A k≤peak b A:=by
 refine le_trans ?_ (r.height_peak hb hA le_rfl)
 rw [← jump_sum,sum_range_succ]
 exact le_add_of_nonneg_right (r.jump_nonneg hb hA le_rfl)
def tail (A:ℝ) (k:ℕ):ℝ:=r.time (r.count A)-r.time k
lemma height_mul_tail (hb:0<b) (hA:1<A) {k} (h:k≤r.count A):
  r.height b A k*r.tail A k≤peak b A:=by
 have he:r.height b A k*r.rest A k=peak b A:=
  div_mul_cancel₀ _ (one_pos.trans_le (r.rest_lb hA h)).ne'
 rw [← he]
 exact mul_le_mul_of_nonneg_left (sub_le_sub_right (by linarith [r.time_le hA]) _)
  (r.height_pos hb hA h).le
lemma jump_sum_tail (b A):
  ∑ k∈range (r.count A),r.jump b A k*r.tail A k=r.beat b A:=by
 unfold tail beat
 generalize r.count A=n
 induction n with
 | zero => simp
 | succ n ih =>
   simp_rw [time_succ,
    show ∀ k,r.time n+r.δ-r.time k=(r.time n-r.time k)+r.δ from fun k => by ring,
    mul_add]
   rw [sum_add_distrib, ← sum_mul,jump_sum,sum_range_succ,ih,
    sum_range_succ (fun k => r.height b A k*r.δ)]
   simp
lemma jump_bound (hb:0<b) (hA:1<A) (ρ C:ℝ) (hC:0≤C) {m:ℕ → ℝ}
  (h : ∀ k<r.count A,m k≤ρ*r.tail A k+C):
  ∑ k∈range (r.count A),r.jump b A k*m k ≤
   ρ*r.beat b A+peak b A*C:=by
 rw [← jump_sum_tail]
 refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (r.jump_sum_le hb hA) hC))
 rw [mul_sum,sum_mul,← sum_add_distrib]
 refine sum_le_sum fun k hk => ?_
 have hl:=mem_range.mp hk
 exact (mul_le_mul_of_nonneg_left (h k hl) (r.jump_nonneg hb hA hl.le)).trans (by ring_nf; exact le_rfl)
lemma layer_bound {i} (hi:i<r.count A)
  (f : ℕ → ℝ) (hf : ∀ k < r.count A, 0 ≤ f k) (hk : ∀ k ≤ i, r.jump b A k ≤ f k) :
  r.height b A i ≤ ∑ k∈range (r.count A),f k:=by
 rw [← jump_sum]
 refine le_trans (sum_le_sum (g:=f) fun _ g => hk _ (Nat.lt_succ_iff.mp (mem_range.mp g))) ?_
 exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun k hk _ => hf k (mem_range.mp hk)
end Pulse
end BSD.P2.Wild
namespace BSD.P2.Wild.Pulse
open Real Finset
open scoped Classical
variable {F:Level}
def box (c:TimeCell) (h:ℝ) (hh:0≤h):Slot c.F where
 p:=h•c.openProfile
 h:=h
 reg := .smul ⟨⟨⟨c.openProfile_nonneg,c.compact_openProfile⟩,
  c.lowerSemicontinuous_openProfile⟩,c.bv_openProfile,c.atLevel_openProfile⟩ hh
 X:=⟨c.a,c.b,c.g,c.lt.le⟩
 bound y:=by
  rw [Profile.down_smul,Profile.down]
  by_cases hy:c.F.liftTime y∈interior c.set
  · rw [c.openProfile_apply_of_mem hy,mul_one]
  · rwa [c.openProfile_apply_of_notMem hy,mul_zero]
 support:=by
  intro y hy
  rw [Profile.down_smul,Profile.down] at hy
  have hm:c.F.liftTime y∈closure c.set:=by
   apply subset_closure
   apply interior_subset
   by_contra hn
   rw [c.openProfile_apply_of_notMem hn,mul_zero] at hy
   exact hy rfl
  rw [c.closure_set,c.mem_band] at hm
  rw [← c.F.resTime_liftTime y]
  exact hm
lemma box_mu (c:TimeCell) (h hh):
  (box c h hh).p.mu=h*((c.b-c.a)/c.F.degree):=by
 change (h•c.openProfile).mu=_
 rw [Profile.mu_smul,c.mu_openProfile]
 rfl
variable (r:Pulse) (B:Set F.G)
def size (A:ℝ):=Fintype.card (B×Fin (r.count A))
def key (A:ℝ):Fin (r.size B A) ≃ B×Fin (r.count A):=
 (Fintype.equivFin _).symm
variable {b A:ℝ}
def k (i:Fin (r.size B A)):ℕ:=(r.key B A i).2
lemma k_lt (i:Fin (r.size B A)):r.k B i<r.count A:=(r.key B A i).2.isLt
def color (i:Fin (r.size B A)):F.G:=(r.key B A i).1
lemma color_mem (i:Fin (r.size B A)):r.color B i∈B:=(r.key B A i).1.2
lemma eq {i j:Fin (r.size B A)} (hc:r.color B i=r.color B j) (he:r.k B i=r.k B j):
  i=j:=
 (r.key B A).injective (Prod.ext (Subtype.ext hc) (Fin.ext he))
def cell (t:ℝ) (i:Fin (r.size B A)):TimeCell:=
 ⟨F,r.color B i,t+r.time (r.k B i),t+r.time (r.k B i)+r.span,lt_add_of_pos_right _ r.span_pos⟩
variable (hb:0≤b) (hA:1<A) (t:ℝ)
def pack:Pack F where
 n:=r.size B A
 slot i:=box (r.cell B t i) (r.height b A (r.k B i)) (by
  exact div_nonneg (div_nonneg hb (log_pos hA).le)
   (zero_le_one.trans (r.rest_lb hA (r.k_lt B i).le)))
 disjoint {i j} h:=by
  rw [Strip.disjoint_set]
  by_cases hc:r.color B i=r.color B j
  · right
    have he:r.k B i≠r.k B j:=fun he => h (r.eq B hc he)
    have gap {k l} (hkl:k<l):t+r.time k+r.span<t+r.time l:=by
     linarith [r.time_gap hkl,r.span_lt]
    exact (lt_or_gt_of_ne he).imp (fun hl => gap hl) (fun hl => gap hl)
  · exact Or.inl hc
variable (i:Fin (r.size B A))
lemma a:((r.pack B hb hA t).slot i).X.a=t+r.time (r.k B i):=rfl
lemma end_time:
  ((r.pack B hb hA t).slot i).X.b=t+r.time (r.k B i)+r.span:=rfl
lemma len:((r.pack B hb hA t).slot i).X.len=r.span:= add_sub_cancel_left _ _

lemma slot_mu:((r.pack B hb hA t).slot i).p.mu =
  r.height b A (r.k B i)*(r.span/F.degree):=by
 simpa only [pack,cell,add_sub_cancel_left] using
  box_mu (r.cell B t i) (r.height b A (r.k B i))
   (div_nonneg (div_nonneg hb (log_pos hA).le)
    (zero_le_one.trans (r.rest_lb hA (r.k_lt B i).le)))
lemma sum_k (f:ℕ → ℝ):
  ∑ i:Fin (r.size B A),f (r.k B i) =
   B.ncard * ∑ k∈range (r.count A),f k:=by
 refine ((r.key B A).sum_comp (fun j => f j.2)).trans ?_
 rw [Fintype.sum_prod_type]
 rw [← Fin.sum_univ_eq_sum_range]
 simp [Set.ncard_eq_toFinset_card']
lemma pack_mu:
  (r.pack B hb hA t).p.mu=r.beat b A*((1-r.θ)*B.ncard/F.degree):=by
 rw [Pack.mu_p]
 refine (sum_congr (by rfl) (fun i _ => r.slot_mu B hb hA t i)).trans ?_
 refine (r.sum_k B (A:=A) (fun k => r.height b A k*(r.span/F.degree))).trans ?_
 unfold span beat
 rw [← sum_mul,← sum_mul]; ring
lemma pack_p:
  (r.pack B hb hA t).p=b•(r.pack B (show (0:ℝ)≤1 by norm_num) hA t).p:=by
 rw [Pack.p,Pack.p,smul_sum]
 refine sum_congr (by rfl) (fun j _ => ?_)
 change _=b•(r.height 1 A (r.k B j)•(r.cell B t j).openProfile)
 have e:b*r.height 1 A (r.k B j)=r.height b A (r.k B j):=by
  unfold height peak
  ring
 rw [smul_smul,e]; rfl
end BSD.P2.Wild.Pulse
end CurveBSD
end
section
open Filter
namespace CurveBSD
namespace BSD.P2.Wild.Pulse
open Real Filter Finset
open scoped Classical ENNReal Topology
variable {F:Level} (r:Pulse) (B:Set F.G)
variable {b A:ℝ} (hb:0<b) (hA:1<A) (t:ℝ)
section
open Guard
variable (w:FPlace F)
private lemma interval {x:F.Time} (s:Finset (orbit w x)) {l u:ℝ} (h:l≤u):
  let d:=period w/index w
  (∑ y∈s,if y.val.t∈Set.Icc l u then d else 0)≤u-l+period w:=by
 let s':=s.filter (fun y => y.val.t∈Set.Icc l u)
 let k := ⌊(u-l)/period w⌋₊
 have hlow:k*period w≤u-l:=
  (le_div_iff₀ (period_pos w)).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr h) (period_pos w).le))
 have hhigh:u-l<(k+1:ℕ)*period w:=
  (div_lt_iff₀ (period_pos w)).mp (by push_cast; exact Nat.lt_floor_add_one _)
 have hsub:Subtype.val '' (↑s':Set (orbit w x))⊆orbit w x:=by
  rintro _ ⟨y,-,rfl⟩; exact y.property
 have hc:=(orbit_ncard hsub (m:=k+1) (by
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  exact lt_of_le_of_lt (sub_le_sub (mem_filter.mp hz).2.2 (mem_filter.mp hy).2.1) hhigh)).2
 rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset] at hc
 intro d
 rw [← sum_filter,sum_const,nsmul_eq_mul]
 have hi:=Nat.cast_pos (α:=ℝ) |>.mpr (index_pos w)
 refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (div_pos (period_pos w) hi).le) ?_
 push_cast
 unfold d
 rw [mul_assoc,mul_div_cancel₀ _ hi.ne',add_mul]
 linarith
private lemma pay_orbit (y:F.Time):
  (r.pack B hb.le hA t).p.down F y ≤ ∑ k∈range (r.count A),
   if y.t∈Set.Icc (t+r.time k) (t+r.time (r.count A)) then r.jump b A k else 0:=by
 let P:=r.pack B hb.le hA t
 have nn (k) (hk : k < r.count A) : 0 ≤ if y.t ∈ Set.Icc (t+r.time k)
   (t+r.time (r.count A)) then r.jump b A k else 0:=by
  split
  · exact r.jump_nonneg hb hA hk.le
  · exact le_rfl
 by_cases hy:P.p.down F y=0
 · exact hy.trans_le (sum_nonneg fun k hk => nn k (mem_range.mp hk))
 obtain ⟨i,hi⟩:=P.support hy
 refine ((P.p_down hi).trans_le ((P.slot i).bound y)).trans ?_
 refine r.layer_bound (r.k_lt B i) _ nn (fun k hk => ?_)
 have ht:y.t∈Set.Icc (t+r.time k) (t+r.time (r.count A)):=by
  refine ⟨(add_le_add le_rfl (r.time_mono hk)).trans hi.1.1,hi.1.2.trans ?_⟩
  change t+r.time (r.k B i)+r.span≤_
  linarith [r.span_lt,r.time_gap (r.k_lt B i)]
 rw [ite_eq_left ht]
private lemma orbitTax {q} (hq:r.beat b A+peak b A*period w≤q):
  (r.pack B hb.le hA t).OrbitTax w q:=by
 intro x
 let d:=period w/index w
 have hd:0≤d:=(div_pos (period_pos w) (Nat.cast_pos.mpr (index_pos w))).le
 rw [ENNReal.tsum_eq_iSup_sum]
 refine iSup_le (fun s => ?_)
 rw [← ENNReal.ofReal_sum_of_nonneg]
 swap
 · exact fun _ _ => mul_nonneg hd ((r.pack B hb.le hA t).nonneg _)
 apply ENNReal.ofReal_le_ofReal
 refine le_trans ?_ hq
 refine le_trans (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
  (r.pay_orbit B hb hA t y.val) hd)) ?_
 let f (k) (y:orbit w x):=
  if y.val.t∈Set.Icc (t+r.time k) (t+r.time (r.count A)) then d else 0
 rw [← one_mul (r.beat b A)]
 refine le_trans ?_ (r.jump_bound hb hA 1 _ (period_pos w).le (m:=fun k => ∑ y∈s,f k y)
  (fun k hk => ?_))
 · simp_rw [mul_sum]
   rw [sum_comm]
   refine sum_le_sum (fun k _ => sum_le_sum fun y _ => ?_)
   unfold f
   split <;> simp [d,mul_comm]
 · refine (interval w s (add_le_add le_rfl (r.time_mono hk.le))).trans ?_
   rw [one_mul,add_sub_add_left_eq_sub]
   exact le_rfl
private lemma eventually_orbitTax {ε:ℝ} (hε:0<ε):
  ∀ᶠ A in atTop, ∀ hA:1<A, ∀ t,(r.pack B hb.le hA t).OrbitTax w (b+ε):=by
 have h:=(r.tendsto_beat hb).add ((tendsto_peak b).mul_const (period w))
 filter_upwards [h.eventually (gt_mem_nhds (a:=b+ε) (by simpa))] with A hA
 exact fun _ _ => r.orbitTax B hb _ _ w hA.le
end
open MeasureTheory
open scoped Pointwise
private def τ:=r.δ-r.span
private lemma τ_pos:0<r.τ:=sub_pos.mpr r.span_lt
private def low (i z):=max (r.time z-r.time i-r.span) r.τ
private def lane (A:ℝ) (i z:ℕ):Set F.Time:=
 (dyes (B⁻¹*B) (r.low i z) (r.tail A i) ∪
  dyes (B⁻¹*B) (- A-1) (- r.τ))∪hue F
private lemma lane_compact (A i z):IsCompact (r.lane B A i z):=
 ((dyes_compact ..).union (dyes_compact ..)).union (dyes_compact ..)
private lemma lane_avoid (A i z):1∉r.lane B A i z:=by
 rintro ((hl|hr)|hu)
 · exact (not_le.mpr (r.τ_pos.trans_le (le_max_right _ _))) hl.1.1
 · exact (not_le.mpr (neg_lt_zero.mpr r.τ_pos)) hr.1.2
 · exact hu.2 rfl
private lemma lane_integrable (μ:Measure F.Time)
  (hμ : ∀ K,IsCompact K → 1∉K → μ K ≠ ∞)
  (A i z) (c:ℝ):
  Integrable ((r.lane B A i z).indicator (fun _ => c)) μ:=
 (integrable_indicator_iff (r.lane_compact ..).measurableSet).mpr
  (integrableOn_const (hμ _ (r.lane_compact ..) (r.lane_avoid B A i z)))
private lemma span_small:r.span<1:=by linarith [r.span_lt,r.lt]
private lemma cover {i j:Fin (r.size B A)} {x:F.Time} (hne:i≠j)
  (hx:x∈(r.pack B hb.le hA t).offset i j) {z}
  (hz:r.k B i<r.k B j → z≤r.k B j):
  x∈r.lane B A (r.k B i) z:=by
 rcases hx with ⟨⟨hl,hr⟩,hg⟩
 simp only [Strip.mul_a,Strip.inv_a,Strip.mul_b,Strip.inv_b,a,end_time] at hl hr
 change x.g=(r.color B i)⁻¹*(r.color B j) at hg
 have hB:x.g∈B⁻¹*B:=
  ⟨_,Set.inv_mem_inv.mpr (r.color_mem B i),_,r.color_mem B j,hg.symm⟩
 rcases lt_trichotomy (r.k B i) (r.k B j) with e|e|e
 · left; left
   refine ⟨⟨max_le ?_ ?_,?_⟩,hB⟩
   · linarith [r.time_mono (hz e)]
   · unfold τ; linarith [r.time_gap e]
   · unfold tail; linarith [r.span_lt,r.time_gap (r.k_lt B j)]
 · right
   refine ⟨?_,fun he => hne (r.eq B (inv_mul_eq_one.mp (hg.symm.trans he)) e)⟩
   rw [e] at hl hr; constructor <;> linarith [r.span_small]
 · left; right
   refine ⟨⟨?_,?_⟩,hB⟩
   · linarith [r.span_small,r.time_nonneg (r.k B j),(r.time_mono (r.k_lt B i).le).trans (r.time_le hA)]
   · unfold τ; linarith [r.time_gap e]
private lemma pay (i:Fin (r.size B A)) (x):
  let k:=r.k B i
  let s:=fun z (c:ℝ) => (r.lane B A k z).indicator (fun _ => c)
  (r.pack B hb.le hA t).bill i x≤exp r.span *
   (s k (r.height b A k) x + ∑ z∈range (r.count A),s z (r.jump b A z) x):=by
 intro k s
 have hi:k<r.count A:=r.k_lt B i
 have nn z (hz : z < r.count A) : 0 ≤ s z (r.jump b A z) x :=
  Set.indicator_nonneg (fun _ _ => r.jump_nonneg hb hA hz.le) x
 rcases (r.pack B hb.le hA t).bill_cases i x with h|⟨j,hne,hx,h⟩
 · rw [h]
   refine mul_nonneg (exp_pos _).le (add_nonneg ?_ (sum_nonneg fun z hz => nn z (mem_range.mp hz)))
   exact Set.indicator_nonneg (fun _ _ => (r.height_pos hb hA hi.le).le) x
 rw [h,Slot.coeff,len,mul_comm]
 refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (exp_pos _).le
 · unfold s
   have hm:=r.cover B hb hA t hne hx (z:=k) fun e => e.le
   rw [Set.indicator_of_mem hm]; exact le_rfl
 · refine r.layer_bound (r.k_lt B j) _ nn (fun z hz => ?_)
   unfold s
   rw [Set.indicator_of_mem (r.cover B hb hA t hne hx fun _ => hz)]
private lemma integral_pay (i:Fin (r.size B A)) (μ:Measure F.Time)
  (hμ : ∀ K,IsCompact K → 1∉K → μ K ≠ ∞):
  let k:=r.k B i
  let v z:=μ.real (r.lane B A k z)
  ∫ x,(r.pack B hb.le hA t).bill i x ∂μ≤exp r.span *
   (r.height b A k*v k + ∑ z∈range (r.count A),r.jump b A z*v z):=by
 intro k v
 let s:=fun z (c:ℝ) => (r.lane B A k z).indicator (fun _ => c)
 have hi z c:Integrable (s z c) μ:=r.lane_integrable B μ hμ A k z c
 have hj : ∀ z∈range (r.count A),Integrable (s z (r.jump b A z)) μ:=fun z _ => hi z _
 have val z c : ∫ x,s z c x ∂μ=c*v z:=
  (integral_indicator_const c (r.lane_compact ..).measurableSet).trans (mul_comm _ _)
 refine le_trans (integral_mono ((r.pack B hb.le hA t).bill_integrable i μ hμ)
  (g:=fun x => exp r.span *
   (s k (r.height b A k) x + ∑ z∈range (r.count A),s z (r.jump b A z) x))
  (((hi _ _).add (integrable_finsetSum _ hj)).const_mul _) (r.pay B hb hA t i)) ?_
 rw [integral_const_mul,integral_add (hi _ _) (integrable_finsetSum _ hj),integral_finsetSum _ hj]
 simp [val]
variable {ν:ℝ → ℝ → ℝ} {ρ:ℝ}
private lemma budget (hν:Rate ν ρ):
  ∃ D:ℝ,0≤D ∧
   ∀ (μ:Measure F.Time) {c:ℝ},0≤c →
    (∀ l u,l≤u → 0∉Set.Icc l u → μ.real (dyes (B⁻¹*B) l u)≤ν l u*c) →
    ∀ {A},1<A → ∀ i<r.count A, ∀ z<r.count A,
     μ.real (r.lane B A i z)≤(ρ*c)*r.tail A z+(D*c+μ.real (hue F)):=by
 obtain ⟨C,hp,hn⟩:=hν.bound _ r.τ_pos
 refine ⟨max (ρ+C+C) 0,le_max_right ..,?_⟩
 intro μ c hc hμ A hA i hi z hz
 have hl:r.τ≤r.low i z:=le_max_right _ _
 have hs:r.low i z≤r.tail A i:=by
  unfold tail low τ
  exact max_le (by linarith [r.span_pos,r.time_mono hz.le])
   (by linarith [r.span_pos,r.time_gap hi])
 have hwidth:r.tail A i-r.low i z≤r.tail A z+1:=by
  have:r.time z-r.time i-r.span≤r.low i z:=le_max_left _ _
  unfold tail; linarith [r.span_small]
 have hr : - A-1 ≤ - r.τ:=by
  unfold τ; linarith [r.span_pos,r.lt]
 rw [← add_assoc]
 unfold lane
 refine le_trans (measureReal_union_le ..) (add_le_add ?_ le_rfl)
 have v:=(hp _ _ hl hs).trans (add_le_add
  (mul_le_mul_of_nonneg_left hwidth hν.nonneg) le_rfl)
 refine le_trans (measureReal_union_le ..) ?_
 refine le_trans (add_le_add
  (hμ _ _ hs (fun h => (r.τ_pos.trans_le hl).not_ge h.1))
  (hμ _ _ hr (fun h => (neg_lt_zero.mpr r.τ_pos).not_ge h.2))) ?_
 refine le_trans (add_le_add (mul_le_mul_of_nonneg_right v hc)
  (mul_le_mul_of_nonneg_right (hn _ _ hr le_rfl) hc)) ?_
 refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left ..) hc))
 apply le_of_eq; ring
private lemma bill_bound (i:Fin (r.size B A)) (μ:Measure F.Time)
  (hμ : ∀ K,IsCompact K → 1∉K → μ K ≠ ∞) {L C:ℝ} (hL:0≤L) (hC:0≤C)
  (hv : ∀ z<r.count A,μ.real (r.lane B A (r.k B i) z)≤L*r.tail A z+C):
  ∫ x,(r.pack B hb.le hA t).bill i x ∂μ≤exp r.span *
   ((L*peak b A+peak b A*C)+(L*r.beat b A+peak b A*C)):=by
 have hk:=r.k_lt B i
 refine (r.integral_pay B hb hA t i μ hμ).trans
  (mul_le_mul_of_nonneg_left (add_le_add ?_ (r.jump_bound hb hA _ _ hC hv)) (exp_pos _).le)
 refine le_trans (mul_le_mul_of_nonneg_left (hv _ hk) (r.height_pos hb hA hk.le).le) ?_
 rw [mul_add,mul_left_comm]
 exact add_le_add (mul_le_mul_of_nonneg_left (r.height_mul_tail hb hA hk.le) hL)
  (mul_le_mul_of_nonneg_right (r.height_peak hb hA hk.le) hC)
private lemma eventually_tax (hν:Rate ν ρ) {α β:ℝ} (hα:0<α)
  (hβ:exp r.span*(ρ*b)<β):
  ∀ᶠ A in atTop, ∀ hA:1<A, ∀ t,(r.pack B hb.le hA t).Tax ν B α β:=by
 obtain ⟨D,hD,hbgt⟩:=r.budget B hν
 let e:=exp r.span
 have a:Tendsto (fun A => e*2*peak b A) atTop (𝓝 0):=by
  simpa using (tendsto_peak b).const_mul (e*2)
 have q:Tendsto (fun A => e*(ρ*r.beat b A+peak b A*(ρ+2*D)))
   atTop (𝓝 (e*(ρ*b))):=by
  simpa using (((r.tendsto_beat hb).const_mul ρ).add
   ((tendsto_peak b).mul_const (ρ+2*D))).const_mul e
 filter_upwards [a.eventually (gt_mem_nhds hα),q.eventually (gt_mem_nhds hβ)] with A ha hq
 intro hA t i μ c hμ hc hbud
 refine (r.bill_bound B hb hA t i μ hμ (mul_nonneg hν.nonneg hc)
  (add_nonneg (mul_nonneg hD hc) measureReal_nonneg)
  (hbgt μ hc hbud hA _ (r.k_lt B i))).trans ?_
 refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right ha.le measureReal_nonneg)
  (mul_le_mul_of_nonneg_right hq.le hc))
 unfold e; apply le_of_eq; ring
variable {ε:ℝ}
private lemma small (ρ:ℝ) (hε:0<ε) (S:Set ℝ) (hS:S.Finite):
  ∃ r:Pulse,r.span≤ε ∧ ∀ b∈S,
   exp r.span*(ρ*b)<ρ*b+ε ∧
   b*B.ncard/F.degree-ε<b*((1-r.θ)*B.ncard/F.degree):=by
 have h : ∀ᶠ x:ℝ in 𝓝 0, ∀ b∈S,
   exp ((1-x)*x)*(ρ*b)<ρ*b+ε ∧
   b*B.ncard/F.degree-ε<b*((1-x)*B.ncard/F.degree):=by
  apply hS.eventually_all.mpr
  intro b _
  rw [eventually_and]
  constructor
  · have hc:ContinuousAt (fun x => exp ((1-x)*x)*(ρ*b)) 0:=by fun_prop
    exact hc.eventually (gt_mem_nhds (by simpa))
  · have hc:ContinuousAt (fun x => b*((1-x)*B.ncard/F.degree)) 0:=by fun_prop
    exact hc.eventually (lt_mem_nhds (by simpa [mul_div_assoc]))
 obtain ⟨x,hx,h',hs⟩:=((show ∀ᶠ x:ℝ in 𝓝[>] 0,0<x from self_mem_nhdsWithin).and
  ((h.and (gt_mem_nhds (lt_min hε (show (0:ℝ)<1/2 by norm_num)))).filter_mono
   nhdsWithin_le_nhds)).exists
 obtain ⟨h1,h2⟩:=lt_min_iff.mp hs
 let r:Pulse:=⟨x,hx,h2,x,hx,by linarith⟩
 exact ⟨r,r.span_lt.le.trans h1.le,h'⟩
private lemma eventually_harmonic (hν:Rate ν ρ) (hε:0<ε) (hlen:r.span≤ε)
  (h₁:exp r.span*(ρ*b)<ρ*b+ε)
  (h₂:b*B.ncard/F.degree-ε<b*((1-r.θ)*B.ncard/F.degree)):
  ∀ᶠ A in atTop, ∀ hA:1<A,(r.pack B hb.le hA t).Harmonic ν ρ B b t ε:=by
 have d:0<(F.degree:ℝ):=by exact_mod_cast F.degree_pos
 have hs:b*(1-r.θ)<b:=mul_lt_of_lt_one_right hb (by linarith [r.posθ])
 filter_upwards [r.eventually_tax B hb hν hε h₁,(tendsto_peak b).eventually (gt_mem_nhds hε),
  ((r.tendsto_beat hb).mul_const _).eventually (lt_mem_nhds h₂),
  ((r.tendsto_beat hb).mul_const _).eventually (gt_mem_nhds hs)] with A htx ht hl hu
 intro hA
 exact {
  color:=r.color_mem B
  after i:=by erw [a]; exact le_add_of_nonneg_right (r.time_nonneg _)
  len i:=by erw [len]; exact hlen
  height i:=(r.height_peak hb hA (r.k_lt B i).le).trans ht.le
  pos i:=by
   erw [slot_mu]
   exact mul_pos (r.height_pos hb hA (r.k_lt B i).le) (div_pos r.span_pos d)
  lower:=by rw [pack_mu]; exact hl.le
  upper:=by
   rw [pack_mu,← mul_div_assoc,← mul_assoc]
   gcongr
  tax:=htx hA t }
end BSD.P2.Wild.Pulse
namespace BSD.P2.Wild
open Filter
lemma Rate.exists_pulse {F:Level} {ν:ℝ → ℝ → ℝ} {ρ:ℝ}
  (hν:Rate ν ρ) (B:Set F.G) (t:ℝ) {ε:ℝ} (hε:0<ε)
  (S:Set ℝ) (hS:S.Finite) (W:Set (FPlace F)) (hW:W.Finite):
  ∃ p:Profile, ∀ b∈S,0<b → ∃ P:Pack F,
   P.Harmonic ν ρ B b t ε∧P.p=b•p ∧ ∀ w∈W,P.OrbitTax w (b+ε):=by
 obtain ⟨r,hlen,h⟩:=Pulse.small B ρ hε S hS
 have he : ∀ᶠ A in atTop, ∀ b∈S, ∀ hb:0<b, ∀ hA:1<A,
   (r.pack B hb.le hA t).Harmonic ν ρ B b t ε ∧
   ∀ w∈W,(r.pack B hb.le hA t).OrbitTax w (b+ε):=by
  refine hS.eventually_all.mpr fun b hs => eventually_all.mpr fun hb => ?_
  filter_upwards [r.eventually_harmonic B hb t hν hε hlen (h b hs).1 (h b hs).2,
   hW.eventually_all.mpr (fun w _ => r.eventually_orbitTax B hb w hε)] with A ha hw
  exact fun hA => ⟨ha hA,fun w hmw => hw w hmw hA t⟩
 obtain ⟨A,hA,e⟩:=((eventually_gt_atTop 1).and he).exists
 refine ⟨(r.pack B zero_le_one hA t).p,fun b hs hb => ?_⟩
 exact ⟨_,(e b hs hb hA).1,r.pack_p B hb.le hA t,(e b hs hb hA).2⟩
end BSD.P2.Wild
end CurveBSD
end
namespace CurveBSD.BSD.H.Row.Pinboard
open Pulse Mat
open scoped Classical
variable {J K I:Type} [Field K] {m:Hub J K} {r:Pulse m}
 {P Q R P' Q':Slot} {A B C D:Shape J}
 {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
def numbered (a b:Equiv.Perm P) (c:P → I):Stitch I P:=
 ⟨a.trans b.symm,c∘a⟩
lemma numbered_via (a b e f:Equiv.Perm P) (c:P → I):
  (numbered a b c).via e f=numbered (e.trans a) (f.trans b) c:=rfl
abbrev marker (P:Slot):Shape J:=gray (Equiv.Perm P)
abbrev bindTag (P:Slot) (F:Col m A):=F.prod (m.here (marker P))
def unpin (x:Sheet r I P) (c:P → I):Mat (x.a*marker P) (x.b*marker P) K:=
 fun j => Matrix.of fun a b => x (numbered a.2 b.2 c) j a.1 b.1
def retag (e:Equiv.Perm P):Reindex (I:=J) (marker P) (marker P):=
 fun _ => ⟨fun a => e.symm.trans a,fun a => e.trans a,
  by intro; ext; simp,by intro; ext; simp⟩
def Press.action (l:Press P P F G):Mat (A*marker P) (B*marker P) K:=
 ∑ i,(Mat.kron (l.mat i) ((retag (l.π i)).mat K))
lemma Press.free_action (l:Press P P F G):
  (bindTag P F).Free (bindTag P G) l.action:=
 .sum (fun i => (l.free i).kron (m.ok_mat _).free) _
private lemma sum_pair (j:J) (f:(A*B:Shape J) j → K):
  ∑ a,f a = ∑ a, ∑ b,f (a,b):=Fintype.sum_prod_type _
private lemma act (y:Sheet r I P) (l:Mat A y.a K) (t:Mat B y.b K)
  (e f:Equiv.Perm P) (c:P → I)
  (j:J) (i:A j) (k:B j) (a b:Equiv.Perm P):
  ((Mat.mm ((Mat.kron l ((retag e).mat K))) ((Mat.mm (unpin y c) (((Mat.kron t ((retag f).mat K))).tr))))) j (i,a) (k,b) =
   ((Mat.mm l ((Mat.mm (y ((numbered a b c).via e f)) t.tr)))) j i k:=by
 simp [mm_apply,Matrix.mul_apply,sum_pair,unpin,Reindex.mat_apply,
  ← Equiv.eq_symm_apply,numbered_via, -tr_kron]
 rfl
open Flat
open scoped ENNReal
variable {Z:Type} [Fintype (P → I)] (g:Stereo m Z) (S:Format Z (P → I))
def soundings (x:Sheet r I P):=
 g.hear r S (bindTag P x.F) (bindTag P x.G) (unpin x)
lemma soundings_mono {x y:Sheet r I P} (h:x.cl≤y.cl):
  soundings g S x ≤ soundings g S y := by
 obtain ⟨l,t,k⟩:=cut.mp h
 apply le_trans _ (g.mono r S (unpin y) l.free_action t.free_action.tr)
 have e:(fun c => (Mat.mm l.action ((Mat.mm (unpin y c) t.action.tr))))=unpin x:=by
  funext c
  apply Mat.ext; rintro j ⟨i,a⟩ ⟨u,b⟩
  change _=x _ j i u
  rw [Press.action,sum_mm]
  simp only [Press.action,tr_sum,mm_sum,Mat.sum_apply,Matrix.sum_apply,k]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => act ..))
 rw [e]
 exact le_rfl
lemma soundings_old {c} (h:r.FiniteBid F G c) (x:Sheet r I P)
  (hx:soundings g S x ≠ ∞):
  soundings g S (Sheet.withOld h x)=r.bid F G c*soundings g S x:=
 Eq.trans (g.perm r S (Col.free_assoc ..) (Col.free_assoc ..) _ _ (fun _ _ _ _ => rfl))
  (g.cross r S h hx)
end CurveBSD.BSD.H.Row.Pinboard
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
variable {a b c d:Coords σ} {u v:ℝ}
open scoped Topology
abbrev pairIndex (a b:Coords σ):Index where
 val n:=a n⊕b n
lemma pair_tendsto (a b:Coords σ):
  Tendsto (fun n ↦ (σ.k n:ℝ)*(pairIndex a b).card n/σ.s n)
   σ.f (𝓝 (a.volume+b.volume)):=by
 refine (a.tendsto.add b.tendsto).congr fun n ↦ ?_
 simp [pairIndex,Index.card,mul_add,add_div]
abbrev pair (a b:Coords σ):Coords σ:=
 ⟨pairIndex a b,Index.fits_of_tendsto (pair_tendsto ..)⟩
lemma cap_pair (F:Level) (a b:Coords σ):cap F (pair a b)=cap F a+cap F b:=by
 unfold cap
 rw [(pair a b).volume_eq (pair_tendsto a b),add_mul]
lemma vol_mono (h:a.card ≤ᶠ[σ.f] b.card):a.volume≤b.volume:=by
 apply le_of_tendsto_of_tendsto a.tendsto b.tendsto
 filter_upwards [h] with n hn
 have:=σ.s_pos n
 gcongr
lemma cap_mono (F:Level) (h:a.card ≤ᶠ[σ.f] b.card):cap F a≤cap F b:=
 mul_le_mul_of_nonneg_right (vol_mono h) (by positivity)
lemma card_le_of_injective {α β:Type*} [Fintype α] [Fintype β] {M:Matrix β α Qbar}
  (h:Function.Injective M.mulVec):Fintype.card α≤Fintype.card β:=by
 simpa using LinearMap.finrank_le_finrank_of_injective (f:=M.mulVecLin) h
lemma Inj.cap_le {M:Mat a b} (hi:Inj σ M) (F:Level):
  cap F a≤cap F b:=
 cap_mono F (hi.mono fun _ ↦ card_le_of_injective)
def cols (M:Mat a c) (N:Mat b c):Mat (pair a b) c:=
 fun n ↦ (M n).fromCols (N n)
def rows (M:Mat c a) (N:Mat c b):Mat c (pair a b):=
 fun n ↦ (M n).fromRows (N n)
def mdInl (a b:Coords σ):Mat a (pair a b):=rows 1 0
def mdInr (a b:Coords σ):Mat b (pair a b):=rows 0 1
def mdFst (a b:Coords σ):Mat (pair a b) a:=cols 1 0
def mdSnd (a b:Coords σ):Mat (pair a b) b:=cols 0 1
lemma Allowed.cols {M:Mat a c} {N:Mat b c} (hM:Allowed σ F u M) (hN:Allowed σ F u N):
  Allowed σ F u (cols M N):=by
 have m:Allowed σ F u (Primary.cols M (0:Mat b c)):=
  hM.of_entries (.of_forall fun _ i z ↦ Sum.rec (fun j ↦ .inr ⟨i,j,rfl⟩) (fun _ ↦ .inl rfl) z)
 have n:Allowed σ F u (Primary.cols (0:Mat a c) N):=
  hN.of_entries (.of_forall fun _ i z ↦ Sum.rec (fun _ ↦ .inl rfl) (fun j ↦ .inr ⟨i,j,rfl⟩) z)
 refine (m.add n).congr (.of_forall fun i ↦ ?_)
 ext x y
 cases y
 · exact add_zero _
 · exact zero_add _
lemma Allowed.rows {M:Mat c a} {N:Mat c b} (hM:Allowed σ F u M) (hN:Allowed σ F u N):
  Allowed σ F u (rows M N):=by
 have m:Allowed σ F u (Primary.rows M (0:Mat c b)):=
  hM.of_entries (.of_forall fun _ z ↦ Sum.rec (fun i j ↦ .inr ⟨i,j,rfl⟩) (fun _ _ ↦ .inl rfl) z)
 have n:Allowed σ F u (Primary.rows (0:Mat c a) N):=
  hN.of_entries (.of_forall fun _ z ↦ Sum.rec (fun _ _ ↦ .inl rfl) (fun i j ↦ .inr ⟨i,j,rfl⟩) z)
 refine (m.add n).congr (.of_forall fun i ↦ ?_)
 ext x y
 cases x
 · exact add_zero _
 · exact zero_add _
lemma alInl:Allowed σ F (u-u) (mdInl a b) := .rows (.one (by simp)) .zero
lemma alInr:Allowed σ F (u-u) (mdInr a b) := .rows .zero (.one (by simp))
lemma alFst:Allowed σ F (u-u) (mdFst a b) := .cols (.one (by simp)) .zero
lemma alSnd:Allowed σ F (u-u) (mdSnd a b) := .cols .zero (.one (by simp))
namespace World
variable (w:World σ F)
section
variable {M:Mat a c} {N:Mat b c} (hM:Allowed σ F (v-u) M) (hN:Allowed σ F (v-u) N)
include hM hN
lemma mdInl_cols:
  w.through u u (mdInl a b) ≫ w.through u v (cols M N)=w.through u v M:=by
 rw [through_comp _ alInl (hM.cols hN)]
 congr 1
 funext n
 unfold mdInl rows cols
 rw [Matrix.fromCols_mul_fromRows]
 simp
lemma mdInr_cols:
  w.through u u (mdInr a b) ≫ w.through u v (cols M N)=w.through u v N:=by
 rw [through_comp _ alInr (hM.cols hN)]
 congr 1
 funext n
 unfold mdInr rows cols
 rw [Matrix.fromCols_mul_fromRows]
 simp
end
section
variable {M:Mat c a} {N:Mat c b} (hM:Allowed σ F (v-u) M) (hN:Allowed σ F (v-u) N)
include hM hN
lemma rows_mdFst:
  w.through u v (rows M N) ≫ w.through v v (mdFst a b)=w.through u v M:=by
 rw [through_comp _ (hM.rows hN) alFst]
 congr 1
 funext n
 unfold mdFst rows cols
 rw [Matrix.fromCols_mul_fromRows]
 simp
lemma rows_mdSnd:
  w.through u v (rows M N) ≫ w.through v v (mdSnd a b)=w.through u v N:=by
 rw [through_comp _ (hM.rows hN) alSnd]
 congr 1
 funext n
 unfold mdSnd rows cols
 rw [Matrix.fromCols_mul_fromRows]
 simp
end
lemma md_total:
  w.through u u (mdFst a b) ≫ w.through u u (mdInl a b) +
  w.through u u (mdSnd a b) ≫ w.through u u (mdInr a b) =
  𝟙 (w.tape (pair a b) u):=by
 rw [through_comp _ alFst alInl,through_comp _ alSnd alInr,
   ← through_add _ (alInl.comp alFst) (alInr.comp alSnd),
   ← through_one]
 congr 1
 funext n
 unfold mdFst mdInl mdSnd mdInr rows cols
 rw [Pi.add_apply,Matrix.fromRows_mul,Matrix.fromRows_mul]
 ext x y
 cases x <;> cases y <;> simp [Matrix.one_apply]
abbrev binTape (a b:Coords σ) (u:ℝ):BinSum (w.tape a u) (w.tape b u) where
 pt:=w.tape (pair a b) u
 inl:=w.through u u (mdInl a b)
 inr:=w.through u u (mdInr a b)
 fst:=w.through u u (mdFst a b)
 snd:=w.through u u (mdSnd a b)
 inl_fst:=by rw [mdFst,mdInl_cols _ (.one (by simp)) .zero,through_one]
 inr_fst:=by rw [mdFst,mdInr_cols _ (.one (by simp)) .zero,through_zero]
 inl_snd:=by rw [mdSnd,mdInl_cols _ .zero (.one (by simp)),through_zero]
 inr_snd:=by rw [mdSnd,mdInr_cols _ .zero (.one (by simp)),through_one]
 total:=w.md_total
lemma through_cols {M:Mat a c} {N:Mat b c}
  (hM:Allowed σ F (v-u) M) (hN:Allowed σ F (v-u) N):
  w.through u v (cols M N) =
   (w.binTape a b u).desc (w.through u v M) (w.through u v N):=by
 apply (w.binTape a b u).hom_ext'
 · rw [BinSum.inl_desc]
   exact w.mdInl_cols hM hN
 · rw [BinSum.inr_desc]
   exact w.mdInr_cols hM hN
lemma through_rows {M:Mat c a} {N:Mat c b}
  (hM:Allowed σ F (v-u) M) (hN:Allowed σ F (v-u) N):
  w.through u v (rows M N) =
   (w.binTape a b v).lift (w.through u v M) (w.through u v N):=by
 apply (w.binTape a b v).hom_ext
 · rw [BinSum.lift_fst]
   exact w.rows_mdFst hM hN
 · rw [BinSum.lift_snd]
   exact w.rows_mdSnd hM hN
lemma push_binTape {M:Mat a c} {N:Mat b c}
  (hM:Allowed σ F (v-u) M) (hN:Allowed σ F (v-u) N) (X Y):
  ((w.binTape a b u).subobj X Y).push (w.through u v (cols M N)) =
   X.push (w.through u v M)⊔Y.push (w.through u v N):=by
 rw [through_cols _ hM hN,BinSum.subobj,push_sup, ← push_comp, ← push_comp,
  BinSum.inl_desc,BinSum.inr_desc]
lemma binTape_anchor [w.Good] (hu:0≤u) (p:Pole):
  (w.binTape a b u).subobj (w.anchor a u p) (w.anchor b u p)=w.anchor (pair a b) u p:=by
 apply le_antisymm
 · rw [BinSum.subobj]
   exact sup_le
    (push_le_iff_le_pull.mpr (w.le_pull_anchor hu le_rfl alInl _))
    (push_le_iff_le_pull.mpr (w.le_pull_anchor hu le_rfl alInr _))
 · rw [BinSum.subobj_eq_pull]
   exact le_inf (w.le_pull_anchor hu le_rfl alFst _) (w.le_pull_anchor hu le_rfl alSnd _)
end World
open Set
lemma extend_cols {α β γ:Type} [Fintype α] [Fintype β] [Fintype γ]
  (M:Matrix γ α Qbar) (N:Matrix γ β Qbar) (hi:Function.Injective M.mulVec):
  ∃ s:Set β,
   Function.Injective (M.fromCols (N.submatrix id ((↑):s → β))).mulVec ∧
   N.rank≤Fintype.card (α⊕s):=by
 let v:=(M.fromCols N).col
 have h:LinearIndepOn Qbar v (range Sum.inl):=
  (linearIndepOn_range_iff Sum.inl_injective v).mpr (Matrix.mulVec_injective_iff.mp hi)
 let t:=h.extend (subset_univ _)
 let s:=Sum.inr ⁻¹' t
 let L:=M.fromCols (N.submatrix id ((↑):s → β))
 let f:(α⊕s) → (α⊕β):=Sum.map id Subtype.val
 have fi:Function.Injective f:=Sum.map_injective.mpr ⟨Function.injective_id,Subtype.val_injective⟩
 have ft:range f=t:=by
  apply le_antisymm
  · rintro _ ⟨(x|x),rfl⟩
    · exact h.subset_extend _ (mem_range_self _)
    · exact x.prop
  · rintro (x|x) hx
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr ⟨x,hx⟩,rfl⟩
 have eq:L.col=v∘f:=funext (by rintro (_|_) <;> rfl)
 refine ⟨s, ?_, ?_⟩
 · change Function.Injective L.mulVec
   rw [Matrix.mulVec_injective_iff,eq, ← linearIndepOn_range_iff fi,ft]
   exact h.linearIndepOn_extend _
 · refine le_trans ?_ L.rank_le_card_width
   rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols,eq,range_comp,ft]
   apply Submodule.finrank_mono
   apply Submodule.span_le.mpr
   rintro _ ⟨j,rfl⟩
   exact h.image_subset_span_image_extend _ ⟨Sum.inr j,trivial,rfl⟩
lemma Inj.extend {M:Mat a c} (hi:Inj σ M)
  {I:ℕ → Type} [∀ n,Fintype (I n)]
  (X:Mx I c):
  ∃ (b:Coords σ) (f : ∀ n,b n → I n),
   Inj σ (cols M (fun n ↦ (X n).submatrix id (f n))) ∧
   ∀ᶠ n in σ.f,(X n).rank≤(pair a b).card n:=by
 choose! s hs using fun n ↦ extend_cols (M n) (X n)
 replace hs:=hi.mono hs
 let b':Index:={val n:=s n}
 have hb:b'.Fits σ:=Index.fits_of_le c <| hs.mono fun n hn ↦
  le_trans (Fintype.card_le_of_injective _ Sum.inr_injective) (card_le_of_injective hn.1)
 exact ⟨⟨b',hb⟩,fun _ ↦ Subtype.val,hs.mono fun _ h ↦ h.1,hs.mono fun _ h ↦ h.2⟩
abbrev noIndex:Index where
 val _:=Empty
lemma no_tendsto (σ:Scale):
  Tendsto (fun n ↦ (σ.k n:ℝ)*noIndex.card n/σ.s n) σ.f (𝓝 0):=by
 simp [Index.card,noIndex]
abbrev noCoords (σ:Scale):Coords σ:=
 ⟨noIndex,Index.fits_of_tendsto (no_tendsto σ)⟩
lemma cap_no (F) (σ):cap F (noCoords σ)=0:=by
 rw [cap,(noCoords σ).volume_eq (no_tendsto σ),zero_mul]
lemma Inj.empty (M:Mat (noCoords σ) a):Inj σ M:=
 .of_forall fun _ _ _ _ ↦ funext (fun x ↦ Empty.elim x)
end BSD.P2.Primary
end CurveBSD
end
namespace CurveBSD.BSD.H.Model
open P2 P2.Count P2.Primary
variable {F:Level}
open scoped Classical
namespace Shade
variable (s:Shade F)
def units {σ:Scale} (c:Coords σ):=cap F c/s.deg
def colors:Finset F.G:=
 Set.toFinite {g:F.G | ∀ x:s.K,g⁻¹ (s.incl x)=s.τ x} |>.toFinset
lemma mem_colors {g:F.G}:g∈s.colors ↔ ∀ x:s.K,g⁻¹ (s.incl x)=s.τ x:=
 Set.Finite.mem_toFinset _
def Above (v w:FPlace F):Prop:=
 ∀ x:s.K,w.abs (s.incl x)=v.abs (s.τ x)
def single (F:Level) (g:F.G):Shade F:=⟨_,le_rfl,g⁻¹.toAlgHom⟩
def ofTint:(t:Tint) → t.Good F → Shade F
 | .all,_ => ⟨⊥,bot_le,IntermediateField.inclusion bot_le⟩
 | .single L g,h => ⟨L.toIntermediateField,h,(Level.incl h).comp g⁻¹.toAlgHom⟩
lemma colors_nonempty:s.colors.Nonempty:=by
 let:=s.incl.toAlgebra
 let f:=s.τ.liftNormal F
 refine ⟨(AlgEquiv.ofBijective f ⟨f.injective,
  (LinearMap.injective_iff_surjective (f:=f.toLinearMap)).mp f.injective⟩)⁻¹, ?_⟩
 rw [mem_colors,inv_inv]
 exact fun x => s.τ.liftNormal_commutes F x
lemma card_colors:s.deg*s.colors.card=F.degree:=by
 let:=s.incl.toAlgebra
 have:=IsGalois.tower_top_of_isGalois ℚ s.K F
 obtain ⟨g,hg⟩:=s.colors_nonempty
 let f (u:Gal(F/s.K)):s.colors:=
  ⟨(g⁻¹*u.restrictScalars ℚ)⁻¹,(s.mem_colors).mpr (fun x => by
   rw [inv_inv,AlgEquiv.mul_apply,AlgEquiv.restrictScalars_apply,
    show s.incl x=algebraMap s.K F x from rfl,u.commutes]
   exact (s.mem_colors).mp hg x)⟩
 have h:Function.Bijective f:=by
  refine ⟨fun _ _ eq => AlgEquiv.restrictScalars_injective ℚ
   (mul_left_cancel (inv_injective (congrArg Subtype.val eq))), ?_⟩
  rintro ⟨u,hu⟩
  refine ⟨{ (g*u⁻¹) with commutes':=fun x => ?_ }, ?_⟩
  · change g (u⁻¹ (s.incl x))=s.incl x
    rw [s.mem_colors.mp hu, ← s.mem_colors.mp hg]
    exact g.apply_symm_apply _
  · apply Subtype.ext
    change (g⁻¹*(g*u⁻¹))⁻¹=u
    rw [inv_mul_cancel_left,inv_inv]
 have H:=Nat.card_congr (Equiv.ofBijective f h)
 rw [IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card,Fintype.card_coe] at H
 rw [← H]
 exact Module.finrank_mul_finrank ℚ s.K F
lemma cast_deg_pos:(0:ℝ)<s.deg:=Nat.cast_pos.mpr s.deg_pos
@[simp] lemma colors_single (g:F.G):(single F g).colors={g}:=by
 ext b
 rw [mem_colors,Finset.mem_singleton]
 exact ⟨fun h => inv_injective (AlgEquiv.ext h),fun he => by subst b; exact fun _ => rfl⟩
@[simp] lemma deg_single (g:F.G):(single F g).deg=F.degree:=rfl
@[simp] lemma deg_ofTint (t) (ht:t.Good F):(ofTint t ht).deg=t.deg:=by
 cases t
 · exact IntermediateField.finrank_bot
 · rfl
@[simp] lemma colors_ofTint (t) (ht:t.Good F):(ofTint t ht).colors=t.fiber F:=by
 ext b
 rw [mem_colors]
 cases t with
 | all =>
   rw [iff_true_intro (Tint.mem_fiber_all _),iff_true]
   rintro ⟨_,q,rfl⟩
   exact b⁻¹.commutes q
 | single L g =>
   change L≤F at ht
   rw [Tint.mem_fiber_single ht]
   change (∀ x:L,b⁻¹ (Level.incl ht x)=Level.incl ht (g⁻¹ x)) ↔ _
   simp only [← Level.incl_restr,map_inv]
   exact ⟨fun h => inv_injective (AlgEquiv.ext fun z => (Level.incl ht).injective (h z)),
    fun he => by rw [he]; exact fun _ => rfl⟩
variable {σ:Scale} (c:Coords σ)
lemma units_nonneg : 0 ≤ s.units c :=
 div_nonneg (mul_nonneg c.volume_nonneg (Nat.cast_nonneg _)) s.cast_deg_pos.le
lemma units_eq:s.units c=s.colors.card*c.volume:=by
 rw [units,cap, ← s.card_colors,Nat.cast_mul,div_eq_iff s.cast_deg_pos.ne']
 ring
@[simp] lemma units_single (g:F.G):(single F g).units c=c.volume:=by
 simp [units_eq]
lemma units_ofTint (t) (ht:t.Good F):(ofTint t ht).units c=cap F c/t.deg:=by
 simp [units]
end Shade
namespace Tariff
def gens (K:IntermediateField ℚ Qbar):ℝ:=
 if h : ∃ H,Generators K H then h.choose else 1
lemma gens_spec (K:IntermediateField ℚ Qbar) [NumberField K]:Generators K (gens K):=by
 rw [gens,dite_eq_left (Generators.exists_bound K)]
 exact Exists.choose_spec _
lemma gens_pos (K:IntermediateField ℚ Qbar):0<gens K:=by
 unfold gens
 split
 · exact Generators.pos (Exists.choose_spec _)
 · exact zero_lt_one
def r (t:Tariff):Option Level → ℝ
 | none => t.C*(1:ℕ)^t.A*gens ⊥
 | some L => t.C*(L.degree:ℝ)^t.A*gens L.toIntermediateField
lemma r_pos (t:Tariff) (o):0<t.r o:=by
 cases o with
 | none => simpa [r] using mul_pos t.pos (gens_pos ⊥)
 | some L =>
   exact mul_pos (mul_pos t.pos <| pow_pos (Nat.cast_pos.mpr L.degree_pos) _) (gens_pos _)
lemma price_ofTint {σ:Scale} (t:Tariff) (c:Coords σ) (w) (B)
  (x) (hx:x.Good F):
  let s:=Shade.ofTint x hx
  t.price s (gens s.K) B (s.units c) w=cap F c*B.bound x t.r w:=by
 simp only [price,Shade.units_ofTint,error,Shade.deg_ofTint,FreqBox.bound]
 have he:t.r x.level=t.C*(x.deg:ℝ)^t.A*gens (Shade.ofTint x hx).K:=by
  cases x <;> rfl
 rw [he]
 ring
end Tariff
end CurveBSD.BSD.H.Model
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Slot
open CurveBSD
open P2 P2.Count P2.Primary Model
open CategoryTheory CategoryTheory Limits SharedCat Filter Real
open scoped ENNReal Classical
abbrev Plan (σ:Scale) (F:Level):=
 H2.Atlas.{0} (CountCat σ) (fun v:FPlace F => F.mass (.finite v))
variable {σ:Scale} {F:Level}
def InPart (v:FPlace F):Sector → Prop
 | .whole p => v.p=p
 | .single E w => ∃ h:E≤F,Level.below h (.finite v) = .finite w
def Belongs (w:AbsPlace):Sector → Prop
 | .whole p => w.base = .finite (ratPlace p)
 | .single E v => w.res E = .finite v
def tests (A:Plan σ F) (X:CountCat σ):LocTests (A.gen.Cut X) where
 costLe U r:=0≤r∧A.ht U≤ENNReal.ofReal r
 span a X Y Z := ∀ v,InPart v a → ∀ D:ℝ,0≤D →
  A.red v D X≤A.red v D Y⊔A.red v D Z
 le a d X Y := ∀ v,InPart v a → ∀ D:ℝ,0≤D → D≤d →
  A.red v D X≤A.red v D Y
def codim {C:Type*} [Category* C] [Abelian C] [Length C] {X:C} (Y:Subobject X):ℝ:=
 len X-size Y
def widen (F:Level) (c:Coords σ) (u w:ℝ):wire F c u ⟶ wire F c w:=
 feed F u w 1
structure Sheet {σ:Scale} (c:Coords σ) where
 d:Coords σ
 w:ℝ
 M:Mat c d
 h:ℝ
def Sheet.OK {c:Coords σ} (T:Sheet c) (F:Level) (u:ℝ):Prop:=
 u≤T.w∧Allowed σ F (T.w-u) T.M∧0≤T.h
def Derive (F:Level) (a:Route) (D:ℝ) (B:FreqBox) {c:Coords σ}
  {ι:Type*} [Fintype ι] (T:ι → Sheet c) (U:Sheet c):Prop:=
 ∃ ε:ℝ,0<ε ∧ ∀ᶠ n in σ.f, ∀ j, ∃ z : ∀ i,(T i).d n → Qbar,
  (∀ k,U.M n j k = ∑ i, ∑ r,z i r*(T i).M n r k) ∧
  ∀ i r,z i r∈F.toIntermediateField ∧
   ∀ w:AbsPlace,Belongs w a.target →
    w.abs (z i r)≤1∧((T i).h<U.h →
     w.abs (z i r)≤exp (-(σ.k n:ℝ) *
      (D/exp B.x+(U.h-(T i).h)*logPeriod a.prime+ε)))
structure Lens (A:Plan σ F) where
 eval (v:FPlace F) (D:ℝ) (c:Coords σ) (u:ℝ) (B:FreqBox) (s:Shade F):
  (A.loc v D).Cut (wire F c u)
def Lens.row {A:Plan σ F} (L:Lens A)
  (v:FPlace F) (D u:ℝ) (B:FreqBox) (s:Shade F) {c:Coords σ}
  (T:Sheet c):(A.loc v D).Cut (wire F c u):=
 if h:0<T.h then
  (A.loc v D).pull (feed F u T.w T.M) (L.eval v D T.d T.w (B.resize T.h h) s)
 else ⊤
def Separate (p:Nat.Primes) (s t:Shade F):Prop:=
 ∃ (E:Level) (he:E≤F),E.Unram p ∧ ∃ g k,g≠k ∧
  s = .ofTint (.single E g) he∧t = .ofTint (.single E k) he
def Independent {ι:Type*} (p:Nat.Primes) (I:Finset ι)
  (B:ι → FreqBox) (s:ι → Shade F):Prop:=
 (∃ x, ∀ i∈I,(B i).band⊆Set.Ico x (x+logPeriod p)) ∧
  (I:Set ι).Pairwise (fun i j => Disjoint (B i).band (B j).band ∨
   Separate p (s i) (s j))
def Lands (a:Route) (s:Shade F):Prop:=
 ∀ σ:GQ,F.res σ∈s.colors → σ∈a.group
lemma lands_tint (a:Route) (ok:a.tint.Good F):
  Lands a (Shade.ofTint a.tint ok):=by
 intro σ
 rw [Shade.colors_ofTint,Tint.res_mem_fiber ok]
 cases a with
 | whole => exact fun _ => trivial
 | single E v g => exact fun h => congrArg (fun k => k•v) h
structure Pane (A:Plan σ F) extends Lens A where
 through (v) {D} (hD:0≤D) {c d:Coords σ} {u w} (hu:0≤u) (hw:u≤w)
   {M:Mat c d} (hM:Allowed σ F (w-u) M) (B s):
  eval v D c u B s≤(A.loc v D).pull (feed F u w M) (eval v D d w B s)
 through_widen (v) {D} (hD:0≤D) (c:Coords σ) {u w} (hu:0≤u) (hw:u≤w) (B s):
  (A.loc v D).pull (widen F c u w) (eval v D c w B s)=eval v D c u B s
 anti (v) {D} (hD:0≤D) (c) {u} (hu:0≤u) {B C:FreqBox} (h:B≤C) (s):
  eval v D c u C s≤eval v D c u B s
 le_single (v) {D} (hD:0≤D) (c) {u} (hu:0≤u) (B) (s:Shade F) {g} (hg:g∈s.colors):
  eval v D c u B s≤eval v D c u B (.single F g)
 row_le {ι:Type} [Fintype ι] (v) {D} (hD:0≤D) (a:Route) (ok:a.tint.Good F)
   (s:Shade F) (lands:Lands a s) (hv:InPart v a.sec)
   {u} (hu:0≤u) (B) {c:Coords σ} (T:ι → Sheet c) (U:Sheet c)
   (hT : ∀ i,(T i).OK F u) (hU:U.OK F u) (test:Derive F a D B T U):
  (⨅ i,toLens.row v D u B s (T i)) ≤
   toLens.row v D u B s U
 cross (v) {D} (hD:0≤D) (a:Route) (ok:a.tint.Good F) (hv:InPart v a.sec)
   (hr:a.Unram) (c) {u} (hu:0≤u) (i:ℤ) (B C:FreqBox)
   (band:(B.trans (i*logPeriod a.prime)).band=C.band)
   (lt:B.h<C.h) (dur:D≤B.crossDur a.prime C):
  eval v D c u C (.ofTint (a.turn i) (a.turn_allowed ok i)) ≤
   eval v D c u B (.ofTint a.tint ok)
 joint (v) {D} (hD:0≤D) (c) {u} (hu:0≤u)
   {ι:Type} (I:Finset ι) (B:ι → FreqBox) (s:ι → Shade F)
   (sep:Independent v.p I B s) (act : ∀ i∈I,(B i).Active v.p u):
  codim (⨅ i∈I,eval v D c u (B i) (s i))=D * ∑ i∈I,(s i).units c*(B i).μ
structure Ship (A:Plan σ F) where
 lenPres:A.gen.inc.LenPres
 [lim:PreservesFiniteLimits A.gen.inc]
 [colim:PreservesFiniteColimits A.gen.inc]
 ker (c:Coords σ) (u:ℝ) (B:FreqBox) (s:Shade F):
  A.gen.Cut (wire F c u)
abbrev Ship.world {A:Plan σ F} (S:Ship A):World σ F where
 C:=A.gen.C
 inc:=A.gen.inc
 lim:=S.lim
 colim:=S.colim
 lenPres:=S.lenPres
 box c u B g:=S.ker c u B (.single F g)
 loc c u:=tests A (wire F c u)
structure Fleet (A:Plan σ F) (t:Tariff) extends Pane A,Ship A where
 good:toShip.world.Good
 ker_eq (c) {u} (hu:0≤u) (B s):
  ker c u B s = ⨅ g∈s.colors,toShip.world.box c u B g
 finite (c) {u} (hu:0≤u) (B s):A.ht (ker c u B s)≠⊤
 cost (c) {u} (B:FreqBox) (h:B.μ≤u) (s:Shade F) {H} (hH:Generators s.K H):
  (A.ht (ker c u B s)).toReal≤t.price s H B (s.units c) u
 red_le (v) {D} (hD:0≤D) (c) {u} (hu:0≤u) (B s):
  A.red v D (ker c u B s)≤eval v D c u B s
 red_eq (v) {D} (hD:0≤D) (c) {u} (B:FreqBox) (h:B.Active v.p u) (s):
  A.red v D (ker c u B s)=eval v D c u B s
 codim_ker (c) {u} (B:FreqBox) (h:B.μ≤u) (s):
  codim (ker c u B s)=s.units c*B.μ
 deficit (c) {u} (B:FreqBox) (h:B.μ≤u) (s:Shade F)
   {H} (hH:Generators s.K H)
   (T:Finset (FPlace F)) (D:FPlace F → ℝ) (hD:0≤D):
  ∑ v∈T,F.mass (.finite v)*(D v*(s.units c*B.μ)-codim (eval v (D v) c u B s)) ≤
   t.price s H B (s.units c) u
 period (c) (hc:cap F c=1) {u} (hu:0≤u):
  Period t.r (Set.Iic F) u (toShip.world.loc c u) (toShip.world.cut c u) true
namespace Fleet
variable {A:Plan σ F} {t:Tariff} (S:Fleet A t)
abbrev world:=S.toShip.world
end Fleet
end CurveBSD.BSD.H.Slot
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Slot
open CurveBSD
open P2 P2.Count P2.Primary Model
open CategoryTheory CategoryTheory Limits SharedCat Filter Real NumberField
open scoped Classical
variable {σ:Scale} {F:Level} {A:Plan σ F}
def Native (L:Lens A) (t:Tariff):Prop:=
 ∀ (c) (B:FreqBox) (s:Shade F) (H:ℝ) (_:Generators s.K H)
  (u:ℝ) (_:B.h*log 2<u),
  ∃ X:A.gen.Cut (wire F c u),codim X=s.units c*B.μ ∧
   A.ht X≤ENNReal.ofReal (t.price s H B (s.units c) u) ∧
   ∀ v D,0≤D → A.red v D X≤L.eval v D c u B s
def expo (σ:Scale) (p:Nat.Primes) (a:ℝ) (n:ℕ):ℕ:=
 ⌈σ.k n*(a/logPeriod p)⌉₊
def radMap (c:Coords σ) (p:Nat.Primes) (a:ℝ):Mat c c:=
 fun n => ((p.val:Qbar)^expo σ p a n)•(1:Matrix (c n) (c n) Qbar)
def radix (F:Level) (c:Coords σ) (p:Nat.Primes) (u w:ℝ):
  wire F c u ⟶ wire F c w:=
 feed F u w (radMap c p (w-u))
def Savings (L:Lens A):Prop:=
 ∀ (v:FPlace F) (c:Coords σ) (B:FreqBox) (s:Shade F) (u w:ℝ),
  0≤u → u<w → ∃ D:ℝ,0≤D ∧
   codim ((A.loc v D).pull (radix F c v.p u w) (L.eval v D c w B s)) ≤
    D*(s.units c*B.μ)-s.units c*B.ν*(w-u)
def Reflects (L:Lens A):Prop:=
 ∀ (v:FPlace F) (D) (_:0≤D) (c:Coords σ) (B:FreqBox) (s:Shade F) (u w:ℝ),
  0≤u → u≤w → ∀ q,q≠v.p →
   (A.loc v D).pull (radix F c q u w) (L.eval v D c w B s)=L.eval v D c u B s
structure Prism (F:Level) where
 R:Type*
 [ring:CommRing R]
 coeff:𝓞 F →+* R
 cells:Set ℝ
 ideal:ℝ → FreqBox → Shade F → ℕ → ℝ → Ideal R
noncomputable instance projection2208L79p1:BsdAux.TypeOf (@Prism.ring) := @Prism.ring
structure Beam (F:Level) (c:Coords σ) where
 B:FreqBox
 s:Shade F
 d:Coords σ
 w:ℝ
 M:Mat c d
 f:Mat c d (𝓞 F)
def Beam.ok {c:Coords σ} (r:Beam F c) (u:ℝ):Prop:=
 u≤r.w∧Allowed σ F (r.w-u) r.M ∧
  ∀ᶠ n in σ.f, ∀ i j,(r.f n i j:Qbar)=r.M n i j
def Beam.pull {c:Coords σ} (r:Beam F c) (L:Lens A)
  (v:FPlace F) (D u:ℝ):(A.loc v D).Cut (wire F c u):=
 (A.loc v D).pull (feed F u r.w r.M) (L.eval v D r.d r.w r.B r.s)
def Beam.mem {c:Coords σ} (r:Beam F c) (P:Prism F)
  (D:ℝ) (n:ℕ) (a:ℝ) (x:c n → P.R):Prop:=
 ∀ i,((r.f n).map P.coeff).mulVec x i∈P.ideal D r.B r.s n a
def Horn (L:Lens A) (v:FPlace F) (P:Prism F):Prop:=
 ∀ (D) (_:0≤D) (c:Coords σ) (u) (_:0≤u)
  (ι:Type) [Fintype ι] (r:ι → Beam F c) (y:Beam F c),
  (∀ i,(r i).ok u) → y.ok u →
  (∀ᶠ n in σ.f, ∀ a∈P.cells, ∀ x,(∀ i,(r i).mem P D n a x) → y.mem P D n a x) →
   (⨅ i,(r i).pull L v D u)≤y.pull L v D u
def Chinese (L:Lens A) (v:FPlace F) (P:Prism F):Prop:=
 ∀ (D) (_:0≤D) (c:Coords σ) (u) (_:0≤u)
  (ι:Type) [Fintype ι] (B:ι → FreqBox) (s:ι → Shade F),
  (∀ i,(B i).Active v.p u) →
  (∀ n, ∀ a∈P.cells,Pairwise (fun i j =>
   P.ideal D (B i) (s i) n a⊔P.ideal D (B j) (s j) n a=⊤)) →
   codim (⨅ i,L.eval v D c u (B i) (s i))=D * ∑ i,(s i).units c*(B i).μ
structure Ready (L:Lens A) (t:Tariff) (prism:FPlace F → Prism F):Prop where
 lenPres:A.gen.inc.LenPres
 cutWitness:Native L t
 savings:Savings L
 horn (v):Horn L v (prism v)
 chinese (v):Chinese L v (prism v)
structure Harbor (A:Plan σ F) (t:Tariff) extends Pane A where
 lenPres:A.gen.inc.LenPres
 cutWitness:Native toLens t
 savings:Savings toLens
 reflects:Reflects toLens
end CurveBSD.BSD.H.Slot
end
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
abbrev prism (σ:Scale) {F:Level} (v:FPlace F):Prism F where
 R:=Twist (Ink v.p) F
 coeff:=Twist.inc (Ink v.p)
 cells:=belt v.p
 ideal D B s n r:=cellIdeal v.p σ (s.beta v) D B n r
end CurveBSD.BSD.H.Slot
end
