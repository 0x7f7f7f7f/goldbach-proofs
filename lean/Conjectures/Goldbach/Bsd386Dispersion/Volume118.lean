import Conjectures.Goldbach.Bsd386Dispersion.Volume117
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2
open SharedCat H
variable {A:Arith}
namespace Tape
variable {F:Level} {p q:Profile} {w:ℝ}
  {X Y Z:A.C} {s:Cut X} {t:Cut Y}
variable (T:Tape A)
def projection (d:Depth A) (w:ℝ) (p q:Profile) (s:Cut X) (f:X ⟶ Y):ℝ:=
 d.gap ((sat (T.induced w p q s)).push (_ ◁ f)) (sat (T.wall w q Y))
section Gap
variable (d:Depth A)
lemma gap_mono_spaces {S S' U U':Subobject X} (a:S≤S') (b:U'≤U):
  d.gap S U≤d.gap S' U':=
 dirDist_mono (Subobject.push_mono _ a) (Subobject.push_mono _ b)
lemma gap_shift (S U V:Subobject X) (h:V≤U):
  d.gap (S⊔V) U=d.gap S U:=by
 rw [Depth.gap_eq',Depth.gap_eq',sup_assoc,sup_of_le_right h]
lemma gap_cut_le [Bundle X] {s t:Cut X} (rs:Rational s) (rt:Rational t):
  d.gap (sat s) (sat t)≤dirDist s t*d.cost:=
 d.dirDist_spec_le rs rt
end Gap
variable [Shifts A] [H.Good A] {T} [T.Good]
private lemma ok [Neutral X] (hs:T.Core F s) (rs:Rational s) (g:Inc F w p q):
  T.InducedOK F w p q s:=
 hs.inducedOK rs g.reg g.hi.reg g.le g.hi.lt
omit [Shifts A] [H.Good A] in
private lemma gap_transport_aux (f:X ⟶ Y) (g:Y ⟶ Z) (d:Depth A)
  (U:Subobject X) (V R:Subobject Y) (W:Subobject Z)
  (maps:U.push f≤V) (res:R.push g≤W):
  d.gap (U.push (f ≫ g)) W≤d.gap (V.push g) W ∧
  d.gap (V.push g) W≤d.gap (U.push (f ≫ g)) W+d.gap V (U.push f⊔R):=by
 rw [Subobject.push_comp]
 refine ⟨gap_mono_spaces d (Subobject.push_mono _ maps) le_rfl, ?_⟩
 refine (d.gap_triangle _ ((U.push f⊔R).push g) _).trans ?_
 rw [add_comm]
 refine add_le_add ?_ (d.gap_push_le ..)
 rw [Subobject.push_sup,gap_shift d _ _ _ res]
lemma Core.projection_compare [Neutral X] [Neutral Y]
  (hs:T.Core F s) (rs:Rational s) (ht:T.Core F t) (rt:Rational t)
  (f:X ⟶ Y) (inj:s⊓pullCut f ⊥=⊥) (hf:s≤pullCut f t) (same:size s=size t)
  (g:Inc F w p q) (d:Depth A) (j:Y ⟶ Z):
  T.projection d w p q s (f ≫ j)≤T.projection d w p q t j ∧
  T.projection d w p q t j ≤
   T.projection d w p q s (f ≫ j)+(q.nu-p.nu)*(cutDeg t-cutDeg s):=by
 have u:=ok hs rs g
 have v:=ok ht rt g
 have r:=T.rational_wall g.hi Y
 have l:=T.rational_wall g.hi Z
 have gen:=hs.maps_induced ht f hf w p q
 have maps : (sat (T.induced w p q s)).push (_ ◁ f) ≤ sat (T.induced w p q t) := by
  rwa [v.rational.saturated.le_iff,liftCut_push,u.rational.liftCut_sat,v.rational.liftCut_sat,
   pushCut_le_iff]
 have res : (sat (T.wall w q Y)).push (_ ◁ j) ≤ sat (T.wall w q Z) := by
  rw [l.saturated.le_iff,liftCut_push,r.liftCut_sat,l.liftCut_sat,pushCut_le_iff]
  exact T.maps_wall ..
 obtain ⟨a,b⟩:=gap_transport_aux _ _ d _ _ _ _ maps res
 unfold projection
 rw [whiskerLeft_comp]
 refine ⟨a,b.trans (add_le_add le_rfl ?_)⟩
 have i:=hs.induced_inter rs g f inj
 have eq:pushCut (_ ◁ f) (T.induced w p q s)⊔T.wall w q Y=T.induced w p q t:=by
  rw [hs.induced_image rs g,eq_of_le_of_size_eq (pushCut_le_iff.mpr hf)
   (by rw [size_pushCut,inj,size_bot,sub_zero,same])]
 refine (d.gap_le _ _ (by rw [liftCut_sup,liftCut_push,r.liftCut_sat,
  u.rational.liftCut_sat,v.rational.liftCut_sat,eq])).trans ?_
 have e:=subdeg_exchange (_ ◁ f) (sat (T.induced w p q s)) (sat (T.wall w q Y))
 rw [← r.sat_pull, ← u.rational.sat_inf (r.pull _),i,subdeg_sat,subdeg_sat,subdeg_sat,
  u.degree,same] at e
 rw [sup_of_le_left (sup_le maps (r.sat_mono v.rational v.lo)),subdeg_sat,v.degree]
 unfold wall at *
 linarith only [e]
omit [Shifts A] [H.Good A] in
private lemma gap_interval [Bundle X] [Bundle Y]
  (d:Depth A) {L U:Subobject X} (hl:Saturated L) (h:L≤U) (S:Subobject Y):
  d.gap (U.tensor S) (L.tensor ⊤) ≤
   (P2.H.mass (U:A.C)-P2.H.mass (L:A.C))*d.gap S ⊥:=by
 have k:=(d.gapLE_sup_down S ⊥ _).mpr le_rfl
 rw [bot_sup_eq] at k
 rw [← d.gapLE_sup_down]
 refine (k.interval_left hl h).mono le_rfl (sup_le_sup le_rfl ?_)
 rw [← d.kernel_whiskerLeft_π, ← Subobject.pull_bot, ← Subobject.push_le_iff_le_pull,
  Subobject.push_tensor_whiskerLeft, ← d.kernel_π Y]
 rw [← Subobject.pull_bot,Subobject.push_pull,inf_bot_eq,Subobject.tensor_bot]
lemma Core.projection_le [Neutral X] [Bundle Y] (hs:T.Core F s) (rs:Rational s)
  (g:Inc F w p q) {u:Cut X} (ru:Rational u) (f:X ⟶ Y) (d:Depth A):
  T.projection d w p q s f ≤
   dirDist (T.induced w p q s) (T.shield w q u)*d.cost +
   (q.mu-p.mu)*d.gap ((sat u).push f) ⊥:=by
 let z:=T.induced w p q s
 let B:=z⊓T.shield w q u
 have o:=ok hs rs g
 have rq:=T.rational_safe g.hi
 have rp:=T.rational_safe g.lo
 have rb:Rational (T.shield w q u):=
  (T.rational_wall g.hi X).sup ((rational_top _).tensor ru)
 refine (d.gap_triangle _ ((sat B).push (T.obj w ◁ f)) _).trans (add_le_add ?_ ?_)
 · refine (d.gap_push_le ..).trans ?_
   simpa only [B,z,dirDist, ← inf_assoc,inf_idem] using
    gap_cut_le d o.rational (o.rational.inf rb)
 have lp:=(T.rational_wall g.hi X).sat_mono (T.rational_wall g.lo X)
  (T.wall_anti g _)
 have sub : sat B ≤ sat (T.wall w q X) ⊔ (sat (T.kernel w p)).tensor (sat u) := by
  rw [rp.saturated.tensor_eq_inf, ← rp.sat_tensor_top,inf_comm,
   show (BSD.P2.H.tensorCut (T.kernel w p) (⊤:Cut X))=T.wall w p X from rfl,
   ← sup_inf_assoc_of_le _ lp]
  refine le_inf ?_ ((o.rational.inf rb).sat_mono (T.rational_wall g.lo X)
   (inf_le_of_left_le o.hi))
  refine le_trans ((o.rational.inf rb).sat_mono rb inf_le_right) ?_
  unfold shield wall H.cylL
  rw [rq.sat_sup_tensor ru,rq.sat_tensor_top]
 refine (gap_mono_spaces d (Subobject.push_mono _ sub) le_rfl).trans ?_
 have map : (sat (T.wall w q X)).push (_ ◁ f) ≤ sat (T.wall w q Y) := by
  rw [(T.rational_wall g.hi Y).saturated.le_iff,liftCut_push,
   (T.rational_wall g.hi X).liftCut_sat,(T.rational_wall g.hi Y).liftCut_sat,pushCut_le_iff]
  exact T.maps_wall ..
 rw [Subobject.push_sup,sup_comm,gap_shift _ _ _ _ map,Subobject.push_tensor_whiskerLeft,
  wall,H.cylL,rq.sat_tensor_top]
 refine (gap_interval d rq.saturated
  (rq.sat_mono rp (T.kernel_antitone w g.reg.nonneg g.le)) _).trans ?_
 rw [rp.mass_sat,rq.mass_sat,T.size_kernel_safe g.lo,T.size_kernel_safe g.hi,
  show (w-p.mu)-(w-q.mu)=q.mu-p.mu by ring]
lemma Shuttle.gap_sections_le [Neutral X] (P:T.Shuttle F X) (g:Inc F w p q) (d:Depth A):
  d.gap (sat (P.strand w⊓T.wall w p X)) (sat (T.wall w q X)) ≤
   T.projection d w p q P.s P.f:=by
 have c:=P.core.clear_Γ w
 have r:=T.rational_wall g.lo X
 rw [strand,(c.rational.push _).sat_inf r,c.sat_push, ← Subobject.push_inf_pull]
 apply gap_mono_spaces d (Subobject.push_mono _ ?_) le_rfl
 have h:=ok P.core P.rat g
 rw [h.rational.saturated.le_iff,liftCut_inf,liftCut_pull,
  c.rational.liftCut_sat,r.liftCut_sat,h.rational.liftCut_sat,P.over_wall g.lo]
 exact h.sections
lemma change_cell {X:A.C} [Neutral X] (P Q:T.Shuttle F X)
  (e:liftCut P.web=liftCut Q.web) (d:Depth A) (g:Inc F w p q):
  T.projection d w p q Q.s Q.f≤T.projection d w p q P.s P.f +
   (q-p).nu*dgap Q.web P.web:=by
 let R:=P.meet Q
 have same:liftCut R.web=liftCut Q.web:=by
  rw [show R=P.meet Q from rfl,Shuttle.web_meet,liftCut_inf,e,inf_idem]
 obtain ⟨⟨i,hi,ai⟩,j,hj,aj⟩:=P.links Q
 have u:=(R.core.projection_compare R.rat P.core P.rat i (R.link_inj i hi) ai
  (by rw [← R.size_lift_web,same, ← e,P.size_lift_web]) g d P.f).1
 have v:=(R.core.projection_compare R.rat Q.core Q.rat j (R.link_inj j hj) aj
  (by rw [← R.size_lift_web,same,Q.size_lift_web]) g d Q.f).2
 rw [hi] at u
 rw [hj] at v
 rw [Profile.nu_sub,dgap_eq,inf_comm, ← Shuttle.web_meet,Shuttle.subdeg_web,Shuttle.subdeg_web]
 exact v.trans (add_le_add u le_rfl)
end Tape
end BSD.P2
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable (T:Tape A) {a b:ℝ}
def Balcony (F:Level) (W:Cut (T.obj a ⊗ X)) (B:Cut X):Prop:=
 ∀ (J:Concert F) (ε:ℝ),0<ε → ∀ᶠ n in atTop,
  dirDist (pushCut (T.eval a (J.beat n) ▷ X) W) (cylR _ B)≤ε*J.m n
private abbrev rel (I B:Subobject X):=dirDist (liftCut I) (liftCut B)
private lemma stack {X:A.C} (I:Subobject X) {B M:Subobject X} (h:B≤M):
  dgap I B=dgap I M+dgap (I⊓M) B∧rel I B=rel I M+rel (I⊓M) B:=by
 have e:I⊓M⊓B=I⊓B:=by rw [inf_assoc,inf_of_le_right h]
 constructor
 · rw [dgap_eq,dgap_eq,dgap_eq,e]; ring
 · unfold rel dirDist
   rw [← liftCut_inf, ← liftCut_inf, ← liftCut_inf,e]; ring
private lemma push_chi (I:Subobject X) (f:X ⟶ Y) (a):
  subchi (I.push f) a=dgap I (kernelSubobject f)+a*rel I (kernelSubobject f):=by
 have e:=subchi_push f I a
 rw [subchi,chi, ← size_liftCut,
  subchi,chi, ← size_liftCut,liftCut_inf] at e
 rw [dgap_eq,rel,dirDist,subdeg,subdeg]
 linarith only [e]
private abbrev pillar (Y:A.C) (M:Subobject X):Subobject (Y ⊗ X):=
 Subobject.tensor ⊤ M
private lemma slice [TensorSlope A] [Bundle Y] {I:Subobject (Y ⊗ X)}
  {M:Subobject X} (h:I≤pillar Y M) (B:Subobject X)
  [Bundle (M.push B.proj:A.C)] (a c:ℝ):
  dgap I (pillar Y B)+(c-a)*rel I (pillar Y B) ≤
   H0 Y (-a)*P2.H.mass (M.push B.proj:A.C)+P2.H.mass Y*H0 (M.push B.proj:A.C) c:=by
 rw [pillar,top_tensor_kernel, ← push_chi,sub_eq_neg_add]
 refine le_trans ?_ (H0_tensor_le ..)
 let S:=pillar Y (M.push B.proj)
 have e:H0 (S:A.C) (-a+c)=H0 (Y ⊗ (M.push B.proj:A.C)) (-a+c):=by
  rw [show S=_ from top_tensor_image .., imageSubobject_mono]
  exact H0_iso (Subobject.underlyingIso _) _
 rw [← e]
 apply subchi_le_H0_sub
 exact (Subobject.push_mono _ h).trans_eq (Subobject.push_tensor_whiskerLeft ..)
private abbrev tower (L:Subobject X) (b:ℝ):Subobject X:=
 (geSub (L:A.C) (-b)).push L.arrow
private lemma tower_le (L:Subobject X) (b):tower L b≤L:=
 (Subobject.push_mono _ le_top).trans_eq (Subobject.push_arrow_top _)
private lemma tower_H0 (L:Subobject X) (b):
  H0 (L.push (tower L b).proj:A.C) b=0:=by
 have win:subchi (tower L b) b=H0 (L:A.C) b:=by
  rw [tower,subchi_push_of_mono]
  simpa using subchi_geSub (L:A.C) (-b)
 refine le_antisymm (H0_sub_le_of_le fun R h ↦ ?_) (H0_nonneg ..)
 have le:R.pull (tower L b).proj≤L:=by
  apply (Subobject.pull_mono _ h).trans
  rw [Subobject.pull_push, ← Subobject.pull_bot,Subobject.pull_proj_bot]
  exact sup_le (tower_le ..) le_rfl
 have g:=subchi_le_H0_sub le b
 rw [subchi_pull_proj,win] at g
 linarith
private lemma fence [Bundle X] [TensorSlope A] [Bundle Y]
  (M:Subobject X) (s:Cut X)
  (I:Subobject (Y ⊗ X)) {e:ℝ} (h:GapLE I (pillar Y M) e)
  (pos : ∀ Z,0≤dgap I Z)
  (a b c:ℝ):
  let L:=M⊓sat s
  let B:=tower L b
  let K:A.C:=L.push B.proj
  let Q:A.C:=M.push (sat s).proj
  (b-a)*rel I (pillar Y B) ≤
   H0 Y (-a)*(P2.H.mass K+P2.H.mass Q)+P2.H.mass Y*H0 Q c +
   (b-c)*rel I (pillar Y (sat s))+e:=by
 intro L B K Q
 let J:=I⊓pillar Y M
 have keep:liftCut J=liftCut I:=(liftCut_inf ..).trans (inf_eq_left.mpr h.lift)
 have lo : -e≤dgap J (pillar Y B):=by
  have bm:pillar Y B≤pillar Y M:=
   Subobject.tensor_mono le_rfl ((tower_le ..).trans inf_le_left)
  have p:=pos (pillar Y B)
  rw [(stack I bm).1] at p
  change 0≤dgap I _+dgap J _ at p
  linarith only [p,h.le]
 have zero:H0 K b=0:=tower_H0 L b
 have:Bundle (sat s).quot:=(saturated_sat _).bundle
 have:Bundle Q:=by unfold Q; infer_instance
 have:Bundle (L.push B.proj:A.C):=
  SlopesLE.bundle (s := -b) (by rw [SlopesLE,neg_neg]; exact zero)
 have bn:pillar Y B≤pillar Y (sat s):=
  Subobject.tensor_mono le_rfl ((tower_le ..).trans inf_le_right)
 have e₁ (Z):rel I Z=rel J Z:=by rw [rel,rel,keep]
 rw [e₁ _,e₁ _,(stack J bn).2]
 rw [(stack J bn).1] at lo
 have j:J≤pillar Y M:=inf_le_right
 have z:J⊓pillar Y (sat s)≤pillar Y L:=
  (inf_le_inf_right _ j).trans_eq (top_tensor_inf ..).symm
 have below:=slice z B a b
 have above:=slice j (sat s) a c
 linear_combination below+above+lo+P2.H.mass Y*zero
variable [Shifts A] [H.Good A] {T} [T.Good] [Neutral X] {s:Cut X}
lemma balcony_Γ (hs:T.Core F s) (J:Concert F) {e:ℝ} (he:0<e):
  ∀ᶠ n in atTop, ∀ a {W:Cut (T.obj a ⊗ X)},W≤T.Γ a s →
   dirDist (pushCut (T.eval a (J.beat n) ▷ X) W) (cylR _ s)≤e*J.m n:=by
 obtain ⟨δ,hδ,k⟩:=hs.Γ_leak he
 filter_upwards [J.within hδ] with n hn a W hw
 specialize k a 1 (Profile.Regular.zero (F:=F)).basic Profile.Regular.zero.atLevel
  (J.regular n).basic (J.regular n).atLevel hn
 rw [kernel_zero,cylL,tensorCut_top_top,inf_top_eq,zero_add,hs.tr_one] at k
 rw [dirDist_pushCut,pull_eval_cyl (J.echo T n),mul_comm]
 exact (dirDist_mono hw le_rfl).trans k
lemma Reads.optimizer {M:Subobject X} {W:Cut (T.obj a ⊗ X)}
  (h:T.Reads F W M) (hs:T.Core F s) (hr:Rational s) (hw:W≤T.Γ a s)
  (ha:0<a) (hb:a<b):
  ∃ B:Cut X,T.Balcony F W B ∧
   size B=size (geCut ((M⊓sat s:Subobject X):A.C) (-b)):=by
 let:=tensorSlope_good A
 let L:=M⊓sat s
 let B:=tower L b
 refine ⟨liftCut B, ?_, ?_⟩
 · intro J ε hε
   let K:A.C:=L.push B.proj
   let Q:A.C:=M.push (sat s).proj
   have:Bundle (sat s).quot:=(saturated_sat _).bundle
   have:Bundle Q:=by unfold Q; infer_instance
   let u:=(b-a)*ε/2
   have hu:0<u:=half_pos (mul_pos (sub_pos.mpr hb) hε)
   obtain ⟨c,hc,hcb⟩:=(((lim_H0 Q).eventually (ge_mem_nhds hu)).and
    (eventually_le_atBot b)).exists
   change H0 Q c≤u at hc
   let D:=P2.H.mass K+P2.H.mass Q+(b-c)+1
   have m:=add_nonneg (mass_nonneg K) (mass_nonneg Q)
   have z:=sub_nonneg.mpr hcb
   have D0:0<D:=by unfold D; positivity
   have pos:=div_pos hu D0
   filter_upwards [h.leak J _ pos,J.little T ha pos,balcony_Γ hs J pos] with n leak lit k
   let Y:=T.slot a (J.beat n)
   let f:=T.eval a (J.beat n) ▷ X
   let I:=(sat W).push f
   have r (P:Subobject X):rel I (pillar Y P) =
     dirDist (pushCut f W) (cylR Y (liftCut P)):=by
    rw [rel,show I=_ from rfl,liftCut_push,h.clear.rational.liftCut_sat,
     pillar,liftCut_tensor,liftCut_top]
    rfl
   have jp (P):0≤dgap I P:=by
    rw [show I=_ from rfl,dgap_push,dgap_eq,subdeg_sat,h.clear.2]
    exact sub_nonneg.mpr (subdeg_nonpos _)
   rw [← r]
   refine le_of_mul_le_mul_left ((fence M s I leak jp a b c).trans ?_) (sub_pos.mpr hb)
   rw [J.mass_slot,r,hr.liftCut_sat]
   refine (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right lit m)
    (mul_le_mul_of_nonneg_left hc (J.pos n).le))
     (mul_le_mul_of_nonneg_left (k a hw) z)) le_rfl).trans_eq ?_
   have de:u/D*(P2.H.mass K+P2.H.mass Q+(b-c)+1)=u:=div_mul_cancel₀ _ D0.ne'
   have ue:u=(b-a)*ε/2:=rfl
   linear_combination J.m n*de+2*J.m n*ue
 · unfold B tower
   rw [liftCut_push,size_pushCut_mono,liftCut_geSub]
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
private lemma half_slope (f:X ⟶ Y) {g:ℝ} (hg:0≤g):
  g*size (pushCut f ⊤)≤H1 X 0+H0 Y (2*g):=by
 have low:g*dirDist ⊤ (geCut X (-g))≤H1 X 0:=by
  have s:=H0_support_ge X (-g) 0
  rw [neg_neg] at s
  have t:=chi_le_H0 X g
  have u:=H0_sub_H1 X 0
  rw [dirDist,top_inf_eq,size_cut_top]
  unfold chi at t u
  linarith
 have high:g*size (geCut Y (-g))≤H0 Y (2*g):=by
  have s:=H0_support_ge Y (-g) (2*g)
  rw [neg_neg] at s
  linarith only [s,H0_nonneg Y g]
 have r:size (pushCut f ⊤) ≤
   dirDist ⊤ (geCut X (-g))+size (geCut Y (-g)):=
  (size_le_dirDist_add_size _ (pushCut f (geCut X (-g)))).trans
   (add_le_add (dirDist_pushCut_le ..) (size_mono (push_geCut_le ..)))
 apply (mul_le_mul_of_nonneg_left r hg).trans
 rw [mul_add]
 exact add_le_add low high
private lemma low_shift [Neutral X] {W:Cut X} (h:Clear W) {e g:ℝ}
  {f:X ⟶ Y} {M:Subobject Y}
  (k:GapLE ((sat W).push f) M e) (hg:0≤g):
  g*size (pushCut f W)≤e+H0 (M:A.C) (2*g):=by
 let V:=sat W⊓M.pull f
 rw [gapLE_push_iff] at k
 have vw:liftCut V=W:=by
  rw [liftCut_inf,inf_of_le_left k.lift,h.rational.liftCut_sat]
 have lo:H1 (V:A.C) 0≤e:=by
  have d:=k.le
  rw [dgap_eq,subdeg_sat,h.2] at d
  change 0-deg (V:A.C)≤e at d
  have u:=H0_sub_H1 (V:A.C) 0
  rw [chi] at u
  have b:=H0_sub_le V 0
  rw [H0_neutral X,max_self,zero_mul] at b
  linarith
 have p:V.push f≤M:=Subobject.push_le_iff_le_pull.mpr inf_le_right
 refine le_trans ?_ ((half_slope (Subobject.subRestrict f p) hg).trans (add_le_add_left lo _))
 exact mul_le_mul_of_nonneg_left (by
  rw [← vw, ← pushCut_arrow_top, ← pushCut_comp, ← Subobject.subRestrict_arrow f p,pushCut_comp]
  exact size_pushCut_le ..) hg
lemma tensor_down (d:Depth A) (X Y:A.C) [Bundle X]:
  Subobject.tensor (⊤:Subobject X) (d.down Y)=d.down (X ⊗ Y):=by
 rw [top_tensor_image]
 change (d.down Y).fmap (tensorLeft X)=_
 rw [← d.kernel_π Y,Subobject.fmap_kernel]
 exact d.kernel_whiskerLeft_π X Y
lemma down_tensor (d:Depth A) (X Y:A.C) [Bundle Y]:
  (d.down X).tensor (⊤:Subobject Y)=d.down (X ⊗ Y):=by
 rw [tensor_top_image]
 change (d.down X).fmap (tensorRight Y)=_
 rw [← d.kernel_π X,Subobject.fmap_kernel]
 exact d.kernel_π_whiskerRight X Y
variable [Shifts A] [H.Good A] {T:Tape A} [T.Good] [Neutral X] {d:Depth A}
 {a:ℝ} {W:Cut (T.obj a ⊗ X)}
lemma Reads.bot_below (h:T.Reads F W (d.down X)) (ha:0<a) (hd:a<d.cost):
  W=⊥:=by
 let J:=Classical.ofNonempty (α:=Concert F)
 rw [← size_eq_zero]
 suffices size W≤a*0 from le_antisymm (this.trans_eq (mul_zero _)) (size_nonneg _)
 refine J.audience h.clear ha.le fun ε hε ↦ ?_
 let g:=(d.cost-a)/2
 have hg:0<g:=half_pos (sub_pos.mpr hd)
 have me:=mass_nonneg X
 let r:=(g*ε)/(1+P2.H.mass X)
 have hr:0<r:=by unfold r; positivity
 filter_upwards [J.little T ha hr,h.leak J r hr] with n hn en
 rw [Bleed,tensor_down] at en
 rw [zero_add]
 apply le_of_mul_le_mul_left _ hg
 refine (low_shift h.clear en hg.le).trans ?_
 rw [Depth.H0_down,show 2*g-d.cost = -a+0 by unfold g; ring]
 let:=tensorSlope_good A
 apply (add_le_add (le_refl _) (H0_tensor_le ..)).trans
 rw [H0_neutral X,max_self,zero_mul,mul_zero,add_zero]
 apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hn me)).trans
 apply le_of_eq
 have eq:r*(1+P2.H.mass X)=g*ε:=div_mul_cancel₀ _ (by positivity)
 linear_combination (J.m n)*eq
lemma Reads.ceiling (h:T.Reads F W (d.down X)) (r:Nat.Primes)
  (off : ∀ D,d.Coprm (A.shiftP r D)):
  size W≤(a-d.cost)⁺ * P2.H.mass X:=by
 have base:=size_mono (le_top (a:=W))
 rw [size_cut_top,mass_tensor,mass_obj] at base
 rcases le_or_gt a 0 with ha|ha
 · simpa only [posPart_of_nonpos ha,
    posPart_of_nonpos (sub_nonpos.mpr (ha.trans d.cost_nonneg))] using base
 rcases d.cost_nonneg.eq_or_lt with hd|hd
 · simpa only [← hd,sub_zero] using base
 rcases lt_or_ge a d.cost with had|had
 · rw [h.bot_below ha had,size_bot]
   exact mul_nonneg (posPart_nonneg _) (mass_nonneg _)
 rw [posPart_of_nonneg (sub_nonneg.mpr had)]
 have u:=(tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Iio d.cost)
  (show Tendsto id (𝓝 d.cost) _ from tendsto_id))
 apply ge_of_tendsto (((tendsto_const_nhds (x:=a)).sub u).mul_const (P2.H.mass X))
 filter_upwards [self_mem_nhdsWithin,u.eventually (lt_mem_nhds hd)] with b hb hb0
 change b<_ at hb
 change 0<b at hb0
 let f:=T.radix r b a ▷ X
 have p:=(h.pull_radix r (hb.le.trans had) off le_rfl).bot_below hb0 hb
 have k:=dirDist_pushCut f ⊤ W
 rw [dirDist_eq_size_sup_sub,p,dirDist_bot,size_cut_top,mass_tensor,mass_obj,
  posPart_of_nonneg hb0.le] at k
 have g:=size_mono (le_top (a:=pushCut f ⊤⊔W))
 rw [size_cut_top,mass_tensor,mass_obj,posPart_of_nonneg ha.le] at g
 rw [id_eq]
 linarith only [k,g]
lemma Reads.ceiling_greatest (h:T.Reads F W (d.down X)) (r:Nat.Primes)
  (off : ∀ D,d.Coprm (A.shiftP r D)) (rank:size W=(a-d.cost)⁺ * P2.H.mass X):
  IsGreatest {V | T.Reads F V (d.down X)} W:=by
 refine ⟨h,fun V k ↦ ?_⟩
 have u:=h.sup k
 rw [sup_idem] at u
 have j:=(u.ceiling r off).trans_eq rank.symm
 apply dirDist_eq_zero.mp
 refine le_antisymm ?_ (dirDist_nonneg _ _)
 rw [dirDist_eq_size_sup_sub,sup_comm]
 exact sub_nonpos.mpr j
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable [Shifts A] [H.Good A] {T:Tape A} [T.Good]
  {p q:Profile} {w:ℝ}
variable [T.Detection] {s:ℝ}
private lemma anchor_probe (P:T.Shuttle F (T.obj 1)) (v:Place F) (hs:0<s)
  {e:ℝ} (he:DNear P.web ((A.shiftAt F v s).down _) e)
  {l:Cut (T.obj w ⊗ T.obj 1)} (hl:Anchored F (A.shiftAt F v s) l)
  (d:Depth A) (g:Inc F w p q):
  d.gap (sat (l⊓T.wall w p _)) (sat (T.wall w q _)) ≤
   T.projection d w p q P.s P.f+(q-p).nu*e:=by
 let i:Filter ℝ:=𝓝[>] 0
 have t:Tendsto (fun ε => ε) i (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 have t':=((t.const_mul 6).mul_const d.cost).add
  (((t.add_const e).const_mul (q-p).nu).const_add (T.projection d w p q P.s P.f))
 rw [mul_zero,zero_mul,zero_add,zero_add] at t'
 have:i.NeBot:=by unfold i; infer_instance
 refine ge_of_tendsto t' ?_
 filter_upwards [self_mem_nhdsWithin] with ε hε
 obtain ⟨Q,hQ⟩:=T.exists_pair v hs (show 0<ε from hε)
 have r:=T.rational_wall g.lo (T.obj 1)
 refine (d.gap_triangle ..).trans (add_le_add ?_ ((Q.gap_sections_le g d).trans ?_))
 · refine (gap_cut_le d (hl.clear.rational.inf r) ((Q.clear_strand w).rational.inf r)).trans
    (mul_le_mul_of_nonneg_right ((dirDist_inf_right_le ..).trans
     ((dirDist_le_dist ..).trans (hl.probe _ hQ))) d.cost_nonneg)
 · have k:=hQ.trans he.symm
   exact (change_cell P Q k.lift.symm d g).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left k.fwd.le (Profile.nu_nonneg (sub_nonneg.mpr g.le))))
open MeasureTheory in
private lemma nu_bound (y:TimeAxis) (hp:0≤p) (h:p.Within F y 1):
  p.nu≤p.mu*(y.R*Real.exp 1):=by
 rw [Profile.nu,Profile.mu, ← integral_mul_const]
 refine integral_mono p.integrable_R (p.integrable.mul_const _) fun z => ?_
 by_cases hz:p z=0
 · simp [hz]
 rw [mul_comm z.R]
 apply mul_le_mul_of_nonneg_left _ (hp z)
 have ht:=(abs_le.mp (h.radius z hz)).2
 calc
  z.R≤Real.exp (y.t+1):=Real.exp_le_exp.mpr (by linarith)
  _=_:=Real.exp_add ..
variable (T)
lemma stage (v:Place F) (hs:0<s) {ε:ℝ} (hε:0<ε):
  ∃ δ>0, ∀ (y:TimeAxis) {w:ℝ} {p q:Profile},Inc F w p q →
   (q-p).Within F y δ → ∀ {l:Cut (T.obj w ⊗ T.obj 1)},Anchored F (A.shiftAt F v s) l →
   (wind A F v s y).gap (sat (l⊓T.wall w p _)) (sat (T.wall w q _)) ≤
    ε*y.R*(q-p).mu:=by
 have c:=mul_pos (F.mass_pos v) hs
 let e:=ε/(F.mass v*s+1+Real.exp 1)
 have den:0<F.mass v*s+1+Real.exp 1:=by positivity
 have he:0<e:=div_pos hε den
 obtain ⟨P,i⟩:=T.exists_pair v hs he
 obtain ⟨δ,d,t⟩:=P.core.induced_thin he
 refine ⟨min δ 1,lt_min d one_pos,fun y w p q g hy l hl => ?_⟩
 let D:=wind A F v s y
 have ll:=anchor_probe P v hs i hl D g
 have pz:=sub_nonneg.mpr g.le
 have a:=P.core.projection_le P.rat g ((P.core.rational_tr y).mpr P.rat) P.f D
 have b:D.gap (P.thread y) ⊥≤y.R*e:=by
  rw [← D.gapLE_sup_down,bot_sup_eq]
  refine ⟨by rw [D.liftCut_down]; exact le_top, ?_⟩
  have hp:=i.lift.trans (Depth.liftCut_down ..)
  rw [dgap_wind P hp v hs y]
  exact mul_le_mul_of_nonneg_left i.fwd.le y.R_pos.le
 have t₀:=t g y (hy.mono (min_le_left ..))
 rw [← Profile.mu_sub] at a t₀
 refine ll.trans ((add_le_add (a.trans (add_le_add
  (mul_le_mul_of_nonneg_right t₀ D.cost_nonneg)
  (mul_le_mul_of_nonneg_left b (Profile.mu_nonneg pz))))
  (mul_le_mul_of_nonneg_right (nu_bound y pz (hy.mono (min_le_right ..))) he.le)).trans_eq ?_)
 have eq:ε=e*(F.mass v*s+1+Real.exp 1):=
  (div_mul_cancel₀ _ den.ne').symm
 rw [cost_wind hs.le,eq]
 ring
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
abbrev ChoirLine (T:Tape A) (X:A.C):=(w:ℝ) → Cut (T.obj w ⊗ X)
abbrev noiseRadix (T:Tape A) (X:A.C) (p:Nat.Primes) (a b:ℝ):=T.radix p a b ▷ X
variable {T:Tape A} {a b c:ℝ} {W:T.ChoirLine X}
def Slides (W:T.ChoirLine X) (p:Nat.Primes):Prop:=
 ∀ ⦃a b⦄,a≤b → pullCut (T.noiseRadix X p a b) (W b)=W a
variable {p q:Nat.Primes}
lemma Slides.push (h:Slides W p) (e:a≤b):
  pushCut (T.noiseRadix X p a b) (W a)≤W b:=
 pushCut_le_iff.mpr (h e).ge
section
variable (T X) [T.Base] [Neutral X]
lemma size_push_noise (p) (e:a≤b) (V):
  size (pushCut (T.noiseRadix X p a b) V)=size V:=by
 have:=T.mono_radix p e
 unfold noiseRadix
 exact size_pushCut_mono _ _
omit [Neutral X] in
lemma noise_comp (p) (h:a≤b) (k:b≤c):
  T.noiseRadix X p a b ≫ T.noiseRadix X p b c=T.noiseRadix X p a c:=by
 unfold noiseRadix
 rw [← comp_whiskerRight,T.radix_comp p h k]
omit [Neutral X] in
lemma noise_comm (p q) {d:ℝ} (h:a≤b) (k:b≤c) (e:b-a=c-d):
  T.noiseRadix X p a b ≫ T.noiseRadix X q b c =
   T.noiseRadix X q a d ≫ T.noiseRadix X p d c:=by
 unfold noiseRadix
 simpa only [← comp_whiskerRight] using
  congrArg (fun f => f ▷ X) (T.radix_comm p q h k e)
omit [Neutral X] in
private lemma split (pq:p≠q) (ha:a≤c) (hb:b≤c) (hc:c=a+b):
  pushCut (T.noiseRadix X p a c) ⊤⊔pushCut (T.noiseRadix X q b c) ⊤=⊤:=by
 rw [← tensorCut_top_top (T.obj a), ← tensorCut_top_top (T.obj b),
  pushCut_whiskerRight,pushCut_whiskerRight, ← sup_tensorCut,
  T.push_radix_top _ ha,T.push_radix_top _ hb]
 have m:=Pole.radix_drop p ha
 have n:=Pole.radix_drop q hb
 rw [T.sup_cut_disjoint m.nonneg n.nonneg
  (Pole.disjoint_smul_atBase (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
   (fun e => pq (Place.finite.inj e))) (by rw [m.width_eq,n.width_eq]; linarith)]
 exact tensorCut_top_top ..
private lemma square (pq:p≠q) {d} (ha:0≤a) (hab:a≤b) (hbc:b≤c)
  (e:b-a=c-d):
  pullCut (T.noiseRadix X q b c) (pushCut (T.noiseRadix X p d c) ⊤) =
   pushCut (T.noiseRadix X p a b) ⊤:=by
 have hdc:d≤c:=by linarith
 have s:pushCut (T.noiseRadix X q b c) ⊤⊔pushCut (T.noiseRadix X p d c) ⊤=⊤:=by
  apply top_unique
  rw [← T.split X (a:=b-a) pq.symm (by linarith) hdc (by linarith),
   ← T.noise_comp X q (by linarith:b-a≤b) hbc,pushCut_comp]
  exact sup_le_sup (pushCut_mono _ le_top) le_rfl
 symm
 apply eq_of_le_of_size_eq
 · rw [← pushCut_le_iff, ← pushCut_comp,T.noise_comm X _ _ hab hbc e,pushCut_comp]
   exact pushCut_mono _ le_top
 · have k:=size_cut_exchange (T.noiseRadix X q b c) ⊤ (pushCut (T.noiseRadix X p d c) ⊤)
   rw [s,top_inf_eq,T.size_push_noise X p hdc] at k
   rw [T.size_push_noise X p hab]
   simp only [size_cut_top,mass_tensor,mass_obj,posPart_of_nonneg ha,
    posPart_of_nonneg (ha.trans hab),posPart_of_nonneg ((ha.trans hab).trans hbc),
    posPart_of_nonneg (show 0≤d by linarith)] at k ⊢
   linear_combination -k-P2.H.mass X*e
end
variable [Shifts A] [H.Good A] [T.Good]
variable {U V:Cut (T.obj a ⊗ X)} {B:Cut X}
omit [Shifts A] [H.Good A] [T.Good] in
private lemma Balcony.sup (h:T.Balcony F U B) (k:T.Balcony F V B):
  T.Balcony F (U⊔V) B:=by
 intro J ε hε
 filter_upwards [h J _ (half_pos hε),k J _ (half_pos hε)] with n hn kn
 rw [pushCut_sup, ← sup_idem (cylR ..)]
 apply (dirDist_sup_le ..).trans
 exact (add_le_add hn kn).trans_eq (by ring)
private lemma Balcony.push (h:T.Balcony F U B) (p:Nat.Primes) (ab:a≤b):
  T.Balcony F (pushCut (T.noiseRadix X p a b) U) B:=by
 intro J ε hε
 filter_upwards [h J ε hε] with n hn
 rw [← pushCut_comp,noiseRadix, ← comp_whiskerRight,
  ← (J.echo T n).eval_slotRadix p ab,comp_whiskerRight,pushCut_comp,dirDist_pushCut]
 apply le_trans _ hn
 apply dirDist_mono le_rfl
 rw [← pushCut_le_iff,cylR,pushCut_whiskerRight]
 exact tensorCut_mono le_top le_rfl
variable [Neutral X]
private lemma Balcony.seat (h:T.Balcony F U B) (c:Clear U) (ha:0≤a):
  size U≤a*size B:=by
 let J:Concert F:=Classical.ofNonempty
 refine J.audience c ha fun ε hε ↦ ?_
 filter_upwards [h J ε hε] with n hn
 apply (size_le_dirDist_add_size _ (cylR _ B)).trans
 apply (add_le_add hn le_rfl).trans_eq
 rw [cylR,size_tensorCut,size_cut_top,J.mass_slot]; ring
private lemma Balcony.spread (hp:Slides W p) (hq:Slides W q) (pq:p≠q)
  (ha:0≤a) (ab:a≤b) (h:T.Balcony F (W b) B) (k:Clear (W b))
  (n:ℕ) (c:ℝ) (hc:c=b+n*(b-a)):
  ∃ E:Cut (T.obj c ⊗ X),Clear E∧T.Balcony F E B ∧
   pushCut (T.noiseRadix X q b c) (W b)≤E ∧
   size E=size (W b)+n*(size (W b)-size (W a)):=by
 induction n generalizing c with
 | zero =>
   have:c=b:=by simpa using hc
   clear hc; subst c
   exact ⟨_,k,h,by simp [noiseRadix],by simp⟩
 | succ n ih =>
   let d:=b+n*(b-a)
   obtain ⟨E,ke,ge,le,se⟩:=ih d rfl
   have bd:b≤d:=le_add_of_nonneg_right (by positivity)
   have s:b-a=c-d:=by rw [hc]; unfold d; push_cast; ring
   have dc:d≤c:=by linarith
   have bc:=bd.trans dc
   let R:=pushCut (T.noiseRadix X p d c) E
   let f:=T.noiseRadix X q b c
   refine ⟨pushCut f (W b)⊔R,(k.push f).sup (ke.push _),
    (h.push q bc).sup (ge.push p dc),le_sup_left, ?_⟩
   have overlap:W b⊓pullCut f R=pushCut (T.noiseRadix X p a b) (W a):=by
    apply le_antisymm
    · rw [← hp ab,pushCut_pullCut, ← T.square X pq ha ab bc s,inf_comm _ (W b)]
      exact inf_le_inf le_rfl (pullCut_mono _ (pushCut_mono _ le_top))
    · refine le_inf (hp.push ab) (pushCut_le_iff.mp ?_)
      unfold f R
      rw [← pushCut_comp,T.noise_comm X p q ab bc s,pushCut_comp,
       ← T.noise_comp X q ab bd,pushCut_comp]
      exact pushCut_mono _ ((pushCut_mono _ (hq.push ab)).trans le)
   have ex:=size_cut_exchange f (W b) R
   have er:size R=_:=(T.size_push_noise X p dc E).trans se
   rw [overlap,T.size_push_noise X p ab,er] at ex
   rw [Nat.cast_succ]
   linarith only [ex]
lemma Balcony.increment (hp:Slides W p) (hq:Slides W q) (pq:p≠q)
  (ha:0≤a) (ab:a≤b) (h:T.Balcony F (W b) B) (k:Clear (W b)):
  size (W b)-size (W a)≤(b-a)*size B:=by
 by_contra! ne
 obtain ⟨n,hn⟩:=exists_nat_gt ((b*size B-size (W b)) /
  (size (W b)-size (W a)-(b-a)*size B))
 obtain ⟨E,c,g,_,e⟩:=h.spread hp hq pq ha ab k n _ rfl
 have hb:=ha.trans ab
 have u:=g.seat c (by positivity)
 rw [div_lt_iff₀ (sub_pos.mpr ne)] at hn
 linarith only [u,e,hn]
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable (T:Tape A) {a:ℝ}
def noise (d:Depth A) (U:Cut (T.obj a)) (p:Profile):ℝ:=
 dgap ((sat U).push (T.eval a p)) (d.down _)
structure Silent (F:Level) (d:Depth A) (U:Cut (T.obj a)):Prop where
 clear:Clear U
 test (J:Concert F) : ∀ ε>0, ∀ᶠ n in atTop,T.noise d U (J.beat n)≤ε*J.m n
variable {T} {d:Depth A} {U:Cut (T.obj a)}
lemma bleed_cyl_iff [T.Base] (c:Clear U) {p:Profile} {e:ℝ} (X:A.C) [Neutral X]:
  T.Bleed (cylL U X) (d.down X) p e ↔ T.noise d U p*P2.H.mass X≤e:=by
 rw [Bleed,cylL,c.rational.sat_tensor_top,Subobject.push_tensor_whiskerRight,
  tensor_down,gapLE_iff (by simp), ← down_tensor,dgap_tensor_top (by simp)]
 rfl
lemma Silent.cyl [T.Base] (h:T.Silent F d U) (X:A.C) [Neutral X]:
  T.Reads F (cylL U X) (d.down X):=by
 refine ⟨h.clear.tensor (clear_top _),fun J ε hε ↦ ?_⟩
 have m:=mass_nonneg X
 filter_upwards [h.test J (ε/(P2.H.mass X+1)) (by positivity)] with n hn
 rw [bleed_cyl_iff h.clear]
 apply (mul_le_mul_of_nonneg_right hn m).trans
 rw [mul_right_comm]
 gcongr
 · exact (J.pos n).le
 · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
   linarith
variable [Shifts A] [H.Good A] [T.Good]
private lemma amp_gap [Neutral X] (J:Concert F) {n:ℕ} (h:J.m n<a)
  (V:Cut (T.obj a ⊗ X)) (d:Depth A) (e:ℝ):
  T.Bleed V (d.down X) (J.beat n) e ↔
   d.gap (sat V) (sat (T.wall a (J.beat n) X))≤e:=by
 have:Epi (T.eval a (J.beat n)):=by
  have:=J.iso T h
  unfold eval; infer_instance
 rw [Bleed,tensor_down,gapLE_push_iff, ← d.push_down_of_epi (T.eval a (J.beat n) ▷ X),
  Subobject.pull_push, ← Subobject.pull_bot]
 have:=(rational_bot _).sat_pull (T.eval a (J.beat n) ▷ X)
 rw [pull_eval_bot (J.echo T _),sat_bot] at this
 rw [← this,Depth.gapLE_sup_down,wall]
variable {v:Place F} {s:ℝ}
lemma stage_uniform [T.Detection] (hs:0<s) (J:Concert F) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in atTop, ∀ a:ℝ,J.m n<a → ∀ U:Cut (T.obj a ⊗ T.obj 1),
   Anchored F (A.shiftAt F v s) U →
   T.Bleed U ((A.shiftAt F v s).down _) (J.beat n) (ε*J.m n):=by
 obtain ⟨δ,hδ,k⟩:=T.stage v hs hε
 filter_upwards [J.within hδ] with n hn a ha U h
 rw [amp_gap J ha]
 have i:Inc F a 0 (J.beat n):=⟨.zero,⟨J.regular n,ha⟩,(J.regular n).nonneg⟩
 specialize k 1 i (by rwa [sub_zero]) h
 rw [wind_one,wall_zero,inf_top_eq,TimeType.one_R,mul_one,sub_zero] at k
 exact k
lemma Anchored.reads [T.Detection] {l:Cut (T.obj a ⊗ T.obj 1)}
  (h:Anchored F (A.shiftAt F v s) l) (hs:0<s) (ha:0<a):
  T.Reads F l ((A.shiftAt F v s).down _):=by
 refine ⟨h.clear,fun J ε hε ↦ ?_⟩
 filter_upwards [stage_uniform (T:=T) (v:=v) hs J hε,J.tendsto.eventually (gt_mem_nhds ha)]
  with n hn kn
 exact hn a kn l h
lemma off_place_eventually (v:Place F):
  ∀ᶠ r:Nat.Primes in cofinite,v.below ℚ ≠ .finite r:=by
 rw [eventually_cofinite]
 simp only [not_not,ne_eq]
 exact Set.Subsingleton.finite (fun _ hx _ hy ↦ Place.finite.inj
  ((show v.below ℚ=_ from hx).symm.trans hy))
lemma off_place (A:Arith) [Shifts A] {r:Nat.Primes}
  (h:v.below ℚ ≠ .finite r) (s t:ℝ):
  (A.shiftAt F v s).Coprm (A.shiftP r t):=
 (A.shiftBase_coprm h s t).of_le_left (A.shiftAt_le_shiftBase F v s)
lemma Anchored.greatest [T.Detection] {l:Cut (T.obj a ⊗ T.obj 1)}
  (h:Anchored F (A.shiftAt F v s) l) (hs:0<s) (ha:0<a):
  IsGreatest {U | T.Reads F U ((A.shiftAt F v s).down _)} l:=by
 obtain ⟨r,hr⟩:=(off_place_eventually v).exists
 apply (h.reads hs ha).ceiling_greatest r (off_place A hr s)
 simpa [mass_obj,wall_zero] using h.rank (show Safe F a 0 from ⟨.zero,by simpa⟩)
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable (T:Tape A)
def mute (v:Place F) (s a:ℝ):=T.cut a (s•(Cell.place F v).pole)
variable {s a b:ℝ}
private lemma cell (v : Place F) (hs : 0 ≤ s) :
  0 ≤ s • (Cell.place F v).pole :=
 smul_nonneg hs (Cell.pole_nonneg _)
section
variable [T.Base]
lemma clear_mute (v : Place F) (hs : 0 ≤ s) (a) : Clear (T.mute v s a) :=
 T.clear_cut_pin a (cell v hs) ((Cell.isPin_place F v).smul _)
lemma size_mute [Shifts A] (v : Place F) (hs : 0 ≤ s) (a) :
  size (T.mute v s a)=(a-(A.shiftAt F v s).cost)⁺ := by
 rw [mute,T.size_cut a (cell v hs), ← A.depth_place F v hs,
  A.depth_cost (cell v hs) ((Cell.isPin_place F v).smul _)]
end
variable [Shifts A] [H.Good A] [T.Good] [T.Detection]
omit [H.Good A] in
private lemma det (v:Place F) (hs:0<s) (ha:0<a) {δ:ℝ}
  (hd:0<δ∨δ=0 ∧ ∃ z,v=Place.finite z):
  T.Silent F (A.shiftAt F v s)
   (T.cut a (s•(Cell.place F v).pole+δ•Pole.H)):=by
 have hδ:=hd.elim le_of_lt (fun h ↦ h.1.ge)
 refine ⟨T.clear_cut_pin _ (add_nonneg (cell _ hs.le) (smul_nonneg hδ Pole.H_nonneg))
  (((Cell.isPin_place F v).smul _).add (Pole.isPin_H.smul _)),fun J ε hε ↦ ?_⟩
 simpa [noise,Concert.m,Concert.beat] using T.sense_le v 1 hs ha hd J.thin hε
variable {T} {v:Place F} {l:Cut (T.obj a ⊗ T.obj 1)}
private lemma identified (hs:0<s) (ha:0<a)
  (h:Anchored F (A.shiftAt F v s) l):
  cylL (T.mute v s a) (T.obj 1)=l:=by
 apply eq_of_le_of_size_eq
 · cases v with
   | finite z =>
     have k:=T.det (.finite z) hs ha (.inr ⟨rfl,z,rfl⟩)
     rw [zero_smul,add_zero] at k
     exact (h.greatest hs ha).2 (k.cyl (T.obj 1))
   | infinite z =>
     rw [← dirDist_eq_zero]
     refine le_antisymm (le_of_forall_pos_le_add fun δ hd ↦ ?_) (dirDist_nonneg ..)
     rw [zero_add]
     have k:=(h.greatest hs ha).2
      ((T.det (.infinite z) hs ha (.inl hd)).cyl (T.obj 1))
     apply (dirDist_mono le_rfl k).trans
     have u:=cell (F:=F) (.infinite z) hs.le
     have n:=smul_nonneg hd.le Pole.H_nonneg
     rw [mute,cylL,cylL,dirDist,
      inf_of_le_right (tensorCut_mono
       (T.cut_antitone a u (le_add_of_nonneg_right n)) le_rfl),
      size_tensorCut,size_tensorCut,size_cut_top,mass_obj,posPart_of_nonneg zero_le_one,
      mul_one,mul_one,
      T.size_cut _ u,T.size_cut _ (add_nonneg u n),Pole.width_add,
      Pole.width_smul _ Pole.H,Pole.width_H,mul_one]
     rw [sub_le_iff_le_add]
     change max _ 0≤δ+max _ 0
     rw [add_max]
     exact max_le_max (by linarith) (by linarith)
 · rw [cylL,size_tensorCut,size_cut_top,mass_obj,posPart_of_nonneg zero_le_one,mul_one,
    size_mute T v hs.le]
   symm
   simpa [wall_zero] using h.rank (show Safe F a 0 from ⟨.zero,by simpa⟩)
variable (T)
lemma amplified_anchor (v:Place F) (hs:0<s) (ha:0<a):
  Anchored F (A.shiftAt F v s) (cylL (T.mute v s a) (T.obj 1)):=by
 obtain ⟨l,h⟩:=T.exists_anchor v hs a
 rwa [identified hs ha h]
lemma noise_uniform (v : Place F) (hs : 0 ≤ s) (J : Concert F) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ n in atTop, ∀ a,J.m n<a →
   T.noise (A.shiftAt F v s) (T.mute v s a) (J.beat n)≤ε*J.m n:=by
 rcases hs.eq_or_lt with e|g
 · exact Eventually.of_forall fun n a _ ↦ by
    rw [Shift.of_nonpos _ e.ge,noise,Depth.zero_down,dgap_zero le_top]
    exact (mul_pos hε (J.pos n)).le
 filter_upwards [stage_uniform (T:=T) (v:=v) g J hε] with n hn a ha
 specialize hn a ha _ (T.amplified_anchor v g ((J.pos n).trans ha))
 rw [bleed_cyl_iff (T.clear_mute _ hs _)] at hn
 simpa using hn
lemma silent_mute (v : Place F) (hs : 0 ≤ s) (a) :
  T.Silent F (A.shiftAt F v s) (T.mute v s a):=by
 refine ⟨T.clear_mute _ hs _,fun J ε hε ↦ ?_⟩
 rcases le_or_gt a 0 with ha|ha
 · have:T.mute v s a=⊥:=
    size_eq_zero.mp ((T.size_mute _ hs _).trans (posPart_of_nonpos
     (sub_nonpos.mpr (ha.trans (Depth.cost_nonneg _)))))
   rw [this]
   exact Eventually.of_forall fun n ↦ by
    rw [noise,sat_bot,Subobject.push_bot,dgap_zero bot_le]
    exact (mul_pos hε (J.pos n)).le
 filter_upwards [T.noise_uniform v hs J hε,J.tendsto.eventually (gt_mem_nhds ha)] with n h k
 exact h a k
theorem pin_greatest (v : Place F) (hs : 0 ≤ s) (a) :
  IsGreatest {U | T.Silent F (A.shiftAt F v s) U} (T.mute v s a):=by
 have h:=T.silent_mute v hs a
 refine ⟨h,fun U (k:T.Silent F _ _) ↦ ?_⟩
 obtain ⟨r,hr⟩:=(off_place_eventually v).exists
 have max:=(h.cyl (T.obj 1)).ceiling_greatest r (off_place A hr s) (by
  rw [cylL,size_tensorCut,size_cut_top,T.size_mute _ hs])
 have p:=max.2 (k.cyl (T.obj 1))
 rw [cylL,cylL, ← dirDist_eq_zero,dirDist_tensorCut_right,size_cut_top] at p
 simpa using p
omit [H.Good A] [T.Detection] in
private lemma silent_of_reads {d:Depth A} {U:Cut (T.obj a)} (c:Clear U)
  (h:T.Reads F (cylL U (T.obj 1)) (d.down _)):T.Silent F d U:=by
 refine ⟨c,fun J ε hε ↦ ?_⟩
 filter_upwards [h.leak J ε hε] with n k
 rw [bleed_cyl_iff c] at k
 simpa using k
theorem pull_mute (hab : a ≤ b) (hs : 0 ≤ s)
  {r:Nat.Primes} (hr:v.below ℚ ≠ .finite r):
  pullCut (T.radix r a b) (T.mute v s b)=T.mute v s a:=by
 apply le_antisymm
 · have k:=T.silent_mute v hs b
   apply (T.pin_greatest v hs a).2
   apply T.silent_of_reads (k.clear.pull _)
   rw [cylL, ← pullCut_whiskerRight]
   exact (k.cyl _).pull_radix _ hab (off_place A hr s) le_rfl
 · rw [← pushCut_le_iff]
   have k:=T.silent_mute v hs a
   apply (T.pin_greatest v hs b).2
   apply T.silent_of_reads (k.clear.push _)
   rw [cylL, ← pushCut_whiskerRight]
   exact (k.cyl _).push_radix _ hab
lemma mute_antitone (v : Place F) (a) {t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
  T.mute v t a≤T.mute v s a:=by
 have k:=T.silent_mute v (hs.trans h) a
 apply (T.pin_greatest v hs a).2
 exact T.silent_of_reads k.clear ((k.cyl _).mono (k.cyl _).clear le_rfl
  (Depth.down_mono ((A.shiftAt F v).monotone h) _))
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
private lemma riemann (X:A.C) (w:ℝ → ℝ)
  (step : ∀ a b,0≤a → a<b → w b-w a≤(b-a)*size (geCut X (-b))):
  MonotoneOn (fun t ↦ H0 X t-w t) (Set.Ici 0):=by
 intro a ha b _ hab
 rcases hab.eq_or_lt with h|h
 · exact h ▸ le_rfl
 let r x:=size (geCut X (-x))
 let D x:=H0 X x-w x
 suffices g : ∀ u>0, ∀ n:ℕ,D a+u*r a≤D (a+n*u)+u*r (a+n*u) by
  by_contra! e
  have z:0<D a-D b:=sub_pos.mpr e
  obtain ⟨n,hn⟩:=exists_nat_gt (max ((b-a)*(r b-r a)/(D a-D b)) 0)
  rw [max_lt_iff,div_lt_iff₀ z] at hn
  have:=g _ (div_pos (sub_pos.mpr h) hn.2) n
  rw [mul_div_cancel₀ _ hn.2.ne',add_sub_cancel] at this
  have hn':=hn.2
  field_simp at this
  linarith only [hn.1,this]
 intro u hu n
 induction n with
 | zero => simp
 | succ n ih =>
   apply ih.trans
   rw [Nat.cast_succ,add_mul,one_mul, ← add_assoc]
   let x:=a+n*u
   have hx:0≤x:=add_nonneg ha (by positivity)
   change D x+u*r x≤D (x+u)+u*r (x+u)
   have s:=step x (x+u) hx (lt_add_of_pos_right _ hu)
   have t:=H0_support_ge X (-x) (x+u)
   rw [neg_neg] at t
   unfold D r; linarith only [s,t]
variable (T:Tape A)
structure Judged (F:Level) (W:T.ChoirLine X) (M:Subobject X):Prop where
 slides : ∀ᶠ p in cofinite,Slides W p
 reads (a:ℝ):T.Reads F (W a) M
def deficit (W:T.ChoirLine X) (M:Subobject X) (s:Cut X) (a:ℝ):ℝ:=
 H0 ((M⊓sat s:Subobject X):A.C) a-size (T.Γ a s⊓W a)
variable [Shifts A] [H.Good A] {T} [T.Good] [Neutral X] {W:T.ChoirLine X}
  {s:Cut X} {M:Subobject X}
lemma Judged.monotoneOn_deficit (h:T.Judged F W M) (hs:T.Core F s) (hr:Rational s):
  MonotoneOn (T.deficit W M s) (Set.Ici 0):=by
 let V:T.ChoirLine X:=fun a ↦ T.Γ a s⊓W a
 let L:A.C:=(M⊓sat s:Subobject X)
 apply riemann L (fun a ↦ size (V a))
 have slides : ∀ᶠ p in cofinite,Slides V p:=by
  filter_upwards [h.slides] with p hp
  intro a b e
  unfold V
  rw [pullCut_inf,hp e,hs.pull_radix_Γ p e]
 obtain ⟨p,hp⟩:=slides.exists
 obtain ⟨q,hq,hqp⟩:=(slides.and (show ∀ᶠ q in cofinite,q≠p by
  simp [eventually_cofinite])).exists
 intro a b ha hab
 apply ge_of_tendsto (((continuous_size.tendsto _).comp
  ((tendsto_geCut_left L _).comp (tendsto_neg_nhdsGT (a:=b)))).const_mul (b-a))
 filter_upwards [self_mem_nhdsWithin] with c hc
 have clear:Clear (V b):=(hs.clear_Γ b).inf (h.reads b).clear
 obtain ⟨B,k,e⟩:=
  ((h.reads b).mono clear inf_le_right le_rfl).optimizer hs hr inf_le_left
   (ha.trans_lt hab) (show b<c from hc)
 exact (k.increment hp hq (Ne.symm hqp) ha hab.le clear).trans_eq (by rw [e]; rfl)
omit [H.Good A] in
lemma deficit_zero (W:T.ChoirLine X) (M:Subobject X) (s:Cut X) {a}
  (ha:a≤0):
  T.deficit W M s a=0:=by
 have r:=size_mono (le_top (a:=T.Γ a s⊓W a))
 rw [size_cut_top,mass_tensor,mass_obj,posPart_of_nonpos ha,zero_mul] at r
 have k:=H0_sub_le (M⊓sat s) a
 rw [H0_neutral X,max_eq_right ha,zero_mul] at k
 rw [deficit,le_antisymm r (size_nonneg _),le_antisymm k (H0_nonneg ..),sub_self]
lemma Judged.nonneg (h:T.Judged F W M) (hs:T.Core F s) (hr:Rational s) (a):
  0≤T.deficit W M s a:=by
 rcases le_total a 0 with ha|ha
 · exact (deficit_zero _ _ _ ha).ge
 · exact (deficit_zero _ _ _ (le_refl 0)).ge.trans
    (h.monotoneOn_deficit hs hr Set.self_mem_Ici ha ha)
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
structure Booth (A:Arith) (F:Level) where
 v:Place F
 s:ℝ
 hs : 0 ≤ s
variable [Shifts A] {T:Tape A}
namespace Booth
variable (i:Booth A F)
def Allowed (p:Nat.Primes):=i.v.below ℚ ≠ .finite p
abbrev d:=A.shiftAt F i.v i.s
def base (T:Tape A) (X:A.C):T.ChoirLine X:=
 fun a => cylL (T.mute i.v i.s a) X
structure Cast (U:T.ChoirLine X) (M:Subobject X):Prop where
 lower {a} (ha:i.d.cost≤a):i.base T X a≤U a
 move {p:Nat.Primes} (hp:i.Allowed p) {a b} (ha:i.d.cost≤a) (h:a≤b):
  pullCut (T.noiseRadix X p a b) (U b)=U a
 local_le:i.d.down X≤M
 passes {a} (ha:i.d.cost≤a):T.Reads F (U a) M
structure ExactCast (U:T.ChoirLine X) (M:Subobject X):Prop extends i.Cast U M where
 tight {a} (ha:i.d.cost≤a):dirDist ⊤ (U a)=dgap ⊤ M
omit [Shifts A] in
lemma allowed : ∀ᶠ p in cofinite,i.Allowed p:=off_place_eventually i.v
variable {p:Nat.Primes} {a b:ℝ}
  {U V:T.ChoirLine X} {M N:Subobject X}
lemma off (hp:i.Allowed p) (r:ℝ):i.d.Coprm (A.shiftP p r):=
 off_place A hp i.s r
omit [Shifts A] in
lemma codim_pair (R S:Cut X):
  dirDist ⊤ (R⊓S)+dirDist ⊤ (R⊔S)=dirDist ⊤ R+dirDist ⊤ S:=by
 rw [dirDist_inf,top_inf_eq,add_assoc]
 congr 1
 rw [← dirDist_add_dirDist le_top (le_sup_right (a:=R) (b:=S)),dirDist_sup,dirDist_self,
  sup_idem,zero_add,add_comm]
variable [H.Good A] [T.Good] [T.Detection]
omit [H.Good A] [T.Detection] in
lemma codim_base (ha:i.d.cost≤a):
  dirDist ⊤ (i.base T X a)=i.d.cost*P2.H.mass X:=by
 rw [base,cylL, ← tensorCut_top_top,dirDist_tensorCut_right,size_cut_top,
  dirDist_top_left,size_cut_top,T.mass_obj,T.size_mute _ i.hs,
  posPart_of_nonneg (i.d.cost_nonneg.trans ha),posPart_of_nonneg (sub_nonneg.mpr ha)]
 unfold d
 ring
lemma slides (hp:i.Allowed p):Slides (i.base T X) p:=by
 intro a b h
 simp only [base,cylL,noiseRadix,pullCut_whiskerRight,T.pull_mute h i.hs hp]
lemma codim_move (ha:i.d.cost≤a) (h:a≤b) (hp:i.Allowed p)
  {R} (hR:i.base T X b≤R):
  dirDist ⊤ (pullCut (T.noiseRadix X p a b) R)=dirDist ⊤ R:=by
 let f:=T.noiseRadix X p a b
 have m:=dirDist_pullCut_le f ⊤ R
 rw [pullCut_top] at m
 have n:=dirDist_pullCut_le f R (i.base T X b)
 have z:=dirDist_add_dirDist le_top (pullCut_mono f hR)
 rw [i.slides hp h] at z n
 rw [i.codim_base ha, ← i.codim_base (T:=T) (ha.trans h), ← dirDist_add_dirDist le_top hR] at z
 exact le_antisymm m (by linarith only [n,z])
lemma dir_move (ha:i.d.cost≤a) (h:a≤b) (hp:i.Allowed p)
  {R S} (hR:i.base T X b≤R) (hS:i.base T X b≤S):
  dirDist (pullCut (T.noiseRadix X p a b) R) (pullCut (T.noiseRadix X p a b) S) =
   dirDist R S:=by
 have z:=i.codim_move ha h hp (le_inf hR hS)
 rw [pullCut_inf,dirDist_inf,top_inf_eq,dirDist_inf,top_inf_eq,i.codim_move ha h hp hR] at z
 exact add_left_cancel z
lemma sup_move (ha:i.d.cost≤a) (h:a≤b) (hp:i.Allowed p)
  {R S} (hR:i.base T X b≤R) (hS:i.base T X b≤S):
  pullCut (T.noiseRadix X p a b) (R⊔S) =
   pullCut (T.noiseRadix X p a b) R⊔pullCut (T.noiseRadix X p a b) S:=by
 let f:=T.noiseRadix X p a b
 have z:=codim_pair (pullCut f R) (pullCut f S)
 rw [← pullCut_inf,i.codim_move ha h hp (le_inf hR hS),i.codim_move ha h hp hR,
  i.codim_move ha h hp hS, ← codim_pair R S] at z
 symm
 refine eq_of_le_of_size_eq (sup_le (pullCut_mono _ le_sup_left)
  (pullCut_mono _ le_sup_right)) ?_
 have e:=(add_left_cancel z).trans (i.codim_move ha h hp (hR.trans le_sup_left)).symm
 simpa only [dirDist_top_left,sub_right_inj] using e
variable {i}
lemma Cast.codim (c:i.Cast U M) (ha:i.d.cost≤a):
  dirDist ⊤ (U a)=dirDist ⊤ (U i.d.cost):=by
 obtain ⟨p,hp⟩:=i.allowed.exists
 rw [← c.move hp le_rfl ha,i.codim_move le_rfl ha hp (c.lower ha)]
lemma Cast.dir (c:i.Cast U M) (k:i.Cast V N) (ha:i.d.cost≤a):
  dirDist (U a) (V a)=dirDist (U i.d.cost) (V i.d.cost):=by
 obtain ⟨p,hp⟩:=i.allowed.exists
 rw [← c.move hp le_rfl ha, ← k.move hp le_rfl ha,
  i.dir_move le_rfl ha hp (c.lower ha) (k.lower ha)]
variable [Neutral X]
omit [H.Good A] [T.Detection] in
lemma Cast.inf (c:i.Cast U M) (k:i.Cast V N):
  i.Cast (fun a => U a⊓V a) (M⊓N) where
 lower ha:=le_inf (c.lower ha) (k.lower ha)
 move hp _ _ ha h:=by rw [pullCut_inf,c.move hp ha h,k.move hp ha h]
 local_le:=le_inf c.local_le k.local_le
 passes ha:=(c.passes ha).inf (k.passes ha)
lemma Cast.sup (c:i.Cast U M) (k:i.Cast V N):
  i.Cast (fun a => U a⊔V a) (M⊔N) where
 lower ha:=(c.lower ha).trans le_sup_left
 move hp _ _ ha h:=by
  rw [i.sup_move ha h hp (c.lower (ha.trans h)) (k.lower (ha.trans h)),
   c.move hp ha h,k.move hp ha h]
 local_le:=c.local_le.trans le_sup_left
 passes ha:=(c.passes ha).sup (k.passes ha)
omit [H.Good A] [T.Detection] [Neutral X] in
private lemma Cast.compare (c:i.Cast U M) {e:ℝ} {q} (hp:i.Allowed p) (hq:i.Allowed q)
  (hab:a≤b) (hae:a≤e) (hb:i.d.cost≤b) (he:i.d.cost≤e):
  pullCut (T.noiseRadix X p a b) (U b)=pullCut (T.noiseRadix X q a e) (U e):=by
 have bt:b≤b-a+e:=by linarith
 have et:e≤b-a+e:=by linarith
 rw [← c.move hp he et, ← c.move hq hb bt, ← pullCut_comp, ← pullCut_comp,
  T.noise_comm X p q hab bt (d:=e) (by abel)]
omit [T.Detection] in
lemma Cast.extend (c:i.Cast U M):
  ∃ W,T.Judged F W M∧(∀ a,i.d.cost≤a → W a=U a) ∧
   ∀ q,i.Allowed q → Slides W q:=by
 obtain ⟨p,hp⟩:=i.allowed.exists
 let W:T.ChoirLine X:=fun a =>
  pullCut (T.noiseRadix X p a _) (U (max a i.d.cost))
 have w {a b:ℝ} {q} (hq:i.Allowed q) (h:a≤b) (hb:i.d.cost≤b):
   W a=pullCut (T.noiseRadix X q a b) (U b):=
  c.compare hp hq (le_max_left ..) h (le_max_right ..) hb
 have slides q (hq:i.Allowed q):Slides W q:=by
  intro a b h
  have k:=le_max_left b i.d.cost
  rw [w hq k (le_max_right ..), ← pullCut_comp,T.noise_comp X q h k,
   ← w hq (h.trans k) (le_max_right ..)]
 refine ⟨W,⟨i.allowed.mono slides,fun a => ?_⟩,fun a ha =>
  (w hp le_rfl ha).trans (c.move hp ha le_rfl),slides⟩
 exact (c.passes (le_max_right ..)).pull_radix p (le_max_left ..) (i.off hp) c.local_le
end Booth
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable [Shifts A] (T:Tape A)
namespace Booth
variable (i:Booth A F)
def act (x:Cut X):T.ChoirLine X:=fun a => T.Γ a x⊔i.base T X a
structure OnStage (x:Cut X) (U:T.ChoirLine X):Prop where
 clear {a} (ha:i.d.cost≤a):Clear (U a)
 core {a} (ha:i.d.cost≤a):i.act T x a≤U a
 move {p} (hp:i.Allowed p) {a b} (ha:i.d.cost≤a) (h:a≤b):
  pullCut (T.noiseRadix X p a b) (U b)=U a
 error:Tendsto (fun a => dirDist (U a) (i.act T x a)) atTop (𝓝 0)
variable [H.Good A] {T} [T.Good] [Neutral X] {x:Cut X}
lemma clear_act (c:T.Core F x) (a):Clear (i.act T x a):=
 (c.clear_Γ a).sup ((T.clear_mute _ i.hs a).tensor (clear_top X))
variable [T.Detection]
private lemma act_le (c:T.Core F x) {p} (hp:i.Allowed p) {a b} (h:a≤b):
  i.act T x a≤pullCut (T.noiseRadix X p a b) (i.act T x b):=by
 refine sup_le ?_ ?_
 · rw [← c.pull_radix_Γ p h]
   exact pullCut_mono _ le_sup_left
 rw [← i.slides hp h]
 exact pullCut_mono _ le_sup_right
lemma curtain (c:T.Core F x) : ∃ U,i.OnStage T x U:=by
 obtain ⟨r,hr⟩:=i.allowed.exists
 let carry a b:=pullCut (T.noiseRadix X r a b) (i.act T x b)
 let U a := ⨆ b,carry a (max a b)
 have tend (a):Tendsto (carry a) atTop (𝓝 (U a)):=by
  apply Tendsto.congr' _ (tendsto_atTop_iSup _)
  · filter_upwards [eventually_ge_atTop a] with b hb
    rw [max_eq_right hb]
  · intro d b e
    have t:=pullCut_mono (T.noiseRadix X r a (max a d))
     (i.act_le c hr (max_le_max le_rfl e))
    rwa [← pullCut_comp,T.noise_comp X r (le_max_left ..) (max_le_max le_rfl e)] at t
 have core a:=ge_of_tendsto (tend a)
  ((eventually_ge_atTop a).mono fun _ hb => i.act_le c hr hb)
 have codim {a} (ha:i.d.cost≤a):
   Tendsto (fun b => dirDist ⊤ (i.act T x b)) atTop (𝓝 (dirDist ⊤ (U a))):=by
  refine ((continuous_dirDist.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (tend a))).congr' ?_
  filter_upwards [eventually_ge_atTop a] with b hab
  exact i.codim_move ha hab hr le_sup_right
 refine ⟨U,fun {a} _ => (isClosed_clear _).mem_of_tendsto (tend a)
  (Eventually.of_forall fun b => (i.clear_act c b).pull _),fun _ => core _, ?_, ?_⟩
 · intro p hp a b ha h
   have e:=i.codim_move ha h hp (le_sup_right.trans (core b))
   rw [tendsto_nhds_unique (codim (ha.trans h)) (codim ha)] at e
   simp only [dirDist_top_left,sub_right_inj] at e
   symm
   refine eq_of_le_of_size_eq (le_of_tendsto (tend a) ?_) e.symm
   filter_upwards [eventually_ge_atTop a] with d had
   have bd:b≤d+b-a:=by linarith
   have le:carry b (d+b-a)≤U b:=by
    exact (max_eq_right bd) ▸ le_iSup (fun t => carry b (max b t)) (d+b-a)
   refine le_trans ?_ (pullCut_mono _ le)
   unfold carry
   rw [← pullCut_comp,T.noise_comm X p r h bd (d:=d) (by linarith),pullCut_comp]
   exact pullCut_mono _ (i.act_le c hp (by linarith))
 · have z:=(codim le_rfl).sub_const (dirDist ⊤ (U i.d.cost))
   rw [sub_self] at z
   refine z.congr' ?_
   filter_upwards [eventually_ge_atTop i.d.cost] with a ha
   rw [tendsto_nhds_unique (codim le_rfl) (codim ha),
    ← dirDist_add_dirDist le_top (core a),add_sub_cancel_left]
end Booth
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
lemma colength_inf (M N:Subobject X):dgap ⊤ (M⊓N)=dgap ⊤ M+dgap M N:=by
 simp [dgap_eq]
lemma colength_sup (M N:Subobject X):dgap ⊤ (M⊔N)=dgap ⊤ N-dgap M N:=by
 simp [dgap]
variable [Shifts A] [H.Good A] {T:Tape A} [T.Good] [Neutral X]
  {U V:T.ChoirLine X} {M N:Subobject X} {x:Cut X}
def fee (M:Subobject X) (x:Cut X) (a:ℝ):=
 Hcut x a-H0 ((M⊓sat x:Subobject X):A.C) a
omit [Shifts A] [H.Good A] [Neutral X] in
lemma tendsto_fee (hM:liftCut M=⊤) (r:Rational x):
  Tendsto (fee M x) atTop (𝓝 (dgap (sat x) M)):=by
 let S:Subobject X:=sat x
 let N:=M⊓S
 have e:P2.H.mass (N:A.C)=P2.H.mass (S:A.C):=by
  rw [← size_liftCut, ← size_liftCut,liftCut_inf,hM,top_inf_eq]
 have f:dgap (sat x) M=deg (S:A.C)-deg (N:A.C):=by
  rw [dgap_eq,inf_comm]
 have l:=((lim_H1 (S:A.C)).sub (lim_H1 (N:A.C))).add_const (dgap (sat x) M)
 rw [sub_zero,zero_add] at l
 refine l.congr fun a => ?_
 dsimp only [fee]
 rw [← r.H0_sat,f]
 have i:=H0_sub_H1 (N:A.C) a
 have j:=H0_sub_H1 (S:A.C) a
 rw [chi,e] at i
 rw [chi] at j
 linarith only [i,j]
lemma deficit_fee (U:T.ChoirLine X) (M:Subobject X) (c:T.Core F x) (a):
  T.deficit U M x a=dirDist (T.Γ a x) (U a)-fee M x a:=by
 rw [deficit,dirDist,fee,c.size_Γ]
 ring
lemma Judged.close (h:T.Judged F U M) (hM:liftCut M=⊤)
  (c:T.Core F x) (r:Rational x)
  {f:ℝ → ℝ} (hf:Tendsto f atTop (𝓝 (dgap (sat x) M)))
  (le : ∀ᶠ a in atTop,dirDist (T.Γ a x) (U a)≤f a)
  (a:ℝ):
  T.deficit U M x a=0:=by
 rcases le_total a 0 with ha|ha
 · exact deficit_zero U M x ha
 refine le_antisymm ?_ (h.nonneg c r a)
 have l:=hf.sub (tendsto_fee hM r)
 rw [sub_self] at l
 apply ge_of_tendsto l
 filter_upwards [le,eventually_ge_atTop a] with b bound hab
 refine (h.monotoneOn_deficit c r ha (ha.trans hab) hab).trans ?_
 rw [deficit_fee _ _ c]
 exact sub_le_sub bound le_rfl
namespace Booth
variable {i:Booth A F}
omit [H.Good A] [T.Good] [Neutral X] in
lemma Cast.full (h:i.Cast U M):liftCut M=⊤:=
 top_unique ((Depth.liftCut_down _ _).symm.le.trans (liftCut_mono h.local_le))
lemma Cast.limit (h:i.Cast U M) (c:T.Core F x) (r:Rational x)
  {b:ℝ} (l:Tendsto (fun a => dirDist (T.Γ a x) (U a)) atTop (𝓝 b)):
  dgap (sat x) M≤b:=by
 obtain ⟨W,j,w,_⟩:=h.extend
 refine le_of_tendsto_of_tendsto (tendsto_fee h.full r) l ?_
 filter_upwards [eventually_ge_atTop i.d.cost] with a ha
 have z:=j.nonneg c r a
 rwa [deficit_fee _ _ c,w a ha,sub_nonneg] at z
variable [T.Detection]
lemma Cast.bound (h:i.Cast U M) {a} (ha:i.d.cost≤a):
  dgap ⊤ M≤dirDist ⊤ (U a):=by
 rw [← sat_top]
 refine h.limit (T.core_clear F (clear_top X)) (rational_top _) ?_
 apply tendsto_const_nhds.congr'
 filter_upwards [eventually_ge_atTop i.d.cost] with b hb
 rw [T.Γ_of_clear (clear_top X),cylR,tensorCut_top_top,h.codim ha,h.codim hb]
lemma ExactCast.both (h:i.ExactCast U M) (k:i.ExactCast V N):
  i.ExactCast (fun a => U a⊓V a) (M⊓N) ∧
  i.ExactCast (fun a => U a⊔V a) (M⊔N):=by
 have j:=h.toCast.inf k.toCast
 have l:=h.toCast.sup k.toCast
 refine ⟨⟨j, ?_⟩,⟨l, ?_⟩⟩ <;> intro a ha
 all_goals
  have z:=codim_pair (U a) (V a)
  rw [h.tight ha,k.tight ha] at z
  linarith only [j.bound ha,l.bound ha,z,colength_inf M N,colength_sup M N]
lemma ExactCast.gap (h:i.ExactCast U M) (k:i.ExactCast V N) {a} (ha:i.d.cost≤a):
  dirDist (U a) (V a)=dgap M N:=by
 have z:=(h.both k).1.tight ha
 rw [dirDist_inf,top_inf_eq,h.tight ha,colength_inf] at z
 exact add_left_cancel z
end Booth
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection] [Neutral X]
namespace Booth
lemma exact_base (i:Booth A F):i.ExactCast (i.base T X) (i.d.down X) where
 lower _:=le_rfl
 local_le:=le_rfl
 move hp _ _ _ h:=i.slides hp h
 passes _:=(T.silent_mute _ i.hs _).cyl X
 tight ha:=by
  rw [i.codim_base ha,dgap_eq,top_inf_eq,Depth.subdeg_down,subdeg_top]
  ring
end Booth
namespace Knot
variable (k:Knot F X)
omit [Shifts A] [H.Good A] [Neutral X] in
def venue:Booth A F:=⟨k.v,k.s,k.pos.le⟩
lemma reads (a):T.Reads F (k.pin T a) (k.place 1):=by
 rw [place,wind_one]
 exact ((T.silent_mute k.v k.pos.le a).cyl k.Y).pull k.f
omit [Neutral X] in
lemma slides {p} (hp:k.venue.Allowed p):Slides (k.pin T) p:=by
 intro a b h
 rw [pin,pin, ← pullCut_comp,noiseRadix, ← whisker_exchange,pullCut_comp]
 exact congrArg _ (k.venue.slides hp h)
lemma judged:T.Judged F (k.pin T) (k.place 1):=
 ⟨k.venue.allowed.mono (fun _ hp => k.slides T hp),k.reads T⟩
lemma exactCast (i : Booth A F) (hv : k.v = i.v) (hs : k.s ≤ i.s) :
  i.ExactCast (k.pin T) (k.place 1):=by
 have d : A.shiftAt F k.v k.s ≤ i.d := by rw [hv]; exact (A.shiftAt F i.v).monotone hs
 refine ⟨⟨?_, ?_, ?_,fun _ => k.reads T _⟩, ?_⟩
 · intro a _
   rw [pin, ← pushCut_le_iff,Booth.base,cylL,pushCut_whiskerLeft]
   exact tensorCut_mono (by
    change T.mute i.v i.s _≤T.mute k.v k.s _
    rw [hv]; exact T.mute_antitone _ a k.pos.le hs) le_top
 · intro p hp a b _ h
   exact k.slides T (show k.v.below ℚ ≠ .finite p from hv.symm ▸ hp) h
 · rw [place,wind_one,Depth.redMap_pull _ _ (saturated_image k.f)]
   exact (Depth.down_mono d _).trans le_sup_right
 · intro a ha
   have da:=(Depth.cost_mono d).trans ha
   rw [pin,place,wind_one, ← dgap_push,Subobject.push_top,
    Depth.dgap_down,Depth.size_push_π_sat _ (saturated_image k.f),
    ← dirDist_pushCut, ← tensorCut_top_top,pushCut_whiskerLeft,
    pushCut_top,dirDist,cylL, ← tensorCut_inf_inf,top_inf_eq,inf_top_eq,
    size_tensorCut,size_tensorCut,size_cut_top,size_liftCut,
    T.mass_obj,posPart_of_nonneg (i.d.cost_nonneg.trans ha)]
   rw [show size (T.cut _ _)=_ from T.size_mute k.v k.pos.le a,
    posPart_of_nonneg (sub_nonneg.mpr da)]
   ring
end Knot
lemma judged_braid (K:Finset (Knot F X)):T.Judged F (T.braid K) (patch K 1):=by
 classical
 induction K using Finset.induction_on with
 | empty =>
   rw [patch_empty,show T.braid _=_ from funext (T.braid_empty (X:=X) (F:=F))]
   exact ⟨Eventually.of_forall fun _ _ _ _ => pullCut_top _,fun _ => Reads.top (clear_top _)⟩
 | @insert k K _ ih =>
   rw [patch_insert,show T.braid _=_ from funext (fun w => T.braid_insert K k w)]
   refine ⟨?_,fun a => (k.reads T _).inf (ih.reads a)⟩
   filter_upwards [(k.judged T).slides,ih.slides] with p hp hq a b h
   rw [pullCut_inf,hp h,hq h]
lemma Booth.exact_braid (i:Booth A F) (K:Finset (Knot F X))
  (h : ∀ k ∈ K, k.v = i.v ∧ k.s ≤ i.s) :
  i.ExactCast (T.braid K) (patch K 1):=by
 classical
 induction K using Finset.induction_on with
 | empty =>
   rw [patch_empty,show T.braid _=_ from funext (T.braid_empty (X:=X) (F:=F))]
   exact ⟨⟨fun _ => le_top,fun _ _ _ _ _ => pullCut_top _,le_top,
    fun _ => Reads.top (clear_top _)⟩,by simp [dgap]⟩
 | @insert k K _ ih =>
   rw [Finset.forall_mem_insert] at h
   rw [patch_insert,show T.braid _=_ from funext (fun w => T.braid_insert K k w)]
   exact ((k.exactCast T i h.1.1 h.1.2).both (ih h.2)).1
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable {T:Tape A}
lemma bleed_value {a} {W:Cut (T.obj a ⊗ X)} {p:Profile} (d:Depth A) (M:Subobject X)
  {e:ℝ}:
  T.Bleed W (M⊔d.down X) p e ↔
   d.gap ((sat W).push (T.eval a p ▷ X)) (Subobject.tensor ⊤ M)≤e:=by
 rw [Bleed,Subobject.tensor_sup,tensor_down,Depth.gapLE_sup_down]
variable [Shifts A] [H.Good A] [T.Good] [Neutral X]
namespace Booth
variable (i:Booth A F) {x:Cut X}
def value (x:Cut X):=sat x⊔i.d.down X
private lemma bleed_section (c:T.Core F x) (r:Rational x)
  (J:Concert F) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in atTop, ∀ a,T.Bleed (T.Γ a x) (i.value x) (J.beat n) (ε*J.m n):=by
 have pos:=add_pos_of_nonneg_of_pos i.d.cost_nonneg zero_lt_one
 filter_upwards [balcony_Γ c J (div_pos hε pos)] with n h a
 rw [value,bleed_value, ← r.sat_top_tensor,Depth.gap]
 refine (Hgap _ ((rational_top _).tensor r)).trans ?_
 rw [liftCut_push,(c.clear_Γ a).rational.liftCut_sat]
 refine (mul_le_mul_of_nonneg_right (h a le_rfl) i.d.cost_nonneg).trans ?_
 rw [mul_right_comm]
 gcongr
 · exact (J.pos n).le
 rw [div_mul_eq_mul_div,div_le_iff₀ pos]
 linarith
where
 Hgap {Z:A.C} [Bundle Z] (S:Subobject Z) {V:Cut Z} (hv:Rational V):
   dirDist (S.push (i.d.π Z)) ((sat V).push (i.d.π Z)) ≤
    dirDist (liftCut S) V*i.d.cost:=
  le_trans (dirDist_mono (Subobject.push_mono _ (le_sat_liftCut S)) le_rfl)
   (i.d.dirDist_spec_le (rational_liftCut S) hv)
variable [T.Detection]
lemma bleed_act (c:T.Core F x) (r:Rational x)
  (J:Concert F) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in atTop, ∀ a,J.m n<a →
   T.Bleed (i.act T x a) (i.value x) (J.beat n) (ε*J.m n):=by
 have pos:=add_pos_of_nonneg_of_pos (mass_nonneg X) zero_lt_one
 filter_upwards [i.bleed_section c r J (half_pos hε),T.noise_uniform i.v i.hs J
  (div_pos (half_pos hε) pos)] with n h k a ha
 have g:T.Bleed (i.base T X a) (i.d.down X) (J.beat n) (ε/2*J.m n):=by
  rw [base,bleed_cyl_iff (T.clear_mute _ i.hs _)]
  refine (mul_le_mul_of_nonneg_right (k a ha) (mass_nonneg X)).trans ?_
  rw [mul_right_comm]
  gcongr
  · exact (J.pos n).le
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  linarith
 have b:=(h a).sup g (c.clear_Γ a)
  ((T.clear_mute _ i.hs _).tensor (clear_top X))
 rwa [show i.value x⊔i.d.down X=i.value x from sup_eq_left.mpr le_sup_right,
  ← add_mul,add_halves] at b
variable {i} {U:T.ChoirLine X}
lemma OnStage.cast (h:i.OnStage T x U) (c:T.Core F x) (r:Rational x):
  i.Cast U (i.value x) where
 lower ha:=le_sup_right.trans (h.core ha)
 move hp _ _ ha e:=h.move hp ha e
 local_le:=le_sup_right
 passes {a} ha:=by
  refine ⟨h.clear ha,fun J ε he => ?_⟩
  obtain ⟨p,hp⟩:=i.allowed.exists
  filter_upwards [i.bleed_act c r J he] with n hn
  have t:=(h.error.mul_const i.d.cost).add_const (ε*J.m n)
  rw [zero_mul,zero_add] at t
  rw [value,bleed_value]
  apply ge_of_tendsto t
  filter_upwards [eventually_ge_atTop a,eventually_gt_atTop (J.m n)] with b hab hb
  rw [← bleed_value, ← h.move hp ha hab]
  refine Bleed.pull_radix ?_ (h.clear (ha.trans hab)) (J.spoken T n) p hab (i.off hp)
   le_sup_right
  rw [bleed_value]
  specialize hn b hb
  rw [value,bleed_value] at hn
  refine (Depth.gap_triangle _ _ _ _).trans (add_le_add ?_ hn)
  exact (Depth.gap_push_le ..).trans (i.d.dirDist_spec_le
   (h.clear (ha.trans hab)).rational (i.clear_act c b).rational)
end Booth
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable [Shifts A] [H.Good A] {T:Tape A} [T.Good] [T.Detection] [Neutral X]
namespace Booth
variable {i:Booth A F} {x:Cut X} {U V:T.ChoirLine X} {M:Subobject X}
lemma OnStage.loss (h:i.OnStage T x U) (c:T.Core F x) (r:Rational x)
  (k:i.Cast V M) {b} (hb:i.d.cost≤b):
  Tendsto (fun a => dirDist (T.Γ a x) (V a)) atTop (𝓝 (dirDist (U b) (V b))):=by
 rw [(h.cast c r).dir k hb]
 have lo:=h.error.const_sub (dirDist (U i.d.cost) (V i.d.cost))
 rw [sub_zero] at lo
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
 · filter_upwards [eventually_ge_atTop i.d.cost] with a ha
   rw [← (h.cast c r).dir k ha,sub_le_iff_le_add']
   refine (dirDist_triangle ..).trans (add_le_add le_rfl ?_)
   rw [act,dirDist_sup,sup_of_le_left (k.lower ha),dirDist_of_le (k.lower ha),zero_add]
 · filter_upwards [eventually_ge_atTop i.d.cost] with a ha
   rw [← (h.cast c r).dir k ha]
   exact dirDist_mono (le_sup_left.trans (h.core ha)) le_rfl
lemma OnStage.exact (h:i.OnStage T x U) (c:T.Core F x) (r:Rational x):
  i.ExactCast U (i.value x) where
 toCast:=h.cast c r
 tight {a} ha:=by
  refine le_antisymm ?_ ((h.cast c r).bound ha)
  have k:=i.exact_base (X:=X) T
  rw [value,colength_sup, ← k.tight ha, ← dirDist_add_dirDist le_top ((h.cast c r).lower ha)]
  have l:=k.toCast.limit c r (h.loss c r k.toCast ha)
  linarith only [l]
lemma ExactCast.loss (k:i.ExactCast V M) (c:T.Core F x) (r:Rational x):
  Tendsto (fun a => dirDist (T.Γ a x) (V a)) atTop (𝓝 (dgap (sat x) M)):=by
 obtain ⟨U,h⟩:=i.curtain c
 have z:=h.loss c r k.toCast le_rfl
 rw [(h.exact c r).gap k le_rfl,value,dgap,sup_assoc,sup_of_le_right k.local_le] at z
 exact z
lemma ExactCast.close (k:i.ExactCast V M) (j:T.Judged F V M) (c:T.Core F x)
  (r:Rational x) (a):T.deficit V M x a=0:=
 j.close k.toCast.full c r (k.loss c r) (Eventually.of_forall fun _ => le_rfl) a
end Booth
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable [Shifts A] [H.Good A] {T:Tape A} [T.Good] [T.Detection] [Neutral X]
private def Closed (T:Tape A) (x:Cut X) (K:Finset (Knot F X)):=
 ∀ a,T.deficit (T.braid K) (patch K 1) x a=0
omit [H.Good A] [Neutral X] [Shifts A] in
private lemma loss_inf (S:Subobject X) {d e:Depth A} {L M:Subobject X}
  (h:d.Coprm e) (l:d.down X≤L) (m:e.down X≤M):
  dgap S (L⊓M)=dgap S L+dgap S M:=by
 have z:(S⊓L)⊔(S⊓M)=S:=by
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  conv_lhs => rw [← h.onSub_sup S]
  exact sup_le_sup (le_inf (d.onSub_le _) ((d.onSub_le_down S).trans l))
   (le_inf (e.onSub_le _) ((e.onSub_le_down S).trans m))
 simp only [dgap_eq]
 have a:=dgap_eq (S⊓L) (S⊓M)
 rw [dgap,z,show (S⊓L)⊓(S⊓M)=S⊓(L⊓M) by
  rw [inf_inf_inf_comm,inf_idem]] at a
 linarith only [a]
variable {x:Cut X}
omit [T.Detection] in
private lemma Closed.leak {K:Finset (Knot F X)} (k:T.Closed x K) (c:T.Core F x)
  (a):dirDist (T.Γ a x) (T.braid K a)=fee (patch K 1) x a:=
 sub_eq_zero.mp ((deficit_fee _ _ c a).symm.trans (k a))
private lemma Closed.union [DecidableEq (Knot F X)] (c:T.Core F x) (r:Rational x)
  {K L:Finset (Knot F X)} (k:T.Closed x K) (l:T.Closed x L)
  {d e:Depth A} (h:d.Coprm e)
  (dk:d.down X≤patch K 1) (el:e.down X≤patch L 1):
  T.Closed x (K∪L):=by
 refine (T.judged_braid _).close (liftCut_patch _ _) c r
  (f:=fun a => fee (patch K 1) x a+fee (patch L 1) x a) ?_
  (Eventually.of_forall fun a => ?_)
 · rw [patch_union,loss_inf _ h dk el]
   exact (tendsto_fee (liftCut_patch _ _) r).add (tendsto_fee (liftCut_patch _ _) r)
 · rw [braid_union,dirDist_inf, ← k.leak c, ← l.leak c]
   exact add_le_add le_rfl (dirDist_mono inf_le_left le_rfl)
private lemma close_places (c : T.Core F x) (r : Rational x) (s : ℝ) (hs : 0 ≤ s)
  (D : Finset (Place F)) (K : Finset (Knot F X)) (h : ∀ k ∈ K, k.v ∈ D ∧ k.s ≤ s) :
  T.Closed x K∧(∑ v∈D,A.shiftAt F v s).down X≤patch K 1:=by
 classical
 induction D using Finset.induction_on generalizing K with
 | empty =>
   have:K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by simpa using (h k hk).1
   subst K
   refine ⟨(T.judged_braid ∅).close (liftCut_patch _ _) c r tendsto_const_nhds ?_,by simp⟩
   simp only [patch_empty,braid_empty,dirDist_top,dgap_zero le_top,le_refl]
   exact Eventually.of_forall fun _ => trivial
 | @insert v D hv ih =>
   let i:Booth A F:=⟨v,s,hs⟩
   let L:=K.filter fun k => k.v=v
   let M:=K.filter fun k => ¬ k.v=v
   have solo:=i.exact_braid (T:=T) L (fun k hk =>
    let g:=Finset.mem_filter.mp hk
    ⟨g.2,(h k g.1).2⟩)
   obtain ⟨m,d⟩:=ih M fun k hk =>
    let g:=Finset.mem_filter.mp hk
    ⟨(Finset.mem_insert.mp (h k g.1).1).resolve_left g.2,(h k g.1).2⟩
   have cp:(A.shiftAt F v s).Coprm (∑ u∈D,A.shiftAt F u s):=
    Depth.coprm_sum_right fun u hu => A.shiftAt_coprm F (ne_of_mem_of_not_mem hu hv).symm s s
   rw [← show L∪M=K from Finset.filter_union_filter_not_eq _ _]
   refine ⟨Closed.union c r (solo.close (T.judged_braid L) c r) m cp solo.local_le d, ?_⟩
   rw [Finset.sum_insert hv,cp.down_inf,patch_union]
   exact inf_le_inf solo.local_le d
lemma Core.size_braid {s:Cut X} (hs:T.Core F s) (rs:Rational s)
  (K:Finset (Knot F X)) (w:ℝ):
  size (T.Γ w s⊓T.braid K w) =
   H0 ((sat s⊓patch K 1:Subobject X):A.C) w:=by
 classical
 obtain ⟨a,ha⟩:=(K.finite_toSet.image Knot.s).bddAbove
 have p:=(close_places hs rs (max 0 a) (le_max_left ..) (K.image Knot.v) K
  (fun k hk => ⟨Finset.mem_image_of_mem _ hk,
   (ha (Set.mem_image_of_mem _ hk)).trans (le_max_right ..)⟩)).1 w
 rw [deficit,inf_comm (patch K 1),sub_eq_zero] at p
 exact p.symm
end BSD.P2.Tape
end CurveBSD
end
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
section
open Set Filter Topology MeasureTheory
namespace BSD.P2.Profile
variable {b r:Profile} {F:Level}
private lemma envelope_BXecc49d2f8bdd {U:Set F.Time} {z:TimeAxis}
  (hr:r.Basic) (hF:r.AtLevel F) (hU:IsOpen U) (hz:F.resTime z∈U):
  ∃ f:Profile,f.Basic ∧
   ∀ y,IsGLB ((fun x ↦ r.down F (F.resTime y*x⁻¹)) '' U) (f y):=by
 let S (y:TimeAxis):=(fun x ↦ r.down F (F.resTime y*x⁻¹)) '' U
 have lo (y):0∈lowerBounds (S y):=by rintro _ ⟨x,-,rfl⟩; exact hr.nonneg _
 have mem (y):r.right z y∈S y:=by
  refine ⟨F.resTime z,hz,?_⟩
  simp only [right_apply, ← map_inv, ← map_mul,hF.down_resTime]
 let g y:=sInf (S y)
 have inf (y):IsGLB (S y) (g y):=isGLB_csInf ⟨_,mem y⟩ ⟨_,lo y⟩
 have nn (y):0≤g y:=(inf y).2 (lo y)
 have le (y):g y≤r.right z y:=(inf y).1 (mem y)
 have usc:UpperSemicontinuous g:=by
  intro y t h
  obtain ⟨_,⟨x,hx,rfl⟩,-,ht⟩:=(inf y).exists_between h
  have c:Tendsto (fun y' ↦ (x*(F.resTime y)⁻¹)*F.resTime y') (𝓝 y) (𝓝 x):=by
   simpa using (F.continuous_resTime.tendsto y).const_mul (x*(F.resTime y)⁻¹)
  filter_upwards [c.eventually (hU.mem_nhds hx)] with y' hy
  refine lt_of_le_of_lt ((inf y').1 ⟨_,hy,?_⟩) ht
  simp
 let f:Profile:={
  toFun:=g
  level':=⟨F,fun y y' h ↦ by dsimp [g,S]; rw [h]⟩
  meas _:=usc.measurable.comp (TimeType.continuous_mk continuous_id
   continuous_const).measurable
  tail:=(r.right z).tail.mono fun y ↦ by
   rw [abs_of_nonneg (nn y)]
   exact (le y).trans (le_abs_self _)
 }
 obtain ⟨L,hL⟩:=(hr.right z).compact
 exact ⟨f,⟨nn,L,fun y hy ↦ hL y (((nn y).lt_of_ne hy.symm).trans_le (le y)).ne'⟩,inf⟩
private lemma local_envelope (hr:r.Lsc) (hF:r.AtLevel F) {ε:ℝ} (hε:0<ε)
  (z:TimeAxis):
  ∃ (U:Set F.Time) (f:Profile),IsOpen U∧F.resTime z∈U ∧
   f.Basic∧r.mu-ε<f.mu ∧
   ∀ x y:TimeAxis,F.resTime x∈U → f y≤r (y*x⁻¹):=by
 obtain ⟨U,hU,c⟩:=(nhds_basis_opens (F.resTime z)).exists_antitone_subbasis
 choose f hf inf using fun n ↦ envelope_BXecc49d2f8bdd hr.toBasic hF (hU n).2 (hU n).1
 have low (n) (x y:TimeAxis) (hx:F.resTime x∈U n):
   f n y≤r (y*x⁻¹):=
  (inf n y).1 ⟨_,hx,by simp only [← map_inv, ← map_mul,hF.down_resTime]⟩
 have td (y:TimeAxis):Tendsto (fun n ↦ f n y) atTop (𝓝 (r.right z y)):=by
  refine tendsto_order.2 ⟨?_,fun _ h ↦ Eventually.of_forall fun n ↦
   lt_of_le_of_lt (low n z y (hU n).1) h⟩
  intro t ht
  obtain ⟨s,hs,h⟩:=exists_between ht
  have lsc:LowerSemicontinuous (fun x ↦ r.down F (F.resTime y*x⁻¹)):=
   (hr.down F).comp (continuous_const.mul continuous_inv)
  rw [right_apply, ← hF.down_resTime,map_mul,map_inv] at h
  have:=lsc _ _ h
  obtain ⟨m,hm⟩:=c.mem_iff.mp this
  filter_upwards [eventually_ge_atTop m] with n hn
  refine hs.trans_le ((inf n y).2 ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact le_of_lt (hm (c.antitone hn hx))
 have tm:Tendsto (fun n ↦ (f n).mu) atTop (𝓝 r.mu):=by
  rw [← r.mu_right z]
  refine tendsto_integral_of_dominated_convergence _ (fun n ↦ (f n).integrable.1)
   (r.right z).integrable (fun n ↦ Eventually.of_forall fun y ↦ ?_)
   (Eventually.of_forall td)
  rw [Real.norm_of_nonneg ((hf n).nonneg y)]
  exact low n z y (hU n).1
 obtain ⟨n,hn⟩:=(tm.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
 exact ⟨_,_,(hU n).2,(hU n).1,hf n,hn,low n⟩
open scoped Classical in
private lemma indicator_cut {U:Set F.Time} (hU:MeasurableSet U)
  (hb:b.Basic) (hF:b.AtLevel F):
  ∃ c:Profile,c.Basic∧c.AtLevel F∧c≤b ∧
   ∀ x,c x=if F.resTime x∈U then b x else 0:=by
 let g x:=if F.resTime x∈U then b x else 0
 have le (x):g x≤b x:=by unfold g; split; exact le_rfl; exact hb.nonneg x
 have nn (x):0≤g x:=by unfold g; split; exact hb.nonneg x; exact le_rfl
 have atF:Function.FactorsThrough g F.resTime:=by
  intro x y e; simp only [g,e,hF e]
 have hm:Measurable g:=
  Measurable.ite (F.continuous_resTime.measurable hU) b.measurable measurable_const
 let c:Profile:={
  toFun:=g
  level':=⟨_,atF⟩
  meas _:=hm.comp (TimeType.continuous_mk continuous_id continuous_const).measurable
  tail:=b.tail.mono fun x ↦ by rw [abs_of_nonneg (nn x)]; exact (le x).trans (le_abs_self _)
 }
 exact ⟨c,⟨nn,hb.compact.mono fun x e ↦ le_antisymm ((le x).trans e.le) (nn x)⟩,
  atF,le,fun _ ↦ rfl⟩
private lemma envelope_induction (hb:b.Basic) (hr:r.Lsc) {ε:ℝ} (hε:0<ε)
  (P:Profile → Prop) (zero:P 0)
  (single : ∀ a,a.Basic → a≤b → a≠0 → ∀ f:Profile,
   f.Basic → r.mu-ε<f.mu →
   (∀ x y,0<a x → f y≤r (y*x⁻¹)) →
   P a)
  (add : ∀ a c:Profile,a.Basic → c.Basic → a⊓c=0 →
   P a → P c → P (a+c)):P b:=by
 classical
 obtain ⟨F,hbF,hrF⟩:=b.common_level r
 choose U f op mem hf mass le using local_envelope hr hrF hε
 obtain ⟨t,ht⟩:=hb.compact.hasCompactSupport.elim_finite_subcover
  (fun z ↦ F.resTime ⁻¹' U z)
  (fun z ↦ (op z).preimage F.continuous_resTime)
  (fun x _ ↦ mem_iUnion.mpr ⟨x,mem x⟩)
 suffices aux : ∀ s:Finset TimeAxis, ∀ a:Profile,a.Basic → a.AtLevel F → a≤b →
   (∀ x,a x≠0 → ∃ z∈s,F.resTime x∈U z) → P a from
  aux t b hb hbF le_rfl (fun x hx ↦ let ⟨_,h,k⟩:=mem_iUnion₂.mp (ht (subset_tsupport _ hx)); ⟨_,h,k⟩)
 intro s
 induction s using Finset.induction_on with
 | empty =>
   intro a _ _ _ ha
   have:a=0:=ext fun x ↦ by
    by_contra h
    simpa using ha x h
   exact this.symm ▸ zero
 | @insert z s _ ih =>
   intro a ha hF h hc
   obtain ⟨a₁,h₁,-,l₁,e₁⟩:=indicator_cut (op z).measurableSet ha hF
   obtain ⟨a₂,h₂,hF₂,l₂,e₂⟩:=indicator_cut (op z).measurableSet.compl ha hF
   have eq:a=a₁+a₂:=ext fun x ↦ by
    rw [add_apply,e₁,e₂]
    by_cases h:F.resTime x∈U z <;> simp [h]
   rw [eq]
   refine add a₁ a₂ h₁ h₂ ?_ ?_ (ih a₂ h₂ hF₂ (l₂.trans h) ?_)
   · apply Profile.ext; intro x
     rw [inf_apply,e₁,e₂]
     have:0≤a x:=ha.nonneg x
     by_cases h:F.resTime x∈U z <;> simp [h,this]
   · by_cases hz:a₁=0
     · exact hz.symm ▸ zero
     refine single _ h₁ (l₁.trans h) hz (f z) (hf z) (mass z) fun x y hx ↦ le z x y ?_
     by_contra hh
     simp [e₁,hh] at hx
   · intro x hx
     rw [e₂] at hx
     split at hx
     · rename_i hnot
       obtain ⟨y,hy,hy'⟩:=hc x hx
       rcases Finset.mem_insert.mp hy with rfl | h
       · exact (hnot hy').elim
       · exact ⟨_,h,hy'⟩
     · contradiction
private lemma comparison_induction {β:Profile} (hb:b.Basic) (hr:r.Lsc) (hβ:β.Basic)
  (cover : ∀ x y:TimeAxis,0<b x → 0<r (y*x⁻¹) →
   x.R*b x+y.R*r (y*x⁻¹)≤y.R*β y)
  {ε:ℝ} (hε:0<ε)
  (P:Profile → Prop) (zero:P 0)
  (single : ∀ a f g:Profile,a.Basic → f.Basic → g.Basic → f+g=β →
   r.mu-ε<f.mu →
   (∀ u:ℝ,0<u → r.TestPair (u•a) ((f-u•g)⁺)) →
   P a)
  (add : ∀ a c:Profile,a.Basic → c.Basic → a⊓c=0 →
   P a → P c → P (a+c)):P b:=by
 refine envelope_induction hb hr hε P zero ?_ add
 intro a ha ab a₀ f hf mass low
 have h (x y:TimeAxis) (ax:0<a x) (fy:0<f y):
   x.R*a x+y.R*f y≤y.R*β y:=
  (add_le_add (mul_le_mul_of_nonneg_left (ab x) x.R_pos.le)
   (mul_le_mul_of_nonneg_left (low x y ax) y.R_pos.le)).trans
   (cover x y (ax.trans_le (ab x)) (fy.trans_le (low x y ax)))
 have le (y):f y≤β y:=by
  by_cases fy:0<f y
  · obtain ⟨x,ax⟩ : ∃ x,0<a x:=by
     by_contra! k
     exact a₀ (le_antisymm k ha.nonneg)
    exact (mul_le_mul_iff_right₀ y.R_pos).mp <|
     (le_add_of_nonneg_left (mul_pos x.R_pos ax).le).trans (h x y ax fy)
  · exact (not_lt.mp fy).trans (hβ.nonneg y)
 refine single a f (β-f) ha hf ⟨sub_nonneg.mpr le,hβ.compact.sub hf.compact⟩
  (add_sub_cancel ..) mass ?_
 intro u hu x y ax fy
 simp only [smul_apply,posPart_apply,sub_apply] at ax fy ⊢
 replace ax:=pos_of_mul_pos_right ax hu.le
 have k:=(lt_sup_iff.mp fy).resolve_right (lt_irrefl _)
 rw [posPart_eq_self.mpr k.le]
 have p:0<f y:=(mul_nonneg hu.le (sub_nonneg.mpr (le y))).trans_lt (sub_pos.mp k)
 linarith only [mul_le_mul_of_nonneg_left (h x y ax p) hu.le,
  mul_le_mul_of_nonneg_left (low x y ax) y.R_pos.le]
end BSD.P2.Profile
end
noncomputable section
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology Set
namespace BSD.P2.Tape.Compare
open H SharedCat
private def Bound (f:ℝ → ℝ) (r:ℝ):Prop:=
 ∀ s, r < s → ∀ᶠ w in atTop, f w ≤ s
namespace Bound
variable {f g:ℝ → ℝ} {a b:ℝ}
private lemma mono (h:Bound f a) (e : ∀ w,g w≤f w) (k:a≤b):Bound g b:=
 fun s hs ↦ (h s (k.trans_lt hs)).mono fun w hw ↦ (e w).trans hw
private lemma lim (h:Tendsto f atTop (𝓝 a)):Bound f a:=
 fun _ hs ↦ h.eventually (ge_mem_nhds hs)
private lemma add (h:Bound f a) (k:Bound g b):
  Bound (fun w ↦ f w+g w) (a+b):=by
 intro s hs
 filter_upwards [h (a+(s-a-b)/2) (by linarith),k (b+(s-a-b)/2) (by linarith)]
 intro w hw hw'
 linarith
private lemma ticks {x:ℝ → ℝ → ℝ} {δ:ℝ} (hδ:0<δ)
  (h : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → t-s ≤ δ →
   Bound (fun w ↦ x s w-x t w) ((t-s)*a)):
  Bound (fun w ↦ x 0 w-x 1 w) a:=by
 obtain ⟨n,hn⟩:=exists_nat_gt (1/δ)
 suffices aux : ∀ i : ℕ, ∀ t, 0 < t → t ≤ 1 → t ≤ i*δ →
   Bound (fun w ↦ x 0 w-x t w) (t*a) by
  simpa using aux n 1 zero_lt_one le_rfl ((div_lt_iff₀ hδ).mp hn).le
 intro i
 induction i with
 | zero =>
   intro t ht _ h
   simp at h
   exact (not_le.mpr ht h).elim
 | succ i ih =>
   intro t ht ht' ht''
   rcases le_or_gt t δ with k | k
   · simpa using h 0 t le_rfl ht ht' (by simpa)
   push_cast at ht''
   specialize ih (t-δ) (sub_pos.mpr k) (by linarith) (by linarith)
   specialize h (t-δ) t (by linarith) (by linarith) ht' (by linarith)
   exact (ih.add h).mono (fun w ↦ by linarith) (by linarith)
end Bound
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good] {F:Level}
  {p q r:Profile}
private lemma size_delta (v:ℝ) {n:Profile}
  (hr:r.Regular F) (hp:p.Basic) (hq:q.Basic) (hn:n.Basic):
  Tendsto (fun w ↦ size (T.diag w v r⊓(BSD.P2.H.tensorCut (T.kernel w p) (T.kernel v n))) -
   size (T.diag w v r⊓(BSD.P2.H.tensorCut (T.kernel w q) (T.kernel v n)))) atTop
   (𝓝 ((q.mu-p.mu)*(v-n.mu-r.mu)⁺)):=by
 simp only [T.size_diag_inf_tensor_kernel _ _ hr.lsc hp hn,
  T.size_diag_inf_tensor_kernel _ _ hr.lsc hq hn]
 rcases le_or_gt (v-n.mu) r.mu with hv | hv
 · have eq (z:ℝ):size (T.diag z (v-n.mu) r)=0:=by
    refine le_antisymm ?_ (size_nonneg _)
    exact (T.size_diag_upper hr.nonneg hr.compact hr.bv).trans (by
     rw [posPart_eq_zero.mpr (sub_nonpos.mpr hv),mul_zero])
   simp only [eq,sub_self,posPart_eq_zero.mpr (sub_nonpos.mpr hv),mul_zero]
   exact tendsto_const_nhds
 rw [posPart_eq_self.mpr (sub_nonneg.mpr hv.le)]
 have k (z:ℝ):=(T.limit_size_diag hr.nonneg hr.compact hr.bv hv).comp
  (tendsto_atTop_add_const_right atTop (-z) tendsto_id)
 have d:=((k q.mu).sub (k p.mu)).add_const ((q.mu-p.mu)*(v-n.mu-r.mu))
 rw [sub_self,zero_add] at d
 refine d.congr (fun w ↦ ?_)
 simp only [Function.comp_apply,id_eq, ← sub_eq_add_neg]
 ring
private lemma cyl_delta (v:ℝ)
  (hr:r.Regular F) (hp:p.Basic) (hq:q.Basic):
  Tendsto (fun w ↦ size (T.diag w v r⊓(BSD.P2.H.tensorCut (T.kernel w p) ⊤)) -
   size (T.diag w v r⊓(BSD.P2.H.tensorCut (T.kernel w q) ⊤))) atTop
   (𝓝 ((q.mu-p.mu)*size (T.kernel v r))):=by
 rw [T.size_kernel v hr.nonneg]
 simpa using size_delta T v hr hp hq .zero
section Lattice
variable {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
private lemma join_leak (U D A:L):
  dirDist U (D⊔A) =
   size (U⊔D)-size D+size (D⊓A)-size ((U⊔D)⊓A):=by
 rw [dirDist_eq_size_sup_sub, ← sup_assoc]
 linarith only [size_inf_add_size_sup D A,size_inf_add_size_sup (U⊔D) A]
private lemma merge_leak (U D A B P:L) (hp:A⊔B≤P) (hu:U≤P):
  dirDist U (D⊔(A⊓B))≤dirDist U (D⊔A)+dirDist U (D⊔B) +
   ((size (D⊓P)-size (D⊓A))-(size (D⊓B)-size (D⊓(A⊓B)))):=by
 rw [join_leak,join_leak,join_leak]
 have e:=join_leak U D P
 rw [dirDist_eq_zero.mpr (hu.trans le_sup_right)] at e
 let X:=U⊔D
 have le:X⊓A⊔X⊓B≤X⊓P:=le_inf (sup_le inf_le_left inf_le_left)
  ((sup_le_sup inf_le_right inf_le_right).trans hp)
 have z:=size_mono le
 have h:=size_inf_add_size_sup (X⊓A) (X⊓B)
 rw [inf_inf_inf_comm,inf_idem] at h
 dsimp [X] at z h
 linarith only [e,z,h]
private lemma step_leak {Y D S T B R:L} (ys:Y≤S) (yt:Y≤T⊔B) (ts:T≤S)
  (ry:R≤Y) (rd:R≤D):
  dirDist Y D-dirDist (Y⊓T) D ≤
   (size (S⊓B)-size (T⊓B))-(size R-size (R⊓T)):=by
 have a:dirDist Y T≤dirDist (S⊓B) T:=by
  rw [dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub]
  refine sub_le_sub_right (size_mono (sup_le ?_ le_sup_right)) _
  rw [inf_sup_assoc_of_le _ ts,sup_comm]
  exact le_inf ys yt
 have b:dirDist R T≤dirDist (Y⊓D) T:=dirDist_mono (le_inf ry rd) le_rfl
 unfold dirDist at *
 rw [inf_right_comm,inf_eq_right.mpr ts] at a
 rw [inf_right_comm Y T D]
 linarith only [a,b]
end Lattice
private def leak (p r β:Profile) (v:ℝ) (a:Profile) (w:ℝ):=
 dirDist ((BSD.P2.H.tensorCut (T.kernel w p) (T.kernel v β)))
  (T.diag w v r⊔(BSD.P2.H.tensorCut (T.kernel w (p+a)) ⊤))
variable {a b β:Profile} (v:ℝ)
private lemma merge
  (hr:r.Regular F) (hp:p.Basic)
  (ha:a.Basic) (hb:b.Basic) (hab:a⊓b=0)
  {c:ℝ} (h:Bound (leak T p r β v a) (c*a.mu))
  (k:Bound (leak T p r β v b) (c*b.mu)):
  Bound (leak T p r β v (a+b)) (c*(a+b).mu):=by
 refine ((h.add k).add (Bound.lim ((cyl_delta T v hr hp (hp.add ha)).sub
  (cyl_delta T v hr (hp.add hb) (hp.add (ha.add hb)))))).mono ?_ ?_
 · intro w
   have e:p+(a+b)=(p+a)⊔(p+b):=by
    rw [← add_sup, ← inf_add_sup a b,hab,zero_add]
   unfold leak
   rw [e,T.kernel_sup w (hp.add ha).nonneg (hp.add hb).nonneg,inf_tensorCut]
   exact merge_leak _ _ _ _ _
    (sup_le
     (tensorCut_mono (T.kernel_antitone w hp.nonneg (le_add_of_nonneg_right ha.nonneg)) le_rfl)
     (tensorCut_mono (T.kernel_antitone w hp.nonneg (le_add_of_nonneg_right hb.nonneg)) le_rfl))
    (tensorCut_mono le_rfl le_top)
 · simp only [Profile.mu_add]; exact le_of_eq (by ring)
private lemma positive {a b c:ℝ} (hc:0≤c) (h:a-b≤c):
  a⁺ - b⁺ ≤ c:=by
 rw [sub_le_iff_le_add]
 exact sup_le (by linarith [le_posPart b]) (add_nonneg hc (posPart_nonneg b))
private lemma step
  (hr:r.Regular F) (hp:p.Basic) (hq:q.Basic) (pq:p≤q)
  {f n:Profile} (hf:f.Basic) (hn:n.Basic)
  (Y D:(w:ℝ) → Cut (T.obj w ⊗ T.obj v))
  (ys : ∀ w,Y w≤(BSD.P2.H.tensorCut (T.kernel w p) ⊤))
  (yt : ∀ w,Y w≤T.rect w v q f)
  (ry : ∀ w,T.diag w v r⊓(BSD.P2.H.tensorCut (T.kernel w p) (T.kernel v n))≤Y w)
  (big : ∀ w,T.diag w v r≤D w):
  Bound (fun w ↦ dirDist (Y w) (D w)-dirDist (Y w⊓(BSD.P2.H.tensorCut (T.kernel w q) ⊤)) (D w))
   ((q.mu-p.mu)*(v-f.mu)⁺ - (q.mu-p.mu)*(v-n.mu-r.mu)⁺):=by
 refine Bound.mono (Bound.lim ((tendsto_const_nhds (x:=(q.mu-p.mu)*(v-f.mu)⁺)).sub
  (size_delta T v hr hp hq hn))) (fun w ↦ ?_) le_rfl
 have qp:=T.kernel_antitone w hp.nonneg pq
 refine (step_leak (B:=(BSD.P2.H.tensorCut ⊤ (T.kernel v f))) (ys w) (yt w) (tensorCut_mono qp le_rfl)
  (ry w) (inf_le_left.trans (big w))).trans ?_
 rw [cylL, ← tensorCut_eq_inf, ← tensorCut_eq_inf,inf_assoc, ← tensorCut_inf_inf,
  inf_eq_right.mpr qp,inf_top_eq,size_tensorCut,size_tensorCut, ← sub_mul,
  T.size_kernel w hp.nonneg,T.size_kernel w hq.nonneg,T.size_kernel v hf.nonneg]
 exact sub_le_sub_right (mul_le_mul_of_nonneg_right
  (positive (sub_nonneg.mpr (Profile.mu_mono pq)) (le_of_eq (by ring))) (posPart_nonneg _)) _
private lemma test {f g:Profile} (w:ℝ) (hr:r.Lsc) (hp:p.Basic)
  (ha:a.Basic) (hf:f.Basic) (hg:g.Basic)
  (h : ∀ u:ℝ,0<u → r.TestPair (u•a) ((f-u•g)⁺))
  {s t:ℝ} (hs:s∈Icc (0:ℝ) 1) (ht:t∈Icc (0:ℝ) 1):
  T.diag w v r⊓(BSD.P2.H.tensorCut (T.kernel w (p+s•a)) (T.kernel v ((1-s)•g))) ≤
   T.rect w v (p+t•a) (f+(1-t)•g):=by
 rcases le_or_gt t s with e | e
 · exact inf_le_right.trans ((tensorCut_mono
    (T.kernel_antitone w (hp.add (ha.smul ht.1)).nonneg
     (add_le_add le_rfl (smul_le_smul_of_nonneg_right e ha.nonneg))) le_top).trans le_sup_left)
 have bg:((f-(t-s)•g)⁺).Basic:=
  ⟨posPart_nonneg _,(hf.compact.sub (hg.compact.smul _)).posPart⟩
 refine (T.diag_prior_le_rect w v hr (hp.add (ha.smul hs.1))
  (hg.smul (sub_nonneg.mpr hs.2)) (ha.smul (sub_nonneg.mpr e.le)) bg
  (h _ (sub_pos.mpr e))).trans ?_
 rw [add_assoc, ← add_smul,add_sub_cancel]
 apply sup_le_sup le_rfl
 apply tensorCut_mono le_rfl
 refine T.kernel_antitone v (hf.add (hg.smul (sub_nonneg.mpr ht.2))).nonneg ?_
 convert add_le_add (le_refl ((1-s)•g)) (le_posPart (f-(t-s)•g)) using 1
 apply Profile.ext; intro u
 simp only [Profile.add_apply,Profile.smul_apply,Profile.sub_apply]
 ring
private lemma cell {f g:Profile}
  (hr:r.Regular F) (hp:p.Basic) (ha:a.Basic) (hf:f.Basic) (hg:g.Basic)
  {ε:ℝ} (hε:0<ε)
  (mass:r.mu-ε<f.mu)
  (h : ∀ u:ℝ,0<u → r.TestPair (u•a) ((f-u•g)⁺)):
  Bound (leak T p r (f+g) v a) (ε*a.mu):=by
 let δ:=(f.mu-(r.mu-ε))/(g.mu+1)
 have pos:0<g.mu+1:=by linarith [Profile.mu_nonneg hg.nonneg]
 have hd:0<δ:=div_pos (sub_pos.mpr mass) pos
 let Z (w:ℝ) := ⨅ t, ⨅ (_:t∈Icc (0:ℝ) 1),
  T.rect w v (p+t•a) (f+(1-t)•g)
 let Y (s:ℝ) w:=Z w⊓(BSD.P2.H.tensorCut (T.kernel w (p+s•a)) ⊤)
 let D w:=T.diag w v r⊔(BSD.P2.H.tensorCut (T.kernel w (p+a)) ⊤)
 refine Bound.mono (Bound.ticks (x:=fun s w ↦ dirDist (Y s w) (D w)) hd ?_) ?_ le_rfl
 · intro s t hs st ht short
   have hs1:s∈Icc (0:ℝ) 1:=⟨hs,st.le.trans ht⟩
   have ht1:t∈Icc (0:ℝ) 1:=⟨hs.trans st.le,ht⟩
   have pq:p+s•a≤p+t•a:= add_le_add le_rfl (smul_le_smul_of_nonneg_right st.le ha.nonneg)

   have ps:=hp.add (ha.smul hs)
   have pt:=hp.add (ha.smul ht1.1)
   refine (step T v hr ps pt pq (hf.add (hg.smul (sub_nonneg.mpr ht)))
    (hg.smul (sub_nonneg.mpr hs1.2)) (Y s) D (fun _ ↦ inf_le_right)
    (fun _ ↦ inf_le_left.trans (iInf_le_of_le t (iInf_le _ ht1)))
    (fun w ↦ le_inf (le_iInf₂ fun _ hu ↦ test T v w hr.lsc hp ha hf hg h hs1 hu)
     (inf_le_right.trans (tensorCut_mono le_rfl le_top)))
    (fun _ ↦ le_sup_left)).mono ?_ ?_
   · intro w; dsimp only [Y]
     rw [inf_assoc,inf_eq_right.mpr
      (tensorCut_mono (T.kernel_antitone w ps.nonneg pq) le_rfl)]
   · rw [← mul_sub]
     calc
      _≤((p+t•a).mu-(p+s•a).mu)*ε:=by
       apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (Profile.mu_mono pq))
       apply positive hε.le
       simp only [Profile.mu_add,Profile.mu_smul]
       linarith only [(le_div_iff₀ pos).mp short,st]
      _=_:=by simp only [Profile.mu_add,Profile.mu_smul]; ring
 · intro w
   have endpt:Y 1 w≤D w:=by
    dsimp only [Y,D]; rw [one_smul]; exact inf_le_right.trans le_sup_right
   rw [dirDist_eq_zero.mpr endpt,sub_zero]
   dsimp only [Y]
   rw [zero_smul,add_zero]
   refine dirDist_mono (le_inf (le_iInf₂ fun t ht ↦ ?_) (tensorCut_mono le_rfl le_top)) le_rfl
   refine le_trans (tensorCut_mono le_top ?_) le_sup_right
   exact T.kernel_antitone v (hf.add (hg.smul (sub_nonneg.mpr ht.2))).nonneg
    (add_le_add le_rfl (smul_le_of_le_one_left hg.nonneg (sub_le_self _ ht.1)))
private lemma lower
  (hp:p.Basic) (hb:b.Basic) (hr:r.Regular F) (hβ:β.Basic)
  (cover : ∀ x y:TimeAxis,0<b x → 0<r (y*x⁻¹) →
   x.R*b x+y.R*r (y*x⁻¹)≤y.R*β y):
  Tendsto (fun w ↦ dirDist ((BSD.P2.H.tensorCut (T.kernel w p) (T.kernel v β)))
   (T.diag w v r⊔(BSD.P2.H.tensorCut (T.kernel w (p+b)) ⊤))) atTop (𝓝 0):=by
 refine tendsto_order.2 ⟨fun _ h ↦ Eventually.of_forall fun _ ↦
  h.trans_le (dirDist_nonneg ..),fun d hd ↦ ?_⟩
 have pos:0<b.mu+1:=by linarith [Profile.mu_nonneg hb.nonneg]
 let ε:=d/(b.mu+1)
 have he:0<ε:=div_pos hd pos
 have lt:ε*b.mu<d:=by
  linarith only [show ε*(b.mu+1)=d from div_mul_cancel₀ _ pos.ne',he]
 obtain ⟨c,hc,cd⟩:=exists_between lt
 suffices Bound (leak T p r β v b) (ε*b.mu) from
  (this c hc).mono fun w hw ↦ hw.trans_lt cd
 refine Profile.comparison_induction hb hr.lsc hβ cover he
  (fun a ↦ Bound (leak T p r β v a) (ε*a.mu)) ?_ ?_ (fun _ _ ha hb' hab ↦
   merge T v hr hp ha hb' hab)
 · intro s hs
   rw [Profile.mu_zero,mul_zero] at hs
   refine Eventually.of_forall fun w ↦ LE.le.trans (le_of_eq ?_) hs.le
   rw [leak,add_zero]
   exact dirDist_eq_zero.mpr ((tensorCut_mono le_rfl le_top).trans le_sup_right)
 · rintro a f g ha hf hg rfl
   exact cell T v hr hp ha hf hg he
end BSD.P2.Tape.Compare
end
noncomputable section
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.Compare
open H SharedCat
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good] {F:Level}
variable {p q a b r α β:Profile}
private lemma rat (w:ℝ) (hp:p.Regular F):Rational (T.kernel w p):=
 T.rational_kernel hp.nonneg hp.compact hp.bv
section Lattice
variable {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
 {P Q D Z U:L} (pq:Q≤P) (lo:Q≤Z) (sec:D⊓P≤Z)
include pq lo sec
private lemma lower_err (up:U≤P):
  dirDist U Z≤dirDist U (D⊔Q):=by
 have h:(D⊔Q)⊓P≤Z:=by
  rw [sup_comm,sup_inf_assoc_of_le _ pq]
  exact sup_le lo sec
 unfold dirDist
 refine sub_le_sub_left (size_mono (le_inf inf_le_left (le_trans ?_ h))) _
 exact le_inf inf_le_right (inf_le_left.trans up)
private lemma upper_err {c:ℝ} (rank:size Z=size Q+c)
  (qu:Q≤U) (du:D⊓P≤U):
  dirDist Z U≤c-(size (D⊓P)-size (D⊓Q)):=by
 have h:=size_inf_add_size_sup (D⊓P) Q
 rw [inf_assoc,inf_eq_right.mpr pq] at h
 unfold dirDist
 linarith only [rank,h,size_mono (le_inf (sup_le sec lo) (sup_le du qu))]
end Lattice
private lemma pull_rect {w u:ℝ} (v:ℝ)
  (hp:p.Regular F) (hα:α.Regular F) (i:Nat.Primes) (e:w≤u):
  pullCut (T.radix i w u ▷ T.obj v) (T.rect u v p α)=T.rect w v p α:=by
 let f:=(sat (T.kernel u p)).proj
 let g:=(sat (T.kernel v α)).proj
 have f0:pullCut f ⊥=T.kernel u p:=by unfold f; rw [pullCut_proj_bot,(rat T _ hp).liftCut_sat]
 have g0:pullCut g ⊥=T.kernel v α:=by unfold g; rw [pullCut_proj_bot,(rat T _ hα).liftCut_sat]
 have eq:T.rect u v p α=pullCut (f ⊗ₘ g) ⊥:=by
  rw [pullCut_tensor_bot,f0,g0]; rfl
 rw [eq, ← pullCut_comp, ← tensorHom_id,tensorHom_comp_tensorHom,Category.id_comp,
  pullCut_tensor_bot,pullCut_comp,f0,g0,T.pull_radix_kernel _ e hp.nonneg]
 rfl
private lemma ok {w:ℝ} (v:ℝ)
  (hp:p.Regular F) (hq:q.Regular F) (hr:r.Regular F)
  (pq:p≤q) (hw:q.mu<w):
  T.InducedOK F w p q (T.kernel v r):=
 (T.core_kernel v hr.nonneg hr.atLevel).inducedOK (rat T _ hr) hp hq pq hw
private lemma induced_lower {w:ℝ} (v:ℝ)
  (hp:p.Regular F) (hb:b.Regular F) (hr:r.Regular F) (hβ:β.Regular F)
  (hw:(p+b).mu<w)
  (hl : ∀ x y:TimeAxis,0<b x → 0<r (y*x⁻¹) →
   x.R*b x+y.R*r (y*x⁻¹)≤y.R*β y):
  (BSD.P2.H.tensorCut (T.kernel w p) (T.kernel v β))≤T.induced w p (p+b) (T.kernel v r):=by
 refine dirDist_eq_zero.mp (le_antisymm (ge_of_tendsto
  (lower T v hp.basic hb.basic hr hβ.basic hl) ?_) (dirDist_nonneg ..))
 have pq:p≤p+b:=le_add_of_nonneg_right hb.nonneg
 filter_upwards [eventually_ge_atTop w] with u hu
 let i:Nat.Primes:=⟨2,Nat.prime_two⟩
 have:=T.mono_radix i hu
 have k:=ok T v hp (hp.add hb) hr pq (hw.trans_le hu)
 rw [← (ok T v hp (hp.add hb) hr pq hw).pull_radix i hu,
  ← T.pull_radix_kernel i hu hp.nonneg, ← pullCut_whiskerRight_mono]
 exact (dirDist_pullCut_le ..).trans (lower_err
  (tensorCut_mono (T.kernel_antitone u hp.nonneg pq) le_rfl)
  k.lo k.sections (tensorCut_mono le_rfl le_top))
private lemma induced_upper {w:ℝ} (v:ℝ)
  (hp:p.Regular F) (ha:a.Regular F) (hq:q.Regular F)
  (hr:r.Regular F) (hα:α.Regular F)
  (aq:p+a≤q) (hw:q.mu<w) (hu:r.TestPair a α):
  T.induced w p q (T.kernel v r)≤T.rect w v (p+a) α:=by
 have pq:p≤q:=(le_add_of_nonneg_right ha.nonneg).trans aq
 have lim:=(cyl_delta T v hr hp.basic hq.basic).const_sub ((q.mu-p.mu)*size (T.kernel v r))
 rw [sub_self] at lim
 refine dirDist_eq_zero.mp (le_antisymm (ge_of_tendsto lim ?_) (dirDist_nonneg ..))
 filter_upwards [eventually_ge_atTop w] with u e
 let i:Nat.Primes:=⟨2,Nat.prime_two⟩
 have k:=ok T v hp hq hr pq (hw.trans_le e)
 rw [← (ok T v hp hq hr pq hw).pull_radix i e,
  ← pull_rect T v (hp.add ha) hα i e]
 refine (dirDist_pullCut_le ..).trans (upper_err
  (tensorCut_mono (T.kernel_antitone u hp.nonneg pq) le_rfl)
  k.lo k.sections k.rank
  ((tensorCut_mono (T.kernel_antitone u (hp.add ha).nonneg aq) le_rfl).trans le_sup_left)
  ?_)
 simpa only [T.kernel_zero,zero_add] using! T.diag_prior_le_rect u v hr.lsc hp.basic
  .zero ha.basic hα.basic hu
private lemma sat_upper {w v:ℝ} (hp:p.Regular F) (hq:q.Regular F)
  {z:Cut (T.obj w ⊗ T.obj v)} (hz:Rational z) (e:z≤T.rect w v p q):
  sat z≤(Subobject.tensor (sat (T.kernel w p)) ⊤)⊔(Subobject.tensor ⊤ (sat (T.kernel v q))):=by
 rw [← (rat T w hp).sat_sup_tensor (rat T v hq)]
 exact hz.sat_mono (((rat T w hp).tensor (rational_top _)).sup
  ((rational_top _).tensor (rat T v hq))) e
lemma wild_comparison {w:ℝ} (v:ℝ)
  (hp:p.Regular F) (ha:a.Regular F) (hb:b.Regular F) (hr:r.Regular F)
  (hα:α.Regular F) (hβ:β.Regular F)
  (hw:(p+a+b).mu<w) (hu:r.TestPair a α)
  (hl : ∀ x y:TimeAxis,0<b x → 0<r (y*x⁻¹) →
   x.R*b x+y.R*r (y*x⁻¹)≤y.R*β y):
  (Subobject.tensor (sat (T.kernel w p)) (sat (T.kernel v β))) ≤
   (Subobject.tensor (sat (T.kernel w (p+a))) ⊤)⊔(Subobject.tensor (sat (T.kernel w (p+b))) ⊤) ⊔
   (Subobject.tensor (sat (T.kernel w p)) (sat (T.kernel v α))):=by
 have pb:p≤p+b:=le_add_of_nonneg_right hb.nonneg
 have pa:p≤p+a:=le_add_of_nonneg_right ha.nonneg
 have bq:p+b≤p+a+b:=add_le_add pa le_rfl
 have aq:p+a≤p+a+b:=le_add_of_nonneg_right hb.nonneg
 have wb:=(Profile.mu_mono bq).trans_lt hw
 have k:=ok T v hp ((hp.add ha).add hb) hr (pb.trans bq) hw
 rw [← (rat T w hp).sat_tensor (rat T v hβ)]
 refine (((rat T w hp).tensor (rat T v hβ)).sat_mono
  (ok T v hp (hp.add hb) hr pb wb).rational
  (induced_lower T v hp hb hr hβ wb hl)).trans ?_
 rw [k.join (hp.add hb) pb bq,cylL,(rat T _ (hp.add hb)).sat_tensor_top]
 refine sup_le ?_ (le_sup_right.trans le_sup_left)
 have u:=sat_upper T (hp.add ha) hα k.rational
  (induced_upper T v hp ha ((hp.add ha).add hb) hr hα aq hw hu)
 have z:=k.rational.sat_mono ((rat T w hp).tensor (rational_top _)) k.hi
 rw [(rat T w hp).sat_tensor_top] at z
 have i:=(rat T w (hp.add ha)).sat_mono (rat T w hp) (T.kernel_antitone w hp.nonneg pa)
 refine (le_inf u z).trans ?_
 rw [sup_inf_assoc_of_le _ (Subobject.tensor_mono i le_rfl),inf_comm,
  ← (rat T w hp).saturated.tensor_eq_inf]
 exact sup_le_sup le_sup_left le_rfl
private lemma contact_limit {v:ℝ}
  (ha:a.Regular F) (hb:b.Regular F) (hab:a⊓b=0) (hv:(a+b).mu<v):
  Tendsto (fun w ↦ P2.H.mass (T.obj w ⊗ T.obj v)-size (T.diag w v a⊔T.diag w v b))
   atTop (𝓝 (a.contact b)):=by
 have lim {p:Profile} (hp:p.Regular F) (e:p≤a+b):=
  T.limit_size_diag hp.nonneg hp.compact hp.bv ((Profile.mu_mono e).trans_lt hv)
 have vp:=(Profile.mu_nonneg (ha.add hb).nonneg).trans_lt hv
 have h:=((lim ha (le_add_of_nonneg_right hb.nonneg)).add
  (lim hb (le_add_of_nonneg_left ha.nonneg))).sub (lim (ha.add hb) le_rfl)
 rw [show a.contact b=a.energy+b.energy-(a+b).energy+(a.mu*b.nu+b.mu*a.nu)
  by rw [Profile.contact,Profile.cross]; ring]
 refine (h.add_const _).congr' ?_
 have eq:a⊔b=a+b:=by rw [← inf_add_sup a b,hab,zero_add]
 filter_upwards [eventually_ge_atTop 0] with w hw
 have k:=size_inf_add_size_sup (T.diag w v a) (T.diag w v b)
 rw [← T.diag_sup w v ha.nonneg hb.nonneg,eq] at k
 rw [mass_tensor,T.mass_obj,T.mass_obj,posPart_eq_self.mpr hw,posPart_eq_self.mpr vp.le,
  Profile.mu_add,Profile.nu_add]
 linarith only [k]
lemma wild_pressure {v:ℝ}
  (ha:a.Regular F) (hb:b.Regular F) (hab:a⊓b=0) (hv:(a+b).mu<v)
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ w:ℝ in atTop, ∃ L:Subobject (T.obj w ⊗ T.obj v),
   Saturated L∧P2.H.mass (T.obj w ⊗ T.obj v)-size (liftCut L)<a.contact b+ε ∧
   ∀ f u t:Profile,f.Regular F → u.Regular F → t.Regular F →
    a.TestPair f u → b.TestPair f t →
    L≤(Subobject.tensor (sat (T.kernel w f)) ⊤)⊔(Subobject.tensor ⊤ (sat (T.kernel v u)))⊔(Subobject.tensor ⊤ (sat (T.kernel v t))):=by
 filter_upwards [(contact_limit T ha hb hab hv).eventually
  (gt_mem_nhds (lt_add_of_pos_right _ hε))] with w hw
 have x:=T.clear_diag w v ha.nonneg
 have y:=T.clear_diag w v hb.nonneg
 have z:=(x.sup y).rational
 refine ⟨_,z.saturated, ?_, ?_⟩
 · rw [z.liftCut_sat]
   exact hw
 intro f u t hf hu ht hau hbt
 rw [x.sat_sup y]
 exact sup_le
  ((sat_upper T hf hu x.rational
   (T.diag_le_rect w v ha.lsc hf.basic hu.basic hau)).trans le_sup_left)
  ((sat_upper T hf ht y.rational
   (T.diag_le_rect w v hb.lsc hf.basic ht.basic hbt)).trans (sup_le_sup le_sup_left le_rfl))
end BSD.P2.Tape.Compare
end
end CurveBSD
end
noncomputable section
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable [Shifts A]
def Weave (T:Tape A) (w:ℝ) (L:Subobject X) (B:Cut (T.obj w ⊗ X)):Prop:=
 ∀ᶠ F:Level in atTop, ∃ (s:Cut X) (K:Finset (Knot F X)),
  T.Core F s∧Rational s∧L=sat s⊓patch K 1∧B=T.Γ w s⊓T.braid K w
variable {T:Tape A}
lemma Core.weave {s:Cut X} (hs:T.Core F s) (rs:Rational s) (w:ℝ):
  T.Weave w (sat s) (T.Γ w s):=by
 filter_upwards [eventually_ge_atTop F] with E h
 exact ⟨s, ∅, hs.mono h,rs,by simp⟩
variable [H.Good A] [T.Good] [Neutral X] [Neutral Y]
 {w:ℝ} {L:Subobject X} {B:Cut (T.obj w ⊗ X)}
lemma Weave.rank [T.Detection] (h:T.Weave w L B):size B=H0 (L:A.C) w:=by
 obtain ⟨F,s,K,hs,rs,rfl,rfl⟩:=Eventually.exists h
 exact hs.size_braid rs K w
lemma Weave.inf {L' B'} (h:T.Weave w L B) (k:T.Weave w L' B'):
  T.Weave w (L⊓L') (B⊓B'):=by
 classical
 filter_upwards [h,k] with F h k
 obtain ⟨s,K,hs,rs,rfl,rfl⟩:=h
 obtain ⟨t,K',ht,rt,rfl,rfl⟩:=k
 refine ⟨s⊓t,K∪K',hs.inf ht,rs.inf rt, ?_, ?_⟩
 · rw [rs.sat_inf rt,patch_union]
   ac_rfl
 · rw [hs.Γ_inf ht,braid_union]
   ac_rfl
lemma Weave.pull (h:T.Weave w L B) (j:Y ⟶ X):
  T.Weave w (L.pull j) (pullCut (_ ◁ j) B):=by
 classical
 filter_upwards [h] with F h
 obtain ⟨s,K,hs,rs,rfl,rfl⟩:=h
 refine ⟨_,K.image (Knot.pre j),hs.pull j,rs.pull j, ?_, ?_⟩
 · rw [rs.sat_pull,patch_pre,Subobject.pull_inf]
 · rw [hs.Γ_pull,braid_pre,pullCut_inf]
private lemma induct_places {P:Pole} (hp:P.IsPin) (p:0≤P) (h:P.AtLevel F)
  (R:Pole → Prop) (zero:R 0)
  (place : ∀ (v:Place F) (s:ℝ),0<s → R (s•(Cell.place F v).pole))
  (plus : ∀ U V:Pole,U.IsPin → V.IsPin → 0≤U → 0≤V → U⊓V=0 →
   R U → R V → R (U+V)):
  R P:=by
 classical
 rw [← hp.pin_eq,h.pin_eq_ofPlaces]
 let f (v:Place F):=P.down F v•(Cell.place F v).pole
 have pos (v:Place F):0≤f v:=smul_nonneg (Pole.down_nonneg p v) (Cell.pole_nonneg _)
 have pin (v:Place F):(f v).IsPin:=(Cell.isPin_place F v).smul _
 suffices ∀ S:Finset (Place F),R (∑ v∈S,f v) from this _
 intro S
 induction S using Finset.induction with
 | empty => simpa
 | @insert v S hv ih =>
   rw [Finset.sum_insert hv]
   refine plus _ _ (pin v) (.sum fun _ _ => pin _) (pos v)
    (Finset.sum_nonneg (fun _ _ => pos _)) (le_antisymm ?_
     (le_inf (pos v) (Finset.sum_nonneg fun _ _ => pos _))) ?_ ih
   · rintro (x|y)
     · by_cases g:x.res F=v
       · apply inf_le_of_right_le
         rw [Pole.sum_apply,Finset.sum_eq_zero]; exact le_refl 0
         intro w hw
         have:v≠w:=by aesop
         simp [f,g,this]
       · apply inf_le_of_left_le
         simp [f,g]
     · exact inf_le_of_left_le (pin v y).le
   · rcases (Pole.down_nonneg p v).eq_or_lt with eq | lt
     · simpa [f, ← eq]
     · exact place v _ lt
variable (T)
lemma weave_pin' (w:ℝ) (X:A.C) [Neutral X] {P:Pole} (p:0≤P) (hp:P.IsPin):
  T.Weave w ((A.depth P).down X) (cylL (T.cut w P) X):=by
 classical
 obtain ⟨E,h⟩:=P.exists_atLevel
 filter_upwards [eventually_ge_atTop E] with F hf
 suffices ∃ K:Finset (Knot F X),(A.depth P).down X=patch K 1 ∧
   cylL (T.cut w P) X=T.braid K w by
  obtain ⟨K,h₁,h₂⟩:=this
  refine ⟨⊤,K,T.core_top F,rational_top _, ?_⟩
  simp [h₁,h₂,T.Γ_of_clear (clear_top X),cylR]
 refine induct_places hp p (h.mono hf) (fun Q => ∃ K:Finset (Knot F X),
  (A.depth Q).down X=patch K 1∧cylL (T.cut w Q) X=T.braid K w) ?_ ?_ ?_
 · exact ⟨∅, by simp [cylL]⟩
 · intro v s hs
   refine ⟨{⟨X,inferInstance,𝟙 X,v,s,hs⟩}, ?_⟩
   simp [A.depth_place F v hs.le,patch,braid,Knot.pin,Knot.place,wind_one]
 · rintro U V hu hv u v dis ⟨K,hk,bk⟩ ⟨L,hl,bl⟩
   refine ⟨K∪L, ?_⟩
   have e:U+V=U⊔V:=by rw [← inf_add_sup,dis,zero_add]
   rw [patch_union,braid_union,A.depth_add u hu v hv,
    (A.depth_coprm u hu v hv dis).down_inf,hk,hl,e,T.cut_sup _ u v,
    cylL,inf_tensorCut, ← bk, ← bl]
   exact ⟨rfl,rfl⟩
lemma weave_pin (w a:ℝ) {P:Pole} (p:0≤P) (hp:P.IsPin):
  T.Weave w ((A.depth P).down (T.obj a)) (cylL (T.cut w P) (T.obj a)):=
 T.weave_pin' w _ p hp
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2
open SharedCat H
variable {A:Arith}
variable {F:Level}
namespace Rx
structure Mixed (F:Level) (P:Rx):Prop where
 nonneg:0≤P
 pinned:P.Pinned
 reg:P.seam.Regular F
variable {P Q:Rx}
lemma Reg.mixed (h:P.Reg F):P.Mixed F:=
 ⟨h.nonneg,⟨h.pin,by simp [h.y]⟩,h.reg⟩
namespace Mixed
lemma x (h:P.Mixed F):0≤P.x:=h.nonneg.2.1
lemma y (h:P.Mixed F):0≤P.y:=h.nonneg.2.2
lemma ofSeam {p:Profile} (h:p.Regular F):(ofSeam p).Mixed F:=
 (Reg.ofSeam h).mixed
lemma add (h:P.Mixed F) (k:Q.Mixed F):(P+Q).Mixed F:=
 ⟨add_nonneg h.nonneg k.nonneg,h.pinned.add k.pinned,h.reg.add k.reg⟩
lemma inf (h:P.Mixed F) (k:Q.Mixed F):(P⊓Q).Mixed F:=
 ⟨le_inf h.nonneg k.nonneg,h.pinned.inf k.pinned,h.reg.inf k.reg⟩
lemma sup (h:P.Mixed F) (k:Q.Mixed F):(P⊔Q).Mixed F:=
 ⟨h.nonneg.trans le_sup_left,h.pinned.sup k.pinned,h.reg.sup k.reg⟩
lemma transpose (h:P.Mixed F):P.transpose.Mixed F:=
 ⟨(transpose_nonneg _).mpr h.nonneg,h.pinned.transpose,h.reg.transpose⟩
end Mixed
end Rx
namespace Tape
variable (T:Tape A) {P Q:Rx} {w v:ℝ}
def latCut (w:ℝ) (P:Rx):Cut (T.obj w):=
 T.kernel w P.seam⊓T.cut w P.x
def lat [Shifts A] (w:ℝ) (P:Rx):Subobject (T.obj w):=
 (A.depth P.y).onSub (sat (T.latCut w P))
def pairCut (a b:ℝ) (P:Rx):Cut (T.obj b ⊗ T.obj a):=
 T.diag b a P.seam⊓((BSD.P2.H.tensorCut (T.cut b P.y) (T.cut a P.x)))
section Base
variable [T.Base]
@[simp] theorem latCut_zero (w:ℝ):T.latCut w 0=⊤:=by simp [latCut]
@[simp] theorem latCut_ofSeam (w:ℝ) (x:Profile):
  T.latCut w (Rx.ofSeam x)=T.kernel w x:=by simp [latCut]
@[simp] theorem latCut_ofX (w:ℝ) (x:Pole):
  T.latCut w (Rx.ofX x)=T.cut w x:=by simp [latCut]
lemma latCut_sup (w:ℝ) (h:0≤P) (k:0≤Q):
  T.latCut w (P⊔Q)=T.latCut w P⊓T.latCut w Q:=by
 rw [Rx.nonneg_iff] at h k
 simp only [latCut,Rx.seam_sup,Rx.x_sup,T.kernel_sup w h.1 k.1,T.cut_sup w h.2.1 k.2.1]
 ac_rfl
lemma latCut_antitone (w:ℝ) (h:0≤P) (le:P≤Q):
  T.latCut w Q≤T.latCut w P:=
 inf_le_inf (T.kernel_antitone w h.1 le.1) (T.cut_antitone w h.2.1 le.2.1)
variable [Shifts A]
@[simp] theorem lat_zero (w:ℝ):T.lat w 0=⊤:=by simp [lat]
@[simp] theorem lat_ofSeam (w:ℝ) (x:Profile):
  T.lat w (Rx.ofSeam x)=sat (T.kernel w x):=by simp [lat]
@[simp] theorem lat_ofX (w:ℝ) (x:Pole):
  T.lat w (Rx.ofX x)=sat (T.cut w x):=by simp [lat]
end Base
section Lattice
variable [Shifts A]
lemma lat_reg (w:ℝ) (h:P.Reg F):
  T.lat w P=sat (T.latCut w P):=by simp [lat,h.y]
lemma saturated_lat [T.Base] (w:ℝ) (h:P.Reg F):
  Saturated (T.lat w P):=
 (T.lat_reg w h).symm ▸ saturated_sat _
lemma lat_eq [T.Base] (w:ℝ) (P:Rx):
  T.lat w P=(A.depth P.y).down (T.obj w)⊓sat (T.latCut w P):=
 Depth.onSub_of_saturated _ _ (saturated_sat _)
variable [H.Good A] [T.Good]
lemma rational_latCut (w:ℝ) (h:P.Mixed F):Rational (T.latCut w P):=
 (T.rational_kernel h.reg.nonneg h.reg.compact h.reg.bv).inf (T.rational_cut _ h.x)
lemma liftCut_lat (w:ℝ) (h:P.Mixed F):liftCut (T.lat w P)=T.latCut w P:=by
 rw [lat,Depth.liftCut_onSub,(T.rational_latCut w h).liftCut_sat]
lemma lat_sup (w:ℝ) (h:P.Mixed F) (k:Q.Mixed F):
  T.lat w (P⊔Q)=T.lat w P⊓T.lat w Q:=by
 rw [T.lat_eq,T.lat_eq,T.lat_eq,T.latCut_sup w h.nonneg k.nonneg,
  (T.rational_latCut w h).sat_inf (T.rational_latCut w k),Rx.y_sup]
 rw [Depth.down_eq,A.depth_sup h.y h.pinned.y k.y k.pinned.y,
  Subobject.fmap_inf,Subobject.push_inf, ← Depth.down_eq, ← Depth.down_eq]
 ac_rfl
lemma lat_antitone (w:ℝ) (h:P.Mixed F) (k:Q.Mixed F) (le:P≤Q):
  T.lat w Q≤T.lat w P:=by
 rw [← inf_eq_right, ← T.lat_sup w h k,sup_eq_right.mpr le]
end Lattice
variable [Shifts A] [H.Good A] [T.Good]
section Pair
omit [H.Good A] in
@[simp] theorem pairCut_ofSeam (a b:ℝ) (p:Profile):
  T.pairCut a b (Rx.ofSeam p)=T.diag b a p:=by simp [pairCut]
lemma transpose_pairCut (h:P.Mixed F) (a b:ℝ):
  pushCut (β_ _ _).hom (T.pairCut a b P)=T.pairCut b a P.transpose:=by
 unfold pairCut
 rw [pushCut_inf,pushCut_braiding,T.transpose_diag _ _ h.reg.lsc]
 rfl
lemma size_pairCut_transpose (h:P.Mixed F) (a b:ℝ):
  size (T.pairCut b a P.transpose)=size (T.pairCut a b P):=by
 rw [← T.transpose_pairCut h,size_pushCut_mono]
lemma weave_pairCut (h:P.Mixed F) (a b:ℝ):
  T.Weave b (T.lat a P) (T.pairCut a b P):=by
 have x:=T.clear_cut_pin a h.x h.pinned.x
 have u:=T.core_kernel a h.reg.nonneg h.reg.atLevel
 have v:=T.core_clear F x
 have e:T.pairCut a b P =
   cylL (T.cut b P.y) (T.obj a)⊓T.Γ b (T.latCut a P):=by
  rw [pairCut,latCut,u.Γ_inf v,T.Γ_of_clear x,inf_left_comm,cylL,
   cylR, ← tensorCut_inf_inf,inf_top_eq,top_inf_eq]
  rfl
 rw [e,T.lat_eq]
 exact (T.weave_pin b a h.y h.pinned.y).inf
  ((u.inf v).weave (T.rational_latCut a h) b)
variable [T.Detection]
lemma size_pairCut (h:P.Mixed F) (a b:ℝ):
  size (T.pairCut a b P)=H0 (T.lat a P:A.C) b:=
 (T.weave_pairCut h a b).rank
lemma size_pairCut_unshift (h:P.Mixed F) (a b:ℝ):
  size (T.pairCut a b P) =
   H0 (sat (T.latCut a P):A.C) (b-P.y.width):=by
 rw [T.size_pairCut h,lat,Depth.H0_onSub,A.depth_cost h.y h.pinned.y]
end Pair
variable [T.Detection]
lemma H0_latCut (h:P.Mixed F) (a b:ℝ):
  H0 (sat (T.latCut a P):A.C) b =
   H0 (sat (T.kernel (a-P.x.width) P.seam):A.C) b:=by
 let R:Rx:=⟨P.seam,P.x,0⟩
 have k:R.Mixed F:=⟨⟨h.reg.nonneg,h.x,le_rfl⟩,
  ⟨h.pinned.x,fun _ => rfl⟩,h.reg⟩
 have u:=T.size_pairCut_transpose k a b
 have v:=T.size_pairCut_transpose (.ofSeam h.reg) (a-P.x.width) b
 rw [T.size_pairCut_unshift k.transpose,T.size_pairCut_unshift k,
  show R.y=0 from rfl,Pole.width_zero,sub_zero] at u
 rw [T.size_pairCut_unshift (.transpose (.ofSeam h.reg)),
  T.size_pairCut_unshift (.ofSeam h.reg),Rx.y_transpose,Rx.x_ofSeam,
  Rx.y_ofSeam,Pole.width_zero,sub_zero,sub_zero,T.latCut_ofSeam] at v
 exact u.symm.trans v
lemma sigma_latCut (h:P.Mixed F) (a:ℝ):
  sigma (sat (T.latCut a P):A.C) =
   sigma (sat (T.kernel (a-P.x.width) P.seam):A.C):=
 sigma_eq_of_H0_eq (T.H0_latCut h a)
lemma size_latCut (w:ℝ) (h:P.Mixed F):
  size (T.latCut w P)=(w-P.mu)⁺ := by
 rw [← (T.rational_latCut w h).liftCut_sat,size_liftCut, ← sigma_univ,
  T.sigma_latCut h,sigma_univ, ← size_liftCut,
  (T.rational_kernel h.reg.nonneg h.reg.compact h.reg.bv).liftCut_sat,
  T.size_kernel _ h.reg.nonneg,sub_sub,Rx.mu,add_comm]
lemma size_latCut_of_le (h:P.Mixed F) (hw:P.mu≤w):
  size (T.latCut w P)=w-P.mu:=by
 rw [T.size_latCut _ h,posPart_eq_self.mpr (sub_nonneg.mpr hw)]
lemma cutDeg_latCut (h:P.Mixed F) (a:ℝ):
  cutDeg (T.latCut a P)=cutDeg (T.kernel (a-P.x.width) P.seam):=by
 change deg _=deg _
 rw [deg_eq_integral,deg_eq_integral,T.sigma_latCut h]
lemma subdeg_lat (h:P.Mixed F) (hw:P.mu<w):
  subdeg (T.lat w P)=P.predLen w 0:=by
 rw [lat,Depth.subdeg_onSub, ← size_liftCut,(T.rational_latCut _ h).liftCut_sat,
  T.size_latCut_of_le h hw.le,A.depth_cost h.y h.pinned.y]
 change cutDeg _-_=_
 have ha:P.seam.mu<w-P.x.width:=lt_sub_iff_add_lt.mpr hw
 rw [T.cutDeg_latCut h, ← neg_neg (cutDeg _),
  T.cutDeg_kernel h.reg.nonneg h.reg.compact h.reg.bv ha,
  Rx.predLen,Rx.mu,Rx.nu]
 ring
lemma latCut_inf (h:P.Mixed F) (k:Q.Mixed F) (hw:(P⊔Q).mu≤w):
  T.latCut w (P⊓Q)=T.latCut w P⊔T.latCut w Q:=by
 have hw₁:P.mu≤w:=(Rx.mu_mono le_sup_left).trans hw
 have hw₂:Q.mu≤w:=(Rx.mu_mono le_sup_right).trans hw
 symm
 refine eq_of_le_of_size_eq (sup_le (T.latCut_antitone w (h.inf k).nonneg inf_le_left)
  (T.latCut_antitone w (h.inf k).nonneg inf_le_right)) ?_
 have hsize:=size_inf_add_size_sup (T.latCut w P) (T.latCut w Q)
 rw [← T.latCut_sup w h.nonneg k.nonneg,T.size_latCut_of_le (h.sup k) hw,
  T.size_latCut_of_le h hw₁,T.size_latCut_of_le k hw₂] at hsize
 rw [T.size_latCut_of_le (h.inf k) ((Rx.mu_mono inf_le_left).trans hw₁)]
 have hmu:=congrArg Rx.mu (inf_add_sup P Q)
 rw [Rx.mu_add,Rx.mu_add] at hmu
 linarith
variable {D:Rx}
lemma lat_contact (hd:D.Mixed F) (h:P.Mixed F) (k:Q.Mixed F)
  (disj:P⊓Q=0) (hw:(D+P+Q).mu<w):
  liftCut (T.lat w (D+P)⊔T.lat w (D+Q))=T.latCut w D ∧
   subdeg (T.lat w D)-subdeg (T.lat w (D+P)⊔T.lat w (D+Q))=P.contact Q:=by
 have join:(D+P)⊔(D+Q)=D+P+Q:=by
  rw [← add_sup,add_assoc, ← inf_add_sup P Q,disj,zero_add]
 have meet:(D+P)⊓(D+Q)=D:=by rw [← add_inf,disj,add_zero]
 rw [liftCut_sup,T.liftCut_lat w (hd.add h),T.liftCut_lat w (hd.add k)]
 have hw':=hw
 rw [← join] at hw'
 constructor
 · rw [← T.latCut_inf (hd.add h) (hd.add k) hw'.le,meet]
 · have hw₁:=(Rx.mu_mono le_sup_left).trans_lt hw'
   have hw₂:=(Rx.mu_mono le_sup_right).trans_lt hw'
   have hw₀:=(Rx.mu_mono (le_add_of_nonneg_right h.nonneg)).trans_lt hw₁
   rw [T.subdeg_lat hd hw₀,
    eq_sub_of_add_eq (subdeg_modular _ _), ← T.lat_sup w (hd.add h) (hd.add k),join,
    T.subdeg_lat (hd.add h) hw₁,T.subdeg_lat (hd.add k) hw₂,
    T.subdeg_lat ((hd.add h).add k) hw]
   simp only [Rx.predLen_add,Rx.contact_add_left hd.reg.bv h.reg.bv k.reg.bv]
   ring
end Tape
end BSD.P2
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2
open H Rx CategoryTheory CategoryTheory
open Filter
namespace Tape
universe u
variable {A:Arith.{u}}
variable {F:Level} {W:ℝ} {D P Q R S:Rx}
structure Square (F:Level) (W:ℝ) (D P Q:Rx):Prop where
 prior:D.Reg F
 left:P.Reg F
 right:Q.Reg F
 apart:P⊓Q=0
 wide:(D+P+Q).mu<W
def sumKernel [Shifts A] (T:Tape A) (W:ℝ) (D P Q:Rx):Subobject (T.obj W):=
 T.lat W (D+P)⊔T.lat W (D+Q)
def placeLen [Shifts A] (T:Tape A) (W:ℝ) (D P Q:Rx) (v:Place F):ℝ:=
 (A.shiftAt F v).localGap (T.lat W D) (T.sumKernel W D P Q)
lemma sumKernel_comm [Shifts A] (T:Tape A) (W:ℝ) (D P Q:Rx):
  T.sumKernel W D P Q=T.sumKernel W D Q P:=sup_comm ..
lemma placeLen_comm [Shifts A] (T:Tape A) (W:ℝ) (D P Q:Rx) (v:Place F):
  T.placeLen W D P Q v=T.placeLen W D Q P v:=by
 rw [placeLen,sumKernel_comm]; rfl
lemma placeLen_nonneg [Shifts A] (T:Tape A) (W:ℝ) (D P Q:Rx) (v:Place F):
  0≤T.placeLen W D P Q v:=
 Shift.localGap_nonneg ..
namespace Square
lemma symm (h:Square F W D P Q):Square F W D Q P:=
 ⟨h.prior,h.right,h.left,(inf_comm ..).trans h.apart,
  by rw [add_right_comm]; exact h.wide⟩
lemma smaller (h:Square F W D P Q) (hr:R.Reg F) (hs:S.Reg F)
  (u:R≤P) (v:S≤Q):Square F W D R S:=
 ⟨h.prior,hr,hs,apart_smaller hr.nonneg hs.nonneg u v h.apart,
  (mu_mono (add_le_add (add_le_add le_rfl u) v)).trans_lt h.wide⟩
lemma wide_left (h:Square F W D P Q):(D+P).mu<W:=
 (mu_mono (le_add_of_nonneg_right h.right.nonneg)).trans_lt h.wide
lemma wide_prior (h:Square F W D P Q):D.mu<W:=
 (mu_mono (le_add_of_nonneg_right h.left.nonneg)).trans_lt h.wide_left
lemma first (h:Square F W D (P+R) Q) (hp:P.Reg F) (hr:R.Reg F):
  Square F W D P Q:=
 h.smaller hp h.right (le_add_of_nonneg_right hr.nonneg) le_rfl
lemma second (h:Square F W D (P+R) Q) (hp:P.Reg F) (hr:R.Reg F):
  Square F W (D+P) R Q:=
 ⟨h.prior.add hp,hr,h.right,
  (h.smaller hr h.right (le_add_of_nonneg_left hp.nonneg) le_rfl).apart,
  by rw [add_assoc D]; exact h.wide⟩
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
lemma le_left (h:Square F W D P Q):T.lat W (D+P)≤T.lat W D:=
 T.lat_antitone W h.prior.mixed (h.prior.add h.left).mixed (le_add_of_nonneg_right h.left.nonneg)
lemma sum_le (h:Square F W D P Q):T.sumKernel W D P Q≤T.lat W D:=
 sup_le (h.le_left T) (h.symm.le_left T)
lemma meet (h:Square F W D P Q):
  T.lat W (D+P)⊓T.lat W (D+Q)=T.lat W (D+P+Q):=by
 rw [← T.lat_sup W (h.prior.add h.left).mixed (h.prior.add h.right).mixed, ← add_sup, add_assoc, ← inf_add_sup P Q,h.apart,zero_add]

lemma sum_anti (h:Square F W D P Q) (k:Square F W D R S)
  (r:R≤P) (s:S≤Q):
  T.sumKernel W D P Q≤T.sumKernel W D R S:=
 sup_le_sup
  (T.lat_antitone W (k.prior.add k.left).mixed (h.prior.add h.left).mixed (add_le_add le_rfl r))
  (T.lat_antitone W (k.prior.add k.right).mixed (h.prior.add h.right).mixed (add_le_add le_rfl s))
lemma sum_first (h:Square F W D (P+R) Q) (hp:P.Reg F) (hr:R.Reg F):
  T.lat W (D+P)⊔T.sumKernel W D (P+R) Q=T.sumKernel W D P Q:=by
 rw [sumKernel, ← add_assoc, ← sup_assoc,sup_eq_left.mpr ((h.second hp hr).le_left T)]
 rfl
lemma sum_second (h:Square F W D (P+R) Q) (hp:P.Reg F) (hr:R.Reg F):
  T.lat W (D+P)⊓T.sumKernel W D (P+R) Q=T.sumKernel W (D+P) R Q:=by
 rw [sumKernel, ← add_assoc,inf_comm,sup_inf_assoc_of_le _ ((h.second hp hr).le_left T),
   inf_comm,(h.first hp hr).meet T]
 rfl
variable [T.Detection]
lemma full (h:Square F W D P Q):
  liftCut (T.lat W D)≤liftCut (T.sumKernel W D P Q):=
 (T.liftCut_lat W h.prior.mixed).le.trans
  (T.lat_contact h.prior.mixed h.left.mixed h.right.mixed h.apart h.wide).1.ge
lemma total (h:Square F W D P Q):
  dgap (T.lat W D) (T.sumKernel W D P Q)=P.contact Q:=by
 rw [dgap_of_le (h.sum_le T)]
 exact (T.lat_contact h.prior.mixed h.left.mixed h.right.mixed h.apart h.wide).2
lemma len_add (h:Square F W D (P+R) Q) (hp:P.Reg F) (hr:R.Reg F) (v:Place F):
  T.placeLen W D (P+R) Q v=T.placeLen W D P Q v+T.placeLen W (D+P) R Q v:=by
 simp only [placeLen]
 rw [← h.sum_first T hp hr, ← h.sum_second T hp hr,Shift.localGap_inf]
 exact Shift.localGap_filtration _ ((h.first hp hr).le_left T) (h.full T)
lemma len_le (h:Square F W D P Q) (v:Place F):
  T.placeLen W D P Q v≤P.contact Q:=
 (Shift.localGap_le _ (h.full T)).trans_eq (h.total T)
lemma len_summable (h:Square F W D P Q):
  Summable (T.placeLen W D P Q:Place F → ℝ):=
 Arith.summable_localGap F (h.full T)
lemma len_tsum_le (h:Square F W D P Q):
  ∑' v:Place F,T.placeLen W D P Q v≤P.contact Q:=
 (Arith.tsum_localGap_le F (h.full T)).trans_eq (h.total T)
end Square
end Tape
end CurveBSD.BSD.P2
end
section
open Filter
open CurveBSD
namespace CurveBSD.BSD.P2
open CurveBSD
open Set Filter Topology
variable {F:Level} {I J:Strip F} {G H:Fence} {p:Profile}
namespace Strip
variable (I:Strip F)
def tip:F.Time:=⟨I.b,I.g⟩
def core:Set F.Time:={x | x.t∈Ioo I.a I.b∧x.g=I.g}
lemma core_sub:I.core⊆I.set:=fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩
def mid:F.Time:=⟨(I.a+I.b)/2,I.g⟩
lemma mid_core (lt:I.a<I.b):I.mid∈I.core:=
 ⟨⟨left_lt_add_div_two.mpr lt,add_div_two_lt_right.mpr lt⟩,rfl⟩
def cell (lt:I.a<I.b):TimeCell:=⟨F,I.g,I.a,I.b,lt⟩
def slat:Profile:=
 if lt:I.a<I.b then (I.cell lt).openProfile else 0
lemma regular:I.slat.Regular F:=by
 unfold slat
 split
 · next lt =>
    exact ⟨⟨⟨(I.cell lt).openProfile_nonneg,(I.cell lt).compact_openProfile⟩,
     (I.cell lt).lowerSemicontinuous_openProfile⟩,(I.cell lt).bv_openProfile,
     (I.cell lt).atLevel_openProfile⟩
 · exact .zero
open Classical in
lemma slat_apply (z):I.slat z=if F.resTime z∈I.core then 1 else 0:=by
 unfold slat
 split
 · rw [TimeCell.openProfile_apply,TimeCell.interior_set]
   rfl
 · next h =>
    rw [ite_eq_right (fun hx => h (hx.1.1.trans hx.1.2))]
    rfl
open Classical in
lemma slat_down (x):I.slat.down F x=if x∈I.core then 1 else 0:=by
 simpa only [Profile.down,F.resTime_liftTime] using I.slat_apply (F.liftTime x)
open Classical in
lemma stepped:I.slat.Stepped:=by
 obtain ⟨G,sub,_⟩:=Fence.exists_posts zero_lt_one ((finite_singleton I.a).insert I.b)
 refine ⟨G,fun x y co g => ?_⟩
 have e:F.resTime ⟨x,g⟩∈I.core ↔ F.resTime ⟨y,g⟩∈I.core:=by
  refine and_congr (and_congr ?_ ?_) Iff.rfl
  · change I.a<x ↔ I.a<y
    rcases co I.a (sub (.inr rfl)) with h|h
    · exact iff_of_false h.1.not_gt h.2.not_gt
    · exact iff_of_true h.1 h.2
  · change x<I.b ↔ y<I.b
    rcases co I.b (sub (.inl rfl)) with h|h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1.not_gt h.2.not_gt
 rw [slat_apply,slat_apply]
 exact if_congr e rfl rfl
def panel (h:ℝ):Rx:=Rx.ofSeam (h•I.slat)
lemma steps_panel {h} (hh:0≤h):(I.panel h).Steps F:=
 ⟨.ofSeam (I.regular.smul hh),I.stepped.smul h⟩
open Classical in
lemma panel_down (h:ℝ) (x):
  (I.panel h).seam.down F x=if x∈I.core then h else 0:=by
 simp [panel,slat_down]
@[simp] lemma pins_panel (h:ℝ):(I.panel h).pins=0:=rfl
end Strip
namespace Fence
abbrev Slit (G:Fence) (I:Strip F):=G.Gap I.a I.b
lemma slit {x:F.Time} (hx:x.t∉G.posts):
  ∃ I:Strip F,G.Slit I∧x∈I.core:=by
 obtain ⟨a,b,hg,h⟩:=gap hx
 exact ⟨⟨a,b,x.g,hg.lt.le⟩,hg,h,rfl⟩
lemma Slit.unique (i:G.Slit I) (j:G.Slit J)
  {x} (hi:x∈I.core) (hj:x∈J.core):I=J:=
 Strip.ext (i.eq j hi.1 hj.1).1 (i.eq j hi.1 hj.1).2 (hi.2.symm.trans hj.2)
lemma Slit.tip (i:G.Slit I) (j:G.Slit J) (h:I.tip=J.tip):I=J:=by
 have e:I.b=J.b:=congrArg TimeType.t h
 exact Strip.ext (i.free_right (e.symm ▸ j)) e (congrArg TimeType.g h)
lemma Cuts.value (h:G.Cuts p) (i:G.Slit I) {x} (hx:x∈I.core):
  p.down F x=p.down F I.mid:=by
 rcases x with ⟨t,g⟩
 have:g=I.g:=hx.2
 subst g
 exact h.down (i.co hx.1 (I.mid_core i.lt).1) _
lemma lower_closed (hp:p.Lsc) (i:G.Slit I) {x} (hx:x∈I.set):
  (G.lower p).down F I.mid≤p.down F x:=by
 rcases x with ⟨t,g⟩
 have:g=I.g:=hx.2
 subst g
 rw [Profile.down,G.lower_apply hp]
 apply val_le (hp.sliced _)
 change t∈G.star I.mid.t
 rw [i.star (I.mid_core i.lt).1]
 exact hx.1
lemma finite_active (G:Fence) (hp:p.Compact) (F:Level):
  {I:Strip F | G.Slit I∧0<p.down F I.mid}.Finite:=by
 obtain ⟨L,hL⟩:=hp
 obtain ⟨T,hT,hTL⟩:=G.right L
 refine Finite.of_finite_image (f:=fun I => (I.b,I.g)) ?_ ?_
 · refine ((G.finite (-L) T).prod (finite_univ (α:=F.G))).subset ?_
   rintro _ ⟨I,⟨i,pos⟩,rfl⟩
   have ht : |I.mid.t| ≤ L:=hL (F.liftTime I.mid) pos.ne'
   have hx:=I.mid_core i.lt
   exact ⟨⟨i.right,(abs_le.mp ht).1.trans hx.1.2.le,
    (i.free T hT).resolve_left
     ((hx.1.1.trans_le (abs_le.mp ht).2).trans hTL).not_ge⟩,mem_univ _⟩
 · intro I hi J hj he
   exact hi.1.tip hj.1 (TimeType.ext (Prod.mk.inj he).1 (Prod.mk.inj he).2)
open MeasureTheory
lemma countable (G:Fence):G.posts.Countable:=by
 apply (countable_iUnion fun n:ℕ => (G.finite (-n) n).countable).mono
 intro t ht
 obtain ⟨n,hn⟩:=exists_nat_gt |t|
 exact mem_iUnion.mpr ⟨n,ht,abs_le.mp hn.le⟩
lemma ae (G:Fence) : ∀ᵐ z:TimeAxis,z.t∉G.posts:=
 TimeType.measurePreserving_t.quasiMeasurePreserving.ae
  (show ∀ᵐ t,t∉G.posts by simpa [ae_iff] using G.countable.measure_zero volume)
lemma panels (h:G.Cuts p) (hp:p.Regular F):
  ∃ (s:Finset (Strip F)) (a:Strip F → ℝ),
   (∀ I∈s,G.Slit I∧0<a I∧a I=p.down F I.mid) ∧
   (Rx.ofSeam p).Trim (∑ I∈s,I.panel (a I)):=by
 classical
 let s:=(G.finite_active hp.compact F).toFinset
 let a (I:Strip F):=p.down F I.mid
 have mem {I}:I∈s ↔ G.Slit I∧0<a I:=Finite.mem_toFinset _
 let R := ∑ I∈s,I.panel (a I)
 have hR:R.Steps F:=Rx.Steps.sum (fun I hi => I.steps_panel (mem.mp hi).2.le)
 have eq (x:F.Time):
   R.seam.down F x=if x.t∈G.posts then 0 else p.down F x:=by
  simp only [R,Rx.seam_sum,Profile.down_sum,Strip.panel_down]
  split
  · next hx =>
     exact Finset.sum_eq_zero (fun I hi => ite_eq_right fun hi' =>
      (mem.mp hi).1.notMem hi'.1 hx)
  · next hx =>
     obtain ⟨I,i,hi⟩:=slit hx
     rw [Finset.sum_eq_single I,ite_eq_left hi,h.value i hi]
     · intro J hj he
       exact ite_eq_right fun hj' => he ((mem.mp hj).1.unique i hj' hi)
     · intro he
       rw [ite_eq_left hi]
       exact le_antisymm (not_lt.mp fun pos => he (mem.mpr ⟨i,pos⟩))
        (hp.nonneg (F.liftTime I.mid))
 have eq' (z:TimeAxis):R.seam z=if z.t∈G.posts then 0 else p z:=by
  rw [← hR.level.seam.down_resTime z,eq,hp.atLevel.down_resTime]
  rfl
 have pins:R.pins=(Rx.ofSeam p).pins:=by simp [R]
 refine ⟨s,a,fun I hi => ⟨(mem.mp hi).1,(mem.mp hi).2,rfl⟩,
  ⟨fun z => ?_,pins.le⟩,pins,G.ae.mono fun z hz => (eq' z).trans (ite_eq_right hz)⟩
 exact (eq' z).le.trans (by split; exact hp.nonneg z; exact le_rfl)
end Fence
namespace Rx
variable {P Q A:Rx}
def Soft (F:Level) (P:Rx):Prop:=
 ∃ f,P.Riser F f ∧ ∀ n,(f n).seam.Smooth ∧
  tsupport (f n).seam⊆{z | 0<P.seam z}
namespace Soft
end Soft
end Rx
end CurveBSD.BSD.P2
end
end
section
section
noncomputable section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Sync
open H2 Approx Row
open Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
open scoped NumberField
structure Size where
 dim:Tick → ℕ
 pos (i):0<dim i
 small (b:Shot):Tendsto (fun t => Real.log (dim ⟨b,t⟩)/t) uTemp (𝓝 0)
abbrev Size.rows (r:Size):Shape Tick:=
 .of fun i => Fin (r.dim i)
scoped instance letterFintype:(A:Letter) → Fintype A:=
 Letter.rec (fun _ _ => Fintype.ofFinite _) (inferInstanceAs (Fintype Unit))
  fun A B _ _ => inferInstanceAs (Fintype (A×B))
variable {s:Option Scale}
abbrev tape (A:Label s) (b:Shot):=Fin (b.N:ℕ) → A b.n
abbrev rows (A:Label s):Shape Tick where
 atIdx i:=tape A i.toShot
 finite _:=inferInstance
abbrev menu:Menu Tick where
 Tok:=Label none⊕Size
 shape:=Sum.elim rows Size.rows
 pos x i:=by
  cases x with
  | inl A =>
    change 0<Fintype.card ((rows A).atIdx i)
    exact Fintype.card_pos_iff.mpr (inferInstanceAs (Nonempty (tape A i.toShot)))
  | inr r =>
    change 0<Fintype.card (Fin (r.dim i))
    simpa using r.pos i
variable (F:Type) [Field F] [NumberField F]
abbrev G:=menu.rig (𝓞 F)
private lemma grade_small (b:Shot) (w:Row.Word menu):
  Tendsto (fun t => Real.log (w.grade ⟨b,t⟩)/t) uTemp (𝓝 0):=by
 induction w with
 | nil => simp
 | atom a =>
   rcases a with A | r
   · have c (t):(rows A).card ⟨b,t⟩=Nat.card (tape A b):=
      (@Nat.card_eq_fintype_card _ ((rows A).finite ⟨b,t⟩)).symm
     change Tendsto (fun t => Real.log ((rows A).card ⟨b,t⟩)/t) _ _
     simp_rw [c]
     exact tendsto_const_nhds.div_atTop uTemp_real
   · change Tendsto (fun t => Real.log (Fintype.card (Fin (r.dim ⟨b,t⟩)))/t) _ _
     simpa using r.small b
 | add _ _ h => exact h
 | mul u v h k =>
   refine (show Tendsto _ _ _ by simpa using h.add k).congr' ?_
   exact Eventually.of_forall fun t => by
    dsimp only
    rw [Word.grade_mul,Pi.mul_apply,Nat.cast_mul,
     Real.log_mul (by exact_mod_cast (u.grade_pos _).ne') (by exact_mod_cast (v.grade_pos _).ne'), add_div]

lemma small {F} [Field F] [NumberField F] (X:G F) (b:Shot):
  Tendsto (fun t => Real.log (X.shape.card ⟨b,t⟩)/t) uTemp (𝓝 0):=by
 have z:=(grade_small b X.word).add
  ((tendsto_const_nhds (x:=Real.log X.cnt)).div_atTop uTemp_real)
 rw [add_zero] at z
 refine z.congr' (Eventually.of_forall fun t => ?_)
 dsimp only
 rw [X.card,Nat.cast_mul,Real.log_mul,add_div]
 · exact_mod_cast (X.grade_pos _).ne'
 · exact_mod_cast X.cnt_pos.ne'
def renum {F} [Field F] [NumberField F] {X Y:G F}
    (h:X.cnt=Y.cnt) (e:Reindex X.shape Y.shape):X.Renum Y:=
  ⟨by funext i
      apply mul_right_cancel₀ X.cnt_pos.ne'
      rw [← X.card,e.card_eq i,h, ← Y.card],
   e⟩
namespace Labeling
variable {A B:Label s}
abbrev obj (A:Label s):G F:=Reg.atom (.inl ⟨A.val,trivial⟩)
abbrev permTape (f:A ⟶ B) (b:Shot):tape A b ≃ tape B b:=
 Equiv.piCongrRight fun _ => f.e b.n
def perm (f:A ⟶ B):(obj F A).Renum (obj F B):=
 renum rfl fun i => permTape f i.toShot
abbrev zip (A B:Label s) (b:Shot):
  tape A b×tape B b ≃ tape (A ⊗ B) b where
 toFun p i:=(p.1 i,p.2 i)
 invFun f:=((f · |>.1),(f · |>.2))
 left_inv _:=rfl
 right_inv _:=rfl
def join (A B:Label s):(obj F A ⊗ obj F B).Renum (obj F (A ⊗ B)):=
 renum rfl fun i => zip A B i.toShot
def one:(𝟙_ (G F).Ob).Renum (obj F (𝟙_ (Label s))):=
 renum rfl fun _ => ⟨fun _ _ => (),fun _ => (),fun _ => rfl,fun _ => rfl⟩
end Labeling
open Labeling
abbrev labels (s:Option Scale) (F:Type) [Field F] [NumberField F]:Label s ⥤ (G F).Ob where
 obj:=obj F
 map f:=(Reg.perm (perm F f)).hom
 map_id _:=Reg.perm_refl_hom
 map_comp f g:=Reg.perm_trans_hom (perm F f) (perm F g)
lemma label_map {A B} (f:A ⟶ B):
  (labels s F).map f=(Reg.perm (perm F f)).hom:=rfl
lemma label_iso {A B} (e:A ≅ B):
  (labels s F).mapIso e=Reg.perm (perm F e.hom):=
 Iso.ext rfl
instance:(labels s F).Monoidal:=Functor.CoreMonoidal.toMonoidal {
 εIso:=Reg.perm (one F)
 μIso A B:=Reg.perm (join F A B)
 μIso_hom_natural_left f X:=by
  rw [label_map,label_map, ← tensorHom_id, ← Reg.perm_refl_hom, ← Reg.perm_mul,
    ← Reg.perm_trans_hom, ← Reg.perm_trans_hom]; rfl
 μIso_hom_natural_right X f:=by
  rw [label_map,label_map, ← id_tensorHom, ← Reg.perm_refl_hom, ← Reg.perm_mul,
    ← Reg.perm_trans_hom, ← Reg.perm_trans_hom]; rfl
 associativity _ _ _:=by
  rw [Reg.associator_eq, ← tensorHom_id, ← id_tensorHom,label_map,
    ← Reg.perm_refl_hom, ← Reg.perm_mul,
    ← Reg.perm_refl_hom, ← Reg.perm_mul,
    ← Reg.perm_trans_hom, ← Reg.perm_trans_hom, ← Reg.perm_trans_hom, ← Reg.perm_trans_hom]; rfl
 left_unitality _:=by
  rw [Reg.leftUnitor_eq, ← tensorHom_id,label_map, ← Reg.perm_refl_hom,
   ← Reg.perm_mul, ← Reg.perm_trans_hom, ← Reg.perm_trans_hom]; rfl
 right_unitality _:=by
  rw [Reg.rightUnitor_eq, ← id_tensorHom,label_map, ← Reg.perm_refl_hom,
   ← Reg.perm_mul, ← Reg.perm_trans_hom, ← Reg.perm_trans_hom]; rfl
}
lemma label_μIso (A B):
  Functor.Monoidal.μIso (labels s F) A B=Reg.perm (join F A B):=rfl
instance:(labels s F).Braided where
 braided A B:=by
  rw [← Functor.Monoidal.μIso_hom,label_μIso,
   ← Functor.Monoidal.μIso_hom,label_μIso,Reg.braiding_eq,label_map,
   ← Reg.perm_trans_hom, ← Reg.perm_trans_hom]; rfl
abbrev allLabel (A:Label s):Label none:=⟨A.val,trivial⟩
@[simp] lemma cnt_labels (σ) (A):cnt ((labels σ F).obj A)=1:=rfl
abbrev stage {F} [Field F] [NumberField F] [BSD.Places F]
  (σ:Scale) {v:FPlace F} (z:Site v):=
 z.atlas σ menu
end CurveBSD.BSD.H.Sync
end
end
end
