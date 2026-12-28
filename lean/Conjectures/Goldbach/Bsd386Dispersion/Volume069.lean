import Conjectures.Goldbach.Bsd386Dispersion.Volume055
import Conjectures.Goldbach.Bsd386Dispersion.Volume064
import Conjectures.Goldbach.Bsd386Dispersion.Volume066
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.H.Gates
structure FilterInk (R:Type) [CommRing R] [Spectra R] extends ScaleInk R where
 all : ∀ x,ink 0 x
 lower {m n:ℕ}:m≤n → ∀ {x},ink n x → ink m x
variable {R:Type} [CommRing R] [Spectra R]
instance:CoeFun (FilterInk R) (fun _ => ℕ → Ink R):=⟨fun g => g.ink⟩
lemma Ink.on_sub [Spectral R] (g:Ink R) {I J:Band} (h:I.sub J)
  {x} (hx:g (Gates.listen J x)):g (Gates.listen I x):=by
 simpa only [listen_of_sub h] using g.listen hx I
lemma Ink.zsmul (g:Ink R) (n:ℤ) {x} (hx:g x):g (n•x):=by
 rw [zsmul_eq_mul]
 exact g.intCast_mul hx n
lemma by_thin {p:Band → Prop} (I:Band) {h} (hh:0<h)
  (join : ∀ J L R:Band,J.sub I →
   L.a=J.a → L.b=R.a → R.b=J.b → p L → p R → p J)
  (piece : ∀ J:Band,J.sub I → Thin h J → p J):p I:=by
 have hp:0<h*I.a:=mul_pos hh I.pos
 obtain ⟨n,hn⟩:=exists_nat_gt ((I.b-I.a)/(h*I.a))
 suffices ∀ J:Band,J.sub I → J.b-J.a≤n*(h*I.a) → p J by
  exact this I ⟨le_rfl,le_rfl⟩ ((div_lt_iff₀ hp).mp hn).le
 clear hn
 induction n with
 | zero =>
   intro J _ hj
   simp only [Nat.cast_zero,zero_mul,sub_nonpos] at hj
   exact (J.lt.not_ge hj).elim
 | succ n ih =>
   intro J s hj
   have hm:J.a+h*I.a≤(1+h)*J.a:=by
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left s.1 hh.le)
   by_cases e:J.b≤J.a+h*I.a
   · exact piece J s (e.trans hm)
   have lt:=not_le.mp e
   let L:Band:=⟨J.a,J.a+h*I.a,J.pos,lt_add_of_pos_right _ hp⟩
   let R:Band:=⟨J.a+h*I.a,J.b,L.pos_b,lt⟩
   refine join J L R s rfl rfl rfl
    (piece L ⟨s.1,lt.le.trans s.2⟩ hm) (ih R ⟨s.1.trans L.lt.le,s.2⟩ ?_)
   dsimp only [R]
   rw [Nat.cast_succ,add_mul,one_mul] at hj
   linarith
lemma Ink.by_thin (g:Ink R) (I:Band) {h} (hh:0<h) {x}
  (piece : ∀ J:Band,J.sub I → Thin h J → g (Gates.listen J x)):
  g (Gates.listen I x):=by
 refine Gates.by_thin I hh ?_ piece
 intro J L R _ a b c hl hr
 have e:Gates.listen J x=Gates.listen R x+Gates.listen L x:=by
  simp only [listen_apply,a,b,c]
  abel
 rw [e]; exact g.add hr hl
namespace Token
def root (m:ℕ):=10000000*m
abbrev Active (s : ℕ) := 10000 ≤ s
def Paid (s:ℕ):=Active s∧s<1000000
def window (s:ℕ) (I:Band):Band:=
 if hs:Active s then
  have p:(0:ℝ)<s-32:=sub_pos.mpr (by exact_mod_cast lt_of_lt_of_le (by decide) hs)
  ⟨(s-32)*I.a,(s+32)*I.b,mul_pos p I.pos,
   (mul_lt_mul_of_pos_left I.lt p).trans
    (mul_lt_mul_of_pos_right (by linarith) I.pos_b)⟩
 else I
lemma window_a {s} (hs:Active s) (I:Band):
  (window s I).a=(s-32)*I.a:=by simp [window,hs]
lemma window_b {s} (hs:Active s) (I:Band):
  (window s I).b=(s+32)*I.b:=by simp [window,hs]
lemma exists_window {s} (hs:Active s) (J:Band):
  ∃ I,J.sub (window s I):=by
 have p:(0:ℝ)<s:=by exact_mod_cast lt_of_lt_of_le (by decide) hs
 refine ⟨⟨J.a/s,J.b/s,div_pos J.pos p,div_lt_div_of_pos_right J.lt p⟩, ?_⟩
 rw [Band.sub,window_a hs,window_b hs]
 dsimp
 constructor
 · rw [← mul_div_assoc,div_le_iff₀ p,mul_comm]
   exact mul_le_mul_of_nonneg_left (by linarith) J.pos.le
 · rw [← mul_div_assoc,le_div_iff₀ p,mul_comm]
   exact mul_le_mul_of_nonneg_right (by linarith) J.pos_b.le
lemma root_ge (m):m≤root m:=by unfold root; omega
lemma root_active {m} (hm : 0 < m) : Active (root m) := by
 unfold Active root; omega
structure Valid (m D:ℕ) (b:R) (z:ℕ → R) (y:R):Prop where
 tag (g:FilterInk R) (I:Band)
  (hz : ∀ s,Paid s → g 1 (listen (window s I) ((D:R)*b+z s))):
  g m (listen (window (root m) I) y)
 quiet (g:FilterInk R)
  (hz : ∀ s,Paid s → ∀ J,g 1 (listen J (z s))) (J):
  g 1 (listen J (y-(D:R)^root m*b))
end Token
end CurveBSD.BSD.H.Gates
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits
namespace BSD.P2.H.Depth
open SharedCat
variable {A:Arith} {X X' Y Z:A.C} (d:Depth A) {S U V:Cut X} (f:X ⟶ Y)
def thru (S:Cut X):Subobject (d.red Y):=(sat S).push (f ≫ d.π Y)
lemma leak_eq (S:Cut X):d.leak f S=size (d.thru f S):=rfl
lemma leak_nonneg (S:Cut X):0≤d.leak f S:=size_nonneg (d.thru f S)
lemma thru_spec (S:Cut X):d.thru f S=(d.spec S).push (d.redMap f):=by
 rw [spec, ← Subobject.push_comp,π_redMap]; rfl
lemma thru_le_spec (hs:Rational S):d.thru f S≤d.spec (pushCut f S):=by
 rw [thru_spec]; exact d.spec_push_le hs f
lemma thru_comp (g:Y ⟶ Z) (S:Cut X):
  d.thru (f ≫ g) S=(d.thru f S).push (d.redMap g):=by
 rw [thru_spec,thru_spec,redMap_comp,Subobject.push_comp]
lemma thru_as_image (S:Cut X):
  d.thru f S=imageSubobject (d.redMap ((sat S).arrow ≫ f)):=by
 rw [thru_spec,redMap_comp,Subobject.image_comp,image_redMap_arrow]; rfl
lemma thru_mono (hu:Rational U) (h:S≤U):d.thru f S≤d.thru f U:=
 Subobject.push_mono _ (hu.le_sat_iff.mpr ((liftCut_sat_le S).trans h))
lemma thru_sup [Neutral X] (hu:Clear U) (hv:Clear V):
  d.thru f (U⊔V)=d.thru f U⊔d.thru f V:=by
 rw [thru,hu.sat_sup hv,Subobject.push_sup]
 rfl
lemma thru_killed [Bundle Y] (hs:Rational S) (h:pushCut f S≤⊥):d.thru f S=⊥:=by
 have hh:=d.thru_le_spec f hs
 rw [le_bot_iff.mp h,spec_bot] at hh
 exact le_bot_iff.mp hh
lemma thru_split [Bundle Y] [Neutral X] (hu:Clear U) (hv:Clear V)
  (h:S≤U⊔V) (killed:pushCut f U≤⊥):
  d.thru f S≤d.thru f V:=by
 refine (d.thru_mono f (hu.sup hv).rational h).trans ?_
 rw [thru_sup _ _ hu hv,thru_killed _ _ hu.rational killed,bot_sup_eq]
lemma thru_face (S:Cut X) (V:Cut Y):
  d.leak (f ≫ faceπ V) S=dirDist (d.thru f S) (d.spec V):=by
 rw [leak_eq,thru_comp, ← dirDist_bot,Torsion.dirDist_push,
  Subobject.pull_bot,kernel_redMap_faceπ]
lemma leak_comp (S:Cut X) (g:Y ⟶ Z):
  d.leak (f ≫ g) S≤d.leak f S:=by
 rw [leak_eq,leak_eq,thru_comp]
 simpa using Torsion.dirDist_push_le (d.redMap g) (d.thru f S) ⊥
lemma leak_comp_mono (S:Cut X) (g:Y ⟶ Z) [Mono (d.redMap g)]:
  d.leak (f ≫ g) S=d.leak f S:=by
 rw [leak_eq,leak_eq,thru_comp]
 simpa using Torsion.dirDist_push_mono (d.redMap g) (d.thru f S) ⊥
lemma thru_square {g:X' ⟶ Z} {V:Cut X'} {a:X ⟶ X'} {b:Y ⟶ Z}
  (eq:f ≫ b=a ≫ g) (hv:Rational V) (h:pushCut a U≤V):
  (d.thru f U).push (d.redMap b)≤d.thru g V:=by
 rw [← thru_comp,eq,thru,Category.assoc,Subobject.push_comp]
 exact Subobject.push_mono _ (hv.push_sat_le_sat h)
lemma leak_depth [Bundle Y] {d e:Depth A} (h:d≤e) (U:Cut X):
  e.leak f U≤d.leak f U+mass Y*(e.cost-d.cost):=by
 have k:colen (d.thru f U)≤colen (e.thru f U):=by
  rw [thru,← π_proj h,← Category.assoc,Subobject.push_comp,colen_push]
  exact colen_anti le_sup_right
 rw [colen_eq',colen_eq',deg_red,deg_red] at k
 rw [leak_eq,leak_eq]
 linarith only [k]
lemma leak_zero {K:Cut X} [Bundle Y] (hk:Rational K) (ker:pullCut f ⊥=K)
  (h:d.spec S≤d.spec K):
  d.leak f S=0:=by
 have hn:d.thru f S≤d.thru f K:=by
  rw [thru_spec,thru_spec]; exact Subobject.push_mono _ h
 rw [d.thru_killed f hk (pushCut_le_iff.mpr ker.ge)] at hn
 rw [leak_eq,le_bot_iff.mp hn,size_bot]
lemma colen_cost [Bundle Y] (S:Cut X):
  colen (d.thru f S)=mass Y*d.cost-d.leak f S:=by
 rw [leak_eq,colen_eq',deg_red]
lemma thru_eq_bot (S:Cut X):
  d.thru f S=⊥ ↔ (sat S).push f≤d.down Y:=by
 rw [thru,Subobject.push_comp,← le_bot_iff,Subobject.push_le_iff_le_pull,
  Subobject.pull_bot,kernel_π]
end BSD.P2.H.Depth
end CurveBSD
end
end
section
section
noncomputable section
open Filter
namespace CurveBSD
open Filter Topology MeasureTheory
namespace BSD.P2.Edges.Opp.Stage
open SharedCat
variable {O:H.Arith}
variable (S:Stage O)
class Tame (S:Stage O):Prop where
 upper {p:Profile} (hp:p.Phase S.F) : ∃ C,S.Upper p C
def E (p:Profile):ℝ:=sInf {C | S.Upper p C}+p.mu*p.nu
def fee (b:ℝ) (p:Profile):ℝ:=cost (S.slot b p)-b*p.nu
class Affine (S:Stage O):Prop where
 cost_slot {p:Profile} {b:ℝ} (hp:p.Phase S.F) (hb:p.mu<b):
  cost (S.slot b p)=(b-p.mu)*p.nu+S.E p
export Affine (cost_slot)
variable {p q:Profile} {a b C:ℝ}
lemma E_le (h:S.Upper p C):S.E p≤C+p.mu*p.nu:=by
 rw [E]
 apply add_le_add_left
 exact h.least.2 h
variable [S.Tame]
lemma upper_E (hp:p.Phase S.F):S.Upper p (S.E p-p.mu*p.nu):=by
 rw [E,add_sub_cancel_right]
 obtain ⟨_,h⟩:=Tame.upper (S:=S) hp
 exact h.least.1
lemma upper_of_E_le (hp:p.Phase S.F) (h:S.E p≤C):
  S.Upper p (C-p.mu*p.nu):=
 (S.upper_E hp).mono (sub_le_sub_right h _)
variable [S.Laws]
lemma E_lsc (hp:p.Phase S.F)
  {ι:Type*} {l:Filter ι} {f:ι → Profile} (hf : ∀ᶠ i in l,(f i).Phase S.F)
  (hm:Tendsto (fun i => |f i-p|.mu) l (𝓝 0))
  (hn:Tendsto (fun i => (f i).nu) l (𝓝 p.nu)) (h:C<S.E p):
  ∀ᶠ i in l,C<S.E (f i):=by
 by_contra! he
 have hu:=S.upper_closed hp.nonneg (hf.mono fun _ h => h.nonneg) hm hn
  (tendsto_const_nhds (x:=C) |>.sub ((tendsto_mu hm).mul hn))
  ((he.and_eventually hf).mono fun _ h => S.upper_of_E_le h.2 h.1)
 exact h.not_ge (by simpa using S.E_le hu)
lemma rat_slot (b:ℝ) (hp:p.Phase S.F):Ratl (S.slot b p):=by
 rcases le_or_gt b p.mu with h | h
 · rw [(S.slot_top hp.nonneg).mpr h]
   exact rat_top
 · exact ((S.upper_iff hp.nonneg).mp (S.upper_E hp) h).1
lemma fee_le (hp:p.Phase S.F) (hb:p.mu<b):
  S.fee b p≤S.E p-p.mu*p.nu:=
 sub_le_iff_le_add.mpr (((S.upper_iff hp.nonneg).mp (S.upper_E hp) hb).2)
lemma ξ_le_fee (hp:p.Phase S.F) (a:ℝ) (hb:p.mu≤b):
  S.ξ a b p≤S.fee b p:=by
 obtain ⟨r,hr⟩:=exists_lt a
 exact (S.bill_iff hp.nonneg hb _).mp ⟨S.rat_slot b hp,by simp [fee]⟩ a hr
lemma ξ_fee (hp:p.Phase S.F) (hb:p.mu≤b):
  Tendsto (fun a => S.ξ a b p) atTop (𝓝 (S.fee b p)):=by
 refine ((S.rat_slot b hp).lim_put.sub_const (b*p.nu)).congr fun a => ?_
 rw [ξ,S.cod_tri _ _ hp.nonneg,S.cod_slot _ hp.nonneg,posPart_of_nonneg (sub_nonneg.mpr hb)]
 ring
omit [S.Laws] [S.Tame] in
lemma exists_lt_ξ (h:C<S.E p-p.mu*p.nu):
  ∃ a b,p.nu<a∧p.mu<b∧C<S.ξ a b p:=by
 by_contra! hh
 exact h.not_ge (sub_le_iff_le_add.mpr (S.E_le (fun a b => hh a b)))
lemma ξ_upper (hp:p.Phase S.F) (ha:p.nu≤a) (hb:p.mu≤b):
  S.ξ a b p≤S.E p-p.mu*p.nu:=
 (S.upper_E hp).ξ_le hp ha hb
lemma E_nonneg (hp:p.Phase S.F):0≤S.E p:=by
 simpa using le_sub_iff_add_le.mp
  ((S.ξ_lower hp le_rfl le_rfl).trans (S.ξ_upper hp le_rfl le_rfl))
lemma tendsto_ξ (hp:p.Phase S.F)
  {ι:Type*} {l:Filter ι} {f g:ι → ℝ} (hf:Tendsto f l atTop) (hg:Tendsto g l atTop):
  Tendsto (fun i => S.ξ (f i) (g i) p) l (𝓝 (S.E p-p.mu*p.nu)):=by
 refine tendsto_order.mpr ⟨fun _ h => ?_,fun _ h => ?_⟩
 · obtain ⟨a,b,ha,hb,h⟩:=S.exists_lt_ξ h
   filter_upwards [hf.eventually (eventually_ge_atTop a),
    hg.eventually (eventually_ge_atTop b)] with i hi hi'
   exact h.trans_le (S.ξ_mono hp ha.le hb.le hi hi')
 · filter_upwards [hf.eventually (eventually_ge_atTop p.nu),
    hg.eventually (eventually_ge_atTop p.mu)] with i hi hi'
   exact (S.ξ_upper hp hi hi').trans_lt h
lemma tendsto_ξ_self (hp:p.Phase S.F):
  Tendsto (fun a => S.ξ a a p) atTop (𝓝 (S.E p-p.mu*p.nu)):=
 S.tendsto_ξ hp tendsto_id tendsto_id
lemma tendsto_fee (hp:p.Phase S.F):
  Tendsto (fun b => S.fee b p) atTop (𝓝 (S.E p-p.mu*p.nu)):=
 tendsto_of_tendsto_of_tendsto_of_le_of_le' (S.tendsto_ξ_self hp) tendsto_const_nhds
  ((eventually_ge_atTop _).mono fun b => S.ξ_le_fee hp b)
  ((eventually_gt_atTop _).mono fun _ => S.fee_le hp)
@[simp] theorem E_zero:S.E 0=0:=
 le_antisymm (by simpa using S.E_le S.upper_zero) (S.E_nonneg .zero)
lemma E_transpose (hp:p.Phase S.F):S.E p.transpose=S.E p:=by
 have h:=S.tendsto_ξ_self hp.transpose
 simp only [S.ξ_transpose hp,Profile.mu_transpose,Profile.nu_transpose,mul_comm p.nu] at h
 exact sub_left_inj.mp (tendsto_nhds_unique h (S.tendsto_ξ_self hp))
lemma E_scale (hp:p.Phase S.F) {t:ℝ} (ht:0≤t):
  S.E (t•p)=t^2*S.E p:=by
 rcases ht.eq_or_lt with rfl | ht
 · simp
 have ht':=tendsto_id.const_mul_atTop ht
 have h:=S.tendsto_ξ (hp.smul ht.le) ht' ht'
 simp only [S.ξ_scale hp ht,Profile.mu_smul,Profile.nu_smul,id_eq] at h
 linear_combination tendsto_nhds_unique h ((S.tendsto_ξ_self hp).const_mul (t^2))
lemma E_right (hp:p.Phase S.F) (z:TimeAxis):
  S.E (p.right z)=z.R*S.E p:=by
 have h:=S.tendsto_ξ (hp.right z) (tendsto_id.const_mul_atTop z.R_pos) tendsto_id
 simp only [S.ξ_right hp z,Profile.mu_right,Profile.nu_right,id_eq] at h
 linear_combination tendsto_nhds_unique h ((S.tendsto_ξ_self hp).const_mul z.R)
lemma E_U (hp:p.Phase S.F) (z:TimeAxis):S.E (p.U z)=S.E p:=by
 rw [Profile.U,S.E_scale (hp.right z) (Real.exp_pos _).le,S.E_right hp,
  TimeType.R, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
 ring_nf
 rw [Real.exp_zero,one_mul]
lemma cod_tri_lower (hp:p.Phase S.F) (ha:p.nu≤a) (hb:p.mu≤b):
  (a-p.nu)*(b-p.mu)-S.E p≤cod (S.tri a b p):=by
 have h:=S.ξ_upper hp ha hb
 unfold ξ at h
 linear_combination h
omit [S.Tame] in
lemma cod_tri_upper (hp:p.Phase S.F) (ha:p.nu≤a) (hb:p.mu≤b):
  cod (S.tri a b p)≤(a-p.nu)*(b-p.mu):=by
 have h:=S.ξ_lower hp ha hb
 unfold ξ at h
 linear_combination h
omit [S.Tame] in
lemma cod_tri_le (hp:p.Phase S.F) (a b:ℝ):
  cod (S.tri a b p)≤(a-p.nu)⁺ * (b-p.mu)⁺ := by
 have h:=mul_nonneg (posPart_nonneg (a-p.nu)) (posPart_nonneg (b-p.mu))
 rcases le_total a p.nu with ha | ha
 · rw [S.tri_top_of_nu _ hp ha,cod_top]
   exact h
 rcases le_total b p.mu with hb | hb
 · rw [S.tri_top_of_mu _ hp.nonneg hb,cod_top]
   exact h
 rw [posPart_of_nonneg (sub_nonneg.mpr ha),posPart_of_nonneg (sub_nonneg.mpr hb)]
 exact S.cod_tri_upper hp ha hb
def edgeNum (a:ℝ) (p:Profile):ℝ:=a*p.mu+S.fee a p.transpose
lemma edge_tendsto (hp:p.Phase S.F) (ha:p.nu≤a):
  Tendsto (fun b => size (S.tri a b p)-b*p.nu) atTop (𝓝 (S.edgeNum a p)):=by
 have h:=S.ξ_fee hp.transpose (by simpa using ha:p.transpose.mu≤a)
 refine ((tendsto_const_nhds (x:=a*p.mu)).add h).congr' ?_
 filter_upwards [eventually_ge_atTop 0] with b hb
 rw [S.ξ_transpose hp,S.ξ_size _ (hp.nu_nonneg.trans ha) hb]
 ring
lemma edgeNum_tendsto (hp:p.Phase S.F):
  Tendsto (fun a => S.edgeNum a p-a*p.mu) atTop (𝓝 (S.E p-p.mu*p.nu)):=by
 simpa [edgeNum,S.E_transpose hp,mul_comm p.nu] using S.tendsto_fee hp.transpose
variable [S.Affine]
lemma tendsto_phi_left (hp:p.Phase S.F) (hb:p.mu<b):
  Tendsto (fun a => (a-p.nu)*(b-p.mu)-cod (S.tri a b p)) atTop (𝓝 (S.E p)):=by
 have h:=(S.ξ_fee hp hb.le).add (tendsto_const_nhds (x:=p.mu*p.nu))
 rw [fee,S.cost_slot hp hb,show (b-p.mu)*p.nu+S.E p-b*p.nu+p.mu*p.nu=S.E p by ring]
  at h
 refine h.congr fun a => ?_
 unfold ξ
 ring
lemma tendsto_phi_right (hp:p.Phase S.F) (ha:p.nu<a):
  Tendsto (fun b => (a-p.nu)*(b-p.mu)-cod (S.tri a b p)) atTop (𝓝 (S.E p)):=by
 simpa [S.cod_tri_transpose _ _ hp,S.E_transpose hp,mul_comm _ (a-p.nu)] using
  S.tendsto_phi_left hp.transpose (by simpa using ha:p.transpose.mu<a)
end BSD.P2.Edges.Opp.Stage
end CurveBSD
end
end
end
section
open Filter
open CurveBSD
namespace CurveBSD
open CurveBSD
open Set Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace BSD.P2.Edges.Opp.Stage
open SharedCat
open P1
variable {O:H.Arith}
variable (S:Stage O) [S.Laws]
private def band_BXb2823bb3e511 (g:S.F.G) (x y:ℝ) (h:x<y):Profile:=
 TimeCell.profile ⟨S.F,g,x,y,h⟩
omit [S.Laws] in
private lemma band_phase (g:S.F.G) (x y:ℝ) (h:x<y):
  (band_BXb2823bb3e511 S g x y h).Phase S.F:=
 ⟨TimeCell.profile_nonneg _,TimeCell.compact_profile _,
  TimeCell.atLevel_profile _,TimeCell.bv_profile _⟩
omit [S.Laws] in
private lemma band_apply (g:S.F.G) (x y:ℝ) (h:x<y) (z:TimeAxis):
  band_BXb2823bb3e511 S g x y h z=if z.t∈Ico x y∧S.F.res z.g=g then 1 else 0:=by
 rw [band_BXb2823bb3e511,TimeCell.profile_apply,indicator]
 exact if_congr Iff.rfl rfl rfl
private def BandBound (a b R D:ℝ):Prop:=
 ∀ g x y h,a≤x → y≤b → y-x≤R → S.Upper (band_BXb2823bb3e511 S g x y h) D
variable {a b D:ℝ}
private lemma single (k:BandBound S a b (b-a) D) (d:0≤D)
  (g:S.F.G) (G:StairGrid) (ha:a≤G.pt 0) (hb:G.pt G.n≤b)
  (f:ℝ → ℝ) (hf:0≤f) (hs:Function.support f⊆G.span)
  {C:ℝ} (hv:VariationBound f univ C):
  ∃ q:Profile,q.Phase S.F∧S.Upper q ((C*C+C*C)*D) ∧
   ∀ z,q z=if S.F.res z.g=g then G.step (fun i => f (G.pt i)) z.t else 0:=by
 let P (r:ℝ → ℝ) (w:ℝ):Prop:=
  ∃ q:Profile,q.Phase S.F∧S.Upper q (w*D) ∧
   ∀ z,q z=if S.F.res z.g=g then r z.t else 0
 have hz:P 0 0:=⟨0, .zero,by simpa using S.upper_zero,by simp⟩
 have vh:=G.variationBound_step_sample hv hs G.pt
  (fun i hi => Ico_subset_Icc_self (G.pt_mem hi))
 have vb (x) (_:x∈univ) : ‖G.step (fun i => f (G.pt i)) x‖ ≤ C:=
  vh.norm_le_of_compact (G.compact_step _) x
 have vs:VariationBound (fun x => (G.step (fun i => f (G.pt i)) x)^2) univ (C*C+C*C):=
  by simpa only [sq] using vh.mul vh hv.nonneg hv.nonneg vb vb
 suffices hstep : ∃ w≤C*C+C*C,P (G.step (fun i => f (G.pt i))) w by
  obtain ⟨_,hw,q,hq,hU,he⟩:=hstep
  exact ⟨q,hq,hU.mono (mul_le_mul_of_nonneg_right hw d),he⟩
 refine ⟨_,G.ascent_le _ vs,G.layers _ (fun _ _ => hf _) P hz ?_⟩
 rintro r w ⟨q,hq,hU,he⟩ i j hij hj s t ht hst h
 have hia:=ha.trans (G.pt_le (Nat.zero_le i) (hij.le.trans hj))
 have hjb:=(G.pt_le hj le_rfl).trans hb
 have bq:=band_phase S g _ _ (G.pt_lt hij hj)
 have bu:=k g _ _ (G.pt_lt hij hj) hia hjb (sub_le_sub hjb hia)
 unfold P
 rw [add_mul]
 refine ⟨_,hq.sup (bq.smul (ht.trans hst)),hU.raise bu hq bq ht hst ?_, ?_⟩
 · apply Profile.ext; intro z
   by_cases hz:z.t∈Ico (G.pt i) (G.pt j)∧S.F.res z.g=g
   · simp only [Profile.inf_apply,Profile.smul_apply,he,band_apply,ite_eq_left hz,
      ite_eq_left hz.2,h _ hz.1,mul_one,min_eq_left hst]
   · simp only [Profile.inf_apply,Profile.smul_apply,band_apply,ite_eq_right hz,mul_zero]
     exact min_eq_right (show 0≤q z from hq.nonneg z)
 · intro z
   simp [band_apply,he,indicator]
   grind
variable {p:Profile}
private lemma one (hp:p.Phase S.F) {a b:ℝ} (hab:a<b) (g:S.F.G)
  (hs : ∀ z,p z≠0 → z.t∈Ico a b∧S.F.res z.g=g)
  (k:BandBound S a b (b-a) D) (d:0≤D):
  ∃ C,S.Upper p C:=by
 obtain ⟨M,hM⟩:=p.bounded
 obtain ⟨y,hy⟩:=S.F.surjective_res g
 let f (x:ℝ):=p ⟨x,y⟩
 let G:=StairGrid.uniform hab
 let H:=M•band_BXb2823bb3e511 S g a b hab
 have hH:=(band_phase S g a b hab).smul (show 0≤M from (abs_nonneg _).trans (hM 1))
 obtain ⟨C,hC⟩:=(hp.bv.raw hp.compact y).exists_variationBound
 have hsup (n):Function.support f⊆(G n).span:=by
  rw [StairGrid.span_uniform]
  exact fun _ h => (hs _ h).1
 choose q hq hu he using fun n => single S k d g (G n)
  (by simp [G]) (by simp [G]) f (fun x => hp.nonneg _) (hsup n) hC
 have focus (n) (z:TimeAxis):
   q n z=0∧p z=0 ∨
   ∃ r:ℝ,dist r z.t≤(b-a)/(n+1:ℝ)∧q n z=p ⟨r,z.g⟩∧H z=M:=by
  rw [he]
  split_ifs with hz
  · by_cases j:z.t∈(G n).span
    · obtain ⟨i,l,c⟩:=(G n).exists_cell j
      rw [(G n).step_eq _ l c]
      rw [StairGrid.span_uniform] at j
      refine .inr ⟨_,?_,hp.level (TimeType.ext rfl (hy.trans hz.symm)),?_⟩
      · rw [← StairGrid.mesh_uniform hab n i,dist_comm,Real.dist_eq,
         abs_of_nonneg (sub_nonneg.mpr c.1)]
        exact sub_le_sub_right c.2.le _
      · simp [H,band_apply,j,hz]
    · refine .inl ⟨(G n).step_eq_zero _ j,?_⟩
      rw [StairGrid.span_uniform] at j
      exact by_contra fun h => j (hs _ h).1
  · exact .inl ⟨rfl,by_contra fun h => hz (hs _ h).2⟩
 have ht : ∀ᵐ z,Tendsto (fun n => q n z) atTop (𝓝 (p z)):=by
  filter_upwards [hp.bv.ae_continuousAt] with z hz
  have h:=(p.continuousAt_iff_slice z).mp hz
  intro X hX
  obtain ⟨r,hr,g⟩:=Metric.eventually_nhds_iff.mp (h.eventually hX)
  rw [mem_map]
  filter_upwards [(StairGrid.tendsto_mesh_uniform a b).eventually (gt_mem_nhds hr)] with n hn
  change q n z∈X
  rcases focus n z with ⟨e,d⟩ | ⟨_,i,e,_⟩
  · rw [e,← d]; exact mem_of_mem_nhds hX
  · rw [e]; exact g (i.trans_lt hn)
 have hi n z : |q n z| ≤ H z:=by
  rcases focus n z with ⟨e,_⟩ | ⟨_,_,e,l⟩
  · rw [e,abs_zero]; exact hH.nonneg z
  · rw [e,l]; exact hM _
 refine ⟨_,S.upper_closed (l:=atTop) hp.nonneg (Eventually.of_forall fun n => (hq n).nonneg) ?_ ?_
  tendsto_const_nhds (Eventually.of_forall hu).frequently⟩
 · rw [← Profile.mu_zero]
   refine tendsto_integral_of_dominated_convergence _
    (fun _ => (Profile.measurable _).aestronglyMeasurable) (H.integrable.add p.integrable.abs)
    (fun n => Eventually.of_forall fun z => ?_) ?_
   · rw [Profile.abs_apply,Profile.sub_apply,Real.norm_eq_abs,abs_abs]
     exact (abs_sub _ _).trans (add_le_add_left (hi n z) _)
   · filter_upwards [ht] with z hz
     simpa using (hz.sub_const (p z)).abs
 · refine tendsto_integral_of_dominated_convergence _
    (fun n => (q n).integrable_R.aestronglyMeasurable) H.integrable_R
    (fun n => Eventually.of_forall fun z => ?_) ?_
   · rw [Real.norm_eq_abs,abs_mul,abs_of_pos z.R_pos]
     exact mul_le_mul_of_nonneg_left (hi n z) z.R_pos.le
   · filter_upwards [ht] with z hz
     exact hz.const_mul z.R
private def Paid (p:Profile) (s:Set TimeAxis):=
 ∃ q:Profile,q.Phase S.F∧(∃ C,S.Upper q C)∧(q:TimeAxis → ℝ)=s.indicator p
private lemma paid_union {ι:Type*} (s:ι → Set TimeAxis)
  (hd:Pairwise (Function.onFun Disjoint s)) (h : ∀ i,S.Paid p (s i)) [Finite ι]:
  S.Paid p (⋃ i,s i):=by
 let:=Fintype.ofFinite ι
 suffices ∀ t:Finset ι,S.Paid p (⋃ i∈t,s i) by simpa using this Finset.univ
 intro t
 induction t using Finset.induction with
 | empty =>
   refine ⟨0,.zero,⟨_,S.upper_zero⟩,?_⟩
   funext z
   simp
 | @insert i t hn ih =>
   obtain ⟨q,hq,⟨_,a⟩,e⟩:=h i
   obtain ⟨r,hr,⟨_,b⟩,f⟩:=ih
   have d:Disjoint (s i) (⋃ j∈t,s j):=
    disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
     hd (fun he => hn (he.symm ▸ hj))
   simp only [Finset.set_biUnion_insert]
   refine ⟨_,hq.sup hr,⟨_,a.sup b hq hr ?_⟩, ?_⟩
   · apply Profile.ext; intro z
     rw [Profile.inf_apply,Profile.zero_apply]
     by_cases hz:z∈s i
     · rw [f,indicator_of_notMem (disjoint_left.mp d hz)]
       exact min_eq_right (hq.nonneg z)
     · rw [e,indicator_of_notMem hz]; exact min_eq_left (hr.nonneg z)
   · funext z
     rw [Profile.sup_apply]
     by_cases hz:z∈s i
     · rw [f,indicator_of_notMem (disjoint_left.mp d hz),
        max_eq_left (show 0≤q z from hq.nonneg z),e,
        indicator_of_mem hz,indicator_of_mem (mem_union_left _ hz)]
     · rw [e,indicator_of_notMem hz,max_eq_right (show 0≤r z from hr.nonneg z),f]
       simp [indicator,hz]
lemma tame_of_short
  (hshort : ∀ a b:ℝ, ∃ D≥0, ∀ g x y (h:x<y),a≤x → y≤b → y-x≤0.54 →
   S.Upper (TimeCell.profile ⟨S.F,g,x,y,h⟩) D):
  S.Tame where
 upper {p} hp:=by
  obtain ⟨L,hL⟩:=hp.compact
  have h : -|L| < |L| + 1:=by linarith [abs_nonneg L]
  obtain ⟨n,hn⟩:=((StairGrid.tendsto_mesh_uniform (-|L|) (|L|+1)).eventually
   (ge_mem_nhds (by norm_num:(0:ℝ)<0.54))).exists
  let G:=StairGrid.uniform h n
  let s (j:Fin G.n×S.F.G):Set TimeAxis:=
   {z | z.t∈G.cell j.1∧S.F.res z.g=j.2}
  have cov:Function.support (p:TimeAxis → ℝ) ⊆ ⋃ j,s j:=by
   intro z hz
   obtain ⟨h1,h2⟩:=abs_le.mp ((hL z hz).trans (le_abs_self L))
   have m:z.t∈G.span:=by
    rw [StairGrid.span_uniform]
    exact ⟨h1,h2.trans_lt (lt_add_one _)⟩
   obtain ⟨i,hi,g⟩:=G.exists_cell m
   exact mem_iUnion.mpr ⟨⟨⟨i,hi⟩,_⟩,g,rfl⟩
  suffices S.Paid p (⋃ j,s j) by
   obtain ⟨q,-,u,e⟩:=this
   have:q=p:=by apply Profile.ext; intro z; rw [e,indicator_eq_self.mpr cov]
   rwa [← this]
  apply S.paid_union
  · intro i j ne
    refine disjoint_left.mpr fun z a b => ne (Prod.ext (Fin.ext ?_) (a.2.symm.trans b.2))
    by_contra g
    exact disjoint_left.mp (G.disjoint_cell i.1.2 j.1.2 g) a.1 b.1
  rintro ⟨⟨i,hi⟩,g⟩
  obtain ⟨M,hM⟩:=p.bounded
  have hi':=G.pt_lt (Nat.lt_succ_self i) hi
  let q:=p⊓M•band_BXb2823bb3e511 S g _ _ hi'
  have hq:q.Phase S.F:=hp.inf ((band_phase S g _ _ hi').smul
   ((abs_nonneg _).trans (hM 1)))
  have eq:(q:TimeAxis → ℝ)=(s (⟨i,hi⟩,g)).indicator p:=by
   funext z
   unfold q
   rw [Profile.inf_apply,Profile.smul_apply,band_apply]
   split
   · rename_i hz
     rw [indicator_of_mem (show z∈s (⟨i,hi⟩,g) from hz),mul_one,
      min_eq_left ((le_abs_self _).trans (hM z))]
   · rename_i hz
     rw [indicator_of_notMem (show z∉s (⟨i,hi⟩,g) from hz),mul_zero]
     exact min_eq_right (hp.nonneg z)
  obtain ⟨_,d,k⟩:=hshort (G.pt i) (G.pt (i+1))
  refine ⟨q,hq,S.one hq hi' g ?_ ?_ d,eq⟩
  · intro z hz
    by_contra h
    exact hz (by rw [eq,indicator_of_notMem (show z∉s (⟨i,hi⟩,g) from h)])
  · intro _ _ _ _ l r b
    rw [StairGrid.mesh_uniform] at b
    exact k _ _ _ _ l r (b.trans hn)
end BSD.P2.Edges.Opp.Stage
end
end CurveBSD
end
noncomputable section
namespace CurveBSD.BSD.P2.Edges.Opp
open SharedCat
variable {O:H.Arith} {U U' V V' W W' X X':Glass O}
def switchDrop (U V W:Glass O):Drop ((pair V (pair U W))) ((pair U (pair V W))):=
 (chain (unassDrop V U W) ((chain (((pairDrop (swapDrop U V) (reflDrop W)))) (assDrop U V W))))
def zipDrop (U V W X:Glass O):Drop ((pair (((pair U W))) (pair V X))) ((pair (((pair U V))) (pair W X))):=
 (chain (assDrop _ _ _) ((chain ((pairDrop (reflDrop U) (switchDrop V W X))) (unassDrop _ _ _))))
def zip (x:Cut ((pair (((pair U V))) (pair W X)))):Cut ((pair (((pair U W))) (pair V X))):=
 pre (zipDrop _ _ _ _) x
section Naturality
lemma unass_nat (f:Drop U U') (g:Drop V V') (h:Drop W W'):
  (chain (unassDrop U V W) ((pairDrop (((pairDrop f g))) h)))=(chain ((pairDrop f (pairDrop g h))) (unassDrop U' V' W')):=by
 have n:=congrArg (fun a => (chain (unassDrop U V W) ((chain a (unassDrop U' V' W')))))
  (ass_nat f g h)
 rw [chain_assoc, ← chain_assoc,chain_unass_ass,refl_chain,
  chain_assoc,chain_ass_unass,chain_refl] at n
 exact n.symm
lemma switch_nat (f:Drop U U') (g:Drop V V') (h:Drop W W'):
  (chain (switchDrop U V W) ((pairDrop f (pairDrop g h))))=(chain ((pairDrop g (pairDrop f h))) (switchDrop U' V' W')):=by
 unfold switchDrop
 rw [chain_assoc,chain_assoc,ass_nat,
  ← chain_assoc ((pairDrop _ _)),chain_pair,swap_nat,refl_chain,
  ← chain_assoc ((pairDrop g _)), ← unass_nat,chain_assoc,
  ← chain_assoc ((pairDrop _ _)),chain_pair,chain_refl]
lemma zip_nat (f:Drop U U') (g:Drop V V') (h:Drop W W') (i:Drop X X'):
  (chain (zipDrop U V W X) ((pairDrop (((pairDrop f g))) (pairDrop h i)))) =
   (chain ((pairDrop (((pairDrop f h))) (pairDrop g i))) (zipDrop U' V' W' X')):=by
 unfold zipDrop
 rw [chain_assoc,chain_assoc,unass_nat,
  ← chain_assoc ((pairDrop _ _)),chain_pair,switch_nat,refl_chain,
  ← chain_assoc ((pairDrop (((pairDrop f h))) _)), ← ass_nat,chain_assoc,
  ← chain_assoc ((pairDrop _ _)),chain_pair,chain_refl]
lemma zip_pre_pair (f:Drop U U') (g:Drop V V') (h:Drop W W') (i:Drop X X')
  (x:Cut ((pair (((pair U' V'))) (pair W' X')))):
  zip (pre ((pairDrop (((pairDrop f g))) (pairDrop h i))) x)=pre ((pairDrop (((pairDrop f h))) (pairDrop g i))) (zip x):=by
 rw [zip, ← pre_chain,zip_nat,pre_chain,zip]
lemma rass_pre_pair (f:Drop U U') (g:Drop V V') (h:Drop W W')
  (x:Cut ((pair U' (pair V' W')))):
  rass (pre ((pairDrop f (pairDrop g h))) x)=pre ((pairDrop (((pairDrop f g))) h)) (rass x):=by
 rw [rass, ← pre_chain,ass_nat,pre_chain,rass]
end Naturality
@[simp] theorem swap_swap (x:Cut ((pair U V))):swap (swap x)=x:=by
 rw [swap,swap, ← pre_chain,chain_swap_swap,pre_refl]
@[simp] theorem unrass_rass (x:Cut ((pair U (pair V W)))):unrass (rass x)=x:=by
 rw [unrass,rass, ← pre_chain,chain_unass_ass,pre_refl]
section
variable (x y:Cut ((pair U V)))
@[simp] theorem swap_sup:swap (x⊔y)=swap x⊔swap y:=pre_sup ..
@[simp] theorem swap_inf:swap (x⊓y)=swap x⊓swap y:=pre_inf ..
@[simp] theorem swap_top:swap (⊤:Cut ((pair U V)))=⊤:=pre_top ..
@[simp] theorem size_swap:size (swap x)=size x:=
 size_pre_of_dim (swapDrop U V) (by simp [mul_comm]) _
@[simp] theorem swap_bot:swap (⊥:Cut ((pair U V)))=⊥:=size_eq_zero.mp (by simp)
@[simp] theorem dirDist_swap:dirDist (swap x) (swap y)=dirDist x y:=dirDist_pre ..
@[simp] theorem swap_le : swap x ≤ swap y ↔ x ≤ y := pre_le_pre _
variable {x}
end
section
variable (x y:Cut ((pair U (pair V W))))
@[simp] theorem rass_sup:rass (x⊔y)=rass x⊔rass y:=pre_sup ..
@[simp] theorem rass_inf:rass (x⊓y)=rass x⊓rass y:=pre_inf ..
@[simp] theorem rass_top:rass (⊤:Cut ((pair U (pair V W))))=⊤:=pre_top ..
@[simp] theorem size_rass:size (rass x)=size x:=
 size_pre_of_dim (assDrop U V W) (by simp [mul_assoc]) _
@[simp] theorem rass_bot:rass (⊥:Cut ((pair U (pair V W))))=⊥:=size_eq_zero.mp (by simp)
@[simp] theorem dirDist_rass:dirDist (rass x) (rass y)=dirDist x y:=dirDist_pre ..
@[simp] theorem rass_le:rass x≤rass y ↔ x≤y:=pre_le_pre _
variable {x}
lemma Free.rass (hx:Free x):Free (rass x):=hx.pre _
end
section
variable (x y:Cut ((pair (((pair U V))) (pair W X))))
@[simp] theorem zip_sup:zip (x⊔y)=zip x⊔zip y:=pre_sup ..
@[simp] theorem zip_inf:zip (x⊓y)=zip x⊓zip y:=pre_inf ..
@[simp] theorem zip_top:zip (⊤:Cut ((pair (((pair U V))) (pair W X))))=⊤:=pre_top ..
@[simp] theorem size_zip:size (zip x)=size x:=
 size_pre_of_dim (zipDrop U V W X) (by simp only [dim_pair]; ac_rfl) _
@[simp] theorem zip_bot:zip (⊥:Cut ((pair (((pair U V))) (pair W X))))=⊥:=size_eq_zero.mp (by simp)
@[simp] theorem dirDist_zip:dirDist (zip x) (zip y)=dirDist x y:=dirDist_pre ..
@[simp] theorem zip_le:zip x≤zip y ↔ x≤y:=pre_le_pre _
variable {x}
lemma Free.zip (hx:Free x):Free (zip x):=hx.pre _
end
@[simp] theorem rewrite1575L153p1:BsdAux.TypeOf (@swap_plus) := @swap_plus
@[simp] theorem rewrite1575L153p2:BsdAux.TypeOf (@rass_plus) := @rass_plus
@[simp] theorem unrass_plus (x:Cut U) (y:Cut V) (z:Cut W):
  unrass ((plus (((plus x y))) z))=(plus x (plus y z)):=by rw [← rass_plus,unrass_rass]
private lemma switch_plus (x:Cut U) (y:Cut V) (z:Cut W):
  pre (switchDrop U V W) ((plus x (plus y z)))=(plus y (plus x z)):=by
 rw [switchDrop,pre_chain,pre_chain, ← rass,rass_plus,pre_pair_plus,
  ← swap,swap_plus,pre_refl, ← unrass,unrass_plus]
@[simp] theorem zip_plus (x:Cut U) (y:Cut V) (z:Cut W) (w:Cut X):
  zip ((plus (((plus x y))) (plus z w)))=(plus (((plus x z))) (plus y w)):=by
 rw [zip,zipDrop,pre_chain,pre_chain, ← unrass,unrass_plus,pre_pair_plus,
  switch_plus,pre_refl, ← rass,rass_plus]
@[simp] theorem swap_lc (x:Cut U) (V:Glass O):swap (lc x V)=rc V x:=swap_plus ..
@[simp] theorem swap_rc (U:Glass O) (y:Cut V):swap (rc U y)=lc y U:=swap_plus ..
@[simp] theorem swap_rect (x:Cut U) (y:Cut V):swap ((rect x y))=(rect y x):=by
 simp [rect,inf_comm]
private lemma three_rect (x:Cut U) (y:Cut V) (z:Cut W):
  (rect x (rect y z))=((plus x (plus ⊥ ⊥)))⊓(((plus ⊥ (plus y ⊥)))⊓((plus ⊥ (plus ⊥ z)))):=by
 simp only [rect,lc,rc,plus_inf,bot_plus_bot]
@[simp] theorem rass_rect (x:Cut U) (y:Cut V) (z:Cut W):
  rass ((rect x (rect y z)))=(rect (((rect x y))) z):=by
 rw [three_rect,rass_inf,rass_inf,rass_plus,rass_plus,rass_plus]
 simp only [rect,lc,rc,inf_plus,bot_plus_bot,inf_assoc]
private lemma four_rect (x:Cut U) (y:Cut V) (z:Cut W) (w:Cut X):
  (rect (((rect x y))) (rect z w)) =
   (((plus (((plus x ⊥))) (plus ⊥ ⊥)))⊓((plus (((plus ⊥ y))) (plus ⊥ ⊥)))) ⊓
   (((plus (((plus ⊥ ⊥))) (plus z ⊥)))⊓((plus (((plus ⊥ ⊥))) (plus ⊥ w)))):=by
 simp only [rect,lc,rc,inf_plus,plus_inf,bot_plus_bot]
@[simp] theorem zip_rect (x:Cut U) (y:Cut V) (z:Cut W) (w:Cut X):
  zip ((rect (((rect x y))) (rect z w)))=(rect (((rect x z))) (rect y w)):=by
 rw [four_rect,four_rect]
 simp only [zip_inf,zip_plus]
 ac_rfl
end CurveBSD.BSD.P2.Edges.Opp
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp
open H hiding Cut
open SharedCat
variable {A:Arith} [Gigs A] {U V:Glass A} {m:Scale}
abbrev Seam (m:Scale) (U V:Glass A):=Frame m ((pair U V))
namespace Frame
variable (S:Seam m U V)
def cap (x:Series U) (y:Series V):=res S (fun n => (plus (x n) (y n)))
def Lc (r:Series V) (x:Cut U):=S.cap (fun _ => x) r
def Rc (r:Series U) (y:Cut V):=S.cap r (fun _ => y)
structure LFill (r:Series V):Prop where
 scale:m.Goes (fun n => cod (r n)) 1
 fill:cod (S.Lc r ⊥)=dim U
def Compatible (S:Seam m U U) (r:Series U) (x:Cut U):=
 S.Lc r x=S.Rc r x
structure Twin (S:Seam m U U) (r:Series U):Prop where
 left:S.LFill r
 cheap:Cheap m r
 bot:S.Compatible r ⊥
lemma cap_mono {x x':Series U} {y y':Series V}
  (h : ∀ᶠ n in ultra,x n≤x' n∧y n≤y' n):
  S.cap x y≤S.cap x' y':=
 S.mono (h.mono fun _ h => plus_mono h.1 h.2)
lemma cap_dr (x:Series U) (y:Series V) (a:Series U) (b:Series V):
  m.Goes (fun n => dirDist (S.d n⊓((plus (x n) (y n)))) ((plus (a n) (b n))))
   (dirDist (S.cap x y) (S.cap a b)):=
 S.dr _ _
lemma cap_cod (x:Series U) (y:Series V):
  m.Goes (fun n => dirDist (S.d n) ((plus (x n) (y n))))
   (cod (S.cap x y)):=
 S.cod_res _
@[simp] theorem Lc_top (r:Series V):S.Lc r ⊤=⊤:=by simp [Lc,cap,res_top]
lemma Lc_inf (r:Series V) (x y:Cut U):
  S.Lc r (x⊓y)=S.Lc r x⊓S.Lc r y:=by
 simp only [Lc,cap,inf_plus,res_inf]
lemma Rc_inf (r:Series U) (x y:Cut V):
  S.Rc r (x⊓y)=S.Rc r x⊓S.Rc r y:=by
 simp only [Rc,cap,plus_inf,res_inf]
lemma Lc_mono (r:Series V) {x y:Cut U} (h:x≤y):
  S.Lc r x≤S.Lc r y:=
 S.cap_mono (Eventually.of_forall fun _ => ⟨h,le_rfl⟩)
lemma fill_of {k:Series V}
  (unit:m.Goes (fun n => cod (k n)) 1)
  (h:m.Goes (fun n => cod (S.d n⊔(plus ⊥ (k n)))) 0):
  S.LFill k:=by
 refine ⟨unit,(S.cap_cod _ _).eq ?_⟩
 simp only [dirDist_cod,cod_plus,cod_bot]
 simpa using (unit.const_mul (dim U)).sub h
variable {S} {r:Series V}
namespace LFill
variable (h:S.LFill r)
include h
lemma dr_le (x y):dirDist (S.Lc r x) (S.Lc r y)≤dirDist x y:=by
 simpa only [mul_one,Lc] using (S.cap_dr (fun _ => x) r (fun _ => y) r).le
  (h.scale.const_mul (dirDist x y)) (Eventually.of_forall fun _ =>
   (dirDist_mono_left inf_le_right _).trans_eq (dirDist_plus_left ..))
lemma cod_eq (x):cod (S.Lc r x)=cod x:=by
 have g:=h.dr_le x ⊥
 rw [dirDist_cod,sup_of_le_left (S.Lc_mono r bot_le),h.fill,
  dirDist_cod,cod_bot,sup_bot_eq,sub_le_sub_iff_left] at g
 exact (by simpa using h.dr_le ⊤ x:cod (S.Lc r x)≤cod x).antisymm g
def lens:Lens U (carrier S) where
 app:=S.Lc r
 top:=S.Lc_top r
 dr x y:=by rw [dirDist_cod', ← Lc_inf,h.cod_eq,h.cod_eq,dirDist_cod']
lemma amp (cheap:Cheap m r):
  ∃ P:Amp U (Gigs.limit A), ∃ d:Drop (carrier S) P.room,
   ∀ x,pre d (P.view x)=S.Lc r x:=by
 simpa only [pre_refl,Lc,cap] using
  Gigs.cover S (reflDrop _) r cheap h.scale (by simp only [pre_refl]; exact h.fill)
end LFill
variable {S:Seam m U U} {r:Series U} {x y:Cut U}
lemma Compatible.inf (hx:S.Compatible r x) (hy:S.Compatible r y):
  S.Compatible r (x⊓y):=by
 unfold Compatible at *
 rw [Lc_inf,Rc_inf,hx,hy]
namespace Twin
variable (h:S.Twin r)
include h
lemma comparison:
    ∃ P Q:Amp U (Gigs.limit A), ∃ k:Drop P.room Q.room,IsIso k.emb ∧
      ∀ x,S.Compatible r x ↔ P.view x=Q.view.through k x:=by
  obtain ⟨P,d,ed⟩:=h.left.amp h.cheap
  obtain ⟨Q,g,eg⟩ : ∃ Q:Amp U (Gigs.limit A), ∃ g:Drop (carrier S) Q.room,
      ∀ x,pre g (Q.view x)=S.Rc r x:=by
    simpa only [← swap.eq_def,swap_plus,Rc,cap] using
      Gigs.cover S (swapDrop _ _) r h.cheap h.left.scale
        (by simp only [← swap.eq_def,swap_plus]
            change cod (S.Rc r ⊥)=_
            rw [← h.bot,h.left.fill])
  obtain ⟨k,hk,_,i⟩:=d.equate g
    (by rw [← P.full, ← Q.full,ed,eg]; exact h.bot)
  refine ⟨P,Q,k,i,fun x => ?_⟩
  rw [Compatible,← ed,← eg,← hk,pre_chain,pre_eq_pre,Lens.through_app]
lemma sup (hx:S.Compatible r x) (hy:S.Compatible r y):
  S.Compatible r (x⊔y):=by
 obtain ⟨P,Q,k,_,e⟩:=h.comparison
 rw [e] at *
 rw [P.view.sup,hx,hy,Lens.sup]
lemma closed:IsClosed {x | S.Compatible r x}:=by
 obtain ⟨P,Q,k,_,e⟩:=h.comparison
 simp_rw [e]
 exact isClosed_eq P.view.continuous (Lens.continuous _)
lemma iSup {ι:Type*} (f:ι → Cut U) (g : ∀ i,S.Compatible r (f i)):
  S.Compatible r (⨆ i,f i):=
 h.closed.mem_of_tendsto (tendsto_finset_sup f)
  (Eventually.of_forall fun _ =>
   Finset.sup_induction h.bot (fun _ hx _ => h.sup hx) (fun i _ => g i))
end Twin
end Frame
namespace Lens.Pure
open MeasureTheory
variable {B:Arith} {W:Glass B} {f:Lens U W} {x:Cut U}
omit [Gigs A]
private lemma wins (p:f.Pure) (hx:Ratl x) {y} {d:ℝ} (h:Wins ⊥ (pr x) d (pr y)):
  Wins ⊥ (pr (f x)) d (pr (f y)):=by
 have hy:Ratl y:=h.rational
 refine ⟨p.rat hy,bot_le,f.mono h.upper,?_⟩
 have g:=congrFun (p.grade hx.band_top) d
 rw [f.top,put_top,put_top] at g
 change _=Hcut _ d
 rw [g,Hcut,← h.value,cutChi,cutChi,← cod_pr,f.cod_eq,cod_pr y,
  neg_inj.mp (p.pay hy)]
private lemma winner_unique (hx:Ratl x) {s:ℝ} (na:sigma (layer x ⊤) {s}=0)
  {y} (h:Wins ⊥ (pr x) (-s) y):
  y=betweenGE ⊥ (pr x) s:=by
 refine eq_of_le_of_size_le h.le_GE (le_trans ?_ (size_mono h.GT_le))
 have e:Set.Ici s \ {s}=Set.Ioi s:=by ext; simp
 have r:(sigma (layer x ⊤)).real (Set.Ioi s)=(sigma (layer x ⊤)).real (Set.Ici s):=by
  rw [Measure.real,Measure.real,← e,measure_sdiff_null na]
 rw [hx.band_top.open_tail,hx.band_top.tail,sub_left_inj] at r
 exact r.ge
private lemma nonatoms (μ:Measure ℝ) [SFinite μ] (s:ℝ):
  ∃ᶠ t in 𝓝[<] s,μ {t}=0:=by
 intro no
 obtain ⟨a,ha,h⟩:=(nhdsLT_basis s).mem_iff.mp no
 have bad:(Set.Ioo a s).Countable:=
  (Measure.countable_meas_level_set_pos (μ:=μ) measurable_id).mono fun _ ht =>
   pos_iff_ne_zero.mpr (h ht)
 have v:=bad.measure_zero volume
 rw [Real.volume_Ioo] at v
 exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne' v
lemma high_nat (p:f.Pure) (hx:Ratl x) (d:ℝ):
  f (high x d)=high (f x) d:=by
 let a (s:ℝ):=du U (betweenGE ⊥ (pr x) s)
 have u:Tendsto a (𝓝[<] (-d)) (𝓝 (high x d)):=
  let b:=hasRational_bot (pr x)
  b.tendsto_GE b.winsGE _
 refine tendsto_nhds_unique_of_frequently_eq ((f.continuous.tendsto _).comp u)
  (g:=fun s => du W (betweenGE ⊥ (pr (f x)) s))
  (let b:=hasRational_bot (pr (f x)); b.tendsto_GE b.winsGE _) ?_
 exact (nonatoms _ _).mono fun s na =>
  winner_unique (p.rat hx) na (p.wins hx (y:=a s) ((hasRational_bot _).winsGE s))
end Lens.Pure
lemma Frame.Twin.high {S:Seam m U U} {r:Series U} (h:S.Twin r) {x}
  (hx:S.Compatible r x) (rx:Ratl x) (d:ℝ):
  S.Compatible r (high x d):=by
 obtain ⟨P,Q,k,_,e⟩:=h.comparison
 rw [e] at hx ⊢
 rw [P.pure.high_nat rx,(Q.pure.through k).high_nat rx,hx]
end BSD.P2.Edges.Opp
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp
open H hiding Cut
open SharedCat
variable {A:Arith} [Gigs A] {U V Z:Glass A} {m:Scale}
abbrev across (f:Drop U Z) (V:Glass A):=(pairDrop f (reflDrop V))
section
variable {S:Seam m U V} {T:Seam m Z V} {f:Drop U Z}
omit [Gigs A] in
lemma pre_across (f:Drop U Z) (x:Cut Z) (y:Cut V):
  pre (across f V) ((plus x y))=(plus (pre f x) y):=by rw [across,pre_pair_plus,pre_refl]
namespace Onto
def drop {S:Frame m U} {T:Frame m Z} (h:Onto S T f):Drop (carrier S) (carrier T):=
 (Gigs.realize_drop f h).choose
lemma pre_res {S:Frame m U} {T:Frame m Z} (h:Onto S T f) (y:Series Z):
  pre h.drop (res T y)=res S (fun n => pre f (y n)):=
 (Gigs.realize_drop f h).choose_spec y
lemma pre_cap (h:Onto S T (across f V)) (y z):
  pre h.drop (T.cap y z)=S.cap (fun n => pre f (y n)) z:=by
 simp only [Frame.cap,h.pre_res,pre_across]
lemma pre_lc (h:Onto S T (across f V)) (k y):
  pre h.drop (T.Lc k y)=S.Lc k (pre f y):=h.pre_cap _ _
lemma represent {S:Frame m U} {T:Frame m Z} (h:Onto S T f)
  (x:Cut (carrier T)) (p:Series U) (e:pre h.drop x=res S p):
  ∃ q:Series Z,x=res T q:=by
 choose q eq using fun n => pre_full f (le_sup_left (b:=S.d n⊓p n))
 refine ⟨q,?_⟩
 rw [← pre_eq_pre h.drop,h.pre_res]
 have z:=S.dr (fun _ => pre f ⊥) p
 rw [← h.pre_res (fun _ => ⊥),res_bot,← e,dirDist_pre,bot_dirDist] at z
 rw [e]
 refine le_antisymm (S.le_res (Eventually.of_forall fun n => by rw [← eq]; exact le_sup_right)) ?_
 refine dirDist_nonpos.mp ((S.dr _ _).le z (Eventually.of_forall fun n => ?_))
 rw [← eq,← inf_sup_assoc_of_le _ inf_le_left,dirDist_sup_of_le _ inf_le_right]
end Onto
end
structure Dup (S:Seam m U V) (T:Seam m Z V) (r:Series V) (f:Drop U Z):Prop where
 fill:S.LFill r
 cheap:Cheap m r
 onto:Onto S T (across f V)
 kernel:S.Lc r ⊥=S.Lc (fun _ => ⊥) (pre f ⊥)
namespace Dup
variable {S:Seam m U V} {T:Seam m Z V} {r:Series V} {f:Drop U Z}
variable (D:Dup S T r f)
lemma exists_lens:
  ∃ i:Lens U (carrier T),i.Pure∧i ⊥=⊥ ∧
   ∀ x,pre D.onto.drop (i x)=S.Lc r x:=by
 obtain ⟨P,d,hd⟩:=D.fill.amp D.cheap
 have bot:T.Lc (fun _ => ⊥) ⊥=⊥:=by simp [Frame.Lc,Frame.cap,res_bot]
 obtain ⟨k,hk,hb,-⟩:=D.onto.drop.equate d
  (by rw [← P.full,hd,D.kernel, ← D.onto.pre_lc,bot])
 exact ⟨P.view.through k,P.pure.through k,by simp [P.full,hb],
  fun _ => by rw [Lens.through_app,← pre_chain,hk,hd]⟩
def chart:=D.exists_lens.choose
lemma pure:D.chart.Pure:=D.exists_lens.choose_spec.1
lemma full:D.chart ⊥=⊥:=D.exists_lens.choose_spec.2.1
lemma pre_chart (x):pre D.onto.drop (D.chart x)=S.Lc r x:=
 D.exists_lens.choose_spec.2.2 _
lemma eq_cap (x y z):
  D.chart x=T.cap y z ↔ S.Lc r x=S.cap (fun n => pre f (y n)) z:=by
 rw [← pre_eq_pre D.onto.drop,D.pre_chart,D.onto.pre_cap]
variable {k:Series V} (h:T.LFill k)
def link:Link U Z (Gigs.limit A):=⟨_,D.chart,D.full,h.lens⟩
lemma sends (x y):
  (D.link h).Sends x y ↔ D.chart x≤T.Lc k y := .rfl
lemma sends_of {x y} {z:Cut V}
  (incl:D.chart x≤T.cap (fun _ => y) (fun _ => z))
  (hz : ∀ᶠ n in ultra,z≤k n):
  (D.link h).Sends x y:=
 (D.sends ..).mpr (incl.trans (T.cap_mono (hz.mono fun _ i => ⟨le_rfl,i⟩)))
lemma integral (cheap:Cheap m k):(D.link h).Integral:=
 ⟨D.pure,h.amp cheap⟩
variable {U' Z':Glass A} {S':Seam m U' V} {T':Seam m Z' V} {f':Drop U' Z'}
lemma square (D':Dup S' T' r f') (h':T'.LFill k)
    (u:Drop U' U) (v:Drop Z' Z) (comm:(chain u f)=(chain f' v))
    (g:Onto S' S (across u V)):
    (D.link h).Square (D'.link h') u v:=by
  obtain ⟨d,e⟩:=D'.onto.drop.factor ((chain g.drop D.onto.drop))
    (by rw [← D.full,pre_chain,D.pre_chart,g.pre_lc,← D'.full,D'.pre_chart]
        exact S'.Lc_mono _ bot_le)
  refine ⟨d, ?_, ?_⟩
  · intro x
    change pre d (D.chart _)=D'.chart _
    rw [← pre_eq_pre D'.onto.drop,← pre_chain,e,pre_chain,D.pre_chart,g.pre_lc,D'.pre_chart]
  · intro y
    change pre d (T.Lc ..)=T'.Lc ..
    rw [← pre_eq_pre D'.onto.drop,← pre_chain,e,pre_chain,D.onto.pre_lc,g.pre_lc,
      ← pre_chain,comm,pre_chain,D'.onto.pre_lc]
lemma represent {x z} (i:D.chart x≤res T z):
  ∃ y,D.chart x=res T y∧y≤z:=by
 obtain ⟨y,e⟩:=D.onto.represent _ _ (D.pre_chart x)
 exact ⟨_,by rw [res_inf,← e,inf_of_le_left i],fun _ => inf_le_right⟩
end Dup
end BSD.P2.Edges.Opp
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp
open H hiding Cut
open SharedCat
variable {A:Arith} {U V W X:Glass A} {m s:Scale}
def pairPlus (a:Series U) (b:Series W):Series ((pair U W)):=
 fun n => (plus (a n) (b n))
lemma Cheap.pair {a:Series U} {b:Series W} (h:Cheap m a) (g:Cheap s b)
  (u:m.Goes (fun n => cod (a n)) 1) (v:s.Goes (fun n => cod (b n)) 1):
  Cheap (m*s) (pairPlus a b):=by
 refine ⟨fun n => (h.rat n).plus (g.rat n),?_⟩
 simp only [pairPlus,cost_plus (h.rat _) (g.rat _)]
 simpa using (h.cheap.mul v).add (u.mul g.cheap)
namespace Frame
variable (S:Seam m U V) (T:Seam s W X)
def pair:Seam (m*s) ((pair U W)) ((pair V X)) where
 d n:=zip ((rect (S.d n) (T.d n)))
 free n:=((S.free n).rect (T.free n)).zip
 small:=by
  obtain ⟨_,h⟩:=S.small
  obtain ⟨_,g⟩:=T.small
  simp only [size_zip,size_rect]
  exact ⟨_,h.mul g⟩
variable {S T}
lemma pair_rect {n:ℕ} {x:Cut U} {y:Cut V} {a:Cut W} {b:Cut X}
  (h:(rect x y)≤S.d n) (g:(rect a b)≤T.d n):
  (rect (((rect x a))) (rect y b))≤(S.pair T).d n:=by
 rw [← zip_rect]
 exact (zip_le ..).mpr (rect_mono h g)
private lemma dirDist_bound (d a x:Cut U) (e b y:Cut W):
  dirDist ((rect d e)⊓((plus x y))) ((plus a b))≤dirDist (d⊓x) a*size e+size d*dirDist (e⊓y) b:=by
 rw [rect_inf_plus]
 apply (dirDist_sup_le ..).trans
 rw [dirDist_rect_plus,dirDist_rect_plus]
 exact add_le_add
  (mul_le_mul_of_nonneg_left (dirDist_le_size ..) (dirDist_nonneg ..))
  (mul_le_mul_of_nonneg_right (dirDist_le_size ..) (dirDist_nonneg ..))
variable [Gigs A]
lemma pair_le {x a y b} (h:res S x≤res S a) (g:res T y≤res T b):
  res (S.pair T) (fun n => zip ((plus (x n) (y n)))) ≤
   res (S.pair T) (fun n => zip ((plus (a n) (b n)))):=by
 apply dirDist_nonpos.mp
 have z:=((S.dr x a).mul T.goes).add (S.goes.mul (T.dr y b))
 rw [dirDist_of_le h,dirDist_of_le g,zero_mul,mul_zero,zero_add] at z
 refine ((S.pair T).dr _ _).le z (Eventually.of_forall fun n => ?_)
 dsimp only [pair]
 rw [← zip_inf,dirDist_zip]
 exact dirDist_bound ..
lemma pair_eq {x a y b} (h:res S x=res S a) (g:res T y=res T b):
  res (S.pair T) (fun n => zip ((plus (x n) (y n)))) =
   res (S.pair T) (fun n => zip ((plus (a n) (b n)))):=
 le_antisymm (pair_le h.le g.le) (pair_le h.ge g.ge)
lemma pair_cod (S:Seam m U V) (T:Seam s W X) (x y):
  cod (res (S.pair T) (fun n => zip ((plus (x n) (y n))))) =
   cod (res S x)*cod (res T y):=by
 apply ((S.pair T).cod_res _).eq
 simp only [pair,dirDist_zip,dirDist_rect_plus]
 exact (S.cod_res x).mul (T.cod_res y)
lemma LFill.pair {a b} (h:S.LFill a) (g:T.LFill b):
  (S.pair T).LFill (pairPlus a b):=by
 constructor
 · simpa only [pairPlus,cod_plus,one_mul] using h.scale.mul g.scale
 · rw [dim_pair,← h.fill,← g.fill]
   simpa only [zip_plus,bot_plus_bot,Lc,cap,pairPlus] using
    S.pair_cod T (fun n => (plus ⊥ (a n))) (fun n => (plus ⊥ (b n)))
section
variable {S:Seam m U U} {T:Seam s W W} {r:Series U} {k:Series W}
lemma Compatible.pair {x:Cut U} {y:Cut W}
  (hx:S.Compatible r x) (hy:T.Compatible k y):
  (S.pair T).Compatible (pairPlus r k) ((plus x y)):=by
 simpa only [zip_plus,Compatible,Lc,Rc,cap,pairPlus] using pair_eq hx hy
lemma Twin.pair (h:S.Twin r) (g:T.Twin k):
  (S.pair T).Twin (pairPlus r k) where
 left:=h.left.pair g.left
 bot:=by simpa using h.bot.pair g.bot
 cheap:=h.cheap.pair g.cheap h.left.scale g.left.scale
end
end Frame
variable {U' W':Glass A} {S:Seam m U V} {T:Seam s W X}
 {S':Seam m U' V} {T':Seam s W' X}
 {f:Drop U U'} {g:Drop W W'}
lemma zip_across (f:Drop U U') (g:Drop W W') (x):
  zip (pre ((pairDrop (across f V) (across g X))) x) =
   pre (across ((pairDrop f g)) ((pair V X))) (zip x):=by
 simp only [across,zip_pre_pair,pair_refl]
private lemma pre_split {f:Drop U U'} {g:Drop W W'} {d e x y}
  (h:pre f x=d⊔pre f ⊥) (i:pre g y=e⊔pre g ⊥):
  pre ((pairDrop f g)) ((rect x y))=(rect d e)⊔pre ((pairDrop f g)) ⊥:=by
 rw [pre_pair_rect,pre_pair_bot,rect_sup_plus,rect_sup_plus,h,i,
  sup_assoc,sup_assoc,sup_idem,sup_idem]
lemma Onto.pair (h:Onto S S' (across f V)) (i:Onto T T' (across g X)):
  Onto (S.pair T) (S'.pair T') (across ((pairDrop f g)) ((pair V X))):=by
 intro n
 dsimp only [Frame.pair]
 rw [← zip_across,pre_split (h n) (i n),zip_sup,zip_across,zip_bot]
namespace Dup
variable [Gigs A] {r:Series V} {k:Series X} (D:Dup S S' r f) (E:Dup T T' k g)
include D E
open CurveBSD.BSD.P2.Edges.Opp.Frame
lemma pair:Dup (S.pair T) (S'.pair T') (pairPlus r k) ((pairDrop f g)) where
 fill:=D.fill.pair E.fill
 cheap:=D.cheap.pair E.cheap D.fill.scale E.fill.scale
 onto:=D.onto.pair E.onto
 kernel:=by
  simpa only [zip_plus,Lc,cap,pairPlus,pre_pair_bot,bot_plus_bot] using
   pair_eq D.kernel E.kernel
lemma pair_plus_eq {x y p q}
  (h:D.chart x=res S' p) (i:E.chart y=res T' q):
  (D.pair E).chart ((plus x y))=res (S'.pair T') (fun n => zip ((plus (p n) (q n)))):=by
 rw [← pre_eq_pre (D.pair E).onto.drop,(D.pair E).pre_chart,(D.pair E).onto.pre_res]
 rw [← pre_eq_pre D.onto.drop,D.pre_chart,D.onto.pre_res] at h
 rw [← pre_eq_pre E.onto.drop,E.pre_chart,E.onto.pre_res] at i
 simpa only [← zip_across,pre_pair_plus,zip_plus,Lc,cap,pairPlus] using pair_eq h i
lemma pair_rect_eq {x y p q}
  (h:D.chart x=res S' p) (i:E.chart y=res T' q):
  (D.pair E).chart ((rect x y))=res (S'.pair T') (fun n => zip ((rect (p n) (q n)))):=by
 simp only [rect,lc,rc,zip_inf,res_inf,Lens.inf]
 exact congrArg₂ _ (D.pair_plus_eq E h (E.full.trans (res_bot _).symm))
  (D.pair_plus_eq E (D.full.trans (res_bot _).symm) i)
lemma pair_rect_le {x y p q}
  (h:D.chart x≤res S' p) (i:E.chart y≤res T' q):
  (D.pair E).chart ((rect x y))≤res (S'.pair T') (fun n => zip ((rect (p n) (q n)))):=by
 obtain ⟨a,ea,ha⟩:=D.represent h
 obtain ⟨b,eb,hb⟩:=E.represent i
 rw [D.pair_rect_eq E ea eb]
 exact (S'.pair T').mono (Eventually.of_forall fun n =>
  (zip_le ..).mpr (rect_mono (ha n) (hb n)))
end Dup
end BSD.P2.Edges.Opp
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Edges.Opp
open SharedCat
variable {O:H.Arith} {U V:Glass O} {ι κ:Type*}
def Spans (F:Filter ι) (A:ι → Cut U):Prop:=
 ∀ p:ι → Prop,(∃ᶠ i in F,p i) → ∃ s:Finset ι,(∀ i∈s,p i)∧s.sup A=⊤
variable {F:Filter ι}
lemma Spans.pair {A:ι → Cut U} {B:κ → Cut V} {G:Filter κ}
  (ha:Spans F A) (hb:Spans G B):
  Spans (F.curry G) (fun x => (rect (A x.1) (B x.2))):=by
 classical
 intro p hp
 rw [frequently_curry_iff] at hp
 obtain ⟨s,hs,hs'⟩:=ha _ hp
 choose! t ht ht' using fun i hi => hb _ (hs i hi)
 refine ⟨s.biUnion (fun i => (t i).image (Prod.mk i)), ?_, ?_⟩
 · intro x hx
   obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp hx
   obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
   exact ht i hi j hj
 · rw [Finset.sup_biUnion]
   conv_rhs => rw [← lc_top, ← rect_top, ← hs',fin_sup_rect_left]
   refine Finset.sup_congr rfl fun i hi => ?_
   rw [Finset.sup_image, ← ht' i hi,fin_sup_rect_right]
   rfl
lemma dirDist_rect_span {s:Finset ι} {A:ι → Cut U} {B:ι → Cut V}
  {D:Cut ((pair U V))} {b:ℝ} {H:Cut V}
  (hs:s.sup A=⊤) (hb : ∀ i∈s,b≤dirDist (B i) H)
  (hr : ∀ i∈s,(rect (A i) (B i))≤D) (K:Cut U):
  cod K * b≤dirDist D ((plus K H)):=by
 rw [← top_dirDist, ← hs]
 clear hs
 classical
 induction s using Finset.induction_on generalizing K with
 | empty => simpa using dirDist_nonneg D _
 | @insert i s _ ih =>
   simp only [Finset.forall_mem_insert] at hb hr
   rw [Finset.sup_insert,dirDist_chain_left le_sup_left K,add_mul,sup_comm (A i) (s.sup A),
    dirDist_sup_of_le _ le_sup_left,
    dirDist_chain_right D (plus_mono (le_sup_right (a:=A i)) le_rfl)]
   refine add_le_add (ih hb.2 hr.2 _) ?_
   apply (mul_le_mul_of_nonneg_left hb.1 (dirDist_nonneg (A i) K)).trans
   rw [← dirDist_rect_plus]
   exact dirDist_mono_left (le_inf hr.1 (rect_le_plus_of_left le_sup_left)) _
def BasisGrid (F:Filter ι) (Q:ι → Cut V) (D:Cut ((pair U V))):=
 ∀ p:ι → Prop,(∀ᶠ i in F,p i) →
 ∃ s:Finset ι,(∀ i∈s,p i) ∧ ∃ A:ι → Cut U,s.sup A=⊤ ∧
  (∑ i∈s,size (A i))=dim U ∧ ∀ i∈s,(rect (A i) (Q i))≤D
lemma rank_grid {s:Finset ι} {A:ι → Cut U} {B:ι → Cut V}
  {D:Cut ((pair U V))}
  (hs:s.sup A=⊤) (ha:(∑ i∈s,size (A i))=dim U)
  (hr : ∀ i∈s,(rect (A i) (B i))≤D) (H:Cut V):
  ∑ i∈s,size (A i)*dirDist (B i) H≤dirDist D ((plus ⊥ H)):=by
 let f i:=(rect (A i) (⊤:Cut V))
 have sup:s.sup f=⊤:=by rw [← fin_sup_rect_left,hs,rect_top,lc_top]
 have e:=dirDist_shrink_eq s f (fun i => (rect (A i) (B i))) ((plus ⊥ H))
  (fun _ _ => rect_mono le_rfl le_top) (by
   rw [sup,top_dirDist,cod_plus,cod_bot]
   simp only [f,dirDist_rect_plus,dirDist_bot,top_dirDist,← Finset.sum_mul,ha,le_refl])
 simpa only [e,dirDist_rect_plus,dirDist_bot] using
  dirDist_mono_left (Finset.sup_le hr) ((plus ⊥ H))
variable [Gigs O]
structure Tests {M:Scale} (S:Seam M U U) (r:Series U)
  (F:Filter ι) (t:Scale) (Q:ℕ → ι → Cut U):Prop where
 twin:S.Twin r
 small:Tendsto t ultra (𝓝 0)
 enough : ∃ a:ℝ,0<a∧M.Goes t a
 spans : ∀ n,Spans F (Q n)
 compat : ∀ n i,S.Compatible r (Q n i)
 valid : ∀ᶠ n in ultra, ∀ i,size (Q n i)=t n ∧
  Q n i⊓r n=⊥∧(rect (Q n i) (Q n i))≤S.d n
namespace Tests
variable {M:Scale} {S:Seam M U U} {r:Series U} {t:Scale}
variable {Q:ℕ → ι → Cut U} (h:Tests S r F t Q)
include h
lemma transverse {x:Cut U} (hx:S.Compatible r x) (hp:0<cod x)
  {δ:ℝ} (hδ:0<δ):
  ∀ᶠ n in ultra, ∀ᶠ i in F,(1-δ)*t n≤dirDist (Q n i) x:=by
 by_contra hh
 obtain ⟨a,ha,l⟩:=h.enough
 have low:cod x*(δ*a)≤dirDist (S.Rc r x) (S.Lc r x):=by
  refine ((l.const_mul δ).const_mul _).le (S.cap_dr _ _ _ _) ?_
  filter_upwards [Ultrafilter.eventually_not.mpr hh,h.valid] with n hn hv
  obtain ⟨s,hs,hs'⟩:=h.spans n _ (not_eventually.mp hn)
  refine dirDist_rect_span (B:=fun i => Q n i⊓x) hs' ?_ ?_ _
  · intro i hi
    have hb:=not_le.mp (hs i hi)
    rw [dirDist,(hv i).1] at hb
    rw [dirDist,inf_right_comm,(hv i).2.1,bot_inf_eq,size_bot]
    linarith only [hb]
  · exact fun i _ => le_inf ((rect_mono le_rfl inf_le_left).trans (hv i).2.2)
     (rect_le_plus_of_right inf_le_right)
 rw [← hx,dirDist_self] at low
 exact (mul_pos hp (mul_pos hδ ha)).not_ge low
end Tests
def FlexStep (P:Cut U → Prop) (q:Cut U):=
 ∀ x,P x → size q/2≤dirDist q x → P (q⊔x)
structure Flexible (F:Filter ι) (Q:ℕ → ι → Cut U) (P:Cut U → Prop):Prop where
 step : ∀ᶠ n in ultra, ∀ᶠ i in F,FlexStep P (Q n i)
namespace Tests
variable {M:Scale} {S:Seam M U U} {r:Series U} {t:Scale}
variable {Q:ℕ → ι → Cut U} (h:Tests S r F t Q)
variable [F.NeBot] {P:Cut U → Prop}
include h
lemma enlarge {H:Cut U} {c:ℝ} {P:Cut U → Prop}
  (hc:0≤c) (hc':c≤cod H) (hH:S.Compatible r H)
  (fl:Flexible F Q P) (hP:P H)
  [Finite κ] (A:κ → Cut U) (hA : ∀ i,S.Compatible r (A i))
  {ε:ℝ} (hε:0<ε):
  ∃ k,H≤k∧k∈closure {x | P x∧c≤cod x}∧S.Compatible r k∧cod k=c ∧
   ∀ i,min c (dirDist (A i) H)≤dirDist (A i) k+ε:=by
 have vd:0<dim U+1:=add_pos_of_nonneg_of_pos (dim_nonneg _) one_pos
 let δ:=min 1 (ε/(dim U+1))
 have pd:0<δ:=lt_min one_pos (div_pos hε vd)
 have bd:δ≤1:=min_le_left ..
 let Meets q x:=(1-δ/2)*size q≤dirDist (X:=Cut U) q x
 let eligible x q:=
  (q=⊥ ∨ ∃ n i,q=Q n i)∧FlexStep P q ∧
  size q≤cod x-c∧Meets q x ∧
  ∀ i,δ≤cod (A i⊔x) → Meets q (A i⊔x)
 have greedy (x:Cut U) (hc:c≤cod x):
   ∃ q, eligible x q ∧ ∀ y, eligible x y → size y / 2 ≤ size q := by
  have z:eligible x ⊥:=
   ⟨.inl rfl,fun x hx _ => by simpa,
    by simpa,by simp [Meets],by simp [Meets]⟩
  let s:=size '' {q | eligible x q}
  have b:BddAbove s:=⟨dim U,Set.forall_mem_image.mpr fun y _ => size_le y⟩
  rcases le_or_gt (sSup s) 0 with g | g
  · exact ⟨⊥,z,fun y hy => (half_le_self (size_nonneg y)).trans
     ((le_csSup b ⟨y,hy,rfl⟩).trans (g.trans (size_nonneg _)))⟩
  obtain ⟨_,⟨q,hq,rfl⟩,l⟩:=exists_lt_of_lt_csSup (s:=s) ⟨_,⊥,z,rfl⟩ (half_lt_self g)
  exact ⟨q,hq,fun y hy => (div_le_div_of_nonneg_right (le_csSup b ⟨y,hy,rfl⟩) (by norm_num)).trans l.le⟩
 choose! f e half using greedy
 let u:ℕ → Cut U:=Nat.rec H fun _ x => f x⊔x
 have budget (n):c≤cod (u n):=by
  induction n with
  | zero => exact hc'
  | succ n ih =>
    have a:=(dirDist_le_size _ (u n)).trans (e _ ih).2.2.1
    rw [dirDist_cod,sub_le_sub_iff_left] at a
    exact a
 have gain (n):size (f (u n))/2≤dirDist (f (u n)) (u n):=by
  refine le_trans ?_ (e _ (budget n)).2.2.2.1
  linarith only [mul_le_mul_of_nonneg_right bd (size_nonneg (f (u n)))]
 have ok (n):P (u n)∧S.Compatible r (u n):=by
  induction n with
  | zero => exact ⟨hP,hH⟩
  | succ n ih =>
    have hn:=e _ (budget n)
    refine ⟨hn.2.1 _ ih.1 (gain n),h.twin.sup ?_ ih.2⟩
    rcases hn.1 with z | ⟨m,i,z⟩
    · rw [z]; exact h.twin.bot
    · rw [z]; exact h.compat m i
 let k := ⨆ n,u n
 have tu:Tendsto u atTop (𝓝 k):=
  tendsto_atTop_iSup (monotone_nat_of_le_succ fun _ => le_sup_right)
 have ts:=continuous_size.continuousAt.tendsto.comp tu
 have ck:=h.twin.closed.mem_of_tendsto tu (Eventually.of_forall fun n => (ok n).2)
 refine ⟨k,le_iSup u 0,
  mem_closure_of_tendsto tu (Eventually.of_forall fun n => ⟨(ok n).1,budget n⟩),ck,?_,?_⟩
 · refine le_antisymm ?_ (ge_of_tendsto' (tendsto_const_nhds.sub ts) budget)
   by_contra! bp
   have seek (i) : ∀ᶠ z in ultra.curry F,δ≤cod (A i⊔k) →
     Meets (Q z.1 z.2) (A i⊔k):=by
    by_cases hi:δ≤cod (A i⊔k)
    · rw [eventually_curry_iff]
      filter_upwards [h.transverse (h.twin.sup (hA i) ck)
       (pd.trans_le hi) (half_pos pd),h.valid] with m hm hv
      exact hm.mono fun j hj _ => by unfold Meets; rwa [(hv j).1]
    · exact Eventually.of_forall fun _ g => (hi g).elim
   obtain ⟨m,ti,xm,v,b,k'⟩:=((eventually_curry_iff.mp (eventually_all.mpr seek)).and
    ((h.transverse ck (hc.trans_lt bp) (half_pos pd)).and
    (h.valid.and ((h.small.eventually (gt_mem_nhds (sub_pos.mpr bp))).and fl.step)))).exists
   obtain ⟨j,tj,xj,j'⟩:=(ti.and (xm.and k')).exists
   let q:=Q m j
   have bq:size q=t m:=(v j).1
   have mq:Meets q k:=by unfold Meets; rwa [bq]
   have late (i) : ∀ᶠ n in atTop,δ≤cod (A i⊔u n) → Meets q (A i⊔u n):=by
    rcases lt_or_ge (cod (A i⊔k)) δ with lt | ge
    · have tu':Tendsto (fun n => cod (A i⊔u n)) atTop (𝓝 (cod (A i⊔k))):=
       tendsto_const_nhds.sub (continuous_size.continuousAt.tendsto.comp
        (tendsto_const_nhds.sup_nhds tu))
      exact (tu'.eventually (gt_mem_nhds lt)).mono fun _ g i => (g.not_ge i).elim
    · exact Eventually.of_forall fun n _ => le_trans (tj i ge)
       (dirDist_anti_right _ (sup_le_sup le_rfl (le_iSup u n)))
   have ts':=(ts.comp (tendsto_add_atTop_nat 1)).sub ts
   rw [sub_self] at ts'
   apply (by rw [bq]; exact div_pos (t.pos _) (by norm_num):0<size q/4).not_ge
   apply ge_of_tendsto ts'
   filter_upwards [eventually_all.mpr late] with n l
   have un:u n≤k:=le_iSup u n
   have a:=half _ (budget n) q
    ⟨.inr ⟨m,j,rfl⟩,j',bq.le.trans (b.le.trans (sub_le_sub_right (cod_anti un) _)),
     le_trans mq (dirDist_anti_right _ un),l⟩
   have g:=gain n
   rw [dirDist_eq_size_sup_sub] at g
   exact le_trans (by linarith only [a]) g
 · intro i
   let a:=min c (dirDist (A i) H)
   have inv (n):a≤dirDist (A i) (u n)+δ+δ*size (u n):=by
    induction n with
    | zero =>
      change a≤dirDist (A i) H+δ+δ*size H
      linarith only [show a≤dirDist (A i) H from min_le_right ..,
       pd,mul_nonneg pd.le (size_nonneg H)]
    | succ n ih =>
      rcases lt_or_ge (cod (A i⊔u n)) δ with lt | ge
      · rw [dirDist_cod]
        have g:A i⊔u n≤A i⊔u (n+1):=sup_le_sup le_rfl le_sup_right
        linarith only [show a≤c from min_le_left .., lt,budget (n+1),
         cod_anti g,mul_nonneg pd.le (size_nonneg (u (n+1)))]
      · have g:=gain n
        have h:=(e _ (budget n)).2.2.2.2 i ge
        unfold Meets at h
        change a≤dirDist _ (_⊔_)+_+_*size (_⊔_)
        rw [dirDist_eq_size_sup_sub] at ih g h ⊢
        rw [sup_left_comm] at h
        linarith only [ih,mul_le_mul_of_nonneg_left g pd.le,h,
         size_sup_le (f (u n)) (u n)]
   have l:a≤dirDist (A i) k+δ+δ*size k:=
    ge_of_tendsto' (((continuous_dirDist.continuousAt.tendsto.comp
     (tendsto_const_nhds.prodMk_nhds tu)).add tendsto_const_nhds).add (ts.const_mul _)) inv
   refine l.trans ?_
   have d:=(le_div_iff₀ vd).mp (show δ≤ε/_ from min_le_right ..)
   linarith only [d,mul_le_mul_of_nonneg_left (size_le k) pd.le]
variable {m:Scale}
def Fillers (F:Filter ι) (Q:ℕ → ι → Cut U) (D:Seam m V U):Prop:=
 ∀ᶠ n in ultra,BasisGrid F (Q n) (D.d n)
lemma interpolate {D:Seam m V U} (hD:Fillers F Q D) (tm:Tendsto m ultra (𝓝 0))
  (rate:m.Goes t 1)
  {H:Cut U} (hH:S.Compatible r H) (hp:0<cod H)
  {P:ℕ → Cut U → Prop} (fl : ∀ n,Flexible F Q (P n))
  (cl : ∀ n,IsClosed {x | P n x}) (hP : ∀ n,P n H)
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in ultra, ∃ k,H≤k∧P n k∧cod k=m n ∧
   cod (D.d n⊔rc V k)≤ε*m n:=by
 have hv:0<dim V+1:=add_pos_of_nonneg_of_pos (dim_nonneg _) one_pos
 let δ:=ε/(dim V+1)
 have hδ:0<δ:=div_pos hε hv
 have pd:0<δ/4:=by positivity
 filter_upwards [hD,h.transverse hH hp pd,tm.eventually (gt_mem_nhds hp),
  ((rate.const_mul (1-δ/4)).lim.eventually
   (lt_mem_nhds (show 1-δ/2<_ by linarith only [hδ]))) ] with n hd he hn rr
 obtain ⟨s,hs,A,hA,a,rect⟩:=hd _ he
 obtain ⟨k,hk,pk,-,hc,hq⟩:=h.enlarge (m.pos n).le hn.le hH (fl n) (hP n)
  (fun i:s => Q n i) (fun i => h.compat n i) (mul_pos (half_pos hδ) (m.pos n))
 refine ⟨k,hk,?_,hc,?_⟩
 · refine closure_minimal ?_ (cl n) pk
   exact fun _ hx => hx.1
 have hd:dim V*((1-δ)*m n)≤dirDist (D.d n) ((plus ⊥ k)):=by
  refine le_trans ?_ (rank_grid hA a rect k)
  rw [← a,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (size_nonneg _)
  have l:(1-δ/2)*m n≤_:=le_trans (le_min
   (by linarith only [mul_pos hδ (m.pos n)])
   (((lt_div_iff₀ (m.pos n)).mp rr).le.trans (hs i hi))) (hq ⟨i,hi⟩)
  linarith only [l]
 rw [dirDist_cod,cod_plus,hc,cod_bot] at hd
 rw [← div_mul_cancel₀ ε hv.ne']
 change cod (_⊔(plus _ _))≤δ*_*_
 linarith only [hd,mul_pos hδ (m.pos n)]
structure Reach {W:ℕ → Glass O} (D : ∀ n,Seam m (W n) U) (j:ℕ → ℕ) (k:Series U):Prop where
 calibrate : ∀ n,cod (k n)=m (j n)
 vanish:Tendsto (fun n => cod ((D n).d (j n)⊔rc (W n) (k n))/m (j n)) atTop (𝓝 0)
variable {W:ℕ → Glass O} {D : ∀ n,Seam m (W n) U}
lemma diagonal (tm:Tendsto m ultra (𝓝 0)) (rate:m.Goes t 1)
  (hD : ∀ n,Fillers F Q (D n)) {H:Cut U}
  (hH:S.Compatible r H) (hp:0<cod H)
  {P:ℕ → Cut U → Prop} (fl : ∀ j,Flexible F Q (P j))
  (cl : ∀ j,IsClosed {x | P j x}) (hP : ∀ j,P j H):
  ∃ j:ℕ → ℕ,Tendsto j atTop atTop ∧ ∃ k:Series U,(∀ n,H≤k n) ∧
   (∀ n,P (j n) (k n))∧Reach D j k:=by
 have hall (n:ℕ):=
  (((eventually_ge_atTop n).filter_mono ultra_le).and
   (h.interpolate (hD n) tm rate hH hp fl cl hP
    (show 0<1/(n+1:ℝ) by positivity))).exists
 choose j hj hex using hall
 choose k hk hp hc hd using hex
 have tj:=tendsto_atTop_mono hj tendsto_id
 exact ⟨j,tj,k,hk,hp,hc,
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
   tendsto_one_div_add_atTop_nhds_zero_nat
   (fun n => div_nonneg (cod_nonneg _) (m.pos _).le)
   (fun n => (div_le_iff₀ (m.pos _)).mpr (hd n))⟩
omit h [F.NeBot] in
lemma Reach.fill {j:ℕ → ℕ} {k:Series U} (R:Reach D j k)
  {m':Scale} {S:Seam m' V U} (e : ∀ n,m' n=m (j n))
  (h : ∀ᶠ n in ultra, ∃ f:Drop (W n) V,
   (D n).d (j n)≤pre ((pairDrop f (reflDrop U))) (S.d n)):
  S.LFill k:=by
 refine S.fill_of (m'.goes_self.congr (Eventually.of_forall fun n =>
  (e n).trans (R.calibrate n).symm)) ?_
 have hi:m'.Goes (fun n => cod ((D n).d (j n)⊔rc (W n) (k n))) 0:=by
  simpa only [Scale.Goes,e] using R.vanish.mono_left ultra_le
 refine m'.goes_zero.squeeze hi ?_
 filter_upwards [h] with n hn
 obtain ⟨f,hf⟩:=hn
 refine ⟨cod_nonneg _,?_⟩
 rw [← cod_pre ((pairDrop f (reflDrop U))),pre_sup,pre_pair_plus,pre_refl]
 exact cod_anti (sup_le_sup hf (plus_mono bot_le le_rfl))
end Tests
omit [Gigs O]
namespace Flexible
variable {Q:ℕ → ι → Cut U} {P P':Cut U → Prop}
lemma trivial:Flexible F Q (fun _ => True):=
 ⟨Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ _ => True.intro⟩
end Flexible
def Light (c:ℝ) (x:Cut U):Prop:=Ratl x∧cost x≤c*size x
variable {c:ℝ}
lemma Free.light {x:Cut U} (hx:Free x) (hc:0≤c):Light c x:=
 ⟨hx.rat,hx.cost_zero.le.trans (mul_nonneg hc (size_nonneg _))⟩
namespace Light
lemma rect {x:Cut U} {y:Cut V}
  (hx:Light (c/2) x) (hy:Light (c/2) y):Light c ((rect x y)):=by
 refine ⟨hx.1.rect hy.1,(cost_rect hx.1 hy.1).le.trans ?_⟩
 rw [size_rect]
 linarith only [mul_le_mul_of_nonneg_right hx.2 (size_nonneg y),
  mul_le_mul_of_nonneg_left hy.2 (size_nonneg x)]
lemma closed:IsClosed {x:Cut U | Light c x}:=
 cost_closed_epigraph.preimage (continuous_id.prodMk (continuous_const.mul continuous_size))
lemma flexible {Q:ℕ → ι → Cut U} (hc:0≤c)
  (hq : ∀ᶠ n in ultra, ∀ᶠ i in F,Light (c/2) (Q n i)):
  Flexible F Q (Light c):=by
 constructor
 filter_upwards [hq] with n hn
 filter_upwards [hn] with i hi x hx hd
 refine ⟨hi.1.sup hx.1,(cost_sup_le hi.1 hx.1).trans ?_⟩
 rw [dirDist_eq_size_sup_sub] at hd
 linarith only [mul_le_mul_of_nonneg_left hd hc,hi.2,hx.2]
lemma negligible {m:Scale} {k:Series U} (hm:Tendsto m ultra (𝓝 0))
  (hk : ∀ n,Light ((m n)^2) (k n)):
  Cheap m k:=by
 refine ⟨fun n => (hk n).1,?_⟩
 have hb:=hm.mul_const (dim U)
 rw [zero_mul] at hb
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
  (fun n => div_nonneg (hk n).1.nonneg (m.pos n).le) ?_
 intro n
 apply (div_le_iff₀ (m.pos n)).mpr
 apply (hk n).2.trans
 linarith only [mul_le_mul_of_nonneg_left (show size (k n)≤dim U from size_le _) (sq_nonneg (m n))]
end Light
namespace Tests
lemma Fillers.pair {W X:Glass O} {m s} {S:Seam m U V} {T:Seam s W X}
  {G:Filter κ} {Q R}
  (h:Fillers F Q S) (g:Fillers G R T):
  Fillers (F.curry G) (fun n x => (rect (Q n x.1) (R n x.2))) (S.pair T):=by
 filter_upwards [h,g] with n h g p hp
 obtain ⟨s,hs,A,eA,aA,rA⟩:=h _ (eventually_curry_iff.mp hp)
 obtain ⟨t,ht,B,eB,aB,rB⟩:=g _ ((eventually_all_finset s).mpr hs)
 refine ⟨s ×ˢ t, ?_,fun x => (rect (A x.1) (B x.2)),?_,?_,?_⟩
 · simp only [Prod.forall,Finset.mem_product]
   exact fun _ j hij => ht j hij.2 _ hij.1
 · apply top_unique
   conv_lhs => rw [← lc_top,← rect_top,← eA,← eB,fin_sup_rect_left]
   refine Finset.sup_le fun i hi => ?_
   rw [fin_sup_rect_right]
   exact Finset.sup_le fun j hj => Finset.le_sup
    (f:=fun x:ι×κ => (rect (A x.1) (B x.2))) (b:=(i,j)) (Finset.mem_product.mpr ⟨hi,hj⟩)
 · simp only [Finset.sum_product,size_rect,← Finset.mul_sum,← Finset.sum_mul,aA,aB,dim_pair]
 · rintro ⟨i,j⟩ hij
   obtain ⟨hi,hj⟩:=Finset.mem_product.mp hij
   exact Frame.pair_rect (rA i hi) (rB j hj)
end Tests
end BSD.P2.Edges.Opp
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
open BSD.SharedCat
namespace BSD.P2
lemma FreqBox.pulse_phase (B:FreqBox) (F:Level) (g:F.G):
  (B.pulse F g).Phase F:=
 ⟨B.pulse_nonneg F g,(B.lsc_pulse F g).compact,B.atLevel_pulse F g,B.bv_pulse F g⟩
namespace Edges.Opp
def combine (z:TimeAxis) (f g:Profile):Profile:=f+z.R•g.left z⁻¹
@[simp] theorem mu_combine (z:TimeAxis) (f g:Profile):
  (combine z f g).mu=f.mu+z.R*g.mu:=by simp [combine]
@[simp] theorem nu_combine (z:TimeAxis) (f g:Profile):
  (combine z f g).nu=f.nu+g.nu:=by simp [combine,z.R_pos.ne']
@[simp] theorem combine_zero (z:TimeAxis) (f:Profile):
  combine z f 0=f:=by simp [combine]
@[simp] theorem combine_one (f g:Profile):combine 1 f g=f+g:=by simp [combine]
lemma phase_combine {F:Level} (z:TimeAxis) {f g:Profile}
  (hf:f.Phase F) (hg:g.Phase F):(combine z f g).Phase F:=
 hf.add ((hg.left _).smul z.R_pos.le)
namespace Stage
variable {O:H.Arith}
structure Needle (_S:Stage O) (z:TimeAxis) where
 B:ℕ → FreqBox
 thin:ThinBox z.t B
namespace Needle
variable {S:Stage O} {z:TimeAxis} (N:S.Needle z)
def subseq {k:ℕ → ℕ} (hk:Tendsto k atTop atTop):S.Needle z:=
 ⟨_,N.thin.subseq hk⟩
def pulse (n:ℕ):Profile:=(N.B n).pulse S.F (S.F.res z.g)
lemma phase (n:ℕ):(N.pulse n).Phase S.F:=(N.B n).pulse_phase ..
def m:Scale := .atom (fun n => (N.pulse n).mu) fun n => (N.B n).mu_pulse_pos ..
@[simp] theorem mass (n:ℕ):(N.pulse n).mu=N.m n:=rfl
def D (a b:ℝ) (n:ℕ):Cut ((BSD.P2.Edges.Opp.pair (S.T a) (S.T b))):=S.tri a b (N.pulse n)
lemma free [S.Laws] (a b:ℝ) (n:ℕ):Free (N.D a b n):=
 S.free_tri a b (N.phase n).nonneg
lemma small:Tendsto N.m atTop (𝓝 0):=N.thin.tendsto_mu_pulse ..
lemma nu_small:Tendsto (fun n => (N.pulse n).nu) atTop (𝓝 0):=
 N.thin.tendsto_nu_pulse ..
lemma nu_div:Tendsto (fun n => (N.pulse n).nu/N.m n) atTop (𝓝 z.R):=
 N.thin.tendsto_nu_div_mu_pulse ..
end Needle
class Short (S:Stage O):Prop where
 bound : ∃ C:ℝ,0<C ∧ ∀ (B:FreqBox) (g:S.F.G),B.h=1 →
  ∀ᶠ w in atTop,S.Bill (B.pulse S.F g) w
   (C*Real.exp B.y-(B.pulse S.F g).mu*(B.pulse S.F g).nu)
variable (S:Stage O) [S.Laws] [S.Short]
lemma upper_pulse:
  ∃ C:ℝ,0<C ∧ ∀ (B:FreqBox) (g:S.F.G),
   S.Upper (B.pulse S.F g)
    (C*Real.exp B.y*B.h^2-(B.pulse S.F g).mu*(B.pulse S.F g).nu):=by
 classical
 obtain ⟨C,hC,h⟩:=Short.bound (S:=S)
 refine ⟨C,hC,fun B g => ?_⟩
 let A:FreqBox:=⟨B.x,B.y,1,B.xy,B.len_le,one_pos⟩
 have p:=A.pulse_phase S.F g
 have u:=(S.upper_of_large p (h _ _ rfl)).scale p B.pos.le
 have e:B.pulse S.F g=B.h•A.pulse S.F g:=by
  apply Profile.ext; intro z
  simp only [Profile.smul_apply,FreqBox.pulse_apply,A]
  split <;> simp
 rw [e,Profile.mu_smul,Profile.nu_smul,show B.y=A.y from rfl]
 exact u.mono (by apply le_of_eq; ring)
open MeasureTheory
omit [S.Short] in
lemma upper_congr {p q:Profile} {C:ℝ} (hp:0≤p) (hq:0≤q)
  (h:p =ᵐ[volume] q):S.Upper p C ↔ S.Upper q C:=by
 simp only [Upper,ξ,S.tri_congr _ _ hp hq h,mu_congr h,nu_congr h]
instance tame:S.Tame:=by
 classical
 obtain ⟨C,hC,h⟩:=S.upper_pulse
 refine S.tame_of_short (fun a b => ⟨C*Real.exp b,by positivity, ?_⟩)
 intro g x y hxy _ hy hl
 let B:FreqBox:=⟨x,y,1,hxy,hl,one_pos⟩
 let c:TimeCell:=⟨S.F,g,x,y,hxy⟩
 have hae:B.pulse S.F g =ᵐ[volume] c.profile:=by
  filter_upwards [Filter.eventuallyEqSet_iff.mp c.interior_ae_eq] with z hz
  rw [c.interior_set] at hz
  rw [B.pulse_apply,c.profile_apply,Set.indicator]
  exact if_congr hz rfl rfl
 apply (S.upper_congr (B.pulse_nonneg S.F g) c.profile_nonneg hae).mp
 apply (h B g).mono
 apply (sub_le_self _ (mul_nonneg (B.mu_pulse_pos ..).le (B.nu_pulse_pos ..).le)).trans
 simpa [B] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) hC.le
lemma E_pulse:
  ∃ C:ℝ,0<C ∧ ∀ (B:FreqBox) (g:S.F.G),
   S.E (B.pulse S.F g)≤C*Real.exp B.y*B.h^2:=by
 obtain ⟨C,hC,h⟩:=S.upper_pulse
 exact ⟨C,hC,fun B g => by simpa using S.E_le (h B g)⟩
namespace Needle
variable {S} {z:TimeAxis} (N:S.Needle z)
lemma E_small:
  Tendsto (fun n => S.E (N.pulse n)/N.m n) atTop (𝓝 0):=by
 obtain ⟨C,-,h⟩:=S.E_pulse
 have lim:=((N.thin.tendsto_y.rexp.const_mul C).mul N.thin.tendsto_h_sq_div_μ).mul_const
  (S.F.degree:ℝ)
 rw [mul_zero,zero_mul] at lim
 refine squeeze_zero (fun n => div_nonneg (S.E_nonneg (N.phase n)) (N.m.pos n).le) ?_ lim
 intro n
 apply (div_le_div_of_nonneg_right (h (N.B n) _) (N.m.pos n).le).trans
 rw [← N.mass,pulse,FreqBox.mu_pulse]
 exact le_of_eq (by rw [div_div_eq_mul_div]; ring)
variable {a b:ℝ}
lemma D_vary {x y:ℕ → ℝ} (hx:Tendsto x atTop (𝓝 a)) (hy:Tendsto y atTop (𝓝 b))
  (h : ∀ᶠ n in atTop,z.R*N.m n≤x n∧N.m n≤y n):
  Tendsto (fun n => size (N.D (x n) (y n) n)/N.m n) atTop (𝓝 (a+z.R*b)):=by
 have lim:Tendsto (fun n => S.ξ (x n) (y n) (N.pulse n)/N.m n) atTop (𝓝 0):=by
  have lo:=N.nu_small.neg.sub (((N.nu_div.sub_const z.R).max
   (tendsto_const_nhds (x:=0))).mul (hy.sub N.small))
  rw [neg_zero,sub_self,max_self,zero_mul,sub_self] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo N.E_small ?_ ?_
  · filter_upwards [h] with n hn
    rcases le_total (N.pulse n).nu (x n) with j|j
    · refine (sub_le_self _ (mul_nonneg (le_max_right ..) (sub_nonneg.mpr hn.2))).trans ?_
      rw [le_div_iff₀' (N.m.pos n),mul_neg]
      exact S.ξ_lower (N.phase n) j hn.2
    · refine (sub_le_sub_left (mul_le_mul_of_nonneg_right
       (le_max_left ..) (sub_nonneg.mpr hn.2)) _).trans ?_
      rw [ξ,S.tri_top_of_nu _ (N.phase n) j,cod_top,N.mass]
      rw [le_div_iff₀' (N.m.pos n),mul_sub,← mul_assoc,mul_sub (N.m n),
       mul_div_cancel₀ _ (N.m.pos n).ne']
      linear_combination mul_le_mul_of_nonneg_right hn.1 (sub_nonneg.mpr hn.2)
  · filter_upwards [h] with n hn
    rw [div_le_div_iff_of_pos_right (N.m.pos n)]
    let s:=(N.pulse n).nu
    exact (S.ξ_mono_left (N.phase n) hn.2 (le_max_left _ s)).trans
     ((S.ξ_upper (N.phase n) (le_max_right ..) hn.2).trans
     (sub_le_self _ (mul_nonneg (N.phase n).mu_nonneg (N.phase n).nu_nonneg)))
 have add:=(hx.add (N.nu_div.mul hy)).add lim
 rw [add_zero] at add
 refine add.congr' ?_
 filter_upwards [h] with n hn
 rw [S.ξ_size _ ((mul_nonneg z.R_pos.le (N.m.pos n).le).trans hn.1)
  ((N.m.pos n).le.trans hn.2),N.mass,sub_div,sub_div,mul_div_cancel_right₀ _ (N.m.pos n).ne']
 unfold D
 ring
omit [S.Laws] [S.Short] in
lemma qm:Tendsto (fun n => z.R*N.m n) atTop (𝓝 0):=by simpa using N.small.const_mul z.R
lemma D_lim (ha:0<a) (hb:0<b):
  Tendsto (fun n => size (N.D a b n)/N.m n) atTop (𝓝 (a+z.R*b)):=
 N.D_vary tendsto_const_nhds tendsto_const_nhds
  ((N.qm.eventually (ge_mem_nhds ha)).and (N.small.eventually (ge_mem_nhds hb)))
def frame (a b:ℝ):Frame N.m ((BSD.P2.Edges.Opp.pair (S.T a) (S.T b))) where
 d:=N.D a b
 free:=N.free a b
 small:=by
  by_cases h:0<a∧0<b
  · exact ⟨_,(N.D_lim h.1 h.2).mono_left ultra_le⟩
  have k:dim ((BSD.P2.Edges.Opp.pair (S.T a) (S.T b)))=0:=by simpa [mul_eq_zero] using not_and_or.mp h
  refine ⟨0,tendsto_const_nhds.congr fun n => ?_⟩
  have z:=le_antisymm ((size_le (N.D a b n)).trans k.le) (size_nonneg _)
  beta_reduce
  rw [z,zero_div]
end Needle
end Stage
end Edges.Opp
end BSD.P2
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Edges.Opp.Stage
open SharedCat
variable {O:H.Arith} {S:Stage O}
structure Claim (S:Stage O) (a:ℝ) where
 x:ℕ → ℝ
 width:ℝ
 lim:Tendsto x atTop (𝓝 width)
 hx n:x n≤a
 f:Profile
 phase:f.Phase S.F
structure Modulator where
 r:ℕ → ℝ
 nonneg : ∀ n,0≤r n
 lim:Tendsto r atTop (𝓝 1)
def unit:Modulator:=⟨fun _ => 1,fun _ => zero_le_one,tendsto_const_nhds⟩
namespace Claim
variable {a:ℝ} (U:S.Claim a) (r:Modulator)
def call:Series (S.T a):=
 fun n => pre (S.rad (U.hx n)) (S.slot (U.x n) (r.r n•U.f))
def y (n:ℕ):=U.x n-(r.r n•U.f).mu
def room:=U.width-U.f.mu
def Active (m:ℕ → ℝ) := ∀ᶠ n in atTop,m n≤U.y r n
lemma ylim:Tendsto (U.y r) atTop (𝓝 U.room):=by
 unfold y room
 simpa using U.lim.sub (r.lim.mul_const U.f.mu)
lemma active {m:ℕ → ℝ} (small:Tendsto m atTop (𝓝 0)) (h:0<U.room):
  U.Active r m:=(small.eventually_lt (U.ylim r) h).mono fun _ i => i.le
def fixed {a b:ℝ} (h:b≤a) {p:Profile} (hp:p.Phase S.F):S.Claim a:=
 ⟨_,b,tendsto_const_nhds,fun _ => h,p,hp⟩
end Claim
def Compares (S:Stage O):=
 ∀ {z:TimeAxis} (N:S.Needle z) {a b:ℝ},0<a → 0<b →
  ∀ r (U U':S.Claim a) (V V':S.Claim b),
   U.Active r (fun n => z.R*N.m n) → V.Active r N.m →
   U'.Active r (fun n => z.R*N.m n) → V'.Active r N.m →
   combine z U.f V.f=combine z U'.f V'.f →
   U.room+z.R*V.room=U'.room+z.R*V'.room →
   ∀ t>U.room+z.R*V.room, ∀ᶠ n in atTop,
    dirDist (N.D a b n)
     (((plus (U.call r n) (V.call r n)))⊓((plus (U'.call r n) (V'.call r n))))/N.m n≤t
class Local (S:Stage O):Prop extends S.Short where
 compares:S.Compares
 focus (N:S.Needle 1) {w:ℝ} (hw:0<w):
  Tendsto (fun n => H.deviation (layer ⊥ (S.slot w (N.pulse n))) w/N.m n) atTop (𝓝 0)
namespace Needle
variable [S.Laws] [S.Local] [Gigs O]
variable {z:TimeAxis} (N:S.Needle z)
variable {a b:ℝ} {r:Modulator}
lemma cap_claim {U:S.Claim a} {V:S.Claim b}
  (i:U.Active r (fun n => z.R*N.m n)) (j:V.Active r N.m):
  cod ((N.frame a b).cap (U.call r) (V.call r))=U.room+z.R*V.room:=by
 apply ((N.frame a b).cap_cod ..).eq
 apply Tendsto.mono_left _ ultra_le
 refine (N.D_vary (U.ylim r) (V.ylim r) (i.and j)).congr fun n => ?_
 congr 1
 beta_reduce
 have f:=U.phase.smul (r.nonneg n)
 have g:=V.phase.smul (r.nonneg n)
 unfold frame Claim.y
 simp only [Claim.call,D]
 rw [dirDist_cod,S.delete_rad _ _ (N.phase n) f.basic g.basic,
  cod_plus,cod_pre,cod_pre,S.cod_slot _ f.nonneg,S.cod_slot _ g.nonneg]
 simp [cod]
lemma comparison (ha:0<a) (hb:0<b) {U U':S.Claim a} {V V':S.Claim b}
  (i:U.Active r (fun n => z.R*N.m n)) (j:V.Active r N.m)
  (i':U'.Active r (fun n => z.R*N.m n)) (j':V'.Active r N.m)
  (p:combine z U.f V.f=combine z U'.f V'.f)
  (e:U.room+z.R*V.room=U'.room+z.R*V'.room):
  (N.frame a b).cap (U.call r) (V.call r)=(N.frame a b).cap (U'.call r) (V'.call r):=by
 let F:=N.frame a b
 have c:cod (F.cap (U.call r) (V.call r)⊓F.cap (U'.call r) (V'.call r)) ≤
   U.room+z.R*V.room:=by
  rw [Frame.cap,Frame.cap,← res_inf]
  exact le_of_forall_gt_imp_ge_of_dense fun t ht =>
   le_of_tendsto (F.cod_res _) (ultra_le
    (Local.compares N ha hb _ _ _ _ _ i j i' j' p e t ht))
 exact (cod_eq_of_le inf_le_left (c.trans (N.cap_claim i j).ge)).symm.trans
  (cod_eq_of_le inf_le_right (c.trans (e.le.trans (N.cap_claim i' j').ge)))
section Total
omit [Gigs O]
lemma onto (h:a≤b) (c:ℝ):
  Onto (N.frame b c) (N.frame a c) (across (S.rad h) _):=
 fun n => by simpa [frame,D] using S.pre_tri h (le_refl c) (N.phase n)
section
omit [S.Laws] [S.Local]
def radix (ha:0<a):S.Claim a where
 x n:=min (N.m n) a
 width:=0
 lim:=by simpa [ha.le] using N.small.min (tendsto_const_nhds (x:=a))
 hx _:=min_le_right ..
 f:=0
 phase := .zero
def k (a:ℝ):Series (S.T a):=
 fun n => pre (S.rad (min_le_right (N.m n) a)) ⊥
lemma free_k (a:ℝ) (n):Free (N.k a n):=free_bot.pre _
lemma active_radix (ha:0<a) (r):(N.radix ha).Active r N.m:=by
 filter_upwards [N.small.eventually (ge_mem_nhds ha)] with n hn
 simpa [Claim.y,radix]
lemma cheap_k (a:ℝ):Cheap N.m (N.k a):=by
 refine ⟨fun n => (N.free_k ..).rat, ?_⟩
 simp [Scale.Goes,(N.free_k ..).cost_zero]
end
omit [S.Local]
lemma cod_k (ha:0<a) : ∀ᶠ n in atTop,cod (N.k a n)=N.m n:=by
 filter_upwards [N.small.eventually (ge_mem_nhds ha)] with n hn
 rw [k,cod_pre,cod_bot,S.dim_T,min_eq_left hn,posPart_of_nonneg (N.m.pos n).le]
lemma k_unit (ha:0<a):N.m.Goes (fun n => cod (N.k a n)) 1:=
 tendsto_const_nhds.congr' (ultra_le ((N.cod_k ha).mono fun n h =>
  ((div_eq_one_iff_eq (N.m.pos n).ne').mpr h).symm))
lemma radix_call (ha:0<a) (r):(N.radix ha).call r=N.k a:=by
 funext; simp [Claim.call,radix,k]
end Total
lemma left_fill (ha:0<a) (hb:0<b):(N.frame a b).LFill (N.k b) where
 scale:=N.k_unit hb
 fill:=by
  have u:=Claim.active (Claim.fixed (le_refl a) (Profile.Phase.zero (F:=S.F))) unit N.qm
   (by simpa [Claim.room,Claim.fixed])
  have c:=N.cap_claim u (N.active_radix hb unit)
  rw [N.radix_call] at c
  unfold Claim.call at c
  simpa [Frame.Lc,Claim.room,Claim.fixed,radix,ha.le] using c
lemma twin_slot (N:S.Needle 1) (ha:0<a) {p:Profile} (hp:p.Phase S.F):
  (N.frame a a).Compatible (N.k a) (S.slot a p):=by
 rcases le_or_gt a p.mu with j|j
 · rw [(S.slot_top hp.nonneg).mpr j]
   simp [Frame.Compatible,Frame.Rc,Frame.cap,res_top]
 have u:=Claim.active (Claim.fixed (le_refl a) hp) unit N.small
  (show 0<a-p.mu from sub_pos.mpr j)
 have v:=N.active_radix ha unit
 have c:=N.comparison ha ha (U:=_) (U':=_) (by simpa using u)
  v (by simpa using v) u (by simp [radix,Claim.fixed]) (by simp [add_comm])
 rw [N.radix_call] at c
 unfold Claim.call at c
 simpa [Frame.Compatible,Frame.Rc,Frame.Lc,Claim.fixed,unit] using c
lemma twin (N:S.Needle 1) (ha:0<a):(N.frame a a).Twin (N.k a):=
 ⟨N.left_fill ha ha,N.cheap_k _,by simpa using N.twin_slot ha .zero⟩
private lemma replace (a:ℝ) (hb:0<b) {p:Profile} (hp:0≤p) (r:Modulator):
  (N.frame a b).Lc (N.k b) (S.slot a p) =
   (N.frame a b).cap (fun n => S.slot a (r.r n•p)) (N.k b):=by
 have l:N.m.Goes (fun n => |r.r n•p-p|.mu*cod (N.k b n)) 0:=by
  refine Tendsto.mono_left ?_ ultra_le
  have lim:=(r.lim.sub_const 1).abs.mul_const p.mu
  rw [sub_self,abs_zero,zero_mul] at lim
  refine lim.congr' ?_
  filter_upwards [N.cod_k hb] with n h
  have e : |r.r n•p-p| = |r.r n-1| • p:=by
   apply Profile.ext; intro z; rw [Profile.abs_apply,Profile.sub_apply,Profile.smul_apply,Profile.smul_apply,
    ← sub_one_mul,abs_mul,abs_of_nonneg (show 0≤p z from hp z)]
  rw [e,h,mul_div_cancel_right₀ _ (N.m.pos n).ne',Profile.mu_smul]
 rw [Frame.Lc]
 refine le_antisymm ?_ ?_ <;>
  refine dirDist_nonpos.mp ((Frame.cap_dr ..).le l (Eventually.of_forall fun n => ?_)) <;>
  refine (dirDist_mono_left inf_le_right _).trans ?_ <;>
  rw [dirDist_plus_left] <;>
  refine mul_le_mul_of_nonneg_right ((dirDist_le_dist ..).trans ?_) (cod_nonneg _)
 · rw [dist_comm]
   exact S.dist_slot _ (smul_nonneg (r.nonneg _) hp) hp
 · exact S.dist_slot _ (smul_nonneg (r.nonneg _) hp) hp
end Needle
structure Spread (z:TimeAxis) (w a b:ℝ):Prop where
 left:0<a
 right:0<b
 total:w=a+z.R*b
variable {z:TimeAxis} {w a b:ℝ}
lemma Spread.le (h:Spread z w a b):a≤w:=h.total.symm ▸
 le_add_of_nonneg_right (mul_pos z.R_pos h.right).le
lemma Spread.pos (h:Spread z w a b):0<w:=h.left.trans_le h.le
namespace Needle
variable [S.Laws] [S.Local] [Gigs O]
variable (N:S.Needle z) (h:Spread z w a b) {f g:Profile}
private lemma compare_span (hf:f.Phase S.F) (hg:g.Phase S.F)
  (r:Modulator) (ha:f.mu<a) (hb:g.mu≤b)
  (act : ∀ᶠ n in atTop,N.m n≤b-(r.r n•g).mu):
  (N.frame w b).Lc (N.k b) (S.slot w (combine z f g)) =
   (N.frame w b).cap (fun n => pre (S.rad h.le) (S.slot a (r.r n•f)))
    (fun n => S.slot b (r.r n•g)):=by
 have p:=phase_combine z hf hg
 have u:=Claim.active (Claim.fixed (le_refl w) p) r N.qm (by
  change 0<w-(combine z f g).mu
  rw [mu_combine,h.total]
  exact sub_pos.mpr (add_lt_add_of_lt_of_le ha
   (mul_le_mul_of_nonneg_left hb z.R_pos.le)))
 have v:=N.active_radix h.right r
 have u':=Claim.active (Claim.fixed h.le hf) r N.qm (sub_pos.mpr ha)
 have e:=N.comparison h.pos h.right u v u' (V':=Claim.fixed (le_refl b) hg)
  act (by simp [Claim.fixed,radix]) (by
   simp [Claim.fixed,radix,Claim.room]
   rw [h.total]
   ring)
 rw [radix_call] at e
 unfold Claim.call at e
 rw [N.replace w h.right p.nonneg r]
 simpa [Claim.fixed] using e
lemma dup:Dup (N.frame w b) (N.frame a b) (N.k b) (S.rad h.le) where
 fill:=N.left_fill h.pos h.right
 cheap:=N.cheap_k _
 onto:=N.onto _ _
 kernel:=by
  simpa [Frame.Lc] using N.compare_span h .zero .zero unit (by simpa using h.left)
   (by simpa using h.right.le)
   (by simpa using N.small.eventually (ge_mem_nhds h.right))
lemma chart_scaled (hf:f.Phase S.F) (hg:g.Phase S.F)
  (r:Modulator) (ha:f.mu<a) (hb:g.mu≤b)
  (act : ∀ᶠ n in atTop,N.m n≤b-(r.r n•g).mu):
  (N.dup h).chart (S.slot w (combine z f g)) =
   (N.frame a b).cap (fun n => S.slot a (r.r n•f)) (fun n => S.slot b (r.r n•g)):=
 ((N.dup h).eq_cap ..).mpr (N.compare_span h hf hg r ha hb act)
lemma chart_slot (hf:f.Phase S.F) (hg:g.Phase S.F)
  (ha:f.mu<a) (hb:g.mu<b):
  (N.dup h).chart (S.slot w (combine z f g)) =
   (N.frame a b).cap (fun _ => S.slot a f) (fun _ => S.slot b g):=by
 simpa [unit] using N.chart_scaled h hf hg unit ha hb.le
  (by simpa [unit] using N.small.eventually (ge_mem_nhds (sub_pos.mpr hb)))
lemma chart_left (hf:f.Phase S.F):
  (N.dup h).chart (S.slot w f)≤(N.frame a b).cap (fun _ => S.slot a f) (fun _ => ⊥):=by
 rcases le_or_gt a f.mu with e|e
 · simp [(S.slot_top hf.nonneg).mpr e,Frame.cap,res_top]
 · exact le_of_eq (by simpa using N.chart_slot h hf .zero e (by simpa using h.right))
lemma chart_right (N:S.Needle 1) (h:Spread 1 w a b) (hg:g.Phase S.F):
  (N.dup h).chart (S.slot w g)≤(N.frame a b).cap (fun _ => ⊥) (fun _ => S.slot b g):=by
 rcases le_or_gt b g.mu with e|e
 · simp [(S.slot_top hg.nonneg).mpr e,Frame.cap,res_top]
 · exact le_of_eq (by simpa using N.chart_slot h .zero hg (by simpa using h.left) e)
end Needle
end BSD.P2.Edges.Opp.Stage
end CurveBSD
end
section
open Filter
namespace CurveBSD
open MeasureTheory Set Filter
lemma displacement_map_apply {A B:Type*}
  [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] [SigmaCompactSpace A]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [T2Space B]
  {μ:Measure A} [Measure.OuterRegular μ]
  {f:A → B} (hf:Continuous f) (s:Set B):
  μ.map f s=μ (f ⁻¹' s):=by
 refine le_antisymm ?_ (Measure.le_map_apply hf.measurable.aemeasurable _)
 refine le_of_forall_gt_imp_ge_of_dense ?_
 intro r hr
 obtain ⟨U,hU,ho,hμ⟩:=(f ⁻¹' s).exists_isOpen_lt_of_lt r hr
 have hs:s⊆(f '' Uᶜ)ᶜ:=by
  rintro _ hx ⟨x,hxU,rfl⟩
  exact hxU (hU hx)
 have hm:MeasurableSet (f '' Uᶜ):=by
  obtain ⟨K,hk,he⟩:=SigmaCompactSpace.exists_compact_covering (X:=A)
  rw [← univ_inter Uᶜ, ← he,iUnion_inter,image_iUnion]
  exact MeasurableSet.iUnion fun n => (((hk n).inter_right ho.isClosed_compl).image hf).measurableSet
 refine (measure_mono hs).trans ?_
 rw [Measure.map_apply hf.measurable hm.compl]
 refine le_trans (measure_mono ?_) hμ.le
 intro x hx
 exact by_contra fun h => hx ⟨x,h,rfl⟩
namespace BSD.P2
lemma Level.volume_preimage_resTime (F:Level) (s):
  volume (F.resTime ⁻¹' s)=volume s:=by
 have hm:MeasurePreserving F.resTime:=
  TimeType.measurePreserving_map F.res F.continuous_res F.surjective_res
 haveI:Measure.Regular (volume:Measure TimeAxis):=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
 rw [← displacement_map_apply F.continuous_resTime,hm.map_eq]
lemma Level.ae_resTime (F:Level) (P:F.Time → Prop):
  (∀ᵐ x,P (F.resTime x)) ↔ ∀ᵐ x,P x:=by
 rw [ae_iff,ae_iff, ← F.volume_preimage_resTime {x | ¬P x}]
 rfl
variable {F:Level} {p q P Q:Profile}
lemma Profile.AtLevel.ae_down_iff (hp:p.AtLevel F) (hq:q.AtLevel F) (R:ℝ → ℝ → Prop):
  (∀ᵐ x,R (p.down F x) (q.down F x)) ↔ ∀ᵐ x,R (p x) (q x):=by
 rw [← F.ae_resTime]
 simp only [hp.down_resTime,hq.down_resTime]
namespace Displacement
noncomputable def kernel (F:Level) (p q:Profile) (z:F.Time×F.Time):ℝ:=
 z.1.R*p.down F z.1*q.down F (z.1*z.2)
lemma kernel_nonneg (hp:0≤p) (hq:0≤q) (z:F.Time×F.Time):
  0≤kernel F p q z:=
 mul_nonneg (mul_nonneg z.1.R_pos.le (hp _)) (hq _)
lemma measurable_kernel (F:Level) (p q):Measurable (kernel F p q):=by
 unfold kernel
 exact ((TimeType.measurable_R.comp measurable_fst).mul
  ((p.measurable_down F).comp measurable_fst)).mul
  ((q.measurable_down F).comp (measurable_fst.mul measurable_snd))
variable {μ:Measure F.Time} [SFinite μ]
lemma quasiMeasurePreserving_mul_right_prod:
  MeasureTheory.QuasiMeasurePreserving (fun z => z.1*z.2) (volume.prod μ) volume:=
 Measure.quasiMeasurePreserving_fst.comp
  (measurePreserving_mul_prod volume μ).quasiMeasurePreserving
lemma integral_kernel_gamma (w:Place F)
  (hi:Integrable (kernel F p q) (volume.prod (gamma F w))):
  F.mass w*(∫ z,kernel F p q z ∂volume.prod (gamma F w))=seamContact F w p q:=by
 rw [seamContact,integral_prod _ hi]
 congr 1
 apply integral_congr_ae
 refine ae_of_all _ fun x => ?_
 simp only [kernel,potential,integral_const_mul]
 ring
lemma integrable_potential_gamma (w:Place F)
  (hi:Integrable (kernel F p q) (volume.prod (gamma F w))):
  Integrable (fun x => p.down F x*potential F w q x):=by
 refine hi.integral_prod_left.congr (ae_of_all _ fun x => ?_)
 simp only [kernel,potential,integral_const_mul]
 ring
variable {s:Set F.Time} {C:ℝ}
lemma prod_gammaTotal (F:Level) (ρ:Measure F.Time):
  ρ.prod (gammaTotal F) =
   Measure.sum (fun w ↦ ENNReal.ofReal (F.mass w)•ρ.prod (gamma F w)):=by
 rw [gammaTotal,Measure.prod_sum_right]
 simp_rw [Measure.prod_smul_right]
lemma integrable_prod_gamma {f:F.Time×F.Time → ℝ}
  (hi:Integrable f (volume.prod (gammaTotal F))) (w:Place F):
  Integrable f (volume.prod (gamma F w)):=by
 rw [prod_gammaTotal] at hi
 exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (F.mass_pos w)).ne'
  ENNReal.ofReal_ne_top).mp (hi.mono_measure (Measure.le_sum
   (fun v => ENNReal.ofReal (F.mass v)•volume.prod (gamma F v)) w))
lemma hasSum_seamContact (hi:Integrable (kernel F p q) (volume.prod (gammaTotal F))):
  HasSum (fun w => seamContact F w p q) (∫ z,kernel F p q z ∂volume.prod (gammaTotal F)):=by
 have hw (w:Place F):=integral_kernel_gamma w (integrable_prod_gamma hi w)
 rw [prod_gammaTotal] at hi ⊢
 simpa only [integral_smul_measure,ENNReal.toReal_ofReal (F.mass_pos _).le,smul_eq_mul,hw]
  using hasSum_integral_measure hi
lemma lintegral_kernel_gamma_symm (w:Place F) (p q):
  (∫⁻ z,ENNReal.ofReal (kernel F p q z) ∂volume.prod (gamma F w)) =
   ∫⁻ z,ENNReal.ofReal (kernel F q p z) ∂volume.prod (gamma F w):=by
 rw [lintegral_prod_symm _ (measurable_kernel F p q).ennreal_ofReal.aemeasurable,
  lintegral_prod_symm _ (measurable_kernel F q p).ennreal_ofReal.aemeasurable,
  ← lintegral_gamma_inv F w (measurable_kernel F p q).ennreal_ofReal.lintegral_prod_left]
 apply lintegral_congr
 intro y
 rw [← lintegral_mul_right_eq_self _ y, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
 apply lintegral_congr
 intro x
 rw [← ENNReal.ofReal_mul (TimeType.R_pos _).le]
 congr 1
 dsimp [kernel]
 have he:y⁻¹.R*(x*y).R=x.R:=by
  rw [mul_comm, ← TimeType.mul_R,mul_inv_cancel_right]
 rw [mul_inv_cancel_right, ← mul_assoc, ← mul_assoc,he,mul_right_comm]
lemma seamContact_comm (w:Place F) (hp:0≤p) (hq:0≤q)
  (hi:Integrable (kernel F p q) (volume.prod (gamma F w)))
  (hi':Integrable (kernel F q p) (volume.prod (gamma F w))):
  seamContact F w p q=seamContact F w q p:=by
 rw [← integral_kernel_gamma w hi, ← integral_kernel_gamma w hi',
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (kernel_nonneg hp hq)) hi.aestronglyMeasurable,
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (kernel_nonneg hq hp)) hi'.aestronglyMeasurable,
  lintegral_kernel_gamma_symm]
variable {ι:Type*} {l:Filter ι} {ps qs:ι → Profile}
open Topology
end Displacement
end BSD.P2
end CurveBSD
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
def Speed.scale (σ:Speed):Count.Scale where
 u:=σ.u
 k n:=n+1
 s n := ↑(n+1:ℕ)
 k_pos n:=by omega
 s_pos n:=by positivity
 k_top:=σ.top
 s_top:=tendsto_natCast_atTop_atTop.comp σ.top
 slow:=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
  (tendsto_natCast_atTop_atTop.comp σ.top)
lemma Rate.slow (r:Rate) (σ:Speed):
  Count.Slow σ.scale (fun n => Fintype.card (Fin (r.dim n))):=by
 obtain ⟨C,k,h⟩:=r.poly
 have b (p:ℕ):Count.Slow σ.scale (fun n => σ.scale.k n^p):=by
  induction p with
  | zero => simpa using Count.Slow.const σ.scale 1
  | succ p hp =>
    simp only [pow_succ]
    exact hp.mul σ.scale.slow_k
 exact ((Count.Slow.const _ C).mul (b k)).mono
  (Eventually.of_forall (by simpa [Speed.scale] using h))
variable {r:Rate} {F L:Level} {p q:Pole} {M N:Box r}
def Budget (F:Level) (p:Pole) (M:Box r):Prop:=
 ∀ σ:Speed,Count.MatBound σ.scale F p M
def Allowed (F:Level) (M:Box r):Prop:=
 ∃ p:Pole,p.Valid F∧Budget F p M
namespace Budget
lemma allows (h:Budget F p M) (hp:p.Valid F):Allowed F M:=⟨p,hp,h⟩
lemma zero:Budget F p (0:Box r):=fun _ => .zero
lemma one:Budget F 0 (1:Box r):=fun _ => .one
lemma mono (h:Budget F p M) (h':p≤q):Budget F q M:=fun σ => (h σ).mono h'
lemma extend (h:Budget F p M) (h':F≤L):Budget L p M:=
 fun σ => Count.Bound.extend (h σ) h'
lemma neg (h:Budget F p M):Budget F p (-M):=fun σ => (h σ).neg
lemma add (h:Budget F p M) (h':Budget F p N):Budget F p (M+N):=
 fun σ => (h σ).add (h' σ)
lemma mul (h:Budget F p M) (h':Budget F q N):Budget F (p+q) (M*N):=
 fun σ => (h σ).mul (h' σ) (r.slow σ)
end Budget
namespace Allowed
lemma extend (h:Allowed F M) (h':F≤L):Allowed L M:=
 let ⟨p,a,b⟩:=h
 ⟨p,a.mono h',b.extend h'⟩
lemma zero:Allowed F (0:Box r):=Budget.zero.allows .zero
lemma one:Allowed F (1:Box r):=Budget.one.allows .zero
lemma neg (h:Allowed F M):Allowed F (-M):=
 let ⟨_,a,b⟩:=h
 b.neg.allows a
lemma add (h:Allowed F M) (h':Allowed F N):Allowed F (M+N):=
 let ⟨_,a,b⟩:=h
 let ⟨_,c,d⟩:=h'
 ((b.mono le_sup_left).add (d.mono le_sup_right)).allows (a.sup c)
lemma mul (h:Allowed F M) (h':Allowed F N):Allowed F (M*N):=
 let ⟨_,a,b⟩:=h
 let ⟨_,c,d⟩:=h'
 (b.mul d).allows (a.add c)
end Allowed
variable {A:Arith.{u}}
structure Effective (F:Level) (p:Pole):Prop where
 valid:p.Valid F
 nonneg:0≤p
structure Action (depth:Pole → Depth A) (F:Level) (r:Rate) where
 obj:A.C
 [neutral:Neutral obj]
 rank:P2.H.mass obj=1
 act:Box r → GenHom obj obj
 one:act 1=𝟙 _
 zero:act 0=0
 add {M N:Box r}:Allowed F M → Allowed F N → act (M+N)=act M+act N
 mul {M N:Box r}:Allowed F M → Allowed F N → act (M*N)=act N ≫ act M
 congr {M N:Box r}:Allowed F M → (∀ᶠ n in atTop,M n=N n) → act M=act N
 carries {M:Box r} {p q:Pole}:Effective F p → Effective F q → Budget F (p-q) M →
  Carries (depth p) (depth q) (act M)
noncomputable instance projection1917L136p1:BsdAux.TypeOf (@Action.neutral) := @Action.neutral
@[simp] theorem rewrite1917L137p1:BsdAux.TypeOf (@Action.one) := @Action.one
@[simp] theorem rewrite1917L137p2:BsdAux.TypeOf (@Action.zero) := @Action.zero
structure Data (depth:Pole → Depth A) (F:Level):Prop where
 zero:depth 0=0
 add {p q:Pole}:Effective F p → Effective F q → depth (p+q)=depth p+depth q
 cost {p:Pole}:Effective F p → (depth p).cost=p.width
 coprm {p q:Pole}:Effective F p → Effective F q → p⊓q=0 → (depth p).Coprm (depth q)
 action : ∀ r,Nonempty (Action depth F r)
def World (A:Arith.{u}) [Shifts A]:Prop:=
 ∀ F r,Nonempty (Action A.depth F r)
namespace Effective
lemma zero:Effective F 0:=⟨.zero,le_rfl⟩
lemma add (hp:Effective F p) (hq:Effective F q):Effective F (p+q):=
 ⟨hp.valid.add hq.valid,add_nonneg hp.nonneg hq.nonneg⟩
lemma inf (hp:Effective F p) (hq:Effective F q):Effective F (p⊓q):=
 ⟨hp.valid.inf hq.valid,le_inf hp.nonneg hq.nonneg⟩
lemma sub (hp:Effective F p) (hq:Effective F q) (le:q≤p):Effective F (p-q):=
 ⟨hp.valid.sub hq.valid,sub_nonneg.mpr le⟩
lemma mono (hp:Effective F p) (le:F≤L):Effective L p:=
 ⟨hp.valid.mono le,hp.nonneg⟩
lemma smul (hp : Effective F p) {s : ℝ} (hs : 0 ≤ s) : Effective F (s • p) :=
 ⟨hp.valid.smul s,smul_nonneg hs hp.nonneg⟩
lemma place (F:Level) (v:Place F):Effective F (Cell.place F v).pole:=
 ⟨.place F v,by intro x; change 0≤Set.indicator _ (1:Label → ℝ) x; simp [Set.indicator]; split <;> simp⟩
lemma posPart (hp:p.Valid F):Effective F p⁺ :=
 ⟨hp.sup .zero,le_sup_right⟩
end Effective
variable {d d':Pole → Depth A}
namespace Action
lemma neg (a:Action d F r) (h:Allowed F M):
  a.act (-M) = -(a.act M):=by
 rw [eq_neg_iff_add_eq_zero, ← a.add h.neg h,neg_add_cancel,a.zero]
lemma sub (a:Action d F r) (h:Allowed F M) (k:Allowed F N):
  a.act (M-N)=a.act M-a.act N:=by
 simp [sub_eq_add_neg,a.add h k.neg,a.neg k]
def restrict (a:Action d L r) (le:F≤L) (eq : ∀ p,Effective F p → d p=d' p):
  Action d' F r where
 obj:=a.obj
 rank:=a.rank
 act:=a.act
 one:=a.one
 zero:=a.zero
 add h k:=a.add (h.extend le) (k.extend le)
 mul h k:=a.mul (h.extend le) (k.extend le)
 congr h:=a.congr (h.extend le)
 carries hp hq b:=by
  rw [← eq _ hp, ← eq _ hq]
  exact a.carries (hp.mono le) (hq.mono le) (b.extend le)
end Action
namespace Data
lemma restrict (h:Data d L) (le:F≤L):Data d F where
 zero:=h.zero
 add hp hq:=h.add (hp.mono le) (hq.mono le)
 cost hp:=h.cost (hp.mono le)
 coprm hp hq:=h.coprm (hp.mono le) (hq.mono le)
 action r:=(h.action r).map fun a => a.restrict le fun _ _ => rfl
lemma lattice (h:Data d F) (hp:Effective F p) (hq:Effective F q):
  (d (p⊓q)).sub=(d p).sub⊔(d q).sub ∧
  (d (p⊔q)).sub=(d p).sub⊓(d q).sub:=by
 let r:=p⊓q
 have hr:Effective F r:=hp.inf hq
 have h₁:=hp.sub hr inf_le_left
 have h₂:=hq.sub hr inf_le_right
 have a:=h.add h₁ hr
 have b:=h.add h₂ hr
 rw [sub_add_cancel] at a b
 have hc:=h.coprm h₁ h₂ (by rw [← inf_sub,sub_self])
 rw [a,b,Depth.add_sub,Depth.add_sub, ← Depth.onSub_sup, ← Depth.onSub_inf]
 constructor
 · rw [hc,Depth.onSub_top,Depth.down_unit]
 · have he:p⊔q=p-r+(q-r)+r:=by
    rw [← add_left_cancel_iff (a:=r),inf_add_sup]; abel
   have hd:=hc.down_inf (𝟙_ A.C)
   simp only [Depth.down_unit] at hd
   rw [he,h.add (h₁.add h₂) hr,h.add h₁ h₂,Depth.add_sub,hd]
end Data
lemma World.data [Shifts A] (h:World A) (F:Level):Data A.depth F where
 zero:=A.depth_zero
 add hp hq:=A.depth_add hp.nonneg hp.valid.1 hq.nonneg hq.valid.1
 cost hp:=A.depth_cost hp.nonneg hp.valid.1
 coprm hp hq he:=by
  have k:=A.depth_inf hp.nonneg hp.valid.1 hq.nonneg hq.valid.1
  rw [he,A.depth_zero] at k
  exact k.symm
 action:=h F
end BSD.H.Mat
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter
namespace BSD.H.Mat
open P2 P2.H
universe u
variable {A:Arith.{u}} {X:A.C}
def graph (a:GenHom X X):Cut (X ⊞ X):=
 kernelSubobject ((A.η.map biprod.fst ≫ a)-A.η.map biprod.snd)
def row (a b:GenHom X X):Cut ((X ⊞ X) ⊞ X):=
 kernelSubobject ((A.η.map (biprod.fst ≫ biprod.fst) ≫ a) +
  (A.η.map (biprod.fst ≫ biprod.snd) ≫ b)-A.η.map biprod.snd)
def byScalar (z:GenHom (𝟙_ A.C) (𝟙_ A.C)) (X:A.C):GenHom X X:=
 A.η.map (ρ_ X).inv ≫ genTensor (𝟙 _) z ≫ A.η.map (ρ_ X).hom
structure Input (A:Arith.{u}) (F:Level) where
 place:FPlace F → Shift A
 weight (v):(place v).weight=F.mass (.finite v)
 separated {v w}:v≠w → (place v).Coprm (place w)
 speed:Speed
 obj:Rate → A.C
 [neutral (r:Rate):Neutral (obj r)]
 rank (r):P2.H.mass (obj r)=1
 unit:obj 1 ≅ 𝟙_ A.C
 act {r:Rate}:Family F r → GenHom (obj r) (obj r)
 one {r}:act (1:Family F r)=𝟙 _
 add {r} {M N:Family F r}:
  Eligible speed M → Eligible speed N → act (M+N)=act M+act N
 mul {r} {M N:Family F r}:
  Eligible speed M → Eligible speed N → act (M*N)=act N ≫ act M
 congr {r} {M N:Family F r}:
  Eligible speed M → (∀ᶠ n in speed.u.toFilter,M n=N n) → act M=act N
 compatible (r:Rate) {a}:
  Tag speed a →
  act (times r a)=byScalar
   (A.η.map unit.inv ≫ act (times 1 a) ≫ A.η.map unit.hom) (obj r)
 price {r} {M:Family F r} {a t}:
  Eligible speed M → Tag speed a → 0<t → Lead speed a M t →
  ((-t:ℝ):WithBot ℝ)≤cutDegree (row (act (times r a)) (act M))
 calibration {a v t s}:
  Tag speed a → Deep speed a v t → 0<s → s<t →
  Rational (graph (act (times 1 a))) →
  (place v s).spec (graph (act (times 1 a)))≤(place v s).spec (graph 0)
def Fits {F:Level} (i:Input A F) (d:Pole → Depth A):Prop:=
 Data d F ∧
 ∀ (v : FPlace F) ⦃s : ℝ⦄, 0 ≤ s → d (s • (Cell.place F (.finite v)).pole) = i.place v s
noncomputable instance projection2492L67p1:BsdAux.TypeOf (@Input.neutral) := @Input.neutral
end BSD.H.Mat
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter
namespace BSD.H.Mat
open P2 P2.H
universe u
variable {A:Arith.{u}} {X Y Z:A.C} {a b:GenHom X X} {d e:Depth A}
open Category Subobject BSD.SharedCat
def Lands (a:GenHom X X) (d:Depth A):Prop:=
 ∀ {Z:A.C} (x y:Z ⟶ X),A.η.map x ≫ a=A.η.map y →
 imageSubobject y≤d.down X
def Seal (a:GenHom X X) (d:Depth A):Prop:=
 ∃ (Q:A.C) (_:Bundle Q) (u v:X ⟶ Q) (r:Q ⟶ d.red X),
  a ≫ A.η.map v=A.η.map u∧u ≫ r=0∧v ≫ r=d.π X
lemma Seal.lands (h:Seal a d):Lands a d:=by
 obtain ⟨Q,_,u,v,r,w,h,k⟩:=h
 intro Z x y e
 have eq:y ≫ v=x ≫ u:=generic_map_injective (by
  rw [Functor.map_comp,Functor.map_comp,← e,assoc,w])
 rw [← d.kernel_π,image_le_kernel_iff,← k,← assoc,eq,assoc,h,comp_zero]
lemma Seal.whisker (h:Seal a d) (Y:A.C) [Bundle Y]:
  Seal (genTensor (𝟙 (A.η.obj Y)) a) d:=by
 obtain ⟨Q,_,u,v,r,w,h,k⟩:=h
 refine ⟨Y ⊗ Q,inferInstance,Y ◁ u,Y ◁ v,Y ◁ r ≫ (d.redRight ..).inv,?_,?_,?_⟩
 · rw [map_whiskerLeft_genTensor,map_whiskerLeft_genTensor,genTensor_comp,id_comp,w]
 · rw [← assoc, ← MonoidalCategory.whiskerLeft_comp,h]; simp
 · rw [← assoc, ← MonoidalCategory.whiskerLeft_comp,k,← d.π_redRight_hom,assoc,Iso.hom_inv_id,comp_id]
lemma Seal.conjugate (h:Seal a d) (i:Y ≅ X):
  Seal (A.η.map i.hom ≫ a ≫ A.η.map i.inv) d:=by
 obtain ⟨Q,b,u,v,r,w,h,k⟩:=h
 refine ⟨Q,b,i.hom ≫ u,i.hom ≫ v,r ≫ d.redMap i.inv,?_,?_,?_⟩
 · rw [assoc,assoc,← Functor.map_comp,Iso.inv_hom_id_assoc,w,Functor.map_comp]
 · rw [assoc,← assoc u,h,zero_comp,comp_zero]
 · rw [assoc,← assoc v,k,d.π_redMap,Iso.hom_inv_id_assoc]
lemma seal_of_spec [Bundle X] (rat:Rational (graph a))
  (h:d.spec (graph a)≤d.spec (graph 0)):Seal a d:=by
 let S:=sat (graph a)
 have w:S≤kernelSubobject (biprod.snd ≫ d.π X):=by
  rw [← d.π_redMap,kernel_comp, ← push_le_iff_le_pull]
  refine h.trans ?_
  rw [Depth.spec,push_le_iff_le_pull, ← kernel_comp,d.π_redMap,kernel_comp]
  refine le_trans (b:=kernelSubobject biprod.snd) ?_ ?_
  · rw [(saturated_kernel _).le_iff,liftCut_kernel]
    refine (liftCut_sat_le _).trans ?_
    rw [le_kernel_iff]
    simpa [Preadditive.comp_sub] using le_kernel_iff.mp
     (show graph (0:GenHom X X)≤kernelSubobject
      ((A.η.map biprod.fst ≫ 0)-A.η.map biprod.snd) from le_rfl)
  · rw [← pull_bot]
    exact pull_mono _ bot_le
 let r:S.quot ⟶ d.red X:=cokernel.desc _ _ (le_kernel_iff.mp w)
 have hr:S.proj ≫ r=biprod.snd ≫ d.π X:=cokernel.π_desc ..
 refine ⟨S.quot,inferInstance,-(biprod.inl ≫ S.proj),biprod.inr ≫ S.proj,r,?_,?_,?_⟩
 · rw [Functor.map_neg,Functor.map_comp,Functor.map_comp,eq_neg_iff_add_eq_zero,
    ← assoc,← Preadditive.add_comp, ← image_le_kernel_iff, ← liftCut_kernel, ← pull_bot,pull_proj_bot,
    rat.liftCut_sat,graph,image_le_kernel_iff]
   simp [Preadditive.comp_sub,Preadditive.add_comp, ← Functor.map_comp, ← Functor.map_comp_assoc]
 · rw [Preadditive.neg_comp,assoc,hr,biprod.inl_snd_assoc]; simp
 · rw [assoc,hr]; simp
private lemma of_deg {u:ℝ} {V:Cut X} (h:(u:WithBot ℝ)≤cutDegree V):
  Rational V∧u≤cutDeg V:=by
 unfold cutDegree at h
 split at h
 · exact ⟨by assumption,WithBot.coe_le_coe.mp h⟩
 · simp at h
namespace Input
variable {F:Level} (i:Input A F) {r:Rate}
lemma graph_rational {M:Family F r} (h:Eligible i.speed M):
  Rational (graph (i.act M)):=by
 obtain ⟨z,t,a,b,c⟩:=h.exists_lead
 have k:=(of_deg (i.price h a b c)).1.pull (biprod.lift
  (biprod.lift 0 biprod.fst) biprod.snd)
 rw [row,pullCut,← kernel_comp,Preadditive.comp_sub,Preadditive.comp_add,
  ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp] at k
 simpa [graph,← assoc] using k
open Topology
private lemma close_down [Bundle X] (S:Subobject X) (v:Shift A) {t:ℝ}
  (h : ∀ s,0<s → s<t → S≤(v s).down X):
  S≤(v t).down X:=by
 rcases le_or_gt t 0 with e | e
 · simp [v.of_nonpos e]
 let T:=S⊔(v t).down X
 have top:liftCut T=⊤:=by simp [T,liftCut_sup]
 suffices u : subdeg T ≤ subdeg ((v t).down X) by
  rw [eq_of_subdeg_le le_sup_right (by rw [top,Depth.liftCut_down]) u]
  exact le_sup_left
 rw [Depth.subdeg_down,v.cost_apply e.le]
 apply ge_of_tendsto (f:=fun s => deg X-P2.H.mass X*(v.weight*s)) (x:=𝓝[<] t)
 · exact (show Continuous _ by fun_prop).continuousWithinAt
 filter_upwards [Ioo_mem_nhdsLT e] with s hs
 rw [← v.cost_apply hs.1.le, ← Depth.subdeg_down]
 exact subdeg_le (sup_le (h _ hs.1 hs.2)
  (Depth.down_mono (v.monotone hs.2.le) _)) (by rw [top,Depth.liftCut_down])
lemma lands {z:ℕ → F} (hz:Tag i.speed z) (r:Rate) {v:FPlace F} {t:ℝ}
  (h : ∀ s<t,Deep i.speed z v s):
  Lands (i.act (times r z)) (i.place v t):=by
 intro Z x y e
 apply close_down
 intro s s0 st
 have rat:=i.graph_rational hz
 obtain ⟨u,su,ut⟩:=exists_between st
 have k:=seal_of_spec rat (i.calibration hz (h u ut) s0 su rat)
 rw [i.compatible _ hz] at e
 exact (((k.conjugate i.unit.symm).whisker _).conjugate
  (ρ_ _).symm).lands x y e
end Input
private lemma gluing (y:Z ⟶ X) (f:kernel y ⟶ Y) [Mono f]
  (hm : P2.H.mass Y + P2.H.mass X ≤ P2.H.mass Z) (hd : deg Y + deg X ≤ deg Z) :
  Epi y∧IsIso f:=by
 have h:A.weight Y+A.weight X≤A.weight Z:=
  Prod.Lex.le_iff.mpr <| hm.lt_or_eq.imp_right (fun e => ⟨e,hd⟩)
 rw [← A.weight.size_kernel_add_rk y,A.weight.size_kernelSubobject] at h
 constructor
 · apply A.weight.epi_of_len_le_rk A.weight_faithful
   · exact le_of_add_le_add_left ((add_le_add_left (A.weight.len_le_of_mono f) _).trans h)
   · exact Contravariant.AddLECancellable
 · apply A.weight.isIso_of_mono_of_len_le A.weight_faithful
   · exact le_of_add_le_add_right (h.trans (add_le_add_right (A.weight.rk_le_len_target y) _))
   · exact Contravariant.AddLECancellable
private lemma carries_desc [Bundle X] (y:Y ⟶ X) [Epi y]
  (h:Carries d 0 (A.η.map y ≫ b)):Carries d 0 b:=by
 rw [Carries.to_zero_iff] at h ⊢
 obtain ⟨g,h⟩:=h
 rw [← Functor.map_comp_assoc,d.naturality,Functor.map_comp_assoc] at h
 have w:kernel.ι (y ▷ d.obj) ≫ g=0:=generic_map_injective (by
  rw [Functor.map_comp,h,← Functor.map_comp_assoc,kernel.condition]; simp)
 obtain ⟨j,r⟩:=CokernelCofork.IsColimit.desc'
  (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel _)) _ w
 exact ⟨j,by rw [← cancel_epi (A.η.map (y ▷ d.obj)),← h,← Functor.map_comp]; exact congrArg _ r⟩
private lemma kernel_test [Bundle X] [IsIso a]
  (ha:Lands a d) (x y z:Z ⟶ X)
  (faith : ∀ {W:A.C} (f:W ⟶ Z),f ≫ x=0 → f ≫ y=0 → f ≫ z=0 → f=0)
  (eqn:(A.η.map x ≫ a)+(A.η.map y ≫ b)=A.η.map z)
  (hm : P2.H.mass X + P2.H.mass X ≤ P2.H.mass Z)
  (hd:(deg X-P2.H.mass X*d.cost)+deg X≤deg Z):
  Carries d 0 (inv a)∧Carries d 0 (b ≫ inv a):=by
 have ker:A.η.map (kernel.ι y ≫ x) ≫ a=A.η.map (kernel.ι y ≫ z):=by
  rw [Functor.map_comp,assoc,Functor.map_comp, ← eqn,Preadditive.comp_add,
   ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,kernel.condition]; simp
 have hz:=image_le_iff.mp (ha _ _ ker)
 let f:=(d.down X).factorThru _ hz
 have rel:f ≫ (d.down X).arrow=kernel.ι y ≫ z:=factorThru_arrow ..
 have:Mono f:=by
  apply Preadditive.mono_of_cancel_zero
  intro W g h
  rw [← cancel_mono (kernel.ι y),zero_comp]
  have e:(g ≫ kernel.ι y) ≫ z=0:=by rw [assoc,← rel,← assoc,h,zero_comp]
  refine faith _ (generic_map_injective ?_) (by simp) e
  rw [← cancel_mono a,assoc,Functor.map_comp_assoc,ker,← Functor.map_comp,
   ← assoc,e]; simp
 obtain ⟨_,_⟩:=gluing y f (by rwa [d.mass_down]) (by
  change subdeg _+_≤_
  rwa [d.subdeg_down])
 have k:Carries d 0 (inv a):=by
  refine Carries.to_zero_iff.mpr ⟨d.lift X ≫ inv f ≫ kernel.ι y ≫ x, ?_⟩
  rw [← cancel_mono a,Functor.map_comp_assoc,Functor.map_comp_assoc,
   ker,← rel,← Functor.map_comp,IsIso.inv_hom_id_assoc, ← Functor.map_comp,
   d.lift_arrow,assoc,IsIso.inv_hom_id,comp_id]
 refine ⟨k,carries_desc y ?_⟩
 rw [← assoc,show A.η.map y ≫ b=A.η.map z-(A.η.map x ≫ a) by
  rw [← eqn]; abel,
  Preadditive.sub_comp,assoc,IsIso.hom_inv_id,comp_id,sub_eq_add_neg]
 exact ((Carries.map z).comp k).add
  (((Carries.map x).weaken d.nonneg le_rfl).neg)
lemma carr_row [Neutral X] [IsIso a] (hm:P2.H.mass X=1) (h:Lands a d)
  (price:((-d.cost:ℝ):WithBot ℝ)≤cutDegree (row a b)):
  Carries d 0 (inv a)∧Carries d 0 (b ≫ inv a):=by
 let S:=sat (row a b)
 obtain ⟨rat,hd⟩:=of_deg price
 refine kernel_test h (S.arrow ≫ biprod.fst ≫ biprod.fst)
  (S.arrow ≫ biprod.fst ≫ biprod.snd) (S.arrow ≫ biprod.snd) ?_ ?_ ?_ ?_
 · intro W f hf hg hi
   rw [← cancel_mono S.arrow,zero_comp]
   ext <;> simp [hf,hg,hi]
 · rw [Functor.map_comp_assoc,Functor.map_comp_assoc A.η S.arrow,
    Functor.map_comp A.η S.arrow, ← Preadditive.comp_add, ← sub_eq_zero,
    ← Preadditive.comp_sub, ← image_le_kernel_iff, ← push_top]
   change pushCut _ _≤row a b
   rw [pushCut_arrow_top,rat.liftCut_sat]
 · rw [rat.mass_sat,row]
   refine (show ∀ g : GenHom ((X ⊞ X) ⊞ X) X, _ ≤ size (kernelSubobject g) from ?_) _
   intro g
   suffices P2.H.mass X + P2.H.mass X + rk g ≤ size (kernelSubobject g) + rk g by linarith
   rw [size_kernel_add_rk,len_generic,mass_biprod,mass_biprod]
   exact add_le_add_right (rk_le_len_target _) _
 · rw [Neutral.deg_zero,hm,one_mul,add_zero,zero_sub]
   exact hd
abbrev Scalar (A:Arith.{u}):=GenHom (𝟙_ A.C) (𝟙_ A.C)
lemma isIso_scalar {z:Scalar A} (hz:z≠0):IsIso z:=by
 let U:Cut (𝟙_ A.C):=imageSubobject z
 have nz:size U≠0:=by rwa [Ne,size_eq_zero,image_eq_bot_iff]
 have e:pushCut (ρ_ _).hom ((BSD.P2.H.tensorCut U U))=U:=by
  rw [tensorCut_eq_inf,pushCut_inf,pushCut_rightUnitor,
   show (ρ_ (𝟙_ A.C)).hom=(λ_ _).hom by monoidal,
   pushCut_leftUnitor,inf_idem]
 have:Epi z:=by
  rw [← image_eq_top_iff]
  change U=⊤
  rw [← size_eq_mass,mass_unit,← mul_right_inj' nz,
   ← size_tensorCut,mul_one, ← size_pushCut_mono (ρ_ _).hom,e]
 exact isIso_of_epi_of_len_le z le_rfl
lemma byScalar_comp (z w:Scalar A) (X:A.C):
  byScalar z X ≫ byScalar w X=byScalar (z ≫ w) X:=by
 unfold byScalar
 rw [assoc,assoc,← Functor.map_comp_assoc,Iso.hom_inv_id,A.η.map_id,id_comp]
 rw [genTensor_comp_assoc,id_comp]
lemma byScalar_comp_assoc (z w:Scalar A) (X:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  byScalar z X ≫ byScalar w X ≫ BXw=byScalar (z ≫ w) X ≫ BXw:=by
 apply BX.Follow.one
 apply byScalar_comp <;> assumption
lemma isIso_byScalar (z:Scalar A) [IsIso z] (X:A.C):
  IsIso (byScalar z X):=by
 unfold byScalar genTensor; infer_instance
private lemma unit_nat (f:GenHom X Y):
  genTensor f (𝟙 _) ≫ A.η.map (ρ_ _).hom=A.η.map (ρ_ _).hom ≫ f:=by
 unfold genTensor
 rw [Functor.Monoidal.map_rightUnitor,Functor.Monoidal.map_rightUnitor,
  assoc,assoc]
 erw [Iso.hom_inv_id_assoc (Functor.Monoidal.μIso A.η Y (𝟙_ A.C))]
 rw [tensorHom_id,← whisker_exchange_assoc,rightUnitor_naturality,assoc,assoc]
 rfl
lemma byScalar_comm (z:Scalar A) (f:GenHom X Y):
  byScalar z X ≫ f=f ≫ byScalar z Y:=by
 have h:f ≫ A.η.map (ρ_ _).inv =
   A.η.map (ρ_ _).inv ≫ genTensor f (𝟙 _):=by
  rw [← cancel_epi (A.η.map (ρ_ _).hom), ← Functor.map_comp_assoc,Iso.hom_inv_id,
   A.η.map_id,id_comp,← assoc,← unit_nat,assoc, ← Functor.map_comp,
   Iso.hom_inv_id,A.η.map_id,comp_id]
 unfold byScalar
 rw [← assoc f,h,assoc,assoc,assoc,← unit_nat,
  genTensor_comp_assoc,genTensor_comp_assoc,id_comp,id_comp,comp_id,comp_id]
lemma byScalar_comm_assoc (z:Scalar A) (f:GenHom X Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  byScalar z X ≫ f ≫ BXw=f ≫ byScalar z Y ≫ BXw:=by
 apply BX.Follow.two
 apply byScalar_comm <;> assumption
lemma carries_byScalar {z:Scalar A} (h:Carries d e z) (X:A.C):
  Carries d e (byScalar z X):=
 (Carries.map _).comp ((h.left X).comp (Carries.map _))
lemma carries_inv [Bundle X] [IsIso a] (h:Carries d e a) (k:d.cost=e.cost):
  Carries e d (inv a):=by
 obtain ⟨φ,h⟩:=h
 have:Mono (φ ≫ e.tr X):=(mono_generic_iff _).mp (by rw [h]; infer_instance)
 have:Mono φ:=mono_of_mono _ (e.tr X)
 have:IsIso φ:=isIso_of_mono_of_deg_le _
  (by simp [Depth.mass_obj]) (by simp [deg_tensor,Depth.mass_obj,Depth.deg_obj,k])
 exact ⟨inv φ,by rw [← cancel_epi (A.η.map φ), ← Functor.map_comp,
  IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc,h,assoc,
  IsIso.hom_inv_id,comp_id]⟩
end BSD.H.Mat
end CurveBSD
end
end
namespace CurveBSD.BSD.P2.H
structure Qualities (A:Arith):Prop where
 frame:FrameCompat A
 deck:Nonempty (BitDeck A)
 neutral {m : ℝ} (hm : 0 ≤ m) : ∃ X : A.C, Neutral X ∧ mass X = m
structure Provider (A:Arith) [Shifts A]:Prop extends Qualities A where
 world:BSD.H.Mat.World A
end CurveBSD.BSD.P2.H
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
open scoped Classical
variable {P:Pencil} {F:Level}
private lemma IsFull.represent (h:P.IsFull)
  (e:P.USec →ₐ[Qbar] Qbar)
  (he:e P.uY=1∨(e P.uX=1∧e P.uY=0)):
  ∃ x, ∀ n s,P.At n s → P.uVal x s=0 → e s=0:=by
 have detect : ∃ a,P.At 1 a∧e a≠0:=by
  rcases he with f|⟨f,_⟩
  · exact ⟨_,P.pure_uY,by rw [f]; exact one_ne_zero⟩
  · exact ⟨_,P.pure_uX,by rw [f]; exact one_ne_zero⟩
 have lin : ∃ b,P.At 1 b∧b≠0∧e b=0:=by
  rcases he with f|⟨_,f⟩
  · exact ⟨_,P.pure_linearForm (e P.uX),P.linearForm_ne_zero _,by simp [linearForm,f]⟩
  · exact ⟨_,P.pure_uY,P.uY_ne_zero,f⟩
 have ne {t} (ht:e t≠0):t≠0:=by rintro rfl; simp at ht
 by_contra! bad
 have many (D : P.Point →₀ ℕ) : ∃ n s, P.At (n+1) s ∧ e s ≠ 0 ∧ D ≤ s.zeros := by
  induction D using Reduce.divisor_induction with
  | zero =>
     obtain ⟨a,ha,ea⟩:=detect
     exact ⟨0,a,ha,ea,fun _ ↦ Nat.zero_le _⟩
  | step x D ih =>
     obtain ⟨n,s,hs,es,le⟩:=ih
     obtain ⟨m,t,ht,hx,et⟩:=bad x
     refine ⟨m+n,t*s,ht.mul hs,by rw [map_mul]; exact mul_ne_zero et es,?_⟩
     rw [ht.zeros_mul (ne et) hs (ne es)]
     refine add_le_add ?_ le
     rwa [Reduce.pt_le_iff,ht.mem_zeros (ne et),P.order_ne_zero_iff]
 obtain ⟨b,hb,b0,eb⟩:=lin
 obtain ⟨n,s,hs,es,le⟩:=many b.zeros
 have ord x:(P.uExpansion x b).order≤(P.uExpansion x s).order:=by
  rw [← P.order_unit, ← P.order_unit, ← hb.zeros_eq b0, ← hs.zeros_eq (ne es)]
  exact_mod_cast le x
 obtain ⟨u,_,rfl⟩:=h n 1 b s hb hs b0 ord
 simp [eb] at es
lemma IsFull.character (h:P.IsFull)
  (e:P.USec →ₐ[Qbar] Qbar)
  (he:e P.uY=1∨(e P.uX=1∧e P.uY=0)):
  ∃ x,P.uVal x=e:=by
 obtain ⟨x,hx⟩:=h.represent e he
 have chart : ∃ c,P.At 1 c∧P.uVal x c=1∧e c=1:=by
  rcases P.y0_cases x with f|⟨g,f⟩
  · rcases he with ey|⟨ex,ey⟩
    · exact ⟨_,P.pure_uY,by simpa,ey⟩
    have:=hx 1 _ (P.pure_linearForm (P.x0 x)) (by simp [linearForm,f])
    simp [linearForm,ex,ey] at this
  · have ey:=hx 1 _ P.pure_uY (by simpa)
    rcases he with ey'|⟨ex,_⟩
    · simp [ey] at ey'
    exact ⟨_,P.pure_uX,by simpa,ex⟩
 obtain ⟨c,hc,xc,ec⟩:=chart
 have eq {n s} (hs:P.At n s):P.uVal x s=e s:=by
  have ht:=hs.sub ((hc.power_one n).smul (P.uVal x s))
  have a:=hx n _ ht (by simp [xc])
  symm; simpa [ec,sub_eq_zero] using a
 refine ⟨x,AlgHom.ext fun s ↦ ?_⟩
 rw [← s.sum_uMon,map_sum,map_sum]
 exact Finset.sum_congr rfl fun _ _ ↦ eq ((P.pure_uMon _).smul _)
variable {g:GQ} {x y:P.Point}
def Moves (P:Pencil) (g:GQ) (x y:P.Point):=
 ∀ m,P.uVal y (P.uMon m)=g (P.uVal x (P.uMon m))
def swing (P:Pencil) (g:GQ) (x:P.Point):=
 Classical.epsilon (P.Moves g x)
private lemma fixed (hg:F.res g=1) {a:Qbar} (ha:a∈F.toIntermediateField):
  g a=a:=by
 have e:=F.coe_res g ⟨a,ha⟩
 rw [hg] at e
 exact e.symm
private lemma turn_eval (hf:P.AtLevel F) (hg:F.res g=1) (x:P.Point):
  P.IsEval (fun m ↦ g (P.uVal x (P.uMon m))) where
 one:=by
  change g (P.uVal x 1)=_
  simp
 mul m n:=by
  have h:=(P.uMon m*P.uMon n).sum_uMon
  rw [Sec.uni_uMon_mul_uMon] at h
  rw [Finsupp.linearCombination_apply,Finsupp.sum, ← map_mul, ← map_mul, ← h,
   map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,smul_eq_mul,smul_eq_mul,map_mul,fixed hg (hf.times ..)]
lemma IsFull.moves (h:P.IsFull) (hf:P.AtLevel F) (hg:F.res g=1) (x:P.Point):
  P.Moves g x (P.swing g x):=by
 let e:=P.uEval _ (turn_eval hf hg x)
 have ex:e P.uX=g (P.x0 x):=by rw [← P.uVal_uX]; exact P.uEval_uMon ..
 have ey:e P.uY=g (P.y0 x):=by rw [← P.uVal_uY]; exact P.uEval_uMon ..
 have he:e P.uY=1∨(e P.uX=1∧e P.uY=0):=by
  rw [ex,ey]
  rcases P.y0_cases x with f|⟨d,f⟩
  · simp [f]
  · simp [f,d]
 obtain ⟨y,hy⟩:=h.character e he
 apply Classical.epsilon_spec (p:=P.Moves g x)
 exact ⟨y,fun m ↦ by rw [hy]; exact P.uEval_uMon ..⟩
namespace Moves
lemma refl (x:P.Point):P.Moves 1 x x:=fun _ ↦ rfl
lemma symm (m:P.Moves g x y):P.Moves g⁻¹ y x:=by
 intro j
 rw [m]
 exact (g.symm_apply_apply _).symm
lemma trans (m:P.Moves g x y) {b:GQ} {z} (n:P.Moves b y z):
  P.Moves (b*g) x z:=by
 intro j
 rw [n,m]
 rfl
lemma unique (m:P.Moves g x y) (h:P.IsFull) {z} (n:P.Moves g x z):
  y=z:=
 h.ext y z 1 fun i ↦ by rw [m,n,one_mul]
variable (m:P.Moves g x y)
include m
lemma x0:P.x0 y=g (P.x0 x):=by simp only [← P.uVal_uX]; exact m _
lemma y0:P.y0 y=g (P.y0 x):=by simp only [← P.uVal_uY]; exact m _
lemma g0 (i):P.g0 y i=g (P.g0 x i):=by simp only [← P.uVal_uGen]; exact m _
lemma ht:P.ht y=P.ht x:=by
 rw [Pencil.ht,m.x0,hgt_conjugate]
 rfl
lemma val (hg:F.res g=1) {s:P.USec} (hs:s.AtLevel F):
  P.uVal y s=g (P.uVal x s):=by
 rw [← s.sum_uMon,map_sum,map_sum,map_sum]
 refine Finset.sum_congr rfl fun i _ ↦ ?_
 rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_mul,m]
 have hc:s.uni i∈F.toIntermediateField:=by rw [Sec.uni_apply]; exact hs _
 rw [fixed hg hc]
end Moves
namespace IsFull
variable (h:P.IsFull) (hf:P.AtLevel F) (hg:F.res g=1)
include h
include hf hg
lemma swing_inj:Function.Injective (P.swing g):=by
 intro a b e
 have m:=(h.moves hf hg a).symm
 rw [e] at m
 exact m.unique h (h.moves hf hg b).symm
end IsFull
lemma Moves.based (m:P.Moves g x y) (hx:P.Based x F):
  P.Based y F:=by
 have H {a:Qbar} (ha:a∈F.toIntermediateField):g a∈F.toIntermediateField:=
  F.coe_res g ⟨a,ha⟩ ▸ (F.res g ⟨a,ha⟩).property
 exact ⟨m.x0.symm ▸ H hx.x0,m.y0.symm ▸ H hx.y0,fun i ↦ (m.g0 i).symm ▸ H (hx.g0 i)⟩
lemma Moves.res {b:GQ} {z} (m:P.Moves g x y) (n:P.Moves b x z)
  (h:P.IsFull) (hx:P.Based x F) (he:F.res g=F.res b):y=z:=by
 have E {a:Qbar} (ha:a∈F.toIntermediateField):g a=b a:=
  (F.coe_res g ⟨a,ha⟩).symm.trans (by rw [he,F.coe_res])
 apply h.point_ext
 · rw [m.x0,n.x0,E hx.x0]
 · rw [m.y0,n.y0,E hx.y0]
 · intro i
   rw [m.g0,n.g0,E (hx.g0 _)]
lemma Moves.id (m:P.Moves g x y)
  (h:P.IsFull) (hx:P.Based x F) (hg:F.res g=1):y=x:=
 m.res (Moves.refl x) h hx (by rw [hg,map_one])
variable {x' y':P.Point} {v:AbsPlace}
open Real
lemma Moves.coord (m:P.Moves g x y) (v:AbsPlace) (i):
  P.coord (g•v) y i=g (P.coord v x i):=by
 have n:P.normalizer (g•v) y=g (P.normalizer v x):=by
  rw [normalizer,m.x0,AbsPlace.abs_smul_apply,normalizer]; split <;> simp
 rw [Pencil.coord,Pencil.coord,nVal_eq,nVal_eq,n,m,map_mul,map_inv₀,map_pow]
lemma Based.coord (hx:P.Based x F) (v:AbsPlace) (i):
  P.coord v x i∈F.toIntermediateField:=by
 rw [Pencil.coord,nVal_eq]
 refine mul_mem (F.toIntermediateField.inv_mem (pow_mem ?_ _)) ?_
 · rw [normalizer]; split; exact hx.x0; exact one_mem _
 rw [uVal_uMon]
 exact mul_mem (mul_mem (hx.g0 _) (pow_mem hx.x0 _)) (pow_mem hx.y0 _)
lemma neg_log_chord (x y) : -log (P.chord v x y)=P.contact v x y:=by
 by_cases h:x=y
 · subst y; simp
 rw [chord,ite_eq_right h,log_exp,neg_neg]
lemma Moves.contact (m:P.Moves g x x') (n:P.Moves g y y')
  (h:P.IsFull) (hv : ¬ v.IsArch):
  P.contact (g•v) x' y'=P.contact v x y:=by
 rw [← neg_log_chord, ← neg_log_chord]
 have he (i j):
   (g•v).abs (P.wedge (g•v) x' y' i j)=v.abs (P.wedge v x y i j):=by
  rw [wedge,m.coord,m.coord,n.coord,n.coord, ← map_mul, ← map_mul, ← map_sub,
   AbsPlace.abs_smul_apply]
  rfl
 obtain ⟨lo,i,j,a⟩:=h.chord_formula hv x y
 obtain ⟨hi,k,l,b⟩:=h.chord_formula (v:=g•v) (by simpa) x' y'
 have eq:P.chord (g•v) x' y'=P.chord v x y:=by
  apply le_antisymm
  · rw [← b,he]; exact lo ..
  · rw [← a, ← he]; exact hi ..
 rw [eq]
end CurveBSD.BSD.P2.Pencil
end
section
namespace CurveBSD.BSD.P2.Primary.Adapt
open NumberField CurveBSD.BSD.P2.Count Pole Real
open scoped Classical
variable {F:Shire}
lemma finite_comp {ι α β:Type*} {f:ι → α} (h:(Set.range f).Finite) (g:α → β):
  (Set.range (fun i ↦ g (f i))).Finite:=(h.image g).subset (by rintro _ ⟨i,rfl⟩; exact
   ⟨_,Set.mem_range_self _,rfl⟩)
private lemma denomin {F:Type} [Field F] [NumberField F] {ι:Type*} {f:ι → F} (h:(Set.range f).Finite):
  ∃ d:ℕ,0<d ∧ ∀ i,IsIntegral ℤ ((d:F)*f i):=by
 obtain ⟨d,hd,h⟩:=exists_integral_multiples ℤ ℚ h.toFinset
 refine ⟨d.natAbs,by omega,fun i ↦ ?_⟩
 specialize h (f i) (by simp)
 rcases abs_choice d with e|e
 · simpa [← Int.cast_natCast (R:=(F:Type)),Int.natCast_natAbs,e] using h
 · simpa [← Int.cast_natCast (R:=(F:Type)),Int.natCast_natAbs,e] using h.neg
private lemma approx {F:Level} (x:Place F → F) (h:(Set.range x).Finite):
  ∃ y:F, ∀ v:Place F, ‖algebraMap F v.Completion (y-x v)‖ ≤ BalanceProof.archErr v:=by
 obtain ⟨d,hd,hd'⟩:=denomin h
 obtain ⟨y,hy⟩:=BalanceProof.approx (d:F)⁻¹ (fun v ↦ ⟨_,hd' v⟩)
 refine ⟨y,fun v ↦ ?_⟩
 rw [show x v = ↑d*x v*(d:F)⁻¹ from ?_]
 · exact hy v
 · have:(d:F)≠0:=by exact_mod_cast hd.ne'
   field_simp
def Round (F:Shire) (C:ℝ):Prop:=
 ∀ (x:Place F → Qbar),(Set.range x).Finite → (∀ v,x v∈F.K) →
 ∃ d∈F.K, ∀ v:AbsPlace,v.abs (d-x (F.sub v)) ≤
  exp (C*H (.inl v))
lemma round (F:Shire) : ∃ C≥0,Round F C:=by
 let:=F.alg
 let:=IsGalois.tower_top_of_isGalois ℚ F F.L
 obtain ⟨a,ha⟩:=(Set.finite_range
  (fun v:IPlace F.L ↦ BalanceProof.archErr (.infinite v))).bddAbove
 let C:=(Fintype.card Gal(F.L/F):ℝ) * |a|
 refine ⟨C,by unfold C; positivity,fun x h mem ↦ ?_⟩
 let target (w:Place F.L):=algebraMap F F.L
  (F.get (x (w.below F))/(Module.finrank F F.L:F))
 have fin:(Set.range target).Finite:=finite_comp
  (h.subset (Set.range_comp_subset_range (fun w:Place F.L ↦ w.below F) x))
  (fun z ↦ algebraMap F F.L (F.get z/(Module.finrank F F.L:F)))
 obtain ⟨y,hy⟩:=approx target fin
 refine ⟨_,(Algebra.trace F F.L y).property,fun v ↦ ?_⟩
 let w:=v.res F.L
 have tr:(Algebra.trace F F.L y:Qbar)-x (F.sub v) =
   (∑ σ:Gal(F.L/F),(σ (y-target w):Qbar)):=by
  rw [← Shire.coe_get (mem _)]
  have et:Algebra.trace F F.L (target w)=F.get (x (F.sub v)):=by
   unfold target
   rw [Algebra.trace_algebraMap,nsmul_eq_mul,mul_div_cancel₀]
   · rfl
   exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [← et]
  change ((algebraMap F F.L (_-_):F.L):Qbar)=_
  rw [← map_sub (Algebra.trace F F.L),trace_eq_sum_automorphisms]
  simp
 have b (σ:Gal(F.L/F)):
   v.abs (σ (y-target w))≤BalanceProof.archErr (σ.symm•w):=by
  rw [v.abs_coe]
  change w.abs _≤_
  rw [← AlgEquiv.symm_symm σ, ← w.abs_smul]
  have e:target (σ.symm•w)=target w:=by unfold target; rw [Place.below_smul]
  rw [AlgEquiv.symm_symm]
  specialize hy (σ.symm•w); rw [e] at hy; exact hy
 rw [tr,H_inl]
 split
 · obtain ⟨i,e:w=_⟩:=AbsPlace.IsArch.res ‹_› F.L
   rw [mul_one]
   apply le_trans _ (show C≤exp C by linarith [add_one_le_exp C])
   unfold C
   rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
   refine (v.abs.sum_le ..).trans (Finset.sum_le_sum fun σ _ ↦ (b σ).trans ?_)
   rw [e]
   exact (ha (Set.mem_range_self (σ.symm•i))).trans (le_abs_self _)
 · rw [mul_zero,exp_zero]
   obtain ⟨i,e:w=_⟩:=AbsPlace.finite_of_not_isArch ‹_› F.L
   refine AbsPlace.abs_sum_le_of_not_isArch ‹_› zero_le_one fun σ _ ↦ (b σ).trans ?_
   rw [e]; exact le_refl _
private lemma approx_fin (x:Place F → F) (h:(Set.range x).Finite):
  ∃ b, ∀ v:FPlace F,v.abs (b-x (.finite v))≤1:=by
 obtain ⟨C,_,r⟩:=round F
 obtain ⟨b,hb,g⟩:=r _ (finite_comp h (↑)) (fun v ↦ (x v).property)
 refine ⟨⟨b,hb⟩,fun v ↦ ?_⟩
 obtain ⟨w,e⟩:=F.onto (.finite v)
 specialize g w
 rw [H_inl,ite_eq_right (Shire.nonarch e),mul_zero,exp_zero] at g
 change w.abs (((⟨b,hb⟩-_:F):Qbar))≤_ at g
 rw [F.abs,e] at g
 exact g
structure Swatch (F:Shire) where
 x:Place F → F
 fin:(Set.range x).Finite
 ne : ∀ v,x v≠0
namespace Swatch
variable (t:Swatch F) (S:Finset (FPlace F))
def val (v:FPlace F):ℝ:=v.abs (t.x (.finite v))
lemma pos (v:FPlace F):0<t.val v:=v.abs.pos (t.ne _)
def Fits (d:F):Prop := ∀ v:FPlace F,
 v.abs d≤t.val v∧(v∈S → v.abs d=t.val v)
def Covers (D:ℕ):Prop:=
 ∃ d:F,d≠0∧t.Fits S d ∧ ∀ v:FPlace F,v.abs D*t.val v≤v.abs d
private lemma nat_le (v:FPlace F) (k:ℕ):v.abs (k:F)≤1:=by simpa using v.abs_le_one k
private lemma abs_dvd (v:FPlace F) {k l:ℕ} (h:k∣l):v.abs l≤v.abs k:=by
 obtain ⟨n,rfl⟩:=h
 rw [Nat.cast_mul,map_mul]
 exact mul_le_of_le_one_right (v.abs.nonneg _) (nat_le v _)
private lemma small : ∃ c:F,c≠0 ∧ ∀ v:FPlace F,
  v.abs c≤t.val v∧(v∈S → v.abs c<t.val v):=by
 obtain ⟨k,kpos,hk⟩:=denomin (finite_comp t.fin (·⁻¹))
 let m := ∏ v∈S,v.p.val
 have mpos : 0 < m := Finset.prod_pos fun v _ ↦ v.p.property.pos
 refine ⟨(m:F)*k,by exact_mod_cast (mul_pos mpos kpos).ne',fun v ↦ ?_⟩
 rw [map_mul]
 have h:v.abs k≤t.val v:=by
  rw [← div_le_one (t.pos _),val, ← map_div₀,div_eq_mul_inv]
  exact v.abs_le_one ⟨_,hk _⟩
 constructor
 · exact (mul_le_of_le_one_left (v.abs.nonneg _) (nat_le _ _)).trans h
 intro hv
 have:v.abs m<1:=by
  apply (abs_dvd _ (Finset.dvd_prod_of_mem _ hv)).trans_lt
  rw [FPlace.abs_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.property.one_lt)
 exact (mul_le_mul_of_nonneg_left h (v.abs.nonneg _)).trans_lt
  (mul_lt_of_lt_one_left (t.pos _) this)
private lemma fit : ∃ d:F,d≠0∧t.Fits S d:=by
 let w:FPlace F:=Classical.ofNonempty
 obtain ⟨c,hc,h⟩:=small t (insert w S)
 obtain ⟨b,hb⟩:=approx_fin _ (finite_comp t.fin (· / c))
 have hf:t.Fits (insert w S) (b*c):=by
  intro v
  let z:=t.x (.finite v)
  have he:v.abs (b*c-z)≤v.abs c:=by
   rw [← div_le_one (v.abs.pos hc), ← map_div₀,sub_div,mul_div_cancel_right₀ _ hc]
   exact hb _
  rw [← sub_add_cancel (b*c) z]
  refine ⟨(v.isNonarchimedean_abs ..).trans (max_le (he.trans (h v).1) le_rfl),fun hv ↦ ?_⟩
  have hl:v.abs (b*c-z)<v.abs z:=he.trans_lt ((h v).2 hv)
  exact (v.isNonarchimedean_abs.add_eq_max_of_ne v.abs.map_neg hl.ne).trans (max_eq_right hl.le)
 refine ⟨_,w.abs.pos_iff.mp ?_,fun v ↦ ⟨(hf v).1,fun hv ↦ (hf v).2 (by simp [hv])⟩⟩
 rw [(hf w).2 (by simp)]
 exact t.pos w
private lemma cover : ∃ D:ℕ,0<D∧t.Covers S D:=by
 obtain ⟨d,hd,h⟩:=fit t S
 obtain ⟨D,hD,g⟩:=denomin (finite_comp t.fin (· / d))
 refine ⟨_,hD,d,hd,h,fun v ↦ ?_⟩
 rw [← div_le_one (v.abs.pos hd),val, ← map_mul, ← map_div₀,mul_div_assoc]
 exact v.abs_le_one ⟨_,g _⟩
variable {S t} {u:Swatch F} {D:ℕ}
private lemma Covers.scale (h:t.Covers S D) {a:F} (ha:a≠0)
  (e : ∀ v:FPlace F,u.val v=v.abs a*t.val v):u.Covers S D:=by
 obtain ⟨d,hd,h,g⟩:=h
 refine ⟨a*d,mul_ne_zero ha hd,fun v ↦ ?_,fun v ↦ ?_⟩
 · rw [e,map_mul]
   exact ⟨mul_le_mul_of_nonneg_left (h v).1 (v.abs.nonneg _),fun hv ↦ by rw [(h v).2 hv]⟩
 · rw [e,map_mul,mul_left_comm]
   exact mul_le_mul_of_nonneg_left (g v) (v.abs.nonneg _)
private def Small (t:Swatch F):Prop := ∀ v:FPlace F,t.val v≤1
private def lattice (t:Swatch F):Ideal (𝓞 F) :=
 { carrier:={a | ∀ v:FPlace F,v.abs a≤t.val v}
 , zero_mem' v:=by simpa using (t.pos v).le
 , add_mem' ha hb v:=(v.isNonarchimedean_abs ..).trans (max_le (ha v) (hb v))
 , smul_mem' a b hb v:=by
    change v.abs ((a:F)*b)≤_
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abs.nonneg _) (v.abs_le_one a)).trans (hb v) }
private lemma Small.hit (h:Small t) (v:FPlace F):
  ∃ a∈lattice t,v.abs a=t.val v:=by
 obtain ⟨d,_,hd⟩:=fit t {v}
 have:IsIntegral ℤ d:=by
  apply (isIntegral_algebraMap_iff (A:=F) (B:=Qbar)).mp
  apply BalanceProof.integral_of_abs
  intro w hw
  obtain ⟨w',e⟩:=F.finite hw
  change w.abs (d:Qbar)≤_
  rw [F.abs,e]
  exact (hd w').1.trans (h w')
 exact ⟨⟨d,this⟩,fun w ↦ (hd w).1,(hd v).2 (by simp)⟩
private lemma Small.le (h:Small t) {a b:𝓞 F}
  (e:Ideal.span {a}*lattice t=Ideal.span {b}*lattice u) (v:FPlace F):
  v.abs a*t.val v≤v.abs b*u.val v:=by
 obtain ⟨x,hx,he⟩:=h.hit v
 have g:a*x∈Ideal.span {a}*lattice t:=Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩
 rw [e] at g
 obtain ⟨y,hy,eq⟩:=Ideal.mem_span_singleton_mul.mp g
 have:(a:F)*x=(b:F)*y:=congrArg (fun z:𝓞 F ↦ (z:F)) eq.symm
 rw [← he, ← map_mul,this,map_mul]
 exact mul_le_mul_of_nonneg_left (hy v) (v.abs.nonneg _)
private def Small.mk (h:Small t):ClassGroup (𝓞 F):=
 ClassGroup.mk0 ⟨lattice t,mem_nonZeroDivisors_iff_ne_zero.mpr fun e ↦ by
  let v:FPlace F:=Classical.ofNonempty
  obtain ⟨x,hx,he⟩:=h.hit v
  rw [e] at hx
  change x=0 at hx
  simp [hx] at he
  exact (t.pos v).ne he⟩
private lemma Covers.transport (h:t.Covers S D) (ht:Small t) (hu:Small u)
  (e:ht.mk=hu.mk):u.Covers S D:=by
 obtain ⟨a,b,ha,hb,e⟩:=ClassGroup.mk0_eq_mk0_iff.mp e
 rw [← RingOfIntegers.coe_ne_zero_iff] at ha hb
 refine h.scale (div_ne_zero ha hb) fun v ↦ ?_
 rw [map_div₀,div_mul_eq_mul_div,eq_div_iff (v.abs.pos hb).ne',mul_comm]
 exact le_antisymm (hu.le e.symm v) (ht.le e v)
variable (S)
lemma covers : ∃ D:ℕ,0<D ∧ ∀ t:Swatch F,t.Covers S D:=by
 have per (c:ClassGroup (𝓞 F)) : ∃ D:ℕ,0<D ∧
   ∀ t:Swatch F, ∀ h:Small t,h.mk=c → t.Covers S D:=by
  by_cases ex : ∃ t:Swatch F, ∃ h:Small t,h.mk=c
  · obtain ⟨t,h,rfl⟩:=ex
    obtain ⟨D,pos,g⟩:=cover t S
    exact ⟨D,pos,fun u hu e ↦ g.transport h hu e.symm⟩
  · exact ⟨1,one_pos,fun t h e ↦ False.elim (ex ⟨t,h,e⟩)⟩
 choose D pos h using per
 refine ⟨∏ c,D c,Finset.prod_pos fun _ _ ↦ pos _,fun t ↦ ?_⟩
 obtain ⟨n,p,g⟩:=denomin t.fin
 have hn:(n:F)≠0:=by exact_mod_cast p.ne'
 let u:Swatch F:=⟨_,finite_comp t.fin ((n:F)*·),fun _ ↦ mul_ne_zero hn (t.ne _)⟩
 have sm:Small u:=fun v ↦ v.abs_le_one ⟨_,g _⟩
 have cov:t.Covers S (D sm.mk):=(h _ u sm rfl).scale (inv_ne_zero hn) fun v ↦ by
  rw [val,val, ← map_mul]
  congr 1
  exact (inv_mul_cancel_left₀ hn _).symm
 obtain ⟨d,hd,fit,low⟩:=cov
 refine ⟨d,hd,fit,fun v ↦ le_trans ?_ (low v)⟩
 exact mul_le_mul_of_nonneg_right (abs_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)))
  (t.pos v).le
end CurveBSD.BSD.P2.Primary.Adapt.Swatch
end
section
open Filter
namespace CurveBSD
open MeasureTheory Set
open scoped ENNReal
namespace BSD.P2
variable {F K:Level} {P Q P' Q':Rx} {A B:Pole} {r:ℝ}
namespace Guard
open Level
section Finite
variable (w:FPlace F) (v:Place F)
lemma tsum_points (O:Set F.Time) (f:Point F → ℝ≥0∞):
  ∑' z:points O,f z=f none + ∑' z:O,f (some z):=by
 have hd:Disjoint {none} (some '' O):=by simp
 rw [points,insert_eq,
  Summable.tsum_union_disjoint hd ENNReal.summable ENNReal.summable,
  tsum_singleton,tsum_image f (Option.some_injective _).injOn]
end Finite
section Raise
variable (h:F≤K)
end Raise
end Guard
namespace GuardImpl
open Guard Level Filter
end GuardImpl
end BSD.P2
end CurveBSD
end
end
