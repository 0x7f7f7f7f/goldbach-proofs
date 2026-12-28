import Conjectures.Goldbach.Bsd386Dispersion.Volume047
import Conjectures.Goldbach.Bsd386Dispersion.Volume050
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Topology Mat
open scoped Classical ENNReal
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
open Plane
variable {e:Axis} {g l:Lot J} {d:ℝ}
variable {p q p' q':Plane m A} {u v:Plane m B}
def First (f:ℝ → ℝ) (n v:ℝ):Prop:=
 Tendsto (fun d => d*(f d-n)) atTop (𝓝 v)
namespace First
variable {f g:ℝ → ℝ} {n n' v w:ℝ}
lemma const (c:ℝ):First (fun _ => c) c 0:=by simp [First]
lemma unique (h:First f n v) (k:First f n w):v=w:=
 tendsto_nhds_unique h k
lemma tendsto (h:First f n v):
  Tendsto (fun d => d*(f d-n)) atTop (𝓝 v):=h
lemma congr (h:First f n v) (e : ∀ d,0<d → f d=g d):
  First g n v:=
 h.tendsto.congr' ((eventually_gt_atTop _).mono fun _ hd => by rw [e _ hd])
lemma lim (h:First f n v):Tendsto f atTop (𝓝 n):=by
 have hf:=(h.tendsto.div_atTop tendsto_id).add_const n
 rw [zero_add] at hf
 refine hf.congr' ((eventually_gt_atTop (0:ℝ)).mono fun d hd => ?_)
 rw [id_eq,mul_div_cancel_left₀ _ hd.ne',sub_add_cancel]
lemma add (h:First f n v) (k:First g n' w):
  First (fun d => f d+g d) (n+n') (v+w):=
 (h.tendsto.add k.tendsto).congr (fun _ => by ring)
lemma sub (h:First f n v) (k:First g n' w):
  First (fun d => f d-g d) (n-n') (v-w):=
 (h.tendsto.sub k.tendsto).congr (fun _ => by ring)
lemma mul (h:First f n v) (k:First g n' w):
  First (fun d => f d*g d) (n*n') (v*n'+n*w):=
 ((h.tendsto.mul k.lim).add (k.tendsto.const_mul n)).congr (fun _ => by ring)
lemma le (h:First f n v) (k:First g n w) (hfg : ∀ d,0<d → f d≤g d):
  v≤w:=
 le_of_tendsto_of_tendsto h.tendsto k.tendsto ((eventually_gt_atTop 0).mono
  fun d hd => mul_le_mul_of_nonneg_left (by gcongr; exact hfg _ hd) hd.le)
lemma exp (v:ℝ):First (fun d => Real.exp (v/d)) 1 v:=by
 have h:Tendsto (fun d => v*Real.exp (v/d)) atTop (𝓝 v):=by
  simpa using ((tendsto_const_nhds (x:=v)).div_atTop tendsto_id).rexp.const_mul v
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
 · filter_upwards [eventually_gt_atTop 0] with d hd
   have h:=Real.add_one_le_exp (v/d)
   field_simp at h; linarith
 · filter_upwards [eventually_gt_atTop 0] with d hd
   have h:=Real.add_one_le_exp (-(v/d))
   rw [Real.exp_neg] at h
   field_simp at h; linarith
lemma mul_exp (h:First f n w) (v:ℝ):
  First (fun d => Real.exp (v/d)*f d) n (w+v*n):=by
 rw [add_comm]; simpa using (exp v).mul h
end First
def slope (e:Axis) (g:Lot J) (p q:Plane m A) (d:ℝ):=
 d*(Q e g d p q-g.size m A)
def At (e:Axis) (g:Lot J) (p q:Plane m A) (z:ℝ):=
 First (fun d => Q e g d p q) (g.size m A) z
namespace At
variable {x y:ℝ}
lemma slope_lim (h:At e g p q x):
  Tendsto (slope e g p q) atTop (𝓝 x):=h
lemma first (h:At e g p q x):
  First (fun d => Q e g d p q) (g.size m A) x:=h
lemma unique (h:At e g p q x) (k:At e g p q y):x=y:=
 h.first.unique k.first
lemma bound (h:At e g p q x) (hp:Good e g p) (hq:Good (rev e) g q)
  (hd:0<d):
  x ≤ slope e g p q d :=
 le_of_tendsto h.slope_lim ((eventually_ge_atTop d).mono fun _ ht => Q_move hd ht hp hq)
lemma shift (h:At e g p q x) (c):
  At e g (shift c p) q (x+c*g.size m A):=
 (h.first.mul_exp c).congr fun _ hd => (Q_shift hd ..).symm
end At
structure Full (e:Axis) (g:Lot J) (p:Plane m A):Prop where
 good:Good e g p
 limit : ∃ x,At e g p (base m A) x
def V (e:Axis) (g:Lot J) (p:Plane m A):=
 limUnder atTop (slope e g p (base m A))
lemma At.value {x} (h:At e g p (base m A) x):V e g p=x:=
 h.slope_lim.limUnder_eq
lemma Full.fits (hp:Full e g p):g.Fits A:=hp.good.fits
lemma Full.origin_limit (hp:Full e g p):At e g p (base m A) (V e g p):=by
 obtain ⟨x,h⟩:=hp.limit
 rwa [h.value]
private lemma first_of_anti {f:ℝ → ℝ} {n:ℝ} (c:ℝ)
  (hanti:AntitoneOn (fun d => d*(f d-n)) (Set.Ioi 0))
  (h : ∀ d≥1,c≤d*(f d-n)) : ∃ x,First f n x:=by
 let g d:=d*(f d-n)
 have hb:BddBelow (g '' Set.Ici 1):=⟨c,by rintro _ ⟨_,hd,rfl⟩; exact h _ hd⟩
 refine ⟨sInf (g '' Set.Ici 1),tendsto_order.mpr ⟨fun b hb' =>
  (eventually_ge_atTop 1).mono fun _ hd => hb'.trans_le (csInf_le hb ⟨_,hd,rfl⟩), ?_⟩⟩
 intro b hb'
 obtain ⟨_,⟨d,hd,rfl⟩,hdb⟩:=exists_lt_of_csInf_lt (Set.nonempty_Ici.image g) hb'
 have hd0:0<d:=zero_lt_one.trans_le hd
 filter_upwards [eventually_ge_atTop d] with t ht
 exact (hanti hd0 (hd0.trans_le ht) ht).trans_lt hdb
lemma Full.mk_bound (hp:Good e g p) (c:ℝ)
  (h : ∀ d ≥ 1, c ≤ slope e g p (base m A) d) : Full e g p :=
 ⟨hp,first_of_anti c
  (fun _ hd _ _ h => Q_move hd h hp (.origin hp.fits)) h⟩
lemma slope_mid (hp:Good e g p) (hq:Good (rev e) g q) (hd:0<d):
  slope e g p q d ≤
   slope e g p (base m A) (d/2)+slope (rev e) g q (base m A) (d/2):=by
 have h:=Q_mid hd hp hq
 unfold slope; nlinarith
lemma Opp.at_opp (h:Opp e g p q):At e g p q 0:=
 (First.const (g.size m A)).congr fun _ hd => (h.equal hd).symm
lemma Opp.full (h:Opp e g p q):Full e g p:=by
 refine .mk_bound h.left (-(slope (rev e) g q (base m A) 1)) ?_
 intro d hd
 have hd':=mul_pos (by norm_num:(0:ℝ)<2) (zero_lt_one.trans_le hd)
 have ht:=(h.at_opp.bound h.left h.right hd').trans (slope_mid h.left h.right hd')
 rw [mul_div_cancel_left₀ d (by norm_num:(2:ℝ)≠0)] at ht
 have hm : slope (rev e) g q (base m A) d ≤ slope (rev e) g q (base m A) 1 :=
  Q_move one_pos hd h.right (.origin h.fits)
 linarith
lemma Aligned.full (h:Aligned e g p):Full e g p:=
 h.elim fun _ h => h.full
section separation
variable (hp:Full e g p) (hq:Full (rev e) g q)
include hp hq
private lemma lower_aux (hd:0<d) (c:ℝ):
  V e g p + V (rev e) g q ≤ slope e g
   (p⊔shift c (base m A)) (q⊔shift c (base m A)) d:=by
 let n:ℝ:=g.size m A
 let a:=shift c (base m A)
 have hl:First (fun t => Q e g t p a) n (V e g p+c*n):=
  (hp.origin_limit.first.mul_exp c).congr (fun _ ht => (Q_shift' ht ..).symm)
 have hr:First (fun t => Q e g t a q) n (V (rev e) g q+c*n):=by
  refine (hq.origin_limit.first.mul_exp c).congr ?_
  intro t ht; rw [Q_rev ht,Q_shift ht]
 have hoo:First (fun t => Q e g t a a) n (0+c*n+c*n):=by
  refine (((Opp.origin (m:=m) (e:=e) hp.fits).at_opp.shift c).first.mul_exp c).congr ?_
  exact fun _ ht => (Q_shift' ht ..).symm
 have hs:=(hl.add hr).sub hoo
 rw [add_sub_cancel_right,show V e g p+c*n+(V (rev e) g q+c*n) -
  (0+c*n+c*n)=V e g p+V (rev e) g q by ring] at hs
 refine le_of_tendsto hs.tendsto ?_
 filter_upwards [eventually_ge_atTop d] with t ht
 have hal:=(Good.origin (m:=m) (e:=e) hp.fits).shift c
 have har:=(Good.origin (m:=m) (e:=rev e) hp.fits).shift c
 refine le_trans ?_ (Q_move hd ht (hp.good.sup hal) (hq.good.sup har))
 apply mul_le_mul_of_nonneg_left _ (hd.le.trans ht)
 apply sub_le_sub_right
 rw [sub_le_iff_le_add,add_comm (Q e g t p a)]
 exact Q_cross (hd.trans_le ht) hp.good hal hq.good har
private lemma lower (hd:0<d):
  V e g p + V (rev e) g q ≤ slope e g p q d := by
 let x:=Q e g d p q
 let y:=Q e g d p (base m A)
 let z:=Q e g d (base m A) q
 let n:ℝ:=g.size m A
 have h0:Tendsto (fun c => Real.exp (c/d)) atBot (𝓝 0):=
  Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const hd)
 have h:=(((h0.mul_const y).const_add x).add
  (h0.mul ((h0.mul_const n).const_add z))).sub_const n |>.const_mul d
 rw [zero_mul,zero_mul,add_zero,add_zero] at h
 refine ge_of_tendsto h (.of_forall fun c => (lower_aux hp hq hd c).trans ?_)
 have hal:=(Good.origin (m:=m) (e:=e) hp.fits).shift c
 have har:=(Good.origin (m:=m) (e:=rev e) hp.fits).shift c
 apply mul_le_mul_of_nonneg_left _ hd.le
 apply sub_le_sub_right
 refine (Q_sup hd hp.good hal (hq.good.sup har)).trans (add_le_add ?_ ?_)
 · exact (Q_sup' hd hp.good hq.good har).trans_eq (by rw [Q_shift' hd])
 · rw [Q_shift hd]
   gcongr
   exact (Q_sup' hd (.origin hp.fits) hq.good har).trans_eq (by rw [Q_shift' hd,Q_mass hd hp.fits])
lemma separation:At e g p q (V e g p+V (rev e) g q):=by
 have h:=(hp.origin_limit.slope_lim.add hq.origin_limit.slope_lim).comp
  (tendsto_id.atTop_div_const (by norm_num:(0:ℝ)<2))
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  ((eventually_gt_atTop 0).mono fun _ hd => lower hp hq hd)
  ((eventually_gt_atTop 0).mono fun _ hd => slope_mid hp.good hq.good hd)
end separation
lemma Opp.opposite (h:Opp e g p q):V e g p+V (rev e) g q=0:=
 (separation h.full h.flip.full).unique h.at_opp
lemma V_base (h:g.Fits A):V e g (base m A)=0:=
 (Opp.origin h).at_opp.value
namespace Full
lemma origin (h:g.Fits A):Full e g (base m A):=(Opp.origin h).full
lemma bound (hp:Full e g p) (hd:0<d):
  V e g p ≤ slope e g p (base m A) d :=
 hp.origin_limit.bound hp.good (.origin hp.fits) hd
lemma le (hp:Full e g p) (hq:Full e g q) (h:p≤q):
  V e g p≤V e g q:=
 hp.origin_limit.first.le hq.origin_limit.first (fun _ hd =>
  Q_mono hd hq.good (.origin hq.fits) h le_rfl)
lemma mono (hp:Full e g p) (hq:Good e g q) (h:p≤q):Full e g q:=by
 refine mk_bound hq (V e g p) ?_
 intro d hd
 have hd0:=zero_lt_one.trans_le hd
 exact (hp.bound hd0).trans (mul_le_mul_of_nonneg_left
  (sub_le_sub_right (Q_mono hd0 hq (.origin hq.fits) h le_rfl) _) hd0.le)
lemma sup (hp:Full e g p) (hq:Good e g q):Full e g (p⊔q):=
 hp.mono (hp.good.sup hq) le_sup_left
lemma V_shift (hp:Full e g p) (c):
  V e g (shift c p)=V e g p+c*g.size m A:=
 (hp.origin_limit.shift c).value
lemma at_basis (hp:Full e g p)
  {a:Mat B A K} {b} (ha:m.Basis a b):
  At e g (act a p) (base m B)
   (V e g p+V (rev e) g (act a.tr (base m B))):=by
 have h:=separation hp ((Opp.origin (ha.fits hp.fits)).basis ha.tr).full
 unfold At; rw [ha.size]
 exact h.first.congr fun _ hd => (Q_act hd ..).symm
lemma basis (hp:Full e g p) {a:Mat B A K} {b} (ha:m.Basis a b):
  Full e g (act a p):=
 ⟨hp.good.basis ha,_,hp.at_basis ha⟩
lemma V_frame (hp:Full e g p) {a:Mat B A K} {b} (ha:m.Frame a b):
  V e g (act a p)=V e g p:=by
 rw [(hp.at_basis ha.basis).value,ha.tr.act_base,V_base hp.fits,add_zero]
lemma V_invol (hp:Full e g p) {a:Mat A A K} (ha:m.Basis a a):
  V e g (act a p)=V e g p:=by
 have h:=((hp.basis ha).at_basis ha).value
 rw [ha.act_ab] at h; linarith [(hp.at_basis ha).value]
lemma at_ten (hp:Full e g p) (hu:Full e l u):
  At e (g*l) (p.ten u) (base m (A*B))
   (V e g p*l.size m B+g.size m A*V e l u):=by
 unfold At; rw [Lot.size_mul hp.fits hu.fits,← ten_base]
 exact (hp.origin_limit.first.mul hu.origin_limit.first).congr fun _ hd =>
  (Q_ten hd hp.good (.origin hp.fits) hu.good (.origin hu.fits)).symm
lemma V_ten (hp:Full e g p) (hu:Full e l u):
  V e (g*l) (p.ten u)=V e g p*l.size m B+g.size m A*V e l u:=
 (hp.at_ten hu).value
lemma at_sum (hp:Full e g p) (hu:Full e g u):
  At e g (p.sum u) (base m (A+B)) (V e g p+V e g u):=by
 unfold At; rw [Lot.size_add hp.fits hu.fits,← sum_base]
 exact (hp.origin_limit.first.add hu.origin_limit.first).congr fun _ hd =>
  (Q_sum hd hp.good (.origin hp.fits) hu.good (.origin hu.fits)).symm
lemma V_sum (hp:Full e g p) (hu:Full e g u):
  V e g (p.sum u)=V e g p+V e g u:=
 (hp.at_sum hu).value
lemma sum (hp:Full e g p) (hu:Full e g u):Full e g (p.sum u):=
 ⟨hp.good.sum hu.good,_,hp.at_sum hu⟩
lemma summands (hp:Good e g p) (hu:Good e g u) (h:Full e g (p.sum u)):
  Full e g p∧Full e g u:=by
 let a:=slope e g p (base m A)
 let b:=slope e g u (base m B)
 let x:=V e g (p.sum u)
 have he d (hd:0<d):x≤a d+b d:=by
  refine (h.bound hd).trans_eq ?_
  unfold a b slope
  rw [← sum_base,Q_sum hd hp (.origin hp.fits) hu (.origin hu.fits),
   Lot.size_add hp.fits hu.fits]
  ring
 refine ⟨mk_bound hp (x-b 1) ?_,mk_bound hu (x-a 1) ?_⟩
 · intro d hd
   have hm:b d≤b 1:=Q_move one_pos hd hu (.origin hu.fits)
   show _≤a d
   linarith [he d (zero_lt_one.trans_le hd)]
 · intro d hd
   have hm:a d≤a 1:=Q_move one_pos hd hp (.origin hp.fits)
   show _≤b d
   linarith [he d (zero_lt_one.trans_le hd)]
variable {z:Plane m (A+B)}
lemma projections (h:Full e g z):
  Full e g (act (fst A B K) z)∧Full e g (act (snd A B K) z):=by
 have hx:=h.good.act h.fits.left (m.limited_fst A B)
 have hy:=h.good.act h.fits.right (m.limited_snd A B)
 exact summands hx hy (h.mono (hx.sum hy) ((le_sum ..).mpr ⟨le_rfl,le_rfl⟩))
lemma fst (h:Full e g z):Full e g (act (fst A B K) z):=
 h.projections.1
lemma snd (h:Full e g z):Full e g (act (snd A B K) z):=
 h.projections.2
end Full
lemma origin_le_act {a:Mat B A K} {b:Mat A B K} (hb:m.OK b) (h:(Mat.mm a b)=1):
  base m B≤act a (base m A):=by
 simpa [h] using act_mono a ((act_base_le b).mpr hb)
lemma V_triangle {z:Plane m C}
  (hz:Full e g z) (hp:Full e g p)
  {i:Mat C A K} {r:Mat B C K}
  (hi:base m A≤act i.tr (base m C)) (hr:m.OK r) (zero:(Mat.mm r i)=0)
  (h:act i p≤z)
  (hy:Full e g (act r z))
  (mass:g.size m C=g.size m A+g.size m B):
  V e g p+V e g (act r z)≤V e g z:=by
 have hx:=hp.origin_limit.first.add hy.origin_limit.first
 rw [←mass] at hx
 refine hx.le hz.origin_limit.first ?_
 intro d hd
 have hb:Good (rev e) g (base m C) := .origin hz.fits
 have ht:=Q_triangle hd hz.good hb h ((act_base_le _).mpr hr.tr) (by rw [← tr_mm,zero,tr_zero])
 rw [tr_tr] at ht
 have hfin:rate e g.val d p (act i.tr (base m C)) ≠ ∞ := by
  rw [← rate_act hd]
  exact (hz.good.of_le h).finite hb hd
 exact le_trans (add_le_add (ENNReal.toReal_mono hfin (rate_mono hd le_rfl hi)) le_rfl) ht
end CurveBSD.BSD.H.Row
end
namespace CurveBSD.BSD.H.Row
section
open Flat Mat
open scoped Classical
variable {J K:Type} [Field K] {A B C A' B' C' D:Shape J} {m:Hub J K}
structure Case (m:Hub J K) where
 n:J → ℕ
 s:J → ℕ
 seed:Plane m (grid n)
 free : ∃ F:Col m (grid n),Plane.span F 1=seed
 blur:Mat (grid s) (grid n) K
def Band (m:Hub J K) (A:Shape J):=
 (c:Case m) → AddSubgroup (Mat A (grid c.n) K)
instance:CompleteLattice (Band m A):=by unfold Band; infer_instance
namespace Band
variable (x y:Band m A) (c:Case m) (u:Mat A (grid c.n) K)
lemma ext (h : ∀ c u,u∈x c ↔ u∈y c):x=y:=
 funext fun c => SetLike.ext (h c)
@[simp] theorem mem_inf:u∈(x⊓y) c ↔ u∈x c∧u∈y c:=Iff.rfl
lemma mem_sup:u∈(x⊔y) c ↔ ∃ v∈x c, ∃ w∈y c,v+w=u:=
 AddSubgroup.mem_sup
def leftMul (a:Mat B A K):Mat A D K →+ Mat B D K:=
 ⟨⟨((Mat.mm a ·)),mm_zero a D⟩,mm_add a⟩
def push (a:Mat B A K) (x:Band m A):Band m B:=
 fun c => (x c).map (leftMul a)
def pull (a:Mat B A K) (z:Band m B):Band m A:=
 fun c => (z c).comap (leftMul a)
variable (a b:Mat B A K) (z w:Band m B)
lemma mem_push (v):v∈push a x c ↔ ∃ t∈x c,(Mat.mm a t)=v:=Iff.rfl
@[simp] theorem mem_pull:u∈pull a z c ↔ (Mat.mm a u)∈z c:=Iff.rfl
variable {x y c u} in
lemma push_mem (hu:u∈x c):(Mat.mm a u)∈push a x c:=⟨u,hu,rfl⟩
lemma push_le:push a x≤z ↔ x≤pull a z:=by
 constructor
 · exact fun h c u hu => h c (push_mem a hu)
 · rintro h c u ⟨t,ht,rfl⟩
   exact h c ht
lemma adj:GaloisConnection (push (m:=m) a) (pull a):=
 fun _ _ => push_le ..
lemma push_mono:Monotone (push (m:=m) a):=(adj a).monotone_l
lemma pull_mono:Monotone (pull (m:=m) a):=(adj a).monotone_u
@[simp] theorem push_sup:push a (x⊔y)=push a x⊔push a y:=(adj a).l_sup
@[simp] theorem pull_inf:pull a (z⊓w)=pull a z⊓pull a w:=(adj a).u_inf
@[simp] theorem pull_one:pull 1 x=x:=by apply Band.ext; intro k v; simp
@[simp] theorem pull_pull (b:Mat C B K) (z:Band m C):
  pull a (pull b z)=pull ((Mat.mm b a)) z:=by apply Band.ext; intro k v; simp
@[simp] theorem push_one:push 1 x=x:=
 eq_of_forall_ge_iff fun _ => by rw [push_le,pull_one]
@[simp] theorem push_push (b:Mat C B K):
  push b (push a x)=push ((Mat.mm b a)) x:=
 eq_of_forall_ge_iff fun _ => by rw [push_le,push_le,pull_pull,push_le]
@[simp] theorem push_bot:push (m:=m) a ⊥=⊥:=(adj a).l_bot
@[simp] theorem pull_neg:pull (-a) z=pull a z:=by apply Band.ext; intro k v; simp
@[simp] theorem push_neg:push (-a) x=push a x:=
 eq_of_forall_ge_iff fun _ => by rw [push_le,pull_neg,push_le]
@[simp] theorem push_zero:push (0:Mat B A K) x=⊥:=by
 rw [eq_bot_iff,push_le]
 intro c u hu
 rw [mem_pull,zero_mm]
 exact AddSubgroup.zero_mem _
lemma push_add:push (a+b) x≤push a x⊔push b x:=by
 rw [push_le]
 intro c u hu
 rw [mem_pull,mem_sup,add_mm]
 exact ⟨_,push_mem a hu,_,push_mem b hu,rfl⟩
def blockSum (x:Band m A) (z:Band m B):Band m (A+B):=
 push (inl A B K) x⊔push (inr A B K) z
@[simp] theorem mem_blockSum (v):v∈blockSum x z c ↔
  (Mat.mm (fst A B K) v)∈x c∧(Mat.mm (snd A B K) v)∈z c:=by
 rw [blockSum,mem_sup]
 simp only [mem_push]
 constructor
 · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩
   simp [hu,hw]
 · exact fun h => ⟨_,⟨_,h.1,rfl⟩,_,⟨_,h.2,rfl⟩,by
    rw [← mm_assoc,← mm_assoc,← add_mm,sum_proj,one_mm]⟩
lemma blockSum_eq:blockSum x z =
  pull (fst A B K) x⊓pull (snd A B K) z:=by apply Band.ext; intro k v; simp
@[simp] theorem fst_blockSum:push (fst A B K) (blockSum x z)=x:=by
 simp [blockSum]
@[simp] theorem snd_blockSum:push (snd A B K) (blockSum x z)=z:=by
 simp [blockSum]
@[simp] theorem inl_blockSum:pull (inl A B K) (blockSum x z)=x:=by apply Band.ext; intro k v; simp
@[simp] theorem inr_blockSum:pull (inr A B K) (blockSum x z)=z:=by apply Band.ext; intro k v; simp
lemma le_blockSum (w:Band m (A+B)):
  w≤blockSum x z ↔ push (fst A B K) w≤x∧push (snd A B K) w≤z:=by
 rw [blockSum_eq,le_inf_iff,push_le,push_le]
@[simp] theorem push_bidi (a:Mat C A K) (b:Mat D B K):
  push (bidi a b) (blockSum x z)=blockSum (push a x) (push b z):=by
 simp [blockSum]
@[simp] theorem pull_bidi (a:Mat A C K) (b:Mat B D K):
  pull (bidi a b) (blockSum x z)=blockSum (pull a x) (pull b z):=by
 simp [blockSum_eq]
@[simp] theorem push_cols (a:Mat C A K) (b:Mat C B K):
  push (cols a b) (blockSum x z)=push a x⊔push b z:=by simp [blockSum]
@[simp] theorem pull_rows (a:Mat A C K) (b:Mat B C K):
  pull (rows a b) (blockSum x z)=pull a x⊓pull b z:=by simp [blockSum_eq]
lemma push_pull_le:push a (pull a z)≤z:=(adj a).l_u_le _
lemma le_pull_push:x≤pull a (push a x):=(adj a).le_u_l _
lemma push_pull {b:Mat A B K} (h:(Mat.mm a b)=1):
  push a (pull a z)=z:=by
 apply le_antisymm (push_pull_le _ _)
 intro c u hu
 have e:(Mat.mm a (Mat.mm b u))=u:=by rw [← mm_assoc,h,one_mm]
 exact (mem_push ..).mpr ⟨_,(mem_pull ..).mpr (by rwa [e]),e⟩
lemma cross_inl (x:Band m (A+C)):
  push a (pull (inl A C K) x)=pull (inl B C K) (push (bidi a 1) x):=by
 apply Band.ext; intro c u
 rw [mem_push,mem_pull,mem_push]
 constructor
 · rintro ⟨t,ht,rfl⟩
   exact ⟨_,(mem_pull ..).mp ht,by simp⟩
 · rintro ⟨t,ht,e⟩
   have hs:=congrArg ((Mat.mm (snd B C K) ·)) e
   have hf:=congrArg ((Mat.mm (fst B C K) ·)) e
   simp at hs hf
   refine ⟨_,?_,hf⟩
   rw [mem_pull,show (Mat.mm (inl A C K) ((Mat.mm (fst A C K) t)))=t by apply ext_rows <;> simp [hs]]
   exact ht
end Band
open Band
namespace Inverts
variable {a:Mat B A K} {b} (h:Inverts a b)
include h
lemma push_ab (z:Band m B):push a (push b z)=z:=by rw [push_push,h.ab,push_one]
lemma push_ba (x:Band m A):push b (push a x)=x:=h.symm.push_ab _
lemma pull_eq (z:Band m B):pull a z=push b z:=
 calc
  _=push b (push a (pull a z)):=(h.push_ba _).symm
  _=_:=by rw [push_pull _ _ h.ab]
end Inverts
namespace Plane
def sheet (p:Plane m A):Band m A:=fun c =>
 { carrier:={u | ∃ (a:Mat A (grid c.s) K),m.Limited a∧act (u-(Mat.mm a c.blur)) c.seed≤p}
   , zero_mem':=⟨0,m.limited_zero ..,by simp⟩
   , add_mem':=by
      rintro u v ⟨a,ha,hu⟩ ⟨b,hb,hv⟩
      refine ⟨a+b,ha.add hb,?_⟩
      rw [add_mm,add_sub_add_comm]
      exact (act_add _ _ _).trans (sup_le hu hv)
   , neg_mem':=by
      rintro u ⟨a,ha,hu⟩
      exact ⟨-a,ha.neg,by rw [neg_mm, ← neg_sub',act_neg]; exact hu⟩ }
variable (p q:Plane m A) (r:Plane m B)
lemma sheet_mono:Monotone (sheet:Plane m A → _):=by
 rintro p q h c u ⟨a,ha,hu⟩
 exact ⟨a,ha,hu.trans h⟩
variable {a:Mat B A K}
theorem run (ha : m.Limited a) : push a (sheet p) ≤ sheet (act a p) := by
 rw [push_le]
 rintro c u ⟨l,hl,h⟩
 rw [mem_pull]
 exact ⟨_,ha.mm hl,by rw [mm_assoc,← mm_sub,← act_act]; exact act_mono _ h⟩
lemma push_sheet (ha:m.Limited a) {b:Mat A B K} (hb:m.Limited b) (e:(Mat.mm a b)=1):
  push a (sheet p)=sheet (act a p):=by
 apply le_antisymm (run p ha)
 induction p using induction with
 | _ G x =>
 rintro c u ⟨l,hl,h⟩
 obtain ⟨F,hF⟩:=c.free
 rw [← hF,act_span,act_span,mm_one] at h
 obtain ⟨f,hf,ef⟩:=span_le.mp h
 rw [mem_push]
 refine ⟨(Mat.mm x f)+(Mat.mm (((Mat.mm b l))) c.blur),⟨_,hb.mm hl,?_⟩,?_⟩
 · rw [add_sub_cancel_right,← hF,act_span,mm_one]
   exact le_of hf rfl
 · rw [mm_add, ← mm_assoc,ef,mm_assoc b,← mm_assoc a b,e,one_mm,sub_add_cancel]
lemma sheet_sum:sheet (p.sum r)=blockSum (sheet p) (sheet r):=by
 apply le_antisymm
 · rw [le_blockSum]
   exact ⟨by simpa using run (p.sum r) (m.limited_fst ..),
    by simpa using run (p.sum r) (m.limited_snd ..)⟩
 · exact sup_le ((run p (m.limited_inl ..)).trans (sheet_mono le_sup_left))
    ((run r (m.limited_inr ..)).trans (sheet_mono le_sup_right))
lemma grid_span (p:Plane m B):
  ∃ n, ∃ F:Col m (grid n), ∃ x,p=span F x:=by
 induction p using induction
 rename_i C G x
 let e:=C.gridIx
 refine ⟨_,_,(Mat.mm x ((e.mat K).tr)),perm_col e (G.free_reix e) ?_⟩
 simp
lemma lift {i:Mat A C K} {j:Mat C A K} {f:Mat B C K}
  (hj:m.Limited j) (e:(Mat.mm j i)=1) (hi:m.Limited i) (hf:m.Limited f)
  (h:pull i (sheet p)≤pull f (sheet r)):
  ∃ g:Mat B A K,m.Limited g∧(Mat.mm g i)=f∧act g p≤r:=by
 obtain ⟨n,F,x,rfl⟩:=grid_span p
 let t:=m.frame_mat A.gridIx
 let l:=(Mat.mm (A.gridIx.mat K) (((Mat.mm i j)-1)))
 let c:Case m:=⟨n,A.card,span F 1,⟨F,rfl⟩,(Mat.mm l x)⟩
 have hc:(Mat.mm j x)∈pull i (sheet (span F x)) c:=by
  rw [mem_pull]
  refine ⟨_,t.hb.limited,?_⟩
  change act ((Mat.mm i (Mat.mm j x)) - (Mat.mm _ (Mat.mm l x))) (span F 1) ≤ span F x
  unfold l
  rw [mm_assoc,t.ba_assoc,sub_mm,one_mm,mm_assoc,sub_sub_cancel,act_span,mm_one]
 have hg:=h c hc
 rw [mem_pull] at hg
 obtain ⟨a,ha,hg⟩:=hg
 change act ((Mat.mm f (Mat.mm j x))-(Mat.mm a (Mat.mm l x))) (span F 1)≤_ at hg
 rw [act_span,mm_one] at hg
 have hl:m.Limited l:=t.ha.limited.mm ((hi.mm hj).sub (m.limited_one A))
 refine ⟨_,(hf.mm hj).sub (ha.mm hl),?_,?_⟩
 · have hi:(Mat.mm l i)=0:=by simp [l,e]
   simp [hi,e]
 · rw [act_span,sub_mm,mm_assoc,mm_assoc]; exact hg
lemma le_pull (ha:m.Limited a):
  sheet p≤pull a (sheet r) ↔ act a p≤r:=by
 refine ⟨fun h => ?_,fun h => (push_le ..).mp ((run _ ha).trans (sheet_mono h))⟩
 obtain ⟨g,_,e,hg⟩:=lift p r (m.limited_one A) (one_mm _) (m.limited_one A) ha (by simpa)
 rwa [← e,mm_one]
end Plane
end
section
open Flat Mat
open scoped Classical
variable {J K:Type} [Field K] {A B C A' B' C' D:Shape J} {m:Hub J K}
namespace Hub
structure Parts (m:Hub J K) (i:Mat B A K) (p:Mat C B K)
  (r:Mat A B K) (j:Mat B C K):Prop where
 hi:m.OK i
 hp:m.OK p
 hr:m.OK r
 hj:m.OK j
 pi:(Mat.mm p i)=0
 ri:(Mat.mm r i)=1
 pj:(Mat.mm p j)=1
 rj:(Mat.mm r j)=0
 total:(Mat.mm i r)+(Mat.mm j p)=1
def Split (m:Hub J K) (i:Mat B A K) (p:Mat C B K):Prop:=
 ∃ r j,m.Parts i p r j
variable {i:Mat B A K} {p:Mat C B K} {r:Mat A B K} {j:Mat B C K}
variable {i':Mat B' A' K} {p':Mat C' B' K} {r':Mat A' B' K} {j':Mat B' C' K}
namespace Parts
variable (h:m.Parts i p r j)
include h
lemma split:m.Split i p:=⟨_,_,h⟩
lemma swap:m.Parts j r p i:=
 ⟨h.hj,h.hr,h.hp,h.hi,h.rj,h.pj,h.ri,h.pi,(add_comm ..).trans h.total⟩
lemma frame:m.Frame (cols i j) (rows r p):=by
 refine ⟨⟨by rw [cols_rows,h.total],?_⟩,h.hi.cols h.hj,h.hr.rows h.hp⟩
 apply ext_rows <;> apply ext_cols <;> simp [h.ri,h.pj,h.pi,h.rj]
lemma tr:m.Parts p.tr i.tr j.tr r.tr:=
 ⟨h.hp.tr,h.hi.tr,h.hj.tr,h.hr.tr,
  by rw [← tr_mm,h.pi,tr_zero],by rw [← tr_mm,h.pj,tr_one],
  by rw [← tr_mm,h.ri,tr_one],by rw [← tr_mm,h.rj,tr_zero],
  by rw [add_comm,← tr_mm,← tr_mm,← tr_add,h.total,tr_one]⟩
lemma bidi (k:m.Parts i' p' r' j'):
  m.Parts (bidi i i') (bidi p p') (bidi r r') (bidi j j'):=by
 refine ⟨h.hi.bidi k.hi,h.hp.bidi k.hp,h.hr.bidi k.hr,h.hj.bidi k.hj,
  ?_,?_,?_,?_,?_⟩
 · rw [bidi_mm,h.pi,k.pi]
   apply ext_rows <;> simp
 · rw [bidi_mm,h.ri,k.ri,bidi_one]
 · rw [bidi_mm,h.pj,k.pj,bidi_one]
 · rw [bidi_mm,h.rj,k.rj]
   apply ext_rows <;> simp
 · rw [bidi_mm,bidi_mm]
   apply ext_rows
   · rw [mm_add,fst_bidi,fst_bidi,← add_mm,h.total];simp
   · rw [mm_add,snd_bidi,snd_bidi,← add_mm,k.total];simp
lemma kronR (D:Shape J):
  m.Parts ((Mat.kron i (1:Mat D D K))) ((Mat.kron p (1:Mat D D K))) ((Mat.kron r (1:Mat D D K))) ((Mat.kron j (1:Mat D D K))):=by
 have k:=m.ok_one D
 refine ⟨h.hi.kron k,h.hp.kron k,h.hr.kron k,h.hj.kron k,?_,?_,?_,?_,?_⟩
 · simp [kron_mm,h.pi]
 · simp [kron_mm,h.ri]
 · simp [kron_mm,h.pj]
 · simp [kron_mm,h.rj]
 · rw [kron_mm,kron_mm,← add_kron,h.total,one_mm,kron_one]
lemma kronL (D:Shape J):
  m.Parts ((Mat.kron (1:Mat D D K) i)) ((Mat.kron (1:Mat D D K) p)) ((Mat.kron (1:Mat D D K) r)) ((Mat.kron (1:Mat D D K) j)):=by
 have k:=m.ok_one D
 refine ⟨k.kron h.hi,k.kron h.hp,k.kron h.hr,k.kron h.hj,?_,?_,?_,?_,?_⟩
 · simp [kron_mm,h.pi]
 · simp [kron_mm,h.ri]
 · simp [kron_mm,h.pj]
 · simp [kron_mm,h.rj]
 · rw [kron_mm,kron_mm,← kron_add,h.total,one_mm,kron_one]
lemma ri_assoc (x:Mat A D K):(Mat.mm r (Mat.mm i x))=x:=by rw [← mm_assoc,h.ri,one_mm]
lemma pi_assoc (x:Mat A D K):(Mat.mm p (Mat.mm i x))=0:=by rw [← mm_assoc,h.pi,zero_mm]
lemma pj_assoc (x:Mat C D K):(Mat.mm p (Mat.mm j x))=x:=by rw [← mm_assoc,h.pj,one_mm]
lemma incl {i':Mat B' B K} {p':Mat C' B' K} {r' j'} (k:m.Parts i' p' r' j'):
  m.Parts ((Mat.mm i' i)) (rows ((Mat.mm p r')) p') ((Mat.mm r r')) (cols ((Mat.mm i' j)) j'):=by
 refine ⟨k.hi.mm h.hi,(h.hp.mm k.hr).rows k.hp,h.hr.mm k.hr,
  (k.hi.mm h.hj).cols k.hj, ?_,?_,?_,?_,?_⟩
 · apply ext_rows <;> simp [k.ri_assoc,k.pi_assoc,h.pi]
 · simp [k.ri_assoc,h.ri]
 · apply ext_rows <;> apply ext_cols <;> simp [k.ri_assoc,h.pj,k.rj,k.pi_assoc,k.pj]
 · apply ext_cols <;> simp [k.ri_assoc,h.rj,k.rj]
 · rw [cols_rows,← add_assoc,mm_assoc,mm_assoc i', ← mm_add]
   rw [← mm_assoc i,← mm_assoc j,← add_mm,h.total,one_mm,k.total]
lemma proj {i':Mat C A' K} {p':Mat C' C K} {r' j'} (k:m.Parts i' p' r' j'):
  m.Parts (cols ((Mat.mm j i')) i) ((Mat.mm p' p)) (rows ((Mat.mm r' p)) r) ((Mat.mm j j')):=by
 simpa using (k.tr.incl h.tr).tr
end Parts
namespace Split
variable (h:m.Split i p)
include h
lemma hi:m.OK i:=by obtain ⟨_,_,h⟩:=h; exact h.hi
lemma hp:m.OK p:=by obtain ⟨_,_,h⟩:=h; exact h.hp
lemma tr:m.Split p.tr i.tr:=by obtain ⟨_,_,h⟩:=h; exact h.tr.split
lemma bidi (k:m.Split i' p'):m.Split (bidi i i') (bidi p p'):=by
 obtain ⟨_,_,h⟩:=h
 obtain ⟨_,_,k⟩:=k
 exact (h.bidi k).split
lemma kronR (D:Shape J):
  m.Split ((Mat.kron i (1:Mat D D K))) ((Mat.kron p (1:Mat D D K))):=by
 obtain ⟨_,_,h⟩:=h
 exact (h.kronR D).split
lemma kronL (D:Shape J):
  m.Split ((Mat.kron (1:Mat D D K) i)) ((Mat.kron (1:Mat D D K) p)):=by
 obtain ⟨_,_,h⟩:=h
 exact (h.kronL D).split
lemma incl {i':Mat B' B K} {p':Mat C' B' K} (k:m.Split i' p'):
  ∃ q:Mat (C+C') B' K,m.Split ((Mat.mm i' i)) q:=by
 obtain ⟨_,_,h⟩:=h
 obtain ⟨_,_,k⟩:=k
 exact ⟨_,(h.incl k).split⟩
lemma proj {i':Mat C A' K} {p':Mat C' C K} (k:m.Split i' p'):
  ∃ l:Mat B (A'+A) K,m.Split l ((Mat.mm p' p)):=by
 obtain ⟨_,_,h⟩:=h
 obtain ⟨_,_,k⟩:=k
 exact ⟨_,(h.proj k).split⟩
lemma kronIncl (k:m.Split i' p'):
  ∃ q:Mat (C*A'+B*C') (B*B') K,m.Split ((Mat.kron i i')) q:=by
 simpa [kron_mm] using (h.kronR A').incl (k.kronL B)
lemma kronProj (k:m.Split i' p'):
  ∃ l:Mat (B*B') (C*A'+A*B') K,m.Split l ((Mat.kron p p')):=by
 simpa [kron_mm] using (h.kronR B').proj (k.kronL C)
end Split
variable (m)
lemma parts_left (A C:Shape J):
  m.Parts (inl A C K) (snd A C K) (fst A C K) (inr A C K):=
 ⟨m.ok_inl .., m.ok_snd .., m.ok_fst .., m.ok_inr ..,
  snd_inl,fst_inl,snd_inr,fst_inr,sum_proj⟩
lemma split_left (A C:Shape J):m.Split (inl A C K) (snd A C K):=
 (m.parts_left A C).split
lemma split_right (A C:Shape J):m.Split (inr A C K) (fst A C K):=
 (m.parts_left A C).swap.split
end Hub
lemma Mat.zero_empty:(0:Mat (0:Shape J) 0 K)=1:=by
 apply Mat.ext; intro j u; cases u
namespace Hub
lemma Frame.parts {i:Mat B A K} {r} (h:m.Frame i r):
  m.Parts i (0:Mat 0 B K) r 0:=
 ⟨h.ha,m.ok_zero ..,h.hb,m.ok_zero ..,by simp,h.ba,
  by rw [zero_mm,zero_empty],by simp,by simp [h.ab]⟩
lemma Frame.splitIncl {i:Mat B A K} {r} (h:m.Frame i r):
  m.Split i (0:Mat 0 B K):=h.parts.split
lemma Frame.splitProj {i:Mat B A K} {r} (h:m.Frame i r):
  m.Split (0:Mat A 0 K) i:=h.symm.parts.swap.split
end Hub
end
section
open Flat
open Mat hiding pull pull_one
open scoped Classical
variable {J K:Type} [Field K] {A B C A' B' C' D:Shape J} {m:Hub J K}
variable {g l:Lot J} {e:Axis}
open Band Plane
namespace Hub.Split
variable {i:Mat B A K} {p:Mat C B K} (h:m.Split i p)
include h
lemma fits (hb:g.Fits B):g.Fits (A+C):=by
 obtain ⟨_,_,h⟩:=h; exact h.frame.symm.fits hb
lemma left (hb:g.Fits B):g.Fits A:=
 (h.fits hb).left
lemma right (hb:g.Fits B):g.Fits C:=
 (h.fits hb).right
lemma size (hb:g.Fits B):
  g.size m B=g.size m A+g.size m C:=by
 rw [← Lot.size_add (h.left hb) (h.right hb)]
 obtain ⟨_,_,h⟩:=h; exact h.frame.size g
lemma pushes (x:Plane m B):
  push p (sheet x)=sheet (act p x):=by
 obtain ⟨_,_,h⟩:=h; exact push_sheet x h.hp.limited h.hj.limited h.pj
end Hub.Split
structure Frayed (e:Axis) (g:Lot J) (x:Plane m A):Prop where
 out : ∃ B:Shape J, ∃ z:Plane m (A+B),Aligned e g z∧act (fst A B K) z=x
variable {p q:Plane m A} {u:Plane m B}
namespace Frayed
lemma of_split (h:Aligned e g u)
  {i:Mat B C K} {a:Mat A B K} (s:m.Split i a):
  Frayed e g (act a u):=by
 obtain ⟨_,_,s⟩:=s
 exact ⟨⟨C,_,h.basis s.swap.frame.symm.basis,by simp⟩⟩
lemma proj (h:Frayed e g u)
  {i:Mat B C K} {a:Mat A B K} (s:m.Split i a):
  Frayed e g (act a u):=by
 obtain ⟨D,x,hx,rfl⟩:=h.out
 obtain ⟨_,s⟩:=(m.split_right B D).proj s
 rw [act_act]
 exact of_split hx s
lemma basis (h:Frayed e g p)
  {a:Mat B A K} {b} (ha:m.Basis a b):
  Frayed e g (act a p):=by
 obtain ⟨C,x,hx,rfl⟩:=h.out
 exact ⟨⟨C,_,hx.basis (ha.bidi (m.frame_one C).basis),by simp⟩⟩
lemma shift (h:Frayed e g p) (c):Frayed e g (shift c p):=by
 obtain ⟨C,x,hx,rfl⟩:=h.out; exact ⟨⟨C,_,hx.shift c,by simp⟩⟩
lemma full (h:Frayed e g p):Full e g p:=by
 obtain ⟨_,_,hx,rfl⟩:=h.out; exact hx.full.fst
lemma fits (h:Frayed e g p):g.Fits A:=h.full.fits
lemma sum (h:Frayed e g p) (k:Frayed e g u):
  Frayed e g (p.sum u):=by
 obtain ⟨C,x,hx,rfl⟩:=h.out
 obtain ⟨D,y,hy,rfl⟩:=k.out
 rw [← bidi_sum]
 exact of_split (hx.sum hy) ((m.split_right A C).bidi (m.split_right B D))
lemma ten (h:Frayed e g p) (k:Frayed e l u):
  Frayed e (g*l) (p.ten u):=by
 obtain ⟨C,x,hx,rfl⟩:=h.out
 obtain ⟨D,y,hy,rfl⟩:=k.out
 obtain ⟨_,s⟩:=(m.split_right A C).kronProj (m.split_right B D)
 rw [← kron_ten]
 exact of_split (hx.ten hy) s
end Frayed
lemma Aligned.frayed (h:Aligned e g p):Frayed e g p:=by
 simpa using Frayed.of_split h (m.frame_one A).splitProj
structure Bid (e:Axis) (g:Lot J) (x:Band m A) (b:ℝ):Prop where
 out : ∃ C:Shape J, ∃ z:Plane m (A+C),Frayed e g z ∧
  pull (inl A C K) (sheet z)=x∧V e g z-V e g (act (snd A C K) z)=b
def Ready (e:Axis) (g:Lot J) (x:Band m A) := ∃ b,Bid e g x b
def bill (e:Axis) (g:Lot J) (x:Band m A):=
 Classical.epsilon (Bid e g x)
variable {x y:Band m A} {z:Band m B} {b c:ℝ}
lemma Bid.ready (h:Bid e g x b):Ready e g x:=⟨_,h⟩
lemma Ready.bid (h:Ready e g x):Bid e g x (bill e g x):=
 Classical.epsilon_spec h
lemma Ready.fits (h:Ready e g x):g.Fits A:=by
 obtain ⟨_,_,hp,_⟩:=h.bid.out; exact hp.fits.left
lemma Ready.out (h:Ready e g x):
  ∃ C:Shape J, ∃ z:Plane m (A+C),Frayed e g z ∧
   pull (inl A C K) (sheet z)=x:=by
 obtain ⟨C,z,hz,e,_⟩:=h.bid.out
 exact ⟨C,z,hz,e⟩
namespace Bid
private lemma mono_core {p:Plane m (A+B)} {q:Plane m (A+C)}
  (hp:Full e g p) (hq:Full e g q)
  (h:pull (inl A B K) (sheet p)≤pull (inl A C K) (sheet q)):
  V e g p+V e g (act (snd A C K) q)≤V e g q+V e g (act (snd A B K) p):=by
 obtain ⟨a,hla,eqa,hle⟩:=lift p q (m.limited_fst A B) fst_inl
  (m.limited_inl ..) (m.limited_inl ..) h
 let w:=q.sum (act (snd A B K) p)
 let b:=(Mat.mm a (inr A B K))
 let T:=Mat.block 1 b 0 (-1:Mat B B K) (A:=A+C) (B:=A+C)
 have k:m.Basis T T:=(hla.mm (m.limited_inr ..)).shear
 have ha:=hp.fits.left
 have hb:=hp.fits.right
 have hc:=hq.fits.right
 have hw:Full e g w:=hq.sum hp.snd
 let s:=act T w
 have hs:Full e g s:=hw.basis k
 have vs:V e g s=V e g q+V e g (act (snd A B K) p):=
  (hw.V_invol k).trans (hq.V_sum hp.snd)
 let i:=bidi (inl A C K) (1:Mat B B K)
 have hi : act i p ≤ s := by
  apply (k.act_le ..).mp
  rw [act_act]
  have ti:(Mat.mm T i)=rows a (-snd A B K):=by
   apply ext_rows <;> apply ext_cols <;> simp [T,i,b,eqa]
  rw [ti]
  exact (le_sum ..).mpr ⟨by simpa,by simp⟩
 let r:=(Mat.mm (snd A C K) (fst (A+C) B K))
 have hf:Full e g (act r s):=by
  rw [← act_act]; exact hs.fst.snd
 have hq' : act (inl _ B K) q ≤ s := by
  apply (k.act_le ..).mp
  rw [act_act,show (Mat.mm T (inl _ B K))=inl _ B K by apply ext_rows <;> simp [T]]
  exact le_sup_left
 have hlo:=act_mono r hq'
 rw [act_act,show (Mat.mm r (inl _ B K))=snd A C K by simp [r]] at hlo
 rw [← vs]
 refine (add_le_add le_rfl (hq.snd.le hf hlo)).trans ?_
 refine V_triangle hs hp ?_ ((m.ok_snd ..).mm (m.ok_fst ..)) ?_ hi hf ?_
 · exact origin_le_act ((m.ok_inl ..).bidi (m.ok_one _)) (by simp [i,bidi_mm])
 · simp [i,r]
 · rw [Lot.size_add hq.fits hb,Lot.size_add ha hc,Lot.size_add ha hb]; ring
lemma mono (hx:Bid e g x b) (hy:Bid e g y c) (h:x≤y):b≤c:=by
 obtain ⟨B,p,hp,rfl,rfl⟩:=hx.out
 obtain ⟨C,q,hq,rfl,rfl⟩:=hy.out
 linarith [mono_core hp.full hq.full h]
lemma value (h:Bid e g x b):bill e g x=b:=
 (h.ready.bid.mono h le_rfl).antisymm (h.mono h.ready.bid le_rfl)
end Bid
lemma Hub.Basis.sheet_push {a:Mat B A K} {b} (ha:m.Basis a b) (p:Plane m A):
  sheet (act a p)=push a (sheet p):=(push_sheet _ ha.ha ha.hb ha.ab).symm
lemma Hub.Basis.sheet_pull {a:Mat B A K} {b} (ha:m.Basis a b) (p:Plane m A):
  sheet (act a p)=pull b (sheet p):=by rw [ha.sheet_push,ha.symm.pull_eq]
namespace Frayed
lemma bid_pull (h:Frayed e g u)
  {i:Mat B A K} {a:Mat C B K} (s:m.Split i a):
  Bid e g (pull i (sheet u)) (V e g u-V e g (act a u)):=by
 obtain ⟨_,_,s⟩:=s
 refine ⟨⟨C,_,h.basis s.frame.symm.basis, ?_,?_⟩⟩
 · rw [s.frame.symm.basis.sheet_pull,pull_pull,cols_inl]
 · rw [h.full.V_frame s.frame.symm,act_act,snd_rows]
private lemma v_empty (p:Plane m 0):V e g p=0:=by
 have z:(0:Shape J).card=0:=by ext; simp [Shape.card]
 simpa only [p.null z,(base m 0).null z] using (V_base (e:=e) (m:=m) g.fits_zero)
lemma bid (h:Frayed e g p):Bid e g (sheet p) (V e g p):=by
 simpa only [pull_one,v_empty,sub_zero] using h.bid_pull (m.frame_one A).splitIncl
lemma ready (h:Frayed e g p):Ready e g (sheet p):=h.bid.ready
lemma value (h:Frayed e g p):bill e g (sheet p)=V e g p:=h.bid.value
end Frayed
namespace Ready
lemma mono (hx:Ready e g x) (hy:Ready e g y) (h:x≤y):
  bill e g x≤bill e g y:=hx.bid.mono hy.bid h
lemma restrict (hz:Ready e g z)
  {i:Mat B A K} {a:Mat C B K} (s:m.Split i a):
  Ready e g (pull i z):=by
 obtain ⟨D,u,hu,rfl⟩:=hz.out
 obtain ⟨_,k⟩:=s.incl (m.split_left B D)
 rw [pull_pull]
 exact (hu.bid_pull k).ready
lemma proj_bid (hz:Ready e g z)
  {i:Mat B A K} {a:Mat C B K} (s:m.Split i a):
  Bid e g (push a z) (bill e g z-bill e g (pull i z)):=by
 obtain ⟨D,u,hu,rfl⟩:=hz.out
 have k:m.Split ((Mat.mm (inl B D K) i)) (bidi a (1:Mat D D K)):=by
  obtain ⟨_,_,h⟩:=s
  have eq:bidi a (1:Mat D D K)=rows ((Mat.mm a (fst B D K))) (snd B D K):=by
   apply ext_rows <;> simp
  rw [eq]; exact (h.incl (m.parts_left B D)).split
 have hv:=hu.proj k
 rw [(hu.bid_pull (m.split_left B D)).value,pull_pull,(hu.bid_pull k).value]
 rw [cross_inl,k.pushes]
 convert hv.bid_pull (m.split_left C D) using 1
 rw [act_act,snd_bidi,one_mm]
 ring
lemma proj (hz:Ready e g z)
  {i:Mat B A K} {a:Mat C B K} (s:m.Split i a):
  Ready e g (push a z):=(hz.proj_bid s).ready
lemma grade (hz:Ready e g z)
  {i:Mat B A K} {a:Mat C B K} (s:m.Split i a):
  bill e g (pull i z)+bill e g (push a z)=bill e g z:=by
 rw [(hz.proj_bid s).value]; ring
lemma blocks (hx:Ready e g x) (hz:Ready e g z):
  Ready e g (blockSum x z):=by
 obtain ⟨C,p,hp,rfl⟩:=hx.out
 obtain ⟨D,q,hq,rfl⟩:=hz.out
 rw [← pull_bidi,← sheet_sum]
 exact (hp.sum hq).ready.restrict ((m.split_left A C).bidi (m.split_left B D))
lemma value_blocks (hx:Ready e g x) (hz:Ready e g z):
  bill e g (blockSum x z)=bill e g x+bill e g z:=by
 simpa using ((hx.blocks hz).grade (m.split_left A B)).symm
lemma bid_push (hx:Ready e g x)
  {a:Mat B A K} {r} (ha:m.Basis a r):
  Bid e g (push a x) (bill e g x+V e g (act a (base m A))):=by
 obtain ⟨C,p,hp,rfl⟩:=hx.out
 have k:=ha.bidi (m.frame_one C).basis
 rw [cross_inl,← k.sheet_push,(hp.bid_pull (m.split_left A C)).value]
 convert (hp.basis k).bid_pull (m.split_left B C) using 1
 rw [act_act,snd_bidi,one_mm,(hp.full.at_basis k).value,tr_bidi,tr_one]
 rw [← sum_base,bidi_sum,act_one]
 have hc:=hp.fits.right
 rw [((Full.origin (ha.fits hx.fits)).basis ha.tr).V_sum (.origin hc),
  ((Full.origin hx.fits).at_basis ha).value,V_base hx.fits,V_base hc]
 ring
lemma basis (hx:Ready e g x)
  {a:Mat B A K} {r} (ha:m.Basis a r):
  Ready e g (push a x):=(hx.bid_push ha).ready
lemma value_frame (hx:Ready e g x)
  {a:Mat B A K} {r} (ha:m.Frame a r):
  bill e g (push a x)=bill e g x:=by
 rw [(hx.bid_push ha.basis).value,ha.act_base,V_base (ha.fits hx.fits),add_zero]
lemma value_invol (hx:Ready e g x)
  {a:Mat A A K} (ha:m.Basis a a):
  bill e g (push a x)=bill e g x:=by
 rw [(hx.bid_push ha).value,(Full.origin hx.fits).V_invol ha,V_base hx.fits,add_zero]
end Ready
end
section
open Flat
open Mat hiding pull pull_one
open scoped Classical
variable {J K:Type} [Field K] {A B C A' B' C' D:Shape J} {m:Hub J K}
variable {g l:Lot J} {e:Axis}
open Band Plane
variable {x y x' y':Band m A} {z w:Band m B}
variable {p q:Plane m A} {u:Plane m B}
lemma shear_grade (hx:Ready e g x) (hz:Ready e g z)
  {a:Mat B A K} (ha:m.Limited a):
  Ready e g (x⊓pull a z)∧Ready e g (z⊔push a x) ∧
   bill e g (x⊓pull a z)+bill e g (z⊔push a x)=bill e g x+bill e g z:=by
 let T:=block (1:Mat B B K) a 0 (-1:Mat A A K)
 let y:=push T (blockSum z x)
 have hp:push (fst B A K) y=z⊔push a x:=by simp [y,T]
 have hr:pull (inr B A K) y=x⊓pull a z:=by
  unfold y T
  rw [← ha.shear.pull_eq]
  simp [inf_comm]
 rw [← hp,← hr]
 have hy:Ready e g y:=(hz.blocks hx).basis ha.shear
 refine ⟨hy.restrict (m.split_right ..),hy.proj (m.split_right ..),?_⟩
 rw [hy.grade (m.split_right ..)]
 exact ((hz.blocks hx).value_invol ha.shear).trans ((hz.value_blocks hx).trans (add_comm ..))
namespace Ready
lemma sup_push (hz:Ready e g z) (hx:Ready e g x)
  {a:Mat B A K} (ha:m.Limited a):
  Ready e g (z⊔push a x):=(shear_grade hx hz ha).2.1
lemma inf_pull (hx:Ready e g x) (hz:Ready e g z)
  {a:Mat B A K} (ha:m.Limited a):
  Ready e g (x⊓pull a z):=(shear_grade hx hz ha).1
lemma sup (hx:Ready e g x) (hy:Ready e g y):Ready e g (x⊔y):=by
 simpa using hx.sup_push hy (m.limited_one A)
lemma inf (hx:Ready e g x) (hy:Ready e g y):Ready e g (x⊓y):=by
 simpa using hx.inf_pull hy (m.limited_one A)
lemma modular (hx:Ready e g x) (hy:Ready e g y):
  bill e g (x⊔y)+bill e g (x⊓y)=bill e g x+bill e g y:=by
 rw [add_comm,sup_comm]
 simpa using (shear_grade hx hy (m.limited_one A)).2.2
end Ready
lemma Hub.split_add (m:Hub J K) (A:Shape J):
  m.Split (rows (1:Mat A A K) (-1:Mat A A K)) (cols (1:Mat A A K) 1):=by
 refine ⟨fst A A K,inr A A K,(m.ok_one A).rows (m.ok_one A).neg,
  (m.ok_one A).cols (m.ok_one A),m.ok_fst ..,m.ok_inr .., ?_,?_,?_,?_,?_⟩
 · simp
 · simp
 · simp
 · simp
 · apply ext_rows <;> apply ext_cols <;> simp
namespace Frayed
lemma sup_push (hu:Frayed e g u) (hp:Frayed e g p)
  {a:Mat B A K} (ha:m.Limited a):
  Frayed e g (u⊔act a p):=by
 have h:=((hu.sum hp).basis ha.shear).proj (m.split_right B A)
 simpa [Plane.sum] using h
end Frayed
lemma sheet_sup_act (u:Plane m B) (p:Plane m A) {a:Mat B A K} (ha:m.Limited a):
  sheet (u⊔act a p)=sheet u⊔push a (sheet p):=by
 have h:=push_sheet (u.sum p) ((m.limited_one B).cols ha) (m.limited_inl B A) (cols_inl ..)
 rw [sheet_sum,push_cols,push_one] at h
 simpa [Plane.sum] using h.symm
def raise (v:ℝ) (x:Band m A):Band m A:=push (m.cash v•1) x
lemma Hub.cash_basis (m:Hub J K) (A:Shape J) (v):
  m.Basis (m.cash v•(1:Mat A A K)) ((m.cash v)⁻¹•1):=
 basis_scalar A (m.pays_cash v)
variable (v w':ℝ)
lemma raise_mono:Monotone (raise v:Band m A → _):=push_mono _
@[simp] theorem raise_sheet (p:Plane m A):
  raise v (sheet p)=sheet (shift v p):=
 ((m.cash_basis A v).sheet_push p).symm
@[simp] theorem push_raise (x:Band m A) (a:Mat B A K):
  push a (raise v x)=raise v (push a x):=by simp [raise]
@[simp] theorem pull_raise (z:Band m B) (a:Mat B A K):
  pull a (raise v z)=raise v (pull a z):=by
 rw [raise,← (m.cash_basis B v).symm.pull_eq,raise,← (m.cash_basis A v).symm.pull_eq]
 simp
lemma push_cash (x:Band m A) (a:Mat B A K):
  push (m.cash v•a) x=raise v (push a x):=by simp [raise]
@[simp] theorem raise_sup (x y:Band m A):
  raise v (x⊔y)=raise v x⊔raise v y:=push_sup ..
@[simp] theorem raise_inf (x y:Band m A):
  raise v (x⊓y)=raise v x⊓raise v y:=by
 unfold raise
 simp only [← (m.cash_basis A v).symm.pull_eq,pull_inf]
@[simp] theorem raise_blockSum (x:Band m A) (z:Band m B):
  raise v (blockSum x z)=blockSum (raise v x) (raise v z):=by
 simp [blockSum,push_raise]
namespace Ready
lemma raise_zero (hx:Ready e g x):raise 0 x=x:=by
 obtain ⟨_,_,_,rfl⟩:=hx.out
 rw [← pull_raise,raise_sheet,shift_zero]
lemma raise_raise (hx:Ready e g x):
  raise v (raise w' x)=raise (v+w') x:=by
 obtain ⟨_,_,_,rfl⟩:=hx.out
 simp only [← pull_raise,raise_sheet,shift_shift]
variable {v w'} in
lemma raise_le (hx:Ready e g x) (h:v≤w'):
  raise v x≤raise w' x:=by
 obtain ⟨_,_,_,rfl⟩:=hx.out
 simp only [← pull_raise,raise_sheet]
 exact pull_mono _ (sheet_mono (shift_le _ h))
lemma smul (hx:Ready e g x) {s} (h:m.Pays s (fun _ => v)):
  push (s•(1:Mat A A K)) x=raise v x:=by
 obtain ⟨C,p,_,rfl⟩:=hx.out
 rw [← pull_raise,raise_sheet,← scale_eq_shift _ h,scale,
  (Hub.basis_scalar _ h).sheet_pull,← (Hub.basis_scalar A h).symm.pull_eq]
 simp
lemma value_raise (hx:Ready e g x):
  bill e g (raise v x)=bill e g x+v*g.size m A:=by
 rw [raise,(hx.bid_push (m.cash_basis A v)).value,act_cash,act_one,
  (Full.origin hx.fits).V_shift,V_base hx.fits,zero_add]
lemma raise (hx:Ready e g x):Ready e g (raise v x):=
 hx.basis (m.cash_basis A v)
end Ready
def gain (e:Axis) (g:Lot J) (x:Band m A) (a:Mat B A K) (z:Band m B):ℝ:=
 bill e g (z⊔push a x)-bill e g z
namespace gain
variable {a:Mat B A K}
lemma nonneg (hx:Ready e g x) (hz:Ready e g z) (ha:m.Limited a):
  0≤gain e g x a z:=
 sub_nonneg.mpr (hz.mono (hz.sup_push hx ha) le_sup_left)
lemma vanishes (h:push a x≤z):gain e g x a z=0:=by
 rw [gain,sup_eq_left.mpr h,sub_self]
lemma loss (hx:Ready e g x) (hz:Ready e g z) (ha:m.Limited a):
  gain e g x a z=bill e g x-bill e g (x⊓pull a z):=by
 unfold gain; linarith [(shear_grade hx hz ha).2.2]
section
variable (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e g z) (ha:m.Limited a)
include hx hy hz ha
lemma mono (h:x≤y):gain e g x a z≤gain e g y a z:=
 sub_le_sub ((hz.sup_push hx ha).mono (hz.sup_push hy ha)
  (sup_le_sup le_rfl (push_mono _ h))) le_rfl
lemma diff (h:x≤y):
  gain e g y a z-gain e g x a z≤bill e g y-bill e g x:=by
 rw [loss hy hz ha,loss hx hz ha]
 linarith [(hx.inf_pull hz ha).mono (hy.inf_pull hz ha) (inf_le_inf h le_rfl)]
end
section
variable (hx:Ready e g x) (hz:Ready e g z) (hw:Ready e g w) (ha:m.Limited a)
include hx hz hw ha
lemma anti (h:z≤w):gain e g x a w≤gain e g x a z:=by
 rw [loss hx hw ha,loss hx hz ha]
 exact sub_le_sub le_rfl ((hx.inf_pull hz ha).mono (hx.inf_pull hw ha)
  (inf_le_inf le_rfl (pull_mono _ h)))
end
lemma mm (hx:Ready e g x) (hz:Ready e g z) {w:Band m C}
  (hw:Ready e g w) (ha:m.Limited a) {b:Mat C B K} (hb:m.Limited b):
  gain e g x ((Mat.mm b a)) w≤gain e g x a z+gain e g z b w:=by
 have k:=hz.sup_push hx ha
 calc
  _≤gain e g (z⊔push a x) b w:=by
   exact sub_le_sub ((hw.sup_push hx (hb.mm ha)).mono (hw.sup_push k hb)
    (sup_le_sup le_rfl (by rw [← push_push]; exact push_mono _ le_sup_right))) le_rfl
  _≤_:=(sub_le_iff_le_add.mp (diff hz k hw hb le_sup_left))
lemma raised (hx:Ready e g x) (hz:Ready e g z) (ha:m.Limited a):
  gain e g (raise v x) a (raise v z)=gain e g x a z:=by
 rw [gain,push_raise,← raise_sup,(hz.sup_push hx ha).value_raise,hz.value_raise, add_sub_add_right_eq_sub,gain]

lemma add (hx:Ready e g x) (hz:Ready e g z)
  (ha:m.Limited a) {b:Mat B A K} (hb:m.Limited b):
  gain e g x (a+b) z≤gain e g x a z+gain e g x b z:=by
 have k:=hz.sup_push hx ha
 have h:=anti hx hz k hb le_sup_left
 have t:=(hz.sup_push hx (ha.add hb)).mono (k.sup_push hx hb) (by
  rw [sup_assoc]; exact sup_le_sup le_rfl (push_add x a b))
 unfold gain at h ⊢; linarith
lemma one:
  gain e g x 1 y=bill e g (y⊔x)-bill e g y:=by rw [gain,push_one]
lemma cash:
  gain e g x (m.cash v•a) z=gain e g (raise v x) a z:=by
 rw [gain,gain,push_cash,push_raise]
lemma sheets (hp:Frayed e g p) (hu:Frayed e g u) (ha:m.Limited a):
  gain e g (sheet p) a (sheet u) =
   V e g (u⊔act a p)-V e g u:=by
 rw [gain,← sheet_sup_act _ _ ha,(hu.sup_push hp ha).value,hu.value]
end gain
def blank (m:Hub J K) (A:Shape J):=sheet (base m A)
@[simp] theorem blockSum_blank:
  blockSum (blank m A) (blank m B)=blank m (A+B):=by
 unfold blank; rw [← sheet_sum,sum_base]
lemma Hub.OK.blank_le {a:Mat B A K} (ha:m.OK a):
  push a (blank m A)≤blank m B:=by
 rw [push_le,blank,blank,le_pull _ _ ha.limited,act_base_le]; exact ha
lemma Hub.Frame.blank_eq {a:Mat B A K} {b} (ha:m.Frame a b):
  push a (blank m A)=blank m B:=by
 unfold blank; rw [← ha.basis.sheet_push,ha.act_base]
lemma Ready.origin (h:g.Fits A):Ready e g (blank m A):=
 (Aligned.origin h).frayed.ready
lemma bill_blank (h:g.Fits A):
  bill e g (blank m A)=0:=(Aligned.origin h).frayed.value.trans (V_base h)
end
end CurveBSD.BSD.H.Row
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat
open Mat hiding pull pull_one
open scoped Classical
variable {J K:Type} [Field K] {A B C A' B' C' D:Shape J} {m:Hub J K}
variable {g l:Lot J} {e:Axis}
open Band Plane
variable {x y x' y':Band m A} {z w:Band m B}
variable {p q:Plane m A} {u:Plane m B}
open Filter Topology MeasureTheory
variable {a:Mat B A K} {d:ℝ} {v:Plane m B}
def curve (e:Axis) (g:Lot J) (x:Band m A) (a:Mat B A K) (z:Band m B) (s:ℝ):=
 gain e g (raise s x) a z
namespace curve
lemma nonneg (hx:Ready e g x) (hz:Ready e g z) (ha:m.Limited a) (s):
  0≤curve e g x a z s:=gain.nonneg (hx.raise s) hz ha
lemma mono (hx:Ready e g x) (hz:Ready e g z) (ha:m.Limited a):
  Monotone (curve e g x a z):=
 fun _ _ h => gain.mono (hx.raise _) (hx.raise _) hz ha (hx.raise_le h)
lemma diff (hx:Ready e g x) (hz:Ready e g z) (ha:m.Limited a)
  {s t:ℝ} (h:s≤t):
  curve e g x a z t-curve e g x a z s≤(t-s)*g.size m A:=by
 have:=gain.diff (hx.raise _) (hx.raise _) hz ha (hx.raise_le h)
 rw [hx.value_raise,hx.value_raise] at this
 exact this.trans_eq (by ring)
lemma continuous (hx:Ready e g x) (hz:Ready e g z) (ha:m.Limited a):
  Continuous (curve e g x a z):=by
 refine (LipschitzWith.of_dist_le_mul (K:=NNReal.mk (g.size m A) hx.fits.nonneg) ?_).continuous
 intro s t
 rw [NNReal.coe_mk,mul_comm]
 wlog h : t ≤ s generalizing s t
 · rw [dist_comm,dist_comm s]; exact this _ _ (le_of_not_ge h)
 rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (mono hx hz ha h)),Real.dist_eq,
  abs_of_nonneg (sub_nonneg.mpr h)]
 exact diff hx hz ha h
lemma sharp (hp:Frayed e g p) (h:Opp e g u v) (ha:m.Limited a)
  (hd:0<d) (s):
  curve e g (sheet p) a (sheet u) s≤d*Real.exp (s/d)*Q e g d (act a p) v:=by
 rw [curve,raise_sheet,gain.sheets (hp.shift s) h.aligned.frayed ha,act_shift]
 have hg:=hp.full.good.act h.fits ha
 have hj:=h.full.sup (hg.shift s)
 have ht:=(separation hj h.flip.full).bound hj.good h.right hd
 have hq:=Q_sup hd h.left (hg.shift s) h.right
 rw [Q_shift hd,h.equal hd] at hq
 unfold slope at ht
 linarith [h.opposite,mul_le_mul_of_nonneg_left hq hd.le]
private lemma lift (hp:Frayed e g p) (hu:Frayed e g u) (ha:m.Limited a)
  (hd:0<d):
  ∃ c, ∀ s,curve e g (sheet p) a (sheet u) s≤d*Real.exp (s/d)*c:=by
 obtain ⟨D,q,⟨v,h⟩,rfl⟩:=hu.out
 have hi:=(m.limited_inl B D).mm ha
 have k:gain e g (sheet q) (fst B D K) (sheet (act (fst B D K) q))=0:=
  gain.vanishes ((m.split_right B D).pushes q).le
 refine ⟨_,fun s => le_trans ?_ (sharp hp h hi hd s)⟩
 have:=gain.mm ((hp.ready).raise s) h.aligned.frayed.ready hu.ready hi (m.limited_fst B D)
 rwa [fst_inl_assoc,k,add_zero] at this
lemma tail (hx:Ready e g x) (hz:Ready e g z) (ha:m.Limited a)
  (hd:0<d):
  ∃ c, ∀ s,curve e g x a z s≤d*Real.exp (s/d)*c:=by
 obtain ⟨C,p,hp,rfl⟩:=hx.out
 obtain ⟨D,u,hu,rfl⟩:=hz.out
 have hi:=(m.limited_inl B D).mm ha
 have hj:=hi.mm (m.limited_fst A C)
 obtain ⟨c,k⟩:=lift hp hu hj hd
 refine ⟨c,fun s => le_trans ?_ (k s)⟩
 unfold curve
 rw [gain.loss (hx.raise _) hz ha,pull_pull, ← gain.loss (hx.raise _) hu.ready hi]
 have t:=gain.mm (hx.raise s) (hp.ready.raise s) hu.ready (m.limited_inl A C) hj
 rw [mm_assoc,fst_inl,mm_one] at t
 refine t.trans_eq ?_
 rw [gain.vanishes,zero_add]
 rw [push_le,pull_raise]
lemma tendsto (hx:Ready e g x) (hz:Ready e g z) (ha:m.Limited a):
  Tendsto (curve e g x a z) atBot (𝓝 0):=by
 obtain ⟨c,h⟩:=tail hx hz ha zero_lt_one
 simp only [div_one,one_mul] at h
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
  (by simpa using Real.tendsto_exp_atBot.mul_const c) (nonneg hx hz ha) h
lemma tail_neg (hx:Ready e g x) (hz:Ready e g z) (ha:m.Limited a) (c):
  IntegrableOn (fun s => curve e g x a z (-s)) (Set.Ioi c):=by
 obtain ⟨k,h⟩:=tail hx hz ha zero_lt_one
 refine (((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) c).integrable.mul_const k).mono'
  ((continuous hx hz ha).comp continuous_neg).aestronglyMeasurable ?_)
 exact .of_forall fun s => by
  simpa [Real.norm_of_nonneg (nonneg hx hz ha (-s))] using h (-s)
end curve
def kernel (d s:ℝ):=Real.exp (-s/d)/d^2
def earnings (e:Axis) (g:Lot J) (d:ℝ) (x:Band m A) (a:Mat B A K) (z:Band m B):=
 ∫ s,kernel d s*curve e g x a z s
lemma kernel_nonneg (d s):0≤kernel d s:=by unfold kernel; positivity
lemma continuous_kernel (d):Continuous (kernel d):=by unfold kernel; fun_prop
namespace curve
lemma weighted_le {t} (c) (s)
  (h:curve e g x a z s≤t*Real.exp (s/t)*c):
  kernel d s*curve e g x a z s≤Real.exp ((t⁻¹-d⁻¹)*s)*(t*c/d^2):=by
 apply (mul_le_mul_of_nonneg_left h (kernel_nonneg ..)).trans_eq
 rw [show (t⁻¹-d⁻¹)*s = -s/d+s/t by ring,Real.exp_add,kernel]
 ring
lemma integrable (hx:Ready e g x) (hz:Ready e g z) (ha:m.Limited a)
  (hd:0<d):
  Integrable (fun s => kernel d s*curve e g x a z s):=by
 have part (t:ℝ) (ht:0<t) (S:Set ℝ)
   (hi:IntegrableOn (fun s => Real.exp ((t⁻¹-d⁻¹)*s)) S):
   IntegrableOn (fun s => kernel d s*curve e g x a z s) S:=by
  obtain ⟨c,h⟩:=tail hx hz ha ht
  refine (hi.integrable.mul_const (t*c/d^2)).mono'
   ((continuous_kernel d).mul (continuous hx hz ha)).aestronglyMeasurable (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (kernel_nonneg ..) (nonneg hx hz ha s))]
  exact weighted_le _ _ (h s)
 rw [← integrableOn_univ,← Set.Iic_union_Ioi (a:=(0:ℝ))]
 exact (part (d/2) (by positivity) _ (integrableOn_exp_mul_Iic
  (sub_pos.mpr ((inv_lt_inv₀ hd (by positivity)).mpr (by linarith))) 0)).union
  (part (d+d) (by positivity) _ (integrableOn_exp_mul_Ioi
   (sub_neg.mpr ((inv_lt_inv₀ (by positivity) hd).mpr (by linarith))) 0))
end curve
lemma kernel_add (d s t:ℝ):
  kernel d s=kernel d t*Real.exp ((t-s)/d):=by
 rw [kernel,kernel,div_mul_eq_mul_div,← Real.exp_add]; ring_nf
namespace earnings
lemma raised (hx:Ready e g x) (a:Mat B A K) (z:Band m B) (d t:ℝ):
  earnings e g d (raise t x) a z=Real.exp (t/d)*earnings e g d x a z:=by
 unfold earnings curve
 rw [← integral_const_mul]
 conv_rhs => rw [← integral_add_right_eq_self _ t]
 apply integral_congr_ae
 exact .of_forall fun s => by
  dsimp only
  rw [hx.raise_raise,kernel_add d s (s+t),add_sub_cancel_left]; ring
lemma continuous (hx:Ready e g x) (hz:Ready e g z) (ha:m.Limited a) (hd:0<d):
  ContinuousAt (fun t => earnings e g t x a z) d:=by
 let F:=curve e g x a z
 let L t s:=Real.exp (-s/t)*F s
 have eq t s (h:0<t):L t s=t^2*(kernel t s*F s):=by
  unfold L kernel; field_simp
 have i t (h:0<t):Integrable (L t):=by
  rw [show L t=_ from funext (fun s => eq t s h)]
  exact (curve.integrable hx hz ha h).const_mul _
 refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
  (((i (d/2) (by positivity)).add (i (d+d) (by positivity))).div_const ((d/2)^2)) ?_
 · exact (lt_mem_nhds hd).mono fun _ h => (curve.integrable hx hz ha h).aestronglyMeasurable
 · filter_upwards [Icc_mem_nhds (half_lt_self hd) (show d<d+d by linarith)] with t ht
   have ht0:=(half_pos hd).trans_le ht.1
   refine .of_forall fun s => ?_
   change ‖kernel t s*F s‖ ≤ (L (d/2) s+L (d+d) s)/(d/2)^2
   have hf:0≤F s:=curve.nonneg hx hz ha s
   rw [Real.norm_of_nonneg (mul_nonneg (kernel_nonneg ..) hf),kernel,div_mul_eq_mul_div]
   unfold L
   rw [← add_mul]
   gcongr
   · rcases le_total 0 (-s) with h|h
     · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_left h (half_pos hd) ht.1)) (by positivity)
     · exact le_add_of_nonneg_of_le (by positivity)
        (Real.exp_le_exp.mpr ((div_le_div_iff₀ ht0 (by positivity)).mpr
          (mul_le_mul_of_nonpos_left ht.2 h)))
   · exact ht.1
 · exact .of_forall fun s => by
    exact (((tendsto_const_nhds.div tendsto_id hd.ne').rexp).div
     (tendsto_id.pow 2) (by positivity)).mul_const _
lemma out (x:Band m A) (a:Mat B C K) (p:Mat C A K) (z:Band m B):
  earnings e g d x ((Mat.mm a p)) z=earnings e g d (push p x) a z:=by
 simp only [earnings,curve,gain, ← push_push,push_raise]
end earnings
lemma kernel_mgf {d:ℝ} (hd:0<d) (t:ℝ):
  ∫ s,kernel d s*(t - -s)⁺ = Real.exp (t/d):=by
 have h:=Real.integral_rpow_mul_exp_neg_mul_Ioi
  (show (0:ℝ)<1+1 by norm_num) (inv_pos.mpr hd)
 rw [Real.Gamma_add_one (by norm_num),Real.Gamma_one] at h
 norm_num at h
 rw [← integral_add_left_eq_self _ (-t),
  ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Ioi 0)]
 · simp
   calc
    _ = ∫ s in Set.Ioi 0,(Real.exp (t/d)/d^2)*(s*Real.exp (-(d⁻¹*s))):=
     setIntegral_congr_fun measurableSet_Ioi (fun s hs => by
      rw [kernel,show -(-t+s)/d=t/d+ -(d⁻¹*s) by ring,Real.exp_add,
       posPart_of_nonneg (le_of_lt hs)]
      ring)
    _=_:=by rw [integral_const_mul,h,div_mul_cancel₀ _ (by positivity)]
 · intro s hs
   simp [show s≤0 from le_of_not_gt hs]
lemma mgf_transfer_of (μ:Measure ℝ) [SFinite μ]
  (pay:ℝ → ℝ → ℝ) (hp:Continuous (Function.uncurry pay)) (hp₀ : ∀ s t,0≤pay s t)
  (moment:ℝ → ℝ) (k : ∀ t, ∫ s,kernel d s*pay s t=moment t)
  (f:ℝ → ℝ) (hf:Integrable (fun s => kernel d s*f s))
  (he : ∀ s:ℝ,Integrable (fun t => pay s t) μ ∧
   ∫ t,pay s t ∂μ=f s):
  Integrable (fun t => moment t) μ ∧
   ∫ t,moment t ∂μ = ∫ s,kernel d s*f s:=by
 let F s t:=kernel d s*pay s t
 have hn s t : ‖F s t‖ = F s t:=
  Real.norm_of_nonneg (mul_nonneg (kernel_nonneg ..) (hp₀ s t))
 have eq s : ∫ t,F s t ∂μ=kernel d s*f s:=by
  rw [← (he s).2, ← integral_const_mul]
 have hi:Integrable (Function.uncurry F) (volume.prod μ):=by
  rw [integrable_prod_iff]
  · constructor
    · exact .of_forall fun s => (he s).1.const_mul (kernel d s)
    · simpa only [Function.uncurry,hn,eq]
  · unfold F Function.uncurry
    exact ((continuous_kernel _ |>.comp continuous_fst).mul hp).aestronglyMeasurable
 simp_rw [← k]
 refine ⟨hi.integral_prod_right,?_⟩
 rw [← integral_integral_swap hi]
 simp_rw [eq]
lemma mgf_transfer (hd:0<d) (μ:Measure ℝ) [SFinite μ]
  (f:ℝ → ℝ) (hf:Integrable (fun s => kernel d s*f s))
  (he : ∀ s:ℝ,Integrable (fun t => (t - -s)⁺) μ ∧
   ∫ t,(t - -s)⁺ ∂μ=f s):
  Integrable (fun t => Real.exp (t/d)) μ ∧
   ∫ t,Real.exp (t/d) ∂μ = ∫ s,kernel d s*f s:=by
 exact mgf_transfer_of μ _ (by unfold Function.uncurry; fun_prop) (fun _ _ => posPart_nonneg _)
  _ (kernel_mgf hd) f hf he
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Topology Filter
open scoped Classical
variable {J K:Type} [NormedField K] {A B:Shape J}
namespace Setup
variable (s:Setup J K)
def place (j:J) (p:Base):Point:=Base.place (s.L j•p)
lemma dist_place (j) (x y):
  dist (s.place j x) (s.place j y)=s.L j*dist x y:=by
 unfold place Base.place
 rw [Space.isometry_ofBase.dist_eq,dist_smul₀,Real.norm_of_nonneg (s.L_pos j).le]
lemma place_zero (j):s.place j 0=0:=by rw [place,smul_zero]; rfl
def base (j:J):TF Base K:=
 ((s.p j).pull (s.place j)).scale (s.L j)⁻¹ (inv_pos.mpr (s.L_pos j))
lemma real_base (j):(s.base j).Realizes:=by
 intro x y
 rw [base,TF.scale_dist,TF.pull_dist,s.realizes j,s.dist_place,
  inv_mul_cancel_left₀ (s.L_pos j).ne']
lemma temp_base (j):(s.base j).AtTemp (s.L j*s.t j):=by
 intro r hr
 rw [base,TF.scale_logVal,TF.pull_logVal,LogVal.scale_apply,s.temp _ r hr]
 rw [wbScale_coe]
 congr 1
 simp only [div_eq_mul_inv,mul_inv_rev]; ring
lemma large_base (j):(s.base j).Large:=by
 obtain ⟨f,h,g⟩:=s.large j
 refine ⟨f,fun i => ?_,fun i k e => ?_⟩
 · simpa [base] using wbScale_mono (inv_pos.mpr (s.L_pos j)).le (h i)
 · simp [base,g i k e]
lemma temp_pos (j):0<s.L j*s.t j:=mul_pos (s.L_pos j) (s.t_pos j)
lemma issue_base (j) (c:ℝ) : ∃ k,(s.base j).logVal k = ↑c:=by
 obtain ⟨k,hk⟩:=s.norm_surj (Real.exp_pos (c*(s.L j*s.t j))).le
 refine ⟨k, ?_⟩
 have h:k≠0:=norm_pos_iff.mp (by rw [hk]; exact Real.exp_pos _)
 rw [s.temp_base _ _ h,hk,Real.log_exp,mul_div_cancel_right₀ _ (s.temp_pos j).ne']
variable {Λ:Type}
def printFac (j:J):Factor Base K Λ →* Factor Point K Λ:=
 (Factor.map (s.place j)).comp (Factor.scale (s.L j))
lemma price_printFac [Finite Λ] (j) (x:Factor Base K Λ):
  (s.printFac j x).price (s.p j)/(s.L j:EReal)=x.price (s.base j):=by
 rw [div_eq_mul_inv,mul_comm,← EReal.coe_inv,printFac,MonoidHom.comp_apply,
  Factor.price_map,← Factor.price_scale _ _ (inv_pos.mpr (s.L_pos j)),
  Factor.scale_scale,inv_mul_cancel₀ (s.L_pos j).ne',Factor.scale_one]
 rfl
lemma offset_print (d:ℝ) (j) (x:Factor Base K Λ):
  Factor.map (s.offset d j) (s.printFac j x) =
   s.printFac j (Factor.map (· + pos (rev s.e) d) x):=by
 simp only [printFac,MonoidHom.comp_apply,Factor.scale_map,Factor.map_map]
 congr 2
 funext p
 rw [offset,place,place,pos_rev,smul_add,smul_neg,pos,smul_smul,neg_smul]
 rfl
abbrev Sample (_:Setup J K):=J×Leaf.Sample Base K
abbrev hub:Hub s.Sample K where
 u:=s.u.bind (fun j => (Leaf.net Base K).map (Prod.mk j))
 p i:=s.base i.1
 real_dist i:=s.real_base i.1
 large i:=s.large_base i.1
 issue i c:=(s.issue_base i.1 c).choose
 log_issue i c:=(s.issue_base i.1 c).choose_spec
instance:Nonempty s.Sample:=(eventually_mem_set.mpr (univ_mem (f:=s.hub.u.toFilter))).exists.nonempty
def first (i:s.Sample):J:=i.1
lemma ev_hub {P:s.Sample → Prop}:
  (∀ᶠ i in s.hub.u,P i) ↔ ∀ᶠ j in s.u, ∀ᶠ t in Leaf.net Base K,P (j,t):=Iff.rfl
lemma map_first:s.hub.u.toFilter.map s.first=s.u:=by
 ext
 rw [mem_map,← eventually_mem_set,s.ev_hub]
 simp [first]
lemma outer:Tendsto s.first s.hub.u s.u:=s.map_first.le
lemma nested {T:Type*} [TopologicalSpace T] {f:s.Sample → T} {g:J → T} {x:T}
  (h:Tendsto g s.u (𝓝 x))
  (k : ∀ᶠ j in s.u,Tendsto (fun t => f (j,t)) (Leaf.net Base K) (𝓝 (g j))):
  Tendsto f s.hub.u (𝓝 x):=by
 intro U hU
 apply s.ev_hub.mpr
 filter_upwards [h (eventually_eventually_nhds.mpr hU),k] with j hj kj
 exact kj hj
structure Ticket (A:Shape J) where
 page (j:J):Leaf Base K (A j)
 close (ε:ℝ) (he:0<ε) : ∀ᶠ j in s.u,(page j).L.fmt.On (tube {0} ε)
 cut (i:s.Sample):Leaf Base K (A i.1)
 capture (j):Leaf.Captures (Leaf.net Base K).toFilter (page j) (fun t => cut (j,t))
 ft (i):Fintype (cut i).col
 payment (i):(cut i).col → K
 funded (i):Leaf.Fund (s.hub.p i).logVal (cut i) (payment i)
namespace Ticket
variable {s} (X:s.Ticket A)
def Prints (x:Scroll A K):Prop:=
 ∀ᶠ j in s.u,s.printFac j (X.page j).fac=x j
private lemma pages {x:Scroll A K} (h:s.Near x):
  ∃ P : ∀ j,Leaf Base K (A j),
   (∀ ε>0, ∀ᶠ j in s.u,(P j).L.fmt.On (tube {0} ε)) ∧
   (∀ᶠ j in s.u,s.printFac j (P j).fac=x j):=by
 choose L hL e using fun j => Leaf.exists_leaf (x j).on_support
 let g j (p:Point):=(s.L j)⁻¹•p.fst
 have eg j p:s.place j (g j (Base.place p))=Base.place p:=by
  rw [place]
  exact congrArg _ (smul_inv_smul₀ (s.L_pos j).ne' p)
 refine ⟨fun j => ((L j).map (g j)).scale (s.L j)⁻¹, ?_, ?_⟩
 · intro ε he
   filter_upwards [h ε he] with j hj
   apply (hL j).map
   intro p hp
   obtain ⟨⟨q,rfl⟩,d⟩:=hj hp
   refine ⟨0,rfl,?_⟩
   rw [← mul_le_mul_iff_right₀ (s.L_pos j), ← s.dist_place,eg,s.place_zero,mul_comm]
   exact d
 · filter_upwards [h 1 one_pos] with j hj
   rw [Leaf.fac_scale,Leaf.fac_map,e,printFac,MonoidHom.comp_apply,Factor.scale_scale,
    mul_inv_cancel₀ (s.L_pos j).ne',Factor.scale_one,Factor.map_map]
   refine (hj.map_eq (g:=id) ?_).trans (Factor.map_id _)
   rintro _ ⟨⟨p,rfl⟩,-⟩
   exact eg ..
lemma exists_prints {x:Scroll A K} (h:s.Near x):
  ∃ X:s.Ticket A,X.Prints x:=by
 obtain ⟨P,hp,e⟩:=pages h
 choose c hc using fun j => (P j).exists_capture
 let C (i:s.Sample):=c i.1 i.2
 have hfin (i):Finite (C i).col:=(hc i.1).finite i.2
 choose r hr using fun i => (C i).exists_fund _ _ (s.hub.log_issue i)
 exact ⟨⟨P,hp,C,hc,fun _ => Fintype.ofFinite _,r,hr⟩,e⟩
abbrev shape:Shape s.Sample:=
 @Shape.mk _ (fun i => (X.cut i).col) X.ft
abbrev deck:Deck Base X.shape:=
 Deck.full (fun i => (X.cut i).L.fmt)
abbrev col:Col s.hub X.shape where
 deck:=X.deck
 inhabited_env i:=(X.cut i).ne
 near:=fun ε he => s.ev_hub.mpr ((X.close ε he).mono fun j hj =>
  .of_forall fun t => (X.capture j).on hj t)
 plain:=s.hub.plain_full (A:=X.shape) (fun i => (X.cut i).L.fmt)
def mat:Mat (A.pull s.first) X.shape K:=
 fun i => Matrix.of (fun a b => (X.cut i).a a b*X.payment i b)
def plane:Plane s.hub (A.pull s.first):=Plane.span X.col X.mat
variable {x:Scroll A K}
def act (m:Mat B A K):s.Ticket B where
 page j:=(X.page j).act (m j)
 close:=X.close
 cut i:=(X.cut i).act (m i.1)
 capture j:=(X.capture j).act _
 ft:=X.ft
 payment:=X.payment
 funded i:=(X.funded i).act _
lemma plane_act (m:Mat B A K):
  (X.act m).plane=Plane.act (m.pull s.first) X.plane:=by
 rw [plane,plane,Plane.act_span]
 change Plane.span X.col (X.act m).mat=_
 congr 1
 apply Mat.ext; intro i a b
 change (∑ z,_*_)*X.payment i b = ∑ z,_*(_*_)
 rw [Finset.sum_mul]
 exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
lemma Prints.act {X:s.Ticket A} (h:X.Prints x) (m:Mat B A K):
  (X.act m).Prints (x.act m):=by
 filter_upwards [h] with j hj
 change s.printFac j ((X.page j).act _).fac=_
 rw [Scroll.act_apply, ← hj,Leaf.fac_act,printFac,MonoidHom.comp_apply,
  Factor.scale_matmul,Factor.map_matmul]; rfl
def shift (c:ℝ):s.Ticket A where
 page j:=(X.page j).shift c
 close:=X.close
 cut i:=(X.cut i).shift c
 capture j:=(X.capture j).shift _
 ft:=X.ft
 payment i a:=X.payment i a*s.hub.cash c i
 funded i:=(X.funded i).shift (s.hub.pays_cash c i)
lemma plane_shift (c:ℝ):
  (X.shift c).plane=Plane.shift c X.plane:=by
 rw [plane,plane,Plane.shift_span]
 change Plane.span X.col (X.shift c).mat=_
 congr 1
 apply Mat.ext; intro i a b
 exact (mul_assoc _ _ (s.hub.cash c i)).symm.trans (mul_comm ..)
lemma Prints.shift {X:s.Ticket A} (h:X.Prints x) (c:ℝ):
  (X.shift c).Prints (x.shift (fun j => s.L j*c)):=by
 filter_upwards [h] with j hj
 change s.printFac j ((X.page j).shift _).fac=_
 rw [Scroll.shift_apply,Leaf.fac_shift,map_mul,hj]
 simp [printFac]
def tensor (Y:s.Ticket B):s.Ticket (A*B) where
 page j:=(X.page j).tensor (Y.page j)
 close ε he:=((X.close ε he).and (Y.close ε he)).mono fun _ hj => hj.1.prod hj.2
 cut i:=(X.cut i).tensor (Y.cut i)
 capture j:=(X.capture j).tensor (Y.capture j)
 ft:=(X.shape*Y.shape).finite
 payment i a:=X.payment i a.1*Y.payment i a.2
 funded i:=(X.funded i).tensor (Y.funded i)
lemma plane_tensor (Y:s.Ticket B):
  (X.tensor Y).plane=X.plane.ten Y.plane:=by
 rw [plane,plane,plane,Plane.ten_span]
 change Plane.span (X.col.prod Y.col) (X.tensor Y).mat=_
 congr 1
 apply Mat.ext; intro i a b
 exact mul_mul_mul_comm ..
lemma Prints.tensor {X:s.Ticket A} {Y:s.Ticket B} {y:Scroll B K}
  (h:X.Prints x) (k:Y.Prints y):
  (X.tensor Y).Prints (x.tensor y):=by
 filter_upwards [h,k] with j hj kj
 change s.printFac j ((X.page j).tensor _).fac=_
 rw [Scroll.tensor_apply,Leaf.fac_tensor,map_mul, ← hj, ← kj]
 simp [printFac,Factor.pull_map,Factor.pull_scale]
variable (Y:s.Ticket A)
private def sticker (p:Base):s.Sample → WithBot ℝ:=
 X.deck.cost (Y.deck.atPos p) s.hub.p ((Mat.mm X.mat.tr Y.mat))
private lemma sticker_eq (p:Base) (i):
  wbIncl (X.sticker Y p i) =
   (((X.cut i).prod ((Y.cut i).map (· + p))).fac.price (s.hub.p i)):=by
 have xin:=X.ft i
 have yin:=Y.ft i
 have:Finite ((X.cut i).prod ((Y.cut i).map (· + p))).col:=
  inferInstanceAs (Finite ((X.cut i).col×(Y.cut i).col))
 rw [((X.funded i).prod ((Y.funded i).map (· + p))).price]
 have e:Y.deck.atPos p=Deck.full (fun i => ((Y.cut i).map (· + p)).L.fmt):=rfl
 rw [sticker,e,deck,Deck.cost,Deck.tensor,Deck.pad_full]
 congr 1
 refine congrArg (fun a => (s.hub.p i).on _ a) ?_
 funext z
 rw [Mat.mm_apply,Matrix.mul_apply,Finset.sum_mul]
 exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
variable {X Y} {y:Scroll A K}
private lemma sample_lim (h:X.Prints x) (k:Y.Prints y) (d):
  Tendsto (fun i => wbIncl (X.sticker Y (pos (rev s.e) d) i + ↑(-tariff A.card d i.1)))
   s.hub.u (𝓝 (s.quote y x d)):=by
 apply s.nested (s.tendsto_quote ..)
 filter_upwards [h,k] with j hj kj
 rw [bill,test, ← hj, ← kj,s.offset_print,mul_comm (s.printFac j _),← map_mul,s.price_printFac]
 simp only [wbIncl_add,sticker_eq,wbIncl_coe]
 have hp:=((X.capture j).prod ((Y.capture j).map (· + pos (rev s.e) d))).price (s.base j)
 rw [sub_eq_add_neg,← EReal.coe_neg]
 exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _))
  (.inr (EReal.coe_ne_top _))).tendsto.comp
  (hp.prodMk_nhds (tendsto_const_nhds (x:=((-tariff A.card d j:ℝ):EReal))))
private lemma log_fire {d:ℝ} (hd:0<d) (a):
  (d:EReal)*ENNReal.log (fire d a)=wbIncl a:=by
 induction a with
 | bot => rw [fire_bot,ENNReal.log_zero,EReal.coe_mul_bot_of_pos hd,wbIncl_bot]
 | coe a =>
   rw [fire_coe,ENNReal.log_ofReal,ite_eq_right (Real.exp_pos _).not_ge,
    Real.log_exp,← EReal.coe_mul,mul_div_cancel₀ _ hd.ne',wbIncl_coe]
lemma Prints.quote (h:X.Prints x) (k:Y.Prints y) {d} (hd:0<d):
  s.quote y x d=(d:EReal)*ENNReal.log
   (rate (rev s.e) (A.pull s.first).card d X.plane Y.plane):=by
 have ht:=weight_lim s.hub.u d (fun i => tariff A.card d i.1)
  (X.sticker Y (pos (rev s.e) d))
 have hg:=EReal.Tendsto.mul (tendsto_const_nhds (x:=(d:EReal)))
  ((ENNReal.continuous_log.tendsto _).comp ht) (by simp [hd.ne']) (by simp [hd.ne'])
  (by simp) (by simp)
 rw [plane,plane,rate_span hd]
 exact tendsto_nhds_unique (sample_lim h k d) (hg.congr (fun _ => log_fire hd _))
end Ticket
end Setup
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
abbrev Label (r:Round ι) (i:WithBot ι):=Fin (r.A i)
structure Span where
 lo:ℝ
 hi:ℝ
def Span.len (S:Span):=S.hi-S.lo
instance:LE Span where
 le S T:=T.lo≤S.lo∧S.hi≤T.hi
instance:Min Span where
 min S T:=⟨max S.lo T.lo,min S.hi T.hi⟩
def strip (r:Round ι) (b:r.Bin) (c:r.Cell):Span:=
 ⟨r.center b c-1/2,r.center b c+1/2⟩
def window (r:Round ι) (b:r.Bin):Span:=
 ⟨r.mid b-(1-r.ε)/2,r.mid b+(1-r.ε)/2⟩
def mini (s:Stage r) (a:Entry r):Span:=
 ⟨(window r a.bin).lo*(a.width/s.ℓ),
  (window r a.bin).hi*(a.width/s.ℓ)⟩
def right (r:Round ι):Span:=⟨r.ε/2,1⟩
def probeDepth (s:Stage r) (i:WithBot ι) (a:Entry r) (t:Fin (seats r)):ℝ:=
 a.depth i t/s.depth i
def Aligned (n:ℕ) (x:ℝ) := ∃ z:ℤ,(z:ℝ)=x*n
def AlignedSpan (n:ℕ) (S:Span):=Aligned n S.lo∧Aligned n S.hi
structure Mesh [LinearOrder ι] [Fintype ι] (r:Round ι) where
 ok:r.Ok
 slack:r.slack≤1
 n:ℕ
 large:r.k≤n
 align:Aligned n r.ε
 probe_aligned (s:Stage r) (i) (a) (t):Aligned n (probeDepth s i a t)
 right_aligned:AlignedSpan n (right r)
 strip_aligned (b c):AlignedSpan n (strip r b c)
 window_aligned (b):AlignedSpan n (window r b)
 mini_aligned (s:Stage r) (a):AlignedSpan n (mini s a)
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r)
instance:NeZero M.n:=⟨(r.k_pos.trans_le M.large).ne'⟩
def step:ℝ:=1/M.n
def columns (i:WithBot ι):ℕ:=
 WithBot.recBotCoe (2*M.n) (fun _ ↦ 1) i
instance (i:WithBot ι):NeZero (M.columns i):=by
 cases i with
 | bot => exact inferInstanceAs (NeZero (2*M.n))
 | coe i => exact inferInstanceAs (NeZero 1)
abbrev Col (i:WithBot ι):=Fin (M.columns i)
abbrev Age:=Fin M.n
abbrev Ages:=WithBot ι → M.Age
abbrev Pixel:=M.Ages×M.Col ⊥
abbrev Site (i:WithBot ι):=M.Col i×M.Age
instance (i:ι):Unique (M.Col i):=inferInstanceAs (Unique (Fin 1))
def lower (a:M.Age):ℝ:=a*M.step
def upper (a:M.Age):ℝ:=M.lower a+M.step
def slot (c:M.Col ⊥):Span:=
 let L:=c*M.step-1
 ⟨L,L+M.step⟩
def site (x:M.Pixel) (i:WithBot ι):M.Site i:=
 ⟨WithBot.recBotCoe x.2 (fun _ ↦ default) i,x.1 i⟩
def ξ (x:M.Ages):ℝ:=
 max (1 - ∑ i,M.upper (x i)) 0
def μ:ℝ:=𝔼 x:M.Ages,M.ξ x
def ν:ℝ:=𝔼 x:M.Ages,(M.ξ x)^2
def cols (i:WithBot ι) (S:Span):Finset (M.Col i):=
 WithBot.recBotCoe
  {c | M.slot c≤S} (fun _ ↦ univ) i
def young (y:ℝ):Finset M.Age:={a | M.upper a≤y}
def initial (i:WithBot ι):Finset (M.Site i):=univ ×ˢ M.young r.ε
def central (i:WithBot ι) (b:r.Bin):Finset (M.Site i):=
 M.cols i (window r b) ×ˢ (M.young r.ε)ᶜ
def fresh (i:WithBot ι) (b:r.Bin) (y:ℝ):Finset (M.Site i):=
 M.cols i (window r b) ×ˢ M.young y
def pilot:Finset (M.Site ⊥):=
 M.cols ⊥ (right r) ×ˢ M.young r.ε
def probe (s:Stage r) (i:WithBot ι) (a:Entry r) (t:Fin (seats r)):Finset (M.Site i):=
 M.cols i (mini s a) ×ˢ M.young (probeDepth s i a t)
def Band (b:r.Bin) (c:r.Cell) (x:M.Pixel):Prop:=
 x.2∈M.cols ⊥ (strip r b c)
def Pilot (x:M.Pixel):Prop:=M.site x ⊥∈M.pilot
def Central (b:r.Bin) (x:M.Pixel):Prop:=
 ∀ i,M.site x i∈M.central i b
def Active (b:r.Bin) (x:M.Pixel) (i:WithBot ι):Prop:=
 ∀ l < i, M.site x l ∈ M.central l b
structure Scheme (s:Stage r) where
 pick:WithBot ι → M.Ages → r.Bin → Entry r
 small (i y j):(pick i y j).time<s.turn i
 predict (i) {y z} : (∀ l < i, y l = z l) → pick i y = pick i z
def Probe (s:Stage r) (P:M.Scheme s) (b:r.Bin) (i:WithBot ι)
  (c:Chair r) (x:M.Pixel):Prop:=
 M.Active b x i∧M.site x i∈M.probe s i (P.pick i x.1 c.1) c.2
variable (s:Stage r)
def area (i:WithBot ι):ℝ:=
 (if i=⊥ then M.step else 1)*M.step*s.v i
def vol:ℝ := ∏ i,M.area s i
def m:ℝ:=s.V*M.μ
def σ:ℝ := √(s.V*M.ν)
def slope:ℝ:=M.m s/M.σ s
def glow:ℝ:=
 𝔼 x:M.Ages,if x ⊥∈M.young r.ε then (M.ξ x)^2 else 0
def gain:ℝ:=(s.T*s.V/M.σ s)*M.glow
def power (P:M.Scheme s) (b:r.Bin) (i:WithBot ι) (c:Chair r):ℝ:=
 𝔼 x:M.Pixel,if M.Probe s P b i c x then (M.ξ x.1)^2 else 0
def game (P:M.Scheme s) (i:WithBot ι):Game r.k where
 seats _:=seats r
 price c:=s.T^2*M.power s P 0 i c/M.ν
class Sharp:Prop where
 mean (s:Stage r):M.m s∈Set.Icc ((1-r.ε)*s.m) s.m
 square (s:Stage r):(M.σ s)^2∈Set.Icc ((1-r.ε)*s.σ^2) (s.σ^2)
end Mesh
open Filter
lemma eventually_aligned {x:ℝ} (hx:InRat x):
  ∀ᶠ n:ℕ in atTop,Aligned n.factorial x:=by
 obtain ⟨q,rfl⟩:=hx
 filter_upwards [eventually_ge_atTop q.den] with n hn
 obtain ⟨k,hk⟩:=Nat.dvd_factorial q.den_pos hn
 refine ⟨q.num*k, ?_⟩
 rw [hk]
 push_cast
 rw [← mul_assoc,show (q:ℝ)*q.den=(q.num:ℝ) by exact_mod_cast q.mul_den_eq_num]
lemma mesh_exists [LinearOrder ι] [Fintype ι] (ok:r.Ok) (slack:r.slack≤1) (n:ℕ):
  ∃ M:Mesh r,n≤M.n:=by
 have two:InRat 2 := .ofNat _
 have whalf:InRat ((1-r.ε)/2) := .div (.sub .one r.ε_rat) two
 have wl (b):InRat (window r b).lo := .sub (r.mid_rat b) whalf
 have wh (b):InRat (window r b).hi := .add (r.mid_rat b) whalf
 have hp : ∀ᶠ m:ℕ in atTop, ∀ s:Stage r, ∀ i a t,Aligned m.factorial (probeDepth s i a t):=by
  simp only [eventually_all]
  exact fun s i a t ↦ eventually_aligned (.div (a.depth_rat i t) (r.depth_rat i _))
 have hr : ∀ᶠ m:ℕ in atTop,AlignedSpan m.factorial (right r):=
  (eventually_aligned (r.ε_rat.div two)).and (eventually_aligned .one)
 have hs : ∀ᶠ m:ℕ in atTop, ∀ b c,AlignedSpan m.factorial (strip r b c):=by
  simp only [eventually_all]
  exact fun b c ↦ (eventually_aligned ((r.center_rat b c).sub (.div .one two))).and
   (eventually_aligned ((r.center_rat b c).add (.div .one two)))
 have hw : ∀ᶠ m:ℕ in atTop, ∀ b,AlignedSpan m.factorial (window r b):=
  eventually_all.mpr fun b ↦ (eventually_aligned (wl b)).and (eventually_aligned (wh b))
 have hm : ∀ᶠ m:ℕ in atTop, ∀ s:Stage r, ∀ a,AlignedSpan m.factorial (mini s a):=by
  simp only [eventually_all]
  intro s a
  have hr:InRat (a.width/s.ℓ):=
   .div (r.sweep_rat _) (r.sweep_rat _)
  exact (eventually_aligned ((wl _).mul hr)).and (eventually_aligned ((wh _).mul hr))
 obtain ⟨m,hmn,hk,hε,hp,hr,hs,hw,hm⟩:=((eventually_ge_atTop n).and
  ((eventually_ge_atTop r.k).and ((eventually_aligned r.ε_rat).and
   (hp.and (hr.and (hs.and (hw.and hm))))))).exists
 exact ⟨⟨ok,slack,m.factorial,hk.trans m.self_le_factorial,hε,hp,hr,hs,hw,hm⟩,
  hmn.trans m.self_le_factorial⟩
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
def FACT (r:Round ι):ℝ:=(r.D+2).factorial
lemma slack_eq (r:Round ι):r.slack=10000*FACT r^2*r.ε:=rfl
lemma D_fact (r:Round ι):(r.D:ℝ)+2≤FACT r:=by
 unfold FACT
 exact_mod_cast Nat.self_le_factorial (r.D+2)
lemma one_fact (r:Round ι):(1:ℝ)≤FACT r:=
 le_trans (by linarith) (D_fact r)
lemma fac_le (r:Round ι):((r.D+1).factorial:ℝ)≤FACT r:=by
 unfold FACT
 exact_mod_cast Nat.factorial_le (show r.D+1≤r.D+2 by omega)
lemma big_slack (r:Round ι):10000*r.ε≤r.slack:=by
 rw [slack_eq]
 gcongr
 · exact r.ε_pos.le
 · exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (one_fact r))
def ind (P:Prop):ℝ:=if P then 1 else 0
lemma ind_yes {P:Prop} (h:P):ind P=1:=ite_eq_left h
lemma ind_no {P:Prop} (h : ¬P):ind P=0:=ite_eq_right h
lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
lemma ind_le (P:Prop):ind P≤1:=by unfold ind; split <;> norm_num
lemma ind_and (P Q:Prop):ind (P∧Q)=ind P*ind Q:=by
 by_cases h:P <;> simp [ind,h]
lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
 by_cases hp:P
 · rw [ind_yes hp,ind_yes (h hp)]
 · rw [ind_no hp]; exact ind_nonneg _
section
variable {α β:Type} [Fintype α] [Fintype β]
lemma e_prod (f:α×β → ℝ):
  𝔼 x,f x=𝔼 a,𝔼 b,f (a,b):=by
 simpa only [univ_product_univ] using expect_product univ univ f
lemma e_ind (s:Finset α):𝔼 x,ind (x∈s)=(s.card:ℝ)/Fintype.card α:=by
 have h (i:α):ind (i∈s)=if i∈s then 1 else 0:=by by_cases hi:i∈s <;> simp [hi,ind]
 simp only [h]
 rw [expect_eq_sum_div_card, ← sum_filter (· ∈ s) (fun _ ↦ (1:ℝ))]
 simp
lemma e_resample [Nonempty β] (f:α → ℝ)
  (get:α → β) (plug:α → β → α)
  (h : ∀ a b,plug (plug a b) (get a)=a∧get (plug a b)=b):
  𝔼 a,𝔼 b,f (plug a b)=𝔼 a,f a:=by
 let g (x:α×β):=(plug x.1 x.2,get x.1)
 have hg:Function.Involutive g:=fun x ↦ Prod.ext (h x.1 x.2).1 (h x.1 x.2).2
 have:𝔼 x:α×β,f (plug x.1 x.2)=𝔼 x:α×β,f x.1:=
  Fintype.expect_equiv hg.toPerm _ _ (fun _ ↦ rfl)
 simpa only [e_prod,Fintype.expect_const] using this
end
lemma e_update {α:Type} [DecidableEq α] [Fintype α]
  {β:α → Type} [∀ i,Fintype (β i)] [∀ i,Nonempty (β i)]
  (f:((i:α) → β i) → ℝ) (i:α):
  𝔼 x,𝔼 y,f (Function.update x i y)=𝔼 x,f x:=
 e_resample f (· i) _ (by simp)
lemma card_ax [Fintype ι] (r:Round ι):Fintype.card (WithBot ι)=r.D:=by
 rw [Round.D,Nat.card_eq_fintype_card]
 exact Fintype.card_option
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r) (s:Stage r)
include M in
lemma ε_bound:r.ε≤1/10000:=by linarith [(big_slack r).trans M.slack]
lemma n_pos:(0:ℝ)<M.n:=Nat.cast_pos.mpr (NeZero.pos _)
lemma step_pos:0<M.step:=one_div_pos.mpr M.n_pos
lemma step_le:M.step≤r.ε:=
 one_div_le_one_div_of_le (by exact_mod_cast r.k_pos) (by exact_mod_cast M.large)
lemma step_mul:M.step*M.n=1:=by
 rw [step,one_div,inv_mul_cancel₀ M.n_pos.ne']
lemma area_pos (i):0<M.area s i:=
 mul_pos (mul_pos (by split; exact M.step_pos; exact zero_lt_one) M.step_pos) (M.ok.v_pos s i)
lemma lower_nonneg (a):0≤M.lower a:=mul_nonneg (by positivity) M.step_pos.le
lemma lower_lt (a):M.lower a<M.upper a:=lt_add_of_pos_right _ M.step_pos
lemma upper_pos (a):0<M.upper a:=(M.lower_nonneg a).trans_lt (M.lower_lt a)
lemma upper_le (a):M.upper a≤1:=by
 rw [upper,lower, ← add_one_mul]
 exact (mul_le_mul_of_nonneg_right
  (show (a.val:ℝ)+1≤M.n by exact_mod_cast a.isLt) M.step_pos.le).trans
   (by rw [mul_comm,M.step_mul])
lemma upper_le_lower {a b} (h:a<b):M.upper a≤M.lower b:=by
 rw [upper,lower, ← add_one_mul]
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show a.val<b.val from h)) M.step_pos.le
lemma upper_mono:StrictMono M.upper:=
 fun _ _ h ↦ (M.upper_le_lower h).trans_lt (M.lower_lt _)
lemma ξ_nonneg (x):0≤M.ξ x:=le_max_right ..
lemma ξ_le (x):M.ξ x≤1:=
 max_le (sub_le_self _ (sum_nonneg fun _ _ ↦ (M.upper_pos _).le)) zero_le_one
lemma ν_nonneg:0≤M.ν:=by
 rw [ν]
 exact expect_nonneg (fun _ _ ↦ sq_nonneg _)
lemma σ_sq:(M.σ s)^2=s.V*M.ν:=by
 rw [σ,Real.sq_sqrt (mul_nonneg (M.ok.V_pos s).le M.ν_nonneg)]
lemma area_bot:M.area s ⊥=M.step*M.step*s.v ⊥:=by simp [area]
lemma area_coe (i:ι):M.area s i=M.step*s.v i:=by simp [area]
lemma card_age:Fintype.card M.Age=M.n:=Fintype.card_fin _
lemma card_col:Fintype.card (M.Col ⊥)=2*M.n:=Fintype.card_fin _
lemma card_ages:Fintype.card M.Ages=M.n^r.D:=by
 unfold Ages
 rw [Fintype.card_fun,M.card_age,card_ax r]
lemma card_pixel:Fintype.card M.Pixel=2*M.n^(r.D+1):=by
 unfold Pixel
 rw [Fintype.card_prod,M.card_ages,M.card_col,pow_succ]
 ring
lemma vol_eq:M.vol s=s.V*M.step^(r.D+1):=by
 rw [vol,Stage.V]
 simp only [area,prod_mul_distrib,prod_ite_eq',prod_const,card_univ,card_ax r,mem_univ,
  ↓reduceIte,pow_succ]
 ring
lemma vol_mul:M.vol s*Fintype.card M.Pixel=2*s.V:=by
 rw [M.vol_eq,M.card_pixel]
 push_cast
 calc
  _=2*s.V*(M.step*M.n)^(r.D+1):=by rw [mul_pow]; ring
  _=_:=by rw [M.step_mul,one_pow,mul_one]
lemma vol_sum (f:M.Pixel → ℝ):
  M.vol s * ∑ x,f x=2*s.V*𝔼 x,f x:=by
 rw [← M.vol_mul,mul_assoc,expect_eq_sum_div_card,card_univ,
   mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
def areaAll (s:Stage r) (i:WithBot ι):=(if i=⊥ then (2:ℝ) else 1)*s.v i
lemma area_mul (i):
  M.area s i*Fintype.card (M.Site i)=areaAll s i:=by
 unfold areaAll Site
 rw [Fintype.card_prod,M.card_age]
 cases i with
 | bot =>
   rw [M.area_bot,M.card_col,ite_eq_left rfl]
   push_cast
   calc
    _=2*s.v ⊥*(M.step*M.n)^2:=by ring
    _=_:=by rw [M.step_mul,one_pow,mul_one]
 | coe i =>
   rw [M.area_coe,Fintype.card_unique,one_mul,ite_eq_right (WithBot.coe_ne_bot (a:=i)),one_mul]
   rw [mul_right_comm,M.step_mul,one_mul]
include M in
lemma areaAll_lower (i):s.v i≤areaAll s i:=
 le_mul_of_one_le_left (M.ok.v_pos s i).le (by split <;> norm_num)
include M in
lemma areaAll_pos (i):0<areaAll s i:=
 (M.ok.v_pos s i).trans_le (M.areaAll_lower s i)
include M in
lemma areaAll_upper (i):areaAll s i≤2*s.v i:=
 mul_le_mul_of_nonneg_right (by split <;> norm_num) (M.ok.v_pos s i).le
lemma area_card (i) (F:Finset (M.Site i)):
  M.area s i*F.card=areaAll s i*𝔼 z,ind (z∈F):=by
 rw [← M.area_mul,e_ind,mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
lemma pixel_ext {x y:M.Pixel} (h : ∀ i,M.site x i=M.site y i):x=y:=by
 apply Prod.ext
 · exact funext fun i ↦ congrArg Prod.snd (h i)
 · exact congrArg Prod.fst (h ⊥)
def plug (x:M.Pixel) (i) (y:M.Site i):M.Pixel:=
 (Function.update x.1 i y.2,
  (Function.update (fun l ↦ (M.site x l).1) i y.1) ⊥)
lemma plug_site_fn (x i y):
  M.site (M.plug x i y)=Function.update (M.site x) i y:=by
 funext l
 apply Prod.ext
 · cases l with
   | bot =>
     change Function.update (fun t ↦ (M.site x t).1) i y.1 ⊥=_
     by_cases h:⊥=i
     · subst i; simp
     · simp [h]
   | coe _ => exact Subsingleton.elim _ _
 · change Function.update x.1 i y.2 l=_
   obtain rfl | h:=eq_or_ne l i
   · simp
   · rw [Function.update_of_ne h,Function.update_of_ne h]
     rfl
lemma e_age (i) (f:M.Age → ℝ):𝔼 x:M.Ages,f (x i)=𝔼 y,f y:=by
 rw [← e_update _ i]
 simp only [Function.update_self,Fintype.expect_const]
omit [LinearOrder ι] [Fintype ι] in
lemma FACT_eq (r:Round ι):
  FACT r=((r.D+1).factorial:ℝ)*(r.D+2):=by
 rw [FACT,Nat.factorial_succ]
 push_cast
 ring
variable [M.Sharp]
lemma mean:M.m s∈Set.Icc ((1-r.ε)*s.m) s.m:=Sharp.mean s
lemma square:(M.σ s)^2∈Set.Icc ((1-r.ε)*s.σ^2) (s.σ^2):=Sharp.square s
lemma μ_scaled:
  ((r.D+1).factorial:ℝ)*M.μ∈Set.Icc (1-r.ε) 1:=by
 let s:Stage r:=Classical.ofNonempty
 have hm:=M.ok.m_pos s
 have he:s.m*(((r.D+1).factorial:ℝ)*M.μ)=M.m s:=by
  rw [Stage.m, ← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast (Nat.factorial_pos _).ne'),m]
 constructor
 · apply le_of_mul_le_mul_right _ hm
   rw [mul_comm _ s.m,mul_comm _ s.m,he,mul_comm]
   exact (M.mean s).1
 · apply le_of_mul_le_mul_left _ hm
   rw [he,mul_one]
   exact (M.mean s).2
lemma ν_scaled:FACT r*M.ν∈Set.Icc (2*(1-r.ε)) 2:=by
 let s:Stage r:=Classical.ofNonempty
 have hs:=pow_pos (M.ok.σ_pos s) 2
 have hf:(0:ℝ)<(r.D+1).factorial:=by exact_mod_cast Nat.factorial_pos _
 have he:s.σ^2*(FACT r*M.ν)=2*(M.σ s)^2:=by
  rw [M.ok.σ_sq s,FACT_eq,Stage.m,M.σ_sq]
  field_simp
 constructor
 · apply le_of_mul_le_mul_left _ hs
   rw [he,mul_comm (s.σ^2),mul_assoc]
   gcongr
   exact (M.square s).1
 · apply le_of_mul_le_mul_left _ hs
   rw [he,mul_comm _ 2]
   gcongr 1
   exact (M.square s).2
lemma μ_pos:0<M.μ:=
 pos_of_mul_pos_right ((r.one_sub_pos).trans_le M.μ_scaled.1) (by positivity)
lemma ν_pos:0<M.ν:=
 pos_of_mul_pos_right ((mul_pos (by norm_num) r.one_sub_pos).trans_le M.ν_scaled.1)
  (by linarith [one_fact r])
lemma m_pos:0<M.m s:=by
 rw [m]
 exact mul_pos (M.ok.V_pos s) M.μ_pos
lemma σ_pos:0<M.σ s:=by
 rw [σ]
 exact Real.sqrt_pos_of_pos (mul_pos (M.ok.V_pos s) M.ν_pos)
lemma slope_pos:0<M.slope s:=by
 rw [slope]
 exact div_pos (M.m_pos s) (M.σ_pos s)
lemma one_μ:1≤2*FACT r*M.μ:=by
 nlinarith [M.μ_scaled.1,M.ε_bound,fac_le r,M.μ_pos]
lemma σ_le : M.σ s ≤ s.σ :=
 le_of_sq_le_sq (M.square s).2 (M.ok.σ_pos s).le
lemma σ_lower:(1-r.ε)*s.σ≤M.σ s:=by
 apply le_of_sq_le_sq _ (M.σ_pos s).le
 rw [mul_pow]
 refine le_trans ?_ (M.square s).1
 exact mul_le_mul_of_nonneg_right
  (by nlinarith [r.ε_pos,r.ε_lt]) (sq_nonneg _)
lemma slope_lower : (1-r.ε)*s.Λ ≤ s.T * M.slope s := by
 rw [slope, ← mul_div_assoc]
 apply (le_div_iff₀ (M.σ_pos s)).mpr
 calc
  _≤(1-r.ε)*s.Λ*s.σ:=mul_le_mul_of_nonneg_left (M.σ_le s)
   (mul_nonneg r.one_sub_pos.le (M.ok.Λ_pos s).le)
  _=s.T*((1-r.ε)*s.m):=by rw [Stage.T]; field_simp [(M.ok.m_pos s).ne']
  _≤_:=mul_le_mul_of_nonneg_left (M.mean s).1 (M.ok.T_pos s).le
lemma slope_rate : |s.T*M.slope s-s.Λ| ≤ r.slack*s.Λ:=by
 have e:1≤(1+r.slack)*(1-r.ε):=by
  nlinarith [big_slack r,M.ε_bound,r.slack_pos,r.ε_pos]
 rw [abs_sub_le_iff]
 constructor
 · rw [sub_le_iff_le_add,slope, ← mul_div_assoc]
   apply (div_le_iff₀ (M.σ_pos s)).mpr
   calc
    _ ≤ s.T*s.m := mul_le_mul_of_nonneg_left (M.mean s).2 (M.ok.T_pos s).le
    _=s.Λ*s.σ:=by rw [Stage.T,div_mul_cancel₀ _ (M.ok.m_pos s).ne']
    _≤(1+r.slack)*(1-r.ε)*(s.Λ*s.σ):=
     le_mul_of_one_le_left (mul_nonneg (M.ok.Λ_pos s).le (M.ok.σ_pos s).le) e
    _=(r.slack*s.Λ+s.Λ)*((1-r.ε)*s.σ):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (M.σ_lower s)
     (add_nonneg (mul_nonneg r.slack_pos.le (M.ok.Λ_pos s).le) (M.ok.Λ_pos s).le)
 · have:=mul_le_mul_of_nonneg_right
    (show r.ε≤r.slack by linarith [big_slack r,r.ε_pos]) (M.ok.Λ_pos s).le
   linarith [M.slope_lower s]
end Mesh
end BSD.H.Restrict.Geo
end CurveBSD
end
namespace CurveBSD
section
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
lemma Aligned.mul_nat {n:ℕ} {x:ℝ} (h:Aligned n x) (a:ℕ):Aligned n (a*x):=by
 obtain ⟨z,hz⟩:=h
 exact ⟨a*z,by push_cast; rw [hz]; ring⟩
lemma Aligned.nat {n:ℕ} {x:ℝ} (h:Aligned n x) (hx:0≤x):
  ∃ k:ℕ,x*n=k:=by
 obtain ⟨z,hz⟩:=h
 have:(0:ℝ)≤z:=by rw [hz]; positivity
 lift z to ℕ using (by exact_mod_cast this)
 exact ⟨z,by rw [← hz]; norm_cast⟩
lemma Aligned.succ_nat {n:ℕ} {x:ℝ} (h:Aligned n x) (hx : -1≤x):
  ∃ k:ℕ,(x+1)*n=k:=by
 obtain ⟨z,hz⟩:=h
 exact Aligned.nat ⟨z+n,by push_cast; rw [hz]; ring⟩ (by linarith)
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r)
structure Point (y:ℝ):Prop where
 nonneg:0≤y
 le:y≤1
 align:Aligned M.n y
structure Valid (S:Span):Prop where
 left : -1≤S.lo
 le:S.lo≤S.hi
 right:S.hi≤1
 align:AlignedSpan M.n S
lemma lower_mul (a):M.lower a*M.n=a:=by rw [lower,mul_assoc,M.step_mul,mul_one]
lemma upper_mul (a:M.Age):M.upper a*M.n=a+1:=by
 rw [upper,add_mul,M.lower_mul,M.step_mul]
@[simp]
lemma mem_young {a y}:a∈M.young y ↔ M.upper a≤y:=by simp [young]
lemma young_mono:Monotone M.young:=
 fun _ _ h _ ha ↦ M.mem_young.mpr ((M.mem_young.mp ha).trans h)
lemma young_card {y} (hy:M.Point y):((M.young y).card:ℝ)=y*M.n:=by
 obtain ⟨k,hk⟩:=hy.align.nat hy.nonneg
 have le:k≤M.n:=by exact_mod_cast
  (show (k:ℝ)≤M.n from hk ▸ mul_le_of_le_one_left M.n_pos.le hy.le)
 have:M.young y=(univ.filter (fun a ↦ a.val<k)):=by
  ext a
  simp only [mem_young,mem_filter,mem_univ,true_and]
  rw [← mul_le_mul_iff_left₀ M.n_pos,hk,M.upper_mul]
  exact_mod_cast Iff.rfl
 rw [this,Fin.card_filter_val_lt,min_eq_right le,hk]
lemma e_young {y} (hy:M.Point y):𝔼 a,ind (a∈M.young y)=y:=by
 rw [e_ind,M.young_card hy,M.card_age,mul_div_cancel_right₀ _ M.n_pos.ne']
lemma ε_point:M.Point r.ε:=⟨r.ε_pos.le,r.ε_lt.le,M.align⟩
lemma coarse_point (j:ℕ) (hj:j≤r.k):M.Point ((j:ℝ)/r.k):=by
 refine ⟨by positivity,(div_le_one (by exact_mod_cast r.k_pos)).mpr (by exact_mod_cast hj), ?_⟩
 simpa only [Round.ε,mul_one_div] using M.align.mul_nat j
lemma slot_lo (c:M.Col ⊥):((M.slot c).lo+1)*M.n=c:=by
 change (_-1+1)*_=_
 rw [sub_add_cancel,mul_assoc,M.step_mul,mul_one]
lemma slot_hi (c:M.Col ⊥):((M.slot c).hi+1)*M.n=c+1:=by
 change ((M.slot c).lo+M.step+1)*_=_
 rw [add_right_comm,add_mul,M.slot_lo,M.step_mul]
lemma slot_left (c) : -1≤(M.slot c).lo:=by
 change -1≤_-1
 linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) c.val) M.step_pos.le]
lemma slot_right (c):(M.slot c).hi≤1:=by
 have:(c.val:ℝ)+1≤2*M.n:=by exact_mod_cast (show c.val+1≤2*M.n from c.isLt)
 rw [← M.slot_hi,mul_le_mul_iff_left₀ M.n_pos] at this
 linarith
lemma slot_sep {c d} (h:c<d):(M.slot c).hi≤(M.slot d).lo:=by
 rw [← add_le_add_iff_right 1, ← mul_le_mul_iff_left₀ M.n_pos,M.slot_hi,M.slot_lo]
 exact_mod_cast (show c.val+1≤d.val from h)
lemma slot_len (c):(M.slot c).hi-(M.slot c).lo=M.step:=add_sub_cancel_left _ _
lemma mem_cols {c S}:c∈M.cols ⊥ S ↔ M.slot c≤S:=by simp [cols]
@[simp]
lemma cols_coe (i:ι) (S):M.cols i S=univ:=rfl
lemma cols_card {S} (hS:M.Valid S):((M.cols ⊥ S).card:ℝ)=S.len*M.n:=by
 obtain ⟨a,ha⟩:=hS.align.1.succ_nat hS.left
 obtain ⟨b,hb⟩:=hS.align.2.succ_nat (hS.left.trans hS.le)
 have le:a≤b:=by
  exact_mod_cast (show (a:ℝ)≤b by
   rw [← ha, ← hb]
   gcongr
   exact hS.le)
 have top:b≤2*M.n:=by
  exact_mod_cast (show (b:ℝ)≤2*M.n by
   rw [← hb]
   gcongr
   linarith [hS.right])
 have eq (c):c∈M.cols ⊥ S ↔ c.val∈Ico a b:=by
  rw [M.mem_cols,mem_Ico]
  change (_≤_∧_≤_) ↔ _
  rw [← add_le_add_iff_right 1, ← mul_le_mul_iff_left₀ M.n_pos,M.slot_lo,ha]
  apply and_congr (by exact_mod_cast Iff.rfl)
  rw [← add_le_add_iff_right 1, ← mul_le_mul_iff_left₀ M.n_pos,M.slot_hi,hb]
  exact_mod_cast Iff.rfl
 have:(M.cols ⊥ S).card=(Ico a b).card:=by
  apply card_bij (fun c _ ↦ c.val)
  · exact fun c hc ↦ (eq c).mp hc
  · exact fun _ _ _ _ h ↦ Fin.ext h
  · exact fun j hj ↦ ⟨⟨j,(mem_Ico.mp hj).2.trans_le top⟩,(eq _).mpr hj,rfl⟩
 rw [this,Nat.card_Ico,Nat.cast_sub le, ← ha, ← hb,Span.len]
 ring
lemma e_cols {S} (hS:M.Valid S):
  𝔼 c,ind (c∈M.cols ⊥ S)=S.len/2:=by
 rw [e_ind,M.cols_card hS,M.card_col]
 push_cast
 field_simp [M.n_pos.ne']
lemma cols_subset {S T:Span} (h:S≤T):
  M.cols ⊥ S⊆M.cols ⊥ T:=by
 intro c hc
 rw [M.mem_cols] at hc ⊢
 exact ⟨h.1.trans hc.1,hc.2.trans h.2⟩
lemma cols_inf (S T):
  M.cols ⊥ (S⊓T)=M.cols ⊥ S∩M.cols ⊥ T:=by
 ext c
 simp only [M.mem_cols,mem_inter]
 change (max _ _ ≤ _ ∧ _ ≤ min _ _) ↔ ((_ ≤ _ ∧ _) ∧ (_ ≤ _ ∧ _))
 rw [max_le_iff,le_min_iff,and_and_and_comm]
lemma Valid.inf {M:Mesh r} {S T} (hs:M.Valid S) (ht:M.Valid T)
  (h:S.lo≤T.hi) (h':T.lo≤S.hi):M.Valid (S⊓T):=by
 refine ⟨hs.left.trans (le_max_left _ _),max_le (le_min hs.le h) (le_min h' ht.le),
  (min_le_left _ _).trans hs.right, ?_, ?_⟩
 · change Aligned _ (max _ _)
   cases max_choice S.lo T.lo with
   | inl e => rw [e]; exact hs.align.1
   | inr e => rw [e]; exact ht.align.1
 · change Aligned _ (min _ _)
   cases min_choice S.hi T.hi with
   | inl e => rw [e]; exact hs.align.2
   | inr e => rw [e]; exact ht.align.2
lemma strip_valid (b c):M.Valid (strip r b c):=by
 have:=abs_le.mp (r.center_bound b c)
 refine ⟨?_,?_,?_,M.strip_aligned b c⟩ <;> simp only [strip] <;> linarith [r.ε_pos]
lemma right_valid:M.Valid (right r):=
 ⟨show _≤r.ε/2 by linarith [r.ε_pos],
  show r.ε/2≤1 by linarith [r.ε_lt],le_rfl,M.right_aligned⟩
lemma window_valid (b):M.Valid (window r b):=by
 have:=abs_le.mp (r.mid_bound b)
 have hs:(1-r.ε)^2≤1:=by nlinarith [r.ε_pos,r.ε_lt]
 refine ⟨?_,?_,?_,M.window_aligned b⟩ <;> simp only [window] <;> linarith [r.ε_pos,r.ε_lt]
end Mesh
lemma strip_wrap (r:Round ι) (b c):
  (strip r b c).lo ≤ - (r.ε/2)∧r.ε/2≤(strip r b c).hi:=by
 have:=abs_le.mp (r.center_bound b c)
 simp only [strip]
 constructor <;> linarith
lemma window_strip (r : Round ι) (b c) : window r b ≤ strip r b c := by
 have:=abs_le.mp (r.center_close b c)
 constructor <;> simp only [strip,window] <;> linarith
lemma strip_len (r:Round ι) (b c):(strip r b c).len=1:=by
 simp only [strip,Span.len]
 ring
lemma window_len (r:Round ι) (b):(window r b).len=1-r.ε:=by
 simp only [window,Span.len]
 ring
lemma mini_len (s:Stage r) (a):
  (mini s a).len=(1-r.ε)*(a.width/s.ℓ):=by
 rw [← window_len r a.bin,Span.len,Span.len]
 exact (sub_mul _ _ _).symm
lemma mini_len_pos (s:Stage r) (a):0<(mini s a).len:=by
 rw [mini_len]
 exact mul_pos r.one_sub_pos (div_pos a.width_pos s.ℓ_pos)
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r) (s:Stage r)
include M in
lemma probeDepth_pos (i a t):0<probeDepth s i a t:=
 div_pos (a.depth_pos M.ok i _) (s.depth_pos ..)
include M in
lemma mini_small {a:Entry r} (h:a.time<s.turn ⊥):
  -(r.ε/2)≤(mini s a).lo∧(mini s a).hi≤r.ε/2:=by
 have hs:a.width/s.ℓ≤r.ε/2:=
  ((div_le_iff₀ s.ℓ_pos).mpr (a.width_sep h)).trans
   (by nlinarith [r.ε_pos,r.ε_le])
 have hp:=(div_pos a.width_pos s.ℓ_pos).le
 have vl:=mul_le_mul_of_nonneg_right (M.window_valid a.bin).left hp
 have vr:=mul_le_mul_of_nonneg_right (M.window_valid a.bin).right hp
 simp only [mini]
 constructor <;> linarith
include M in
lemma mini_strip {a : Entry r} (h : a.time < s.turn ⊥) (b c) : mini s a ≤ strip r b c :=
 ⟨(strip_wrap r b c).1.trans (M.mini_small s h).1,
  (M.mini_small s h).2.trans (strip_wrap r b c).2⟩
lemma mini_valid {a : Entry r} (h : a.time ≤ s.turn ⊥) : M.Valid (mini s a) := by
 have hs:=(div_le_one s.ℓ_pos).mpr (a.width_bound h)
 have hp:=(div_pos a.width_pos s.ℓ_pos).le
 have vl:=mul_le_mul_of_nonneg_right (M.window_valid a.bin).left hp
 have vr:=mul_le_mul_of_nonneg_right (M.window_valid a.bin).right hp
 refine ⟨?_,(sub_pos.mp (mini_len_pos s a)).le,?_,M.mini_aligned ..⟩ <;>
  simp only [mini] <;> linarith
include M in
lemma probe_small {a:Entry r} {i} (h:a.time<s.turn i) (t):probeDepth s i a t≤r.ε:=
 ((div_le_iff₀ (s.depth_pos ..)).mpr
  ((a.depth_le M.ok i _).trans (a.depth_sep i h))).trans
   (by nlinarith [r.ε_pos,r.ε_lt])
lemma probe_point {a : Entry r} {i} (h : a.time ≤ s.turn i) (t) : M.Point (probeDepth s i a t) :=
 ⟨(M.probeDepth_pos ..).le,
  (div_le_one (s.depth_pos ..)).mpr ((a.depth_le M.ok i _).trans (a.depth_bound i h)),
  M.probe_aligned ..⟩
lemma e_strip_pair (b c d):
  𝔼 z,ind (z∈M.cols ⊥ (strip r b c)∧z∈M.cols ⊥ (strip r b d)) =
   (1 - |r.center b c-r.center b d|)/2:=by
 have w:=strip_wrap r b c
 have v:=strip_wrap r b d
 simp only [← mem_inter, ← M.cols_inf]
 rw [M.e_cols ((M.strip_valid b c).inf (M.strip_valid b d)
  (by linarith [r.ε_pos]) (by linarith [r.ε_pos]))]
 congr 1
 change min _ _-max _ _=_
 simp only [strip]
 obtain h|h:=le_total (r.center b c) (r.center b d)
 · rw [min_eq_left (by linarith),max_eq_right (by linarith),abs_of_nonpos (by linarith)]
   ring
 · rw [min_eq_right (by linarith),max_eq_left (by linarith),abs_of_nonneg (by linarith)]
   ring
lemma e_strip_right (b c):
  𝔼 z,ind (z∈M.cols ⊥ (strip r b c)∧z∈M.cols ⊥ (right r)) =
   (r.center b c+(1-r.ε)/2)/2:=by
 have v:=M.strip_valid b c
 have w:=strip_wrap r b c
 simp only [← mem_inter, ← M.cols_inf]
 rw [M.e_cols (v.inf M.right_valid (v.le.trans v.right) w.2)]
 congr 1
 change min _ 1-max _ (r.ε/2)=_
 rw [min_eq_left v.right,max_eq_right (by linarith [r.ε_pos])]
 simp only [strip]
 ring
lemma cover_pos {t:ℝ} (hp:0<t) (ht:t≤1):
  ∃ a:M.Age,M.lower a<t∧t≤M.upper a:=by
 have h:=mul_pos hp M.n_pos
 obtain ⟨a,ha⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr h).ne'
 have hc:=Nat.ceil_le.mpr (mul_le_of_le_one_left M.n_pos.le ht)
 rw [ha] at hc
 refine ⟨⟨a,hc⟩,?_,?_⟩
 · rw [← mul_lt_mul_iff_left₀ M.n_pos,M.lower_mul]
   change (a:ℝ)<_
   have hh:=Nat.ceil_lt_add_one h.le
   rw [ha] at hh; push_cast at hh; linarith
 · rw [← mul_le_mul_iff_left₀ M.n_pos,M.upper_mul]
   simpa [ha] using Nat.le_ceil (t*M.n)
lemma cover {t:ℝ} (hp:0≤t) (ht:t≤1):
  ∃ a:M.Age,M.lower a≤t∧t≤M.upper a:=by
 obtain rfl|h:=hp.eq_or_lt
 · exact ⟨0,by simp [lower],(M.upper_pos _).le⟩
 · obtain ⟨a,ha,hb⟩:=M.cover_pos h ht
   exact ⟨a,ha.le,hb⟩
lemma lower_point (a):M.Point (M.lower a):=
 ⟨M.lower_nonneg a,(M.lower_lt a).le.trans (M.upper_le a),a,by simp [M.lower_mul]⟩
lemma upper_point (a):M.Point (M.upper a):=
 ⟨(M.upper_pos a).le,M.upper_le a,a.val+1,by simp [M.upper_mul]⟩
lemma peak {F:Finset M.Age} (h:F.Nonempty)
  (hd : ∀ a∈F, ∀ b≤a,b∈F):
  M.upper (F.max' h)=(𝔼 a,ind (a∈F)):=by
 have eq:M.young (M.upper (F.max' h))=F:=by
  ext b
  rw [M.mem_young,M.upper_mono.le_iff_le]
  exact ⟨hd _ (F.max'_mem h) b,F.le_max' b⟩
 simpa only [eq] using (M.e_young (M.upper_point (F.max' h))).symm
end Mesh
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r) (s:Stage r)
lemma mem_initial {i z}:z∈M.initial i ↔ z.2∈M.young r.ε:=by
 simp only [initial,mem_product,mem_univ,true_and]
lemma mem_central {i z b}:z∈M.central i b ↔
  z.1∈M.cols i (window r b)∧z∉M.initial i:=by
 simp only [central,mem_product,mem_compl,M.mem_initial]
lemma probe_initial {j:Entry r} {i} (hj:j.time<s.turn i) (d):
  M.probe s i j d⊆M.initial i:=by
 intro z hz
 exact M.mem_initial.mpr (M.young_mono (M.probe_small s hj d) (mem_product.mp hz).2)
lemma pilot_initial:M.pilot⊆M.initial ⊥:=
 fun _ h ↦ M.mem_initial.mpr (mem_product.mp h).2
lemma probe_pilot {z} {j:Entry r} {d} (hj:j.time<s.turn ⊥)
   (h:z∈M.probe s ⊥ j d) (h':z∈M.pilot):False:=by
 have le:=(M.mem_cols.mp (mem_product.mp h').1).1
 have hi:=(M.mem_cols.mp (mem_product.mp h).1).2.trans (M.mini_small s hj).2
 change r.ε/2≤(M.slot z.1).lo at le
 linarith [M.slot_len z.1,M.step_pos]
variable {M s}
lemma band_of_central_bot {b} {x:M.Pixel} (h:M.site x ⊥∈M.central ⊥ b) (c):
  M.Band b c x:=
 M.cols_subset (window_strip r b c) (M.mem_central.mp h).1
lemma Central.band {b x} (h:M.Central b x) (c):M.Band b c x:=
 band_of_central_bot (h ⊥) c
lemma Central.active {b x} (h:M.Central b x) (i):M.Active b x i:=
 fun l _ ↦ h l
variable {P:M.Scheme s}
lemma Probe.band {b x i j} (h:M.Probe s P b i j x) (c):M.Band b c x:=by
 obtain rfl|lt:=(bot_le (a:=i)).eq_or_lt
 · exact M.cols_subset (M.mini_strip s (P.small ..) b c) (mem_product.mp h.2).1
 exact band_of_central_bot (h.1 ⊥ lt) c
lemma Probe.higher {b x i j l} (h:M.Probe s P b i j x) (hl:i<l):
  ¬ M.Active b x l:=
 fun ha ↦ (M.mem_central.mp (ha i hl)).2 (M.probe_initial s (P.small ..) _ h.2)
lemma Probe.not_pilot {b x i j} (h:M.Probe s P b i j x) : ¬ M.Pilot x:=by
 obtain rfl|lt:=(bot_le (a:=i)).eq_or_lt
 · exact M.probe_pilot s (P.small ..) h.2
 exact fun hp ↦ (M.mem_central.mp (h.1 ⊥ lt)).2 (M.pilot_initial hp)
lemma Pilot.higher {x} (h:M.Pilot x) (b) {l} (hl:⊥<l) : ¬ M.Active b x l:=
 fun ha ↦ (M.mem_central.mp (ha ⊥ hl)).2 (M.pilot_initial h)
variable (M s)
lemma active_bot (b x):M.Active b x ⊥:=fun _ h ↦ (h.not_ge bot_le).elim
lemma probe_bot (P:M.Scheme s) (b j x):
  M.Probe s P b ⊥ j x ↔ M.site x ⊥∈M.probe s ⊥ (P.pick ⊥ x.1 j.1) j.2:=
 and_iff_right (M.active_bot b x)
lemma active_congr (b) {x y i} (h : ∀ l < i, M.site x l = M.site y l) :
  M.Active b x i ↔ M.Active b y i:=
 forall₂_congr fun l hl ↦ by rw [h l hl]
lemma e_product {i} (C:Finset (M.Col i)) (A:Finset M.Age):
  𝔼 z,ind (z∈C ×ˢ A)=(𝔼 c,ind (c∈C))*𝔼 a,ind (a∈A):=by
 rw [e_prod]
 simp only [mem_product,ind_and, ← mul_expect, ← expect_mul]
lemma e_initial (i):𝔼 z,ind (z∈M.initial i)=r.ε:=by
 rw [e_prod]
 simp only [M.mem_initial,M.e_young M.ε_point,Fintype.expect_const]
lemma area_initial (i):M.area s i*(M.initial i).card=areaAll s i*r.ε:=by
 rw [M.area_card,M.e_initial]
lemma e_cols_coe (i:ι) (S):
  𝔼 c,ind (c∈M.cols i S)=1:=by simp [ind]
omit [LinearOrder ι] [Fintype ι] in
lemma p_bot (a:Entry r) (t):
  a.p ⊥ t=a.depth ⊥ t*((1-r.ε)*a.width)/r.W*r.tint:=by
 rw [Entry.p,Entry.mass,ite_eq_left rfl,Entry.depth]
 ring
omit [LinearOrder ι] [Fintype ι] in
lemma p_coe (a:Entry r) (i:ι) (t):a.p i t=a.depth i t:=by
 rw [Entry.p,Entry.mass,ite_eq_right WithBot.coe_ne_bot,mul_one,Entry.depth]
lemma area_probe {a : Entry r} {i} (h : a.time ≤ s.turn i) (t) :
  M.area s i*(M.probe s i a t).card=a.p i t:=by
 rw [M.area_card,probe,M.e_product,M.e_young (M.probe_point s h t),areaAll]
 cases i with
 | bot =>
   rw [M.e_cols (M.mini_valid s h),mini_len,ite_eq_left rfl,s.v_bot,p_bot,
    show probeDepth s ⊥ a t=a.depth ⊥ t/s.h from rfl]
   field_simp [s.h_pos.ne',s.ℓ_pos.ne',M.ok.W_pos.ne']
 | coe i =>
   rw [M.e_cols_coe,ite_eq_right WithBot.coe_ne_bot,s.v_coe,p_coe,probeDepth,
    one_mul,one_mul,mul_div_cancel₀ _ (s.depth_pos ..).ne']
def portion (r:Round ι) (i:WithBot ι) (y:ℝ):ℝ:=
 (if i=⊥ then (1-r.ε)/2 else 1)*y
lemma portion_bounds {y} (hy:M.Point y) (i):
  portion r i y∈Set.Icc (0:ℝ) 1:=by
 unfold portion
 split
 · constructor
   · exact mul_nonneg (by linarith [r.ε_lt]) hy.nonneg
   · exact (mul_le_of_le_one_left hy.nonneg (by linarith [r.ε_pos])).trans hy.le
 · rw [one_mul]
   exact ⟨hy.nonneg,hy.le⟩
lemma area_fresh {y} (hy:M.Point y) (i b):
  M.area s i*(M.fresh i b y).card=areaAll s i*portion r i y:=by
 rw [M.area_card,fresh,M.e_product,M.e_young hy,portion]
 cases i with
 | bot => rw [M.e_cols (M.window_valid b),window_len,ite_eq_left rfl]
 | coe i => rw [M.e_cols_coe,ite_eq_right WithBot.coe_ne_bot]
lemma e_band (b c) (f:M.Ages → ℝ):
  𝔼 x,ind (M.Band b c x)*f x.1=(𝔼 a,f a)/2:=by
 rw [e_prod]
 simp only [Band, ← expect_mul,M.e_cols (M.strip_valid ..),strip_len, ← mul_expect]
 ring
lemma e_band_ξ (b c):
  𝔼 x,ind (M.Band b c x)*M.ξ x.1=M.μ/2:=by
 rw [μ,M.e_band]
lemma e_band_pair (b c d):
  𝔼 x,ind (M.Band b c x∧M.Band b d x)*(M.ξ x.1)^2 =
   (1 - |r.center b c-r.center b d|)/2*M.ν:=by
 rw [e_prod,ν]
 simp only [Band, ← expect_mul,M.e_strip_pair, ← mul_expect]
lemma e_glow:
  M.glow=𝔼 x:M.Ages,ind (x ⊥∈M.young r.ε)*(M.ξ x)^2:=by
 rw [glow]
 apply expect_congr rfl; intro x _
 by_cases h:x ⊥∈M.young r.ε <;> simp only [h,ind] <;> norm_num
lemma e_band_pilot (b c):
  𝔼 x,ind (M.Band b c x∧M.Pilot x)*(M.ξ x.1)^2 =
   (r.center b c+(1-r.ε)/2)/2*M.glow:=by
 rw [e_prod,M.e_glow,mul_expect]
 apply expect_congr rfl; intro x _
 rw [← M.e_strip_right,expect_mul]
 apply expect_congr rfl; intro z _
 rw [Pilot,pilot,mem_product,← and_assoc,ind_and,mul_assoc]
 rfl
def Old (A:Set (WithBot ι)) (x:M.Ages):Prop:=
 ∀ i∈A,x i∉M.young r.ε
lemma central_iff (b x):
  M.Central b x ↔ x.2∈M.cols ⊥ (window r b)∧M.Old Set.univ x.1:=by
 simp only [Central,M.mem_central,M.mem_initial,Old,Set.mem_univ,forall_const,
  forall_and]
 refine and_congr ?_ Iff.rfl
 refine ⟨fun h ↦ h ⊥,fun h i ↦ ?_⟩
 cases i
 · exact h
 · exact mem_univ _
lemma young_loss (A):
  𝔼 x,ind (¬ M.Old A x)≤r.D*r.ε:=by
 calc
  _≤𝔼 x:M.Ages, ∑ i,ind (x i∈M.young r.ε):=by
   apply expect_le_expect; intro x _
   by_cases h : ¬M.Old A x
   · rw [ind_yes h]
     unfold Old at h
     push Not at h
     obtain ⟨i,_,hi⟩:=h
     rw [← ind_yes hi]
     exact single_le_sum (f:=fun i ↦ ind (x i∈M.young r.ε))
      (fun _ _ ↦ ind_nonneg _) (mem_univ i)
   · rw [ind_no h]
     exact sum_nonneg (fun _ _ ↦ ind_nonneg _)
  _=_:=by
   have he (i):(𝔼 x:M.Ages,ind (x i∈M.young r.ε))=r.ε:=
    (M.e_age i (fun a ↦ ind (a∈M.young r.ε))).trans (M.e_young M.ε_point)
   simp only [expect_sum_comm,he,sum_const,card_univ,card_ax r,nsmul_eq_mul]
lemma central_loss (b c):
  𝔼 x,ind (M.Band b c x ∧ ¬M.Central b x)≤(r.D+1)*r.ε:=by
 calc
  _≤𝔼 x,((ind (M.Band b c x)-ind (x.2∈M.cols ⊥ (window r b))) +
    ind (¬M.Old Set.univ x.1)):=by
   apply expect_le_expect; intro x _
   rw [M.central_iff]
   by_cases h:x.2∈M.cols ⊥ (window r b)
   · have hb:M.Band b c x:=M.cols_subset (window_strip r b c) h
     simp only [hb,h,true_and,sub_self,zero_add,le_refl]
   · simp only [h,false_and,not_false_eq_true,and_true]
     rw [ind_no not_false,sub_zero]
     exact le_add_of_nonneg_right (ind_nonneg _)
  _≤_:=by
   rw [e_prod]
   simp only [Band,expect_add_distrib,expect_sub_distrib,M.e_cols (M.strip_valid b c),
    M.e_cols (M.window_valid b),strip_len,window_len,Fintype.expect_const]
   linarith [M.young_loss Set.univ,r.ε_pos]
def energy (i:WithBot ι) (y:ℝ):ℝ:=
 𝔼 x:M.Ages,ind (M.Old (Set.Iio i) x∧x i∈M.young y)*(M.ξ x)^2
lemma glow_eq:M.glow=M.energy ⊥ r.ε:=by
 rw [M.e_glow,energy]
 simp [Old]
variable (P:M.Scheme s)
lemma probe_iff (b i j x):
  M.Probe s P b i j x ↔
   x.2∈M.cols ⊥ (if i=⊥ then mini s (P.pick i x.1 j.1) else window r b) ∧
   M.Old (Set.Iio i) x.1∧x.1 i∈M.young (probeDepth s i (P.pick i x.1 j.1) j.2):=by
 cases i with
 | bot =>
   rw [M.probe_bot,probe,mem_product,ite_eq_left rfl]
   simp only [Set.Iio_bot,Old,Set.notMem_empty,IsEmpty.forall_iff,implies_true,true_and]
   rfl
 | coe i =>
   rw [Probe,probe,mem_product,cols_coe,and_iff_right (mem_univ _),
     ite_eq_right WithBot.coe_ne_bot, ← and_assoc]
   refine and_congr ?_ Iff.rfl
   simp only [Active,M.mem_central,M.mem_initial,Old,Set.mem_Iio,forall_and]
   refine and_congr ?_ Iff.rfl
   refine ⟨fun h ↦ h ⊥ (WithBot.bot_lt_coe i),fun h l _ ↦ ?_⟩
   cases l
   · exact h
   · exact mem_univ _
lemma e_power (b i j):
  𝔼 x,ind (M.Probe s P b i j x)*(M.ξ x.1)^2=M.power s P b i j:=by
 rw [power]
 apply expect_congr rfl; intro x _
 simp [ind]
lemma price_eq (i j b):
  (M.game s P i).price j=s.T^2*M.power s P b i j/M.ν:=by
 change s.T^2*M.power s P 0 i j/M.ν=_
 rw [← M.e_power s P 0 i j,← M.e_power s P b i j,e_prod,e_prod]
 simp only [M.probe_iff s P 0 i j,M.probe_iff s P b i j,ind_and, ← expect_mul]
 split
 · rfl
 · simp only [M.e_cols (M.window_valid _),window_len]
lemma power_le (b i j):M.power s P b i j≤M.ν:=by
 calc
  _=_:=(M.e_power ..).symm
  _≤𝔼 x:M.Pixel,(M.ξ x.1)^2:=expect_le_expect (fun _ _ ↦
   mul_le_of_le_one_left (sq_nonneg _) (ind_le _))
  _=_:=by rw [e_prod,ν]; simp only [Fintype.expect_const]
end Mesh
end BSD.H.Restrict.Geo
end
namespace BSD.P2
open scoped ContDiff
namespace Profile
def signal (p:Profile) (g:GQ) (t:ℝ):ℝ:=p.bal ⟨t,g⟩
def HasDecay (p:Profile) (a:ℝ):Prop:=P1.HasDecay a p.signal
def decayNorm (p:Profile) (a:ℝ) (k:ℕ):ℝ:=P1.decayNorm a k p.signal
def Smooth (p:Profile):Prop := ∃ a>1/2,p.HasDecay a
lemma decayNorm_nonneg (p:Profile) (a:ℝ) (k:ℕ):0≤p.decayNorm a k:=
 P1.decayNorm_nonneg ..
variable (p q:Profile)
def signalLinear:Profile →ₗ[ℝ] (GQ → ℝ → ℝ) where
 toFun:=signal
 map_add' p q:=by ext; exact mul_add ..
 map_smul' c p:=by ext; exact mul_left_comm ..
@[simp] lemma signalLinear_apply:signalLinear p=p.signal:=rfl
@[simp] lemma signal_zero:signal 0=0:=map_zero signalLinear
@[simp] lemma signal_add:(p+q).signal=p.signal+q.signal:=map_add signalLinear p q
@[simp] lemma signal_sub:(p-q).signal=p.signal-q.signal:=map_sub signalLinear p q
@[simp] lemma signal_neg:(-p).signal = -p.signal:=map_neg signalLinear p
@[simp] lemma signal_smul (c:ℝ):(c•p).signal=c•p.signal:=map_smul signalLinear c p
@[simp] lemma signal_sum {ι:Type*} (s:Finset ι) (p:ι → Profile):
  (∑ i∈s,p i).signal = ∑ i∈s,(p i).signal:=map_sum signalLinear p s
lemma signal_transpose:p.transpose.signal=fun g t => p.signal g⁻¹ (-t):=
 funext fun _ => funext fun _ => p.bal_transpose _
lemma signal_U (z:TimeAxis):
  (p.U z).signal=fun g t => p.signal (g*z.g⁻¹) (t-z.t):=
 funext fun _ => funext fun _ => p.bal_U ..
lemma signal_left (z:TimeAxis):
  (p.left z).signal=Real.exp (z.t/2)•(fun g t => p.signal (z.g⁻¹*g) (t-z.t)):=by
 ext g t
 have e:z⁻¹*(⟨t,g⟩:TimeAxis)=⟨t-z.t,z.g⁻¹*g⟩:=
  TimeType.ext (add_comm ..) rfl
 simp only [signal,bal,left_apply,e,Pi.smul_apply,smul_eq_mul, ← mul_assoc, ← Real.exp_add]
 rw [show z.t/2+(t-z.t)/2=t/2 by ring]
lemma signal_right (z:TimeAxis):
  (p.right z).signal=Real.exp (z.t/2)•(fun g t => p.signal (g*z.g⁻¹) (t-z.t)):=by
 rw [← signal_U,U,signal_smul,smul_smul,neg_div, ← Real.exp_add,add_neg_cancel,
  Real.exp_zero,one_smul]
@[simp] lemma decayNorm_zero (a:ℝ) (k:ℕ):decayNorm 0 a k=0:=by simp [decayNorm]
variable {p q} {a b:ℝ}
namespace HasDecay
lemma decay (hp:p.HasDecay a):P1.HasDecay a p.signal:=hp
lemma mono (hp:p.HasDecay a) (h:b≤a):p.HasDecay b:=hp.decay.mono h
lemma norm_mono (hp:p.HasDecay a) (h:b≤a) (k:ℕ):
  p.decayNorm b k≤p.decayNorm a k:=hp.decay.norm_mono h k
@[simp] lemma zero:HasDecay 0 a:=by rw [HasDecay,signal_zero]; exact .zero
lemma add (hp:p.HasDecay a) (hq:q.HasDecay a):(p+q).HasDecay a:=by
 rw [HasDecay,signal_add]
 exact hp.decay.add hq.decay
lemma norm_add (hp:p.HasDecay a) (hq:q.HasDecay a) (k:ℕ):
  (p+q).decayNorm a k≤p.decayNorm a k+q.decayNorm a k:=by
 rw [decayNorm,signal_add]
 exact hp.decay.norm_add hq.decay k
lemma sub (hp:p.HasDecay a) (hq:q.HasDecay a):(p-q).HasDecay a:=by
 rw [HasDecay,signal_sub]
 exact hp.decay.sub hq.decay
lemma neg (hp:p.HasDecay a):(-p).HasDecay a:=by
 rw [HasDecay,signal_neg]
 exact hp.decay.neg
lemma norm_neg (hp:p.HasDecay a) (k:ℕ):
  (-p).decayNorm a k≤p.decayNorm a k:=by
 rw [decayNorm,signal_neg]
 exact hp.decay.norm_neg k
lemma smul (hp:p.HasDecay a) (c:ℝ):(c•p).HasDecay a:=by
 rw [HasDecay,signal_smul]
 exact hp.decay.const_smul _
lemma norm_smul (hp:p.HasDecay a) (c:ℝ) (k:ℕ):
  (c•p).decayNorm a k ≤ |c| * p.decayNorm a k:=by
 rw [decayNorm,signal_smul]
 exact hp.decay.norm_const_smul c k
lemma transpose (hp:p.HasDecay a):p.transpose.HasDecay a:=by
 rw [HasDecay,signal_transpose]
 exact (hp.decay.reflect.reindex fun g => g⁻¹)
lemma norm_transpose (hp:p.HasDecay a) (k:ℕ):
  p.transpose.decayNorm a k≤p.decayNorm a k:=by
 rw [decayNorm,signal_transpose]
 exact (hp.decay.reflect.norm_reindex (fun g => g⁻¹) k).trans (hp.decay.norm_reflect k)
lemma U (hp:p.HasDecay a) (z:TimeAxis):(p.U z).HasDecay a:=by
 rw [HasDecay,signal_U]
 exact (hp.decay.shift _).reindex (fun g => g*z.g⁻¹)
lemma left (hp:p.HasDecay a) (z:TimeAxis):(p.left z).HasDecay a:=by
 rw [HasDecay,signal_left]
 exact ((hp.decay.shift _).reindex (fun g => z.g⁻¹*g)).const_smul _
lemma right (hp:p.HasDecay a) (z:TimeAxis):(p.right z).HasDecay a:=by
 rw [HasDecay,signal_right]
 exact ((hp.decay.shift _).reindex (fun g => g*z.g⁻¹)).const_smul _
variable {ι:Type*} {s:Finset ι} {f:ι → Profile}
lemma bound (hp:p.HasDecay a):Bound a (p.decayNorm a 0) p:=
 fun z => hp.decay.le_norm_zero z.g z.t
end HasDecay
namespace Smooth
@[simp] lemma zero:Smooth 0:=⟨1,by norm_num, .zero⟩
lemma add (hp:p.Smooth) (hq:q.Smooth):(p+q).Smooth:=by
 obtain ⟨a,ha,hp⟩:=hp
 obtain ⟨b,hb,hq⟩:=hq
 exact ⟨_,lt_min ha hb,(hp.mono (min_le_left ..)).add (hq.mono (min_le_right ..))⟩
lemma sub (hp:p.Smooth) (hq:q.Smooth):(p-q).Smooth:=by
 obtain ⟨a,ha,hp⟩:=hp
 obtain ⟨b,hb,hq⟩:=hq
 exact ⟨_,lt_min ha hb,(hp.mono (min_le_left ..)).sub (hq.mono (min_le_right ..))⟩
lemma neg (hp:p.Smooth):(-p).Smooth:=by
 obtain ⟨a,ha,hp⟩:=hp
 exact ⟨_,ha,hp.neg⟩
lemma smul (hp:p.Smooth) (c:ℝ):(c•p).Smooth:=by
 obtain ⟨a,ha,hp⟩:=hp
 exact ⟨_,ha,hp.smul c⟩
lemma transpose (hp:p.Smooth):p.transpose.Smooth:=by
 obtain ⟨a,ha,hp⟩:=hp
 exact ⟨_,ha,hp.transpose⟩
lemma U (hp:p.Smooth) (z:TimeAxis):(p.U z).Smooth:=by
 obtain ⟨a,ha,hp⟩:=hp
 exact ⟨_,ha,hp.U z⟩
lemma left (hp:p.Smooth) (z:TimeAxis):(p.left z).Smooth:=by
 obtain ⟨a,ha,hp⟩:=hp
 exact ⟨_,ha,hp.left z⟩
lemma right (hp:p.Smooth) (z:TimeAxis):(p.right z).Smooth:=by
 obtain ⟨a,ha,hp⟩:=hp
 exact ⟨_,ha,hp.right z⟩
lemma hasDecay (hp:p.Smooth) (ha:a≤1/2):p.HasDecay a:=by
 obtain ⟨_,hb,hp⟩:=hp
 exact hp.mono (ha.trans hb.le)
end Smooth
def smoothModule:Submodule ℝ Profile :=
 { carrier:={p | p.Smooth}
 , zero_mem':=Smooth.zero
 , add_mem':=Smooth.add
 , smul_mem':=fun c _ hp => Smooth.smul hp c }
@[simp] lemma mem_smoothModule:p∈smoothModule ↔ p.Smooth := .rfl
end Profile
structure Seam extends Profile where
 smooth:toProfile.Smooth
namespace Seam
instance:Coe Seam Profile:=⟨toProfile⟩
instance:CoeFun Seam (fun _ => TimeAxis → ℝ):=⟨fun p => p.toProfile⟩
lemma toProfile_injective:Function.Injective toProfile:=by
 rintro ⟨⟩ ⟨⟩ rfl
 rfl
lemma ext {p q:Seam} (h : ∀ z,p z=q z):p=q:=
 toProfile_injective (Profile.ext h)
instance:Zero Seam:=⟨⟨_, .zero⟩⟩
instance:Add Seam:=⟨fun p q => ⟨_,p.smooth.add q.smooth⟩⟩
instance:Neg Seam:=⟨fun p => ⟨_,p.smooth.neg⟩⟩
instance:Sub Seam:=⟨fun p q => ⟨_,p.smooth.sub q.smooth⟩⟩
instance:SMul ℝ Seam:=⟨fun c p => ⟨_,p.smooth.smul c⟩⟩
instance:SMul ℕ Seam:=
 ⟨fun n p => ⟨_,Profile.smoothModule.nsmul_mem p.smooth n⟩⟩
instance:SMul ℤ Seam:=
 ⟨fun n p => ⟨n•p.toProfile,by rw [← Int.cast_smul_eq_zsmul ℝ]; exact p.smooth.smul _⟩⟩
instance:AddCommGroup Seam:=
 toProfile_injective.addCommGroup toProfile rfl (fun _ _ => rfl) (fun _ => rfl)
  (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
instance:Module ℝ Seam:=
 Function.Injective.module ℝ ⟨⟨toProfile,rfl⟩,fun _ _ => rfl⟩ toProfile_injective
  (fun _ _ => rfl)
instance:PartialOrder Seam:=PartialOrder.lift toProfile toProfile_injective
instance:IsOrderedAddMonoid Seam :=
 { add_le_add_left _ _ h _ z:=add_le_add_left (h z) _ }
instance:PosSMulMono ℝ Seam where
 smul_le_smul_of_nonneg_left _ hr _ _ h z:=mul_le_mul_of_nonneg_left (h z) hr
instance:IsOrderedModule ℝ Seam:=⟨⟩
instance:Inhabited Seam:=⟨0⟩
def inclusion:Seam →ₗ[ℝ] Profile where
 toFun:=toProfile
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
variable (p q:Seam)
lemma nonneg_def:0≤p ↔ ∀ z,0≤p z := .rfl
@[simp] lemma inclusion_apply:inclusion p=p.toProfile:=rfl
@[simp] lemma toProfile_zero:toProfile 0=0:=rfl
@[simp] lemma toProfile_add:(p+q).toProfile=p.toProfile+q.toProfile:=rfl
@[simp] lemma toProfile_sub:(p-q).toProfile=p.toProfile-q.toProfile:=rfl
@[simp] lemma toProfile_neg:(-p).toProfile = -p.toProfile:=rfl
@[simp] lemma toProfile_smul (c:ℝ):(c•p).toProfile=c•p.toProfile:=rfl
@[simp] lemma toProfile_nsmul (c:ℕ):(c•p).toProfile=c•p.toProfile:=rfl
@[simp] lemma toProfile_zsmul (c:ℤ):(c•p).toProfile=c•p.toProfile:=rfl
@[simp] lemma toProfile_sum {ι:Type*} (s:Finset ι) (p:ι → Seam):
  (∑ i∈s,p i).toProfile = ∑ i∈s,(p i).toProfile:=map_sum inclusion p s
def atLevelModule (F:Level):Submodule ℝ Seam:=
 (Profile.atLevelModule F).comap inclusion
@[simp] lemma mem_atLevelModule {F:Level}:p∈atLevelModule F ↔ p.AtLevel F := .rfl
def transpose:Seam:=⟨_,p.smooth.transpose⟩
@[simp] lemma toProfile_transpose:p.transpose.toProfile=p.toProfile.transpose:=rfl
@[simp] lemma transpose_transpose:p.transpose.transpose=p:=
 toProfile_injective p.toProfile.transpose_transpose
variable (z:TimeAxis)
def left:Seam:=⟨_,p.smooth.left z⟩
def right:Seam:=⟨_,p.smooth.right z⟩
def U:Seam:=⟨_,p.smooth.U z⟩
@[simp] lemma toProfile_left:(p.left z).toProfile=p.toProfile.left z:=rfl
@[simp] lemma toProfile_right:(p.right z).toProfile=p.toProfile.right z:=rfl
@[simp] lemma toProfile_U:(p.U z).toProfile=p.toProfile.U z:=rfl
end Seam
end CurveBSD.BSD.P2
section
open scoped ContDiff
namespace CurveBSD.BSD.P2
open P1
variable {a:ℝ}
namespace Profile
private lemma finite_range_raw {f:TimeAxis → ℝ} {F:Level}
  (h:Function.FactorsThrough f F.resTime):
  (Set.range (fun g t => f ⟨t,g⟩)).Finite:=by
 refine (Set.finite_range (fun g t => f (F.liftTime ⟨t,g⟩))).subset ?_
 rintro _ ⟨g,rfl⟩
 exact ⟨F.res g,funext fun _ => h (F.resTime_liftTime _)⟩
private lemma compact_raw_decay {f:TimeAxis → ℝ}
  (hl : ∃ F:Level,Function.FactorsThrough f F.resTime)
  (hs : ∀ g,ContDiff ℝ ∞ (fun t => f ⟨t,g⟩))
  (hc : ∃ L, ∀ z,f z≠0 → |z.t| ≤ L) (a:ℝ):
  P1.HasDecay a (fun g t => f ⟨t,g⟩):=by
 obtain ⟨F,hl⟩:=hl
 obtain ⟨L,hc⟩:=hc
 refine .of_compact (finite_range_raw hl) hs (fun g => ?_)
 exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  (fun _ ht => abs_le.mp (hc _ ht))
def rawFibers (p:Profile) (g:GQ) (t:ℝ):ℝ:=p ⟨t,g⟩
private lemma decay_exp_half {u:GQ → ℝ → ℝ} (h:P1.HasDecay a u)
  {c b:ℝ} (hc : |c| = 1/2) (hb:b=a-1/2):
  P1.HasDecay b ((fun _ t => Real.exp (c*t))*u) ∧
  ∀ k,P1.decayNorm b k ((fun _ t => Real.exp (c*t))*u) ≤
   3^k*P1.decayNorm a k u:=by
 have:b = -|c| + a:=by rw [hc,hb]; ring
 rw [this]
 refine ⟨(P1.HasDecay.exp c).mul h,fun k => ((P1.HasDecay.exp c).norm_mul h k).trans ?_⟩
 refine mul_le_mul_of_nonneg_right ?_ (P1.decayNorm_nonneg ..)
 refine (mul_le_mul_of_nonneg_left (P1.HasDecay.norm_exp c k) (by positivity)).trans ?_
 rw [← mul_pow,hc]
 norm_num
private lemma signal_eq (p:Profile):
  p.signal=(fun _ t => Real.exp (1/2*t))*p.rawFibers:=by
 ext g t
 change Real.exp (t/2)*_=Real.exp (1/2*t)*_
 rw [show 1/2*t=t/2 by ring]
 rfl
lemma rawFibers_eq (p:Profile):
  p.rawFibers=(fun _ t => Real.exp (-(1/2)*t))*p.signal:=by
 ext g t
 rw [signal_eq]
 simp [← mul_assoc, ← Real.exp_add]
variable {p:Profile}
lemma HasDecay.of_raw (h:P1.HasDecay (a+1/2) p.rawFibers):p.HasDecay a:=by
 rw [HasDecay,signal_eq]
 exact (decay_exp_half h (by norm_num) (by ring)).1
lemma HasDecay.rawFibers (h:p.HasDecay a):P1.HasDecay (a-1/2) p.rawFibers:=by
 rw [rawFibers_eq]
 exact (decay_exp_half h.decay (by norm_num) rfl).1
lemma Smooth.contDiff (hp:p.Smooth) (g:GQ):ContDiff ℝ ∞ (fun t => p ⟨t,g⟩):=
 (hp.hasDecay le_rfl).rawFibers.smooth g
lemma HasDecay.of_compact (hc:p.Compact)
  (h : ∀ g,ContDiff ℝ ∞ (fun t => p ⟨t,g⟩)):p.HasDecay a:=
 of_raw (compact_raw_decay p.level' h hc _)
lemma Smooth.of_compact (hc:p.Compact)
  (h : ∀ g,ContDiff ℝ ∞ (fun t => p ⟨t,g⟩)):p.Smooth:=
 ⟨1,by norm_num, .of_compact hc h⟩
lemma Smooth.hasDecay_of_compact (hp:p.Smooth) (hc:p.Compact) (a:ℝ):p.HasDecay a:=
 .of_compact hc hp.contDiff
lemma Smooth.continuous (hp:p.Smooth):Continuous p:=by
 obtain ⟨F,hF⟩:=p.level
 apply continuous_iff_continuousAt.mpr
 intro x
 have ha:Continuous (fun z:TimeAxis => p ⟨z.t,x.g⟩):=
  (hp.contDiff x.g).continuous.comp TimeType.continuous_t
 apply ha.continuousAt.congr_of_eventuallyEq
 filter_upwards [(F.continuous_res.comp TimeType.continuous_g).continuousAt
  ((isOpen_discrete {F.res x.g}).mem_nhds rfl)] with y hy
 exact hF (TimeType.ext rfl hy)
end Profile
namespace Seam
lemma continuous (p:Seam):Continuous (fun z => p z):=p.smooth.continuous
def ofRaw (f:TimeAxis → ℝ)
  (hl : ∃ F:Level,Function.FactorsThrough f F.resTime)
  (hd : ∃ a>1/2,P1.HasDecay a (fun g t => Real.exp (t/2)*f ⟨t,g⟩)):Seam where
 toFun:=f
 level':=hl
 meas:=by
  obtain ⟨_,_,h⟩:=hd
  intro g
  have he:(fun t => f ⟨t,g⟩)=fun t =>
    (Real.exp (t/2)*f ⟨t,g⟩)/Real.exp (t/2):=by
   ext t
   rw [mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  rw [he]
  exact (h.smooth g).continuous.measurable.div (by fun_prop)
 tail:=by
  obtain ⟨a,ha,h⟩:=hd
  exact ⟨a,ha,_,fun z => h.le_norm_zero z.g z.t⟩
 smooth:=hd
@[simp] lemma ofRaw_apply (f:TimeAxis → ℝ) (hl hd z):ofRaw f hl hd z=f z:=rfl
def ofCompact (f:TimeAxis → ℝ)
  (hl : ∃ F:Level,Function.FactorsThrough f F.resTime)
  (hs : ∀ g,ContDiff ℝ ∞ (fun t => f ⟨t,g⟩))
  (hc : ∃ L, ∀ z,f z≠0 → |z.t| ≤ L):Seam where
 toFun:=f
 level':=hl
 meas g:=(hs g).continuous.measurable
 tail:=by
  have h:=Profile.compact_raw_decay hl hs hc 0
  refine .of_compact hc ⟨P1.decayNorm 0 0 (fun g t => f ⟨t,g⟩),fun z => ?_⟩
  simpa using h.le_norm_zero z.g z.t
 smooth := .of_compact hc hs
@[simp] lemma ofCompact_apply (f:TimeAxis → ℝ) (hl hs hc z):
  ofCompact f hl hs hc z=f z:=rfl
lemma compact_ofCompact (f:TimeAxis → ℝ) (hl hs hc):
  (ofCompact f hl hs hc).Compact:=hc
def ofSignal (f:GQ → ℝ → ℝ)
  (hl : ∃ F:Level,Function.FactorsThrough f F.res)
  (hd : ∃ a>1/2,P1.HasDecay a f):Seam:=
 ofRaw (fun z => Real.exp (-(z.t/2))*f z.g z.t)
  (by
   obtain ⟨F,hl⟩:=hl
   refine ⟨F,fun x y h => ?_⟩
   have ht:x.t=y.t:=by simpa using congrArg TimeType.t h
   have hg:f x.g=f y.g:=hl (congrArg TimeType.g h)
   dsimp only
   rw [ht,hg])
  (by simpa [← mul_assoc, ← Real.exp_add] using hd)
@[simp] lemma ofSignal_apply (f:GQ → ℝ → ℝ) (hl hd z):
  ofSignal f hl hd z=Real.exp (-(z.t/2))*f z.g z.t:=rfl
@[simp] lemma signal_ofSignal (f:GQ → ℝ → ℝ) (hl hd):
  (ofSignal f hl hd).signal=f:=by
 ext
 simp [Profile.signal,Profile.bal, ← mul_assoc, ← Real.exp_add]
lemma atLevel_ofSignal {f:GQ → ℝ → ℝ} {hl hd} {F:Level}
  (h:Function.FactorsThrough f F.res):(ofSignal f hl hd).AtLevel F:=by
 intro x y he
 have ht:x.t=y.t:=by simpa using congrArg TimeType.t he
 have hg:f x.g=f y.g:=h (congrArg TimeType.g he)
 rw [ofSignal_apply,ofSignal_apply,ht,hg]
end Seam
namespace Seam
def win (p:Seam) (w:ℝ → ℝ)
  (hw:P1.HasDecay 0 (fun _:Unit => w)):Seam:=
 ofRaw (fun z => w z.t*p z)
  (by
   obtain ⟨F,hf⟩:=p.level
   exact ⟨F,fun x y he => congrArg₂ _ (congrArg w
    (by simpa using congrArg TimeType.t he)) (hf he)⟩)
  (by
   obtain ⟨a,ha,h⟩:=p.smooth
   refine ⟨a,ha, ?_⟩
   have:=(hw.reindex (fun _:GQ => ())).mul h.decay
   rw [zero_add] at this
   simp_rw [show ∀ g t,Real.exp (t/2)*(w t*p ⟨t,g⟩)=w t*p.signal g t from
    fun _ _ => mul_left_comm ..]
   exact this)
@[simp] lemma win_apply (p:Seam) (w:ℝ → ℝ) (hw z):p.win w hw z=w z.t*p z:=rfl
lemma atLevel_win {p:Seam} {F:Level} (hp:p.AtLevel F) (w:ℝ → ℝ) (hw):
  (p.win w hw).AtLevel F:=by
 intro x y h
 have:x.t=y.t:=by simpa using congrArg TimeType.t h
 rw [win_apply,win_apply,this,hp h]
lemma signal_win (p:Seam) (w:ℝ → ℝ) (hw):
  (p.win w hw).signal=(fun _ => w)*p.signal:=by
 ext
 exact mul_left_comm ..
end Seam
end CurveBSD.BSD.P2
end
section
open Filter
open scoped ContDiff
namespace CurveBSD.BSD.P2.Profile
open Set Topology Filter Real
private lemma local_bump (F:Level) (x:TimeAxis) {δ:ℝ} (hd:0<δ):
  ∃ p:Profile,0≤p∧p.Smooth∧p.Compact∧p.AtLevel F ∧
   tsupport (p:TimeAxis → ℝ)⊆{y | CloseTime F δ x y} ∧
    ∀ᶠ y in 𝓝 x,1≤p y:=by
 classical
 let f (t:ℝ):=2*smoothTransition (1-((x.t-t)/δ)^2)
 let g (y:TimeAxis):=if F.res x.g=F.res y.g then f y.t else 0
 have hl:Function.FactorsThrough g F.resTime:=by
  intro a b h
  have ht:a.t=b.t:=by simpa using congrArg TimeType.t h
  have hc:F.res a.g=F.res b.g:=congrArg TimeType.g h
  unfold g
  rw [hc,ht]
 have hs (c):ContDiff ℝ ∞ (fun t => g ⟨t,c⟩):=by
  by_cases hc:F.res x.g=F.res c
  · simp only [g,hc,ite_true]
    unfold f
    exact contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))
  · simp only [g,hc,ite_false]
    exact contDiff_const
 have hg (y) (hy:g y≠0):CloseTime F δ x y:=by
  dsimp [g] at hy
  split at hy
  next h =>
   refine ⟨?_,h⟩
   by_contra! ht
   have h':1 ≤ |(x.t-y.t)/δ| := by
    rw [abs_div,abs_of_pos hd,le_div_iff₀ hd,one_mul]
    exact ht.le
   have h'':1≤((x.t-y.t)/δ)^2:=by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ zero_le_one h' 2
   apply hy
   unfold f
   rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr h''),mul_zero]
  · contradiction
 have hc : ∃ L, ∀ z,g z≠0 → |z.t| ≤ L:=by
  refine ⟨|x.t| + δ,fun z hz => ?_⟩
  rw [← add_sub_cancel x.t z.t]
  exact (abs_add_le ..).trans (add_le_add le_rfl (hg z hz).symm.time)
 let p:=Seam.ofCompact g ⟨F,hl⟩ hs hc
 refine ⟨p.toProfile, ?_,p.smooth,hc,hl,?_,?_⟩
 · intro y
   change 0≤g y
   unfold g
   split
   · exact mul_nonneg (by norm_num) (smoothTransition.nonneg _)
   · exact le_rfl
 · refine closure_minimal (fun y hy => hg y hy) ?_
   have e:{y | CloseTime F δ x y} =
     {y:TimeAxis | |x.t-y.t| ≤ δ}∩{y:TimeAxis | F.res x.g=F.res y.g}:=
    Set.ext (fun _ => ⟨fun h => ⟨h.time,h.color⟩,fun h => ⟨h.1,h.2⟩⟩)
   rw [e]
   exact (isClosed_le (continuous_const.sub TimeType.continuous_t).abs continuous_const).inter
    (isClosed_eq continuous_const (F.continuous_res.comp TimeType.continuous_g))
 · have hx:1<p x:=by
    change 1<g x
    norm_num [g,f]
   exact p.continuous.continuousAt (le_mem_nhds hx)
private lemma bump_unclipped (F:Level) {K U:Set TimeAxis} (hK:IsCompact K)
  (h : ∀ x∈K, ∃ δ>0, ∀ y,CloseTime F δ x y → y∈U):
  ∃ p:Profile,0≤p∧p.Smooth∧p.Compact∧p.AtLevel F ∧
   tsupport (p:TimeAxis → ℝ)⊆U ∧ ∀ y∈K,1≤p y:=by
 apply hK.induction_on (p:=fun s => ∃ p:Profile,0≤p∧p.Smooth∧p.Compact ∧
  p.AtLevel F∧tsupport (p:TimeAxis → ℝ)⊆U ∧ ∀ y∈s,1≤p y)
 · exact ⟨0,le_rfl,.zero,.zero,.zero,by change tsupport 0⊆U; simp,by simp⟩
 · rintro _ _ hs ⟨p,a,b,c,d,e,h⟩
   exact ⟨p,a,b,c,d,e,fun y hy => h y (hs hy)⟩
 · rintro _ _ ⟨p,a,b,c,d,e,h⟩ ⟨q,a',b',c',d',e',h'⟩
   refine ⟨p+q,add_nonneg a a',b.add b',c.add c',d.add d',
    (tsupport_add p q).trans (union_subset e e'), ?_⟩
   rintro y (hy|hy)
   · exact (h y hy).trans (le_add_of_nonneg_right (a' y))
   · exact (h' y hy).trans (le_add_of_nonneg_left (a y))
 · intro x hx
   obtain ⟨_,hd,h⟩:=h x hx
   obtain ⟨p,a,b,c,d,e,hp⟩:=local_bump F x hd
   exact ⟨{y | 1≤p y},mem_nhdsWithin_of_mem_nhds hp,
    p,a,b,c,d,fun y hy => h y (e hy),fun _ hy => hy⟩
private lemma bump (F:Level) {K U:Set TimeAxis} (hK:IsCompact K)
  (h : ∀ x∈K, ∃ δ>0, ∀ y,CloseTime F δ x y → y∈U):
  ∃ p:Profile,0≤p∧p.Smooth∧p.Compact∧p.AtLevel F ∧
   tsupport (p:TimeAxis → ℝ)⊆U∧(∀ y∈K,p y=1) ∧ ∀ y,p y≤1:=by
 obtain ⟨q,_,hq,⟨L,hL⟩,hl,hu,hk⟩:=bump_unclipped F hK h
 let f (x:TimeAxis):=smoothTransition (q x)
 have hf:Function.FactorsThrough f F.resTime:=fun _ _ e =>
  congrArg smoothTransition (hl e)
 have hc : ∃ L, ∀ z,f z≠0 → |z.t| ≤ L:=by
  refine ⟨L,fun z hz => hL z (fun e => hz ?_)⟩
  simp [f,e]
 let p:=Seam.ofCompact f ⟨F,hf⟩
  (fun g => smoothTransition.contDiff.comp (hq.contDiff g)) hc
 exact ⟨p.toProfile,fun _ => smoothTransition.nonneg _,p.smooth,hc,hf,
  (tsupport_comp_subset smoothTransition.zero q).trans hu,
  fun y hy => smoothTransition.one_of_one_le (hk y hy),
  fun _ => smoothTransition.le_one _⟩
lemma exists_bump_level (F:Level) {K U:Set TimeAxis}
  (hK:IsCompact K) (hu:IsOpen U) (hs:K⊆U)
  (hl : ∀ x∈U, ∀ y,F.resTime x=F.resTime y → y∈U):
  ∃ p:Profile,0≤p∧p.Smooth∧p.Compact∧p.AtLevel F ∧
   tsupport (p:TimeAxis → ℝ)⊆U∧(∀ y∈K,p y=1) ∧ ∀ y,p y≤1:=by
 apply bump F hK
 intro x hx
 obtain ⟨E,δ,hd,h⟩:=CloseTime.exists_subset (hu.mem_nhds (hs hx))
 exact ⟨δ,hd,fun y hy => hl ⟨y.t,x.g⟩ (h ⟨hy.time,rfl⟩) y (TimeType.ext rfl hy.color)⟩
variable {F:Level} {f:TimeAxis → ℝ}
end CurveBSD.BSD.P2.Profile
end
namespace CurveBSD
open scoped Classical
namespace BSD.P2
open SharedCat
variable {ι:Type} {P:ι → Pencil}
structure Table (P:ι → Pencil) (X:Type*) where
 cut:Pole → X
 jet : ∀ i,(P i).Point → ℝ → X
lemma Table.ext {P:ι → Pencil} {X:Type*} {a₁ a₂:Table P X}
  (h1:a₁.cut=a₂.cut) (h2:a₁.jet=a₂.jet):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Table.mk.injEq]
 exact ⟨h1,h2⟩
namespace Table
variable {X Y:Type*} (t:Table P X)
def raw [SemilatticeInf X] [OrderBot X] (A:Pole):Marker P → ℝ → X
 | .pin d,a =>
   if d.IsPin∧0<d then t.cut (A+a⁺ • d) else if a≤0 then t.cut A else ⊥
 | .jet i x,a => t.jet i x a⊓t.cut A
def prior [SemilatticeInf X] (A:Pole):Table P X where
 cut d:=t.cut (A+d)
 jet i x a:=t.jet i x a⊓t.cut A
def map (φ:X → Y):Table P Y where
 cut d:=φ (t.cut d)
 jet i x a:=φ (t.jet i x a)
structure Same (u:Table P X):Prop where
 cut {A} (ha:0≤A):t.cut A=u.cut A
 jet:t.jet=u.jet
variable [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
structure Models (r:ℝ → Term (Marker P) → ℝ → ℝ) (w:ℝ):Prop where
 sup {A B} (ha:0≤A) (hb:0≤B):t.cut (A⊔B)=t.cut A⊓t.cut B
 size_eq {A} (ha:0≤A):size (t.cut A)=(w-A.width)⁺
 jet_le (i x a):t.jet i x a≤t.cut 0
 law {A} (ha:0≤A):Law (r (w-A.width)) (t.cut A) (t.raw A)
variable {t} {r:ℝ → Term (Marker P) → ℝ → ℝ} {w:ℝ} {A B:Pole}
omit [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
lemma Same.raw {u:Table P X} (h:t.Same u) (ha:0≤A):t.raw A=u.raw A:=by
 funext m a
 cases m
 · rw [Table.raw,Table.raw]; split
   · rename_i hp
     exact h.cut (add_nonneg ha (smul_nonneg (posPart_nonneg _) hp.2.le))
   · rw [h.cut ha]
 · rw [Table.raw,Table.raw,h.jet,h.cut ha]
lemma Models.congr {u:Table P X} (h:t.Models r w) (hs:u.Same t):u.Models r w where
 sup ha hb:=by rw [hs.cut (ha.trans le_sup_left),hs.cut ha,hs.cut hb,h.sup ha hb]
 size_eq ha:=by rw [hs.cut ha,h.size_eq ha]
 jet_le i x a:=by rw [hs.jet,hs.cut le_rfl]; exact h.jet_le ..
 law ha:=by rw [hs.cut ha,hs.raw ha]; exact h.law ha
lemma Models.cut_anti (h:t.Models r w) (ha:0≤A) (hle:A≤B):t.cut B≤t.cut A:=by
 simpa [sup_eq_right.mpr hle] using (h.sup ha (ha.trans hle)).trans_le inf_le_left
lemma Models.prior (h:t.Models r w) (ha:0≤A):
  (t.prior A).Models r (w-A.width) where
 sup hb hc:=by
  dsimp [Table.prior]
  rw [add_sup,h.sup (add_nonneg ha hb) (add_nonneg ha hc)]
 size_eq hb:=by
  dsimp [Table.prior]
  rw [h.size_eq (add_nonneg ha hb),Pole.width_add,sub_add_eq_sub_sub]
 jet_le i x a:=by simp [Table.prior]
 law {B} hb:=by
  have he:(t.prior A).raw B=t.raw (A+B):=by
   funext m a
   cases m
   · simp [raw,Table.prior,add_assoc]
   · simp [raw,Table.prior,inf_assoc,
      inf_eq_right.mpr (h.cut_anti ha (le_add_of_nonneg_right hb))]
  rw [he,← sub_add_eq_sub_sub,← Pole.width_add]
  exact h.law (add_nonneg ha hb)
variable [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
lemma models_map_iff {φ:X → Y} (h:RoomMap φ):
  (t.map φ).Models r w ↔ t.Models r w:=by
 have he (A):(t.map φ).raw A=fun m a => φ (t.raw A m a):=by
  funext m a
  cases m
  · simp [raw,map,apply_ite φ,h.bot]
  · exact (h.inf _ _).symm
 constructor
 · intro ht
   exact {
    sup ha hb:=h.injective (by rw [h.inf]; exact ht.sup ha hb)
    size_eq ha:=by rw [← h.size_eq]; exact ht.size_eq ha
    jet_le i x a:=h.le_iff.mp (ht.jet_le ..)
    law ha:=h.law_iff.mp (by rw [← he]; exact ht.law ha)
   }
 · intro ht
   exact {
    sup ha hb:=by dsimp [map]; rw [ht.sup ha hb,h.inf]
    size_eq ha:=(h.size_eq _).trans (ht.size_eq ha)
    jet_le i x a:=h.mono (ht.jet_le ..)
    law ha:=by rw [he]; exact h.law_iff.mpr (ht.law ha)
   }
end Table
end BSD.P2
end CurveBSD
end
