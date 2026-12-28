import Conjectures.Goldbach.Bsd386Dispersion.Volume079
import Conjectures.Goldbach.Bsd386Dispersion.Volume080
import Conjectures.Goldbach.Bsd386Dispersion.Volume082
import Conjectures.Goldbach.Bsd386Dispersion.Volume083
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.LinearAlgebra.Matrix.Rank
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Approx.Transfer
open Filter Topology
open Reel
variable {N K L M D I:Type} [NormedField K]
abbrev recAt (a:Base) (x:L → D):Reel N K L:=
 record (fun _ => a.place) x
lemma shift_recAt (a b:Base) (x:L → D):
  shift (fun _ => b) (recAt a x)=(recAt (a+b) x:Reel N K L):=
 shift_record_locs (c:=fun _ => a) ..
lemma pull_recAt (a:Base) (x:L → D) (f:M → L):
  pull f (recAt a x)=(recAt a (fun b => x (f b)):Reel N K M):=
 pull_record ..
lemma recAt_pi [Fintype I] (a:Base) (x:L → I → D):
  recAt a x = ∏ i,(recAt a (fun b => x b i):Reel N K L):=by
 have h:=reps_record (L:=D) (K:=K) (I:=N) I (fun _ => a.place)
 simpa [reps_def] using congrArg (fun V => pull x V) h.symm
variable [Finite L] [Finite M]
variable {l:Lens N K} {X:Reel N K L} {Y:Reel N K M}
lemma ranges [Fintype I] (good:l.Good X) {V:I → Reel N K L} {p:ℝ}
  (fee : ∀ i B,X∣B → l.Good B → l.Range B (V i) 0 p):
  l.Range X (∏ i,V i) 0 (Fintype.card I*p):=by
 classical
 suffices ∀ s:Finset I,l.Range X (∏ i∈s,V i) 0 (s.card*p) from by
  simpa using this Finset.univ
 intro s
 induction s using Finset.induction_on with
 | empty => simpa using good.one
 | insert i s h ih =>
    rw [Finset.prod_insert h,mul_comm,Finset.card_insert_of_notMem h,Nat.cast_add, add_mul,Nat.cast_one,one_mul]

    simpa only [zero_add] using ih.mul (fee i _ (dvd_mul_right ..) ih.good)
lemma ups [Fintype I] (good:l.Good X) {V:I → Reel N K L}
  (fee : ∀ i B,X∣B → l.Good B → l.Good (B*V i)∧0≤l.inc B (V i)):
  l.Good (X * ∏ i,V i)∧l.press X≤l.press (X * ∏ i,V i):=by
 classical
 suffices ∀ s:Finset I,l.Good (X * ∏ i∈s,V i) ∧
   l.press X≤l.press (X * ∏ i∈s,V i) from this _
 intro s
 induction s using Finset.induction_on with
 | empty => simpa
 | insert i s h ih =>
    rw [Finset.prod_insert h,mul_comm (V i), ← mul_assoc]
    have t:=fee i _ (dvd_mul_right ..) ih.1
    exact ⟨t.1,ih.2.trans (sub_nonneg.mp t.2)⟩
lemma record_cost (g:l.Good X) {x:L → D} {a:Base} (h:l.Holds X (fun _ => a.place) x)
  (u:Base):
  l.Range X (recAt u x) 0 (dist a u*Real.log (Nat.card (Set.range x))):=by
 have e:Isometry Base.place:=Space.isometry_ofBase
 exact g.record_range h (.of_forall fun _ => (e.dist_eq a u).le)
variable [AddCommGroup D] {x:L → D} {y:M → D} {a b:Base}
omit [Finite L] in
lemma records_eq {z:L → D} (h:l.Holds X (fun _ => a.place) x):
  X*recAt a (x+z) =ᶠ[l.ul] X*recAt a z:=by
 have hz:l.Holds (X*recAt a (x+z)) (fun _ => a.place) z:=by
  have t:=(h.mul _).zip_call
   ((l.holds_record (fun _ => a.place) (x+z)).mul_left X) (fun j k => k-j)
  simpa using t
 have hs:l.Holds (X*recAt a z) (fun _ => a.place) (x+z):=
  (h.mul _).zip_call ((l.holds_record _ z).mul_left X) (·+·)
 exact hz.mul_record.symm.trans (by rw [mul_right_comm]; exact hs.mul_record)
private lemma separates (hx:l.Holds X (fun _ => a.place) x)
  (gx:l.Good X) (gc:l.Good (Y*recAt b y)):
  let J:Reel N K (L×M):=pull Prod.fst X*shift (fun _ => a-b)
   (pull Prod.snd Y*recAt b (fun p => x p.1+y p.2))
  l.Good J∧l.press J=l.press X+l.press (Y*recAt b y):=by
 let s:N → Base:=fun _ => a-b
 have e:pull Prod.fst X*shift (fun _ => a-b)
    (pull Prod.snd Y*recAt b (fun p:L×M => x p.1+y p.2)) =ᶠ[l.ul]
   pull Prod.fst X*pull Prod.snd (shift (fun _ => a-b) (Y*recAt b y)):=by
  rw [pull_shift,map_mul (pull _),pull_recAt]
  simp only [map_mul,shift_recAt,add_sub_cancel,← mul_assoc]
  exact records_eq ((hx.pull _).mul _)
 have h:=gx.prod ((Lens.good_shift s).mpr gc)
 exact ⟨h.1.congr e.symm,(Lens.press_congr e).trans (h.2.trans (by rw [Lens.press_shift]))⟩
private lemma auxiliary {t:ℝ} (tp:0<t) (ht:t≤1)
  (hx:l.Holds X (fun _ => a.place) x) (gx:l.Good X) (gc:l.Good (Y*recAt b y))
  (hm:l.Holds X (fun _ => ((1-t)•a+t•b).place) x)
  (g:l.Good (pull Prod.fst X *
   (pull Prod.snd Y*recAt b (fun p => x p.1+y p.2)))):
  l.press X+l.press (Y*recAt b y)≤l.press (pull Prod.fst X *
   (pull Prod.snd Y*recAt b (fun p => x p.1+y p.2))):=by
 let d:N → Base:=fun _ => a-b
 let e:N → Base:=fun _ => (1-t)•a+t•b-b
 let W:=pull Prod.snd Y*recAt b (fun p:L×M => x p.1+y p.2)
 have r:l.toZoom.Interp t (shift d W) W (shift e W):=by
  simpa only [shift_zero] using
   (Zoom.Interp.refl l.toZoom t W).shift ⟨tp.le,ht⟩ (a:=d) (b:=0) (c:=e)
    (.of_forall fun i => by dsimp [d,e]; module)
 have k:=separates hx gx gc
 have k':=separates hm gx gc
 have le:=Lens.press_interp ⟨tp.le,ht⟩ ((Zoom.Interp.refl _ _ _).mul r) k.1 g k'.1
 unfold d e W at le
 rw [k.2,k'.2] at le
 apply le_of_mul_le_mul_left _ tp
 linarith only [le]
lemma separate (hx:l.Holds X (fun _ => a.place) x)
  (gx:l.Good X) (gc:l.Good (Y*recAt b y))
  (g:l.Good (pair X Y*recAt b (fun p => x p.1+y p.2))):
  l.press X+l.press (Y*recAt b y) ≤
   l.press (pair X Y*recAt b (fun p => x p.1+y p.2)):=by
 let cost:=l.press (pair X Y*recAt b (fun p => x p.1+y p.2))
 let C:=Real.log (Nat.card (Set.range (fun p:L×M => x p.1)))
 let m (t:ℝ):=(1-t)•a+t•b
 have lim:Tendsto (fun t => cost+dist a (m t)*C) (𝓝[>] 0) (𝓝 cost):=by
  have h:Continuous (fun t => cost+dist a (m t)*C):=by unfold m; fun_prop
  simpa [m] using h.continuousAt (x:=0) |>.mono_left nhdsWithin_le_nhds
 apply ge_of_tendsto lim
 filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
 have copy:=record_cost gx hx (m t)
 have hc:=record_cost g (((hx.pull Prod.fst).mul _).mul _) (m t)
 have join:pull Prod.fst (X*recAt (m t) x) *
   (pull Prod.snd Y*recAt b (fun p:L×M => x p.1+y p.2)) =
   pair X Y*recAt b (fun p => x p.1+y p.2)*recAt (m t) (fun p => x p.1):=by
  rw [pair,map_mul,pull_recAt]
  ac_rfl
 have test:=auxiliary ht.1 ht.2 (hx.mul _) copy.good gc
  ((l.holds_record (fun _ => (m t).place) x).mul_left X) (join.symm ▸ hc.good)
 rw [join] at test
 exact (add_le_add_left (sub_nonneg.mp copy.lo) _).trans (test.trans (sub_le_iff_le_add'.mp hc.hi))
end CurveBSD.BSD.H.Approx.Transfer
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
open Limits
variable {X Y:A.C}
private lemma inject (i:X ⟶ Y) [Mono i] (sat:Saturated (imageSubobject i))
  {P:Cut X} (h:Rational P) (ξ):
  cutChi (pushCut i P) ξ=cutChi P ξ:=by
 rw [cutChi,h.cutDeg_push_mono i sat,size_pushCut_mono]
 rfl
private lemma restrict (i:X ⟶ Y) [Mono i] (sat:Saturated (imageSubobject i))
  (V:Cut Y) (ξ):
  Hcut (pullCut i V) ξ=Hcut (pushCut i ⊤⊓V) ξ:=by
 apply le_antisymm
 · refine Hcut_le fun P h le => ?_
   rw [← inject i sat h]
   exact (h.push i).le_Hcut (by rw [← pushCut_pullCut]; exact pushCut_mono i le) _
 · refine Hcut_le fun P h le => ?_
   have k:=(h.pull i).le_Hcut (pullCut_mono i (le.trans inf_le_right)) ξ
   rwa [← inject i sat (h.pull i),pushCut_pullCut,
    inf_eq_right.mpr (le.trans inf_le_left)] at k
private lemma modulo [Bundle Y] (π:X ⟶ Y) [Epi π] (ξ)
  (ker : ∀ P,Rational P → P≤pullCut π ⊥ → cutChi P ξ≤0) (V:Cut Y):
  Hcut (pullCut π V) ξ≤Hcut V ξ ∧
  Hcut V ξ≤Hcut (pullCut π V) ξ-cutChi (pullCut π ⊥) ξ:=by
 have k:=(rational_bot _).pull π
 have e {Q} (h:Rational Q):
   cutChi (pullCut π Q) ξ=cutChi Q ξ+cutChi (pullCut π ⊥) ξ:=by
  unfold cutChi
  rw [h.cutDeg_pull_epi,(rational_bot _).cutDeg_pull_epi,cutDeg_bot,
   size_pullCut_epi,size_pullCut_epi,size_bot]
  ring
 constructor
 · refine Hcut_le fun P h le =>
    le_trans ?_ ((h.push π).le_Hcut (pushCut_le_iff.mpr le) _)
   have c:=k.supermodular h
   have s:=size_inf_add_size_sup (pullCut π ⊥) P
   have z:=ker _ (k.inf h) inf_le_left
   rw [← pullCut_pushCut] at c s
   have d:=e (h.push π)
   unfold cutChi at *
   linear_combination c+ξ*(-s)+d+z
 · exact Hcut_le fun P h le => le_sub_iff_add_le.mpr (by
    rw [← e h]
    exact (h.pull π).le_Hcut (pullCut_mono π le) ξ)
private lemma test_square [Shifts A] [H.Good A] [Bundle X] [Bundle Y]
  {B K:Cut X} {M:Cut Y} (V:Cut Y)
  (hb:Rational B) (hk:Rational K) (hm:Rational M) (w ξ:ℝ)
  (nonpos : ∀ P,Rational P → P≤cylL K Y → cutChi P ξ≤0):
  let S:=cutGrade (B⊓K) B
  |Hcut (((BSD.P2.H.tensorCut B M))⊓box K V) ξ-P2.H.mass S*Hcut (M⊓V) (w+ξ)| ≤
   deviation S w*P2.H.mass Y-cutChi ((BSD.P2.H.tensorCut (B⊓K) M)) ξ:=by
 let D:=B⊓K
 let i:=(sat B).arrow
 let j:=(sat M).arrow
 let π:=(sat D).gradeπ (sat B)
 let S:=cutGrade D B
 have hd:=hb.inf hk
 have satij:Saturated (imageSubobject (i ⊗ₘ j)):=by
  simpa only [Subobject.tensor_def] using hb.saturated.tensor hm.saturated
 have satj:Saturated (imageSubobject j):=by
  simpa [j,imageSubobject_mono] using hm.saturated
 have topi:pushCut i ⊤=B:=(pushCut_arrow_top _).trans hb.liftCut_sat
 have topj:pushCut j ⊤=M:=(pushCut_arrow_top _).trans hm.liftCut_sat
 have low:pullCut π ⊥=pullCut i K:=by
  calc
   _=pullCut i D:=by
    rw [← pullCut_bot_of_mono ((sat D).gradeι (sat B)), ← pullCut_comp,
     Subobject.gradeπ_gradeι,pullCut_comp,pullCut_proj_bot,hd.liftCut_sat]
   _=pullCut i K:=by
    have k:pullCut i B=⊤:=by rw [congrArg (pullCut i) topi.symm,pullCut_pushCut,sup_top_eq]
    rw [pullCut_inf,k,top_inf_eq]
 let J:=Subobject.underlying.obj (sat M)
 have:Bundle ((sat D).grade (sat B)):=hd.bundle_cutGrade _
 have proj:
   pullCut (π ⊗ₘ 𝟙 J) (cylR S (pullCut j V)) =
    pullCut (i ⊗ₘ j) (box K V):=by
  rw [show cylR S (pullCut j V)=orCut ⊥ (pullCut j V) by simp [orCut,cylR]]
  change _=pullCut _ (orCut _ _)
  rw [pullCut_orCut,pullCut_orCut,pullCut_id,low]
 have ker:pushCut (i ⊗ₘ j) (pullCut (π ⊗ₘ 𝟙 J) ⊥)=(BSD.P2.H.tensorCut D M):=by
  rw [pullCut_tensor_bot,pullCut_id,tensorCut_bot,sup_bot_eq,low,
   pushCut_tensor,topj,pushCut_pullCut,topi]
 have h:=modulo (π ⊗ₘ 𝟙 J) ξ (by
  intro P r le
  rw [← inject _ satij r]
  refine nonpos _ (r.push _) ((pushCut_mono _ le).trans ?_)
  rw [ker]; exact tensorCut_mono inf_le_right le_top)
  (cylR S (pullCut j V))
 have top:pushCut (i ⊗ₘ j) ⊤=(BSD.P2.H.tensorCut B M):=
  (congrArg _ (tensorCut_top_top _ _).symm).trans (by rw [pushCut_tensor,topi,topj])
 rw [← inject _ satij ((rational_bot _).pull _),ker,proj,restrict _ satij,top] at h
 have jle : P2.H.mass J ≤ P2.H.mass Y := by
  simpa only [size_pushCut_mono,size_cut_top] using size_cut_le (pushCut j ⊤)
 have:Bundle S:=hd.bundle_cutGrade _
 have g:=cap_lift_bound S (pullCut j V) w ξ
 rw [restrict j satj,topj] at g
 dsimp only
 apply abs_le.mpr
 constructor <;> linarith only [h.1,h.2,(abs_le.mp (g.trans
  (mul_le_mul_of_nonneg_left jle (deviation_nonneg _ _))))]
namespace Lens
variable [Shifts A] [H.Good A] [Neutral X] {T:Tape A} [T.Good]
variable {F:Level} {a:ℝ}
private lemma estimate (q:Lens T a 1)
  {B:Cut (T.obj a)} {M:Cut X} (hb:Rational B) (hm:Rational M)
  (ms:P2.H.mass (cutGrade (B⊓q.k) B)=q.m) (w:ℝ) (V:Cut X):
  |Hcut (((BSD.P2.H.tensorCut B M))⊓box q.k V) q.ξ/q.m-Hcut (M⊓V) w| ≤
   (deviation (cutGrade (B⊓q.k) B) w-cutChi (B⊓q.k) q.ξ)/q.m*P2.H.mass X -
    P2.H.mass (T.obj a)*(cutDeg M/q.m)+q.ξ*P2.H.mass X:=by
 have e:=test_square V hb q.k_rat hm w q.ξ (fun _ => kernel_chi_cyl T a q.lsc)
 dsimp only at e
 rw [ms] at e
 refine (abs_sub_le _ (Hcut (M⊓V) (w+q.ξ)) _).trans (add_le_add ?_ ?_)
 · rw [div_sub' q.pos.ne',abs_div,abs_of_pos q.pos,div_mul_eq_mul_div, ← mul_div_assoc, ← sub_div]
   refine div_le_div_of_nonneg_right (e.trans ?_) q.pos.le
   have r:=hb.inf q.k_rat
   have h:=kernel_chi T a q.lsc r inf_le_right
   unfold cutChi at h ⊢
   rw [r.cutDeg_tensor hm,size_tensorCut]
   linarith only [mul_le_mul_of_nonpos_left (size_cut_le M) h,
    mul_le_mul_of_nonpos_right (size_cut_le (B⊓q.k)) (cutDeg_nonpos M)]
 · rw [← plain_cap, ← plain_cap]
   have k:=(offer 1 []).value_bounds (Arena.cap (M⊓V)) w
    q.ξpos.le
   rw [abs_of_nonneg k.1]; exact k.2
lemma single_limit {p:Profile} (h:p.Lsc) (l:p.AtLevel F)
  (fr:Free (block T a p)) (ha:p.mu<a)
  {M:ℝ → Cut X} (hm:Free M) (V:Cut X):
  Tendsto (fun i => Hcut (((BSD.P2.H.tensorCut (block T a p i.2) (M i.2)))⊓box i.1.k V) i.1.ξ/i.1.m -
   Hcut (M i.2⊓V) (a-p.mu)) (joining T a 1 F) (𝓝 0):=by
 have g:=(((budget (z:=1) h l ha fr).mul_const (P2.H.mass X)).sub
  ((negligible hm.cheap).const_mul (P2.H.mass (T.obj a)))).add
   (((tendsto_ξ T a 1 F).comp fst).mul_const (P2.H.mass X))
 simp only [TimeType.one_R,one_mul,mul_zero,zero_mul,sub_zero,add_zero] at g
 refine squeeze_zero_norm' ?_ g
 filter_upwards [image_size h ha fr] with i e
 rw [Real.norm_eq_abs]
 exact estimate _ (fr.rat _) (hm.rat _) e _ _
end Lens
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable {X:A.C} [Neutral X] [Shifts A] [H.Good A]
private lemma upper_H {U:Cut X} {V:ℕ → Cut X} (lim:Tendsto V atTop (𝓝 U)) (w:ℝ)
  {ε} (he:0<ε):
  ∀ᶠ n in atTop,Hcut (V n) w<Hcut U w+ε:=by
 obtain ⟨b,h⟩:=((force_cap 1 [] w U).1.eventually_lt_const
  (lt_add_of_pos_right _ (half_pos he))).exists
 rw [plain_cap] at h
 have d:Tendsto (fun n => (b:ℝ)*dist (V n) U) atTop (𝓝 0):=by
  simpa using (lim.dist (tendsto_const_nhds (x:=U))).const_mul (b:ℝ)
 filter_upwards [d.eventually_lt_const (half_pos he)] with n hn
 obtain ⟨P,r,l,e⟩:=exists_Hcut (V n) w
 have k:=(Game.score_le _ (Arena.allows_top r) w).trans_lt h
 simp [offer_score] at k
 have g:=(mul_le_mul_of_nonneg_left
  ((dirDist_mono l le_rfl).trans (dirDist_le_dist _ U)) b.coe_nonneg).trans_lt hn
 unfold cutChi at e
 linarith
omit [Shifts A] [H.Good A] in
lemma Free.paired {Y:A.C} [Neutral Y] {B:ℝ → Cut X} {M:ℝ → Cut Y}
  (h:Free B) (k:Free M):Free (fun n => (BSD.P2.H.tensorCut (B n) (M n))):=by
 simp_rw [fun n => tensorCut_eq_inf (B n) (M n)]
 simpa using (h.box (.const (clear_bot Y))).inf ((Free.const (clear_bot X)).box k)
variable {T:Tape A} [T.Good] {a b:ℝ} {F:Level}
open Lens
omit [Shifts A] [H.Good A] [T.Good] in
private lemma full_limit {W:ℝ → Cut X} (h:Free W):
  Tendsto (fun i => Hcut (W i.2) i.1.ξ/i.1.m-size (W i.2))
   (joining T a 1 F) (𝓝 0):=by
 have t:Tendsto (fun i => (i.1.ξ/i.1.m-1)*size (W i.2)) (joining T a 1 F) (𝓝 0):=by
  have g:=((((ratio T a 1 F).comp fst).sub_const 1).abs.mul_const (P2.H.mass X))
  simp only [TimeType.one_R,sub_self,abs_zero,zero_mul] at g
  refine squeeze_zero_norm ?_ g
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (size_nonneg _)]
  exact mul_le_mul_of_nonneg_left (size_cut_le _) (abs_nonneg _)
 have l:=(negligible h.cheap).add t
 rw [add_zero] at l
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le l t ?_ ?_
 · intro i
   have:=div_le_div_of_nonneg_right ((h.rat i.2).le_Hcut le_rfl i.1.ξ) i.1.pos.le
   unfold cutChi at this
   linear_combination this
 · intro i
   have k : Hcut (W i.2) i.1.ξ ≤ i.1.ξ * size (W i.2) :=
    Hcut_le fun P _ le => (add_le_of_nonpos_left (cutDeg_nonpos P)).trans
     (mul_le_mul_of_nonneg_left (size_mono le) i.1.ξpos.le)
   linear_combination (div_le_div_of_nonneg_right k i.1.pos.le)
variable {m p q:Profile} {M:ℝ → Cut (T.obj b)}
private lemma both_sides (h:m.Lsc) (l:m.AtLevel F)
  (fr:Free (block T a m)) (ha:m.mu<a) (hm:Free M)
  (hp:p.Lsc) (lp:p.AtLevel F) (hq:q.Lsc) (inside:q.StrictlyInside p)
  {ε} (he:0<ε):
  ∀ᶠ n in atTop,
   size (((BSD.P2.H.tensorCut (block T a m n) (M n)))⊓wall T a b p) ≤
    Hcut (M n⊓T.kernel b q) (a-m.mu)+ε ∧
   Hcut (M n⊓T.kernel b p) (a-m.mu) ≤
    size (((BSD.P2.H.tensorCut (block T a m n) (M n)))⊓wall T a b q)+ε:=by
 obtain ⟨δ,hd,η,w⟩:=inside.wiggle hq.toBasic lp
 have f r:=full_limit (T:=T) (a:=a) (F:=F)
  ((fr.paired hm).inf (Free.const (wall_clear T a b r)))
 have s r:=single_limit h l fr ha hm (T.kernel b r)
 have lo:=((s q).sub (f p)).eventually_lt_const (by simpa using he:0-0<ε)
 have hi:=((f q).sub (s p)).eventually_lt_const (by simpa using he:0-0<ε)
 have:(focus T a 1 F).NeBot:=focus_ne _ _ _ ((Profile.mu_nonneg h.nonneg).trans_lt ha)
 obtain ⟨t,k,i⟩:=((eventually_curry_iff.mp (lo.and hi)).and (Lens.near hd)).exists
 filter_upwards [k] with n hn
 let U:=(BSD.P2.H.tensorCut (block T a m n) (M n))
 constructor
 · have l:wall T a b p≤box t.k (T.kernel b q):=
    wall_le T _ _ t.lsc.toBasic hq.toBasic (w.test i)
   linarith only [hn.1,div_le_div_of_nonneg_right (Hcut_mono (inf_le_inf_left U l) t.ξ) t.pos.le]
 · have l:Hcut (U⊓box t.k (T.kernel b p)) t.ξ≤Hcut (U⊓wall T a b q) t.ξ:=
    Hcut_le fun Y r le =>
     (compare T a b w hp.nonneg t.lsc i r (le.trans inf_le_right)).trans
      ((r.inf (wall_clear ..).rational).le_Hcut (inf_le_inf_right _ (le.trans inf_le_left)) _)
   linarith only [hn.2,div_le_div_of_nonneg_right l t.pos.le]
lemma capacity (h:m.Lsc) (fr:Free (block T a m)) (hm:Free M) (hp:p.Lsc):
  Tendsto (fun n =>
   size (((BSD.P2.H.tensorCut (block T a m n) (M n)))⊓wall T a b p) -
    Hcut (M n⊓T.kernel b p) (a-m.mu)) atTop (𝓝 0):=by
 rcases le_or_gt a m.mu with ha|ha
 · refine tendsto_const_nhds.congr fun n => ?_
   rw [block,(T.kernel_eq_bot_iff a ((Profile.right_nonneg ..).mpr h.nonneg)).mpr
    (by simpa using ha), ← plain_cap,value_zero _ _ _ (sub_nonpos.mpr ha)]
   simp
 obtain ⟨F,l,lp⟩:=m.common_level p
 obtain ⟨q,o,k,t⟩:=hp.exhaust lp
 have le n:=(k n).2.2.le hp.nonneg
 have wallt:=wall_limit T a b o le (fun n => (k n).1) t
 have kt:=T.tendsto_kernel b hp.nonneg (.of_forall fun n => (k n).1.nonneg)
  (exhaust_mass (fun n => (k n).1.nonneg) le (.of_forall t))
 refine Metric.tendsto_nhds.mpr fun ε he => ?_
 obtain ⟨i,d,z⟩:=((Metric.tendsto_nhds.mp wallt _ (half_pos he)).and
  (upper_H kt (a-m.mu) (half_pos he))).exists
 filter_upwards [both_sides h l fr ha hm hp lp (k i).1 (k i).2.2 (half_pos he)]
  with n hn
 rw [Real.dist_eq,sub_zero,abs_lt]
 constructor
 · have r:=dist_inf_left_le (wall T a b (q i)) (wall T a b p) ((BSD.P2.H.tensorCut (block T a m n) (M n)))
   linarith only [hn.2,(size_sub_le_dist ..).trans_lt (r.trans_lt d)]
 · let V:=T.kernel b p
   let W:=T.kernel b (q i)
   have vw:V≤W:=T.kernel_antitone b (k i).1.nonneg (le i)
   have s:=Hcut_super (M n⊓W) V (a-m.mu)
   rw [inf_assoc,inf_eq_right.mpr vw] at s
   linarith only [s,z,hn.1,Hcut_mono
    (sup_le (inf_le_right (a:=M n)) vw) (a-m.mu)]
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good] (a b:ℝ)
variable {p m n:Profile} {F:Level}
def count (p m n:Profile):=
 size (((BSD.P2.H.tensorCut (T.kernel a m) (T.kernel b n)))⊓wall T a b p)
omit [H.Good A] in
private lemma count_zero (p:Profile):count T a b p 0 0=size (wall T a b p):=by
 simp [count]
omit [Shifts A] [H.Good A] [T.Good] in
private lemma count_flip (p m n:Profile):
  count T a b p m n=count T b a p.transpose n m:=by
 rw [count,count,← wall_flip,← pushCut_braiding (T.kernel a m),← pushCut_inf,size_pushCut_mono]
omit [H.Good A] in
private lemma fresh:Free (block T a 0):=by
 unfold block
 simpa using Free.const (clear_top (T.obj a))
lemma wall_rank (hp:p.Lsc):size (wall T a b p)=Hcut (T.kernel b p) a:=by
 have k:=capacity .zero (fresh T a) (fresh T b) hp
 simp [block] at k
 exact sub_eq_zero.mp k
private lemma trace_amount (hm:m.Lsc) (fm:Free (block T a m))
  (hn:n.Lsc) (fn:Free (block T b n)) (hp:p.Lsc):
  Tendsto (fun i => Hcut (block T b n i⊓T.kernel b p) (a-m.mu))
   atTop (𝓝 (count T a b p m n)):=by
 have k:=capacity hm fm fn hp
 have r:=(((Act.kernel T a hm.nonneg).tensor (Act.kernel T b hn.nonneg)).inf
  (Act.clear (wall_clear T a b p))).rank
 replace k:=k.const_sub (count T a b p m n)
 rw [sub_zero] at k
 refine k.congr fun i => ?_
 have e:=r (low i)
 simp only [Profile.right_one] at e
 rw [count,← e]
 unfold block
 abel
private lemma erase (hm:m.Lsc) (fm:Free (block T a m))
  (hn:n.Lsc) (fn:Free (block T b n)) (hp:p.Lsc):
  count T a b p m n=count T (a-m.mu) b p 0 n:=by
 refine tendsto_nhds_unique (trace_amount T a b hm fm hn fn hp) ?_
 simpa using trace_amount T (a-m.mu) b .zero (fresh ..) hn fn hp
private lemma approximate (hm : 0 ≤ m) :
  ∃ r:ℕ → Profile,(∀ k,(r k).Lsc)∧(∀ k,Free (block T a (r k))) ∧
   (∀ k,(r k).mu=m.mu) ∧
   Tendsto (fun k => T.kernel a (r k)) atTop (𝓝 (T.kernel a m)):=by
 obtain ⟨d,_,pos,lim⟩:=exists_seq_strictAnti_tendsto (0:ℝ)
 choose r l e h f using fun k => polish T a hm (pos k)
 exact ⟨r,l,f,e,tendsto_iff_dist_tendsto_zero.mpr
  (squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_comm ..).trans_le (h k)) lim)⟩
lemma delete (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : p.Lsc) :
  count T a b p m n=size (wall T (a-m.mu) (b-n.mu) p):=by
 obtain ⟨r,l,f,e,h⟩:=approximate T a hm
 obtain ⟨s,k,g,u,t⟩:=approximate T b hn
 have lim:Tendsto (fun i => count T a b p (r i) (s i)) atTop (𝓝 (count T a b p m n)):=
  continuous_size.continuousAt.tendsto.comp (
   (continuous_tensorCut.continuousAt.tendsto.comp (h.prodMk_nhds t)).inf_nhds tendsto_const_nhds)
 refine tendsto_nhds_unique lim (tendsto_const_nhds.congr fun i => ?_)
 symm
 rw [erase T a b (l i) (f i) (k i) (g i) hp,count_flip,
  erase T _ _ (k i) (g i) .zero (fresh ..) hp.transpose,count_flip,count_zero,
  Profile.transpose_transpose,e,u]
private lemma wall_passes (hp:p.Lsc) (lp:p.AtLevel F):
  T.Passes F (fun z => T.kernel b (p.right z)) (wall T a b p):=by
 intro ε he
 obtain ⟨q,_,k,t⟩:=hp.exhaust lp
 have lim:=T.tendsto_kernel b hp.nonneg (.of_forall fun n => (k n).1.nonneg)
  (exhaust_mass (fun n => (k n).1.nonneg) (fun n => (k n).2.2.le hp.nonneg) (.of_forall t))
 obtain ⟨n,d⟩:=(Metric.tendsto_nhds.mp lim _ he).exists
 obtain ⟨δ,hd,_,w⟩:=(k n).2.2.wiggle (k n).1.toBasic lp
 refine ⟨δ,hd,fun z r hr _ i => ?_⟩
 have hs:=hr.right z⁻¹
 have e:=(Act.clear (wall_clear T a b p)).dir
  ((Act.kernel T a hs.nonneg).pair (Act.kernel T b hp.nonneg)) z
 rw [Profile.right_one,Profile.right_one,Profile.right_right,
  inv_mul_cancel,Profile.right_one] at e
 change dirDist _ (box (T.kernel a r) _)≤_
 rw [e]
 have le:=wall_le T a b hs (k n).1.toBasic
  (w.test (by simpa using i.right z⁻¹))
 refine (dirDist_mono le le_rfl).trans ?_
 rw [dir_box_right]
 have nn:=Profile.mu_nonneg hr.nonneg
 refine mul_le_mul ?_ ((dirDist_le_dist ..).trans d.le) (dirDist_nonneg ..) nn
 rw [T.mass_obj,T.size_kernel a hs.nonneg,Profile.mu_right,sub_le_iff_le_add']
 exact sup_le (by linarith [le_posPart (a-r.mu)]) (add_nonneg (posPart_nonneg _) nn)
lemma identify (hp:p.Lsc):T.diag a b p=wall T a b p:=by
 obtain ⟨F,lp⟩:=p.level
 have h:=T.orbit_kernel b hp.nonneg lp
 symm
 refine eq_of_le_of_size_le (((T.sections _ _).passes_iff h).mp
  (wall_passes T a b hp lp)) ?_
 rw [diag,(T.sections _ _).size h,wall_rank T a b hp]
lemma conclude (hp:p.Lsc) (lp:p.AtLevel F):T.Diagonal F p where
 Hcut_zero b:=kernel_vanish T b hp
 transpose a b:=by rw [identify T a b hp,identify T b a hp.transpose,wall_flip]
 prior_rect hm hn hf hg h a b:=by
  rw [identify T a b hp]
  exact wall_prior T a b hm.nonneg hn.nonneg hf hg h
 generation {a b _} h:=by
  rw [identify T a b hp]
  exact packets T a b lp h
 prior_size hm hn a b:=by
  rw [identify T a b hp,identify T _ _ hp,inf_comm]
  exact delete T a b hm.nonneg hn.nonneg hp
 compare {q} hq _ inside:=by
  obtain ⟨δ,d,_,w⟩:=inside.wiggle hq.toBasic lp
  refine ⟨δ,d,fun {f} hf _ i a b => ?_⟩
  rw [identify T a b hp,identify T a b hq]
  refine ⟨wall_le T a b hf.toBasic hq.toBasic (w.test i),fun Y r le => ?_⟩
  have h:=compare T a b w hp.nonneg hf i r le
  unfold cutChi at h
  unfold dirDist
  linarith
end BSD.P2.Tape.K10.Far
end CurveBSD
end
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory
namespace BSD.P2.Tape
open CurveBSD.BSD.P2.H SharedCat
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable {F:Level} {p:Profile}
lemma diagonal (hp:p.Lsc) (hF:p.AtLevel F):T.Diagonal F p:=by
 exact K10.Far.conclude T hp hF
lemma clear_diag (a b) (hp:0≤p):Clear (T.diag a b p):=
 let ⟨_,hF⟩:=p.level
 (T.core_kernel b hp hF).clear_Γ a
lemma size_diag (a b) (hp:0≤p):
  size (T.diag a b p)=Hcut (T.kernel b p) a:=
 let ⟨_,hF⟩:=p.level
 (T.core_kernel b hp hF).size_Γ a
lemma pull_radix_left_diag {a a'} (r:Nat.Primes) (h:a≤a') (b) (hp:0≤p):
  pullCut (T.radix r a a' ▷ T.obj b) (T.diag a' b p)=T.diag a b p:=
 let ⟨_,hF⟩:=p.level
 (T.core_kernel b hp hF).pull_radix_Γ r h
lemma diag_sup (a b) {q:Profile} (hp:0≤p) (hq:0≤q):
  T.diag a b (p⊔q)=T.diag a b p⊓T.diag a b q:=by
 obtain ⟨_,hFp,hFq⟩:=p.common_level q
 rw [diag,T.kernel_sup b hp hq]
 exact (T.core_kernel b hp hFp).Γ_inf (T.core_kernel b hq hFq) a
lemma Hcut_kernel_zero (b) (hp:p.Lsc):Hcut (T.kernel b p) p.nu=0:=
 let ⟨_,hF⟩:=p.level
 (T.diagonal hp hF).Hcut_zero b
lemma transpose_diag (a b) (hp:p.Lsc):
  pushCut (β_ _ _).hom (T.diag a b p)=T.diag b a p.transpose:=by
 obtain ⟨_,hF⟩:=p.level
 exact (T.diagonal hp hF).transpose a b
lemma diag_prior_le_rect (a b) (hp:p.Lsc) {m n f g:Profile}
  (hm:m.Basic) (hn:n.Basic) (hf:f.Basic) (hg:g.Basic) (h:p.TestPair f g):
  T.diag a b p⊓((BSD.P2.H.tensorCut (T.kernel a m) (T.kernel b n)))≤T.rect a b (m+f) (n+g):=by
 obtain ⟨_,hF⟩:=p.level
 exact (T.diagonal hp hF).prior_rect hm hn hf hg h a b
lemma diag_le_rect (a b) (hp:p.Lsc) {f g:Profile}
  (hf:f.Basic) (hg:g.Basic) (h:p.TestPair f g):
  T.diag a b p≤T.rect a b f g:=by
 have hz:Profile.Basic 0:=⟨le_rfl,0,by simp⟩
 have he:=T.diag_prior_le_rect a b hp hz hz hf hg h
 rwa [kernel_zero,kernel_zero,tensorCut_top_top,inf_top_eq,zero_add,zero_add] at he
lemma le_diag_of_packets {a b} {Z:Cut (T.obj a ⊗ T.obj b)}
  (hp:p.Lsc) (hF:p.AtLevel F)
  (h : ∀ f g:Profile,f.AtLevel F → g.AtLevel F → f.IsPacket → g.IsPacket →
   p.StrictPair f g → Z≤T.rect a b f g):Z≤T.diag a b p:=
 (T.diagonal hp hF).generation h
lemma size_diag_inf_tensor_kernel (a b) (hp:p.Lsc) {m n:Profile}
  (hm:m.Basic) (hn:n.Basic):
  size (T.diag a b p⊓((BSD.P2.H.tensorCut (T.kernel a m) (T.kernel b n)))) =
   size (T.diag (a-m.mu) (b-n.mu) p):=by
 obtain ⟨_,hF⟩:=p.level
 exact (T.diagonal hp hF).prior_size hm hn a b
lemma diag_compare {q:Profile} (hp:p.Lsc) (hq:q.Lsc)
  (hpF:p.AtLevel F) (hqF:q.AtLevel F) (h:q.StrictlyInside p):
  ∃ δ>0, ∀ {f:Profile},f.Lsc → f.AtLevel F → f.Within F 1 δ → ∀ a b,
   T.diag a b p≤T.rect a b f q ∧
   ∀ Z:Cut (T.obj a ⊗ T.obj b),Rational Z → Z≤T.rect a b f p →
    cutDeg Z+f.nu*dirDist Z (T.diag a b q)≤cutDeg (Z⊓T.diag a b q):=
 (T.diagonal hp hpF).compare hq hqF h
end BSD.P2.Tape
end CurveBSD
end
noncomputable section
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
def wind (A:Arith) [Shifts A] (F:Level) (v:Place F) (s:ℝ) (y:TimeAxis):Depth A:=
 A.shiftAt F ((F.res y.g)⁻¹•v) (y.R*s)
lemma wind_one [Shifts A] {v:Place F} {s:ℝ}:wind A F v s 1=A.shiftAt F v s:=by simp [wind]
structure Knot (F:Level) (X:A.C) where
 Y:A.C
 neutral:Neutral Y
 f:X ⟶ Y
 v:Place F
 s:ℝ
 pos:0<s
noncomputable instance projection1704L48p1:BsdAux.TypeOf (@Knot.neutral) := @Knot.neutral
def Knot.place [Shifts A] (k:Knot F X) (y:TimeAxis):Subobject X:=
 ((wind A F k.v k.s y).down k.Y).pull k.f
def Knot.pin (k:Knot F X) (T:Tape A) (w:ℝ):Cut (T.obj w ⊗ X):=
 pullCut (_ ◁ k.f) (cylL (T.cut w (k.s•(Cell.place F k.v).pole)) k.Y)
def patch [Shifts A] (K:Finset (Knot F X)) (y:TimeAxis):Subobject X:=
 K.inf fun k => k.place y
def braid (T:Tape A) (K:Finset (Knot F X)) (w:ℝ):Cut (T.obj w ⊗ X):=
 K.inf fun k => k.pin T w
variable (T:Tape A) (K L:Finset (Knot F X)) (k:Knot F X)
def Knot.pre (f:Y ⟶ X) (k:Knot F X):Knot F Y:={ k with f:=f ≫ k.f }
section
variable [Shifts A] (y:TimeAxis)
@[simp] lemma patch_empty:patch (∅ : Finset (Knot F X)) y=⊤:=by simp [patch]
lemma patch_insert [DecidableEq (Knot F X)]:
  patch (insert k K) y=k.place y⊓patch K y:=
 Finset.inf_insert
lemma patch_union [DecidableEq (Knot F X)]:
  patch (K∪L) y=patch K y⊓patch L y:=
 Finset.inf_union
lemma Knot.liftCut_place:liftCut (k.place y)=⊤:=by simp [place,liftCut_pull]
lemma liftCut_patch:liftCut (patch K y)=⊤:=by
 classical
 induction K using Finset.induction with
 | empty => simp
 | insert k K _ ih => rw [patch_insert,liftCut_inf,k.liftCut_place,ih,inf_idem]
lemma patch_pre [DecidableEq (Knot F Y)] (f:Y ⟶ X):
  patch (K.image (Knot.pre f)) y=(patch K y).pull f:=by
 classical
 induction K using Finset.induction with
 | empty => simp
 | insert k K _ ih =>
   rw [Finset.image_insert,patch_insert,patch_insert,ih,Subobject.pull_inf]
   simp [Knot.place,Knot.pre,Subobject.pull_comp]
end
section
variable (w:ℝ)
@[simp] lemma braid_empty:T.braid (∅ : Finset (Knot F X)) w=⊤:=by simp [braid]
lemma braid_insert [DecidableEq (Knot F X)]:
  T.braid (insert k K) w=k.pin T w⊓T.braid K w:=
 Finset.inf_insert
lemma braid_union [DecidableEq (Knot F X)]:
  T.braid (K∪L) w=T.braid K w⊓T.braid L w:=
 Finset.inf_union
lemma braid_pre [DecidableEq (Knot F Y)] (f:Y ⟶ X):
  T.braid (K.image (Knot.pre f)) w=pullCut (_ ◁ f) (T.braid K w):=by
 classical
 induction K using Finset.induction with
 | empty => simp
 | insert k K _ ih =>
   rw [Finset.image_insert,braid_insert,braid_insert,ih,pullCut_inf]
   simp [Knot.pin,Knot.pre,pullCut_comp]
variable [Neutral X] [T.Base]
end
end BSD.P2.Tape
namespace BSD.P2.H
open SharedCat
variable {A:Arith} {X Y Z:A.C}
lemma GapLE.H0_le {L M:Subobject X} {r:ℝ} (h:GapLE L M r) (a:ℝ):
  H0 (L:A.C) a≤H0 (M:A.C) a+r:=by
 refine H0_sub_le_of_le fun S le => ?_
 have h':=h.mono le le_rfl
 refine (sub_le_iff_le_add'.mp ?_)
 refine (sub_le_sub_left (subchi_le_H0_sub (inf_le_right (a:=S)) a) _).trans ?_
 change subdeg S+_-(subdeg (S⊓M)+_)≤_
 rw [← size_liftCut, ← size_liftCut,liftCut_inf,inf_eq_left.mpr h'.lift, add_sub_add_right_eq_sub, ← dgap_eq]

 exact h'.le
open Abelian.PullbackToBiproductIsKernel in
lemma neutral_pullback [Neutral X] [Neutral Y] [Neutral Z] (f:X ⟶ Z) (g:Y ⟶ Z):
  Neutral (pullback f g):=
 let e:pullback f g ≅ Limits.kernel (biprod.desc f (-g)):=
  (isLimitPullbackToBiproduct f g).conePointUniqueUpToIso (limit.isLimit _)
 Neutral.of_iso e inferInstance
end BSD.P2.H
end CurveBSD
end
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
structure Shuttle (T:Tape A) (F:Level) (X:A.C) where
 N:A.C
 neutral:Neutral N
 s:Cut N
 f:N ⟶ X
 core:T.Core F s
 rat:Rational s
 inj:s⊓pullCut f ⊥=⊥
noncomputable instance projection1710L42p1:BsdAux.TypeOf (@Shuttle.neutral) := @Shuttle.neutral
namespace Shuttle
variable {T:Tape A} {F E:Level} {X Y Z:A.C} (P:T.Shuttle F X)
def web:Subobject X:=(sat P.s).push P.f
def thread (y:TimeAxis):Subobject X:=(sat (T.tr y P.s)).push P.f
def strand (w:ℝ):Cut (T.obj w ⊗ X):=
 pushCut (_ ◁ P.f) (T.Γ w P.s)
lemma lift_web:liftCut P.web=pushCut P.f P.s:=by
 rw [web,liftCut_push,P.rat.liftCut_sat]
lemma size_lift_web:size (liftCut P.web)=size P.s:=by
 rw [P.lift_web,size_pushCut,P.inj,size_bot,sub_zero]
lemma iso_web:
  ∃ e:(sat P.s:A.C) ≅ P.web,e.hom ≫ P.web.arrow=(sat P.s).arrow ≫ P.f:=by
 have:Mono ((sat P.s).arrow ≫ P.f):=by
  rw [← Subobject.kernel_eq_bot_iff,Subobject.kernel_comp]
  apply Subobject.push_injective (sat P.s).arrow
  rw [Subobject.push_pull,imageSubobject_mono,Subobject.mk_arrow,Subobject.push_bot,
   ← le_bot_iff,(saturated_bot _).le_iff,liftCut_bot,le_bot_iff,
   liftCut_inf,P.rat.liftCut_sat, ← pullCut_bot,P.inj]
 refine ⟨Subobject.isoOfMkEq ((sat P.s).arrow ≫ P.f) P.web ?_,by simp [Subobject.isoOfMkEq]⟩
 rw [← imageSubobject_mono]
 rfl
lemma subdeg_web:subdeg P.web=cutDeg P.s:=
 deg_iso P.iso_web.choose.symm
section Sections
variable [Neutral X] [Shifts A] [H.Good A] [T.Good]
lemma clear_strand (w:ℝ):Clear (P.strand w):=
 (P.core.clear_Γ w).push _
lemma size_strand (w:ℝ):size (P.strand w)=H0 (P.web:A.C) w:=by
 have bz (Y:A.C) [Neutral Y]:T.Γ w (⊥:Cut Y)=⊥:=by
  simp [T.Γ_of_clear (clear_bot Y),H.cylR]
 rw [strand,size_pushCut, ← bz X, ← (T.core_bot F).Γ_pull,
  ← P.core.Γ_inf ((T.core_bot F).pull _),P.inj,bz,size_bot,sub_zero,P.core.size_Γ,
  ← H0_iso P.iso_web.choose,P.rat.H0_sat]
def move (y:TimeAxis):T.Shuttle F X where
 N:=P.N
 neutral:=P.neutral
 s:=T.tr y P.s
 f:=P.f
 core:=P.core.tr_mem y
 rat:=(P.core.rational_tr y).mpr P.rat
 inj:=by
  have k:=(clear_bot X).pull P.f
  rw [← T.tr_clear k y, ← P.core.tr_inf (T.core_clear _ k),P.inj,
   T.tr_clear (clear_bot _) y]
omit [Neutral X] in
@[simp] lemma thread_one:P.thread 1=P.web:=by rw [thread,P.core.tr_one]; rfl
lemma lift_thread (y:TimeAxis):liftCut (P.thread y)=T.tr y (liftCut P.web):=by
 rw [P.lift_web,P.core.tr_push]
 exact (P.move y).lift_web
lemma subdeg_thread (y:TimeAxis):subdeg (P.thread y)=y.R*subdeg P.web:=by
 rw [P.subdeg_web, ← P.core.degree_tr P.rat]
 exact (P.move y).subdeg_web
end Sections
section
variable [Neutral X] {s:Cut X} (hs:T.Core F s) (rs:Rational s)
end
section
variable (j:X ⟶ Y) (Q:T.Shuttle F Y)
lemma fiber_inj:
  (pullCut (pullback.fst (P.f ≫ j) Q.f) P.s⊓pullCut (pullback.snd _ _) Q.s)
   ⊓ pullCut (pullback.fst _ _ ≫ P.f) ⊥=⊥:=by
 let a:=pullback.fst (P.f ≫ j) Q.f
 let b:=pullback.snd (P.f ≫ j) Q.f
 let z:=(pullCut a P.s⊓pullCut b Q.s)⊓pullCut (a ≫ P.f) ⊥
 have za:z≤pullCut a ⊥:=by
  rw [← P.inj,pullCut_inf, ← pullCut_comp]
  exact inf_le_inf inf_le_left le_rfl
 have sq:IsPullback a b (P.f ≫ j) Q.f := .of_hasPullback ..
 have zb:z≤pullCut b ⊥:=by
  rw [← Q.inj,pullCut_inf, ← pullCut_comp, ← sq.w,pullCut_comp]
  exact le_inf (inf_le_of_left_le inf_le_right) (za.trans (pullCut_mono _ bot_le))
 change z=⊥
 rw [pullCut,Subobject.pull_bot,Subobject.le_kernel_iff] at za zb
 rw [← Subobject.mk_arrow z, ← imageSubobject_mono,Subobject.image_eq_bot_iff]
 exact (sq.map A.η).hom_ext (za.trans zero_comp.symm) (zb.trans zero_comp.symm)
variable [Neutral Y] [Shifts A] [H.Good A] [T.Good]
def splice:T.Shuttle F X where
 N:=pullback (P.f ≫ j) Q.f
 neutral:=neutral_pullback ..
 s:=pullCut (pullback.fst _ _) P.s⊓pullCut (pullback.snd _ _) Q.s
 f:=pullback.fst _ _ ≫ P.f
 core:=by
  have:=neutral_pullback (P.f ≫ j) Q.f
  exact (P.core.pull _).inf (Q.core.pull _)
 rat:=(P.rat.pull _).inf (Q.rat.pull _)
 inj:=fiber_inj ..
end
section
variable [Shifts A] [H.Good A] [T.Good] [Neutral Y]
  (j:X ⟶ Y) (Q:T.Shuttle F Y)
private lemma chain {C:Type*} [Category* C] [Abelian C]
  {U B D M N:C} (a:U ⟶ B) (b:U ⟶ D) (f:B ⟶ M) (g:D ⟶ N) (k:M ⟶ N)
  (sq:IsPullback a b (f ≫ k) g)
  (s:Subobject B) (t:Subobject D):
  (s.pull a⊓t.pull b).push (a ≫ f)=s.push f⊓(t.push g).pull k:=by
 rw [inf_comm,Subobject.push_comp,Subobject.push_inf_pull,
  Subobject.push_pull_of_isPullback sq.flip,inf_comm,Subobject.pull_comp,
  Subobject.push_inf_pull]
lemma thread_splice (y:TimeAxis):
  (P.splice j Q).thread y=P.thread y⊓(Q.thread y).pull j:=by
 have:=neutral_pullback (P.f ≫ j) Q.f
 have r:=(P.core.rational_tr y).mpr P.rat
 have t:=(Q.core.rational_tr y).mpr Q.rat
 simp only [thread,splice]
 rw [(P.core.pull _).tr_inf (Q.core.pull _),P.core.tr_pull,Q.core.tr_pull,
  (r.pull _).sat_inf (t.pull _),r.sat_pull,t.sat_pull]
 exact chain _ _ _ _ _ (.of_hasPullback ..) _ _
lemma web_splice:
  (P.splice j Q).web=P.web⊓Q.web.pull j:=by
 simpa only [thread_one] using P.thread_splice j Q 1
end
def Link (Q:T.Shuttle F X):Prop:=
 ∃ h:P.N ⟶ Q.N,h ≫ Q.f=P.f∧P.s≤pullCut h Q.s
lemma link_inj {Q:T.Shuttle F X} (h:P.N ⟶ Q.N) (eq:h ≫ Q.f=P.f):
  P.s⊓pullCut h ⊥=⊥:=by
 apply le_bot_iff.mp
 refine (inf_le_inf le_rfl ?_).trans_eq P.inj
 rw [← eq,pullCut_comp]
 exact pullCut_mono _ bot_le
variable [Neutral X] [Shifts A] [H.Good A] [T.Good] (Q:T.Shuttle F X)
def meet:=P.splice (𝟙 X) Q
lemma web_meet:(P.meet Q).web=P.web⊓Q.web:=by
 rw [meet,web_splice,Subobject.pull_id]
lemma links:(P.meet Q).Link P∧(P.meet Q).Link Q:=
 ⟨⟨pullback.fst _ _,rfl,inf_le_left⟩,
  ⟨pullback.snd _ _,(pullback.condition (f:=P.f ≫ 𝟙 _)).symm.trans (by
    simp only [meet,splice,Category.comp_id]),inf_le_right⟩⟩
end Shuttle
namespace Shuttle
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good] (F:Level) (X:A.C) [Neutral X]
end Shuttle
end Tape
end BSD.P2
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
namespace Shuttle
variable {T:Tape A} (P:T.Shuttle F X)
def Paired:Prop := ∃ g:P.N ≅ X ⊞ X,g.hom ≫ biprod.fst=P.f
def adjust (e:X ≅ Y):T.Shuttle F Y:=
 { P with f:=P.f ≫ e.hom,inj:=by rw [pullCut_comp,pullCut_bot_of_mono,P.inj] }
lemma paired_adjust {P:T.Shuttle F X} (h:P.Paired) (e:X ≅ Y):
  (P.adjust e).Paired:=by
 obtain ⟨g,eq⟩:=h
 exact ⟨g ≪≫ biprod.mapIso e e,by simp [adjust, ← eq]⟩
lemma thread_adjust (e:X ≅ Y) (y:TimeAxis):
  (P.adjust e).thread y=(P.thread y).push e.hom:=Subobject.push_comp ..
variable [Shifts A] [H.Good A] [T.Good] (Y:A.C) [Neutral Y]
def amplify:T.Shuttle F (Y ⊗ X) where
 N:=Y ⊗ P.N
 neutral:=inferInstance
 s:=cylR Y P.s
 core:=P.core.cylR Y
 rat:=(rational_top Y).tensor P.rat
 f:=Y ◁ P.f
 inj:=by
  rw [← tensorCut_bot (⊤:Cut Y) X,pullCut_whiskerLeft,
   cylR, ← tensorCut_inf,P.inj,tensorCut_bot]
lemma paired_amplify {P:T.Shuttle F X} (h:P.Paired):
  (P.amplify Y).Paired:=by
 obtain ⟨g,eq⟩:=h
 have:=preservesBinaryBiproducts_of_preservesBiproducts (tensorLeft Y)
 refine ⟨(tensorLeft Y).mapIso g ≪≫ (tensorLeft Y).mapBiprod X X, ?_⟩
 let G:=tensorLeft Y
 change (G.map g.hom ≫ (G.mapBiprod X X).hom) ≫ biprod.fst=G.map P.f
 rw [← eq,G.map_comp,Category.assoc,G.mapBiprod_hom,biprod.lift_fst]
lemma thread_amplify (y:TimeAxis):
  (P.amplify Y).thread y=(Subobject.tensor ⊤ (P.thread y)):=by
 simp only [thread,amplify]
 rw [P.core.tr_cylR,cylR,((P.core.rational_tr y).mpr P.rat).sat_top_tensor,
  Subobject.push_tensor_whiskerLeft]
end Shuttle
lemma down_amplify (X Y:A.C) (d:Depth A):
  d.down (Y ⊗ X)=(Subobject.tensor ⊤ (d.down X)):=by
 rw [Depth.down_tensor,Subobject.top_tensor,Depth.down,Subobject.fmap_image]
 rfl
lemma amplify_near {T:Tape A} [Shifts A] [H.Good A] [T.Good] {P:T.Shuttle F X}
  {y:TimeAxis} {d:Depth A} {r:ℝ} (h:DNear (P.thread y) (d.down X) r)
  (Y:A.C) [Neutral Y] (e:Y ⊗ X ≅ Z):
  DNear (((P.amplify Y).adjust e).thread y) (d.down Z) (P2.H.mass Y*r):=by
 have k:(d.down _).push e.hom=d.down Z:=by
  rw [← d.onSub_top, ← d.onSub_push,Subobject.push_top,
   Subobject.image_eq_top_iff.mpr inferInstance,d.onSub_top]
 rw [Shuttle.thread_adjust,Shuttle.thread_amplify, ← k,down_amplify]
 exact DNear.push ⟨h.fwd.top_tensor Y,h.bwd.top_tensor Y⟩ _
end BSD.P2.Tape
end CurveBSD
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
namespace Envelope
open P2.H SharedCat Functor.LaxMonoidal Functor.Monoidal
private lemma criterion {A:Arith} {X:A.C} [Bundle X] (u:Cut X) (r:ℝ):
  ↑r≤cutD X u ↔ ∃ V:Subobject X,V.fmap A.η=u∧r≤P2.H.deg (V:A.C):=by
 rw [cutD_apply,le_cutDegree]
 constructor
 · rintro ⟨h,h'⟩; exact ⟨sat u,h.liftCut_sat,h'⟩
 · rintro ⟨V,rfl,h⟩
   exact ⟨rational_liftCut _,h.trans (subdeg_le_cutDeg _)⟩
private lemma coe_ext {a b:WithBot ℝ} (h : ∀ r:ℝ, ↑r≤a ↔ ↑r≤b):a=b:=by
 apply le_antisymm
 · cases a
   · exact bot_le
   · exact (h _).mp le_rfl
 · cases b
   · exact bot_le
   · exact (h _).mpr le_rfl
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  {s:Scheme D F}
  [MonoidalCategory G] [SymmetricCategory G] [TensorExact G]
  [F.Braided]
  [Length.Complete G] [Length.Multiplicative G] [Linear ℚ G]
namespace Seed
variable [Fact s.Framed] (K:Seed s)
private def cuts {X:K.C} (h:Bundle X):Degree (Subobject (K.η.obj X)):=
 @cutD K.aboveData.arith X ⟨h⟩
variable {K} {X Y:K.C} {A B:Interval s}
private lemma criterion' (h:Bundle X) (u:Subobject (K.η.obj X)) (r:ℝ):
  ↑r≤K.cuts h u ↔ ∃ V:Subobject X,V.fmap K.η=u∧r≤K.deg V:=
 @criterion K.aboveData.arith X ⟨h⟩ u r
private lemma cuts_j (u:Subobject A.g):
  K.cuts (K.bundle_j A) u=A.dg u:=
 coe_ext fun _ => (criterion' ..).trans (K.realized u _)
private lemma cuts_iso (h:Bundle X) (i:K.j.obj A ≅ X):
  A.dg.Iso (K.cuts h) (Subobject.pushOrderIso (K.η.map i.hom)) where
 size_eq x:=size_push_of_mono (K.η.map i.hom) x
 deg_eq u:=by
  change K.cuts h (u.push (K.η.map i.hom))=A.dg u
  apply coe_ext
  intro r
  rw [criterion', ← K.realized]
  constructor
  · rintro ⟨V,e,hv⟩
    refine ⟨V.push i.inv,?_,by rwa [deg_push]⟩
    rw [Subobject.fmap_push,e, ← Subobject.push_comp, ← K.η.map_comp,
     Iso.hom_inv_id,K.η.map_id,Subobject.push_id]
  · rintro ⟨V,rfl,hv⟩
    exact ⟨V.push i.hom,Subobject.fmap_push ..,by rwa [deg_push]⟩
private def prodIso (i:K.j.obj A ≅ X) (j:K.j.obj B ≅ Y):
  K.j.obj (A ⊗ B) ≅ X ⊗ Y:=
 (μIso K.j A B).symm ≪≫ (i ⊗ᵢ j)
section
omit [Length.Multiplicative G] [Linear ℚ G]
private lemma prod_map (i:K.j.obj A ≅ X) (j:K.j.obj B ≅ Y):
  K.η.map (prodIso i j).hom=(K.η.map i.hom ⊗ₘ K.η.map j.hom) ≫ μ K.η _ _:=by
 symm
 rw [μ_natural]
 have w:i.hom ⊗ₘ j.hom=μ K.j A B ≫ (prodIso i j).hom:=
  (Iso.hom_inv_id_assoc (μIso K.j A B) _).symm
 rw [w,K.η.map_comp, ← Category.assoc,K.mul,Category.id_comp]
private def cutTensor (u:Subobject (K.η.obj X)) (v:Subobject (K.η.obj Y)):=
 imageSubobject ((u.arrow ⊗ₘ v.arrow) ≫ μ K.η X Y)
private lemma tensor_eq (i:K.j.obj A ≅ X) (j:K.j.obj B ≅ Y)
  (u:Subobject (K.η.obj (K.j.obj A))) (v:Subobject (K.η.obj (K.j.obj B))):
  (u.tensor v).push (K.η.map (prodIso i j).hom) =
   cutTensor (u.push (K.η.map i.hom)) (v.push (K.η.map j.hom)):=by
 rw [prod_map,Subobject.push_comp,Subobject.push_tensor,Subobject.tensor_def,
  ← Subobject.image_comp]
 rfl
end
private lemma frame (hX:Bundle X) (hY:Bundle Y):
  Frame (K.cuts hX) (K.cuts hY) (K.cuts (hX.tensor hY))
   (fun u => cutTensor u ⊤) (fun v => cutTensor ⊤ v):=by
 obtain ⟨A,⟨a⟩⟩:=hX.exists_iso
 obtain ⟨B,⟨b⟩⟩:=hY.exists_iso
 let i:=a.symm
 let j:=b.symm
 refine (A.frame B).iso (cuts_iso _ i) (cuts_iso _ j) (cuts_iso _ (prodIso i j)) ?_ ?_
 · intro x
   have e:=tensor_eq i j x ⊤
   rw [show Subobject.push (K.η.map j.hom) ⊤=⊤ from
    map_top (Subobject.pushOrderIso _)] at e
   exact e
 · intro y
   have e:=tensor_eq i j ⊤ y
   rw [show Subobject.push (K.η.map i.hom) ⊤=⊤ from
    map_top (Subobject.pushOrderIso _)] at e
   exact e
private lemma compat (K:Seed s):FrameCompat K.aboveData.arith where
 frame X Y hX hY:=frame (X:=X) (Y:=Y) hX.isZero_of_sub_torsion hY.isZero_of_sub_torsion
variable (K)
noncomputable local instance projection1681L144p1:BsdAux.TypeOf (@preservesBinaryBiproduct_of_preservesBiproduct) := @preservesBinaryBiproduct_of_preservesBiproduct
private def sumIso (A B:Interval s):K.j.obj A ⊞ K.j.obj B ≅ K.j.obj (A.add B):=
 (biprod.uniqueUpToIso _ _ (isBinaryBilimitOfPreserves K.j (A.biBilimit B))).symm
open CurveBSD.BSD.H.Bundles.Envelope.Interval
variable {U V:R} (x:D.Mark U) (y:D.Mark V)
private def addIso:
  K.j.obj (of s x) ⊞ K.j.obj (of s y) ≅ K.j.obj (of s (D.add x y)):=
 K.sumIso _ _ ≪≫ K.j.mapIso (strong_add_of x y).iso
section
omit [MonoidalCategory G] [SymmetricCategory G] [TensorExact G] [F.Braided]
 [Length.Complete G] [Length.Multiplicative G] [Linear ℚ G] [Fact s.Framed]
private lemma add_inl:K.η.map (biprod.inl ≫ (K.addIso x y).hom)=F.map biprod.inl:=by
 have w:biprod.inl ≫ (K.sumIso (of s x) (of s y)).hom =
   K.j.map (bi (of s x) (of s y)).inl:=biprod.inl_desc _ _
 rw [addIso,Iso.trans_hom, ← Category.assoc,w,Functor.mapIso_hom,K.η.map_comp,
  η_j,η_j,generic_bi_inl,Strong.generic_iso]
 simp
 exact biprod.inl_desc (F.map (biprod.inl:U ⟶ U ⊞ V)) (F.map (biprod.inr:V ⟶ U ⊞ V))
private lemma add_inr:K.η.map (biprod.inr ≫ (K.addIso x y).hom)=F.map biprod.inr:=by
 have w:biprod.inr ≫ (K.sumIso (of s x) (of s y)).hom =
   K.j.map (bi (of s x) (of s y)).inr:=biprod.inr_desc _ _
 rw [addIso,Iso.trans_hom, ← Category.assoc,w,Functor.mapIso_hom,K.η.map_comp,
  η_j,η_j,generic_bi_inr,Strong.generic_iso]
 simp
 exact biprod.inr_desc (F.map (biprod.inl:U ⟶ U ⊞ V)) (F.map (biprod.inr:V ⟶ U ⊞ V))
private lemma lift_iff (f:F.obj U ⟶ F.obj V):
  (∃ g:K.j.obj (of s x) ⟶ K.j.obj (of s y),K.η.map g=f) ↔
   s.degree x ⊤ ≤ s.degree (D.add x y) (graphCut F f) := by
 rw [← dg_add_of, ← dg_of]
 change _ ↔ Integral (of s x) (of s y) f
 constructor
 · rintro ⟨g,rfl⟩
   exact K.integral g
 · intro h
   let g:of s x ⟶ of s y:=⟨f,h⟩
   exact ⟨K.j.map g,K.η_j g⟩
private lemma structural {x:D.Mark U} {y:D.Mark V} {i} (h:D.Structural x y i):
  ∃ e:K.j.obj (of s x) ≅ K.j.obj (of s y),K.η.map e.hom=F.map i.hom:=
 ⟨K.j.mapIso (strong_of h).iso,K.η_j _⟩
end
private def productIso:
  K.j.obj (of s x) ⊗ K.j.obj (of s y) ≅ K.j.obj (of s (D.mul x y)):=
 μIso K.j _ _ ≪≫ K.j.mapIso (strong_mul_of x y).iso
private def oneIso:𝟙_ K.C ≅ K.j.obj (of s D.one):=
 εIso K.j ≪≫ K.j.mapIso strong_one.iso
section
omit [Length.Multiplicative G] [Linear ℚ G]
private lemma product:
  μ K.η _ _ ≫ K.η.map (K.productIso x y).hom=μ F U V:=by
 rw [productIso,Iso.trans_hom,K.η.map_comp, ← Category.assoc,
  μIso_hom,K.mul,Category.id_comp]
 exact K.η_j _
private lemma one:ε K.η ≫ K.η.map K.oneIso.hom=ε F:=by
 rw [oneIso,Iso.trans_hom,K.η.map_comp, ← Category.assoc,
  εIso_hom,K.unit,Category.id_comp]
 exact K.η_j _
end
private def interpret:s.Interpret where
 category:=K.asFiberCat
 structureOver:=K.aboveData
 fiber x:=FiberObj.data (K.j.obj (of s x))
private lemma cut_symbol (u:Subobject (F.obj U)):
  K.cuts (K.bundle_j (of s x)) u=s.degree x u:=
 (cuts_j (K:=K) (A:=of s x) u).trans (by rw [dg_of])
section
omit [MonoidalCategory G] [SymmetricCategory G] [TensorExact G] [F.Braided]
 [Length.Complete G] [Length.Multiplicative G] [Linear ℚ G] [Fact s.Framed]
private lemma pre_is_kernel {u:Subobject A.g} (h:A.dg.Rat u):
  Nonempty (kernel (K.j.map (A.quo h)) ≅ K.j.obj (A.pre h)):=by
 have e:kerSet (A.quo h)=u:=by
  change kernelSubobject u.proj=_
  rw [← Subobject.pull_bot,Subobject.pull_proj_bot]
 have aux : ∀ {v} (hv:A.dg.Rat v),v=u → (A.pre hv)=(A.pre h):=by
  rintro _ _ rfl
  rfl
 rw [← aux (rat_kerSet (A.quo h)) e]
 exact ⟨(PreservesKernel.iso K.j (A.quo h)).symm ≪≫ K.j.mapIso
  ((kernelIsKernel _).conePointUniqueUpToIso (incIsKernel _))⟩
omit [Length G] in
private lemma quotient_ker {V W:G} (f:V ⟶ W) [Epi f]:
  ∃ e:(kernelSubobject f).quot ≅ W,(kernelSubobject f).proj ≫ e.hom=f:=by
 let q:=cokernel.desc _ f (kernelSubobject_arrow_comp _)
 have h:(kernelSubobject f).proj ≫ q=f:=cokernel.π_desc ..
 have:Epi q:=epi_of_epi_fac h
 have:Mono q:=by
  rw [← Subobject.kernel_eq_bot_iff]
  apply Subobject.pull_injective (kernelSubobject f).proj
  rw [← Subobject.kernel_comp,h,Subobject.pull_proj_bot]
 have:IsIso q:=isIso_of_mono_of_epi _
 exact ⟨asIso q,h⟩
private lemma as_suffix (A:Interval s):
  ∃ (u:Subobject (of s A.a).g) (h:(of s A.a).dg.Rat u)
   (v:Subobject ((of s A.a).pre h).g) (hv:((of s A.a).pre h).dg.Rat v),
   Nonempty ((((of s A.a).pre h).suf hv) ≅ A):=by
 let u:=Subobject.mk A.i
 have h:(of s A.a).dg.Rat u:=by
  rw [dg_of,show u=A.lift ⊤ by rw [Band.lift_top,imageSubobject_mono]]
  exact A.top
 let B:=(of s A.a).pre h
 let e:B.g ≅ A.m:=Subobject.underlyingIso A.i
 have he:e.hom ≫ A.i=u.arrow:=by
  rw [← cancel_epi e.inv,Iso.inv_hom_id_assoc]
  exact (Subobject.underlyingIso_arrow A.i).symm
 let v:=kernelSubobject (e.hom ≫ A.q)
 have hv:B.dg.Rat v:=by
  change ((of _ _).pre h).dg v≠⊥
  rw [dg_pre,dg_of,show v.push u.arrow=A.lift ⊥ from ?_]
  · exact A.bot
  dsimp only [v]
  rw [Subobject.kernel_comp, ← he,Subobject.push_comp,
   Subobject.push_pull_of_epi,Band.lift,Subobject.pull_bot]
 refine ⟨u,h,v,hv, ?_⟩
 obtain ⟨e',he'⟩:=quotient_ker (e.hom ≫ A.q)
 have:IsIso B.q:=
  inferInstanceAs <| IsIso (pullback.fst u.arrow (𝟙 _))
 have eb:B.i=B.q ≫ u.arrow:=by
  change pullback.snd u.arrow (𝟙 _) ≫ 𝟙 _=pullback.fst u.arrow (𝟙 _) ≫ _
  rw [pullback.condition]
 have st:(B.suf hv).Strong A e':=by
  refine ⟨Iso.refl _,asIso B.q ≪≫ e,D.refl A.a, ?_, ?_⟩
  · change B.i ≫ F.map (𝟙 _)=(B.q ≫ e.hom) ≫ A.i
    rw [eb,F.map_id,Category.comp_id,Category.assoc,he]
  · change (B.q ≫ v.proj) ≫ e'.hom=(B.q ≫ e.hom) ≫ _
    rw [Category.assoc,he',Category.assoc]
 exact ⟨st.iso⟩
private lemma exists_interval (X':K.C) (b:Bundle X'):
  ∃ (V:R) (v:D.Mark V) (M:K.C) (i:M ⟶ K.j.obj (of s v)) (q:M ⟶ X'),
   Mono i∧Bundle (cokernel i)∧Epi q:=by
 obtain ⟨A,⟨e⟩⟩:=b.exists_iso
 obtain ⟨u,h,v,hv,⟨d⟩⟩:=as_suffix A
 let B:=of s A.a
 let f:=K.j.map (B.quo h)
 obtain ⟨c⟩:=K.pre_is_kernel h
 haveI:Epi (K.j.map ((B.pre h).quo hv)):=K.epi_quo (A:=B.pre h) hv
 haveI:IsIso (K.j.map d.hom):=K.j.map_isIso d.hom
 exact ⟨_,A.a,kernel f,kernel.ι f,
  c.hom ≫ K.j.map ((B.pre h).quo hv) ≫ K.j.map d.hom ≫ e.inv,
  inferInstance,(K.bundle_j _).sub (Abelian.factorThruCoimage _),inferInstance⟩
end
private def model:s.Model where
 toInterpret:=K.interpret
 frameCompat:=K.compat
 bundle_obj x:=⟨K.bundle_j (of s x)⟩
 cutDegree_obj x u:=K.cut_symbol x u
 addIso:=K.addIso
 generic_inl:=K.add_inl
 generic_inr:=K.add_inr
 mulIso:=K.productIso
 generic_mulIso:=K.product
 oneIso:=K.oneIso
 generic_oneIso:=K.one
 structural:=K.structural
 lift_iff:=K.lift_iff
 exists_interval X' b:=by
  obtain ⟨V,v,M,i,q,m,s,e⟩:=K.exists_interval X' b.isZero_of_sub_torsion
  exact ⟨V,v,M,i,q,m,⟨s⟩,e⟩
end Seed
lemma exists_model (s:Scheme D F) (h:s.Framed):Nonempty s.Model:=by
 have:Fact s.Framed:=⟨h⟩
 obtain ⟨K⟩:=seed_exists s
 exact ⟨K.model⟩
end Envelope
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  (s:Scheme D F)
variable [MonoidalCategory G] [SymmetricCategory G] [Linear ℚ G] [TensorExact G]
  [Length.Complete G] [Length.Multiplicative G] [F.Braided]
lemma Scheme.exists_model (h:s.Framed):Nonempty s.Model:=by
 exact Envelope.exists_model s h
end BSD.H.Bundles
end CurveBSD
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter Topology
namespace BSD.Common
abbrev PLine (R:Type) [CommRing R]:=PS R Bool
namespace PLine
open PS
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable (i:Bool)
def tuple (z:S) (j:Bool):S:=if j=i then 1 else z
@[simp] theorem tuple_same (z:S):tuple i z i=1:=by simp [tuple]
@[simp] theorem tuple_other (z:S):tuple i z (!i)=z:=by cases i <;> simp [tuple]
@[simp] theorem tuple_map (z:S) (f:S →+* T) (j):
  f (tuple i z j)=tuple i (f z) j:=by
 by_cases h:j=i <;> simp [tuple,h]
def std (z:S):Point Bool S:=
 (ChartPt.of (tuple i z) (tuple_same i z)).val
lemma inChart (z:S):(std i z).InChart i:=
 (ChartPt.of _ _).property
lemma coords (z:S):(std i z).Coords (tuple i z):=by
 simpa [std] using (ChartPt.of (tuple i z) (tuple_same i z)).coords
lemma inChart_other (z:S):(std i z).InChart (!i) ↔ IsUnit z:=by
 rw [(coords i z).inChart_iff,tuple_other]
@[simp] theorem map_std (z:S) (f:S →+* T):
  (std i z).map f=std i (f z):=by
 apply ((coords i z).map f).unique
 simp_rw [tuple_map]
 exact coords ..
lemma std_injective:Function.Injective (std i (S:=S)):=by
 intro x y e
 have h:=coords i x
 rw [e] at h
 simpa using h.cross (coords i y) (!i) i
lemma std_normed {x:Point Bool S} (h:x.InChart i):
  std i (h.normed (!i))=x:=by
 have e:tuple i (h.normed (!i))=h.normed:=by
  funext j
  rcases show j=i∨j = !i from by cases i <;> cases j <;> simp with rfl|rfl <;> simp
 exact (coords _ _).unique (e.symm ▸ h.coords)
lemma range_std (x:Point Bool S):
  x∈Set.range (std i) ↔ x.InChart i:=by
 refine ⟨?_,fun h => ⟨_,std_normed i h⟩⟩
 rintro ⟨z,rfl⟩;exact inChart i z
lemma std_eq_flip (x y:S):
  std i x=std (!i) y ↔ x*y=1:=by
 constructor
 · intro e
   have h:=coords i x
   rw [e] at h
   have c:=h.cross (coords (!i) y) (!i) i
   cases i <;> simpa [tuple] using c
 · intro e
   have u:IsUnit x:=IsUnit.of_mul_eq_one _ e
   obtain ⟨z,hz⟩:=(range_std _ _).mpr ((inChart_other i x).mpr u)
   have h:=coords i x
   rw [← hz] at h
   have c:=h.cross (coords (!i) z) (!i) i
   have:x*z=1:=by cases i <;> simpa [tuple] using c
   exact (u.mul_left_cancel (this.trans e.symm)) ▸ hz.symm
def stdHom (R:Type) [CommRing R] (i:Bool):
  (GS.Ga R).space ⟶ PLine R where
 app _:=std i
 naturality _ _ _:=(map_std ..).symm
def chartHom (R:Type) [CommRing R] (i:Bool):
  (GS.Ga R).space ⟶ chart R i where
 app _ z:=⟨std i z,inChart i z⟩
 naturality _ _ _:=Subtype.ext (map_std ..).symm
instance:IsIso (chartHom R i):=
 (Sch.isIso_iff_app _).mpr fun _ =>
  ⟨fun _ _ h => std_injective i (congrArg Subtype.val h),
   fun x => ⟨_,Subtype.ext (std_normed i x.property)⟩⟩
instance:IsOpenImmersion (stdHom R i).scheme.left:=by
 have:IsIso (chartHom R i).scheme.left:=
  inferInstanceAs (IsIso (((Sch.toOver R) ⋙ Over.forget _).map (chartHom R i)))
 rw [show stdHom R i=chartHom R i ≫ incl R i by rfl,Sch.scheme_comp,Over.comp_left]
 infer_instance
instance:(PS R Bool).IsCurve where
 exists_model:=
  ⟨(PS R Bool).model,by
   simpa [Nat.card_eq_fintype_card] using PS.smoothOfRelativeDimension R Bool,
   inferInstanceAs (IsProper (PS R Bool).scheme.hom),
   inferInstanceAs (GeometricallyIntegral (PS R Bool).scheme.hom)⟩
variable {K:Type} [Field K]
lemma not_inChart_iff (x:Point Bool K):
  ¬ x.InChart (!i) ↔ x=std i 0:=by
 constructor
 · intro h
   obtain ⟨j,k⟩:=x.exists_inChart
   have:j=i:=by cases i <;> cases j <;> simp_all
   subst j
   obtain ⟨z,rfl⟩:=(range_std i x).mpr k
   simp [inChart_other] at h
   rw [h]
 · rintro rfl
   simp [inChart_other]
lemma coord_eq_zero {f:R →+* K} (x:(PLine R).pt f):
  (PS.coord R i).app x=0 ↔ x=std (!i) 0:=by
 rw [← not_ne_iff, ← LineBundle.Section.spansAt_field,PS.spansAt]
 simpa using not_inChart_iff (!i) x
def optionMap:Option K → (PLine K).pts K
 | none => std false 0
 | some z => std true z
lemma option_bijective:Function.Bijective (optionMap (K:=K)):=by
 constructor
 · rintro (_|x) (_|y)
   · simp
   · intro h
     simpa using (std_eq_flip false _ _).mp h
   · intro h
     simpa using (std_eq_flip true _ _).mp h
   · exact fun e => congrArg some (std_injective true e)
 · intro x
   by_cases h:Point.InChart x true
   · obtain ⟨z,rfl⟩:=(range_std true x).mpr h
     exact ⟨some z,rfl⟩
   · exact ⟨none,((not_inChart_iff false x).mp h).symm⟩
open PowerSeries Sch
lemma arcOrder_std (z:K⟦X⟧):
  (PLine K).arcOrder (std i z)=(z-C (constantCoeff z)).order:=
 ((stdHom K i).arcOrder_app z).trans (arcOrder_ga z)
noncomputable local instance projection1903L182p1:BsdAux.TypeOf (@smooth_dim_curve) := @smooth_dim_curve
lemma regular_std (a:K):
  (PLine K).RegularArc (std i (C a+X)):=by
 rw [← arcOrder_eq_one,arcOrder_std]
 simp
def param (a:K):(PLine K).Param (std i a):=
 (regular_std i a).param (by
  change (std i (C a+X)).map (constantCoeff (R:=K))=_
  rw [map_std]; simp)
def frame (a:K):
  ((hyperplane K Bool).fiber (param i a).arc).Frame:=
 (coords i (C a+X)).frame
lemma taylor (a:K) (j:Bool):
  (hyperplane K Bool).taylor (param i a).arc (frame i a) (PS.coord K j) =
   tuple i (C a+X) j:=
 (coords i _).frame_coord j
lemma order_center:
  (PS.coord K i).order (std (!i) 0)=1:=by
 rw [LineBundle.Section.order_param_smooth _ (param (!i) 0) (frame (!i) 0),taylor]
 cases i <;> simp [tuple]
lemma order_else {x:(PLine K).pts K} (h:x≠std (!i) 0):
  (PS.coord K i).order x=0:=
 LineBundle.Section.order_eq_zero.mpr (mt (coord_eq_zero i x).mp h)
end PLine
namespace Sch
variable {K:Type} [Field K] [IsAlgClosed K]
variable {X Y:Sch K}
section
variable [AlgebraicGeometry.IsIntegral X.scheme.left] [SmoothOfRelativeDimension 1 X.scheme.hom]
lemma extend_proper_curve [IsProper Y.scheme.hom] (y:Y.pts X.ff):
  ∃ f:X ⟶ Y,f.onPts _ X.eta=y:=by
 apply Rat.exists_hom
 have a (x:X.pts K):Rat.RegularAt y (X.support x):=
  Y.map_surjective_valuation (X.stalkFF _).comp_algebraMap y
 intro p
 by_cases e:p=genericPoint _
 · subst p
   have:=infinite_points_smooth (X:=X)
   let x:X.pts K:=Classical.ofNonempty
   exact (genericPoint_specializes _).mem_open Rat.isOpen_regularAt (a x)
 · obtain ⟨x,rfl⟩:=exists_support_nongeneric e
   exact a x
lemma exists_nonconstant_curve:
  ∃ z:X.ff,z∉Set.range (algebraMap K X.ff):=by
 by_contra! h
 have:=infinite_points_smooth (X:=X)
 let x:X.pts K:=Classical.ofNonempty
 have b:Function.Bijective (X.stalkFF (X.support x)):=by
  refine ⟨X.stalkFF_injective _,fun z => ?_⟩
  obtain ⟨c,rfl⟩:=h z
  exact ⟨_,(X.stalkFF _).commutes c⟩
 exact IsDiscreteValuationRing.not_isField (X.stalk (X.support x))
  ((RingEquiv.ofBijective _ b).isField (Field.toIsField _))
end
noncomputable local instance projection1903L252p1:BsdAux.TypeOf (@integral_curve) := @integral_curve
noncomputable local instance projection1903L252p2:BsdAux.TypeOf (@proper_curve) := @proper_curve
noncomputable local instance projection1903L252p3:BsdAux.TypeOf (@smooth_dim_curve) := @smooth_dim_curve
def pointConstant (X:Sch K) (y:Y.pts K):X ⟶ Y where
 app i _:=Y.map i rfl y
 naturality _ h _:=(Y.map_map_eq h y).symm
omit [IsAlgClosed K] in
@[simp] theorem pointConstant_eval (y:Y.pts K) (x:X.pts K):
  (pointConstant X y).onPts K x=y:=Y.map_id y
variable [X.IsCurve] [Y.IsCurve]
namespace NatHom
variable (f:X ⟶ Y)
omit [IsAlgClosed K] in
lemma proper_of_curve:IsProper f.scheme.left:=by
 have:IsProper (f.scheme.left ≫ Y.scheme.hom):=by rw [Over.w];infer_instance
 exact .of_comp _ Y.scheme.hom
lemma pointConstant_of_nongeneric
  (h:f.scheme.left (genericPoint _)≠genericPoint _):
  ∃ y,f=pointConstant X y:=by
 obtain ⟨y,e⟩:=exists_support_nongeneric h
 refine ⟨y,hom_ext_eta (map_rational_support ?_).symm⟩
 rw [support_app,support_eta,e]
private lemma generic_fiber {p:X.scheme.left}
  (e:f.scheme.left p=genericPoint _):p=genericPoint _:=by
 by_contra h
 obtain ⟨x,rfl⟩:=exists_support_nongeneric h
 rw [← support_app] at e
 exact support_ne_generic_curve _ e
lemma finite_curve_iff_generic:
  IsFinite f.scheme.left ↔ f.scheme.left (genericPoint _)=genericPoint _:=by
 constructor
 · intro k
   by_contra h
   obtain ⟨y,rfl⟩:=f.pointConstant_of_nongeneric h
   have b:=(pointConstant X y).scheme.left.finite_preimage_singleton (Y.support y)
   have a:(Set.univ:Set (X.pts K)).Finite:=
    (b.preimage support_inj_rational.injOn).subset fun x _ =>
     (support_app _ _).symm.trans (congrArg Y.support (pointConstant_eval y x))
   have:=infinite_points_smooth (X:=X)
   exact Set.infinite_univ a
 · intro h
   have:=f.proper_of_curve
   rw [IsFinite.iff_isProper_and_locallyQuasiFinite]
   refine ⟨this,.of_finite_preimage_singleton _ (fun q => ?_)⟩
   by_cases e:q=genericPoint _
   · subst q
     exact (Set.finite_singleton (genericPoint _)).subset (fun _ => f.generic_fiber)
   exact finite_of_closed ((closed_of_ne_generic e).preimage f.scheme.left.continuous)
    (fun u => e ((show f.scheme.left (genericPoint _)=q from
     u.ge (Set.mem_univ (genericPoint _))).symm.trans h))
lemma pointConstant_of_not_finite (h : ¬ IsFinite f.scheme.left):
  ∃ y,f=pointConstant X y:=
 f.pointConstant_of_nongeneric (mt f.finite_curve_iff_generic.mpr h)
lemma surjective_of_finite_curve [h:IsFinite f.scheme.left]:
  Surjective f.scheme.left:=by
 constructor
 intro p
 exact (genericPoint_specializes p).mem_closed f.scheme.left.isClosedMap.isClosed_range
  ⟨_,f.finite_curve_iff_generic.mp h⟩
lemma finite_curve_iff_onto:
  IsFinite f.scheme.left ↔ Function.Surjective (f.onPts K):=by
 constructor
 · intro h y
   have:=f.surjective_of_finite_curve
   obtain ⟨p,e⟩:=f.scheme.left.surjective (Y.support y)
   have k:p≠genericPoint _:=fun he => support_ne_generic_curve y
    (e.symm.trans (he ▸ f.finite_curve_iff_generic.mp h))
   obtain ⟨x,rfl⟩:=exists_support_nongeneric k
   exact ⟨x,support_inj_rational ((support_app ..).trans e)⟩
 · intro h
   by_contra hn
   obtain ⟨y,rfl⟩:=f.pointConstant_of_not_finite hn
   have:=infinite_points_smooth (X:=Y)
   obtain ⟨z,hz⟩:=exists_ne y
   obtain ⟨x,rfl⟩:=h z
   exact hz (pointConstant_eval y x)
end NatHom
open PLine
omit [IsAlgClosed K] in
private lemma range_of_std {F:Type} [Field F] (i:K →+* F)
  (y:(PLine K).pts K) (z:F) (e:PS.Point.map y i=std true z):
  z∈Set.range i:=by
 obtain ⟨_|a,rfl⟩:=option_bijective.2 y
 · rw [optionMap,map_std,map_zero] at e
   simpa using (std_eq_flip false _ _).mp e
 · rw [optionMap,map_std] at e
   exact ⟨a,std_injective true e⟩
lemma exists_finite_line:
  ∃ f:X ⟶ PLine K,IsFinite f.scheme.left:=by
 obtain ⟨z,hz⟩:=exists_nonconstant_curve (X:=X)
 obtain ⟨f,e⟩:=extend_proper_curve (Y:=PLine K) (std true z)
 refine ⟨f, ?_⟩
 by_contra hn
 obtain ⟨y,rfl⟩:=f.pointConstant_of_not_finite hn
 exact hz (range_of_std _ y z e)
lemma ga_constant_curve (f:X ⟶ (GS.Ga K).space):
  (f.onPts _ X.eta:X.ff)∈Set.range (algebraMap K X.ff):=by
 have h : ¬ IsFinite (f ≫ stdHom K true).scheme.left:=by
  intro h
  obtain ⟨x,e⟩:=((f ≫ stdHom K true).finite_curve_iff_onto.mp h) (std false 0)
  simpa using (std_eq_flip true _ _).mp e
 obtain ⟨y,e⟩:=(f ≫ stdHom K true).pointConstant_of_not_finite h
 exact range_of_std (algebraMap K X.ff) y _ (congrArg (fun g => NatHom.onPts g X.ff X.eta) e.symm)
lemma regular_constant_curve (z:X.ff) (h : ∀ p,RegularFnAt z p):
  z∈Set.range (algebraMap K X.ff):=by
 haveI:AlgebraicGeometry.Smooth (GS.Ga K).space.scheme.hom:=
  GS.IsSmooth.onModel (GS.Ga K) (GS.Ga K).model
 haveI:IsSeparated (GS.Ga K).space.scheme.hom:=
  GS.Separated.onModel (GS.Ga K) (GS.Ga K).model
 obtain ⟨f,e⟩:=Rat.exists_hom (Y:=(GS.Ga K).space) (y:=z) h
 exact e ▸ ga_constant_curve f
lemma Cartier.constants_curve:
  Nonempty (K ≃ₗ[K] (0:X.Cartier).sections):=by
 have k:=(Cartier.one_mem_sections (0:X.Cartier)).mpr le_rfl
 let f:=(Algebra.linearMap K X.ff).codRestrict (0:X.Cartier).sections
  (fun c => by simpa [Algebra.smul_def] using (Submodule.smul_mem _ c k))
 refine ⟨LinearEquiv.ofBijective f ⟨fun _ _ e =>
  (algebraMap K X.ff).injective (congrArg Subtype.val e), ?_⟩⟩
 rintro ⟨z,h⟩
 obtain ⟨c,e⟩:=regular_constant_curve z (fun p => by simpa using h p 1 rfl)
 exact ⟨c,Subtype.ext e⟩
end Sch
end BSD.Common
end CurveBSD
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter Topology
namespace BSD.Common
namespace Sch.Cartier
open LineBundle
noncomputable local instance projection1904L39p1:BsdAux.TypeOf (@proper_curve) := @proper_curve
noncomputable local instance projection1904L39p2:BsdAux.TypeOf (@integral_curve) := @integral_curve
noncomputable local instance projection1904L39p3:BsdAux.TypeOf (@smooth_dim_curve) := @smooth_dim_curve
variable {K:Type} [Field K]
variable {X:Sch K} [X.IsCurve]
def ell (D:X.Cartier):ℤ:=Module.finrank K D.sections
def Jump (D:X.Cartier) (x:X.pts K):Prop:=
 ∃ f:X.ffˣ,0≤principal f+D∧(principal f+D).coeff x=0
lemma ell_div {L:LineBundle X} (s:L.RFrame):
  (L.div s).ell=Module.finrank K L.Section:=
 congrArg _ (sectionsEquiv s).symm.finrank_eq
@[simp] theorem ell_principal_add (D:X.Cartier) (f:X.ffˣ):
  (principal f+D).ell=D.ell:=by
 obtain ⟨L,s,rfl⟩:=D.exists_div
 rw [← LineBundle.div_smul,ell_div,ell_div]
lemma ell_nonneg (D:X.Cartier):0≤D.ell:=Int.natCast_nonneg _
lemma Jump.add {D E:X.Cartier} {x} (h:D.Jump x) (k:E.Jump x):
    (D+E).Jump x:=by
  obtain ⟨f,a,b⟩:=h
  obtain ⟨g,c,d⟩:=k
  exact ⟨f*g, by rw [principal_mul,add_add_add_comm,coeff_add,b,d,add_zero]
                 exact ⟨add_nonneg a c,rfl⟩⟩
theorem principal_jump (f : X.ffˣ) (x : X.pts K) :
    (principal f).Jump x :=
  ⟨f⁻¹, by simp⟩
@[simp] theorem jump_principal_add {D:X.Cartier} {f:X.ffˣ} {x}:
  (principal f+D).Jump x ↔ D.Jump x:=
 ⟨fun h => by simpa using (principal_jump f⁻¹ x).add h,(principal_jump f x).add⟩
lemma jump_div {L:LineBundle X} (s:L.RFrame) (x:X.pts K):
  (L.div s).Jump x ↔ ∃ u:L.Section,u.app x≠0:=by
 constructor
 · rintro ⟨f,h,k⟩
   rw [← LineBundle.div_smul] at h k
   obtain ⟨u,e⟩:=(LineBundle.div_nonneg _).mp h
   rw [← Section.cDiv_of_eta e,Section.cDiv_coeff_zero] at k
   exact ⟨u,k⟩
 · rintro ⟨u,h⟩
   have hu:u≠0:=fun e => h (by rw [e];rfl)
   use (u.rframe hu).ratio s
   rw [← LineBundle.div_smul,LineMod.Frame.ratio_smul]
   exact ⟨Section.cDiv_nonneg hu,(Section.cDiv_coeff_zero hu x).mpr h⟩
lemma sectionsLine_cDiv {D:X.Cartier} {s:D.line.Section} (h:s≠0):
  ∃ f:X.ffˣ,(D.sectionsLine s).val=f.val∧principal f+D=s.cDiv h:=
 ⟨(s.rframe h).ratio D.ratFrame,rfl,
  calc
   _=principal ((s.rframe h).ratio D.ratFrame)+D.line.div D.ratFrame:=
    congrArg _ D.div_ratFrame.symm
   _=s.cDiv h:=by rw [← LineBundle.div_smul,LineMod.Frame.ratio_smul];rfl⟩
variable [IsAlgClosed K]
lemma sectionsLine_mem_sub (D:X.Cartier) (x:X.pts K) (s:D.line.Section):
  (D.sectionsLine s).val∈(D-point x).sections ↔ s.app x=0:=by
 by_cases h:s=0
 · simp [h]
 obtain ⟨f,a,b⟩:=sectionsLine_cDiv h
 rw [a,val_mem_sections, ← add_sub_assoc,b,sub_nonneg, ← not_ne_iff (a:=s.app x),
  ← Section.cDiv_coeff_zero h]
 have k:=Section.cDiv_nonneg h
 have l:=nonneg_coeff.mp k x
 constructor
 · intro hp
   have:=le_coeff.mp hp x
   rw [coeff_point_same] at this
   omega
 · intro hp
   exact point_le k (by omega)
private lemma eval_exists (D:X.Cartier) (x:X.pts K):
  ∃ u:D.sections →ₗ[K] K,u.ker=(D-point x).sections.comap D.sections.subtype ∧
   (D.Jump x ↔ u≠0):=by
 let e:(D.line.fiber x).Frame:=Classical.ofNonempty
 let f:D.line.Section →ₗ[K] K:={
  toFun s:=e.coord (s.app x)
  map_add' _ _:=map_add _ _ _
  map_smul' _ _:=map_smul _ _ _
 }
 refine ⟨f.comp D.sectionsLine.symm.toLinearMap, ?_, ?_⟩
 · ext s
   obtain ⟨t,rfl⟩:=D.sectionsLine.surjective s
   change f (D.sectionsLine.symm _)=0 ↔ (D.sectionsLine t).val∈(D-point x).sections
   rw [LinearEquiv.symm_apply_apply,sectionsLine_mem_sub]
   exact e.coord.map_eq_zero_iff
 · have h:=jump_div D.ratFrame x
   rw [D.div_ratFrame] at h
   rw [h,ne_eq,LinearMap.ext_iff,D.sectionsLine.surjective.forall]
   simp [f]
omit [IsAlgClosed K] in
private lemma ker_equiv {D:X.Cartier} {x} {u:D.sections →ₗ[K] K}
  (h:u.ker=(D-point x).sections.comap D.sections.subtype):
  Nonempty (u.ker ≃ₗ[K] (D-point x).sections):=by
 rw [h]
 exact ⟨Submodule.comapSubtypeEquivOfLe (sections_mono (sub_le_self _ (point_nonneg x)))⟩
lemma finite_ac (D:X.Cartier):Module.Finite K D.sections:=by
 obtain ⟨E,a,b⟩:=exists_ge 0 D
 have:Module.Finite K E.sections:=by
  refine induction_nonneg (P:=fun D => Module.Finite K D.sections) a ?_ ?_
  · exact Module.Finite.equiv constants_curve.some
  intro D x _ ih
  obtain ⟨u,h,-⟩:=eval_exists (D+point x) x
  have:Module.Finite K u.ker:=by
   have k:=ker_equiv h
   rw [add_sub_cancel_right] at k
   exact Module.Finite.equiv k.some.symm
  have:=Module.Finite.equiv u.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient u.ker
 exact Module.Finite.of_injective _ (Submodule.inclusion_injective (sections_mono b))
noncomputable local instance projection1904L161p1:BsdAux.TypeOf (@finite_ac) := @finite_ac
lemma ell_zero:(0:X.Cartier).ell=1:=by
 rw [ell, ← constants_curve.some.finrank_eq]
 simp
open scoped Classical in
lemma ell_step (D:X.Cartier) (x:X.pts K):
  D.ell=(D-point x).ell+(if D.Jump x then 1 else 0):=by
 obtain ⟨u,h,k⟩:=eval_exists D x
 rw [ell,← u.finrank_range_add_finrank_ker,(ker_equiv h).some.finrank_eq,
  ell,Nat.cast_add,add_comm]
 congr 1
 by_cases a:u=0
 · rw [ite_eq_right (mt k.mp (not_not.mpr a)),a,LinearMap.range_zero,
     finrank_bot,Nat.cast_zero]
 · rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero a),ite_eq_left (k.mpr a)]
   simp
lemma ell_mono {D E:X.Cartier} (h:D≤E):D.ell≤E.ell:=
 Int.ofNat_le.mpr (Submodule.finrank_mono (sections_mono h))
lemma ell_pos (D:X.Cartier):
  0<D.ell ↔ ∃ f:X.ffˣ,0≤principal f+D:=by
 constructor
 · intro h
   have:Nontrivial D.sections:=Module.finrank_pos_iff.mp (Int.natCast_pos.mp h)
   obtain ⟨⟨z,hz⟩,k⟩:=exists_ne (0:D.sections)
   exact ⟨Units.mk0 z (fun e => k (Subtype.ext e)),(val_mem_sections ..).mp hz⟩
 · rintro ⟨f,h⟩
   have b:=ell_mono h
   rw [ell_zero,ell_principal_add] at b
   omega
def deficiency (D:X.Cartier):ℤ:=
 D.deg+1-D.ell
lemma deficiency_zero:(0:X.Cartier).deficiency=0:=by
 simp [deficiency,ell_zero]
open scoped Classical in
lemma deficiency_step (D:X.Cartier) (x:X.pts K):
  (D+point x).deficiency =
   D.deficiency+if (D+point x).Jump x then 0 else 1:=by
 unfold deficiency
 rw [deg_add,deg_point,ell_step (D+point x) x,add_sub_cancel_right]
 split <;> omega
lemma deficiency_mono {D E:X.Cartier} (h:D≤E):
  D.deficiency≤E.deficiency:=by
 refine induction_le (P:=fun E => D.deficiency≤E.deficiency) h le_rfl ?_
 intro A x _ ih
 rw [deficiency_step]; split <;> omega
def Cofinal (H:X.Cartier):Prop:=
 0≤H ∧ ∀ D x, ∀ᶠ n:ℕ in atTop,(D+n•H).Jump x
namespace Cofinal
variable {H:X.Cartier} (h:H.Cofinal)
include h
private lemma eventual_pair_le {D E:X.Cartier} (le:D≤E):
  ∀ᶠ n:ℕ in atTop,(D+n•H).deficiency=(E+n•H).deficiency:=by
 refine induction_le (P:=fun E => ∀ᶠ n:ℕ in atTop,
  (D+n•H).deficiency=(E+n•H).deficiency) le
  (Eventually.of_forall fun _ => rfl) ?_
 intro A x _ ih
 filter_upwards [ih,h.2 (A+point x) x] with n e k
 rw [add_right_comm A] at k
 rw [add_right_comm A,e,deficiency_step,ite_eq_left k,add_zero]
lemma eventual_pair (D E:X.Cartier):
  ∀ᶠ n:ℕ in atTop,(D+n•H).deficiency=(E+n•H).deficiency:=by
 obtain ⟨A,a,b⟩:=exists_ge D E
 filter_upwards [eventual_pair_le h a,eventual_pair_le h b] with _ i j
 exact i.trans j.symm
lemma deg_principal (f:X.ffˣ):(principal f).deg=0:=by
 obtain ⟨n,e⟩:=(h.eventual_pair (principal f) 0).exists
 rw [zero_add,deficiency,deficiency,ell_principal_add,deg_add] at e
 omega
lemma exists_maximum : ∃ D:X.Cartier, ∀ E:X.Cartier,E.deficiency≤D.deficiency:=by
 obtain ⟨N,a⟩:=eventually_atTop.mp (h.eventual_pair 0 H)
 have b (m : ℕ) (hm : N ≤ m) :
   (N•H).deficiency=(m•H).deficiency:=by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ih,succ_nsmul']
    simpa only [zero_add] using a m hm
 refine ⟨N•H,fun E => ?_⟩
 obtain ⟨m,e,k⟩:=((h.eventual_pair E 0).and (eventually_ge_atTop N)).exists
 rw [zero_add] at e
 rw [b _ k, ← e]
 exact deficiency_mono (le_add_of_nonneg_right (nsmul_nonneg h.1 _))
end Cofinal
lemma mono_of_gap {D:X.Cartier} {x} (gap : ¬ (D+point x).Jump x) (A:X.Cartier):
  (A+point x).ell+(D-(A+point x)).deficiency≤A.ell+(D-A).deficiency:=by
 rw [ell_step _ x,add_sub_cancel_right]
 have h:=deficiency_step (D-(A+point x)) x
 rw [show D-(A+point x)+point x=D-A by abel] at h
 rw [h]
 split
 · rename_i i
   have k : ¬ (D-A).Jump x:=by
    intro j
    exact gap (by rw [← sub_add_cancel D A,add_assoc]; exact j.add i)
   rw [ite_eq_right k]
   omega
 · split <;> omega
lemma ell_eq_zero_of_negative (hp : ∀ f:X.ffˣ,(principal f).deg=0)
  {D:X.Cartier} (h:D.deg<0):D.ell=0:=by
 refine le_antisymm (le_of_not_gt ?_) D.ell_nonneg
 intro i
 obtain ⟨f,k⟩:=D.ell_pos.mp i
 exact h.not_ge (by simpa [hp] using deg_nonneg k)
lemma jump_of_large (hp : ∀ f:X.ffˣ,(principal f).deg=0) {g:ℤ}
  (hg : ∀ A:X.Cartier,A.deficiency≤g) {D:X.Cartier} (h:2*g-2<D.deg)
  (x:X.pts K):(D+point x).Jump x:=by
 by_contra gap
 let A (n:ℕ):=n•point x-point x
 have k (n:ℕ):(A n).ell+(D-A n).deficiency≤g:=by
  induction n with
  | zero =>
    rw [ell_eq_zero_of_negative hp (by simp [A]),zero_add]
    exact hg _
  | succ n ih =>
    rw [show A (n+1)=A n+point x by dsimp [A];rw [succ_nsmul];abel]
    exact (mono_of_gap gap (A n)).trans ih
 let n:=D.deg.toNat+2
 specialize k n
 have d:(D-A n).deg<0:=by simp [A,n];omega
 rw [deficiency,ell_eq_zero_of_negative hp d,deg_sub] at k
 have i:=hg (A n)
 rw [deficiency] at i
 omega
lemma maximal_of_large (hp : ∀ f:X.ffˣ,(principal f).deg=0) {g:ℤ}
  (hg : ∀ A:X.Cartier,A.deficiency≤g) {D:X.Cartier} (h:2*g-2<D.deg)
  (E:X.Cartier):E.deficiency≤D.deficiency:=by
 obtain ⟨A,a,b⟩:=exists_ge D E
 refine (deficiency_mono b).trans ?_
 refine induction_le (P:=fun A => A.deficiency≤D.deficiency) a le_rfl ?_
 intro B x le ih
 rw [deficiency_step,ite_eq_left (jump_of_large hp hg (h.trans_le (deg_mono le)) x),add_zero]
 exact ih
end Sch.Cartier
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory AlgebraicGeometry
variable {R:Type} [CommRing R]
variable {ι:Type}
namespace LineMod
def switch (M L N:LineMod R):(M*L*N).LEq (M*N*L):=
 (assoc M L N).trans ((tcongr (.refl ..) (comm L N)).trans (assoc M N L).symm)
variable {M L N:LineMod R}
lemma switch_tmul (a:M) (x:L) (y:N):
  M.switch L N (tmul (tmul a x) y)=tmul (tmul a y) x:=by
 apply (assoc M N L).injective
 simp [switch]
def contractRight (M:LineMod R) {L:LineMod R} (d:(L⁻¹).carrier):
  (M*L).carrier →ₗ[R] M:=
 (M.rid.toLinearMap).comp (TensorProduct.map .id (L.pair d))
lemma contractRight_tmul (a:M) (x:L) (d:(L⁻¹).carrier):
  M.contractRight d (tmul a x)=L.pair d x•a:=by
 exact congrArg M.rid (TensorProduct.map_tmul (.id:M →ₗ[R] M) (L.pair d) a x)
lemma contractRight_switch (x:(M*L).carrier) (y:N) (d:(L⁻¹).carrier):
  (M*N).contractRight d (M.switch L N (tmul x y))=tmul (M.contractRight d x) y:=by
 induction x using tensor_ind with
 | zero => simp [Sq.zero_tmul]
 | add => simp_all [Sq.add_tmul]
 | tmul a x =>
   rw [switch_tmul,contractRight_tmul,contractRight_tmul]
   exact TensorProduct.smul_tmul' ..
variable {W:ι → LineMod R} (t : ∀ i,W i)
lemma tmul_ext (h : ⨆ i,(W i).coeff (t i)=⊤)
  {a b:M} (e : ∀ i,tmul a (t i)=tmul b (t i)):a=b:=by
 have k:(1:R) ∈ ⨆ i,(W i).coeff (t i):=by rw [h]; trivial
 suffices (1:R)•a=(1:R)•b by simpa
 refine Submodule.iSup_induction _ (motive:=fun r => r•a=r•b)
  k ?_ (by simp) (by intros; simp_all only [add_smul])
 rintro i _ ⟨d,rfl⟩
 change (W i).pair d (t i)•a=(W i).pair d (t i)•b
 rw [← contractRight_tmul,e,contractRight_tmul]
lemma exists_tmul (h : ⨆ i,(W i).coeff (t i)=⊤)
  (x : ∀ i,(M*W i).carrier)
  (e : ∀ i j,M.switch _ _ (tmul (x i) (t j))=tmul (x j) (t i)):
  ∃ a:M, ∀ i,tmul a (t i)=x i:=by
 have k:(1:R) ∈ ⨆ i,(W i).coeff (t i):=by rw [h]; trivial
 suffices ∃ a:M, ∀ i,tmul a (t i)=(1:R)•x i by simpa only [one_smul]
 refine Submodule.iSup_induction _
  (motive:=fun r => ∃ a:M, ∀ i,tmul a (t i)=r•x i)
  k ?_ ⟨0,fun _ => by simp [Sq.zero_tmul]⟩ ?_
 · rintro i _ ⟨d,rfl⟩
   exact ⟨M.contractRight d (x i),fun j => by rw [← contractRight_switch,e,contractRight_tmul]; rfl⟩
 · rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
   exact ⟨a+b,fun _ => by rw [Sq.add_tmul,ha,hb,add_smul]⟩
end LineMod
variable {X:Sch R}
namespace LineBundle
open LineMod
def Iso.switch (M L N:LineBundle X):(M*L*N).Iso (M*N*L):=
 (assoc M L N).trans (((refl M).tensor (comm L N)).trans (assoc M N L).symm)
def Covers {W:ι → LineBundle X} (t : ∀ i,(W i).Section):Prop:=
 ∀ p:X.Arg, ⨆ i,((W i).modAt p).coeff ((t i).atArg p)=⊤
section
variable {M:LineBundle X}
variable {W:ι → LineBundle X} {t : ∀ i,(W i).Section}
lemma Covers.bc (h:Covers t) {S:Type} [CommRing S] {f:R →+* S}:
  Covers (fun i => (t i).bc f):=
 fun p => h (p.unbc f)
lemma covers_of_cover (h : ⨆ i,(t i).basicOpen=⊤):Covers t:=by
 intro p
 by_contra hn
 obtain ⟨I,hI,le⟩:=Ideal.exists_le_maximal _ hn
 let:=Ideal.Quotient.field I
 let j:=p.underHom (.of (Ideal.Quotient.mk I))
 let q:=p.under (.of (Ideal.Quotient.mk I))
 have:X.support q.x∈(⨆ i,(t i).basicOpen).opens:=by
  rw [h,Sch.OpenSub.opens_top]
  trivial
 rw [Sch.OpenSub.opens_iSup,TopologicalSpace.Opens.mem_iSup] at this
 obtain ⟨i,hi⟩:=this
 rw [← (t i).basicOpen.contains_local,Section.mem_basicOpen,
  LineMod.isFrame_iff_coeff, ← (t i).naturality j.φ j.base.w j.comm,
  Trans.coeff] at hi
 have k:=Ideal.map_mono (f:=j.φ) (iSup_le_iff.mp le i)
 change Ideal.map j.φ (((W i).modAt p).coeff ((t i).atArg p))=⊤ at hi
 rw [hi,show Ideal.map j.φ I=⊥ from I.map_quotient_self] at k
 exact top_ne_bot (le_antisymm k bot_le)
lemma Covers.ext (h:Covers t) {u v:M.Section}
  (e : ∀ i,u.mul (t i)=v.mul (t i)):u=v:=
 Section.ext fun x => tmul_ext (fun i => (t i).app x) (h (.of x))
  (fun i => congrArg (fun s => s.app x) (e i))
lemma Covers.kernel (h:Covers t)
  (x : ∀ i,(M*W i).Section)
  (e : ∀ i j,(Iso.switch M _ _).sections ((x i).mul (t j))=(x j).mul (t i)):
  ∃ a:M.Section, ∀ i,a.mul (t i)=x i:=by
 choose v hv using fun p:X.Arg =>
  exists_tmul (M:=M.modAt p) _ (h p) (fun i => (x i).atArg p)
   (fun i j => congrArg (fun s => s.atArg p) (e i j))
 have natural {p q:X.Arg} (k:p ⟶ q):M.transport k (v p)=v q:=
  tmul_ext _ (h q) (fun i => by
   rw [hv q i, ← (t i).transport k, ← transport_tmul,hv,(x i).transport])
 exact ⟨⟨fun x => v (.of x),fun i e h => natural (Sch.Arg.hom i e h)⟩,
  fun i => Section.ext fun x => hv (.of x) i⟩
end
variable {M L:LineBundle X}
def sectionMap (M:LineBundle X) {S T:Test R} (i:S ⟶ T):
  (M.bc S.ι).Section →ₛₗ[i.φ] (M.bc T.ι).Section:=by
 rw [← i.w]
 exact (M.bc S.ι).bcSection i.φ
abbrev sectionFunctor (M:LineBundle X):LinearFunctor R where
 point S:=(M.bc S.ι).Section
 map i:=M.sectionMap i
 map_zero i:=map_zero (M.sectionMap i)
def Iso.functorHom (f:M.Iso L):M.sectionFunctor.Hom L.sectionFunctor where
 app S:=(f.bc S.ι).sections.toLinearMap
 naturality i _:=by induction i using Test.under_induction; rfl
lemma linearSystem_of_cl_eq (e:M.cl=L.cl) (h:L.sectionFunctor.LinearSystem):
  M.sectionFunctor.LinearSystem:=by
 obtain ⟨f⟩:=cl_eq.mp e
 exact h.of_iso f.functorHom (fun S => (f.bc S.ι).sections.bijective)
def timesSection (M:LineBundle X) (t:L.Section):
  M.sectionFunctor.Hom (M*L).sectionFunctor where
 app S:=Section.mulLinear.flip (t.bc S.ι)
 naturality i _:=by induction i using Test.under_induction; rfl
open LinearFunctor
private def embed (M:LineBundle X) {W:ι → LineBundle X} (t : ∀ i,(W i).Section):
  M.sectionFunctor.Hom (pi (fun i => (M*W i).sectionFunctor)):=
 intoPi (fun i => timesSection M (t i))
private lemma injective_embed (M:LineBundle X) {W:ι → LineBundle X}
  {t : ∀ i,(W i).Section} (h:Covers t) (T:Test R):
  Function.Injective ((embed M t).app T):=
 fun _ _ e => h.bc.ext (fun i => congrFun e i)
lemma sectionFunctor_criterion
  (h : ∀ M:LineBundle X, ∃ (ι:Type) (_:Finite ι)
   (W:ι → LineBundle X) (t : ∀ i,(W i).Section),
   Covers t ∧ ∀ i,(M*W i).sectionFunctor.LinearSystem)
  (M:LineBundle X):M.sectionFunctor.LinearSystem:=by
 have sep (L:LineBundle X):L.sectionFunctor.Separated:=by
  obtain ⟨_,_,_,t,ht,hs⟩:=h L
  exact (linearSystem_pi _ hs).separated.of_embedding (embed L t) (injective_embed _ ht)
 obtain ⟨_,_,W,t,ht,hs⟩:=h M
 apply (linearSystem_pi _ hs).cut (embed M t) (injective_embed _ ht)
 let G i:=(M*W i).sectionFunctor
 let q i j:(pi G).Hom (M*W i*W j).sectionFunctor:=
  (proj G i).then (timesSection _ (t j))
 intro T y hy
 suffices ∃ a:(M.bc T.ι).Section, ∀ i,a.mul ((t i).bc T.ι)=y i by
  obtain ⟨a,ha⟩:=this
  exact ⟨a,funext ha⟩
 apply ht.bc.kernel
 intro i j
 refine test_equalizer (embed M t) hy (sep _)
  ((q i j).then (Iso.switch ..).functorHom) (q j i) ?_
 intro S x
 refine Section.ext fun z => ?_
 exact switch_tmul (Section.app x z)
  (((t i).bc S.ι).app z) (((t j).bc S.ι).app z)
lemma sectionFunctor_of_basis [Finite ι] (M:LineBundle X)
  (b : ∀ S:Test R,Module.Basis ι S (M.bc S.ι).Section)
  (h : ∀ {S T:Test R} (i:S ⟶ T) j,M.sectionMap i (b S j)=b T j):
  M.sectionFunctor.LinearSystem:=by
 classical
 let v (j):M.sectionFunctor.Forms:=⟨fun S => (b S).coord j,by
  intro S T i x
  let f:S →ₛₗ[i.φ] T:=i.φ.toSemilinearMap
  have e:((b T).coord j).comp (M.sectionMap i)=f.comp ((b S).coord j):=by
   refine (b S).ext fun k => ?_
   rw [LinearMap.comp_apply,LinearMap.comp_apply,h]
   simp [Module.Basis.coord_apply,Finsupp.single_apply,f]
  exact DFunLike.congr_fun e x⟩
 apply of_coordinates v
 intro S
 have e:(fun x i => M.sectionFunctor.eval S x (v i)) = ⇑(b S).equivFun:=
  funext fun x => ((b S).equivFun_apply x).symm
 rw [e]
 exact (b S).equivFun.bijective
variable {K:Type} [Field K] {Y:Sch K}
lemma sectionFunctor_fixed (M:LineBundle Y) [Module.Finite K M.Section]
  (f:K →+* R):(M.bc f).sectionFunctor.LinearSystem:=by
 apply sectionFunctor_of_basis _ (fun S => M.bcBasis (S.ι.comp f) (Module.finBasis _ _))
 intro S T i j
 induction i using Test.under_induction
 rename_i A
 refine (congrArg ((M.bc f).sectionMap (S.underHom A))
  (M.bcBasis_apply (S.ι.comp f) (Module.finBasis K M.Section) j)).trans ?_
 exact (M.bcBasis_apply ((S.under A).ι.comp f) (Module.finBasis K M.Section) j).symm
lemma sectionFunctor_linearSystem [QuasiCompact Y.scheme.hom] [IsSeparated Y.scheme.hom]
  (hd:Y.Divisorial) (hfin : ∀ L:LineBundle Y,Module.Finite K L.Section)
  {f:K →+* R} (M:LineBundle (Y.bc f)):M.sectionFunctor.LinearSystem:=by
 apply sectionFunctor_criterion
 intro M
 have:=MorphismProperty.of_isPullback (P := @QuasiCompact) (Y.isPullback_bc f) inferInstance
 have:=MorphismProperty.of_isPullback (P := @IsSeparated) (Y.isPullback_bc f) inferInstance
 obtain ⟨ι,_,a,h⟩:=M⁻¹.eventually_covered ((show Y.DivisorialFamily id from hd).bc f)
 obtain ⟨n,t,ht⟩:=h.exists
 refine ⟨ι,inferInstance,_,t,covers_of_cover ht,fun i => ?_⟩
 apply linearSystem_of_cl_eq (L:=((a i)^n).bc f)
 · change (M*(M⁻¹*((a i).bc f^n))).cl=((a i).bc f^n).cl
   simp
 · exact sectionFunctor_fixed _ _
namespace Total
variable (a:M.Total (.id R))
def baseChange {S:Type} [CommRing S] (f:R →+* S):(M.bc f).Total (.id S):=
 M.mapTotal f rfl a
def form:M.sectionFunctor.Forms:=
 ⟨fun S => (a.baseChange S.ι).coordLinear,by
  intro S T i s
  induction i using Test.under_induction with
  | _ T =>
    let b:=a.baseChange S.ι
    change (a.baseChange (S.under T).ι).coord (s.bc T.ι)=T.ι (b.coord s)
    have e:b.baseChange T.ι=a.baseChange (S.under T).ι:=
     mapTotal_mapTotal a S.ι rfl T.ι rfl
    rw [← e]
    exact mapTotal_coord b T.ι rfl s⟩
lemma eval_form (T:Test R) (s):
  M.sectionFunctor.eval T s a.form=(a.baseChange T.ι).coord s:=rfl
variable {S:Type} [CommRing S] {f:R →+* S}
def dual (b:M.Total f):(M⁻¹).Total f:=⟨b.point,b.frame.dual⟩
lemma baseChange_dual:
  a.dual.baseChange f=(a.baseChange f).dual:=
 congrArg (TotalRaw.mk _) (Trans.dual_frame ..)
end Total
end LineBundle
end CurveBSD.BSD.Common
end
section
private alias affineMapZero:=map_zero
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory AlgebraicGeometry
variable {R:Type} [CommRing R]
namespace LinearFunctor
noncomputable local instance projection465L35p1:BsdAux.TypeOf (@Test.algebra) := @Test.algebra
private lemma cyclic_of_fibers {N:Type*} [AddCommGroup N] [Module R N] [Module.Finite R N] (z:N)
  (h : ∀ T:Test R,IsField T → ∀ f:N →ₗ[R] T,f z=0 → f=0):
  Function.Surjective (LinearMap.toSpanSingleton R N z):=by
 rw [← LinearMap.range_eq_top]
 by_contra hn
 obtain ⟨P,hP,le⟩:=(eq_top_or_exists_le_coatom _).resolve_left hn
 obtain ⟨I,hI,⟨e⟩⟩:=isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hP)
 let f:=e.toLinearMap.comp P.mkQ
 have he:f z=0:=by
  have ez:P.mkQ z=0:=Submodule.Quotient.mk_eq_zero _ |>.mpr (le ⟨1,one_smul _ _⟩)
  rw [LinearMap.comp_apply,ez,affineMapZero]
 obtain ⟨x,hx⟩ : ∃ x,f x=1:=e.surjective.comp P.mkQ_surjective _
 let T:=Test.of (algebraMap R (R ⧸ I))
 have ht:IsField T:=Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mp hI
 have w (r:R) y:f (r•y)=algebraMap R _ r*f y:=by
  rw [map_smul,Algebra.smul_def]
 let:Module R T:=(Test.algebra T).toModule
 have g:=h T ht { toFun:=f,map_add':=map_add f,map_smul':=w } he
 exact one_ne_zero (hx.symm.trans (DFunLike.congr_fun g x))
variable {F G:LinearFunctor R}
open TensorProduct
lemma existent_iff_closed (hF:F.LinearSystem) (hG:G.LinearSystem)
  (a:F.Forms) (b:G.Forms)
  (h : ∀ T:Test R,IsField T → ∀ (x:F T) (y:G T),
   x≠0 → y≠0 → F.eval T x a≠0∧G.eval T y b≠0):
  ∃ I:Ideal R, ∀ T:Test R,I≤RingHom.ker T.ι ↔
   (∃ x,F.eval T x a=1)∧(∃ y,G.eval T y b=1):=by
 have:=hF.finite
 have:=hG.finite
 let:AddCommGroup (F.Forms ⊗[R] G.Forms):=Module.addCommMonoidToAddCommGroup R
 let z:=a ⊗ₜ[R] b
 let p:=LinearMap.toSpanSingleton R _ z
 have hp:Function.Surjective p:=by
  refine cyclic_of_fibers z fun T ht f hf => ?_
  let l:=curry f
  have step (u:F.Forms) (v:G.Forms) (e:f (u ⊗ₜ[R] v)≠0):
    f (a ⊗ₜ[R] v)≠0∧f (u ⊗ₜ[R] b)≠0:=by
   obtain ⟨x,hx⟩:=(hF.bijective T).surjective (l.flip v)
   obtain ⟨y,hy⟩:=(hG.bijective T).surjective (l u)
   have x0:F.eval T x u≠0:=by rw [hx]; exact e
   have y0:G.eval T y v≠0:=by rw [hy]; exact e
   have hh:=h T ht x y (by rintro rfl; simp at x0) (by rintro rfl; simp at y0)
   rw [hx,hy] at hh
   exact hh
  apply TensorProduct.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  exact not_ne_iff.mp fun e => (step a v (step u v e).1).2 hf
 refine ⟨p.ker,fun T => ?_⟩
 constructor
 · intro h
   let e:=p.quotKerEquivOfSurjective hp
   let f:=p.ker.liftQ (Algebra.linearMap R T) (by exact h)
   let l:=curry (f.comp e.symm.toLinearMap)
   have hz:l a b=1:=by
    have ez:e (p.ker.mkQ 1)=z:=one_smul R z
    change f (e.symm z)=1
    rw [← ez,e.symm_apply_apply]
    exact map_one T.ι
   obtain ⟨x,hx⟩:=(hF.bijective T).surjective (l.flip b)
   obtain ⟨y,hy⟩:=(hG.bijective T).surjective (l a)
   exact ⟨⟨x,by rw [hx]; exact hz⟩,⟨y,by rw [hy,hz]⟩⟩
 · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ r hr
   let f:=(lift (LinearMap.mul R T)).comp (TensorProduct.map (F.eval T x) (G.eval T y))
   have hz:f z=1:=by simp [f,z,hx,hy]
   have:r•z=0:=hr
   have h0:r•(1:T)=0:=by rw [← hz,← map_smul,this,affineMapZero]
   exact (mul_one (T.ι r)).symm.trans h0
end LinearFunctor
namespace Sch
def OnlyScalars (X:Sch R):Prop:=Function.Surjective (algebraMap R X.Func)
lemma onlyScalars_iff (X:Sch R):X.OnlyScalars ↔
  ∀ t:(1:LineBundle X).Section, ∃ r:R,r•LineBundle.Section.one=t:=by
 have eq (r:R) {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f):
   ((r•LineBundle.Section.one:(1:LineBundle X).Section).app x:S) =
    X.eval x (algebraMap R X.Func r):=by
  rw [eval_algebraMap]; exact mul_one _
 constructor
 · intro h t
   obtain ⟨a,e⟩:=X.exists_func t.app (fun i w _ => (t.naturality i w rfl).symm)
   obtain ⟨r,rfl⟩:=h a
   exact ⟨r,LineBundle.Section.ext fun x => (eq r x).trans (e x)⟩
 · intro h a
   let t:(1:LineBundle X).Section:={
    app x:=X.eval x a
    naturality:=by
     rintro _ _ _ _ _ _ x _ i w rfl
     exact (eval_map_apply i w x a).symm }
   obtain ⟨r,e⟩:=h t
   exact ⟨r,func_ext fun x => (eq r x).symm.trans (congrArg (fun u => u.app x) e)⟩
lemma OnlyScalars.trivial_eval {X:Sch R} (h:X.OnlyScalars) (x:X.pt (.id R))
  {s t:(1:LineBundle X).Section} (e:s.app x=t.app x):s=t:=by
 obtain ⟨a,rfl⟩:=(onlyScalars_iff X).mp h s
 obtain ⟨b,rfl⟩:=(onlyScalars_iff X).mp h t
 change a*1=b*1 at e
 rw [mul_one,mul_one] at e
 rw [e]
variable {K:Type} [Field K]
lemma onlyScalars_of_point (X:Sch K) [UniversallyClosed X.scheme.hom]
  [AlgebraicGeometry.IsIntegral X.scheme.left] (x:X.pt (.id K)):
  X.OnlyScalars:=by
 have h:=X.funcGamma.isField (isField_of_universallyClosed K X.scheme.hom)
 let:=h.toField
 exact fun a => ⟨X.eval x a,(X.eval x).injective (eval_algebraMap ..)⟩
lemma OnlyScalars.bc {X:Sch K} (h:X.OnlyScalars) (f:K →+* R):
  (X.bc f).OnlyScalars:=by
 have hs:=(onlyScalars_iff X).mp h
 have:Module.Finite K (1:LineBundle X).Section:=
  Module.Finite.of_surjective (LinearMap.toSpanSingleton K _ LineBundle.Section.one) hs
 apply (onlyScalars_iff _).mpr
 intro t
 let p:=(1:LineBundle X).bcSection f
 have ht:t∈Submodule.span R (Set.range p):=by rw [LineBundle.span_bc']; trivial
 induction ht using Submodule.span_induction with
 | mem _ h =>
   obtain ⟨s,rfl⟩:=h
   obtain ⟨a,rfl⟩:=hs s
   exact ⟨f a,(p.map_smulₛₗ a LineBundle.Section.one).symm⟩
 | zero => exact ⟨0,zero_smul ..⟩
 | add _ _ _ _ ha hb =>
   obtain ⟨a,rfl⟩:=ha
   obtain ⟨b,rfl⟩:=hb
   exact ⟨a+b,add_smul ..⟩
 | smul a _ _ hb =>
   obtain ⟨b,rfl⟩:=hb
   exact ⟨a*b,mul_smul ..⟩
structure SeeSaw (X:Sch K):Prop where
 proper:IsProper X.scheme.hom
 integral:GeometricallyIntegral X.scheme.hom
 scalars:X.OnlyScalars
 divisorial:X.Divisorial
 finite (L:LineBundle X):Module.Finite K L.Section
lemma SeeSaw.integral_bc {X:Sch K} (h:X.SeeSaw) {E:Type} [Field E]
  (f:K →+* E):AlgebraicGeometry.IsIntegral (X.bc f).scheme.left:=by
 have:=MorphismProperty.of_isPullback (P := @GeometricallyIntegral) (X.isPullback_bc f) h.integral
 exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (X.bc f).scheme.hom
end Sch
namespace LineBundle
variable {X:Sch R} {L:LineBundle X}
namespace Total
variable (a:L.Total (.id R))
lemma normalized_section (h:L.cl=0):
  ∃ s:L.Section,s.IsFrame∧s.app a.point=a.frame.val:=by
 obtain ⟨e,he⟩:=Iso.exists_normalized (M:=(1:LineBundle X)) h a.point a.frame .o
 refine ⟨e.frameSection,e.frameSection_isFrame,(e.app a.point).injective ?_⟩
 rw [Iso.frameSection_val]
 exact congrArg LineMod.Frame.val he.symm
lemma exists_coord_one (h:L.cl=0):
  ∃ s:L.Section,a.coord s=1:=by
 obtain ⟨s,_,e⟩:=a.normalized_section h
 exact ⟨s,by rw [coord,e,LineMod.Frame.coord_val]⟩
lemma pair_value (s:L.Section) (t:(L⁻¹).Section):
  ((Iso.invMul L).sections (t.mul s)).app a.point =
   a.coord s*a.dual.coord t:=by
 change (L.fiber a.point).pair (t.app a.point) (s.app a.point) =
  a.frame.coord (s.app a.point)*a.frame.dual.coord (t.app a.point)
 obtain ⟨r,e⟩:=a.frame.spans (s.app a.point)
 rw [← e]
 simp
lemma trivial_iff (h:X.OnlyScalars):
  L.cl=0 ↔ (∃ s,a.coord s=1) ∧ ∃ t,a.dual.coord t=1:=by
 refine ⟨fun e => ⟨a.exists_coord_one e,a.dual.exists_coord_one (by simp [e])⟩,?_⟩
 rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
 have u:(Iso.invMul L).sections (t.mul s)=Section.one:=by
  apply h.trivial_eval a.point
  rw [pair_value,hs,ht,mul_one]
  rfl
 have k:s.IsFrame:=by
  apply s.isFrame_iff.mpr
  intro _ _ _ x
  obtain ⟨b,e⟩:=LineMod.Frame.of_pair (M:=L.fiber x) (x:=s.app x) (d:=t.app x)
   (congrArg (fun v => v.app x) u)
  rw [← e]
  exact b.spans
 exact k.trivialize.cl
lemma coords_ne_zero (h:X.OnlyScalars) [AlgebraicGeometry.IsIntegral X.scheme.left]
  {s:L.Section} {t:(L⁻¹).Section} (hs:s≠0) (ht:t≠0):
  a.coord s≠0∧a.dual.coord t≠0:=by
 have h₁:a.coord s*a.dual.coord t≠0:=by
  intro he
  apply Section.mul_ne_zero t s ht hs
  apply (Iso.invMul L).sections.injective
  rw [map_zero]
  apply h.trivial_eval a.point
  rw [pair_value,he]
  rfl
 exact ⟨left_ne_zero_of_mul h₁,right_ne_zero_of_mul h₁⟩
end Total
lemma ext_section_point (h:X.OnlyScalars) (hL:L.cl=0)
  (x:X.pt (.id R)) {s t:L.Section} (e:s.app x=t.app x):s=t:=by
 obtain ⟨g⟩:=(cl_eq (M:=1)).mp hL
 apply g.sections.injective
 apply h.trivial_eval x
 simp [e]
variable {K:Type} [Field K] {Y:Sch K}
lemma trivial_iff_closed (h:Y.SeeSaw) {f:K →+* R}
  {M:LineBundle (Y.bc f)} (a:M.Total (.id R)):
  ∃ I:Ideal R, ∀ {S:Type} [CommRing S] (i:R →+* S),
   (M.bc i).cl=0 ↔ I≤RingHom.ker i:=by
 have:=h.proper
 have sys:=sectionFunctor_linearSystem (f:=f) h.divisorial h.finite
 obtain ⟨I,hI⟩:=LinearFunctor.existent_iff_closed (sys M) (sys M⁻¹) a.form a.dual.form (by
  intro T ht s t hs ht'
  rw [Total.eval_form,Total.eval_form,Total.baseChange_dual]
  let:=ht.toField
  have:AlgebraicGeometry.IsIntegral ((Y.bc f).bc T.ι).scheme.left:=
   h.integral_bc (T.ι.comp f)
  exact (a.baseChange T.ι).coords_ne_zero (h.scalars.bc (T.ι.comp f)) hs ht')
 refine ⟨I,fun {S} _ i => ?_⟩
 apply Iff.trans _ (hI (.of i)).symm
 have e:=(a.baseChange i).trivial_iff (h.scalars.bc (i.comp f))
 rw [← Total.baseChange_dual] at e
 exact e
end LineBundle
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory AlgebraicGeometry
variable {R:Type} [CommRing R]
variable {X:Sch R}
namespace Sch
def ClosedCondition (P:X.PtPred):Prop:=
 ∀ {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f), ∃ I:Ideal S, ∀ {T:Type} [CommRing T] (g:S →+* T),
  P (X.map g rfl x) ↔ I≤RingHom.ker g
namespace ClosedCondition
variable {P:X.PtPred} (h:ClosedCondition P)
include h
lemma map {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} {x:X.pt f} (hx:P x) (i:S →+* T) (e:i.comp f=g):
  P (X.map i e x):=by
 subst g
 obtain ⟨I,hI⟩:=h x
 apply (hI i).mpr
 exact ((hI (.id S)).mp (by rwa [map_id])).trans (by
  intro r hr
  change r=0 at hr
  rw [hr]; exact Submodule.zero_mem _)
abbrev rel:X.RelFun where
 pt f:={ x:X.pt f // P x }
 map i e x:=⟨_,h.map x.property i e⟩
 proj:=Subtype.val
 naturality _ _ _:=rfl
lemma representable:h.rel.Representable:=by
 intro S _ f x
 obtain ⟨I,hI⟩:=h x
 let q:=Ideal.Quotient.mk I
 have uniq {T:Type} [CommRing T] (g:S →+* T):Subsingleton ((spec q).pt g):=
  ⟨fun y z => Subtype.ext ((RingHom.cancel_right Ideal.Quotient.mk_surjective).mp
   (y.property.trans z.property.symm))⟩
 refine SchemeModel.of_bijective (spec q) (fun g y => ⟨_,Ideal.Quotient.lift_comp_mk I g ?_⟩)
  (fun _ _ _ => Subsingleton.elim ..) ?_
 · exact fun _ ht => (hI g).mp (y.property ▸ y.val.property) ht
 · intro T _ g
   constructor
   · exact fun y z _ => Subtype.ext (Subtype.ext (y.property.trans z.property.symm))
   · intro z
     suffices hp:P (X.map g rfl x) from ⟨⟨⟨_,hp⟩,rfl⟩,Subsingleton.elim ..⟩
     apply (hI g).mpr
     intro r hr
     change g r=0
     rw [← z.property,RingHom.comp_apply,show q r=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr,
      map_zero]
abbrev locus:Sch R:=h.rel.total h.representable
def ι:h.locus ⟶ X:=h.rel.morphism h.representable
open CategoryTheory.Limits in
lemma probe {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f):
  IsClosedImmersion (pullback.snd h.ι.scheme.left (X.probe x)):=by
 obtain ⟨I,hI⟩:=h x
 let q:=Ideal.Quotient.mk I
 let y:h.locus.pt (q.comp f):=
  ⟨_,(hI q).mpr fun _ hr => Ideal.Quotient.eq_zero_iff_mem.mpr hr⟩
 have pb:PtPullback (h.locus.ofPt y) (specMap q rfl) h.ι (X.ofPt x):=by
  refine ⟨by rw [ofPt_comp,specMap_ofPt]; rfl,
   fun _ e => Subtype.ext ((RingHom.cancel_right Ideal.Quotient.mk_surjective).mp
    (congrArg Subtype.val e)),?_⟩
  rintro T _ g z ⟨i,rfl⟩ e
  change z.val=X.map i rfl x at e
  let j:=Ideal.Quotient.lift I i (fun _ hr => (hI i).mp (e ▸ z.property) hr)
  have hj:j.comp q=i:=Ideal.Quotient.lift_comp_mk ..
  refine ⟨⟨j,right_whisker _ hj⟩,Subtype.ext ?_,Subtype.ext hj⟩
  change X.map j _ (X.map q rfl x)=z.val
  rw [map_map,e]
  congr
 have sq:IsPullback (h.locus.probe y) (spMap q) h.ι.scheme.left (X.probe x):=by
  rw [← probe_ofPt, ← probe_ofPt x]
  exact (IsPullback.of_horiz_isIso ⟨(probe_ofPt _).trans
   (probe_map q rfl (specId f))⟩).paste_horiz pb.scheme
 rw [← MorphismProperty.cancel_left_of_respectsIso (@IsClosedImmersion) sq.isoPullback.hom,
  sq.isoPullback_hom_snd]
 exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
instance closed:IsClosedImmersion h.ι.scheme.left:=by
 obtain ⟨I,c,hc⟩:=X.exists_atlas
 apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) hc.cover
 exact fun i => h.probe (c i).pt
lemma range_app {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f):
  x∈Set.range (h.ι.app f) ↔ P x:=by
 exact ⟨by rintro ⟨z,rfl⟩; exact z.property,fun e => ⟨⟨x,e⟩,rfl⟩⟩
end ClosedCondition
end Sch
variable {Y Z:Sch R}
namespace Sch
structure Const (X:Sch R) where
 app {S:Type} [CommRing S] (f:R →+* S):X.pt f
 naturality {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T}
   (i:S →+* T) (e:i.comp f=g):X.map i e (app f)=app g
namespace Const
variable {S T:Type} [CommRing S] [CommRing T]
abbrev value (x:X.Const):=x.app (.id R)
lemma ext {x y:X.Const} (e:x.value=y.value):x=y:=by
 have w {S:Type} [CommRing S] {f:R →+* S}:x.app f=y.app f:=
  (x.naturality (f:=.id R) f rfl).symm.trans
   ((congrArg _ e).trans (y.naturality f rfl))
 cases x; cases y; congr; funext; exact w
def bc (x:X.Const) (f:R →+* S):(X.bc f).Const where
 app i:=x.app (i.comp f)
 naturality i e:=x.naturality i (right_whisker f e)
def ofPoint {f:R →+* S} (x:X.pt f):(X.bc f).Const where
 app i:=X.map i rfl x
 naturality:=by
  rintro _ _ _ _ j _ i rfl
  exact X.map_map j rfl i rfl _
abbrev of (x:X.pt (.id R)):X.Const:=ofPoint x
@[simp] lemma ofPoint_value {f:R →+* S} (x:X.pt f):
  (ofPoint x).value=x:=X.map_id x
@[simp] lemma of_value (x:X.pt (.id R)):(of x).value=x:=ofPoint_value x
def equivPoint (X:Sch R) (f:R →+* S):(X.bc f).Const ≃ X.pt f where
 toFun x:=x.value
 invFun:=ofPoint
 left_inv _:=ext (ofPoint_value _)
 right_inv:=ofPoint_value
lemma ofPoint_bc {f:R →+* S} (x:X.pt f) (i:S →+* T):
  (ofPoint x).bc i=ofPoint (X.map i rfl x):=
 ext (ofPoint_value _).symm
lemma ofPoint_surjective (X:Sch R) (f:R →+* S) (x:(X.bc f).Const):
  ∃ y:X.pt f,ofPoint y=x:=
 (equivPoint X f).symm.surjective x
def hom (x:X.Const) (Y:Sch R):Y ⟶ X where
 app f _:=x.app f
 naturality i e _:=(x.naturality i e).symm
def left (x:X.Const) (Y:Sch R):Y ⟶ X.prod Y:=
 prodLift (x.hom Y) (𝟙 Y)
def right (y:Y.Const) (X:Sch R):X ⟶ X.prod Y:=
 prodLift (𝟙 X) (y.hom X)
lemma right_bc (y:Y.Const) (f:R →+* S):
  (y.right X).bc f=(y.bc f).right (X.bc f):=rfl
def map (x:X.Const) (u:X ⟶ Y):Y.Const where
 app f:=u.app f (x.app f)
 naturality i e:=by rw [← u.naturality,x.naturality]
end Const
end Sch
variable {S T:Type} [CommRing S] [CommRing T] {f:R →+* S}
namespace Sch
def sliceCls (X:Sch R) {Y:Sch R} (y:Y.pt f):(X.prod Y).Pics →+ (X.bc f).Pics:=
 ((Const.ofPoint y).right (X.bc f)).pullCls.comp ((X.prod Y).bcCls f)
lemma sliceCls_const (p:(X.prod Y).Pics) (y:(Y.bc f).Const):
  sliceCls X (Y:=Y) y.value p=(y.right (X.bc f)).pullCls ((X.prod Y).bcCls f p):=by
 rw [sliceCls,show Const.ofPoint (X:=Y) (f:=f) y.value=y from
  (Const.equivPoint Y f).symm_apply_apply y]
 rfl
lemma bc_sliceCls (p:(X.prod Y).Pics) (y:Y.pt f) (i:S →+* T):
  (X.bc f).bcCls i (sliceCls X y p)=sliceCls X (Y.map i rfl y) p:=by
 simp only [sliceCls,AddMonoidHom.comp_apply,bcCls_pullCls,Const.right_bc,
  Const.ofPoint_bc]
 induction p using Pics.induction; rfl
end Sch
namespace LineBundle
variable {M:LineBundle (X.prod Y)} {o:X.Const}
abbrev sliceConst (M:LineBundle (X.prod Y)) (y:(Y.bc f).Const):=
 (M.bc f).pull (y.right (X.bc f))
lemma trivial_of_slices (ho:(o.left Y).pullCls M.cl=0)
  (hs : ∀ {S:Type} [CommRing S] {f:R →+* S} (y:Y.pt f),X.sliceCls y M.cl=0)
  (hc : ∀ {S:Type} [CommRing S] {f:R →+* S},(X.bc f).OnlyScalars):M.cl=0:=by
 have sc {S:Type} [CommRing S] {f:R →+* S} (c:(Y.bc f).Const):(M.sliceConst c).cl=0:=
  (Sch.sliceCls_const M.cl c).symm.trans (hs _)
 obtain ⟨e⟩:=(cl_eq_zero (L:=M.pull (o.left Y))).mp ho
 let b:=e.frameSection
 have aux {S:Type} [CommRing S] {f:R →+* S} (c:(Y.bc f).Const):
   ∃ t:(M.sliceConst c).Section,t.IsFrame ∧
    ∀ {T:Type} [CommRing T] (i:S →+* T),
     t.app ((o.bc f).app i)=b.app (f:=i.comp f) (c.app i):=by
  let a:(M.sliceConst c).Total (.id S):=
   ⟨(o.bc f).value,⟨_,e.frameSection_isFrame.app (f:=f) c.value⟩⟩
  obtain ⟨t,ht,hv⟩:=a.normalized_section (sc c)
  refine ⟨t,ht,fun {T} _ i => ?_⟩
  exact (t.naturality (x:=a.point) (g:=i) i rfl ((o.bc f).naturality i rfl)).symm.trans
   ((congrArg _ hv).trans (b.naturality (f:=f) i rfl (c.naturality (f:=.id S) (g:=i) i rfl)))
 choose t ht he using @aux
 have tc {S:Type} [CommRing S] {f:R →+* S} (c:(Y.bc f).Const) {T:Type} [CommRing T] (i:S →+* T):
   (t c).bc i=t (f:=i.comp f) (c.bc i):=
  ext_section_point (hc (f:=i.comp f)) (sc (f:=i.comp f) (c.bc i))
   (o.bc (i.comp f)).value
   ((he c i).trans (he (f:=i.comp f) (c.bc i) (.id T)).symm)
 let v {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f) (y:Y.pt f):M.fiber (x,y):=
  Equiv.piCongrLeft (fun y => M.fiber (x,y)) (Sch.Const.equivPoint Y f)
   (fun c => (t c).app (f:=.id S) x) y
 have hv {S:Type} [CommRing S] {f:R →+* S} (x:X.pt f) (c:(Y.bc f).Const):
   v x c.value=(t c).app (f:=.id S) x:=
  Equiv.piCongrLeft_apply_apply (fun y => M.fiber (x,y)) (Sch.Const.equivPoint Y f) _ _
 let s:M.Section:={
  app z:=v z.1 z.2
  naturality:=by
   rintro S T _ _ f _ ⟨x,y⟩ ⟨x',y'⟩ i rfl e
   obtain ⟨c,rfl⟩:=(Sch.Const.equivPoint Y f).surjective y
   have ex:X.map i rfl x=x':=congrArg Prod.fst e
   have ey:y'=(c.bc i).value:=(congrArg Prod.snd e).symm.trans
    (c.naturality (f:=.id S) (g:=i) i rfl)
   subst y'
   change M.map i _ _ (v x c.value)=v x' (c.bc i).value
   rw [hv x c,hv (f:=i.comp f) x' (c.bc i)]
   exact ((t c).naturality (f:=.id S) (g:=i) (x:=x) (y:=x') i rfl ex).trans
    (congrArg (fun u => u.app (f:=.id T) x') (tc c i)) }
 suffices s.IsFrame from this.trivialize.cl
 apply s.isFrame_iff.mpr
 rintro S _ f ⟨x,y⟩
 obtain ⟨c,rfl⟩:=(Sch.Const.equivPoint Y f).surjective y
 change (M.fiber (x,c.value)).IsFrame (v x c.value)
 rw [hv x c]
 exact (ht c).app (f:=.id S) x
end LineBundle
namespace Sch
variable {p:(X.prod Y).Pics} {o:X.Const}
lemma trivial_iff_slices (hc : ∀ {S:Type} [CommRing S] {f:R →+* S},(X.bc f).OnlyScalars)
  (ho:(o.left Y).pullCls p=0):
  p=0 ↔ ∀ {S:Type} [CommRing S] {f:R →+* S} (y:Y.pt f),X.sliceCls y p=0:=by
 refine ⟨by rintro rfl; simp, ?_⟩
 induction p using Pics.induction
 exact fun h => LineBundle.trivial_of_slices ho h hc
end Sch
variable {K:Type} [Field K]
namespace Sch.SeeSaw
variable {A B C:Sch K} (ha:A.SeeSaw) {o:A.Const} {p:(A.prod B).Pics}
include ha
lemma trivial_iff (ho:(o.left B).pullCls p=0):
  p=0 ↔ ∀ {S:Type} [CommRing S] {f:K →+* S} (y:B.pt f),
   A.sliceCls y p=0:=
 trivial_iff_slices (ha.scalars.bc _) ho
lemma closed (ho:(o.left B).pullCls p=0):
  ClosedCondition (fun y => A.sliceCls y p=0):=by
 induction p using Pics.induction with
 | _ M =>
 intro S _ f y
 obtain ⟨e⟩:=(LineBundle.cl_eq_zero (L:=M.pull (o.left B))).mp ho
 let c:=Const.ofPoint y
 let a:(M.sliceConst c).Total (.id S):=
  ⟨(o.bc f).value,⟨_,e.frameSection_isFrame.app (f:=f) c.value⟩⟩
 obtain ⟨I,h⟩:=LineBundle.trivial_iff_closed ha a
 refine ⟨I,fun i => ?_⟩
 change A.sliceCls _ M.cl=0 ↔ _
 rw [← bc_sliceCls]
 exact h i
end Sch.SeeSaw
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory TensorProduct
variable {R K:Type} [CommRing R] [Field K]
lemma ideal_map_nil {I:Ideal R} (h:IsNilpotent I)
  {S:Type} [CommRing S] (f:R →+* S):IsNilpotent (I.map f):=by
 obtain ⟨n,e⟩:=h
 exact ⟨n,by simp [← Ideal.map_pow,e]⟩
namespace LineMod.Trans
variable {S:Type} [CommRing S] {i:R →+* S} {M:LineMod R} {N:LineMod S}
lemma surj_of_surj (t:Trans i M N) (hi:Function.Surjective i):
  Function.Surjective t:=by
 intro y
 refine t.ind (P:=fun y => ∃ x,t x=y) y (fun x => ⟨_,rfl⟩) ⟨0,map_zero t⟩ ?_ ?_
 · rintro _ _ ⟨x,rfl⟩ ⟨z,rfl⟩
   exact ⟨_,map_add t x z⟩
 · rintro s _ ⟨x,rfl⟩
   obtain ⟨r,rfl⟩:=hi s
   exact ⟨_,t.map_smul r x⟩
lemma frame_surj_of_nil (t:Trans i M N) (hi:Function.Surjective i)
  (h:IsNilpotent (RingHom.ker i)):Function.Surjective t.frame:=by
 rintro ⟨v,hv⟩
 obtain ⟨x,rfl⟩:=t.surj_of_surj hi v
 refine ⟨⟨x,?_⟩,rfl⟩
 change M.IsFrame x
 change N.IsFrame (t x) at hv
 rw [isFrame_iff_coeff] at *
 rw [coeff,Ideal.eq_top_iff_one,Ideal.mem_map_iff_of_surjective i hi] at hv
 obtain ⟨a,ha,e⟩:=hv
 have m:1-a∈RingHom.ker i:=RingHom.mem_ker.mpr (by simp [e])
 have n:IsNilpotent (1-a):=by
  obtain ⟨k,e⟩:=h
  exact ⟨k,by simpa [e] using Ideal.pow_mem_pow m k⟩
 exact Ideal.eq_top_of_isUnit_mem _ ha (by simpa using n.isUnit_one_sub)
end LineMod.Trans
namespace Sch.SingleCover
variable {X:Sch R} (H:X.SingleCover) {M:LineBundle X}
def defect (e:(M.modAt H.p).Frame):H.q:=
 ((M.transport H.i).frame e).coord (M.transport H.j e.val)-1
lemma defect_iff (e:(M.modAt H.p).Frame) (D:H.q):
  D=H.defect e ↔ (1+D)•M.transport H.i e.val=M.transport H.j e.val:=by
 rw [defect,eq_sub_iff_add_eq,add_comm,LineMod.Frame.eq_coord_iff]
 rfl
lemma defect_zero:
  (∃ e:(M.modAt H.p).Frame,0=H.defect e) ↔ M.cl=0:=by
 simp only [defect_iff,add_zero,one_smul]
 constructor
 · rintro ⟨e,h⟩
   exact H.trivial (v:=e) (LineMod.Frame.ext h)
 · intro h
   obtain ⟨f⟩:=M.cl_eq_zero.mp h
   exact ⟨⟨_,f.frameSection_isFrame.app H.p.x⟩,
    (f.frameSection.transport H.i).trans (f.frameSection.transport H.j).symm⟩
lemma defect_smul (e:(M.modAt H.p).Frame) (u:H.pˣ) (E:H.q):
  E=H.defect (u•e) ↔
  H.i.φ u*(1+E)=H.j.φ u*(1+H.defect e):=by
 have h:=(H.defect_iff e _).mp rfl
 have inj:Function.Injective (fun a:H.q => a•M.transport H.i e.val):=
  ((M.transport H.i).frame e).coord.symm.injective
 rw [defect_iff,LineMod.Frame.val_smul,LineMod.Trans.map_smul,LineMod.Trans.map_smul,
  ← h,smul_smul,smul_smul,mul_comm (1+E)]
 exact inj.eq_iff
lemma scalars (hs:X.OnlyScalars) (x:H.p) (e:H.i.φ x=H.j.φ x):
  ∃ c,H.p.ι c=x:=by
 obtain ⟨f,rfl⟩:=H.func_desc e
 obtain ⟨c,rfl⟩:=hs f
 exact ⟨c,(eval_algebraMap ..).symm⟩
end Sch.SingleCover
noncomputable local instance projection467L106p1:BsdAux.TypeOf (@Test.algebra) := @Test.algebra
namespace Sch
variable {X:Sch K} {S:Test K}
namespace Arg
abbrev bcUnder (p:X.Arg) (T:Test S):((X.bc S.ι).bc T.ι).Arg:=
 p.bc (S.under T)
def bcArrow (p:X.Arg) (T:Test S):
  p.bc S ⟶ (p.bcUnder T).unbc T.ι:=
 ⟨⟨Test.tensorMap p (S.underHom T),Test.tensorMap_over p (S.underHom T)⟩,
  (factor (p.includeRight S) (p.includeRight (S.under T))
   (Test.tensorMap p (S.underHom T)) (RingHom.ext fun y => by
    change Test.tensorMap p (S.underHom T) (1 ⊗ₜ[K] y)=1 ⊗ₜ[K] y
    rw [Test.tensorMap_tmul,map_one])).comm⟩
abbrev Hom.bcUnder {p q:X.Arg} (i:p ⟶ q) (T:Test S):
  p.bcUnder T ⟶ q.bcUnder T:=i.bc (S.under T)
lemma bcSquare {p q:X.Arg} (i:p ⟶ q) (T:Test S):
  i.bc S ≫ q.bcArrow T=p.bcArrow T ≫ (i.bcUnder T).unbc:=by
 refine hom_ext (RingHom.ext fun x => ?_)
 induction x using TensorProduct.inductionOn with
 | add => simp only [map_add, *]
 | tmul r a =>
   change Test.tensorMap q (S.underHom T) ((i.bc S).φ (r ⊗ₜ[K] a))=(i.bc (S.under T)).φ (Test.tensorMap p (S.underHom T) (r ⊗ₜ[K] a))
   rw [bc_tmul,Test.tensorMap_tmul,Test.tensorMap_tmul,bc_tmul]
end Arg
namespace SingleCover
variable (H:X.SingleCover)
def gauge:GaugeFix K H.p H.q:=
 let h:=GaugeFix.exists_split H.i.base.alg H.j.base.alg
 ⟨_,_,h.choose,h.choose_spec⟩
lemma gauge_i (x:S ⊗[K] H.p):
  (H.gauge.bc S).i x=(H.bc S).i.φ x:=by
 induction x using TensorProduct.inductionOn with
 | add => simp only [map_add, *]
 | tmul r a => exact (H.gauge.bc_i r a).trans (Arg.bc_tmul H.i r a).symm
lemma gauge_j (x:S ⊗[K] H.p):
  (H.gauge.bc S).j x=(H.bc S).j.φ x:=by
 induction x using TensorProduct.inductionOn with
 | add => simp only [map_add, *]
 | tmul r a => exact (H.gauge.bc_j r a).trans (Arg.bc_tmul H.j r a).symm
variable {M:LineBundle (X.bc S.ι)}
def Error (M:LineBundle (X.bc S.ι)) (I:Ideal S) (D:S ⊗[K] H.q):Prop:=
 GaugeFix.near I D∧(H.gauge.bc S).p D=0 ∧
 ∃ e:(M.modAt (H.bc S).p).Frame,D=(H.bc S).defect e
variable {I:Ideal S}
lemma error_zero:H.Error M I 0 ↔ M.cl=0:=by
 rw [Error,map_zero,defect_zero,and_iff_right (zero_mem _),and_iff_right rfl]
lemma adj_iff (e:(M.modAt (H.bc S).p).Frame) (u:(H.bc S).pˣ)
  (E:S ⊗[K] H.q):
  (H.gauge.bc S).Adj u ((H.bc S).defect e) E ↔ E=(H.bc S).defect (u•e):=by
 rw [GaugeFix.Adj,gauge_i,gauge_j]
 exact ((H.bc S).defect_smul ..).symm
lemma error_unique (hs:X.OnlyScalars) (hI:IsNilpotent I)
  {D E} (hD:H.Error M I D) (hE:H.Error M I E):D=E:=by
 obtain ⟨d,d',e,rfl⟩:=hD
 obtain ⟨f,f',z,rfl⟩:=hE
 exact (H.gauge.bc S).unique
  (fun x => by rw [gauge_i,gauge_j]; exact (H.bc S).scalars (hs.bc _) _)
  hI d f d' f' (z.ratio e).isUnit ((H.adj_iff _ _ _).mpr (by simp))
lemma error_normalize (hI:IsNilpotent I) (e:(M.modAt (H.bc S).p).Frame)
  (he:GaugeFix.near I (show S ⊗[K] H.q from (H.bc S).defect e)):
  ∃ D,H.Error M I D:=by
 obtain ⟨_,D,⟨u,rfl⟩,h,d,d'⟩:=(H.gauge.bc S).normalize hI he
 exact ⟨D,d,d',_,(H.adj_iff e u D).mp h⟩
abbrev bcMore (M:LineBundle (X.bc S.ι)) (T:Test S):
  LineBundle (X.bc (S.under T).ι):=M.bc T.ι
abbrev transMore (M:LineBundle (X.bc S.ι)) (p:X.Arg) (T:Test S):
  LineMod.Trans (Test.tensorMap p (S.underHom T)) (M.modAt (p.bc S))
   ((bcMore M T).modAt (p.bc (S.under T))):=M.transport (p.bcArrow T)
lemma transSquare {p q:X.Arg} (i:p ⟶ q) (T:Test S)
  (v:M.modAt (p.bc S)):
  transMore M q T (M.transport (i.bc S) v) =
  (bcMore M T).transport (i.bc (S.under T)) (transMore M p T v):=by
 have h:=M.transport_transport (i.bc S) (q.bcArrow T) v
 rw [Arg.bcSquare,← M.transport_transport] at h
 exact h
lemma defect_map (T:Test S) (e:(M.modAt (H.bc S).p).Frame):
  Test.tensorMap H.q (S.underHom T) ((H.bc S).defect e) =
  (H.bc (S.under T)).defect ((transMore M H.p T).frame e):=by
 apply ((H.bc (S.under T)).defect_iff ..).mpr
 have h:=congrArg (transMore M H.q T) (((H.bc S).defect_iff e _).mp rfl)
 rw [LineMod.Trans.map_smul,map_add,map_one] at h
 have hi:=transSquare (M:=M) H.i T e.val
 have hj:=transSquare (M:=M) H.j T e.val
 exact (congrArg (_ • ·) hi.symm).trans (h.trans hj)
lemma error_map (T:Test S) (J:Ideal T) (h:I.map T.ι≤J) {D}
  (e:H.Error M I D):
  H.Error (bcMore M T) J (Test.tensorMap H.q (S.underHom T) D):=by
 obtain ⟨n,p,v,rfl⟩:=e
 exact ⟨Test.tensorMap_near _ (S.underHom T) h n,(H.gauge.bc_p_map ..).trans (by rw [p,map_zero]),
  _,H.defect_map T v⟩
lemma error_exists (hI:IsNilpotent I)
  (h:(M.bc (Ideal.Quotient.mk I)).cl=0):
  ∃ D,H.Error M I D:=by
 let T:=Test.of (Ideal.Quotient.mk I)
 have hs:Function.Surjective (S.underHom T).φ:=Ideal.Quotient.mk_surjective
 have k (p:X.Arg):
   RingHom.ker (Test.tensorMap p (S.underHom T))=I.map (algebraMap S (S ⊗[K] p)):=by
  rw [Test.tensorMap_ker _ hs,show RingHom.ker (S.underHom T).φ=I from Ideal.mk_ker]
 obtain ⟨e,he⟩:=(H.bc (S.under T)).defect_zero (M:=bcMore M T) |>.mpr h
 obtain ⟨v,rfl⟩:=(transMore M H.p T).frame_surj_of_nil (Test.tensorMap_surjective _ hs)
  (by rw [k]; exact ideal_map_nil hI _) e
 refine H.error_normalize hI v ?_
 rw [GaugeFix.near,← k]
 exact RingHom.mem_ker.mpr ((H.defect_map T v).trans he.symm)
end SingleCover
lemma OnlyScalars.constant {Y:Sch R} (h:Y.OnlyScalars)
  (v : ∀ T:Test R,(Y.bc T.ι).Const → T)
  (hv : ∀ (T:Test R) (y:(Y.bc T.ι).Const) (U:Test T),
   v (T.under U) (y.bc U.ι)=U.ι (v T y))
  (T:Test R) (y z:(Y.bc T.ι).Const):v T y=v T z:=by
 obtain ⟨a,e⟩:=Y.exists_func (fun {_} _ {f} x => v (.of f) (.ofPoint x)) (by
  rintro _ _ _ _ f _ i rfl x
  rw [← Const.ofPoint_bc]
  exact hv (.of f) _ (.of i))
 obtain ⟨b,rfl⟩:=h a
 obtain ⟨y',rfl⟩:=Const.ofPoint_surjective _ _ y
 obtain ⟨z',rfl⟩:=Const.ofPoint_surjective _ _ z
 exact (e y').symm.trans (by rw [eval_algebraMap,← eval_algebraMap z']; exact e z')
variable {Y:Sch S}
lemma OnlyScalars.constant_tensor (h:Y.OnlyScalars)
  {A:Type} [CommRing A] [Algebra K A]
  (v : ∀ T:Test S,(Y.bc T.ι).Const → (S.under T) ⊗[K] A)
  (hv : ∀ (T:Test S) (y:(Y.bc T.ι).Const) (U:Test T),
   v (T.under U) (y.bc U.ι)=Test.tensorMap A ((S.under T).underHom U) (v T y))
  (T:Test S) (y z:(Y.bc T.ι).Const):v T y=v T z:=by
 let b:=Module.Free.chooseBasis K A
 apply (b.baseChange (S.under T)).repr.injective
 ext k
 refine h.constant (fun V w => (b.baseChange (S.under V)).repr (v V w) k) ?_ T y z
 intro V w U
 rw [hv]
 exact Test.tensorMap_repr b ((S.under V).underHom U) _ k
lemma bc_zero_of_kernel {Z:Sch R} {p:Z.Pics} {I:Ideal R}
  (h:Z.bcCls (Ideal.Quotient.mk I) p=0)
  {T:Type} [CommRing T] {f:R →+* T} (e:I≤RingHom.ker f):
  Z.bcCls f p=0:=by
 let i:=Ideal.Quotient.lift I f e
 have w:i.comp (Ideal.Quotient.mk I)=f:=rfl
 rw [← w,← bcCls_bcCls,h,map_zero]
lemma nilFamily (H:X.SingleCover) (hx:X.OnlyScalars) (hy:Y.OnlyScalars)
  {I:Ideal S} (hI:IsNilpotent I) {p:((X.bc S.ι).prod Y).Pics}
  (h:((X.bc S.ι).prod Y).bcCls (Ideal.Quotient.mk I) p=0)
  {o:Y.Const} (ho:(o.right (X.bc S.ι)).pullCls p=0)
  (y:Y.Const):(y.right (X.bc S.ι)).pullCls p=0:=by
 induction p using Pics.induction with
 | _ M =>
 have ex (T:Test S) (z:(Y.bc T.ι).Const):
   ∃ D,H.Error (S:=S.under T) (M.sliceConst z) (I.map T.ι) D:=by
  refine H.error_exists (ideal_map_nil hI _) ?_
  let q:=Ideal.Quotient.mk (I.map T.ι)
  have e:I≤RingHom.ker (q.comp T.ι):=fun a ha =>
   RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  change ((z.bc q).right ((X.bc S.ι).bc (q.comp T.ι))).pullCls
    (((X.bc S.ι).prod Y).bcCls (q.comp T.ι) M.cl)=0
  rw [bc_zero_of_kernel h e,map_zero]
 choose v hv using ex
 have const:v (.self S) y=v (.self S) o:=by
  refine hy.constant_tensor v ?_ _ _ _
  intro T z U
  exact H.error_unique hx (ideal_map_nil hI _) (hv (T.under U) (z.bc U.ι))
   (H.error_map (S:=S.under T) (M:=M.sliceConst z) (I:=I.map T.ι)
    U (I.map (U.ι.comp T.ι)) (by rw [Ideal.map_map]) (hv T z))
 have zero:v (.self S) y=0:=
  const.trans (H.error_unique hx (ideal_map_nil hI _) (hv (.self S) o) (H.error_zero.mpr ho))
 have k:=hv (.self S) y
 rw [zero] at k
 exact H.error_zero.mp k
end Sch
end CurveBSD.BSD.Common
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter Topology
namespace BSD.Common
namespace Sch.Cartier
open LineBundle
noncomputable local instance projection1905L38p1:BsdAux.TypeOf (@proper_curve) := @proper_curve
noncomputable local instance projection1905L38p2:BsdAux.TypeOf (@integral_curve) := @integral_curve
noncomputable local instance projection1905L38p3:BsdAux.TypeOf (@smooth_dim_curve) := @smooth_dim_curve
variable {K:Type} [Field K] [IsAlgClosed K]
variable {X:Sch K} [X.IsCurve]
private lemma exists_affine_section:
  ∃ L:LineBundle X, ∀ x:X.pts K, ∃ s:L.Section,
   s.basicOpen.obj.Aff∧s.app x≠0:=by
 obtain ⟨f,hf⟩:=exists_finite_line (X:=X)
 refine ⟨(PS.hyperplane K Bool).pull f,fun x => ?_⟩
 obtain ⟨i,h⟩:=PS.Point.exists_inChart (f.onPts K x)
 refine ⟨(PS.coord K i).pull f, ?_,((PS.coord K i).spansAt_field _).mp h⟩
 rw [aff_iff_model (model _)]
 change IsAffine ((scheme _).left)
 rw [← OpenSub.isAffineOpen_opens,Section.basicOpen_pull,OpenSub.opens_pull,openPS]
 exact (PS.aff K i).isAffineOpen.preimage _
lemma exists_cofinal : ∃ H:X.Cartier,H.Cofinal:=by
 obtain ⟨L,h⟩:=exists_affine_section (X:=X)
 have:=infinite_points_smooth (X:=X)
 let x₀:X.pts K:=Classical.ofNonempty
 obtain ⟨s₀,-,a⟩:=h x₀
 have hs:s₀≠0:=fun e => a (by rw [e]; rfl)
 refine ⟨L.div (s₀.rframe hs),Section.cDiv_nonneg hs, ?_⟩
 intro D x
 obtain ⟨M,t,rfl⟩:=D.exists_div
 obtain ⟨s,b,e⟩:=h x
 obtain ⟨V,k,g⟩:=M.eventual_support s (p:=X.support x)
  ((OpenSub.contains_local ..).mp ((s.mem_basicOpen_field x).mpr e))
 filter_upwards [g] with n hn
 obtain ⟨u,hu⟩:=hn
 rw [← LineBundle.div_pow, ← LineBundle.div_mul,jump_div]
 exact ⟨u,(u.mem_basicOpen_field x).mp ((OpenSub.contains_local ..).mpr (hu k))⟩
lemma deg_principal (f:X.ffˣ):(principal f).deg=0:=
 exists_cofinal.choose_spec.deg_principal _
lemma maximum_exists : ∃ D:X.Cartier, ∀ E:X.Cartier,E.deficiency≤D.deficiency:=
 exists_cofinal.choose_spec.exists_maximum
def g (X:Sch K) [X.IsCurve]:ℕ:=maximum_exists (X:=X) |>.choose.deficiency.toNat
lemma g_spec : ∃ D:X.Cartier,D.deficiency=g X ∧
  ∀ E:X.Cartier,E.deficiency≤(g X:ℤ):=by
 let D:=(maximum_exists (X:=X)).choose
 have e:(g X:ℤ)=D.deficiency:=Int.toNat_of_nonneg (by
  simpa only [deficiency_zero] using (maximum_exists (X:=X)).choose_spec 0)
 rw [e]
 exact ⟨D,rfl,maximum_exists.choose_spec⟩
lemma deficiency_le_g (D:X.Cartier):D.deficiency≤(g X:ℤ):=
 g_spec.choose_spec.2 D
lemma rr_lower (D:X.Cartier):D.deg+1-g X≤D.ell:=by
 have:=D.deficiency_le_g
 rw [deficiency] at this
 omega
lemma rr_large {D:X.Cartier} (h:2*(g X:ℤ)-2<D.deg):
  D.ell=D.deg+1-g X:=by
 obtain ⟨A,a,b⟩:=g_spec (X:=X)
 have:=maximal_of_large deg_principal b h A
 rw [a,deficiency] at this
 have:=D.rr_lower
 omega
end Sch.Cartier
namespace LineBundle
open Sch Cartier
noncomputable local instance projection1905L110p1:BsdAux.TypeOf (@proper_curve) := @proper_curve
noncomputable local instance projection1905L110p2:BsdAux.TypeOf (@integral_curve) := @integral_curve
noncomputable local instance projection1905L110p3:BsdAux.TypeOf (@smooth_dim_curve) := @smooth_dim_curve
variable {K:Type} [Field K] [IsAlgClosed K]
variable {X:Sch K} [X.IsCurve] {L M:LineBundle X}
lemma finite_sections_ac (L:LineBundle X):FiniteDimensional K L.Section:=by
 let s:L.RFrame:=Classical.ofNonempty
 have:=(L.div s).finite_ac
 exact Module.Finite.equiv (sectionsEquiv s).symm
namespace Section
variable {s:L.Section}
omit [IsAlgClosed K] in
lemma order_zeros_curve (hs:s≠0) (x:X.pts K):
  s.order x = ↑(s.zeros x):=by
 have h : ∃ D:X.pts K →₀ ℕ, ∀ y,s.order y = ↑(D y):=by
  refine ⟨(toWeil (s.cDiv hs)).mapRange Int.toNat rfl,fun y => ?_⟩
  rw [Finsupp.mapRange_apply,toWeil_apply,coeff_cDiv,Int.toNat_natCast,
   ENat.natCast_toNat (order_ne_top_integral hs y)]
 rw [zeros,dite_eq_left h]
 exact h.choose_spec _
omit [IsAlgClosed K] in
lemma cDiv_coeff_zeros (hs:s≠0) (x):
  (s.cDiv hs).coeff x=s.zeros x:=by
 rw [coeff_cDiv,order_zeros_curve hs,ENat.toNat_natCast]
lemma cDiv_deg_zeroCount (hs:s≠0):
  (s.cDiv hs).deg=s.zeroCount:=by
 have:(toWeil (s.cDiv hs)).support=s.zeros.support:=by
  ext
  simp [cDiv_coeff_zeros]
 simp [deg,zeroCount,Finsupp.sum,cDiv_coeff_zeros,this]
end Section
lemma deg_div_indep (s t:L.RFrame):
  (L.div s).deg=(L.div t).deg:=by
 conv_lhs => rw [← s.ratio_smul t]
 rw [LineBundle.div_smul,deg_add,deg_principal,zero_add]
lemma exists_fraction_pair (L:LineBundle X):
  ∃ (M:LineBundle X) (a:(L*M).Section) (b:M.Section),a≠0∧b≠0:=by
 let s:L.RFrame:=Classical.ofNonempty
 obtain ⟨D,h,k⟩:=exists_ge 0 (-L.div s)
 obtain ⟨M,t,rfl⟩:=D.exists_div
 obtain ⟨b,e⟩:=(LineBundle.div_nonneg _).mp h
 obtain ⟨a,f⟩:=(LineBundle.div_nonneg (L:=L*M) (s.mul t)).mp
  (by rw [LineBundle.div_mul]; exact neg_le_iff_add_nonneg'.mp k)
 exact ⟨_,a,b,Section.ne_zero_of_eta f,Section.ne_zero_of_eta e⟩
lemma rationalDegree_eq (s:L.RFrame):
  L.rationalDegree=(L.div s).deg:=by
 have h : ∃ (M:LineBundle X) (a:(L*M).Section) (b:M.Section),
   a≠0∧b≠0∧L.rationalDegree=(a.zeroCount:ℤ)-b.zeroCount:=by
  refine Classical.epsilon_spec (p:=fun d => ∃ (M:LineBundle X) (a:(L*M).Section)
   (b:M.Section),a≠0∧b≠0∧d=(a.zeroCount:ℤ)-b.zeroCount) ?_
  obtain ⟨M,a,b,e,f⟩:=L.exists_fraction_pair
  exact ⟨_,_,a,b,e,f,rfl⟩
 obtain ⟨M,a,b,e,f,g⟩:=h
 rw [g, ← Section.cDiv_deg_zeroCount e, ← Section.cDiv_deg_zeroCount f,
  Section.cDiv,deg_div_indep _ (s.mul (b.rframe f)),LineBundle.div_mul,
  deg_add,Section.cDiv,add_sub_cancel_right]
lemma rationalDegree_mul (L M:LineBundle X):
  (L*M).rationalDegree=L.rationalDegree+M.rationalDegree:=by
 let s:L.RFrame:=Classical.ofNonempty
 let t:M.RFrame:=Classical.ofNonempty
 rw [rationalDegree_eq (L:=L*M) (s.mul t),LineBundle.div_mul,deg_add,
  ← rationalDegree_eq, ← rationalDegree_eq]
lemma Iso.rationalDegree_eq (e:Iso L M):L.rationalDegree=M.rationalDegree:=by
 let s:L.RFrame:=Classical.ofNonempty
 rw [LineBundle.rationalDegree_eq s, ← e.div_map, ← LineBundle.rationalDegree_eq]
lemma rationalDegree_section {s:L.Section} (h:s≠0):
  L.rationalDegree=s.zeroCount:=
 (rationalDegree_eq (s.rframe h)).trans (Section.cDiv_deg_zeroCount h)
lemma Section.divides_ac {s:L.Section} (t:(L*M).Section)
  (h : ∀ x,s.order x≤t.order x) : ∃ u:M.Section,t=s.mul u:=by
 by_cases ht:t=0
 · exact ⟨0,by
    rw [ht]; refine ext_eta ?_
    exact (TensorProduct.tmul_zero _ (s.app X.eta)).symm⟩
 have hs:s≠0:=by
  rintro rfl
  have:=infinite_points_smooth (X:=X)
  let x:X.pts K:=Classical.ofNonempty
  exact order_ne_top_integral ht x (top_unique (by simpa using h x))
 obtain ⟨z,e⟩ : ∃ z:M.RFrame,(s.rframe hs).mul z=t.rframe ht:=by
  let z:M.RFrame:=Classical.ofNonempty
  exact ⟨(t.rframe ht).ratio ((s.rframe hs).mul z)•z,by
   rw [LineMod.Frame.mul_smul,LineMod.Frame.ratio_smul]⟩
 have le:s.cDiv hs≤t.cDiv ht:=by
  rw [le_coeff]
  intro x
  rw [coeff_cDiv,coeff_cDiv]
  exact Int.ofNat_le.mpr (ENat.toNat_le_toNat (h x) (order_ne_top_integral ht x))
 rw [cDiv,cDiv,← e,LineBundle.div_mul,le_add_iff_nonneg_right] at le
 obtain ⟨u,f⟩:=(LineBundle.div_nonneg _).mp le
 refine ⟨u,ext_eta ?_⟩
 change (t.rframe ht).val=LineMod.tmul _ _
 rw [f, ← e];rfl
end LineBundle
namespace Sch.Cartier
open LineBundle
noncomputable local instance projection1905L235p1:BsdAux.TypeOf (@proper_curve) := @proper_curve
noncomputable local instance projection1905L235p2:BsdAux.TypeOf (@integral_curve) := @integral_curve
noncomputable local instance projection1905L235p3:BsdAux.TypeOf (@smooth_dim_curve) := @smooth_dim_curve
variable {K:Type} [Field K] [IsAlgClosed K]
variable {X Y:Sch K} [X.IsCurve] [Y.IsCurve] (f:X ⟶ Y)
lemma degree_line (D:Y.Cartier):D.line.rationalDegree=D.deg:=by
 rw [rationalDegree_eq D.ratFrame,div_ratFrame]
end Sch.Cartier
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
namespace BSD.H2.Device
open Label (Map)
private lemma lookup {X:Device (Label none)} {c:X.Family}
  (h:Coherent c)
  {A B C T:Label none} (table : ∀ n,T n ≃+ (B n → C n))
  (f:Map A B) (g:Map B C) (x:X.pt A):
  displacement x (fun n => g n∘f n) (c C) ≤
   4*displacement x f (c B):=by
 let z:=(Device.ten _ x (c (B ⊗ T)))
 let read:Map (B ⊗ T) C:=fun n p => table n p.2 p.1
 let w:Map (A ⊗ B ⊗ T) C:=
  fun n p => table n p.2.2 (p.2.1+f n p.1)
 have read0:Emit (c (B ⊗ T)) read (c C):=by
  unfold Emit
  rw [← h.tensor]
  exact h.act _
 let opcode:Map A (B ⊗ T):=fun n a => (f n a,0)
 have cost:displacement z w (c C)≤2*displacement x f (c B):=by
  let e:=Label.S opcode
  let r:Map (A ⊗ B ⊗ T) C:=fun n p => read n p.2
  have hw:w=fun n => r n∘e.hom n:=by
   funext n p
   change _=table n (p.2.2+0) (p.2.1+f n p.1)
   rw [add_zero]
  rw [hw]
  refine (displacement.pre_le z e r _).trans ?_
  rw [show displacement z r (c C)=0 from (read0.snd x).disp_zero,zero_add]
  change 2*displacement x opcode (c (B ⊗ T))≤_
  rw [h.tensor,displacement.inl x f]
 let add:Map B T:=fun n b => (table n).symm (fun i => g n (i-b))
 let e:=A ◁ᵢ Label.S add
 have ez:(Device.act _ e z)=z:=by
  unfold e z
  rw [act_whiskerLeft,h.act]
 let read':Map (A ⊗ B ⊗ T) C:=fun n => w n∘e.hom n
 have hr:displacement z read' (c C)=displacement z w (c C):=by
  unfold read'
  rw [← displacement.act_src,ez]
 rw [← displacement.fst x (c (B ⊗ T)) (fun n => g n∘f n)]
 have hdiff:read'-w=fun n p => g n (f n p.1):=by
  funext n p
  let b:=p.2.1
  let t:=p.2.2
  let u:=f n p.1
  change table n (t+add n b) (b+u)-table n t (b+u)=g n u
  rw [map_add,Pi.add_apply,add_sub_cancel_left]
  unfold add
  rw [(table n).apply_symm_apply]
  simp
 change displacement z (fun n p => g n (f n p.1)) (c C)≤_
 rw [← hdiff]
 refine (displacement.sub_le ..).trans ?_
 rw [hr]
 linarith
lemma Coherent.ea {X:Device (Label none)} {c:X.Family} (h:Coherent c):
  EA c:=by
 intro A B C f g x
 let T:Label none:=⟨fun n => Letter.of (B n → C n),trivial⟩
 exact lookup h (T:=T) (fun n => (Letter.equiv (B n → C n)).symm) f g x
variable {X:Device (Label none)} {c d:X.Family}
variable {σ:Option BSD.P2.Count.Scale}
open Label (includeAll)
end BSD.H2.Device
end CurveBSD
end
end
namespace CurveBSD.BSD.P2
open H Gauss Clone
variable {ι:Type} {P:ι → Pencil}
inductive Table.Marked {X:Type*} (s:Table P X):X → Prop
 | cut {Q:Pole} (hq:0≤Q):Table.Marked s (s.cut Q)
 | jet (i x a):Table.Marked s (s.jet i x a)
def Tape.Jets.Clones {A:Arith} {T:Tape A} (J:T.Jets P):Prop:=
 ∃ d:Desk (TensorCat.of A.G),
  ∀ w,d.Covers (A.η.obj (T.obj w)) (J.table w).Marked
end CurveBSD.BSD.P2
noncomputable section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open Filter Topology CategoryTheory CategoryTheory Limits
namespace BSD.P2.Count
open CountCat SharedCat
variable {σ:Scale}
abbrev Spaces (c:Coords σ) (K:Type) [Field K]:=
 ∀ n,Submodule K (c n → K)
def dimVol (σ:Scale) (d:ℕ → ℕ):ℝ:=
 limUnder σ.f fun n => σ.k n*(d n:ℝ)/σ.s n
section
variable {K:Type} [Field K] {c:Coords σ}
private def subCoords (U:Spaces c K):Coords σ where
 val n:=Fin (Module.finrank K (U n))
 fits:=Index.fits_of_le c <| Eventually.of_forall fun n => by
  change Fintype.card (Fin _)≤Fintype.card (c n)
  simpa using Submodule.finrank_le (U n)
lemma tendsto_dimVol (c:Coords σ) {d:ℕ → ℕ} (hd:d ≤ᶠ[σ.f] c.card):
  Tendsto (fun n => σ.k n*(d n:ℝ)/σ.s n) σ.f (𝓝 (dimVol σ d)):=by
 let i:Index:={ val:=fun n => Fin (d n) }
 have:i.card=d:=by ext n; simp [Index.card,i]
 rw [←this] at hd ⊢
 exact Index.fits_of_le c hd
lemma tendsto_dimVol_finrank (U:Spaces c K):
  Tendsto (fun n => σ.k n*(Module.finrank K (U n):ℝ)/σ.s n)
   σ.f (𝓝 (dimVol σ fun n => Module.finrank K (U n))):=by
 refine tendsto_dimVol c (Eventually.of_forall fun n => ?_)
 simpa [Index.card] using Submodule.finrank_le (U n)
end
variable (c:Coords σ) (F:Level) (v:Place F)
variable (h d:ℝ) (U:Spaces c v.Completion)
private def cols:Mat (subCoords U) c v.Completion:=
 fun n => (Linear.pivot (U n)).cols
private def pick:Mat c (subCoords U) v.Completion:=
 fun n => (Linear.pivot (U n)).pick
def slotSpan:Subobject (slot c F v h d):=
 imageSubobject (slotMap (subCoords U) c F v h d h d (cols c F v U))
private lemma safe_unit {A B:ℕ → Type} (M : ∀ n,Matrix (B n) (A n) v.Completion)
  (hM : ∀ n i j, ‖M n i j‖ ≤ 1):Safe σ h d h d M:=by
 apply Safe.of_shorter _ le_rfl
 intro ε hε
 exact Eventually.of_forall fun n ⟨i,j⟩ => (hM _ _ _).trans <| by
  rw [←σ.rad_zero n]
  exact σ.rad_mono n (by linarith)
private lemma cols_safe:Safe σ h d h d (cols c F v U):=
 safe_unit F v h d _ fun n _ _ => (Linear.pivot (U n)).norm_le _ _
private lemma pick_safe:Safe σ h d h d (pick c F v U):=
 safe_unit F v h d _ fun n _ _ => (Linear.pivot (U n)).norm_pick _ _
section
variable {c F v h d U} {I:Index}
lemma slotRead_in_span {x:Lists I c v.Completion} (hx:LocalBB σ h x)
  (hxU : ∀ᶠ n in σ.f, ∀ i,x n i∈U n):
  In (slotRead c F v h d I x) (slotSpan c F v h d U):=by
 rw [slotSpan,in_image]
 let y:=run (pick c F v U) x
 have hy:LocalBB σ h y:=(pick_safe c F v h d U).run hx
 refine ⟨slotRead _ F v h d I y, ?_⟩
 rw [slotMap_read (cols_safe ..) hy,slotRead_eq ((cols_safe c F v h d U).run hy) hx]
 apply Near.zero.congr
 filter_upwards [hxU] with n hn
 ext i:1
 let p:=Linear.pivot (U n)
 change 0=p.cols.mulVec (p.pick.mulVec _)-x n i
 rw [p.pick_mulVec,p.cols_mulVec_pick _ (hn i),sub_self]
lemma in_slotSpan {z:(slot c F v h d).Test I}:
  In z (slotSpan c F v h d U) ↔
   ∃ x,LocalBB σ h x∧(∀ n i,x n i∈U n)∧slotRead c F v h d I x=z:=by
 refine ⟨?_,by rintro ⟨x,hx,hxU,rfl⟩; exact slotRead_in_span hx (.of_forall hxU)⟩
 rw [slotSpan,in_image]
 rintro ⟨w,rfl⟩
 obtain ⟨x,hx,rfl⟩:=slotRead_surj w
 have hc:=cols_safe c F v h d U
 rw [slotMap_read hc hx]
 exact ⟨_,hc.run hx,fun n _ => (Linear.pivot (U n)).cols_mulVec_mem _,rfl⟩
@[simp] theorem slotSpan_top:slotSpan c F v h d ⊤=⊤:=by
 refine top_unique (le_of_in fun I z _ => ?_)
 obtain ⟨x,hx,rfl⟩:=slotRead_surj (h:=h) z
 exact slotRead_in_span hx (.of_forall fun _ _ => trivial)
@[simp] theorem slotSpan_bot:slotSpan c F v h d ⊥=⊥:=by
 refine bot_unique (le_of_in fun I z hz => ?_)
 obtain ⟨x,hx,hxU,rfl⟩:=in_slotSpan.mp hz
 have:x=0:=funext fun n => funext (hxU n)
 simp [this,slotRead_zero]
variable {c':Coords σ} {h' d':ℝ} {M:Mat c c' v.Completion}
end
end BSD.P2.Count
end CurveBSD
end
