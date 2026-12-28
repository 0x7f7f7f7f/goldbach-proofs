import Conjectures.Goldbach.Bsd386Dispersion.Volume051
import Conjectures.Goldbach.Bsd386Dispersion.Volume052
import Conjectures.Goldbach.Bsd386Dispersion.Volume053
import Conjectures.Goldbach.Bsd386Dispersion.Volume061
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
namespace CurveBSD.BSD.P2.Profile
open Set
open scoped Classical
variable {F:Level} {p q:Profile} {δ:ℝ}
private lemma advance (hp:p.Regular F) (hq:q.Regular F) (pq:p≤q)
  (g:F.G) {a b:ℝ} (hab:a<b):
  ∃ r:Profile,r.Regular F∧p≤r∧r≤q ∧
   ∀ x,r x=if x.t∈Ioo a b∧F.res x.g=g then q x else p x:=by
 obtain ⟨M,hM⟩:=q.bounded
 let c:TimeCell:=⟨F,g,a,b,hab⟩
 have hc:(c.cutProfile .open).Regular F:=by
  refine ⟨⟨⟨c.cutProfile_nonneg _,c.compact_cutProfile _⟩, ?_⟩,c.bv_cutProfile _,c.atLevel_cutProfile _⟩
  change LowerSemicontinuous ((c.window .open).indicator 1)
  rw [c.window_open]
  exact isOpen_interior.lowerSemicontinuous_indicator zero_le_one
 refine ⟨_,hp.sup (hq.inf (hc.smul ((abs_nonneg _).trans (hM 1)))),
  le_sup_left,sup_le pq inf_le_left,fun x => ?_⟩
 rw [sup_apply,inf_apply,smul_apply,c.cutProfile_apply]
 split
 next h =>
  rw [indicator_of_mem (show x∈c.window .open from h),Pi.one_apply,mul_one]
  rw [min_eq_left ((le_abs_self _).trans (hM x)),max_eq_right (pq x)]
 next h =>
  rw [indicator_of_notMem (show x∉c.window .open from h),mul_zero]
  exact sup_eq_left.mpr (le_trans inf_le_right (hp.nonneg x))
lemma bisect (hδ:0<δ) (P:Profile → Profile → Prop)
  (trans : ∀ {p r q},Regular F p → Regular F r → Regular F q →
   p≤r → r≤q → P p r → P r q → P p q)
  (leaf : ∀ {p q},Regular F p → Regular F q → p≤q →
   ∀ y,(q-p).Within F y δ → P p q)
  (hp:p.Regular F) (hq:q.Regular F) (pq:p≤q):P p q:=by
 have single (n:ℕ) {c:ℝ} (hc:0<c) (hn:c≤δ*2^n)
   {p q} (hp:Regular F p) (hq:Regular F q) (pq:p≤q)
   (y:TimeAxis) (ht : ∀ x,q x-p x≤c)
   (band : ∀ x,p x≠q x → |x.t-y.t| ≤ c∧F.res x.g=F.res y.g):P p q:=by
  induction n generalizing c p q y with
  | zero =>
    simp only [pow_zero,mul_one] at hn
    exact leaf hp hq pq y ⟨fun x => (ht x).trans hn,
     fun x h => (band x (Ne.symm (sub_ne_zero.mp h))).1.trans hn,
     fun x h => (band x (Ne.symm (sub_ne_zero.mp h))).2⟩
  | succ n ih =>
    have depth {p q} (hp:Regular F p) (hq:Regular F q) (pq:p≤q)
      (y:TimeAxis) (ht : ∀ x,q x-p x≤c)
      (band : ∀ x,p x≠q x → |x.t-y.t| ≤ c/2∧F.res x.g=F.res y.g):P p q:=by
     let r:=(1/2:ℝ)•(p+q)
     have rv (x):r x=1/2*(p x+q x):=rfl
     have hr:Regular F r:=(hp.add hq).smul (by norm_num)
     have l:p≤r:=fun x => by rw [rv]; linarith only [pq x]
     have h:r≤q:=fun x => by rw [rv]; linarith only [pq x]
     rw [pow_succ] at hn
     have t:c/2≤δ*2^n:=by linarith only [hn]
     refine trans hp hr hq l h
      (ih (half_pos hc) t hp hr l y (fun x => by rw [rv]; linarith only [ht x])
       (fun x hx => band x ((lt_of_le_of_ne (l x) hx).trans_le (h x)).ne))
      (ih (half_pos hc) t hr hq h y (fun x => by rw [rv]; linarith only [ht x])
       (fun x hx => band x ((l x).trans_lt (lt_of_le_of_ne (h x) hx)).ne))
    obtain ⟨r,hr,l,h,v⟩:=advance hp hq pq (F.res y.g)
     (show y.t-(c+1)<y.t by linarith only [hc])
    refine trans hp hr hq l h ?_ ?_
    · refine depth hp hr l ⟨y.t-c/2,y.g⟩
       (fun x => (sub_le_sub (h x) le_rfl).trans (ht x)) ?_
      intro x hx
      rw [v] at hx
      split at hx
      next m =>
       obtain ⟨rad,col⟩:=band x hx
       exact ⟨show |x.t-(y.t-c/2)| ≤ c/2 by
        rw [abs_le] at rad ⊢; constructor <;> linarith only [rad,m.1.2],col⟩
      exact (hx rfl).elim
    · refine depth hr hq h ⟨y.t+c/2,y.g⟩
       (fun x => (sub_le_sub le_rfl (l x)).trans (ht x)) ?_
      intro x hx
      rw [v] at hx
      split at hx
      · exact (hx rfl).elim
      next m =>
       obtain ⟨rad,col⟩:=band x hx
       rw [abs_le] at rad
       have ge:y.t≤x.t:=
        le_of_not_gt fun lt => m ⟨⟨by linarith only [rad],lt⟩,col⟩
       exact ⟨show |x.t-(y.t+c/2)| ≤ c/2 by
        rw [abs_le]; constructor <;> linarith only [rad,ge],col⟩
 obtain ⟨M,hM⟩:=q.bounded
 obtain ⟨B,hB⟩:=hq.compact
 obtain ⟨c,ch⟩:=exists_gt (max (max M B) 0)
 rw [max_lt_iff,max_lt_iff] at ch
 obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (c/δ) (one_lt_two (α:=ℝ))
 rw [div_lt_iff₀' hδ] at hn
 have gap {p} (hp:Regular F p) (x):q x-p x≤c:=
  (sub_le_self _ (hp.nonneg x)).trans (((le_abs_self _).trans (hM x)).trans ch.1.1.le)
 suffices ∀ (s:Finset F.G) {p},Regular F p → p≤q →
   (∀ x,p x≠q x → F.res x.g∈s) → P p q from
  this Finset.univ hp pq fun _ _ => Finset.mem_univ _
 intro s
 induction s using Finset.induction_on with
 | empty =>
   intro p hp pq m
   exact single n ch.2 hn.le hp hq pq 1 (gap hp) fun x hx =>
    (Finset.notMem_empty _ (m x hx)).elim
 | @insert g s _ ih =>
   intro p hp pq m
   obtain ⟨r,hr,l,h,v⟩:=advance hp hq pq g (show -c<c by linarith only [ch.2])
   obtain ⟨u,hu⟩:=F.surjective_res g
   refine trans hp hr hq l h (single n ch.2 hn.le hp hr l ⟨0,u⟩
    (fun x => (sub_le_sub (h x) le_rfl).trans (gap hp x)) ?_) (ih hr h ?_)
   · intro x hx
     rw [v] at hx
     split at hx
     next m' =>
      exact ⟨by change |x.t-0| ≤ c; rw [sub_zero]; exact (abs_lt.mpr m'.1).le,
       m'.2.trans hu.symm⟩
     exact (hx rfl).elim
   · intro x hx
     rw [v] at hx
     split at hx
     · exact (hx rfl).elim
     next m' =>
      have lt:(0:ℝ)<q x:=(hp.nonneg x).trans_lt (lt_of_le_of_ne (pq x) hx)
      have rad:=abs_lt.mp ((hB x lt.ne').trans_lt ch.1.2)
      exact (Finset.mem_insert.mp (m x hx)).resolve_left fun e => m' ⟨rad,e⟩
end CurveBSD.BSD.P2.Profile
noncomputable section
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
variable {A:Arith} {X Y:A.C}
private noncomputable def gradeIso (S T:Subobject X) (f:X ⟶ Y) (Z:A.C)
  (i:Z ⟶ Y) [Mono i] (hk:T⊓kernelSubobject f=S)
  (hi:T.push f=imageSubobject i):S.grade T ≅ Z:=by
 let u:S.grade T ⟶ Subobject.grade ⊥ (T.push f):=
  Subobject.gradeMap f (by rw [le_bot_iff,Subobject.push_eq_bot_iff, ← hk]; exact inf_le_right) le_rfl
 have:IsIso u:=by
  dsimp [u]
  rw [isIso_iff_mono_and_epi,Subobject.mono_gradeMap_iff,Subobject.epi_gradeMap_iff,
   Subobject.pull_bot,hk]
  exact ⟨le_rfl,le_sup_right⟩
 refine asIso u ≪≫ (asIso (Subobject.gradeπ _ _)).symm ≪≫ ?_
 rw [hi,imageSubobject_mono]
 exact (Subobject.underlyingIso i)
variable {L U:Cut X} {S T:Cut Y} {W V:Cut (X ⊗ Y)}
noncomputable def cutGradeTensorIso
  (hL:Rational L) (hU:Rational U) (h:L≤U)
  (hS:Rational S) (hT:Rational T) (k:S≤T)
  (hV:Rational V)
  (lo:(tensorCut U T)≤V)
  (hi:V≤((tensorCut L ⊤)⊔(tensorCut ⊤ S))⊔(tensorCut U T))
  (eq:V⊓((tensorCut L ⊤)⊔(tensorCut ⊤ S))=W):
  cutGrade W V ≅ cutGrade L U ⊗ cutGrade S T:=by
 have:=hL.saturated.bundle
 have:=hS.saturated.bundle
 let f:=(sat L).proj ⊗ₘ (sat S).proj
 apply gradeIso _ _ f _ ((sat L).gradeι (sat U) ⊗ₘ (sat S).gradeι (sat T))
 · dsimp only [f]
   rw [kernel_tensor_proj, ← hL.sat_sup_tensor hS, ← eq,
    hV.sat_inf ((hL.tensor (rational_top Y)).sup ((rational_top X).tensor hS))]
 · let P:=(sat U).tensor (sat T)
   have lower : P ≤ sat V := by
    rw [hV.le_sat_iff,liftCut_tensor,hU.liftCut_sat,hT.liftCut_sat]; exact lo
   have satP:Saturated (P.push f):=by
    dsimp only [P,f]
    rw [Subobject.push_tensor]
    apply Saturated.tensor
    · apply hU.saturated.push _ (saturated_image_of_epi _)
      rw [Subobject.kernel_proj]
      exact hL.sat_mono hU h
    · apply hT.saturated.push _ (saturated_image_of_epi _)
      rw [Subobject.kernel_proj]
      exact hS.sat_mono hT k
   have upper:(sat V).push f≤P.push f:=by
    rw [satP.le_iff,liftCut_push,liftCut_push,hV.liftCut_sat,pushCut_le_iff,
     pullCut_pushCut,pullCut_tensor_bot,pullCut_proj_bot,pullCut_proj_bot,
     hL.liftCut_sat,hS.liftCut_sat,liftCut_tensor,hU.liftCut_sat,hT.liftCut_sat]
    exact hi
   rw [upper.antisymm (Subobject.push_mono _ lower),Subobject.push_tensor,Subobject.tensor_def]
   rfl
lemma tensorCut_inter_sup (h:L≤U) (k:S≤T):
  ((tensorCut U T))⊓((tensorCut L ⊤)⊔(tensorCut ⊤ S))=(tensorCut L T)⊔(tensorCut U S):=by
 rw [tensorCut_eq_inf U T,inf_assoc, ← inf_sup_assoc_of_le _ (tensorCut_mono le_rfl k),
  inf_comm ((tensorCut _ T)) ((tensorCut _ _)), ← tensorCut_eq_inf,sup_comm ((tensorCut _ T)),
  ← inf_sup_assoc_of_le _ (tensorCut_mono h le_top), ← tensorCut_eq_inf,sup_comm]
noncomputable def cutGradeGridIso
  (hL:Rational L) (hU:Rational U) (h:L≤U)
  (hS:Rational S) (hT:Rational T) (k:S≤T):
  cutGrade ((tensorCut L T)⊔(tensorCut U S)) ((tensorCut U T)) ≅ cutGrade L U ⊗ cutGrade S T:=
 cutGradeTensorIso hL hU h hS hT k (hU.tensor hT) le_rfl le_sup_right
  (tensorCut_inter_sup h k)
noncomputable def cutGradeLeftIso (hL:Rational L) (hU:Rational U) (h:L≤U)
  (hT:Rational T):
  cutGrade ((tensorCut L T)) ((tensorCut U T)) ≅ cutGrade L U ⊗ cutGrade ⊥ T:=by
 simpa using cutGradeGridIso hL hU h (rational_bot _) hT bot_le
noncomputable def cutGradeRightSupIso (hL:Rational L)
  (hS:Rational S) (hT:Rational T) (k:S≤T):
  cutGrade ((tensorCut L ⊤)⊔(tensorCut ⊤ S)) ((tensorCut L ⊤)⊔(tensorCut ⊤ T)) ≅ cutGrade L ⊤ ⊗ cutGrade S T:=
 cutGradeTensorIso hL (rational_top _) le_top hS hT k
  ((hL.tensor (rational_top _)).sup ((rational_top _).tensor hT)) le_sup_right
  (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  (inf_eq_right.mpr (sup_le_sup le_rfl (tensorCut_mono le_rfl k)))
end CurveBSD.BSD.P2.H
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory BSD.SharedCat
variable {A:Arith} {X:A.C}
variable {S T R:Subobject X} {L U P Q:Cut X}
lemma chi_grade (h:S≤T) (b:ℝ):
  chi (S.grade T) b=subchi T b-subchi S b:=by
 simp only [chi,subchi,deg_grade h,mass_grade h,subdeg]
 ring
lemma subchi_ofGrade (S T:Subobject X) (R:Subobject (S.grade T)) (b:ℝ):
  subchi (S.ofGrade T R) b=subchi R b+subchi S b:=by
 simp only [subchi,chi, ← subdeg.eq_1,subdeg_ofGrade,mass_ofGrade]
 ring
lemma subchi_toGrade (hs:S≤R) (ht:R≤T) (b:ℝ):
  subchi (S.toGrade T R) b=subchi R b-subchi S b:=by
 rw [eq_sub_iff_add_eq, ← subchi_ofGrade,Subobject.ofGrade_toGrade,
  sup_eq_right.mpr hs,sup_eq_right.mpr (hs.trans ht),inf_eq_right.mpr ht]
lemma subchi_le_H0_grade (hs:S≤R) (ht:R≤T) (b:ℝ):
  subchi R b-subchi S b≤H0 (S.grade T) b:=by
 rw [← subchi_toGrade hs ht]
 exact subchi_le_H0 ..
lemma exists_H0_grade (h:S≤T) (b:ℝ):
  ∃ R:Subobject X,S≤R∧R≤T∧subchi R b-subchi S b=H0 (S.grade T) b:=by
 obtain ⟨R,hR⟩:=exists_subchi_eq (S.grade T) b
 let i:=Subobject.gradeInterval h R
 refine ⟨_,i.2.1,i.2.2, ?_⟩
 change subchi (S.ofGrade T R) b-_=_
 rw [subchi_ofGrade,add_sub_cancel_right,hR]
lemma H0_grade_le (h:S≤T) {b r:ℝ}
  (hr : ∀ R:Subobject X,S≤R → R≤T → subchi R b-subchi S b≤r):
  H0 (S.grade T) b≤r:=by
 obtain ⟨R,hs,ht,e⟩:=exists_H0_grade h b
 exact e.ge.trans (hr R hs ht)
lemma H1_grade_le (h:S≤T) {b r:ℝ}
  (hr : ∀ R:Subobject X,S≤R → R≤T → subchi R b-subchi T b≤r):
  H1 (S.grade T) b≤r:=by
 rw [H1,chi_grade h,sub_le_iff_le_add]
 exact H0_grade_le h (fun R hs ht => by linarith only [hr R hs ht])
lemma H0_grade_add (hs:S≤R) (ht:R≤T) (b:ℝ):
  H0 (S.grade T) b≤H0 (S.grade R) b+H0 (R.grade T) b:=
 H0_shortExact (Subobject.gradeSC₃_shortExact hs ht) b
section
variable (hl:Rational L) (hu:Rational U) (h:L≤U)
include hl hu h
lemma chi_cutGrade (b:ℝ):
  chi (cutGrade L U) b=cutChi U b-cutChi L b:=by
 rw [chi,deg_cutGrade hl hu h,mass_cutGrade hl hu h,cutChi,cutChi]
 ring
lemma cutChi_cutGradeOut {P:Cut (cutGrade L U)} (hp:Rational P) (b:ℝ):
  cutChi (cutGradeOut L U P) b=cutChi P b+cutChi L b:=by
 rw [cutChi,cutDeg_cutGradeOut hl hu h hp,size_cutGradeOut hl,cutChi,cutChi]
 ring
omit h in
lemma cutChi_cutGradeIn (hp:Rational P) (h1:L≤P) (h2:P≤U) (b:ℝ):
  cutChi (cutGradeIn L U P) b=cutChi P b-cutChi L b:=by
 rw [cutChi,cutDeg_cutGradeIn hl hu hp h1 h2,size_cutGradeIn hl hu h1 h2,cutChi,cutChi]
 ring
omit h in
lemma cutChi_le_H0_grade (hp:Rational P) (h1:L≤P) (h2:P≤U) (b:ℝ):
  cutChi P b-cutChi L b≤H0 (cutGrade L U) b:=by
 rw [← cutChi_cutGradeIn hl hu hp h1 h2]
 exact (hp.cutGradeIn L U).le_H0 b
lemma H0_cutGrade (b:ℝ):
  H0 (cutGrade L U) b=betweenH L U b-cutChi L b:=by
 apply le_antisymm
 · refine H0_le_cuts (fun P hp ↦ ?_)
   rw [le_sub_iff_add_le, ← cutChi_cutGradeOut hl hu h hp]
   exact hp.cutGradeOut.le_betweenH (le_cutGradeOut hl P) (cutGradeOut_le hl hu h P) b
 · rw [sub_le_iff_le_add]
   exact (hl.has_left h).betweenH_le (fun P hp l u ↦
    sub_le_iff_le_add.mp (cutChi_le_H0_grade hl hu hp l u b))
lemma H1_cutGrade (b:ℝ):
  H1 (cutGrade L U) b=betweenH L U b-cutChi U b:=by
 rw [H1,H0_cutGrade hl hu h,chi_cutGrade hl hu h]
 ring
lemma wins_cutGradeOut (P:Cut (cutGrade L U)) (b:ℝ):
  Wins L U b (cutGradeOut L U P) ↔ Wins ⊥ ⊤ b P:=by
 constructor
 · intro hp
   have hp':=rational_cutGradeOut.mp hp.rational
   refine ⟨hp',bot_le,le_top, ?_⟩
   change _=H0 _ _
   rw [H0_cutGrade hl hu h, ← hp.value,cutChi_cutGradeOut hl hu h hp']
   ring
 intro hp
 refine ⟨hp.rational.cutGradeOut,le_cutGradeOut hl P,cutGradeOut_le hl hu h P, ?_⟩
 have e:cutChi P b=H0 _ _:=hp.value
 rw [cutChi_cutGradeOut hl hu h hp.rational,e,H0_cutGrade hl hu h,sub_add_cancel]
omit h in
lemma Wins.cutGradeIn {b:ℝ} (hp:Wins L U b P):
  Wins ⊥ ⊤ b (cutGradeIn L U P):=by
 rwa [← wins_cutGradeOut hl hu hp.hasRational.le,cutGradeOut_in hl hu hp.lower hp.upper]
lemma geCut_cutGrade (s:ℝ):
  geCut (cutGrade L U) s=cutGradeIn L U (betweenGE L U s):=by
 have hp:=(hl.has_left h).winsGE s
 apply le_antisymm _ (hp.cutGradeIn hl hu).le_GE
 rw [← cutGradeOut_le_iff,cutGradeOut_in hl hu hp.lower hp.upper]
 exact ((wins_cutGradeOut hl hu h ..).mpr (wins_geCut ..)).le_GE
lemma gtCut_cutGrade (s:ℝ):
  gtCut (cutGrade L U) s=cutGradeIn L U (betweenGT L U s):=by
 have hp:=(hl.has_left h).winsGT s
 apply le_antisymm (hp.cutGradeIn hl hu).GT_le
 rw [← cutGradeOut_le_iff,cutGradeOut_in hl hu hp.lower hp.upper]
 exact ((wins_cutGradeOut hl hu h ..).mpr (wins_gtCut ..)).GT_le
end
variable {b:ℝ}
lemma betweenH_mono {L' U':Cut X} (h:HasRational L U)
  (hl:L'≤L) (hu:U≤U') (b:ℝ):
  betweenH L U b≤betweenH L' U' b:=
 h.betweenH_le (fun _ hp l u => hp.le_betweenH (hl.trans l) (u.trans hu) _)
lemma Wins.restrict (hp:Wins L U b P) {L' U':Cut X}
  (hl:L≤L') (hu:U'≤U) (l:L'≤P) (u:P≤U'):
  Wins L' U' b P:=
 hp.rational.wins_of_ge l u
  ((betweenH_mono ⟨P,hp.rational,l,u⟩ hl hu b).trans_eq hp.value.symm)
lemma Wins.H0_zero (hp:Wins L U b P) (hq:Rational Q)
  (h:P≤Q) (hu:Q≤U):
  H0 (cutGrade P Q) b=0:=by
 rw [H0_cutGrade hp.rational hq h,
  (hp.restrict hp.lower hu le_rfl h).value,sub_self]
lemma Wins.H1_zero (hp:Wins L U b P) (hq:Rational Q)
  (hl:L≤Q) (h:Q≤P):
  H1 (cutGrade Q P) b=0:=by
 rw [H1_cutGrade hq hp.rational h,
  (hp.restrict hl hp.upper h le_rfl).value,sub_self]
end CurveBSD.BSD.P2.H
end
end
section
section
noncomputable section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp
open H hiding Cut
open SharedCat
variable {A:Arith} {U V W U' V':Glass A}
structure Drop (U V:Glass A) where
 emb:V.obj ⟶ U.obj
 [mono:Mono emb]
lemma Drop.ext {U V:Glass A} {a₁ a₂:Drop U V}
  (h1:a₁.emb=a₂.emb):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Drop.mk.injEq]
 exact h1
noncomputable instance projection1564L32p1:BsdAux.TypeOf (@Drop.mono) := @Drop.mono
export Drop (emb)
def pre (f:Drop U V) (x:Cut V):Cut U:=du _ (pushCut f.emb (pr x))
def reflDrop (U:Glass A):Drop U U:=⟨𝟙 _⟩
def chain (f:Drop U V) (g:Drop V W):Drop U W:=⟨g.emb ≫ f.emb⟩
def pair (U V:Glass A):Glass A:=⟨U.obj ⊗ V.obj⟩
def plus (x:Cut U) (y:Cut V):Cut ((pair U V)):=du _ ((BSD.P2.H.tensorCut (pr x) (pr y)))
def pairDrop (f:Drop U U') (g:Drop V V'):Drop ((pair U V)) ((pair U' V')):=
 let h:Mono (f.emb ⊗ₘ g.emb):=inferInstance
 @Drop.mk _ _ _ _ h
def swapDrop (U V:Glass A):Drop ((pair V U)) ((pair U V)):=
 let h:Mono (β_ U.obj V.obj).hom:=inferInstance
 @Drop.mk _ _ _ _ h
def assDrop (U V W:Glass A):Drop ((pair (((pair U V))) W)) ((pair U (pair V W))):=
 let h:Mono (α_ U.obj V.obj W.obj).inv:=inferInstance
 @Drop.mk _ _ _ _ h
def unassDrop (U V W:Glass A):Drop ((pair U (pair V W))) ((pair (((pair U V))) W)):=
 let h:Mono (α_ U.obj V.obj W.obj).hom:=inferInstance
 @Drop.mk _ _ _ _ h
def lc (x:Cut U) (V:Glass A):Cut ((pair U V)):=(plus x ⊥)
def rc (U:Glass A) (y:Cut V):Cut ((pair U V)):=(plus ⊥ y)
def rect (x:Cut U) (y:Cut V):Cut ((pair U V)):=lc x V⊓rc U y
def swap (x:Cut ((pair U V))):Cut ((pair V U)):=pre (swapDrop U V) x
def rass (x:Cut ((pair U (pair V W)))):Cut ((pair (((pair U V))) W)):=
 pre (assDrop U V W) x
def unrass (x:Cut ((pair (((pair U V))) W))):Cut ((pair U (pair V W))):=
 pre (unassDrop U V W) x
lemma pre_top (f:Drop U V):pre f ⊤=⊤:=
 Subobject.push_bot (A.η.map (emb f))
lemma pre_sup (f:Drop U V) (x y):pre f (x⊔y)=pre f x⊔pre f y:=
 Subobject.push_inf (A.η.map (emb f)) (pr x) (pr y)
lemma pre_inf (f:Drop U V) (x y):pre f (x⊓y)=pre f x⊓pre f y:=
 Subobject.push_sup (A.η.map (emb f)) (pr x) (pr y)
lemma cod_pre (f:Drop U V) (x):cod (pre f x)=cod x:=by
 rw [cod_pr,cod_pr]
 exact size_pushCut_mono (emb f) (pr x)
lemma rat_pre (f:Drop U V) (x):Ratl (pre f x) ↔ Ratl x:=
 rational_push_iff (U:=pr x) (emb f)
lemma cost_pre (f:Drop U V) {x} (h:Ratl x):cost (pre f x)=cost x:=
 congrArg Neg.neg (h.primal.cutDeg_push_of_mono (emb f))
lemma pre_full (f:Drop U V) {x} (hx:pre f ⊥≤x) : ∃ y,x=pre f y:=by
 use du _ (pullCut (emb f) (pr x))
 change pr x=Subobject.push (A.η.map (emb f)) (Subobject.pull _ _)
 rw [Subobject.push_pull, ← Subobject.push_top]
 symm
 exact inf_of_le_right hx
lemma dim_pair (U V:Glass A):dim ((pair U V))=dim U*dim V:=by
 simp only [dim_mass]
 exact mass_tensor U.obj V.obj
lemma cod_plus (x:Cut U) (y:Cut V):
  cod ((plus x y))=cod x*cod y:=by simp only [cod_pr]; exact size_tensorCut (pr x) (pr y)
lemma plus_sup (x z:Cut U) (y w:Cut V):
  (plus (x⊔z) (y⊔w))=(plus x y)⊔(plus z w):=
 tensorCut_inf_inf (pr x) (pr z) (pr y) (pr w)
lemma rat_plus {x:Cut U} {y:Cut V}:
  Ratl x → Ratl y → Ratl ((plus x y)):=
 fun hx hy => hx.primal.tensor hy
lemma cost_plus {x:Cut U} {y:Cut V} (hx:Ratl x) (hy:Ratl y):
  cost ((plus x y))=cost x*cod y+cod x*cost y:=by
 simp only [cost,cod_pr]
 change -cutDeg ((BSD.P2.H.tensorCut (pr x) (pr y)))=_
 rw [hx.primal.cutDeg_tensor hy.primal]
 ring
lemma refl_chain (f:Drop U V):(chain (reflDrop U) f)=f:=
 Drop.ext (Category.comp_id (emb f))
lemma chain_refl (f:Drop U V):(chain f (reflDrop V))=f:=
 Drop.ext (Category.id_comp (emb f))
lemma chain_assoc {U V W X:Glass A} (f:Drop U V) (g:Drop V W) (h:Drop W X):
  (chain (((chain f g))) h)=(chain f (chain g h)):=
 Drop.ext (Category.assoc (emb h) (emb g) (emb f)).symm
lemma pre_refl (x:Cut U):pre (reflDrop U) x=x:=
 pushCut_id (pr x)
lemma pre_chain (f:Drop U V) (g:Drop V W) (x:Cut W):
  pre ((chain f g)) x=pre f (pre g x):=
 pushCut_comp (emb g) (emb f) (pr x)
lemma pair_refl (U V:Glass A):(pairDrop (reflDrop U) (reflDrop V))=reflDrop ((pair U V)):=
 Drop.ext (id_tensorHom_id U.obj V.obj)
lemma chain_pair {U'' V'':Glass A} (f:Drop U U') (g:Drop V V')
  (f':Drop U' U'') (g':Drop V' V''):
  (chain (pairDrop f g) (pairDrop f' g'))=(pairDrop (((chain f f'))) (((chain g g')))):=
 Drop.ext
  (tensorHom_comp_tensorHom (emb f') (emb g') (emb f) (emb g))
lemma pre_pair_plus (f:Drop U U') (g:Drop V V') (x y):
  pre ((pairDrop f g)) ((plus x y))=(plus (pre f x) (pre g y)):=
 pushCut_tensor (emb f) (emb g) (pr x) (pr y)
lemma chain_swap_swap (U V:Glass A):(chain (swapDrop V U) (swapDrop U V))=reflDrop _:=
 Drop.ext (SymmetricCategory.symmetry U.obj V.obj)
lemma chain_ass_unass (U V W:Glass A):(chain (assDrop U V W) (unassDrop U V W))=reflDrop _:=
 Drop.ext (α_ U.obj V.obj W.obj).hom_inv_id
lemma chain_unass_ass (U V W:Glass A):(chain (unassDrop U V W) (assDrop U V W))=reflDrop _:=
 Drop.ext (α_ U.obj V.obj W.obj).inv_hom_id
lemma swap_nat (f:Drop U U') (g:Drop V V'):
  (chain (swapDrop U V) (pairDrop f g))=(chain (pairDrop g f) (swapDrop U' V')):=
 Drop.ext (BraidedCategory.braiding_naturality (emb f) (emb g))
lemma ass_nat {U V W U' V' W':Glass A} (f:Drop U U') (g:Drop V V') (h:Drop W W'):
  (chain (assDrop U V W) ((pairDrop f (pairDrop g h))))=(chain ((pairDrop (((pairDrop f g))) h)) (assDrop U' V' W')):=
 Drop.ext (associator_inv_naturality (emb f) (emb g) (emb h))
lemma swap_plus (x:Cut U) (y:Cut V):
  swap ((plus x y))=(plus y x):=
 pushCut_braiding (pr x) (pr y)
lemma rass_plus (x:Cut U) (y:Cut V) (z:Cut W):
  rass ((plus x (plus y z)))=(plus (((plus x y))) z):=
 pushCut_associator_inv (pr x) (pr y) (pr z)
@[simp] theorem rewrite1564L196p1:BsdAux.TypeOf (@pre_top) := @pre_top
@[simp] theorem rewrite1564L196p2:BsdAux.TypeOf (@cod_pre) := @cod_pre
@[simp] theorem rewrite1564L196p3:BsdAux.TypeOf (@dim_pair) := @dim_pair
@[simp] theorem rewrite1564L196p4:BsdAux.TypeOf (@cod_plus) := @cod_plus
@[simp] theorem rewrite1564L197p1:BsdAux.TypeOf (@refl_chain) := @refl_chain
@[simp] theorem rewrite1564L197p2:BsdAux.TypeOf (@chain_refl) := @chain_refl
@[simp] theorem rewrite1564L197p3:BsdAux.TypeOf (@pre_refl) := @pre_refl
@[simp] theorem rewrite1564L197p4:BsdAux.TypeOf (@pair_refl) := @pair_refl
@[simp] theorem rewrite1564L198p1:BsdAux.TypeOf (@chain_swap_swap) := @chain_swap_swap
@[simp] theorem rewrite1564L198p2:BsdAux.TypeOf (@chain_ass_unass) := @chain_ass_unass
@[simp] theorem rewrite1564L198p3:BsdAux.TypeOf (@chain_unass_ass) := @chain_unass_ass
variable (f:Drop U V) {x y:Cut V}
@[simp] theorem dirDist_pre (x y:Cut V):dirDist (pre f x) (pre f y)=dirDist x y:=by
 rw [dirDist_cod, ← pre_sup,cod_pre,cod_pre, ← dirDist_cod]
@[simp] theorem dist_pre (x y:Cut V):dist (pre f x) (pre f y)=dist x y:=by
 simp only [dist_eq_dirDist_add,dirDist_pre]
@[simp] theorem pre_le_pre:pre f x≤pre f y ↔ x≤y:=by
 rw [← dirDist_eq_zero,dirDist_pre,dirDist_eq_zero]
@[simp] theorem pre_eq_pre:pre f x=pre f y ↔ x=y:=by
 rw [← dist_eq_zero,dist_pre,dist_eq_zero]
lemma pre_mono (h:x≤y):pre f x≤pre f y:=(pre_le_pre f).mpr h
lemma Ratl.pre (hx:Ratl x):Ratl (pre f x):=(rat_pre ..).mpr hx
lemma Free.pre (hx:Free x):Free (pre f x):=
 ⟨hx.rat.pre f,(cost_pre f hx.rat).trans hx.cost_zero⟩
@[simp] theorem dirDist_pre_bot (x:Cut V):dirDist (pre f x) (pre f ⊥)=size x:=by simp
@[simp] theorem size_pre_bot:size (pre f ⊥)=dim U-dim V:=by
 rw [eq_sub_iff_add_eq]
 simpa using size_add_cod (pre f ⊥)
lemma size_pre (x:Cut V):size (pre f x)=(dim U-dim V)+size x:=by
 rw [← size_pre_bot f, ← dirDist_pre_bot f,
  dirDist_of_ge (pre_mono f bot_le),add_sub_cancel]
lemma size_pre_of_dim (h:dim U=dim V) (x:Cut V):size (pre f x)=size x:=by
 rw [size_pre,h,sub_self,zero_add]
open Limits
@[simp] lemma chain_cancel (g h:Drop V W):
  (chain f g)=(chain f h) ↔ g=h:=
 ⟨fun e => Drop.ext ((cancel_mono f.emb).mp (congrArg Drop.emb e)),congrArg _⟩
lemma Drop.factor (g:Drop U W) (h:pre f ⊥≤pre g ⊥):
  ∃ k,(chain f k)=g:=by
 have h:Subobject.mk g.emb≤Subobject.mk f.emb:=by
  rw [← imageSubobject_mono, ← imageSubobject_mono,(saturated_image _).le_iff,
   liftCut_image,liftCut_image,← Subobject.push_top, ← Subobject.push_top]
  exact h
 exact ⟨⟨Subobject.ofMkLEMk _ _ h⟩,Drop.ext (Subobject.ofMkLEMk_comp h)⟩
lemma Drop.isIso (h:pre f ⊥=⊥):IsIso f.emb:=by
 obtain ⟨g,e⟩:=f.factor (reflDrop _) (h.trans_le bot_le)
 have v:(chain g f)=reflDrop _:=by
  rw [← chain_cancel f, ← chain_assoc,e,refl_chain,chain_refl]
 exact ⟨g.emb,congrArg Drop.emb v,congrArg Drop.emb e⟩
lemma Drop.equate (g:Drop U W) (h:pre f ⊥=pre g ⊥):
  ∃ k,(chain f k)=g∧pre k ⊥=⊥∧IsIso k.emb:=by
 obtain ⟨k,rfl⟩:=f.factor g h.le
 rw [pre_chain,pre_eq_pre] at h
 exact ⟨k,rfl,h.symm,k.isIso h.symm⟩
end BSD.P2.Edges.Opp
end CurveBSD
end
end
end
noncomputable section
namespace CurveBSD.BSD.P2.Edges.Opp
open SharedCat
variable {O:H.Arith} {U V:Glass O}
section Plus
@[simp] theorem plus_top (x:Cut U):(plus x (⊤:Cut V))=⊤:=
 cod_eq_zero.mp (by rw [cod_plus,cod_top,mul_zero])
@[simp] theorem top_plus (y:Cut V):(plus (⊤:Cut U) y)=⊤:=
 cod_eq_zero.mp (by rw [cod_plus,cod_top,zero_mul])
@[simp] theorem bot_plus_bot:(plus (⊥:Cut U) (⊥:Cut V))=⊥:=
 cod_eq_dim.mp (by rw [cod_plus,cod_bot,cod_bot,dim_pair])
lemma plus_mono {x a:Cut U} {y b:Cut V} (hx:x≤a) (hy:y≤b):
  (plus x y)≤(plus a b):=by
 rw [← sup_eq_right, ← plus_sup,sup_of_le_right hx,sup_of_le_right hy]
lemma sup_plus (x a:Cut U) (y:Cut V):
  (plus (x⊔a) y)=(plus x y)⊔(plus a y):=by rw [← plus_sup,sup_idem]
lemma plus_sup_right (x:Cut U) (y b:Cut V):
  (plus x (y⊔b))=(plus x y)⊔(plus x b):=by rw [← plus_sup,sup_idem]
@[simp] theorem dirDist_plus_left (x a:Cut U) (y:Cut V):
  dirDist ((plus x y)) ((plus a y))=dirDist x a*cod y:=by
 rw [dirDist_cod, ← sup_plus,cod_plus,cod_plus, ← sub_mul, ← dirDist_cod]
@[simp] theorem dirDist_plus_right (x:Cut U) (y b:Cut V):
  dirDist ((plus x y)) ((plus x b))=cod x*dirDist y b:=by
 rw [dirDist_cod, ← plus_sup_right,cod_plus,cod_plus, ← mul_sub, ← dirDist_cod]
lemma inf_plus (x a:Cut U) (y:Cut V):
  (plus (x⊓a) y)=(plus x y)⊓(plus a y):=by
 refine eq_of_le_of_size_le (le_inf (plus_mono inf_le_left le_rfl)
  (plus_mono inf_le_right le_rfl)) ?_
 have h:dirDist ((plus x y)) ((plus (x⊓a) y))=dirDist ((plus x y)) ((plus a y)):=by simp
 rw [dirDist_of_ge (plus_mono inf_le_left le_rfl),dirDist,sub_right_inj] at h
 exact h.ge
lemma plus_inf (x:Cut U) (y b:Cut V):
  (plus x (y⊓b))=(plus x y)⊓(plus x b):=by
 refine eq_of_le_of_size_le (le_inf (plus_mono le_rfl inf_le_left)
  (plus_mono le_rfl inf_le_right)) ?_
 have h:dirDist ((plus x y)) ((plus x (y⊓b)))=dirDist ((plus x y)) ((plus x b)):=by simp
 rw [dirDist_of_ge (plus_mono le_rfl inf_le_left),dirDist,sub_right_inj] at h
 exact h.ge
lemma Ratl.plus {x:Cut U} {y:Cut V} (hx:Ratl x) (hy:Ratl y):
  Ratl ((plus x y)):=rat_plus hx hy
lemma Free.plus {x:Cut U} {y:Cut V} (hx:Free x) (hy:Free y):
  Free ((plus x y)):=⟨hx.rat.plus hy.rat,by simp [cost_plus hx.rat hy.rat,
   hx.cost_zero,hy.cost_zero]⟩
end Plus
section Cylinders
@[simp] theorem lc_bot:lc (⊥:Cut U) V=⊥:=bot_plus_bot
@[simp] theorem rc_bot:rc U (⊥:Cut V)=⊥:=bot_plus_bot
@[simp] theorem lc_top:lc (⊤:Cut U) V=⊤:=top_plus _
@[simp] theorem rc_top:rc U (⊤:Cut V)=⊤:=plus_top _
lemma lc_mono {x a:Cut U} (h:x≤a) (V:Glass O):lc x V≤lc a V:=plus_mono h le_rfl
lemma rc_mono (U:Glass O) {y b:Cut V} (h:y≤b):rc U y≤rc U b:=plus_mono le_rfl h
lemma plus_cyl (x:Cut U) (y:Cut V):(plus x y)=lc x V⊔rc U y:=by
 rw [lc,rc, ← plus_sup,sup_bot_eq,bot_sup_eq]
@[simp] theorem lc_sup (x y:Cut U) (V:Glass O):lc (x⊔y) V=lc x V⊔lc y V:=
 sup_plus ..
@[simp] theorem lc_inf (x y:Cut U) (V:Glass O):lc (x⊓y) V=lc x V⊓lc y V:=
 inf_plus ..
@[simp] theorem dirDist_lc (x y:Cut U) (V:Glass O):
  dirDist (lc x V) (lc y V)=dirDist x y*dim V:=by simp [lc]
@[simp] theorem rc_sup (x y:Cut U) (V:Glass O):rc V (x⊔y)=rc V x⊔rc V y:=
 plus_sup_right ..
@[simp] theorem rc_inf (x y:Cut U) (V:Glass O):rc V (x⊓y)=rc V x⊓rc V y:=
 plus_inf ..
@[simp] theorem dirDist_rc (x y:Cut U) (V:Glass O):
  dirDist (rc V x) (rc V y)=dim V*dirDist x y:=by simp [rc]
@[simp] theorem size_lc (x:Cut U) (V:Glass O):
  size (lc x V)=size x*dim V:=by
 simpa only [lc_bot,dirDist_bot] using dirDist_lc x ⊥ V
@[simp] theorem cod_lc (x:Cut U) (V:Glass O):
  cod (lc x V)=cod x*dim V:=by simp [lc]
lemma Ratl.lc {x:Cut U} (hx:Ratl x) (V:Glass O):Ratl (lc x V):=
 Ratl.plus hx rat_bot
lemma Free.lc {x:Cut U} (hx:Free x) (V:Glass O):Free (lc x V):=
 Free.plus hx free_bot
lemma cost_lc {x:Cut U} (hx:Ratl x) (V:Glass O):
  cost (lc x V)=cost x*dim V:=by simp [lc,cost_plus hx rat_bot]
@[simp] theorem size_rc (x:Cut U) (V:Glass O):
  size (rc V x)=dim V*size x:=by
 simpa only [rc_bot,dirDist_bot] using dirDist_rc x ⊥ V
@[simp] theorem cod_rc (x:Cut U) (V:Glass O):
  cod (rc V x)=dim V*cod x:=by simp [rc]
lemma Ratl.rc {x:Cut U} (hx:Ratl x) (V:Glass O):Ratl (rc V x):=
 Ratl.plus rat_bot hx
lemma Free.rc {x:Cut U} (hx:Free x) (V:Glass O):Free (rc V x):=
 Free.plus free_bot hx
end Cylinders
section Rectangles
@[simp] theorem rect_top (x:Cut U):(rect x (⊤:Cut V))=lc x V:=by simp [rect]
@[simp] theorem top_rect (y:Cut V):(rect (⊤:Cut U) y)=rc U y:=by simp [rect]
@[simp] theorem rect_bot (x:Cut U):(rect x (⊥:Cut V))=⊥:=by simp [rect]
@[simp] theorem bot_rect (y:Cut V):(rect (⊥:Cut U) y)=⊥:=by simp [rect]
lemma rect_le_lc (x:Cut U) (y:Cut V):(rect x y)≤lc x V:=inf_le_left
lemma rect_le_rc (x:Cut U) (y:Cut V):(rect x y)≤rc U y:=inf_le_right
lemma rect_le_plus_of_left {x a:Cut U} {y b:Cut V} (h:x≤a):
  (rect x y)≤(plus a b):=
 (rect_le_lc ..).trans (plus_mono h bot_le)
lemma rect_le_plus_of_right {x a:Cut U} {y b:Cut V} (h:y≤b):
  (rect x y)≤(plus a b):=
 (rect_le_rc ..).trans (plus_mono bot_le h)
lemma rect_mono {x a:Cut U} {y b:Cut V} (hx:x≤a) (hy:y≤b):
  (rect x y)≤(rect a b):=inf_le_inf (lc_mono hx _) (rc_mono _ hy)
lemma rect_inf (x a:Cut U) (y b:Cut V):
  (rect (x⊓a) (y⊓b))=(rect x y)⊓(rect a b):=by
 simp only [rect,lc_inf,rc_inf]
 ac_rfl
@[simp] theorem size_rect (x:Cut U) (y:Cut V):
  size ((rect x y))=size x*size y:=by
 have h:=size_mod (lc x V) (rc U y)
 rw [← plus_cyl,size_lc,size_rc] at h
 have h':=cod_plus x y
 rw [cod,dim_pair,cod,cod] at h'
 unfold rect
 linear_combination h+h'
@[simp] theorem dirDist_rect_left (x a:Cut U) (y:Cut V):
  dirDist ((rect x y)) ((rect a y))=dirDist x a*size y:=by
 rw [dirDist, ← rect_inf,inf_idem,size_rect,size_rect,dirDist,sub_mul]
lemma sup_rect (x a:Cut U) (y:Cut V):
  (rect (x⊔a) y)=(rect x y)⊔(rect a y):=by
 refine Eq.symm <| eq_of_le_of_size_le (sup_le (rect_mono le_sup_left le_rfl)
  (rect_mono le_sup_right le_rfl)) ?_
 have h:=size_mod ((rect x y)) ((rect a y))
 rw [← rect_inf,inf_idem,size_rect,size_rect,size_rect] at h
 rw [size_rect]
 apply le_of_eq
 linear_combination size y*size_mod x a-h
@[simp] theorem dirDist_rect_right (x a:Cut U) (y:Cut V):
  dirDist ((rect y x)) ((rect y a))=size y*dirDist x a:=by
 rw [dirDist, ← rect_inf,inf_idem,size_rect,size_rect,dirDist,mul_sub]
lemma rect_sup (x a:Cut U) (y:Cut V):
  (rect y (x⊔a))=(rect y x)⊔(rect y a):=by
 refine Eq.symm <| eq_of_le_of_size_le (sup_le (rect_mono le_rfl le_sup_left)
  (rect_mono le_rfl le_sup_right)) ?_
 have h:=size_mod ((rect y x)) ((rect y a))
 rw [← rect_inf,inf_idem,size_rect,size_rect,size_rect] at h
 rw [size_rect]
 apply le_of_eq
 linear_combination size y*size_mod x a-h
lemma Ratl.rect {x:Cut U} {y:Cut V} (hx:Ratl x) (hy:Ratl y):
  Ratl ((rect x y)):=(hx.lc V).inf (hy.rc U)
lemma Free.rect {x:Cut U} {y:Cut V} (hx:Free x) (hy:Free y):
  Free ((rect x y)):=(hx.lc V).inf (hy.rc U)
end Rectangles
section Exchange
private lemma exchange_nested {x a:Cut U} {y b:Cut V}
  (hx:a≤x) (hy:b≤y):
  (rect x y)⊔(plus a b)=(plus x b)⊓(plus a y):=by
 have h₁:rc U b≤lc a V⊔rc U y:=(rc_mono _ hy).trans le_sup_right
 simp only [rect,plus_cyl]
 rw [sup_comm (lc x V),sup_inf_assoc_of_le _ h₁,
  inf_comm (lc x V) (_⊔_),sup_inf_assoc_of_le _ (lc_mono hx V)]
 ac_rfl
lemma rect_sup_plus (x a:Cut U) (y b:Cut V):
  (rect x y)⊔(plus a b)=(plus (x⊔a) b)⊓(plus a (y⊔b)):=by
 rw [← exchange_nested le_sup_right le_sup_right]
 refine le_antisymm (sup_le_sup (rect_mono le_sup_left le_sup_left) le_rfl)
  (sup_le ?_ le_sup_right)
 rw [sup_rect,rect_sup]
 exact sup_le (sup_le le_sup_left ((rect_le_plus_of_right le_rfl).trans le_sup_right))
  ((rect_le_plus_of_left le_rfl).trans le_sup_right)
lemma cod_mod (x y:Cut U):cod (x⊔y)+cod (x⊓y)=cod x+cod y:=by
 unfold cod
 linear_combination -(size_mod x y)
lemma dirDist_rect_plus (x a:Cut U) (y b:Cut V):
  dirDist ((rect x y)) ((plus a b))=dirDist x a*dirDist y b:=by
 have h:=cod_mod ((plus (x⊔a) b)) ((plus a (y⊔b)))
 rw [← plus_sup,sup_of_le_left le_sup_right,
  sup_of_le_right le_sup_right,cod_plus,cod_plus,cod_plus] at h
 rw [dirDist_cod,dirDist_cod x,dirDist_cod y,rect_sup_plus,cod_plus]
 linear_combination -h
lemma rect_inf_plus (x a:Cut U) (y b:Cut V):
  (rect x y)⊓(plus a b)=(rect (x⊓a) y)⊔(rect x (y⊓b)):=by
 refine Eq.symm <| eq_of_le_of_size_le (sup_le (le_inf (rect_mono inf_le_left le_rfl)
  (rect_le_plus_of_left inf_le_right)) (le_inf (rect_mono le_rfl inf_le_left)
  (rect_le_plus_of_right inf_le_right))) ?_
 have h₁:=dirDist_rect_plus x a y b
 simp only [dirDist,size_rect] at h₁
 have h₂:=size_mod ((rect (x⊓a) y)) ((rect x (y⊓b)))
 rw [← rect_inf,inf_of_le_left inf_le_left,inf_of_le_right inf_le_left,
  size_rect,size_rect,size_rect] at h₂
 apply le_of_eq
 linear_combination -h₁-h₂
variable {U' V':Glass O}
lemma pre_pair_bot (f:Drop U U') (g:Drop V V'):
  pre ((pairDrop f g)) ⊥=(plus (pre f ⊥) (pre g ⊥)):=by simpa using pre_pair_plus f g ⊥ ⊥
lemma pre_pair_rect (f:Drop U U') (g:Drop V V') (x:Cut U') (y:Cut V'):
  pre ((pairDrop f g)) ((rect x y))=(rect (pre f x) (pre g y))⊔pre ((pairDrop f g)) ⊥:=by
 rw [pre_pair_bot,exchange_nested (pre_mono f bot_le) (pre_mono g bot_le)]
 exact (pre_inf ..).trans (congrArg₂ _ (pre_pair_plus f g x ⊥) (pre_pair_plus f g ⊥ y))
end Exchange
section Finset
variable {ι:Type*}
lemma fin_sup_rect_left (s:Finset ι) (x:ι → Cut U) (y:Cut V):
  (rect (s.sup x) y)=s.sup (fun i => (rect (x i) y)):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert _ _ _ ih => rw [Finset.sup_insert,Finset.sup_insert,sup_rect,ih]
lemma fin_sup_rect_right (s:Finset ι) (x:ι → Cut U) (y:Cut V):
  (rect y (s.sup x))=s.sup (fun i => (rect y (x i))):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert _ _ _ ih => rw [Finset.sup_insert,Finset.sup_insert,rect_sup,ih]
end Finset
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
open MeasureTheory
variable {A:Arith} {U V:Glass A} {x y z:Cut U}
def layer (x y:Cut U):A.C:=cutGrade (pr y) (pr x)
structure Band (x y:Cut U):Prop where
 lo:Ratl x
 hi:Ratl y
 le:x≤y
def put (x y:Cut U) (d:ℝ):ℝ:=
 betweenH (pr y) (pr x) d-cutChi (pr y) d
lemma put_top (x:Cut U) (d:ℝ):
  put x ⊤ d=Hcut (pr x) d:=by
 change _-cutChi ⊥ d=_
 rw [cutChi_bot,sub_zero]
 rfl
lemma Band.bundle (h:Band x y):Bundle (layer x y):=
 h.hi.primal.bundle_cutGrade _
lemma Band.mass_eq (h:Band x y):P2.H.mass (layer x y)=dirDist y x:=by
 rw [layer,mass_cutGrade h.hi.primal h.lo.primal h.le,dirDist_pr]
 exact (dirDist_of_ge (show pr y≤pr x from h.le)).symm
lemma Band.degree (h:Band x y):deg (layer x y)=cost y-cost x:=by
 rw [layer,deg_cutGrade h.hi.primal h.lo.primal h.le,cost,cost,neg_sub_neg]
lemma Band.calls (h:Band x y):H0 (layer x y)=put x y:=
 funext <| H0_cutGrade h.hi.primal h.lo.primal h.le
lemma Band.put_integral (h:Band x y) (b:ℝ):
  put x y b = ∫ s,max (s+b) 0 ∂sigma (layer x y):=by
 have:=h.bundle
 rw [← h.calls,H0_eq_integral]
lemma Ratl.band_top (hx:Ratl x):Band x ⊤:=⟨hx,rat_top,le_top⟩
lemma Ratl.band_bot (hx:Ratl x):Band ⊥ x:=⟨rat_bot,hx,bot_le⟩
lemma Band.deriv (h:Band x y) (d:ℝ):
  HasDerivWithinAt (put x y) ((sigma (layer x y)).real (Set.Ici (-d))) (Set.Ioi d) d:=by
 rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
 change Tendsto (fun a => slope (put x y) d a) _ _
 simp_rw [slope_def_field,h.put_integral,
  ← integral_sub (integrable_sigma_call ..) (integrable_sigma_call ..), ← integral_div]
 rw [show (sigma (layer x y)).real (Set.Ici (-d)) =
  ∫ s,(Set.Ici (-d)).indicator (fun _ => (1:ℝ)) s ∂sigma (layer x y) by
   rw [integral_indicator_const _ measurableSet_Ici,smul_eq_mul,mul_one]]
 refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
  (integrable_const _) (Eventually.of_forall fun s => ?_)
 · exact Eventually.of_forall fun a => Continuous.aestronglyMeasurable (by fun_prop)
 · filter_upwards [self_mem_nhdsWithin] with a (ha:d<a)
   filter_upwards with s
   rw [Real.norm_eq_abs,abs_div,abs_of_pos (sub_pos.mpr ha),div_le_one (sub_pos.mpr ha)]
   grind
 · rcases lt_or_ge s (-d) with hs | hs
   · rw [Set.indicator_of_notMem (Set.notMem_Ici.mpr hs)]
     refine tendsto_const_nhds.congr' ?_
     filter_upwards [mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show d < -s by linarith))] with a ha
     rw [max_eq_right (by linarith),max_eq_right (by linarith),sub_self,zero_div]
   · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs)]
     refine tendsto_const_nhds.congr' ?_
     filter_upwards [self_mem_nhdsWithin] with a (ha:d<a)
     rw [max_eq_left (by linarith),max_eq_left (by linarith),add_sub_add_left_eq_sub,
      div_self (sub_ne_zero.mpr ha.ne')]
variable {B:Arith} {W:Glass B} {x' y':Cut W}
lemma Band.sigma_eq (h:Band x y) (g:Band x' y')
  (eq:put x y=put x' y'):
  sigma (layer x y)=sigma (layer x' y'):=by
 have:=h.bundle
 exact sigma_eq_of_call _ (integrable_sigma _) fun b => by rw [h.calls,eq,g.put_integral]
lemma Band.sigma_scale (h:Band x y) (g:Band x' y') {t:ℝ} (ht:0<t)
  (eq : ∀ d,put x' y' (t*d)=t*put x y d):
  sigma (layer x' y')=(sigma (layer x y)).map (t * ·):=by
 have:=g.bundle
 refine sigma_eq_of_call _ ?_ (fun b => ?_)
 · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
   exact (integrable_sigma _).const_mul t
 · obtain ⟨d,rfl⟩ : ∃ d,t*d=b:=⟨_,mul_div_cancel₀ _ ht.ne'⟩
   rw [integral_map (by fun_prop) (by fun_prop),g.calls,eq,h.put_integral,← integral_const_mul]
   exact integral_congr_ae (Eventually.of_forall fun s => by
    beta_reduce
    rw [mul_max_of_nonneg _ _ ht.le,mul_add,mul_zero])
lemma Band.has (h:Band x y):HasRational (pr y) (pr x):=h.hi.primal.has_left h.le
lemma Band.tail (h:Band x y) (s:ℝ):
  (sigma (layer x y)).real (Set.Ici s)=size (betweenGE (pr y) (pr x) s)-size (pr y):=by
 have w:=h.has.winsGE s
 rw [layer,sigma_Ici,geCut_cutGrade h.hi.primal h.lo.primal h.le,
  size_cutGradeIn h.hi.primal h.lo.primal w.lower w.upper]
lemma Band.open_tail (h:Band x y) (s:ℝ):
  (sigma (layer x y)).real (Set.Ioi s)=size (betweenGT (pr y) (pr x) s)-size (pr y):=by
 have w:=h.has.winsGT s
 rw [layer,sigma_Ioi,gtCut_cutGrade h.hi.primal h.lo.primal h.le,
  size_cutGradeIn h.hi.primal h.lo.primal w.lower w.upper]
lemma Band.tail_le (h:Band x z) (g:Band y z) (hxy:x≤y) (s:ℝ):
  (sigma (layer y z)).real (Set.Ici s)≤(sigma (layer x z)).real (Set.Ici s):=by
 rw [h.tail,g.tail]
 exact sub_le_sub_right (size_mono (g.has.GE_mono h.has le_rfl hxy s)) _
lemma put_le_iff (hy:Ratl y) (h:x≤y) {s r:ℝ}:put x y s≤r ↔
  ∀ v:Cut U,Ratl v → x≤v → v≤y →
   cost y-cost v+s*dirDist y v≤r:=by
 have iff {v:Cut U} (i:v≤y):
   cost y-cost v+s*dirDist y v≤r ↔
   cutChi (pr v) s≤r+cutChi (pr y) s:=by
  rw [dirDist_pr,dirDist_of_ge (show pr y≤pr v from i)]
  unfold cost cutChi
  constructor <;> intro hv <;> linarith only [hv]
 rw [put,sub_le_iff_le_add]
 constructor
 · exact fun le _ hv j i => (iff i).mpr ((hv.primal.le_betweenH i j s).trans le)
 · intro le
   exact (hy.primal.has_left (show pr y≤pr x from h)).betweenH_le fun v hv i j =>
    (iff (show du _ v≤y from i)).mp (le _ hv j i)
lemma put_pre (f:Drop V U) (hy:Ratl y) (h:x≤y):
  put (pre f x) (pre f y)=put x y:=by
 ext s
 apply eq_of_forall_ge_iff
 intro r
 rw [put_le_iff (hy.pre f) (pre_mono f h),put_le_iff hy h]
 constructor
 · intro b v hv j i
   simpa only [cost_pre f hy,cost_pre f hv,dirDist_pre] using
    b _ (hv.pre f) (pre_mono f j) (pre_mono f i)
 · intro b v hv j i
   obtain ⟨w,rfl⟩:=pre_full f ((pre_mono f bot_le).trans j)
   rw [rat_pre] at hv
   rw [pre_le_pre] at j i
   rw [cost_pre f hy,cost_pre f hv,dirDist_pre]
   exact b w hv j i
lemma put_top_support (x:Cut U) (d b:ℝ):
  put x ⊤ d+(b-d)*size (betweenGE ⊥ (pr x) (-d))≤put x ⊤ b:=by
 rw [put_top,put_top]
 rw [← le_sub_iff_add_le']
 exact ((hasRational_bot (pr x)).winsGE_neg d).subgradient b
lemma put_top_incr (x:Cut U) {d b:ℝ} (h:d≤b):
  put x ⊤ b≤put x ⊤ d+(b-d)*cod x:=by
 rw [put_top,put_top,cod_pr]
 rw [← sub_le_iff_le_add']
 exact (hasRational_bot (pr x)).incr_upper h
lemma cost_put (x:Cut U) (a c:ℝ):(Ratl x∧cost x≤c) ↔
  ∀ b>a,b*cod x-put x ⊤ b≤c:=by
 simp only [cost,cod_pr,put_top,neg_le,sub_le_comm (c:=c)]
 constructor
 · rintro ⟨hx,h⟩ b _
   apply le_trans _ (hx.primal.le_Hcut le_rfl b)
   rw [cutChi]
   linarith only [h]
 · intro h
   apply rational_of_Hcut
   apply Eventually.frequently
   filter_upwards [eventually_gt_atTop a] with b hb
   linarith only [h b hb]
lemma Ratl.lim_put (hx:Ratl x):
  Tendsto (fun a => a*cod x-put x ⊤ a) atTop (𝓝 (cost x)):=by
 let h:=hx.band_top
 have e (a:ℝ):a*cod x-put x ⊤ a = ∫ s,min a (-s) ∂sigma (layer x ⊤):=by
  rw [h.put_integral,mul_comm, ← top_dirDist, ← h.mass_eq,
   ← sigma_univ, ← smul_eq_mul, ← integral_const,
   ← integral_sub (integrable_const _) (integrable_sigma_call ..)]
  exact integral_congr_ae (Eventually.of_forall fun s => by dsimp only; grind)
 have:=h.bundle
 have e':cost x = ∫ s, -s ∂sigma (layer x ⊤):=by
  rw [integral_neg,← deg_eq_integral,h.degree,cost_top]
  ring
 simp_rw [e,e']
 refine tendsto_of_subseq_tendsto fun a ha => ?_
 obtain ⟨k,hk,hm⟩:=strictMono_subseq_of_tendsto_atTop ha
 refine ⟨k,integral_tendsto_of_tendsto_of_monotone
  (fun n => (integrable_const _).inf (integrable_sigma _).neg)
  (integrable_sigma _).neg
  (Eventually.of_forall fun s _ _ i => min_le_min (hm.monotone i) le_rfl)
  (Eventually.of_forall fun s => ?_)⟩
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [(ha.comp hk.tendsto_atTop).eventually (eventually_ge_atTop (-s))] with n hn
 exact (min_eq_right hn).symm
end BSD.P2.Edges.Opp
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp
open H hiding Cut
open SharedCat
open MeasureTheory
variable {A:Arith} {U V:Glass A} {x y z:Cut U} {d:ℝ}
structure Ceiling (d:ℝ) (z:Cut U):Prop where
 rat:Ratl z
 slopes:SlopesGE (layer z ⊤) (-d)
structure UpperPart (d:ℝ) (x y:Cut U):Prop extends Band x y where
 slopes:SlopesLT (layer x y) (-d)
def high (x:Cut U) (d:ℝ):Cut U:=
 du _ (betweenGE ⊥ (pr x) (-d))
def lit (b:Cut V) (d:ℝ):Cut V:=
 du _ (betweenGT (pr b) ⊤ (-d))
lemma UpperPart.propagate (g:UpperPart d x y) (h:Ceiling d z) (i:x≤z):
  y≤z:=by
 have l:=(rat_top.primal.sat_le_sat_iff g.hi.primal).mpr (show _ from bot_le)
 have u:=(h.rat.primal.sat_le_sat_iff g.lo.primal).mpr i
 apply (h.rat.primal.sat_le_sat_iff g.hi.primal).mp
 exact (Subobject.gradeOfLE_eq_zero_iff l u).mp (h.slopes.hom_eq_zero g.slopes _)
private lemma highWins (x:Cut U) (d:ℝ):Wins ⊥ (pr x) d (pr (high x d)):=
 (hasRational_bot _).winsGE_neg _
lemma ceiling_high (x:Cut U) (d:ℝ):Ceiling d (high x d):=by
 refine ⟨(highWins x d).rational, ?_⟩
 rw [SlopesGE,neg_neg]
 exact (highWins x d).H1_zero rat_top.primal le_rfl bot_le
lemma le_high (x:Cut U) (d:ℝ):x≤high x d:=(highWins x d).upper
lemma upper_high (hx:Ratl x) (d:ℝ):UpperPart d x (high x d):=by
 let y:=high x d
 have g:Band x y:=⟨hx,(highWins x d).rational,le_high ..⟩
 refine ⟨g, ?_⟩
 have e:betweenGE (pr y) (pr x) (-d)=pr y:=by
  let w:=g.has.winsGE_neg d
  refine le_antisymm ?_ w.lower
  have w':Wins (pr y) (pr x) d (pr y):=
   (highWins x d).restrict bot_le le_rfl le_rfl g.le
  have W:Wins ⊥ (pr x) d (betweenGE (pr y) (pr x) (-d)):=
   ⟨w.rational,bot_le,w.upper,
    w.value.trans (w'.value.symm.trans (highWins x d).value)⟩
  exact W.le_GE_neg
 have:=g.bundle
 rw [slopesLT_iff_ae,ae_iff]
 simp only [not_lt]
 change sigma (layer x y) (Set.Ici (-d))=0
 rw [← measureReal_eq_zero_iff,g.tail,e,sub_self]
lemma high_tail (hx:Ratl x) (d:ℝ):
  (sigma (layer x ⊤)).real (Set.Ici (-d))=cod (high x d):=by
 rw [hx.band_top.tail,cod_pr]
 change _-size (⊥:H.Cut U.obj)=_
 rw [size_bot,sub_zero]
 rfl
private lemma litWins (x:Cut U) (d:ℝ):Wins (pr x) ⊤ d (pr (lit x d)):=
 (hasRational_top _).winsGT_neg _
lemma lit_le (x:Cut U) (d:ℝ):lit x d≤x:=(litWins x d).lower
lemma rat_lit (x:Cut U) (d:ℝ):Ratl (lit x d):=(litWins x d).rational
lemma lit_tail (hx:Ratl x) (d:ℝ):
  (sigma (layer ⊥ x)).real (Set.Ioi (-d))=size x-size (lit x d):=by
 rw [hx.band_bot.open_tail,size_pr x,size_pr (lit ..),sub_sub_sub_cancel_left]
 rfl
lemma slopes_lit (x:Cut U) (d:ℝ):SlopesLE (layer ⊥ (lit x d)) (-d):=by
 rw [SlopesLE,neg_neg]
 exact (litWins x d).H0_zero rat_bot.primal le_top le_rfl
lemma ceiling_sat (hx:Ratl x):Ceiling d x ↔ SlopesGE (sat (pr x):A.C) (-d):=by
 have e:sigma (layer x ⊤)=sigma (sat (pr x):A.C):=by
  apply sigma_eq_of_H0_eq
  intro b
  rw [hx.band_top.calls,put_top,hx.primal.H0_sat]
 have:SlopesGE (layer x ⊤) (-d) ↔ SlopesGE (sat (pr x):A.C) (-d):=by
  rw [slopesGE_iff_ae,e,← slopesGE_iff_ae]
 exact ⟨fun h => this.mp h.slopes,fun h => ⟨hx,this.mpr h⟩⟩
lemma Free.ceiling (hx:Free x):Ceiling 0 x:=by
 have:=(free_pr.mp hx).neutral
 rw [ceiling_sat hx.rat,neg_zero]
 exact (semistable_zero _).ge
variable {B:Arith} {W:Glass B} {x' y':Cut W}
lemma Ceiling.transfer (h:Ceiling d x) (g:Ratl x') (e:put x' ⊤=put x ⊤):
  Ceiling d x':=by
 refine ⟨g, ?_⟩
 rw [slopesGE_iff_ae,g.band_top.sigma_eq h.rat.band_top e,← slopesGE_iff_ae]
 exact h.slopes
lemma UpperPart.transfer (h:UpperPart d x y) (g:Band x' y') (e:put x' y'=put x y):
  UpperPart d x' y':=by
 refine ⟨g, ?_⟩
 have:=h.toBand.bundle
 have:=g.bundle
 rw [slopesLT_iff_ae,g.sigma_eq h.toBand e,← slopesLT_iff_ae]
 exact h.slopes
lemma Ceiling.pre (f:Drop V U) (h:Ceiling d x):Ceiling d (pre f x):=
 h.transfer (h.rat.pre f) (by simpa using put_pre f (x:=x) rat_top le_top)
lemma cost_rect {y:Cut V} (hx:Ratl x) (hy:Ratl y):
  cost ((rect x y))=cost x*size y+size x*cost y:=by
 let e:layer ((rect x ⊥)) ((rect x y)) ≅ layer ⊥ x ⊗ layer ⊥ y:=
  cutGradeRightSupIso hx.primal hy.primal rat_bot.primal le_top
 have g:=deg_iso e
 have:=hx.band_bot.bundle
 have:=hy.band_bot.bundle
 rw [rect_bot,(hx.rect hy).band_bot.degree,deg_tensor,hx.band_bot.degree,
  hx.band_bot.mass_eq,hy.band_bot.degree,hy.band_bot.mass_eq] at g
 simpa [mul_comm,add_comm] using g
section
variable [TensorSlope A] {b:Cut V}
lemma Ceiling.plus (h:Ceiling d x) (hb:Free b):Ceiling d ((Opp.plus x b)):=by
 refine ⟨h.rat.plus hb.rat, ?_⟩
 have:=h.rat.band_top.bundle
 have:=hb.rat.band_top.bundle
 have g:=h.slopes.tensor hb.ceiling.slopes
 rw [neg_zero,add_zero] at g
 rw [← top_plus (U:=U) b]
 let e:layer ((Opp.plus x b)) ((Opp.plus ⊤ b)) ≅ layer x ⊤ ⊗ layer b ⊤:=
  cutGradeLeftIso rat_top.primal h.rat.primal bot_le hb.rat.primal
 exact g.of_epi e.inv
lemma Ceiling.plus' (h:Ceiling d x) (hb:Free b):Ceiling d ((Opp.plus b x)):=
 swap_plus x b ▸ ((h.plus hb).pre (swapDrop U V))
lemma Free.extend_rect {D:Cut ((Opp.pair V U))} (hD:Free D)
  (hx:Ratl x) (hi:(Opp.rect b x)≤D) (d:ℝ):
  (Opp.rect ((lit b (-d))) (high x d))≤D:=by
 let a:=lit b (-d)
 let ha:Ratl a:=rat_lit ..
 let y:=high x d
 have g:UpperPart d x y:=upper_high hx d
 have:=g.toBand.bundle
 have:=ha.band_bot.bundle
 have strong:UpperPart 0 ((Opp.rect a x)) ((Opp.rect a y)):=by
  refine ⟨⟨ha.rect hx,ha.rect g.hi,rect_mono le_rfl g.le⟩, ?_⟩
  have hl:SlopesLE (layer ⊥ a) (- -d):=slopes_lit ..
  have ht:=hl.tensor_lt g.slopes
  rw [neg_neg,add_neg_cancel] at ht
  rw [neg_zero]
  let e:layer ((Opp.rect a x)) ((Opp.rect a y)) ≅ layer ⊥ a ⊗ layer x y:=
   cutGradeRightSupIso ha.primal g.hi.primal g.lo.primal g.le
  exact ht.of_mono e.hom
 exact strong.propagate hD.ceiling ((rect_mono (lit_le ..) le_rfl).trans hi)
end
private lemma markov (X:A.C) [Bundle X] (s r:ℝ) {J:Set ℝ} (h:MeasurableSet J)
  (e : ∀ t∈J,r ≤ |t-s|):
  (sigma X).real J*r≤deviation X s:=by
 rw [deviation_eq_integral, ← smul_eq_mul, ← integral_indicator_const r h]
 exact integral_mono ((integrable_const _).indicator h) (integrable_sigma_abs ..)
  (Set.indicator_le' e (fun _ _ => abs_nonneg _))
lemma lit_markov (hx:Ratl x) (s d:ℝ):
  (size x-size (lit x (-d)))*(d-s)≤deviation (layer ⊥ x) s:=by
 have:=hx.band_bot.bundle
 rw [← lit_tail hx,neg_neg]
 exact markov _ _ _ measurableSet_Ioi fun _ ht =>
  (sub_le_sub_right (le_of_lt ht) _).trans (le_abs_self _)
lemma high_markov (hx:Ratl x) (s d:ℝ) (zero:put x ⊤ s=0):
  (size (high x d)-size x)*(d-s)≤cost x-s*cod x:=by
 let g:=hx.band_top
 have:=g.bundle
 have hi:Integrable (fun t => -t) (sigma (layer x ⊤)):=(integrable_sigma _).neg
 have ae : ∀ᵐ t ∂sigma (layer x ⊤),t ≤ -s:=by
  rwa [← slopesLE_iff_ae,SlopesLE,neg_neg,g.calls]
 have:(sigma (layer x ⊤)).real (Set.Iio (-d))*(d-s) ≤
   ∫ t, -t-s ∂sigma (layer x ⊤):=by
  rw [← smul_eq_mul, ← integral_indicator_const (d-s) measurableSet_Iio]
  refine integral_mono_ae ((integrable_const _).indicator measurableSet_Iio)
   (hi.sub (integrable_const _)) ?_
  filter_upwards [ae] with t ht
  by_cases i:t∈Set.Iio (-d)
  · rw [Set.indicator_of_mem i]
    exact sub_le_sub_right (le_neg.mpr i.le) _
  · rw [Set.indicator_of_notMem i]
    linarith only [ht]
 rw [sigma_Iio, ← sigma_Ici,high_tail hx,integral_sub hi
   (integrable_const _),integral_neg, ← deg_eq_integral,integral_const,sigma_univ,
   g.mass_eq,top_dirDist,g.degree,cost_top,zero_sub,neg_neg,smul_eq_mul,mul_comm _ s] at this
 simpa only [cod,sub_sub_sub_cancel_left] using this
end BSD.P2.Edges.Opp
end CurveBSD
end
end
section
section
noncomputable section
namespace CurveBSD.BSD.P2.Edges.Opp
open SharedCat
structure Stage (O:H.Arith) where
 F:Level
 T:ℝ → Glass O
 slot (w:ℝ):Profile → Cut (T w)
 tri (a b:ℝ):Profile → Cut ((pair (T a) (T b)))
 rad {a b} (h:b≤a):Drop (T a) (T b)
 Shift {U:Glass O} (z:TimeAxis) (x y:Cut U):Prop
namespace Stage
variable {O:H.Arith}
class Laws (S:Stage O):Prop where
 dim_T (a:ℝ):dim (S.T a)=a⁺
 cod_slot (a:ℝ) {p:Profile} (hp:0≤p):
  cod (S.slot a p)=(a-p.mu)⁺
 slot_sup (a:ℝ) {p q:Profile} (hp:0≤p) (hq:0≤q):
  S.slot a (p⊔q)=S.slot a p⊔S.slot a q
 free_tri (a b:ℝ) {p:Profile} (hp:0≤p):
  Free (S.tri a b p)
 tri_sup (a b:ℝ) {p q:Profile} (hp:0≤p) (hq:0≤q):
  S.tri a b (p⊔q)=S.tri a b p⊔S.tri a b q
 cod_tri (a b:ℝ) {p:Profile} (hp:0≤p):
  cod (S.tri a b p)=put (S.slot b p) ⊤ a
 swap_tri_lsc (a b:ℝ) {p:Profile} (hp:p.Lsc):
  swap (S.tri a b p)=S.tri b a p.transpose
 delete_lsc (a b:ℝ) {p f g:Profile} (hp:p.Lsc) (hf:f.Basic) (hg:g.Basic):
  cod (S.tri a b p⊔(plus (S.slot a f) (S.slot b g)))
   = cod (S.tri (a-f.mu) (b-g.mu) p)
 rect_le_tri (a b:ℝ) {p f g:Profile} (hp:p.Lsc) (hf:f.Basic) (hg:g.Basic)
   (h:p.TestPair f g):
  (rect (S.slot a f) (S.slot b g))≤S.tri a b p
 tri_gen {a b:ℝ} {p:Profile} (hp:p.Lsc) (hpF:p.AtLevel S.F)
   {z:Cut ((pair (S.T a) (S.T b)))}
   (h : ∀ f g:Profile,f.AtLevel S.F → g.AtLevel S.F →
    f.IsPacket → g.IsPacket → p.StrictPair f g → (rect (S.slot a f) (S.slot b g))≤z):
  S.tri a b p≤z
 rad_refl (a:ℝ):S.rad (le_refl a)=reflDrop _
 rad_chain {a b c:ℝ} (h:b≤a) (g:c≤b):
  (chain (S.rad h) (S.rad g))=S.rad (g.trans h)
 pre_slot {a b:ℝ} (h:b≤a) {p:Profile} (hp:0≤p):
  pre (S.rad h) (S.slot b p)=S.slot a p⊔pre (S.rad h) ⊥
 shift_slot (z:TimeAxis) (a:ℝ) {p:Profile} (hp:p.Phase S.F):
  S.Shift z (S.slot a p) (S.slot a (p.right z))
 shift_free (z:TimeAxis) {U:Glass O} {x:Cut U} (hx:Free x):S.Shift z x x
 shift_sup {z:TimeAxis} {U:Glass O} {x x' y y':Cut U}
   (hx:S.Shift z x x') (hy:S.Shift z y y'):
  S.Shift z (x⊔y) (x'⊔y')
 shift_inf {z:TimeAxis} {U:Glass O} {x x' y y':Cut U}
   (hx:S.Shift z x x') (hy:S.Shift z y y'):
  S.Shift z (x⊓y) (x'⊓y')
 shift_plus {z:TimeAxis} {U V:Glass O} {x x':Cut U} {y y':Cut V}
   (hx:S.Shift z x x') (hy:S.Shift z y y'):
  S.Shift z ((plus x y)) ((plus x' y'))
 shift_size {z:TimeAxis} {U:Glass O} {x x':Cut U} (hx:S.Shift z x x'):
  size x'=size x
 shift_cost {z:TimeAxis} {U:Glass O} {x x':Cut U} (hx:S.Shift z x x') (hr:Ratl x):
  Ratl x'∧cost x'=z.R*cost x
 shift_put {z:TimeAxis} {U:Glass O} {x x' y y':Cut U}
   (hx:S.Shift z x x') (hy:S.Shift z y y') (r:Ratl y) (i:x≤y) (d:ℝ):
  put x' y' (z.R*d)=z.R*put x y d
 shift_high {z:TimeAxis} {U:Glass O} {x x':Cut U} (hx:S.Shift z x x') (d:ℝ):
  S.Shift z (high x d) (high x' (z.R*d))
export Laws (dim_T cod_slot slot_sup free_tri tri_sup cod_tri
 swap_tri_lsc delete_lsc rect_le_tri tri_gen rad_refl rad_chain pre_slot
 shift_slot shift_free)
variable (S:Stage O) [S.Laws]
@[simp] theorem rewrite1578L97p1:BsdAux.TypeOf (@Laws.dim_T) := @Laws.dim_T
@[simp] theorem rewrite1578L97p2:BsdAux.TypeOf (@Laws.rad_refl) := @Laws.rad_refl
@[simp] theorem rewrite1578L97p3:BsdAux.TypeOf (@Laws.rad_chain) := @Laws.rad_chain
variable {U V:Glass O}
lemma shift_bot (z:TimeAxis):S.Shift z (⊥:Cut U) ⊥:=S.shift_free _ free_bot
lemma shift_top (z:TimeAxis):S.Shift z (⊤:Cut U) ⊤:=S.shift_free _ free_top
namespace Shift
variable {S} {z:TimeAxis} {x x' y y':Cut U}
variable (hx:S.Shift z x x') (hy:S.Shift z y y')
include hx
lemma size:size x'=size x:=Laws.shift_size hx
include hy in
lemma sup:S.Shift z (x⊔y) (x'⊔y'):=Laws.shift_sup hx hy
include hy in
lemma inf:S.Shift z (x⊓y) (x'⊓y'):=Laws.shift_inf hx hy
include hy in
lemma dirDist_eq:dirDist x' y'=dirDist x y:=by rw [dirDist,hx.size,(hx.inf hy).size]; rfl
include hy in
lemma le_iff:x'≤y' ↔ x≤y:=by rw [← dirDist_eq_zero,hx.dirDist_eq hy,dirDist_eq_zero]
lemma plus {y y':Cut V} (hy:S.Shift z y y'):
  S.Shift z ((plus x y)) ((plus x' y')):=Laws.shift_plus hx hy
lemma rect {y y':Cut V} (hy:S.Shift z y y'):
  S.Shift z ((rect x y)) ((rect x' y')):=
 (hx.plus (S.shift_bot z)).inf ((S.shift_bot z).plus hy)
lemma rat (hr:Ratl x):Ratl x':=(Laws.shift_cost hx hr).1
lemma cost_eq (hr:Ratl x):cost x'=z.R*cost x:=(Laws.shift_cost hx hr).2
lemma put_eq (d:ℝ):put x' ⊤ (z.R*d)=z.R*put x ⊤ d:=
 Laws.shift_put hx (S.shift_top z) rat_top le_top d
include hy in
lemma sigma_scale (h:Band x y):H.sigma (layer x' y') =
  (H.sigma (layer x y)).map (z.R * ·):=
 h.sigma_scale ⟨hx.rat h.lo,hy.rat h.hi,(hx.le_iff hy).mpr h.le⟩ z.R_pos
  (Laws.shift_put hx hy h.hi h.le)
lemma high (d:ℝ):S.Shift z (high x d) (high x' (z.R*d)):=
 Laws.shift_high hx d
end Shift
end Stage
end CurveBSD.BSD.P2.Edges.Opp
end
end
end
section
open Filter
namespace CurveBSD
open Filter Topology MeasureTheory
namespace BSD.P2.Edges.Opp
open SharedCat
variable {p q:Profile}
private lemma sup_add_inf_eq_add (p q:Profile):
  p⊔q+p⊓q=p+q:=by
 apply Profile.ext; intro z
 simp only [Profile.sup_apply,Profile.inf_apply,Profile.add_apply]
 grind
lemma mu_mod (p q:Profile):
  (p⊔q).mu+(p⊓q).mu=p.mu+q.mu:=by
 rw [← Profile.mu_add,sup_add_inf_eq_add,Profile.mu_add]
lemma nu_mod (p q:Profile):
  (p⊔q).nu+(p⊓q).nu=p.nu+q.nu:=by
 rw [← Profile.nu_add,sup_add_inf_eq_add,Profile.nu_add]
namespace Stage
variable {O:H.Arith} (S:Stage O) [S.Laws]
@[simp] theorem slot_zero (a:ℝ):S.slot a 0=⊥:=by
 apply cod_eq_dim.mp
 rw [S.cod_slot _ le_rfl]
 simp
lemma size_slot (a:ℝ) (hp:0≤p):size (S.slot a p)=min a⁺ p.mu:=by
 have h:=size_add_cod (S.slot a p)
 rw [S.cod_slot _ hp,S.dim_T] at h
 have:=Profile.mu_nonneg hp
 simp only [posPart_def] at *
 grind
lemma size_slot_of_le {a:ℝ} (hp:0≤p) (ha:p.mu≤a):
  size (S.slot a p)=p.mu:=by
 rw [S.size_slot _ hp,min_eq_right (ha.trans (le_posPart _))]
lemma slot_top {a:ℝ} (hp:0≤p):S.slot a p=⊤ ↔ a≤p.mu:=by
 rw [← cod_eq_zero,S.cod_slot _ hp,posPart_eq_zero,sub_nonpos]
lemma slot_mono (a:ℝ) (hp:0≤p) (h:p≤q):
  S.slot a p≤S.slot a q:=by
 rw [← sup_eq_right, ← S.slot_sup _ hp (hp.trans h),sup_eq_right.mpr h]
lemma dist_slot (a:ℝ) (hp:0≤p) (hq:0≤q):
  dist (S.slot a p) (S.slot a q) ≤ |p-q|.mu:=by
 have h : |p-q| = p⊔q-p⊓q:=by
  apply Profile.ext; intro z
  simp
  grind
 rw [h,Profile.mu_sub,dist_eq_dirDist_add,dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub,sup_comm (S.slot a q),
  ← S.slot_sup _ hp hq,S.size_slot _ (hp.trans le_sup_left),S.size_slot _ hp,S.size_slot _ hq]
 have h1:=Profile.mu_mono (le_sup_left (a:=p) (b:=q))
 have h2:=Profile.mu_mono (le_sup_right (a:=p) (b:=q))
 have:=mu_mod p q
 grind
lemma slot_congr (a:ℝ) (hp:0≤p) (hq:0≤q) (h:p =ᵐ[volume] q):
  S.slot a p=S.slot a q:=by
 rw [← dist_le_zero]
 apply (S.dist_slot _ hp hq).trans
 apply le_of_eq
 rw [← Profile.mu_zero]
 apply mu_congr
 filter_upwards [h] with z hz
 simp [hz]
lemma tendsto_slot {ι:Type*} {l:Filter ι} {f:ι → Profile}
  (a:ℝ) (hp:0≤p) (hf : ∀ᶠ i in l,0≤f i)
  (h:Tendsto (fun i => |f i-p|.mu) l (𝓝 0)):
  Tendsto (fun i => S.slot a (f i)) l (𝓝 (S.slot a p)):=by
 rw [tendsto_iff_dist_tendsto_zero]
 exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
  (hf.mono fun _ hi => S.dist_slot a hi hp) h
lemma slot_inf {a:ℝ} (hp:0≤p) (hq:0≤q) (ha:(p⊔q).mu≤a):
  S.slot a (p⊓q)=S.slot a p⊓S.slot a q:=by
 have hm:=le_inf hp hq
 refine eq_of_le_of_size_le (le_inf (S.slot_mono _ hm inf_le_left) (S.slot_mono _ hm inf_le_right)) ?_
 have h:=size_mod (S.slot a p) (S.slot a q)
 rw [← S.slot_sup _ hp hq,S.size_slot_of_le (hp.trans le_sup_left) ha,S.size_slot _ hp,
  S.size_slot _ hq] at h
 rw [S.size_slot_of_le hm ((Profile.mu_mono (inf_le_left.trans le_sup_left)).trans ha)]
 have:=mu_mod p q
 grind
lemma tri_mono (a b:ℝ) (hp:0≤p) (h:p≤q):
  S.tri a b p≤S.tri a b q:=by
 rw [← sup_eq_right, ← S.tri_sup _ _ hp (hp.trans h),sup_eq_right.mpr h]
lemma tri_congr_slot (a b:ℝ) (hp:0≤p) (hq:0≤q)
  (h:S.slot b p=S.slot b q):S.tri a b p=S.tri a b q:=by
 have hs:S.slot b (p⊔q)=S.slot b q:=by rw [S.slot_sup _ hp hq,h,sup_idem]
 apply Eq.trans (cod_eq_of_le (S.tri_mono _ _ hp (le_sup_left (b:=q))) ?_)
  (cod_eq_of_le (S.tri_mono _ _ hq le_sup_right) ?_).symm
 · rw [S.cod_tri _ _ hp,S.cod_tri _ _ (hp.trans le_sup_left),hs,h]
 · rw [S.cod_tri _ _ hq,S.cod_tri _ _ (hp.trans le_sup_left),hs]
lemma tri_congr (a b:ℝ) (hp:0≤p) (hq:0≤q) (h:p =ᵐ[volume] q):
  S.tri a b p=S.tri a b q:=
 S.tri_congr_slot a b hp hq (S.slot_congr _ hp hq h)
lemma swap_tri (a b:ℝ) (hp:p.Phase S.F):
  swap (S.tri a b p)=S.tri b a p.transpose:=by
 obtain ⟨q,hq, -, -, h⟩:=hp.exists_lower
 rw [← S.tri_congr _ _ hq.nonneg hp.nonneg h,S.swap_tri_lsc a b hq]
 exact S.tri_congr _ _ ((Profile.transpose_nonneg _).mpr hq.nonneg)
  hp.transpose.nonneg (transpose_congr h)
lemma delete (a b:ℝ) (hp:p.Phase S.F) {f g:Profile} (hf:f.Basic) (hg:g.Basic):
  cod (S.tri a b p⊔(plus (S.slot a f) (S.slot b g)))
   = cod (S.tri (a-f.mu) (b-g.mu) p):=by
 obtain ⟨q,hq, -, -, h⟩:=hp.exists_lower
 rw [← S.tri_congr _ _ hq.nonneg hp.nonneg h,S.delete_lsc _ _ hq hf hg,
  S.tri_congr _ _ hq.nonneg hp.nonneg h]
lemma tri_top_of_mu (a:ℝ) {b:ℝ} (hp:0≤p) (hb:b≤p.mu):
  S.tri a b p=⊤:=by
 rw [← cod_eq_zero,S.cod_tri _ _ hp,(S.slot_top hp).mpr hb]
 apply le_antisymm
 · rw [put_le_iff rat_top le_top]
   rintro z _ hz _
   rw [top_le_iff.mp hz]; simp
 · have:=(put_le_iff (x:=(⊤:Cut (S.T b))) (s:=a) rat_top le_top).mp
    le_rfl _ rat_top le_rfl le_rfl
   simpa using this
lemma cod_tri_transpose (a b:ℝ) (hp:p.Phase S.F):
  cod (S.tri b a p.transpose)=cod (S.tri a b p):=by
 rw [← S.swap_tri a b hp]
 exact cod_pre ..
lemma tri_top_of_nu {a:ℝ} (b:ℝ) (hp:p.Phase S.F) (ha:a≤p.nu):
  S.tri a b p=⊤:=by
 rw [← cod_eq_zero, ← S.cod_tri_transpose _ _ hp,cod_eq_zero]
 exact S.tri_top_of_mu _ hp.transpose.nonneg (by rwa [Profile.mu_transpose])
lemma put_slot_nu (b:ℝ) (hp:p.Phase S.F):put (S.slot b p) ⊤ p.nu=0:=by
 rw [← S.cod_tri _ _ hp.nonneg,S.tri_top_of_nu _ hp le_rfl,cod_top]
@[simp] theorem tri_zero (a b:ℝ):S.tri a b 0=⊥:=by
 rw [← cod_eq_dim]
 refine le_antisymm (cod_le _) ?_
 rw [dim_pair,S.dim_T,S.dim_T]
 rcases lt_or_ge 0 a with ha | ha
 · rw [posPart_of_nonneg ha.le,S.cod_tri _ _ le_rfl,S.slot_zero]
   simpa using (put_le_iff (x:=(⊥:Cut (S.T b))) (s:=a) rat_top le_top).mp
    le_rfl _ rat_bot le_rfl le_top
 · rw [posPart_eq_zero.mpr ha,zero_mul]
   exact cod_nonneg _
section Radix
variable {a b a' b':ℝ} (ha:a'≤a) (hb:b'≤b)
lemma pre_rect (hp:0≤p) (hq:0≤q):
  pre ((pairDrop (S.rad ha) (S.rad hb))) ((rect (S.slot a' p) (S.slot b' q))) =
   (rect (S.slot a p) (S.slot b q))⊔pre ((pairDrop (S.rad ha) (S.rad hb))) ⊥:=by
 rw [pre_pair_bot,rect_sup_plus, ← S.pre_slot ha hp, ← S.pre_slot hb hq,
  ← pre_pair_plus, ← pre_pair_plus, ← pre_inf]
 rfl
private lemma pre_tri_lsc (hp:p.Lsc) (hpF:p.AtLevel S.F):
  pre ((pairDrop (S.rad ha) (S.rad hb))) (S.tri a' b' p) =
   S.tri a b p⊔pre ((pairDrop (S.rad ha) (S.rad hb))) ⊥:=by
 apply le_antisymm
 · obtain ⟨z,hz⟩:=pre_full ((pairDrop (S.rad ha) (S.rad hb)))
    (le_sup_right (a:=S.tri a b p))
   rw [hz,pre_le_pre]
   refine S.tri_gen hp hpF ?_
   intro f g _ _ hf hg h
   rw [← pre_le_pre ((pairDrop (S.rad ha) (S.rad hb))), ← hz,
    S.pre_rect ha hb hf.basic.nonneg hg.basic.nonneg]
   exact sup_le_sup_right (S.rect_le_tri _ _ hp hf.basic hg.basic h.testPair) _
 · refine sup_le (S.tri_gen hp hpF ?_) (pre_mono _ bot_le)
   intro f g _ _ hf hg h
   refine le_trans ?_ (pre_mono _ (S.rect_le_tri _ _ hp hf.basic hg.basic h.testPair))
   rw [S.pre_rect ha hb hf.basic.nonneg hg.basic.nonneg]
   exact le_sup_left
lemma pre_tri (hp:p.Phase S.F):
  pre ((pairDrop (S.rad ha) (S.rad hb))) (S.tri a' b' p) =
   S.tri a b p⊔pre ((pairDrop (S.rad ha) (S.rad hb))) ⊥:=by
 obtain ⟨q,hq,hqF, -, h⟩:=hp.exists_lower
 rw [← S.tri_congr _ _ hq.nonneg hp.nonneg h,S.pre_tri_lsc ha hb hq hqF,
  S.tri_congr _ _ hq.nonneg hp.nonneg h]
lemma delete_rad (hp:p.Phase S.F) {f g:Profile} (hf:f.Basic) (hg:g.Basic):
  cod (S.tri a b p⊔((plus (pre (S.rad ha) (S.slot a' f)) (pre (S.rad hb) (S.slot b' g))))) =
   cod (S.tri (a'-f.mu) (b'-g.mu) p):=by
 rw [← pre_pair_plus, ← S.delete _ _ hp hf hg, ← cod_pre ((pairDrop (S.rad ha) (S.rad hb)))
  (S.tri a' b' p⊔_),pre_sup,S.pre_tri _ _ hp,sup_assoc,
  sup_eq_right.mpr (pre_mono ((pairDrop (S.rad ha) (S.rad hb))) bot_le)]
end Radix
end Stage
end BSD.P2.Edges.Opp
end CurveBSD
end
noncomputable section
open Filter
namespace CurveBSD
open Filter Topology MeasureTheory
namespace BSD.P2.Edges.Opp
open SharedCat
variable {O:H.Arith}
namespace Stage
variable (S:Stage O)
def ξ (a b:ℝ) (p:Profile):ℝ:=
 a*(b-p.mu)-b*p.nu-cod (S.tri a b p)
def Upper (p:Profile) (C:ℝ):Prop:=
 ∀ ⦃a b⦄,p.nu<a → p.mu<b → S.ξ a b p≤C
variable [S.Laws]
variable {p q:Profile} {a b:ℝ}
lemma ξ_right (hp:p.Phase S.F) (z:TimeAxis) (a b:ℝ):
  S.ξ (z.R*a) b (p.right z)=z.R*S.ξ a b p:=by
 rw [ξ,ξ,Profile.mu_right,Profile.nu_right,
  S.cod_tri _ _ (hp.right z).nonneg,S.cod_tri _ _ hp.nonneg,(S.shift_slot z _ hp).put_eq]
 ring
lemma ξ_zero (ha:0≤a) (hb:0≤b):S.ξ a b 0=0:=by
 simp [ξ,posPart_of_nonneg ha,posPart_of_nonneg hb]
lemma ξ_size (p:Profile) (ha:0≤a) (hb:0≤b):
  S.ξ a b p=size (S.tri a b p)-a*p.mu-b*p.nu:=by
 simp [ξ,cod,posPart_of_nonneg ha,posPart_of_nonneg hb]
 ring
lemma ξ_transpose (hp:p.Phase S.F) (a b:ℝ):
  S.ξ b a p.transpose=S.ξ a b p:=by
 rw [ξ,ξ,Profile.mu_transpose,Profile.nu_transpose,S.cod_tri_transpose _ _ hp]
 ring
lemma ξ_lower (hp:p.Phase S.F) (ha:p.nu≤a) (hb:p.mu≤b):
  -(p.mu*p.nu)≤S.ξ a b p:=by
 have h:=put_top_incr (S.slot b p) ha
 rw [S.put_slot_nu _ hp,S.cod_slot _ hp.nonneg,posPart_of_nonneg (sub_nonneg.mpr hb)] at h
 rw [ξ,S.cod_tri _ _ hp.nonneg]
 linarith only [h]
lemma ξ_support (hp:0≤p) (b d:ℝ):
  ∃ r, ∀ a,S.ξ a b p≤S.ξ d b p+(a-d)*r:=by
 refine ⟨b-p.mu-size (H.betweenGE ⊥ (pr (S.slot b p)) (-d)),fun a => ?_⟩
 rw [ξ,ξ,S.cod_tri _ _ hp,S.cod_tri _ _ hp]
 have h:=put_top_support (S.slot b p) d a
 linear_combination h
lemma ξ_mono_left (hp:p.Phase S.F) (hb:p.mu≤b):
  Monotone (fun a => S.ξ a b p):=by
 intro a d had
 obtain ⟨m,g⟩:=S.ξ_support hp.nonneg b d
 refine (g a).trans
  (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr had) ?_))
 by_contra! h
 obtain ⟨r,k⟩:=exists_gt (max p.nu
  ((-(p.mu*p.nu)-S.ξ d b p)/m+d))
 obtain ⟨hr,l⟩:=max_lt_iff.mp k
 rw [← lt_sub_iff_add_lt,div_lt_iff_of_neg h] at l
 linarith only [l,g r,S.ξ_lower hp hr.le hb]
lemma ξ_mono_right (hp:p.Phase S.F) (ha:p.nu≤a):
  Monotone (fun b => S.ξ a b p):=by
 intro b d h
 dsimp only
 rw [← S.ξ_transpose hp, ← S.ξ_transpose hp a d]
 exact S.ξ_mono_left hp.transpose (by simpa) h
lemma ξ_mono (hp:p.Phase S.F) (ha:p.nu≤a) (hb:p.mu≤b)
  {c d:ℝ} (h:a≤c) (g:b≤d):
  S.ξ a b p≤S.ξ c d p:=
 (S.ξ_mono_left hp hb h).trans (S.ξ_mono_right hp (ha.trans h) g)
lemma ξ_scale (hp:p.Phase S.F) {t:ℝ} (ht:0<t) (a b:ℝ):
  S.ξ (t*a) (t*b) (t•p)=t^2*S.ξ a b p:=by
 let z:TimeAxis:=⟨Real.log t,1⟩
 have hz:z.R=t:=Real.exp_log ht
 have h:((p.right z).transpose.right z).transpose=t•p:=by
  rw [Profile.transpose_right,Profile.transpose_transpose,hz]
  congr 1
  apply Profile.ext; intro x
  simp only [Profile.left_apply,Profile.right_apply,inv_inv]
  congr 1
  apply TimeType.ext
  · simp
  · simp [z]
 rw [← h,S.ξ_transpose (hp.right z |>.transpose.right z), ← hz,
  S.ξ_right (hp.right z).transpose,
  S.ξ_transpose (hp.right z),S.ξ_right hp]
 ring
lemma ξ_scale' (hp:p.Phase S.F) {t:ℝ} (ht:0<t) (a b:ℝ):
  S.ξ a b (t•p)=t^2*S.ξ (a/t) (b/t) p:=by
 rw [← S.ξ_scale hp ht,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne']
end Stage
namespace Stage
variable (S:Stage O) [S.Laws]
variable {p q:Profile} {C D a b:ℝ}
def Bill (p:Profile) (b C:ℝ):Prop:=
 Ratl (S.slot b p)∧cost (S.slot b p)≤C+b*p.nu
lemma bill_iff (hp:0≤p) (hb:p.mu≤b) (a:ℝ):
  S.Bill p b C ↔ ∀ r>a,S.ξ r b p≤C:=by
 rw [Bill,cost_put _ a]
 simp_rw [ξ,S.cod_tri _ _ hp,S.cod_slot _ hp,posPart_of_nonneg (sub_nonneg.mpr hb)]
 exact forall_congr' fun _ => forall_congr' fun _ => by constructor <;> intro <;> linarith
variable {S} in
lemma Bill.mono_width (h:S.Bill p a C) (hp:p.Phase S.F) (hb:p.mu≤b) (i:b≤a):
  S.Bill p b C:=(S.bill_iff hp.nonneg hb p.nu).mpr fun r g =>
 (S.ξ_mono_right hp g.le i).trans ((S.bill_iff hp.nonneg (hb.trans i) p.nu).mp h r g)
lemma upper_iff (hp:0≤p):S.Upper p C ↔
  ∀ ⦃b:ℝ⦄,p.mu<b → Ratl (S.slot b p)∧cost (S.slot b p)≤C+b*p.nu:=by
 constructor
 · exact fun h b hb => (S.bill_iff hp hb.le p.nu).mpr fun _ ha => h ha hb
 · exact fun h a b ha hb => (S.bill_iff hp hb.le p.nu).mp (h hb) _ ha
lemma upper_of_large (hp:p.Phase S.F) (h : ∀ᶠ b in atTop,S.Bill p b C):
  S.Upper p C:=by
 rw [S.upper_iff hp.nonneg]
 intro b hb
 obtain ⟨_,h,e⟩:=(h.and (eventually_ge_atTop b)).exists
 exact h.mono_width hp hb.le e
section Limit
variable {ι:Type*} {l:Filter ι} {f:ι → Profile}
lemma tendsto_mu (h:Tendsto (fun i => |f i-p|.mu) l (𝓝 0)):
  Tendsto (fun i => (f i).mu) l (𝓝 p.mu):=by
 rw [tendsto_iff_dist_tendsto_zero]
 refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
 simpa only [Real.dist_eq,Profile.mu_sub] using (f i-p).abs_mu_le
lemma upper_closed (hp:0≤p) (hf : ∀ᶠ i in l,0≤f i)
  (hm:Tendsto (fun i => |f i-p|.mu) l (𝓝 0))
  (hn:Tendsto (fun i => (f i).nu) l (𝓝 p.nu))
  {c:ι → ℝ} (hc:Tendsto c l (𝓝 C)) (h : ∃ᶠ i in l,S.Upper (f i) (c i)):
  S.Upper p C:=by
 rw [S.upper_iff hp]
 intro b hb
 refine cost_closed_epigraph.mem_of_frequently_of_tendsto ?_
  ((S.tendsto_slot b hp hf hm).prodMk_nhds (hc.add (hn.const_mul b)))
 exact ((h.and_eventually hf).and_eventually
   ((tendsto_mu hm).eventually (gt_mem_nhds hb))).mono fun i hi =>
  (S.upper_iff hi.1.2).mp hi.1.1 hi.2
end Limit
lemma upper_zero:S.Upper 0 0:=by
 intro a b ha hb
 simp only [Profile.mu_zero,Profile.nu_zero] at *
 rw [S.ξ_zero ha.le hb.le]
namespace Upper
variable {S}
omit [S.Laws] in
lemma mono (h:S.Upper p C) (hc:C≤D):S.Upper p D:=
 fun _ _ ha hb => (h ha hb).trans hc
lemma ξ_le (h:S.Upper p C) (hp:p.Phase S.F) (ha:p.nu≤a) (hb:p.mu≤b):
  S.ξ a b p≤C:=by
 obtain ⟨_,g⟩:=exists_gt a
 obtain ⟨_,k⟩:=exists_gt b
 exact (S.ξ_mono hp ha hb g.le k.le).trans
  (h (ha.trans_lt g) (hb.trans_lt k))
lemma submod (h:S.Upper p C) (g:S.Upper q D) (hp:p.Phase S.F) (hq:q.Phase S.F)
  {x:ℝ} (low : ∀ e,S.Upper (p⊓q) e → x≤e):
  S.Upper (p⊔q) (C+D-x):=by
 intro a b ha hb
 have k:S.Upper (p⊓q) (C+D-S.ξ a b (p⊔q)):=by
  apply S.upper_of_large (hp.inf hq)
  filter_upwards [eventually_ge_atTop b] with r hr
  obtain ⟨pp,i⟩:=(S.upper_iff hp.nonneg).mp h
   ((Profile.mu_mono le_sup_left).trans_lt (hb.trans_le hr))
  obtain ⟨qq,j⟩:=(S.upper_iff hq.nonneg).mp g
   ((Profile.mu_mono le_sup_right).trans_lt (hb.trans_le hr))
  have l:S.ξ a b (p⊔q)≤cost (S.slot r (p⊔q))-r*(p⊔q).nu:=by
   refine (S.ξ_mono_right (hp.sup hq) ha.le hr).trans ?_
   refine (S.bill_iff (hp.sup hq).nonneg (hb.le.trans hr) _).mp ?_ a ha
   rw [Bill,sub_add_cancel,S.slot_sup _ hp.nonneg hq.nonneg]
   exact ⟨pp.sup qq,le_rfl⟩
  rw [S.slot_sup _ hp.nonneg hq.nonneg] at l
  rw [Bill,S.slot_inf hp.nonneg hq.nonneg (hb.le.trans hr)]
  refine ⟨pp.inf qq,?_⟩
  linear_combination i+j+cost_submod pp qq+l-r*nu_mod p q
 linarith only [low _ k]
lemma scale (h:S.Upper p C) (hp:p.Phase S.F) {t:ℝ} (ht:0≤t):
  S.Upper (t•p) (t^2*C):=by
 rcases ht.eq_or_lt with rfl|ht
 · simpa using S.upper_zero
 intro a b ha hb
 rw [Profile.nu_smul,mul_comm,← lt_div_iff₀ ht] at ha
 rw [Profile.mu_smul,mul_comm,← lt_div_iff₀ ht] at hb
 rw [S.ξ_scale' hp ht]
 exact mul_le_mul_of_nonneg_left (h ha hb) (sq_nonneg _)
lemma zero (h:S.Upper 0 C):0≤C:=by simpa [ξ] using h.ξ_le .zero le_rfl le_rfl
omit [S.Laws] in
lemma least (h:S.Upper p C):IsLeast {e | S.Upper p e} (sInf {e | S.Upper p e}):=by
 obtain ⟨_,ha⟩:=exists_gt p.nu
 obtain ⟨_,hb⟩:=exists_gt p.mu
 exact ⟨fun _ _ u v => le_csInf ⟨_,h⟩ fun _ k => k u v,
  fun _ h => csInf_le ⟨_,fun _ h => h ha hb⟩ h⟩
lemma sup (h:S.Upper p C) (g:S.Upper q D) (hp:p.Phase S.F) (hq:q.Phase S.F)
  (he:p⊓q=0):S.Upper (p⊔q) (C+D):=
 by simpa using h.submod g hp hq (x:=0) (by rw [he]; exact fun _ h => h.zero)
lemma raise (h:S.Upper p C) (g:S.Upper q D)
  (hp:p.Phase S.F) (hq:q.Phase S.F)
  {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
  (he:p⊓(t•q)=s•q):
  S.Upper (p⊔t•q) (C+(t^2-s^2)*D):=by
 let x:=sInf {e | S.Upper q e}
 have gx:S.Upper q x:=g.least.1
 have ht:=hs.trans hst
 have lower e (h:S.Upper (p⊓t•q) e):s^2*x≤e:=by
  rw [he] at h
  rcases hs.eq_or_lt with rfl|hs
  · rw [zero_smul] at h
    simpa using h.zero
  · have k:=h.scale (hq.smul hs.le) (inv_nonneg.mpr hs.le)
    rw [inv_smul_smul₀ hs.ne',inv_pow] at k
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hs)).mp (g.least.2 k)
 refine (h.submod (gx.scale hq ht) hp (hq.smul ht) lower).mono ?_
 linear_combination mul_le_mul_of_nonneg_left (show x≤D from g.least.2 g)
  (show 0≤t^2-s^2 from sub_nonneg.mpr (by gcongr))
end Upper
end Stage
end BSD.P2.Edges.Opp
end CurveBSD
end
section
section
noncomputable section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp
open H hiding Cut
open SharedCat
universe u
variable {A B:Arith} {U:Glass A} {W:Glass B}
structure Lens (U:Glass A) (W:Glass B) where
 app:Cut U → Cut W
 dr (x y):dirDist (app x) (app y)=dirDist x y
 top:app ⊤=⊤
instance:CoeFun (Lens U W) fun _ => Cut U → Cut W:=⟨Lens.app⟩
structure Lens.Pure (f:Lens U W):Prop where
 rat {x}:Ratl x → Ratl (f x)
 pay {x}:Ratl x → cost (f x)=cost x
 grade {x y}:Band x y → put (f x) (f y)=put x y
structure Amp (U:Glass A) (B:Arith) where
 room:Glass B
 view:Lens U room
 full:view ⊥=⊥
 pure:view.Pure
def ultra:Filter ℕ:=Filter.hyperfilter ℕ
instance:NeBot ultra:=inferInstanceAs (NeBot (Filter.hyperfilter ℕ:Filter ℕ))
inductive Scale
 | atom (f:ℕ → ℝ) (pos : ∀ n,0<f n)
 | pair (l r:Scale)
namespace Scale
def val:Scale → ℕ → ℝ
 | .atom f _ => f
 | .pair l r => fun n => l.val n*r.val n
instance:CoeFun Scale fun _ => ℕ → ℝ:=⟨val⟩
instance:Mul Scale:=⟨pair⟩
lemma pos (m : Scale) (n : ℕ) : 0 < m n := by
 induction m with
 | atom _ hp => exact hp n
 | pair _ _ hl hr => exact mul_pos hl hr
lemma mul_apply (m k:Scale) (n:ℕ):
  (m*k:Scale) n=m n*k n:=rfl
def Goes (m:Scale) (f:ℕ → ℝ) (r:ℝ):=Tendsto (fun n => f n/m n) ultra (𝓝 r)
end Scale
abbrev Series (U:Glass A):=ℕ → Cut U
structure Cheap (m:Scale) (k:Series U):Prop where
 rat : ∀ n,Ratl (k n)
 cheap:m.Goes (fun n => cost (k n)) 0
structure Frame (m:Scale) (U:Glass A) where
 d:Series U
 free : ∀ n,Free (d n)
 small : ∃ r,m.Goes (fun n => size (d n)) r
def Onto {m:Scale} {V:Glass A} (S:Frame m U) (T:Frame m V) (f:Drop U V):=
 ∀ n,pre f (T.d n)=S.d n⊔pre f ⊥
class Gigs (A:Arith.{u}) where
 limit:Arith.{u}
 carrier {m} {W:Glass A} (S:Frame m W):Glass limit
 res {m} {W:Glass A} (S:Frame m W) (x:Series W):Cut (carrier S)
 res_bot {m} {W:Glass A} (S:Frame m W):res S (fun _ => ⊥)=⊥
 res_top {m} {W:Glass A} (S:Frame m W):res S (fun _ => ⊤)=⊤
 res_inf {m} {W:Glass A} (S:Frame m W) (x y:Series W):
  res S (fun n => x n⊓y n)=res S x⊓res S y
 size_res {m} {W:Glass A} (S:Frame m W) (x:Series W):
  m.Goes (fun n => size (S.d n⊓x n)) (size (res S x))
 cost_res {m} {W:Glass A} (S:Frame m W) (x:Series W) (r:ℝ):
  (∀ᶠ n in ultra, Ratl (x n) ∧ cost (x n) ≤ m n * r) →
  Ratl (res S x)∧cost (res S x)≤r
 ceiling_res {m} {W:Glass A} (S:Frame m W) (x:Series W) {d y z}:
  (∀ n,Ceiling d (x n)) → UpperPart d y z →
  y≤res S x → z≤res S x
 realize_drop {m} {U V:Glass A} {S:Frame m U} {T:Frame m V}
   (f:Drop U V) (h:Onto S T f):
  ∃ d:Drop (carrier S) (carrier T),
   ∀ x,pre d (res T x)=res S (fun n => pre f (x n))
 cover {m} {W U V:Glass A} (S:Frame m W)
   (f:Drop W ((pair U V))) (k:Series V)
   (cheap:Cheap m k)
   (unit:m.Goes (fun n => cod (k n)) 1)
   (fill:cod (res S (fun n => pre f ((plus ⊥ (k n)))))=dim U):
  ∃ P:Amp U limit, ∃ d:Drop (carrier S) P.room,
   ∀ x,pre d (P.view x)=res S (fun n => pre f ((plus x (k n))))
export Gigs (carrier res res_bot res_top res_inf size_res cost_res ceiling_res)
namespace Lens
variable (f:Lens U W) {x y:Cut U}
@[simp] theorem rewrite1571L137p1:BsdAux.TypeOf (@top) := @top
@[simp] theorem rewrite1571L137p2:BsdAux.TypeOf (@dr) := @dr
lemma ext (g:Lens U W) (h : ∀ x,f x=g x):f=g:=by
 cases f; cases g
 exact Lens.mk.injEq .. |>.mpr (funext h)
@[simp] lemma le_iff:f x≤f y ↔ x≤y:=by
 rw [← dirDist_eq_zero,dr,dirDist_eq_zero]
lemma mono (h:x≤y):f x≤f y:=f.le_iff.mpr h
@[simp] lemma cod_eq (x):cod (f x)=cod x:=by
 simpa using f.dr ⊤ x
lemma size_eq (h:f ⊥=⊥) (x):size (f x)=size x:=by
 simpa only [h,dirDist_bot] using f.dr x ⊥
lemma sup (x y):f (x⊔y)=f x⊔f y:=by
 refine (cod_eq_of_le (sup_le (f.mono le_sup_left) (f.mono le_sup_right)) ?_).symm
 apply le_of_eq
 have h:=f.dr x y
 rw [dirDist_cod,dirDist_cod,f.cod_eq] at h
 rw [f.cod_eq]
 exact sub_right_inj.mp h
lemma inf (x y):f (x⊓y)=f x⊓f y:=by
 refine cod_eq_of_le (le_inf (f.mono inf_le_left) (f.mono inf_le_right)) ?_
 apply ge_of_eq
 have h:=f.dr x y
 rw [dirDist_cod',dirDist_cod',f.cod_eq] at h
 rw [f.cod_eq]
 exact sub_left_inj.mp h
lemma continuous:Continuous f.app:=
 (isometry_iff_dist_eq.mpr fun _ _ => by simp [dist_eq_dirDist_add]).continuous
variable {Z:Glass B}
def through (g:Drop Z W):Lens U Z where
 app x:=pre g (f x)
 dr x y:=by simp
 top:=by simp
@[simp] lemma through_app (g:Drop Z W) (x):f.through g x=pre g (f x):=rfl
namespace Pure
variable {f}
lemma band (p:f.Pure) (h:Band x y):Band (f x) (f y):=
 ⟨p.rat h.lo,p.rat h.hi,f.mono h.le⟩
lemma through (p:f.Pure) (g:Drop Z W):(f.through g).Pure where
 rat hx:=(p.rat hx).pre g
 pay hx:=(cost_pre g (p.rat hx)).trans (p.pay hx)
 grade h:=(put_pre g (p.band h).hi (p.band h).le).trans (p.grade h)
lemma free (p:f.Pure) (hx:Free x):Free (f x):=
 ⟨p.rat hx.rat,(p.pay hx.rat).trans hx.cost_zero⟩
lemma upper (p:f.Pure) {d} (h:UpperPart d x y):
  UpperPart d (f x) (f y):=
 h.transfer (p.band h.toBand) (p.grade h.toBand)
end Pure
end Lens
lemma ultra_le:ultra≤atTop:=by
 rw [← Nat.cofinite_eq_atTop]
 exact hyperfilter_le_cofinite
namespace Scale
variable {m k:Scale} {f g:ℕ → ℝ} {r s:ℝ}
namespace Goes
lemma lim (h:m.Goes f r):Tendsto (fun n => f n/m n) ultra (𝓝 r):=h
lemma congr (h:m.Goes f r) (e:f =ᶠ[ultra] g):m.Goes g r:=
 h.lim.congr' (e.mono fun _ i => congrArg (· / _) i)
lemma le (h : m.Goes f r) (i : m.Goes g s) (j : ∀ᶠ n in ultra, f n ≤ g n) : r ≤ s :=
 le_of_tendsto_of_tendsto h.lim i.lim
  (j.mono fun n i => div_le_div_of_nonneg_right i (m.pos n).le)
lemma eq (h:m.Goes f r) (i:m.Goes f s):r=s:=tendsto_nhds_unique h.lim i.lim
lemma add (h:m.Goes f r) (i:m.Goes g s):
  m.Goes (fun n => f n+g n) (r+s):=by simpa only [Goes,add_div] using h.lim.add i.lim
lemma sub (h:m.Goes f r) (i:m.Goes g s):
  m.Goes (fun n => f n-g n) (r-s):=by simpa only [Goes,sub_div] using h.lim.sub i.lim
lemma mul (h:m.Goes f r) (i:k.Goes g s):
  (m*k:Scale).Goes (fun n => f n*g n) (r*s):=by
 simpa only [Goes,mul_apply,← div_mul_div_comm] using h.lim.mul i.lim
lemma const_mul (a:ℝ) (h:m.Goes f r):
  m.Goes (fun n => a*f n) (a*r):=by simpa only [Goes,mul_div_assoc] using h.lim.const_mul a
lemma squeeze {v:ℕ → ℝ} (h:m.Goes f r) (i:m.Goes g r)
  (j : ∀ᶠ n in ultra,f n≤v n∧v n≤g n):
  m.Goes v r:=
 tendsto_of_tendsto_of_tendsto_of_le_of_le' h.lim i.lim
  (j.mono fun n hn => div_le_div_of_nonneg_right hn.1 (m.pos n).le)
  (j.mono fun n hn => div_le_div_of_nonneg_right hn.2 (m.pos n).le)
end Goes
lemma goes_zero (m:Scale):m.Goes (fun _ => 0) 0:=by
 simp only [Goes,zero_div]
 exact tendsto_const_nhds
lemma goes_self (m:Scale):m.Goes m 1:=by
 simp only [Goes,div_self (m.pos _).ne']
 exact tendsto_const_nhds
end Scale
variable {m:Scale}
namespace Frame
variable [Gigs A] (S:Frame m U)
lemma goes:m.Goes (fun n => size (S.d n)) (dim (carrier S)):=by
 simpa [res_top] using size_res S (fun _ => ⊤)
lemma dr (x y:Series U):
  m.Goes (fun n => dirDist (S.d n⊓x n) (y n))
   (dirDist (res S x) (res S y)):=by
 simpa only [dirDist,res_inf,inf_assoc] using
  (size_res S x).sub (size_res S (fun n => x n⊓y n))
lemma cod_res (x:Series U):
  m.Goes (fun n => dirDist (S.d n) (x n)) (cod (res S x)):=by
 simpa [res_top] using S.dr (fun _ => ⊤) x
lemma le_res {x y:Series U} (h : ∀ᶠ n in ultra,S.d n⊓x n≤y n):
  res S x≤res S y:=
 dirDist_nonpos.mp ((S.dr x y).le m.goes_zero <| h.mono fun _ => dirDist_nonpos.mpr)
lemma mono {x y:Series U} (h : ∀ᶠ n in ultra,x n≤y n):
  res S x≤res S y:=
 S.le_res (h.mono fun _ i => inf_le_right.trans i)
end Frame
end BSD.P2.Edges.Opp
end CurveBSD
end
end
end
noncomputable section
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp
open H hiding Cut
open SharedCat
variable {A B:Arith}
structure Link (U V:Glass A) (B:Arith) where
 room:Glass B
 src:Lens U room
 full:src ⊥=⊥
 tgt:Lens V room
namespace Link
variable {U V:Glass A} (L:Link U V B)
def ker:=L.tgt ⊥
def lift (x:Cut U):=L.src x⊔L.ker
def img (x:Cut U):=dirDist (L.src x) L.ker
def defc (x:Cut U) (y:Cut V):=dirDist (L.tgt y) (L.lift x)
def Sends (x:Cut U) (y:Cut V):=L.src x≤L.tgt y
def Onto (x:Cut U) (y:Cut V):=L.lift x=L.tgt y
def Back (x:Cut U) (y:Cut V):=L.src x=L.tgt y
variable {x a:Cut U} {y b:Cut V}
@[simp] theorem rewrite1573L57p1:BsdAux.TypeOf (@full) := @full
lemma ker_le (y):L.ker≤L.tgt y:=L.tgt.mono bot_le
@[simp] lemma lift_bot:L.lift ⊥=L.ker:=by simp [lift]
lemma lift_mono (h:x≤a):L.lift x≤L.lift a:=
 sup_le_sup_right (L.src.mono h) _
lemma lift_sup (x a):L.lift (x⊔a)=L.lift x⊔L.lift a:=by
 simp only [lift,L.src.sup]
 rw [sup_sup_sup_comm (L.src x) L.ker,sup_idem]
@[simp] lemma size_src (x):size (L.src x)=size x:=L.src.size_eq L.full _
@[simp] lemma room_dim:dim L.room=dim U:=by simpa using L.size_src ⊤
@[simp] lemma cod_ker:cod L.ker=dim V:=by simp [ker]
@[simp] lemma size_ker:size L.ker=dim U-dim V:=by
 rw [← L.cod_ker,cod,L.room_dim,sub_sub_cancel]
@[simp] lemma tgt_dr (y):dirDist (L.tgt y) L.ker=size y:=by simp [ker]
lemma img_nonneg (x):0≤L.img x:=dirDist_nonneg ..
lemma img_loss (x):L.img x=size x-size (L.src x⊓L.ker):=by
 rw [img,dirDist,L.size_src]
@[simp] lemma img_top:L.img ⊤=dim V:=by simp [img]
lemma img_fin {ι:Type*} (s:Finset ι) (f:ι → Cut U):
  L.img (s.sup f) ≤ ∑ i∈s,L.img (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [img]
 | insert _ _ h ih =>
   rw [Finset.sup_insert,Finset.sum_insert h,img,L.src.sup]
   exact (dirDist_sup_le ..).trans (add_le_add le_rfl ih)
lemma defc_nonneg (x y):0≤L.defc x y:=dirDist_nonneg ..
lemma defc_anti (h:x≤a) (y):L.defc a y≤L.defc x y:=
 dirDist_anti_right _ (L.lift_mono h)
lemma defc_right (x y b):L.defc x y≤dirDist y b+L.defc x b:=by
 rw [← L.tgt.dr]
 exact dirDist_triangle ..
lemma defc_sup (x a y b):L.defc (x⊔a) (y⊔b)≤L.defc x y+L.defc a b:=by
 rw [defc,L.lift_sup,L.tgt.sup]
 exact dirDist_sup ..
lemma defc_fin_sup {ι:Type*} (s:Finset ι) (f:ι → Cut U) (g:ι → Cut V):
  L.defc (s.sup f) (s.sup g) ≤ ∑ i∈s,L.defc (f i) (g i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [defc,ker]
 | insert _ _ h ih =>
   rw [Finset.sup_insert,Finset.sup_insert,Finset.sum_insert h]
   exact (L.defc_sup ..).trans (add_le_add le_rfl ih)
@[simp] lemma sends_bot (y):L.Sends ⊥ y:=by simp [Sends]
@[simp] lemma sends_top (x):L.Sends x ⊤:=by simp [Sends]
@[simp] lemma back_top:L.Back ⊤ ⊤:=by simp [Back]
variable {L}
namespace Sends
variable (h:L.Sends x y)
include h
lemma le:L.src x≤L.tgt y:=h
lemma upper:L.lift x≤L.tgt y:=sup_le h (L.ker_le _)
lemma mono (hx:a≤x) (hy:y≤b):L.Sends a b:=
 (L.src.mono hx).trans (h.le.trans (L.tgt.mono hy))
lemma sup (g:L.Sends a b):L.Sends (x⊔a) (y⊔b):=by
 rw [Sends,L.src.sup,L.tgt.sup]
 exact sup_le_sup h g
lemma inf (g:L.Sends a b):L.Sends (x⊓a) (y⊓b):=by
 rw [Sends,L.src.inf,L.tgt.inf]
 exact inf_le_inf h g
lemma img_le : L.img x ≤ size y := (dirDist_mono_left h _).trans_eq (L.tgt_dr y)
lemma defc:L.defc x y=size y-L.img x:=by
 rw [Link.defc,img,dirDist_of_ge h.upper, ← L.tgt_dr,dirDist_of_ge (L.ker_le y),
  dirDist_eq_size_sup_sub,sub_sub_sub_cancel_right]
 rfl
lemma onto_iff:L.Onto x y ↔ L.defc x y=0:=by
 rw [Link.defc,dirDist_eq_zero]
 exact ⟨fun e => e.ge,fun i => h.upper.antisymm i⟩
lemma onto (e:L.img x=size y):L.Onto x y:=by
 rw [h.onto_iff,h.defc,e,sub_self]
lemma back (e:cod x=cod y):L.Back x y:=
 cod_eq_of_le h.le (by simp [e])
lemma compare (e:L.Onto a b):
  dirDist a x-dirDist b y∈Set.Icc 0 (cod x-cod y):=by
 change L.lift a=L.tgt b at e
 rw [← L.src.dr,← L.tgt.dr,← e,lift,dirDist_sup_of_le _ (L.ker_le y)]
 constructor
 · exact sub_nonneg.mpr (dirDist_anti_right _ h.le)
 rw [sub_le_iff_le_add', ← L.src.cod_eq, ← L.tgt.cod_eq]
 have z:=dirDist_triangle (L.src a) (L.tgt y) (L.src x)
 rwa [dirDist_cod' (L.tgt y),inf_of_le_right h.le] at z
lemma budget {k} (g:L.Sends k ⊥):
  size x ≤ size y + size (x ⊓ k) + (dim U - dim V - size k) := by
 have i:=h.img_le
 rw [L.img_loss] at i
 have e:=size_le_add_dirDist (L.src x⊓L.ker) (L.src x⊓L.src k)
 rw [← L.src.inf,L.size_src,L.src.inf] at e
 have d:=dirDist_inf_left_le L.ker (L.src k) (L.src x)
 rw [dirDist_of_ge (show L.src k≤L.ker from g),L.size_ker,L.size_src] at d
 linarith only [d,i,e]
end Sends
namespace Onto
variable (h:L.Onto x y)
include h
lemma eq:L.lift x=L.tgt y:=h
lemma img:L.img x=size y:=by
 rw [← L.tgt_dr,← h.eq,lift,sup_dirDist_right]; rfl
end Onto
namespace Back
variable (h:L.Back x y)
include h
lemma eq:L.src x=L.tgt y:=h
lemma sends:L.Sends x y:=h.eq.le
lemma cod:cod x=cod y:=by simpa using congrArg Opp.cod h.eq
lemma inf (g:L.Back a b):L.Back (x⊓a) (y⊓b):=by
 rw [Back,L.src.inf,L.tgt.inf,h.eq,g.eq]
lemma dr (g:L.Back a b):dirDist x a=dirDist y b:=by
 rw [← L.src.dr,h.eq,g.eq,L.tgt.dr]
end Back
lemma Back.kernel_img (h:L.Back x ⊥) (a:Cut U):L.img a=dirDist a x:=by
 rw [img,ker,← h.eq,L.src.dr]
lemma Onto.back (h:L.Onto x y) (g:L.Back a ⊥):
  L.Back (x⊔a) y:=by rw [Back,L.src.sup,g.eq]; exact h.eq
variable (L) {ι:Type*}
lemma sends_fin_sup (s:Finset ι) (f:ι → Cut U) (g:ι → Cut V)
  (h : ∀ i∈s,L.Sends (f i) (g i)):L.Sends (s.sup f) (s.sup g):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert _ _ _ ih =>
   rw [Finset.sup_insert,Finset.sup_insert]
   exact (h _ (Finset.mem_insert_self ..)).sup (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))
lemma sends_iSup (f:ι → Cut U) (g:ι → Cut V) (h : ∀ i,L.Sends (f i) (g i)):
  L.Sends (⨆ i,f i) (⨆ i,g i):=by
 classical
 exact le_of_tendsto_of_tendsto
  ((L.src.continuous.tendsto _).comp (tendsto_finset_sup f))
  ((L.tgt.continuous.tendsto _).comp (tendsto_finset_sup g))
  (Eventually.of_forall fun _ => L.sends_fin_sup _ _ _ (fun i _ => h i))
lemma sends_iSup_left (f:ι → Cut U) (h : ∀ i,L.Sends (f i) y):
  L.Sends (⨆ i,f i) y:=
 (L.sends_iSup _ _ h).mono le_rfl (iSup_le fun _ => le_rfl)
variable {U' V':Glass A}
def Square (L':Link U' V' B) (g:Drop U' U) (h:Drop V' V):Prop:=
 ∃ d:Drop L'.room L.room,(∀ x,pre d (L.src x)=L'.src (pre g x)) ∧
  (∀ y,pre d (L.tgt y)=L'.tgt (pre h y))
variable {L} {L':Link U' V' B} {g:Drop U' U} {h:Drop V' V}
lemma Square.defc {x' y'} (q:L.Square L' g h)
  (u:L.Sends x y) (u':L'.Sends x' y')
  (ex:pre g x=x'⊔pre g ⊥) (ey:pre h y=y'⊔pre h ⊥)
  (r:size y=size y'):
  L.defc x y=L'.defc x' y':=by
 rw [u.defc,u'.defc,r]
 obtain ⟨d,i,j⟩:=q
 have zero:y'⊓pre h ⊥=⊥:=by
  rw [← size_eq_zero]
  rw [← dirDist_pre_bot h,ey,sup_dirDist_right,dirDist] at r
  exact sub_eq_self.mp r
 have sub:L'.src (pre g ⊥)≤L'.tgt (pre h ⊥):=by
  rw [← i,← j,L.full,pre_le_pre]
  exact bot_le
 rw [img,ker, ← dirDist_pre d,i,j,ex,L'.src.sup,dirDist_sup_of_le _ sub,
  ← dirDist_inf_of_le u'.le, ← L'.tgt.inf,inf_comm,zero]
 rfl
structure Integral (L:Link U V B):Prop where
 pure:L.src.Pure
 onto : ∃ P:Amp V B, ∃ d:Drop L.room P.room, ∀ y,pre d (P.view y)=L.tgt y
end Link
end BSD.P2.Edges.Opp
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.SharedCat.Ultra
open CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
variable {D:Type*} [Category* D]
section UL
variable (F:U.Bdd ⥤ D) (h:U.bddLen.null.isoModSerre.IsInvertedBy F)
abbrev descImpl:=
 StrictLocalization.lift U.Q U.Q_obj_bijective F h
  (fun X => F.obj X.family) (fun _ => rfl)
abbrev desc:U.UL ⥤ D where
 obj X:=F.obj X.family
 map:=(U.descImpl F h).map
 map_id:=(U.descImpl F h).map_id
 map_comp:=(U.descImpl F h).map_comp
lemma Q_desc:U.Q ⋙ U.desc F h=F:=
 StrictLocalization.fac U.Q U.Q_obj_bijective F h
  (fun X => F.obj X.family) (fun _ => rfl)
lemma desc_map {X Y:U.Bdd} (f:X ⟶ Y):
  (U.desc F h).map (U.Q.map f)=F.map f:=by
 simpa only [eqToHom_refl,Category.id_comp,Category.comp_id] using!
  (StrictLocalization.lift_map U.Q U.Q_obj_bijective F h
   (fun X => F.obj X.family) (fun _ => rfl) f)
def descIso:U.Q ⋙ U.desc F h ≅ F:=
 StrictLocalization.facIso U.Q U.Q_obj_bijective F h
  (fun X => F.obj X.family) (fun _ => rfl)
lemma descIso_hom_app (X):(U.descIso F h).hom.app X=𝟙 (F.obj X):=rfl
lemma desc_arrow (X Y:U.UL) (f : ∀ i,X.rep i ⟶ Y.rep i):
  (U.desc F h).map (U.arrow X Y f) =
   F.map (show X.family ⟶ Y.family from ⟨f⟩):=
 U.desc_map F h _
instance [Preadditive D] [F.Additive]:(U.desc F h).Additive:=by
 change (U.descImpl F h).Additive
 unfold descImpl
 infer_instance
instance [Abelian D] [PreservesFiniteLimits F]:PreservesFiniteLimits (U.desc F h):=by
 change PreservesFiniteLimits (U.descImpl F h)
 unfold descImpl
 infer_instance
instance [Abelian D] [PreservesFiniteColimits F]:PreservesFiniteColimits (U.desc F h):=by
 change PreservesFiniteColimits (U.descImpl F h)
 unfold descImpl
 infer_instance
lemma naturality (G H:U.UL ⥤ D)
  (t : ∀ X:U.UL,G.obj X ⟶ H.obj X)
  (ht : ∀ (X Y:U.UL) (f : ∀ i,X.rep i ⟶ Y.rep i),
   G.map (U.arrow X Y f) ≫ t Y=t X ≫ H.map (U.arrow X Y f))
  {X Y:U.UL} (f:X ⟶ Y):
  G.map f ≫ t Y=t X ≫ H.map f:=
 StrictLocalization.naturality U.Q U.bddLen.null.isoModSerre G H
  (fun X => t (U.Q.obj X))
  (fun {A B} f => ht (U.Q.obj A) (U.Q.obj B) f.hom)
  (X:=X.family) (Y:=Y.family) f
end UL
section Raw
variable (F:(∀ i,C i) ⥤ D) (h:U.piLen.null.isoModSerre.IsInvertedBy F)
abbrev rawDescImpl:=
 StrictLocalization.lift U.rawQ U.rawQ_obj_bijective F h
  (fun X => F.obj X.rep) (fun _ => rfl)
abbrev rawDesc:U.Raw ⥤ D where
 obj X:=F.obj X.rep
 map:=(U.rawDescImpl F h).map
 map_id:=(U.rawDescImpl F h).map_id
 map_comp:=(U.rawDescImpl F h).map_comp
lemma rawQ_rawDesc:U.rawQ ⋙ U.rawDesc F h=F:=
 StrictLocalization.fac U.rawQ U.rawQ_obj_bijective F h
  (fun X => F.obj X.rep) (fun _ => rfl)
instance [Preadditive D] [F.Additive]:(U.rawDesc F h).Additive:=by
 change (U.rawDescImpl F h).Additive
 unfold rawDescImpl
 infer_instance
instance [Abelian D] [PreservesFiniteLimits F]:PreservesFiniteLimits (U.rawDesc F h):=by
 change PreservesFiniteLimits (U.rawDescImpl F h)
 unfold rawDescImpl
 infer_instance
instance [Abelian D] [PreservesFiniteColimits F]:PreservesFiniteColimits (U.rawDesc F h):=by
 change PreservesFiniteColimits (U.rawDescImpl F h)
 unfold rawDescImpl
 infer_instance
end Raw
end CurveBSD.BSD.SharedCat.Ultra
end
section
open Filter
namespace CurveBSD.BSD.H.Four
open Filter Row
open Real (exp log)
open scoped NumberField Topology
variable {F:Type} [Field F] [NumberField F] [Places F]
private lemma le_total {α:Type} (f:α → ℝ) (hf:Function.HasFiniteSupport f)
  (h : ∀ i,0≤f i) (i:α):f i ≤ ∑ᶠ j,f j:=by
 classical
 let s:=insert i hf.toFinset
 rw [finsum_eq_sum_of_support_subset f (s:=s)]
 · exact Finset.single_le_sum (fun j _ => h j) (by simp [s])
 · intro x hx; exact Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hf).mpr hx)
lemma inv_abs_le (a:𝓞 F) (ha:(a:F)≠0)
  {b:ℝ} (h : ∀ σ:IPlace F,σ.abs (a:F)≤exp b) (v:FPlace F):
  v.abs ((a:F)⁻¹)≤exp (Module.finrank ℚ F*b):=by
 cases nonempty_fintype (IPlace F)
 let f (w:Place F):=w.localDegree*log (w.abs ((a:F)⁻¹))
 have hf:Function.HasFiniteSupport f:=
  (Place.hasFiniteSupport_log_norm _).subset (Function.support_mul_subset_right _ _)
 have hp:(∑ᶠ w,f w)=0:=Place.product_formula_log _
 rw [Place.finsum_split f hf,finsum_eq_sum_of_fintype (fun σ => f (.infinite σ))] at hp
 have hf':=(Place.hasFiniteSupport_iff f).mp hf
 have hv (w:FPlace F):0≤log (w.abs ((a:F)⁻¹)):=by
  apply Real.log_nonneg
  rw [map_inv₀,one_le_inv₀ (w.abs.pos ha)]
  exact w.abs_le_one a
 rw [← Real.log_le_iff_le_exp (v.abs.pos (inv_ne_zero ha))]
 calc
  _≤f (.finite v):=le_mul_of_one_le_left (hv v) (by
   exact_mod_cast v.localDegree_pos)
  _ ≤ ∑ᶠ w,f (.finite w):=le_total _ hf' (fun w => mul_nonneg (by positivity) (hv w)) v
  _ = ∑ σ, -f (.infinite σ):=by rw [Finset.sum_neg_distrib]; linarith only [hp]
  _ ≤ ∑ σ:IPlace F,σ.localDegree*b:=Finset.sum_le_sum fun σ _ => by
   change -(σ.localDegree*log (σ.abs _))≤_
   rw [map_inv₀,Real.log_inv,mul_neg,neg_neg]
   exact mul_le_mul_of_nonneg_left
    ((Real.log_le_iff_le_exp (σ.abs.pos ha)).mpr (h σ)) (by positivity)
  _=_:=by
   rw [← Finset.sum_mul, ← Nat.cast_sum]
   simp_rw [IPlace.localDegree_eq_mult,IPlace.toInfinite]
   rw [Equiv.sum_comp,NumberField.InfinitePlace.sum_mult_eq]
private lemma exp_sub_bound (x y:ℝ):exp x-exp y≤(x-y)*exp x:=by
 have e:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
 rw [← Real.exp_add,sub_add_cancel] at e
 linarith
private def Margin (k ξ b c:ℝ):Prop:=
 b*(ξ+(1+b)*k)*exp ((1+b)*k^2)≤(3+exp (-(ξ*k)))*c
private lemma margin {ξ b c:ℝ} (hc:ξ*b/4<c):
  ∀ᶠ J in (atTop:Filter ℝ),Margin J⁻¹ ξ b c:=by
 refine tendsto_inv_atTop_zero.eventually (show ∀ᶠ k in 𝓝 0,Margin k ξ b c from ?_)
 have h:Continuous (fun k:ℝ => (3+exp (-(ξ*k)))*c -
   b*(ξ+(1+b)*k)*exp ((1+b)*k^2)):=by fun_prop
 filter_upwards [(h.tendsto 0).eventually (le_mem_nhds (a:=0) (by simp; linarith))]
  with k hk
 exact sub_nonneg.mp hk
private lemma mass {k ξ b c δ y z:ℝ} (hk:0<k) (hx:0≤ξ)
  (hb:0≤b) (hc:0≤c) (hm:Margin k ξ b c)
  (hd:0≤δ) (hd':δ≤k^2)
  (hy:0≤y) (hy':y≤b*k^2) (hz:c*k^3≤z):
  exp (-(ξ*k)-y)+(2+exp (δ+y)) ≤
  (exp (-(ξ*k))+(2+exp δ))*exp z:=by
 let x:=ξ*k
 have hx':0≤x:=mul_nonneg hx hk.le
 let m:=exp (-x)+(2+exp δ)
 have hm0 : 0 ≤ m := by unfold m; positivity
 have hdlt : -x-y≤δ:=by linarith only [hx',hy,hd]
 calc
  _=m+(exp y-1)*(exp δ-exp (-x-y)):=by
   change exp (-x-y)+_=_
   have:exp (-x)=exp (-x-y)*exp y:=by rw [← Real.exp_add,sub_add_cancel]
   unfold m
   rw [this,Real.exp_add]
   ring
  _ ≤ m + (y * exp y) * ((δ - (-x-y)) * exp δ) := by
   apply add_le_add_right
   exact mul_le_mul (by simpa using exp_sub_bound y 0) (exp_sub_bound ..)
    (sub_nonneg.mpr (Real.exp_le_exp.mpr hdlt)) (by positivity)
  _=m+y*(δ-(-x-y))*exp (y+δ):=by rw [Real.exp_add]; ring
  _ ≤ m + (b*k^2) * ((ξ+(1+b)*k)*k) * exp ((1+b)*k^2) := by
   have hd'':=sub_nonneg.mpr hdlt
   gcongr
   · unfold x; linarith only [hd',hy']
   · linarith only [hd',hy']
  _=m+(b*(ξ+(1+b)*k)*exp ((1+b)*k^2))*k^3:=by ring
  _ ≤ m + ((3 + exp (-x)) * c) * k^3 := add_le_add_right (mul_le_mul_of_nonneg_right hm (by positivity)) _

  _ ≤ m + m * z := by
   rw [mul_assoc]
   have : 3 + exp (-x) ≤ m := by
    unfold m; linarith only [Real.one_le_exp hd]
   exact add_le_add_right (mul_le_mul this hz (by positivity) hm0) _
  _ ≤ m * exp z := by
   linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) hm0]
variable {D B:Type}
open Sum
open scoped Classical
structure Lead (r:ℝ) (g:Matrix (D⊕B⊕D) (D⊕B⊕D) (𝓞 F)) (a:𝓞 F):Prop where
 dd (i j):g (inl i) (inl j)=if i=j then 1 else 0
 rest (i j):g (inr i) j=if inr i=j then 1 else 0
 pivot (i j):g (inl i) (inr (inr j))=if i=j then a else 0
 low (σ:IPlace F):1≤σ.abs (a:F)
 high (σ:IPlace F):σ.abs (a:F)≤exp r
 entries (σ:IPlace F) (i j):σ.abs (g (inl i) (inr (inl j)))≤σ.abs (a:F)
private def slots {α:Type} (d b p:α):D⊕B⊕D → α:=
 Sum.elim (fun _ => d) (Sum.elim (fun _ => b) (fun _ => p))
namespace Lead
variable {g:Matrix (D⊕B⊕D) (D⊕B⊕D) (𝓞 F)} {r:ℝ} {a:𝓞 F}
variable (h:Lead r g a)
include h
lemma ne:(a:F)≠0:=by
 intro he
 have:=h.low (Classical.ofNonempty)
 norm_num [he] at this
variable [Fintype D]
private def slot:D ↪ D⊕B⊕D:=
 ⟨fun j => inr (inr j),fun _ _ e => inr.inj (inr.inj e)⟩
private def change (g:Matrix (D⊕B⊕D) (D⊕B⊕D) (𝓞 F)) (a:𝓞 F)
  (i j:D⊕B⊕D):F:=
 g j i + ∑ k,(-(g (inl k) i:F)/(a:F))*(g j (inr (inr k)):F)
private def gauged (g:Matrix (D⊕B⊕D) (D⊕B⊕D) (𝓞 F)) (a:𝓞 F)
  : D⊕B⊕D → D⊕B⊕D → F
 | inl i => change g a (inl i)
 | inr (inl i) => change g a (inr (inl i))
 | inr (inr i) => fun j => g j (inr (inr i))
private lemma zeroed (i j):change g a i (inl j)=0:=by
 unfold change
 rw [Finset.sum_eq_single j]
 · rw [h.pivot,ite_eq_left rfl,div_mul_cancel₀ _ h.ne,add_neg_cancel]
 · intro i _ hn
   rw [h.pivot,ite_eq_right (Ne.symm hn)]
   simp
 · simp
private lemma untouched (i j):change g a i (inr (inl j))=g (inr (inl j)) i:=by
 simp [change,h.rest]
private lemma deposited (i j):
  change g a i (inr (inr j)) =
   (g (inr (inr j)) i:F) + -(g (inl j) i:F)/(a:F):=by
 simp [change,h.rest]
private lemma size (i j) (σ:IPlace F):
  σ.abs (gauged g a i j) ≤ slots (σ.abs (a:F))⁻¹ 1 (σ.abs (a:F)) i := by
 have hp:0<σ.abs (a:F):=zero_lt_one.trans_le (h.low σ)
 have hp':=(inv_pos.mpr hp).le
 rcases i with i | (i | i)
 · change σ.abs (change g a (inl i) j)≤(σ.abs (a:F))⁻¹
   rcases j with j | (j | j)
   · rw [h.zeroed,map_zero]; exact hp'
   · rw [h.untouched,h.rest]
     simp
   · rw [h.deposited,h.rest,h.dd]
     rsuffices (hj | hj):j=i∨j≠i
     · simp [hj,map_div₀,σ.abs.map_neg]
     · simp [hj]
     · exact eq_or_ne ..
 · change σ.abs (change g a (inr (inl i)) j)≤1
   rcases j with j | (j | j)
   · rw [h.zeroed,map_zero]; norm_num
   · rw [h.untouched,h.rest]
     split <;> simp
   · rw [h.deposited,h.rest]
     simpa [map_div₀,σ.abs.map_neg,div_le_one hp] using h.entries σ j i
 · change σ.abs (g j (inr (inr i)))≤σ.abs (a:F)
   rcases j with j | j
   · rw [h.pivot]
     split <;> simp
   · rw [h.rest]
     split
     · simpa using h.low σ
     · simp
private lemma step {K d s:ℝ} (hK:0≤K) (hd:d≤0) (hs:0<s)
  (hw:Module.finrank ℚ F*r≤K * s):
  TriStep K (fun i => -(slots d 0 s i))
   (fun i (x:Unit×(D⊕B⊕D)) => (g x.2 i:F))
   (fun i x => gauged g a i x.2):=by
 intro i
 by_cases hi : ∃ j,i=inr (inr j)
 · obtain ⟨j,rfl⟩:=hi
   exact ⟨∅, 0,by simp,by simp [gauged]⟩
 have hi':gauged g a i=change g a i∧slots d 0 s i≤0:=by
  rcases i with i | (i | i)
  · exact ⟨rfl,hd⟩
  · exact ⟨rfl,le_refl 0⟩
  · exact (hi ⟨_,rfl⟩).elim
 obtain ⟨hy,hq⟩:=hi'
 refine ⟨Finset.univ.map slot,
  Sum.elim 0 (Sum.elim 0 fun j => -(g (inl j) i:F)/(a:F)),
  ?_, ?_⟩
 · intro k hk
   obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp hk
   refine ⟨neg_lt_neg (hq.trans_lt hs),fun v => ?_⟩
   change v.abs (-(g (inl j) i:F)/(a:F))≤exp (K * (-(slots d 0 s i) - -s))
   rw [div_eq_mul_inv,map_mul,v.abs.map_neg]
   exact le_trans (mul_le_of_le_one_left (v.abs.nonneg _) (v.abs_le_one _))
    ((inv_abs_le a h.ne h.high v).trans (Real.exp_le_exp.mpr <|
     hw.trans (mul_le_mul_of_nonneg_left (by linarith) hK)))
 · intro x
   dsimp only
   rw [hy,Finset.sum_map]
   rfl
end Lead
private lemma slots_sum [Fintype D] [Fintype B]
  (hdim:Fintype.card B=2*Fintype.card D)
  (d p:ℝ):
  (∑ i:D⊕B⊕D,exp (slots d 0 p i)) =
  Fintype.card D*(exp d+(2+exp p)):=by
 rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
 simp [slots,hdim]
 ring
def score (ξ:ℝ):D⊕B⊕D → ℝ:=
 Sum.elim (fun _ => -ξ) (fun _ => 0)
private lemma ok [Fintype D] [Fintype B]
  {J ξ b c U t s ε:ℝ}
  (hJ:0<J) (hx:0≤ξ) (hb:0≤b) (hc:0≤c) (hU:0<U) (ht:0<t)
  (hm:Margin J⁻¹ ξ b c) (hs:0<s) (hs':s≤U*J^2) (he:s≤ε)
  {g:Matrix (D⊕B⊕D) (D⊕B⊕D) (𝓞 F)} {a:𝓞 F}
  (hdim:Fintype.card B=2*Fintype.card D)
  (h:Lead (t*U*b) g a):
  Gauge.OK t (Module.finrank ℚ F*U*b/s) (U*J^4) (J^2) ε
   (fun i (x:Unit×(D⊕B⊕D)) => (g x.2 i:F))
   (fun i => U*J^3*score ξ i) (U/J*c+ε):=by
 let d:=U*J^3 * -ξ
 let l (σ:IPlace F):=log (σ.abs (a:F))/t
 refine ⟨slots d 0 s,fun i x => Lead.gauged g a i x.2,slots (-l) 0 l, ?_, ?_, ?_, ?_⟩
 · have he':=hs.le.trans he
   rintro (i|i|i) <;> simp [d,slots,score,he',abs_of_pos hs,he]
 · refine .single (h.step (by positivity) (by unfold d; simp; positivity) hs ?_)
   field_simp
   exact le_rfl
 · intro i x σ
   have hz:exp (t*l σ)=σ.abs (a:F):=by
    dsimp [l]
    rw [mul_div_cancel₀ _ ht.ne',Real.exp_log (σ.abs.pos h.ne)]
   apply (h.size i x.2 σ).trans_eq
   rcases i with i | (i | i) <;> simp [slots,Real.exp_neg,hz]
 · have hlo:0≤arch l:=by
    rw [← arch_const (F:=F) 0]
    exact arch_mono (fun σ => div_nonneg (Real.log_nonneg (h.low σ)) ht.le)
   have hhi:arch l≤U*b:=by
    rw [← arch_const (F:=F) (U*b)]
    apply arch_mono
    intro σ
    unfold l
    rw [div_le_iff₀ ht,Real.log_le_iff_le_exp (σ.abs.pos h.ne),mul_comm _ t, ← mul_assoc]
    exact h.high σ
   let y:=J^2*arch l/(U*J^4)
   let δ:=s/(U*J^4)
   have dd:d/(U*J^4) = -(ξ*J⁻¹):=by unfold d; field_simp
   have m (i:D⊕B⊕D):
     (slots d 0 s i+J^2*arch (slots (-l) 0 l i))/(U*J^4) =
     slots (-(ξ*J⁻¹)-y) 0 (δ+y) i:=by
    rcases i with i | (i|i) <;> simp [slots,add_div,dd,y,δ,sub_eq_add_neg,neg_div]
   have n (i:D⊕B⊕D):
     slots d 0 s i/(U*J^4)=slots (-(ξ*J⁻¹)) 0 δ i:=by
    rcases i with i | (i|i) <;> simp [slots,dd,δ]
   simp_rw [m,n,slots_sum hdim]
   rw [mul_assoc]
   refine mul_le_mul_of_nonneg_left
    (mass (by positivity) hx hb hc hm (by unfold δ; positivity) ?_
     (by unfold y; positivity) ?_ ?_) (by positivity)
   · unfold δ
     field_simp
     exact hs'
   · unfold y
     field_simp
     exact hhi
   · have h0:=hs.le.trans he
     calc
      _=J^2*(U/J*c)/(U*J^4):=by field_simp
      _≤_:=by gcongr; exact le_add_of_nonneg_right h0
lemma eventually_gCap (F:Type) [Field F] [NumberField F] [Places F]
  {ξ b c:ℝ} (hx:0≤ξ) (hb:0≤b) (hc:ξ*b/4<c):
  ∀ᶠ J in (atTop:Filter ℝ),
   ∀ (U:ℝ),0<U → ∀ (D B:Shape Temp)
    (g:Mat (D+(B+D)) (D+(B+D)) (𝓞 F)),
    (∀ t,B.card t=2*D.card t) →
    (∀ᶠ t:Temp in (uTemp:Filter Temp), ∃ a,Lead (t*U*b) (g t) a) →
    GCap U J g.blank (fun _ => score ξ) (U/J*c):=by
 filter_upwards [eventually_gt_atTop 0,margin hc] with J hJ hm
 intro U hU D B g hdim hl ε he
 let s:=min ε (U*J^2)
 refine ⟨Module.finrank ℚ F*U*b/s, ?_⟩
 filter_upwards [hl] with t ht
 obtain ⟨a,h⟩:=ht
 have hc0:0≤c:=le_trans (by positivity) hc.le
 exact ok (s:=s) (t:=t) hJ hx hb hc0 hU (by positivity) hm
  (by unfold s; positivity) (min_le_right ..) (min_le_left ..) (hdim t) h
end CurveBSD.BSD.H.Four
end
section
open CategoryTheory
open CurveBSD
namespace CurveBSD
open CurveBSD
open CategoryTheory Function
open scoped RepNotation
namespace BSD.Common.GS.NatHom.IsIsogeny
variable {K:Type} [Field K] {G H:GS K} {f:G ⟶ H} (hf:f.IsIsogeny)
 (p:Nat.Primes)
include hf
lemma injective_onTp:Injective (f.onTp p):=by
 obtain ⟨n,hn,g,h,-⟩:=hf
 intro x y hxy
 have he:n•x=n•y:=by
  have:=congrArg (g.onTp p) hxy
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← onTp_comp,h,onTp_nsmul,onTp_id] at this
 rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← Nat.cast_smul_eq_nsmul ℤ_[p]] at he
 exact smul_right_injective _ (by exact_mod_cast hn.ne') he
variable [Algebra ℚ_[p] ℂ]
end BSD.Common.GS.NatHom.IsIsogeny
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2
namespace Count.BalanceProof
open Filter Pole NumberField
variable {F:Level} {p q:Pole}
private def approIdeal (x:F) (v:FPlace F):Ideal (𝓞 F) :=
 { carrier:={a | v.abs (a*x)≤1}
 , zero_mem':=by simp
 , add_mem' {a b} ha hb:=by
    change v.abs (((a:F)+b)*x)≤1
    rw [add_mul]
    exact (v.isNonarchimedean_abs ..).trans (max_le ha hb)
 , smul_mem' a b hb:=by
    change v.abs (((a:F)*b)*x)≤1
    rw [mul_assoc,map_mul]
    exact le_trans (mul_le_of_le_one_left (v.abs.nonneg _) (v.abs_le_one a)) hb }
private lemma le_radical (x:F) (v:FPlace F):
  v.asIdeal≤(approIdeal x v).radical:=by
 intro a ha
 have h:=tendsto_pow_atTop_nhds_zero_of_lt_one (v.abs.nonneg a)
  ((v.abs_lt_one_iff_mem _).mpr ha)
 have ht:=h.mul_const (v.abs x)
 rw [zero_mul] at ht
 obtain ⟨n,hn⟩:=(ht.eventually (ge_mem_nhds zero_lt_one)).exists
 refine ⟨n,?_⟩
 change v.abs (((a^n:𝓞 F):F)*x)≤1
 simpa using hn
private lemma coprime_appro (x:F) {v w:FPlace F} (h:v≠w):
  IsCoprime (approIdeal x v) (approIdeal x w):=by
 rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.radical_eq_top,eq_top_iff,
  ← v.toPrime.isMaximal.coprime_of_ne w.toPrime.isMaximal (FPlace.asIdeal_injective.ne h)]
 exact sup_le ((le_radical x v).trans (Ideal.radical_mono le_sup_left))
  ((le_radical x w).trans (Ideal.radical_mono le_sup_right))
private lemma crt (x:F) (t:FPlace F → 𝓞 F):
  ∃ y:F, ∀ v:FPlace F,v.abs (y-t v*x)≤1:=by
 let s:=Place.finite ⁻¹' Function.support ((growth x).down F)
 have hs:s.Finite:=((growth x).finite_support_down F).preimage
  (fun _ _ _ _ => Place.finite.inj)
 let:=hs.fintype
 obtain ⟨r,hr⟩:=Ideal.exists_forall_sub_mem_ideal (I:=fun v:s => approIdeal x v)
  (fun _ _ h => coprime_appro x (Subtype.val_injective.ne h)) (fun v => t v)
 refine ⟨r*x,fun v => ?_⟩
 rw [← sub_mul]
 by_cases hv:v∈s
 · exact hr ⟨v,hv⟩
 rw [map_mul]
 apply le_trans (mul_le_of_le_one_left (v.abs.nonneg _) (v.abs_le_one (r-t v)))
 apply (Real.log_nonpos_iff (v.abs.nonneg x)).mp
 have he:(growth x).down F (.finite v)=0:=by simpa [s] using hv
 rw [down_growth] at he
 exact he.le
private lemma weak (x:InfinitePlace F → F):
  ∃ y:F, ∀ v:InfinitePlace F,v (y-x v)≤1:=by
 obtain ⟨y,hy⟩:=(InfinitePlace.denseRange_algebraMap_pi F).exists_dist_lt
  (fun v => algebraMap F _ (x v)) zero_lt_one
 rw [dist_comm,dist_pi_lt_iff zero_lt_one] at hy
 refine ⟨y,fun v => ?_⟩
 specialize hy v
 rw [dist_eq_norm] at hy
 exact hy.le
lemma basis_repr_int (x:𝓞 F) (i):
  (basis F).repr (x:F) i=((RingOfIntegers.basis F).repr x i:ℤ):=
 integralBasis_repr_apply _ _ _
lemma arch_bound (v:InfinitePlace F) (x:F) {C:ℝ}
  (h : ∀ i, |((basis F).repr x i:ℝ)| ≤ C):
  v x≤C * ∑ i,v (basis F i):=by
 nth_rw 1 [← (basis F).sum_repr x]
 rw [Finset.mul_sum]
 apply (v.1.sum_le ..).trans
 apply Finset.sum_le_sum
 intro i _
 change v (_•_)≤_
 rw [Rat.smul_def,map_mul,InfinitePlace.map_ratCast]
 exact mul_le_mul_of_nonneg_right (h i) (apply_nonneg _ _)
lemma arch (x:InfinitePlace F → F):
  ∃ z:𝓞 F, ∀ v:InfinitePlace F,v (z-x v)≤(∑ i,v (basis F i))+1:=by
 obtain ⟨y,hy⟩:=weak x
 let z:=(RingOfIntegers.basis F).equivFun.symm fun i => ⌊(basis F).repr y i⌋
 have hz (i):(basis F).repr (z:F) i = ⌊(basis F).repr y i⌋ := by
  rw [basis_repr_int, ← Module.Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
 refine ⟨z,fun v => (v.1.sub_le _ y _).trans (add_le_add ?_ (hy v))⟩
 rw [← one_mul (∑ i,v (basis F i))]
 apply arch_bound
 intro i
 rw [map_sub,Finsupp.sub_apply,hz]
 exact_mod_cast (show |(⌊(basis F).repr y i⌋ : ℚ)-(basis F).repr y i| ≤ 1 by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact (Int.fract_lt_one _).le)
def archErr:Place F → ℝ
 | .finite _ => 1
 | .infinite v => (∑ i,v.toInfinite (basis F i))+1
lemma approx (x:F) (t:Place F → 𝓞 F):
  ∃ y:F, ∀ v:Place F, ‖algebraMap F v.Completion (y-t v*x)‖ ≤ archErr v:=by
 obtain ⟨y,hy⟩:=crt x (t∘Place.finite)
 obtain ⟨z,hz⟩:=arch (fun w => t (.infinite (IPlace.equivInfinite.symm w))*x-y)
 refine ⟨z+y,fun v => ?_⟩
 cases v with
 | finite v =>
   rw [add_sub_assoc]
   exact (v.isNonarchimedean_abs ..).trans (max_le (v.abs_le_one _) (hy v))
 | infinite v =>
   specialize hz (IPlace.equivInfinite v)
   rw [Equiv.symm_apply_apply,sub_sub_eq_add_sub] at hz
   exact (v.norm_eq _).trans_le hz
variable {σ:Scale} {I:ℕ → Type} {x : ∀ n,I n → Qbar}
private lemma bound_split {y : ∀ n,I n → Qbar} (hx:Bound σ F p x)
  (hq:0≤q) (h : ∀ᶠ n in σ.f, ∀ i,y n i∈F.toIntermediateField ∧ ∀ v:AbsPlace,
    v.abs (y n i)≤archErr (v.res F) ∨
     p (.inl v)≤q (.inl v)∧v.abs (x n i-y n i)≤archErr (v.res F)):
  Bound σ F q y where
 mem:=h.mono fun _ h i => (h i).1
 outside:=by
  classical
  obtain ⟨s,hs⟩:=hx.outside
  refine ⟨insert (.infinite ratInf) s, ?_⟩
  filter_upwards [hs,h] with n hs h i v hv
  simp only [Finset.mem_insert,not_or] at hv
  obtain ⟨w,hw⟩:=AbsPlace.finite_of_not_isArch hv.1 F
  have ht:=(h i).2 v
  rw [hw] at ht
  rcases ht with h | ⟨_,h⟩
  · exact h
  · rw [← sub_sub_cancel (x n i) (y n i),sub_eq_add_neg]
    exact (AbsPlace.nonarch hv.1 ..).trans (max_le (hs i v hv.2) ((v.abs.map_neg _).trans_le h))
 point v ε hε:=by
  let a:=q (.inl v)
  have ha:0<a+ε/2:=add_pos_of_nonneg_of_pos (hq _) (half_pos hε)
  have hl:a+ε/2<a+ε:=by linarith
  filter_upwards [hx.point v _ (half_pos hε),σ.le_rad ha (archErr (v.res F)),
   σ.mul_rad_le hl 2,h] with n hx hb hd h i
  rcases (h i).2 v with hy | ⟨hv,hy⟩
  · exact (hy.trans hb).trans (σ.rad_mono _ hl.le)
  rw [two_mul] at hd
  rw [← sub_sub_cancel (x n i) (y n i),sub_eq_add_neg]
  apply (v.abs.add_le ..).trans
  exact (add_le_add ((hx i).trans (σ.rad_mono _ (add_le_add hv le_rfl)))
   ((v.abs.map_neg _).trans_le (hy.trans hb))).trans hd
private lemma split_nonneg (hx:Bound σ F (p⊔q) x) (hp:p.Valid F) (hq:q.Valid F)
  (hp0:0≤p) (hq0:0≤q):
  ∃ y z,Bound σ F p y∧Bound σ F q z∧y+z=x:=by
 let t (v:Place F):𝓞 F:=if q.down F v≤p.down F v then 1 else 0
 choose f hf using (fun a => approx a t)
 let y n (i:I n):Qbar:=f (toLevel F (x n i))
 have hy (n i) (hm:x n i∈F.toIntermediateField) (v:AbsPlace):
   q (.inl v)≤p (.inl v)∧v.abs (x n i-y n i)≤archErr (v.res F) ∨
    p (.inl v)≤q (.inl v)∧v.abs (y n i)≤archErr (v.res F):=by
  specialize hf (toLevel F (x n i)) (v.res F)
  rw [← v.abs_coe] at hf
  unfold t at hf
  rw [hp.2.down_res,hq.2.down_res] at hf
  split at hf
  · refine Or.inl ⟨by assumption, ?_⟩
    rw [v.abs.map_sub]
    simpa [coe_toLevel F hm] using hf
  · exact Or.inr ⟨le_of_not_ge (by assumption),by simpa using hf⟩
 refine ⟨y,x-y,bound_split hx hp0 ?_,bound_split hx hq0 ?_,add_sub_cancel ..⟩
 · filter_upwards [hx.mem] with n hm i
   refine ⟨(f _).property,fun v => ?_⟩
   rcases hy n i (hm i) v with h | h
   · exact Or.inr ⟨sup_le le_rfl h.1,h.2⟩
   · exact Or.inl h.2
 · filter_upwards [hx.mem] with n hm i
   refine ⟨sub_mem (hm i) (f _).property,fun v => ?_⟩
   rw [Pi.sub_apply,Pi.sub_apply,sub_sub_cancel]
   rcases hy n i (hm i) v with h | h
   · exact Or.inl h.2
   · exact Or.inr ⟨sup_le h.1 le_rfl,h.2⟩
lemma split_sup (hx:Bound σ F (p⊔q) x) (hp:p.Valid F) (hq:q.Valid F)
  (h:0≤(p⊓q).width):
  ∃ y z,Bound σ F p y∧Bound σ F q z∧y+z=x:=by
 let r:=(p⊓q)-(p⊓q).width•H
 have hr:r.Valid F:=(hp.inf hq).sub (Valid.H.smul _)
 have hr0:r≤p⊓q:=sub_le_self _ (smul_nonneg h H_nonneg)
 have hr' (b) (hb:p⊓q≤b):0 ≤ -r+b:=
  (neg_add_cancel r).symm.trans_le (add_le_add le_rfl (hr0.trans hb))
 have hb:=balance_spec hr (by simp [r])
 have ht:=scale (scalarBound_inv σ hb) hx
 rw [add_sup] at ht
 obtain ⟨y,z,hy,hz,e⟩:=split_nonneg ht (hr.neg.add hp) (hr.neg.add hq)
  (hr' p inf_le_left) (hr' q inf_le_right)
 have hu:=scale (scalarBound σ hb) hy
 have hv:=scale (scalarBound σ hb) hz
 rw [add_neg_cancel_left] at hu hv
 refine ⟨_,_,hu,hv,?_⟩
 funext n i
 simp only [Pi.add_apply, ← mul_add]
 rw [← Pi.add_apply, ← Pi.add_apply,e]
 exact mul_inv_cancel_left₀ (hb.nonzero _) _
end CurveBSD.BSD.P2.Count.BalanceProof
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology
namespace Count
variable {σ:Scale}
lemma Slow.rate_pow {m:ℕ → ℕ} (h:Slow σ m) (c:Coords σ):
  rate σ (fun n => m n^c.card n)=0:=by
 have ht:=(Slow.iff_tendsto.mp h).mul c.tendsto
 rw [zero_mul] at ht
 rw [← ENNReal.ofReal_zero]
 apply rate_of_tendsto
 apply ht.congr
 intro n
 have hk:(σ.k n:ℝ)≠0:=by exact_mod_cast (σ.k_pos n).ne'
 rw [Nat.cast_pow,Real.log_pow, ← mul_div_assoc, ← mul_assoc,div_mul_cancel₀ _ hk,
  mul_comm _ (c.card n:ℝ)]
variable {K:Type} [NontriviallyNormedField K] [ProperSpace K]
variable (K) in
private lemma cover_step:
  ∃ s:Finset K,s.Nonempty ∧
   ∀ R:ℝ,0<R → ∃ f:s → K, ∀ x:K, ‖x‖ ≤ R →
    ∃ i, ‖x-f i‖ ≤ Real.exp (-1)*R:=by
 obtain ⟨a,ha⟩:=NormedField.exists_one_lt_norm K
 have ha':0 < ‖a‖ := zero_lt_one.trans ha
 obtain ⟨t,-,ht,h⟩:=
  (isCompact_closedBall (0:K) ‖a‖).finite_cover_balls (Real.exp_pos (-1))
 have hc (x:K) (hx : ‖x‖ ≤ ‖a‖) : ∃ i:ht.toFinset, ‖x-i.1‖ ≤ Real.exp (-1):=by
  obtain ⟨i,hi,hx⟩:=Set.mem_iUnion₂.mp (h (show x∈Metric.closedBall 0 ‖a‖ by simpa))
  exact ⟨⟨i,ht.mem_toFinset.mpr hi⟩,by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx).le⟩
 obtain ⟨i,-⟩:=hc 0 (by simp)
 refine ⟨_,⟨_,i.2⟩, ?_⟩
 intro R hR
 obtain ⟨z,hz,hz'⟩:=exists_mem_Ico_zpow hR ha
 let b:=a^z
 have hb:0 < ‖b‖ := by rw [norm_zpow]; positivity
 refine ⟨fun i => i.1*b, ?_⟩
 intro x hx
 have : ‖x/b‖ ≤ ‖a‖ := by
  rw [norm_div,div_le_iff₀ hb,norm_zpow,mul_comm, ← zpow_add_one₀ ha'.ne']
  exact hx.trans hz'.le
 obtain ⟨j,hj⟩:=hc _ this
 refine ⟨j,?_⟩
 calc
  ‖x-j.1*b‖ = ‖x/b-j.1‖ * ‖b‖ := by
   rw [← norm_mul,sub_mul,div_mul_cancel₀ _ (norm_pos_iff.mp hb)]
  _≤_:=mul_le_mul hj (by rwa [norm_zpow]) hb.le (Real.exp_pos _).le
variable (K) in
private lemma cover_exp:
  ∃ s:Finset K,s.Nonempty ∧ ∀ r:ℝ,0<r → ∀ m:ℕ,
   ∃ f:(Fin m → s) → K, ∀ x:K, ‖x‖ ≤ Real.exp m*r → ∃ i, ‖x-f i‖ ≤ r:=by
 obtain ⟨s,hs,h⟩:=cover_step K
 refine ⟨s,hs,?_⟩
 intro r hr m
 induction m with
 | zero =>
   exact ⟨fun _ => 0,fun _ hx => ⟨Fin.elim0,by simpa using hx⟩⟩
 | succ m ih =>
   obtain ⟨f,hf⟩:=ih
   obtain ⟨g,hg⟩:=h (Real.exp (m+1:ℕ)*r) (by positivity)
   refine ⟨fun i => g (i 0)+f (Fin.tail i),fun x hx => ?_⟩
   obtain ⟨i,hi⟩:=hg x hx
   rw [← mul_assoc, ← Real.exp_add,Nat.cast_add,Nat.cast_one,add_comm (m:ℝ),neg_add_cancel_left] at hi
   obtain ⟨j,hj⟩:=hf _ hi
   exact ⟨Fin.cons i j,by simpa [← sub_sub]⟩
variable {I:ℕ → Type} [∀ n,Finite (I n)] {h:ℝ}
omit [ProperSpace K] in
lemma LocalBound.exists_sublinear {x : ∀ n,I n → K} (hx:LocalBound σ h x)
  {a:ℝ} (ha:0<a):
  ∃ m:ℕ → ℕ,Tendsto (fun n => (m n:ℝ)/σ.k n) σ.f (𝓝 0) ∧
   ∀ n i, ‖x n i‖ ≤ Real.exp (m n)*(a*σ.rad n h):=by
 classical
 have hh (n) : ∃ m:ℕ, ∀ i, ‖x n i‖ ≤ Real.exp m*(a*σ.rad n h):=
  (eventually_all.mpr (fun i => (((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
   |>.atTop_mul_const' (mul_pos ha (σ.rad_pos n h))).eventually
    (eventually_ge_atTop ‖x n i‖)))).exists
 refine ⟨fun n => Nat.find (hh n), ?_,fun n => Nat.find_spec (hh n)⟩
 rw [Metric.tendsto_nhds]
 intro ε hε
 filter_upwards [hx (ε/4) (by positivity),
  σ.mul_rad_le (show h+ε/4<h+ε/2 by linarith) a⁻¹,
  σ.k_real.eventually (eventually_gt_atTop (1/(ε/2)))] with n hn hn' hn''
 rw [inv_mul_le_iff₀ ha,Scale.rad_add σ n h (ε/2),mul_comm (σ.rad n h),mul_left_comm] at hn'
 have hm:Nat.find (hh n) ≤ ⌈σ.k n*(ε/2)⌉₊ :=
  Nat.find_min' (hh n) (fun i => ((hn i).trans hn').trans
   (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (Nat.le_ceil _))
    (mul_pos ha (σ.rad_pos ..)).le))
 rw [Real.dist_0_eq_abs,abs_of_nonneg (by positivity),
  div_lt_iff₀ (by exact_mod_cast σ.k_pos n)]
 rw [div_lt_iff₀ (by positivity)] at hn''
 exact (Nat.cast_le (α:=ℝ)|>.mpr hm).trans_lt
  ((Nat.ceil_lt_add_one (by positivity)).trans (by linarith))
lemma LocalBB.tight (c:Coords σ) {x:Lists I c K} (hx:LocalBB σ h x)
  {a:ℝ} (ha:0<a):
  ∀ᶠ r in pairs σ I, ∀ j, ‖delta x r j‖ ≤ a*σ.rad r.n h:=by
 obtain ⟨m,hm,hx'⟩:=LocalBound.exists_sublinear hx (half_pos ha)
 obtain ⟨s,-,hs⟩:=cover_exp K
 let R n:=a/2*σ.rad n h
 let A n:=Fin (m n) → s
 have hc (n) : ∃ f:A n → K, ∀ i j, ∃ b, ‖x n i j-f b‖ ≤ R n:=by
  obtain ⟨f,hf⟩:=hs (R n) (mul_pos (half_pos ha) (σ.rad_pos ..)) (m n)
  exact ⟨f,fun i j => hf _ (hx' n (i,j))⟩
 choose f hf using hc
 choose z hz using hf
 have hd:Slow σ (fun n => s.card^m n):=by
  apply Slow.iff_tendsto.mpr
  have ht:=hm.mul_const (Real.log s.card)
  rw [zero_mul] at ht
  simpa only [Nat.cast_pow,Real.log_pow,div_mul_eq_mul_div] using ht
 classical
 have hz':cost σ z=0:=by
  apply le_antisymm _ zero_le
  rw [← hd.rate_pow c]
  apply rate_mono
  exact Eventually.of_forall fun n => (Set.ncard_le_card _).trans (by
   simp [A,Nat.card_eq_fintype_card,Index.card])
 filter_upwards [pairs_tag hz'] with r hr j
 have h₁:=hz r.n r.i j
 rw [hr] at h₁
 have h₂:=hz r.n r.j j
 rw [norm_sub_rev] at h₂
 exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
  ((add_le_add h₁ h₂).trans (by dsimp [R]; rw [← add_mul,add_halves]))
variable {F:Level} {p q:Pole}
omit [∀ n,Finite (I n)] in
lemma delta_localLists {A:ℕ → Type} (x:Lists I A) (v:Place F) (r j):
  delta (localLists F v x) r j=localize F v (delta x r j):=
 (map_sub ..).symm
lemma Exact.norm_localize {x:Qbar} {n} (hx:Exact σ F p n x) (v:Place F):
  ‖localize F v x‖ ≤ σ.rad n (p.down F v):=by
 rw [Pole.down_eq]
 have he:=Count.norm_localize F (F.above v) hx.1
 rw [Level.res_above] at he
 exact he.trans_le (hx.2 _)
namespace BB
variable {A:ℕ → Type} {x:Lists I A}
lemma exact_iff (hx:BB σ F p x) (hq:q.Valid F):
  (∀ᶠ r in pairs σ I, ∀ j,Exact σ F q r.n (delta x r j)) ↔
  ∀ v:Place F, ∀ᶠ r in pairs σ I, ∀ j,
   ‖delta (localLists F v x) r j‖ ≤ σ.rad r.n (q.down F v):=by
 simp only [delta_localLists]
 refine ⟨fun h v => h.mono fun _ hr j => (hr j).norm_localize v, ?_⟩
 intro h
 let y:Lists (fun n => I n×I n) A:=fun n ij => x n ij.1-x n ij.2
 have hy:BB σ F p y:=(hx.reindex fun _ => Prod.fst).sub (hx.reindex fun _ => Prod.snd)
 obtain ⟨s,hs⟩:=hy.outside
 classical
 let t:=s∪q.finite_baseSupport.toFinset
 have hh : ∀ᶠ r in pairs σ I, ∀ w∈t, ∀ v:{v:Place F // v.below ℚ=w},
   ∀ j, ‖localize F v (delta x r j)‖ ≤ σ.rad r.n (q.down F v):=
  (eventually_all_finset _).mpr fun _ _ => eventually_all.mpr fun _ => h _
 filter_upwards [hh,(pairs_tendsto σ I).eventually hs,
  (pairs_tendsto σ I).eventually hy.mem] with r hh hs hm j
 have hm:delta x r j∈F.toIntermediateField:=hm ((r.i,r.j),j)
 refine ⟨hm,fun v => ?_⟩
 by_cases hv:v.base∈t
 · rw [← hq.2.down_res, ← norm_localize F v hm]
   exact hh _ hv ⟨_,v.below F⟩ j
 · have he:q (.inl v)=0:=by_contra fun hn =>
    hv (Finset.mem_union_right _ (q.finite_baseSupport.mem_toFinset.mpr
     (Pole.mem_baseSupport hn)))
   rw [he,Scale.rad_zero]
   exact hs ((r.i,r.j),j) v (fun h => hv (Finset.mem_union_left _ h))
variable (c:Coords σ) {x:Lists I c}
lemma pairs_exact (hx:BB σ F p x) (hp:p.Valid F):
  ∀ᶠ r in pairs σ I, ∀ j,Exact σ F p r.n (delta x r j):=
 (hx.exact_iff hp).mpr fun v => by simpa using LocalBB.tight c (hx.loc v) zero_lt_one
end BB
lemma near_bb_iff_exact (c:Coords σ) {x:Lists I c} (hp:p.Valid F):
  (∃ y,cost σ (x-y)=0∧BB σ F p y) ↔
   ∀ᶠ r in pairs σ I, ∀ j,Exact σ F p r.n (delta x r j):=by
 constructor
 · rintro ⟨y,h,hy⟩
   filter_upwards [BB.pairs_exact c hy hp,(cost_sub_zero_iff_pairs ..).mp h] with r hr he
   rwa [he]
 · intro h
   obtain ⟨g,hg,hg'⟩:=pairs_center h
   refine ⟨center g x,cost_sub_center hg x,Bound.of_exact ?_⟩
   exact hg'.mono fun _ hn _ => hn _ _
end CurveBSD.BSD.P2.Count
end
section
open Filter
namespace CurveBSD.BSD.P2
namespace Count.Proof
open Pole NumberField BalanceProof Filter
variable {F:Level} {k:ℕ} {w:ℝ}
private lemma encode_int (x:𝓞 F) (i):
  encode F k w (x:F) i=(RingOfIntegers.basis F).repr x i:=by
 simp [encode,basis_repr_int]
private def liftWord (z:Word F k w):𝓞 F:=
 (RingOfIntegers.basis F).equivFun.symm fun i => (z i).val
private lemma repr_lift (z:Word F k w) (i):
  (basis F).repr (liftWord z) i=(z i).val:=by
 rw [basis_repr_int, ← Module.Basis.equivFun_apply,liftWord,
  LinearEquiv.apply_symm_apply,Int.cast_natCast]
private lemma decode_eq (z:Word F k w):decode F k w z=(liftWord z:F):=by
 unfold decode
 congr 1
 rw [(basis F).ext_elem_iff]
 intro i
 rw [repr_lift, ← Module.Basis.equivFun_apply,LinearEquiv.apply_symm_apply]
private lemma coe_integral (x:𝓞 F):IsIntegral ℤ ((x:F):Qbar):=
 (isIntegral_algebraMap_iff (A:=F) (B:=Qbar)).mpr x.property
lemma decode_integral (z:Word F k w):IsIntegral ℤ (decode F k w z):=by
 rw [decode_eq]
 exact coe_integral _
private lemma encode_decode_add (z z':Word F k w):
  encode F k w (decode F k w z+decode F k w z')=z+z':=by
 nth_rw 2 [← encode_decode F k w z, ← encode_decode F k w z']
 rw [decode_eq,decode_eq]
 funext i
 change encode F k w (((liftWord z+liftWord z':𝓞 F):F):Qbar) i=_
 rw [Pi.add_apply,encode_int (liftWord z+liftWord z'),encode_int,encode_int,
   map_add,Finsupp.add_apply,Int.cast_add]
private lemma integral_sub_decode {x:Qbar} (hm:x∈F.toIntermediateField)
  (hi:IsIntegral ℤ x) {z:Word F k w} (he:encode F k w x=z):
  IsIntegral ℤ ((x-decode F k w z)/modulus k w):=by
 obtain ⟨x,rfl⟩ : ∃ y:𝓞 F,((y:F):Qbar)=x:=
  ⟨⟨⟨x,hm⟩,(isIntegral_algebraMap_iff (A:=F) (B:=Qbar)).mp hi⟩,rfl⟩
 have he':=he.trans (encode_decode F k w z).symm
 rw [decode_eq] at he' ⊢
 let b:=RingOfIntegers.basis F
 have hd (i):(modulus k w:ℤ)∣b.repr (x-liftWord z) i:=by
  rw [map_sub,Finsupp.sub_apply,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub,sub_eq_zero,← encode_int,← encode_int,he']
 choose y hy using hd
 have h:x-liftWord z=modulus k w•b.equivFun.symm y:=by
  apply b.ext_elem_iff.mpr
  intro i
  rw [hy,map_nsmul,Finsupp.smul_apply,← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply,nsmul_eq_mul]
 have h':=congrArg ((algebraMap F Qbar).comp (algebraMap (𝓞 F) F)) h
 rw [map_sub,map_nsmul,nsmul_eq_mul] at h'
 change IsIntegral ℤ (((algebraMap F Qbar) x-algebraMap F Qbar (liftWord z))/_)
 simp only [RingHom.comp_apply] at h'
 rw [h',mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne _))]
 exact coe_integral _
variable {σ:Scale} {c:Coords σ} {I:Index}
private def decodeList (c:Coords σ) (I:Index) (z : ∀ n,I n → tape c F w n):Lists I c:=
 fun n i j => decode F _ w (z n i j)
private lemma decode_bound (z : ∀ n,I n → tape c F w n):
  BB σ F (w•H) (decodeList c I z) where
 mem:=Eventually.of_forall fun _ ij => by
  erw [decodeList,decode_eq]
  exact Subtype.property _
 outside:=⟨{.infinite ratInf},Eventually.of_forall fun _ ij v hv =>
   AbsPlace.abs_le_one (fun he:v.IsArch => hv (Finset.mem_singleton.mpr (show v.base = .infinite ratInf from he))) (decode_integral _)⟩
 point v ε hε:=by
  rw [Pole.smul_apply,H_inl]
  by_cases hv:v.IsArch
  · rw [ite_eq_left hv,mul_one]
    obtain ⟨u,hu⟩:=hv.res F
    let A := ∑ i,u.toInfinite (basis F i)
    filter_upwards [σ.mul_rad_le (lt_add_of_pos_right w hε) A] with n hn ij
    erw [decodeList,decode_eq,AbsPlace.abs_coe,hu]
    refine (u.norm_eq _).trans_le ((arch_bound _ _ (C:=σ.rad n w) ?_).trans ?_)
    · intro i
      erw [repr_lift,Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (Nat.lt_ceil.mp (ZMod.val_lt (z n ij.1 ij.2 i))).le
    · rwa [mul_comm]
  · rw [ite_eq_right hv,mul_zero,zero_add]
    filter_upwards [σ.le_rad hε 1] with n hn ij
    exact (AbsPlace.abs_le_one hv (decode_integral _)).trans hn
private lemma killed {n} {x:Qbar} (hx:Exact σ F (w•H) n (x+x))
  (hi:IsIntegral ℤ (x/modulus (σ.k n) w)):
  x=0:=by
 by_contra hn
 have hm:(modulus (σ.k n) w:Qbar)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne _)
 have hf:((-Real.log 2)•H).Fits (x/modulus (σ.k n) w):=by
  intro v
  rw [Pole.smul_apply,H_inl]
  split
  · rename_i hv
    rw [mul_one,Real.exp_neg,Real.exp_log (by norm_num),map_div₀,hv.abs_natCast,
      div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)),← div_eq_inv_mul,
      le_div_iff₀' (by norm_num)]
    apply le_trans _ (rad_le_modulus ..)
    have h:=hx.2 v
    rw [← two_mul,map_mul,show v.abs 2=2 by simpa using hv.abs_natCast 2,
      Pole.smul_apply,H_inl,ite_eq_left hv,mul_one] at h
    exact h
  · rename_i hv
    simpa using AbsPlace.abs_le_one hv hi
 have hw:=hf.width_nonneg (div_ne_zero hn hm)
 rw [(isPin_H.smul _).pin_eq,width_smul,width_H,mul_one,neg_nonneg] at hw
 exact not_lt_of_ge hw (Real.log_pos (by norm_num))
private lemma negligible {x:Lists I c} (hx:BB σ F (w•H) x)
  (hi : ∀ᶠ n in σ.f, ∀ i j,IsIntegral ℤ (x n i j/modulus (σ.k n) w)):
  cost σ x=0:=by
 rw [cost_zero_iff_pairs]
 filter_upwards [(hx.add hx).pairs_exact c (Valid.H.smul _),
   (pairs_tendsto σ I).eventually hi] with r hr hi
 funext j
 specialize hr j
 rw [delta_add,Pi.add_apply] at hr
 apply sub_eq_zero.mp
 refine killed hr ?_
 rw [sub_div]
 exact (hi _ _).sub (hi _ _)
private lemma cost_decode {x:Lists I c} (hx:BB σ F (w•H) x)
  (hi : ∀ᶠ n in σ.f, ∀ i j,IsIntegral ℤ (x n i j))
  {z : ∀ n,I n → tape c F w n} (he : ∀ n i j,encode F (σ.k n) w (x n i j)=z n i j):
  cost σ (x-decodeList c I z)=0:=by
 refine negligible (hx.sub (decode_bound z)) ?_
 filter_upwards [hi,hx.mem] with n hi hm i j
 exact integral_sub_decode (hm (i,j)) (hi i j) (he n i j)
private lemma carry_decode (z z' : ∀ n,I n → tape c F w n):
  cost σ (decodeList c I (z+z')-(decodeList c I z+decodeList c I z'))=0:=by
 rw [← neg_sub,cost_neg]
 exact cost_decode ((decode_bound z).add (decode_bound z'))
  (Eventually.of_forall fun _ _ _ => (decode_integral _).add (decode_integral _))
  (fun _ _ _ => encode_decode_add ..)
private lemma cover_decode {x:Lists I c} (hx:BB σ F (w•H) x):
  ∃ z : ∀ n,I n → tape c F w n,cost σ (x-decodeList c I z)=0:=by
 obtain ⟨g,hg,hi⟩:=pairs_center (hx.pairs_exact c (Valid.H.smul _))
 have hy:BB σ F (w•H) (center g x):=hx.sub (hx.reindex g)
 let z : ∀ n,I n → tape c F w n:=
  fun n i j => encode F _ w (center g x n i j)
 have hc:cost σ (center g x-decodeList c I z)=0:=by
  refine cost_decode hy ?_ (fun _ _ _ => rfl)
  filter_upwards [hi] with n hi i j
  apply integral_of_abs
  intro v hv
  simpa [center,H_inl,hv] using (hi i j).2 v
 exact ⟨z,le_antisymm (by
  simpa [hc,cost_sub_center hg] using cost_add_le σ (x-center g x)
   (center g x-decodeList c I z)) zero_le⟩
private lemma cost_scale (a:ℕ → Qbar) {x y:Lists I c} (h:cost σ x=0)
  (he : ∀ n i j,y n i j=a n*x n i j):cost σ y=0:=by
 rw [show y=_ from funext fun n => funext fun i => funext (he n i)]
 exact le_antisymm ((cost_map_le σ x (fun n z j => a n*z j)).trans h.le) zero_le
lemma room_realization (c:Coords σ) {p:Pole}
  (hp:p.Valid F) (I:Index):RoomRealization c F p I:=by
 let q:=p-p.width•H
 let a n:=balance F q (σ.k n)
 have hb:=BalanceProof.balance_spec (hp.sub (Valid.H.smul p.width)) (by simp)
 have hd (z : ∀ n,I n → room c F p n) (n i j):
   roomDecode c F p I z n i j=a n*decodeList c I (F:=F) (w:=p.width) z n i j:=
  rfl
 constructor
 · intro z
   have h:=scale (scalarBound σ hb) (decode_bound (F:=F) (w:=p.width) z)
   rw [sub_add_cancel] at h
   exact h
 · intro z z'
   apply cost_scale a (carry_decode (F:=F) (w:=p.width) z z')
   intros
   simp only [Pi.sub_apply,Pi.add_apply,hd,mul_sub,mul_add] <;> rfl
 · intro x hx
   let y:Lists I c:=fun n i j => (a n)⁻¹*x n i j
   have hy:BB σ F (p.width•H) y:=by
    have h:=scale (scalarBound_inv σ hb) hx
    rw [neg_sub,sub_add_cancel] at h
    exact h
   obtain ⟨z,hz⟩:=cover_decode hy
   refine ⟨z,cost_scale a hz (fun n i j => ?_)⟩
   have hn:a n≠0:=hb.nonzero _
   simp [y,mul_sub,hn] <;> rfl
 · intro h x hx hi
   rw [h] at hx
   have he (z):roomDecode c F p I z=decodeList c I (F:=F) (w:=p.width) z:=by
    funext n i j
    rw [roomDecode,roomLift_uniform c F _ h]; rfl
   erw [he]
   exact cost_decode hx hi (fun _ _ _ => rfl)
end CurveBSD.BSD.P2.Count.Proof
end
section
namespace CurveBSD.BSD.P2
namespace Count
lemma room_realization {σ:Scale} (c:Coords σ) {F:Level} {p:Pole}
  (hp:p.Valid F) (I:Index):RoomRealization c F p I:=by
 exact Proof.room_realization c hp I
end CurveBSD.BSD.P2.Count
end
section
open CategoryTheory
open CurveBSD
namespace CurveBSD.BSD.Common.CRep
open CurveBSD
open CategoryTheory
open scoped ModuleTop RepNotation TensorProduct
variable {R G:Type} [CommRing R] [Group G] [TopologicalSpace G]
 {X Y:CRep R G}
variable [TopologicalSpace R]
section Morphism
variable [IsModuleTopology R X] [ContinuousSMul R Y]
abbrev Hom.ofModuleTopology (f:X →ₗ[R] Y)
  (h : ∀ g x,f (X.ρ g x)=Y.ρ g (f x)):X ⟶ Y:=
 ⟨f,h,IsModuleTopology.continuous_of_linearMap f⟩
end Morphism
section Twist
variable (χ:G →ₜ* R) (X Y) [ContinuousSMul R X] [ContinuousSMul R Y]
variable {X Y}
end Twist
variable [IsTopologicalRing R]
abbrev ofModuleTopology {M:Type} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [Module.Finite R M] [IsModuleTopology R M]
  (ρ:Representation R G M) (h : ∀ x:M,Continuous (fun g => ρ g x)):
  CRep R G:=
 letI:=IsModuleTopology.isTopologicalAddGroup R M
 of ρ (IsModuleTopology.continuous_family ρ h)
variable [Module.Finite R X] [IsModuleTopology R X]
 [Module.Finite R Y] [IsModuleTopology R Y]
section Tensor
variable (X Y)
variable {X Y} {X' Y':CRep R G} [Module.Finite R X'] [IsModuleTopology R X']
 [Module.Finite R Y'] [IsModuleTopology R Y']
end Tensor
section BaseChange
variable (S:Type) [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
 [Algebra R S] [ContinuousSMul R S]
 (X)
abbrev baseChange:CRep S G:=
 ofModuleTopology (X.ρ.baseChange S) (fun t => by
  induction t with
  | tmul s x =>
    change Continuous (fun g => s ⊗ₜ[R] X.ρ g x)
    exact Continuous.tmul R continuous_const (continuous_ρ continuous_id' continuous_const)
  | add a b ha hb => simp only [map_add]; exact ha.add hb)
variable {X}
abbrev Hom.baseChange (f:X ⟶ Y):X.baseChange S ⟶ Y.baseChange S:=
 Hom.ofModuleTopology (f.hom.baseChange S) (fun g t => by
  change (f.hom.baseChange S) ((X.ρ.baseChange S) g t) =
   (Y.ρ.baseChange S) g ((f.hom.baseChange S) t)
  change S ⊗[R] X at t
  induction t with
  | tmul s x =>
    simp only [Representation.baseChange_tmul,LinearMap.baseChange_tmul,f.comm]
  | add a b ha hb => simp only [map_add,ha,hb])
end BaseChange
section Dual
variable [IsTopologicalGroup G] (X Y) [Module.Free R X]
variable {X Y} [Module.Free R Y]
end Dual
end CurveBSD.BSD.Common.CRep
end
end
