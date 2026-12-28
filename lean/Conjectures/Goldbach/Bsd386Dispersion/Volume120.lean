import Conjectures.Goldbach.Bsd386Dispersion.Volume104
import Conjectures.Goldbach.Bsd386Dispersion.Volume119
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
open Filter
open CategoryTheory MeasureTheory
namespace CurveBSD.BSD.P2
namespace Wild
open CategoryTheory CategoryTheory H Realm Tape
open MeasureTheory MeasureTheory Filter Topology Set Displacement
open scoped ENNReal Pointwise
universe u
variable {F:Level} {A:Arith.{u}} [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection]
namespace Light
variable {T} {C:Casting} (R:Light T C)
lemma show_sum (s:Finset (Place F)) (a:Place F → ℝ):
  R.Shows (∑ w∈s,a w•coin A F w) (fun ω => ∑ w∈s,a w*C.e F w ω):=by
 classical
 induction s using Finset.induction with
 | empty => simpa using R.zero
 | insert w s h ih =>
   simpa [h] using ((R.show_e F w).smul (a w)).add ih
private lemma distinct {v w:Place F} {ω} (h:0<C.e F w ω) (ne:v≠w):
  C.e F v ω=0:=
 (C.e_nonneg ..).antisymm' (not_lt.mp fun k => (lt_min k h).ne' (C.e_disjoint ne ω))
lemma one_place (lit:C.Literal) (w:Place F):
  ∀ᵐ ω ∂C.P,0<C.e F w ω →
   C.xi F ω=ENNReal.ofReal (C.e F w ω)•gamma F w:=by
 filter_upwards [lit F] with ω e h
 rw [e]
 ext s i
 rw [Measure.sum_apply _ i,tsum_eq_single w (fun v ne => by simp [distinct h ne])]
end Light
def TrueLight:Prop := ∃ C:Casting,Nonempty (Light T C)∧C.Literal
namespace TrueLight
variable {T} {f:F.Time → ℝ}
variable (l:TrueLight T)
include l
lemma depth_literal (i:Integrable f (gammaTotal F)) (nn:0≤f):
  HasSum (fun w => (∫ x,f x ∂gamma F w)•coin A F w) (depth T f):=by
 obtain ⟨C,⟨R⟩,lit⟩:=l
 let a w := ∫ x,f x ∂gamma F w
 have le (s:Finset (Place F)) : ∑ w∈s,a w•coin A F w≤depth T f:=by
  apply ((R.show_sum s a).order (R.show_depth i)).mpr
  filter_upwards [ae_all_iff.mpr fun w:s => Light.one_place lit w.val] with ω h
  by_cases ex : ∃ w∈s,0<C.e F w ω
  · obtain ⟨w,ws,pos⟩:=ex
    rw [Finset.sum_eq_single_of_mem w ws (fun v _ ne => by simp [Light.distinct pos ne]),
     h ⟨w,ws⟩ pos,integral_smul_measure,ENNReal.toReal_ofReal pos.le,smul_eq_mul,mul_comm]
  have z w (ws:w∈s):C.e F w ω=0:=(C.e_nonneg ..).antisymm'
   (not_lt.mp fun k => ex ⟨w,ws,k⟩)
  rw [Finset.sum_eq_zero fun w ws => by simp [z w ws]]
  exact integral_nonneg nn
 have e:=(R.show_depth i).cost_eq.trans (C.integral_xi i)
 apply tendsto_iff_dist_tendsto_zero.mpr
 have t:=(hasSum_integral_gammaTotal F i).const_sub (∫ x,f x ∂gammaTotal F)
 rw [sub_self] at t
 refine t.congr fun s => ?_
 rw [dist_eq_norm_sub,norm_sub_rev,norm_eq_cost (sub_nonneg.mpr (le s))]
 simp [a,e,cost_coin,mul_comm]
lemma finite_depth (h:High f):
  ∃ s:Finset (Place F),(∀ w∉s,(∫ x,f x ∂gamma F w)=0) ∧
   depth T f = ∑ w∈s,(∫ x,f x ∂gamma F w)•coin A F w:=by
 classical
 let fin:{w | ¬ f =ᵐ[gamma F w] 0}.Finite:=eventually_ae_gamma_eq_zero F h.good.1
 have z w (hw:w∉fin.toFinset):(∫ x,f x ∂gamma F w)=0:=
  integral_eq_zero_of_ae (by simpa using hw)
 exact ⟨_,z,(l.depth_literal h.integrable h.nonneg).unique
  (hasSum_sum_of_ne_finset_zero fun w hw => by simp [z w hw])⟩
lemma meet (h:High f) (w:Place F) (n:ℝ):
  depth T f⊓n•coin A F w=min (∫ x,f x ∂gamma F w) n•coin A F w:=by
 obtain ⟨s,z,e⟩:=l.finite_depth h
 obtain ⟨C,⟨R⟩,-⟩:=l
 let a v := ∫ x,f x ∂gamma F v
 rw [e]
 apply (((R.show_sum s a).inf ((R.show_e F w).smul n)).eq ((R.show_e F w).smul _)).mpr
 refine .of_forall fun ω => ?_
 dsimp only
 rcases (C.e_nonneg F w ω).eq_or_lt with eq|pos
 · rw [← eq,mul_zero,mul_zero]
   exact min_eq_right (Finset.sum_nonneg fun v _ =>
    mul_nonneg (integral_nonneg h.nonneg) (C.e_nonneg ..))
 rw [Finset.sum_eq_single w (fun v _ ne => by simp [Light.distinct pos ne])
  (fun ws => by simp [a,z w ws])]
 exact (monotone_mul_right_of_nonneg pos.le).map_min.symm
lemma selects (w:Place F):
  Selects T (coin A F w) (ENNReal.ofReal (F.mass w)•gamma F w):=by
 refine ⟨coin_nonneg ..,
  Measure.le_sum (fun v => ENNReal.ofReal (F.mass v)•gamma F v) w,
  fun {f} h => tendsto_const_nhds.congr' ?_⟩
 filter_upwards [tendsto_natCast_atTop_atTop.eventually
  (eventually_ge_atTop (∫ x,f x ∂gamma F w))] with n hn
 rw [integral_smul_measure,ENNReal.toReal_ofReal (F.mass_pos w).le,
  ← Nat.cast_smul_eq_nsmul ℝ,l.meet h,min_eq_left hn,map_smul,cost_coin,
  smul_eq_mul,smul_eq_mul,mul_comm]
open Rx
end TrueLight
open Rx
variable {D P Q R S:Rx} {d p q:Profile} {U V:Pole}
variable {w:ℝ} (v:Place F)
def err (w:ℝ) (D P Q:Rx):ℝ:=
 T.placeLen w D P Q v-P.localContact Q v
omit [H.Good A] [T.Good] [T.Detection] in
lemma err_symm (h:Square F w D P Q):
  err T v w D P Q=err T v w D Q P:=by
 rw [err,err,placeLen_comm,localContact_comm h.left h.right h.apart]
lemma err_add (h:Square F w D (P+R) Q) (hp:P.Reg F) (hr:R.Reg F):
  err T v w D (P+R) Q=err T v w D P Q+err T v w (D+P) R Q:=by
 unfold err
 rw [h.len_add T hp hr,localContact_add_left hp hr h.right h.apart]; ring
lemma err_right (h:Square F w D P (Q+R)) (hq:Q.Reg F) (hr:R.Reg F):
  err T v w D P (Q+R)=err T v w D P Q+err T v w (D+Q) P R:=by
 rw [err_symm T v h,err_add T v h.symm hq hr,
  err_symm T v (h.symm.first hq hr),err_symm T v (h.symm.second hq hr)]
lemma err_four (h:Square F w D (P+R) (Q+S))
  (a:P.Reg F) (b:R.Reg F) (c:Q.Reg F) (e:S.Reg F):
  err T v w D (P+R) (Q+S) =
   err T v w D P Q+err T v w (D+Q) P S +
   (err T v w (D+P) R Q+err T v w (D+P+Q) R S):=by
 rw [err_add T v h a b,err_right T v (h.first a b) c e,
  err_right T v (h.second a b) c e]
lemma err_alternate (h:Square F w D (P+R) (Q+S))
  (a:P.Reg F) (b:R.Reg F) (c:Q.Reg F) (e:S.Reg F):
  err T v w (D+P+Q) R S =
   err T v w D (P+R) (Q+S)-err T v w D P (Q+S) -
   err T v w D (P+R) Q+err T v w D P Q:=by
 rw [err_four T v h a b c e,err_right T v (h.first a b) c e,
  err_add T v (h.symm.first c e).symm a b]
 ring
lemma err_pins (h:Square F w D (ofX U) (ofX V)):
  err T v w D (ofX U) (ofX V)=0:=by
 have z:=le_antisymm ((h.len_le T v).trans_eq (by simp)) (placeLen_nonneg ..)
 simp [err,z,localContact_pin]
lemma err_both (h:Square F w (ofSeam d) (ofSeam p) (ofX U)):
  err T v w (ofSeam d) (ofSeam p) (ofX U)=0:=
 sub_eq_zero.mpr (pin_length T h v)
lemma err_seams (l:TrueLight T) (h:Square F w (ofSeam d) (ofSeam p) (ofSeam q)):
  err T v w (ofSeam d) (ofSeam p) (ofSeam q)=0:=by
 rw [err, ← event_coin T h,(l.selects v).formula h,localContact_seam,
  bill,seamContact, ← integral_const_mul]
 refine sub_eq_zero.mpr (integral_congr_ae (.of_forall fun x => ?_))
 simp only [pred,view,potential,integral_smul_measure,integral_mul_const,
  ENNReal.toReal_ofReal (F.mass_pos v).le,smul_eq_mul]
 ring
lemma pieces (h:P.Reg F):
  ∃ p U,P=ofSeam p+ofX U∧(ofSeam p).Reg F∧(ofX U).Reg F:=
 ⟨_,_,by apply Rx.ext <;> simp [h.y],.ofSeam h.reg,.ofX h.x h.pin h.level.x⟩
lemma err_mix (l:TrueLight T) (h:Square F w (ofSeam d) P Q):
  err T v w (ofSeam d) P Q=0:=by
 obtain ⟨p,U,rfl,a,b⟩:=pieces h.left
 obtain ⟨q,V,rfl,c,e⟩:=pieces h.right
 have x:=(h.first a b).symm
 have y:=(h.second a b).symm
 have k:=(x.second c e).symm
 have t:=(y.first c e)
 rw [err_four T v h a b c e,err_seams T v l (x.first c e).symm,
  err_pins T v (y.second c e).symm,err_symm T v t.symm]
 rw [← ofSeam_add] at k t
 rw [← ofSeam_add,← ofSeam_add,err_both T v k,err_both T v t]
 ring
lemma partition (h:Square F w D P Q):
  ∃ d R S,D=ofSeam d+R+S∧R.Reg F∧S.Reg F ∧
   Square F w (ofSeam d) (R+P) (S+Q):=by
 classical
 let u:=Pole.map₂ (fun p x => if p=0 then 0 else x) (by simp) P.x D.x
 let t:=Pole.map₂ (fun p x => if p=0 then x else 0) (by simp) P.x D.x
 have hp:=h.left
 have hd:=h.prior
 have a:(ofX u).Reg F := .ofX
  (fun x => by simp only [u,Pole.map₂_apply]; split; exact le_rfl; exact hd.x x)
  (hp.pin.map₂ hd.pin _ _) (hp.level.x.map₂ hd.level.x _ _)
 have b:(ofX t).Reg F := .ofX
  (fun x => by simp only [t,Pole.map₂_apply]; split; exact hd.x x; exact le_rfl)
  (hp.pin.map₂ hd.pin _ _) (hp.level.x.map₂ hd.level.x _ _)
 have e:D=ofSeam D.seam+ofX u+ofX t:=by
  apply Rx.ext <;> simp [hd.y]
  apply Pole.ext; intro x
  by_cases g:P.x x=0 <;> simp [u,t,g]
 refine ⟨_,_,_,e,a,b,.ofSeam hd.reg,a.add hp,b.add h.right,?_,?_⟩
 · refine le_antisymm ?_ (le_inf (a.add hp).nonneg (b.add h.right).nonneg)
   refine ⟨?_,?_,?_⟩
   · change (0+P.seam)⊓(0+Q.seam)≤0
     simpa using (congrArg Rx.seam h.apart).le
   · intro x
     change min (u x+P.x x) (t x+Q.x x)≤0
     have z:min (P.x x) (Q.x x)=0:=congrArg (fun r => r.x x) h.apart
     by_cases g:P.x x=0
     · simp [u,g]
     · have:Q.x x=0:=by
        rcases min_choice (P.x x) (Q.x x) with c|c
        · exact False.elim (g (c.symm.trans z))
        · exact c.symm.trans z
       simp [t,g,this]
   · change (0+P.y)⊓(0+Q.y)≤0
     simpa using (congrArg Rx.y h.apart).le
 · rw [← add_assoc,← add_assoc,add_right_comm _ P,← e]
   exact h.wide
lemma length (l:TrueLight T) (h:Square F w D P Q):
  T.placeLen w D P Q v=P.localContact Q v:=by
 obtain ⟨d,R,S,rfl,a,b,k⟩:=partition h
 have hp:=h.left
 have hq:=h.right
 refine sub_eq_zero.mp (show err T v w _ _ _=0 from ?_)
 rw [err_alternate T v k a hp b hq,err_mix T v l k,err_mix T v l (k.first a hp),
  err_mix T v l (k.symm.first b hq).symm,err_mix T v l ((k.first a hp).symm.first b hq).symm]
 ring
variable {X Y:Strip F} {h k:ℝ}
lemma box (hp:Cap F p h) (hq:Cap F q k)
  (x:On p X.set) (y:On q Y.set) (xy:Disjoint X.set Y.set):
  ∃ f:F.Time → ℝ,High f∧Cover T F p q (depth T f) ∧
   ∀ v,(∫ x,f x ∂gamma F v) =
    (h+k)*Real.exp X.b*(gamma F v).real (X.set⁻¹*Y.set):=by
 have g:=Good.strip ((X.one_notMem_inv_mul Y).mpr xy)
 rw [Strip.set_mul,Strip.set_inv] at g
 have nn:=g.high (mul_nonneg (add_nonneg hp.nn hq.nn) (Real.exp_pos X.b).le)
 refine ⟨_,nn,depth_upper T nn hp hq.reg X.compact x (fun _ ha => ha.1.2) ?_,fun v => ?_⟩
 · intro a ha b hb
   rw [indicator_of_mem (mul_mem_mul (inv_mem_inv.mpr ha) (y hb.ne'))]
   exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (hq.bound b)) (Real.exp_pos _).le
 · rw [integral_indicator g.meas,setIntegral_const,smul_eq_mul,mul_comm]
lemma tile (l:TrueLight T)
  {d p q:Profile} {X Y:Strip F} {h k:ℝ} {V:Pole}
  (hd:d.Regular F) (hp:p.Regular F) (hq:q.Regular F)
  (hX : ∀ t,p.down F t≠0 → t∈X.set)
  (hY : ∀ t,q.down F t≠0 → t∈Y.set)
  (hh : ∀ t,p.down F t≤h) (hk : ∀ t,q.down F t≤k)
  (hXY:Disjoint X.set Y.set)
  (hV:0≤V) (pV:V.IsPin) (lV:V.AtLevel F)
  (rate : ∀ v,(h+k)*Real.exp X.b*(gamma F v).real (X.set⁻¹*Y.set)≤V.down F v)
  (hw:(d+p+q).mu<w):
  (A.depth V).onSub (sat (T.kernel w d)) ≤
   sat (T.kernel w (d+p))⊔sat (T.kernel w (d+q)):=by
 obtain ⟨f,g,c,m⟩:=box T ⟨hp,hh⟩ ⟨hq,hk⟩ hX hY hXY
 have le:depth T f≤paper A V:=by
  obtain ⟨s,-,e⟩:=l.finite_depth g
  rw [e]
  exact sum_coin_le_paper _ _ _ hV lV (fun v _ => (m v).trans_le (rate v))
 have h:=(slide_anti _ le).trans (c hd hw)
 rwa [K_kernel,K_kernel,K_kernel,paper_orig hV pV,← orig_sup,orig_le] at h
end Wild
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open Set MeasureTheory Filter
open scoped Pointwise ENNReal
variable {F:Level} {I J Y Z:Type} [Fintype Y] [Fintype Z]
variable {S:Sides F I Y} {T:Sides F J Z}
variable {bad:Finset Nat.Primes} {R L X C W H δ:ℝ}
structure Scene (S:Sides F I Y) (T:Sides F J Z) (bad:Finset Nat.Primes)
  (R L X C W H δ:ℝ):Prop where
 g:Geom S T R L X C
 b:Budget R L X C W H δ
 energy : ∀ c:TimeCell,c.F=F → c.dur∈Icc (1/X^C) (1/X^6) →
  c.openProfile.energy≤W*exp c.b*c.mass
 card:bad.card ≤ √L
 unram : ∀ q,q∉bad → F.Unram q
 noArch : ∀ q,q∉bad → size q≤C*L → ∀ g:F.G,
  IsConj (F.res (ratPlace q).arithFrob) g → g^2≠1
namespace Cell
def strip (y:Cell F):Strip F:=⟨y.a,y.b,y.g,y.lt.le⟩
def region (y:Cell F):={x:F.Time | x.t∈y.core∧x.g=y.g}
lemma region_subset (y:Cell F):y.region⊆y.strip.set:=
 fun _ hx => ⟨y.sub hx.1,hx.2⟩
lemma Apart.disjoint {y z:Cell F} (h:y.Apart z):Disjoint y.region z.region:=
 Set.disjoint_left.mpr fun _ hy hz =>
  Set.disjoint_left.mp (h (hy.2.symm.trans hz.2)) hy.1 hz.1
end Cell
def Apart (P Q:Profile):Prop := ∀ x,P x*Q x=0
namespace Apart
variable {P Q:Profile} (h:Apart P Q)
include h
lemma ae : ∀ᵐ x,P x*Q x=0:=Eventually.of_forall h
lemma smul_left (a:ℝ):Apart (a•P) Q:=by
 intro x
 rw [Profile.smul_apply,mul_assoc,h,mul_zero]
lemma smul_right (a:ℝ):Apart P (a•Q):=by
 intro x
 rw [Profile.smul_apply,mul_left_comm,h,mul_zero]
omit h in
lemma sum_right {ι:Type} {q:ι → Profile} {t:Finset ι} (h : ∀ i∈t,Apart P (q i)):
  Apart P (∑ i∈t,q i):=by
 intro x
 rw [Profile.sum_apply,Finset.mul_sum]
 exact Finset.sum_eq_zero fun i hi => h i hi x
end Apart
namespace Sides
variable (S)
def P (y:I×Y):Profile:=S.ρ y•(S.cell y).tc.openProfile
def Q (y:I×Y):Profile:=(S.cell y).tc.reflect.openProfile.transpose
def sink (H:ℝ) (y:I×Y):Profile:=(H*S.ρ y)•S.Q y
private lemma regular (c:TimeCell):Profile.Regular c.F c.openProfile:=
 ⟨⟨⟨c.openProfile_nonneg,c.compact_openProfile⟩,c.lowerSemicontinuous_openProfile⟩,
  c.bv_openProfile,c.atLevel_openProfile⟩
lemma regP (y):Profile.Regular F (S.P y):=
 (regular (S.cell y).tc).smul (S.pos y).le
lemma regQ (y):Profile.Regular F (S.Q y):=
 (regular (S.cell y).tc.reflect).transpose
lemma muP (y):(S.P y).mu=S.mass y:=by
 rw [P,Profile.mu_smul,TimeCell.mu_openProfile]; rfl
lemma nuQ (y):(S.Q y).nu=(S.cell y).vol:=by
 rw [Q,Profile.nu_transpose,TimeCell.mu_openProfile,TimeCell.reflect_mass]; rfl
variable {y:I×Y}
lemma P_eq {x} (hx:F.resTime x∈(S.cell y).region):S.P y x=S.ρ y:=by
 rw [P,Profile.smul_apply,TimeCell.openProfile_apply_of_mem,mul_one]
 rw [TimeCell.interior_set]
 exact hx
lemma memP {x} (hx:S.P y x≠0):F.resTime x∈(S.cell y).region:=by
 rw [P,Profile.smul_apply,TimeCell.openProfile_apply,TimeCell.interior_set] at hx
 have:=mem_of_indicator_ne_zero (right_ne_zero_of_mul hx)
 exact this
lemma memQ {x} (hx:S.Q y x≠0):F.resTime x∈(S.cell y).region:=by
 rw [Q,TimeCell.reflect_openProfile_transpose_apply,TimeCell.openProfile_apply,
  TimeCell.interior_set] at hx
 have:=mem_of_indicator_ne_zero (right_ne_zero_of_mul hx)
 exact this
lemma apartP (i):Pairwise fun y y' => Apart (S.P (i,y)) (S.P (i,y')):=by
 intro y y' h x
 by_contra hn
 exact Set.disjoint_left.mp (S.apart i _ _ h).disjoint
  (S.memP (left_ne_zero_of_mul hn)) (S.memP (right_ne_zero_of_mul hn))
lemma apartQ (i):Pairwise fun y y' => Apart (S.Q (i,y)) (S.Q (i,y')):=by
 intro y y' h x
 by_contra hn
 exact Set.disjoint_left.mp (S.apart i _ _ h).disjoint
  (S.memQ (left_ne_zero_of_mul hn)) (S.memQ (right_ne_zero_of_mul hn))
lemma downP_mem {x} (hx:(S.P y).down F x≠0):x∈(S.cell y).region:=by
 simpa only [Level.resTime_liftTime] using S.memP hx
lemma downQ_mem {x} (hx:(S.Q y).down F x≠0):x∈(S.cell y).region:=by
 simpa only [Level.resTime_liftTime] using S.memQ hx
lemma downP_eq {x} (hx:x∈(S.cell y).region):
  (S.P y).down F x=S.ρ y:=
 S.P_eq (by simpa only [Level.resTime_liftTime] using hx)
lemma downQ_eq {x} (hx:x∈(S.cell y).region):
  (S.Q y).down F x=x.R⁻¹:=by
 rw [Profile.down,Q,TimeCell.reflect_openProfile_transpose_apply,
  TimeCell.openProfile_apply_of_mem,mul_one,Level.liftTime_R]
 rw [TimeCell.interior_set]
 change F.resTime (F.liftTime x)∈(S.cell y).region
 simpa only [Level.resTime_liftTime] using hx
end Sides
namespace Scene
variable (s:Scene S T bad R L X C W H δ)
include s
lemma apart (y z):Apart (S.P y) (T.Q z):=by
 intro x
 by_contra hx
 obtain ⟨hy,_⟩:=S.memP (left_ne_zero_of_mul hx)
 obtain ⟨hz,_⟩:=T.memQ (right_ne_zero_of_mul hx)
 exact (s.g.lt y z).not_ge (hz.1.trans hy.2).le
lemma nuP (y):(S.P y).nu≤2*S.mass y:=by
 refine (Profile.nu_le_of_support (T:=(S.cell y).b) (S.regP y).nonneg
  (fun _ hx => (S.memP hx).1.2.le)).trans ?_
 rw [S.muP]
 exact mul_le_mul_of_nonneg_right (s.g.src_exp (right_mem_Icc.mpr (S.cell y).lt.le)) (S.mass_pos y).le
lemma muQ (z):(T.Q z).mu≤(C/L)*(T.cell z).vol:=by
 refine (Profile.mu_le_of_support (T:=(T.cell z).a) (T.regQ z).nonneg
  (fun _ hx => (T.memQ hx).1.1.le)).trans ?_
 rw [T.nuQ]
 exact mul_le_mul_of_nonneg_right
  (s.g.snk_exp (left_mem_Icc.mpr (T.cell z).lt.le)) (T.cell z).vol_pos.le
lemma energyP (y) : (S.P y).energy ≤ s.b.S * S.mass y := by
 have hy:=S.pos y
 have hw:=s.b.w0
 have hm:=S.mass_pos y
 rw [Sides.P,Profile.energy_smul]
 calc
  _≤S.ρ y^2*(W*exp (S.cell y).b*(S.cell y).vol):=
   mul_le_mul_of_nonneg_left (s.energy (S.cell y).tc rfl (s.g.fine_src y)) (sq_nonneg _)
  _=W*S.ρ y*exp (S.cell y).b*S.mass y:=by unfold Sides.mass; ring
  _≤W*(C*R)*2*S.mass y:=by
   have:=s.b.c0
   have:=s.b.r0
   gcongr
   · exact s.g.rho_src y
   · exact s.g.src_exp (right_mem_Icc.mpr (S.cell y).lt.le)
  _≤_:=mul_le_mul_of_nonneg_right s.b.s2 hm.le
lemma energyQ (z):(T.Q z).energy≤W*(C/L)*(T.cell z).vol:=by
 rw [Sides.Q,Profile.energy_transpose]
 refine (s.energy _ rfl (by rw [TimeCell.reflect_dur]; exact s.g.fine_snk z)).trans ?_
 rw [TimeCell.reflect_mass]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
  (s.g.snk_exp (left_mem_Icc.mpr (T.cell z).lt.le)) s.b.w0.le) (T.cell z).vol_pos.le
lemma energyQ_sum (j) {v:Z → ℝ}
  (hv : ∑ z,v z^2*(T.cell (j,z)).vol≤C):
  ∑ z, (v z • T.Q (j,z)).energy ≤ s.b.T := by
 calc
  _ ≤ ∑ z,W*(C/L)*(v z^2*(T.cell (j,z)).vol):=by
   refine Finset.sum_le_sum fun z _ => ?_
   rw [Profile.energy_smul,mul_left_comm _ (v z^2)]
   exact mul_le_mul_of_nonneg_left (s.energyQ _) (sq_nonneg _)
  _≤_:=by
   rw [← Finset.mul_sum]
   exact (mul_le_mul_of_nonneg_left hv
    (mul_pos s.b.w0 (div_pos s.b.c0 s.b.l0)).le).trans s.b.t2
lemma sink_energy_sum (j) : ∑ z,(T.sink H (j,z)).energy≤H^2*s.b.T:=by
 simp only [Sides.sink,mul_smul,Profile.energy_smul (a:=H), ← Finset.mul_sum]
 exact mul_le_mul_of_nonneg_left
  (s.energyQ_sum j (v:=fun z => T.ρ (j,z)) (s.g.rho_sq j)) (sq_nonneg _)
end Scene
end CurveBSD.BSD.P7.Graph
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Sync
open H2 Approx Row CAT
open Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [BSD.Places F]
instance (σ:Scale) {v:FPlace F} (z:Site v):
  (stage σ z).geo.Geo where
 complete _:=inferInstance
 cat _:=cat0
instance (σ:Scale) {v:FPlace F} (z:Site v):
  (stage σ z).geo.Factor where
 eq x x' y y':=by rw [cross,Stage.dist_ten_sq]; ring
structure Stock (F:Type) [Field F] [NumberField F] [BSD.Places F] where
 σ:Scale
 s:Finset (FPlace F)
 hs:s.Nonempty
namespace Stock
variable (D:Stock F) {A B C:G F}
abbrev Spot := ↥D.s
instance:Nonempty D.Spot:=D.hs.to_subtype
abbrev Rules := ∀ v:D.Spot,Ash (Sample v.val)
abbrev I:=ℕ×D.Rules
abbrev Ω:=(v:D.Spot)×Sample v.val
def quadrature:Ultrafilter D.Rules:=
 (Ash.approx_ultra (fun v:D.Spot => sampleMean v.val)).choose
def u:Ultrafilter D.I:=D.σ.u.bind fun n => D.quadrature.map (Prod.mk n)
lemma fst_lim:Tendsto (fun i:D.I => i.1) D.u D.σ.f:=fun s h => by
 show ∀ᶠ n in D.σ.f, ∀ᶠ _ in D.quadrature.toFilter,n∈s
 filter_upwards [h] with n hn using .of_forall fun _ => hn
lemma rule_close (v:D.Spot) (f:ℕ → Sample v.val → ℝ)
  (h : ∀ᶠ n in D.σ.f,Dom (f n)):
  Tendsto (fun i:D.I => sampleMean v.val (f i.1)-i.2 v (f i.1)) D.u (𝓝 0):=by
 intro s hs
 show ∀ᶠ n in D.σ.f, ∀ᶠ r in D.quadrature.toFilter,sampleMean v.val (f n)-r v (f n)∈s
 filter_upwards [h] with n hn
 have l:=(Ash.approx_ultra (fun v:D.Spot => sampleMean v.val)).choose_spec v hn
 exact (l.const_sub _).eventually (eventually_mem_set.mpr (by simpa using hs))
abbrev pot:Bowl (G F) where
 I:=D.I
 Ω:=D.Ω
 u:=D.u
 X i w:=(stage D.σ (Site.mk i.1 w.2)).geo
def water := ∑ v∈D.s,wf v
lemma water_pos:0<D.water:=Finset.sum_pos (fun _ _ => wf_pos _) D.hs
lemma sum_wf : ∑ v:D.Spot,wf v.val=D.water:=
 Finset.sum_attach ..
def portion (v:D.Spot):=wf v.val/D.water
lemma portion_pos (v):0<D.portion v:=div_pos (wf_pos _) D.water_pos
lemma portion_sum : ∑ v,D.portion v=1:=by
 unfold portion
 rw [← Finset.sum_div,D.sum_wf,div_self D.water_pos.ne']
def drop (v:D.Spot):D.pot.Ink:=
 fun i => (i.2 v).map (fun r => (⟨v,r⟩:D.Ω))
def broth:D.pot.Ink:=
 fun i => Ash.blend (fun v => D.drop v i) D.portion D.portion_pos D.portion_sum
lemma broth_eq (i) (f):D.water*D.broth i f =
  ∑ v:D.Spot,wf v.val*D.drop v i f:=by
 rw [broth,Ash.blend_apply,Finset.mul_sum]
 exact Finset.sum_congr rfl fun _ _ => by
  rw [← mul_assoc,portion,mul_div_cancel₀ _ D.water_pos.ne']
lemma drop_support {v:D.Spot} {i} {w} (h:w∈(D.drop v i).support):
  ∃ r,(⟨v,r⟩:D.Ω)=w:=Ash.map_support _ _ h
abbrev soup:=D.pot.mixSpace D.broth
abbrev Color:=D.pot.Shade D.broth
abbrev spot (v:D.Spot):D.Color where
 ink:=D.drop v
 sub:=⟨_,fun i => Ash.blend_under (fun v => D.drop v i) _ D.portion_pos D.portion_sum v⟩
abbrev Note (A:G F) := ∀ v:D.Spot, ∀ z:Site v.val,(stage D.σ z).geo.pt A
variable {D} {m:D.pot.Ink}
def tune (x:D.Note A):D.pot.Choir A:=
 fun i w => x w.1 ⟨i.1,w.2⟩
def Safe (x:D.Note A):=
 ∃ c:ℝ, ∀ᶠ n in D.σ.f, ∀ v r,dist (x v ⟨n,r⟩) 0≤c
def Has (a:(D.pot.mixSpace m).pt A) (x:D.Note A):=Bowl.Sung a (tune x)
def cook (D:Stock F) (m) (x:D.Note A):=D.pot.blend m (tune x)
variable {x x':D.Note A} {y:D.Note B}
 {a a':(D.pot.mixSpace m).pt A} {b:(D.pot.mixSpace m).pt B}
lemma Safe.has (h:Safe x) (m):Has (D.cook m x) x:=by
 obtain ⟨c,h⟩:=h
 apply Bowl.sung_of_bound (c:=c^2)
 filter_upwards [D.fst_lim.eventually h] with i hi
 refine Ash.le _ fun w => ?_
 rw [dist_comm]
 exact pow_le_pow_left₀ dist_nonneg (hi _ _) _
lemma has_zero:Has (0:(D.pot.mixSpace m).pt A) (fun _ _ => 0):=Bowl.sung_zero
lemma Has.color {a:D.soup.pt A} (h:Has a x) (s:D.Color):
  Has (s.project.map a) x:=Bowl.Sung.project h s
namespace Has
variable (h:Has a x)
include h
lemma sung:Bowl.Sung a (tune x):=h
lemma unique (k:Has a' x):a=a':=h.sung.unique k
lemma eq_of_ae (k:Has a' x')
  (e : ∀ᶠ n in D.σ.f, ∀ v r,x v ⟨n,r⟩=x' v ⟨n,r⟩):a=a':=
 h.sung.eq_of_ae k.sung ((D.fst_lim.eventually e).mono fun _ g _ _ => g _ _)
lemma dist_eq (k:Has a' x') {d:ℝ}
  (e : ∀ᶠ n in D.σ.f, ∀ v r,dist (x v ⟨n,r⟩) (x' v ⟨n,r⟩)=d):
  dist a a'=d:=by
 have hd:0≤d:=by
  obtain ⟨_,g⟩:=e.exists
  rw [← g (Classical.arbitrary _) (Classical.arbitrary _)]
  exact dist_nonneg
 apply (sq_eq_sq₀ dist_nonneg hd).mp
 refine tendsto_nhds_unique_of_eventuallyEq (h.sung.dist_lim k.sung) tendsto_const_nhds ?_
 filter_upwards [D.fst_lim.eventually e] with i hi
 simp [tune,show ∀ v r,_ from fun v r => hi v r]
lemma dist_le (k:Has a' x') {d:ℝ} (hd:0≤d)
  (e : ∀ᶠ n in D.σ.f, ∀ v r,dist (x v ⟨n,r⟩) (x' v ⟨n,r⟩)≤d):
  dist a a'≤d:=by
 refine le_of_sq_le_sq (le_of_tendsto (h.sung.dist_lim k.sung) ?_) hd
 filter_upwards [D.fst_lim.eventually e] with i hi
 exact Ash.le _ fun _ => pow_le_pow_left₀ dist_nonneg (hi _ _) _
lemma vol_eq {d:ℝ}
  (e : ∀ᶠ n in D.σ.f, ∀ v r,vol (x v ⟨n,r⟩)=d):vol a=d:=by
 refine tendsto_nhds_unique_of_eventuallyEq h.sung.vol_lim tendsto_const_nhds ?_
 filter_upwards [D.fst_lim.eventually e] with i hi
 simp [tune,show ∀ v r,_ from fun v r => hi v r]
lemma act (e:A ≅ B):Has ((BSD.H2.Device.act _ e a)) (fun v z => (BSD.H2.Device.act _ e (x v z))):=h.sung.act e
lemma ten (k:Has b y):Has ((BSD.H2.Device.ten _ a b)) (fun v z => (BSD.H2.Device.ten _ (x v z) (y v z))):=h.sung.ten k.sung
lemma blk (k:Has b y) (s:SumFrame A B C):
  Has (BSD.H2.Raw.blk _ s a b) (fun v z => (BSD.H2.Raw.blk _ s (x v z) (y v z))):=h.sung.blk k.sung s
lemma shift (t):Has (shift t a) (fun v z => shift t (x v z)):=h.sung.shift t
lemma crop (k:Has a' x') (t):
  Has (crop a t a') (fun v z => crop (x v z) t (x' v z)):=h.sung.crop k.sung t
end Has
abbrev Path (D:Stock F) (A:G F):=Trail D.σ D.s A
def stop (D:Stock F) (x:D.Path A) (t:ℝ):D.Note A:=fun v z => x v z t
def route (D:Stock F) (m) (x:D.Path A) (t:ℝ):=D.cook m (D.stop x t)
structure Stem (D:Stock F) (x:D.Path A):Prop where
 one:Safe (D.stop x 1)
 rays : ∀ᶠ n in D.σ.f, ∀ v r,x v ⟨n,r⟩ 0=0 ∧
  Ray (x v ⟨n,r⟩) (dist (x v ⟨n,r⟩ 1) 0)
 tight (t):0≤t → ∀ ε>0, ∃ c:ℝ,0≤c ∧ ∀ᶠ n in D.σ.f, ∀ v r,
  dist (crop 0 c (x v ⟨n,r⟩ t)) (x v ⟨n,r⟩ t)≤ε
namespace Stem
variable {x:D.Path A} (h:D.Stem x)
include h
lemma safe {t} (ht:0≤t):Safe (D.stop x t):=by
 obtain ⟨c,hc⟩:=h.one
 refine ⟨t*c,?_⟩
 filter_upwards [h.rays,hc] with n g hn v r
 change dist (x v ⟨n,r⟩ t) 0≤_
 obtain ⟨e,k⟩:=g v r
 have:=k.dist_zero ht
 rw [e] at this
 rw [dist_comm,this]
 exact mul_le_mul_of_nonneg_left (hn v r) ht
lemma has (m) {t} (ht:0≤t):Has (D.route m x t) (D.stop x t):=
 (h.safe ht).has m
lemma zero (m):D.route m x 0=0:=
 (h.has m le_rfl).eq_of_ae has_zero (h.rays.mono fun _ g v r => (g v r).1)
lemma ray (m):Ray (D.route m x) (dist (D.route m x 1) 0):=by
 intro s t hs ht
 apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
 rw [mul_pow]
 refine tendsto_nhds_unique_of_eventuallyEq
  ((h.has m hs).sung.dist_lim (h.has m ht).sung)
  (((h.has m zero_le_one).sung.dist_lim has_zero.sung).const_mul _) ?_
 filter_upwards [D.fst_lim.eventually h.rays] with i g
 rw [← Ash.cmul]
 refine congrArg _ (funext fun w => ?_)
 simp only [tune,stop]
 rw [(g _ _).2 hs ht,mul_pow]
lemma near (m) {t} (ht:0≤t):Near 0 (D.route m x t):=by
 rw [Near,Metric.mem_closure_iff]
 intro ε hε
 obtain ⟨c,hc,g⟩:=h.tight t ht (ε/2) (half_pos hε)
 refine ⟨_,bound_crop 0 (D.route m x t) c,?_⟩
 rw [dist_comm]
 exact ((has_zero.crop (h.has m ht) c).dist_le (h.has m ht) (half_pos hε).le g).trans_lt (half_lt_self hε)
end Stem
end Stock
end CurveBSD.BSD.H.Sync
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Sync
open H2 Approx Row CAT
open Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [BSD.Places F]
section Fee
variable {X:Type*} [MetricSpace X] [Zero X] [CAT0 X] [CompleteSpace X]
 {x:ℝ → X} {p:ℝ} (h:Ray x p) (hz:x 0=0)
include h hz
def pre {X:Type*} [MetricSpace X] [Zero X] (x:ℝ → X) (y:X) (t:ℝ):=
 (2*t)⁻¹*(dist (x t) 0^2-dist (x t) y^2)
lemma pre_eq {t} (ht:0≤t) (y):pre x y t = -h.dir.q 0 y t:=by
 rw [pre,Direction.q,h.dir_speed,← hz,h.dir_flow ht,
   dist_comm _ (x 0),h.dist_zero ht,dist_comm y]
 ring
lemma pre_lim (y):Tendsto (pre x y) atTop (𝓝 (-h.dir.bus 0 y)):=
 (h.dir.q_lim 0 y).neg.congr' ((eventually_ge_atTop _).mono fun _ ht => (pre_eq h hz ht _).symm)
lemma fee_eq (y):fee x y = -h.dir.bus 0 y:=by
 refine ((pre_lim h hz y).congr' ?_).limUnder_eq
 exact .of_forall fun t => (div_eq_inv_mul ..).symm
lemma fee_abs (y) : |fee x y| ≤ p*dist y 0:=by
 rw [fee_eq h hz,abs_neg,dist_comm]
 simpa using h.dir.bus_abs 0 y
lemma pre_le {t} (ht:0<t) (y):pre x y t≤fee x y:=by
 rw [pre_eq h hz ht.le,fee_eq h hz]
 exact neg_le_neg (h.dir.bus_le_q _ _ ht)
lemma le_pre {t} (ht:0<t) (y):
  fee x y≤pre x y t+(2*t)⁻¹*dist y 0^2:=by
 rw [pre_eq h hz ht.le,fee_eq h hz,← div_eq_inv_mul]
 linarith only [h.dir.q_le 0 y ht]
end Fee
namespace Stock
variable {D:Stock F} {A:G F} {x y:D.Path A} {p:ℝ}
lemma of_gen (h:Gen x p):D.Stem x where
 one:=h.bounded
 rays:=h.straight.mono fun _ ⟨_,h⟩ v r => ⟨(h v r).1,(h v r).2.1⟩
 tight _ ht _ he:=h.tight ht he
def invoice (D:Stock F) (m:D.pot.Ink) (x y:D.Path A) (t:ℝ):=
 fee (D.route m x) (D.route m y t)
def bill (D:Stock F) (x y:D.Path A) (t:ℝ) (n:ℕ) (w:D.Ω):=
 fee (x w.1 ⟨n,w.2⟩) (y w.1 ⟨n,w.2⟩ t)
namespace Stem
variable (h:D.Stem x) (k:D.Stem y) (m:D.pot.Ink) {t:ℝ} (ht:0≤t)
def dir:=(h.ray m).dir
lemma dir_flow (ht:0≤t):(h.dir m).flow 0 t=D.route m x t:=by
 rw [← h.zero m,dir,Ray.dir_flow _ ht]
lemma invoice_dir (t):D.invoice m x y t = -(h.dir m).bus 0 (D.route m y t):=
 fee_eq (h.ray m) (h.zero m) _
include h k ht
lemma bill_lim:
  Tendsto (fun i:D.I => m i (D.bill x y t i.1)) D.u (𝓝 (D.invoice m x y t)):=by
 let cost (s) (i:D.I) (w:D.Ω):=
  pre (x w.1 ⟨i.1,w.2⟩) (y w.1 ⟨i.1,w.2⟩ t) s
 let cost' (s):=pre (D.route m x) (D.route m y t) s
 have fixed {s} (hs:0<s):Tendsto (fun i => m i (cost s i)) D.u (𝓝 (cost' s)):=by
  have a:=(h.has m hs.le).sung
  refine (((a.dist_lim has_zero.sung).sub (a.dist_lim (k.has m ht).sung)).const_mul _).congr' ?_
  exact .of_forall fun i => by dsimp only; rw [← Ash.sub, ← Ash.cmul]; rfl
 have lim:Tendsto cost' atTop (𝓝 (D.invoice m x y t)):=by
  rw [h.invoice_dir]
  exact pre_lim (h.ray m) (h.zero m) _
 apply tendsto_order.mpr
 constructor
 · intro b hb
   obtain ⟨s,hs,g⟩:=((eventually_gt_atTop (0:ℝ)).and (lim.eventually (lt_mem_nhds hb))).exists
   filter_upwards [D.fst_lim.eventually h.rays,
    (fixed hs).eventually (lt_mem_nhds g)] with i hi l
   exact lt_of_lt_of_le l (Ash.mono _ fun w => pre_le (hi ..).2 (hi ..).1 hs _)
 · intro b hb
   have lim2:=lim.add ((tendsto_inv_atTop_zero.comp
    (tendsto_id.const_mul_atTop (by norm_num:(0:ℝ)<2))).mul_const
     (dist (D.route m y t) 0^2))
   rw [zero_mul,add_zero] at lim2
   obtain ⟨s,hs,g⟩:=((eventually_gt_atTop (0:ℝ)).and (lim2.eventually (gt_mem_nhds hb))).exists
   have fixed2:=(fixed hs).add (((k.has m ht).sung.dist_lim has_zero.sung).const_mul (2*s)⁻¹)
   filter_upwards [D.fst_lim.eventually h.rays,
    fixed2.eventually (gt_mem_nhds g)] with i hi l
   refine lt_of_le_of_lt ?_ l
   rw [← Ash.cmul,← Ash.add]
   exact Ash.mono _ fun w => le_pre (hi ..).2 (hi ..).1 hs _
lemma local_bill_lim (v:D.Spot):
  Tendsto (fun i:D.I => sampleMean v.val (fun r => D.bill x y t i.1 ⟨v,r⟩))
   D.u (𝓝 (D.invoice (D.drop v) x y t)):=by
 have dom : ∀ᶠ n in D.σ.f,Dom (fun r => D.bill x y t n ⟨v,r⟩):=by
  obtain ⟨a,ha⟩:=h.one
  obtain ⟨b,hb⟩:=k.safe ht
  filter_upwards [h.rays,ha,hb] with n g l r
  exact ⟨a*b,fun z => (fee_abs (g v z).2 (g v z).1 _).trans
   (mul_le_mul (l ..) (r ..) dist_nonneg (dist_nonneg.trans (l v z)))⟩
 have lim:=(D.rule_close v _ dom).add (h.bill_lim k (D.drop v) ht)
 rw [zero_add] at lim
 exact lim.congr fun i => sub_add_cancel _ _
lemma invoice_sum:
  ∑ v:D.Spot,wf v.val*D.invoice (D.drop v) x y t =
   D.water*D.invoice D.broth x y t:=
 tendsto_nhds_unique_of_eventuallyEq
  (tendsto_finsetSum _ fun _ _ => (h.bill_lim k _ ht).const_mul _)
  ((h.bill_lim k _ ht).const_mul _)
  (.of_forall fun i => (D.broth_eq i _).symm)
omit ht
lemma comparison {c:ℝ} (hc:0<c) (e:Follows x y p):
  D.water*D.invoice D.broth x y 1-p≤D.water*(D.invoice m x y c/c):=by
 rw [← h.invoice_sum k zero_le_one, ← mul_div_assoc, ← div_mul_eq_mul_div]
 apply le_of_forall_pos_le_add
 intro ε hε
 rw [sub_le_iff_le_add',add_comm (_*_),← add_assoc]
 refine le_of_tendsto_of_tendsto
  (tendsto_finsetSum _ fun _ _ => (h.local_bill_lim k zero_le_one _).const_mul _)
  (((h.bill_lim k m hc.le).const_mul _).const_add _) ?_
 filter_upwards [D.fst_lim.eventually (e c hc ε hε)] with i hi
 rw [← (m i).const (p+ε),← Ash.cmul,← Ash.add]
 exact Ash.ge _ fun w => hi w.1 w.2
lemma slope:
  Tendsto (fun c => D.invoice m x y c/c) atTop (𝓝 (pair (k.dir m) (h.dir m))):=by
 have l:=((h.dir m).bus_slope (k.dir m) 0).neg
 rw [neg_neg] at l
 refine l.congr' ?_
 filter_upwards [eventually_ge_atTop 0] with c hc
 rw [h.invoice_dir,k.dir_flow m hc,neg_div]
lemma budget (e:Follows x y p):
  D.water*D.invoice D.broth x y 1-p≤D.water*pair (k.dir m) (h.dir m):=by
 refine ge_of_tendsto ((h.slope k m).const_mul _) ?_
 filter_upwards [eventually_gt_atTop _] with c hc
 exact h.comparison k m hc e
lemma agrees (gx:Gen x p) (gy:Tester y):
  pair (k.dir m) (h.dir m)≥pair (k.dir D.broth) (h.dir D.broth):=by
 apply le_of_mul_le_mul_left _ D.water_pos
 have lim:=((h.slope k D.broth).const_mul D.water).sub
  (tendsto_const_nhds (x:=p) |>.div_atTop tendsto_id)
 rw [sub_zero] at lim
 refine le_of_tendsto_of_tendsto lim ((h.slope k m).const_mul _) ?_
 filter_upwards [eventually_gt_atTop _] with c hc
 have tester:=gy.dil hc.le
 have bound:=h.comparison (of_gen (.tester tester)) m zero_lt_one (gx.follows (small _) tester)
 rw [div_one] at bound
 change D.water*D.invoice D.broth x y (c*1)-p≤D.water*D.invoice m x y (c*1) at bound
 rw [mul_one] at bound
 rw [id_eq,← mul_div_assoc,← sub_div,← mul_div_assoc]
 exact div_le_div_of_nonneg_right bound hc.le
lemma sync (gx:Gen x p) (gy:Tester y) (s:D.Color):
  pair (k.dir s.ink) (h.dir s.ink)=pair (k.dir D.broth) (h.dir D.broth):=by
 obtain ⟨r,c,hc,e⟩:=s.complement
 have avg {t} (ht:0≤t):D.invoice s.ink x y t+c*D.invoice r.ink x y t =
   (c+1)*D.invoice D.broth x y t:=
  tendsto_nhds_unique_of_eventuallyEq
   ((h.bill_lim k _ ht).add ((h.bill_lim k _ ht).const_mul _))
   ((h.bill_lim k _ ht).const_mul _)
   (.of_forall fun i => e i _)
 have eq:=tendsto_nhds_unique_of_eventuallyEq
  ((h.slope k s.ink).add ((h.slope k r.ink).const_mul c))
  ((h.slope k D.broth).const_mul (c+1)) (by
   filter_upwards [eventually_ge_atTop _] with t ht
   rw [← mul_div_assoc,← add_div,avg ht,mul_div_assoc])
 linarith only [eq,h.agrees k s.ink gx gy,
  mul_le_mul_of_nonneg_left (h.agrees k r.ink gx gy) hc.le]
end Stem
end Stock
end CurveBSD.BSD.H.Sync
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Sync
open H2 Approx Row CAT
open Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
open scoped NumberField
variable {F:Type} [Field F] [NumberField F]
variable {A B C X Y:G F}
abbrev InkMat (A B:G F):=Row.Mat B.shape A.shape (𝓞 F)
def slant (g:InkMat A B):
  Coords (A.shape+B.shape) (A.shape+B.shape) (𝓞 F) where
 mat := .block 1 0 (-g) 1
 inv := .block 1 0 g 1
 mat_inv:=by rw [Row.Mat.block_mm]; simp; exact Row.Mat.bidi_one
 inv_mat:=by rw [Row.Mat.block_mm]; simp; exact Row.Mat.bidi_one
namespace Line
open Reg (joinMat splitMat mat)
variable (s:SumFrame A B X) (g:InkMat A B)
def basis:=(Coords.frame s).mul (slant g)
def col:InkMat A X:=(BSD.H.Row.Mat.mm ((basis s g).mat) (Row.Mat.inl _ _ _))
def test:InkMat X B:=(BSD.H.Row.Mat.mm (Row.Mat.snd _ _ _) ((basis s g).inv))
lemma col_eq:col s g=mat s.inl-(BSD.H.Row.Mat.mm (mat s.inr) g):=by
 simp [col,basis,Coords.mul,Coords.frame,slant,Reg.joinMat,sub_eq_add_neg]
lemma test_eq:test s g=(BSD.H.Row.Mat.mm g (mat s.fst))+mat s.snd:=by
 simp [test,basis,Coords.mul,Coords.frame,slant,Reg.splitMat]
variable [BSD.Places F] {v:FPlace F} (σ:Scale) (z:Site v)
def high (A B:G F) (t:ℝ):=(Score.const A.shape t).concat (0:Score B.shape)
def low (A B:G F) (t:ℝ):=(0:Score A.shape).concat (Score.const B.shape t)
def line (t:ℝ):=(stage σ z).basis X (basis s g) (high A B t)
lemma line_smul (c t):
  line s g σ z (c*t)=(stage σ z).basis X (basis s g) (c•high A B t):=by
 rw [line,high,high, ← Score.concat_smul,smul_zero]
 rfl
lemma high_axis (t):
  (stage σ z).basis X (.frame s) (high A B t)=(BSD.H2.Raw.blk _ s (shift t 0) 0):=by
 unfold high
 rw [← (stage σ z).basis_const A (.refl ..), ← (stage σ z).basis_zero B (.refl ..),
  ← Stage.basis_blk]
 congr 1
 apply Coords.ext
 simp
lemma low_axis (t):
  (stage σ z).basis X (.frame s) (low A B t)=(BSD.H2.Raw.blk _ s 0 (shift t 0)):=by
 unfold low
 rw [← (stage σ z).basis_const B (.refl ..), ← (stage σ z).basis_zero A (.refl ..),
  ← Stage.basis_blk]
 congr 1
 apply Coords.ext
 simp
lemma vol_same {L} (d e:Coords X.shape L (𝓞 F)) (f):
  vol ((stage σ z).basis X d f)=vol ((stage σ z).basis X e f):=
 tendsto_nhds_unique ((stage σ z).vol_basis ..) ((stage σ z).vol_basis ..)
lemma dist_same {L} (d e:Coords X.shape L (𝓞 F)) (f f'):
  dist ((stage σ z).basis X d f) ((stage σ z).basis X d f')^2 =
  dist ((stage σ z).basis X e f) ((stage σ z).basis X e f')^2:=
 tendsto_nhds_unique ((stage σ z).dist_basis ..) ((stage σ z).dist_basis ..)
lemma vol (t):H2.vol (line s g σ z t)=share A B*t:=by
 rw [line,vol_same σ z _ (.frame s),high_axis]
 simp
lemma zero:line s g σ z 0=0:=by
 simpa using line_smul s g σ z 0 1
lemma norm (t):dist (line s g σ z t) 0^2=share A B*t^2:=by
 rw [← zero s g σ z,line,line,dist_same σ z _ (.frame s),high_axis,high_axis,Raw.dist_blk_sq]
 simp [dist_sq_shift]
variable {t:ℝ}
lemma nonneg (ht:0≤t):0≤line s g σ z t:=by
 rw [line, ← (stage σ z).basis_zero X (basis s g)]
 refine Stage.basis_mono _ _ _ ?_
 rintro i (_|_)
 · exact ht
 · exact le_refl 0
lemma bound (ht : 0 ≤ t) : line s g σ z t ≤ shift t 0 := by
 rw [line, ← (stage σ z).basis_const X (basis s g)]
 refine Stage.basis_mono _ _ _ ?_
 rintro i (_|_)
 · exact le_refl t
 · exact ht
lemma opposite (ht:0≤t):
  (stage σ z).basis X (basis s g) (low A B t)=(BSD.H2.Raw.blk _ s 0 (shift t 0)):=by
 rw [← low_axis]
 apply (Tight.near _ _).eq_of_vol _ (vol_same ..)
 refine Stage.basis_le _ _ (SiteMap.carries_of _ _ _ _ _ ?_)
 refine .of_forall fun j => ?_
 simp only [basis,Coords.mat_mul,Coords.inv_mat_assoc,slant,Row.Mat.block]
 rintro (_|_) (_|_) h
 · exact le_refl 0
 · exact (h rfl).elim
 · exact ht
 · exact le_refl t
lemma apart (ht:0≤t):
  dist (line s g σ z t) (BSD.H2.Raw.blk _ s 0 (shift t 0))=t:=by
 apply (sq_eq_sq₀ dist_nonneg ht).mp
 rw [line, ← opposite s g σ z ht,
  dist_same σ z _ (.frame s),high_axis,low_axis,Raw.dist_blk_sq]
 simp only [dist_sq_shift_right,dist_sq_shift]
 simp [← add_mul]
lemma flat (ht:0≤t) (e : ∀ᶠ i in (tickAt z.n).toFilter, ∀ a b,
  ‖coeff v (g i a b)‖ ≤ Real.exp (U σ i.toShot*i.t * -t)):
  line s g σ z t=(BSD.H2.Raw.blk _ s (shift t 0) 0):=by
 rw [line, ← high_axis]
 symm
 apply (Tight.near _ _).eq_of_vol _ (vol_same ..)
 refine Stage.basis_le _ _ ?_
 unfold SiteMap.Carries
 simp only [basis,Coords.inv_mul,Row.Mat.mm_assoc,Coords.inv_mat,Row.Mat.mm_one]
 refine (z.tick.eventually e).mono fun j hj c b => ?_
 by_cases h:high A B t j.toTick b≤high A B t j.toTick c
 · exact (norm_coeff ..).trans (Real.one_le_exp
    (mul_nonneg (mul_nonneg (U_pos ..).le (by change 0≤(j.t:ℝ); positivity))
     (sub_nonneg.mpr h)))
 rcases c with c|c <;> rcases b with b|b
 · exact (h (le_refl t)).elim
 · exact (h ht).elim
 · change ‖coeff v (g j.toTick c b)‖ ≤ Real.exp (_*(0-t))
   rw [zero_sub]
   exact hj c b
 · exact (h (le_refl 0)).elim
omit [BSD.Places F] in
private lemma shear_matrix {Z:G F} (u:SumFrame X Y Z) (f:X ⟶ Y):
  (BSD.H.Row.Mat.mm (splitMat u) ((BSD.H.Row.Mat.mm (mat (u.shearIso f).hom) (joinMat u)))) =
   Row.Mat.block 1 0 (mat f) 1:=by
 apply Row.Mat.ext_rows <;> apply Row.Mat.ext_cols <;>
  simp [Reg.splitMat,Reg.joinMat,← Reg.mat_comp]
omit [BSD.Places F] in
private lemma shear_basis {Z:G F} (u:SumFrame X Y Z) (f:X ⟶ Y) {P Q}
  (d:Coords X.shape P (𝓞 F)) (e:Coords Y.shape Q (𝓞 F)):
  let c:=(Coords.frame u).mul (d.bidi e)
  (BSD.H.Row.Mat.mm c.inv (((Coords.iso (u.shearIso f)).mul c).mat)) =
   Row.Mat.block 1 0 ((BSD.H.Row.Mat.mm e.inv ((BSD.H.Row.Mat.mm (mat f) d.mat)))) 1:=by
 simp only [Coords.inv_mul,Coords.mat_mul,Coords.mat_bidi,Coords.inv_bidi,
  Coords.iso,Coords.frame,Row.Mat.mm_assoc]
 rw [← Row.Mat.mm_assoc _ (joinMat u), ← Row.Mat.mm_assoc (splitMat u),shear_matrix]
 simp [Row.Mat.bidi,Row.Mat.block_mm]
lemma basis_carry (f:X ⟶ Y) {P Q} (d:Coords X.shape P (𝓞 F))
  (e:Coords Y.shape Q (𝓞 F)) (p:Score P) (q:Score Q)
  (h : ∀ᶠ i in (tickAt z.n).toFilter, ∀ a b,
   ((BSD.H.Row.Mat.mm e.inv ((BSD.H.Row.Mat.mm (mat f) d.mat)))) i a b≠0 → p i b≤q i a):
  Raw.Carry ((stage σ z).basis X d p) f ((stage σ z).basis Y e q):=by
 classical
 intro Z u
 rw [← Stage.basis_blk, ← Stage.basis_act]
 apply (Tight.near _ _).eq_of_vol _ (vol_same ..)
 refine Stage.basis_le _ _ (SiteMap.carries_of _ _ _ _ _ ?_)
 refine (z.tick.eventually h).mono fun _ g a b hc => ?_
 erw [shear_basis u f d e] at hc
 rcases a with a|a <;> rcases b with b|b
 · by_cases ha:a=b
   · subst b; exact le_rfl
   · exact (hc (Matrix.one_apply_ne ha)).elim
 · exact (hc rfl).elim
 · exact g a b hc
 · by_cases ha:a=b
   · subst b; exact le_rfl
   · exact (hc (Matrix.one_apply_ne ha)).elim
lemma carry (ht:0≤t) {A' B':G F}
  (s':SumFrame A' B' Y) (g':InkMat A' B') (f:X ⟶ Y)
  (h : ∀ᶠ i in (tickAt z.n).toFilter,((BSD.H.Row.Mat.mm (test s' g') ((BSD.H.Row.Mat.mm (mat f) (col s g))))) i=0):
  Raw.Carry (line s g σ z t) f (line s' g' σ z t):=by
 refine basis_carry _ _ _ _ _ _ _ ?_
 refine h.mono fun i hi => ?_
 rintro (a|a) (b|b) hc
 · exact le_refl t
 · exact ht
 · exfalso
   apply hc
   simp only [test,col,Row.Mat.mm_assoc] at hi
   rw [← Row.Mat.mm_assoc _ _ (Row.Mat.inl _ _ _),
    ← Row.Mat.mm_assoc (basis s' g').inv] at hi
   have e:=congrArg (fun M => M a b) hi
   simpa only [Row.Mat.mm_apply,Matrix.zero_apply,Row.Mat.snd_mm_apply,Row.Mat.mm_inl_apply] using e
 · exact le_refl 0
abbrev oneMat (A:G F):InkMat A A:=1
omit [BSD.Places F] in
lemma test_col:(BSD.H.Row.Mat.mm (test s g) (col s g))=0:=by
 simp [test,col]
omit [BSD.Places F] in
lemma col_left:
  col (s.left C) ((BSD.H.Row.Mat.kron (oneMat C) g))=(BSD.H.Row.Mat.kron (oneMat C) (col s g)):=by
 rw [col_eq,col_eq]
 change ((BSD.H.Row.Mat.kron (oneMat C) (mat s.inl)))-(BSD.H.Row.Mat.mm (((BSD.H.Row.Mat.kron (oneMat C) (mat s.inr)))) _)=_
 unfold oneMat
 rw [Row.Mat.kron_mm,Row.Mat.kron_sub,Row.Mat.mm_one]
omit [BSD.Places F] in
private lemma pick {P Q:Shape Tick} (i:Tick) {U:Type}
  (d:Matrix U ((C.shape*(P+Q)) i) (𝓞 F)) a c b:
  (d*((BSD.H.Row.Mat.kron (oneMat C) (Row.Mat.inl P Q _))) i) a (c,b)=d a (c,Sum.inl b):=by
 rw [oneMat,← Row.Mat.graph_id,Row.Mat.inl,Row.Mat.kron_graph,Row.Mat.mm_graph_apply]
private lemma left_line_mass (C:G F):
  H2.vol ((stage σ z).geo.ten (0:(stage σ z).geo.pt C) (line s g σ z t))=share (C ⊗ A) (C ⊗ B)*t:=by
 refine (Raw.vol_ten (X:=(stage σ z).geo) (A:=C) (B:=X) 0 (line s g σ z t)).trans ?_
 rw [vol_zero,zero_add,vol,share_tensor_left]
lemma line_left (C:G F) (ht:0≤t):
  (BSD.H2.Device.ten _ 0 (line s g σ z t))=line (s.left C) ((BSD.H.Row.Mat.kron (oneMat C) g)) σ z t:=by
 apply (Tight.near _ _).eq_of_vol _ (by simp [vol]; exact left_line_mass s g σ z C)
 rw [line,← (stage σ z).basis_zero C (.refl ..),← Stage.basis_kron,line]
 refine Stage.basis_le _ _ (SiteMap.carries_of _ _ _ _ _ ?_)
 let g':=(BSD.H.Row.Mat.kron (oneMat C) g)
 let M:=(BSD.H.Row.Mat.mm ((basis (s.left C) g').inv) (((BSD.H.Row.Mat.kron (oneMat C) ((basis s g).mat)))))
 have hc:(BSD.H.Row.Mat.mm M (((BSD.H.Row.Mat.kron (oneMat C) (Row.Mat.inl _ _ _)))))=Row.Mat.inl _ _ _:=by
  unfold M
  rw [Row.Mat.mm_assoc,Row.Mat.kron_mm,oneMat,Row.Mat.mm_one]
  rw [← col,← col_left,col,Coords.inv_mat_assoc]
 refine .of_forall fun j a ⟨c,b⟩ h => ?_
 let i:Tick:=j.toTick
 change M i a (c,b)≠0 at h
 change 0+high A B t i b≤high _ _ t i a
 rw [zero_add]
 rcases a with a|a <;> rcases b with b|b
 · exact le_refl t
 · exact ht
 · exfalso
   apply h
   have h':=congrArg (fun m => m i (Sum.inr a) (c,b)) hc
   simp only [Row.Mat.mm_apply] at h'
   erw [pick,Row.Mat.inl_inr_apply] at h'
   exact h'
 · exact le_refl 0
lemma scalar_iso (α:Tick → 𝓞 F) (ht:0≤t)
  (d:SumFrame A A X) (e:SumFrame B B Y) (a:A ≅ B):
  (BSD.H2.Device.act _ (d.mapIso e a a) (line d (α•oneMat A) σ z t))=line e (α•oneMat B) σ z t:=by
 let f:=d.mapIso e a a
 have h:(BSD.H.Row.Mat.mm (mat f.hom) (col d (α•oneMat A))) =
   (BSD.H.Row.Mat.mm (col e (α•oneMat B)) (mat a.hom)):=by
  simp only [col_eq,oneMat,Row.Mat.mm_smul,Row.Mat.mm_one,
   Row.Mat.mm_sub,Row.Mat.sub_mm,Row.Mat.smul_mm]
  simp [f,← Reg.mat_comp]
 have c:=carry d (α•oneMat A) σ z ht e (α•oneMat B) f.hom (.of_forall fun i => by
  rw [h,← Row.Mat.mm_assoc,test_col,Row.Mat.zero_mm]; rfl)
 apply (Tight.near _ _).eq_of_vol _ (by simp [vol])
 refine Raw.carry_id.mp ?_
 have j:=Raw.Carry.comp (Raw.trans f _).inv c
 rw [f.inv_hom_id] at j
 exact j
omit [BSD.Places F] in
lemma peel {T:G F} (u:SumFrame X C Y) (r:SumFrame B C T)
  (g':InkMat A T) (h:(BSD.H.Row.Mat.mm (mat r.fst) g')=g):
  (BSD.H.Row.Mat.mm (mat u.fst) (col (u.assoc s r) g'))=col s g:=by
 let s':=u.assoc s r
 have e:s'.inr ≫ u.fst=r.fst ≫ s.inr:=by
  apply r.hom_ext' <;> simp [s',SumFrame.assoc_inr]
 rw [col_eq,col_eq,Row.Mat.mm_sub,← Row.Mat.mm_assoc,← Reg.mat_comp,
   ← Reg.mat_comp,e,Reg.mat_comp r.fst,Row.Mat.mm_assoc,h]
 simp [SumFrame.assoc_inl]
variable {s g σ z}
def path (D:Stock F) (s:SumFrame A B X) (g:InkMat A B) (b:ℝ):D.Path X:=
 fun _ z t => line s g D.σ z (b*t)
lemma stem (D:Stock F) (s:SumFrame A B X) (g:InkMat A B) {b:ℝ} (hb:0<b):
  D.Stem (path D s g b) where
 one:=⟨√(share A B*(b*1)^2), .of_forall fun _ _ _ =>
  Real.le_sqrt_of_sq_le (norm ..).le⟩
 rays:=by
  refine .of_forall fun n v r => ?_
  unfold path
  constructor
  · rw [mul_zero,zero]
  · intro x y hx hy
    dsimp only
    rw [mul_comm b x,mul_comm b y,line_smul,line_smul,Stage.dist_basis_smul,mul_one]
    rfl
 tight t ht ε hε:=by
  have hn:=mul_nonneg hb.le ht
  refine ⟨b*t,hn,.of_forall fun n v r => ?_⟩
  unfold path crop
  rw [sup_eq_left.mpr ((shift_le_self (neg_nonpos.mpr hn) _).trans (nonneg _ _ _ _ hn)),
   inf_eq_left.mpr (bound _ _ _ _ hn),dist_self]
  exact hε.le
end Line
end CurveBSD.BSD.H.Sync
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Sync
open H2 Approx Row CAT Mat
open Filter Filter Topology CategoryTheory MonoidalCategory
open P2 (Level)
open scoped NumberField
variable {F:Level} {D:Stock F}
structure Etching (D:Stock F) where
 b:ℝ
 pos:0<b
namespace Etching
variable (p:Etching D)
def scale (i:Tick):=i.t*U D.σ i.toShot*p.b
lemma scale_lim (a:Shot):
  Tendsto (fun t => p.scale ⟨a,t⟩) uTemp atTop:=
 (uTemp_real.atTop_mul_const (U_pos D.σ a)).atTop_mul_const p.pos
lemma large:Tendsto p.scale (tick D.σ) atTop:=by
 intro s h
 exact (eventually_tick_shot (P:=fun i => p.scale i∈s)).mpr
  (.of_forall fun a => p.scale_lim a h)
def step (i:Tick) := ⌊p.scale i⌋₊ - 1
lemma step_floor {i} (h:1≤p.scale i):p.step i+1 = ⌊p.scale i⌋₊ :=
 Nat.sub_add_cancel (Nat.le_floor (by simpa using h))
lemma step_lim:Tendsto p.step (tick D.σ) atTop:=by
 refine tendsto_atTop.2 fun n => ?_
 filter_upwards [(tendsto_nat_floor_atTop.comp p.large).eventually (eventually_ge_atTop (n+1))]
  with i hi
 exact Nat.le_sub_one_of_lt hi
abbrev speed:Speed:=
 ⟨(tick D.σ).map p.step,p.step_lim⟩
lemma eventually_step {P:ℕ → Prop} (h : ∀ᶠ n in p.speed.u.toFilter,P n):
  ∀ᶠ i in (tick D.σ).toFilter,P (p.step i):=h
abbrev size (r:Rate):Size where
 dim i:=r.dim (p.step i)
 pos _:=r.pos _
 small a:=by
  obtain ⟨c,k,h⟩:=r.poly
  have cpos:0<(c:ℝ):=by
   have:=(r.pos 0).trans_le (h 0)
   exact_mod_cast (by simpa using this:0<c)
  let l (t:Temp):=p.scale ⟨a,t⟩
  have pos (t):0<l t:=
   mul_pos (mul_pos (by change 0<(t:ℝ); positivity) (U_pos ..)) p.pos
  have L:Tendsto (fun t => Real.log (l t)/t) uTemp (𝓝 0):=by
   have h':=(Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (p.scale_lim a)).mul_const (U D.σ a*p.b)
   rw [zero_mul] at h'
   refine h'.congr fun t => ?_
   change Real.log (l t)/l t*_=_
   field_simp [(pos t).ne']
   simp [l,scale]; ring
  have top:=((tendsto_const_nhds (x:=Real.log c)).div_atTop uTemp_real).add
   (L.const_mul (k:ℝ))
  rw [mul_zero,add_zero] at top
  refine squeeze_zero' (.of_forall fun _ =>
   div_nonneg (Real.log_natCast_nonneg _) (by positivity)) ?_ top
  filter_upwards [(p.scale_lim a).eventually (eventually_ge_atTop 1)] with t ht
  rw [← mul_div_assoc,← add_div,← Real.log_pow, ← Real.log_mul cpos.ne' (pow_ne_zero _ (pos t).ne')]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.log_le_log (Nat.cast_pos.mpr (r.pos _))
  refine (Nat.cast_le (α:=ℝ) |>.mpr (h _)).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,p.step_floor ht]
  gcongr
  exact Nat.floor_le (pos t).le
abbrev A (r:Rate):G F:=Reg.atom (.inr (p.size r))
abbrev B (r):=Menu.sum (p.A r) (p.A r) rfl
abbrev C (r):=Menu.sum (p.B r) (p.A r) rfl
abbrev double (r):SumFrame (p.A r) (p.A r) (p.B r):=Menu.frame rfl
abbrev onto (r):SumFrame (p.B r) (p.A r) (p.C r):=Menu.frame (X:=p.B r) (Y:=p.A r) rfl
abbrev short (r):=(p.double r).swap
abbrev long (r):=(p.onto r).assoc (p.short r) (p.double r)
abbrev spine:Spine (G F) where
 A:=p.A
 B:=p.B
 C:=p.C
 bare _:=rfl
 double:=p.double
 triple r:=(p.long r).swap
 unit:=Reg.perm (renum rfl fun _ => Equiv.ofUnique (Fin 1) Unit)
abbrev Q (r):=Menu.sum (p.C r) (p.A r) rfl
abbrev removeOne (r):SumFrame (p.C r) (p.A r) (p.Q r):=
 Menu.frame (X:=p.C r) (Y:=p.A r) rfl
abbrev wide (r):=(p.removeOne r).assoc (p.long r) (p.onto r)
open scoped Classical in
def liftInt (x:F):𝓞 F:=
 if h:IsIntegral ℤ x then ⟨x,h⟩ else 0
lemma liftInt_eq {x:F} (h:IsIntegral ℤ x):(liftInt x:F)=x:=by
 erw [liftInt,dite_eq_left h]
 rfl
lemma liftInt_zero:liftInt (F:=F) 0=0:=Subtype.ext (liftInt_eq isIntegral_zero)
variable {r:Rate}
def castM (M:Family F r):InkMat (p.A r) (p.A r):=
 fun i => Matrix.of (fun a b => liftInt (M (p.step i) a b))
def castA (a:ℕ → F) (i:Tick):=liftInt (a (p.step i))
open Line (oneMat)
open Reg (mat)
open scoped Classical in
private lemma castDiag (a:ℕ → F) (i:Tick) (x y:(p.A r).shape i):
  p.castM (times r a) i x y=if x=y then p.castA a i else 0:=by
 have e:=times_apply (r:=r) a (p.step i) x y
 by_cases h:x=y
 · rw [if_pos h]
   exact congrArg liftInt (e.trans (if_pos h))
 · rw [if_neg h]
   exact (congrArg liftInt (e.trans (if_neg h))).trans liftInt_zero
lemma castM_times (a):
  p.castM (times r a)=p.castA a•oneMat (p.A r):=by
 classical
 apply Row.Mat.ext
 intro i x y
 rw [p.castDiag (r:=r) a i x y]
 change _=p.castA a i*oneMat (p.A r) i x y
 simp only [Line.oneMat,Row.Mat.one_apply,Matrix.one_apply]
 simp only [mul_ite,mul_one,mul_zero]
lemma castM_eventual {M:Family F r} (h:Eligible p.speed M):
  ∀ᶠ i in (tick D.σ).toFilter,(p.castM M i).map (algebraMap (𝓞 F) F)=M (p.step i):=by
 obtain ⟨_,h⟩:=h
 filter_upwards [p.eventually_step h] with i hi
 exact Matrix.ext fun x y => liftInt_eq (hi x y).1
def two (M N:Family F r):InkMat (p.A r) (p.B r):=
 Row.Mat.rows (p.castM M) (p.castM N)
def three (M N:Family F r) (a:ℕ → F):InkMat (p.A r) (p.C r):=
 Row.Mat.rows (p.two M N) (p.castM (times r a))
lemma drop_two (M N:Family F r):
  (BSD.H.Row.Mat.mm (mat (p.double r).fst) (p.two M N))=p.castM M:=Row.Mat.fst_rows ..
lemma drop_three (M N:Family F r) (a):
  (BSD.H.Row.Mat.mm (mat (p.onto r).fst) (p.three M N a))=p.two M N:=Row.Mat.fst_rows ..
def graph (M:Family F r):=Line.path D (p.short r) (p.castM M) p.b
def pair (M N:Family F r):=Line.path D (p.long r) (p.two M N) p.b
def extra (M N:Family F r) (a):=Line.path D (p.wide r) (p.three M N a) p.b
variable (M N L:Family F r)
lemma fst_col (A B X:G F) (s:SumFrame A B X) (g:InkMat A B):
  (BSD.H.Row.Mat.mm (mat s.fst) (Line.col s g))=1:=by
 rw [Line.col_eq,Row.Mat.mm_sub,← Row.Mat.mm_assoc]
 simp [← Reg.mat_comp]
lemma snd_col (A B X:G F) (s:SumFrame A B X) (g:InkMat A B):
  (BSD.H.Row.Mat.mm (mat s.snd) (Line.col s g)) = -g:=by
 rw [Line.col_eq,Row.Mat.mm_sub,← Row.Mat.mm_assoc]
 simp [← Reg.mat_comp]
private def col₂:=Line.col (p.long r) (p.two M N)
private def read:(p.C r ⟶ p.A r) →+ InkMat (p.A r) (p.A r) where
 toFun f:=(BSD.H.Row.Mat.mm (mat f) (p.col₂ M N))
 map_zero':=by simp; exact Row.Mat.zero_mm _ _
 map_add' x y:=Row.Mat.add_mm (mat x) (mat y) _
private lemma read_eq (q:Row3):
  p.read M N (p.spine.row r q) =
   q.a•(-p.castM M)+q.b•(-p.castM N) +
    q.c•oneMat (p.A r):=by
 change p.read M N (q.a•((p.long r).snd ≫ (p.double r).fst) +
  q.b•((p.long r).snd ≫ (p.double r).snd)+q.c•(p.long r).fst)=_
 rw [map_add,map_add,map_zsmul,map_zsmul,map_zsmul]
 simp only [read,AddMonoidHom.coe_mk,ZeroHom.coe_mk,col₂,fst_col]
 rw [Reg.mat_comp (p.long r).snd (p.double r).fst,Reg.mat_comp (p.long r).snd (p.double r).snd,Row.Mat.mm_assoc,Row.Mat.mm_assoc,snd_col,Row.Mat.mm_neg,Row.Mat.mm_neg,p.drop_two]
 rw [show (BSD.H.Row.Mat.mm (mat (p.double r).snd) (p.two M N))=p.castM N from Row.Mat.snd_rows ..]
private lemma push_eq (q r':Row3):
  (BSD.H.Row.Mat.mm (Line.test (p.short r) (p.castM L)) ((BSD.H.Row.Mat.mm (mat (p.spine.rows r q r')) (p.col₂ M N)))) =
   (BSD.H.Row.Mat.mm (p.castM L) (p.read M N (p.spine.row r r')))+p.read M N (p.spine.row r q):=by
 let f:=p.spine.rows r q r'
 have e:f ≫ (p.short r).fst=p.spine.row r r':=by
  change _ ≫ (p.spine.double r).snd=_
  simp [f,Spine.rows]
 have d:f ≫ (p.short r).snd=p.spine.row r q:=by
  change _ ≫ (p.spine.double r).fst=_
  simp [f,Spine.rows]
 rw [← Row.Mat.mm_assoc,Line.test_eq,Row.Mat.add_mm,Row.Mat.mm_assoc,
  ← Reg.mat_comp,← Reg.mat_comp,e,d,Row.Mat.add_mm,Row.Mat.mm_assoc]
 rfl
private abbrev Window (r:Rate) (i:Tick):=Fin (r.dim (p.step i))
private def write (r) (i):InkMat (p.A r) (p.A r) →+ Matrix (p.Window r i) (p.Window r i) F where
 toFun x:=(algebraMap (𝓞 F) F).mapMatrix (x i)
 map_zero':=map_zero _
 map_add' _ _:=map_add _ _ _
private lemma write_mm (i) (x y):
  p.write r i ((BSD.H.Row.Mat.mm x y))=p.write r i x*p.write r i y:=
 map_mul ((algebraMap (𝓞 F) F).mapMatrix (m:=p.Window r i)) (x i) (y i)
private lemma write_one (i):p.write r i (oneMat (p.A r))=1:=by
 change (algebraMap (𝓞 F) F).mapMatrix (m:=p.Window r i) ((1:InkMat (p.A r) (p.A r)) i)=_
 refine Eq.trans (congrArg _ ?_) (RingHom.map_one ((algebraMap (𝓞 F) F).mapMatrix (m:=p.Window r i)))
 rw [Row.Mat.one_apply]
 let oneFor (d:DecidableEq (p.Window r i)):Matrix (p.Window r i) (p.Window r i) (𝓞 F):=
  letI:=d
  1
 exact congrArg oneFor (Subsingleton.elim _ _)
private lemma zero_of_write (i) (x) (h:p.write r i x=0):x i=0:=
 Matrix.ext fun a b => Subtype.ext (congrArg (fun m => m a b) h)
private lemma write_read (i) (q:Row3)
  (hx:p.write r i (p.castM M)=M (p.step i))
  (hy:p.write r i (p.castM N)=N (p.step i)):
  p.write r i (p.read M N (p.spine.row r q))=q.val M N (p.step i):=by
 erw [p.read_eq M N q,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,
  map_neg,map_neg,hx,hy,p.write_one (r:=r) i] <;> rfl
variable {M N L}
lemma push (hM:Eligible p.speed M) (hN:Eligible p.speed N) (hL:Eligible p.speed L)
  {q q':Row3} (h:Entails p.speed M N q q' L):
  ∀ᶠ i in (tick D.σ).toFilter,
   ((BSD.H.Row.Mat.mm (Line.test (p.short r) (p.castM L)) ((BSD.H.Row.Mat.mm (mat (p.spine.rows r q q'))
    (Line.col (p.long r) (p.two M N)))))) i=0:=by
 filter_upwards [p.castM_eventual hM,p.castM_eventual hN,p.castM_eventual hL,
  p.eventually_step h] with i hM hN hL e
 change p.write r i (p.castM L)=_ at hL
 apply p.zero_of_write
 rw [← col₂,p.push_eq,map_add,p.write_mm,hL,
  p.write_read M N i q' hM hN,p.write_read M N i q hM hN,e]
 exact add_neg_cancel _
private lemma flip {G:Rig} {A B X Y:G}
  (s:SumFrame A A X) (d:SumFrame B B Y) (e:A ≅ B):
  s.mapIso d e e=s.swap.mapIso d.swap e e:=by
 apply Iso.ext
 apply s.hom_ext'
 · rw [SumFrame.inl_mapIso_hom]
   exact (s.swap.inr_mapIso_hom d.swap e e).symm
 · rw [SumFrame.inr_mapIso_hom]
   exact (s.swap.inl_mapIso_hom d.swap e e).symm
lemma scalar (r:Rate) (a) (v) (z) {t:ℝ} (ht:0≤t):
  p.graph (times r a) v z t =
   (BSD.H2.Device.act _ (p.spine.cylinder r) (((BSD.H2.Device.ten _ 0 (p.graph (times 1 a) v z t))))):=by
 unfold graph Line.path
 rw [castM_times,castM_times,Line.line_left _ _ _ _ _ (mul_nonneg p.pos.le ht)]
 rw [Row.Mat.kron_smul]
 unfold Line.oneMat
 rw [Row.Mat.kron_one]
 have:p.spine.cylinder r =
   ((p.short 1).left (p.A r)).mapIso (p.short r) (p.spine.spacer r) (p.spine.spacer r):=by
  exact flip ((p.spine.double 1).left _) _ (p.spine.spacer r)
 rw [this]
 exact (Line.scalar_iso _ _ _ (mul_nonneg p.pos.le ht) ..).symm
variable {a:ℕ → F} {w:ℝ}
lemma sharp {v:FPlace F} (ha:Tag p.speed a)
  (h:CurveBSD.BSD.H.Mat.Deep p.speed a v w) {t} (ht:0<t) (lt:t<w):
  ∀ᶠ i in (tick D.σ).toFilter, ∀ x y, ‖coeff v (p.castM (times 1 a) i x y)‖ ≤
   Real.exp (U D.σ i.toShot*i.t * -(p.b*t)):=by
 filter_upwards [p.castM_eventual ha,p.eventually_step h,
  p.large.eventually (eventually_ge_atTop 1),
  p.large.eventually (eventually_ge_atTop (w/(w-t)))]
   with i e hi h1 h2 x y
 rw [coeff,RingHom.comp_apply,CPlus.norm_embed]
 have:algebraMap (𝓞 F) F (p.castM (times 1 a) i x y)=a (p.step i):=by
  have z:=congrArg (fun M => M x y) e
  exact z.trans (by erw [times_apply,ite_eq_left (@Subsingleton.elim (Fin 1) _ _ _)])
 rw [this]
 apply hi.trans
 unfold radial
 rw [p.step_floor h1,Real.exp_le_exp]
 have l:=Nat.lt_floor_add_one (p.scale i)
 have g:=(div_le_iff₀ (sub_pos.mpr lt)).mp h2
 unfold scale at *
 linarith only [g,mul_le_mul_of_nonneg_right l.le (ht.trans lt).le]
lemma four_lead (hM:Eligible p.speed M) (hN:Eligible p.speed N)
  (hw:0<w) (mx:H.Mat.Lead p.speed a M w) (ny:H.Mat.Lead p.speed a N w):
  ∀ᶠ i in (tick D.σ).toFilter,
   Four.Lead (i.t*U D.σ i.toShot*(p.b*w))
    (D:=(p.A r).shape i) (B:=(p.B r).shape i)
    ((slant (p.three M N a)).dual.mat i) (p.castA a i):=by
 classical
 filter_upwards [p.castM_eventual hM,p.castM_eventual hN,
  p.eventually_step mx,p.eventually_step ny,p.large.eventually (eventually_ge_atTop 1)]
   with i e d m n h1
 have ea:(p.castA a i:F)=a (p.step i):=by
  apply liftInt_eq
  obtain ⟨k,g⟩:=m.1
  rw [g,show (2:F)=1+1 by norm_num]
  exact (isIntegral_one.add isIntegral_one).pow _
 constructor
 · intro x y
   change oneMat (p.A r) i y x=_
   simp only [Line.oneMat,Row.Mat.one_apply,Matrix.one_apply]
   exact if_congr eq_comm rfl rfl
 · rintro x (y|y)
   · exact (ite_eq_right (by simp)).symm
   · change oneMat (p.C r) i y x=_
     simp only [Line.oneMat,Row.Mat.one_apply,Matrix.one_apply]
     split_ifs with h k k
     · rfl
     · exact (k (congrArg _ h.symm)).elim
     · exact (h (Sum.inr.inj k.symm)).elim
     · rfl
 · intro x y
   change p.castM (times r a) i y x=_
   exact (p.castDiag (r:=r) a i y x).trans (if_congr eq_comm rfl rfl)
 · intro v
   rw [ea,IPlace.abs_eq]
   exact (m.2 _).1
 · intro v
   rw [ea,IPlace.abs_eq]
   apply (m.2 _).2.1.trans
   rw [← mul_assoc,radial,p.step_floor h1,Real.exp_le_exp]
   exact mul_le_mul_of_nonneg_right (Nat.floor_le (zero_le_one.trans h1)) hw.le
 · rintro v x (y|y) <;> rw [ea,IPlace.abs_eq,IPlace.abs_eq]
   · change v.toInfinite (algebraMap (𝓞 F) F (p.castM M i y x))≤_
     have z:algebraMap (𝓞 F) F (p.castM M i y x)=M (p.step i) y x:=
      congrArg (fun m => m y x) e
     rw [z]
     exact (m.2 _).2.2 ..
   · change v.toInfinite (algebraMap (𝓞 F) F (p.castM N i y x))≤_
     have z:algebraMap (𝓞 F) F (p.castM N i y x)=N (p.step i) y x:=
      congrArg (fun m => m y x) d
     rw [z]
     exact (n.2 _).2.2 ..
lemma generated (hM:Eligible p.speed M) (hN:Eligible p.speed N)
  (hw:0<w) (mx:H.Mat.Lead p.speed a M w) (ny:H.Mat.Lead p.speed a N w):
  Gen (p.extra M N a) (p.b^2*w/4):=by
 have dim (i):(p.B r).shape.card i=2*(p.A r).shape.card i:=
  (Fintype.card_sum ..).trans (two_mul _).symm
 have h:=Gen.four D.σ D.s (p.Q r) (B:=(p.B r).shape) (D:=(p.A r).shape)
  (.frame (p.wide r)) (slant (p.three M N a)) (mul_pos p.pos hw).le
  (.frame _) dim ((p.four_lead hM hN hw mx ny).mono fun _ h => ⟨_,h⟩)
 rw [show p.b^2*w/4=p.b*(p.b*w/4) by ring]
 refine (h.dil p.pos).congr (.of_forall fun n v r' t _ => ?_)
 rw [Trail.dil,Trail.basis,← Score.concat_smul,smul_zero]
 have eq:(p.b*t)•Score.const (p.A r).shape 1=Score.const _ (p.b*t):=by
  apply Score.ext; intro i a; exact mul_one (p.b*t)
 rw [eq]
 rfl
end Etching
end CurveBSD.BSD.H.Sync
end
section
open CategoryTheory
open Filter
namespace CurveBSD
namespace BSD.H.Sync
open H2 Approx Row CAT
open Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [BSD.Places F]
namespace Stock
open Raw
variable (D:Stock F) {A B C:G F}
abbrev sky:=D.soup.infinity
def Flies (x:D.sky.pt A) (w:D.Path A):=
 ∀ t:ℝ,0≤t → Has (ev t x) (D.stop w t)
variable {D} {x x':D.sky.pt A} {w:D.Path A} {p q:ℝ}
 {y:D.sky.pt B} {z:D.Path B}
lemma Stem.flies (h:D.Stem w) : ∃ x,D.Flies x w:=by
 obtain ⟨x,e⟩:=realizes (h.ray D.broth) (h.zero _) (h.near _ zero_le_one)
 exact ⟨x,fun _ ht => by rw [e _ ht]; exact h.has _ ht⟩
lemma flies_zero:D.Flies (0:D.sky.pt A) (fun _ _ _ => 0):=by
 intro t _
 rw [ev_zero]
 exact has_zero
namespace Flies
variable (h:D.Flies x w)
include h
lemma unique (k:D.Flies x' w):x=x':=
 ev_ext fun _ ht => (h _ ht).unique (k _ ht)
lemma shift (c):D.Flies (shift c x) (fun v e t => shift (t*c) (w v e t)):=by
 intro t ht
 rw [ev_shift ht]
 exact (h _ ht).shift _
lemma act (e:A ≅ B):D.Flies ((BSD.H2.Device.act _ e x)) (Trail.sym w e):=by
 intro t ht
 rw [ev_act]
 exact (h _ ht).act _
lemma ten (k:D.Flies y z):D.Flies ((BSD.H2.Device.ten _ x y)) (Trail.tensor w z):=by
 intro t ht
 rw [ev_ten]
 exact (h _ ht).ten (k _ ht)
lemma blk (k:D.Flies y z) (s:SumFrame A B C):
  D.Flies (BSD.H2.Raw.blk _ s x y) (fun v e t => (BSD.H2.Raw.blk _ s (w v e t) (z v e t))):=by
 intro t ht
 rw [ev_blk]
 exact (h _ ht).blk (k _ ht) s
lemma scale {c} (hc:0≤c):D.Flies (scale c x) (Trail.dil w c):=by
 intro t ht
 rw [ev_scale ht]
 exact h _ (mul_nonneg hc ht)
lemma dir (hw:D.Stem w):hw.dir D.broth=skyRay x:=by
 refine Direction.ext _ _ 0 fun t ht => ?_
 rw [hw.dir_flow _ ht]
 exact (hw.has _ ht).unique (h _ ht)
end Flies
lemma flies_test (D:Stock F) (m:Test A):
  ∃ w,D.Flies (m.eval D.sky) w∧Tester w:=by
 induction m with
 | zero _ => exact ⟨_,flies_zero,.zero⟩
 | act e _ ih =>
   obtain ⟨_,h,k⟩:=ih
   exact ⟨_,h.act e,k.sym _⟩
 | shift c _ ih =>
   obtain ⟨_,h,k⟩:=ih
   exact ⟨_,h.shift c,k.shift _⟩
 | ten _ _ i j =>
   obtain ⟨_,h,k⟩:=i
   obtain ⟨_,g,r⟩:=j
   exact ⟨_,h.ten g,k.tensor r⟩
 | blk s _ _ i j =>
   obtain ⟨_,h,k⟩:=i
   obtain ⟨_,g,r⟩:=j
   exact ⟨_,h.blk g s,k.blk r s⟩
def Fare (x:D.sky.pt A) (p:ℝ) := ∃ w,D.Flies x w∧Gen w p
lemma fare_test (D:Stock F) (m:Test A):Fare (m.eval D.sky) 0:=
 (D.flies_test m).imp fun _ ⟨h,k⟩ => ⟨h,.tester k⟩
lemma fare_zero:Fare (0:D.sky.pt A) 0:=
 D.fare_test (.zero A)
lemma Fare.ten (h:Fare x p) (k:Fare y q):Fare ((BSD.H2.Device.ten _ x y)) (p+q):=by
 obtain ⟨_,h,j⟩:=h
 obtain ⟨_,k,l⟩:=k
 exact ⟨_,h.ten k,j.tensor l⟩
lemma Fare.scale (h:Fare x p) {c} (hc:0≤c):Fare (scale c x) (c*p):=by
 rcases hc.eq_or_lt with rfl | hc'
 · rw [zero_mul,scale_zero]; exact fare_zero
 obtain ⟨_,h,j⟩:=h
 exact ⟨_,h.scale hc,j.dil hc'⟩
abbrev project (D:Stock F) (s:D.Color):=s.project.infinity
lemma project_test (D:Stock F) (s:D.Color) (m:Test A):
  (D.project s).map (m.eval _)=m.eval _:=by
 induction m <;> simp [*]
lemma Flies.dir_project (h:D.Flies x w) (hw:D.Stem w) (s:D.Color):
  hw.dir s.ink=skyRay ((D.project s).map x):=by
 refine Direction.ext _ _ 0 fun t ht => ?_
 rw [hw.dir_flow _ ht, ← ev,project,FilterMap.ev_infinity]
 exact (hw.has _ ht).unique ((h _ ht).color s)
lemma Fare.agrees (h:Fare x p) (s:D.Color):Match (D.project s) x:=by
 intro m
 obtain ⟨_,h,j⟩:=h
 obtain ⟨_,k,l⟩:=D.flies_test m
 have e:=(of_gen j).sync (of_gen (.tester l)) j l s
 rw [k.dir_project,h.dir_project,pair_skyRay,project_test,k.dir,h.dir,
  pair_skyRay] at e
 rw [pair_comm,e,pair_comm]
variable (D)
lemma strong:Strong D.project:=by
 intro A x hx hs
 have ce:Centered (ev 1 x):=by
  refine Bowl.centered (by simp [hx]) (fun s => ?_) (near_ev 1 x)
  rw [← FilterMap.ev_infinity,vol_ev zero_le_one,hs,mul_zero]
 rw [Centered,cross,ten_zero_zero, ← ev_ten] at ce
 rw [Centered,cross,ten_zero_zero]
 simpa only [norm_ev zero_le_one,one_mul] using ce
lemma star:Star D.project (fun _ => {x | ∃ p,Fare x p}) where
 test m:=⟨_,D.fare_test m⟩
 ten:=by rintro _ _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_,h.ten k⟩
 scale:=by
  rintro _ _ ⟨_,h⟩ t
  rw [← scale_max]
  exact ⟨_,h.scale (le_max_right ..)⟩
 flashed:=by rintro _ _ ⟨_,h⟩; exact h.agrees
def pool:=D.star.expand.choose
lemma full:Full D.project D.pool:=D.star.expand.choose_spec.2
def zone:D.sky.Region where
 set:=D.pool
 zero_mem:=D.full.zero
 sup_mem h k:=(D.full.lattice D.strong h k).1
 inf_mem h k:=(D.full.lattice D.strong h k).2
 shift_mem _ _ h:=D.full.shifts h _
 act_mem e _ h:=D.full.act h e
 ten_mem:=D.full.ten
 blk_mem e:=D.full.blk D.strong e
 proj_mem e:=D.full.project e
 restr_mem e:=D.full.restrict e
abbrev norms:=D.zone.raw
lemma Fare.mem {D:Stock F} {x:D.sky.pt A} (h:Fare x p):x∈D.zone.set A:=
 D.star.expand.choose_spec.1 A ⟨_,h⟩
instance:D.norms.Geo:=geo_of_allTight _ fun A => (D.full.closed A).completeSpace_coe
instance:D.norms.Conical:=
 D.zone.conical (fun t _ h => D.full.scale h t)
instance:D.norms.Factor:=
 factor_of_center (fun a ha =>
  show Centered a.1 from
   D.strong a.1 ha (fun s => ((D.full.flashed a.2 s).volume).trans ha))
lemma obeys {L:Law}
  (h : ∀ v:D.Spot, ∀ z:Site v.val,(stage D.σ z).geo.Obeys L):
  D.norms.Obeys L:=
 D.zone.emb.obeys (obeys_infinity (Bowl.obeys _ _ (fun _ _ => h _ _)))
lemma val_test (m:Test A):(m.eval D.norms).1=m.eval D.sky:=by
 induction m <;> simp [*]
lemma paid_test (m:Test A):Fare (m.eval D.norms).1 0:=
 D.val_test m ▸ D.fare_test m
structure Port where
 loc:Raw (G F)
 [geo:loc.Geo]
 R {A:G F}:D.norms.pt A → loc.pt A
 dist_R {A:G F} (x y:D.norms.pt A):dist (R x) (R y)≤dist x y
 norm_R {A:G F} (x:D.norms.pt A):dist 0 (R x)=dist 0 x
 R_shift {A:G F} (t) (x:D.norms.pt A):R (shift t x)=shift t (R x)
 R_act {A B:G F} (e:A ≅ B) (x:_):R ((BSD.H2.Device.act _ e x))=(BSD.H2.Device.act _ e (R x))
 R_ten {A B:G F} (x:D.norms.pt A) (y:D.norms.pt B):
  R ((BSD.H2.Device.ten _ x y))=(BSD.H2.Device.ten _ (R x) (R y))
 R_blk {A B C:G F} (s:SumFrame A B C) (x:_) (y:_):
  R (BSD.H2.Raw.blk _ s x y)=(BSD.H2.Raw.blk _ s (R x) (R y))
noncomputable instance projection2474L232p1:BsdAux.TypeOf (@Port.geo) := @Port.geo
abbrev dock (s:D.Color):D.Port where
 loc:=D.pot.mixSpace s.ink
 R a:=ev 1 ((D.project s).map a.1)
 dist_R a b:=by
  apply (dist_ev zero_le_one ..).trans
  rw [one_mul,D.full.isometry_on D.strong _ a.2 b.2]
  exact le_rfl
 norm_R a:=by
  rw [norm_ev zero_le_one,one_mul, ← (D.project s).map_zero,
   D.full.isometry_on D.strong _ (D.zone.zero_mem _) a.2]
  rfl
 R_shift _ _:=by simp
 R_act _ _:=by simp
 R_ten _ _:=by simp
 R_blk _ _ _:=by simp
lemma dock_scale (s:D.Color) (t) (a:D.norms.pt A):
  (D.dock s).R (scale t a)=ev t ((D.project s).map a.1):=by
 change ev 1 _=_
 simp
lemma dock_has {a:D.norms.pt A} (s:D.Color) (h:D.Flies a.1 w) {t} (ht:0≤t):
  Has ((D.dock s).R (scale t a)) (D.stop w t):=by
 rw [dock_scale,project,FilterMap.ev_infinity]
 exact (h _ ht).color _
abbrev home:D.Port where
 loc:=D.norms
 R:=id
 dist_R _ _:=le_rfl
 norm_R _:=rfl
 R_shift _ _:=rfl
 R_act _ _:=rfl
 R_ten _ _:=rfl
 R_blk _ _ _:=rfl
abbrev arrival (v:D.Spot):=D.dock (D.spot v)
open Classical in
def port (v:FPlace F):D.Port:=
 if h:v∈D.s then D.arrival ⟨v,h⟩ else D.home
lemma port_spot (v:D.Spot):D.port v.val=D.arrival v:=
 dite_eq_left v.property
lemma port_out {v} (hv:v∉D.s):D.port v=D.home:=
 dite_eq_right hv
variable {D}
def fitPort {l k:D.Port} (h:l=k):l.loc.Embedding k.loc (𝟭 _) 1:=
 h ▸ Embedding.refl _
lemma fit_R {l k:D.Port} (h:l=k) (x:D.norms.pt A):
  (fitPort h).map (l.R x)=k.R x:=by subst k; rfl
variable (D)
abbrev here (v:D.Spot):=fitPort (D.port_spot v).symm
abbrev Bar (v:D.Spot) (A:G F) := ∀ z:Site v.val,(stage D.σ z).geo.pt A
def Heard (v:D.Spot) (a:(D.port v.val).loc.pt A) (u:D.Bar v A):=
 ∃ b:(D.arrival v).loc.pt A,(D.here v).map b=a ∧ ∃ r,Has b r∧r v=u
lemma heard_zero (v:D.Spot):D.Heard v (0:(D.port v.val).loc.pt A) (fun _ => 0):=
 ⟨0,(D.here v).map_zero A,_,has_zero,rfl⟩
lemma heard_flies (v:D.Spot) {a:D.norms.pt A} (h:D.Flies a.1 w)
  {t} (ht:0≤t):
  D.Heard v ((D.port v.val).R (scale t a)) (D.stop w t v):=
 ⟨_,fit_R _ _,_,D.dock_has (D.spot v) h ht,rfl⟩
lemma exists_heard (v:D.Spot) (u:D.Bar v A) {c:ℝ}
  (h : ∀ᶠ n in D.σ.f, ∀ r,dist 0 (u ⟨n,r⟩)^2≤c):
  ∃ a,D.Heard v a u:=by
 classical
 let r:D.Note A:=Function.update (β:=(D.Bar · A)) (fun _ _ => 0) v u
 have e:r v=u:=Function.update_self ..
 refine ⟨_,D.cook (D.drop v) r,rfl,r,?_,e⟩
 apply Bowl.sung_of_bound (c:=c)
 filter_upwards [D.fst_lim.eventually h] with i hi
 simpa [spot,drop,Ash.map_apply,Function.comp_def,tune,e] using (i.2 v).le hi
namespace Heard
variable {D} {v:D.Spot} {a a':(D.port v.val).loc.pt A} {b:(D.port v.val).loc.pt B}
 {u u':D.Bar v A} {j:D.Bar v B} (h:D.Heard v a u)
include h
lemma eq (k:D.Heard v a' u')
  (e : ∀ᶠ n in D.σ.f, ∀ r,u ⟨n,r⟩=u' ⟨n,r⟩):a=a':=by
 obtain ⟨_,rfl,_,h,rfl⟩:=h
 obtain ⟨_,rfl,_,k,rfl⟩:=k
 refine congrArg _ (h.sung.eq_of_ae k.sung ?_)
 filter_upwards [D.fst_lim.eventually e] with i hi w hw
 obtain ⟨_,rfl⟩:=D.drop_support hw
 exact hi _
lemma dist_sq (k:D.Heard v a' u')
  {r:ℝ} {f:ℕ → ℝ} (hf:Tendsto f D.σ.f (𝓝 r))
  (e : ∀ᶠ n in D.σ.f, ∀ s,dist (u ⟨n,s⟩) (u' ⟨n,s⟩)^2=f n):
  dist a a'^2=r:=by
 obtain ⟨_,rfl,_,h,rfl⟩:=h
 obtain ⟨_,rfl,_,k,rfl⟩:=k
 erw [(D.here v).dist_map,one_mul]
 refine tendsto_nhds_unique_of_eventuallyEq (h.sung.dist_lim k.sung) (hf.comp D.fst_lim) ?_
 filter_upwards [D.fst_lim.eventually e] with i hi
 simp [spot,drop,Ash.map_apply,Function.comp_def,tune,show ∀ s,_ from fun s => hi s]
lemma centered
  (e : ∀ᶠ n in D.σ.f, ∀ s,vol (u ⟨n,s⟩)=0):Centered a:=by
 obtain ⟨_,rfl,_,h,rfl⟩:=h
 refine ((D.here v).centered_map _).mpr ?_
 refine tendsto_nhds_unique_of_eventuallyEq (h.sung.cross_lim h.sung) tendsto_const_nhds ?_
 filter_upwards [D.fst_lim.eventually e] with i hi
 simp [spot,drop,Ash.map_apply,Function.comp_def,tune,show ∀ s,_ from fun s => hi s]
lemma shift (t):D.Heard v (shift t a) (fun z => shift t (u z)):=by
 obtain ⟨w,rfl,_,h,rfl⟩:=h
 exact ⟨_,by have e:=(D.here v).map_shift t w; rw [one_mul] at e; exact e,_,h.shift _,rfl⟩
lemma act (e:A ≅ B):D.Heard v ((BSD.H2.Device.act _ e a)) (fun z => (BSD.H2.Device.act _ e (u z))):=by
 obtain ⟨_,rfl,_,h,rfl⟩:=h
 exact ⟨_,(D.here v).map_act e _,_,h.act _,rfl⟩
lemma blk (k:D.Heard v b j) (s:SumFrame A B C):
  D.Heard v (BSD.H2.Raw.blk _ s a b) (fun z => (BSD.H2.Raw.blk _ s (u z) (j z))):=by
 obtain ⟨_,rfl,_,h,rfl⟩:=h
 obtain ⟨_,rfl,_,k,rfl⟩:=k
 exact ⟨_,(D.here v).map_blk s _ _,_,h.blk k _,rfl⟩
lemma ten (k:D.Heard v b j):
  D.Heard v ((BSD.H2.Device.ten _ a b)) (fun z => (BSD.H2.Device.ten _ (u z) (j z))):=by
 obtain ⟨_,rfl,_,h,rfl⟩:=h
 obtain ⟨_,rfl,_,k,rfl⟩:=k
 exact ⟨_,((D.here v).map_ten _ _).trans (Device.act_refl ..),_,h.ten k,rfl⟩
end Heard
end Stock
end BSD.H.Sync
namespace BSD.H.Sync
open H2 Approx Row CAT
open Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] [BSD.Places F]
namespace Stock
open Raw
variable (D:Stock F) {A B C:G F}
abbrev system:HeightSystem (places F) (G F) where
 gen:=D.norms
 loc v:=(D.port v).loc
 R v:=(D.port v).R
 dist_R v:=(D.port v).dist_R
 norm_R v:=(D.port v).norm_R
 R_shift v:=(D.port v).R_shift
 R_act v:=(D.port v).R_act
 R_ten v:=(D.port v).R_ten
 R_blk v:=(D.port v).R_blk
variable {D}
abbrev Port.sun (P:D.Port) (A):Solar (D.norms.pt A) (P.loc.pt A) where
 toFun:=P.R
 monotone':=monotone_of_blk _ P.R_act P.R_blk _
 shift':=P.R_shift
 norm':=P.norm_R
 dist_le':=P.dist_R
lemma home_sun:D.home.sun A=Solar.id (D.norms.pt A):=rfl
variable {x y:D.norms.pt A} {w z:D.Path A} {p:ℝ}
lemma defect_out (v:FPlace F) (hv:v∉D.s):
  (D.system.solar A v).defect x y=0:=by
 change ((D.port v).sun A).defect x y=_
 rw [D.port_out hv,home_sun,Solar.defect]
 simp
lemma dock_dir (s:D.Color) (x:D.norms.pt A):
  ((D.dock s).sun A).dir x=skyRay ((D.project s).map x.1):=
 Direction.ext _ _ 0 fun t _ => by rw [Solar.dir_flow]; exact D.dock_scale s t x
lemma defect_spot (v:D.Spot)
  (h:D.Flies x.1 w) (k:D.Flies y.1 z)
  (hw:D.Stem w) (hz:D.Stem z):
  (D.system.solar A v.val).defect x y =
   D.invoice (D.drop v) w z 1-pair x y:=by
 change ((D.port v.val).sun A).defect x y=_
 rw [D.port_spot,arrival,Solar.defect,Solar.J_def,dock_dir, ← h.dir_project hw]
 have e:((D.dock (D.spot v)).sun A) y=D.route (D.spot v).ink z 1:=by
  rw [← hz.dir_flow _ zero_le_one,k.dir_project]
  rfl
 rw [e]
 rw [show D.drop v=(D.spot v).ink by rfl,hw.invoice_dir]
lemma Q_le (T:Finset (places F)):D.system.Q T x y≤D.system.Q D.s x y:=by
 classical
 apply (D.system.Q_mono (Finset.subset_union_left (s₂:=D.s)) x y).trans
 refine ge_of_eq (Finset.sum_subset Finset.subset_union_right (fun v _ hv => ?_))
 rw [defect_out _ hv,mul_zero]
lemma Q_eq
  (h:D.Flies x.1 w) (k:D.Flies y.1 z)
  (hw:D.Stem w) (hz:D.Stem z):
  D.system.Q D.s x y=D.water*D.invoice D.broth w z 1-D.water*pair x y:=by
 rw [HeightSystem.Q, ← Finset.sum_attach, ← hw.invoice_sum hz zero_le_one,
  ← D.sum_wf,Finset.sum_mul, ← Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl fun v _ => ?_
 rw [defect_spot v h k hw hz,mul_sub]
lemma Q_bound (T:Finset (places F)) (h:D.Flies x.1 w) (k:D.Flies y.1 z)
  (hw:Gen w p) (hz:Tester z):
  D.system.Q T x y≤p:=by
 have hw':=of_gen hw
 have hz':=of_gen (.tester hz)
 apply (Q_le T).trans
 rw [Q_eq h k hw' hz',sub_le_comm]
 have e:=hw'.budget hz' D.broth (hw.follows (small _) hz)
 rw [h.dir,k.dir,pair_skyRay,pair_comm] at e
 exact e
variable (D)
lemma admissible:D.system.Admissible (fun x => Fare x.1) where
 test:=D.paid_test
 ten h k:=h.ten k
 bound:=by
  rintro A x p ⟨w,h,hw⟩ T m
  obtain ⟨z,k,hz⟩:=D.flies_test m
  rw [← D.val_test] at k
  exact Q_bound _ h k hw hz
abbrev hall:HSystem (places F) (G F) where
 toSystem:=D.system
 h:=D.admissible.extend.h
 maximal:=D.admissible.extend.maximal
variable {D}
namespace Flies
variable {a a':D.sky.pt A} {b:D.sky.pt B} {u:D.Path B} (h:D.Flies a w)
include h
lemma eq (k:D.Flies a' z)
  (e : ∀ t:ℝ,0≤t → ∀ᶠ n in D.σ.f, ∀ v s,w v ⟨n,s⟩ t=z v ⟨n,s⟩ t):a=a':=
 ev_ext fun t ht => (h _ ht).eq_of_ae (k _ ht) (e t ht)
lemma carry (k:D.Flies b u) {f:A ⟶ B}
  (e : ∀ t:ℝ,0≤t → ∀ᶠ n in D.σ.f, ∀ v s,
   Carry (w v ⟨n,s⟩ t) f (u v ⟨n,s⟩ t)):
  Carry a f b:=
 fun _ r => ((h.blk k r).act _).eq (h.blk k r) fun t ht =>
  (e t ht).mono fun _ g v s => g v s r
lemma le (k:D.Flies a' z)
  (e : ∀ t:ℝ,0≤t → ∀ᶠ n in D.σ.f, ∀ v s,w v ⟨n,s⟩ t≤z v ⟨n,s⟩ t):
  a≤a':=
 carry_id.mp (h.carry k fun t ht => (e t ht).mono fun _ g v s => Carry.of_le (g v s))
lemma dist (k:D.Flies a' z) {r:ℝ}
  (e : ∀ t:ℝ,0≤t → ∀ᶠ n in D.σ.f, ∀ v s,
   dist (w v ⟨n,s⟩ t) (z v ⟨n,s⟩ t)=t*r):
  dist a a'=r:=by
 refine tendsto_nhds_unique_of_eventuallyEq (limit_dist_ev ..) tendsto_const_nhds ?_
 filter_upwards [eventually_gt_atTop 0] with t ht
 rw [(h _ ht.le).dist_eq (k _ ht.le) (e _ ht.le),mul_div_cancel_left₀ _ ht.ne']
lemma volume {r:ℝ} (e : ∀ᶠ n in D.σ.f, ∀ v s,vol (w v ⟨n,s⟩ 1)=r):
  vol a=r:=by
 simpa using (h _ zero_le_one).vol_eq e
end Flies
def Hovers (D:Stock F) (x:D.hall.gen.pt A) (w:D.Path A):=
 D.Flies x.1 w
lemma hovers_zero:D.Hovers (0:D.hall.gen.pt A) (fun _ _ _ => 0):=flies_zero
lemma hovers_gen (D:Stock F) {w:D.Path A} (h:Gen w p):
  ∃ x,D.Hovers x w:=by
 obtain ⟨x,hx⟩:=(of_gen h).flies
 exact ⟨⟨x,Fare.mem (p:=p) ⟨_,hx,h⟩⟩,hx⟩
namespace Hovers
variable {x y:D.hall.gen.pt A} {b:D.hall.gen.pt B} {u:D.Path B}
 (h:D.Hovers x w)
include h
lemma flies:D.Flies x.1 w:=h
lemma unique (k:D.Hovers y w):x=y:=
 Subtype.ext (h.flies.unique k.flies)
lemma eq (k:D.Hovers y z)
  (e : ∀ t:ℝ,0≤t → ∀ᶠ n in D.σ.f, ∀ v s,w v ⟨n,s⟩ t=z v ⟨n,s⟩ t):
  x=y:=Subtype.ext (h.flies.eq k.flies e)
lemma carry (k:D.Hovers b u) {f:A ⟶ B}
  (e : ∀ t:ℝ,0≤t → ∀ᶠ n in D.σ.f, ∀ v s,
   Carry (w v ⟨n,s⟩ t) f (u v ⟨n,s⟩ t)):
  Carry x f b:=
 fun _ r => Subtype.ext (h.flies.carry k.flies e r)
lemma act (e:A ≅ B):D.Hovers ((BSD.H2.Device.act _ e x)) (Trail.sym w e):=h.flies.act e
lemma ten (k:D.Hovers b u):D.Hovers ((BSD.H2.Device.ten _ x b)) (Trail.tensor w u):=
 h.flies.ten k.flies
lemma price (k:Gen w p):D.hall.h x ≤ ↑p:=
 D.admissible.extend_le ⟨_,h,k⟩
lemma hears_scale (v:D.Spot) {t} (ht:0≤t):
  D.Heard v (D.hall.R v.val (CAT.scale t x)) (D.stop w t v):=
 D.heard_flies v h ht
lemma hears (v:D.Spot):
  D.Heard v (D.hall.R v.val x) (D.stop w 1 v):=by
 simpa only [scale_one] using h.hears_scale v zero_le_one
lemma centered (k : ∀ᶠ n in D.σ.f, ∀ v s,vol (w v ⟨n,s⟩ 1)=0):
  Centered x:=
 (D.hall.centered_R _ _).mp ((h.hears (Classical.arbitrary _)).centered
  (k.mono fun _ h => h _))
lemma norm_sq {r:ℝ} {f:ℕ → ℝ} (hf:Tendsto f D.σ.f (𝓝 r))
  (e : ∀ᶠ n in D.σ.f, ∀ v s,dist 0 (w v ⟨n,s⟩ 1)^2=f n):
  dist 0 x^2=r:=by
 rw [← D.hall.norm_R (Classical.arbitrary D.Spot).val x]
 exact (D.heard_zero _).dist_sq (h.hears _) hf (e.mono fun _ h => h _)
end Hovers
end Stock
end BSD.H.Sync
end CurveBSD
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Sync
open H2 Approx Row CAT
open Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2 (Level)
open scoped NumberField
open Raw
private lemma complementary {G:Rig} {X:Raw G} [X.AllTight]
  {A:G} {a b x y:X.pt A} (lx:a≤x) (ly:a≤y)
  (ux:x≤b) (uy:y≤b)
  (e:dist x y=dist a b):x⊓y=a∧x⊔y=b:=by
 have h:=dist_sq_add_of_le (le_inf lx ly) (inf_le_left.trans ux)
 have k:=dist_sq_add_of_le (x:=x⊓y) (inf_le_left.trans le_sup_left) (sup_le ux uy)
 rw [dist_comm (_⊓_) (_⊔_),(near _ _).dist_sup_inf,e] at k
 constructor
 · rw [← dist_eq_zero,dist_comm]
   apply sq_eq_zero_iff.mp
   linarith only [h,k,
    sq_nonneg (dist a (x⊓y)),sq_nonneg (dist (x⊔y) b)]
 · rw [← dist_eq_zero]
   apply sq_eq_zero_iff.mp
   linarith only [h,k,
    sq_nonneg (dist a (x⊓y)),sq_nonneg (dist (x⊔y) b)]
variable {F:Level} {D:Stock F}
namespace Stock
variable {A B C X Y T:G F} {b:ℝ}
namespace Flies
variable {s:SumFrame A B X} {g:InkMat A B} {x:D.sky.pt X}
 (h:D.Flies x (Line.path D s g b)) (hb:0<b)
include h
lemma volume_line:vol x=share A B*b:=
 h.volume (.of_forall fun _ _ _ => by simp [Line.path,Line.vol])
include hb
lemma aboveData:Over s.swap b x:=by
 have lx:=flies_zero.le h (fun _ ht => .of_forall fun _ _ _ =>
  Line.nonneg _ _ _ _ (mul_nonneg hb.le ht))
 have ux:=h.le (flies_zero.shift b) (fun t ht => .of_forall fun _ _ _ => by
  rw [mul_comm t b]
  exact Line.bound _ _ _ _ (mul_nonneg hb.le ht))
 let y:D.sky.pt X:=(BSD.H2.Raw.blk _ s 0 (H2.shift b 0))
 have ly:0≤y:=by
  simpa [y] using blk_mono (X:=D.sky) s (x:=0) le_rfl (le_shift_self hb.le 0)
 have uy:y≤H2.shift b 0:=by
  rw [← blk_zero _ s, ← blk_shift]
  exact blk_mono _ (le_shift_self hb.le 0) le_rfl
 have e:Dist.dist x y=b:=
  h.dist (flies_zero.blk (flies_zero.shift b) s) (fun t ht => .of_forall fun _ _ _ => by
   rw [mul_comm t b]
   exact Line.apart _ _ _ _ (mul_nonneg hb.le ht))
 obtain ⟨i,u⟩:=complementary lx ly ux uy (by
  rw [e,dist_comm]
  simp [dist_shift_self,abs_of_pos hb])
 constructor
 · rw [blk_swap]; exact i
 · rw [blk_swap]; exact u
 · rw [h.volume_line,mul_left_comm, ← sq]
   have d:Dist.dist (ev 1 x) 0 = √(share A B*b^2):=
    (h _ zero_le_one).dist_eq has_zero (.of_forall fun _ _ _ => by
     simp only [stop,Line.path,mul_one]
     rw [← Real.sqrt_sq dist_nonneg,Line.norm])
   rw [dist_comm,norm_ev zero_le_one,one_mul] at d
   rw [d,Real.sq_sqrt (mul_nonneg (share_pos ..).le (sq_nonneg _))]
end Flies
lemma Hovers.aboveData {s:SumFrame A B X} {g:InkMat A B}
  {x:D.hall.gen.pt X} (h:D.Hovers x (Line.path D s g b)) (hb:0<b):
  Over s.swap b x:=by
 have o:=h.flies.aboveData hb
 exact ⟨Subtype.ext o.inter,Subtype.ext o.union,o.moment⟩
section Peel
open Reg (mat)
variable {s:SumFrame A B X} {t:SumFrame X C Y} {r:SumFrame B C T}
 {g:InkMat A B} {j:InkMat A T}
private lemma peel_line {y:D.sky.pt Y}
  (wide:D.Flies y (Line.path D (t.assoc s r) j b))
  (e:(BSD.H.Row.Mat.mm (mat r.fst) j)=g) (hb:0<b):
  D.Flies ((BSD.H2.Raw.proj _) t y) (Line.path D s g b):=by
 obtain ⟨x,hx⟩:=(Line.stem D s g hb).flies
 have car:Carry y t.fst x:=wide.carry hx (fun _ hu => .of_forall fun _ _ _ =>
  Line.carry _ _ _ _ (mul_nonneg hb.le hu) _ _ _ (.of_forall fun _ => by
   rw [Line.peel _ _ _ _ _ e,Line.test_col];rfl))
 have le:(BSD.H2.Raw.proj _) t y≤x:=by
  refine carry_id.mp ?_
  refine (Raw.grade t y).push.mpr ?_
  simpa only [Category.comp_id] using car
 have rst_y:(BSD.H2.Raw.restr _) t y=0:=by
  have o:=wide.aboveData hb
  have h:=congrArg ((BSD.H2.Raw.restr _) t) o.inter
  have axis:(shift b 0:D.sky.pt T)=(BSD.H2.Raw.blk _ r (shift b 0) (shift b 0)):=by
   rw [blk_shift,blk_zero]
  rw [blk_swap,restr_inf,axis,blk_assoc,restr_blk,restr_zero] at h
  have upper:=D.sky.restr_mono t o.le
  rw [restr_shift,restr_zero] at upper
  rwa [inf_eq_left.mpr upper] at h
 have volume_eq:vol ((BSD.H2.Raw.proj _) t y)=vol x:=by
  apply mul_left_cancel₀ (wt_pos X).ne'
  have m:=wt_vol_grade t y
  rw [rst_y,vol_zero,mul_zero,add_zero,wide.volume_line,
   ← mul_assoc,(t.assoc s r).wt_share] at m
  rw [m,hx.volume_line,← mul_assoc,s.wt_share]
 rwa [(near _ _).eq_of_vol le volume_eq]
lemma Hovers.peel {y:D.hall.gen.pt Y}
  (wide:D.Hovers y (Line.path D (t.assoc s r) j b))
  (e:(BSD.H.Row.Mat.mm (mat r.fst) j)=g) (hb:0<b):
  D.Hovers ((BSD.H2.Raw.proj _) t y) (Line.path D s g b):=
 peel_line wide.flies e hb
end Peel
def Voucher (D:Stock F) (w:D.Path X) (k:ℝ):=
 ∃ x,D.Hovers x w∧D.hall.h x ≤ ↑(k/wt X:ℝ)
lemma voucher_gen (D:Stock F) {w:D.Path X} {k} (h:Gen w (k/wt X)):
  D.Voucher w k:=
 (D.hovers_gen h).imp fun _ e => ⟨e,e.price h⟩
lemma Voucher.peel {s:SumFrame A B X} {t:SumFrame X C Y} {r:SumFrame B C T}
  {g:InkMat A B} {j:InkMat A T} {k}
  (wide:D.Voucher (Line.path D (t.assoc s r) j b) k)
  (e:(BSD.H.Row.Mat.mm (Reg.mat r.fst) j)=g) (hb:0<b):
  D.Voucher (Line.path D s g b) k:=by
 obtain ⟨y,h,p⟩:=wide
 refine ⟨_,h.peel e hb,(Cost.smul_le_iff (shareN_ne X C)).mp ?_⟩
 apply (le_add_of_nonneg_right ?_).trans ((D.hall.h_grade t y).trans (p.trans ?_))
 · simpa using Cost.smul_le (D.hall.h_nonneg ((BSD.H2.Raw.restr _) t y)) (shareN C X)
 rw [Cost.smul_coe,coe_shareN,WithTop.coe_le_coe,
  ← t.wt_share,mul_div_assoc']
 rw [mul_comm (wt Y),mul_div_mul_left _ _ (share_pos ..).ne']
open Classical in
def request (D:Stock F) (w:D.Path X):D.hall.gen.pt X:=
 if h : ∃ x,D.Hovers x w then h.choose else 0
lemma Voucher.honored {w:D.Path X} {k} (h:D.Voucher w k):
  D.Hovers (D.request w) w:=by
 have e : ∃ x,D.Hovers x w:=h.imp fun _ => And.left
 rw [request,dite_eq_left e]
 exact e.choose_spec
lemma Voucher.price {w:D.Path X} {k} (h:D.Voucher w k):
  D.hall.h (D.request w) ≤ ↑(k/wt X:ℝ):=by
 obtain ⟨x,e,m⟩:=id h
 rw [h.honored.unique e]
 exact m
end Stock
namespace Etching
open Mat
variable (p:Etching D) {r:Rate} {M N:Family F r} {a:ℕ → F} {w:ℝ}
lemma pair_voucher (hM:Eligible p.speed M) (hN:Eligible p.speed N)
  (hw:0<w) (mx:Mat.Lead p.speed a M w) (ny:Mat.Lead p.speed a N w):
  D.Voucher (p.pair M N) (p.b^2*w):=by
 have wtQ:wt (p.Q r)=4:=by
  unfold wt
  change ((4:ℕ):ℝ)=_
  norm_num
 have h:D.Voucher (p.extra M N a) (p.b^2*w):=by
  apply D.voucher_gen
  rw [wtQ]
  exact p.generated hM hN hw mx ny
 unfold extra wide at h
 exact h.peel (p.drop_three ..) p.pos
lemma graph_voucher (hM:Eligible p.speed M)
  (hw:0<w) (mx:Mat.Lead p.speed a M w):
  D.Voucher (p.graph M) (p.b^2*w):=by
 have h:=p.pair_voucher hM hM hw mx mx
 unfold pair long at h
 exact h.peel (p.drop_two ..) p.pos
lemma pair_point (hM:Eligible p.speed M) (hN:Eligible p.speed N):
  D.Hovers (D.request (p.pair M N)) (p.pair M N):=by
 obtain ⟨_,_,hw,mx,ny⟩:=common_lead hM hN
 exact (p.pair_voucher hM hN hw mx ny).honored
lemma graph_point (hM:Eligible p.speed M):
  D.Hovers (D.request (p.graph M)) (p.graph M):=by
 obtain ⟨_,_,_,hw,mx⟩:=hM.exists_lead
 exact (p.graph_voucher hM hw mx).honored
lemma calibrate (s:D.Spot) {t}
  (ha:Tag p.speed a) (d:CurveBSD.BSD.H.Mat.Deep p.speed a s.val w) (ht:0<t) (lt:t<w):
  D.hall.R s.val (CAT.scale t (D.request (p.graph (times 1 a)))) =
   (BSD.H2.Raw.blk _ (p.double 1) 0 (shift (p.b*t) 0)):=by
 refine ((p.graph_point ha).hears_scale s ht.le).eq
  ((D.heard_zero s).blk ((D.heard_zero s).shift _) (p.double 1)) ?_
 filter_upwards [eventually_tick.mp (p.sharp ha d ht lt)] with n hi r
 unfold Stock.stop graph Line.path
 rw [Line.flat (p.short 1) (p.castM (times 1 a)) D.σ (v:=s.val) ⟨n,r⟩
  (mul_nonneg p.pos.le ht.le) hi,short,blk_swap]
lemma apply:Nonempty (Mark (D.s:Set (FPlace F)) D.hall.toSystem D.hall.h p.b):=by
 exact ⟨{
  toSpine:=p.spine
  speed:=p.speed
  graph M:=D.request (p.graph M)
  pair M N:=D.request (p.pair M N)
  over_graph hM:=(p.graph_point hM).aboveData p.pos
  over_pair hM hN:=(p.pair_point hM hN).aboveData p.pos
  carry hM hN hL h:=
   (p.pair_point hM hN).carry (p.graph_point hL) (fun t ht =>
    (eventually_tick.mp (p.push hM hN hL h)).mono fun _ k _ _ =>
     Line.carry _ _ _ _ (mul_nonneg p.pos.le ht) _ _ _ k)
  scalar r a h:=
   (p.graph_point (h.times r)).eq
    ((Stock.hovers_zero.ten (p.graph_point h)).act _) (fun t ht =>
    .of_forall fun _ _ _ => p.scalar _ _ _ _ ht)
  calibration hv _ _ _:=p.calibrate ⟨_,hv⟩
  price_graph:=by
   intro r M a w hM hw mx
   have wtB:wt (p.B r)=2:=by
    unfold wt
    change ((2:ℕ):ℝ)=_
    norm_num
   rw [← wtB]
   exact (p.graph_voucher hM hw mx).price
  price_pair:=by
   intro r M N a w hM hN hw mx ny
   have wtC:wt (p.C r)=3:=by
    unfold wt
    change ((3:ℕ):ℝ)=_
    norm_num
   rw [← wtC]
   exact (p.pair_voucher hM hN hw mx ny).price
 }⟩
end Etching
lemma Stock.markable (D:Stock F):
  Markable (D.s:Set (FPlace F)) D.hall.toSystem D.hall.h:=
 fun b hb => Etching.apply (D:=D) ⟨b,hb⟩
end CurveBSD.BSD.H.Sync
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Loops
open Filter Filter Topology H2 Row Approx Sync
open CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
variable {F:Type} [Field F] [NumberField F] [Places F]
 {v:FPlace F} (σ:Scale) (z:Site v)
 {τ:Option Scale} {A:Label τ}
abbrev Tune (p:Nat.Primes) (A:Label τ):=
 ∀ n:ℕ,Loop (CPlus p) (A n)
def amp {p:Nat.Primes} (x:Tune p A):Scroll (rows A) (CPlus p):=
 fun i => (Loop.pi (fun _:Fin i.N => x i.n)).reel i.R i.t
@[simp] lemma amp_zero (p:Nat.Primes) (A:Label τ):
  amp (0:Tune p A) = .origin (rows A):=by
 funext i
 simp [amp]
def listen (x:Tune v.p A):
  (z.siteMap σ).RowType ((labels τ F).obj A):=
 fun i => amp x i.toTick
private lemma site_ev {P:Draw v → Prop}
  (h : ∀ᶠ R in uMany.toFilter, ∀ᶠ N in uMany.toFilter,
   ∀ᶠ t in (z.sample (R,N)).u.toFilter,P (t.draw ⟨z.n,R,N⟩)):
  ∀ᶠ i in z.u.toFilter,P i:=h
lemma listen_near (x:Tune v.p A):
  (z.siteMap σ).Near (listen σ z x):=by
 intro ε h
 apply site_ev
 refine Eventually.of_forall fun R => ?_
 obtain ⟨c,b⟩:=(x z.n).close R
 filter_upwards [((tendsto_U_N σ z.n R).const_mul_atTop h).eventually
  (eventually_ge_atTop c)] with N a
 exact Eventually.of_forall fun _ => Loop.on_reel_pi (fun _ => b.mono a) _
private lemma site_limit {Y:Type*} [TopologicalSpace Y] {f:Draw v → Y} {y}
  (g:ℕ+ → Y) (h:ℕ+ → ℕ+ → Y)
  (l:Tendsto g uMany (𝓝 y)) (m : ∀ R,Tendsto (h R) uMany (𝓝 (g R)))
  (k : ∀ R N,Tendsto (fun t:Toss v => f (t.draw ⟨z.n,R,N⟩))
   (z.sample (R,N)).u (𝓝 (h R N))):
  Tendsto f z.u (𝓝 y):=by
 intro s hs
 obtain ⟨t,ht,op,yt⟩:=mem_nhds_iff.mp hs
 apply site_ev
 filter_upwards [l.eventually (eventually_mem_set.mpr (op.mem_nhds yt))] with R h₁
 filter_upwards [(m R).eventually (eventually_mem_set.mpr (op.mem_nhds h₁))] with N h₂
 exact k R N (mem_of_superset (op.mem_nhds h₂) ht)
private def lens (p:Pick v):Lens (Toss v) (CPlus v.p) where
 u:=p.u
 t:=Toss.t
 grow:=uTemp_real.comp p.temp
 atStep i:={
  Ω:=Unit
  mean:=Mean.eval ()
  p _:=(supply F).loc v i.t i.ω
  tf _:=⟨(supply F).loc_realizes _ _ _,(supply F).loc_temp _ _ _,(supply F).loc_large _ _ _,
   (supply F).loc_invariant v i.t i.ω⟩ }
private lemma Price.bill (p:Pick v) {D:Type} [Finite D]
  {x:Reel Temp (CPlus v.p) D} {a} (h:Price x a)
  (u c:ℝ) (q:Toss v → EReal)
  (e : ∀ i:Toss v,(x i.t).price ((supply F).loc v i.t i.ω)/(u:EReal)-c=q i):
  Tendsto q p.u (𝓝 ((a/u-c:ℝ):EReal)):=by
 obtain ⟨g,val⟩:=h (lens p)
 rw [← val]
 apply (EReal.tendsto_coe.mpr ((g.limit.div_const u).sub_const c)).congr'
 filter_upwards [g.ok] with i w
 have hb:(x i.t).Bdd ((supply F).loc v i.t i.ω):=w.bdd ()
 rw [EReal.coe_sub,EReal.coe_div, ← e,hb.price_eq]
 rfl
def back {K D:Type} [NormedField K] (x y:Loop K D) (R:ℕ+) (H:ℝ):=
 Reel.shift (fun _ => -(H)•(east:Base)) (x.reel R)*y.reel R
private lemma Price.back {K D:Type} [NormedField K] [Finite D]
  {x y:Loop K D} {R H a} (h:Price (x.meet y R H) a):
  Price (back x y R H) a:=by
 have:=h.shift (fun _ => -(H)•(east:Base))
 have e:((fun _:Temp => H•(east:Base))+(fun _ => -(H)•(east:Base)))=0:=by
  funext; simp
 rwa [Loop.meet,map_mul,Reel.shift_shift,e,Reel.shift_zero] at this
private lemma copy_price {K D:Type} [NormedField K] [Finite D]
  {x y:Loop K D} {R H a} (h:Price (x.meet y R H) a) (N:ℕ):
  Price ((Loop.pi (fun _:Fin N => x)).meet (Loop.pi fun _ => y) R H) (N*a):=by
 rw [Loop.meet_pi]
 simpa using Price.pi (fun _:Fin N => h)
private lemma logcard (i:Draw v) (A:Label τ):
  Real.log (((labels τ F).obj A).shape.pull (z.siteMap σ).σ |>.card i) =
   i.N*Real.log (Nat.card (A i.n)):=by
 rw [Shape.card, ← Nat.card_eq_fintype_card]
 change Real.log (Nat.card (Fin i.N → A i.n))=_
 rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow]
private lemma bill_step (x y:Tune v.p A) {R N:ℕ+} {J a:ℝ}
  (h:Price ((x z.n).meet (y z.n) R (U σ ⟨z.n,R,N⟩*J)) a):
  Tendsto (fun t => (z.siteMap σ).bill (listen σ z x) (listen σ z y) J
    (Toss.draw ⟨z.n,R,N⟩ t))
   (z.sample (R,N)).u
   (𝓝 ((N*a/U σ ⟨z.n,R,N⟩-J*(N*Real.log (Nat.card (A z.n))):ℝ):EReal)):=by
 apply Price.bill _ (copy_price h N).back
 intro i
 rw [Setup.bill,logcard]
 rfl
def power (σ:Scale) (n:ℕ) (b:ℝ):=
 b/((σ.k n:ℝ)^2*σ.s n)
@[simp] lemma power_zero (n):power σ n 0=0:=by simp [power]
private lemma normalized (n:ℕ) (R:ℕ+) {b B J:ℝ} (j:0<J) {f:ℝ → ℝ}
  (h:Tendsto (fun H => 4*H*(f H-B*H)) atTop (𝓝 b)):
  Tendsto (fun N:ℕ+ =>
    N*f (U σ ⟨n,R,N⟩*J)/U σ ⟨n,R,N⟩-J*(N*B))
   uMany (𝓝 (power σ n b/(2*J))):=by
 let k:ℝ:=σ.k n
 let s:=σ.s n
 apply (((h.comp ((tendsto_U_N σ n R).atTop_mul_const j)).div_const (k^2*s)).div_const
  (2*J)).congr
 intro N
 have k0:0<k:=Nat.cast_pos.mpr (σ.k_pos n)
 have s0:0<s:=σ.s_pos n
 let u:=U σ ⟨n,R,N⟩
 have u2:u^2=k^2*(s*N/2):=by
  change (k*Real.sqrt (s*N/2))^2=_
  rw [mul_pow,Real.sq_sqrt (by positivity)]
 have hu:0<u:=U_pos ..
 change 4*(u*J)*(f (u*J)-B*(u*J))/(k^2*s)/(2*J) =
  N*f (u*J)/u-J*(N*B)
 field_simp
 linear_combination 4*(f (u*J)-B*(u*J))*u2
lemma quote_listen {x y:Tune v.p A} {b:ℝ} (h:(x z.n).Earn (y z.n) b)
  (J:ℝ) (j:0<J):
  (z.siteMap σ).quote (listen σ z x) (listen σ z y) J=(power σ z.n b/(2*J):ℝ):=by
 obtain ⟨e,l,h⟩:=h
 choose f p t using h
 apply Tendsto.limUnder_eq
 apply site_limit z (fun R => ((power σ z.n (e R)/(2*J):ℝ):EReal))
  (fun R N => ((N*f R (U σ ⟨z.n,R,N⟩*J)/U σ ⟨z.n,R,N⟩ -
   J*(N*Real.log (Nat.card (A z.n))):ℝ):EReal))
 · exact EReal.tendsto_coe.mpr (((l.mono_left uMany_top).div_const _).div_const _)
 · exact fun R => EReal.tendsto_coe.mpr (normalized σ z.n R j (t R))
 · exact fun R _ => bill_step σ z x y (p R _ (mul_pos (U_pos ..) j))
@[simp] lemma listen_zero:
  listen σ z (0:Tune v.p A) = .origin _:=by
 unfold listen
 rw [amp_zero]
 rfl
lemma pair_listen {x:Tune v.p A} (h:(x z.n).Act):
  (z.siteMap σ).Pair (listen σ z x) (listen σ z x):=by
 refine ⟨listen_near σ z x,listen_near σ z x,fun J j => ?_,fun J j => ?_,fun J j => ?_⟩
 · rw [quote_listen _ _ h.self J j]
   simp
 · rw [← listen_zero,quote_listen _ _ h.left.choose_spec J j]
   simp
 · rw [← listen_zero,quote_listen _ _ h.right.choose_spec J j]
   simp
def play (x:Tune v.p A):(stage σ z).geo.pt ((labels τ F).obj A):=
 (stage σ z).eval _ (listen σ z x)
@[simp] lemma play_zero:
  play σ z (0:Tune v.p A)=0:=by
 rw [play,listen_zero,Stage.eval_origin]
abbrev radio (σ:Scale) (z:Site v) (τ:Option Scale):=
 (stage σ z).geo.toDevice.pull (labels τ F)
namespace Tune
variable {p:Nat.Primes} {B:Label τ}
def act (x:Tune p A) (e:A ≅ B):Tune p B:=
 fun n => (x n).pull (e.hom.e n).symm
def tensor (x:Tune p A) (y:Tune p B):Tune p (A ⊗ B):=
 fun n => (x n).tensor (y n)
lemma amp_act (x:Tune p A) (e:A ≅ B) (i:Tick):
  amp (act x e) i =
   Factor.pull (Labeling.permTape e.hom i.toShot).symm (amp x i):=by
 unfold amp act
 rw [Loop.reel_pi,Loop.reel_pi]
 simp
lemma amp_tensor (x:Tune p A) (y:Tune p B) (i:Tick):
  amp (tensor x y) i =
   Factor.pull (Labeling.zip A B i.toShot).symm ((amp x).tensor (amp y) i):=by
 change (Loop.pi (fun _:Fin i.N => (x i.n).tensor (y i.n))).reel _ _=_
 simp [amp,Finset.prod_mul_distrib]
 rfl
private lemma eval_perm {X Y:G F} (e:X.Renum Y)
  {x:(z.siteMap σ).RowType X} {y:(z.siteMap σ).RowType Y}
  (h:(z.siteMap σ).Aligned x)
  (g : ∀ i,y i=Factor.pull (e.reix i.toTick).symm (x i)):
  (stage σ z).eval _ y=(BSD.H2.Device.act _ (Reg.perm e) ((stage σ z).eval _ x)):=by
 rw [← Stage.eval_act _ _ h]
 congr 1
 funext i
 rw [Reg.mat_perm_hom,SiteMap.map_perm,Scroll.act_reindex_apply]
 exact g i
variable {x:Tune v.p A} {y:Tune v.p B}
lemma play_act (h:(x z.n).Act) (e:A ≅ B):
  play σ z (act x e)=(radio σ z τ).act e (play σ z x):=by
 change _=(BSD.H2.Device.act _ ((labels τ F).mapIso e) (play σ z x))
 rw [label_iso]
 apply eval_perm _ _ _ (pair_listen σ z h).aligned
 intro i
 exact amp_act x e i.toTick
lemma play_tensor (h:(x z.n).Act) (g:(y z.n).Act):
  play σ z (tensor x y)=(radio σ z τ).ten (play σ z x) (play σ z y):=by
 change _=(BSD.H2.Device.act _ (Functor.Monoidal.μIso (labels τ F) A B) (((BSD.H2.Device.ten _ (play σ z x) (play σ z y)))))
 have a:=pair_listen σ z h
 have b:=pair_listen σ z g
 unfold play
 rw [label_μIso,← Stage.eval_tensor _ _ _ a.aligned b.aligned]
 apply eval_perm _ _ _ ((stage σ z).pair_tensor _ _ a b).aligned
 intro i
 exact amp_tensor x y i.toTick
end Tune
end CurveBSD.BSD.H.Loops
end
section
open Filter
namespace CurveBSD.BSD.H.Approx
open Row Flat P2 Filter Filter Topology
open P2.Count (Scale)
open scoped NumberField ENNReal Classical
structure Prism (F:Type) [Field F] [NumberField F] [Places F]
  (D:Type) [Fintype D] extends AdelicAtlas (supply F).toSampling D where
 same (v t i) (a:Ten Base (CPlus v.p)):
  loc v t i (a.push (Space.ofBase D)) =
   (supply F).loc v t i (a.push (Space.ofBase _))
namespace Prism
variable {F D:Type} [Field F] [NumberField F] [Places F] [Fintype D]
 {v:FPlace F} (g:Prism F D)
lemma exists_prism:Nonempty (Prism F D):=by
 obtain ⟨a,-,h⟩:=(supply F).extensions D
 exact ⟨⟨a,h⟩⟩
def scalar:Gauss.SVal D:=Gauss.axisVal east g.geo
lemma geom:Gauss.Geometric g.scalar:=
 Gauss.axisVal_geometric _ _ g.geo_realizes g.geo_triv g.geo_homogeneous
variable (σ:Scale) (z:Site v) {d:ℝ}
def filterTF (d:ℝ) (i:Draw v):TF (Space Base D) (CPlus v.p):=
 let L:=U σ i.toShot
 (((g.loc v i.t i.ω).pull (Space.dilate L)).pull (Space.dilate d)).scale L⁻¹
  (inv_pos.mpr (U_pos ..))
def tune (hd:0<d):Stereo (z.siteMap σ).hub (Space Base D) where
 inc x:=Space.ofBase D (d⁻¹•x)
 p i:=g.filterTF σ d i.1
 compat i a:=by
  change _=(z.siteMap σ).base i.1 a
  simp only [filterTF,TF.scale_apply,TF.pull_apply,Setup.base,Ten.push_push,Space.dilate_ofBase,
   smul_inv_smul₀ hd.ne']
  let b:=a.push (fun x => U σ i.1.toShot•x)
  have k:=congrArg (wbScale (U σ i.1.toShot)⁻¹) (g.same v i.1.t i.1.ω b)
  simp only [b,Ten.push_push] at k
  exact k
lemma tuned_real (hd:0<d) (a:Ten (Space Base D) F) (h : ∀ w,a.BasicAt w):
  Tendsto (fun i => ((g.tune σ z hd).p i).real (a.mapCoeff (CPlus.embed v)))
   (z.siteMap σ).hub.u (𝓝 (d*g.geo.real a)):=by
 have k:=z.tensor g.toAdelicAtlas σ (a.push (Space.dilate d)) h
 rw [g.geo_homogeneous hd] at k
 simp only [tune,filterTF,TF.scale_real,TF.pull_real]
 simp only [div_eq_inv_mul] at k
 exact k.comp (z.siteMap σ).outer
lemma tuned_weight (hd:0<d) (a:Ten (Space Base D) F) (h : ∀ w,a.BasicAt w):
  weight (z.siteMap σ).hub.u d 0
   (fun i => (g.tune σ z hd).p i (a.mapCoeff (CPlus.embed v))) =
    ENNReal.ofReal (wbExp (g.geo a)):=by
 have nz:(a.mapCoeff (CPlus.embed v)).NZ ↔ a.NZ:=by
  rw [Ten.nz_iff,Ten.nz_iff]
  exact exists_congr fun i => show CPlus.embed v (a.val i)≠0 ↔ _ by simp
 by_cases ha:a.NZ
 · simp only [weight,Pi.zero_apply,neg_zero,WithBot.coe_zero,add_zero,
    ← TF.coe_real _ ha, ← TF.coe_real _ (nz.mpr ha),fire_coe,wbExp_coe]
   have k:=ENNReal.tendsto_ofReal ((g.tuned_real σ z hd a h).div_const d).rexp
   rw [mul_div_cancel_left₀ _ hd.ne'] at k
   exact k.limUnder_eq
 · simp [(TF.eq_bot_iff _ _).mpr ha,(TF.eq_bot_iff _ _).mpr (mt nz.mp ha),weight_bot]
variable {I:Type} [Fintype I] (S:Gauss.Format (Gauss.Point D) I) (hd:0<d)
def frame:=S.asH.map (Gauss.axisPlace east)
lemma tuned_int (x:I → ℤ):
  weight (z.siteMap σ).hub.u d 0
   (fun i => ((g.tune σ z hd).p i).on (frame S) (fun y => ↑(x y))) =
   ENNReal.ofReal (g.scalar S fun y => ↑(x y)):=by
 rw [scalar,Gauss.axisVal_eq]
 simp only [Rat.cast_intCast]
 let a:Ten (Space Base D) F := .of (frame S) (fun y => ↑(x y))
 have map:a.mapCoeff (CPlus.embed v)=Ten.of (frame S) (fun y => ↑(x y)):=by
  exact congrArg (Ten.of (frame S)) (funext fun y => map_intCast (CPlus.embed v) (x y))
 have h:=g.tuned_weight σ z hd a (fun w y => by
  change ‖algebraMap F w.Completion (↑(x y))‖ ≤ 1
  rw [← CPlus.norm_embed]
  simpa using norm_coeff w (↑(x y)))
 rw [map] at h
 exact h
def tip (D:Type):=Space.ofBase D east.val
abbrev dial:Pulse (z.siteMap σ).hub:=⟨Row.rev east,d,hd⟩
@[simp] theorem inc_remote:
  (g.tune σ z hd).inc (dial σ z hd).remote=tip D:=
 by
  simp [tune,tip,Pulse.remote,pos,inv_smul_smul₀ hd.ne']
@[simp] theorem inc_zero:(g.tune σ z hd).inc 0=0:=by simp [tune]
def forecast {α β:Type} [Fintype α] [Fintype β]
  (s:I → Matrix α β ℤ):=
 g.scalar (S.prod (Gauss.ends β α)) (fun y => ↑(Stereo.board s y))
lemma live {α β:Type} [Fintype α] [Fintype β] (s:I → Matrix α β ℤ):
  (g.tune σ z hd).play (dial σ z hd) (frame S) (fun i => cloth (s i))=ENNReal.ofReal (g.forecast S s):=by
 have h:=g.tuned_int σ z (S.prod (Gauss.ends β α)) hd (Stereo.board s)
 rw [Stereo.live_cloth,inc_zero,inc_remote]
 rw [frame,Gauss.ends,Gauss.Format.asH_prod,Gauss.Format.asH_prod,Gauss.Format.asH_leg,
  Gauss.Format.asH_leg,Format.map_prod,Format.map_prod,Format.map_leg,Format.map_leg,
  Gauss.axisPlace_e,Gauss.axisPlace_zero] at h
 exact h
lemma box (f:I → ℤ):
  (g.tune σ z hd).play (dial σ z hd) (frame S) (fun i => cloth (Pulse.box f i)) =
   ENNReal.ofReal (g.scalar S fun i => ↑(f i)):=by
 rw [live,forecast]
 congr 1
 exact g.geom.toScalar.reindex_of_eq
  { toFun:=Prod.fst
    invFun:=fun i => (i,(),()) }
  (and_iff_left (by exact ⟨fun _ => rfl,fun _ => rfl⟩)) (fun _ => rfl)
def universal (F:Type) [Field F] [NumberField F] [Places F]:Set H2.Law:=
 {L | ∀ (v:FPlace F) σ (z:Site v) m,((z.siteMap σ).venue m).raw.Obeys L}
lemma tag_eq (T:Finset (Gauss.Point D)):
  tagWidth g.scalar T=g.geo.width (T.image (Gauss.axisPlace east)):=by
 rw [← TF.pull_width,tagWidth,scalar,Gauss.axisVal_eq,Gauss.Format.asH_pi]
 let t:=Ten.diag F T Bool
 rw [show (fun x:T → Bool => ((if ∃ i,x=fun _ => i then 1 else 0:ℚ):F))=t.val by
  funext x; dsimp only [t]; split <;> simp]
 let p:=g.geo.pull (Gauss.axisPlace east)
 change Real.log (wbExp (p t))/Real.log 2=p.width T
 rw [← p.coe_real (Ten.diag_nz _ _),wbExp_coe,Real.log_exp]
 rfl
lemma width_limit (T:Finset (Space Base D)):
  Tendsto (fun i => ((g.tune σ z hd).p i).width T) (z.siteMap σ).hub.u
   (𝓝 (d*g.geo.width T)):=by
 have h:=g.tuned_real σ z hd (Ten.diag F T Bool) (fun w x => by
  rw [Ten.diag_val]
  split <;> simp)
 rw [Ten.mapCoeff_diag (CPlus.embed v)] at h
 simp only [TF.width,← mul_div_assoc]
 exact h.div_const _
lemma heats:Heats g.scalar (universal F):=by
 intro T h0 h1
 let U:=T.image (Gauss.axisPlace east)
 have hx:0∈U:=Finset.mem_image.mpr ⟨_,h0,Gauss.axisPlace_zero _⟩
 have hy:tip D∈U:=Finset.mem_image.mpr ⟨_,h1,Gauss.axisPlace_e _⟩
 rw [g.tag_eq]
 have hw:1≤g.geo.width U:=by
  refine le_trans ?_ (g.geo.dist_le_width hx hy)
  rw [g.geo_realizes]
  change 1≤dist (Space.ofBase D 0) (Space.ofBase D east.val)
  rw [Space.isometry_ofBase.dist_eq,dist_zero_left,east.property]
 refine ⟨hw,?_⟩
 intro E hs ht hf M hM v σ z m
 have hl:0<E.price g.scalar:=g.geom.toScalar.pos _ (by simpa [funext_iff] using ht)
 have hk:0<E.budget g.scalar:=g.geom.toScalar.pos _ (by simpa [funext_iff] using hs)
 let s i:=Matrix.of fun a b => E.s (i,b,a)
 refine Venue.concert E.t s (fun _ _ _ => rfl) (w:=g.geo.width U) hl hk ?_ hM rfl rfl
 intro d hd
 refine ⟨_,g.tune σ z hd,frame E.F,?_,g.box σ z E.F hd E.t,g.live σ z E.F hd s⟩
 refine Stereo.control _ (dial σ z hd) _ (zero_lt_one.trans_le hw) U
  ((E.F.asH_on.mpr hf).map (fun _ k => Finset.mem_image_of_mem _ k))
  (by rwa [inc_zero]) (by rwa [inc_remote]) (g.width_limit σ z hd U)
private lemma small_const {I J R K:Type} [CommRing R] [NormedField K]
  (s:SiteMap I R J K) {x:K} (hx:x≠0):
  s.hub.Small (fun _ => x):=by
 have k:=tendsto_const_nhds (x:=Real.log ‖x‖) |>.div_atTop s.scale
 have l:=Cheap.of_zero (k.comp s.outer)
 exact l.mono (fun i => le_of_eq (s.temp_base _ _ hx))
lemma warm:Warm (universal F) where
 division n hn v σ z m:=by
  have h:(n:CPlus v.p)≠0:=Nat.cast_ne_zero.mpr hn.ne'
  let a:(z.siteMap σ).Sample → CPlus v.p:=fun _ => (↑n:CPlus v.p)⁻¹
  exact Venue.division (L:=divisionLaw n) (0:Fin 1) n a
   (small_const _ (inv_ne_zero h))
   (funext fun _ => by simp [a,h]) (by simp [divisionLaw]) rfl rfl
 choice D _ _:=by
  obtain ⟨g⟩:=exists_prism (F:=F) (D:=D)
  refine ⟨g.scalar,g.geom,?_,g.heats⟩
  rw [scalar,Gauss.axisVal_reversed _ _ g.geo_invariant]
  exact g.geom
lemma result (F:Type) [Field F] [NumberField F] [Places F]:
  Warm {L | ∀ (v:FPlace F) σ (z:Site v) m,(z.atlas σ m).geo.Obeys L}:=by
 refine (warm (F:=F)).mono fun L h v σ z m => ?_
 rw [Site.atlas,stage_eq]
 exact H2.Raw.obeys_completion _ (h v σ z m)
end Prism
end CurveBSD.BSD.H.Approx
end
namespace CurveBSD.BSD.H.Approx
variable (F:Type) [Field F] [NumberField F] [Places F]
def code:Set H2.Law:=
 {L | ∀ (v:FPlace F) σ (z:Site v) m,(z.atlas σ m).geo.Obeys L}
lemma warm_code:Warm (code F):=by
 exact Prism.result F
end CurveBSD.BSD.H.Approx
section
open Filter
namespace CurveBSD.BSD.H.Approx.Transfer.Gap
open Filter Filter MeasureTheory Topology Packet P2 Model
open scoped RealInnerProductSpace NumberField
open scoped Classical
variable {F:Level}
open Reel
variable (g:Gap F) {I:Type} [Fintype I] {c:ℝ}
open scoped NNReal
variable (Y:g.Pad I) (u:Submean F)
def addRead (p:g.Row I×(I → 𝓞 g.D.K)):I → 𝓞 g.D.K:=g.word p.1+p.2
def mid:Mid F (g.Row I):=
 Mid.plus Y (.record g.tap.place g.addRead)
lemma height_mid:(g.mid Y).height≤Y.height:=Mid.height_plus ..
def both (p:g.Row I×Y.Label):I → 𝓞 g.D.K:=
 g.word p.1+Y.sym p.2
def join (c:ℝ) (B:Desk u (g.Row I)):Desk u (g.Row I×Y.Label):=
 pair B (packet g Y u c)*recAt (c•g.tap) (g.both Y)
def joint (c:ℝ) (C:Desk u (g.Row I)):=
 g.join Y u c (C*recAt (c•g.A) id)
lemma run_mid (c:ℝ≥0) (C:Desk u (g.Row I)):
  C*(g.mid Y).run g.A c u.place =
   push Prod.fst (g.joint Y u c C):=by
 rw [mid,Mid.run_plus,Config.play_record,Reel.pull_record,mul_comm C, ← push_mul]
 unfold joint join pair packet both addRead recAt
 rw [map_mul,Reel.pull_record]
 simp only [id_eq]
 congr 1
 ac_rfl
lemma base_mid (c:ℝ):(g.mid Y).base u=u.lens.press (packet g Y u c):=by
 rw [mid,Mid.base_plus,packet,Lens.press_shift]
omit [Fintype I] in
lemma joint_mul (c) (C B:Desk u (g.Row I)):
  g.joint Y u c C*pull Prod.fst B =
   pair (C*B) (packet g Y u c)*recAt (c•g.A) Prod.fst *
    recAt (c•g.tap) (g.both Y):=by
 rw [joint,join,pair,pair,map_mul,map_mul,pull_recAt]
 simp only [id_eq]
 ac_rfl
variable {g u} {C:Desk u (g.Row I)}
lemma good_joint (good:u.lens.Good (C*recAt 0 id)):
  u.lens.Good (g.joint Y u c C):=by
 let a:=c•g.A
 let B:=C*recAt a id
 let P:=packet g Y u c
 have gx:u.lens.Good B:=u.lens.stable_record a.place good
 have hx:DeskZoom.Holds B (fun _ => a.place) id:=
  (DeskZoom.holds_record _ _).mul_left _
 have h:DeskZoom.Holds (pair B P) (fun _ => a.place) (g.both Y):=
  ((hx.pull Prod.fst).mul _).zip_call (((held_packet Y u c).pull Prod.snd).mul_left _)
   (fun x y => g.word x+y)
 exact (record_cost (gx.pair (good_packet Y u c)).1 h _).good
omit [Fintype I] in
lemma holds_joint (C:Desk u (g.Row I)):
  DeskZoom.Holds (g.joint Y u c C) (fun _ => (c•g.A).place) Prod.fst:=by
 have hx:=(DeskZoom.holds_record (fun _ => (c•g.A).place) id).mul_left C
 exact ((hx.pull Prod.fst).mul _).mul _
def low (g:Gap F) (Y:g.Pad I):=
 2*g.L*Y.entropy g.e.val+Fintype.card I*(g.peel+g.rent-2*g.L*g.bar)
def high (g:Gap F) (I:Type) [Fintype I]:=
 Fintype.card I*(g.peel+g.rent+g.err)
variable {Y} {R:Desk u g.Symbol}
lemma long_depth (c:ℝ≥0)
  (deep:g.Deep u.place) (hy:g.Loaded Y) (f:g.Film u.place c R):
  u.lens.Depth (reps I R) ((g.mid Y).run g.A c u.place)
   ((g.mid Y).base u+(c:ℝ)*g.low Y-u.lens.pin (reps I R)):=by
 intro C g0
 rw [run_mid,Lens.good_push,Lens.press_push,base_mid _ _ _ c]
 have gj:=good_joint (c:=c) Y g0
 have gx:=f.stable.reps I g0
 refine ⟨gx,gj,?_⟩
 let a:=(c:ℝ)•g.A
 let t:=(c:ℝ)•g.tap
 have fee:=f.range deep Prod.fst (g.back_fit _ c.coe_nonneg) gj (fun i => by
  have cut:=hy.cut gj.live (a:=a) (f:=Prod.snd)
   ((dvd_mul_left ..).trans (dvd_mul_right ..)) i
  have hsum:DeskZoom.Holds (g.joint Y u c C) (fun _ => t.place) (g.both Y):=
   (DeskZoom.holds_record _ _).mul_left _
  exact cut.back c.coe_nonneg ((holds_joint Y C).comp (fun p => g.word p i))
   (hsum.comp (· i)))
 let P:=packet g Y u c
 let B:=C*reps I R
 have held:DeskZoom.Holds B (fun _ => a.place) id:=(f.held I).mul_left C
 have updated:g.joint Y u c C*pull Prod.fst (reps I R) =ᶠ[u.lens.ul]
   pair B P*recAt t (g.both Y):=by
  rw [joint_mul]
  have h:DeskZoom.Holds (pair B P) (fun _ => a.place) Prod.fst:=
   (held.pull Prod.fst).mul _
  exact h.mul_record.mul (EventuallyEq.refl ..)
 have tap_good:=(record_cost (good_packet Y u c) (held_packet Y u c) t).good
 have sep:u.lens.press B+u.lens.press (P*recAt t Y.sym) ≤
   u.lens.press (g.joint Y u c C*pull Prod.fst (reps I R)):=by
  rw [Lens.press_congr updated]
  exact separate (held.comp g.word) gx tap_good (fee.good.congr updated)
 rw [f.pin I deep]
 have ti:=hy.tap_inc deep c.coe_nonneg
 have lim:=fee.hi
 unfold B P t at sep
 unfold Lens.inc at ti lim
 unfold low
 linarith only [ti,sep,lim,mul_le_mul_of_nonneg_left (g.back_fee u.place c.coe_nonneg)
  (Nat.cast_nonneg (Fintype.card I))]
lemma short_depth
  (deep:g.Deep u.place) (hy:g.Loaded Y) (f:g.Film u.place g.κ R):
  u.lens.Depth ((g.mid Y).run g.A 1 u.place) (reps I R)
   (u.lens.pin (reps I R)-(g.mid Y).base u-g.high I):=by
 intro C g0
 rw [run_mid,Lens.good_push,Lens.press_push,base_mid _ _ _ 1,NNReal.coe_one]
 have gj:=good_joint (c:=1) Y g0
 have gx:=f.stable.reps I g0
 refine ⟨gj,gx,?_⟩
 have price:=(f.safe Prod.fst gj (holds_joint ..)).2
 rw [joint_mul,one_smul,one_smul] at price
 let B:=pair (C*reps I R) (packet g Y u 1)
 obtain ⟨gb,bp⟩:=gx.pair (good_packet Y u 1)
 have bd:pull Prod.fst (reps I R)∣B:=by
  unfold B; rw [pair,map_mul]
  exact (dvd_mul_left ..).trans (dvd_mul_right ..)
 have bx:=f.bounds Prod.fst gb bd
 have grab:=vector_fee gb (fun p => g.word p.1) g.A (g.primary_fit _ g.κ_pos.le)
  deep (fun _ _ => g.dec_cube _) bx
 rw [show recAt g.A (fun p => g.word p.1) =
  (recAt g.A Prod.fst:Desk u (g.Row I×Y.Label)) from
  record_congr _ (fun _ _ => g.word_injective.eq_iff)] at grab
 have tap:=vector_fee grab.good (g.both Y) g.tap (g.before_fit _) deep.wide
  (fun i p => hy.plus i p.2 (p.1 i)) (fun i => by
   have cut:=hy.cut grab.good.live (a:=(1:ℝ)•g.A) (f:=Prod.snd)
    ((dvd_mul_left ..).trans (dvd_mul_right ..)) i
   rw [one_smul] at cut
   exact cut.before
    (((DeskZoom.holds_record (fun _ => g.A.place) Prod.fst).mul_left B).comp
     (fun p => g.word p i))
    ((bx i).mul grab.good.live))
 rw [f.pin I deep]
 have gi:=grab.hi
 have ti:=tap.hi
 unfold Lens.inc at gi ti
 unfold high
 linarith only [price,bp,gi,ti,mul_le_mul_of_nonneg_left (g.short_fee u.place)
  (Nat.cast_nonneg (Fintype.card I))]
variable (g)
variable {s:Finset (FPlace F)} {L S:World s g.Symbol}
def overhead (s:Finset (FPlace F)):=
 g.slab.share*(World.mass s*g.L *
  (2*g.D.deg*Real.log 2+g.m*g.ε*loss g.P))
lemma bar_eq:
  g.bar=g.req.U g.D.deg+g.slab.share*g.D.deg*Real.log 2:=by
 rw [bar,capacity,Real.log_mul (by norm_num) (by exact_mod_cast g.Mpos.ne')]
 simp only [req,Request.U,Request.width,Stamp.len]
 ring
lemma budget (s:Finset (FPlace F)) (Y:g.Pad I) [Nonempty I] (q:Quote)
  (e:(Packet.val g.e Y).E=q.E) (h:(Packet.val g.e Y).h≤q.h):
  (g.mid Y).height+World.mass s*(g.high I-g.low Y) ≤
   Fintype.card I*(g.req.price g.D.deg (2*g.L*World.mass s) q+g.overhead s):=by
 have pos:0<(Fintype.card I:ℝ):=by positivity
 simp only [Packet.val,Nat.card_eq_fintype_card] at e h
 have e':=(div_eq_iff pos.ne').mp e
 have h':=((g.height_mid Y).trans ((div_le_iff₀ pos).mp h))
 refine (add_le_add h' le_rfl).trans ?_
 rw [high,low,e',bar_eq,err,Packet.Request.price]
 calc
  _=Fintype.card I *
    (q.h+2*g.L*World.mass s*g.req.D g.D.deg q+g.overhead s):=by
   rw [overhead,Packet.Request.D]
   ring
  _≤_:=by
   have p:0≤World.mass s:=Finset.sum_nonneg (fun _ _ => (wf_pos _).le)
   have:=g.L_pos
   gcongr
   exact le_posPart _
lemma cert (c:ℝ≥0) (q:Quote)
  (hy:Possible g.basis g.D.τ g.req q)
  (deep : ∀ v:s,g.Deep v.val)
  (left : ∀ v:s,g.Film v.val c (L v))
  (right : ∀ v:s,g.Film v.val g.κ (S v))
  {p:ℝ} (price:g.req.price g.D.deg (2*g.L*World.mass s) q≤p):
  World.Cert g.A c L S (p+g.overhead s):=by
 obtain ⟨n,hn,resize⟩:=hy.realize
 refine ⟨fun u hu => (left ⟨_,hu⟩).stable,fun u hu => (right ⟨_,hu⟩).stable,n,hn,?_⟩
 intro k hk dvd
 have:NeZero k:=⟨hk.ne'⟩
 obtain ⟨Y,fit,e,h,also⟩:=resize (Fin k) (by rwa [Nat.card_fin])
 have loaded:g.Loaded Y:=⟨fit,also⟩
 have cost:=g.budget s Y q e h
 rw [Fintype.card_fin] at cost
 refine ⟨g.mid Y,g.low Y,g.high (Fin k),cost.trans (by gcongr), ?_⟩
 intro u hu
 exact ⟨long_depth c (deep ⟨_,hu⟩) loaded (left ⟨_,hu⟩),
  short_depth (deep ⟨_,hu⟩) loaded (right ⟨_,hu⟩)⟩
end CurveBSD.BSD.H.Approx.Transfer.Gap
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Loops
open Filter Filter Topology H2 Row Approx Sync
open CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
section
variable {F:Type} [Field F] [NumberField F] [Places F]
 {v:FPlace F} (σ:Scale) (z:Site v)
 {τ:Option Scale} {A B:Label τ} {x y:Tune v.p A}
lemma measure_play (hx:(x z.n).Act) (hy:(y z.n).Act)
  {b} (h:(x z.n).Earn (y z.n) b):
  vol (play σ z x)=vol (play σ z y) ∧
   dist (play σ z x) (play σ z y)^2=power σ z.n b:=by
 apply Stage.same_vol _ _ (pair_listen σ z hx) (pair_listen σ z hy).aligned
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
 rw [quote_listen σ z h d hd,EReal.toReal_coe,mul_div_cancel₀]
 positivity
lemma vol_play (h:(x z.n).Act):vol (play σ z x)=0:=by
 rw [(measure_play σ z (y:=0) h .zero h.left.choose_spec).1,play_zero,vol_zero]
lemma play_eq (hx:(x z.n).Act) (hy:(y z.n).Act)
  (h:(x z.n).Earn (y z.n) 0):
  play σ z x=play σ z y:=by
 simpa using (measure_play σ z hx hy h).2
lemma fix_play {r:Tune v.p B}
  (hx:(x z.n).Act) (hr:(r z.n).Act)
  (e:A ⊗ B ≅ A ⊗ B)
  (h:let p:=(x z.n).tensor (r z.n)
     p.Earn (p.pull (e.hom.e z.n).symm) 0):
  (radio σ z τ).act e ((radio σ z τ).ten (play σ z x) (play σ z r)) =
   (radio σ z τ).ten (play σ z x) (play σ z r):=by
 have g:(Tune.tensor x r z.n).Act:=hx.tensor hr
 rw [← Tune.play_tensor σ z hx hr,← Tune.play_act σ z g e]
 symm
 exact play_eq σ z g (g.pull _) h
namespace Loop
variable {K D E:Type} [NormedField K]
lemma tensor_zero (x:Loop K D) (R):
  (x.tensor (0:Loop K E)).reel R =
   Reel.pull Prod.fst (x.reel R)*Reel.record 0 id:=by
 ext t
 rw [← ((x.tensor (0:Loop K E)).holds R t).mul_record]
 simp only [reel_tensor,reel_zero,Reel.pull_record,Pi.mul_apply,
  Reel.record_apply,id_eq]
 rw [mul_assoc,mul_comm (Factor.record _ Prod.snd)]
 rw [Factor.Holds.mul_record]
 · rfl
 exact fun _ _ b => congrArg Prod.snd (Factor.holds_record (K:=K) _ id b)
lemma pull_tensor_zero (x:Loop K D) (e:Equiv.Perm (D×E))
  (h : ∀ a,(e a).1=a.1):
  (x.tensor 0).pull e=x.tensor 0:=by
 apply Loop.ext; funext R t
 simp only [reel_pull,tensor_zero,map_mul,Reel.pull_pull,Reel.pull_record,id_eq,
  Pi.mul_apply,Reel.record_apply,h]
 exact congrArg (_ * ·) (Factor.record_congr _ fun _ _ => e.injective.eq_iff)
end Loop
lemma control_zero_play
  (hx:(x z.n).Act)
  (g : ∀ n,A n → Equiv.Perm (B n)):
  (radio σ z τ).act (Label.control g) ((radio σ z τ).ten (play σ z x)
   (0:(stage σ z).geo.pt ((labels τ F).obj B))) =
   (radio σ z τ).ten (play σ z x) (0:(stage σ z).geo.pt ((labels τ F).obj B)):=by
 rw [← play_zero]
 apply fix_play σ z hx .zero
 simp only [Pi.zero_apply]
 erw [Loop.pull_tensor_zero (x z.n) ((Label.control g).hom.e z.n).symm (fun _ => rfl)]
 exact (hx.tensor .zero).self
namespace Loop
variable {K D E:Type} [NormedField K] [Finite D] [Finite E]
structure Phrase (x:ℝ → Loop K D) (g:ℝ):Prop where
 zero:x 0=0
 earn {t u} (ht:0≤t) (hu:0≤u):
  Earn (x t) (x u) (g*(t-u)^2)
namespace Phrase
variable {x:ℝ → Loop K D} {g:ℝ}
lemma pull (h:Phrase x g) (e:E ≃ D):Phrase (fun t => (x t).pull e) g where
 zero:=by rw [h.zero,zero_pull]
 earn ht hu:=(h.earn ht hu).pull _
lemma copy (h:Phrase x g) (ι:Type) [Fintype ι]:
  Phrase (fun t => pi (fun _:ι => x t)) (Nat.card ι*g) where
 zero:=by rw [h.zero,pi_zero]
 earn ht hu:=by rw [mul_assoc]; exact (h.earn ht hu).copy ι
lemma act (h:Phrase x g) {t} (ht:0≤t):Act (x t) where
 self:=by simpa using h.earn ht ht
 left:=by rw [← h.zero]; exact ⟨_,h.earn ht le_rfl⟩
 right:=by rw [← h.zero]; exact ⟨_,h.earn le_rfl ht⟩
end Phrase
end Loop
lemma power_mul (n) (b c:ℝ):power σ n (b*c)=power σ n b*c:=by
 unfold power
 ring
def Melody {p:Nat.Primes} (x:ℝ → Tune p A) (g:ℕ → ℝ):Prop:=
 ∀ n,Loop.Phrase (fun t => x t n) (g n)
namespace Melody
variable {x:ℝ → Tune v.p A} {g:ℕ → ℝ} (h:Melody x g)
include h
lemma start:x 0=0:=funext fun n => (h n).zero
lemma zero:play σ z (x 0)=0:=by rw [h.start,play_zero]
lemma dist_sq {t u} (ht:0≤t) (hu:0≤u):
  dist (play σ z (x t)) (play σ z (x u))^2=power σ z.n (g z.n)*(t-u)^2:=
 (measure_play σ z ((h _).act ht) ((h _).act hu) ((h _).earn ht hu)).2.trans (power_mul ..)
lemma vol_zero {t} (ht:0≤t):vol (play σ z (x t))=0:=vol_play _ _ ((h _).act ht)
lemma ray:CAT.Ray (fun t => play σ z (x t)) (dist (play σ z (x 1)) 0):=by
 intro t u ht hu
 apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
 have e:dist (play σ z (x 1)) 0^2=power σ z.n (g z.n):=by
  simpa [h.zero σ z] using h.dist_sq σ z zero_le_one le_rfl
 rw [h.dist_sq σ z ht hu,mul_pow,sq_abs,e,mul_comm]
lemma realizes {b d t} (hg:power σ z.n (g z.n)≤b) (hd:0<d) (ht:0<t):
  RealizesAt σ ((labels τ F).obj A) z (amp (x t)) (play σ z (x t)) (t*d) (t*(b/(2*d))):=by
 have le:power σ z.n (g z.n)*t^2/(2*(t*d))≤t*(b/(2*d)):=by
  field_simp
  exact hg
 refine ⟨_,pair_listen σ z ((h _).act ht.le),rfl,?_,?_⟩
 · change (z.siteMap σ).quote (listen σ z (x t)) _ _≤_
   rw [← listen_zero,← h.start,quote_listen _ _ ((h _).earn ht.le le_rfl) _ (mul_pos ht hd),
    power_mul,sub_zero]
   exact EReal.coe_le_coe_iff.mpr le
 · change (z.siteMap σ).quote _ (listen σ z (x t)) _≤_
   rw [← listen_zero,← h.start,quote_listen _ _ ((h _).earn le_rfl ht.le) _ (mul_pos ht hd),
    power_mul,zero_sub,neg_sq]
   exact EReal.coe_le_coe_iff.mpr le
end Melody
end
variable {F:P2.Level} {σ:Scale} {A:Label σ} {S:Finset (FPlace F)}
abbrev Score (S:Finset (FPlace F)) (A:Label σ):=
 ∀ v:S,ℝ → Tune v.val.p A
def trail (x:Score S A):Path S A:=
 fun v z t => play σ z (x v t)
def wagon (x:Score S A):Wagon S ((labels σ F).obj A).shape:=
 fun t v => amp (x v t)
def Song (x:Score S A) (a:ℝ):Prop:=
 ∃ g:ℕ → ℝ,(∀ v,Melody (x v) g)∧Tendsto (fun n => power σ n (g n)) σ.f (𝓝 a)
namespace Song
variable {x:Score S A} {a:ℝ}
lemma law (h:Song x a):Law (trail x) a:=by
 obtain ⟨_,m,l⟩:=h
 exact ⟨fun v z => (m v).zero σ z,
  fun v z _ ht => (m v).vol_zero σ z ht,
  _,l,fun v z _ _ => (m v).dist_sq σ z⟩
lemma fit (h:Song x a):Fit (trail x) (wagon x):=by
 obtain ⟨g,m,l⟩:=h
 constructor
 · exact Eventually.of_forall fun _ => ⟨0,fun v _ =>
    ⟨(m v).zero ..,(m v).ray ..,(m v).vol_zero _ _ zero_le_one⟩⟩
 intro d hd
 refine ⟨(a+1)/(2*d),?_⟩
 filter_upwards [l.eventually (ge_mem_nhds (lt_add_one a))]
  with n hg v r t ht using (m v).realizes σ ⟨n,r⟩ hg hd ht
end Song
end CurveBSD.BSD.H.Loops
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Loops
open Filter Filter Topology H2 Row Approx Sync
open CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
section
variable {K D E:Type} [NormedField K]
def coin (c:ℝ):Reel Temp K D:=
 Reel.cash (fun _ => c)
@[simp] lemma coin_zero:(coin 0:Reel Temp K D)=1:=Reel.cash_zero
lemma coin_add (a b:ℝ):(coin (a+b):Reel Temp K D)=coin a*coin b:=
 Reel.cash_add ..
@[simp] lemma pull_coin (f:E → D) (a):
  Reel.pull f (coin a:Reel Temp K D)=coin a:=Reel.pull_cash ..
@[simp] lemma shift_coin (d) (a):
  Reel.shift d (coin a:Reel Temp K D)=coin a:=Reel.shift_cash ..
lemma coin_pair (x y:Reel Temp K D) (a b:ℝ):
  x*coin a*(y*coin b)=x*y*coin (a+b):=by
 rw [coin_add]
 exact mul_mul_mul_comm ..
lemma Price.coin_pair [Finite D] {x y:Reel Temp K D} {d c}
  (h:Price (x*Reel.shift d y) c) (a b):
  Price (x*coin a*Reel.shift d (y*coin b)) (c+(a+b)):=by
 rw [map_mul,shift_coin,Loops.coin_pair]
 exact h.cash (a+b)
lemma coin_nsmul (n:ℕ) (c:ℝ):
  (coin ((n:ℝ)*c):Reel Temp K D)=coin c^n:=by
 induction n with
 | zero => simp
 | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,coin_add,ih,pow_succ]
def twin (b:ℝ):Reel Temp K D:=
 Reel.record 0 id*Reel.record (locs fun _ => b•(north:Base)) id
lemma twin_zero:(twin 0:Reel Temp K D)=Reel.record 0 id:=by
 simp only [twin,zero_smul]
 exact funext fun _ => (Factor.holds_record _ id).mul_record
def pole (b:ℝ):Loop K D where
 reel _:=twin b*coin (-(Real.log (Nat.card D)*b)/2)
 close _:=((Close.record_zero _).mul (.record ..)).mul (.cash _)
 holds _ _:=((Factor.holds_record _ id).mul _).mul _
lemma pole_zero:(pole 0:Loop K D)=0:=by
 apply Loop.ext; funext R t; simp [pole,twin_zero]
lemma pole_pull (b) (e:E ≃ D):
  (pole b:Loop K D).pull e=pole b:=by
 have eq (p):
   (Reel.pull e (Reel.record p id):Reel Temp K E)=Reel.record p id:=
  (Reel.pull_record ..).trans (Reel.record_congr _ fun _ _ => e.injective.eq_iff)
 apply Loop.ext; funext R t
 simp only [Loop.reel_pull,pole,twin,map_mul,pull_coin,eq,Nat.card_congr e]
lemma pole_tensor [Finite D] [Finite E] [Nonempty D] [Nonempty E] (b):
  (pole b:Loop K D).tensor (pole b:Loop K E)=pole b:=by
 have et:
   (Reel.pull (Prod.fst (β:=E)) (twin b:Reel Temp K D)) *
    Reel.pull Prod.snd (twin b)=twin b:=by
  ext
  simp only [twin,map_mul,Reel.pull_record,id_eq,Pi.mul_apply,Reel.record_apply]
  rw [mul_mul_mul_comm,record_mul,record_mul]; rfl
 apply Loop.ext; funext R
 simp only [Loop.reel_tensor,pole,map_mul,pull_coin]
 rw [coin_pair,et,Nat.card_prod,Nat.cast_mul,Real.log_mul
  (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
 ring_nf
lemma pole_pow (b) (ι:Type) [Fintype ι]:
  Loop.pi (fun _:ι => (pole b:Loop K D))=pole b:=by
 have et:
   (∏ i,Reel.pull (fun f:ι → D => f i) (twin b:Reel Temp K D))=twin b:=by
  ext
  simp [twin,Finset.prod_mul_distrib,record_pi]
 apply Loop.ext; funext R
 simp only [Loop.reel_pi,pole,map_mul,pull_coin]
 rw [Finset.prod_mul_distrib,et,Finset.prod_const,Finset.card_univ,
  ← coin_nsmul,Nat.card_fun,Nat.cast_pow,Real.log_pow,← Nat.card_eq_fintype_card]
 ring_nf
private lemma rec_insert [DecidableEq Point] (s:Finset Point) (p):
  (∏ x∈insert p s,Factor.record x id:Factor _ K D) =
   Factor.record p id * ∏ x∈s,Factor.record x id:=by
 by_cases h:p∈s
 · rw [Finset.insert_eq_of_mem h,mul_comm,
    ((Factor.holds_record _ id).dvd (Finset.dvd_prod_of_mem (fun x => Factor.record x id) h)).mul_record]
 exact Finset.prod_insert h
private lemma charge [Finite D] [Nonempty D] (x y H:ℝ)
  {s:Finset Base} [DecidableEq Base]
  (e:s={0,x•(north:Base),H•(east:Base),y•(north:Base)+H•(east:Base)}):
  Price (twin x*Reel.shift (fun _ => H•(east:Base)) (twin y:Reel Temp K D))
   (gwidth s*Real.log (Nat.card D)):=by
 classical
 intro _ l
 apply Lens.good_of_eq tendsto_const_nhds
 refine Eventually.of_forall fun i j => ?_
 have tf:=(l.atStep i).tf j
 have iso:Isometry Base.place:=Space.isometry_ofBase
 have pos:s.Nonempty:=by simp [e]
 rw [← Flat.TF.width_image_eq tf.realizes tf.large iso, ← Factor.price_diag _ _ (pos.image _)]
 congr 1
 simp only [e,Finset.image_insert,Finset.image_singleton,
  rec_insert,Finset.prod_singleton,twin,map_mul,Reel.shift_record_zero,
  Reel.shift_record_locs,Pi.mul_apply,mul_assoc]
 rfl
lemma Price.congr [Finite D] {x:Reel Temp K D} {a b}
  (h:Price x a) (e:a=b):Price x b:=e ▸ h
lemma earn_pole [Finite D] [Nonempty D] {x y:ℝ} (hx:0≤x) (hy:0≤y):
  (pole x:Loop K D).Earn (pole y) (Real.log (Nat.card D)*(x-y)^2):=by
 classical
 let p:Nat.Primes:=⟨2,Nat.prime_two⟩
 let C:Model.Collar p:=⟨1,zero_lt_one⟩
 let S:Shell p:=⟨north,1,zero_lt_one⟩
 refine ⟨_,tendsto_const_nhds,fun R => ⟨_,?_,
  C.anchor_expands x y _ north_east⟩⟩
 intro H _
 let s:Finset Base:={0,x•(north:Base),H•(east:Base),y•(north:Base)+H•(east:Base)}
 have pos:s.Nonempty:=by simp [s]
 have eq (q:Plane):
   max (x*(horizontal north q)⁺)
    (y*(horizontal north q)⁺ + H*horizontal east q) =
     s.sup' pos (fun z => pitch z q):=by
  simp [s,posPart,mul_max_of_nonneg _ _ hx,mul_max_of_nonneg _ _ hy,
   max_add]
  exact (show ∀ a b c:ℝ,max (max a 0) (max (b+c) c) =
   max 0 (max a (max c (b+c))) from fun a b c => by ac_rfl) _ _ _
 have E:C.shell north=S.μ:=rfl
 simp_rw [MeasureTheory.integral_const_mul,E,eq]
 rw [S.integral_sup_pitch]
 refine ((charge (K:=K) (D:=D) x y H (s:=s) rfl).coin_pair
  (-(Real.log (Nat.card D)*x)/2) (-(Real.log (Nat.card D)*y)/2)).congr ?_
 have hp:0<Real.log p:=Real.log_pos (by norm_num [p])
 field_simp
 ring
end
def towers (σ:Scale) (p:Nat.Primes) {τ:Option Scale} (A:Label τ)
  (t:ℝ):Tune p A:=
 fun n => pole (σ.k n*t)
def slope (σ:Scale) {τ:Option Scale} (A:Label τ) (n:ℕ):=
 Real.log (Nat.card (A n))*(σ.k n:ℝ)^2
variable (σ:Scale)
lemma towers_melody (p:Nat.Primes) {τ:Option Scale} (A:Label τ):
  Melody (towers σ p A) (slope σ A):=by
 intro n
 have kn:(0:ℝ)≤σ.k n:=Nat.cast_nonneg _
 refine ⟨by simp [towers,pole_zero],fun {t u} ht hu => ?_⟩
 rw [slope,mul_assoc,← mul_pow,mul_sub]
 exact earn_pole (mul_nonneg kn ht) (mul_nonneg kn hu)
variable {F:P2.Level}
section
variable {v:FPlace F} (z:Site v) (τ:Option Scale)
def chorus (t:ℝ):(radio σ z τ).Family:=
 fun A => play σ z (towers σ v.p A t)
lemma coherent (t:ℝ) (ht:0≤t):
  Device.Coherent (chorus σ z τ t):=by
 have act (A:Label τ):=(towers_melody σ v.p A z.n).act ht
 constructor
 · intro A B e
   unfold chorus
   rw [← Tune.play_act _ _ (act A)]
   exact congrArg _ (funext fun n => pole_pull ..)
 · intro A B
   unfold chorus
   rw [← Tune.play_tensor _ _ (act A) (act B)]
   exact congrArg _ (funext fun n => (pole_tensor _).symm)
private lemma bridge {X:Type*} [MetricSpace X] [CAT.Busemann X]
  {x:ℝ → X} {p s t:ℝ} (h:CAT.Ray x p)
  (ht : 0 ≤ t) (le : t ≤ s)
  {f:X → X} (iso:Isometry f)
  (e:f (x 0)=x 0) (g:f (x s)=x s):
  f (x t)=x t:=by
 have hf:CAT.Ray (fun r => f (x r)) p:=
  fun _ _ hu hv => (iso.dist_eq ..).trans (h hu hv)
 have m:=hf.radial_div ht le
 rw [e,g] at m
 exact m.unique (CAT.in_div ht le) (h.radial_div ht le)
lemma control {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (le : t ≤ s) :
  Device.Control (chorus σ z τ s) (chorus σ z τ t):=by
 intro A B g
 let y (u:ℝ):=(BSD.H2.Device.ten _ (chorus σ z τ s A) (chorus σ z τ u B))
 have ray:CAT.Ray y _:=fun _ _ hu hv =>
  ((radio σ z τ).dist_ten_left ..).trans ((towers_melody σ _ B).ray σ z hu hv)
 let:CAT.Busemann ((radio σ z τ).pt (A ⊗ B)):=
  inferInstanceAs (CAT.Busemann ((stage σ z).geo.pt ((labels τ F).obj (A ⊗ B))))
 apply bridge ray ht le ((radio σ z τ).isometry_act _)
 · unfold y chorus
   rw [(towers_melody σ _ B).zero σ z]
   exact control_zero_play _ _ ((towers_melody σ _ A _).act hs) _
 · have c:=coherent σ z τ s hs
   unfold y
   rw [← c.tensor]
   exact c.act _
lemma chorus_coil:Device.Coil (Set.Ici 0) (chorus σ z τ) where
 coherent:=coherent σ z τ
 control:=control σ z τ
 ea t ht:=by
  intro A B C f g x
  exact (coherent σ z none t ht).ea
   (A:=allLabel A) (B:=allLabel B) (C:=allLabel C) f g x
end
variable {σ} (S:Finset (FPlace F)) (A:Label σ)
def anchors:Score S A:=fun v => towers σ v.val.p A
lemma anchor_song:Song (anchors S A) A.rate:=by
 refine ⟨slope σ A,fun v => towers_melody σ v.val.p A, ?_⟩
 apply (P2.Count.tendsto_rate_real A.bounded).congr
 intro n
 have kn:(σ.k n:ℝ)≠0:=Nat.cast_ne_zero.mpr (σ.k_pos n).ne'
 unfold power slope
 rw [mul_comm (_^2),mul_div_mul_right _ _ (pow_ne_zero _ kn)]
lemma anchor_gen:Gen (trail (anchors S A)) 0:=by
 apply Gen.anchor (anchor_song S A).fit
 · intros; rfl
 intro r _ v i
 unfold wagon anchors towers amp
 rw [pole_pow]
 exact ⟨_,rfl⟩
lemma anchor_zero (v:S) (z:Site v.val):trail (anchors S A) v z 0=0:=
 (anchor_song S A).law.zero ..
end CurveBSD.BSD.H.Loops
end
section
open Filter
namespace CurveBSD.BSD.H.Loops
open Filter Filter Topology MeasureTheory Model Approx P2.Count
variable {p:Nat.Primes} {D E:Type}
section
variable {K:Type} [NormedField K]
lemma tensor_pull {D' E':Type} (x:Loop K D) (y:Loop K E)
  (d:D' ≃ D) (e:E' ≃ E):
  (x.pull d).tensor (y.pull e)=(x.tensor y).pull (d.prodCongr e):=by
 apply Loop.ext; funext R t
 simp
def peel [AddCommGroup E] (f:D → E):Equiv.Perm (D×E) where
 toFun u:=(u.1,u.2 + -f u.1)
 invFun u:=(u.1,u.2+f u.1)
 left_inv u:=by simp
 right_inv u:=by simp
def Link [Finite D] [Finite E] [AddCommGroup E]
  (x:Loop K D) (y:Loop K E) (f:D → E):Prop:=
 (x.tensor y).Earn ((x.tensor y).pull (peel f)) 0
namespace Link
variable [Finite D] [Finite E] [AddCommGroup E]
 {x:Loop K D} {y:Loop K E} {f:D → E}
lemma pull {D' E':Type} [Finite D'] [Finite E'] [AddCommGroup E']
  (h:Link x y f) (d:D' ≃ D) (e:E' ≃+ E):
  Link (x.pull d) (y.pull e.toEquiv) (fun a => e.symm (f (d a))):=by
 rw [Link,tensor_pull,Loop.pull_pull]
 have g:=Loop.Earn.pull h (d.prodCongr e.toEquiv)
 rw [Loop.pull_pull] at g
 have eq:
   (peel (fun a => e.symm (f (d a)))).trans (d.prodCongr e.toEquiv) =
    (d.prodCongr e.toEquiv).trans (peel f):=by
  ext; simp [peel]; simp [peel]
 rwa [eq]
end Link
end
open P2 H2
abbrev Leaves (p:Nat.Primes) {σ:Scale} (D:CountCat σ):=
 ∀ n,Loop (CPlus p) (D n)
variable {σ:Scale} {D E:CountCat σ}
def edition (x:Leaves p D):Tune p (tag D):=
 fun n => (x n).pull (enc D n).symm.toEquiv
namespace Edition
variable {F:Level} {v:FPlace F} (z:Site v)
 {x y:Leaves v.p D} (hx:(x z.n).Act)
include hx
lemma act:(edition x z.n).Act:=hx.pull _
lemma vol:vol (play σ z (edition x))=0:=vol_play _ _ (act z hx)
lemma dist_sq (hy:(y z.n).Act) {b} (h:(x z.n).Earn (y z.n) b):
  dist (play σ z (edition x)) (play σ z (edition y))^2=power σ z.n b:=
 (measure_play σ z (act z hx) (act z hy) (h.pull _)).2
lemma eq (hy:(y z.n).Act) (h:(x z.n).Earn (y z.n) 0):
  play σ z (edition x)=play σ z (edition y):=by
 simpa using dist_sq z hx hy h
lemma emit {y:Leaves v.p E} {f : ∀ n,D n → E n}
  (hy:(y z.n).Act) (h:Link (x z.n) (y z.n) (f z.n)):
  (assignment σ F).emits (play σ z (edition x)) (asTag D E f) (play σ z (edition y)):=
 fix_play σ z (act z hx) (act z hy) (Label.S _)
  (h.pull (enc D z.n).symm.toEquiv (enc E z.n).symm)
end Edition
lemma edition_melody {x:ℝ → Leaves p D} {g:ℕ → ℝ}
  (h : ∀ n,Loop.Phrase (fun t => x t n) (g n)):
  Melody (fun t => edition (x t)) g:=
 fun n => (h n).pull _
end CurveBSD.BSD.H.Loops
end
end
