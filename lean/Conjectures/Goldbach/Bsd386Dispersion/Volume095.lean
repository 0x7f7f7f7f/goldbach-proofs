import Conjectures.Goldbach.Bsd386Dispersion.Volume089
import Conjectures.Goldbach.Bsd386Dispersion.Volume090
import Conjectures.Goldbach.Bsd386Dispersion.Volume092
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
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
variable {a s w δ:ℝ}
private lemma another (v:Place F) : ∃ u:Place F,u≠v:=by
 have : ∃ p:Nat.Primes,v.below ℚ ≠ .finite p:=by
  obtain ⟨p,q,h⟩:=exists_pair_ne Nat.Primes
  by_contra! g
  exact h (Place.finite.inj ((g p).symm.trans (g q)))
 obtain ⟨p,h⟩:=this
 let i:F →ₐ[ℚ] AlgebraicClosure ℚ:=F.field.toIntermediateField.val
 exact ⟨(Place.finite p).over i,fun e => h (e ▸ Place.below_over _ i)⟩
private abbrev wave (C:FreqBox) (F:Level) (y:TimeAxis):=
 (C.pulse F 1).right y
private abbrev m (C:FreqBox) (F:Level):=(C.pulse F 1).mu
private lemma wave_eq (C:FreqBox) (F:Level) (y:TimeAxis):
  wave C F y=(C.trans y.t).pulse F (F.res y.g):=by rw [wave,C.right_pulse,one_mul]
private lemma mu_wave (C:FreqBox) (F:Level) (y:TimeAxis):(wave C F y).mu=m C F:=by
 simp [wave_eq,FreqBox.mu_pulse,m]
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good] {B:ℕ → FreqBox}
private lemma mono_eval {C:FreqBox} {P:Pole} (h:P.Drop (m C F) w)
  {i:T.obj (m C F) ⟶ T.obj w} (hi:pushCut i ⊤=T.cut w P) (y:TimeAxis):
  Mono (i ≫ T.eval w (wave C F y)):=by
 rw [wave_eq]
 refine T.mono_wing h ?_ ?_ ?_ _ ?_ hi _ (((T.spoken_pulse ..).pull_eval_bot _).trans
  (T.kernel_pulse ..))
 · apply FreqBox.pole_nonneg
 · simp [FreqBox.width_pole_single,m,FreqBox.mu_pulse]
 · exact h.inf_anchor (FreqBox.pole_nonneg _ _) (FreqBox.isAnchor_pole _ _)
 · rw [T.mass_obj,posPart_of_nonneg (C.mu_pulse_pos F 1).le]
private lemma thinY (h:ThinBox 0 B) (y:TimeAxis):
  ThinBox y.t (fun n => (B n).trans y.t):=by simpa using h.trans y.t
private lemma slot_bound (F:Level) (h:ThinBox 0 B) (w:ℝ) (hd:0<δ) (y:TimeAxis):
  ∀ᶠ n in atTop,deg (T.slot w (wave (B n) F y))≤y.R*(w+δ)*m (B n) F:=by
 have b:=thinY h y
 have r:=(b.tendsto_nu_div_mu_pulse F (F.res y.g)).mul
  ((b.tendsto_ratio.const_mul (T.rates (some F))).const_add w)
 rw [mul_zero,add_zero] at r
 filter_upwards [r.eventually (ge_mem_nhds (show Real.exp y.t*w<y.R*(w+δ) from
  mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hd) y.R_pos))] with n hn
 rw [← mu_wave _ _ y,wave_eq]
 apply (T.deg_slot_pulse_le ..).trans
 rw [← div_le_iff₀ (FreqBox.mu_pulse_pos ..), ← div_mul_eq_mul_div]
 simpa only [div_eq_mul_inv,mul_assoc] using hn
variable [T.Detection]
omit [H.Good A] in
private lemma fill_wing (D:Finset TimeAxis) (v:Place F) (hs:0<s) (hd:0<δ)
  (hw:w=F.mass v*s+2*δ) (h:ThinBox 0 B):
  ∀ᶠ n in atTop, ∃ P:Pole,P.Drop (m (B n) F) w ∧
   ∀ i:T.obj (m (B n) F) ⟶ T.obj w,pushCut i ⊤=T.cut w P → ∀ y∈D,
    dgap (imageSubobject (i ≫ T.eval w (wave (B n) F y)))
     ((wind A F v s y).down _)≤y.R*(3*δ)*m (B n) F:=by
 have mb:=F.mass_pos v
 have wp:0<w:=by rw [hw]; positivity
 obtain ⟨e,en,eb,ed⟩ : ∃ e:ℝ,0≤e∧e≤δ∧(0<e∨e=0 ∧ ∃ z,v=Place.finite z):=by
  by_cases g : ∃ z,v=Place.finite z
  · exact ⟨0,le_rfl,hd.le,Or.inr ⟨rfl,g⟩⟩
  · exact ⟨δ,hd.le,le_rfl,Or.inl hd⟩
 let U:=(Cell.place F v).pole
 let Q:=s•U+e•Pole.H
 have q:0≤Q:=add_nonneg (smul_nonneg hs.le (Cell.pole_nonneg _))
  (smul_nonneg en Pole.H_nonneg)
 have uq:U.IsPin:=Cell.isPin_place F v
 have qp:Q.IsPin:=(uq.smul _).add (Pole.isPin_H.smul _)
 have step : ∀ᶠ n in atTop, ∀ y∈D,
   dgap ((sat (T.cut w Q)).push (T.eval w (wave (B n) F y)))
    ((wind A F v s y).down _)≤y.R*(3*δ)*m (B n) F:=by
  rw [eventually_all_finset]
  intro y _
  filter_upwards [T.sense_le v (F.res y.g) hs wp ed (thinY h y)
   (mul_pos y.R_pos (by positivity:0<3*δ))] with n z
  rw [← mu_wave _ _ y,wave_eq]
  exact z
 filter_upwards [step,(h.tendsto_mu_pulse F 1).eventually (ge_mem_nhds hd)] with n hn mn
 let r:=(w-m (B n) F-Q.width)/F.mass v
 have uw:U.width=F.mass v:=(Cell.width_pole _)
 have rn:0≤r:=by
  refine div_nonneg ?_ mb.le
  rw [Pole.width_add,Pole.width_smul,Pole.width_smul,Pole.width_H,uw]
  linarith only [hw,eb,show m (B n) F≤δ from mn]
 let P:=Q+r•U
 have pq:Q≤P:=le_add_of_nonneg_right (smul_nonneg rn (Cell.pole_nonneg _))
 refine ⟨P,⟨q.trans pq,qp.add (uq.smul _), ?_⟩,fun i hi y hy => ?_⟩
 · rw [Pole.width_add,Pole.width_smul,uw,div_mul_cancel₀ _ mb.ne']
   abel
 rw [← Subobject.push_top,Subobject.push_comp]
 refine (dgap_mono (by simp) (Subobject.push_mono _ ?_) le_rfl).trans (hn y hy)
 have c:=(T.clear_cut_pin w q qp).rational
 rw [c.saturated.le_iff,c.liftCut_sat,liftCut_push,liftCut_top,hi]
 exact T.cut_antitone w q pq
private lemma little_wave (D:Finset TimeAxis) (v:Place F) (hs:0<s) (hd:0<δ)
  (h:ThinBox 0 B):
  ∀ᶠ n in atTop, ∃ P:T.Shuttle F (T.obj (m (B n) F)),P.Paired ∧ ∀ y∈D,
   DNear (P.thread y) ((wind A F v s y).down _) (4*(y.R*(3*δ)*m (B n) F)):=by
 obtain ⟨u,hu⟩:=another v
 let t:=F.mass v*s/F.mass u
 have ht:=div_pos (mul_pos (F.mass_pos v) hs) (F.mass_pos u)
 have te:F.mass u*t=F.mass v*s:=mul_div_cancel₀ _ (F.mass_pos u).ne'
 let w:=F.mass v*s+2*δ
 filter_upwards [T.fill_wing D u ht hd (show w=_ from by rw [te]) h,
  T.fill_wing (w:=w) D v hs hd rfl h,
  (eventually_all_finset D).mpr (fun y _ => T.slot_bound F h w hd y)] with
   n ⟨P,hP,lP⟩ ⟨Q,hQ,lQ⟩ cost
 have hm:=((B n).mu_pulse_pos F 1).le
 obtain ⟨i,j,hi,hj⟩:=T.wings hP hQ hm
 have hb:=(B n).pulse_nonneg F 1
 have mj:=T.mono_eval hQ hj 1
 rw [wave,Profile.right_one] at mj
 obtain ⟨L,a,b⟩:=stitch (T.core_kernel w hb ((B n).atLevel_pulse F 1))
  i j _ ((T.spoken_pulse ..).pull_eval_bot _)
 refine ⟨L,a,fun y hy => ?_⟩
 have sY:T.Spoken (wave (B n) F y):=by rw [wave_eq]; apply T.spoken_pulse
 rw [b y _ (T.eval _ (wave (B n) F y)) (by rw [sY.pull_eval_bot,T.tr_kernel w hb])]
 have:=T.mono_eval hP hi y
 have:=T.mono_eval hQ hj y
 refine pair_near (d:=wind A F u t y) ?_ ?_ ?_ ?_ ?_ _ _ (lP i hi y hy) (lQ j hj y hy)
 · exact A.shiftAt_coprm F ((MulAction.injective _).ne hu) _ _
 · rw [cost_wind hs.le,cost_wind ht.le,te]
 · exact mul_nonneg (mul_nonneg y.R_pos.le (by positivity)) hm
 · rw [sY.mass_slot,mu_wave,T.mass_obj,posPart_of_nonneg hm]
 · refine (cost y hy).trans ?_
   rw [cost_wind ht.le,te,T.mass_obj,posPart_of_nonneg hm]
   unfold w
   exact le_of_eq (by ring)
lemma amphitheater (v:Place F) {s:ℝ} (hs:0<s) (D:Finset TimeAxis)
  {ε:ℝ} (he:0<ε):
  ∃ P:T.Shuttle F (T.obj 1),P.Paired ∧ ∀ y∈D,
   DNear (P.thread y) ((wind A F v s y).down _) ε:=by
 have small : ∀ᶠ δ:ℝ in 𝓝[>] 0, ∀ y∈D,y.R*(12*δ)≤ε:=by
  rw [eventually_all_finset D]
  intro y _
  have t:=(tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0)
   (tendsto_id (α:=ℝ) (x:=𝓝 0))).const_mul 12 |>.const_mul y.R
  rw [mul_zero,mul_zero] at t
  exact t.eventually (ge_mem_nhds he)
 obtain ⟨δ,d,hd⟩:=(small.and self_mem_nhdsWithin).exists
 obtain ⟨B,h,k⟩:=T.dyadic F
 obtain ⟨n,P,p,b⟩:=(T.little_wave D v hs hd h).exists
 obtain ⟨Y,_,a,⟨e⟩⟩:=k n
 refine ⟨_,Shuttle.paired_adjust (Shuttle.paired_amplify Y p) e,fun y hy =>
  (amplify_near (b y hy) Y e).weaken (le_trans ?_ (d y hy))⟩
 change P2.H.mass Y*m (B n) F=1 at a
 exact le_of_eq (by linear_combination y.R*(12*δ)*a)
end BSD.P2.Tape
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Edges.Opp
open SharedCat
variable {O:H.Arith} {U:Glass O}
section
variable {x e f:Cut U}
private lemma peel (h:Ratl x) (he:Free e) (hf:Free f):
  cost (e⊓x)+cost (f⊓(x⊔e))≤cost ((e⊔f)⊓x):=by
 have t:=(he.sup hf).rat.inf h
 have u:=cost_submod t he.rat
 rw [he.cost_zero,add_zero,inf_comm _ e,← inf_assoc,inf_sup_self,
  inf_sup_assoc_of_le _ le_sup_left] at u
 refine (add_le_add le_rfl ?_).trans ((add_comm ..).le.trans u)
 have v:=hf.inf_cost ((he.sup hf).rat.inf (h.sup he.rat))
 rwa [← inf_assoc,inf_of_le_left (le_sup_right (a:=e))] at v
private lemma balance (x e f:Cut U):
  dirDist e x+dirDist f (x⊔e)=dirDist (e⊔f) x:=by
 simp only [dirDist_eq_size_sup_sub]
 rw [sup_comm x e,sup_comm e f,sup_assoc]
 ring
variable {ι:Type*}
private lemma finite_free (s:Finset ι) {d:ι → Cut U} (h : ∀ i,Free (d i)):
  Free (s.sup d):=by
 classical
 induction s using Finset.induction_on with
 | empty => exact free_bot
 | insert i s _ ih => rw [Finset.sup_insert]; exact (h i).sup ih
variable [LinearOrder ι]
def filtered (s:Finset ι) (d:ι → Cut U) (x:Cut U) (i:ι):=
 d i⊓(x⊔(s.filter (· < i)).sup d)
lemma filtered_band (s:Finset ι) (d:ι → Cut U) (x:Cut U) (i:ι):
  (d i⊓x)≤filtered s d x i∧filtered s d x i≤d i:=
 ⟨inf_le_inf le_rfl le_sup_left,inf_le_left⟩
lemma filtered_rat (s:Finset ι) {d:ι → Cut U} (hd : ∀ i,Free (d i)) (h:Ratl x) (i:ι):
  Ratl (filtered s d x i):=
 (hd i).rat.inf (h.sup (finite_free _ hd).rat)
lemma filtered_total (s:Finset ι) {d:ι → Cut U} (hd : ∀ i,Free (d i)) (h:Ratl x):
  ∑ i∈s,dirDist (d i) (filtered s d x i)=dirDist (s.sup d) x ∧
  ∑ i∈s,cost (filtered s d x i)≤cost (s.sup d⊓x):=by
 induction s using Finset.induction_on_min generalizing x with
 | empty => simp
 | insert i s hi ih =>
   have hni:i∉s:=fun a => (hi i a).false
   have z:s.filter (· < i) = ∅ := Finset.filter_false_of_mem (fun j hj => (hi j hj).not_gt)
   have head:filtered (insert i s) d x i=d i⊓x:=by simp [filtered,Finset.filter_insert,z]
   have tail j (hj:j∈s):filtered (insert i s) d x j=filtered s d (x⊔d i) j:=by
    simp [filtered,Finset.filter_insert,hi _ hj,sup_assoc]
   obtain ⟨g,k⟩:=ih (h.sup (hd i).rat)
   rw [Finset.sup_insert,Finset.sum_insert hni,Finset.sum_insert hni,head]
   constructor
   · rw [Finset.sum_congr rfl (fun j hj => congrArg (dirDist _) (tail j hj)),g,← balance]
     simp [dirDist]
   · rw [Finset.sum_congr rfl (fun j hj => congrArg cost (tail j hj))]
     exact (add_le_add le_rfl k).trans (peel h (hd i) (finite_free _ hd))
end
end BSD.P2.Edges.Opp
namespace BSD.P2
namespace Film
variable {F:Level} {m:Mesh}
def Step.tile (A:Step F m) (i):=(m.stripe i).packet (A.h i)
lemma Step.phase_tile (A:Step F m) (i):(A.tile i).Phase F:=
 let c:=(m.stripe i).cell
 have hc:c.profile.Phase F:=
  ⟨c.profile_nonneg,c.compact_profile,c.atLevel_profile,c.bv_profile⟩
 hc.smul (A.nn i)
lemma Step.prof_phase (A:Step F m):A.prof.Phase F:=
 Profile.Phase.sum fun _ _ => A.phase_tile _
end Film
open Film SharedCat
namespace Edges.Opp.Stage
variable {O:H.Arith} {S:Stage O}
variable {k l:Profile} {m:Mesh}
namespace Patch
variable (P:S.Patch)
def rank (l:Profile):=dirDist (S.tri P.a P.b l) (P.joint P.a P.b)
def linear (l:Profile):=P.x*l.mu+P.y*l.nu
variable (A:Step S.F m)
def row (τ:ℝ) (i):=S.tri P.a P.b (τ•A.tile i)
local instance {F:Level}:LinearOrder (Index F):=IsWellOrder.linearOrder WellOrderingRel
def grade (τ:ℝ):=filtered A.supp (P.row A τ) (P.joint P.a P.b)
def deficit (τ:ℝ) (i):=dirDist (P.grade A τ i) (P.J (τ•A.tile i))
lemma in_grade (τ:ℝ) (i):P.J (τ•A.tile i)≤P.grade A τ i:=
 (filtered_band ..).1
lemma deficit_eq (τ:ℝ) (i):
  P.deficit A τ i=P.rank (τ•A.tile i)-dirDist (P.row A τ i) (P.grade A τ i):=by
 rw [deficit,dirDist_of_ge (P.in_grade ..),grade,dirDist_of_ge (filtered_band ..).2,
  rank,dirDist,← J,row]
 ring
private lemma linear_sum:
  P.linear A.prof = ∑ i∈A.supp,P.linear (A.tile i):=by
 simp only [linear,Step.tile,Step.prof,Profile.mu_sum,Profile.nu_sum,
  Finset.mul_sum,Finset.sum_add_distrib]
variable [S.Laws]
lemma rank_eq (hl:l.Phase S.F):P.rank l=P.linear l+S.ξ P.x P.y l:=by
 rw [rank,dirDist_cod,joint,cod_plus,S.cod_slot _ P.hf.nonneg,S.cod_slot _ P.hg.nonneg,
  S.delete _ _ hl P.hf.basic P.hg.basic,
  show P.a-P.f.mu=P.x from add_sub_cancel_right ..,
  show P.b-P.g.mu=P.y from add_sub_cancel_right ..,
  posPart_of_nonneg P.hx.le,posPart_of_nonneg P.hy.le,ξ,linear]
 ring
private lemma tri_prof {τ:ℝ} (hτ:0≤τ) (a b:ℝ):
  S.tri a b (τ•A.prof)=A.supp.sup (fun i => S.tri a b (τ•A.tile i)):=by
 let f:=fun p => S.tri a b (τ•p)
 rcases A.supp.eq_empty_or_nonempty with he|hne
 · simp [he,A.prof_eq_zero he]
 refine le_antisymm ?_ (Finset.sup_le fun i _ =>
  S.tri_mono _ _ ((A.phase_tile i).smul hτ).nonneg
   (smul_le_smul_of_nonneg_left (A.packet_le i) hτ))
 let z:=A.supp.sup (fun i => f (A.tile i))
 suffices 0≤A.prof∧f A.prof≤z from this.2
 rw [A.prof_eq_sup hne le_rfl]
 refine Finset.sup'_induction (p:=fun p => 0≤p∧f p≤z) _ _ ?_
  (fun i hi => ⟨(A.phase_tile i).nonneg,Finset.le_sup (f:=fun j => f (A.tile j)) hi⟩)
 rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩
 refine ⟨hp.trans le_sup_left,?_⟩
 have eq:τ•(p⊔q)=τ•p⊔τ•q:=by
  apply Profile.ext; intro z
  exact mul_max_of_nonneg _ _ hτ
 dsimp only [f]
 rw [eq,S.tri_sup _ _ (smul_nonneg hτ hp) (smul_nonneg hτ hq)]
 exact sup_le hp' hq'
variable [S.Local] {τ:ℝ}
omit [S.Local] in
private lemma row_free (hτ:0≤τ) (i):Free (P.row A τ i):=
 S.free_tri _ _ (smul_nonneg hτ (A.phase_tile i).nonneg)
lemma grade_rat (hτ:0≤τ) (i):Ratl (P.grade A τ i):=
 filtered_rat A.supp (P.row_free A hτ) (P.rat_joint ..) i
lemma grade_ranks (hτ:0≤τ):
  ∑ i∈A.supp,dirDist (P.row A τ i) (P.grade A τ i)=P.rank (τ•A.prof):=by
 rw [rank,tri_prof A hτ]
 exact (filtered_total _ (P.row_free A hτ) (P.rat_joint ..)).1
lemma graded_cost (hτ:0≤τ) (h:A.prof≤k):
  ∑ i∈A.supp,cost (P.grade A τ i)≤cost (P.J (τ•k)):=by
 apply (filtered_total _ (P.row_free A hτ) (P.rat_joint ..)).2.trans
 have hp:=smul_nonneg hτ A.prof_nonneg
 have le:=smul_le_smul_of_nonneg_left h hτ
 have f:=(S.free_tri P.a P.b hp).inf_cost (P.rat_J (hp.trans le))
 rw [J,← inf_assoc,inf_of_le_left (S.tri_mono _ _ hp le),tri_prof A hτ] at f
 exact f
private lemma shrinks (c:ℝ):
  Tendsto (fun τ => τ*c) (𝓝[>] 0) (𝓝 0):=by
 nth_rw 3 [← zero_mul c]
 exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const c
lemma rank_bounds (hk:k.Phase S.F):
  ∀ᶠ τ in 𝓝[>] (0:ℝ),
   τ*P.linear k-τ^2*(k.mu*k.nu)≤P.rank (τ•k) ∧
   P.rank (τ•k)≤τ*P.linear k+τ^2*(S.E k-k.mu*k.nu):=by
 filter_upwards [self_mem_nhdsWithin,(shrinks k.nu).eventually (ge_mem_nhds P.hx),
  (shrinks k.mu).eventually (ge_mem_nhds P.hy)] with τ (hτ:0<τ) hu hv
 rw [← Profile.nu_smul] at hu
 rw [← Profile.mu_smul] at hv
 have lo:=S.ξ_lower (hk.smul hτ.le) hu hv
 have hi:=S.ξ_upper (hk.smul hτ.le) hu hv
 rw [S.E_scale hk hτ.le] at hi
 rw [P.rank_eq (hk.smul hτ.le),linear,linear]
 rw [Profile.mu_smul,Profile.nu_smul] at lo hi ⊢
 exact ⟨by linear_combination lo,by linear_combination hi⟩
lemma total_deficit:
  ∃ C, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∑ i∈A.supp,P.deficit A τ i≤τ^2*C:=by
 let c i:=S.E (A.tile i)-(A.tile i).mu*(A.tile i).nu
 refine ⟨(∑ i∈A.supp,c i)+A.prof.mu*A.prof.nu,?_⟩
 have u : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ i∈A.supp,
   P.rank (τ•A.tile i)≤τ*P.linear (A.tile i)+τ^2*c i:=
  A.supp.eventually_all.mpr fun i _ => (P.rank_bounds (A.phase_tile i)).mono fun _ h => h.2
 filter_upwards [P.rank_bounds A.prof_phase,u,self_mem_nhdsWithin] with τ l u (hτ:0<τ)
 simp only [P.deficit_eq,Finset.sum_sub_distrib,P.grade_ranks A hτ.le]
 apply (sub_le_sub (Finset.sum_le_sum u) l.1).trans
 rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← linear_sum]
 exact le_of_eq (by ring)
lemma deficit_lim {i} (hi:i∈A.supp):
  Tendsto (fun τ => P.deficit A τ i/τ) (𝓝[>] 0) (𝓝 0):=by
 obtain ⟨C,h⟩:=P.total_deficit A
 refine squeeze_zero' (Eventually.mono self_mem_nhdsWithin fun τ (hτ:0<τ) =>
  div_nonneg (dirDist_nonneg ..) hτ.le) ?_ (shrinks C)
 filter_upwards [h,self_mem_nhdsWithin] with τ h hτ
 rw [div_le_iff₀' hτ,← mul_assoc,← sq]
 exact (Finset.single_le_sum (fun _ _ => dirDist_nonneg ..) (f:=P.deficit A τ) hi).trans h
end Patch
end Edges.Opp.Stage
end BSD.P2
end CurveBSD
end
section
namespace CurveBSD.BSD.P2
open MeasureTheory Set CurveBSD.BSD.Bound
namespace Seam
open scoped Classical
private def gate (F:Level) (g:F.G) (p:Seam) (h:GQ):ℝ → ℝ:=
 if F.res h=g then p.signal h else 0
private lemma gate_decay {p:Seam} {a:ℝ} (hp:p.HasDecay a) (F:Level) (g:F.G):
  P1.HasDecay a (gate F g p) ∧
  ∀ k,P1.decayNorm a k (gate F g p)≤p.decayNorm a k:=by
 refine P1.hasDecay_and_norm_le _ (fun k => p.decayNorm_nonneg ..) (fun h => ?_) ?_
 · unfold gate
   split
   · exact hp.decay.smooth _
   · exact contDiff_const
 intro k l hl h x
 unfold gate
 split
 · exact hp.decay.le_norm hl h x
 · simpa using p.decayNorm_nonneg a k
variable (p:Seam) (F:Level) (g:F.G)
private lemma color_level {p:Seam} {K:Level} (hp:p.AtLevel K) (h:F≤K):
  Function.FactorsThrough (fun z => if F.res z.g=g then p z else 0) K.resTime:=by
 intro x y he
 have hxy:F.res x.g=F.res y.g:=congrArg TimeType.g (show F.resTime x=F.resTime y by
  rw [← Level.restrTime_resTime h, ← Level.restrTime_resTime h y,he])
 dsimp only
 rw [hp he,hxy]
def color:Seam:=
 ofRaw (fun z => if F.res z.g=g then p z else 0)
  (by
   obtain ⟨K,hK⟩:=p.level
   exact ⟨K⊔F,color_level F g (hK.mono le_sup_left) le_sup_right⟩)
  (by
   obtain ⟨a,ha,h⟩:=p.smooth
   refine ⟨a,ha,?_⟩
   convert (gate_decay h F g).1 using 1
   ext
   dsimp [gate]
   split <;> simp [Profile.signal,Profile.bal])
@[simp] lemma color_apply (z:TimeAxis):
  p.color F g z=if F.res z.g=g then p z else 0:=by rfl
variable {p F g}
lemma color_atLevel {K:Level} (hp:p.AtLevel K) (h:F≤K):
  (p.color F g).AtLevel K:=color_level F g hp h
lemma color_decay {a:ℝ} (hp:p.HasDecay a) (F:Level) (g:F.G):
  (p.color F g).HasDecay a ∧ ∀ k,(p.color F g).decayNorm a k≤p.decayNorm a k:=by
 have he:(p.color F g).signal=gate F g p:=by
  ext
  simp only [Profile.signal,Profile.bal,color_apply,gate]
  split <;> simp [Profile.signal,Profile.bal]
 simp only [Profile.HasDecay,Profile.decayNorm,he]
 exact gate_decay hp F g
lemma color_support {z} (h:p.color F g z≠0):F.res z.g=g∧p z≠0:=by
 simpa using h
lemma compact_color (hp:p.Compact) (F:Level) (g:F.G):(p.color F g).Compact:=by
 obtain ⟨L,h⟩:=hp
 exact ⟨L,fun z hz => h z (color_support hz).2⟩
section Ctrl
variable {I:Type} {u:I → ℝ} {p:I → Seam}
lemma CtrlDecay.color {a:ℝ} (hp:CtrlDecay u p a) (F:Level) (g:I → F.G):
  CtrlDecay u (fun i => (p i).color F (g i)) a where
 decay i:=(color_decay (hp.decay i) _ _).1
 norm k:=expLin_norm_of_le (hp.norm k) (fun i => (color_decay (hp.decay i) _ _).2 k)
end Ctrl
end Seam
section
open CurveBSD.BSD.P2.Seam
open scoped Classical
variable (p:Seam) (F:Level) (g:F.G)
variable {p F g}
variable {I:Type} {u:I → ℝ} {p:I → Seam}
lemma Controlled.seam_color (hp:Controlled u p) (F:Level) (g:I → F.G):
  Controlled u (fun i => (p i).color F (g i)):=by
 obtain ⟨⟨K,hK⟩,a,ha,h⟩:=hp
 exact ⟨⟨K⊔F,fun i => color_atLevel ((hK i).mono le_sup_left) le_sup_right⟩,
  a,ha,h.color F g⟩
end
namespace Seam
open scoped Classical
variable (p:Seam) (F:Level) (g:F.G)
variable {p F g}
section Ctrl
variable {I:Type} {u:I → ℝ} {p:I → Seam}
end Ctrl
variable (a b c d:ℝ)
private lemma plateau_supp {a b c d x:ℝ} (h:trPlateau a b c d x≠0):
  |x| ≤ max |a| |d| := by
 obtain ⟨h,h'⟩:=trPlateau.support_subset h
 exact abs_le.mpr
  ⟨(neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans h.le),
   h'.le.trans ((le_abs_self _).trans (le_max_right ..))⟩
def plateau:Seam:=
 ofCompact (fun z => trPlateau a b c d z.t)
  ⟨Classical.ofNonempty,fun _ _ h => congrArg (trPlateau a b c d) (by simpa using congrArg TimeType.t h)⟩
  (fun _ => trPlateau.contDiff ..)
  ⟨_,fun _ h => plateau_supp h⟩
@[simp] lemma plateau_apply (z:TimeAxis):plateau a b c d z=trPlateau a b c d z.t:=by rfl
@[simp] lemma plateau_atLevel (F:Level):(plateau a b c d).AtLevel F:=
 fun _ _ h => congrArg (trPlateau a b c d) (by simpa using congrArg TimeType.t h)
@[simp] lemma plateau_compact:(plateau a b c d).Compact:=
 ⟨_,fun _ h => plateau_supp h⟩
lemma plateau_nonneg:0≤plateau a b c d:=fun _ => trPlateau.nonneg ..
variable {a b c d}
lemma plateau_one (hab:a<b) (hcd:c<d) {z:TimeAxis} (hz:z.t∈Icc b c):
  plateau a b c d z=1:=trPlateau.one hab hcd hz
section colPlateau
def colPlateau (F:Level) (g:F.G) (a b c d:ℝ):Seam:=
 (plateau a b c d).color F g
variable (F g a b c d)
@[simp] lemma colPlateau_apply (z:TimeAxis):
  colPlateau F g a b c d z=if F.res z.g=g then trPlateau a b c d z.t else 0:=by rfl
@[simp] lemma colPlateau_atLevel:(colPlateau F g a b c d).AtLevel F:=
 color_atLevel (plateau_atLevel ..) le_rfl
@[simp] lemma colPlateau_compact:(colPlateau F g a b c d).Compact:=
 compact_color (plateau_compact ..) F g
variable {F g a b c d}
end colPlateau
section ctrlPlateau
variable {I:Type} {u a b c d:I → ℝ}
end ctrlPlateau
end Seam
end P2
section
open CurveBSD.BSD.P2
open MeasureTheory Set CurveBSD.BSD.Bound
open CurveBSD.BSD.P2.Seam
open scoped Classical
variable (p:Seam) (F:Level) (g:F.G)
variable {p F g}
variable (a b c d:ℝ)
variable {a b c d}
variable {I:Type} {u a b c d:I → ℝ}
lemma Bound.ExpLin.stepCost {r:I → ℝ} (hr:ExpLin u r) (k:ℕ):
  ExpLin u (fun i => P1.stepCost k (r i)):=
 (((ExpLin.const u 1).max hr.abs).pow k).mul (ExpLin.const ..)
end
namespace P2
open MeasureTheory Set CurveBSD.BSD.Bound
namespace Seam
open scoped Classical
variable (p:Seam) (F:Level) (g:F.G)
variable {p F g}
variable (a b c d:ℝ)
variable {a b c d}
section ctrlPlateau
variable {I:Type} {u a b c d:I → ℝ}
end ctrlPlateau
end Seam
end P2
section
open CurveBSD.BSD.P2
open MeasureTheory Set CurveBSD.BSD.Bound
open CurveBSD.BSD.P2.Seam
open scoped Classical
variable (p:Seam) (F:Level) (g:F.G)
variable {p F g}
variable (a b c d:ℝ)
variable {a b c d}
variable {I:Type} {u a b c d:I → ℝ}
lemma Bound.ExpLin.plateauCost {r s:I → ℝ} (hr:ExpLin u r) (hs:ExpLin u s) (k:ℕ):
  ExpLin u (fun i => P1.plateauCost k (r i) (s i)):=
 ((ExpLin.const u (2^k)).mul (hr.stepCost k)).mul (hs.stepCost k)
end
namespace P2
open MeasureTheory Set CurveBSD.BSD.Bound
namespace Seam
open scoped Classical
variable (p:Seam) (F:Level) (g:F.G)
variable {p F g}
variable (a b c d:ℝ)
variable {a b c d}
section ctrlPlateau
variable {I:Type} {u a b c d:I → ℝ}
end ctrlPlateau
section bump
variable (x r:ℝ)
def bump:Seam:=
 let p:=plateau (x-r) (x-r/2) (x+r/2) (x+r)
 p.mu⁻¹•p
def colBump (F:Level) (g:F.G) (x r:ℝ):Seam:=
 (F.degree:ℝ)•(bump x r).color F g
@[simp] lemma bump_atLevel (F:Level):(bump x r).AtLevel F:=
 (plateau_atLevel _ _ _ _ F).smul _
@[simp] lemma bump_compact:(bump x r).Compact:=
 (plateau_compact ..).smul _
variable (F g)
@[simp] lemma colBump_atLevel:(colBump F g x r).AtLevel F:=
 (color_atLevel (g:=g) (bump_atLevel x r F) le_rfl).smul _
@[simp] lemma colBump_compact:(colBump F g x r).Compact:=
 (compact_color (bump_compact x r) F g).smul _
variable {x r F g}
end bump
variable {I:Type} {u x r:I → ℝ}
end Seam
end CurveBSD.BSD.P2
end
end
namespace CurveBSD.BSD.P2.Detection.Probe
open SharedCat H
variable {A:Arith} [Shifts A] [Good A] (r:Probe) {T:Tape A} [T.Good]
variable {b:ℝ} {U:Cut (T.obj b)}
private lemma stretch (hu:Clear U) (n:ℕ) {P:Pole} (hp:0≤P):
  ∃ Q:Pole,0≤Q∧Q.width=r.vol n∧P⊓Q=0 ∧
   size (T.cut b Q⊔U)=size (r.K T b n⊔U):=by
 let B:=r.B n
 have h:=(T.orbit_kernel b (B.pulse_nonneg r.F r.g) (B.atLevel_pulse ..)).sup
  (T.orbit_clear r.F hu)
 obtain ⟨s,_,hs⟩:=P.exists_timeBound
 let z:TimeAxis:=⟨s-B.x,1⟩
 have e:=h.size z
 rw [FreqBox.right_pulse,T.kernel_pulse,T.kernel_pulse] at e
 refine ⟨_,FreqBox.pole_nonneg _ _, ?_, ?_,e⟩
 · rw [FreqBox.width_pole_single,FreqBox.trans_μ,r.vol_eq]
   rfl
 · refine le_antisymm ?_ (le_inf hp (FreqBox.pole_nonneg _ _))
   rintro (v|y)
   · exact le_trans inf_le_right ((FreqBox.isAnchor_pole _ _ v).le)
   · by_cases hy:P (.inr y)=0
     · exact le_trans inf_le_left hy.le
     refine le_trans inf_le_right ?_
     have ht:y.t<(B.trans z.t).x:=by
      simpa [z] using (le_abs_self _).trans_lt (hs y hy)
     rw [FreqBox.pole_single_inr,ite_eq_right (fun h => ht.not_ge h.1.1)]
     rfl
lemma pack (hu:Clear U) (n k:ℕ) (hk:k*r.vol n≤b):
  k*dirDist ⊤ (r.K T b n⊔U)≤dirDist ⊤ U:=by
 suffices ∃ P:Pole,0≤P∧P.width=k*r.vol n ∧
   k*dirDist ⊤ (r.K T b n⊔U)≤dirDist ⊤ (T.cut b P⊔U) by
  obtain ⟨P,_,_,h⟩:=this
  exact h.trans (dirDist_mono le_rfl le_sup_right)
 induction k with
 | zero => exact ⟨0,le_rfl,by simp⟩
 | succ k ih =>
   rw [Nat.cast_succ,add_mul,one_mul] at hk
   obtain ⟨P,hp,w,h⟩:=ih ((le_add_of_nonneg_right (r.vol_pos n).le).trans hk)
   obtain ⟨Q,hq,d,disj,e⟩:=r.stretch hu n hp
   refine ⟨P⊔Q,hp.trans le_sup_left,?_,?_⟩
   · rw [← zero_add (P⊔Q), ← disj,inf_add_sup,Pole.width_add,w,d,
      Nat.cast_succ,add_mul,one_mul]
   rw [Nat.cast_succ,add_mul,one_mul,T.cut_sup b hp hq]
   refine (add_le_add h le_rfl).trans (le_trans ?_
    (dirDist_mono le_rfl (le_inf (sup_le_sup inf_le_left le_rfl)
     (sup_le_sup inf_le_right le_rfl))))
   have i:=size_inf_add_size_sup (T.cut b P⊔U) (T.cut b Q⊔U)
   rw [sup_sup_sup_comm,T.sup_cut_disjoint hp hq disj (by rwa [w,d]),top_sup_eq,e] at i
   simp only [dirDist_top_left]
   linarith only [i]
end CurveBSD.BSD.P2.Detection.Probe
noncomputable section
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Finset
open scoped Classical
namespace BSD.P2.Detection
open SharedCat H
variable {I:Type*}
section Excess
variable {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
private def exc (s:Finset I) (Y:I → L):=
 (∑ i∈s,dirDist ⊤ (Y i))-dirDist ⊤ (s.inf Y)
private lemma exc_cons {s:Finset I} (Y:I → L) {i} (hi:i∉s):
  exc (insert i s) Y=exc s Y+dirDist ⊤ (Y i⊔s.inf Y):=by
 rw [exc,exc,sum_insert hi,inf_insert]
 simp only [dirDist_top_left]
 linarith only [size_inf_add_size_sup (Y i) (s.inf Y)]
private lemma detect_family (s:Finset I) (Y:I → L) (u:L)
  (h:size (⊤:L) ≤ ∑ i∈s,dirDist ⊤ (Y i)):
  size u ≤ ∑ i∈s,dirDist u (Y i)+exc s Y:=by
 rw [← dirDist_bot]
 refine (dirDist_triangle _ (s.inf Y) _).trans (add_le_add ?_ ?_)
 · refine le_trans ?_ (dirDist_finset_inf_le s (fun _ => u) Y)
   exact dirDist_mono (Finset.le_inf fun _ _ => le_rfl) le_rfl
 · rw [dirDist_bot,exc,dirDist_top_left]; exact le_sub_comm.mpr (sub_le_sub h le_rfl)
end Excess
namespace Probe
variable {A:Arith}
variable (r:Probe) {T:Tape A} {w b:ℝ}
abbrev screen (n:ℕ) (Y:Cut (T.obj w)):A.C:=
 face (pushCut (r.e T w n) Y)
abbrev readout (n) (Y:Cut (T.obj w)):
  r.S T w n ⟶ r.screen n Y:=
 faceπ (pushCut (r.e T w n) Y)
lemma read_bundle (n) {Y:Cut (T.obj w)} (hy:Rational Y):
  Bundle (r.screen n Y):=
 (hy.push _).bundle_face
lemma read_kills (n) {Y:Cut (T.obj w)} (hy:Rational Y):
  pushCut (r.e T w n ≫ r.readout n Y) Y≤⊥:=by
 rw [pushCut_comp,pushCut_le_iff,(hy.push _).pull_faceπ_bot]
lemma read_cost [T.Base] (n) {Y:Cut (T.obj w)} (hy:Clear Y):
  deg (r.screen n Y)≤deg (r.S T w n):=by
 rw [screen,face,deg_quot]
 apply sub_le_self
 change 0≤cutDeg _
 exact hy.cutDeg_zero.ge.trans (hy.rational.cutDeg_le_push _)
variable [Shifts A] [Good A] [T.Good] {n:ℕ}
private lemma gap (hw:r.vol n≤w) (U:Cut (T.obj w)):
  r.vol n-size (pushCut (r.e T w n) U)=dirDist ⊤ (r.K T w n⊔U):=by
 have hn:=(r.vol_pos _).le.trans hw
 rw [size_pushCut,r.ker,inf_comm,dirDist_top_left,size_top]
 have top:size (⊤:Cut (T.obj w))=w:=by simp [posPart_eq_self.mpr hn]
 have bot:size (r.K T w n)=w-r.vol n:=T.size_cut_of_le (r.tag_nn n) hw
 rw [size_top] at top
 linarith only [top,bot,size_inf_add_size_sup (r.K T w n) U]
variable (d:Depth A)
private lemma packed_reduction (hb:r.vol n≤b) {U:Cut (T.obj b)} (hu:Clear U)
  (k:ℕ) (hk:k*r.vol n≤b) (pos:0<(k:ℝ)):
  colen (d.thru (r.e T b n) U)≤dirDist ⊤ U*(d.cost/k)+r.fee T b n:=by
 have:=r.epi T hb
 have:=hu.neutral
 have h:=(red_bounds d ((sat U).arrow ≫ r.e T b n) (r.e T b n)).2
 rw [pushCut_comp,pushCut_arrow_top,hu.rational.liftCut_sat,
  ← d.thru_as_image, ← d.leak_eq] at h
 rw [d.colen_cost,r.mass_S]
 have h₁:=mul_le_mul_of_nonneg_right
  ((le_div_iff₀' pos).mpr (r.pack hu n k hk)) d.cost_nonneg
 rw [div_mul_eq_mul_div,mul_div_assoc, ← r.gap hb] at h₁
 linarith only [h,h₁,r.fee_le T b n]
variable {q:Nat.Primes} (hq : ∀ s,d.Coprm (A.shiftP q s))
variable (hb:r.vol n≤b) (hw:b≤w)
variable (Y:I → Cut (T.obj b)) (Z:I → Cut (T.obj w))
variable (hy : ∀ i,Clear (Y i)) (hz : ∀ i,Clear (Z i))
variable (compat : ∀ i,pushCut (T.radix q b w) (Y i)≤Z i)
private def obs (n) (U:Cut (T.obj w)):=d.spec (pushCut (r.e T w n) U)
include hy in
omit [Good A] in
private lemma clear_inf (s:Finset I):Clear (s.inf Y):=by
 rw [Finset.inf_eq_iInf]
 exact clear_iInf fun _ => clear_iInf fun _ => hy _
include hq hw hy hz compat
private lemma pair (s:Finset I) (i:I):
  colen (r.obs d n (Z i)⊔s.inf (fun j => r.obs d n (Z j))) ≤
   colen (d.thru (r.e T b n) (Y i⊔s.inf Y)):=by
 obtain ⟨f,eq,iso⟩:=r.stride T n hq hw
 have le (U:Cut (T.obj b)) (j:I) (h:U≤Y j):
   (d.thru (r.e T b n) U).push (d.redMap f)≤r.obs d n (Z j):=
  (d.thru_square _ eq (hz j).rational
   ((pushCut_mono _ h).trans (compat j))).trans (d.thru_le_spec _ (hz j).rational)
 rw [← colen_pull (d.redMap f)]
 apply colen_anti
 rw [← Subobject.push_le_iff_le_pull,d.thru_sup _ (hy i),Subobject.push_sup]
 · exact sup_le_sup (le _ _ le_rfl) (Finset.le_inf fun j hj => le _ _ (Finset.inf_le hj))
 · exact clear_inf _ hy s
include hb
private lemma excess_reduced (k:ℕ) (hk:k*r.vol n≤b) (pos:0<(k:ℝ)) (s:Finset I):
  exc s (fun i => r.obs d n (Z i)) ≤
   exc s Y*(d.cost/k)+s.card*r.fee T b n:=by
 induction s using Finset.induction_on with
 | empty => simp [exc]
 | insert i s hi ih =>
   rw [exc_cons _ hi,exc_cons _ hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
   have h:=(r.pair d hq hw Y Z hy hz compat s i).trans
    (r.packed_reduction d hb ((hy i).sup (clear_inf _ hy s)) k hk pos)
   exact (add_le_add ih h).trans_eq (by ring)
variable [Fintype I]
variable (joint:(⨅ i,Y i)=⊥)
variable (upper : ∑ i,dirDist ⊤ (Y i)≤b+b^2)
include joint upper
private lemma small_exc:
  exc univ (fun i => r.obs d n (Z i)) ≤
   2*b*r.vol n*d.cost+Fintype.card I*r.fee T b n:=by
 let k := ⌊b/r.vol n⌋₊
 have h1:1≤b/r.vol n:=(one_le_div (r.vol_pos n)).mpr hb
 have hk:1≤k:=Nat.le_floor (by simpa)
 have hb':=(r.vol_pos n).trans_le hb
 have budget:exc univ Y≤b^2:=by
  simp [exc,Finset.inf_eq_iInf,joint,posPart_eq_self.mpr hb'.le]
  exact upper.trans_eq (add_comm ..)
 have ht:b/r.vol n≤(k:ℝ)*2:=
  (Nat.lt_floor_add_one _).le.trans
   (by linarith only [show (1:ℝ)≤k by exact_mod_cast hk])
 have hd:exc univ Y/k≤2*b*r.vol n:=by
  rw [div_le_iff₀ (by positivity)]
  refine budget.trans ?_
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ (r.vol_pos n)).mp ht) hb'.le]
 refine (r.excess_reduced d hq hb hw Y Z hy hz compat k
  ((le_div_iff₀ (r.vol_pos n)).mp (Nat.floor_le (by linarith only [h1])))
  (by positivity) _).trans (add_le_add ?_ le_rfl)
 rw [← mul_div_assoc, ← div_mul_eq_mul_div]
 exact mul_le_mul_of_nonneg_right hd d.cost_nonneg
lemma spanning
  (lower:r.vol n ≤ ∑ i,dirDist ⊤ (r.K T w n⊔Z i))
  (U:Cut (T.obj w)):
  d.leak (r.e T w n) U ≤
   (∑ i,d.leak (r.e T w n ≫ r.readout n (Z i)) U) +
   (2*b*r.vol n*d.cost+Fintype.card I*r.fee T b n):=by
 have hn:=hb.trans hw
 rw [d.leak_eq]
 simp_rw [readout,d.thru_face]
 refine (detect_family univ (fun i => r.obs d n (Z i)) _ ?_).trans
  (add_le_add le_rfl (r.small_exc d hq hb hw Y Z hy hz compat joint upper))
 change _ ≤ ∑ i,colen (r.obs d n (Z i))
 simp_rw [obs,d.colen_spec ((hz _).rational.push _),d.size_top_red,
  r.mass_S,r.gap hn, ← sum_mul]
 exact mul_le_mul_of_nonneg_right lower d.cost_nonneg
end Probe
end BSD.P2.Detection
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Finset CategoryTheory CategoryTheory Limits MonoidalCategory
open scoped Classical
open BSD.H.Mat
namespace BSD.P2.Detection
open CurveBSD.BSD.P2.H SharedCat
variable {F:Level} {I:Type} {A:Arith} {depth:Pole → Depth A}
section
variable {r:Rate} (act:Action depth F r)
private lemma act_sum {K:Type*} (f:K → Box r) (hf : ∀ i,Allowed F (f i)) (s:Finset K):
  Allowed F (∑ i∈s,f i)∧act.act (∑ i∈s,f i) = ∑ i∈s,act.act (f i):=by
 induction s using Finset.induction_on with
 | empty => simp [Allowed.zero]
 | insert i s hi ih =>
   rw [sum_insert hi,sum_insert hi,act.add (hf i) ih.1,ih.2]
   exact ⟨(hf i).add ih.1,rfl⟩
variable {X Y Z W:A.C} (f:GenHom X Y)
private lemma gt_add (g h:GenHom Z W):genTensor f (g+h)=genTensor f g+genTensor f h:=by
 simp [genTensor,tensorHom_def]
private lemma gt_sub (g h:GenHom Z W):genTensor f (g-h)=genTensor f g-genTensor f h:=by
 rw [eq_sub_iff_add_eq, ← gt_add,sub_add_cancel]
private lemma gt_sum {K:Type*} [Fintype K] (g:K → GenHom Z W):
  genTensor f (∑ i,g i) = ∑ i,genTensor f (g i):=by
 simp only [genTensor,tensor_sum,Preadditive.sum_comp,Preadditive.comp_sum]
private lemma carries_tensor {d e:Depth A} (φ:X ⟶ Y) {g:GenHom Z W}
  (hg:Carries d e g):Carries d e (genTensor (A.η.map φ) g):=by
 simpa using (Carries.map (d:=0) φ).tensor hg
end
variable {p:BudgetPlan F I} {b:ℕ}
variable (data:Data depth F)
variable (s:Signal p b) (a:Action depth F s.r)
variable {X Y Z:A.C}
private def wave (f:X ⟶ Y) (M:Box s.r):=genTensor (A.η.map f) (a.act M)
private lemma exists_entry (f:X ⟶ Y) (i j)
  (hf:Carries 0 (depth (p.w i j)) (A.η.map f)):
  ∃ t:X ⊗ a.obj ⟶ Y ⊗ a.obj,
   A.η.map t=wave s a f (s.C i j) ∧
   (i≠j → (depth p.d).redMap t=0) ∧
   (i=j → size (imageSubobject ((depth p.d).redMap t)) =
    size (imageSubobject ((depth p.d).redMap f))):=by
 classical
 by_cases h:i=j
 · subst j
   refine ⟨f ▷ _, ?_,fun h => (h rfl).elim,fun _ => ?_⟩
   · rw [wave,s.diag,a.one]
     simpa using (genTensor_map f (𝟙 a.obj)).symm
   · rw [Depth.redMap_whiskerRight,Depth.size_image_redTensorMap_id_right,
      a.rank,mul_one]
 · have hc:=hf.tensor (a.carries (p.w_eff i j) p.d_eff (s.off h))
   rw [add_comm (depth (p.w i j)),Carries.shift_iff,Carries.from_zero_iff] at hc
   obtain ⟨u,hu⟩:=hc
   refine ⟨_,hu,fun _ => ?_,fun h' => (h h').elim⟩
   rw [Depth.redMap_comp,Depth.redMap_tr_self,comp_zero]
include data
private lemma exists_node [Bundle X] (f:X ⟶ Y) (M:Box s.r)
  (h:Budget F s.err M):
  ∃ t,Locates (depth p.e) (wave s a f M) t:=by
 have hc:=a.carries s.err_eff .zero (M:=M) (by simpa)
 rw [data.zero] at hc
 exact (carries_tensor f hc).exists_locates (data.coprm p.e_eff s.err_eff s.sep)
private lemma residue_entry (f:X ⟶ Y) (i j):
  Locates (depth p.e) (wave s a f (s.C i j - ∑ c,s.R j c*s.L i c)) 0:=by
 have he:=s.err_eff
 have hw:=p.w_eff i j
 have he':=data.coprm p.e_eff he s.sep
 apply (carries_tensor f
  (a.carries (hw.add (he.add he)) p.e_eff (s.residue i j))).locates_zero
 rw [data.add hw (he.add he),data.add he he]
 exact (data.coprm p.e_eff hw (p.w_sep i j)).add_right (he'.add_right he')
omit data in
private lemma sig_allow (i j):Allowed F (s.C i j):=by
 by_cases h:i=j
 · subst j; rw [s.diag]; exact .one
 · exact (s.off h).allows ((p.w_eff i j).valid.sub p.d_eff.valid)
private lemma transfer (f:X ⟶ Z) (g:Z ⟶ Y) (i j)
  (l:Fin b → ((depth p.e).red (X ⊗ a.obj) ⟶ (depth p.e).red (Z ⊗ a.obj)))
  (r:Fin b → ((depth p.e).red (Z ⊗ a.obj) ⟶ (depth p.e).red (Y ⊗ a.obj)))
  (hl : ∀ c,Locates (depth p.e) (wave s a f (s.L i c)) (l c))
  (hr : ∀ c,Locates (depth p.e) (wave s a g (s.R j c)) (r c)):
  Locates (depth p.e) (wave s a (f ≫ g) (s.C i j)) (∑ c,l c ≫ r c):=by
 have hL c:=(s.left i c).allows s.err_eff.valid
 have hR c:=(s.right j c).allows s.err_eff.valid
 obtain ⟨h1,h2⟩:=act_sum a _ (fun c => (hR c).mul (hL c)) univ
 have hs:Locates (depth p.e) (wave s a (f ≫ g) (∑ c,s.R j c*s.L i c))
   (∑ c,l c ≫ r c):=by
  rw [wave,h2,gt_sum]
  apply Locates.sum; intro c _
  rw [a.mul (hR c) (hL c),Functor.map_comp, ← genTensor_comp]
  exact (hl c).comp (hr c)
 have h:=residue_entry data s a (f ≫ g) i j
 rw [wave,a.sub (sig_allow s i j) h1,gt_sub] at h
 simpa only [wave,sub_add_cancel,zero_add] using h.add hs
omit data
variable [Fintype I] {U V Q:I → A.C}
variable [∀ i,Neutral (U i)] [∀ i,Bundle (V i)]
variable [Bundle Z]
variable [∀ i,Neutral (Q i)] (q : ∀ i,Q i ⟶ V i) [∀ i,Epi (A.η.map (q i))]
include data s q
lemma link (f : ∀ i,U i ⟶ Z) (g : ∀ j,Z ⟶ V j)
  (h : ∀ i j,Carries 0 (depth (p.w i j)) (A.η.map (f i ≫ g j))):
  (∑ i,size (imageSubobject ((depth p.d).redMap (f i ≫ g i))))*(depth p.e).cost ≤
   (b*(P2.H.mass Z*(depth p.e).cost) + ∑ j,deg (V j))*(depth p.d).cost:=by
 obtain ⟨a⟩:=data.action s.r
 choose t hw hoff hdiag using fun i j => exists_entry s a _ i j (h i j)
 choose l hl using fun i c => exists_node data s a (f i) _ (s.left i c)
 choose r hr using fun j c => exists_node data s a (g j) _ (s.right j c)
 have hc (i j):(depth p.e).redMap (t i j) = ∑ c,l i c ≫ r j c:=by
  have hloc:=Locates.map (v:=depth p.e) (t i j)
  rw [hw] at hloc
  exact hloc.unique (transfer data s a _ _ i j _ _ (hl i) (hr j))
 have epi (i):Epi (A.η.map (q i ▷ a.obj)):=by
  rw [← tensorHom_id, ← genTensor_map,genTensor]
  rw [A.η.map_id,tensorHom_id]
  infer_instance
 simpa only [hdiag,deg_tensor,deg_eq_zero a.obj,mass_tensor,a.rank,
  mul_zero,zero_add,mul_one] using bus (depth p.d) (depth p.e) t hoff
   (fun i => q i ▷ a.obj) l (fun c j => r j c) hc
end BSD.P2.Detection
end CurveBSD
end
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Filter Finset
open scoped Classical Topology
open BSD.H.Mat
noncomputable section
namespace BSD.P2.Detection
open CurveBSD.BSD.P2.H SharedCat
variable {A:Arith} [Shifts A]
section Split
variable {F:Level} {p:Pole}
private lemma depth_sum (data:Data A.depth F)
  {K:Type*} (s:Finset K) (q:K → Pole) (hq : ∀ k,Effective F (q k)):
  Effective F (∑ k∈s,q k) ∧
   A.depth (∑ k∈s,q k) = ∑ k∈s,A.depth (q k):=by
 induction s using Finset.induction_on with
 | empty => simp [Effective.zero]
 | insert k s hk ih =>
   rw [sum_insert hk,sum_insert hk,data.add (hq k) ih.1,ih.2]
   exact ⟨(hq k).add ih.1,rfl⟩
omit [Shifts A] in
private lemma le_down_sum {K:Type*} (s:Finset K) (q:K → Depth A)
  (hq:Pairwise (fun i j => (q i).Coprm (q j)))
  {X:A.C} (S:Subobject X)
  (h : ∀ i∈s,S≤(q i).down X):
  S≤(∑ k∈s,q k).down X:=by
 induction s using Finset.induction_on with
 | empty => simp
 | insert k s hk ih =>
   have hc:(q k).Coprm (∑ i∈s,q i):=
    Depth.coprm_sum_right fun i hi => hq (ne_of_mem_of_not_mem hi hk).symm
   rw [sum_insert hk,hc.down_inf]
   exact le_inf (h k (by simp)) (ih fun i hi => h i (mem_insert_of_mem hi))
private lemma le_down_depth (data:Data A.depth F) (hp:Effective F p)
  {X:A.C} (S:Subobject X)
  (h : ∀ z,0<p.down F z → S≤(A.shiftAt F z (p.down F z)).down X):
  S≤(A.depth p).down X:=by
 let s:=(p.downFinsupp F).support
 let q z:=p.down F z•(Cell.place F z).pole
 have hq z:Effective F (q z):=(Effective.place F z).smul (Pole.down_nonneg hp.nonneg z)
 have he:p = ∑ z∈s,q z:=
  hp.valid.1.pin_eq.symm.trans hp.valid.2.pin_eq_ofPlaces
 have hc:Pairwise (fun i j => (A.depth (q i)).Coprm (A.depth (q j))):=by
  intro i j hij
  apply data.coprm (hq i) (hq j)
  refine le_antisymm ?_ (le_inf (hq i).nonneg (hq j).nonneg)
  rintro (v|z)
  · by_cases h:v.res F=i
    · simp [q,h,hij]
    · simp [q,Cell.place_pole_inl,h]
  · exact min_le_of_left_le ((hq i).valid.1 z).le
 rw [he,(depth_sum data s q hq).2]
 refine le_down_sum _ _ hc _ (fun z hz => ?_)
 unfold q; rw [A.depth_place _ _ (Pole.down_nonneg hp.nonneg z)]
 exact h z ((Pole.down_nonneg hp.nonneg z).lt_of_ne
  (Finsupp.mem_support_iff.mp hz).symm)
end Split
omit [Shifts A] in
private lemma carries_down {X Y:A.C} [Bundle Y] (f:X ⟶ Y)
  (d:Depth A) (h:imageSubobject f≤d.down Y):
  Carries 0 d (A.η.map f):=by
 rw [Carries.from_zero_iff]
 refine ⟨(d.down Y).factorThru f (Subobject.image_le_iff.mp h) ≫ inv (d.lift Y), ?_⟩
 rw [Category.assoc, ← d.lift_arrow,IsIso.inv_hom_id_assoc,Subobject.factorThru_arrow]
namespace Probe
variable (r:Probe) {T:Tape A} {w:ℝ}
variable {I:Type} [Fintype I] (p:BudgetPlan r.F I)
private def tabs (j:I):Finset (I×Place r.F):=
 univ.biUnion fun i => ((p.w i j).downFinsupp r.F).support.image (Prod.mk i)
private def cash (j) (x:I×Place r.F):=(p.w x.1 j).down r.F x.2
private lemma tabs_iff (i j z):(i,z)∈r.tabs p j ↔ 0<r.cash p j (i,z):=by
 simp [tabs,cash]
 exact Pole.down_nonneg (p.w_eff i j).nonneg z
def price (v:Place r.F) (s:ℝ):=
 (r.ρ*s)•(Cell.place r.F (r.image v)).pole
variable (V Y:I → Cut (T.obj w))
def Bridges:Prop:=
 ∀ i j z,let c:=(p.w i j).down r.F (r.image z)
  0<c → (∃ y,z=Place.finite y) ∧
   V i≤Y j⊔T.cut w ((c/r.ρ)•(Cell.place r.F z).pole)
private def charge (A:Arith) [Shifts A] (j) (x:I×Place r.F):=
 A.shiftAt r.F x.2 (r.cash p j x)
private def lineCut (T:Tape A) (w:ℝ) (j) (x:I×Place r.F):=
 T.cut w ((r.cash p j x/r.ρ)•(Cell.place r.F (r.g•x.2)).pole)
private def tax (T:Tape A) (w:ℝ) (n:ℕ) (j):=
 ∑ x∈r.tabs p j,(r.charge p A j x).leak (r.e T w n) (r.lineCut p T w j x)
private lemma tabs_map (x:Place r.F):r.image (r.g•x)=x:=inv_smul_smul ..
variable (bridge:r.Bridges p V Y)
include bridge
omit [Shifts A] in
private lemma event {j} {x:I×Place r.F} (hx:x∈r.tabs p j):
  0<r.cash p j x ∧
  (∃ y,r.g•x.2=Place.finite y) ∧
  V x.1≤Y j⊔r.lineCut p T w j x:=by
 obtain ⟨i,z⟩:=x
 have hc:=(r.tabs_iff p ..).mp hx
 have h:=bridge i j (r.g•z)
 rw [r.tabs_map] at h
 exact ⟨hc,h hc⟩
variable [Good A] [T.Good]
private lemma tax_limit (j):
  Tendsto (fun n => r.tax p T w n j/r.vol n) atTop (𝓝 0):=by
 unfold tax
 simp_rw [Finset.sum_div]
 rw [← sum_const_zero (s:=r.tabs p j)]
 refine tendsto_finsetSum _ fun x hx => ?_
 obtain ⟨hc,⟨y,hy⟩,_⟩:=r.event p V Y bridge hx
 have h:=r.finite T (w:=w) y (div_pos hc r.ρ_pos) (le_refl 0)
 unfold leak line drop at h
 simp_rw [← hy,r.tabs_map,mul_div_cancel₀ _ r.ρ_pos.ne',zero_smul,add_zero] at h
 exact h
variable (data:Data A.depth r.F)
variable (y : ∀ i,Clear (Y i))
variable {v:_} {s:ℝ} (hd:p.d=r.price (.infinite v) s) (hs:0<s)
include data y hd hs
variable {n:ℕ} (hw:r.vol n≤w)
private lemma column (j):
  ∃ Z, ∃ g:r.screen n (Y j) ⟶ Z,
   Bundle Z∧IsIso (A.η.map g)∧deg Z≤r.fee T w n+r.tax p T w n j ∧
   IsIso ((A.depth p.d).redMap g)∧IsIso ((A.depth p.e).redMap g) ∧
   ∀ i,(A.depth (p.w i j)).thru
    ((r.e T w n ≫ r.readout n (Y j)) ≫ g) (V i)=⊥:=by
 have:=r.read_bundle n (y j).rational
 obtain ⟨Z,g,b,k,t,h,hg⟩:=patch (r.e T w n ≫ r.readout n (Y j))
  (r.tabs p j) (r.charge p A j) (r.lineCut p T w j)
 refine ⟨Z,g,b,k,t.trans ?_,hg _ ?_,hg _ ?_, ?_⟩
 · exact add_le_add ((r.read_cost n (y j)).trans (r.fee_le T w n))
    (sum_le_sum fun _ _ => Depth.leak_comp ..)
 · intro x hx
   obtain ⟨_,⟨z,hz⟩,_⟩:=r.event p V Y bridge hx
   rw [hd,price,A.depth_place _ _ (mul_pos r.ρ_pos hs).le]
   exact A.shiftAt_coprm _ (fun e => by
    rw [← e,image,smul_inv_smul] at hz; cases hz) _ _
 · rintro ⟨i,z⟩ hx
   refine (A.shiftAt_coprm_depth p.e_eff.nonneg p.e_eff.valid.1 p.e_eff.valid.2 ?_ _).symm
   have eq:=Pole.down_inf p.e (p.w i j) _ z
   rw [p.w_sep,Pole.down_zero] at eq
   exact ((min_choice ..).resolve_right (fun h =>
    ((r.tabs_iff p ..).mp hx).ne (eq.trans h))).symm.trans eq.symm
 · intro i
   rw [Depth.thru_eq_bot]
   apply le_down_depth data (p.w_eff i j)
   intro z hz
   have hx:=(r.tabs_iff p ..).mpr hz
   obtain ⟨hc,_,hle⟩:=r.event p V Y bridge hx
   rw [← Depth.thru_eq_bot, ← le_bot_iff]
   refine (Depth.thru_split _ _ (y j) ?_ hle ?_).trans (h _ hx).le
   · exact T.clear_cut_pin w
      (smul_nonneg (div_pos hc r.ρ_pos).le (Cell.pole_nonneg _))
      ((Cell.isPin_place _ _).smul _)
   · rw [pushCut_comp,le_bot_iff.mp (r.read_kills n (y j).rational),pushCut_bot]
variable (x : ∀ i,Clear (V i))
include hw x
private lemma matrix {a} (sig:Signal p a):
  (∑ i,(A.depth p.d).leak (r.e T w n ≫ r.readout n (Y i)) (V i))*p.e.width ≤
   (a*(r.vol n*p.e.width) +
    ∑ j,(r.fee T w n+r.tax p T w n j))*p.d.width:=by
 choose Z g bun gen charge localIso _ paid using r.column p V Y bridge data y hd hs (n:=n)
 let c i:=r.readout n (Y i) ≫ g i
 let q i:=r.e T w n ≫ c i
 let f i:=(sat (V i)).arrow ≫ r.e T w n
 have:=r.epi T hw
 have epi (i):Epi (A.η.map (q i)):=by
  simp only [q,c,Functor.map_comp]
  infer_instance
 have hit i j:Carries 0 (A.depth (p.w i j)) (A.η.map (f i ≫ c j)):=by
  apply carries_down
  rw [show f i=_ ≫ _ from rfl,Category.assoc]
  simpa only [Category.assoc] using! (Depth.thru_eq_bot ..).mp (paid j i)
 have:=fun i => (x i).neutral
 have h:=link data sig q f c hit
 rw [data.cost p.d_eff,data.cost p.e_eff,r.mass_S] at h
 refine le_trans (le_of_eq (congrArg (· * _) (sum_congr rfl ?_))) (h.trans ?_)
 · intro i _
   rw [← Depth.leak_comp_mono _ _ _ (g i),Depth.leak_eq,Depth.thru_as_image]
   simp only [f,c,Category.assoc]
 · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (sum_le_sum fun j _ => charge j))
    (Pole.width_nonneg p.d_eff.nonneg)
omit hw in
lemma total {a} (sig:Signal p a) (he:0<p.e.width) (hw:0<w)
  {c:ℝ} (hc:(a+Fintype.card I*(r.ρ*w)/p.e.width)*p.d.width<c):
  ∀ᶠ n in atTop,
   (∑ i,(A.depth p.d).leak (r.e T w n ≫ r.readout n (Y i)) (V i))/r.vol n<c:=by
 have h:=tendsto_finsetSum univ fun i _ => (r.fee_limit T w).add
  (r.tax_limit p V Y bridge i)
 simp_rw [add_zero, ← add_div, ← sum_div] at h
 rw [sum_const,nsmul_eq_mul,card_univ] at h
 filter_upwards [r.vol_small hw,(((h.div_const p.e.width).const_add
  (a:ℝ)).mul_const p.d.width).eventually (gt_mem_nhds hc)] with n hn h
 have m:=r.matrix p V Y bridge data y hd hs hn x sig
 have:=r.vol_pos n
 refine lt_of_le_of_lt ?_ h
 rw [div_le_iff₀ this, ← mul_le_mul_iff_left₀ he]
 exact m.trans_eq (by field_simp)
end Probe
end BSD.P2.Detection
end
end CurveBSD
end
noncomputable section
open Filter
namespace CurveBSD.BSD.P2.H.BitDeck
open Obs Real Score Filter
open scoped Topology
variable {A:Arith} (D:BitDeck A)
variable {α:Type} [FinAlphabet α]
private def cost (o p:Obs α) (a b:ℝ):=
 ((D.read o).scale a).d₂ ((D.read p).scale b)
private def leg (a b H R:ℝ):=
 √(a^2*H+b^2*R-2*(a*b*H))
private lemma cost_eq (o p:Obs α) {a b:ℝ} (ha:0≤a) (hb:0≤b):
  D.cost o p a b =
   √(a^2*o.entropy+b^2*p.entropy-2*(a*b*(D.read o).inner (D.read p))):=by
 rw [cost, ← sqrt_sq (d₂_nonneg ..),d₂_sq_inner ((D.read_l2 _).scale a) ((D.read_l2 _).scale b),
  inner_scale_sq _ ha,inner_scale_sq _ hb,inner_read_self,inner_read_self,
  scale_inner _ _ ha,inner_scale _ _ hb]
 congr 1; ring
private lemma leg_bound (o u:Obs α) (h:Finer u o)
  {a b l H R:ℝ} (ha:0≤a) (hb:0≤b) (hl:0≤l)
  (ho:o.entropy=l*H) (hu:u.entropy≤l*R):
  D.cost o u a b ≤ √l*leg a b H R:=by
 rw [cost_eq _ _ _ ha hb,inner_finer D h,ho,leg, ← sqrt_mul hl]
 apply sqrt_le_sqrt
 linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg b)]
private lemma detour (o p u v:Obs α)
  (hu:Finer u o) (hv:Finer v p)
  {a b c l H H' R M:ℝ} (ha:0≤a) (hb:0≤b) (hc:0≤c) (hl:0≤l)
  (eo:o.entropy=l*H) (ep:p.entropy=l*H')
  (eu:u.entropy≤l*R) (ev:v.entropy≤l*R)
  (hm:(D.read u).d₂ (D.read v)≤M):
  D.cost o p a b ≤ √l*(leg a c H R+leg b c H' R)+c*M:=by
 have O:=(D.read_l2 o).scale a
 have P:=(D.read_l2 p).scale b
 have U:=(D.read_l2 u).scale c
 have V:=(D.read_l2 v).scale c
 rw [mul_add,add_assoc,add_comm (_*leg b c H' R)]
 apply (d₂_triangle O U P).trans
 refine add_le_add (leg_bound D o u hu ha hc hl eo eu) ((d₂_triangle U V P).trans ?_)
 rw [d₂_scale (D.read_l2 _) (D.read_l2 _) hc,d₂_comm ((D.read v).scale c)]
 exact add_le_add (mul_le_mul_of_nonneg_left hm hc) (leg_bound D p v hv hb hc hl ep ev)
variable [Fintype α] {q i j:ℕ}
private lemma copies (o p:Obs α) (ho:o.Digits q i) (hp:p.Digits q j)
  (r t:ℝ) (B:ℕ) (hB:0<B) (l:ℕ):
  ∃ (X:Type) (_:FinAlphabet X) (_:Fintype X) (O P:Obs X),B∣Nat.card X ∧
   O.Digits q (l*i)∧P.Digits q (l*j) ∧
   O.chernoff P (l*r) t=(o.chernoff p r t)^l ∧
   (D.read O).inner (D.read P)=l*(D.read o).inner (D.read p):=by
 induction l with
 | zero =>
   have:FinAlphabet (Fin B):=⟨by simpa using hB⟩
   exact ⟨Fin B,inferInstance,inferInstance,blank,blank,by simp,
    by simpa using digits_blank _,by simpa using digits_blank _,by simp [chernoff_blank],by simp⟩
 | succ l ih =>
   obtain ⟨X,_,_,O,P,h,u,v,e,f⟩:=ih
   rw [Nat.succ_mul,Nat.succ_mul]
   refine ⟨X×α,inferInstance,inferInstance,O.prod o,P.prod p,
    by rw [Nat.card_prod]; exact dvd_mul_of_dvd_left h _,u.prod ho,v.prod hp, ?_, ?_⟩
   · rw [Nat.cast_succ,add_mul,one_mul,chernoff_prod,e,pow_succ]
   · rw [inner_prod,f,Nat.cast_succ,add_mul,one_mul]
private lemma finite_estimate (hq:1<q)
  (o p:Obs α) (ho:o.Digits q i) (hp:p.Digits q j)
  {a b c:ℝ} (ha:0≤a) (hb:0≤b) (hc:0≤c)
  (l m n:ℕ) (r R t:ℝ) (hr:o.joint p≤r)
  (hm:l*r≤(m*n:ℕ)*log q) (hM:(m*n:ℕ)*log q≤l*R)
  (ht:t∈Set.Ioc 0 1) (hs:(o.chernoff p r t)^l*((q:ℝ)^n)^2≤1):
  √l*D.cost o p a b ≤
   √l*(leg a c o.entropy R+leg b c p.entropy R)+c*(m*(8 * √(log q))):=by
 have:NeZero q:=⟨by omega⟩
 obtain ⟨X,_,_,O,P,B,u,v,e,f⟩:=copies D o p ho hp r t (q^(m*n)) (by positivity) l
 have eo:O.entropy=l*o.entropy:=by rw [u.entropy,ho.entropy,Nat.cast_mul,mul_assoc]
 have ep:P.entropy=l*p.entropy:=by rw [v.entropy,hp.entropy,Nat.cast_mul,mul_assoc]
 have dv (w:Obs X) (z:ℕ) (h:w.Digits q z) (hw:w.entropy≤l*r):
   Nat.card w.Output∣q^(m*n):=by
  rw [(digits_iff ..).mp h]
  rw [h.entropy] at hw
  apply pow_dvd_pow
  exact_mod_cast le_of_mul_le_mul_right (hw.trans hm)
   (log_pos (by exact_mod_cast hq))
 have hlo:o.entropy≤r:=(p.le_joint o).trans ((joint_comm ..).le.trans hr)
 have hlp:p.entropy≤r:=(o.le_joint p).trans hr
 obtain ⟨U,V,hU,hV,eU,eV,fee⟩:=exists_refinements D q O P m n
  (dv _ _ u (by rw [eo]; gcongr))
  (dv _ _ v (by rw [ep]; gcongr)) B (l*r) t hm ht (by rw [e]; exact hs)
 have hl:0≤(l:ℝ):=by positivity
 apply le_trans _ (detour D O P U V hU hV ha hb hc hl eo ep (eU.le.trans hM) (eV.le.trans hM) fee)
 apply le_of_eq
 rw [cost_eq _ _ _ ha hb,cost_eq _ _ _ ha hb,eo,ep,f, ← sqrt_mul hl]
 congr 1; ring
private lemma rates {r R Q s:ℝ} (h:r<R) (hr:0≤r)
  (hq : 1 < Q) (hs : 0 ≤ s) (hs' : s < 1) :
  ∃ k m : ℕ, 0 < k ∧ k * r ≤ m * log Q ∧ m * log Q ≤ k * R ∧
   s^k*Q^2≤1:=by
 have a : ∀ᶠ k:ℕ in atTop,log Q≤k*(R-r):=
  (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h)).eventually (eventually_ge_atTop _)
 have b : ∀ᶠ k:ℕ in atTop,s^k*Q^2≤1:=by
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one hs hs').mul_const (Q^2)).eventually
   (ge_mem_nhds (by simp:0*Q^2<1))
 obtain ⟨k,ha,hb,hk⟩:=(a.and (b.and (eventually_gt_atTop 0))).exists
 have hQ:=log_pos hq
 let m := ⌈k*r/log Q⌉₊
 refine ⟨k,m,hk,(div_le_iff₀ hQ).mp (Nat.le_ceil _), ?_,hb⟩
 have:(m:ℝ)-1<k*r/log Q:=sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
 linarith [(lt_div_iff₀ hQ).mp this]
private lemma amplify {k:ℕ} (hk:0<k) (z:ℝ) {x y:ℝ}
  (h : ∀ n:ℕ, √(k*n:ℕ)*x ≤ √(k*n:ℕ)*y+z):
  x≤y:=by
 by_contra! hy
 have hh:Tendsto (fun n:ℕ => √(k*n:ℕ)*(x-y)) atTop atTop:=by
  push_cast
  exact (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
   (by exact_mod_cast hk))).atTop_mul_const (sub_pos.mpr hy)
 obtain ⟨n,hn⟩:=(hh.eventually (eventually_gt_atTop z)).exists
 linarith [h n]
private lemma estimate (hq:1<q)
  (o p:Obs α) (ho:o.Digits q i) (hp:p.Digits q j)
  {a b c:ℝ} (ha:0≤a) (hb:0≤b) (hc:0≤c)
  (L:ℝ) (hL:o.joint p≤L):
  D.cost o p a b≤leg a c o.entropy L+leg b c p.entropy L:=by
 let f R:=leg a c o.entropy R+leg b c p.entropy R
 have hf:Continuous f:=by unfold f leg; fun_prop
 apply ge_of_tendsto (show Tendsto f (𝓝[>] L) (𝓝 (f L)) from hf.continuousWithinAt)
 filter_upwards [self_mem_nhdsWithin] with R (hR:L<R)
 obtain ⟨r,hr,h⟩:=exists_between (hL.trans_lt hR)
 obtain ⟨t,ht,hs'⟩:=exists_chernoff o p hr
 have hs:=chernoff_nonneg o p r t
 obtain ⟨k,m,hk,hm,hM,hk'⟩:=rates h
  ((p.entropy_nonneg.trans (o.le_joint p)).trans hr.le)
  (show (1:ℝ)<q by exact_mod_cast hq) hs hs'
 apply amplify hk (c*(m*(8 * √(log q))))
 intro n
 refine finite_estimate D hq o p ho hp ha hb hc (k*n) m n r R t hr.le ?_ ?_ ht ?_
 · push_cast
   linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) n)]
 · push_cast
   linarith [mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α:=ℝ) n)]
 · rw [pow_mul, ← pow_mul (q:ℝ),mul_comm n,pow_mul, ← mul_pow]
   exact pow_le_one₀ (by positivity) hk'
variable {o p:Obs α}
lemma entropy_distance (hq:1<q) (ho:o.Digits q i) (hp:p.Digits q j):
  (D.read o).d₂ (D.read p) ≤
   √(o.joint p-o.entropy) + √(o.joint p-p.entropy):=by
 have simple (H L):leg 1 1 H L = √(L-H):=by unfold leg; congr 1; ring
 simpa [simple,cost] using estimate D hq o p ho hp
  zero_le_one zero_le_one zero_le_one _ le_rfl
private lemma invleg {H L:ℝ} (h:0<H) (hl:0<L):
  leg H⁻¹ L⁻¹ H L = √(H⁻¹-L⁻¹):=by
 unfold leg
 congr 1
 field_simp
 ring
lemma pairing_lower (hq:1<q) (ho:o.Digits q i) (hp:p.Digits q j)
  (h:0<o.entropy) (k:0<p.entropy) {L} (hl:o.joint p≤L):
  L⁻¹ - √(o.entropy⁻¹-L⁻¹)*√(p.entropy⁻¹-L⁻¹) ≤
   o.entropy⁻¹*p.entropy⁻¹*(D.read o).inner (D.read p):=by
 have ko:=(p.le_joint o).trans ((joint_comm ..).le.trans hl)
 have kp:=(o.le_joint p).trans hl
 have kl:=h.trans_le ko
 have w:=estimate D hq o p ho hp (inv_nonneg.mpr h.le)
  (inv_nonneg.mpr k.le) (inv_nonneg.mpr kl.le) L hl
 have sq {x:ℝ} (hx:0<x):x⁻¹^2*x=x⁻¹:=by rw [pow_two,inv_mul_cancel_right₀ hx.ne']
 rw [cost_eq _ _ _ (by positivity) (by positivity),invleg h kl,invleg k kl,sq h,sq k] at w
 have w:=(sqrt_le_iff.mp w).2
 rw [add_sq,sq_sqrt (sub_nonneg.mpr (inv_anti₀ h ko)),
  sq_sqrt (sub_nonneg.mpr (inv_anti₀ k kp))] at w
 linarith
private lemma independent_rate {H K:ℝ} (h:0<H) (k:0<K):
  √(H⁻¹-(H+K)⁻¹) * √(K⁻¹-(H+K)⁻¹)=(H+K)⁻¹:=by
 rw [← sqrt_mul (sub_nonneg.mpr (inv_anti₀ h (by linarith)))]
 conv_rhs => rw [← sqrt_sq (by positivity:0≤(H+K)⁻¹)]
 congr 1; field_simp; ring
omit [Fintype α] in
private lemma read_zero (h:0=o.entropy):D.read o=0:=
 eq_of_inner (D.read_l2 _) L2.zero (by simp [← h])
omit [Fintype α] in
lemma pairing_nonneg (hq:1<q) (ho:o.Digits q i) (hp:p.Digits q j):
  0≤(D.read o).inner (D.read p):=by
 rcases o.entropy_nonneg.eq_or_lt with h | h
 · simp [D.read_zero h]
 rcases p.entropy_nonneg.eq_or_lt with k | k
 · simp [D.read_zero k]
 have:Finite α:=FinAlphabet.finite
 let:=Fintype.ofFinite α
 have w:=D.pairing_lower hq ho hp h k (joint_le ..)
 rw [independent_rate h k,sub_self] at w
 exact nonneg_of_mul_nonneg_right w (by positivity)
omit [Fintype α]
variable {l:ℕ}
private lemma complement (hq:1<q) (ha:Nat.card α=q^l) (hp:p.Digits q j):
  ∃ w:Obs α,w.Digits q (l-j)∧D.read p+D.read w=D.read full:=by
 obtain ⟨U,V,_,_,e,rfl⟩:=p.exists_split
 have hu:=((digits_full (pow_one (Nat.card U)).symm).fst).comap e
 rw [digits_iff,pow_one] at hu
 rw [digits_iff,hu] at hp
 rw [Nat.card_congr e,Nat.card_prod,hp] at ha
 have hj:j≤l:=
  (Nat.pow_le_pow_iff_right hq).mp (by rw [← ha]; exact Nat.le_mul_of_pos_right _ (FinAlphabet.card_pos V))
 have hv:Nat.card V=q^(l-j):=by
  apply Nat.eq_of_mul_eq_mul_left (show 0<q^j from pow_pos (by omega) _)
  rw [ha, ← pow_add,Nat.add_sub_of_le hj]
 have d:=((digits_blank q).prod (digits_full hv)).comap e
 rw [zero_add] at d
 refine ⟨_,d, ?_⟩
 rw [read_comap,read_comap, ← slideIso_add, ← prod_blank,read_prod,read_prod,
  ← slideIso_add, ← boxtimes_add_add,read_blank,read_blank,add_zero,zero_add, ← read_full_prod,move_full]
lemma pairing_upper (hq:1<q) (ha:Nat.card α=q^l)
  (ho:o.Digits q i) (hp:p.Digits q j):
  (D.read o).inner (D.read p)≤o.entropy:=by
 obtain ⟨w,d,e⟩:=D.complement hq ha hp
 have h:=inner_add (D.read_l2 o) (D.read_l2 p) (D.read_l2 w)
 rw [e,inner_full] at h
 exact (le_add_of_nonneg_right (D.pairing_nonneg hq ho d)).trans h
end CurveBSD.BSD.P2.H.BitDeck
end
namespace CurveBSD
namespace BSD.Obs
def Radix (α:Type) := ∃ p l:ℕ,p.Prime∧Nat.card α=p^l
lemma Radix.of_prime_pow {α:Type} {q k:ℕ} (hq:IsPrimePow q)
  (h:Nat.card α=q^k):Radix α:=by
 obtain ⟨p,i,hp, -, rfl⟩:=(isPrimePow_nat_iff _).mp hq
 exact ⟨p,i*k,hp,by rw [h,pow_mul]⟩
lemma Radix.digits {α:Type} [FinAlphabet α] (h:Radix α) (o p:Obs α):
  ∃ q l i j:ℕ,1<q∧Nat.card α=q^l∧o.Digits q i∧p.Digits q j:=by
 obtain ⟨q,l,hq,e⟩:=h
 obtain ⟨x⟩:=FinAlphabet.nonempty α
 have u (w:Obs α) : ∃ i,w.Digits q i:=by
  have d:Nat.card w.Output∣q^l:=⟨_,e.symm.trans (w.card_output x)⟩
  obtain ⟨i, -, hi⟩:=(Nat.dvd_prime_pow hq).mp d
  exact ⟨_,(digits_iff ..).mpr hi⟩
 exact ⟨q,l,_,_,hq.one_lt,e,(u o).choose_spec,(u p).choose_spec⟩
end BSD.Obs
namespace BSD.P2.H.BitDeck
open Obs Real
noncomputable local instance projection2797L50p1:BsdAux.TypeOf (@FinAlphabet.finite) := @FinAlphabet.finite
variable {A:Arith} (D:BitDeck A)
variable {α β:Type}
section
variable [FinAlphabet α] [FinAlphabet β] (hα:Radix α)
include hα
private lemma entropy_dist [Fintype α] (o p:Obs α):
  (D.read o).d₂ (D.read p) ≤ √(o.joint p-o.entropy) + √(o.joint p-p.entropy):=by
 obtain ⟨q,l,i,j,hq,_,ho,hp⟩:=hα.digits o p
 exact D.entropy_distance hq ho hp
variable {o p:Obs α} {d:ℕ}
lemma mutual_list (h:o.ListBound p d) (k:p.ListBound o d):
  (D.read o).d₂ (D.read p)≤2 * √(log d):=by
 let:=Fintype.ofFinite α
 rw [two_mul]
 exact (D.entropy_dist hα o p).trans
  (add_le_add (sqrt_le_sqrt (by rw [joint_comm]; exact joint_list _ _ k))
   (sqrt_le_sqrt (joint_list _ _ h)))
lemma pairing_list (h:o.ListBound p d):
  |(D.read o).inner (D.read p)-o.entropy| ≤ log d + √(log d)*√p.entropy:=by
 obtain ⟨q,l,i,j,hq,e,ho,hp⟩:=hα.digits o p
 rw [abs_of_nonpos (sub_nonpos.mpr (D.pairing_upper hq e ho hp))]
 let:=Fintype.ofFinite α
 have ha:0≤o.joint p-o.entropy:=sub_nonneg.mpr
  ((p.le_joint o).trans (joint_comm ..).le)
 have hb:=sub_nonneg.mpr (o.le_joint p)
 have w:=pow_le_pow_left₀ (Score.d₂_nonneg ..) (D.entropy_dist hα o p) 2
 rw [Score.d₂_sq_inner (D.read_l2 _) (D.read_l2 _),inner_read_self,inner_read_self, add_sq,sq_sqrt ha,sq_sqrt hb] at w

 refine le_trans ?_ (add_le_add (joint_list _ _ h)
  (mul_le_mul (sqrt_le_sqrt (joint_list _ _ h))
   (sqrt_le_sqrt (show o.joint p-o.entropy≤p.entropy by linarith [joint_le o p]))
   (by positivity) (by positivity)))
 linarith
end
variable [BitSpace α] [BitSpace β]
end BSD.P2.H.BitDeck
end CurveBSD
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Adapt
open Matrix Real Filter CurveBSD.BSD.P2.Count Pencil Grid
open scoped Classical
variable {P:Pencil} {v:AbsPlace} {x y:P.Point} {d:ℕ} {J K:Square P d}
lemma compare (h:P.Sound v)
  (hx:Flag x J) (hy:Flag y K)
  (wx:Whole v J) (wy:Whole v K) (hd:v.abs K.det=1)
  (i j:P.HMon d) (hi:rung x i+P.interpCost≤d*P.deg):
  v.abs ((J*K⁻¹) i j)≤exp (-P.contact v x y*((rung y j:ℝ)-rung x i)):=by
 let c:Row P d:=K⁻¹ᵀ j
 have wi:=wy.inv h.metric.nonarch hd
 have hv:van y (rung y j) c:=(hy.ker _ _).mpr (fun z hz ↦ by
  change (K*K⁻¹) z j=0
  rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy.ne),Matrix.one_apply,
   ite_eq_right (ne_of_apply_ne _ hz.ne)])
 have hw:P.WholeAt v (assemble P d c):=by
  intro m
  rw [uni_assemble]
  by_cases hm:P.weight m=d
  · rw [P.inflate_hMon d c ⟨m,hm⟩]
    exact wi _ _
  · rw [P.inflate_of_ne d c hm,map_zero]; norm_num
 let f:P.USec →ₗ[Qbar] Qbar:=LinearMap.proj i ∘ₗ J.mulVecLin ∘ₗ row P d
 rw [show (J*K⁻¹) i j=f (assemble P d c) by
  change _=(J *ᵥ Grid.row _ _ (assemble P d c)) i
  rw [row_assemble]; rfl]
 refine h.comparison x y _ _ (pure_assemble _) hw hv hi f ?_ ?_
 · intro m
   change v.abs (J i ⬝ᵥ Grid.row _ _ (P.uMon m.1))≤_
   convert wx i m using 2
   simp [dotProduct,Grid.row,Finsupp.single_apply]
   rw [Finset.sum_eq_single m]
   · exact ite_eq_left rfl
   · exact fun j _ ne ↦ ite_eq_right (fun he ↦ ne (Subtype.ext he.symm))
   · simp
 · intro t ht hvan
   exact (hx.ker _ (Grid.row P d t)).mp (by rwa [van,assemble_row ht]) i (Nat.lt_succ_self _)
lemma compare_gap (full:P.IsFull) (h:P.Sound v)
  (hx:Flag x J) (hy:Flag y K)
  (wx:Whole v J) (wy:Whole v K) (hd:v.abs K.det=1)
  (i j : P.HMon d) (gap : index i + (P.jetCost + P.interpCost) < index j) :
  v.abs ((J*K⁻¹) i j)≤exp (-P.contact v x y*((index j:ℝ)-index i)):=by
 have b:=(index_le_rung y j).trans (hit_rung y j).le
 have e:=rung_eq full x i (by unfold throughRows; omega)
 refine (compare h hx hy wx wy hd i j (by omega)).trans ?_
 rw [exp_le_exp,e]
 exact mul_le_mul_of_nonpos_left
  (sub_le_sub (Nat.cast_le.mpr (index_le_rung ..)) le_rfl)
  (neg_nonpos.mpr (P.contact_nonneg ..))
namespace Drum
variable {a:ℚ} {σ:Scale} {C:ℝ} {F:Level} {S:Finset Nat.Primes}
  (d:Drum P a C F σ S)
lemma contact {E:Level} (v:FPlace E) (hp:v.p∈S) (j:ℕ) (x y:Label P F)
  (h : ∀ w:AbsPlace,w.res E = .finite v →
   P.Sound w∧P.contact w x.val y.val=j*logPeriod v.p):
  d.reel.Contact σ v j x y:=by
 intro ε hε
 filter_upwards [σ.le_rad hε (exp ((j:ℝ)*logPeriod v.p*(P.jetCost+P.interpCost)))]
  with n rad w hw i l
 obtain ⟨hs,eq⟩:=h w hw
 have unit:=d.unit y n hp w (by rw [← w.below E,hw,Place.below_finite,v.below_rat])
 have wx:=(d.data x n).whole w hs.metric.nonarch
 have wy:=(d.data y n).whole w hs.metric.nonarch
 change w.abs ((d.J x n*(d.J y n)⁻¹) i l) ≤
  σ.rad n ε*exp (-(j:ℝ)*logPeriod v.p*((index l:ℝ)-index i))
 rw [neg_mul,← eq]
 rw [← eq] at rad
 rcases lt_or_ge (index i+(P.jetCost+P.interpCost)) (index l) with gap | le
 · exact (compare_gap d.full hs (d.data x n).toFlag (d.data y n).toFlag wx wy unit i l gap).trans
    (le_mul_of_one_le_left (exp_nonneg _) (by simpa using σ.rad_mono n hε.le))
 refine (wx.mul (wy.inv hs.metric.nonarch unit) hs.metric.nonarch i l).trans ?_
 refine le_trans ?_ (mul_le_mul_of_nonneg_right rad (exp_nonneg _))
 rw [← exp_add,one_le_exp_iff,neg_mul, ← sub_eq_add_neg,sub_nonneg]
 refine mul_le_mul_of_nonneg_left ?_ (P.contact_nonneg ..)
 rw [sub_le_iff_le_add']
 exact_mod_cast le
end CurveBSD.BSD.P2.Primary.Adapt.Drum
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device
open Filter Filter Topology CAT
variable {G:Rig} {X:Raw G} {S:Allows G}
variable {A B C Z W T Z' W':G}
namespace Bud
section Geo
variable [X.Geo]
instance:CAT0 (Bud S X A) where
 exists_strong {t} ht u v:=by
  let r:=binary (fun _ => mix t) (by
   intro _ _ _ _ _ _ h k
   unfold Agree at *
   rw [Raw.ten_mix_right,Raw.ten_mix_right,Raw.act_mix,h,k]) u v
  refine ⟨r.val,fun w => ?_⟩
  obtain ⟨_,_,_,_,a,b,c⟩:=u.three v w
  rw [c.dist (r.property a b),c.dist a,c.dist b,a.dist b]
  exact dist_mix_sq_le ht ..
instance [X.Conical]:IsCone (Bud S X A) where
 exists_dilations:=by
  let f (t:ℝ) (u:Bud S X A):=unary (fun _ => scale t) (by
   intro Z W x y h
   unfold Agree at *
   have:=congrArg (scale t) h
   simpa [← Raw.act_scale, ← Raw.ten_scale] using this) u
  exact ⟨fun t u => (f t u).val,{
   zero u:=by
    obtain ⟨_,_,a⟩:=u.one
    exact ((f ..).property a).eq (zero_rep _) (scale_zero _)
   one u:=by
    obtain ⟨_,_,a⟩:=u.one
    exact ((f ..).property a).eq a (scale_one _)
   ray u:=by
    obtain ⟨_,_,a⟩:=u.one
    intro s t hs ht
    rw [((f s u).property a).dist ((f t u).property a),(zero_rep _).dist a]
    exact ray_scale _ hs ht
   dist_eq {t} ht u v:=by
    obtain ⟨_,_,_,a,b⟩:=u.two v
    rw [((f t u).property a).dist ((f t v).property b),a.dist b]
    exact dist_scale_scale ht ..
  }⟩
lemma complete (h:Ample S X):CompleteSpace (Bud S X A):=by
 apply Metric.complete_of_cauchySeq_tendsto
 intro u hu
 obtain ⟨Z,x,ok,r⟩:=h.joint u
 have:CauchySeq x:=by
  rw [Metric.cauchySeq_iff] at *
  simp_rw [← fun m n => (r m).dist (r n)]
  exact hu
 obtain ⟨y,hy⟩:=cauchySeq_tendsto_of_complete this
 have c:IsClosed {y:X.pt (A ⊗ Z) | Agree y y}:=by
  unfold Agree
  have h:Continuous (fun y:X.pt (A ⊗ Z) => X.ten y (0:X.pt Z)):=
   (X.continuous_ten (A ⊗ Z) Z).comp (continuous_id'.prodMk continuous_const)
  exact isClosed_eq ((X.continuous_act (slots A (β_ Z Z))).comp h) h
 have a:Agree y y:=c.mem_of_tendsto hy (Eventually.of_forall fun n => (r n).self)
 refine ⟨of ok y a, ?_⟩
 rw [tendsto_iff_dist_tendsto_zero] at hy ⊢
 simpa only [fun n => (r n).dist (of_rep ok y a)] using hy
end Geo
instance [X.AllTight]:Tight (Bud S X A) where
 near u v:=by
  obtain ⟨_,x,y,a,b⟩:=u.two v
  have:=near x y
  rw [near_iff_tendsto_crop,tendsto_iff_dist_tendsto_zero] at this ⊢
  have e (t:ℝ):dist (crop u t v) v=dist (crop x t y) y:=
   ((b.sup (a.shift _)).inf (a.shift _)).dist b
  simpa only [e] using this
lemma geo [X.Geo] (h:Ample S X):(raw S X).Geo where
 complete _:=complete h
 cat A:=(inferInstance:CAT0 (Bud S X A))
lemma conical [X.Geo] [X.Conical] [(raw S X).Geo]:(raw S X).Conical where
 cone A:=(inferInstance:IsCone (Bud S X A))
lemma tight [X.AllTight]:(raw S X).AllTight where
 tight A:=(inferInstance:Tight (Bud S X A))
lemma factor [X.Factor]:(raw S X).Factor where
 eq {A B} u u' v v':=by
  change Bud S X A at u u'
  change Bud S X B at v v'
  change (dist (u.join v) (u'.join v')^2-dist u u'^2-dist v v'^2)/2 =
   (vol u'-vol u)*(vol v'-vol v)
  obtain ⟨_,_,_,_,_,a,b,c,d⟩:=four u u' v v'
  rw [(a.join c).dist (b.join d),a.dist b,c.dist d,a.vol,b.vol,c.vol,d.vol,
   shard,shard,dist_act]
  exact Raw.Factor.eq ..
def span (S:Allows G) (X:Raw G) (Z:G):
  SpanLaws (raw S X) (fun _:Unit => X) where
 F _:=tensorRight Z
 r _:=1
 pos _:=zero_lt_one
 good _:=True
 rel u a:=Rep u (a ())
 sup h k:=Rep.sup h k
 inf h k:=Rep.inf h k
 move t:=by
  intro _ _ a
  simp only [one_mul]
  exact Rep.shift a _
 act e:=fun a => Rep.act a e
 blk s:=fun a b => Rep.block s a b
 proj s:=fun a => Rep.proj s a
 gap:=by
  intro _ _ _ _ _ _ a b h
  specialize h () trivial
  rw [one_mul] at h
  exact (sub_le_sub (Rep.vol a).le (Rep.vol b).ge).trans h
lemma obeys (S:Allows G) {L:Law} (h:X.Obeys L):(raw S X).Obeys L:=by
 intro _ _ _ _ p q s u v
 obtain ⟨Z,x,y,a,b⟩:=two u v
 exact (span S X Z).holds L (fun _ _ => h) p q s ⟨fun _ => x,a⟩ ⟨fun _ => y,b⟩
end Bud
variable {P:Places}
structure Room (S:Allows G) (U:HeightSystem P G):Prop where
 gen:Ample S U.gen
 loc : ∀ v,Ample S (U.loc v)
structure Mantle (S:Allows G) (U V:HeightSystem P G) where
 gen:Growth S U.gen V.gen
 loc : ∀ v,Growth S (U.loc v) (V.loc v)
 map_R (v) {A:G} (x:U.gen.pt A):(loc v).map (U.R v x)=V.R v (gen.map x)
 law (L):U.gen.Obeys L → V.gen.Obeys L
def Mantle.embedding {U V:HeightSystem P G} (g:Mantle S U V):U.Embedding V 1 where
 F:=𝟭 _
 cnt_obj _:=rfl
 gen:=g.gen.base
 loc v:=(g.loc v).base
 map_R:=g.map_R
namespace Bud
def rKit (U:HeightSystem P G) (v:P) (u:Bud S U.gen A):=
 unary (fun _ => U.R v) (by
  intro _ _ _ _ h
  unfold Agree at *
  simpa only [U.R_act,U.R_ten,U.R_zero] using congrArg (U.R v) h) u
def lower (U:HeightSystem P G) (v:P) (u:Bud S U.gen A):=(rKit U v u).val
lemma Rep.lower {U:HeightSystem P G} {u:Bud S U.gen A} {x:U.gen.pt (A ⊗ Z)}
  (h:u.Rep x) (v:P):(u.lower U v).Rep (U.R v x):=
 (rKit U v u).property h
def world (S:Allows G) (U:HeightSystem P G) (h:Room S U):HeightSystem P G where
 gen:=raw S U.gen
 loc v:=raw S (U.loc v)
 gen_geo:=geo h.gen
 gen_tight:=tight
 gen_cone:=by
  let:=geo h.gen
  exact conical
 gen_factor:=factor
 loc_geo v:=geo (h.loc v)
 R v:=lower U v
 dist_R v {_} u w:=by
  obtain ⟨_,_,_,a,b⟩:=two u w
  exact le_trans ((a.lower v).dist (b.lower v)).le ((U.dist_R ..).trans (a.dist b).ge)
 norm_R v {_} u:=by
  obtain ⟨_,_,a⟩:=one u
  exact ((zero_rep _).dist (a.lower v)).trans
   ((U.norm_R ..).trans ((zero_rep _).dist a).symm)
 R_shift v {_} t u:=by
  obtain ⟨_,_,a⟩:=one u
  exact ((a.shift t).lower v).eq ((a.lower v).shift t) (U.R_shift ..)
 R_act v {_ _} e u:=by
  obtain ⟨_,_,a⟩:=one u
  exact ((a.act e).lower v).eq ((a.lower v).act e) (U.R_act ..)
 R_ten v {_ _} u w:=by
  obtain ⟨_,_,_,a,b⟩:=two u w
  exact ((a.join b).lower v).eq ((a.lower v).join (b.lower v)) (by
   rw [shard,shard,U.R_act,U.R_ten])
 R_blk v {_ _ _} s u w:=by
  obtain ⟨_,_,_,a,b⟩:=two u w
  exact ((a.block s b).lower v).eq ((a.lower v).block s (b.lower v)) (U.R_blk ..)
def mantle (S:Allows G) (U:HeightSystem P G) (h:Room S U):
  Mantle S U (world S U h) where
 gen:=growth S U.gen
 loc v:=growth S (U.loc v)
 map_R v {A} x:=(plant_rep S _ A).eq ((plant_rep S x A).lower v) (by
  rw [U.R_ten,U.R_zero])
 law _:=obeys S
end Bud
lemma grow {U:HeightSystem P G} (h:Room S U):
  ∃ V,Nonempty (Mantle S U V):=
 ⟨_,⟨Bud.mantle S U h⟩⟩
lemma Growth.map_test {Y:Raw G} (g:Growth S X Y) (m:Test A):
  g.map (m.eval X)=m.eval Y:=by
 induction m <;> simp_all [Test.eval]
structure Crown (S:Allows G) (U V:HSystem P G)
  extends Mantle S U.toSystem V.toSystem where
 h_le {A:G} (x:U.gen.pt A):V.h (gen.map x)≤U.h x
def Crown.embed {U V:HSystem P G} (c:Crown S U V):U.Embedding V 1 where
 toEmbedding:=c.embedding
 h_le x:=by
  rw [one_pow,Real.toNNReal_one,one_smul]
  exact c.h_le x
lemma Crown.h_map {U V:HSystem P G} (c:Crown S U V) (x:U.gen.pt A):
  V.h (c.gen.map x)=U.h x:=
 (c.embed.h_map x).trans (by rw [one_pow,Real.toNNReal_one,one_smul])
lemma crown {U:HSystem P G} (h:Room S U.toSystem):
  ∃ V,Nonempty (Crown S U V):=by
 obtain ⟨B,⟨g⟩⟩:=grow h
 have had:B.Admissible (fun y a => ∃ x,g.gen.map x=y∧U.h x ≤ ↑a):=
  { test m:=⟨_,g.gen.map_test m,U.admissible.test m⟩
    ten:=by
     rintro A C x y a b ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
     exact ⟨_,g.gen.map_ten x y,U.admissible.ten hx hy⟩
    bound:=by
     rintro A x a ⟨x,rfl,hx⟩ T m
     rw [← g.gen.map_test m]
     exact (g.embedding.Q_map ..).trans_le (by
      rw [one_pow,one_mul]
      exact U.admissible.bound hx T m) }
 obtain ⟨f,max,k⟩:=had.exists_maximal
 refine ⟨⟨B,f,max⟩,⟨⟨g,fun x => ?_⟩⟩⟩
 cases e:U.h x with
 | top => exact le_top
 | coe => exact k ⟨x,rfl,e.le⟩
end Stab
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open Filter Filter Topology Set CategoryTheory MonoidalCategory CAT
namespace Raw
variable {G:Rig} {A B C:G}
def perfectView (X:Raw G) [X.Geo]:=(Horizon.exists_perfect X).choose
def infinity (X:Raw G) [X.Geo]:Raw G:=X.perfectView.sky
variable {X:Raw G} [X.Geo] {t:ℝ}
lemma perfectView_perfect:X.perfectView.Perfect:=
 (Horizon.exists_perfect X).choose_spec
instance:X.infinity.Geo:=X.perfectView.geo
instance:X.infinity.Conical:=X.perfectView.cone
instance:X.infinity.AllTight:=perfectView_perfect.tight
lemma obeys_infinity {L:Law}:X.Obeys L → X.infinity.Obeys L:=
 X.perfectView.obeys
def skyRay:X.infinity.pt A → Direction (X.pt A):=X.perfectView.look
def ev (t:ℝ) (x:X.infinity.pt A):X.pt A:=(skyRay x).flow 0 t
variable (x y:X.infinity.pt A)
@[simp] theorem dist_skyRay:dist (skyRay x) (skyRay y)=dist x y:=X.perfectView.dist_look ..
@[simp] theorem skyRay_zero (X:Raw G) [X.Geo] (A:G):
  skyRay (0:X.infinity.pt A)=0:=X.perfectView.look_zero A
@[simp] theorem skyRay_speed:(skyRay x).speed=dist 0 x:=X.perfectView.speed x
lemma isometry_skyRay (X:Raw G) [X.Geo] (A:G):
  Isometry (skyRay (X:=X) (A:=A)):=
 isometry_iff_dist_eq.mpr dist_skyRay
lemma continuous_skyRay (X:Raw G) [X.Geo] (A:G):
  Continuous (skyRay (X:=X) (A:=A)):=
 (isometry_skyRay X A).continuous
@[simp] theorem skyRay_mix (s:ℝ):skyRay (mix s x y)=mix s (skyRay x) (skyRay y):=
 X.perfectView.mix_look ..
@[simp] theorem skyRay_scale (s:ℝ):skyRay (scale s x)=scale s (skyRay x):=
 X.perfectView.scale_look ..
@[simp] theorem skyRay_plus:skyRay (plus x y)=plus (skyRay x) (skyRay y):=by
 simp [plus,mid]
@[simp] theorem pair_skyRay:pair (skyRay x) (skyRay y)=pair x y:=by simp [pair]
lemma ray_ev:Ray (fun t => ev t x) (dist 0 x):=by
 rw [← skyRay_speed]
 exact (skyRay x).ray _
@[simp] theorem ev_time_zero:ev 0 x=0:=(skyRay x).flow_zero 0
lemma ev_nonpos (ht:t≤0):ev t x=0:=(skyRay x).start 0 ht
@[simp] theorem ev_max (t:ℝ):ev (max t 0) x=ev t x:=(skyRay x).flow_max ..
lemma ev_ext {x y:X.infinity.pt A} (h : ∀ t≥0,ev t x=ev t y):x=y:=
 (isometry_skyRay X A).injective (Direction.ext _ _ 0 h)
lemma limit_dist_ev:
  Tendsto (fun t => dist (ev t x) (ev t y)/t) atTop (𝓝 (dist x y)):=by
 rw [← dist_skyRay]
 exact Direction.dist_lim ..
@[simp] theorem norm_ev (ht:0≤t) (x:X.infinity.pt A):
  dist 0 (ev t x)=t*dist 0 x:=by
 rw [ev,Direction.dist_flow _ _ ht,skyRay_speed]
@[simp] theorem vol_ev (ht:0≤t) (x:X.infinity.pt A):
  vol (ev t x)=t*vol x:=
 X.perfectView.vol_look ht x
lemma dist_ev (ht:0≤t) (x y:X.infinity.pt A):
  dist (ev t x) (ev t y)≤t*dist x y:=by
 rw [← dist_skyRay]
 exact Direction.dist_flow_le _ _ _ ht
end Raw
end H2
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.H2
open Filter Filter Topology Set CategoryTheory MonoidalCategory CAT
open CurveBSD.BSD.H2.Raw
variable {G:Rig} {A B C:G}
variable {X:Raw G} [X.Geo] {t:ℝ}
variable (x y:X.infinity.pt A)
lemma Continuous.rayEv {I:Type*} [TopologicalSpace I] {t:I → ℝ}
  {x:I → X.infinity.pt A} (ht:Continuous t) (hx:Continuous x):
  Continuous (fun i => ev (t i) (x i)):=by
 exact CurveBSD.Continuous.directionFlow ((continuous_skyRay X A).comp hx) continuous_const ht
end
namespace BSD
namespace H2
open Filter Filter Topology Set CategoryTheory MonoidalCategory CAT
namespace Raw
variable {G:Rig} {A B C:G}
variable {X:Raw G} [X.Geo] {t:ℝ}
variable (x y:X.infinity.pt A)
@[simp] theorem ev_zero (X:Raw G) [X.Geo] (A:G) (t:ℝ):
  ev t (0:X.infinity.pt A)=0:=by simp [ev]
@[simp] theorem ev_shift (ht:0≤t) (s:ℝ) (x:X.infinity.pt A):
  ev t (shift s x)=shift (t*s) (ev t x):=by
 have h:=X.perfectView.look_shift t s x
 rw [max_eq_left ht] at h
 exact h
@[simp] theorem ev_act (t:ℝ) (e:A ≅ B) (x:X.infinity.pt A):
  ev t ((BSD.H2.Device.act _ e x))=(BSD.H2.Device.act _ e (ev t x)):=
 X.perfectView.look_act ..
@[simp] theorem ev_ten (t:ℝ) (x:X.infinity.pt A) (y:X.infinity.pt B):
  ev t ((BSD.H2.Device.ten _ x y))=(BSD.H2.Device.ten _ (ev t x) (ev t y)):=
 X.perfectView.look_ten ..
@[simp] theorem ev_blk (t:ℝ) (s:SumFrame A B C) (x:X.infinity.pt A) (y:X.infinity.pt B):
  ev t (BSD.H2.Raw.blk _ s x y)=(BSD.H2.Raw.blk _ s (ev t x) (ev t y)):=
 X.perfectView.look_blk ..
@[simp] theorem ev_scale (ht:0≤t) (s:ℝ) (x:X.infinity.pt A):
  ev t (scale s x)=ev (s*t) x:=by
 rcases le_total s 0 with hs|hs
 · rw [scale_nonpos hs,ev_zero,ev_nonpos x (mul_nonpos_of_nonpos_of_nonneg hs ht)]
 rw [ev,skyRay_scale,Direction.scale_flow _ hs,ev]
lemma near_ev (t:ℝ) (x:X.infinity.pt A):Near 0 (ev t x):=by
 have h:Near 0 (ev 1 (scale t x)):=(X.perfectView.near_iff _).mpr (near (0:X.infinity.pt A) _)
 simpa using h
lemma tracks_ev:Tracks (skyRay x) (fun t => ev t x):=Direction.tracks _ _
lemma tracks_mix (s:ℝ) (x y:X.infinity.pt A):
  Tracks (skyRay (mix s x y)) (fun t => mix s (ev t x) (ev t y)):=by
 rw [skyRay_mix]
 exact (tracks_ev x).mix (tracks_ev y) s
lemma tracks_sup:Tracks (skyRay (x⊔y)) (fun t => ev t x⊔ev t y):=
 X.perfectView.tracks_sup _ _
lemma tracks_inf:Tracks (skyRay (x⊓y)) (fun t => ev t x⊓ev t y):=
 X.perfectView.tracks_inf _ _
def ofDirection (D:Direction (X.pt A)) (h:Near 0 (D.flow 0 1)):X.infinity.pt A:=
 (perfectView_perfect.surj D h).choose
@[simp] theorem skyRay_ofDirection (D:Direction (X.pt A)) (h):
  skyRay (ofDirection D h)=D:=
 (perfectView_perfect.surj D h).choose_spec
@[simp] theorem ev_ofDirection (t:ℝ) (D:Direction (X.pt A)) (h):
  ev t (ofDirection D h)=D.flow 0 t:=by simp [ev]
@[simp] theorem ofDirection_skyRay (h):ofDirection (skyRay x) h=x:=
 (isometry_skyRay X A).injective (skyRay_ofDirection ..)
lemma realizes {p:ℝ → X.pt A} {c:ℝ} (hr:Ray p c) (hz:p 0=0)
  (hn:Near 0 (p 1)):
  ∃ x:X.infinity.pt A, ∀ t≥0,ev t x=p t:=by
 have h (t:ℝ) (ht:0≤t):hr.dir.flow 0 t=p t:=by
  simpa [hz] using hr.dir_flow ht
 refine ⟨ofDirection hr.dir (by rwa [h 1 zero_le_one]), ?_⟩
 intro t ht
 rw [ev_ofDirection,h _ ht]
namespace FilterMap
variable {Y:Raw G} [Y.Geo] (f:FilterMap X Y)
private lemma exists_map (x:X.infinity.pt A):
  ∃ y:Y.infinity.pt A, ∀ t,ev t y=f.map (ev t x):=by
 obtain ⟨D,hD⟩:=exists_direction_of_radial (0:Y.pt A) (fun t => f.map (ev t x)) (by
  intro s t _ h
  unfold ev
  rw [flow_max_mix (skyRay x) 0 h,f.map_mix,f.map_zero])
 have hn:Near 0 (D.flow 0 1):=by
  rw [hD]
  simpa using (near_ev 1 x).map _ (f.continuous A) (f.monotone A) f.map_shift
 exact ⟨ofDirection D hn,fun t => by rw [ev_ofDirection,hD]⟩
private lemma tracks_map {x:X.infinity.pt A} {y:Y.infinity.pt A}
  (he : ∀ t,ev t y=f.map (ev t x)) {p}
  (h:Tracks (skyRay x) p):
  Tracks (skyRay y) (fun t => f.map (p t)):=by
 obtain ⟨c,b⟩:=f.bound
 have t:=(h 0).const_mul c
 rw [mul_zero] at t
 apply Tracks.of 0 (squeeze_slope t ?_)
 filter_upwards [eventually_ge_atTop 0] with s hs
 rw [← ev,he, ← mul_div_assoc]
 exact div_le_div_of_nonneg_right (b ..) hs
private lemma dist_map_limit {c:ℝ}
  (hc : ∀ x y:X.pt A,dist (f.map x) (f.map y)≤c*dist x y)
  {x x':X.infinity.pt A} {y y':Y.infinity.pt A}
  (he : ∀ t,ev t y=f.map (ev t x)) (he' : ∀ t,ev t y'=f.map (ev t x')):
  dist y y'≤c*dist x x':=by
 apply le_of_tendsto_of_tendsto (limit_dist_ev ..) ((limit_dist_ev ..).const_mul c)
 filter_upwards [eventually_ge_atTop 0] with t ht
 rw [he,he', ← mul_div_assoc]
 exact div_le_div_of_nonneg_right (hc ..) ht
lemma exists_infinity:
  ∃ g:FilterMap X.infinity Y.infinity,
   ∀ {A:G} (t:ℝ) (x:X.infinity.pt A),ev t (g.map x)=f.map (ev t x):=by
 choose g he using fun (A:G) (x:X.infinity.pt A) => exists_map f x
 refine ⟨⟨g _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,fun t x => he _ x t⟩
 · obtain ⟨c,h⟩:=f.bound
   exact ⟨c,fun x y => dist_map_limit f h (he _ x) (he _ y)⟩
 · intro A; exact ev_ext fun t _ => by simp [he]
 · intro A s x; exact ev_ext fun t ht => by simp [he,ht]
 · intro A B e x; exact ev_ext fun t _ => by simp [he]
 · intro A B C s x y; exact ev_ext fun t _ => by simp [he]
 · intro A B x y; exact ev_ext fun t _ => by simp [he]
 · intro A t x y
   apply (isometry_skyRay Y A).injective
   apply (tracks_map f (he _ _) (tracks_mix t x y)).unique
   simpa only [he,f.map_mix] using tracks_mix t (g _ x) (g _ y)
 · intro A x y
   apply (isometry_skyRay Y A).injective
   apply (tracks_map f (he _ _) (tracks_sup x y)).unique
   simpa only [he,f.map_sup] using tracks_sup (g _ x) (g _ y)
 · intro A x y
   apply (isometry_skyRay Y A).injective
   apply (tracks_map f (he _ _) (tracks_inf x y)).unique
   simpa only [he,f.map_inf] using tracks_inf (g _ x) (g _ y)
def infinity:FilterMap X.infinity Y.infinity:=f.exists_infinity.choose
@[simp] theorem ev_infinity (t:ℝ) (x:X.infinity.pt A):
  ev t (f.infinity.map x)=f.map (ev t x):=
 f.exists_infinity.choose_spec t x
end CurveBSD.BSD.H2.Raw.FilterMap
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Subobject
namespace BSD.P2.Clone
open SharedCat Gauss
universe u
variable {C D:TensorCat.{u}} {a b c:Card C D}
namespace Card
def Fits (a b:Card C D):Prop:=
 ∃ (f:a.x ≅ b.x) (g:a.y ≅ b.y),
  ∀ ⦃U V⦄,a.tag U V → b.tag (U.push f.hom) (V.push g.hom)
lemma Fits.tensor_right (h:a.Fits b) (z:Card C D):
  (a.tensor z).Fits (b.tensor z):=by
 obtain ⟨f,g,h⟩:=h
 refine ⟨whiskerRightIso f _,whiskerRightIso g _, ?_⟩
 rintro _ _ (⟨U,V,t,rfl,rfl⟩|⟨U,V,t,rfl,rfl⟩) <;>
  simp only [whiskerRightIso_hom,push_tensor_whiskerRight]
 · exact tag_left z (h t)
 · rw [push_top,image_eq_top_iff.mpr inferInstance,push_top,image_eq_top_iff.mpr inferInstance]
   exact tag_right b t
lemma Reads.fits (r:b.Reads) (h:a.Fits b):a.Reads:=by
 obtain ⟨R,r,top,t⟩:=r
 obtain ⟨f,g,h⟩:=h
 refine ⟨fun U V => R (U.push f.hom) (V.push g.hom), ?_, ?_,fun _ _ uv => t (h uv)⟩
 · constructor
   · rw [push_bot,push_bot]; exact r.bot
   · intros; rw [push_inf,push_inf]; apply r.inf <;> assumption
   · intros; rw [push_sup,push_sup]; apply r.sup <;> assumption
   · intro U V h
     simpa only [size_push_of_mono] using r.size_eq h
 · beta_reduce
   rw [push_top,image_eq_top_iff.mpr inferInstance,push_top,image_eq_top_iff.mpr inferInstance]
   exact top
lemma Reads.swap (r:(a.tensor b).Reads):(b.tensor a).Reads:=by
 refine r.fits ⟨β_ _ _,β_ _ _, ?_⟩
 rintro _ _ (⟨U,V,t,rfl,rfl⟩|⟨U,V,t,rfl,rfl⟩) <;> rw [push_tensor_braiding,push_tensor_braiding]
 · exact tag_right a t
 · exact tag_left b t
lemma Reads.rotate (r:(a.tensor (b.tensor c)).Reads):((a.tensor b).tensor c).Reads:=by
 refine r.fits ⟨α_ _ _ _,α_ _ _ _, ?_⟩
 rintro _ _ (⟨_,_,(⟨U,V,t,rfl,rfl⟩|⟨U,V,t,rfl,rfl⟩),rfl,rfl⟩|⟨U,V,t,rfl,rfl⟩)
 · rw [push_tensor_associator,push_tensor_associator,tensor_top_top,tensor_top_top]
   exact tag_left _ t
 · rw [push_tensor_associator,push_tensor_associator]
   exact tag_right _ (tag_left _ t)
 · rw [← tensor_top_top a.x b.x, ← tensor_top_top a.y b.y,push_tensor_associator,
    push_tensor_associator]
   exact tag_right _ (tag_right _ t)
private abbrev unitCard (C D:TensorCat.{u}):Card C D:=
 ⟨𝟙_ C,𝟙_ D,fun _ _ => False⟩
private lemma unit_reads:(unitCard C D).Reads:=by
 refine ⟨fun U V => (U=⊥∧V=⊥)∨(U=⊤∧V=⊤), ?_, .inr ⟨rfl,rfl⟩,fun _ _ => False.elim⟩
 constructor
 · exact .inl ⟨rfl,rfl⟩
 · rintro _ _ _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
 · rintro _ _ _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
 · rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [unitCard,len_unit]
private lemma drop_unit (a:Card C D):(a.tensor (unitCard C D)).Fits a:=by
 refine ⟨ρ_ _,ρ_ _, ?_⟩
 rintro _ _ (⟨U,V,t,rfl,rfl⟩|⟨U,V,t,_⟩)
 · rwa [push_tensor_top_rightUnitor,push_tensor_top_rightUnitor]
 · exact False.elim t
private lemma add_unit (a:Card C D):a.Fits (a.tensor (unitCard C D)):=by
 refine ⟨(ρ_ _).symm,(ρ_ _).symm,fun U V t => ?_⟩
 rw [← push_tensor_top_rightUnitor U, ← push_tensor_top_rightUnitor V,
  Iso.symm_hom, ← push_comp,Iso.hom_inv_id,push_id,
  Iso.symm_hom, ← push_comp,Iso.hom_inv_id,push_id]
 exact tag_left _ t
end Card
open Card
structure Valid (P:Card C D → Prop):Prop where
 reads : ∀ a,P a → a.Reads
 tensor : ∀ a b,P a → P b → ∃ c,P c∧(a.tensor b).Fits c
variable {P:Card C D → Prop}
def Valid.world (h:Valid P):World C D where
 keeps a := ∀ z,polar P z → (a.tensor z).Reads
 reads ha:=by
  have hu:polar P (unitCard C D):=⟨unit_reads,
   fun _ h' => (h.reads _ h').fits (drop_unit _)⟩
  exact (ha _ hu).fits (add_unit _)
 tensor {a b} ha hb z hz:=by
  apply Reads.rotate
  apply ha
  refine ⟨hb z hz,fun p hp => ?_⟩
  suffices r:(b.tensor (z.tensor p)).Reads from r.rotate.swap
  apply hb
  refine ⟨(hz.2 _ hp).swap,fun q hq => ?_⟩
  obtain ⟨c,hc,t⟩:=h.tensor p q hp hq
  exact ((hz.2 _ hc).fits (t.tensor_right z)).swap.rotate.swap
 saturate k z hz:=k z ⟨hz.1,fun _ hb => hb z hz⟩
lemma Valid.keeps (h:Valid P) (ha:P a):h.world.keeps a:=
 fun _ hz => hz.2 _ ha
end BSD.P2.Clone
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Subobject
namespace BSD.P2.Clone
open SharedCat Gauss
universe u
variable {C D:TensorCat.{u}}
namespace World
lemma fits (W:World C D) {a b:Card C D} (g:W.keeps b) (h:a.Fits b):W.keeps a:=
 W.saturate fun z hz => (hz.2 _ g).fits (h.tensor_right z)
end World
namespace Desk.Covers
variable {d:Desk C} {x:C} {L:Subobject x → Prop}
lemma transport (h:d.Covers x L) {x':C} (e:x' ≅ x):
  d.Covers x' (fun U => L (U.push e.hom)):=by
 obtain ⟨y,T,k,t⟩:=h
 refine ⟨y,(fun U => T (U.push e.hom)),d.world.fits k ⟨e,Iso.refl y,?_⟩,fun U u => t _ u⟩
 intro U V tag
 simpa using tag
end Desk.Covers
end BSD.P2.Clone
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Subobject
namespace BSD.P2.Clone
open SharedCat Gauss
universe u
variable {C D:TensorCat.{u}} {ι:Type} [Fintype ι] {x:ι → C} {y:ι → D} {X:C} {Y:D}
def stack (f : ∀ i,x i ⟶ X) (U : ∀ i,Subobject (x i)):Subobject X:=
 Finset.univ.sup fun i => (U i).push (f i)
structure IsSum (f : ∀ i,x i ⟶ X):Prop where
 top:stack f (fun _ => ⊤)=⊤
 total:len X = ∑ i,len (x i)
variable {f : ∀ i,x i ⟶ X} {g : ∀ i,y i ⟶ Y}
private lemma stack_bot:stack f (fun _ => ⊥)=⊥:=by simp [stack]
private lemma stack_mono:Monotone (stack f):=
 fun _ _ h => Finset.sup_mono_fun fun _ _ => push_mono _ (h _)
private lemma stack_sup (U V : ∀ i,Subobject (x i)):
  stack f (fun i => U i⊔V i)=stack f U⊔stack f V:=by
 simp only [stack,push_sup]
 rw [← Finset.sup_sup]; rfl
private lemma IsSum.size_stack (hf:IsSum f) (U : ∀ i,Subobject (x i)):
  size (stack f U) = ∑ i,size (U i):=by
 have d (A B : ∀ i,Subobject (x i)):
   dirDist (stack f A) (stack f B) ≤ ∑ i,dirDist (A i) (B i):=
  (dirDist_finset_sup_le ..).trans (Finset.sum_le_sum fun i _ => dirDist_push_le (f i) _ _)
 apply le_antisymm
 · simpa [stack_bot,dirDist] using d U fun _ => ⊥
 · simpa only [hf.top,dirDist,top_inf_eq,size_top,hf.total,Finset.sum_sub_distrib,
    sub_le_sub_iff_left] using d (fun _ => ⊤) U
private lemma IsSum.stack_inf (hf:IsSum f) (U V : ∀ i,Subobject (x i)):
  stack f (fun i => U i⊓V i)=stack f U⊓stack f V:=by
 refine eq_of_le_of_size_eq (le_inf (stack_mono (fun _ => inf_le_left))
  (stack_mono (fun _ => inf_le_right))) ?_
 rw [← add_left_inj (size (stack f U⊔stack f V)),LengthLattice.isSize.modular, ← stack_sup]
 simp only [hf.size_stack, ← Finset.sum_add_distrib]
 exact Finset.sum_congr rfl fun _ _ => LengthLattice.isSize.modular _ _
private lemma isSum_ι (x:ι → C):IsSum (biproduct.ι x):=by
 refine ⟨?_,len_biproduct x⟩
 rw [← kernel_proj (stack ..),kernel_eq_top_iff]
 refine biproduct.hom_ext' _ _ fun i => ?_
 rw [comp_zero, ← image_le_kernel_iff,kernel_proj, ← push_top]
 exact Finset.le_sup (f:=fun j => push (biproduct.ι x j) ⊤) (Finset.mem_univ i)
private lemma stack_tensor (U : ∀ i,Subobject (x i)) {Z:C} (V:Subobject Z):
  (stack f U).tensor V=stack (fun i => f i ▷ Z) (fun i => (U i).tensor V):=by
 simp only [stack,push_tensor_whiskerRight]
 induction Finset.univ (α:=ι) using Finset.cons_induction with
 | empty => simp
 | cons i s hi ih => rw [Finset.sup_cons,Finset.sup_cons,sup_tensor,ih]
private lemma IsSum.whisker (hf:IsSum f) (Z:C):IsSum (fun i => f i ▷ Z) where
 top:=by
  simpa [hf.top] using (stack_tensor (f:=f) (fun _ => ⊤) (⊤:Subobject Z)).symm
 total:=by simp_rw [len_tensor,hf.total,Finset.sum_mul]
def stackRel (f : ∀ i,x i ⟶ X) (g : ∀ i,y i ⟶ Y)
  (R : ∀ i,Subobject (x i) → Subobject (y i) → Prop)
  (S:Subobject X) (T:Subobject Y):Prop:=
 ∃ U V,(∀ i,R i (U i) (V i))∧S=stack f U∧T=stack g V
private lemma IsSum.link (hf:IsSum f) (hg:IsSum g) {R}
  (h : ∀ i,RoomLink (R i)):RoomLink (stackRel f g R) where
 bot:=⟨_,_,fun i => (h i).bot,stack_bot.symm,stack_bot.symm⟩
 inf:=by
  rintro _ _ _ _ ⟨_,_,r,rfl,rfl⟩ ⟨_,_,s,rfl,rfl⟩
  exact ⟨_,_,fun i => (h i).inf (r i) (s i),(hf.stack_inf ..).symm,(hg.stack_inf ..).symm⟩
 sup:=by
  rintro _ _ _ _ ⟨_,_,r,rfl,rfl⟩ ⟨_,_,s,rfl,rfl⟩
  exact ⟨_,_,fun i => (h i).sup (r i) (s i),(stack_sup ..).symm,(stack_sup ..).symm⟩
 size_eq:=by
  rintro _ _ ⟨_,_,r,rfl,rfl⟩
  rw [hf.size_stack,hg.size_stack]
  exact Finset.sum_congr rfl fun i _ => (h i).size_eq (r i)
lemma World.sum (W:World C D) (hf:IsSum f) (hg:IsSum g) {tags}
  (h : ∀ i,W.keeps ⟨x i,y i,tags i⟩):
  W.keeps ⟨X,Y,stackRel f g tags⟩:=by
 apply W.saturate
 intro z hz
 choose R r top t using fun i => hz.2 _ (h i)
 have F:=hf.whisker z.x
 have G:=hg.whisker z.y
 refine ⟨_,F.link G r,⟨_,_,top,F.top.symm,G.top.symm⟩, ?_⟩
 rintro _ _ (⟨_,_,⟨_,_,s,rfl,rfl⟩,rfl,rfl⟩|⟨_,_,s,rfl,rfl⟩)
 · rw [stack_tensor,stack_tensor]
   exact ⟨_,_,fun i => t i (Card.tag_left _ (s i)),rfl,rfl⟩
 · rw [← hf.top, ← hg.top,stack_tensor,stack_tensor]
   exact ⟨_,_,fun i => t i (Card.tag_right _ s),rfl,rfl⟩
lemma Desk.covers_sum (d:Desk C) (hf:IsSum f) {L : ∀ i,Subobject (x i) → Prop}
  (h : ∀ i,d.Covers (x i) (L i)):
  d.Covers X (fun S => ∃ U,(∀ i,L i (U i))∧S=stack f U):=by
 choose y tags k t using h
 refine ⟨_,_,d.world.sum hf (isSum_ι y) k, ?_⟩
 rintro _ ⟨U,u,rfl⟩
 choose V v using fun i => t i _ (u i)
 exact ⟨_,_,_,v,rfl,rfl⟩
end BSD.P2.Clone
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Subobject
namespace BSD.P2.Clone
open SharedCat Gauss
universe u
variable {C D:TensorCat.{u}} {x x':C} {y y':D}
private lemma pull_cyl {z:C} (f:x' ⟶ x) [Mono f] (S:Subobject x) (U:Subobject z):
  (S.pull f).tensor U=(S.tensor U).pull (f ▷ z):=by
 rw [← tensorHom_id,pull_tensor_mono,pull_id]
lemma World.mono (W:World C D) {tag} (h:W.keeps ⟨x,y,tag⟩)
  (f:x' ⟶ x) [Mono f] (g:y' ⟶ y) [Mono g]
  (he:tag (push f ⊤) (push g ⊤)):
  W.keeps ⟨x',y',fun U V => ∃ S T,tag S T∧U=S.pull f∧V=T.pull g⟩:=by
 apply W.saturate
 intro z hz
 obtain ⟨R,r,_,t⟩:=hz.2 _ h
 have endpoint:R (push (f ▷ z.x) ⊤) (push (g ▷ z.y) ⊤):=by
  rw [← tensor_top_top x' z.x, ← tensor_top_top y' z.y,
   push_tensor_whiskerRight,push_tensor_whiskerRight]
  exact t (Card.tag_left _ he)
 refine ⟨fun U V => R (U.push (f ▷ _)) (V.push (g ▷ _)), ?_,endpoint, ?_⟩
 · constructor
   · rw [push_bot,push_bot]; exact r.bot
   · intros; rw [push_inf,push_inf]; apply r.inf <;> assumption
   · intros; rw [push_sup,push_sup]; apply r.sup <;> assumption
   · intro _ _ p
     simpa only [size_push_of_mono] using r.size_eq p
 · rw [push_top,push_top] at endpoint
   rintro _ _ (⟨_,_,⟨_,_,s,rfl,rfl⟩,rfl,rfl⟩|⟨_,_,s,rfl,rfl⟩)
   · rw [pull_cyl,pull_cyl,push_pull,push_pull]
     exact r.inf endpoint (t (Card.tag_left _ s))
   · rw [← pull_top f, ← pull_top g,pull_cyl,pull_cyl,push_pull,push_pull]
     exact r.inf endpoint (t (Card.tag_right _ s))
lemma Desk.Covers.mono {d:Desk C} {L} (h:d.Covers x L) (f:x' ⟶ x) [Mono f]
  (he:L (push f ⊤)):
  d.Covers x' (fun U => ∃ S,L S∧U=S.pull f):=by
 obtain ⟨y,tag,k,t⟩:=h
 obtain ⟨B,b⟩:=t _ he
 refine ⟨_,_,d.world.mono k f B.arrow ?_, ?_⟩
 · rwa [push_arrow_top]
 · rintro _ ⟨_,s,rfl⟩
   obtain ⟨_,v⟩:=t _ s
   exact ⟨_,_,_,v,rfl,rfl⟩
lemma World.epi (W:World C D) {tag} (h:W.keeps ⟨x,y,tag⟩)
  (f:x ⟶ x') [Epi f] (g:y ⟶ y') [Epi g]
  (he:tag (kernelSubobject f) (kernelSubobject g)):
  W.keeps ⟨x',y',fun U V => ∃ S T,tag S T∧U=S.push f∧V=T.push g⟩:=by
 apply W.saturate
 intro z hz
 obtain ⟨R,r,top,t⟩:=hz.2 _ h
 have endpoint:R (kernelSubobject (f ▷ z.x)) (kernelSubobject (g ▷ z.y)):=by
  rw [kernel_whiskerRight,kernel_whiskerRight]
  exact t (Card.tag_left _ he)
 refine ⟨fun U V => R (U.pull (f ▷ _)) (V.pull (g ▷ _)), ?_,by simpa, ?_⟩
 · constructor
   · rw [pull_bot,pull_bot]; exact endpoint
   · intros; rw [pull_inf,pull_inf]; apply r.inf <;> assumption
   · intros; rw [pull_sup,pull_sup]; apply r.sup <;> assumption
   · intro _ _ p
     have e:=r.size_eq p
     rw [size_pull,image_eq_top_iff.mpr inferInstance,top_inf_eq,
      size_pull,image_eq_top_iff.mpr inferInstance,top_inf_eq,r.size_eq endpoint] at e
     exact add_left_cancel e
 · rintro _ _ (⟨_,_,⟨_,_,s,rfl,rfl⟩,rfl,rfl⟩|⟨_,_,s,rfl,rfl⟩)
   · rw [← push_tensor_whiskerRight, ← push_tensor_whiskerRight,pull_push,pull_push]
     exact r.sup endpoint (t (Card.tag_left _ s))
   · have ef:push f ⊤=⊤:=by rw [push_top,image_eq_top_iff]; infer_instance
     have eg:push g ⊤=⊤:=by rw [push_top,image_eq_top_iff]; infer_instance
     rw [← ef, ← eg, ← push_tensor_whiskerRight, ← push_tensor_whiskerRight,pull_push,pull_push]
     exact r.sup endpoint (t (Card.tag_right _ s))
lemma Desk.Covers.epi {d:Desk C} {L} (h:d.Covers x L) (f:x ⟶ x') [Epi f]
  (he:L (kernelSubobject f)):
  d.Covers x' (fun U => ∃ S,L S∧U=S.push f):=by
 obtain ⟨y,tag,k,t⟩:=h
 obtain ⟨B,b⟩:=t _ he
 refine ⟨_,_,d.world.epi k f B.proj ?_, ?_⟩
 · rwa [kernel_proj]
 · rintro _ ⟨_,s,rfl⟩
   obtain ⟨_,v⟩:=t _ s
   exact ⟨_,_,_,v,rfl,rfl⟩
end BSD.P2.Clone
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Subobject
namespace BSD.P2.Clone
open SharedCat Gauss
universe u
variable {C D:TensorCat.{u}} {x:C} {y:D}
lemma World.unmarked (W:World C D) (h:len x=len y):
  W.keeps ⟨x,y,fun _ _ => False⟩:=by
 apply W.saturate
 intro z hz
 obtain ⟨R,r,top,t⟩:=hz.1
 refine ⟨fun S T => ∃ U V,R U V∧S=(⊤:Subobject x).tensor U∧T=(⊤:Subobject y).tensor V,
  ?_, ?_, ?_⟩
 · constructor
   · exact ⟨_,_,r.bot,(tensor_bot _ _).symm,(tensor_bot _ _).symm⟩
   · rintro _ _ _ _ ⟨_,_,u,rfl,rfl⟩ ⟨_,_,v,rfl,rfl⟩
     exact ⟨_,_,r.inf u v,(tensor_inf ..).symm,(tensor_inf ..).symm⟩
   · rintro _ _ _ _ ⟨_,_,u,rfl,rfl⟩ ⟨_,_,v,rfl,rfl⟩
     exact ⟨_,_,r.sup u v,(tensor_sup ..).symm,(tensor_sup ..).symm⟩
   · rintro _ _ ⟨_,_,u,rfl,rfl⟩
     rw [size_tensor,size_tensor,size_top,size_top,h,r.size_eq u]
 · exact ⟨_,_,top,(tensor_top_top ..).symm,(tensor_top_top ..).symm⟩
 · rintro _ _ (⟨_,_,f,_⟩|⟨_,_,u,rfl,rfl⟩)
   · exact False.elim f
   · exact ⟨_,_,t u,rfl,rfl⟩
lemma Desk.Covers.tensor {d:Desk C} {L} (h:d.Covers x L) {z:C}
  (hz : ∃ w:d.D,len z=len w):
  d.Covers (x ⊗ z) (fun S => ∃ U,L U∧S=U.tensor (⊤:Subobject z)):=by
 obtain ⟨w,e⟩:=hz
 obtain ⟨_,_,k,t⟩:=h
 refine ⟨_,_,d.world.tensor k (d.world.unmarked e),?_⟩
 rintro _ ⟨_,u,rfl⟩
 obtain ⟨_,v⟩:=t _ u
 exact ⟨_,.inl ⟨_,_,v,rfl,rfl⟩⟩
end BSD.P2.Clone
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory Filter
namespace CurveBSD.BSD.H.Approx
open CurveBSD
open H2 P2 P2.Gauss CategoryTheory CategoryTheory Limits Preadditive SharedCat
variable {d:Type} {p:SVal d} {l:Set Law}
variable {C:Type*} [Category* C] [Abelian C] {X Y Z:C}
def pack {a b:ℕ} (i:Fin a → (Y ⟶ X)) (π:Fin b → (X ⟶ Z))
  (M:Matrix (Fin b) (Fin a) ℤ):Y ⟶ Z:=
 ∑ w:Fin a×Fin b,M w.2 w.1•(i w.1 ≫ π w.2)
def Temperate [Length C] (l:Set Law) (X:C):Prop:=
 ∀ L∈l,0<L.a → 0<L.b → L.k∈Set.Ico 0 1 →
 ∀ {Y Z} (i:Fin L.a → (Y ⟶ X)) (π:Fin L.b → (X ⟶ Z)),
  (∀ u,pack i π (L.M u)=0) →
   (1-L.k)*rk (pack i π L.W)≤L.c*len X
lemma Temperate.division [Length C] (h:Temperate l X) (g:Warm l) {n:ℕ} (hn:0<n):
  IsIso (n•𝟙 X):=by
 suffices Mono (n•𝟙 X) from isIso_of_mono_of_len_le _ le_rfl
 apply mono_of_cancel_zero
 intro Y f hf
 simp at hf
 have hh:=h _ (g.division n hn) (Nat.succ_pos _) (Nat.succ_pos _) ⟨le_rfl,zero_lt_one⟩
  (fun _ => f) (fun _ => 𝟙 _)
 dsimp [divisionLaw] at hh
 simp [pack,hf] at hh
 exact (rk_eq_zero _).mp (hh.antisymm (rk_nonneg _))
open Filter Filter Topology
lemma Experiment.rate_limit (hp:Scalar p) (E:Experiment d) {w:ℝ} (hw:0<w):
  Tendsto (E.rate p w) atTop (𝓝 (E.budget p/E.price p)):=by
 have hw':=inv_pos.mpr hw
 have h:Tendsto (fun M => Real.exp (-M)*E.b) atTop (𝓝 0):=by
  simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (E.b:ℝ)
 have k:=(((((h.rpow_const (Or.inr hw'.le)).const_mul (E.m:ℝ)).const_add
  (E.budget p^w⁻¹)).rpow_const (Or.inr hw.le)).div_const (E.price p)).add h
 rwa [Real.zero_rpow hw'.ne',mul_zero,add_zero,add_zero,
  Real.rpow_inv_rpow (show 0≤E.budget p from hp.nonneg ..) hw.ne'] at k
lemma Temperate.bound [Length C] (h:Temperate l X) (hp:Scalar p) (hl:Heats p l)
  (E:Experiment d) (hs:E.s≠0) (ht:E.t≠0)
  (i:Fin E.a → (Y ⟶ X)) (π:Fin E.b → (X ⟶ Z)) (M : ∀ u,pack i π (E.D u)=0):
  E.price p*rk (pack i π E.W)≤E.budget p*len X:=by
 have epos:0<E.price p:=hp.pos _ (by simpa [funext_iff] using ht)
 classical
 let T:=insert 0 (insert e E.F.finite_support.toFinset)
 have hf:E.F.On T:=fun x hx =>
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
   (E.F.finite_support.mem_toFinset.mpr hx))
 obtain ⟨s,t⟩:=hl T (by simp [T]) (by simp [T])
 rw [← le_div_iff₀' epos, ← div_mul_eq_mul_div]
 apply ge_of_tendsto ((E.rate_limit hp (zero_lt_one.trans_le s)).mul_const _)
 filter_upwards [eventually_ge_atTop 1] with m hm
 have k:1-m⁻¹∈Set.Ico (0:ℝ) 1:=
  ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hm),
   sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans_le hm))⟩
 obtain ⟨⟨_,a,b⟩,_⟩ : ∃ x,E.s x≠0:=by simpa [funext_iff] using hs
 refine le_of_mul_le_mul_left ?_ (sub_pos.mpr k.2)
 rw [← mul_assoc,mul_comm _ (E.rate ..)]
 exact h _ (t E hs ht hf m hm) a.pos b.pos k i π M
namespace TestChange
private lemma denom {I:Type} [Fintype I] (f:I → ℚ):
  ∃ c:ℚ,c≠0 ∧ ∃ g:I → ℤ, ∀ i,g i=c*f i:=by
 classical
 let c := ∏ i,(f i).den
 refine ⟨↑c,by exact_mod_cast Finset.prod_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _, ?_⟩
 suffices ∀ i, ∃ z:ℤ,z=c*f i from Classical.skolem.mp this
 intro i
 obtain ⟨k,hk⟩:(f i).den∣c:=Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
 refine ⟨(f i).num*k, ?_⟩
 rw [hk]
 push_cast
 rw [(div_eq_iff (by exact_mod_cast Rat.den_ne_zero (f i))).mp (Rat.num_div_den (f i))]
 ring
private def reindex {P I J:Type} [Finite I] (F:Gauss.Format P J) (e:I ≃ J):
  Gauss.Format P I where
 finite := ‹_›
 agrees x i j:=F.agrees x (e i) (e j)
 equivalence x:=(F.equivalence x).comap e
 sep h:=e.injective (F.sep h)
 splice f hi:=by
  obtain ⟨j,hj⟩:=F.splice (fun x => e (f x)) (hi.map e)
  exact ⟨e.symm j,by simpa using hj⟩
 finite_support:=F.finite_support.subset fun _ h h' => h (fun _ _ => h' _ _)
private lemma integral (T:Gauss.Test d) (j:T.I):
  ∃ E:Experiment d, ∃ a:Fin E.a ≃ T.n, ∃ b:Fin E.b ≃ T.m,
  ∃ m:Fin E.m ≃ T.I,
  (∀ {x i i'},E.F.agrees x i i' ↔ T.F.agrees x (m i) (m i')) ∧
  ∃ f c:ℚ,f≠0∧c≠0 ∧
   (∀ i,E.t i=f*T.t (m i)) ∧
   (∀ v u,E.W v u=c*T.s (j,a u,b v)) ∧
   (∀ i u v,E.s (i,u,v)=(f*T.t j*c)*T.s (m i,a u,b v)):=by
 obtain ⟨f,hf,t,ht⟩:=denom T.t
 obtain ⟨c,hc,s,hs⟩:=denom T.s
 let m:=(Fintype.equivFin T.I).symm
 let a:=(Fintype.equivFin T.n).symm
 let b:=(Fintype.equivFin T.m).symm
 let E:Experiment d:={
  a:=_,b:=_,m:=_,F:=reindex T.F m
  D i:=Matrix.of fun v u =>
   t j*s (m i,a u,b v)-t (m i)*s (j,a u,b v)
  W:=Matrix.of fun v u => s (j,a u,b v)
  t:=fun i => t (m i)
 }
 refine ⟨E,a,b,m,fun {_ _ _} => .rfl,f,c,hf,hc,fun _ => ht _,fun _ _ => hs _,fun i u v => ?_⟩
 simp [E,Experiment.s,ht,hs,mul_assoc]
private lemma val_eq {I J:Type} (hp:Scalar p)
  {F:Gauss.Format (Gauss.Point d) I} {G:Gauss.Format (Gauss.Point d) J}
  {s:I → ℚ} {t:J → ℚ}
  (e:I ≃ J) (h : ∀ {x i i'},F.agrees x i i' ↔ G.agrees x (e i) (e i'))
  {c:ℚ} (hc:c≠0) (ha : ∀ i,s i=c*t (e i)):
  p F s=p G t:=by
 have:Nonempty (Gauss.Point d):=⟨0⟩
 rw [← hp.reindex t e h]
 apply le_antisymm
 · rw [funext ha]
   exact hp.scale_le _ (.const c)
 · simpa [ha,hc] using hp.scale_le (F:=F) s (.const c⁻¹)
variable [Linear ℚ C]
private lemma pack_eq (T:Gauss.Test d) {g:Y ⟶ Z} {i:T.n → (Y ⟶ X)}
  {π:T.m → (X ⟶ Z)}
  (h : ∀ j,T.t j•g = ∑ z:T.n×T.m,T.s (j,z)•(i z.1 ≫ π z.2))
  {A B} (a:Fin A ≃ T.n) (b:Fin B ≃ T.m) (c r:ℚ) (j:T.I)
  (M:Matrix (Fin B) (Fin A) ℤ)
  (e : ∀ v u,M v u=c*T.s (j,a u,b v)):
  pack (fun u => i (a u)) (fun v => r•π (b v)) M =
   (r*c*T.t j)•g:=by
 rw [mul_smul _ (T.t j),h,Finset.smul_sum]
 apply Fintype.sum_equiv (a.prodCongr b)
 intro z
 rw [← Int.cast_smul_eq_zsmul ℚ,e,Linear.comp_smul,smul_smul,smul_smul,
  mul_comm (_*_) r, ← mul_assoc]
 rfl
end TestChange
open TestChange
lemma Temperate.safe [Length C] [Linear ℚ C] (h:Temperate l X)
  (hp:Scalar p) (hl:Heats p l):Safe p X:=by
 intro T Y Z g hg
 obtain ⟨i,π,k⟩:=hg
 have hpos:0≤T.budget p*len X:=mul_nonneg (hp.nonneg ..) (len_nonneg _)
 by_cases ht:T.t=0
 · rw [Gauss.Test.price,ht,hp.zero,zero_mul]
   exact hpos
 obtain ⟨j,hj⟩ : ∃ j,T.t j≠0:=by simpa [funext_iff] using ht
 by_cases hs:T.s=0
 · have:g=0:=by simpa [hs,hj] using k j
   rw [this,rk_zero,mul_zero]
   exact hpos
 obtain ⟨E,a,b,m,em,f,c,hf,hc,et,ew,es⟩:=integral T j
 have hcost:E.price p=T.price p:=val_eq hp m em hf et
 have hbud:E.budget p=T.budget p:=by
  refine val_eq hp (m.prodCongr (a.prodCongr b)) ?_
   (mul_ne_zero (mul_ne_zero hf hj) hc) (fun ⟨_,_,_⟩ => es ..)
  simp [ends,em]
 have ht':E.t≠0:=by
  intro h0
  simpa [h0,hf,hj] using et (m.symm j)
 have hs':E.s≠0:=by
  intro h0
  apply hs
  refine funext fun ⟨i',u,v⟩ => ?_
  simpa [h0,hf,hj,hc] using (es (m.symm i') (a.symm u) (b.symm v)).symm
 let r:=(c*T.t j)⁻¹
 let i':=i∘a
 let π' v:=r•π (b v)
 have w:pack i' π' E.W=g:=by
  refine (pack_eq T k a b c r j E.W ew).trans ?_
  rw [mul_assoc,inv_mul_cancel₀ (mul_ne_zero hc hj),one_smul]
 rw [← hcost, ← hbud, ← w]
 refine h.bound hp hl E hs' ht' i' π' fun n => ?_
 let S:=Matrix.of fun v u => E.s (n,u,v)
 apply add_left_inj (E.t n•pack i' π' E.W) |>.mp
 calc
  pack i' π' (E.D n)+E.t n•pack i' π' E.W=pack i' π' S:=by
   simp [pack,S,Experiment.s,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
  _=(r*(f*T.t j*c)*T.t (m n))•g:=
   pack_eq T k a b _ _ _ _ (fun v u => es n u v)
  _=_:=by
   rw [w,zero_add, ← Int.cast_smul_eq_zsmul ℚ,et]
   congr 1
   unfold r
   field_simp
lemma Temperate.of_cuts [Length C]
  (h : ∀ L∈l,0<L.a → 0<L.b → L.k∈Set.Ico 0 1 →
   ∃ A B, ∃ p:Copies X L.a A, ∃ q:Copies X L.b B,
    ∀ (u:Subobject A) (v:Subobject B),
     (∀ i,u.push (p.mat q (L.M i))≤v) →
     (1-L.k)*dirDist (u.push (p.mat q L.W)) v≤L.c*len X):
  Temperate l X:=by
 intro L hl ha hb hk Y Z i π e
 obtain ⟨A,B,p,q,t⟩:=h L hl ha hb hk
 let f := ∑ r,i r ≫ p.ι r
 let g := ∑ s,q.π s ≫ π s
 have he (M):pack i π M=(f ≫ p.mat q M) ≫ g:=by
  simp only [f,sum_comp]
  simp [pack,g,comp_sum,Fintype.sum_prod_type]
 rw [he,rk_comp_eq_dirDist,Subobject.image_comp]
 exact t _ _ <| fun j => by rw [← Subobject.image_comp,
  Subobject.image_le_kernel_iff, ← he,e]
end CurveBSD.BSD.H.Approx
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter
namespace BSD.H.Mat
open P2 P2.H
universe u
open Category BSD.SharedCat
variable {σ:Speed} {F:Level} {a b:ℕ → F} {r:Rate} {M N:Family F r}
 {A:Arith.{u}} {p q:Pole}
namespace Input
open Subobject
section
variable {X:A.C} [Bundle X] (j:X ≅ 𝟙_ A.C)
 {d e v:Depth A} {f g:GenHom X X}
include j
private lemma read_one (hf:Carries d e f) (hg:Carries d v g) (w:f+g=𝟙 _):
  d.sub≤e.sub⊔v.sub:=by
 suffices h:d.down X≤e.down X⊔v.down X by
  have:=push_mono j.hom h
  rwa [push_sup,d.push_down_of_epi,e.push_down_of_epi,v.push_down_of_epi,
   Depth.down_unit,Depth.down_unit,Depth.down_unit] at this
 obtain ⟨a,ha⟩:=hf
 obtain ⟨b,hb⟩:=hg
 have eq:d.tr X=(a ≫ e.tr X)+(b ≫ v.tr X):=generic_map_injective (by
  rw [Functor.map_add,ha,hb, ← Preadditive.comp_add,w,comp_id])
 rw [Depth.down,← push_top,eq]
 refine (push_add_le ..).trans ?_
 rw [push_comp,push_comp]
 exact sup_le_sup (push_le_image ..) (push_le_image ..)
omit [Bundle X] in
private lemma transport [IsIso f] (hf:Carries d 0 f):
  ∃ e,Carries d e f∧e.cost=d.cost:=by
 obtain ⟨u,h⟩:=Carries.to_zero_iff.mp
  ((Carries.map j.inv (d:=d)).comp (hf.comp (Carries.map j.hom)))
 have:IsIso (A.η.map u):=by rw [h]; infer_instance
 have:Mono u:=(mono_generic_iff _).mp (by infer_instance)
 let e:Depth A:={
  sub:=Subobject.mk u
  isEquivalence:=Functor.isEquivalence_of_iso ((tensoringRight A.C).mapIso
   ((underlyingIso u ≪≫ λ_ _).symm))
  full:=by rw [← underlyingIso_hom_comp_eq_mk,Functor.map_comp]; infer_instance
 }
 refine ⟨e, ?_,congrArg Neg.neg (deg_iso (underlyingIso u ≪≫ λ_ _))⟩
 have ht:Carries d e (A.η.map j.inv ≫ f ≫ A.η.map j.hom):=by
  have he:(λ_ _).inv ≫ e.tr (𝟙_ A.C)=e.ι:=by
   rw [Depth.tr,show (ρ_ (𝟙_ A.C)).hom=(λ_ _).hom by monoidal,
    leftUnitor_naturality,Iso.inv_hom_id_assoc]
  refine ⟨(underlyingIso u).inv ≫ (λ_ _).inv, ?_⟩
  rw [assoc,he,← h]
  congr 1
  rw [Iso.inv_comp_eq]
  exact (underlyingIso_hom_comp_eq_mk u).symm
 have:=(Carries.map j.hom).comp (ht.comp (Carries.map j.inv))
 rwa [assoc,← Functor.map_comp_assoc,j.hom_inv_id,A.η.map_id,id_comp,assoc,
  ← Functor.map_comp,j.hom_inv_id,A.η.map_id,comp_id] at this
omit [Bundle X] in
private lemma read_landing (hf:Lands f d) (hg:Carries e 0 g) (w:g ≫ f=𝟙 _):
  d≤e:=by
 obtain ⟨x,h⟩:=Carries.to_zero_iff.mp hg
 have k:e.down X≤d.down X:=hf x _ (by rw [h,assoc,w,comp_id])
 have k:=push_mono j.hom k
 rwa [e.push_down_of_epi,d.push_down_of_epi,Depth.down_unit,Depth.down_unit] at k
end
variable (i:Input A F) {d e:Depth A}
structure Coin (p:Pole) (d:Depth A):Prop where
 eff:Effective F p
 cost:d.cost=p.width
 issued : ∃ a b:ℕ → F,
  Balanced i.speed (p.width•dyad-p) a b ∧
  Carries (i.dyadCoin p.width) d (i.rent (times 1 a))
lemma coin_exists (h:Effective F p) : ∃ d,i.Coin p d:=by
 obtain ⟨a,b,k,_⟩:=exists_balanced i.speed
  ((eff_dyad.valid.smul p.width).sub h.valid) (by simp)
 have hc:=i.carries_dyad (Pole.width_nonneg h.nonneg)
  ((k.fore.mono (eff_dyad.valid.smul _) (sub_le_self _ h.nonneg)).times 1)
 have:IsIso (i.rent (times 1 a)):=⟨_,(k.rent_cancel i 1).2,(k.rent_cancel i 1).1⟩
 obtain ⟨d,hd,c⟩:=transport i.unit hc
 exact ⟨d,h,c.trans (i.cost_dyadCoin (Pole.width_nonneg h.nonneg)),a,b,k,hd⟩
variable {i}
lemma Coin.unsigned (h:i.Coin p d):0≤p.width:=
 Pole.width_nonneg h.eff.nonneg
lemma Coin.carries (h:i.Coin p d) (k:i.Coin q e)
  (b:MB i.speed (p-q) M):Carries d e (i.rent M):=by
 obtain ⟨u,v,x,hx⟩:=h.issued
 obtain ⟨s,t,y,hy⟩:=k.issued
 have hx:=i.rent_times_carries (x.fore.times 1).paid r hx
 have hy:=i.rent_times_carries (y.fore.times 1).paid r hy
 have:IsIso (i.rent (times r u)):=⟨_,(x.rent_cancel i r).2,(x.rent_cancel i r).1⟩
 have hx:=carries_inv hx (by rw [h.cost,i.cost_dyadCoin h.unsigned])
 have b':MB i.speed (p.width•dyad-q.width•dyad)
   (times r t*(M*times r u)):=by
  convert (y.back.times r).mul (b.mul (x.fore.times r)) using 1
  abel
 have:=hx.comp ((i.carries_change k.unsigned b').comp hy)
 rwa [i.rent_mul (y.back.times r).paid (b.paid.mul (x.fore.times r).paid),
  i.rent_mul b.paid (x.fore.times r).paid,assoc,(y.rent_cancel i r).1,comp_id,
  IsIso.inv_hom_id_assoc] at this
lemma Coin.unique (h:i.Coin p d) (k:i.Coin p e):d=e:=by
 refine Depth.eq_of_cost ?_ (by rw [h.cost,k.cost])
 have id:=k.carries h (M:=(1:Family F 1)) (by
  rw [sub_self]; exact ⟨.zero,by rw [widen_one]; exact .one⟩)
 rw [Depth.le_def]
 simpa using read_one i.unit id (Carries.zero (e:=d)) (by rw [add_zero,i.rent_one])
lemma Coin.add (h:i.Coin p d) (k:i.Coin q e):
  i.Coin (p+q) (d+e):=by
 obtain ⟨u,v,x,hx⟩:=h.issued
 obtain ⟨s,t,y,hy⟩:=k.issued
 refine ⟨h.eff.add k.eff,by simp [h.cost,k.cost],s*u,t*v,?_,?_⟩
 · rw [Pole.width_add,add_smul,show p.width•dyad+q.width•dyad-(p+q) =
    (q.width•dyad-q)+(p.width•dyad-p) by abel]
   exact ⟨y.fore.mul x.fore,by rw [neg_add]; exact y.back.mul x.back,
    by rw [mul_mul_mul_comm,y.cancel,x.cancel,mul_one]⟩
 · rw [Pole.width_add,Shift.map_add _ h.unsigned k.unsigned,map_mul,
    i.rent_mul (y.fore.times 1).paid (x.fore.times 1).paid]
   refine ((Carries.shift_iff _).mpr hx).comp ?_
   rw [add_comm d,add_comm d,Carries.shift_iff]
   exact hy
lemma Coin.finite (v : FPlace F) {s : ℝ} (hs : 0 ≤ s)
  (k:i.Coin (s•(Cell.place F (.finite v)).pole) e):
  e=i.place v s:=by
 let q:=s•(Cell.place F (.finite v)).pole
 change i.Coin q e at k
 symm
 apply Depth.eq_of_cost
 case h' =>
  rw [k.cost,Shift.cost_apply _ hs,i.weight]
  simp [q,mul_comm]
 let t:=q.width
 have ha:Effective F (t•Pole.H):=Effective.smul ⟨.H,Pole.H_nonneg⟩ k.unsigned
 obtain ⟨d,h⟩:=i.coin_exists ha
 obtain ⟨a,b,x,tag⟩:=exists_balanced i.speed (ha.valid.sub k.eff.valid)
  (by simp [t])
 have tag:=tag t (sub_le_self _ k.eff.nonneg)
 refine read_landing i.unit ?_ ?_ (x.rent_cancel i 1).1
 · rw [i.rent_act tag]
   apply i.lands tag
   intro u hu
   apply x.fore.deep
   simp only [q,Pole.down_sub,Pole.down_smul,Pole.down_place,ite_true,Pole.H,Pole.down_atBase]
   rw [ite_eq_right (by exact nofun)]
   linarith
 · exact (k.carries h (by simpa using x.back.times 1)).weaken le_rfl d.nonneg
lemma Coin.coprm (h:i.Coin p d) (k:i.Coin q e) (disjoint:p⊓q=0):
  d.Coprm e:=by
 have test (v:FPlace F) : ∃ s,(i.place v s).sub≤d.sub⊔e.sub:=by
  let s:=(p⊔q).width/F.mass (.finite v)
  have hs : 0 ≤ s := div_nonneg
   (Pole.width_nonneg (h.eff.nonneg.trans le_sup_left)) (F.mass_pos _).le
  let R:=s•(Cell.place F (.finite v)).pole
  have hr:Effective F R:=(Effective.place ..).smul hs
  obtain ⟨D,x⟩:=i.coin_exists hr
  refine ⟨s, ?_⟩
  rw [← Coin.finite v hs x]
  have le:0≤(R-p)⊔(R-q):=by
   rw [← sub_inf,disjoint,sub_zero]
   exact hr.nonneg
  have w:0≤((R-p)⊓(R-q)).width:=by
   rw [← sub_sup,Pole.width_sub]
   simp [R,s,(F.mass_pos _).ne']
  obtain ⟨a,b,u,v,r⟩:=split_one i.speed
   (hr.valid.sub h.eff.valid) (hr.valid.sub k.eff.valid) le w
  apply read_one i.unit (x.carries h (u.times 1)) (x.carries k (v.times 1))
  rw [← i.rent_add (u.times 1).paid (v.times 1).paid,← map_add,r,map_one,i.rent_one]
 obtain ⟨v,w,ne⟩:=exists_pair_ne (FPlace F)
 obtain ⟨s,a⟩:=test v
 obtain ⟨t,b⟩:=test w
 have:=sup_le a b
 rw [i.separated ne s t] at this
 exact top_le_iff.mp this
lemma mint (i:Input A F) : ∃ d,Fits i d:=by
 choose! d spec using fun p (hp:Effective F p) => i.coin_exists hp
 exact ⟨d,{
  zero:=by rw [← Depth.cost_eq_zero,(spec _ .zero).cost,Pole.width_zero]
  add hp hq:=(spec _ (hp.add hq)).unique ((spec _ hp).add (spec _ hq))
  cost hp:=(spec _ hp).cost
  coprm hp hq:=(spec _ hp).coprm (spec _ hq)
  action:=i.action_of_costLaw (fun hp hq => (spec _ hp).carries (spec _ hq))
 },fun v _ hs => Coin.finite v hs (spec _ ((Effective.place ..).smul hs))⟩
end Input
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
variable {A:Arith.{u}} {F:Level}
lemma Input.exists_fits (i:Input A F) : ∃ d,Fits i d:=by
 exact i.mint
end BSD.H.Mat
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory Filter
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter Filter
namespace BSD.H.Mat
open P2 P2.H
universe u
open H2 Sync Opposite Functor.LaxMonoidal Functor.Monoidal
variable {A:Arith.{0}} {R:Rig}
variable (F:R.Obᵒᵖ ⥤ A.C) [F.Additive]
private def reverse {X Y Z:R} (s:SumFrame X Y Z):
  SumFrame (op X) (op Y) (op Z) where
 inl:=s.fst.op
 inr:=s.snd.op
 fst:=s.inl.op
 snd:=s.inr.op
 inl_fst:=by simp [← op_comp]
 inl_snd:=by simp [← op_comp]
 inr_fst:=by simp [← op_comp]
 inr_snd:=by simp [← op_comp]
 total:=by simp [← op_comp,← op_add]
private def counter {X Y Z:R} (s:SumFrame X Y Z):
  SumFrame (F.obj (op X)) (F.obj (op Y)) (F.obj (op Z)):=
 (reverse s).image F
variable (s:Spine R)
private abbrev α (r:Rate):=F.obj (op (s.A r))
private abbrev binary (r:Rate):=counter F (s.double r)
private abbrev ternary (r:Rate):=counter F (s.triple r)
section
variable [F.Braided] (r:Rate)
private def baseUnit:α F s 1 ≅ 𝟙_ A.C:=
 F.mapIso s.unit.symm.op ≪≫ (εIso F).symm
omit [F.Additive] in
private lemma spacer_lift:
  μ F (op (s.A r)) (op (s.A 1)) ≫ F.map (s.spacer r).inv.op =
  (spacer (α F s r) (baseUnit F s)).hom:=by
 simp [spacer,Spine.spacer,baseUnit,α]
private def bridgeCylinder:
  α F s r ⊗ F.obj (op (s.B 1)) ≅ F.obj (op (s.B r)):=
 μIso F _ _ ≪≫ F.mapIso (s.cylinder r).symm.op
private lemma bridge_fst:
  (bridgeCylinder F s r).hom ≫ (binary F s r).fst =
  α F s r ◁ (binary F s 1).fst ≫ (spacer (α F s r) (baseUnit F s)).hom:=by
 rw [← spacer_lift]
 change (μ F (op (s.A r)) (op (s.B 1)) ≫ F.map (s.cylinder r).inv.op) ≫
  F.map (s.double r).inl.op =
  F.obj (op (s.A r)) ◁ F.map (s.double 1).inl.op ≫ _
 rw [Category.assoc,← F.map_comp,← op_comp,Spine.cylinder,SumFrame.inl_mapIso_inv]
 change _ ≫ F.map ((s.spacer r).inv ≫ s.A r ◁ (s.double 1).inl).op=_
 simp
private lemma bridge_snd:
  (bridgeCylinder F s r).hom ≫ (binary F s r).snd =
  α F s r ◁ (binary F s 1).snd ≫ (spacer (α F s r) (baseUnit F s)).hom:=by
 rw [← spacer_lift]
 change (μ F (op (s.A r)) (op (s.B 1)) ≫ F.map (s.cylinder r).inv.op) ≫
  F.map (s.double r).inr.op =
  F.obj (op (s.A r)) ◁ F.map (s.double 1).inr.op ≫ _
 rw [Category.assoc,← F.map_comp,← op_comp,Spine.cylinder,SumFrame.inr_mapIso_inv]
 change _ ≫ F.map ((s.spacer r).inv ≫ s.A r ◁ (s.double 1).inr).op=_
 simp
end
variable (r:Rate)
private abbrev primary:Type:=GenHom (α F s r) (α F s r)
private abbrev secondary:Type:=GenHom (F.obj (op (s.B r))) (α F s r)
private def col (p:Row3):=A.η.map (F.map (s.row r p).op)
private lemma columns (p q:Row3):
  A.η.map (F.map (s.rows r p q).op) =
   blend (binary F s r) (col F s r p) (col F s r q):=by
 simp only [Spine.rows,op_add,op_comp,F.map_add,F.map_comp,A.η.map_add,A.η.map_comp]
 rfl
private lemma col_eq (p:Row3):
  col F s r p =
   p.a•(A.η.map (binary F s r).inl ≫ A.η.map (ternary F s r).inl) +
   p.b•(A.η.map (binary F s r).inr ≫ A.η.map (ternary F s r).inl) +
   p.c•A.η.map (ternary F s r).inr:=by
 simp only [col,Spine.row,op_add,op_comp,op_zsmul,
  F.map_add,F.map_zsmul,F.map_comp,A.η.map_add,A.η.map_zsmul,A.η.map_comp]
 rfl
private def oneIn (g:secondary F s r):primary F s r:=
 A.η.map (binary F s r).inl ≫ g
private def twoIn (g:secondary F s r):primary F s r:=
 A.η.map (binary F s r).inr ≫ g
private def expr (g:secondary F s r) (p:Row3):primary F s r:=
 p.a•oneIn F s r g+p.b•twoIn F s r g+p.c•(-𝟙 _)
private lemma col_residual (g:secondary F s r) (p:Row3):
  col F s r p ≫ residual (ternary F s r) g=expr F s r g p:=by
 rw [col_eq]
 simp only [Preadditive.add_comp,Preadditive.zsmul_comp,Category.assoc,inl_residual,inr_residual]
 rfl
variable {s F r} {K:Level}
private def Linked (σ:Speed) (f:Family K r → primary F s r)
  (g:Family K r → Family K r → secondary F s r):Prop:=
 ∀ {M N L} (p q),Eligible σ M → Eligible σ N → Eligible σ L →
  Entails σ M N p q L →
  pushCut (F.map (s.rows r p q).op) (plot (binary F s r) (f L)) ≤
   plot (ternary F s r) (g M N)
namespace Linked
variable {σ:Speed} {f:Family K r → primary F s r}
 {g:Family K r → Family K r → secondary F s r}
 (h:Linked σ f g)
variable {M N L:Family K r}
include h
private lemma rel (p q) (hm:Eligible σ M) (hn:Eligible σ N) (hl:Eligible σ L)
  (e:Entails σ M N p q L):
  expr F s r (g M N) p = -(f L ≫ expr F s r (g M N) q):=by
 have k:=h p q hm hn hl e
 rw [pushCut,columns] at k
 have j:=constrain _ _ _ _ _ _ k
 rw [col_residual,col_residual] at j
 exact eq_neg_of_add_eq_zero_left j
private lemma lhs (hm:Eligible σ M) (hn:Eligible σ N):
  oneIn F s r (g M N)=f M:=by
 simpa [expr,Preadditive.comp_neg] using h.rel ⟨1,0,0⟩ ⟨0,0,1⟩ hm hn hm (by
  simp [Entails,Row3.val])
private lemma rhs (hm:Eligible σ M) (hn:Eligible σ N):
  twoIn F s r (g M N)=f N:=by
 simpa [expr,Preadditive.comp_neg] using h.rel ⟨0,1,0⟩ ⟨0,0,1⟩ hm hn hn (by
  simp [Entails,Row3.val])
private lemma pair (hm:Eligible σ M) (hn:Eligible σ N):
  g M N=blend (binary F s r) (f M) (f N):=by
 rw [← h.lhs hm hn,← h.rhs hm hn]
 exact (blend_expand ..).symm
private lemma add (hm:Eligible σ M) (hn:Eligible σ N):
  f (M+N)=f M+f N:=by
 simpa [expr,Preadditive.comp_neg,h.lhs hm hn,h.rhs hm hn] using
  (h.rel ⟨1,1,0⟩ ⟨0,0,1⟩ hm hn (hm.add hn) (by
   simp [Entails,Row3.val,add_comm])).symm
private lemma one:f 1=𝟙 _:=by
 simpa [expr] using
  (h.rel ⟨0,0,1⟩ ⟨0,0,-1⟩ .one .one .one (by simp [Entails,Row3.val])).symm
private lemma zero:f 0=0:=by simpa using h.add .zero .zero
private lemma mul (hm:Eligible σ M) (hn:Eligible σ N):
  f (M*N)=f M ≫ f N:=by
 simpa [expr,h.lhs (hm.mul hn) hn,h.rhs (hm.mul hn) hn,Preadditive.comp_neg] using
  h.rel ⟨1,0,0⟩ ⟨0,-1,0⟩ (hm.mul hn) hn hm (by simp [Entails,Row3.val])
private lemma congr (hm:Eligible σ M) (e : ∀ᶠ n in σ.u.toFilter,M n=N n):
  f M=f N:=by
 simpa [expr,h.lhs hm hm,Preadditive.comp_neg] using
  h.rel ⟨1,0,0⟩ ⟨0,0,1⟩ hm hm (hm.congr e) (by simpa [Entails,Row3.val])
end Linked
end BSD.H.Mat
namespace BSD.H.Mat
open P2 P2.H
universe u
open Bundles Sync H2 SharedCat Functor.LaxMonoidal Opposite
variable {A:Arith.{0}} {F:Level} {R:Rig}
 {S:H2.HeightSystem (places F) R}
 {h : ∀ {a:R},S.gen.pt a → WithTop ℝ}
 (r:Realization S h A)
private lemma exists_match_plot {X Y Z:R} {s:SumFrame X Y Z} {x:S.gen.pt Z}
  (hx:Over s 1 x) (price:h x<⊤):
  ∃ g,r.Matches x (plot (counter r.F s) g):=by
 obtain ⟨U,hU⟩:=r.exists_matches ⟨hx.nonneg,hx.le,by simpa using hx.moment⟩ price.ne
 have ax:=(r.matches_one X).blk (r.matches_zero Y) s
 rw [pushCut_bot,bot_sup_eq] at ax
 obtain ⟨g,e⟩:=exists_plot (counter r.F s) U
  (((hU.sup ax).eq_iff (r.matches_one Z)).mpr hx.union)
  (((hU.inf ax).eq_iff (r.matches_zero Z)).mpr hx.inter)
 exact ⟨g,e.symm ▸ hU⟩
private structure Readout (m:Mark Set.univ S h 1) where
 act {t:Rate}:Family F t → primary r.F m.toSpine t
 row {t:Rate}:Family F t → Family F t → secondary r.F m.toSpine t
 has {t:Rate} {M:Family F t}:Eligible m.speed M →
  r.Matches (m.graph M) (plot (binary r.F m.toSpine t) (act M))
 has_row {t:Rate} {M N:Family F t}:Eligible m.speed M → Eligible m.speed N →
  r.Matches (m.pair M N) (plot (ternary r.F m.toSpine t) (row M N))
private lemma readout (m:Mark Set.univ S h 1):Nonempty (Readout r m):=by
 classical
 have e (t) (M:Family F t) (p:Eligible m.speed M):=
  exists_match_plot r (m.over_graph p) (m.finite_graph p)
 have d (t) (M N:Family F t) (p:Eligible m.speed M) (q:Eligible m.speed N):=
  exists_match_plot r (m.over_pair p q) (m.finite_pair p q)
 exact ⟨⟨fun {t} M => if p:Eligible m.speed M then (e t M p).choose else 0,
  fun {t} M N => if p:Eligible m.speed M∧Eligible m.speed N then (d t M N p.1 p.2).choose else 0,
  fun p => by rw [dite_eq_left p]; exact (e _ _ p).choose_spec,
  fun p q => by rw [dite_eq_left ⟨p,q⟩]; exact (d _ _ _ p q).choose_spec⟩⟩
namespace Readout
variable {r} {m:Mark Set.univ S h 1}
 (q:Readout r m) {t:Rate} {M N:Family F t} {a:ℕ → F}
private lemma linked:Linked m.speed (@q.act t) (@q.row t):=by
 intro M N L p j hm hn hl e
 exact ((q.has_row hm hn).carry_iff (q.has hl) _).mp (m.carry hm hn hl e)
private lemma compatible (t:Rate) (ha:Tag m.speed a):
  q.act (times t a) =
   byScalar (scalarOf (baseUnit r.F m.toSpine) (q.act (times 1 a)))
    (α r.F m.toSpine t):=by
 apply plot_injective (binary r.F m.toSpine t)
 rw [← plot_scalar (binary r.F m.toSpine 1) _ _
  (bridgeCylinder r.F m.toSpine t) (bridge_fst ..) (bridge_snd ..)]
 apply (q.has (ha.times t)).uniq
 rw [m.scalar t ha]
 have h':=((q.has ha).right (m.toSpine.A t)).act (m.toSpine.cylinder t)
 rw [← pushCut_comp] at h'
 exact h'
private lemma price (hm:Eligible m.speed M) (hn:Eligible m.speed N)
  {w:ℝ} (hw:0<w) (l:Lead m.speed a M w) (j:Lead m.speed a N w):
  ((-w:ℝ):WithBot ℝ)≤cutDegree (Mat.row (q.act M) (q.act N)):=by
 rw [← row_standard (binary r.F m.toSpine t) (ternary r.F m.toSpine t),
  ← Linked.pair q.linked hm hn,le_cutDegree]
 have hp:=q.has_row hm hn
 have b:=hp.price (m.price_pair hm hn hw l j)
 rw [wt,Spine.cnt_c] at b
 constructor
 · exact hp.rational.push _
 rw [hp.rational.cutDeg_push_iso]
 norm_num at b
 linarith
private lemma calibrate {v:FPlace F} {w u:ℝ} (ha:Tag m.speed a)
  (d:Deep m.speed a v w) (pos:0<u) (lt:u<w):
  (r.place v u).spec (graph (q.act (times 1 a))) =
   (r.place v u).spec (graph 0):=by
 have hz:Tag m.speed (0:ℕ → F):=by rw [Tag,map_zero]; exact .zero
 have dz:Deep m.speed (0:ℕ → F) v w:=by
  filter_upwards with n
  simpa using (radial_pos n (-w)).le
 have e:=r.spec_eq (q.has ha) (q.has hz) v pos.le
  ((m.calibration (Set.mem_univ v) ha d pos lt).trans
   (m.calibration (Set.mem_univ v) hz dz pos lt).symm)
 let s:=binary r.F m.toSpine 1
 have b:=congrArg (Subobject.push ((r.place v u).redMap (toStd s).hom)) e
 rw [Depth.spec_push_mono _ _ (saturated_image_of_epi _) (q.has ha).rational,
  Depth.spec_push_mono _ _ (saturated_image_of_epi _) (q.has hz).rational,
  plot_toStd,plot_toStd,map_zero,Linked.zero q.linked] at b
 exact b
end Readout
variable {t:Rate}
private lemma tr_times (a:ℕ → F):tr (times t a)=times t a:=by
 funext n
 ext i j
 simp [tr,eq_comm]
private lemma tr_one:tr (1:Family F t)=1:=
 funext fun _ => Matrix.transpose_one
private lemma tr_mul (M N:Family F t):tr (M*N)=tr N*tr M:=
 funext fun _ => Matrix.transpose_mul ..
private lemma Lead.times {σ} {a:ℕ → F} {M:Family F t} {w:ℝ}
  (h:Lead σ a M w):
  Lead σ a (times t a) w:=by
 filter_upwards [h] with n hn
 refine ⟨hn.1,fun v => ⟨(hn.2 v).1,(hn.2 v).2.1,fun i j => ?_⟩⟩
 rw [times_apply]
 split
 · exact le_rfl
 · rw [map_zero]
   exact zero_le_one.trans (hn.2 v).1
variable {r} {m:Mark Set.univ S h 1}
private def Readout.input (q:Readout r m):Input A F where
 place:=r.place
 weight:=r.weight
 separated:=r.coprm
 speed:=m.speed
 obj:=α r.F m.toSpine
 neutral _:=r.neutral' _
 rank t:=(r.mass_obj _).trans (by simp [wt,m.bare])
 unit:=baseUnit r.F m.toSpine
 act M:=q.act (tr M)
 one:=by intro _; rw [tr_one]; exact Linked.one q.linked
 add hm hn:=Linked.add q.linked hm.tr hn.tr
 mul hm hn:=by rw [tr_mul]; exact Linked.mul q.linked hn.tr hm.tr
 congr hm e:=Linked.congr q.linked hm.tr (e.mono fun _ => congrArg Matrix.transpose)
 compatible t _ ha:=by
  rw [tr_times,tr_times]
  exact q.compatible t ha
 price hm ha ht lead:=by
  rw [tr_times]
  exact q.price (ha.times _) hm.tr ht lead.times lead.tr
 calibration ha d pos lt _:=by
  rw [tr_times]
  exact (q.calibrate ha d pos lt).le
variable (r)
lemma from_marks (m:Markable Set.univ S h):
  ∃ d, Data d F ∧ ∀ (v : FPlace F) ⦃s : ℝ⦄, 0 ≤ s →
   d (s•(P2.Cell.place F (.finite v)).pole)=r.place v s:=by
 obtain ⟨m⟩:=m (show (0:ℝ)<1 from zero_lt_one)
 obtain ⟨q⟩:=readout r m
 exact q.input.exists_fits
end BSD.H.Mat
end CurveBSD
end
namespace CurveBSD.BSD.H.Restrict.Prob.Drum
open ProbabilityTheory MeasureTheory Real Set
variable {n m:ℕ}
variable (d:Drum n m)
def pay (w:State m) (p:Tape n m):=
 (d.loud (active w p)).real (d.event w p)
lemma pay_nonneg (w p):0≤d.pay w p:=measureReal_nonneg
lemma pay_eq (h:0≤d.info) (w p) (μ:Measure (Room n)) [IsGaussian μ]
  (m : ∀ i,avg μ (coord i)=if i∈active w p then 2*d.drift else 0)
  (c : ∀ i j,cvs μ (coord i) (coord j)=if i=j then 2*d.drift else 0):
  d.pay w p=μ.real (d.event w p):=by
 have e:μ=d.loud (active w p):=
  gaussian_ext_coord
   (fun i => by rw [m,d.loud_avg h])
   (fun i j => by rw [c,d.loud_cov,d.base_cov h])
 rw [e,pay]
private lemma loud_past (h:0≤d.info) {t A} (ha:Heard t A)
  (s u:Finset (Fin n)) (e : ∀ i∈span t,i∈s ↔ i∈u):
  (d.loud s).real A=(d.loud u).real A:=by
 have agree:Share (d.loud s) (d.loud u) (span t:Set _):=
  ⟨fun i hi => by simp [d.loud_avg h,e i hi],
   fun i _ j _ => by rw [d.loud_cov,d.loud_cov]⟩
 exact congrArg ENNReal.toReal (agree.measure_eq ha.meas ha.dep)
private lemma sum_none (h:0≤d.info):
  d.base.real (d.finish none) ≤ ∑ p,d.pay none p:=by
 simp_rw [pay,active_none,d.loud_empty h]
 exact (measureReal_mono (d.finish_cover none)).trans (measureReal_iUnion_fintype_le _)
variable {ι:Type} [Fintype ι] {r:Round ι}
namespace Ready
variable {d} {s:Stage r} (h:d.Ready s)
include h
lemma all_rejected:
  1-exp (-(r.N:ℝ)) ≤ ∑ p,d.pay none p:=
 (h.offer_rate m le_rfl).trans (d.sum_none h.nonneg)
private lemma local_law (j k a b):
  (d.loud (span a)ᶜ).real (d.result j k a b) =
   (d.loud (run a b)).real (d.result j k a b):=
 d.loud_past h.nonneg (d.heard_result ..) _ _ fun i hi => by simp [run,hi]
private lemma drop_bound (j a b):
  (d.loud (span a)ᶜ).real (d.result j false a b) ≤
   exp (-d.step)*d.base.real (d.result j false a b):=by
 rw [h.local_law]
 refine real_shift_le _ _ (d.heard_result ..).meas (fun x hx => ?_)
 rw [d.expense h.nonneg]
 exact hx.2.2.2.2
omit h in
private lemma disj (d:Drum n m) (j k a):
  Pairwise (Function.onFun Disjoint (d.result j k a)):=
 fun _ _ ne => disjoint_left.mpr fun _ hx hy => ne (unique_end hx.2 hy.2)
private lemma drop_sum (j a):
  (d.loud (span a)ᶜ).real (⋃ b,d.result j false a b) ≤
   exp (-d.step)*d.base.real (d.offer j a):=by
 refine (measureReal_iUnion_fintype_le _).trans
  ((Finset.sum_le_sum fun b _ => h.drop_bound j a b).trans ?_)
 rw [← Finset.mul_sum,
  ← measureReal_iUnion_fintype (disj ..) (fun _ => (d.heard_result ..).meas)]
 exact mul_le_mul_of_nonneg_left (measureReal_mono (iUnion_subset fun _ => inter_subset_left))
  (exp_pos _).le
private lemma keep (j a):
  (1-exp (-d.step))*d.base.real (d.offer j a)-exp (-(r.N:ℝ)) ≤
   ∑ b,(d.loud (span a)ᶜ).real (d.result j true a b):=by
 have e:(d.loud (span a)ᶜ).real (d.offer j a)=d.base.real (d.offer j a):=by
  rw [← d.loud_empty h.nonneg]
  exact d.loud_past h.nonneg (d.heard_offer j a) _ _ fun _ hi => by simp [hi]
 have cover:=h.result_cover j a
 dsimp only at cover
 rw [e] at cover
 refine le_trans ?_ (measureReal_iUnion_fintype_le _)
 linarith only [cover,h.drop_sum j a]
private lemma pay_total (w:Fin m):
  ∑ a, ∑ b,(d.loud (span a)ᶜ).real (d.result w true a b) ≤ ∑ p,d.pay (some w) p:=by
 let F:=d.result w true
 let E a b p:=F a b∩d.event (some w) p
 have meas a b p:MeasurableSet (E a b p):=
  (d.heard_result ..).meas.inter (d.meas_event ..)
 let μ p:=d.loud (active (some w) p)
 calc
  _ ≤ ∑ a, ∑ p, ∑ b,(μ p).real (E a b p):=by
   refine Finset.sum_le_sum fun a _ => ?_
   rw [Finset.sum_comm]
   refine Finset.sum_le_sum fun b _ => ?_
   rw [h.local_law]
   calc
    _≤(d.loud (run a b)).real (⋃ p,E a b p):=by
     refine measureReal_mono ?_
     intro x hx
     have hf:x∈d.finish (some w):=mem_iUnion₂.mpr ⟨a,b,hx⟩
     obtain ⟨p,hp⟩:=mem_iUnion.mp (d.finish_cover _ hf)
     exact mem_iUnion.mpr ⟨p,hx,hp⟩
    _≤_:=(measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun p _ => by
     rcases (E a b p).eq_empty_or_nonempty with z|⟨x,hx⟩
     · simp [z]
     · rw [← d.active_run hx.1 hx.2])
  _≤_:=by
   rw [Finset.sum_comm]
   refine Finset.sum_le_sum fun p _ => ?_
   have eq a : ∑ b,(μ p).real (E a b p)=(μ p).real (⋃ b,E a b p):=
    (measureReal_iUnion_fintype (fun _ _ ne =>
     Disjoint.mono inter_subset_left inter_subset_left (disj _ _ _ _ ne))
      (fun b => meas a b p)).symm
   simp_rw [eq]
   rw [← measureReal_iUnion_fintype]
   · exact measureReal_mono (iUnion_subset fun _ => iUnion_subset fun _ => inter_subset_right)
   · intro a a' ne
     refine disjoint_left.mpr fun x hx hy => ?_
     obtain ⟨_,hx⟩:=mem_iUnion.mp hx
     obtain ⟨_,hy⟩:=mem_iUnion.mp hy
     exact ne (unique_offer hx.1.1 hy.1.1)
   · exact fun _ => .iUnion fun _ => meas _ _ _
lemma success (w:Fin m):
  r.ε*(1-r.ε)^3 ≤ ∑ p,d.pay (some w) p:=by
 refine le_trans ?_ ((Finset.sum_le_sum fun a _ => h.keep w.val a).trans (h.pay_total w))
 have dis:Pairwise (Function.onFun Disjoint (d.offer w)):=
  fun _ _ ne => disjoint_left.mpr fun _ hx hy => ne (unique_offer hx hy)
 rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
  ← measureReal_iUnion_fintype dis (fun _ => (d.heard_offer ..).meas),
  Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,h.step]
 push_cast
 have e:=r.ε_pos
 have save:r.ε*(1-r.ε)≤1-exp (-r.ε):=by
  calc
   _≤r.ε*exp (-r.ε):=mul_le_mul_of_nonneg_left
    (by linarith only [add_one_le_exp (-r.ε)]) e.le
   _≤_:=by
    rw [exp_neg]
    field_simp
    linarith only [add_one_le_exp r.ε]
 have small:(n+1)*exp (-(r.N:ℝ))≤r.ε^2*(1/2)^2:=by
  refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
  simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]; linarith only [h.ok.steps,h.ok.cliff,h.logn]
 have smaller:exp (-(r.N:ℝ))≤r.ε:=by (refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_; simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]); linarith only [h.ok.steps,h.ok.cliff]
 have f:=r.ε_lt
 calc
  _=r.ε*(1-r.ε)*(1-r.ε)-r.ε^2*(1-r.ε)^2:=by ring
  _≤_:=sub_le_sub
   ((mul_le_mul_of_nonneg_left
    ((sub_le_sub_left smaller _).trans (h.offer_rate w w.isLt.le))
     (mul_nonneg e.le (by linarith))).trans
    (mul_le_mul_of_nonneg_right save measureReal_nonneg))
   (small.trans (by gcongr; linarith only [r.ε_le]))
end Ready
end CurveBSD.BSD.H.Restrict.Prob.Drum
end
