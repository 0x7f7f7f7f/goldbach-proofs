import Conjectures.Goldbach.Bsd386Dispersion.Volume089
import Conjectures.Goldbach.Bsd386Dispersion.Volume090
import Conjectures.Goldbach.Bsd386Dispersion.Volume092
import Mathlib.Order.Interval.Set.Union
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.H.Restrict.Body
open H2 CAT SharedCat P2
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable (A:Body X wt)
def Cheap (f:Score X) (M:ℝ):Prop:=
 A.h (A.point f) ≤ ↑(f.trace*M)
def Similar (f g:Score X) (v:V) (α err:ℝ):Prop:=
 dist (A.R v (scale α (A.point f))) (A.R v (scale α (A.point g))) ≤
  α*err*Real.sqrt (size (⊤:X))
variable {f:Score X}
lemma cheap_mono (hf:0≤f):Monotone (A.Cheap f):=by
 let:=A.cut_complete
 have hn:0≤f.trace:=by
  by_cases h:f.L1
  · simpa using Score.trace_mono (by simp) h hf
  · exact (MeasureTheory.integral_undef h).ge
 intro x y hxy hx
 unfold Cheap at *
 exact hx.trans (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hxy hn))
def effects (jump:V → ℝ):Primary.Effects X V where
 weight:=wt
 weight_nonneg v:=(A.ar.wt_pos v).le
 jump:=jump
 cheap:=A.Cheap
 cheap_mono:=A.cheap_mono
 similar:=A.Similar
variable (jump:V → ℝ)
@[simp] theorem effects_jump:(A.effects jump).jump=jump:=rfl
@[simp] theorem effects_weight:(A.effects jump).weight=wt:=rfl
@[simp] theorem effects_cheap:(A.effects jump).cheap=A.Cheap:=rfl
@[simp] theorem effects_similar:(A.effects jump).similar=A.Similar:=rfl
end CurveBSD.BSD.H.Restrict.Body
section
open Filter
namespace CurveBSD
open Set Filter Topology
namespace BSD.H.Restrict.Microscope.Frame
open SharedCat P2 P2.Score P2.Primary
section
variable {L:Type} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
 {f p:Score L}
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma symmetric (hp:p.Bounded):
  ∃ N:ℝ,0<N∧const (-N)≤p∧p≤const N:=by
 obtain ⟨a,b,h₁,h₂⟩:=hp
 let N:=max 1 (max (-a) b)
 exact ⟨N,zero_lt_one.trans_le (le_max_left ..),
  (const_mono (neg_le.mp ((le_max_left ..).trans (le_max_right ..)))).trans h₁,
  h₂.trans (const_mono ((le_max_right ..).trans (le_max_right ..)))⟩
private lemma size_right (f:Score L) (t):
  Tendsto (fun s => size (f.level s)) (𝓝[>] t) (𝓝 (size (f.strict t))):=
 (continuous_size.tendsto _).comp (f.tendsto_level_right t)
open MeasureTheory
private lemma deg_strict (f p:Score L) (t):
  p.deg (f.strict t) =
   ∫ z,({z:ℝ×ℝ | t<z.1}.indicator Prod.snd z) ∂(f.pair p):=by
 have law:(p.restrict (f.strict t)).law =
   ((f.pair p).restrict {z | t<z.1}).map Prod.snd:=by
  refine ext_real_Ici fun a => ?_
  rw [law_Ici,size_Iic,level_restrict,coe_restrictMap,inf_comm,
   measureReal_def,Measure.map_apply measurable_snd measurableSet_Ici,
   Measure.restrict_apply (measurableSet_Ici.preimage measurable_snd),
   inter_comm]
  have h:=(f.restrict (p.level a)).law_Ioi t
  rw [size_Iic,strict_restrict,coe_restrictMap,law_restrict_level,
   measureReal_def,Measure.map_apply measurable_fst measurableSet_Ioi,
   Measure.restrict_apply (measurableSet_Ioi.preimage measurable_fst)] at h
  exact h.symm
 rw [deg,trace,law,integral_indicator (by measurability),integral_map]
 all_goals fun_prop
private lemma own (f:Score L) (t):
  f.deg (f.strict t) = ∫ x,(Ioi t).indicator id x ∂f.law:=by
 rw [deg_strict,pair_self,integral_map]
 · rfl
 all_goals first | fun_prop | exact (measurable_snd.indicator (by measurability)).aestronglyMeasurable
structure Spike (f:Score L) (x:L) (N ε:ℝ):Prop where
 pos:0<N
 bounded:f.Bounded
 edge:x=f.strict (-N)
 small:2*N*(size x-size (f.level N))≤ε
variable {x:L} {N ε:ℝ}
private def err (N:ℝ) (t:ℝ):=
 (Ioi (-N)).indicator (fun _ => 2*N) t-(Ici N).indicator (fun _ => 2*N) t
private lemma err_mem (μ:Measure ℝ) [IsFiniteMeasure μ]:
  Integrable (err N) μ:=
 ((integrable_const _).indicator measurableSet_Ioi).sub
  ((integrable_const _).indicator measurableSet_Ici)
private lemma Spike.err_le (s:Spike f x N ε):
  ∫ t,err N t ∂f.law≤ε:=by
 unfold err
 rw [integral_sub ((integrable_const _).indicator measurableSet_Ioi)
  ((integrable_const _).indicator measurableSet_Ici),
  integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Ici,
  setIntegral_const,setIntegral_const,
  law_Ioi,law_Ici, ← sub_smul,smul_eq_mul,mul_comm, ← s.edge]
 exact s.small
lemma Spike.penalty (s:Spike f x N ε) (z):
  f.deg z+N*dist z x≤f.deg x+ε:=by
 have hn : -N<N:=(neg_neg_of_pos s.pos).trans s.pos
 let μ:=f.law
 let ν:=(f.restrict z).law
 have h:ν≤μ:=f.law_restrict_le z
 have hm:Integrable (fun t => t) μ:=s.bounded.l1
 let e:=(Ioi (-N)).indicator (fun _ => N)
 let m:=(Ioi (-N)).indicator (@id ℝ)
 have ie:Integrable e μ:=(integrable_const _).indicator measurableSet_Ioi
 have im:Integrable m μ:=hm.indicator measurableSet_Ioi
 have hp (t):
   max (t + N - e t - e t) 0 ≤ m t - e t + err N t := by
  simp only [err,e,m,indicator,mem_Ioi,mem_Ici,id_eq]
  split_ifs <;> apply max_le <;> linarith
 have hi:=(integral_mono
  ((((hm.add (integrable_const N)).sub ie).sub ie).mono_measure h)
  (((im.sub ie).add (err_mem μ (N:=N))).mono_measure h)
  (fun t => (le_max_left ..).trans (hp t))).trans
  (integral_mono_measure h (.of_forall fun t => (le_max_right ..).trans (hp t))
   ((im.sub ie).add (err_mem μ)))
 have ie':=ie.mono_measure h
 have hn':=hm.mono_measure h
 rw [integral_sub' ((hn'.add (integrable_const N)).sub ie') ie',
  integral_sub' (hn'.add (integrable_const N)) ie',
  integral_add' hn' (integrable_const N),
  integral_const,integral_add' (im.sub ie) (err_mem μ),integral_sub' im ie] at hi
 dsimp only [μ,ν,m,e] at hi
 rw [← own,integral_indicator measurableSet_Ioi,
  integral_indicator measurableSet_Ioi,setIntegral_const,setIntegral_const,
  law_univ,law_Ioi,law_Ioi,strict_restrict,
  size_Iic,size_Iic,coe_restrictMap, ← s.edge] at hi
 change f.deg z+size z*N-size (x⊓z)*N-size (x⊓z)*N ≤
  f.deg x-size x*N+_ at hi
 rw [dist_comm,LengthLattice.dist_eq]
 linarith only [hi,s.err_le,congrArg (· * N) (size_inf_add_size_sup x z)]
lemma Spike.cross (s:Spike f x N ε)
  (ha:const (-N)≤p) (hb:p≤const N):
  (p⊔f).trace-(f⊔0).trace≤p.trace-p.deg x+ε:=by
 have hp:p.Bounded:=⟨_,_,ha,hb⟩
 have u:=s.bounded.l1.fst p
 have v:=hp.l1.snd f
 have ie:=(err_mem (N:=N) ((f.pair p).map Prod.fst))
 refine le_trans ?_ (add_le_add le_rfl s.err_le)
 rw [s.edge,deg_strict,sup_comm,zero_eq,trace,trace,trace,
  law_sup,law_sup_const, ← f.pair_fst p, ← f.pair_snd p]
 rw [integral_map (by fun_prop) (by fun_prop),
  integral_map (by fun_prop) (by fun_prop),
  integral_map (by fun_prop) (by fun_prop),
  integral_map (by fun_prop) (by fun_prop),
  integral_map (by fun_prop) ie.aestronglyMeasurable]
 have i₁:Integrable (fun z => max z.1 z.2) (f.pair p):=u.sup v
 have i₂:Integrable (fun z => max z.1 0) (f.pair p):=u.sup (integrable_const _)
 have i₃:=v.indicator (show MeasurableSet {z:ℝ×ℝ | -N<z.1} by measurability)
 have i₄:Integrable (fun z => err N z.1) (f.pair p):=ie.comp_measurable measurable_fst
 rw [← integral_sub i₁ i₂, ← integral_sub' v i₃, ← integral_add (v.sub i₃) i₄]
 refine integral_mono_ae (i₁.sub i₂) ((v.sub i₃).add i₄) ?_
 have hr:=((const_le_iff_ae ..).mp ha).and ((le_const_iff_ae ..).mp hb)
 rw [← f.pair_snd] at hr
 filter_upwards [ae_of_ae_map (by fun_prop) hr] with z hz
 simp only [Pi.sub_apply,err,indicator,Set.mem_ofPred,mem_Ioi,mem_Ici]
 rw [sub_le_iff_le_add]
 split_ifs <;> apply max_le <;>
  linarith [hz.1,hz.2,s.pos,le_max_left z.1 0,le_max_right z.1 0]
end
private lemma spike {L:Type} [CompleteLattice L] [MetricSpace L]
  [LengthLattice L] [CompleteSpace L] {g:Score L}
  (hg:g.Bounded) (t) {N ε} (hN:0<N) (hε:0<ε):
  ∀ᶠ s in 𝓝[>] t,Spike
   (((g.shift (-t)).scale (2*N/(s-t))).shift (-N)) (g.strict t) N ε:=by
 have h:=((size_right g t).const_sub (size (g.strict t))).const_mul (2*N)
 rw [sub_self,mul_zero] at h
 filter_upwards [self_mem_nhdsWithin,h.eventually (ge_mem_nhds hε)] with s hs he
 have hc:0<2*N/(s-t):=div_pos (by positivity) (sub_pos.mpr hs)
 refine ⟨hN,((hg.shift _).scale _).shift _,?_,?_⟩
 · simp [strict_scale _ hc]
 · rw [level_shift,level_scale _ hc,level_shift]
   have heq:(N - -N)/(2*N/(s-t)) - -t=s:=by
    rw [div_div_eq_mul_div]
    field_simp
    ring
   rwa [heq]
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
 [∀ n,LengthLattice (Y n)] [∀ n,CompleteSpace (Y n)]
variable {u:Ultrafilter ℕ} {π:Plate u} {M:Microscope Y π}
 {h : ∀ n,X n → WithTop ℝ}
 {G : ∀ n,Score (X n) → Score (Y n)} {k : ∀ n,Y n → WithTop ℝ}
variable {D:Base u h} {F:M.Frame G k}
 {p f : ∀ n,Score (X n)}
 {x:D.T} {y:F.T} {N ε:ℝ}
lemma Match.spikes (hm:Match D F x y) (hN:0<N) (hε:0<ε):
  ∃ f,Agrees D F f∧Spike (D.record f) x N ε∧Spike (F.record f) y N ε:=by
 obtain ⟨g,t,hg,rfl,rfl⟩:=hm
 obtain ⟨s,hs,h₁,h₂⟩:=(Eventually.and (self_mem_nhdsWithin (s:=Ioi t))
  ((spike (D.bounded hg.uniform) t hN hε).and (spike (F.bounded hg.uniform) t hN hε))).exists
 have hc:0≤2*N/(s-t):=div_nonneg (by positivity) (sub_pos.mpr hs).le
 refine ⟨_,((hg.shift (-t)).scale hc).shift (-N), ?_⟩
 have hu:=hg.uniform
 rw [record_shift _ ((hu.shift _).scale _),record_shift _ ((hu.shift _).scale _),
  record_scale _ (hu.shift _),record_scale _ (hu.shift _),record_shift _ hu,record_shift _ hu]
 exact ⟨h₁,h₂⟩
lemma Match.cross (hm:Match D F x y) (hp:Uniform u p):
  (F.record p⊓0).trace≤(D.record p).trace-(D.record p).deg x:=by
 obtain ⟨N,hN,ha,hb⟩:=symmetric (D.bounded hp)
 refine le_of_forall_pos_le_add fun ε hε => ?_
 obtain ⟨f,hf,s,_⟩:=hm.spikes hN hε
 have h:=Frame.cross D F hp hf.uniform 0
 have he:(F.record f⊔const 0).trace=(D.record f⊔const 0).trace:=by
  simp [trace,law_sup_const,hf.law]
 rw [he,zero_mul,sub_zero, ← zero_eq] at h
 exact (le_sub_iff_add_le.mpr h).trans (s.cross ha hb)
structure Potential (F:M.Frame G k) where
 nonneg : ∀ n y,0≤k n y
 j:F.T → ℝ
 bot:j ⊥=0
 L:ℝ
 lip : ∀ y z,j y-j z≤L*dist y z
namespace Potential
variable (K:Potential F)
lemma bound (y):K.j y≤K.L*size y:=by
 simpa [K.bot,LengthLattice.dist_eq] using K.lip y ⊥
lemma zero (hL:K.L=0) (y):K.j y=0:=by
 refine le_antisymm ?_ ?_
 · simpa [hL] using K.bound y
 · simpa [hL,K.bot] using K.lip ⊥ y
def Master (a r:Score F.T):Prop:=
 ∀ y d,F.Good k y d → ∀ t:ℝ,
  ∃ z e,y⊓r.strict t≤z∧z≤y⊓r.level t∧F.Good k z e ∧
   e-(a.deg z+K.j z)+t*size z ≤
    d-(a.deg y+K.j y)+(r⊓const t).deg y
variable {K} {a r:Score F.T} {d:ℝ}
lemma Master.lower (m:K.Master a r) (hr:r.Bounded)
  (hy:F.Good k y d):
  - r.deg y≤d-(a.deg y+K.j y):=by
 obtain ⟨_,b,_,hb⟩:=hr
 obtain ⟨t,ht⟩:=exists_gt b
 obtain ⟨z,e,_,hz,he,h⟩:=m _ _ hy t
 obtain rfl:z=⊥:=bot_unique
  ((hz.trans inf_le_right).trans (level_bot_of_lt hb ht).le)
 rw [deg_bot,K.bot,size_bot,inf_eq_left.mpr (hb.trans (const_mono ht.le))] at h
 linarith only [h,he.nonneg K.nonneg]
private lemma good_top (F:M.Frame G k):F.Good k ⊤ 0:=
 ⟨⊤,TopHomClass.map_top _,F.sharp.cost⟩
lemma Master.full (m:K.Master a r) (hr:r.Bounded):
  a.trace+K.j ⊤≤r.trace:=by
 have h:=m.lower hr (good_top F)
 rw [deg_top,deg_top] at h
 linarith only [h]
structure Low (K:Potential F) (a:Score F.T) (I:ℝ):Prop where
 le : ∀ z e,F.Good k z e → I≤e-(a.deg z+K.j z)
 attain : ∃ z e,F.Good k z e∧e-(a.deg z+K.j z)≤I
private lemma balance (hr:r.Bounded):
  (r⊓0).trace-r.trace = -(r⊔0).trace:=by
 have h:=trace_sup_add_inf hr.l1 .zero
 rw [trace_zero] at h
 linarith only [h]
lemma Master.low (m:K.Master a r) (hr:r.Bounded)
  (eq:a.trace+K.j ⊤=r.trace):
  K.Low a (-(r⊔0).trace):=by
 constructor
 · intro z e he
   refine le_trans (neg_le_neg ?_) (m.lower hr he)
   have h₁:=deg_mono hr.l1 (hr.l1.sup .zero) le_sup_left z
   have h₂:=deg_sub_le .zero (hr.l1.sup .zero) le_sup_right z
   rw [show (0:Score F.T).deg z=0 by simp [zero_eq],trace_zero] at h₂
   linarith only [h₁,h₂]
 · obtain ⟨z,e,_,_,he,h⟩:=m _ _ (good_top F) 0
   refine ⟨_,_,he,?_⟩
   rw [deg_top,eq,deg_top, ← zero_eq] at h
   rw [← balance hr]
   linarith only [h]
lemma strict (K:Potential F)
  (h : ∀ N ε:ℝ,0<N → 0<ε →
   ∃ a I,K.Low a I∧Spike a y N ε ∧
    I≤d-a.deg y):
  F.Good k y (d+K.j y):=by
 apply Film.Good.closed
 intro ε hε
 let c:=d+K.j y+ε/2
 obtain ⟨N,hN⟩:=exists_gt (max 0 (max K.L (K.L+c/ε)))
 obtain ⟨hp,hL,hb⟩:0<N∧K.L<N∧K.L+c/ε<N:=by simpa using hN
 obtain ⟨a,I,m,s,hs⟩:=h N _ hp (half_pos hε)
 obtain ⟨z,e,he,hw⟩:=m.attain
 have hz:e+(N-K.L)*dist z y≤c:=by
  dsimp [c]
  linarith only [hw,hs,s.penalty z,K.lip z y]
 refine ⟨z,?_,he.mono ((le_add_of_nonneg_right (mul_nonneg
  (sub_nonneg.mpr hL.le) dist_nonneg)).trans hz)⟩
 have hc:c<(N-K.L)*ε:=(div_lt_iff₀ hε).mp (lt_sub_iff_add_lt'.mpr hb)
 exact lt_of_mul_lt_mul_left
  (((le_add_of_nonneg_left (he.nonneg K.nonneg)).trans hz).trans_lt hc)
  (sub_nonneg.mpr hL.le)
end Potential
lemma trace_le (D:Base u h) (F:M.Frame G k) (hp:Uniform u p):
  (F.record p).trace≤(D.record p).trace:=by
 have h:=Frame.cross D F hp hp 0
 rw [sup_idem,zero_mul,sub_zero,← zero_eq] at h
 linarith only [h,Potential.balance (F.bounded hp)]
structure Coupled (J:Potential D) (K:Potential F):Prop where
 top:J.j ⊤=K.j ⊤
 response : ∀ f {A},0≤A → Box f (-A) A →
  ∃ p,Uniform u p ∧
   (D.record p).trace≤(D.record f).trace+J.j ⊤ ∧
   J.Master (D.record f) (D.record p) ∧
   K.Master (F.record f) (F.record p)
namespace Coupled
variable {J:Potential D} {K:Potential F}
lemma respond (c:Coupled J K) (hf:Uniform u f):
  ∃ p,Uniform u p ∧
   (D.record p).trace≤(D.record f).trace+J.j ⊤ ∧
   J.Master (D.record f) (D.record p) ∧
   K.Master (F.record f) (F.record p):=by
 obtain ⟨g,A,he,hA,hg⟩:=uniform_patch hf
 rw [D.record_congr he,F.record_congr he]
 exact c.response g hA hg
lemma compare (c:Coupled J K) (hf:Agrees D F f) (hm:Match D F x y):
  ∃ I I',J.Low (D.record f) I∧K.Low (F.record f) I'∧I≤I' ∧
   ∀ d,D.Good h x d → I'≤d-((D.record f).deg x+J.j x):=by
 obtain ⟨p,hp,ht,m,m'⟩:=c.respond hf.uniform
 have b:=D.bounded hp
 have b':=F.bounded hp
 have eq:(D.record f).trace+J.j ⊤=(F.record f).trace+K.j ⊤:=
  congrArg₂ (· + ·) hf.trace c.top
 have e:=trace_le D F hp
 have e':=m'.full b'
 have same:=le_antisymm e ((ht.trans eq.le).trans e')
 refine ⟨_,_,m.low b (le_antisymm (m.full b) ht),
  m'.low b' (le_antisymm e' (e.trans (ht.trans eq.le))), ?_,?_⟩
 · exact neg_le_neg (call_le D F hp 0)
 · intro d hx
   refine le_trans ?_ (m.lower b hx)
   rw [← Potential.balance b',same]
   linarith only [hm.cross hp]
lemma adjusted (c:Coupled J K) (hm:Match D F x y) (d):
  D.Good h x (d+J.j x) ↔ F.Good k y (d+K.j y):=by
 constructor
 · intro hx
   apply K.strict
   intro N ε hN hε
   obtain ⟨f,hf,s,t⟩:=hm.spikes hN hε
   obtain ⟨I,I',m,m',le,le'⟩:=c.compare hf hm
   refine ⟨_,_,m',t,?_⟩
   have he:(D.record f).deg x=(F.record f).deg y:=by
    rw [s.edge,t.edge,own,own,hf.law]
   linarith only [he,le' _ hx]
 · intro hy
   apply J.strict
   intro N ε hN hε
   obtain ⟨f,hf,s,t⟩:=hm.spikes hN hε
   obtain ⟨I,I',m,m',le,le'⟩:=c.compare hf hm
   refine ⟨_,_,m,s,?_⟩
   have he:(D.record f).deg x=(F.record f).deg y:=by
    rw [s.edge,t.edge,own,own,hf.law]
   linarith only [he,le,m'.le _ _ hy]
end Coupled
def Heights (D:Base u h) (F:M.Frame G k):Prop:=
 ∀ x y,Match D F x y → ∀ d,D.Good h x d ↔ F.Good k y d
namespace Coupled
variable {J:Potential D} {K:Potential F}
lemma heights (c:Coupled J K) (hJ:J.L=0) (hK:K.L=0):Heights D F:=by
 intro x y hm d
 simpa [J.zero hJ,K.zero hK] using c.adjusted hm d
private lemma unique_shift {P:ℝ → Prop} {a b}
  (hp : ∀ d,P (d+a) ↔ P (d+b)) (hne : ∃ d,P d)
  (hb : ∀ d,P d → 0≤d):a=b:=by
 let s:=Set.ofPred P
 have h:BddBelow s:=⟨0,fun d => hb d⟩
 have h₁ : sInf s + a - b ≤ sInf s := by
  refine le_csInf hne fun d hd => ?_
  have hp':P ((d-a)+b):=(hp _).mp (by rwa [sub_add_cancel])
  linarith only [csInf_le h hp']
 have h₂ : sInf s + b - a ≤ sInf s := by
  refine le_csInf hne fun d hd => ?_
  have hp':P ((d-b)+a):=(hp _).mpr (by rwa [sub_add_cancel])
  linarith only [csInf_le h hp']
 linarith only [h₁,h₂]
lemma charge (c:Coupled J K) (ht:Heights D F) (hm:Match D F x y) {d}
  (hx:D.Good h x d):J.j x=K.j y:=
 unique_shift (fun _ => (c.adjusted hm _).trans (ht _ _ hm _).symm)
  ⟨d,hx⟩ (fun _ hd => hd.nonneg J.nonneg)
end Coupled
end BSD.H.Restrict.Microscope.Frame
end CurveBSD
end
namespace CurveBSD.BSD.H.Restrict
open Prob Geo P2 SharedCat
open scoped BigOperators
namespace Geo.Game
variable {k:ℕ} (g:Game k)
def tally (b:Fin k):ℝ := ∑ t,(g.count ⟨b,t⟩:ℝ)
def block (c:g.Candidate):Fin k:=c.1.1
private lemma sum_lex {I:Type} {α:I → Type} [Fintype I] [∀ i,Fintype (α i)]
  (f:Lex (Σ i,α i) → ℝ):
  ∑ x,f x = ∑ i, ∑ a,f ⟨i,a⟩:=by
 rw [← Equiv.sum_comp toLex f,Fintype.sum_sigma]
 rfl
lemma sum_block (f:Fin k → ℝ):
  ∑ c,f (g.block c) = ∑ b,g.tally b*f b:=by
 rw [sum_lex,sum_lex]
 simp [block,Bid,tally,Finset.sum_mul]
lemma count_block (b:Fin k):
  ∑ c,(if g.block c=b then (1:ℝ) else 0)=g.tally b:=by
 simpa using g.sum_block (fun x => if x=b then 1 else 0)
lemma candidates:
  (Fintype.card g.Candidate:ℝ) = ∑ b,g.tally b:=by
 simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using g.sum_block (fun _ => 1)
end Geo.Game
variable {ι:Type} [Fintype ι] {r:Round ι} {s:Stage r}
lemma Round.D_eq_card_axes (r:Round ι):r.D=Fintype.card (WithBot ι):=by
 change _=Fintype.card (Option ι)
 simp [D,Nat.card_eq_fintype_card]
variable [LinearOrder ι] {X:Type} [CompleteLattice X]
namespace Geo.Issue
variable (u:Issue s.race X)
def groups (m:u.Field):WithBot ι → r.Bin:=fun i => (u.g i).block (m i)
private lemma sum_groups (f:(WithBot ι → r.Bin) → ℝ):
  ∑ m:u.Field,f (u.groups m) =
   ∑ b,(∏ i,(u.g i).tally (b i))*f b:=by
 have count b : ∑ m:u.Field,(if u.groups m=b then (1:ℝ) else 0) =
   ∏ i,(u.g i).tally (b i):=by
  let b':WithBot ι → Fin s.race.k:=b
  change _ = ∏ i,(u.g i).tally (b' i)
  simp_rw [← Game.count_block]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.prod_boole]
  split <;> split
  · rfl
  · rename_i h e
    exact (e fun i _ => congrFun h i).elim
  · rename_i h e
    exact (h (funext fun i => e i (Finset.mem_univ i))).elim
  · rfl
 simp_rw [← count,Finset.sum_mul]
 rw [Finset.sum_comm]
 simp
variable [MetricSpace X] [LengthLattice X] [CompleteSpace X] {u}
lemma Active.tag_bound (h:u.Active) (hr:r.Ok) (hs:r.slack≤1/2):
  s.q*(Fintype.card u.Tag:ℝ)≤r.M*(2*(r.k:ℝ))^r.D*s.advance:=by
 obtain ⟨_,_,h⟩:=h
 have cand (i:WithBot ι):
   (Fintype.card (u.g i).Candidate:ℝ)≤2*r.k*s.K i:=by
  rw [Game.candidates]
  calc
   _ ≤ ∑ _b:Fin s.race.k,2*s.K i:=Finset.sum_le_sum fun b _ => by
    have hh:(u.g i).tally b-s.K i≤r.slack*s.K i:=
     (abs_le.mp ((h.ready i).block_rate b)).2
    nlinarith only [hh,hs,hr.K_pos s i]
   _=_:=by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show s.race.k=r.k from rfl]
    ring
 have pool:(Fintype.card u.Field:ℝ)≤(2*r.k)^r.D * ∏ i,s.K i:=by
  rw [Fintype.card_pi,Nat.cast_prod]
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => cand i)) ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,r.D_eq_card_axes]
 rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,
  Nat.cast_mul,Stage.advance]
 rw [← mul_assoc]
 have k : s.q * r.k ≤ s.prize := by
  rw [Stage.prize,mul_comm]
  exact mul_le_mul_of_nonneg_left (hr.q_le_purse s) (by positivity)
 exact le_trans (mul_le_mul k (mul_le_mul_of_nonneg_left pool (by positivity)) (by positivity)
  (hr.prize_pos s).le) (le_of_eq (by ring))
private lemma groups_lb (h:u.Active) (hr:r.Ok) (hs:r.slack≤1/2)
  (f:(WithBot ι → r.Bin) → ℝ) (hf : ∀ b,0≤f b):
  ((1-r.slack)^r.D * ∏ i,s.K i)*(𝔼 b,f b) ≤
   r.ε^r.D * ∑ m:u.Field,f (u.groups m):=by
 obtain ⟨_,_,h⟩:=h
 have low (b:WithBot ι → r.Bin):
   (1-r.slack)^r.D*(∏ i,s.K i) ≤ ∏ i,(u.g i).tally (b i):=by
  have hd:0≤1-r.slack:=by linarith only [hs]
  rw [r.D_eq_card_axes, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg hd (hr.K_pos s i).le) (fun i _ => ?_)
  have hh : -(r.slack*s.K i)≤(u.g i).tally (b i)-s.K i:=
   (abs_le.mp ((h.ready i).block_rate (b i))).1
  linarith only [hh]
 rw [u.sum_groups,Finset.expect_eq_sum_div_card,Finset.card_univ,
  Fintype.card_fun,Fintype.card_fin,Nat.cast_pow, ← r.D_eq_card_axes,
  div_eq_inv_mul, ← inv_pow, ← one_div (r.k:ℝ), ← Round.ε,mul_left_comm]
 refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg r.ε_pos.le _)
 rw [Finset.mul_sum]
 exact Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right (low b) (hf b))
private lemma tags_lb (h:u.Active) (hr:r.Ok) (hs:r.slack≤1/2)
  (f:r.Bin → (WithBot ι → r.Bin) → ℝ) (hf : ∀ j b,0≤f j b):
  (1-r.slack)^(2*r.D+1)*s.advance*(𝔼 j,𝔼 b,f j b) ≤
   ∑ t:u.Tag,((1-r.slack)*r.ε)^r.D*s.net t.2.1*f t.1 (u.groups t.2.2):=by
 let d:=1-r.slack
 have hd:0≤d:=by unfold d; linarith only [hs]
 let A:=d^r.D * ∏ i,s.K i
 let Z:=d^r.D*((d*s.purse)*A)
 have eq:d^(2*r.D+1)*s.advance=Z*Fintype.card r.Bin:=by
  rw [Stage.advance,Stage.prize,Fintype.card_fin]
  unfold Z A
  ring
 rw [eq,mul_assoc,Fintype.card_mul_expect,Finset.mul_sum,Fintype.sum_prod_type]
 refine Finset.sum_le_sum fun j _ => ?_
 simp only [Fintype.sum_prod_type,← Finset.mul_sum]
 rw [← Finset.sum_mul,← Finset.mul_sum]
 let S := ∑ m:u.Field,f j (u.groups m)
 calc
  _=d^r.D*((d*s.purse)*(A*(𝔼 b,f j b))):=by unfold Z; ring
  _≤d^r.D*((∑ c,s.net c)*(r.ε^r.D*S)):=by
   apply mul_le_mul_of_nonneg_left _ (pow_nonneg hd _)
   refine mul_le_mul (s.sum_net hr) (groups_lb h hr hs (f j) (hf j)) ?_
    (Finset.sum_nonneg (fun _ _ => s.net_nonneg _))
   exact mul_nonneg
    (mul_nonneg (pow_nonneg hd _) (Finset.prod_nonneg (fun i _ => (hr.K_pos s i).le)))
    (Finset.expect_nonneg (fun b _ => hf j b))
  _=(d*r.ε)^r.D*(∑ c,s.net c)*S:=by rw [mul_pow]; ring
end Geo.Issue
namespace Prob.Playlist
variable [MetricSpace X] [LengthLattice X] [CompleteSpace X] {u:Issue s.race X}
 {n:ℕ} {L:Type} [Fintype L] {p:Playlist u n L}
lemma Rich.lower (hp:p.Rich) (h:u.Active) (hr:r.Ok) (hs:r.slack≤1/2)
  (f:r.Bin → (WithBot ι → r.Bin) → ℝ) (hf : ∀ j b,0≤f j b):
  (1-r.slack)^(2*r.D+1)*s.advance*(𝔼 j,𝔼 b,f j b) ≤
   ∑ l,p.price l*f (p.queue l).bin (u.groups (p.queue l).won):=by
 classical
 refine (Issue.tags_lb h hr hs f hf).trans ?_
 rw [← Finset.sum_fiberwise _ (fun l => (p.queue l).tag)
  (fun l => p.price l*f (p.queue l).bin (u.groups (p.queue l).won))]
 refine Finset.sum_le_sum fun t _ => ?_
 refine (mul_le_mul_of_nonneg_right (hp t) (hf _ _)).trans ?_
 rw [Finset.sum_mul]
 refine Finset.sum_le_sum fun l hl => ?_
 rw [← (Finset.mem_filter.mp hl).2]
private lemma ration {A:Type} [Fintype A] [Nonempty A]
  {price:L → ℝ} {B:ℝ} (hp : ∀ l,0≤price l) (hb:0<B)
  (group:L → A)
  (enough : ∀ f:A → ℝ,(∀ a,0≤f a) → B*(𝔼 a,f a) ≤ ∑ l,price l*f (group l)):
  ∃ w:L → ℝ,(∀ l,0≤w l)∧(∀ l,B*w l≤price l) ∧
   ∀ f:A → ℝ, ∑ l,w l*f (group l)=𝔼 a,f a:=by
 classical
 let bank a:=(∑ l with group l=a,price l)*Fintype.card A
 have cp:(0:ℝ)<Fintype.card A:=by positivity
 have low a:B≤bank a:=by
  have h:=enough (fun x => if x=a then 1 else 0) (by intro; split <;> norm_num)
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,mul_div_assoc',div_le_iff₀ cp] at h
  simpa [bank,Finset.sum_filter] using h
 have pos a:0<bank a:=hb.trans_le (low a)
 refine ⟨fun l => price l/bank (group l),fun l => div_nonneg (hp _) (pos _).le,
  fun l => ?_,fun f => ?_⟩
 · rw [← mul_div_assoc,div_le_iff₀ (pos _),mul_comm B]
   exact mul_le_mul_of_nonneg_left (low _) (hp _)
 · rw [← Finset.sum_fiberwise _ group,Finset.expect_eq_sum_div_card,Finset.card_univ,Finset.sum_div]
   refine Finset.sum_congr rfl fun a _ => ?_
   trans ∑ l with group l=a,price l/bank a*f a
   · exact Finset.sum_congr rfl fun l hl => by simp only [(Finset.mem_filter.mp hl).2]
   · rw [← Finset.sum_mul, ← Finset.sum_div]
     have:=pos a
     field_simp
     unfold bank
     ring
lemma Rich.balance [NeZero n] (hp:p.Rich) (h:u.Active) (hr:r.Ok) (hs:r.slack≤1/2)
  {z:Score X} {credit:r.Bin → (WithBot ι → r.Bin) → ℝ} (hc:u.Credit z credit):
  ∃ (w:L → ℝ) (e:u.Seed),
   (∀ l,0≤w l)∧(∑ l,w l)=1 ∧
   (∀ l,(1-r.slack)^(2*r.D+1)*s.advance*w l≤p.price l) ∧
   (∀ f:r.Bin → (WithBot ι → r.Bin) → ℝ,
    ∑ l,w l*f (p.queue l).bin (u.groups (p.queue l).won)=𝔼 j,𝔼 b,f j b) ∧
   ∑ l,w l*(p.queue l).Q e z≤𝔼 j,𝔼 b,credit j b:=by
 have pos:0<(1-r.slack)^(2*r.D+1)*s.advance:=
  mul_pos (pow_pos (by linarith only [hs]) _) (hr.advance_pos s)
 obtain ⟨w,nn,cost,law⟩:=ration p.nonneg pos
  (fun l => ((p.queue l).bin,u.groups (p.queue l).won)) (fun f hf => by
   rw [← Finset.univ_product_univ,Finset.expect_product]
   exact hp.lower h hr hs (fun j b => f (j,b)) (fun _ _ => hf _))
 have flat (f:r.Bin → (WithBot ι → r.Bin) → ℝ):
   ∑ l,w l*f (p.queue l).bin (u.groups (p.queue l).won)=𝔼 j,𝔼 b,f j b:=by
  rw [← Finset.expect_product',Finset.univ_product_univ]
  exact law (fun i => f i.1 i.2)
 have avg:(𝔼 e, ∑ l,w l*(p.queue l).Q e z)≤𝔼 j,𝔼 b,credit j b:=by
  rw [← flat,Finset.expect_sum_comm]
  simp only [← Finset.mul_expect]
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((p.queue l).Q_credit hc) (nn l)
 obtain ⟨e,_,he⟩:=Finset.exists_le_of_expect_le Finset.univ_nonempty avg
 refine ⟨w,e,nn,?_,cost,flat,he⟩
 simpa only [mul_one,Fintype.expect_const] using law (fun _ => 1)
end Prob.Playlist
end CurveBSD.BSD.H.Restrict
end
namespace CurveBSD.BSD.H.Restrict.Round.Ok.Stunts
noncomputable section
open Prob P2 SharedCat Primary Real MeasureTheory ProbabilityTheory Set
variable {ι:Type} [Fintype ι] {r:Round ι}
section Stunt
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
 [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
 (μ:Measure E) [IsGaussian μ]
variable (hr:r.Ok) (s:Stage r)
include hr
private lemma tiny {z:ℝ} (hz : |z| ≤ log r.L):
  exp (-(s.T*s.cut z - s.T^2/2 + 102*log s.T)) ≤ s.τ := by
 rw [Stage.τ,Stage.q]
 have:=hr.T_pos s
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
 rw [hr.T_mul_cut]
 linarith only [abs_le.mp hz,hr.climb s,hr.steps]
variable (X:StrongDual ℝ E) (mx:avg μ X=0) (vx:cvs μ X X=1)
include mx vx
private lemma stunt (Y:StrongDual ℝ E) (my:avg μ Y=0)
  {g b:ℝ} (hg:1≤g)
  (hb:102*log s.T≤g*(b-s.T*cvs μ X Y)-g^2*cvs μ Y Y/2)
  {z:ℝ} (hz : |z| ≤ log r.L):
  μ.real ({x | s.cut z ≤ X x} ∩ {x | b ≤ Y x}) ≤ s.τ ∧
  ∀ (f:E → ℝ) (C:ℝ),0≤C → (∀ x,f x≤C+exp (g*(Y x-b))) →
   (∫ x in {x | s.cut z≤X x},f x ∂μ) ≤
    C*μ.real {x | s.cut z≤X x}+s.τ:=by
 let L:=s.T•X+g•Y
 let q:=s.T*s.cut z-s.T^2/2+102*log s.T
 have bound (x:E) (h:s.cut z≤X x):
   q+g*(Y x-b)≤L x-cg μ L:=by
  simp [L,q,cg_add]
  simp [cg,mx,vx,my]
  have ht:=hr.T_pos s
  linear_combination hb+s.T*h
 let A:={x | s.cut z≤X x}
 have ma:MeasurableSet A:=X.continuous.measurable measurableSet_Ici
 constructor
 · refine le_trans ?_ (tiny hr s hz)
   apply chernoff μ L (ma.inter (Y.continuous.measurable measurableSet_Ici))
   intro x hx
   refine le_trans ?_ (bound x hx.1)
   exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.mpr hx.2))
 · intro f C hC hf
   refine le_trans ?_ (add_le_add le_rfl (tiny hr s hz))
   by_cases hi:Integrable f (μ.restrict A)
   · calc
      _≤C*μ.real A+exp (-q)*(Prob.shift μ L).real A:=by
       rw [mul_comm C, ← smul_eq_mul, ←setIntegral_const,
        real_shift μ L ma,← integral_const_mul,
        ←integral_add (integrable_const _) ((integrable_density μ L).const_mul _).integrableOn]
       refine setIntegral_mono_on hi
        ((integrable_const _).add ((integrable_density μ L).const_mul _)).integrableOn ma ?_
       intro x hx
       rw [←exp_add]
       refine (hf x).trans ?_
       gcongr
       linarith only [bound x hx]
      _≤_:=add_le_add le_rfl (mul_le_of_le_one_right (exp_pos _).le measureReal_le_one)
   · rw [integral_undef hi]
     positivity
private lemma intensity {z:ℝ} (hz : |z| ≤ log r.L):
  (∫ x in {x | s.cut z≤X x},X x ∂μ)/s.T ≤
   (1+1/(r.N:ℝ))*μ.real {x | s.cut z≤X x}+s.τ:=by
 have ht:=hr.T_pos s
 let b:=1+1/(r.N:ℝ)
 let Y:=s.T⁻¹•X
 have gain : 102*log s.T ≤ s.T*(b - s.T*cvs μ X Y) - s.T^2*cvs μ Y Y/2 := calc
  _≤(r.N:ℝ)-1/2:=by linarith only [hr.cliff,hr.steps,hr.T_log s]
  _ ≤ s.T * (1/(r.N:ℝ)) - 1/2 := by
   gcongr
   have:=hr.N_pos
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
   linarith only [hr.steps,hr.climb s]
  _=_:=by
   simp [Y,vx,b]
   field_simp
   ring
 rw [div_eq_inv_mul, ← integral_const_mul]
 refine (stunt μ hr s X mx vx Y (by simp [Y,mx]) (hr.T_one s) gain hz).2 Y b (by unfold b; positivity) ?_
 intro x
 rcases le_total (Y x) b with h|h
 · exact h.trans (le_add_of_nonneg_right (exp_pos _).le)
 · rw [← sub_le_iff_le_add']
   refine le_trans ?_ (add_one_le_exp _)
   nlinarith only [h,hr.T_one s]
private lemma predict (Y:StrongDual ℝ E) (my:avg μ Y=0)
  (hy:cvs μ Y Y≤(r.N/s.Λ)^2) (p:ℝ) (hp:s.T*cvs μ X Y=p)
  {z:ℝ} (hz : |z| ≤ log r.L):
  μ.real ({x | s.cut z ≤ X x} ∩ {x | p + r.tol ≤ Y x}) ≤ s.τ ∧
  (∫ x in {x | s.cut z≤X x},(max (Y x-p) 0)^2 ∂μ) ≤
   s.τ+r.tol*μ.real {x | s.cut z≤X x}:=by
 have gg:(2:ℝ)≤(r.N:ℝ)^3:=hr.big_N.trans (le_self_pow₀ hr.one_le_N (by decide))
 suffices gain:102*log s.T≤(r.N:ℝ)^3*(p+r.tol-s.T*cvs μ X Y) -
   ((r.N:ℝ)^3)^2*cvs μ Y Y/2 by
  obtain ⟨tail,int⟩:=stunt μ hr s X mx vx Y my (by linarith only [gg]) gain hz
  have tol:0≤r.tol:=by rw [Round.tol]; positivity
  have one:r.tol≤1:=by rw [Round.tol]; exact div_le_self (by norm_num) (one_le_pow₀ hr.one_le_N)
  refine ⟨tail, ?_⟩
  rw [add_comm]
  refine int _ _ tol ?_
  intro x
  rcases le_total (Y x) (p+r.tol) with h|h
  · refine le_trans (b:=r.tol^2) ?_ ?_
    · gcongr; exact max_le (by linarith only [h]) tol
    · exact (pow_le_of_le_one tol one (by decide)).trans (le_add_of_nonneg_right (exp_pos _).le)
  · refine le_trans ?_ (le_add_of_nonneg_left tol)
    calc
     _≤exp (Y x-(p+r.tol))^2:=by
      gcongr
      exact max_le (le_trans (by linarith only [one]) (add_one_le_exp _)) (exp_pos _).le
     _≤_:=by
      rw [←exp_nat_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast gg) (sub_nonneg.mpr h))
 have hn:=hr.N_pos
 have d:(r.N:ℝ)^3*(p+r.tol-s.T*cvs μ X Y)=r.N:=by
  rw [hp,add_sub_cancel_left,Round.tol]; field_simp
 have e:((r.N:ℝ)^3)^2*cvs μ Y Y≤1:=by
  refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_
  have:=(hr.Λ_pos s)
  refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
  simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
  linarith only [hr.steps,hr.climb_Λ s]
 linarith only [d,e,hr.cliff,hr.T_log s,hr.steps]
private lemma recover (Z:StrongDual ℝ E)
  (mz:avg μ Z=0) (vz:cvs μ Z Z=1) (hc:1-r.spacing≤cvs μ X Z)
  {z:ℝ} (hz : |z| ≤ log r.L):
  μ.real ({x | s.cut z + r.δ^2 / s.T ≤ X x} ∩ {x | Z x < s.cut z}) ≤ s.τ := by
 have ht:=hr.T_pos s
 have hl:=hr.L_pos
 let b:=r.δ^2/s.T
 let g:=2*s.T*r.L^6
 have hg:1≤g:=one_le_mul_of_one_le_of_one_le
  (one_le_mul_of_one_le_of_one_le (by norm_num) (hr.T_one s)) (one_le_pow₀ hr.one_le_L)
 have hc':cvs μ X (X-Z)≤1/(s.T^2*r.L^12):=by
  rw [map_sub,vx]
  exact le_trans (by linarith only [hc]) (hr.spacing_fine s)
 have loss:g^2*cvs μ X (X-Z)≤4:=calc
  _≤g^2*(1/(s.T^2*r.L^12)):=by gcongr
  _=4:=by dsimp [g]; field_simp; ring
 have inc:g*(s.T*cvs μ X (X-Z))≤2:=calc
  _≤g*(s.T*(1/(s.T^2*r.L^12))):=by dsimp [g]; gcongr
  _=2/r.L^6:=by dsimp [g]; field_simp
  _≤2:=div_le_self (by norm_num) (one_le_pow₀ hr.one_le_L)
 have gain:g*b=2*r.L^4:=by
  dsimp only [g,b]
  rw [Round.δ]
  field_simp
 have vxz:cvs μ (X-Z) (X-Z)=2*cvs μ X (X-Z):=by
  simp only [map_sub,sub_apply,vx,vz,cvs_comm μ Z X]
  ring
 have hb:102*log s.T≤g*(b-s.T*cvs μ X (X-Z))-g^2*cvs μ (X-Z) (X-Z)/2:=by
  rw [vxz]
  have h:=pow_le_pow_left₀ (by norm_num) hr.hundred_le 2
  have h':=mul_le_mul_of_nonneg_right h (sq_nonneg r.L)
  linarith only [h,h',gain,inc,loss,hr.T_log s]
 refine le_trans ?_ (stunt μ hr s X mx vx _ (by simp [mx,mz]) hg hb hz).1
 refine measureReal_mono ?_
 intro x hx
 have hy:s.cut z+b≤X x:=hx.1
 have hz:Z x<s.cut z:=hx.2
 have:0≤b:=by dsimp [b]; positivity
 change s.cut z≤X x∧b≤X x-Z x
 constructor <;> linarith only [hy,hz,this]
end Stunt
variable {X Y:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
 [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {G:Score X → Score Y}
private def res (s:Stage r):ℝ:=(√r.W*s.σ)⁻¹
section Pair
variable (hr:r.Ok) (s:Stage r)
include hr
private lemma res_pos:0<res s:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 unfold res; positivity
private lemma res_sq:res s^2*(r.W*s.σ^2)=1:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 rw [res,inv_pow,mul_pow,sq_sqrt hr.W_pos.le,inv_mul_cancel₀]
 positivity
section
omit [MetricSpace X] [LengthLattice X] [CompleteSpace X]
 [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
private lemma level (F:Score X) (c:ℝ):
  (s.zoom G F).level (s.σ/s.Λ*c)=((G F).scale (res s)).level c:=by
 rw [Stage.zoom,Score.level_scale _ (inv_pos.mpr (hr.Δ_pos s)),Score.level_scale _ (res_pos hr s)]
 congr 1
 rw [Stage.Δ,res]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 field_simp
private lemma hi (F:Score X) (z):
  s.hi G F z=((G F).scale (res s)).level (s.cut z):=
 level hr s F _
end
variable (hG:Broad G)
include hG
private lemma duo {F g:Score X} (hF:s.Standard F) (hg:g.L2) {b:ℝ} (hb:0≤b):
  ∃ u:Take Y Bool,
   u.mic false=(G F).scale (res s)∧u.mic true=(G g).scale b ∧
   cvs u.law (coord false) (coord false)=1 ∧
   cvs u.law (coord true) (coord true)=b^2*g.inner g ∧
   cvs u.law (coord false) (coord true)=res s*b*F.inner g:=by
 have l2:=Score.Bounded.l2 (f:=F) ⟨0,1,hF.lo,hF.hi⟩
 simpa only [hF.inner,res_sq hr] using hG.duet l2 hg (res_pos hr s).le hb
private lemma solo {F:Score X} (hF:s.Standard F):
  ∃ u:Take Y Bool,u.mic false=(G F).scale (res s) ∧
   cvs u.law (coord false) (coord false)=1:=by
 obtain ⟨u,m,_,v,_⟩:=duo hr s hG hF
  (Score.Bounded.l2 (f:=F) ⟨0,1,hF.lo,hF.hi⟩) zero_le_one
 exact ⟨u,m,v⟩
private lemma degree {F:Score X} (hF:s.Standard F) {z:ℝ} (hz : |z| ≤ log r.L):
  (G F).deg (s.hi G F z)/(√r.W*s.σ*s.T) ≤
   (1+1/r.N)*size (s.hi G F z)+s.τ:=by
 obtain ⟨u,m,v⟩:=solo hr s hG hF
 rw [← div_div,div_eq_inv_mul _ (√r.W*s.σ), ← res, ← Score.deg_scale _ (res_pos hr s).le]
 rw [hi hr,← m,u.level,Score.deg,Score.trace,u.restrict_law,integral_map]
 · exact intensity u.law hr s (coord false) (u.centered _) v hz
 all_goals fun_prop
private lemma cover {F F':Score X} (hF:s.Standard F) (hF':s.Standard F')
  (hc:r.W*s.σ^2*(1-r.spacing)≤F.inner F') {z:ℝ} (hz : |z| ≤ log r.L):
  dirDist ((s.zoom G F).level (s.raised z)) (s.hi G F' z) ≤ s.τ := by
 obtain ⟨u,m,m',v,v',c⟩:=duo hr s hG hF
  (Score.Bounded.l2 (f:=F') ⟨0,1,hF'.lo,hF'.hi⟩) (res_pos hr s).le
 rw [hF'.inner,res_sq hr] at v'
 rw [Stage.raised,level hr,hi hr,←m,←m',u.gap]
 refine recover u.law hr s (coord false) (u.centered _) v (coord true) (u.centered _) v' ?_ hz
 rw [c,← sq]
 simpa only [← mul_assoc,res_sq hr,one_mul] using mul_le_mul_of_nonneg_left hc (sq_nonneg (res s))
end Pair
lemma tails (hr:r.Ok) (s:Stage r)
  (hX:size (⊤:X)=r.W) (hG:Broad G):
  s.Tails G where
 mass {F} hF {z} hz:=by
  obtain ⟨u,m,v⟩:=solo hr s hG hF
  rw [hi hr,←m,u.level]
  have law:=map_normal u.law (coord false)
  rw [u.avg_zero,v,toNNReal_one] at law
  refine le_trans ?_ ((hr.gaussian_hit s _).trans
   (mul_le_mul_of_nonneg_left (hr.exp_window hz) (hr.q_pos s).le))
  rw [←law,map_measureReal_apply (by fun_prop) measurableSet_Ici]
  exact le_rfl
 degree:=degree hr s hG
 cover:=cover hr s hG
 prediction {F} hF {f} lo hu {z} hz:=by
  obtain ⟨u,m,m',v,v',c⟩:=duo hr s hG hF
   (Score.Bounded.l2 (f:=f) ⟨_,_,lo,hu⟩) (inv_pos.mpr (hr.Δ_pos s)).le
  have vy:cvs u.law (coord true) (coord true)≤(r.N/s.Λ)^2:=by
   rw [v']
   refine le_trans (mul_le_mul_of_nonneg_left (square_bound lo hu) (sq_nonneg _)) ?_
   rw [hX,Stage.Δ,inv_pow,mul_pow,sq_sqrt hr.W_pos.le]
   apply le_of_eq
   obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
   field_simp
  have p:s.T*cvs u.law (coord false) (coord true)=s.pred F f:=by
   rw [c,Stage.T,Stage.Δ,res,Stage.pred]
   obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
   field_simp
   rw [sq_sqrt hr.W_pos.le,mul_comm]
  have lt:=predict u.law hr s (coord false) (u.centered _) v
   (-coord true) (u.avg_zero _) (by simpa) (-s.pred F f) (by simp [p]) hz
  rw [hi hr,Stage.zoom,←m,←m',u.gap,u.level_inf,u.level,u.restrict_law]
  refine ⟨le_trans ?_ lt.1,(predict u.law hr s (coord false) (u.centered _) v
   _ (u.centered _) vy _ p hz).1, ?_⟩
  · refine measureReal_mono fun x hx => ⟨hx.1, ?_⟩
    have h:coord true x<s.pred F f-r.tol:=hx.2
    change -s.pred F f+r.tol ≤ -coord true x
    linarith only [h]
  · rw [integral_map] <;> try fun_prop
    simpa [sub_eq_add_neg,add_comm] using lt.2
lemma bin_mass {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X}
  (hr:r.Ok) (s:Stage r)
  (hX:size (⊤:X)=r.W) (hG:Broad G)
  (hg:g.Good r.W) (b:r.Bin) (x:ℝ)
  (a:r.Cell → Blob I) (ha : ∀ c,s.Shape (a c))
  (ht : ∀ c d,(a c).tint=(a d).tint)
  (hp : ∀ c d,(a c).paint=(a d).paint)
  (hx : ∀ c,(a c).B.x=x+s.ℓ*r.center b c)
  {z:ℝ} (hz : |z| ≤ log r.L):
  size (⨆ c,s.hi G (g.simplex (a c)) z)≤exp (-z)*(1+r.ε)*s.purse:=by
 have flat:Score.Flat (fun c => g.simplex (a c)):=by
  let B:FreqBox:=⟨x-s.ℓ/2,x+3*s.ℓ/2,s.h,by linarith only [s.ℓ_pos],
   by linarith only [hr.ℓ_small s],s.h_pos⟩
  have hu:B.μ≤r.W:=by
   have len:B.len=2*s.ℓ:=by dsimp [FreqBox.len,B]; ring
   rw [FreqBox.μ,len]
   exact hr.h_mul s
  let C:=Chart.plain hg hu (a 0).tint (a 0).paint
  refine ⟨_,C.isFlatSet,fun c => C.runs_simplex ((ha c).ok hr) (ht c 0) ?_ (hp c 0)⟩
  refine ⟨FreqBox.band_subset.mpr ?_,(ha c).height.le⟩
  change x-s.ℓ/2≤(a c).B.x∧(a c).B.y≤x+3*s.ℓ/2
  have l:(a c).B.y-(a c).B.x=s.ℓ:=(ha c).len
  constructor <;> nlinarith only [l,hx c,s.ℓ_pos,r.ε_pos,
   abs_le.mp (r.center_bound b c)]
 obtain ⟨u,m,cov⟩:=hG.take _ (fun c => simplex_L2 g (a c)) flat (fun _ => (res_pos hr s).le)
 have law:r.CenterLaw u.law:=by
  refine ⟨inferInstance,u.centered,fun c d => ?_⟩
  have dist : |(a c).B.x-(a d).B.x| = |r.center 0 c-r.center 0 d| * s.ℓ:=by
   rw [hx,hx,add_sub_add_left_eq_sub,← mul_sub,r.center_sub,r.center_sub,abs_mul,
    abs_of_pos s.ℓ_pos,mul_comm]
  have lt : |(a c).B.x-(a d).B.x| < s.ℓ:=by
   rw [dist]
   apply mul_lt_of_lt_one_left s.ℓ_pos
   rw [abs_lt]
   constructor <;> linarith only [r.ε_pos,abs_le.mp (r.center_bound 0 c),abs_le.mp (r.center_bound 0 d)]
  rw [cov,(ha c).overlap (ha d) hr hg (ht c d) (hp c d) lt,hX,dist,
   mul_div_cancel_right₀ _ s.ℓ_pos.ne',← sq,← mul_assoc,res_sq hr,one_mul,corr]
 have size_eq:size (⨆ c,s.hi G (g.simplex (a c)) z) =
   u.law.real {x | ∃ c,s.cut z≤x c}:=by
  simp_rw [hi hr,← m]
  simpa only [Finset.sup_univ_eq_iSup,Finset.mem_univ,true_and] using
   u.plays.join (fun c => (measurable_pi_apply c).aemeasurable) Finset.univ (fun _ => s.cut z)
 rw [size_eq,Set.ofPred_exists]
 exact law.threshold_bound hr s hz
end
end Stunts
section
open Prob SharedCat P2 Primary
variable {ι:Type} [Fintype ι] {r:Round ι}
variable {X Y:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
 [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {G:Score X → Score Y}
lemma tails (hr:r.Ok) (s:Stage r)
  (hX:size (⊤:X)=r.W) (hG:Broad G):
  s.Tails G:=by
 exact Stunts.tails hr s hX hG
lemma bin_mass {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X}
  (hr:r.Ok) (s:Stage r)
  (hX:size (⊤:X)=r.W) (hG:Broad G)
  (hg:g.Good r.W) (b:r.Bin) (x:ℝ)
  (a:r.Cell → Blob I) (ha : ∀ c,s.Shape (a c))
  (ht : ∀ c d,(a c).tint=(a d).tint)
  (hp : ∀ c d,(a c).paint=(a d).paint)
  (hx : ∀ c,(a c).B.x=x+s.ℓ*r.center b c)
  {z:ℝ} (hz : |z| ≤ Real.log r.L):
  size (⨆ c,s.hi G (g.simplex (a c)) z)≤Real.exp (-z)*(1+r.ε)*s.purse:=by
 exact Stunts.bin_mass hr s hX hG hg b x a ha ht hp hx hz
end
end CurveBSD.BSD.H.Restrict.Round.Ok
noncomputable section
namespace CurveBSD.BSD.H.Restrict
open Prob Geo P2 SharedCat Real Set
open scoped BigOperators
variable {ι:Type} [LinearOrder ι] [Fintype ι] {r:Round ι} {s:Stage r}
variable {X Y:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
 [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
namespace Geo.Issue
variable (u:Issue s.race X)
private def pool (G:Score X → Score Y) (e:u.Seed) (t:u.Tag):=
 (G (u.sample e t.2.2 t.1 t.2.1)).scale (√r.W)⁻¹
private structure Open (G:Score X → Score Y) (P:ℝ → Y):Prop where
 hr:r.Ok
 hs:r.slack≤1/2
 hX:size (⊤:X)=r.W
 broad:Broad G
 active:u.Active
 proxy : ∀ e t,s.Proxy P (pool u G e t)
end Geo.Issue
namespace Geo.Issue
variable {u:Issue s.race X} {G:Score X → Score Y} {P:ℝ → Y}
private structure Template (a b B:ℝ) (z top:Score X):Prop where
 le:a≤b
 pos:0<B
 span:b-a≤B
 low : -B≤a
 high:b≤B
 zb:z.Bounded
 eq:top=(z.scale (b-a)).shift a
 lower:Score.const a≤top
 upper:top≤Score.const b
variable {a t b B:ℝ} {z top f g:Score X}
omit [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
private lemma Template.bd (H:Template a b B z top):top.Bounded:=
 ⟨_,_,H.lower,H.upper⟩
private lemma Template.box (H:Template a b B z top) (h:u.Active)
  {n:ℕ} [NeZero n] (q:Queue u n) (e):
  q.Q e top∈Icc a b:=by
 constructor
 · rw [← q.Q_const e h a]
   exact q.Q_mono e h (.const _) H.bd H.lower
 · rw [← q.Q_const e h b]
   exact q.Q_mono e h H.bd (.const _) H.upper
private lemma bias (h:u.Open G P) (H:Template a b B z top)
  (hf:f.Bounded) (hf':f≤top)
  {n:ℕ} [NeZero n] (q:Queue u n) (e):
  s.T*(u.slope*q.Q e f)+(r.N+1)*B≤(q.Q e top+2*r.slack*B)*s.Λ:=by
 obtain ⟨_,_,hu⟩:=h.active
 calc
  _ ≤ s.T * (u.slope * q.Q e top) + (r.ε * s.Λ)*B := by
   exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (q.Q_mono e h.active hf H.bd hf') hu.slope_pos.le) (h.hr.T_pos s).le)
    (mul_le_mul_of_nonneg_right (h.hr.predict_margin s) H.pos.le)
  _≤_:=by
   have hz:(s.T*u.slope-s.Λ)*q.Q e top≤r.slack*s.Λ*B:=by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    obtain ⟨hl,hb⟩:=H.box h.active q e
    exact mul_le_mul hu.slope_rate (abs_le.mpr ⟨H.low.trans hl,hb.trans H.high⟩)
     (abs_nonneg _) (mul_nonneg r.slack_pos.le (h.hr.Λ_pos s).le)
   linarith only [hz,mul_le_mul_of_nonneg_right r.eps_slack
    (mul_nonneg (h.hr.Λ_pos s).le H.pos.le)]
variable {k:ℕ} {L:Type} [Fintype L] {p:Playlist u (2^k) L}
private lemma single
  (h:u.Open G P) (H:Template a b B z top)
  (hat:a≤t) (htb:t≤b)
  (hf:Score.const a≤f∧f≤top)
  (hg:Score.const a≤g∧g≤top)
  (play:p.Playable) (e:u.Seed) {y} (hy : |y| ≤ log r.L):
  (∑ l,p.price l*max 0 (b-((p.queue l).Q e top+2*r.slack*B))) ≤
   (s.deficit P (G f) (G g) a t b y+(b-a)*r.ε)*s.advance:=by
 obtain ⟨K,_,d,can⟩:=Studio.exists_can h.broad h.hX k
  (fun l => (p.queue l).cuts e)
  (fun l => (p.queue l).chain e h.active)
 obtain ⟨scene,fork,meas,vis,succ⟩:=play e K d.toDeck
 choose back heard using fun l => can l _ ((p.queue l).good e h.active).1
 let D:Show Y K L:={
  port:=d.port,mic:=d.mic
  feet:=fun l => (p.queue l).feet e d.toDeck
  read:=fun l => (p.queue l).key e d.toDeck
  scene:=scene
  back:=back
  fork:=fork
  meas:=meas
  visible:=vis
  audible:=fun l => (p.queue l).key_dep e d.toDeck h.active
  sync:=fun l => (heard l).sync
  std:=fun l => (p.queue l).key_std e h.active (heard l)
  ae_exact:=fun l => (p.queue l).key_exact e h.active h.hr.W_pos h.hX (heard l)
 }
 have pool:D.Pool s P (pool u G e):=
  ⟨fun l => ⟨(p.queue l).tag,(heard l).query.symm⟩,h.active.tag_bound h.hr h.hs,h.proxy e⟩
 let pred l:=(p.queue l).Q e top+2*r.slack*B
 have ha l:a≤pred l:=(H.box h.active (p.queue l) e).1.trans
  (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) r.slack_pos.le) H.pos.le))
 have fore (v:Score X) (hv:Score.const a≤v∧v≤top):
   D.Forecast s (G v) pred:=by
  have hb:v.Bounded:=⟨_,_,hv.1,hv.2.trans H.upper⟩
  choose x hx using fun l => can l v hb
  refine ⟨x,B,H.pos,⟨fun l => (hx l).sync,fun l => (hx l).query⟩,fun l => ?_,fun l => ?_⟩
  · rw [show D.port=d.port from rfl,(hx l).variance,div_le_iff₀ h.hr.W_pos,mul_comm,← h.hX]
    exact square_bound ((Score.const_mono H.low).trans hv.1)
     ((hv.2.trans H.upper).trans (Score.const_mono H.high))
  · rw [show D.port=d.port from rfl,show D.read l=(p.queue l).key e d.toDeck from rfl,
     (p.queue l).key_query e h.active (hx l)]
    exact bias h H hb hv.2 (p.queue l) e
 rw [← mul_le_mul_iff_right₀ (exp_pos (-y)),mul_left_comm _ (_+_),Finset.mul_sum]
 refine le_trans ?_ (Show.ledger h.hr hy pool (fore _ hf) (fore _ hg) hat htb ha)
 refine Finset.sum_le_sum (fun l _ => ?_)
 rw [← mul_assoc]
 exact mul_le_mul_of_nonneg_right
  (succ l _ ((p.queue l).portrait e h.active (heard l)) hy) (le_max_left ..)
variable {credit:r.Bin → (WithBot ι → r.Bin) → ℝ}
omit [LinearOrder ι] [Fintype ι] in
private lemma discount {x:ℝ} (h0:0≤B) (hx:x≤B)
  (hr:r.slack≤1/2):
  x-(2*r.D+3)*r.slack*B ≤
   (1-r.slack)^(2*r.D+1)*max 0 (x-2*r.slack*B):=by
 let fee:=max 0 (x-2*r.slack*B)
 have f0:0≤fee:=le_max_left ..
 have f1:fee≤B:=max_le h0 (by nlinarith only [h0,hx,r.slack_pos])
 have d:1-(2*(r.D:ℝ)+1)*r.slack≤(1-r.slack)^(2*r.D+1):=by
  simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith only [hr] : -2 ≤ -r.slack)
   (2*r.D+1)
 calc
  _=(x-2*r.slack*B)-(2*r.D+1)*r.slack*B:=by ring
  _≤fee-(2*r.D+1)*r.slack*fee:=
   sub_le_sub (le_max_right ..) (mul_le_mul_of_nonneg_left f1 (by
    have:=r.slack_pos; positivity))
  _≤_:=by rw [← one_sub_mul]; exact mul_le_mul_of_nonneg_right d f0
private lemma stage_gain
  (h:u.Open G P) (H:Template a b B z top)
  (hat:a≤t) (htb:t≤b)
  (hf:Score.const a≤f∧f≤top)
  (hg:Score.const a≤g∧g≤top)
  (full:u.Full (2^k)) (hc:u.Credit z credit) {y} (hy : |y| ≤ log r.L):
  (b-a)*(1-(𝔼 j,𝔼 w,credit j w))-(2*r.D+4)*r.slack*B ≤
   s.deficit P (G f) (G g) a t b y:=by
 obtain ⟨M,_,p,play,rich⟩:=full
 obtain ⟨w,e,nn,sum,cost,_,avg⟩:=rich.balance h.active h.hr h.hs hc
 let err:=(2*r.D+3)*r.slack*B
 have paid:
   ∑ l,((b-a-err)*w l-(b-a)*(w l*(p.queue l).Q e z)) ≤
    s.deficit P (G f) (G g) a t b y+(b-a)*r.ε:=by
  rw [← mul_le_mul_iff_left₀ (h.hr.advance_pos s),Finset.sum_mul]
  refine le_trans ?_ (single h H hat htb hf hg play e hy)
  refine Finset.sum_le_sum fun l _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost l) (le_max_left ..))
  have low:b-(p.queue l).Q e top≤B:=
   (sub_le_sub_left (H.box h.active _ _).1 b).trans H.span
  rw [sub_add_eq_sub_sub,mul_right_comm _ (w l),mul_right_comm _ s.advance,
   mul_right_comm _ s.advance (w l)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
   (discount H.pos.le low h.hs) (nn l)) (h.hr.advance_pos s).le)
  rw [H.eq,(p.queue l).Q_shift _ h.active (H.zb.scale _),
   (p.queue l).Q_scale _ h.active _ (sub_nonneg.mpr H.le)]
  exact le_of_eq (by unfold err; ring)
 rw [Finset.sum_sub_distrib, ← Finset.mul_sum,sum, ← Finset.mul_sum] at paid
 unfold err at paid
 have fee:=mul_le_mul H.span r.eps_slack r.ε_pos.le H.pos.le
 linarith only [paid,fee,mul_le_mul_of_nonneg_left avg (sub_nonneg.mpr H.le)]
omit [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
private lemma template (hab:a≤b) (ha:Score.const a≤top) (hb:top≤Score.const b):
  ∃ z:Score X,0≤z∧z≤Score.const 1∧Template a b (1+|a|+|b|) z top:=by
 suffices ∃ z:Score X,0≤z∧z≤Score.const 1∧top=(z.scale (b-a)).shift a by
  obtain ⟨z,l,h,e⟩:=this
  refine ⟨_,l,h,hab,by positivity,?_,?_,?_,⟨0,1,l,h⟩,e,ha,hb⟩ <;>
   linarith only [abs_nonneg a,abs_nonneg b,neg_le_abs a,le_abs_self b]
 rcases hab.eq_or_lt with rfl | hh
 · exact ⟨0,le_rfl,Score.const_mono zero_le_one,by simp [le_antisymm hb ha]⟩
 · have p:=sub_pos.mpr hh
   have pi:=inv_pos.mpr p
   refine ⟨(top.shift (-a)).scale (b-a)⁻¹, ?_, ?_, ?_⟩
   · have:=Score.scale_mono (b-a)⁻¹ (Score.shift_mono ha (le_refl (-a)))
     simpa [Score.zero_eq,Score.scale_const pi.le] using this
   · have:=Score.scale_mono (b-a)⁻¹ (Score.shift_mono hb (le_refl (-a)))
     rwa [Score.shift_const,Score.scale_const pi.le, ← sub_eq_add_neg,inv_mul_cancel₀ p.ne'] at this
   · apply Score.ext; intro x
     rw [Score.level_shift,Score.level_scale _ p,Score.level_scale _ pi,
      Score.level_shift,div_inv_eq_mul,div_mul_cancel₀ _ p.ne']
     simp
omit [LinearOrder ι] [Fintype ι] in
private lemma budget (r:Round ι):(2*r.D+5)*r.slack≤r.searchErr:=
 mul_le_mul_of_nonneg_right
  (by linarith only [show (0:ℝ)≤r.D by positivity]) r.slack_pos.le
private lemma stage_rank (h:u.Open G P) (full:u.Full (2^k)) {y} (hy : |y| ≤ log r.L):
  1 - r.searchErr ≤ size (P y) / (exp (-y)*s.advance) := by
 have H:Template 0 1 1 (0:Score X) 0:=
  ⟨zero_le_one,zero_lt_one,by norm_num,by norm_num,le_rfl,.zero,by simp,le_rfl,
   Score.const_mono zero_le_one⟩
 have credit:u.Credit 0 (fun _ _ => 0):=by
  refine ⟨fun _ _ => le_rfl,fun _ _ => zero_le_one,fun x c => ?_⟩
  obtain ⟨_,_,hu⟩:=h.active
  refine Finset.expect_le Finset.univ_nonempty fun e _ => le_of_eq ?_
  simpa using (hu.script e x).q_scale c (u:=0) le_rfl
 have z:Score.const 0≤(0:Score X)∧(0:Score X)≤0:=⟨le_rfl,le_rfl⟩
 have gain:=stage_gain h H le_rfl zero_le_one z z full credit hy
 simp only [Fintype.expect_const,sub_zero,mul_one] at gain
 refine le_trans ?_ (gain.trans (s.deficit_unit_le h.hr _ _ _))
 linarith only [budget r,r.slack_pos]
end Geo.Issue
namespace Round
lemma search_of_playlist
  (hr:r.Ok) (hs:r.slack≤1/2) (hX:size (⊤:X)=r.W)
  {G:Score X → Score Y} {P:Stage r → ℝ → Y}
  (hG:Broad G) (hc:r.Certificate (r.Permit G P))
  (produce : ∀ (s:Stage r) (u:Issue s.race X),u.Active → ∃ k:ℕ,u.Full (2^k)):
  r.Search G P:=by
 obtain ⟨δ,pos,fee⟩:=proxy_exists hr hX hG P
 have hopen {s} {u:Issue (Stage.race (r:=r) s) X}
   (hu:u.OK (r.Permit G P s) δ r.slack):u.Open G (P s):=
  ⟨hr,hs,hX,hG,⟨_,_,hu⟩,fun e tag => fee _ _ (hu.sample e _ _ _)⟩
 constructor
 · intro s y hy
   obtain ⟨u,_,hu,_⟩:=hc δ pos 0 le_rfl (Score.const_mono zero_le_one)
   obtain ⟨k,full⟩:=produce s _ (hopen (hu s)).active
   exact Issue.stage_rank (hopen (hu s)) full hy
 intro f g a t b hat htb hf hg
 let top:=f⊔g
 obtain ⟨z,zl,zu,H⟩:=Issue.template (top:=top) (hat.trans htb)
  (hf.1.trans le_sup_left) (sup_le hf.2 hg.2)
 obtain ⟨u,cred,hu,hcred,bal⟩:=hc δ pos z zl zu
 have eq:b-top.trace/r.W=(b-a)*(1-z.trace/r.W):=by
  rw [H.eq,Score.trace_shift (H.zb.scale _).l1,Score.trace_scale _ (sub_nonneg.mpr H.le),
   hX,add_div,mul_div_cancel_right₀ _ hr.W_pos.ne']
  ring
 rw [hX] at bal
 let fee' s:=max ((𝔼 j,𝔼 w,cred s j w)-z.trace/r.W) 0
 let cut:=(2*r.D+4)*r.slack
 refine ⟨fun s => cut+fee' s,fun s => add_nonneg ?_ (le_max_right _ _), ?_, ?_⟩
 · have:=r.slack_pos
   unfold cut
   positivity
 · rw [Finset.expect_add_distrib,Fintype.expect_const]
   change (𝔼 s,fee' s)≤r.slack at bal
   unfold cut
   linarith only [bal,Issue.budget r]
 intro s y hy
 obtain ⟨k,full⟩:=produce s _ (hopen (hu s)).active
 refine le_trans ?_ (Issue.stage_gain (hopen (hu s)) H hat htb
  ⟨hf.1,le_sup_left⟩ ⟨hg.1,le_sup_right⟩ full (hcred s) hy)
 rw [eq]
 have low:(b-a)*((𝔼 j,𝔼 w,cred s j w)-z.trace/r.W) ≤
   (1 + |a| + |b|)*fee' s:=
  (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr H.le)).trans
   (mul_le_mul_of_nonneg_right H.span (le_max_right _ _))
 dsimp only [cut]
 linarith! only [low]
end Round
end CurveBSD.BSD.H.Restrict
section
open Filter
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
open NumberField Filter Real
section
variable {K:Type} [Field K] [NumberField K] [Places K] (v:FPlace K)
lemma abs_other {q:Nat.Primes} (h:q≠v.p):v.abs q=1:=by
 have hz:(q:𝓞 K)∉v.asIdeal:=
  fun he => h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.2 q.2).mp
   ((v.natCast_mem q).mp he)).symm)
 simpa using (v.abs_le_one q).antisymm (not_lt.mp (hz∘(v.abs_lt_one_iff_mem _).mp))
lemma integral_of_abs {z:K} (h : ∀ v:FPlace K,v.abs z≤1):IsIntegral ℤ z:=by
 obtain ⟨x,rfl⟩:=IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
  (R:=𝓞 K) K z (by
   intro w
   obtain ⟨v,rfl⟩:=FPlace.equivPrime.surjective w
   exact (v.norm_le_one_iff z).mp (h v))
 exact x.property
private lemma pull_coord {L:Type} [Field L] [NumberField L] [Places L]
  (f:L →ₐ[ℚ] K) : ∃ w:FPlace L, ∀ x,v.abs (f x)=w.abs x:=by
 let:=f.toAlgebra
 exact ⟨v.below L,v.abs_algebraMap⟩
private lemma separates (w:FPlace K) (h:v≠w):
  ∃ x:𝓞 K,v.abs x=1∧w.abs x<1:=by
 by_contra! e
 apply h
 symm
 apply FPlace.asIdeal_injective
 apply Ideal.IsMaximal.eq_of_le (by infer_instance) (Ideal.IsPrime.ne_top (by infer_instance))
 intro x hx
 rw [← FPlace.abs_lt_one_iff_mem] at hx ⊢
 exact (v.abs_le_one x).lt_of_ne fun he => hx.not_ge (e x he)
end
variable {F:Level} {v w:FPlace F}
private lemma clean_one (s:Shade F) (h : ¬ s.Above v w) (z:F):
  ∃ x:𝓞 s.K,v.abs (s.τ x)=1∧w.abs (s.incl x*z)≤1:=by
 let:=Places.canonical s.K
 obtain ⟨b,hb⟩:=pull_coord v s.τ
 obtain ⟨c,hc⟩:=pull_coord w s.incl
 have hne:b≠c:=by
  rintro rfl
  exact h fun x => by rw [hc,hb]
 obtain ⟨x,hx,hx'⟩:=separates b c hne
 have ht:=(tendsto_pow_atTop_nhds_zero_of_lt_one (c.abs.nonneg _) hx').mul_const (w.abs z)
 rw [zero_mul] at ht
 obtain ⟨n,hn⟩:=(ht.eventually_le_const zero_lt_one).exists
 have he:((x^n:𝓞 s.K):s.K)=(x:s.K)^n:=rfl
 exact ⟨x^n,by rw [hb,he,map_pow,hx,one_pow],
  by rw [map_mul,hc,he,map_pow]; exact hn⟩
lemma clean {ι:Type*} [Finite ι] (s:Shade F) (z:ι → F)
  (hz : ∀ i w,s.Above v w → w.abs (z i)≤1):
  ∃ x:𝓞 s.K,v.abs (s.τ x)=1 ∧ ∀ i,IsIntegral ℤ (s.incl x*z i):=by
 let bad (i):={w:FPlace F | ¬ w.abs (z i)≤1}
 have hbad (i):Finite (bad i):=(show (bad i).Finite from
  FPlace.eventually_norm_le_one (z i)).to_subtype
 let J:=Σ i,bad i
 let:=Fintype.ofFinite J
 choose x hx hx' using fun j:J => clean_one s (v:=v) (w:=j.2.val)
  (fun he => j.2.property (hz _ _ he)) (z j.1)
 refine ⟨∏ j,x j, ?_,fun i => integral_of_abs fun w => ?_⟩
 · change v.abs (s.τ (algebraMap _ _ (∏ j,x j)))=1
   rw [map_prod,map_prod,map_prod]
   exact Finset.prod_eq_one fun j _ => hx j
 · have aux (a:𝓞 s.K) {b:F} (hb:w.abs b≤1):w.abs (s.incl a*b)≤1:=by
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_left (w.abs.nonneg _) (w.abs_le_one ⟨_,IsIntegral.map s.incl a.2⟩)) hb
   by_cases h:w.abs (z i)≤1
   · exact aux _ h
   let j:J:=⟨i,w,h⟩
   obtain ⟨a,ha⟩:=Finset.dvd_prod_of_mem x (Finset.mem_univ j)
   rw [ha,mul_comm _ a]
   change w.abs (s.incl (↑a * ↑(x j))*z i)≤1
   rw [map_mul s.incl,mul_assoc]
   exact aux _ (hx' j)
lemma InPart.prime {a:Sector} (h:InPart v a):v.p=a.p:=by
 cases a with
 | whole => exact h
 | single E z =>
   obtain ⟨he,h⟩:=h
   let:=(Level.incl he).toAlgebra
   obtain rfl:v.below E=z:=Place.finite.inj h
   exact (v.p_below E).symm
lemma inPart_self (v:FPlace F):InPart v (.single F v):=
 ⟨le_rfl,congrArg Place.finite v.below_self⟩
lemma Belongs.base {z:AbsPlace} {a:Sector} (h:Belongs z a):
  z.base = .finite (ratPlace a.p):=by
 cases a with
 | whole => exact h
 | single E u =>
   change z.res E=_ at h
   rw [← z.below E,h]
   exact congrArg Place.finite u.below_rat
lemma Belongs.base_target {z:AbsPlace} {a:Route} (h:Belongs z a.target):
  z.base = .finite (ratPlace a.prime):=by
 have e:a.target.p=a.prime:=by
  cases a with
  | whole => rfl
  | single E u g => exact u.p_smul g
 rw [← e]
 exact h.base
lemma above_prime {s:Shade F} (h:s.Above v w):w.p=v.p:=by
 specialize h (v.p:s.K)
 rw [map_natCast s.incl,map_natCast s.τ,v.abs_p] at h
 by_contra e
 rw [abs_other w (Ne.symm e)] at h
 exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.2.one_lt:(1:ℝ)<v.p)).ne h.symm
private lemma reach {s:Shade F} (h:s.Above v w):
  ∃ g∈s.colors,g•v=w:=by
 obtain ⟨g,hg⟩:=s.colors_nonempty
 let:=Places.canonical s.K
 let:=s.incl.toAlgebra
 have:=IsGalois.tower_top_of_isGalois ℚ s.K F
 have e:(g•v).below s.K=w.below s.K:=by
  apply FPlace.abs_injective
  apply DFunLike.ext
  intro x
  rw [← FPlace.abs_algebraMap,← FPlace.abs_algebraMap,FPlace.abs_smul]
  change v.abs (g⁻¹ (s.incl x))=w.abs (s.incl x)
  rw [s.mem_colors.mp hg,h x]
 obtain ⟨k,hk⟩:=FPlace.exists_smul_eq e
 refine ⟨k.restrictScalars ℚ * g,s.mem_colors.mpr (fun x => ?_),?_⟩
 · rw [mul_inv_rev,AlgEquiv.mul_apply]
   change g⁻¹ (k⁻¹ (algebraMap s.K F x))=_
   rw [k⁻¹.commutes]
   exact s.mem_colors.mp hg x
 · simpa [mul_smul,FPlace.restrictScalars_smul]
lemma belongs_target_of_above {a:Route} (ok:a.tint.Good F) {s:Shade F}
  (lands:Lands a s) (hv:InPart v a.sec)
  (hw:s.Above v w) {z:AbsPlace} (hz:z.res F = .finite w):
  Belongs z a.target:=by
 cases a with
 | whole p =>
   change z.base = .finite (ratPlace p)
   rw [← z.below F,hz,← (show w.p=p from (above_prime hw).trans hv)]
   exact congrArg Place.finite w.below_rat
 | single E u g =>
   change E≤F at ok
   obtain ⟨_,hv⟩:=hv
   obtain ⟨k,hk,rfl⟩:=reach hw
   obtain ⟨σ,rfl⟩:=F.surjective_res k
   have h:E.res σ•u=g•u:=lands σ hk
   change z.res E = .finite (g•u)
   rw [← z.below_res ok,hz,← Place.smul_finite,Level.below_smul,hv,
    Level.restr_res,Place.smul_finite,h]
lemma abs_base_prime {z:AbsPlace} {p:Nat.Primes} (h:z.base = .finite (ratPlace p)):
  z.abs p=(p:ℝ)⁻¹:=by
 have he:=z.abs_base p
 rw [Rat.cast_natCast,h] at he
 exact he.trans (ratPlace p).abs_p
lemma clear_target {a:Route} (ok:a.tint.Good F) {s:Shade F}
  (lands:Lands a s) (hv:InPart v a.sec)
  {ι:Type*} [Finite ι] (m:ι → ℕ) (z:ι → Qbar) (hz : ∀ i,z i∈F.toIntermediateField)
  (hu : ∀ i (b:AbsPlace),Belongs b a.target → b.abs (z i)≤(v.p:ℝ)⁻¹^m i):
  ∃ (x:𝓞 s.K) (y:ι → 𝓞 F),v.abs (s.τ x)=1 ∧
   ∀ i, ↑(s.incl x)*z i = ↑(((v.p:𝓞 F)^m i)*y i):=by
 let Z (i):F:=⟨z i,hz i⟩
 obtain ⟨x,hx,hx'⟩:=clean (v:=v) s (fun i => Z i/v.p^m i) (by
  intro i w hw
  obtain ⟨b,hb⟩:=AbsPlace.surjective_res F (.finite w)
  rw [map_div₀,map_pow]
  have he:=b.abs_res (Z i)
  beta_reduce at hb
  rw [hb] at he
  apply div_le_one_of_le₀ _ (pow_nonneg (w.abs.nonneg _) _)
  have e:w.abs v.p=(v.p:ℝ)⁻¹:=by rw [← above_prime hw,w.abs_p]
  rw [e]
  exact he.le.trans (hu i b (belongs_target_of_above ok lands hv hw hb)))
 refine ⟨x,fun i => ⟨_,hx' i⟩,hx,fun i => ?_⟩
 refine congrArg (fun t:F => (t:Qbar)) (show s.incl x*Z i =
  (v.p:F)^m i*(s.incl x*(Z i/v.p^m i)) from ?_)
 have hp:(v.p:F)≠0:=Nat.cast_ne_zero.mpr v.p.2.ne_zero
 rw [mul_left_comm,mul_div_cancel₀ _ (pow_ne_zero _ hp)]
end CurveBSD.BSD.H.Slot
end
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
variable {F:Level}
private lemma shade_coset (H:Subgroup F.G) (g:F.G):
  ∃ s:Shade F, ∀ k:F.G,k∈s.colors ↔ k*g⁻¹∈H:=by
 let E:=IntermediateField.fixedField H
 have h:E.fixingSubgroup=H:=IntermediateField.fixingSubgroup_fixedField _
 let K:=E.map F.toIntermediateField.val
 have hf:K≤F.toIntermediateField:=
  IntermediateField.map_le_iff_le_comap.mpr (fun x _ => x.property)
 let s:Shade F:=⟨K,hf,g⁻¹.toAlgHom.comp (IntermediateField.inclusion hf)⟩
 refine ⟨s,fun k => ?_⟩
 rw [s.mem_colors,← h,E.mem_fixingSubgroup_iff]
 change (∀ x:K,k⁻¹ (s.incl x)=g⁻¹ (s.incl x)) ↔ ∀ y∈E,k (g⁻¹ y)=y
 constructor
 · intro e y hy
   have hc:k⁻¹ y=g⁻¹ y:=e ⟨_,(E.mem_map).mpr ⟨y,hy,rfl⟩⟩
   rw [← hc]
   exact k.apply_symm_apply y
 · rintro e ⟨x,hx⟩
   obtain ⟨y,hy,rfl⟩:=E.mem_map.mp hx
   apply k.injective
   exact (k.apply_symm_apply y).trans (e y hy).symm
private lemma shade_group {a:Route} (ok:a.tint.Good F):
  ∃ s:Shade F, ∀ σ:GQ,F.res σ∈s.colors ↔ σ∈a.group:=by
 cases a with
 | whole p =>
   exact ⟨.ofTint .all trivial,fun _ => by
    erw [Shade.colors_ofTint]
    exact iff_of_true (Tint.mem_fiber_all _) trivial⟩
 | single E v g =>
   change E≤F at ok
   obtain ⟨g',rfl⟩:=Level.surjective_restr ok g
   obtain ⟨s,h⟩:=shade_coset
    ((MulAction.stabilizer E.G (Level.restr ok g'•v)).comap (Level.restr ok)) g'
   exact ⟨s,fun σ => by simp [h,MulAction.mem_stabilizer_iff,mul_smul,Route.group]⟩
structure Flotilla (F:Level) (a:Route) (x t:ℝ) where
 n:ℕ
 box:Fin n → FreqBox
 s:Shade F
 group (σ:GQ):F.res σ∈s.colors ↔ σ∈a.group
 bands : ⋃ i,(box i).band=Set.Ico x (x+logPeriod a.prime)
 apart:Pairwise (fun i j => Disjoint (box i).band (box j).band)
 depth (i):(box i).h*logPeriod a.prime=t
namespace Flotilla
variable {a:Route} {x t:ℝ}
lemma exists_partition (x) (ok:a.tint.Good F) (ht:0<t):Nonempty (Flotilla F a x t):=by
 obtain ⟨s,hs⟩:=shade_group ok
 let l:=logPeriod a.prime
 have hl:0<l:=logPeriod_pos _
 obtain ⟨n,hn⟩:=exists_nat_gt (l/0.54)
 have hn':(0:ℝ)<n:=lt_trans (by positivity) hn
 let f (i:ℕ):=x+i*(l/n)
 have fm:StrictMono f:=fun _ _ h => (add_lt_add_iff_left x).mpr
  (mul_lt_mul_of_pos_right (by exact_mod_cast h) (by positivity))
 let B (i:Fin n):FreqBox:=⟨f i,f (i+1),t/l,fm (Nat.lt_succ_self _),by
  simpa [f,add_mul] using (div_le_iff₀' hn').mpr ((div_lt_iff₀ (by norm_num)).mp hn).le,
  div_pos ht hl⟩
 refine ⟨⟨n,B,s,hs,?_,?_,fun i => div_mul_cancel₀ _ hl.ne'⟩⟩
 · rw [show Set.Ico x (x+logPeriod _)=Set.Ico (f 0) (f n) by
    simp [f,mul_div_cancel₀ _ hn'.ne',l]]
   apply Set.Subset.antisymm
   · exact Set.iUnion_subset fun i => Set.Ico_subset_Ico (fm.monotone (Nat.zero_le _))
      (fm.monotone i.isLt)
   · refine (Ico_subset_biUnion_Ico n f).trans (Set.iUnion₂_subset fun i hi =>
      Set.subset_iUnion (fun j => (B j).band) (⟨i,Finset.mem_range.mp hi⟩:Fin n))
 · intro i j h
   rw [FreqBox.band_disjoint]
   exact (lt_or_gt_of_ne h).imp (fun e => fm.monotone e) (fun e => fm.monotone e)
variable (f:Flotilla F a x t)
lemma band (i):(f.box i).band⊆Set.Ico x (x+logPeriod a.prime):=by
 rw [← f.bands]
 exact Set.subset_iUnion (fun i => (f.box i).band) i
private lemma ht (i):(f.box i).h=t*(logPeriod a.prime)⁻¹:=
 (eq_mul_inv_iff_mul_eq₀ (logPeriod_pos _).ne').mpr (f.depth i)
lemma tile_le (i) {g:F.G} (hg:g∈f.s.colors):
  (f.box i).pole (.single F g)≤t•a.pool x:=by
 rintro (y|z)
 · simp [a.pool_isAnchor x y]
 rw [FreqBox.pole_single_inr]
 split
 · rename_i h
   have hz:z.g∈a.group:=(f.group _).mp (h.2 ▸ hg)
   rw [Pole.smul_apply,a.pool_inr,ite_eq_left ⟨f.band i h.1,hz⟩,f.ht]
 · rw [Pole.smul_apply,a.pool_inr]
   split
   · rw [← f.ht i]; exact (f.box i).pos.le
   · simp
lemma units {σ:Scale} (c:Coords σ):
  cap F c*(t•a.pool x).width ≤ ∑ i,f.s.units c*(f.box i).μ:=by
 have h:t•a.pool x ≤ ∑ i, ∑ g∈f.s.colors,(f.box i).pole (.single F g):=by
  rintro (y|z)
  · simp [a.pool_isAnchor x y]
  simp only [Pole.sum_apply,Pole.smul_apply,a.pool_inr]
  have hp i g:0≤(f.box i).pole (.single F g) (.inr z):=(f.box i).pole_nonneg _ _
  split
  · rename_i hz
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp (f.bands.symm ▸ hz.1)
    refine le_trans ?_ (Finset.single_le_sum
     (fun i _ => Finset.sum_nonneg (fun g _ => hp i g)) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun g _ => hp i g) ((f.group _).mpr hz.2))
    rw [FreqBox.pole_single_inr,ite_eq_left ⟨hi,rfl⟩,f.ht]
  · rw [mul_zero]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ => hp i g
 refine (mul_le_mul_of_nonneg_left (Pole.width_le_width h) (mul_nonneg c.volume_nonneg
  (Nat.cast_nonneg _))).trans_eq ?_
 rw [Pole.width_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 simp [FreqBox.width_pole_single,Shade.units_eq]
 have:0<(F.degree:ℝ):=Nat.cast_pos.mpr F.degree_pos
 field_simp
end Flotilla
end CurveBSD.BSD.H.Slot
section
namespace CurveBSD.BSD.H
open P2 P2.Primary Model Slot NumberField
namespace Slot
section
variable {K:Type} [Field K] [NumberField K] [Places K] (v:FPlace K)
private lemma gap (hun:v.ramificationIdx ℚ=1) {x:𝓞 K} (hx:x∈v.asIdeal):
  v.abs x≤(v.p:ℝ)⁻¹:=by
 have h:v.abs x<1:=(v.abs_lt_one_iff_mem x).mpr hx
 by_cases hz:x=0
 · simp [hz]
 have hd:v.localDegree=v.inertiaDeg ℚ:=by rw [v.localDegree_eq,hun,one_mul]
 obtain ⟨n,hn⟩ : ∃ n:ℕ,(v.abs x*(v.p:ℝ)^n)^v.localDegree=1:=by
  have e:=FinitePlace.apply_mul_absNorm_pow_eq_one (FinitePlace.mk v.toPrime) hz
  rw [FinitePlace.maximalIdeal_mk] at e
  refine ⟨multiplicity v.asIdeal (Ideal.span {x}),?_⟩
  rw [mul_pow,FPlace.abs_apply,v.norm_pow_localDegree,pow_right_comm,hd,
   ← Nat.cast_pow,← v.q_eq_p_pow,v.q_eq]
  exact e
 have he:v.abs x*(v.p:ℝ)^n=1:=
  (pow_eq_one_iff_of_nonneg (mul_nonneg (v.abs.nonneg _) (by positivity))
   v.localDegree_pos.ne').mp hn
 cases n with
 | zero => simp [h.ne] at he
 | succ n =>
   rw [← one_div,le_div_iff₀ (Ink.p_pos _),← he]
   exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast v.p.2.one_lt.le)
    (by simp)) (v.abs.nonneg _)
private lemma frob_near [IsGalois ℚ K] (hun:v.ramificationIdx ℚ=1)
  (n:ℕ) {x:K} (hx:IsIntegral ℤ x):
  v.abs ((v.frobOver ℚ ^ n) x-x^(v.p:ℕ)^n)≤(v.p:ℝ)⁻¹:=by
 have h:=gap v hun (v.frobOver_pow ℚ n ⟨x,hx⟩)
 rw [v.below_rat] at h
 exact h
private lemma residue_separates [IsGalois ℚ K] (hun:v.ramificationIdx ℚ=1)
  {g k:Gal(K/ℚ)} (hne:g≠k):
  ∃ x:𝓞 K,1≤v.abs (g x-k x):=by
 have hu:v.inertiaOver ℚ=⊥:=by
  rw [← Subgroup.card_eq_one,v.card_inertiaOver ℚ,hun]
 by_contra! h
 have e:g*k⁻¹∈v.inertiaOver ℚ:=
  (v.mul_inv_mem_inertiaOver_iff ℚ g k).mpr fun x => (v.abs_lt_one_iff_mem _).mp (h x)
 rw [hu,Subgroup.mem_bot,mul_inv_eq_one] at e
 exact hne e
end
end Slot
namespace Model.Shade
variable {F E:Level} (s:Shade F) (v:FPlace F)
lemma small:Echo.Small (s.branch v):=by
 intro x
 rw [norm_branch]
 exact v.abs_le_one ⟨_,IsIntegral.map s.τ x.2⟩
private lemma advance_all (n:ℕ):
  let σ:=(ofTint .all trivial).branch v
  Echo.Advance σ σ n:=by
 intro σ x
 let s:Shade F:=ofTint .all trivial
 let y:=(x:s.K)
 obtain ⟨a,ha⟩ : ∃ a:ℚ,algebraMap ℚ s.K a=y:=by
  obtain ⟨a,ha⟩:=y.2
  exact ⟨a,Subtype.ext ha⟩
 have hi:IsIntegral ℤ a:=by
  rw [← isIntegral_algebraMap_iff (A:=ℚ) (B:=s.K),ha]
  exact x.2
 rw [← map_pow,← map_sub,norm_branch]
 change v.abs (s.τ (y-y^(v.p:ℕ)^n))≤_
 rw [← ha,map_sub,map_pow,s.τ.commutes,
  ← map_pow,← map_sub,v.abs_algebraMap]
 have h:=frob_near (v.below ℚ) (v.below ℚ).ramificationIdx_self n hi
 rw [v.p_below ℚ,Subsingleton.elim ((v.below ℚ).frobOver ℚ ^ n) 1] at h
 exact h
def selected (h:E≤F) (g:E.G):E →+* CPlus v.p:=
 (ofTint (.single E g) h).branch v
lemma residue (h:E≤F) (hun:E.Unram v.p) {g k:E.G} (hne:g≠k):
  ∃ x:𝓞 E,1 ≤ ‖selected v h g x-selected v h k x‖ := by
 let:=(Level.incl h).toAlgebra
 have hu:(v.below E).ramificationIdx ℚ=1:=by
  rw [← Level.unram_iff_ramificationIdx,v.p_below E]
  exact hun
 obtain ⟨x,hx⟩:=residue_separates (v.below E) hu (inv_injective.ne hne)
 refine ⟨x,?_⟩
 change 1 ≤ ‖CPlus.embed v (algebraMap E F (g⁻¹ x)) -
  CPlus.embed v (algebraMap E F (k⁻¹ x))‖
 rw [← map_sub,← map_sub,CPlus.norm_embed,← FPlace.abs_apply,v.abs_algebraMap]
 exact hx
lemma pair_all (j i:ℤ):
  let σ:=(ofTint .all trivial).branch v
  Echo.Pair j σ (j-i) σ:=by
 intro
 rcases le_total 0 i with hi|hi
 · exact Or.inr ⟨i.toNat,by omega,advance_all v _⟩
 · exact Or.inl ⟨(-i).toNat,by omega,advance_all v _⟩
lemma pair_selected (h:E≤F) (w:FPlace E)
  (hw:InPart v (.single E w)) (hun:E.Unram w.p) (g:E.G) (j i:ℤ):
  Echo.Pair j (selected v h g) (j-i) (selected v h (g*w.frobOver ℚ ^ i)):=by
 let:=(Level.incl h).toAlgebra
 obtain rfl:v.below E=w:=by
  obtain ⟨_,hw⟩:=hw
  exact Place.finite.inj hw
 let z:=(v.below E).frobOver ℚ
 have aux (g k:E.G) (n:ℕ) (he:z^n*g⁻¹=k⁻¹):
   Echo.Advance (selected v h g) (selected v h k) n:=by
  intro x
  change ‖CPlus.embed v (algebraMap E F (k⁻¹ x)) -
   CPlus.embed v (algebraMap E F (g⁻¹ x))^(v.p:ℕ)^n‖ ≤ _
  rw [← map_pow,← map_sub,← map_pow,← map_sub,CPlus.norm_embed,
   ← FPlace.abs_apply,v.abs_algebraMap,← he,AlgEquiv.mul_apply,
   ← v.p_below E]
  exact frob_near _ ((Level.unram_iff_ramificationIdx _).mp hun) n
   (IsIntegral.map g⁻¹ x.2)
 change Echo.Pair j _ (j-i) (selected v h (g*z^i))
 rcases le_total 0 i with hi|hi
 · refine Or.inr ⟨i.toNat,by omega,aux _ _ _ ?_⟩
   rw [← zpow_natCast,Int.toNat_of_nonneg hi]
   group
 · refine Or.inl ⟨(-i).toNat,by omega,aux _ _ _ ?_⟩
   rw [← zpow_natCast,Int.toNat_of_nonneg (by omega:0 ≤ -i)]
   group
end CurveBSD.BSD.H.Model.Shade
end
section
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
open Real NumberField
namespace Slice
section Slab
variable {p:Nat.Primes} {R:Type*} [CommRing R] [Algebra (Ink p) R]
 {a b x:R} {t d:ℝ} {m l q:ℕ}
lemma slab_pow_mul (hx:x∈slab p a t) (ht:0≤t)
  (hd:d≤(m+l+1-(q:ℝ))*t):
  x^m*a^l∈slab p (a^q) d:=by
 obtain ⟨y,z,rfl⟩:=(mem_slab p).mp hx
 rw [Algebra.smul_def,add_pow,Finset.sum_mul]
 refine Ideal.sum_mem _ fun i hi => ?_
 rw [mul_pow,mul_pow]
 rcases le_or_gt q (i+l) with h|h
 · refine Ideal.mem_of_dvd _ ((pow_dvd_pow a h).trans ?_) (slab_mem p _ d)
   rw [pow_add]
   exact mul_dvd_mul_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
 · have hi : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
   have hq:(i:ℝ)+l+1≤q:=by exact_mod_cast h
   have e:d≤((m-i:ℕ):ℝ)*t:=hd.trans <| mul_le_mul_of_nonneg_right
    (by rw [Nat.cast_sub hi]; linarith only [hq]) ht
   refine Ideal.mem_of_dvd _ ((map_dvd _ (Ink.shade_dvd p e)).trans ?_) (shade_mem_slab p _ d)
   rw [Ink.shade_nat_mul,map_pow]
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _) _
lemma slab_mul {y:R} (hx:y*a∈slab p b d) (hy:x∈slab p a d):
  y*x∈slab p b d:=by
 obtain ⟨z,w,rfl⟩:=(mem_slab p).mp hy
 rw [Algebra.smul_def,mul_add,← mul_assoc]
 exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx)
  (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (shade_mem_slab p _ _)))
lemma slab_coprime (h:IsCoprime a b):slab p a t⊔slab p b d=⊤:=by
 obtain ⟨x,y,e⟩:=h
 rw [Ideal.eq_top_iff_one,← e]
 exact Ideal.add_mem _
  (Ideal.mul_mem_left _ _ ((show slab p a t≤_ from le_sup_left) (slab_mem p _ _)))
  (Ideal.mul_mem_left _ _ ((show slab p b d≤_ from le_sup_right) (slab_mem p _ _)))
lemma slab_cancel (h:IsCoprime a b) (hx:b*x∈slab p a t):
  x∈slab p a t:=by
 obtain ⟨y,z,e⟩:=h
 rw [← one_mul x,← e,add_mul,mul_assoc z]
 exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (slab_mem p _ _)))
  (Ideal.mul_mem_left _ _ hx)
lemma slab_pow_le (hx:b∈slab p a t) (ht:0≤t)
  (hd:d≤(m+1-(q:ℝ))*t):
  slab p (b^m) d ≤ slab p (a^q) d := by
 refine (slab_le _).mpr ⟨?_,shade_mem_slab _ _ _⟩
 rw [← mul_one (b^m), ← pow_zero a]
 exact slab_pow_mul hx ht (by rwa [Nat.cast_zero,add_zero])
end Slab
section Geometry
variable {p:Nat.Primes} {r:ℝ} {B C:FreqBox} {j j':ℤ}
lemma at_band (hr:0<r):
  r∈slice p B j ↔ -(j*logPeriod p+log r)∈B.band:=by
 rw [mem_slice, ← B.exp_mem (mul_pos (stretch_pos ..) hr),
  Real.log_mul (stretch_pos ..).ne' hr.ne',Real.log_zpow]
 rfl
lemma at_slice {t:ℝ} (h:r∈slice p B j)
  (ht:t≤exp B.x*logPeriod p*r):
  stretch p j*t≤logPeriod p:=by
 refine (mul_le_mul_of_nonneg_left ht (stretch_pos ..).le).trans ?_
 calc
  _=stretch p j*r*(exp B.x*logPeriod p):=by ring
  _≤exp (-B.x)*(exp B.x*logPeriod p):=mul_le_mul_of_nonneg_right
   ((mem_slice ..).mp h).2 (mul_nonneg (exp_pos _).le (logPeriod_pos _).le)
  _=_:=by rw [exp_neg,inv_mul_cancel_left₀ (exp_pos _).ne']
lemma trans_slice {i:ℤ} (hr:0<r)
  (band:(B.trans (i*logPeriod p)).band=C.band)
  (h:r∈slice p B j):r∈slice p C (j-i):=by
 rw [at_band hr,← band,B.mem_trans_band,Int.cast_sub,
  show -(((j:ℝ)-i)*logPeriod p+log r)-i*logPeriod p = -(j*logPeriod p+log r)
   by ring]
 exact (at_band hr).mp h
lemma period_unique {x:ℝ}
  (h : -(j*logPeriod p+log r)∈Set.Ico x (x+logPeriod p))
  (h' : -(j'*logPeriod p+log r)∈Set.Ico x (x+logPeriod p)):j=j':=by
 suffices (j:ℝ)<j'+1∧(j':ℝ)<j+1 by
  have:j<j'+1∧j'<j+1:=by exact_mod_cast this
  omega
 constructor <;> apply lt_of_mul_lt_mul_right _ (logPeriod_pos p).le <;>
  linarith only [h.1,h.2,h'.1,h'.2]
end Geometry
section Rounding
variable (σ:Scale) (n:ℕ)
lemma le_round (x:ℝ):σ.k n*x≤rounds σ x n:=Nat.le_ceil _
lemma round_le {x:ℝ} (hx:0≤x):
  (rounds σ x n:ℝ)≤σ.k n*x+1:=
 (Nat.ceil_lt_add_one (by positivity)).le
end Rounding
variable {F:Level}
section Branch
variable (v:FPlace F)
lemma single_dvd (s:Shade F) {g} (hg:g∈s.colors) (j):
  (.single F g:Shade F).beta v j∣s.beta v j:=by
 let b:F →+* CPlus v.p:=(Shade.single F g).branch v
 have e:s.branch v=b.comp s.incl.toRingHom:=
  RingHom.ext fun x => (congrArg (CPlus.embed v) (s.mem_colors.mp hg x)).symm
 change Twist.raise (Ink v.p) (.id F) (Ink.beta j b) ∣ _
 rw [Twist.raise_id,Shade.beta,e]
 exact Twist.beta_dvd_raise ..
lemma separate {s t:Shade F} (h:Separate v.p s t) (j:ℤ):
  IsCoprime (s.beta v j) (t.beta v j):=by
 obtain ⟨E,he,un,g,k,hne,rfl,rfl⟩:=h
 obtain ⟨x,hx⟩:=Shade.residue v he un hne
 exact (Echo.coprime_beta j ((Shade.ofTint (.single E k) he).small v) hx).map
  (Twist.raise (Ink v.p) (Level.incl he).toRingHom).toRingHom
lemma inc_coprime (s:Shade F) {x:𝓞 s.K} (hx:1≤v.abs (s.τ x)) (j:ℤ):
  IsCoprime (s.beta v j)
   (Twist.inc (Ink v.p) (RingOfIntegers.mapRingHom s.incl.toRingHom x)):=by
 rw [← Twist.raise_inc]
 exact (Echo.coprime_inc j (s.branch v) (by rwa [s.norm_branch])).map _
private lemma mem_raise {K:Type} [Field K] (f:K →+* F)
  {a b:Twist (Ink v.p) K} {t:ℝ}
  (h : ∃ r s,b=a*r+algebraMap _ _ (Ink.shade v.p t)*s):
  Twist.raise (Ink v.p) f b∈slab v.p (Twist.raise (Ink v.p) f a) t:=by
 obtain ⟨r,s,rfl⟩:=h
 rw [map_add,map_mul,map_mul,AlgHom.commutes]
 exact (mem_slab _).mpr ⟨_,_,by rw [Algebra.smul_def]⟩
lemma p_mem (s:Shade F) (j:ℤ) {t:ℝ} (ht:0≤t)
  (h:stretch v.p j*t≤logPeriod v.p):
  (v.p:Twist (Ink v.p) F)∈slab v.p (s.beta v j) t:=by
 have e:=mem_raise v s.incl.toRingHom (Echo.span_p j (s.branch v) ht h)
 rw [map_natCast] at e
 exact e
lemma turn_mem (a:Route) (ok:a.tint.Good F) (hv:InPart v a.sec)
  (hr:a.Unram) (j i:ℤ) {t:ℝ} (ht:0≤t)
  (h:stretch v.p j*t≤logPeriod v.p)
  (h':stretch v.p (j-i)*t≤logPeriod v.p):
  (Shade.ofTint (a.turn i) (a.turn_allowed ok i)).beta v (j-i) ∈
   slab v.p ((Shade.ofTint a.tint ok).beta v j) t:=by
 cases a with
 | whole p =>
   have hs:=(Shade.ofTint .all trivial).small v
   exact mem_raise v _ (Echo.span_echo hs hs (Shade.pair_all v j i) ht h h')
 | single E w g =>
   change E≤F at ok
   have hs (b):Echo.Small (Shade.selected v ok b):=
    (Shade.ofTint (.single E b) ok).small v
   exact mem_raise v (Level.incl ok).toRingHom (Echo.span_echo (hs _) (hs _)
    (Shade.pair_selected v ok w hv hr g j i) ht h h')
end Branch
variable (σ:Scale) (v:FPlace F)
abbrev RingV:=Twist (Ink v.p) F
abbrev ideal (D:ℝ) (B:FreqBox) (s:Shade F) (n:ℕ) (r:ℝ):Ideal (RingV v):=
 cellIdeal v.p σ (s.beta v) D B n r
variable (D:ℝ) {B C:FreqBox} {r:ℝ} (n:ℕ)
lemma ideal_single (s:Shade F) {g} (hg:g∈s.colors):
  ideal σ v D B s n r ≤ ideal σ v D B (.single F g) n r :=
 iInf_mono fun _ => iInf_mono fun _ =>
  slab_mono _ (pow_dvd_pow_of_dvd (single_dvd v s hg _) _) le_rfl
lemma ideal_anti (hr:0<r) (h:B≤C) (s:Shade F):
  ideal σ v D C s n r ≤ ideal σ v D B s n r :=
 iInf_mono fun _ => le_iInf fun hj =>
  iInf_le_of_le ((at_band hr).mpr (h.1 ((at_band hr).mp hj)))
   (slab_mono _ (pow_dvd_pow _ (rounds_mono h.2 n)) le_rfl)
lemma ideal_coprime {x:ℝ} {s t:Shade F} (hr:0<r)
  (hb:B.band⊆Set.Ico x (x+logPeriod v.p))
  (hc:C.band⊆Set.Ico x (x+logPeriod v.p))
  (h:Disjoint B.band C.band∨Separate v.p s t):
  ideal σ v D B s n r⊔ideal σ v D C t n r=⊤:=by
 unfold ideal
 by_cases he : ∀ j,r∉slice v.p B j
 · rw [cell_off _ _ _ _ _ he,top_sup_eq]
 by_cases he' : ∀ j,r∉slice v.p C j
 · rw [cell_off _ _ _ _ _ he',sup_top_eq]
 push Not at he he'
 obtain ⟨j,hj⟩:=he
 obtain ⟨j',hj'⟩:=he'
 rw [cell_on _ _ _ _ _ hj,cell_on _ _ _ _ _ hj']
 rw [at_band hr] at hj hj'
 obtain rfl:=period_unique (hb hj) (hc hj')
 exact slab_coprime (separate v (h.resolve_left (fun h => Set.disjoint_left.mp h hj hj')) j).pow
lemma ideal_cross (hr:0<r)
  (a:Route) (ok:a.tint.Good F) (hv:InPart v a.sec) (hun:a.Unram) (i:ℤ)
  (band:(B.trans (i*logPeriod v.p)).band=C.band)
  (dur:D≤B.crossDur v.p C):
  ideal σ v D C (.ofTint (a.turn i) (a.turn_allowed ok i)) n r ≤
   ideal σ v D B (.ofTint a.tint ok) n r:=by
 let t:=min (exp B.x) (exp C.x)*logPeriod v.p*r
 have hp:=logPeriod_pos v.p
 have ht:0≤t:=by unfold t; positivity
 refine le_iInf₂ fun j hj => ?_
 have hj':=trans_slice hr band hj
 refine iInf₂_le_of_le (j-i) hj' ?_
 refine slab_pow_le (turn_mem v a ok hv hun j i ht (at_slice hj ?_) (at_slice hj' ?_)) ht ?_
 · exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left ..) hp.le) hr.le
 · exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right ..) hp.le) hr.le
 · refine (mul_le_mul_of_nonneg_left dur (by positivity)).trans ?_
   rw [show (σ.k n:ℝ)*r*B.crossDur v.p C =
    (σ.k n*C.h-σ.k n*B.h)*t by unfold FreqBox.crossDur t; ring]
   exact mul_le_mul_of_nonneg_right
    (by linarith only [le_round σ n C.h,round_le σ n B.pos.le]) ht
def drop (x h h':ℝ):ℕ:=
 if h<h' then rounds σ ((D/exp x+(h'-h)*logPeriod v.p)/logPeriod v.p) n else 0
lemma pay {s:Shade F} {h h':ℝ} (hh:0≤h) (hh':0<h')
  {z:RingV v} (hr:0<r)
  (hz : ∀ hh:0<h,z∈ideal σ v D (B.resize h hh) s n r):
  (v.p:RingV v)^drop σ v D n B.x h h'*z∈ideal σ v D (B.resize h' hh') s n r:=by
 rw [drop]
 split
 case isFalse f =>
  have he:=not_lt.mp f
  rw [pow_zero,one_mul]
  have he':B.resize h' hh'≤B.resize h (hh'.trans_le he):=⟨Set.Subset.rfl,he⟩
  exact ideal_anti σ v D n hr he' s (hz (hh'.trans_le he))
 case isTrue =>
  refine Ideal.mem_iInf.mpr fun j => Ideal.mem_iInf.mpr fun hj => ?_
  have he:z∈slab v.p (s.beta v j^rounds σ h n) (σ.k n*r*D):=by
   rcases hh.eq_or_lt with rfl|hpos
   · simp only [rounds,mul_zero,Nat.ceil_zero,pow_zero]
     exact Ideal.mem_of_dvd _ (one_dvd _) (slab_mem _ _ _)
   · exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp (hz hpos) j) hj
  have hp:=logPeriod_pos v.p
  have ht:0≤exp B.x*logPeriod v.p*r:=by positivity
  change r∈slice v.p B j at hj
  refine slab_mul (slab_pow_mul (p_mem v s j ht (at_slice hj le_rfl)) ht ?_) he
  let a:=(D/exp B.x+(h'-h)*logPeriod v.p)/logPeriod v.p
  rw [FreqBox.resize_h]
  calc
   _=(σ.k n*a+σ.k n*h-σ.k n*h')*(exp B.x*logPeriod v.p*r):=by
    unfold a
    field_simp
    ring
   _≤_:=mul_le_mul_of_nonneg_right (by
    change _≤(rounds σ a n:ℝ)+_+_-_
    linarith only [le_round σ n a,le_round σ n h,round_le σ n hh'.le]) ht
lemma ideal_cancel {s:Shade F} {x:𝓞 s.K} (hx:1≤v.abs (s.τ x)) {z:RingV v}
  (hz:Twist.inc _ (RingOfIntegers.mapRingHom s.incl.toRingHom x)*z∈ideal σ v D B s n r):
  z∈ideal σ v D B s n r:=
 Ideal.mem_iInf.mpr fun j => Ideal.mem_iInf.mpr fun h =>
  slab_cancel (inc_coprime v s hx j).pow_left (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hz j) h)
end CurveBSD.BSD.H.Slot.Slice
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
namespace BSD.H.Slot
open P2 P2.Count P2.Primary Model
open CategoryTheory CategoryTheory Limits SharedCat
variable {C:Type*} [Category* C] [Abelian C] [Length C] {X Y:C}
@[simp] lemma codim_top:codim (⊤:Subobject X)=0:=by
 simp [codim,size_top]
@[simp] lemma codim_bot:codim (⊥:Subobject X)=len X:=by simp [codim]
lemma codim_anti:Antitone (codim (X:=X)):=
 fun _ _ h => sub_le_sub_left (size_mono h) _
lemma codim_nonneg (U:Subobject X):0≤codim U:=(codim_top (X:=X)).ge.trans (codim_anti le_top)
lemma codim_le_len (U:Subobject X):codim U≤len X:=(codim_anti bot_le).trans codim_bot.le
lemma eq_of_codim {U V:Subobject X} (h:U≤V) (hr:codim U≤codim V):
  U=V:=eq_of_le_of_size_le h (by unfold codim at hr; linarith only [hr])
@[simp] lemma codim_eq_zero {U:Subobject X}:codim U=0 ↔ U=⊤:=
 ⟨fun h => eq_of_codim le_top (by simp [h]),fun h => h ▸ codim_top⟩
lemma codim_mod (U V:Subobject X):
  codim (U⊓V)+codim (U⊔V)=codim U+codim V:=by
 unfold codim; linarith only [size_inf_add_size_sup U V]
lemma codim_eq_dirDist (U:Subobject X):codim U=dirDist ⊤ U:=by
 simp [codim,dirDist,size_top]
lemma dirDist_of_le {U V:Subobject X} (h:U≤V):
  dirDist V U=codim U-codim V:=by
 rw [dirDist,inf_of_le_right h]; unfold codim; ring
lemma dirDist_eq_codim_sub (U V:Subobject X):
  dirDist V U=codim U-codim (V⊔U):=by
 rw [dirDist_eq_size_sup_sub]; unfold codim; ring
lemma codim_pull_add (f:X ⟶ Y) (V:Subobject Y):
  codim (V.pull f)+codim (Subobject.push f ⊤⊔V)=codim V:=by
 rw [codim_eq_dirDist, ← dirDist_push,dirDist_eq_codim_sub,sub_add_cancel]
lemma codim_pull_le (f:X ⟶ Y) (V:Subobject Y):
  codim (V.pull f)≤codim V:=by
 linarith only [codim_pull_add f V,codim_nonneg (Subobject.push f ⊤⊔V)]
lemma pull_delta (f:X ⟶ Y) {U V:Subobject Y} (h:U≤V):
  codim (U.pull f)-codim (V.pull f)≤codim U-codim V:=by
 rw [← dirDist_of_le h, ← dirDist_of_le (Subobject.pull_mono f h)]
 exact dirDist_pull_le ..
section
variable [Length.Complete C] {ι:Type*}
lemma dirDist_biInf (s:Finset ι) (f g:ι → Subobject X):
  dirDist (⨅ i∈s,f i) (⨅ i∈s,g i) ≤ ∑ i∈s,dirDist (f i) (g i):=by
 classical
 induction s using Finset.induction with
 | empty => simp [dirDist]
 | @insert i s hs ih =>
   rw [Finset.iInf_insert,Finset.iInf_insert,Finset.sum_insert hs]
   exact (dirDist_triangle _ (g i⊓_) _).trans <| add_le_add
    (dirDist_inf_right_le ..) ((dirDist_inf_left_le ..).trans ih)
lemma dirDist_biInf_right (s:Finset ι) (U:Subobject X) (g:ι → Subobject X):
  dirDist U (⨅ i∈s,g i) ≤ ∑ i∈s,dirDist U (g i):=
 (dirDist_mono (le_iInf₂ fun _ _ => (le_refl U)) le_rfl).trans
  (dirDist_biInf s (fun _ => U) g)
lemma codim_biInf_le (s:Finset ι) (g:ι → Subobject X):
  codim (⨅ i∈s,g i) ≤ ∑ i∈s,codim (g i):=by
 simp_rw [codim_eq_dirDist]
 exact dirDist_biInf_right ..
lemma codim_biInf_delta (s:Finset ι) {f g:ι → Subobject X} (h : ∀ i∈s,f i≤g i):
  codim (⨅ i∈s,f i)-codim (⨅ i∈s,g i) ≤
   ∑ i∈s,(codim (f i)-codim (g i)):=by
 rw [← dirDist_of_le (iInf₂_mono h)]
 exact (dirDist_biInf ..).trans_eq <| Finset.sum_congr rfl fun i hi => dirDist_of_le (h i hi)
lemma codim_biInf_enlarge {s:Finset ι} {f g:ι → Subobject X}
  (hr:codim (⨅ i∈s,f i) = ∑ i∈s,codim (f i)) (h : ∀ i∈s,f i≤g i):
  codim (⨅ i∈s,g i) = ∑ i∈s,codim (g i):=by
 refine le_antisymm (codim_biInf_le ..) ?_
 have H:=codim_biInf_delta s h
 rw [hr,Finset.sum_sub_distrib] at H
 linarith only [H]
lemma codim_iInf_le [Fintype ι] (g:ι → Subobject X):
  codim (⨅ i,g i) ≤ ∑ i,codim (g i):=by
 simpa using codim_biInf_le Finset.univ g
lemma codim_iInf_enlarge [Fintype ι] {f g:ι → Subobject X}
  (hr:codim (⨅ i,f i) = ∑ i,codim (f i)) (h : ∀ i,f i≤g i):
  codim (⨅ i,g i) = ∑ i,codim (g i):=by
 simpa using codim_biInf_enlarge (s:=Finset.univ) (by simpa using hr)
  (fun i _ => h i)
end
end BSD.H.Slot
namespace BSD.H2
open P2 P2.Count P2.Primary SharedCat H.Slot
open CategoryTheory CategoryTheory Limits
namespace Cabinet
variable {σ:Scale} (C:Cabinet (CountCat σ))
lemma exact:PreservesFiniteLimits C.inc∧PreservesFiniteColimits C.inc:=by
 refine (C.inc.exact_tfae.out 1 4).mp (fun S hS => ?_)
 obtain ⟨r,hr⟩:=CountCat.split S.f
 have:=hS.mono_f
 have h:S.f ≫ r=𝟙 _:=by
  rw [← cancel_mono S.f,Category.assoc,hr,Category.id_comp]
 exact ((ShortComplex.Splitting.ofExactOfRetraction S hS.exact r h hS.epi_g).map
  C.inc).shortExact
instance:PreservesFiniteLimits C.inc:=C.exact.1
instance:PreservesFiniteColimits C.inc:=C.exact.2
end Cabinet
namespace Atlas
variable {σ:Scale} {V:Type*} {wt:V → ℝ}
 (A:Atlas (CountCat σ) wt) (v:V) {D:ℝ} {X Y:CountCat σ}
lemma codim_red (hD:0≤D) (U:A.gen.Cut X):
  codim (A.red v D U)=D*codim U:=by
 rw [codim,codim,A.len_loc v hD,A.size_red v hD,mul_sub]
lemma red_push_mono (hD:0≤D) (f:X ⟶ Y) [Mono f] (U:A.gen.Cut X):
  A.red v D (A.gen.push f U)=(A.loc v D).push f (A.red v D U):=by
 symm
 refine eq_of_le_of_size_eq (A.push_le_red v hD ..) ?_
 simp only [Cabinet.push,A.size_red v hD,size_push_of_mono]
lemma red_fmap (hD:0≤D) (U:Subobject X):
  A.red v D (U.fmap A.gen.inc)=U.fmap (A.loc v D).inc:=by
 simp only [Subobject.fmap, ← Subobject.push_top]
 exact (A.red_push_mono v hD ..).trans (by rw [A.red_top v hD])
lemma ht_fmap (U:Subobject X):A.ht (U.fmap A.gen.inc)=0:=by
 rw [Subobject.fmap, ← Subobject.push_top]
 exact le_antisymm ((A.ht_push_le U.arrow ⊤).trans (A.ht_top _).le) zero_le
variable {ι:Type*}
end Atlas
end BSD.H2
namespace BSD.H.Slot
open CategoryTheory CategoryTheory SharedCat
variable {C:Type*} [Category* C] [Abelian C] [Length C] {X Y:C}
lemma full_enlarge (f:X ⟶ Y) {U V:Subobject Y} (h:U≤V)
  (hU:codim (U.pull f)=codim U):
  codim (V.pull f)=codim V:=
 le_antisymm (codim_pull_le ..) (by linarith only [hU,pull_delta f h])
end BSD.H.Slot
namespace BSD.H.Slot
open P2 P2.Count P2.Primary Model
variable {σ:Scale} {F:Level} {A:Plan σ F}
lemma band_within (B:FreqBox) (p:Nat.Primes):
  B.band⊆Set.Ico B.x (B.x+logPeriod p):=
 Set.Ico_subset_Ico le_rfl <| by linarith [B.len_le,lt_logPeriod p]
lemma active_width_nonneg {B:FreqBox} {p:Nat.Primes} {u} (h:B.Active p u):0≤u:=
 le_trans (mul_nonneg B.pos.le (logPeriod_pos p).le) h
lemma Pane.codim_eval (P:Pane A) (v) {D} (hD:0≤D)
  (c) {u} (B:FreqBox) (h:B.Active v.p u) (s):
  codim (P.eval v D c u B s)=D*(s.units c*B.μ):=by
 have H:=P.joint v hD c (active_width_nonneg h) ({()}:Finset Unit)
  (fun _ => B) (fun _ => s) ⟨⟨_,fun _ _ => band_within ..⟩,by simp⟩ (fun _ _ => h)
 simpa using H
lemma Pane.joint_univ (P:Pane A) (v) {D} (hD:0≤D) (c) {u} (hu:0≤u)
  {ι:Type} [Fintype ι] (B:ι → FreqBox) (s:ι → Shade F)
  (sep:Independent v.p Finset.univ B s) (act : ∀ i,(B i).Active v.p u):
  codim (⨅ i,P.eval v D c u (B i) (s i)) =
   ∑ i,codim (P.eval v D c u (B i) (s i)):=by
 simp_rw [fun i => P.codim_eval v hD c _ (act i) (s i), ← Finset.mul_sum]
 simpa using P.joint v hD c hu _ B s sep (fun i _ => act i)
end BSD.H.Slot
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory OrderDual
namespace BSD.H.Slot
open SharedCat P2 P2.Count
section
variable {X Y:Type*}
 [CompleteLattice X] [MetricSpace X] [LengthLattice X]
 [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
def Free {ι:Type} [Fintype ι] (x:ι → X):Prop:=
 size (⨆ i,x i) = ∑ i,size (x i)
structure Assembly (measure:X → Y) (P:X → Prop):Prop where
 closed:IsClosed {x | P x}
 join {ι:Type} [Fintype ι] (x y:ι → X)
  (le : ∀ i,x i≤y i) (free:Free fun i => measure (y i)):
  (∀ i,P (x i)) → P (⨆ i,x i)
namespace Assembly
variable {measure:X → Y} {P:X → Prop} (h:Assembly measure P)
include h
omit [LengthLattice X] in
lemma bot:P ⊥:=by
 simpa using h.join (fun _:Empty => ⊥) (fun _ => ⊥) (fun _ => le_rfl)
  (by simp [Free]) nofun
omit [LengthLattice X] in
lemma sup {x y b c:X} (hb:x≤b) (hc:y≤c)
  (hd:Disjoint (measure b) (measure c)) (hx:P x) (hy:P y):P (x⊔y):=by
 have:=h.join (fun t:Bool => cond t x y) (fun t => cond t b c)
  (by rintro (_|_); exact hc; exact hb)
  (by
   rw [Free,iSup_bool_eq,Fintype.sum_bool, ← size_inf_add_size_sup]
   simp [hd.eq_bot])
  (by rintro (_|_); exact hy; exact hx)
 rwa [iSup_bool_eq] at this
lemma masks [CompleteSpace X] {ι M:Type*} [BooleanAlgebra M]
  (age:ι → ℝ) (mask:ι → M) (probe:ι → M → X) (top:M → X)
  (upper : ∀ i m m', m ≤ m' → probe i m ≤ top m')
  (mono : ∀ i j m m', age i ≤ age j → m ≤ m' → probe i m ≤ probe j m')
  (split : ∀ i m m',probe i (m⊔m')=probe i m⊔probe i m')
  (disj : ∀ m,Disjoint (measure (top m)) (measure (top mᶜ)))
  (gen : ∀ i m, m ≤ mask i → P (probe i m)) :
  P (⨆ i,probe i (mask i)):=by
 classical
 suffices fin : ∀ (s : Finset ι) (m : ι → M), m ≤ mask → P (s.sup fun i => probe i (m i)) from
  h.closed.mem_of_tendsto (tendsto_finset_sup _) (.of_forall fun s => fin s mask le_rfl)
 intro s
 induction s using Finset.strongInductionOn with
 | _ s ih =>
   intro m hm
   obtain rfl|hs:=s.eq_empty_or_nonempty
   · rw [Finset.sup_empty]; exact h.bot
   obtain ⟨i,hi,ha⟩:=s.exists_max_image age hs
   let n:=fun j => m j⊓(m i)ᶜ
   have eq:(s.sup fun j => probe j (m j)) =
     probe i (m i)⊔((s.erase i).sup fun j => probe j (n j)):=by
    apply le_antisymm
    · refine Finset.sup_le fun j hj => ?_
      obtain rfl|hne:=eq_or_ne j i
      · exact le_sup_left
      rw [show m j=m j⊓m i⊔n j from by simp [n, ← inf_sup_left],split]
      exact sup_le_sup (mono _ _ _ _ (ha j hj) inf_le_right)
       (Finset.le_sup (f:=fun j => probe j (n j)) (Finset.mem_erase.mpr ⟨hne,hj⟩))
    · exact sup_le (Finset.le_sup (f:=fun j => probe j (m j)) hi)
       (Finset.sup_le fun j hj => (mono j j _ (m j) le_rfl inf_le_left).trans
        (Finset.le_sup (f:=fun j => probe j (m j)) (Finset.mem_of_mem_erase hj)))
   rw [eq]
   exact h.sup (upper _ _ _ le_rfl) (Finset.sup_le fun _ _ => upper _ _ _ inf_le_right)
    (disj _) (gen _ _ (hm i)) (ih _ (s.erase_ssubset hi) _ (fun j => inf_le_left.trans (hm j)))
end Assembly
end
section
variable {C:Type*} [Category* C] [Abelian C] [Length C] {X:C}
lemma size_eq_codim (x:(Subobject X)ᵒᵈ):size x=codim x.ofDual:=
 (size_toDual x.ofDual).trans (by rw [size_top,codim])
variable [Length.Complete C]
lemma free_iff {ι:Type} [Fintype ι] (x:ι → (Subobject X)ᵒᵈ):
  Free x ↔ codim (⨅ i,(x i).ofDual) = ∑ i,codim (x i).ofDual:=by
 simp only [Free,size_eq_codim]
 rfl
lemma Free.shrink {ι:Type} [Fintype ι] {x y:ι → (Subobject X)ᵒᵈ}
  (hy:Free y) (h : ∀ i,x i≤y i):Free x:=
 (free_iff x).mpr (codim_iInf_enlarge ((free_iff y).mp hy) h)
end
end BSD.H.Slot
namespace BSD.H2.Atlas
open SharedCat P2 P2.Count H.Slot
variable {L:Type*} [Category* L] [Preadditive L] {V:Type} {wt:V → ℝ}
 (A:Atlas L wt) (v:V) {t:ℝ} {X:L}
lemma ht_iSup {ι:Type} [Fintype ι] (x:ι → A.Emit X):
  A.ht (⨆ i,x i).ofDual ≤ ∑ i,A.ht (x i).ofDual:=by
 classical
 suffices ∀ s:Finset ι,A.ht (s.sup x).ofDual ≤ ∑ i∈s,A.ht (x i).ofDual by
  simpa only [Finset.sup_eq_iSup,Finset.mem_univ,iSup_true] using this Finset.univ
 intro s
 induction s using Finset.induction with
 | empty => simpa using (A.ht_top X).le
 | @insert i s hi ih =>
   rw [Finset.sup_insert,Finset.sum_insert hi]
   exact (le_trans le_self_add (A.ht_submod (x i).ofDual (s.sup x).ofDual)).trans
    (add_le_add le_rfl ih)
lemma assembly_ht {c:ℝ} (hc:0≤c):
  Assembly id (fun x:A.Emit X => A.ht x.ofDual≤ENNReal.ofReal (size x*c)) where
 closed:=(lowerSemicontinuous_iff_isClosed_epigraph.mp (A.ht_lsc X)).preimage
  (continuous_ofDual.prodMk
   (ENNReal.continuous_ofReal.comp (continuous_size.mul (continuous_const (y:=c)))))
 join x _ le free h:=by
  rw [show size (⨆ i,x i)=_ from free.shrink le,
   Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (size_nonneg _) hc)]
  exact (A.ht_iSup x).trans (Finset.sum_le_sum (fun i _ => h i))
lemma reduce_mono (ht:0≤t):Monotone (A.reduce v t (X:=X)):=
 fun _ _ h => A.red_mono v ht h
lemma size_reduce (ht:0≤t) (x:A.Emit X):
  size (A.reduce v t x)=t*size x:=by
 simp only [size_eq_codim,codim,reduce,A.len_loc v ht,ofDual_toDual,A.size_red v ht,mul_sub]
lemma reduce_iSup (ht:0≤t) {ι:Type} [Fintype ι] (x:ι → A.Emit X)
  (h:Free fun i => A.reduce v t (x i)):
  A.reduce v t (⨆ i,x i) = ⨆ i,A.reduce v t (x i):=by
 symm
 apply eq_of_le_of_size_le (iSup_le fun i => A.reduce_mono v ht (le_iSup x i))
 unfold H.Slot.Free at h
 rw [h]
 simp only [A.size_reduce v ht, ← Finset.mul_sum]
 refine mul_le_mul_of_nonneg_left ?_ ht
 simp only [size_eq_codim]
 exact codim_iInf_le _
lemma assembly_reduce (ht:0≤t) (z:A.LocalEmit v t X):
  Assembly (A.reduce v t) (fun x => A.reduce v t x≤z) where
 closed:=by
  apply isClosed_le _ continuous_const
  exact (LipschitzWith.of_dist_le_mul (K:=⟨t,ht⟩)
   (fun x y => A.dist_red v ht x.ofDual y.ofDual)).continuous
 join x _ le free h:=(A.reduce_iSup v ht x
  (free.shrink (fun i => A.reduce_mono v ht (le i)))).le.trans (iSup_le h)
lemma reduce_split (ht:0≤t) {x y:A.Emit X} (hd:Disjoint x y)
  {a b:A.LocalEmit v t X} (ha:a≤A.reduce v t x) (hb:b≤A.reduce v t y)
  (h:A.reduce v t (x⊔y)≤a⊔b):
  a=A.reduce v t x∧b=A.reduce v t y ∧
   Disjoint (A.reduce v t x) (A.reduce v t y):=by
 have he:size (A.reduce v t (x⊔y))=size (A.reduce v t x)+size (A.reduce v t y):=by
  simp only [A.size_reduce v ht, ← mul_add, ← size_inf_add_size_sup x y,hd.eq_bot,
   size_bot,zero_add]
 have he':=size_inf_add_size_sup a b
 have ht':=size_nonneg (a⊓b)
 have ha':=size_mono ha
 have hb':=size_mono hb
 have h':=size_mono h
 obtain rfl:=eq_of_le_of_size_le ha (by linarith only [ha',hb',he,he',ht',h'])
 obtain rfl:=eq_of_le_of_size_le hb (by linarith only [ha',hb',he,he',ht',h'])
 exact ⟨rfl,rfl,disjoint_iff.mpr (size_eq_zero.mp (by linarith only [he,he',ht',h']))⟩
end BSD.H2.Atlas
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
open CategoryTheory CategoryTheory Filter Real NumberField
open scoped Classical
variable {σ:Scale} (F:Level) (c:Coords σ) (p:Nat.Primes)
 {u v w:ℝ}
lemma allowed_one (h:u≤v):Allowed σ F (v-u) (1:Mat c c):=
 Allowed.one (sub_nonneg.mpr h)
lemma widen_id:widen F c u u=𝟙 _:=feed_one
variable {F c} in
lemma widen_feed {d:Coords σ} (h:u≤v) {M:Mat c d} (hM:Allowed σ F (w-v) M):
  widen F c u v ≫ feed F v w M=feed F u w M:=by
 simp [widen,feed_comp (allowed_one F c h) hM]
variable {F c} in
lemma feed_widen {d:Coords σ} {M:Mat c d} (hM:Allowed σ F (v-u) M) (h:v≤w):
  feed F u v M ≫ widen F d v w=feed F u w M:=by
 simp [widen,feed_comp hM (allowed_one F d h)]
variable (σ) in
lemma eventually_rounds {ε:ℝ} (hε:0<ε) (t:ℝ):
  ∀ᶠ n in σ.f,t≤σ.k n*ε:=by
 filter_upwards [(tendsto_natCast_atTop_atTop.comp σ.k_top).eventually
  (eventually_ge_atTop (t/ε))] with n hn
 exact (div_le_iff₀ hε).mp hn
section
variable (σ) (n:ℕ)
lemma expo_lower (u:ℝ):σ.k n*u≤expo σ p u n*logPeriod p:=by
 rw [← div_le_iff₀ (logPeriod_pos p),mul_div_assoc]
 exact Nat.le_ceil _
lemma expo_upper (hu:0≤u) {ε:ℝ} (h:logPeriod p≤σ.k n*ε):
  (expo σ p u n:ℝ)*logPeriod p≤σ.k n*(u+ε):=by
 have hp:=logPeriod_pos p
 refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hp.le).trans ?_
 rw [add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne',one_mul,mul_add]
 exact add_le_add le_rfl h
lemma inv_pow_exp (m:ℕ):(p:ℝ)⁻¹^m=exp (-(m*logPeriod p)):=by
 rw [logPeriod,exp_neg,exp_nat_mul,exp_log (by exact_mod_cast p.2.pos),inv_pow]
lemma inv_pow_bound (hu:0≤u) {ε:ℝ} (h:logPeriod p≤σ.k n*ε):
  exp (-(σ.k n:ℝ)*(u+ε))≤(p:ℝ)⁻¹^expo σ p u n:=by
 rw [inv_pow_exp,neg_mul,exp_le_exp,neg_le_neg_iff]
 exact expo_upper σ p n hu h
end
def radInt (u:ℝ):Mat c c (𝓞 F):=
 fun n => ((p:𝓞 F)^expo σ p u n)•(1:Matrix (c n) (c n) (𝓞 F))
lemma radMap_entry (n i j):radMap c p u n i j =
  if i=j then (p:Qbar)^expo σ p u n else 0:=by
 simp [radMap,Matrix.smul_apply,Matrix.one_apply]
lemma radInt_spec (n i j):
  (radInt F c p u n i j:Qbar)=radMap c p u n i j:=by
 let f:=(algebraMap F Qbar).comp (algebraMap (𝓞 F) F)
 change f ((p:𝓞 F)^expo σ p u n•(1:Matrix (c n) (c n) (𝓞 F)) i j)=_
 rw [radMap_entry]
 simp [Matrix.one_apply,apply_ite f]
lemma radInt_vec {R:Type*} [CommRing R] (f:𝓞 F →+* R) (n) (x:c n → R) (i):
  ((radInt F c p u n).map f).mulVec x i=p^expo σ p u n*x i:=by
 have e:((radInt F c p u n).map f)=((p:R)^expo σ p u n) •
   (1:Matrix (c n) (c n) R):=by
  ext k j
  simp [radInt,Matrix.one_apply,apply_ite f]
 rw [e,Matrix.smul_mulVec,Matrix.one_mulVec]
 rfl
private lemma av (z : AbsPlace) (m : ℕ) : z.abs m ≤ m := by
 induction m with
 | zero => simp
 | succ m ih =>
   rw [Nat.cast_succ,Nat.cast_succ]
   exact (z.abs.add_le ..).trans (add_le_add ih (map_one z.abs).le)
lemma allowed_radMap (hu:0≤u):Allowed σ F u (radMap c p u):=by
 have hi (n i j):IsIntegral ℤ (radMap c p u n i j):=by
  rw [radMap_entry]
  split
  · exact (isIntegral_natCast (R:=ℤ) _).pow _
  · exact isIntegral_zero
 refine ⟨⟨Eventually.of_forall ?_, ?_, ?_⟩,Eventually.of_forall hi⟩
 · rintro n ⟨i,j⟩
   beta_reduce
   rw [← radInt_spec F]
   exact Subtype.property _
 · intro z ε he
   filter_upwards [eventually_rounds σ he (logPeriod p)] with n hn
   rintro ⟨i,j⟩
   rw [Scale.rad,Pole.smul_apply,Pole.H_inl]
   split
   · rw [mul_one,radMap_entry]
     split
     · rw [map_pow]
       refine (pow_le_pow_left₀ (z.abs.nonneg _) (av z p.val) _).trans ?_
       rw [← exp_log (by exact_mod_cast p.2.pos:(0:ℝ)<p), ← exp_nat_mul,exp_le_exp]
       exact expo_upper σ p n hu hn
     · rw [map_zero]
       positivity
   · refine (AbsPlace.abs_le_one ‹_› (hi ..)).trans ?_
     rw [one_le_exp_iff,mul_zero,zero_add]
     positivity
 · exact ⟨{.infinite ratInf},Eventually.of_forall fun _ _ z h =>
    AbsPlace.abs_le_one (fun hz:z.IsArch => h (Finset.mem_singleton.mpr
     (show z.base = .infinite ratInf from hz))) (hi ..)⟩
end CurveBSD.BSD.H.Slot
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
open H2 SharedCat CategoryTheory CategoryTheory Limits Real
open scoped Classical ENNReal
def two:Nat.Primes:=⟨2,Nat.prime_two⟩
lemma log_two:logPeriod two=log 2:=by simp [logPeriod,two]
lemma prime_surj (F:Level) (p:Nat.Primes) : ∃ v:FPlace F,v.p=p:=by
 obtain ⟨v,hv⟩:=FPlace.below_surjective ℚ F (ratPlace p)
 exact ⟨v,by rw [← v.p_below ℚ,hv]; rfl⟩
namespace Harbor
variable {σ:Scale} {F:Level} {A:Plan σ F} {t:Tariff} (H:Harbor A t)
 {c d:Coords σ} {u w:ℝ} {v:FPlace F} {B:FreqBox} {s:Shade F}
include H in
lemma len_wire (c) (hu:0≤u):
  len (A.gen.inc.obj (wire F c u))=cap F c*u:=by
 rw [H.lenPres,Primary.len_wire,posPart_of_nonneg hu]
lemma height_top (X:CountCat σ):A.ht (⊤:A.gen.Cut X)≠⊤:=by rw [A.ht_top]; simp
lemma finite_pull {X Y:CountCat σ} (f:X ⟶ Y) {Z:A.gen.Cut Y} (h:A.ht Z≠⊤):
  A.ht (A.gen.pull f Z)≠⊤:=
 ne_top_of_le_ne_top h (A.ht_pull_le f Z)
def Good (B:FreqBox) (s:Shade F) (X:A.gen.Cut (wire F c u)):Prop:=
 A.ht X≠⊤ ∧ ∀ v D,0≤D → A.red v D X≤H.eval v D c u B s
def ker (c:Coords σ) (u:ℝ) (B:FreqBox) (s:Shade F):A.gen.Cut (wire F c u):=
 sSup {X | H.Good B s X}
lemma good_red {X:A.gen.Cut (wire F c u)} (hX:H.Good B s X)
  (hr : codim X ≤ s.units c * B.μ) (ha : B.Active v.p u) {D} (hD : 0 ≤ D) :
  A.red v D X=H.eval v D c u B s:=by
 refine eq_of_codim (hX.2 v D hD) ?_
 rw [A.codim_red v hD,H.codim_eval v hD c B ha]
 exact mul_le_mul_of_nonneg_left hr hD
lemma widen_good (hu:0≤u) (hw:u≤w)
  {X:A.gen.Cut (wire F c w)} (hX:H.Good B s X):
  H.Good B s (A.gen.pull (widen F c u w) X):=by
 refine ⟨finite_pull _ hX.1,fun v D hD => ?_⟩
 rw [← H.through_widen v hD c hu hw]
 exact (A.red_le_pull v hD ..).trans (Subobject.pull_mono _ (hX.2 v D hD))
lemma ker_widen (hu:0≤u) (hw:u≤w) {X:A.gen.Cut (wire F c w)} (hX:H.Good B s X)
  (hr : codim X ≤ s.units c * B.μ) (ha : B.Active v.p w) :
  H.ker c u B s=A.gen.pull (widen F c u w) X:=by
 refine le_antisymm (sSup_le ?_) (le_sSup (H.widen_good hu hw hX))
 intro Y hY
 change H.Good B s Y at hY
 refine A.le_pull_of_red v (F.mass_pos _) _ hY.1 hX.1 fun D hD => ?_
 rw [H.good_red hX hr ha hD.le,H.through_widen v hD.le c hu hw]
 exact hY.2 v D hD.le
lemma price_nonneg {h} (hh:Generators s.K h) (hu:0≤u):
  0≤t.price s h B (s.units c) u:=
 mul_nonneg (mul_nonneg (s.units_nonneg c) B.ν_pos.le)
  (add_nonneg hu (mul_nonneg B.pos.le (t.error_pos B hh).le))
lemma wide (c) (B:FreqBox) (hw:B.h*log 2<w) (s) {h} (hh:Generators s.K h):
  H.Good B s (H.ker c w B s)∧codim (H.ker c w B s)=s.units c*B.μ ∧
   (A.ht (H.ker c w B s)).toReal≤t.price s h B (s.units c) w:=by
 obtain ⟨v,hv⟩:=prime_surj F two
 have ha:B.Active v.p w:=by rw [FreqBox.Active,hv,log_two]; exact hw.le
 have h₀:=active_width_nonneg ha
 obtain ⟨X,hr,hc,hrd⟩:=H.cutWitness c B s h hh w hw
 have hg:H.Good B s X:=⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc,hrd⟩
 rw [H.ker_widen h₀ le_rfl hg hr.le ha,widen_id,Cabinet.pull,
  A.gen.inc.map_id,Subobject.pull_id]
 exact ⟨hg,hr,(ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans
  (ENNReal.toReal_ofReal (price_nonneg hh h₀)).le⟩
lemma wide_exists (u:ℝ) (B:FreqBox) (p:Nat.Primes):
  ∃ w,u<w∧B.h*log 2<w∧B.Active p w:=by
 obtain ⟨w,hw⟩:=exists_gt (max u (max (B.h*log 2) (B.h*logPeriod p)))
 rw [max_lt_iff,max_lt_iff] at hw
 exact ⟨w,hw.1,hw.2.1,hw.2.2.le⟩
lemma ker_spec (c) (hu:0≤u) (B s):
  H.Good B s (H.ker c u B s) ∧ codim (H.ker c u B s) ≤ s.units c * B.μ := by
 obtain ⟨v,_⟩:=prime_surj F two
 obtain ⟨w,h,wid,ha⟩:=wide_exists u B v.p
 obtain ⟨hg,hr,_⟩:=H.wide c B wid s (Tariff.gens_spec _)
 rw [H.ker_widen hu h.le hg hr.le ha]
 exact ⟨H.widen_good hu h.le hg,(codim_pull_le ..).trans_eq hr⟩
lemma finite (c) (hu:0≤u) (B s):A.ht (H.ker c u B s)≠⊤:=
 (H.ker_spec c hu B s).1.1
lemma codim_le (c) (hu : 0 ≤ u) (B s) : codim (H.ker c u B s) ≤ s.units c * B.μ :=
 (H.ker_spec c hu B s).2
lemma red_le (v) {D} (hD:0≤D) (c) (hu:0≤u) (B s):
  A.red v D (H.ker c u B s)≤H.eval v D c u B s:=
 (H.ker_spec c hu B s).1.2 v D hD
lemma red_eq (v) {D} (hD:0≤D) (c) (B:FreqBox) (ha:B.Active v.p u) (s):
  A.red v D (H.ker c u B s)=H.eval v D c u B s:=
 let h:=H.ker_spec c (active_width_nonneg ha) B s
 H.good_red h.1 h.2 ha hD
lemma codim_active (c) (B:FreqBox) {p} (ha:B.Active p u) (s):
  codim (H.ker c u B s)=s.units c*B.μ:=by
 obtain ⟨v,rfl⟩:=prime_surj F p
 have e:=H.codim_eval v zero_le_one c B ha s
 rwa [← H.red_eq v zero_le_one c B ha,A.codim_red v zero_le_one,one_mul,one_mul] at e
lemma pb_comp (C:Cabinet (CountCat σ)) {X Y Z} (f:X ⟶ Y) (g:Y ⟶ Z) (U:C.Cut Z):
  C.pull (f ≫ g) U=C.pull f (C.pull g U):=by
 rw [Cabinet.pull,C.inc.map_comp,Subobject.pull_comp]
lemma le_pull (hu:0≤u) {X:CountCat σ} (f:X ⟶ wire F c u) {Y:A.gen.Cut X}
  (hy:A.ht Y≠⊤)
  (h : ∀ D,0≤D → A.red v D Y≤(A.loc v D).pull f (H.eval v D c u B s)):
  Y≤A.gen.pull f (H.ker c u B s):=by
 obtain ⟨w,hw,_,ha⟩:=wide_exists u B v.p
 obtain ⟨hg,hr⟩:=H.ker_spec c (active_width_nonneg ha) B s
 rw [H.ker_widen hu hw.le hg hr ha,← pb_comp]
 refine A.le_pull_of_red v (F.mass_pos _) _ hy hg.1 fun D hD => ?_
 rw [pb_comp,H.red_eq v hD.le c B ha,H.through_widen v hD.le c hu hw.le]
 exact h D hD.le
lemma le_ker (hu:0≤u) {Y:A.gen.Cut (wire F c u)} (hy:A.ht Y≠⊤)
  (h : ∀ D,0≤D → A.red v D Y≤H.eval v D c u B s):
  Y≤H.ker c u B s:=by
 simpa [Cabinet.pull] using H.le_pull (v:=v) (B:=B) (s:=s) hu (𝟙 _) hy
  (by simpa [Cabinet.pull])
lemma anti_ker (c) (hu:0≤u) {C} (h:B≤C) (s):
  H.ker c u C s≤H.ker c u B s:=by
 obtain ⟨v,_⟩:=prime_surj F two
 exact H.le_ker hu (H.finite _ hu _ _) fun D hD =>
  (H.red_le v hD c hu C s).trans (H.anti v hD c hu h s)
lemma ker_single (c) (hu:0≤u) (B) (s:Shade F) {g} (h:g∈s.colors):
  H.ker c u B s≤H.ker c u B (.single F g):=by
 obtain ⟨v,_⟩:=prime_surj F two
 exact H.le_ker hu (H.finite _ hu _ _) fun D hD =>
  (H.red_le v hD c hu B s).trans (H.le_single v hD c hu B s h)
lemma le_pull_feed (hu:0≤u) (hw:u≤w) {M:Mat c d} (hM:Allowed σ F (w-u) M) (B s):
  H.ker c u B s≤A.gen.pull (feed F u w M) (H.ker d w B s):=by
 obtain ⟨v,_⟩:=prime_surj F two
 exact H.le_pull (hu.trans hw) _ (H.finite c hu B s) fun D hD =>
  (H.red_le v hD c hu B s).trans (H.through v hD hu hw hM B s)
lemma pull_of_exact (hu:0≤u) (hw:0≤w) (f:wire F c u ⟶ wire F d w)
  (he : ∀ D,0≤D → (A.loc v D).pull f (H.eval v D d w B s)=H.eval v D c u B s):
  A.gen.pull f (H.ker d w B s)=H.ker c u B s:=by
 apply le_antisymm
 · refine H.le_ker (v:=v) hu (finite_pull f (H.finite d hw B s)) fun D hD => ?_
   rw [← he D hD]
   exact (A.red_le_pull v hD ..).trans (Subobject.pull_mono _ (H.red_le v hD d hw B s))
 · exact H.le_pull hw f (H.finite c hu B s) fun D hD =>
    (H.red_le v hD c hu B s).trans_eq (he D hD).symm
lemma pull_widen (c) (hu:0≤u) (hw:u≤w) (B s):
  A.gen.pull (widen F c u w) (H.ker c w B s)=H.ker c u B s:=by
 obtain ⟨v,_⟩:=prime_surj F two
 exact H.pull_of_exact hu (hu.trans hw) _ fun D hD => H.through_widen v hD c hu hw B s
lemma pull_radix (c) (hu:0≤u) (hw:u≤w) (p:Nat.Primes) (B s):
  A.gen.pull (radix F c p u w) (H.ker c w B s)=H.ker c u B s:=by
 obtain ⟨q,hq⟩:=exists_ne p
 obtain ⟨v,rfl⟩:=prime_surj F q
 exact H.pull_of_exact hu (hu.trans hw) _ fun D hD =>
  H.reflects v D hD c B s u w hu hw p hq.symm
variable {ι:Type} (I:Finset ι) (B:ι → FreqBox) (s:ι → Shade F)
abbrev meet (c) (u) := ⨅ i∈I,H.ker c u (B i) (s i)
lemma codim_meet_le (c) (hu:0≤u):
  codim (H.meet I B s c u) ≤ ∑ i∈I,(s i).units c*(B i).μ:=
 (codim_biInf_le ..).trans (Finset.sum_le_sum fun _ _ => H.codim_le _ hu _ _)
lemma finite_meet (c) (hu:0≤u):A.ht (H.meet I B s c u)≠⊤:=by
 unfold meet
 induction I using Finset.induction with
 | empty => simpa using (height_top (A:=A) (wire F c u))
 | insert _ _ _ ih =>
   rw [Finset.iInf_insert]
   exact A.ht_inf_ne_top (H.finite _ hu _ _) ih
lemma red_meet_le (v) {D} (hD:0≤D) (c) (hu:0≤u):
  A.red v D (H.meet I B s c u) ≤ ⨅ i∈I,H.eval v D c u (B i) (s i):=
 le_iInf₂ fun i hi =>
  (A.red_mono v hD (iInf₂_le i hi)).trans (H.red_le v hD c hu (B i) (s i))
lemma red_meet (v) {D} (hD:0≤D) (c) (hu:0≤u)
  (sep:Independent v.p I B s) (act : ∀ i∈I,(B i).Active v.p u):
  A.red v D (H.meet I B s c u) = ⨅ i∈I,H.eval v D c u (B i) (s i):=by
 refine eq_of_codim (H.red_meet_le I B s v hD c hu) ?_
 rw [A.codim_red v hD,H.joint v hD c hu I B s sep act]
 exact mul_le_mul_of_nonneg_left (H.codim_meet_le I B s c hu) hD
lemma codim_meet (c) (hu:0≤u) {p} (sep:Independent p I B s)
  (act : ∀ i∈I,(B i).Active p u):
  codim (H.meet I B s c u) = ∑ i∈I,(s i).units c*(B i).μ:=by
 obtain ⟨v,rfl⟩:=prime_surj F p
 have he:=H.joint v zero_le_one c hu I B s sep act
 rwa [← H.red_meet I B s v zero_le_one c hu sep act,A.codim_red v zero_le_one,
  one_mul,one_mul] at he
lemma pull_widen_meet (c) (hu:0≤u) (hw:u≤w):
  A.gen.pull (widen F c u w) (H.meet I B s c w)=H.meet I B s c u:=by
 unfold meet Cabinet.pull
 simp only [Subobject.pull_iInf]
 exact iInf_congr fun _ => iInf_congr (fun _ => H.pull_widen _ hu hw _ _)
lemma codim_meet_mono (c) (hu:0≤u) (hw:u≤w):
  codim (H.meet I B s c u)≤codim (H.meet I B s c w):=by
 rw [← H.pull_widen_meet I B s c hu hw]
 exact codim_pull_le ..
end CurveBSD.BSD.H.Slot.Harbor
end
namespace CurveBSD.BSD.H.Model
open P2 P2.Primary P2.Count
open scoped Classical
variable {σ:Scale} {F:Level} {c:Coords σ} {ι:Type} {l:Loom ι c}
structure Chips (a:l.Pattern F) (t:Tariff) (r:ℝ) where
 ι:Type
 [finite:Finite ι]
 σ:ι → Shade F
 cheap (i) : ∃ H,Generators (σ i).K H∧t.C*((σ i).deg:ℝ)^t.A*H≤r
 disj {i j} (hne:i≠j):Disjoint (σ i).colors (σ j).colors
 cover {g} (hg:g∈a.tint) : ∃ i,g∈(σ i).colors
 sub (i):(σ i).colors⊆a.tint
 label_eq {i g g'} (hg:g∈(σ i).colors) (hg':g'∈(σ i).colors):
  a.labels g=a.labels g'
noncomputable instance projection2709L31p1:BsdAux.TypeOf (@Chips.finite) := @Chips.finite
def Tariff.key (t:Tariff):ℕ:=(pow_unbounded_of_one_lt t.C one_lt_two).choose+t.A
namespace Chips
open IntermediateField
private lemma tariff_bound (t:Tariff) (s:Sticker):
  t.C*(s.degree:ℝ)^t.A≤(2+s.degree+(s.card:ℝ))^t.key:=by
 rw [Tariff.key,pow_add]
 have hc:=(pow_unbounded_of_one_lt t.C one_lt_two).choose_spec.le
 refine mul_le_mul (hc.trans (pow_le_pow_left₀ (by norm_num) ?_ _)) ?_
  (by positivity) (by positivity)
 · exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
 · exact pow_le_pow_left₀ (by positivity)
    (le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))) _
variable {s:Sticker} (hs:s.Valid F)
private abbrev K (s:Sticker):=adjoin ℚ (s:Set Qbar)
private def incl:K s →ₐ[ℚ] F:=inclusion (adjoin_le_iff.mpr (fun x hx ↦ hs.1 x hx))
private def tag (g:F.G) (x:K s):F:=g (incl hs x)
private lemma matches_tag {a:l.Pattern F} (hd:l.Settles s a)
  {g g':F.G} (h:tag hs g=tag hs g'):l.Match a a g g':=by
 obtain ⟨z,rfl⟩:=F.surjective_res g
 obtain ⟨z',rfl⟩:=F.surjective_res g'
 apply hd
 intro x hx
 let y:K s:=⟨x,subset_adjoin ℚ _ hx⟩
 change z (incl hs y)=z' (incl hs y)
 rw [← Level.coe_res, ← Level.coe_res]
 exact congrArg Subtype.val (congrFun h y)
private lemma exists_shade (t:Tariff) (g:F.G):
  ∃ b:Shade F,
   (∀ g',g'∈b.colors ↔ tag hs g'=tag hs g) ∧
   ∃ H, Generators b.K H ∧ t.C * (b.deg : ℝ) ^ t.A * H ≤ s.price t.key := by
 obtain ⟨z,rfl⟩:=F.surjective_res g
 let L:=(K s).map z.toAlgHom
 let e:=(K s).equivMap z.toAlgHom
 have hL:L≤F.toIntermediateField:=by
  rintro _ ⟨x,hx,rfl⟩
  let y:=incl hs ⟨x,hx⟩
  change z y∈_
  rw [← Level.coe_res]
  exact Subtype.property _
 let b:Shade F:=⟨L,hL,(incl hs).comp e.symm.toAlgHom⟩
 refine ⟨b,fun g' ↦ ?_, ?_⟩
 · rw [Shade.mem_colors,funext_iff]
   change (∀ x:L,_=incl hs (e.symm x)) ↔ _
   rw [e.surjective.forall]
   apply forall_congr'
   intro x
   rw [e.symm_apply_apply]
   have h:b.incl (e x)=(F.res z) (incl hs x):=Subtype.ext (F.coe_res z (incl hs x)).symm
   rw [h,eq_comm]
   exact g'.eq_symm_apply
 · have d:b.deg=s.degree:=e.toLinearEquiv.finrank_eq.symm
   have n:1≤1 + ∑ x∈s,hgt x:=
    le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ hgt_nonneg x)
   refine ⟨_,Generators.of_adjoin n ?_ (adjoin_map ..).symm, ?_⟩
   · rintro _ ⟨x,hx,rfl⟩
     change hgt (z x)≤_
     rw [hgt_conjugate]
     exact le_trans (Finset.single_le_sum (fun y _ ↦ hgt_nonneg y) hx)
      (le_add_of_nonneg_left zero_le_one)
   · rw [d]
     exact mul_le_mul_of_nonneg_right (tariff_bound t s) (zero_le_one.trans n)
end Chips
open Chips
lemma Tariff.chips (t:Tariff) {a:l.Pattern F} {s:Sticker}
  (hs:s.Valid F) (hd:l.Settles s a):
  Nonempty (Chips a t (s.price t.key)):=by
 let f:=tag hs
 let T:=f '' (a.tint:Set F.G)
 have:=(a.tint.finite_toSet.image f).to_subtype
 choose g mem val using fun x:T ↦ x.prop
 choose b hb hc using fun x:T ↦ exists_shade hs t (g x)
 refine ⟨{ ι:=T,σ:=b,cheap:=hc,disj := ?_,cover := ?_,sub := ?_,label_eq := ?_ }⟩
 · intro i j hn
   rw [Finset.disjoint_left]
   intro z hi hj
   exact hn (Subtype.ext ((val i).symm.trans
    (((hb i z).mp hi).symm.trans (((hb j z).mp hj).trans (val j)))))
 · intro z hz
   let i:T:=⟨f z,z,hz,rfl⟩
   exact ⟨i,(hb i z).mpr (val i).symm⟩
 · intro i z hz
   exact (matches_tag hs hd ((hb i z).mp hz)).1.mpr (mem i)
 · intro i z z' hz hz'
   have e (x) (h:x∈(b i).colors):a.labels (g i)=a.labels x:=
    (matches_tag hs hd ((hb i x).mp h).symm).2 (mem i)
   exact (e z hz).symm.trans (e z' hz')
end CurveBSD.BSD.H.Model
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Slot
open CurveBSD
open P2 P2.Count P2.Primary Model
open SharedCat H2 CategoryTheory CategoryTheory Limits Filter Real Topology
open scoped Classical
variable {σ:Scale} {F:Level} {A:Plan σ F} {c d:Coords σ} {u w s:ℝ}
 {v:FPlace F} {D:ℝ}
namespace Pane
def Fast (a:Route) (s:ℝ) (M:Mat c d):Prop:=
 ∀ z:AbsPlace,Belongs z a.target → ∀ ε:ℝ,0<ε →
  ∀ᶠ n in σ.f, ∀ i j,z.abs (M n i j)≤σ.rad n (-s+ε)
lemma fast_uniform {a:Route} {M:Mat c d} (hM:Allowed σ F u M)
  (h:Fast a s M) (ε:ℝ) (he:0<ε):
  ∀ᶠ n in σ.f, ∀ z:AbsPlace,Belongs z a.target →
   ∀ i j,z.abs (M n i j)≤σ.rad n (-s+ε):=by
 let W:={w:Place F // w.below ℚ = .finite (ratPlace a.prime)}
 have:Finite W:=by unfold W; infer_instance
 have hw (w:W) : ∀ᶠ n in σ.f, ∀ z:AbsPlace,Belongs z a.target →
   z.res F=w.1 → ∀ i j,z.abs (M n i j)≤σ.rad n (-s+ε):=by
  by_cases ex : ∃ z:AbsPlace,Belongs z a.target∧z.res F=w.1
  · obtain ⟨z,hz,hzw⟩:=ex
    filter_upwards [h z hz ε he,hM.bound.mem] with n hn hn'
    intro y _ hy i j
    let b:F:=⟨M n i j,hn' (i,j)⟩
    change y.abs b≤_
    rw [AbsPlace.abs_coe,hy,← hzw,← AbsPlace.abs_coe]
    exact hn i j
  · exact Eventually.of_forall fun _ z hz hzw => (ex ⟨z,hz,hzw⟩).elim
 filter_upwards [eventually_all.mpr hw] with n hn
 exact fun z hz => hn ⟨_,(z.below F).trans hz.base_target⟩ z hz rfl
lemma fast_test (P:Pane A) (hD:0≤D)
  (a:Route) (ok:a.tint.Good F) {b:Shade F} (lands:Lands a b)
  (hv:InPart v a.sec)
  (hu:0≤u) (hw:u≤w) {M:Mat c d} (hM:Allowed σ F (w-u) M)
  (hf:Fast a s M) (B:FreqBox) (lt:D/exp B.x+B.h*logPeriod a.prime<s):
  ⊤≤(A.loc v D).pull (feed F u w M) (P.eval v D d w B b):=by
 let T (_:Unit):Sheet c:=⟨c,u,1,0⟩
 let U:Sheet c:=⟨d,w,M,B.h⟩
 have ht:Derive F a D B T U:=by
  obtain ⟨ε,hε,h⟩ : ∃ ε,0<ε∧D/exp B.x+B.h*logPeriod a.prime+ε=s:=
   ⟨_,sub_pos.mpr lt,add_sub_cancel ..⟩
  refine ⟨ε/2,by positivity,?_⟩
  filter_upwards [fast_uniform hM hf (ε/2) (by positivity),hM.bound.mem] with n hn hn'
  intro i
  refine ⟨fun _ => M n i,fun k => ?_,fun _ j => ⟨hn' (i,j),fun z hz => ?_⟩⟩
  · simp [T,U,Matrix.one_apply]
  · have hn:=hn z hz i j
    have he:0≤D/exp B.x+B.h*logPeriod a.prime:= add_nonneg (by positivity) (mul_nonneg B.pos.le (logPeriod_pos _).le)

    constructor
    · refine hn.trans ?_
      rw [Scale.rad,exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [h,hε,he])
    · intro _
      refine hn.trans ?_
      rw [Scale.rad,exp_le_exp,neg_mul,← mul_neg]
      simp only [U,T,sub_zero]
      exact mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
 have e:=P.row_le v hD a ok b lands hv hu B T U
  (fun _ => ⟨le_rfl,allowed_one F c le_rfl,le_rfl⟩) ⟨hw,hM,B.pos.le⟩ ht
 simpa [Lens.row,T,U,B.pos,FreqBox.resize] using e
lemma eval_closed (P:Pane A) (hD:0≤D) (B:FreqBox)
  (ha:B.Active v.p w) (b:Shade F) (X:(A.loc v D).Cut (wire F c w))
  (hx : ∀ h (hh:0<h),h<B.h → X≤P.eval v D c w (B.resize h hh) b):
  X≤P.eval v D c w B b:=by
 rw [← sup_eq_right]
 symm
 refine eq_of_codim le_sup_right ?_
 rw [P.codim_eval v hD c B ha]
 have ht:Tendsto (fun h => D*(b.units c*(h*B.len))) (𝓝[<] B.h)
   (𝓝 (D*(b.units c*B.μ))):=
  tendsto_const_nhds.mul (tendsto_const_nhds.mul
   (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul tendsto_const_nhds)))
 apply le_of_tendsto ht
 filter_upwards [Ioo_mem_nhdsLT B.pos] with h hh
 have ha':(B.resize h hh.1).Active v.p w:=
  (mul_le_mul_of_nonneg_right hh.2.le (logPeriod_pos _).le).trans ha
 exact (P.codim_eval v hD c _ ha' b).ge.trans (codim_anti (sup_le (hx h hh.1 hh.2)
  (P.anti v hD c (active_width_nonneg ha) ((B.resize_le_self hh.1).mpr hh.2.le) b)))
lemma fast_digit (P:Pane A) (hD:0≤D)
  (a:Route) (ok:a.tint.Good F) {b:Shade F} (lands:Lands a b)
  (hv:InPart v a.sec)
  (hu:0≤u) (hw:u≤w) {M:Mat c d} (hM:Allowed σ F (w-u) M)
  (hf:Fast a s M) (B:FreqBox) (ha:B.Active v.p w)
  (dur:D≤B.digitDur a.prime s):
  (A.loc v D).push (feed F u w M) ⊤≤P.eval v D d w B b:=by
 refine P.eval_closed hD B ha _ _ fun h hh hl => Subobject.push_le_iff_le_pull.mpr
  (P.fast_test hD a ok lands hv hu hw hM hf _ ?_)
 rw [FreqBox.resize_h,FreqBox.resize_x]
 rw [FreqBox.digitDur,← div_le_iff₀' (exp_pos _)] at dur
 linarith only [dur,mul_lt_mul_of_pos_right hl (logPeriod_pos a.prime)]
lemma fast_radix (c:Coords σ) (a:Route) (s:ℝ):
  Fast a s (radMap c a.prime s):=by
 intro z hz ε he
 refine Eventually.of_forall fun n i j => ?_
 rw [Scale.rad,radMap_entry]
 split
 · rw [map_pow,abs_base_prime hz.base_target,inv_pow_exp,exp_le_exp]
   refine (neg_le_neg (expo_lower σ a.prime n s)).trans ?_
   rw [← mul_neg]
   exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (by positivity)
 · rw [map_zero]
   positivity
lemma pole_sector (b:Sector) {z:AbsPlace} (h:Belongs z b):
  b.pole (.inl z)=1:=by
 cases b with
 | whole => rw [Sector.pole,Pole.atBase_inl]; rw [ite_eq_left]; exact h
 | single => rw [Sector.pole,Cell.pole_apply]; rw [ite_eq_left]; simpa [Belongs] using h
lemma fast_pin (c:Coords σ) (a:Route) (p:Pole) (hp:Pin F p)
  (he : ∀ z,Belongs z a.target → p (.inl z)=s):
  Fast a s (scalar F c p):=by
 intro z hz ε hε
 have hna : ¬ z.IsArch:=by simp [AbsPlace.IsArch,hz.base_target]
 have e:=(hp.mat_scalar c).point z ε hε
 rw [Pole.sub_apply,Pole.smul_apply,Pole.H_inl,ite_eq_right hna,mul_zero,zero_sub,he z hz] at e
 exact e.mono fun n hn i j => hn (i,j)
lemma target_pin (a : Route) (ok : a.tint.Good F) (hs : 0 ≤ s) :
  Pin F (s•a.target.pole):=
 ⟨smul_nonneg hs a.target.pole_nonneg,a.target.isPin_pole.smul s,(a.atLevel_target ok).smul s⟩
lemma digit_pin (P:Pane A) (hD:0≤D)
  (a:Route) (ok:a.tint.Good F) {b:Shade F} (lands:Lands a b)
  (hv:InPart v a.sec)
  (c) (B : FreqBox) (ha : B.Active v.p w) (hs : 0 ≤ s)
  (dur:D≤B.digitDur a.prime s):
  (wirePin F c w (s•a.target.pole)).fmap (A.loc v D).inc ≤
   P.eval v D c w B b:=by
 let p:=s•a.target.pole
 have hp:Pin F p:=target_pin a ok hs
 change (wirePin F c w p).fmap _≤_
 rcases le_total w p.width with h|h
 · have hz:wirePin F c w p=⊥:=by
    rw [← size_eq_zero,size_wirePin c w hp,posPart_eq_zero.mpr (sub_nonpos.mpr h),mul_zero]
   rw [hz,Subobject.fmap_bot]
   exact bot_le
 rw [← image_feed_scalar c hp (sub_sub_cancel w p.width),Subobject.fmap_image,
  ← Subobject.push_top]
 exact P.fast_digit hD a ok lands hv (sub_nonneg.mpr h) (sub_le_self _ hp.width)
  (hp.at_gap c (sub_sub_cancel w p.width))
  (fast_pin c a p hp (s:=s) fun _ hz => by
   rw [show p=_ from rfl,Pole.smul_apply,pole_sector _ hz,mul_one]) B ha dur
lemma all_single (P:Pane A) (hD:0≤D) (c) (hw:0≤w) (B) (g):
  P.eval v D c w B (.ofTint .all trivial)≤P.eval v D c w B (.single F g):=by
 apply P.le_single _ hD _ hw
 erw [Shade.colors_ofTint]
 exact Tint.mem_fiber_all _
lemma digit_radix (P:Pane A) (hD:0≤D) (c)
  (hu:0≤u) (hw:u≤w) (B:FreqBox) (ha:B.Active v.p w)
  (dur:D≤B.digitDur v.p (w-u)) (g):
  (A.loc v D).push (radix F c v.p u w) ⊤≤P.eval v D c w B (.single F g):=
 (P.fast_digit hD (.whole v.p) trivial (lands_tint _ _) rfl hu hw
  (allowed_radMap F c v.p (sub_nonneg.mpr hw))
  (fast_radix c _ (w-u)) B ha dur).trans
   (P.all_single hD c (hu.trans hw) B g)
end CurveBSD.BSD.H.Slot.Pane
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
open H2 SharedCat CategoryTheory CategoryTheory Limits Real
open scoped Classical ENNReal
variable {σ:Scale} {F:Level}
section
variable (A:Plan σ F) {X Y:CountCat σ}
abbrev weight (v:FPlace F):=F.mass (.finite v)
abbrev cost (x:A.gen.Cut X):=(A.ht x).toReal
lemma paid_pair {x y:A.gen.Cut X} (hx:A.ht x≠⊤) (hy:A.ht y≠⊤)
  (S:Finset (FPlace F)) (d:FPlace F → ℝ)
  (h : ∀ v∈S,0≤d v∧A.red v (d v) x≤A.red v (d v) y):
  cost A (x⊔y)+(∑ v∈S,weight v*d v)*dirDist x y≤cost A x+cost A y:=by
 have e:=A.excess_real (𝟙 X) hx hy S (fun v => max (d v) 0) (fun _ => le_max_right ..)
 simp only [Atlas.loss,Cabinet.pull,Cabinet.push,CategoryTheory.Functor.map_id,
  Subobject.pull_id,Subobject.push_id] at e
 rw [Finset.sum_mul]
 refine le_trans (add_le_add (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  (le_of_eq (Finset.sum_congr rfl ?_))) e
 intro v hv
 obtain ⟨hn,hv⟩:=h v hv
 rw [max_eq_left hn,inf_of_le_left hv,A.size_red v hn,dirDist,mul_assoc,mul_sub (d v)]
def Saved (f:X ⟶ Y) (y:A.gen.Cut Y) (v:FPlace F) (b:ℝ):Prop:=
 ∃ D:ℝ,0≤D∧b≤D*codim (A.gen.pull f y) -
  codim ((A.loc v D).pull f (A.red v D y))
lemma total_saved (f:X ⟶ Y) {y:A.gen.Cut Y} (hy:A.ht y≠⊤)
  (S:Finset (FPlace F)) (b:FPlace F → ℝ) (hb : ∀ v∈S,Saved A f y v (b v)):
  cost A (A.gen.pull f y) + ∑ v∈S,weight v*b v≤cost A y:=by
 have h (v) : ∃ D:ℝ,0≤D∧(v∈S → b v≤A.loss v D f ⊤ y):=by
  by_cases hv:v∈S
  · obtain ⟨D,hD,h⟩:=hb v hv
    refine ⟨D,hD,fun _ => h.trans_eq ?_⟩
    rw [Atlas.loss,A.red_top v hD,top_inf_eq,top_inf_eq,codim,codim,A.len_loc v hD]
    ring
  · exact ⟨0,le_rfl,fun h => (hv h).elim⟩
 choose d hd hd' using h
 have e:=A.excess_real f (Harbor.height_top X) hy S d hd
 rw [top_inf_eq,A.ht_top,ENNReal.toReal_zero,zero_add] at e
 exact le_trans (add_le_add (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  (Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hd' v hv) (A.wt_nonneg v))) e
lemma total_weight (F:Level) (p:Nat.Primes):
  ∃ S:Finset (FPlace F),(∀ v∈S,v.p=p) ∧ ∑ v∈S,weight v=1:=by
 refine ⟨Finset.univ.map (Function.Embedding.subtype (fun v => v.below ℚ=ratPlace p)),?_,?_⟩
 · intro v hv
   obtain ⟨v,_,rfl⟩:=Finset.mem_map.mp hv
   change v.1.p=p
   rw [← v.1.p_below ℚ,v.2]
   rfl
 · rw [Finset.sum_map]
   change ∑ v:{v:FPlace F // v.below ℚ=ratPlace p},
    (v.1.localDegree:ℝ)/F.degree=1
   rw [← Finset.sum_div,← Nat.cast_sum,FPlace.sum_localDegree,FPlace.localDegree_rat,one_mul]
   exact div_self (Nat.cast_ne_zero.mpr F.degree_pos.ne')
lemma total_saved_one (f:X ⟶ Y) {y:A.gen.Cut Y} (hy:A.ht y≠⊤)
  (p:Nat.Primes) (b:ℝ) (hb : ∀ v,v.p=p → Saved A f y v b):
  cost A (A.gen.pull f y)+b≤cost A y:=by
 obtain ⟨S,hS,he⟩:=total_weight F p
 simpa only [← Finset.sum_mul,he,one_mul] using
  total_saved A f hy S (fun _ => b) (fun v hv => hb v (hS v hv))
lemma total_saved_plus (f:X ⟶ Y) {y:A.gen.Cut Y} (hy:A.ht y≠⊤)
  (p:Nat.Primes) (b:ℝ) (hb : ∀ v,v.p=p → Saved A f y v b)
  (T:Finset (FPlace F)) (hv : ∀ v∈T,p≠v.p)
  (e:FPlace F → ℝ) (he : ∀ v∈T,Saved A f y v (e v)):
  cost A (A.gen.pull f y)+((∑ v∈T,weight v*e v)+b)≤cost A y:=by
 obtain ⟨S,hS,hs⟩:=total_weight F p
 have dj:Disjoint T S:=
  Finset.disjoint_left.mpr fun v h h' => hv v h (hS v h').symm
 have h:=total_saved A f hy (T∪S) (fun w => if w∈T then e w else b)
  (fun w hw => by
   split
   · exact he w ‹_›
   · exact hb w (hS w ((Finset.mem_union.mp hw).resolve_left ‹_›)))
 rw [Finset.sum_union dj,
  Finset.sum_congr (g:=fun w => weight w*e w) rfl (fun w hw => by rw [ite_eq_left hw]),
  Finset.sum_congr (s₁:=S) (g:=fun w => weight w*b) rfl (fun w hw => by
   rw [ite_eq_right (Finset.disjoint_left.mp dj.symm hw)]),
  ← Finset.sum_mul,hs,one_mul] at h
 exact h
end
namespace Harbor
variable {A:Plan σ F} {t:Tariff} (H:Harbor A t)
 (c:Coords σ) {u w:ℝ}
lemma sharp (hu:0≤u) (B s)
  (hr:codim (H.ker c u B s)=s.units c*B.μ) {h} (hh:Generators s.K h)
  (T:Finset (FPlace F)) (D:FPlace F → ℝ) (hD:0≤D):
  cost A (H.ker c u B s) + ∑ v∈T,weight v *
   (D v*(s.units c*B.μ)-codim (H.eval v (D v) c u B s)) ≤
    t.price s h B (s.units c) u:=by
 obtain ⟨p,hp⟩:=Infinite.exists_notMem_finset (T.image (·.p))
 have hp' (v) (hv:v∈T):p≠v.p:=fun e => hp (e ▸ Finset.mem_image_of_mem _ hv)
 obtain ⟨x,hx⟩:=(T.finite_toSet.image (fun v => B.h*logPeriod v.p)).bddAbove
 obtain ⟨w,hw,hwide,ha⟩:=wide_exists (max u x) B p
 obtain ⟨hw',hxw⟩:=max_lt_iff.mp hw
 obtain ⟨_,_,hcost⟩:=H.wide c B hwide s hh
 rw [t.price_diff s h B (s.units c) u w] at hcost
 apply le_of_add_le_add_right
 refine le_trans ?_ hcost
 rw [← H.pull_radix c hu hw'.le p B s,add_assoc]
 refine total_saved_plus A _ (H.finite c (hu.trans hw'.le) B s) p _ ?_ T hp' _ ?_
 · rintro z rfl
   obtain ⟨E,hE,he⟩:=H.savings z c B s u w hu hw'
   exact ⟨E,hE,by rw [H.pull_radix c hu hw'.le,hr,H.red_eq z hE c B ha]; exact le_sub_comm.mp he⟩
 · intro v hv
   have hav:B.Active v.p w:=(hx (Set.mem_image_of_mem _ hv)).trans hxw.le
   exact ⟨_,hD v,by rw [H.pull_radix c hu hw'.le,hr,H.red_eq v (hD v) c B hav,
    H.reflects v _ (hD v) c B s u w hu hw'.le p (hp' v hv)]⟩
lemma cost_le (hu:0≤u) (B s)
  (hr:codim (H.ker c u B s)=s.units c*B.μ) {h} (hh:Generators s.K h):
  cost A (H.ker c u B s)≤t.price s h B (s.units c) u:=by
 simpa only [Finset.sum_empty,add_zero] using H.sharp c hu B s hr hh ∅ 0 le_rfl
lemma lower (B:FreqBox) (ha:B.Active two w) (g)
  (X:A.gen.Cut (wire F c w)) (hx:A.ht X≠⊤)
  (h:H.ker c w B (.single F g)≤X):
  exp B.x*(w-2*B.h*logPeriod two)*codim X≤cost A X:=by
 let u:=B.h*logPeriod two
 have hau:B.Active two u:=le_rfl
 have hu:=active_width_nonneg hau
 let D:=exp B.x*(w-2*B.h*logPeriod two)
 change D*codim X≤_
 rcases le_total D 0 with hD|hD
 · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hD (codim_nonneg _)) ENNReal.toReal_nonneg
 have hr:codim (A.gen.pull (radix F c two u w) X)=codim X:=by
  apply full_enlarge _ h
  change codim (A.gen.pull _ _)=_
  rw [H.pull_radix c hu ha,H.codim_active c B ha,H.codim_active c B hau]
 have he (v:FPlace F) (hv:v.p=two):
   Saved A (radix F c two u w) X v (D*codim X):=by
  have ha':B.Active v.p w:=hv ▸ ha
  have hd:D≤B.digitDur v.p (w-u):=by
   apply le_of_eq
   unfold D FreqBox.digitDur u
   rw [hv]
   ring
  refine ⟨D,hD,?_⟩
  have e:=H.digit_radix hD c hu ha B ha' hd g
  rw [← H.red_eq v hD c B ha',hv] at e
  have hz:(A.loc v D).pull (radix F c two u w) (A.red v D X)=⊤:=
   top_le_iff.mp (Subobject.push_le_iff_le_pull.mp (e.trans (A.red_mono v hD h)))
  rw [hr,hz,codim_top,sub_zero]
 exact le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg) (total_saved_one A _ hx two _ he)
def remainder (t:Tariff) (F:Level) (w h l:ℝ):=
 exp l*(w+h*(t.r (some F)/l))-(w-2*h*logPeriod two)
private lemma single_calc {R z w b P k C L X J Y:ℝ} (hR:0≤R) (hz:0<z) (hb:0≤b)
  (price:X≤k*(z*P)) (low:z*(w-b)*(k-R)≤J)
  (match_sum:z*(w+C)≤L) (pay:J+L*R≤Y+X):
  C*R≤Y/z+k*(P-(w-b)):=by
 rw [← sub_le_iff_le_add,le_div_iff₀ hz]
 linarith only [price,low,pay,mul_le_mul_of_nonneg_right match_sum hR,
  mul_nonneg (mul_nonneg hz.le hb) hR]
lemma single_test (Y:A.gen.Cut (wire F c w)) (hy:A.ht Y≠⊤)
  (B:FreqBox) (ha:B.Active two w) (g)
  (S:Finset (FPlace F)) (d:FPlace F → ℝ)
  {C:ℝ} (hm:exp B.x*(w+C) ≤ ∑ v∈S,weight v*d v):
  let X:=H.ker c w B (.single F g)
  (∀ v∈S,0≤d v∧A.red v (d v) Y≤A.red v (d v) X) →
  C*dirDist Y X≤cost A Y/exp B.x +
   c.volume*B.μ*remainder t F w B.h B.len:=by
 intro X hd
 let s:=Shade.single F g
 have hw:=active_width_nonneg ha
 have hx:=H.finite c hw B s
 have hu:=Shade.units_single c g
 have hr:=H.codim_active c B ha s
 have he:=Tariff.gens_spec s.K
 refine single_calc (dirDist_nonneg ..) (exp_pos _)
  (mul_nonneg (mul_nonneg (by norm_num) B.pos.le) (logPeriod_pos _).le)
  ?_ ?_ hm (paid_pair A hy hx S d hd)
 · refine (H.cost_le c hw B s hr he).trans ?_
   unfold Tariff.price
   change s.units c=c.volume at hu
   rw [hu]
   have en:=add_nonneg hw (mul_nonneg B.pos.le (t.error_pos B he).le)
   have em:=B.ν_le_μ_mul_exp
   rw [show exp B.y=exp B.x*exp B.len by rw [← exp_add,FreqBox.len,add_sub_cancel]] at em
   refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left em c.volume_nonneg) en).trans_eq ?_
   change _*(w+B.h*(t.r (some F)/B.len))=_
   ring
 · have hk:codim X=c.volume*B.μ:=hr.trans (congrArg (· * _) hu)
   change _*(_-dirDist Y X)≤_
   rw [← hk,dirDist_eq_codim_sub,sub_sub_cancel]
   exact H.lower c B ha g _ (A.ht_sup_ne_top hy hx) le_sup_right
end CurveBSD.BSD.H.Slot.Harbor
end
end
