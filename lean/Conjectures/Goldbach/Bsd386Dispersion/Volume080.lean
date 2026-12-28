import Conjectures.Goldbach.Bsd386Dispersion.Volume073
import Conjectures.Goldbach.Bsd386Dispersion.Volume077
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H
open MeasureTheory Filter
abbrev Etch (p:Nat.Primes) (D:Type) [AddCommGroup D]:=
 Tests p D Plane
variable {p:Nat.Primes} {D E L:Type} [AddCommGroup D] [AddCommGroup E]
variable {A B:BandAlg (CPlus p)} {P:Page} {q:Plane}
lemma Listener.gDepth_congr {k:ℕ} {x y:L → Ink p}
  (l:Listener L A) (h : ∀ d,(p:Ink p)^k∣x d-y d)
  {b:ℝ}:
  A.GDepth P q k b (l.font x) ↔ A.GDepth P q k b (l.font y):=by
 apply BandAlg.GDepth.iff_of_sub
 rw [← map_sub]
 exact .of_total (l.depth_font _ (fun d => .of_pow_dvd (h d)))
namespace Tests
def Pass (e:Etch p D) (P:Page) (q:Plane) (l:Listener D A):Prop:=
 ∀ i:e.ι,A.GDepth P q (e.row i).k (e.threshold i q) (l.font (e.row i).read)
lemma Pass.refine_listener {e:Etch p D} {l:Listener D A} {l':Listener D B}
  (h:e.Pass P q l) (r:l'.Refines l):e.Pass P q l':=
 fun i => r.gDepth (h i)
lemma Pass.add {e:Etch p D} {l:Listener L A} {f g:L → D}
  (h:e.Pass P q (l.comp f)) (h':e.Pass P q (l.comp g)):
  e.Pass P q (l.comp (f+g)):=by
 intro i
 have a:=(h i).add (h' i)
 simp only [Listener.comp_font] at a ⊢
 rw [← map_add] at a
 refine (l.gDepth_congr ?_).mpr a
 intro d
 rw [Pi.add_apply,Pi.add_apply, ← sub_sub]
 exact (e.row i).read_add _ _
lemma Pass.neg {e:Etch p D} {l:Listener L A} {f:L → D}
  (h:e.Pass P q (l.comp f)):
  e.Pass P q (l.comp (-f)):=by
 intro i
 have a:=(h i).neg
 simp only [Listener.comp_font] at a ⊢
 rw [← map_neg] at a
 refine (l.gDepth_congr ?_).mpr a
 intro d
 have r:=(e.row i).read_add (-f d) (f d)
 rw [neg_add_cancel,sub_sub] at r
 have t:=dvd_sub (e.row i).read_zero r
 simpa using t
variable (e e':Etch p D) {l:Listener D A} {l':Listener D B}
@[simp] lemma pass_empty:(empty:Etch p D).Pass P q l:=
 fun i => Empty.elim i
@[simp] lemma pass_single (r:DRow p D) (f:Plane → ℝ):
  (single r f).Pass P q l ↔ A.GDepth P q r.k (f q) (l.font r.read):=by
 simp [Pass,single]
@[simp] lemma pass_concat:
  (e.concat e').Pass P q l ↔ e.Pass P q l∧e'.Pass P q l:=by
 simp [Pass,concat]
@[simp] lemma pass_many {I:Type} [Finite I] (e:I → Etch p D):
  (many e).Pass P q l ↔ ∀ i,(e i).Pass P q l:=by
 exact ⟨fun h i j => h ⟨i,j⟩,fun h u => h _ _⟩
@[simp] lemma pass_comp (f:E →+ D) (l:Listener E A):
  (e.comp f).Pass P q l ↔ e.Pass P q (l.comp f):=by
 simp only [Pass,Listener.comp_font]
 rfl
lemma pass_boost (t:Plane → ℝ):
  (e.boost t).Pass P q l ↔
   ∀ i,A.GDepth P q (e.row i).k (e.threshold i q+t q) (l.font (e.row i).read):=
 Iff.rfl
def gaze (e:Etch p D) (P:Page) (s:Shell p):Gaze (CPlus p) D:=
 fun _ l => ∀ᵐ q ∂s.μ,e.Pass P q l
variable (P) (s:Shell p)
lemma gaze_iff:
  e.gaze P s _ l ↔
  ∀ i, ∀ᵐ q ∂s.μ,
   A.GDepth P q (e.row i).k (e.threshold i q) (l.font (e.row i).read):=
 ae_all_iff
lemma persistent:(e.gaze P s).Persistent:=by
 intro _ _ _ _ r h
 filter_upwards [h] with q h using h.refine_listener r
@[simp] lemma gaze_empty:(empty:Etch p D).gaze P s=⊤:=by
 apply Gaze.ext; simp [gaze]
@[simp] lemma gaze_single (r:DRow p D) (f:Plane → ℝ):
  (single r f).gaze P s =
   fun A l => ∀ᵐ q ∂s.μ,A.GDepth P q r.k (f q) (l.font r.read):=by
 ext; simp [gaze]
@[simp] lemma gaze_concat:
  (e.concat e').gaze P s=e.gaze P s⊓e'.gaze P s:=by
 apply Gaze.ext; simp [gaze,eventually_and]
@[simp] lemma gaze_many {I:Type} [Finite I] (e:I → Etch p D):
  (many e).gaze P s = ⨅ i,(e i).gaze P s:=by
 apply Gaze.ext; simp [gaze]
@[simp] lemma gaze_comp (f:E →+ D):
  (e.comp f).gaze P s=(e.gaze P s).pull f:=by
 apply Gaze.ext; simp [gaze]
lemma gaze_add (f g:L → D):
  (e.gaze P s).pull f⊓(e.gaze P s).pull g≤(e.gaze P s).pull (f+g):=by
 intro _ _ h
 filter_upwards [h.1,h.2] with q h h'
 exact Pass.add h h'
lemma gaze_le_neg (f:L → D):(e.gaze P s).pull f≤(e.gaze P s).pull (-f):=by
 intro _ _ h
 filter_upwards [h] with q h using Pass.neg h
@[simp] lemma gaze_neg (f:L → D):(e.gaze P s).pull (-f)=(e.gaze P s).pull f:=
 le_antisymm (by simpa only [neg_neg] using e.gaze_le_neg P s (-f)) (e.gaze_le_neg P s f)
variable {P s}
lemma move {d:Base} (r:Listener.Moves (Base.plane d) l l')
  (h:(e.boost (pitch d)).gaze P s _ l):
  e.gaze P s _ l':=by
 filter_upwards [h] with q h
 rw [pass_boost] at h
 intro i
 simpa [pitch] using r.gDepth (h i)
lemma move_back {d:Base} (r:Listener.Moves (Base.plane (-d)) l' l)
  (h:e.gaze P s _ l'):
  (e.boost (pitch d)).gaze P s _ l:=by
 filter_upwards [h] with q h
 rw [pass_boost]
 intro i
 simpa [pitch,inner_neg_left] using r.gDepth (h i)
structure Nice (e:Etch p D) (s:Shell p):Prop where
 lower (i:e.ι):LowerSemicontinuousOn (e.threshold i) s.region
 int (i:e.ι):Integrable (e.threshold i) s.μ
namespace Nice
variable {e e'} {f:Plane → ℝ}
lemma empty:(empty:Etch p D).Nice s:=
 ⟨fun i => Empty.elim i,fun i => Empty.elim i⟩
lemma concat (h:e.Nice s) (h':e'.Nice s):
  (e.concat e').Nice s:=
 ⟨fun | .inl _ => h.lower _ | .inr _ => h'.lower _,
  fun | .inl _ => h.int _ | .inr _ => h'.int _⟩
lemma comp (h:e.Nice s) (f:E →+ D):(e.comp f).Nice s:=
 ⟨h.lower,h.int⟩
lemma basis (g:Bits.Format p D)
  (low:LowerSemicontinuousOn f s.region) (int:Integrable f s.μ):
  (basis g f).Nice s:=
 ⟨fun _ => low,fun _ => int⟩
lemma boost (h:e.Nice s)
  (low:LowerSemicontinuousOn f s.region) (int:Integrable f s.μ):
  (e.boost f).Nice s:=
 ⟨fun i => (h.lower i).add low,fun i => (h.int i).add int⟩
variable [Finite D]
lemma full (low:LowerSemicontinuousOn f s.region) (int:Integrable f s.μ):
  (full p D f).Nice s:=by
 unfold Tests.full
 split
 · exact .basis _ low int
 · exact .empty
lemma full_pitch (d:Base):(Tests.full p D (pitch d)).Nice s:=
 .full (continuous_pitch d).continuousOn.lowerSemicontinuousOn (s.integrable_pitch _)
lemma shift (h:e.Nice s)
  (low:LowerSemicontinuousOn f s.region) (int:Integrable f s.μ):
  (e.shift f).Nice s:=
 (h.boost low int).concat (.full low int)
lemma shift_pitch (h:e.Nice s) (d:Base):(e.shift (pitch d)).Nice s:=
 h.shift (continuous_pitch d).continuousOn.lowerSemicontinuousOn (s.integrable_pitch _)
end Nice
lemma pass_nonpos (h : ∀ i,e.threshold i q≤0):
  e.Pass P q l:=
 fun _ => .nonpos (h _)
lemma gaze_global_iff (h : ∀ q,q∉s.region → ∀ i,e.threshold i q≤0):
  e.gaze P s _ l ↔ ∀ᵐ q ∂Lam,e.Pass P q l:=by
 rw [gaze,s.ae_iff]
 exact ⟨fun t => t.mono fun q g => by
  by_cases m:q∈s.region
  · exact g m
  · exact pass_nonpos _ (h _ m),fun t => t.mono fun _ g _ => g⟩
end Tests
lemma Listener.gDepth_dilate_iff (l:Listener L A)
  (x:L → Ink p) (k:ℕ) (b:ℝ) (j:ℤ):
  A.GDepth P ((p:ℝ)^j•q) k b (l.font x) ↔
  A.GDepth P q k ((p:ℝ)^(-j)*b) (l.font (fun d => Font.phi (-j) (x d))):=by
 rw [← BandAlg.GDepth.phi (-j),smul_smul, ← zpow_add₀ (Ink.p_pos p).ne',
  neg_add_cancel,zpow_zero,one_smul,l.phi_font]
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open MeasureTheory Filter Topology
variable {ι L D E:Type} [Finite L] [Nonempty L]
section
variable {K:Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
private lemma Detector.pay_finite {P:Gaze K D} {X:Reel Temp K D} (hx:Detector P X)
  {I:Type} (Q:I → Gaze K D)
  (closed : ∀ i,ClosedTest (fun l => Q i _ l))
  (entails : ∀ {A:BandAlg K} (m:Listener D A),(∀ i,Q i A m) → P A m)
  {l:Lens ι K} {c:ι → Base} {z:L → D} (lo a b:ℝ)
  (pay : ∀ S:Finset I, ∃ G:Reel ι K L,
   l.Good G∧l.Holds G (locs c) z ∧
   a≤l.press G∧l.press G≤b ∧
   lo≤l.press (G*l.play c z X) ∧
   ∀ i∈S,Q i _ (l.mic G c z)):
  lo≤b:=by
 choose G good hold low high plus ok using pay
 let u:Ultrafilter (Finset I) := .of atTop
 obtain ⟨h,t⟩:=Lens.good_product (u:=u) (.of_forall good)
  (.of_forall fun S => ⟨low S,high S⟩)
 have hh:(l.product u).Holds (fun x => G x.1 x.2) (locs (fun x => c x.2)) z:=
  (Zoom.eventually_product (z:=l.toZoom) (v:=u)).mpr (.of_forall hold)
 have p:P _ ((l.product u).mic (fun x => G x.1 x.2) (fun x => c x.2) z):=by
  refine entails _ fun i => (closed i).product (u:=u) (F:=G)
   (s:=z) (z:=l.toZoom) (c:=fun _ => c) ?_
  refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
  filter_upwards [eventually_finset_mem_atTop i] with S m
  exact ⟨(good S).live,hold S,ok S i m⟩
 refine le_trans ?_ ((hx.free h hh p).trans (le_of_tendsto t (.of_forall high)))
 exact ge_of_tendsto (Lens.limit_of_product (l:=l) (F:=fun S => G S*l.play c z X)
  (u:=u) (.of_forall fun S => hx.good (good S) (hold S)) (hx.good h hh)) (.of_forall plus)
end
variable {p:Nat.Primes}
private lemma BandAlg.exists_deficit (A:BandAlg (CPlus p)) (P:Page) (x:Font p A)
  (k:ℕ) (b:ℝ):
  ∃ g:Plane → ℝ,Measurable g ∧
   ∀ q a,g q≤a ↔ 0≤a∧A.GDepth P q k (b-a) x:=by
 let S (q:Plane):={a:ℝ | 0≤a∧A.GDepth P q k (b-a) x}
 have bd q:BddBelow (S q):=⟨0,fun _ h => h.1⟩
 have ne q:(S q).Nonempty:=
  ⟨max b 0,le_max_right .., .nonpos (sub_nonpos.mpr (le_max_left ..))⟩
 refine ⟨fun q => sInf (S q),UpperSemicontinuous.measurable ?_, ?_⟩
 · intro q a ha
   obtain ⟨r,h,lt⟩:=(csInf_lt_iff (bd q) (ne q)).mp ha
   obtain ⟨t,l,u⟩:=exists_between lt
   exact (h.2.near (sub_lt_sub_left l b)).mono fun q' h' =>
    lt_of_le_of_lt (csInf_le (bd q') ⟨h.1.trans l.le,h'⟩) u
 · intro q a
   refine ⟨fun h => ⟨(le_csInf (ne q) fun _ h => h.1).trans h, .of_forall_lt ?_⟩,
    fun h => csInf_le (bd q) h⟩
   intro t lt
   obtain ⟨r,hr,l⟩:=(csInf_lt_iff (bd q) (ne q)).mp (h.trans_lt (lt_sub_comm.mp lt))
   exact hr.2.mono le_rfl (by linarith)
variable {P:Page} {s:Shell p}
 {l:Lens ι (CPlus p)} {F:Reel ι (CPlus p) L} {c:ι → Base}
private lemma DigitProbe.fee_shell
  {x:E → Ink p} {U:Cell} {i:ℕ} {b:ℝ}
  (d:DigitProbe x P U i b) {z:L → E}
  (good:l.Good F) (held:l.Holds F (locs c) z)
  (sub:(U:Set Plane)⊆s.region)
  (depth:Font.Depth i b ((l.alg F c).fontProj P U ((l.mic F c z).font x)))
  {g:Plane → ℝ} (int:Integrable g s.μ)
  (nn : ∀ q,0≤g q)
  (ge : ∀ q∈U,(l.alg F c).GDepth P q (i+1) (b-g q) ((l.mic F c z).font x)):
  l.Range F (Reel.attach c z (l.probe d.test (d.w*b))) 0 (∫ q,g q ∂s.μ):=by
 let f:=s.region.indicator g
 have fi:Integrable f (ENNReal.ofReal d.w⁻¹•Lam):=
  (((integrable_indicator_iff s.measurableSet).mpr int)).smul_measure ENNReal.ofReal_ne_top
 have mp:=Lam_dilate (E:=Plane) (inv_pos.mpr d.pos)
 have eq:(∫ q,d.w*f (d.w⁻¹•q) ∂Lam) = ∫ q,g q ∂s.μ:=by
  rw [integral_const_mul, ← integral_map mp.measurable.aemeasurable
   (by rw [mp.map_eq]; exact fi.1),mp.map_eq,integral_smul_measure,
   ENNReal.toReal_ofReal (inv_pos.mpr d.pos).le,smul_eq_mul,mul_inv_cancel_left₀ d.pos.ne',
   integral_indicator s.measurableSet]
  rfl
 rw [← eq]
 have aw:0∉U.dilate d.w:=by simpa using fun h => s.zero_notMem (sub h)
 unfold DigitProbe.test
 refine good.probe_fee held aw ((mp.integrable_comp fi.1 |>.mpr fi).const_mul d.w)
  (.of_forall fun q => ⟨mul_nonneg d.pos.le (Set.indicator_nonneg (fun x _ => nn x) _), ?_⟩)
 intro m
 replace m:=Cell.mem_dilate.mp m
 have lt:b-g (d.w⁻¹•q)≤b:=sub_le_self _ (nn _)
 have h:=d.germ m lt (depth.mono le_rfl lt) (ge _ m)
 rw [smul_inv_smul₀ d.pos.ne',mul_sub] at h
 simpa only [f,Function.comp_apply,Set.indicator_of_mem (sub m)] using h
namespace EtchFee
variable [AddCommGroup E] {e:Etch p E}
private def Budget (e:Etch p E) (P:Page) (s:Shell p) {A:BandAlg (CPlus p)}
  (m:Listener E A) (g:Plane → ℝ):Prop:=
 ∀ᵐ q ∂s.μ, ∃ o:Etch p E,o.Pass P q m∧Ink.len (o.kernel q) (e.kernel q)≤g q
private lemma Budget.spend {A B:BandAlg (CPlus p)} {m:Listener E A} {n:Listener E B}
  {g:Plane → ℝ} (bud:Budget e P s m g) (refn:n.Refines m)
  (U:Cell) (r:DRow p E) (b:ℝ) (le : ∀ q∈U,e.kernel q≤r.ker b)
  (dep : ∀ q∈U,B.GDepth P q r.k b (n.font r.read))
  (d:Plane → ℝ)
  (deficit : ∀ q a,0≤a →
   A.GDepth P q r.k (b-a) (m.font r.read) → d q≤a):
  Budget e P s n (g-(U:Set Plane).indicator d):=by
 filter_upwards [bud] with q h
 obtain ⟨o,old,h⟩:=h
 by_cases hu:q∈(U:Set Plane)
 · refine ⟨o.concat (.single r fun _ => b), ?_, ?_⟩
   · rw [Tests.pass_concat,Tests.pass_single]
     exact ⟨old.refine_listener refn,dep q hu⟩
   rw [Tests.kernel_concat,Tests.kernel_single,Pi.sub_apply,Set.indicator_of_mem hu]
   have th:Ink.Thin (e.kernel q) := .iInf fun i => (e.row i).ker_thin _
   have eq:=Ink.len_inf_add (o.kernel q) (r.ker_thin b) th
   rw [inf_eq_right.mpr (le q hu)] at eq
   have t:d q≤Ink.len (o.kernel q) (r.ker b):=
    deficit q _ (Ink.len_nonneg ..) (m.force_fee o.row _ old r b)
   linarith
 · exact ⟨o,old.refine_listener refn,by simpa [hu]⟩
private structure Inv (l:Lens ι (CPlus p)) (c:ι → Base) (z:L → D)
  (f:D → E) (e:Etch p E) (P:Page) (s:Shell p)
  (a a' b:ℝ) (Y G:Reel ι (CPlus p) L):Prop where
 good:l.Good G
 hold:l.Holds G (locs c) z
 low:a≤l.press G
 good':l.Good (G*Y)
 low':a'≤l.press (G*Y)
 high : ∃ g,Integrable g s.μ∧Budget e P s ((l.mic G c z).comp f) g ∧
  l.press G+(∫ q,g q ∂s.μ)≤b
variable {z:L → D} {f:D → E} {a a' b:ℝ} {Y:Reel ι (CPlus p) L}
private lemma Inv.upper (h:Inv l c z f e P s a a' b Y F):l.press F≤b:=by
 obtain ⟨g,_,bud,le⟩:=h.high
 refine (le_add_of_nonneg_right (integral_nonneg_of_ae ?_)).trans le
 filter_upwards [bud]
 rintro q ⟨o,_,lt⟩
 exact (Ink.len_nonneg ..).trans lt
private lemma Inv.step (h:Inv l c z f e P s a a' b Y F)
  (U:Cell) (sub:(U:Set Plane)⊆s.region)
  (r:DRow p E) (i:ℕ) (rk:r.k=i+1) (t:ℝ)
  (le : ∀ q∈U,e.kernel q≤r.ker t)
  (dep:Font.Depth i t
   ((l.alg F c).fontProj P U (((l.mic F c z).comp f).font r.read))):
  ∃ G,Inv l c z f e P s a a' b Y G ∧
   (l.mic G c z).Refines (l.mic F c z) ∧
   Font.Depth (i+1) t
    ((l.alg G c).fontProj P U (((l.mic G c z).comp f).font r.read)):=by
 obtain ⟨d,dm,ds⟩:=(l.alg F c).exists_deficit P
  (((l.mic F c z).comp f).font r.read) (i+1) t
 have dn q:=((ds q _).mp le_rfl).1
 have di:Integrable d s.μ:=(integrable_const (max t 0)).mono' dm.aestronglyMeasurable
  (.of_forall fun q => by
   rw [Real.norm_of_nonneg (dn q)]
   exact (ds q _).mpr ⟨le_max_right ..,.nonpos (sub_nonpos.mpr (le_max_left ..))⟩)
 let w:=digitProbe r.read P U i t
 have zi:=h.hold.comp f
 have fee:=w.fee_shell h.good zi sub dep (di.indicator U.measurableSet)
  (Set.indicator_nonneg (fun q _ => dn q))
  (fun q m => by rw [Set.indicator_of_mem m]; exact ((ds q _).mp le_rfl).2)
 let G:=F*Reel.attach c (fun i => f (z i)) (l.probe w.test (w.w*t))
 have re:(l.mic G c z).Refines (l.mic F c z):=
  h.good.live.refines_dvd fee.good.live h.hold (.of_forall fun _ => dvd_mul_right ..)
 have effect:=w.force le_rfl ((re.comp f).depth dep)
  (fee.good.live.force_probe (zi.mul _) (.of_forall fun _ => dvd_mul_left ..))
 have safe:l.Good (G*Y)∧a'≤l.press (G*Y):=by
  unfold G; rw [mul_right_comm]
  have aw:0∉U.dilate w.w:=by simpa using fun m => s.zero_notMem (sub m)
  have k:=h.good'.probe (P:=P) (w:=w.word) (zi.mul _) aw (.of_log _) (w.w*t)
  exact ⟨k.good,h.low'.trans (sub_nonneg.mp k.lo)⟩
 refine ⟨G,⟨fee.good,h.hold.mul _,h.low.trans (sub_nonneg.mp fee.lo),
  safe.1,safe.2,?_⟩,re,effect⟩
 obtain ⟨g,gi,bud,hi⟩:=h.high
 refine ⟨_,gi.sub (di.indicator U.measurableSet),bud.spend (re.comp f) U r t le
  (fun q m => by rw [rk]; exact .of m effect)
  d (fun q a nn ge => (ds q a).mpr ⟨nn,by rwa [← rk]⟩), ?_⟩
 simp only [Pi.sub_apply]
 rw [integral_sub gi (di.indicator U.measurableSet)]
 rw [← add_sub_assoc,sub_le_iff_le_add]
 exact (add_le_add_left (sub_le_iff_le_add'.mp fee.hi) _).trans (by linarith)
private structure Ticket (e:Etch p E) (s:Shell p) where
 U:Cell
 sub:(U:Set Plane)⊆s.region
 r:DRow p E
 t:ℝ
 le : ∀ q∈U,e.kernel q≤r.ker t
private def req (P:Page) (f:D → E) (u:Ticket e s):Gaze (CPlus p) D:=
 fun A m => Font.Depth u.r.k u.t (A.fontProj P u.U ((m.comp f).font u.r.read))
private lemma closed (u:Ticket e s):ClosedTest (fun m => req P f u _ m):=by
 simp only [req,Listener.comp_font]
 exact .depth ..
private lemma Inv.force_one (h:Inv l c z f e P s a a' b Y F)
  (u:Ticket e s) (k:ℕ) (le:k≤u.r.k):
  ∃ G,Inv l c z f e P s a a' b Y G ∧
   (l.mic G c z).Refines (l.mic F c z) ∧
   Font.Depth k u.t
    ((l.alg G c).fontProj P u.U (((l.mic G c z).comp f).font u.r.read)):=by
 induction k with
 | zero => exact ⟨F,h,.refl _, .zero_count⟩
 | succ k ih =>
   obtain ⟨G,hg,re,dep⟩:=ih (Nat.le_of_succ_le le)
   obtain ⟨G',hg',re',dep'⟩:=hg.step u.U u.sub (u.r.take (k+1)) k
    (min_eq_left le) u.t (fun q m => (u.le q m).trans (u.r.ker_le_take _)) dep
   exact ⟨G',hg',re'.trans re,dep'⟩
private lemma Inv.force (h:Inv l c z f e P s a a' b Y F)
  (S:Finset (Ticket e s)):
  ∃ G,Inv l c z f e P s a a' b Y G ∧
   ∀ u∈S,req P f u _ (l.mic G c z):=by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨F,h,by simp⟩
 | insert u s _ ih =>
   obtain ⟨G,hg,ok⟩:=ih
   obtain ⟨G',hg',re,dep⟩:=hg.force_one u u.r.k le_rfl
   refine ⟨G',hg',?_⟩
   rw [Finset.forall_mem_insert]
   exact ⟨dep,fun u m => (re.comp f).depth (ok u m)⟩
private lemma entails (low : ∀ i,LowerSemicontinuousOn (e.threshold i) s.region)
  {A:BandAlg (CPlus p)} (m:Listener D A)
  (h : ∀ u:Ticket e s,req P f u _ m):
  (e.gaze P s).pull f _ m:=by
 filter_upwards [s.ae_region] with q qmem
 intro i t lt
 have ev:=low i q qmem _ lt
 rw [nhdsWithin_eq_nhds.mpr (s.isOpen.mem_nhds qmem)] at ev
 obtain ⟨U,qu,sub⟩:=Cell.exists_mem_subset
  (inter_mem (s.isOpen.mem_nhds qmem) ev)
 refine ⟨U,qu,h ⟨U,fun _ m => (sub m).1,e.row i,t,fun q m => ?_⟩⟩
 exact iInf_le_of_le i ((e.row i).ker_anti (le_of_lt (sub m).2))
end EtchFee
open EtchFee in
lemma Detector.fee [AddCommGroup E]
  {z:L → D} {f:D → E} {e:Etch p E} {X:Reel Temp (CPlus p) D}
  (det:Detector ((e.gaze P s).pull f) X)
  (low : ∀ i,LowerSemicontinuousOn (e.threshold i) s.region)
  (good:l.Good F) (held:l.Holds F (locs c) z)
  {g:Plane → ℝ} (int:Integrable g s.μ)
  (bud : ∀ᵐ q ∂s.μ, ∃ o:Etch p E,o.Pass P q ((l.mic F c z).comp f) ∧
   Ink.len (o.kernel q) (e.kernel q)≤g q):
  l.inc F (l.play c z X) ≤ ∫ q,g q ∂s.μ:=by
 have init:Inv l c z f e P s (l.press F) (l.press (F*l.play c z X))
   (l.press F + ∫ q,g q ∂s.μ) (l.play c z X) F:=
  ⟨good,held,le_rfl,det.good good held,le_rfl,g,int,bud,le_rfl⟩
 rw [Lens.inc,sub_le_iff_le_add']
 refine det.pay_finite (req P f) closed (entails low)
  (l:=l) (c:=c) (z:=z) _ (l.press F) _ fun S => ?_
 obtain ⟨G,i,ok⟩:=init.force S
 exact ⟨G,i.good,i.hold,i.low,i.upper,i.low',ok⟩
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open NumberField MeasureTheory Filter Twist
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K]
variable {ι L M D E:Type}
variable {A B:BandAlg (CPlus p)} {a:BoxShape p K} {P:Page}
 {q:Plane} {h j h' j':ℝ} {w w':Twist (Font p A) K}
 {l:Listener D A} {l':Listener D B} {z:D → 𝓞 K}
 {u v:Base} {x y:Stain}
namespace BandAlg.GFull
omit [NumberField K]
lemma mono (g:A.GFull P q h w) (le:h'≤h):A.GFull P q h' w:=
 fun _ b i k => (g b i k).mono le_rfl le
lemma nonpos (hh:h≤0):A.GFull P q h w:=
 fun _ _ _ _ => .nonpos hh
lemma vanished {U:Cell} (m:q∈U) (zero:A.twistProj P U w=0):
  A.GFull P q h w:=by
 intro _ b i k
 refine .of m ?_
 rw [← coeff_twistProj,zero,map_zero]
 exact .zero
lemma add (g:A.GFull P q h w) (g':A.GFull P q h w'):
  A.GFull P q h (w+w'):=by
 intro _ b i k
 rw [map_add]; exact (g b i k).add (g' b i k)
lemma neg (g:A.GFull P q h w):A.GFull P q h (-w):=by
 intro _ b i k
 rw [map_neg]; exact (g b i k).neg
end BandAlg.GFull
namespace BoxShape.Clear
lemma nonpos (hh:h≤0) (hj:j≤0):a.Clear q h j w:=
 ⟨.nonpos hh, .nonpos hj⟩
lemma vanished {U:Cell} (m:q∈U) (zero:A.twistProj a.page U w=0):
  a.Clear q h j w:=
 ⟨.vanished m zero, .of m (by rw [zero]; exact .zero)⟩
lemma mono (g:a.Clear q h j w) (hh:h'≤h) (hj:j'≤j):
  a.Clear q h' j' w:=
 ⟨g.full.mono hh,g.tint.mono le_rfl hj⟩
lemma join (g:a.Clear q h j w) (g':a.Clear q h' j' w):
  a.Clear q (max h h') (max j j') w:=by
 constructor
 · cases max_choice h h' <;> rw [‹max _ _=_›]
   exact g.full
   exact g'.full
 · cases max_choice j j' <;> rw [‹max _ _=_›]
   exact g.tint
   exact g'.tint
lemma add (g:a.Clear q h j w) (g':a.Clear q h j w'):
  a.Clear q h j (w+w'):=
 ⟨g.full.add g'.full,g.tint.add g'.tint⟩
lemma neg (g:a.Clear q h j w):a.Clear q h j (-w):=
 ⟨g.full.neg,g.tint.neg⟩
lemma move (g:a.Clear q h j (l.readK z)) (r:Listener.Moves (Base.plane u) l l'):
  a.Clear q (h-pitch u q) (j-pitch u q) (l'.readK z):=by
 constructor
 · intro _ b i k
   have d:=g.full b i k
   rw [Listener.coeff_readK,Listener.readZ_eq] at d ⊢
   exact r.gDepth d
 · have d:=g.tint
   rw [Listener.readK_eq] at d ⊢
   exact r.gTint d
lemma refine_listener (g:a.Clear q h j (l.readK z)) (r:l'.Refines l):
  a.Clear q h j (l'.readK z):=by
 constructor
 · intro _ b i k
   have d:=g.full b i k
   rw [Listener.coeff_readK,Listener.readZ_eq] at d ⊢
   exact r.gDepth d
 · have d:=g.tint
   rw [Listener.readK_eq] at d ⊢
   exact r.gTint d
end BoxShape.Clear
namespace BoxShape
lemma gaze_pull (f:Plane → ℝ) (z:D → 𝓞 K) (e:E → D):
  (a.gaze z f).pull e=a.gaze (fun d => z (e d)) f:=by
 apply Gaze.ext; simp [gaze]
lemma gaze_branch {f:Plane → ℝ}:
  a.gaze z f _ l ↔ a.Reads (l.readK z) 0 (.branch f):=by
 simp only [Reads,pitch_zero,Pi.zero_apply,sub_zero,Stain.branch_h,Stain.branch_j]
 exact ⟨fun g => g.mono fun _ t => ⟨.nonpos le_rfl,t⟩,
  fun g => g.mono fun _ t => t.tint⟩
namespace Reads
lemma linear:a.Reads w u (.linear u):=
 .of_forall fun _ => .nonpos (sub_self _).le (sub_self _).le
lemma mono (g:a.Reads w u x) (hh:y.h ≤ᵐ[a.shell.μ] x.h) (hj:y.j ≤ᵐ[a.shell.μ] x.j):
  a.Reads w u y:=by
 filter_upwards [g,hh,hj] with q g hh hj
 exact g.mono (by gcongr) (by gcongr)
lemma join (g:a.Reads w u x) (g':a.Reads w u y):a.Reads w u (x.join y):=by
 filter_upwards [g,g'] with q g g'
 rw [Stain.join_h,Stain.join_j, ← max_sub_sub_right, ← max_sub_sub_right]
 exact g.join g'
lemma add (g:a.Reads w u x) (g':a.Reads w' u x):a.Reads (w+w') u x:=by
 filter_upwards [g,g'] with q g g' using g.add g'
lemma neg (g:a.Reads w u x):a.Reads (-w) u x:=
 Eventually.mono g fun _ g => g.neg
lemma shift (g:a.Reads w u x) (v):a.Reads w (u+v) (x.shift v):=by
 simpa [Reads]
lemma refine_listener (g:a.Reads (l.readK z) u x) (r:l'.Refines l):
  a.Reads (l'.readK z) u x:=by
 filter_upwards [g] with q g using g.refine_listener r
lemma move (g:a.Reads (l.readK z) u x) (r:Listener.Moves (Base.plane (v-u)) l l'):
  a.Reads (l'.readK z) v x:=by
 filter_upwards [g] with q g
 have h:=g.move r
 rwa [pitch_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h
end Reads
end BoxShape
namespace Zoom
lemma Holds.zip_call {K:Type} [CommMonoidWithZero K] {N:Sort*}
  {Z:Zoom ι} {F:Reel ι K L} {x:ι → Point} {s:L → D} {r:L → E}
  (hs:Z.Holds F x s) (hr:Z.Holds F x r) (f:D → E → N):
  Z.Holds F x (fun l => f (s l) (r l)):=by
 filter_upwards [hs,hr] with i hs hr
 exact fun _ _ h => congrArg₂ f (hs h) (hr h)
variable [Finite L] [Nonempty L] [Finite M] [Nonempty M]
 {Z:Zoom ι} {F G:Reel ι (CPlus p) L} {c:ι → Base} {s r:L → 𝓞 K}
namespace Bounds
lemma mic {s:L → D} {z:D → 𝓞 K} (g:Z.Bounds F c (fun l => z (s l)) a x)
  (h:Z.Holds F (locs (jog c u)) s):
  a.Reads ((Z.mic F (jog c u) s).readK z) u x:=by
 rw [mic_readK]; exact g.read (h.comp z)
lemma of (live:Z.Live F) (h:Z.Holds F (locs (jog c u)) s)
  (g:a.Reads ((Z.eval F (jog c u)).readK s) u x):
  Z.Bounds F c s a x where
 live:=live
 somewhere:=⟨_,h⟩
 read {v} h':=by
  have g':a.Reads ((Z.mic F (jog c u) s).readK id) u x:=by rw [mic_readK]; exact g
  have d:=g'.move (v:=v) (live.moves h h' (.of_forall fun i => by
   simp only [jog_apply]; abel))
  rw [mic_readK] at d; exact d
lemma of_mic {s:L → D} {z:D → 𝓞 K}
  (live:Z.Live F) (h:Z.Holds F (locs (jog c u)) s)
  (g:a.Reads ((Z.mic F (jog c u) s).readK z) u x):
  Z.Bounds F c (fun l => z (s l)) a x:=by
 rw [mic_readK] at g; exact .of live (h.comp z) g
lemma of_center (live:Z.Live F) (h:Z.Holds F (locs c) s)
  (g:a.Reads ((Z.eval F c).readK s) 0 x):
  Z.Bounds F c s a x:=
 .of (u:=0) live (by simpa) (by rwa [jog_zero])
lemma linear (live:Z.Live F) (h:Z.Holds F (locs (jog c u)) s):
  Z.Bounds F c s a (.linear u):=
 .of live h .linear
lemma mono (g:Z.Bounds F c s a x)
  (hh:y.h ≤ᵐ[a.shell.μ] x.h) (hj:y.j ≤ᵐ[a.shell.μ] x.j):
  Z.Bounds F c s a y:=
 ⟨g.live,g.somewhere,fun h => (g.read h).mono hh hj⟩
lemma join (g:Z.Bounds F c s a x) (g':Z.Bounds F c s a y):
  Z.Bounds F c s a (x.join y):=
 ⟨g.live,g.somewhere,fun h => (g.read h).join (g'.read h)⟩
lemma add (g:Z.Bounds F c s a x) (g':Z.Bounds F c r a x)
  (h:Z.Holds F (locs (jog c u)) s) (h':Z.Holds F (locs (jog c u)) r):
  Z.Bounds F c (s+r) a x:=by
 refine of g.live (h.zip_call h' (· + ·)) ?_
 rw [map_add]
 exact (g.read h).add (g'.read h')
lemma neg (g:Z.Bounds F c s a x):Z.Bounds F c (-s) a x:=by
 obtain ⟨u,h⟩:=g.somewhere
 refine of g.live (h.comp Neg.neg) ?_
 rw [map_neg]
 exact (g.read h).neg
lemma sub (g:Z.Bounds F c s a x) (g':Z.Bounds F c r a x)
  (h:Z.Holds F (locs (jog c u)) s) (h':Z.Holds F (locs (jog c u)) r):
  Z.Bounds F c (s-r) a x:=by
 rw [sub_eq_add_neg]
 exact g.add g'.neg h (h'.comp Neg.neg)
lemma shift (g:Z.Bounds F (jog c u) s a x):
  Z.Bounds F c s a (x.shift u):=by
 obtain ⟨v,h⟩:=g.somewhere
 have t:=(g.read h).shift u
 rw [jog_jog] at h t
 exact .of g.live h t
lemma recenter (g:Z.Bounds F c s a x) (u):
  Z.Bounds F (jog c u) s a (x.shift (-u)):=
 .shift (by simpa)
lemma attach {d:ι → Base} {f:M → L} {G:Reel ι (CPlus p) M}
  (g:Z.Bounds F c s a x) (live:Z.Live G)
  (dvd : ∀ᶠ i in Z.ul,Reel.attach d f F i∣G i):
  Z.Bounds G (c+d) (fun l => s (f l)) a x:=by
 obtain ⟨u,h⟩:=g.somewhere
 have t:=g.mic (z:=id) h
 have h':=(h.attach d f).of_dvd dvd
 have ref:=g.live.refines_attach live h dvd
 have e:jog c u+d=jog (c+d) u:=by ext; simp [add_assoc]
 rw [e] at h' ref
 exact Bounds.of_mic (z:=id) (s:=s∘f) live h' (t.refine_listener ref)
lemma pull {f:M → L} {G:Reel ι (CPlus p) M}
  (g:Z.Bounds F c s a x) (live:Z.Live G)
  (dvd : ∀ᶠ i in Z.ul,Reel.pull f F i∣G i):
  Z.Bounds G c (fun l => s (f l)) a x:=by
 simpa using (g.attach (d:=0) (f:=f) live (by rw [Reel.attach_zero]; exact dvd))
lemma of_dvd (g:Z.Bounds F c s a x) (live:Z.Live G) (dvd : ∀ᶠ i in Z.ul,F i∣G i):
  Z.Bounds G c s a x:=
 g.pull (f:=id) live (by simpa)
lemma dvd (g:Z.Bounds F c s a x) (live:Z.Live G) (dvd:F∣G):
  Z.Bounds G c s a x:=
 g.of_dvd live (.of_forall fun _ => by obtain ⟨_,rfl⟩:=dvd; exact dvd_mul_right ..)
lemma mul (g:Z.Bounds F c s a x) (live:Z.Live (F*G)):
  Z.Bounds (F*G) c s a x:=
 g.dvd live (dvd_mul_right ..)
end Bounds
end Zoom
end CurveBSD.BSD.H
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open SharedCat CategoryTheory CategoryTheory Limits MonoidalCategory
open scoped Score
variable {A:Arith} {X Y:A.C}
def pitch (X:A.C):Score (Cut X):=
 .ofValid (geCut X) (Score.valid_of_limits (antitone_geCut X) (tendsto_geCut_left X)
  (tendsto_geCut_atBot X) (tendsto_geCut_atTop X))
lemma level_pitch (X:A.C) (s:ℝ):(pitch X).level s=geCut X s:=by rfl
lemma law_pitch (X:A.C):(pitch X).law=sigma X:=by
 symm
 exact sigma_eq_of_Ici X (pitch X).law_Ici
lemma push_pitch_le (f:X ⟶ Y) (s:ℝ):
  pushCut f ((pitch X).level s)≤(pitch Y).level s:=
 push_geCut_le f s
lemma slopesGE_pitch (X:A.C) (s:ℝ):
  SlopesGE X s ↔ Score.const s≤pitch X:=by
 rw [Score.const_le_iff_ae,slopesGE_iff_ae,law_pitch]
lemma slopesLE_pitch (X:A.C) [Bundle X] (s:ℝ):
  SlopesLE X s ↔ pitch X≤Score.const s:=by
 rw [Score.le_const_iff_ae,slopesLE_iff_ae,law_pitch]
lemma Semistable.pitch_eq {s:ℝ} (h:Semistable X s):pitch X=Score.const s:=by
 let:=h.le.bundle
 exact le_antisymm ((slopesLE_pitch ..).mp h.le) ((slopesGE_pitch ..).mp h.ge)
lemma pitch_neutral (X:A.C) [Neutral X]:pitch X=0:=
 (semistable_zero X).pitch_eq
open MeasureTheory
private lemma laws_transfer
  {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {M:Type*} [CompleteLattice M] [MetricSpace M] [LengthLattice M] [CompleteSpace M]
  {f:Score L} {g:Score M} {c:ℝ} (hc:0≤c)
  (h : ∀ s,size (g.level s)=c*size (f.level s)) (hf:f.L1):
  g.L1∧g.trace=c*f.trace:=by
 have hh:g.law=Real.toNNReal c•f.law:=by
  apply Measure.ext_of_Ici
  intro s
  rw [← ofReal_measureReal (μ:=g.law),Measure.smul_apply,
    ← ofReal_measureReal (μ:=f.law),Score.law_Ici,Score.law_Ici,h,
    ENNReal.ofReal_mul hc]
  rfl
 rw [Score.L1,Score.trace,hh,integral_smul_nnreal_measure]
 exact ⟨hf.smul_measure_nnreal,by
  change (c.toNNReal:ℝ)*f.trace=_; rw [Real.coe_toNNReal _ hc]⟩
private lemma pitch_inter
  [TensorSlope A] [Bundle X] [Bundle Y] (s t:ℝ):
  (tensorCut ((pitch X).level s) ((pitch Y).level t))≤(pitch (X ⊗ Y)).level (s+t):=by
 have ht:=(slopesGE_pitch ..).mp ((slopesGE_geSub X s).tensor (slopesGE_geSub Y t))
 rw [Score.const_le_iff] at ht
 have h:=push_pitch_le ((geSub X s).arrow ⊗ₘ (geSub Y t).arrow) (s+t)
 rw [ht, ← tensorCut_top_top,pushCut_tensor,pushCut_arrow_top,pushCut_arrow_top] at h
 simpa [level_pitch] using h
private lemma eq_box_of_trace {f:Score (Cut X)} {g:Score (Cut Y)}
  {k:Score (Cut (X ⊗ Y))} (hf:f.L1) (hg:g.L1) (hk:k.L1)
  (h : ∀ s t,(tensorCut (f.level s) (g.level t))≤k.level (s+t))
  (ht:k.trace=mass X*g.trace+mass Y*f.trace):
  k=(BSD.P2.Score.boxtimes f g):=by
 obtain ⟨hf',hf''⟩:=laws_transfer (g:=f.leftCy Y) (mass_nonneg Y)
  (fun s => by simp [mul_comm]) hf
 obtain ⟨hg',hg''⟩:=laws_transfer (g:=g.rightCy X) (mass_nonneg X)
  (fun s => by simp) hg
 symm
 apply Score.eq_of_le_of_trace (hf'.add hg') hk
 · apply Score.add_le_iff'.mpr
   intro s t
   rw [Score.level_leftCy,Score.level_rightCy, ← tensorCut_eq_inf]
   exact h s t
 · rw [Score.trace_add hf' hg',ht,hf'',hg'',add_comm]
section Tone
variable {S T:Subobject X}
open Classical in
def tone (S:Subobject X):Score (Cut X):=
 if h:liftCut S=⊤ then
  (pitch (S:A.C)).map (pushCut S.arrow)
   (.of_continuous (pushCut_mono _) (continuous_pushCut _) (pushCut_bot _)
    ((pushCut_arrow_top _).trans h))
 else 0
lemma level_tone (h:liftCut S=⊤) (s:ℝ):
  (tone S).level s=pushCut S.arrow ((pitch (S:A.C)).level s):=by
 rw [tone,dite_eq_left h,Score.level_map]
lemma law_tone (h:liftCut S=⊤):(tone S).law=sigma (S:A.C):=by
 symm
 apply sigma_eq_of_Ici
 intro s
 rw [Score.law_Ici,level_tone h,size_pushCut,level_pitch,pullCut_bot_of_mono]
 simp
lemma l1_tone (h:liftCut S=⊤):(tone S).L1:=by
 rw [Score.L1,law_tone h]
 exact integrable_sigma _
lemma trace_tone [Bundle X] (h:liftCut S=⊤):(tone S).trace=subdeg S:=by
 rw [Score.trace,law_tone h]
 exact (deg_eq_integral _).symm
lemma pitch_le_tone (h:liftCut S=⊤) (f:Y ⟶ X) (hf:imageSubobject f≤S)
  (s:ℝ):pushCut f ((pitch Y).level s)≤(tone S).level s:=by
 rw [level_tone h, ← S.factorThru_arrow _ (Subobject.image_le_iff.mp hf),pushCut_comp]
 exact pushCut_mono _ (push_pitch_le ..)
lemma push_tone_le {T:Subobject Y} (hs:liftCut S=⊤) (ht:liftCut T=⊤)
  (f:X ⟶ Y) (hf:S.push f≤T)
  (s:ℝ):pushCut f ((tone S).level s)≤(tone T).level s:=by
 rw [level_tone hs, ← pushCut_comp]
 exact pitch_le_tone ht _ hf s
lemma tone_mono (hs:liftCut S=⊤) (h:S≤T):tone S≤tone T:=by
 intro s
 have ht:liftCut T=⊤:=top_unique (hs ▸ liftCut_mono h)
 simpa using push_tone_le hs ht (𝟙 X) (by simpa) s
lemma tone_le_pitch (hs:liftCut S=⊤):tone S≤pitch X:=by
 intro s
 rw [level_tone hs]
 exact push_pitch_le ..
@[simp] theorem tone_top (X:A.C):tone (⊤:Subobject X)=pitch X:=by
 refine le_antisymm (tone_le_pitch (by simp)) fun s => ?_
 simpa using pitch_le_tone (S:=⊤) (by simp) (𝟙 X) le_top s
lemma d₁_tone [Bundle X] (hs:liftCut S=⊤) (ht:liftCut T=⊤):
  (tone S).d₁ (tone T) ≤ subdeg S + subdeg T - 2 * subdeg (S ⊓ T) := by
 have h:liftCut (S⊓T)=⊤:=by rw [liftCut_inf,hs,ht,inf_idem]
 apply (Score.d₁_triangle (l1_tone hs) (l1_tone h) (l1_tone ht)).trans
 rw [Score.d₁_comm,Score.d₁_of_le (l1_tone h) (l1_tone hs) (tone_mono h inf_le_left),
  Score.d₁_of_le (l1_tone h) (l1_tone ht) (tone_mono h inf_le_right),
  trace_tone hs,trace_tone h,trace_tone ht]
 linarith
private lemma mass_full_BX9c0618818df2 (hs:liftCut S=⊤):mass (S:A.C)=mass X:=by
 simpa using congrArg size hs
lemma tone_tensor [TensorSlope A] [Bundle X] [Bundle Y] {T:Subobject Y}
  (hs:liftCut S=⊤) (ht:liftCut T=⊤):
  tone (S.tensor T)=(BSD.P2.Score.boxtimes (tone S) (tone T)):=by
 have h:liftCut (S.tensor T)=⊤:=by rw [liftCut_tensor,hs,ht,tensorCut_top_top]
 apply eq_box_of_trace (l1_tone hs) (l1_tone ht) (l1_tone h)
 · intro s t
   rw [level_tone hs,level_tone ht, ← pushCut_tensor]
   exact le_trans (pushCut_mono _ (pitch_inter s t))
    (pitch_le_tone h _ (by rw [Subobject.tensor_def]) _)
 · rw [trace_tone hs,trace_tone ht,trace_tone h,subdeg_tensor,
    mass_full_BX9c0618818df2 hs,mass_full_BX9c0618818df2 ht]
   ring
end Tone
end CurveBSD.BSD.P2.H
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter
namespace BSD.H.Mat
open P2 P2.H
universe u
open SharedCat Functor.LaxMonoidal
variable {A:Arith.{u}} {X Y Z X' Y' Z' W:A.C}
def plot (s:SumFrame X Y Z) (f:GenHom X Y):Cut Z:=
 kernelSubobject ((A.η.map s.fst ≫ f)-A.η.map s.snd)
def std (X Y:A.C):SumFrame X Y (X ⊞ Y):=(BinSum.std X Y).fixed
@[local simp] theorem rewrite2499L33p1:BsdAux.TypeOf (@SumFrame.image_fst) := @SumFrame.image_fst
@[local simp] theorem rewrite2499L33p2:BsdAux.TypeOf (@SumFrame.image_snd) := @SumFrame.image_snd
section
variable (s:SumFrame X Y Z) (f:GenHom X Y)
def pen:GenHom X Z:=
 (s.image A.η).bin.lift (𝟙 _) f
@[simp] lemma pen_fst:
  pen s f ≫ A.η.map s.fst=𝟙 _:=
 (s.image A.η).lift_fst _ _
@[simp] lemma pen_fst_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  pen s f ≫ A.η.map s.fst ≫ BXw=BXw:=by
 apply BX.Follow.cancel
 apply pen_fst <;> assumption
@[simp] lemma pen_snd:
  pen s f ≫ A.η.map s.snd=f:=
 (s.image A.η).lift_snd _ _
@[simp] lemma pen_snd_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  pen s f ≫ A.η.map s.snd ≫ BXw=f ≫ BXw:=by
 apply BX.Follow.one
 apply pen_snd <;> assumption
lemma plot_factors {T:A.G} (g:T ⟶ A.η.obj Z):
  (plot s f).Factors g ↔ g ≫ A.η.map s.fst ≫ f=g ≫ A.η.map s.snd:=by
 rw [plot,kernelSubobject_factors_iff,Preadditive.comp_sub,sub_eq_zero]
lemma pen_factor:(plot s f).Factors (pen s f):=by simp [plot_factors]
lemma plot_arrow:
  (plot s f).arrow ≫ A.η.map s.fst ≫ f=(plot s f).arrow ≫ A.η.map s.snd:=by
 rw [← plot_factors]
 exact Subobject.factors_self _
lemma plot_arrow_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  (plot s f).arrow ≫ A.η.map s.fst ≫ f ≫ BXw=(plot s f).arrow ≫ A.η.map s.snd ≫ BXw:=by
 apply BX.Follow.threeTwo
 apply plot_arrow <;> assumption
lemma through_pen {T:A.G} (g:T ⟶ A.η.obj Z) (h:(plot s f).Factors g):
  (g ≫ A.η.map s.fst) ≫ pen s f=g:=by
 apply (s.image A.η).hom_ext
 · simp
 · simpa using (plot_factors ..).mp h
instance:IsIso ((plot s f).arrow ≫ A.η.map s.fst):=
 ⟨(plot s f).factorThru _ (pen_factor s f),
  by rw [← cancel_mono (plot s f).arrow,Category.assoc,Category.assoc,
      Subobject.factorThru_arrow,← Category.assoc,through_pen _ _ _ (Subobject.factors_self _),Category.id_comp],
  by simp⟩
lemma size_plot:size (plot s f)=P2.H.mass X:=
 len_iso (asIso ((plot s f).arrow ≫ A.η.map s.fst))
lemma plot_le_iff (U:Cut Z):plot s f≤U ↔ U.Factors (pen s f):=by
 constructor
 · exact fun h => Subobject.factors_of_le _ h (pen_factor s f)
 · intro h
   apply Subobject.le_of_factors
   rw [← through_pen s f (plot s f).arrow (Subobject.factors_self _)]
   exact Subobject.factors_of_factors_right _ h
lemma plot_injective:Function.Injective (plot s):=by
 intro f g e
 have h:=(plot_factors _ _ _).mp ((plot_le_iff _ _ _).mp e.le)
 simpa using h.symm
lemma axis:pushCut s.inr ⊤=kernelSubobject (A.η.map s.fst):=by
 have z:A.η.map s.inr ≫ A.η.map s.fst=0:=by simp [← Functor.map_comp]
 rw [pushCut,Subobject.push_top]
 apply le_antisymm (Subobject.image_le_kernel_iff.mpr z)
 let K:=kernelSubobject (A.η.map s.fst)
 have k:K.arrow ≫ A.η.map s.fst=0:=
  (kernelSubobject_factors_iff ..).mp (Subobject.factors_self K)
 have e:(K.arrow ≫ A.η.map s.snd) ≫ A.η.map s.inr=K.arrow:=by
  apply (s.image A.η).hom_ext
  · simp [z,k]
  · rw [SumFrame.image_snd,Category.assoc,Category.assoc,← Functor.map_comp (f:=s.inr)]
    simp
 apply Subobject.le_of_factors
 rw [← e]
 exact Subobject.factors_of_factors_right _ (Subobject.image_le_iff.mp le_rfl)
lemma exists_plot (U:Cut Z)
  (hi:U⊓pushCut s.inr ⊤=⊥)
  (hs:U⊔pushCut s.inr ⊤=⊤):
  ∃ f,plot s f=U:=by
 rw [axis] at hi
 have:IsIso (U.arrow ≫ A.η.map s.fst):=by
  refine (isIso_arrow_comp_iff ..).mpr ⟨hi,?_⟩
  have re:A.η.map s.inl ≫ A.η.map s.fst=𝟙 _:=by simp [← Functor.map_comp]
  have:=epi_of_epi_fac re
  have g:=congrArg (Subobject.push (A.η.map s.fst)) hs
  rw [Subobject.push_sup,pushCut, ← Subobject.push_comp, ← Functor.map_comp,
   SumFrame.inr_fst,Functor.map_zero,Subobject.push_zero,sup_bot_eq,
   Subobject.push_top,Subobject.image_eq_top_iff.mpr this] at g
  exact g
 let k:=asIso (U.arrow ≫ A.η.map s.fst)
 let g:=k.inv ≫ U.arrow ≫ A.η.map s.snd
 refine ⟨g,Eq.symm (eq_of_le_of_size_eq ?_ ?_)⟩
 · apply Subobject.le_of_factors
   rw [plot_factors, ← Category.assoc]
   exact k.hom_inv_id_assoc _
 · rw [size_plot]
   exact len_iso k
lemma plot_push:plot s f=Subobject.push (pen s f) ⊤:=by
 apply eq_of_forall_ge_iff
 intro U
 rw [plot_le_iff,Subobject.push_top,Subobject.image_le_iff]
lemma push_plot_le (k:GenHom Z Z') (t:SumFrame X' Y' Z') (g:GenHom X' Y'):
  Subobject.push k (plot s f)≤plot t g ↔
  pen s f ≫ k ≫ A.η.map t.fst ≫ g=pen s f ≫ k ≫ A.η.map t.snd:=by
 rw [plot_push,← Subobject.push_comp,Subobject.push_top,
  Subobject.image_le_iff,plot_factors,Category.assoc,Category.assoc]
lemma plot_transport (k:Z ≅ Z') (t:SumFrame X' Y' Z')
  (i:X ≅ X') (j:Y ≅ Y')
  (hx:k.hom ≫ t.fst=s.fst ≫ i.hom)
  (hy:k.hom ≫ t.snd=s.snd ≫ j.hom)
  (g:GenHom X' Y') (hg:A.η.map i.hom ≫ g=f ≫ A.η.map j.hom):
  pushCut k.hom (plot s f)=plot t g:=by
 apply eq_of_le_of_size_eq
 · rw [pushCut,push_plot_le, ← Functor.map_comp_assoc,hx,
    ← Functor.map_comp _ k.hom,hy]
   simp [hg]
 · rw [size_pushCut_mono,size_plot,size_plot,mass_iso i]
lemma plot_cylinder (W:A.C):
  (BSD.P2.H.tensorCut (⊤:Cut W) (plot s f))=plot (s.left W) (genTensor (𝟙 _) f):=by
 let g:=genTensor (𝟙 (A.η.obj W)) f
 let p:=genTensor (𝟙 (A.η.obj W)) (pen s f)
 have k:pen (s.left W) g=p:=by
  apply ((s.left W).image A.η).hom_ext
  · rw [SumFrame.image_fst,pen_fst]
    change 𝟙 _=p ≫ A.η.map (W ◁ s.fst)
    unfold p
    rw [map_whiskerLeft_genTensor,genTensor_comp,pen_fst]
    simp [genTensor]
  · rw [SumFrame.image_snd,pen_snd]
    change g=p ≫ A.η.map (W ◁ s.snd)
    unfold p
    rw [map_whiskerLeft_genTensor,genTensor_comp,pen_snd,Category.id_comp]
 rw [plot_push,plot_push,k,← tensorCut_top_top W X,
  tensorCut_eq_push,tensorCut_eq_push,← Subobject.push_tensor_whiskerLeft,
  ← Subobject.push_comp, ← Subobject.push_comp]
 simp [p,genTensor]
end
def spacer (X:A.C) (e:Y ≅ 𝟙_ A.C):X ⊗ Y ≅ X:=
 whiskerLeftIso X e ≪≫ ρ_ X
def scalarOf (e:Y ≅ 𝟙_ A.C) (f:GenHom Y Y):GenHom (𝟙_ A.C) (𝟙_ A.C):=
 A.η.map e.inv ≫ f ≫ A.η.map e.hom
lemma spacer_comp (X:A.C) (e:Y ≅ 𝟙_ A.C) (f:GenHom Y Y):
  A.η.map (spacer X e).hom ≫ byScalar (scalarOf e f) X =
  genTensor (𝟙 _) f ≫ A.η.map (spacer X e).hom:=by
 change A.η.map (X ◁ e.hom ≫ (ρ_ X).hom) ≫ _ =
  _ ≫ A.η.map (X ◁ e.hom ≫ (ρ_ X).hom)
 rw [Functor.map_comp,byScalar,Category.assoc,← Functor.map_comp_assoc (f:=(ρ_ X).hom),
  Iso.hom_inv_id,A.η.map_id,Category.id_comp,map_whiskerLeft_genTensor,
  genTensor_comp_assoc,genTensor_comp_assoc,scalarOf]
 simp
lemma plot_scalar (s:SumFrame Y Y Z) (t:SumFrame X X W)
  (e:Y ≅ 𝟙_ A.C) (k:X ⊗ Z ≅ W)
  (h:k.hom ≫ t.fst=X ◁ s.fst ≫ (spacer X e).hom)
  (j:k.hom ≫ t.snd=X ◁ s.snd ≫ (spacer X e).hom)
  (f:GenHom Y Y):
  pushCut k.hom ((BSD.P2.H.tensorCut ⊤ (plot s f))) =
   plot t (byScalar (scalarOf e f) X):=by
 rw [plot_cylinder]
 exact plot_transport _ _ k t (spacer X e) (spacer X e) h j _ (spacer_comp ..)
section
variable (s:SumFrame X Y Z) (a:GenHom X W) (b:GenHom Y W)
def blend:GenHom Z W:=
 (A.η.map s.fst ≫ a)+(A.η.map s.snd ≫ b)
@[simp]
lemma inl_blend:A.η.map s.inl ≫ blend s a b=a:=by
 rw [blend,Preadditive.comp_add,← Functor.map_comp_assoc,← Functor.map_comp_assoc]
 simp
@[simp] lemma inl_blend_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  A.η.map s.inl ≫ blend s a b ≫ BXw=a ≫ BXw:=by
 apply BX.Follow.one
 apply inl_blend <;> assumption
@[simp]
lemma inr_blend:A.η.map s.inr ≫ blend s a b=b:=by
 rw [blend,Preadditive.comp_add,← Functor.map_comp_assoc,← Functor.map_comp_assoc]
 simp
@[simp] lemma inr_blend_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  A.η.map s.inr ≫ blend s a b ≫ BXw=b ≫ BXw:=by
 apply BX.Follow.one
 apply inr_blend <;> assumption
lemma blend_expand (f:GenHom Z W):
  blend s (A.η.map s.inl ≫ f) (A.η.map s.inr ≫ f)=f:=by
 apply (s.image A.η).hom_ext' <;> simp [SumFrame.image_inl,SumFrame.image_inr]
def toStd:Z ≅ X ⊞ Y:=s.mapIso (std X Y) (.refl _) (.refl _)
lemma blend_toStd:A.η.map (toStd s).hom ≫ blend (std X Y) a b=blend s a b:=by
 simp only [blend,toStd,Preadditive.comp_add]
 rw [← Functor.map_comp_assoc,← Functor.map_comp_assoc]
 simp
lemma plot_toStd (f:GenHom X Y):
  pushCut (toStd s).hom (plot s f)=plot (std X Y) f:=
 plot_transport s f (toStd s) _ (.refl _) (.refl _)
  (by simp [toStd]) (by simp [toStd]) _ (by simp)
end
lemma row_eq_plot (a b:GenHom X X):
  row a b=plot (std (X ⊞ X) X) (blend (std X X) a b):=by
 simp only [row,plot,blend,Preadditive.comp_add,Functor.map_comp,Category.assoc]
 rfl
def toStd₂ (s:SumFrame X X Y) (t:SumFrame Y X Z):
  Z ≅ (X ⊞ X) ⊞ X:=
 t.mapIso (std (X ⊞ X) X) (toStd s) (.refl _)
lemma row_standard (s:SumFrame X X Y) (t:SumFrame Y X Z) (a b:GenHom X X):
  pushCut (toStd₂ s t).hom (plot t (blend s a b))=row a b:=by
 rw [row_eq_plot]
 exact plot_transport _ _ _ _ (toStd s) (.refl _)
  (by simp [toStd₂]) (by simp [toStd₂]) _ (by simp [blend_toStd])
section
variable (t:SumFrame Y X Z) (g:GenHom Y X)
def residual:GenHom Z X:=
 (A.η.map t.fst ≫ g)-A.η.map t.snd
@[simp]
lemma inl_residual:A.η.map t.inl ≫ residual t g=g:=by
 rw [residual,Preadditive.comp_sub,← Functor.map_comp_assoc,← Functor.map_comp]
 simp
@[simp] lemma inl_residual_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  A.η.map t.inl ≫ residual t g ≫ BXw=g ≫ BXw:=by
 apply BX.Follow.one
 apply inl_residual <;> assumption
@[simp]
lemma inr_residual:A.η.map t.inr ≫ residual t g = -𝟙 _:=by
 rw [residual,Preadditive.comp_sub,← Functor.map_comp_assoc,← Functor.map_comp]
 simp
@[simp] lemma inr_residual_assoc
  {BXZ} (BXw:_ ⟶ BXZ):
  A.η.map t.inr ≫ residual t g ≫ BXw=(-𝟙 _) ≫ BXw:=by
 apply BX.Follow.one
 apply inr_residual <;> assumption
lemma constrain (s:SumFrame X X W) (f:GenHom X X) (p q:GenHom X Z)
  (h:Subobject.push (blend s p q) (plot s f)≤plot t g):
  (p ≫ residual t g)+(f ≫ q ≫ residual t g)=0:=by
 have e:pen s f ≫ blend s p q ≫ residual t g=0:=by
  rw [residual,Preadditive.comp_sub,Preadditive.comp_sub,sub_eq_zero]
  rwa [push_plot_le] at h
 simpa [blend,Preadditive.add_comp,Preadditive.comp_add] using e
end
end BSD.H.Mat
end CurveBSD
end
end
section
open Filter
namespace CurveBSD
noncomputable section
open Real Finset Filter
open BSD.H.Mat
namespace BSD.P2.Detection
open Collision
structure BudgetPlan (F:Level) (I:Type*) where
 d:Pole
 e:Pole
 w:I → I → Pole
 d_eff:Effective F d
 e_eff:Effective F e
 w_eff (i j):Effective F (w i j)
 w_sep (i j):e⊓w i j=0
variable {F:Level} {I:Type*} (p:BudgetPlan F I)
structure Signal (b:ℕ) where
 r:Rate
 C:I → I → Box r
 L:I → Fin b → Box r
 R:I → Fin b → Box r
 err:Pole
 err_eff:Effective F err
 sep:p.e⊓err=0
 diag (i):C i i=1
 off {i j}:i≠j → Budget F (p.w i j-p.d) (C i j)
 left (i c):Budget F err (L i c)
 right (j c):Budget F err (R j c)
 residue (i j):
  Budget F (p.w i j+(err+err)-p.e) (C i j - ∑ c,R j c*L i c)
structure Resources (b:ℕ) where
 rate:ℝ
 pos:0<rate
 l:ℕ
 x:I → F
 far (i) (v:AbsPlace) (h:v.IsArch):
  2≤v.abs ↑(1 + -x i)
 expense {i j} (h:i≠j) (v:AbsPlace):
  ∃ t,v.abs ↑(1+(x i + -x j))=exp t∧(v.IsArch → 2≤exp t) ∧
   rate*(|t| - l*t+(1+2*l)*Pole.H (.inl v))≤(p.w i j-p.d) (.inl v)
 close (v:AbsPlace) (h:0<p.e (.inl v)):
  ¬ v.IsArch ∧ ∃ s,0<s ∧
   (∀ i,v.abs (x i)≤exp (-s))∧p.e (.inl v)≤rate*((b-1)*s)
end BSD.P2.Detection
end
noncomputable section
open Real Finset Filter
open BSD.H.Mat
namespace BSD.P2.Detection
open Collision
variable {F:Level} {I:Type*} {p:BudgetPlan F I} {b:ℕ}
namespace Resources
variable (s:Resources p b)
private def av (F:Level) (v:AbsPlace):Gauge F where
 av:=v.abs.comp F.toIntermediateField.val.toRingHom.injective
 H:=Pole.H (.inl v)
 cases:=by rw [Pole.H_inl]; split <;> simp
 ultra:=by
  intro h a b
  apply v.nonarch (by intro h'; rw [Pole.H_inl,ite_eq_left h'] at h; exact one_ne_zero h)
private def r:Rate where
 dim n := ⌈s.rate*(n+1)⌉₊
 pos n:=Nat.ceil_pos.mpr (mul_pos s.pos (by positivity))
 poly:=⟨⌈s.rate⌉₊, 1,fun n => by
  rw [pow_one]
  apply Nat.ceil_le.mpr; push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)⟩
private lemma pointwise (w ε:ℝ) (hε:0<ε) (σ:Speed):
  ∀ᶠ n in σ.scale.f,exp (s.r.dim n*(w/s.rate))≤σ.scale.rad n (w+ε):=by
 let c:=w/s.rate
 filter_upwards [σ.scale.s_top.eventually (eventually_ge_atTop (c/ε))] with n hn
 change c/ε ≤ ↑(n+1:ℕ) at hn
 push_cast at hn
 change exp (s.r.dim n*c)≤exp (↑(n+1:ℕ)*(w+ε))
 rw [exp_le_exp]; push_cast
 have h:(s.rate*(n+1))*c=(n+1)*w:=by
  rw [mul_comm s.rate,mul_assoc,mul_div_cancel₀ _ s.pos.ne']
 rcases le_total c 0 with hc|hc
 · exact (mul_le_mul_of_nonpos_right (Nat.le_ceil _) hc).trans
    (h.le.trans (by gcongr; exact le_add_of_nonneg_right hε.le))
 · apply (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (mul_nonneg s.pos.le (by positivity))).le hc).trans
   rw [add_one_mul,h,mul_add]
   exact add_le_add le_rfl ((div_le_iff₀ hε).mp hn)
private def coe (k:ℕ):Router.Sq k F →+* Router.Sq k Qbar:=
 F.toIntermediateField.val.toRingHom.mapMatrix
private lemma budget (q:Pole) (M : ∀ n,Router.Sq (s.r.dim n) F)
  (h : ∀ n v j i,(av F v).av (M n j i)≤exp (s.r.dim n*(q (.inl v)/s.rate))):
  Budget (r:=s.r) F q (fun n => coe _ (M n)):=by
 intro σ
 refine ⟨Eventually.of_forall (fun n i => (M n i.1 i.2).property), ?_, ?_⟩
 · intro v ε hε
   filter_upwards [s.pointwise (q (.inl v)) ε hε σ] with n hn i
   exact (h n v i.1 i.2).trans hn
 · refine ⟨q.finite_baseSupport.toFinset,Eventually.of_forall (fun n i v hv => ?_)⟩
   have hz:q (.inl v)=0:=by
    by_contra hz; exact hv ((Set.Finite.mem_toFinset _).mpr (Pole.mem_baseSupport hz))
   exact (h n v i.1 i.2).trans (by simp [hz])
private lemma high (F:Level) (v:AbsPlace) {r:ℝ} (h:v.IsArch → 2≤r) (hv:(av F v).H=1):
  2≤r ∧ ∃ σ:F →+* ℂ, ∀ x,(av F v).av x = ‖σ x‖ := by
 have ha:v.IsArch:=by
  by_contra ha
  simp [av,Pole.H_inl,ha] at hv
 obtain ⟨w,hw⟩:=ha.res F
 refine ⟨h ha,w.toInfinite.embedding,fun x => ?_⟩
 change v.abs x=_
 rw [v.abs_coe,hw,NumberField.InfinitePlace.norm_embedding_eq]
 exact w.norm_eq _
private def C (i j:I):Box s.r:=
 fun n => coe _ (Router.reply _ (s.l*s.r.dim n) (s.x i + -s.x j))
private lemma diag (i:I):s.C i i=1:=by funext n; simp [C]
private lemma off {i j:I} (hij:i≠j):Budget F (p.w i j-p.d) (s.C i j):=by
 unfold C
 refine s.budget _ _ fun n v i' j' => ?_
 obtain ⟨t,ht,ha,h⟩:=s.expense hij v
 rw [Router.reply,Matrix.of_apply]
 apply (Router.lift_bound (av F v) (t:=t) ht (high F v ha) j'.isLt i').trans
 rw [exp_le_exp,Nat.cast_mul]
 change _+_*Pole.H (.inl v)≤_
 apply (mul_le_mul_of_nonneg_left ((le_div_iff₀' s.pos).mpr h) (Nat.cast_nonneg _)).trans'
 exact le_of_eq (by rw [← posPart_add_negPart]; ring)
private def log (i:I):=Pole.growth ↑(1 + -s.x i)
private lemma exp_log (i) (v:AbsPlace):
  (av F v).av (1 + -s.x i)=exp (s.log i (.inl v)):=by
 obtain ⟨u,h⟩:=AbsPlace.surjective_base (.infinite ratInf)
 have pos:=(by norm_num:(0:ℝ)<2).trans_le (s.far i u h)
 rw [log,Pole.growth_inl,Real.exp_log (v.abs.pos_iff.mpr (u.abs.pos_iff.mp pos))]
 rfl
private def L (i:I) (c:Fin b):Box s.r:=
 fun _ => coe _ (Router.exitMat _ (s.x i) c)
private def R (j:I) (c:Fin b):Box s.r:=
 fun n => coe _ (Router.branch _ (s.l*s.r.dim n) (-s.x j) c)
private def leftFee (i:I):Pole:=
 (b:ℝ)•((s.log i)⁺ + (3:ℝ)•Pole.H)
private def rightFee (i:I):Pole:=
 (s.log i)⁺ - (s.l:ℝ)•s.log i+(b:ℝ)•(s.log i)⁻+(1+2*(s.l:ℝ))•Pole.H
private lemma left_local (i c):Budget F (s.rate•s.leftFee i) (s.L i c):=by
 unfold L
 refine s.budget _ _ fun n v i' j' => ?_
 have h:=Router.y_bound _ (s.exp_log i v)
 rw [AbsoluteValue.map_neg] at h
 apply (Router.exit_bound _ h (add_nonneg (posPart_nonneg _) (av F v).H_nn) c j' i').trans
 simp only [exp_le_exp,leftFee,Pole.smul_apply,Pole.posPart_apply,Pole.add_apply,
  mul_div_cancel_left₀ _ s.pos.ne',av]
 exact le_of_eq (by ring)
private lemma right_local (j c):Budget F (s.rate•s.rightFee j) (s.R j c):=by
 unfold R
 refine s.budget _ _ fun n v i' j' => ?_
 have h:v.IsArch → 2≤exp (s.log j (.inl v)):=by rw [← s.exp_log]; exact s.far j v
 rw [Router.branch,Matrix.of_apply]
 apply (Router.lift_bound _ (s.exp_log j v) (high F v h) (Router.slot_lt c j') i').trans
 simp only [exp_le_exp,rightFee,Pole.smul_apply,Pole.posPart_apply,Pole.add_apply,Pole.sub_apply,
  Pole.negPart_apply,Nat.cast_mul,mul_div_cancel_left₀ _ s.pos.ne',av]
 exact le_of_eq (by ring)
private def fee (i):=s.rate•(s.leftFee i⊔s.rightFee i)⁺
private lemma fee_eff (i):Effective F (s.fee i):=by
 have h:(s.log i).Valid F:=⟨Pole.isPin_growth _,Pole.growth_atLevel _⟩
 have hp:=h.sup .zero
 have hn:=h.neg.sup .zero
 exact (Effective.posPart
  (((hp.add (Pole.Valid.H.smul _)).smul _).sup
   (((hp.sub (h.smul _)).add (hn.smul _)).add (Pole.Valid.H.smul _)))).smul s.pos.le
variable [Fintype I]
private def err := ∑ i,s.fee i
private lemma eff:Effective F s.err:=
 sum_induction _ _ (fun _ _ => Effective.add) .zero (fun i _ => s.fee_eff i)
private lemma le_err (i) : s.fee i ≤ s.err :=
 single_le_sum (fun j _ => (s.fee_eff j).nonneg) (mem_univ i)
private lemma left (i c):Budget F s.err (s.L i c):=
 (s.left_local i c).mono ((smul_le_smul_of_nonneg_left
  ((le_posPart _).trans' le_sup_left) s.pos.le).trans (s.le_err i))
private lemma right (i c):Budget F s.err (s.R i c):=
 (s.right_local i c).mono ((smul_le_smul_of_nonneg_left
  ((le_posPart _).trans' le_sup_right) s.pos.le).trans (s.le_err i))
private lemma err_zero (v:AbsPlace) (h:0<p.e (.inl v)):
  s.err (.inl v)=0:=by
 obtain ⟨ha,d,hd,hx,-⟩:=s.close v h
 rw [err,Pole.sum_apply]
 refine sum_eq_zero fun i _ => ?_
 have ht:s.log i (.inl v)=0:=by
  rw [log,Pole.growth_inl]; push_cast
  rw [(AbsPlace.nonarch ha).add_eq_left_of_lt v.abs.map_neg,map_one,Real.log_one]
  rw [AbsoluteValue.map_neg,map_one]
  exact (hx i).trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos hd))
 simp [fee,leftFee,rightFee,Pole.H_inl,ha,ht]
private lemma residue (i j):
  Budget F (p.w i j+(s.err+s.err)-p.e) (s.C i j - ∑ c,s.R j c*s.L i c):=by
 have hw:=(p.w_eff i j).nonneg
 have he:=add_nonneg s.eff.nonneg s.eff.nonneg
 have hC:Budget F (p.w i j) (s.C i j):=by
  by_cases h:i=j
  · subst i; rw [s.diag]; exact Budget.one.mono hw
  · exact (s.off h).mono (sub_le_self _ p.d_eff.nonneg)
 have hb:Budget F (p.w i j+(s.err+s.err)) (s.C i j - ∑ c,s.R j c*s.L i c):=by
  rw [sub_eq_add_neg]
  apply (hC.mono (le_add_of_nonneg_right he)).add
  apply Budget.neg; refine Budget.mono ?_ (le_add_of_nonneg_left hw)
  exact sum_induction _ _ (fun _ _ => Budget.add) Budget.zero
   (fun c _ => (s.right j c).mul (s.left i c))
 intro σ
 refine ⟨(hb σ).mem, ?_,(hb σ).outside⟩
 intro v ε hε
 rcases (p.e_eff.nonneg (.inl v)).eq_or_lt with h|h
 · change 0=_ at h
   rw [Pole.sub_apply,← h,sub_zero]
   exact (hb σ).point v ε hε
 obtain ⟨ht,d,hd,hx,he'⟩:=s.close v h
 filter_upwards [s.pointwise ((p.w i j+(s.err+s.err)-p.e) (.inl v)) ε hε σ] with n hn a
 apply hn.trans'
 have hu:(s.C i j - ∑ c,s.R j c*s.L i c) n =
   coe _ (Router.residue _ (s.l*s.r.dim n) b (-s.x j) (s.x i)):=by
  simp [Finset.sum_apply,C,R,L,Router.residue]
 rw [hu]
 change (av F v).av (Router.residue _ (s.l*s.r.dim n) b (-s.x j) (s.x i) a.1 a.2)≤_
 have h0:(av F v).H=0:=by simp [av,Pole.H_inl,ht]
 apply (Router.residue_bound (av F v) h0 hd
  (by rw [AbsoluteValue.map_neg]; exact hx j) (hx i) a.1 a.2).trans
 rw [exp_le_exp,show -(((b:ℝ)*s.r.dim n-s.r.dim n)*d) =
  (s.r.dim n:ℝ)*(-(((b:ℝ)-1)*d)) by ring,Pole.sub_apply]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 rw [le_div_iff₀' s.pos,mul_neg]
 exact (neg_le_neg he').trans (le_add_of_nonneg_left (add_nonneg hw he (.inl v)))
include s in
lemma exists_signal:Nonempty (Signal p b):=by
 refine ⟨⟨_,_,_,_,_,s.eff, ?_,s.diag,s.off,s.left,s.right,s.residue⟩⟩
 refine le_antisymm ?_ (le_inf p.e_eff.nonneg s.eff.nonneg)
 rintro (v|z)
 · rcases le_or_gt (p.e (.inl v)) 0 with h|h
   · exact min_le_of_left_le h
   · exact min_le_of_right_le (s.err_zero _ h).le
 · exact min_le_of_left_le (p.e_eff.valid.1 z).le
end Resources
end BSD.P2.Detection
end
end CurveBSD
end
noncomputable section
section
private noncomputable abbrev rangeClosure {α:Type*} [TopologicalSpace α] (s:Set α):=closure s
open CategoryTheory
open Filter
namespace CurveBSD
open CategoryTheory MonoidalCategory Filter Filter Topology
namespace BSD.H2.Raw
open CAT
variable {G:Rig} {A B:G} (X:Raw G)
section
variable {I:Type} (l:Ultrafilter I)
def diag (x:X.pt A):(ul l (fun _ => X)).pt A:=
 mkUL l _ (fun _ => x)
lemma seat_diag (x:X.pt A):Seat (X.diag l x) (fun _ => x):=
 seat_mk ⟨dist x 0, .of_forall fun _ => le_rfl⟩
def diagEmb:X.Embedding (ul l (fun _ => X)) (𝟭 G) 1 where
 pos:=one_pos
 map:=X.diag l
 dist_map x y:=by
  rw [one_mul]
  exact tendsto_nhds_unique ((X.seat_diag l x).dist_lim (X.seat_diag l y)) tendsto_const_nhds
 map_zero _:=(X.seat_diag l 0).unique seat_zero
 map_sup x y:=(X.seat_diag l (x⊔y)).unique ((X.seat_diag l x).sup (X.seat_diag l y))
 map_inf x y:=(X.seat_diag l (x⊓y)).unique ((X.seat_diag l x).inf (X.seat_diag l y))
 map_shift t x:=by
  rw [one_mul]
  exact (X.seat_diag l _).unique ((X.seat_diag l x).shift t)
 map_act e x:=(X.seat_diag l _).unique ((X.seat_diag l x).act e)
 map_ten x y:=((X.seat_diag l _).unique ((X.seat_diag l x).ten (X.seat_diag l y))).trans
  (Device.act_refl ..).symm
 map_blk s x y:=(X.seat_diag l _).unique ((X.seat_diag l x).blk (X.seat_diag l y) s)
end
namespace Embedding
variable {X} {Y:Raw G} (f:X.Embedding Y (𝟭 G) 1)
def range:Y.Region where
 set A:=Set.range (f.map (A:=A))
 zero_mem A:=⟨0,f.map_zero A⟩
 sup_mem:=by rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_,f.map_sup ..⟩
 inf_mem:=by rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_,f.map_inf ..⟩
 shift_mem t:=by
  rintro _ ⟨x,rfl⟩
  exact ⟨shift t x,(f.map_shift t x).trans (by rw [one_mul])⟩
 act_mem e:=by rintro _ ⟨_,rfl⟩; exact ⟨_,f.map_act e _⟩
 ten_mem:=by
  rintro _ _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨_,(f.map_ten x y).trans (Y.act_refl _)⟩
 blk_mem s:=by rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_,f.map_blk s _ _⟩
 proj_mem s:=by rintro _ ⟨_,rfl⟩; exact ⟨_,f.map_proj s _⟩
 restr_mem s:=by rintro _ ⟨_,rfl⟩; exact ⟨_,f.map_restr s _⟩
def closure:X.Embedding f.range.closure.raw (𝟭 G) 1 where
 pos:=one_pos
 map x:=⟨f.map x,subset_closure (Set.mem_range_self _)⟩
 dist_map x y:=f.dist_map x y
 map_zero A:=Subtype.ext (f.map_zero A)
 map_sup x y:=Subtype.ext (f.map_sup x y)
 map_inf x y:=Subtype.ext (f.map_inf x y)
 map_shift t x:=Subtype.ext (f.map_shift t x)
 map_act e x:=Subtype.ext (f.map_act e x)
 map_ten x y:=Subtype.ext (f.map_ten x y)
 map_blk s x y:=Subtype.ext (f.map_blk s x y)
lemma closure_denseRange (A:G):DenseRange (f.closure.map (A:=A)):=by
 intro x
 rw [Metric.mem_closure_iff]
 intro ε hε
 have hx:x.1∈rangeClosure (Set.range f.map):=x.2
 obtain ⟨_,⟨y,rfl⟩,h⟩:=Metric.mem_closure_iff.mp hx ε hε
 exact ⟨_,⟨y,rfl⟩,h⟩
end Embedding
namespace Completion
def l:Ultrafilter ℕ:=Ultrafilter.of atTop
lemma complete (A:G):CompleteSpace ((ul l (fun _ => X)).pt A):=
 UL.complete ⟨id,tendsto_id'.mpr (Ultrafilter.of_le _)⟩
abbrev region:=(X.diagEmb l).range.closure
end Completion
open Completion
def completion:Raw G:=(region X).raw
def cmpEmb:X.Embedding X.completion (𝟭 G) 1:=
 (X.diagEmb l).closure
def cmp (x:X.pt A):X.completion.pt A:=X.cmpEmb.map x
lemma denseRange_cmp (A:G):DenseRange (X.cmp (A:=A)):=
 (X.diagEmb l).closure_denseRange A
instance (A:G):CompleteSpace (X.completion.pt A):=by
 have:=complete X A
 exact (show IsClosed ((region X).set A) from isClosed_closure).completeSpace_coe
instance [X.AllTight]:X.completion.AllTight where
 tight A:=Tight.of_point 0 (closure_minimal
  (show Set.range (X.cmp (A:=A))⊆{x | Near 0 x} by
   rintro _ ⟨x,rfl⟩
   have h:=(X.cmpEmb.near_map 0 x).mpr (near _ _)
   rw [X.cmpEmb.map_zero] at h
   exact h)
  (isClosed_near_right _) <| X.denseRange_cmp A ·)
instance [X.AllTight]:X.completion.Geo:=geo_of_allTight _ inferInstance
instance [X.Factor]:X.completion.Factor:=
 inferInstanceAs (region X).raw.Factor
lemma obeys_completion {L:Law} (h:X.Obeys L):X.completion.Obeys L:=
 (region X).emb.obeys (obeys_ul (.of_forall fun _ => h))
@[simp] theorem dist_cmp (x y:X.pt A):dist (X.cmp x) (X.cmp y)=dist x y:=
 (X.cmpEmb.dist_map x y).trans (one_mul _)
@[simp] theorem cmp_zero (A:G):X.cmp (0:X.pt A)=0:=X.cmpEmb.map_zero A
@[simp] theorem cmp_sup (x y:X.pt A):X.cmp (x⊔y)=X.cmp x⊔X.cmp y:=X.cmpEmb.map_sup x y
@[simp] theorem cmp_inf (x y:X.pt A):X.cmp (x⊓y)=X.cmp x⊓X.cmp y:=X.cmpEmb.map_inf x y
@[simp] theorem cmp_shift (t) (x:X.pt A):X.cmp (shift t x)=shift t (X.cmp x):=
 (X.cmpEmb.map_shift t x).trans (by rw [one_mul];rfl)
@[simp] theorem vol_cmp (x:X.pt A):vol (X.cmp x)=vol x:=
 (X.cmpEmb.vol_map x).trans (one_mul _)
@[simp] theorem cmp_act (e:A ≅ B) (x:X.pt A):X.cmp ((Device.act _ e x))=(Device.act _ e (X.cmp x)):=
 X.cmpEmb.map_act e x
@[simp] theorem cmp_ten (x:X.pt A) (y:X.pt B):
  X.cmp ((Device.ten _ x y))=(Device.ten _ (X.cmp x) (X.cmp y)):=
 (X.cmpEmb.map_ten x y).trans (X.completion.act_refl _)
variable {C:G} (s:SumFrame A B C)
@[simp] theorem cmp_blk (x:X.pt A) (y:X.pt B):
  X.cmp (Raw.blk _ s x y)=(Raw.blk _ s (X.cmp x) (X.cmp y)):=
 X.cmpEmb.map_blk s x y
@[simp] theorem cmp_proj (z:X.pt C):X.cmp ((Raw.proj _) s z)=(Raw.proj _) s (X.cmp z):=
 X.cmpEmb.map_proj s z
@[simp] theorem cmp_restr (z:X.pt C):X.cmp ((Raw.restr _) s z)=(Raw.restr _) s (X.cmp z):=
 X.cmpEmb.map_restr s z
end BSD.H2.Raw
end CurveBSD
end
namespace CurveBSD.BSD.P2
section
open CurveBSD.BSD.Bound
namespace Seam
instance:Apart Seam where
 apart p q := ∀ z,p z=0∨q z=0
 symm _ _ h z:=(h z).symm
 zero_left _ _ := .inl rfl
instance:SeamFlip Seam where
 rev:={
  toFun:=transpose
  map_zero':=by apply Seam.ext; intro z; simp only [toProfile_transpose,Profile.transpose_apply,
   toProfile_zero,Profile.zero_apply,mul_zero]
  map_add' p q:=by
   apply Seam.ext; intro z
   simp only [toProfile_transpose,toProfile_add,Profile.transpose_apply,
    Profile.add_apply,mul_add]
  monotone':=by
   intro p q h z
   change p.transpose z≤q.transpose z
   simp only [toProfile_transpose,Profile.transpose_apply]
   exact mul_le_mul_of_nonneg_left (h _) (inv_nonneg.mpr z.R_pos.le)
 }
 rev_rev:=transpose_transpose
@[simp] lemma toProfile_rev (p:Seam):(rev p).toProfile=p.toProfile.transpose:=rfl
end Seam
variable {I J:Type} {u:I → ℝ} {v:J → ℝ}
 {p q:I → Seam} {a b:ℝ}
namespace Seam
structure CtrlDecay (u:I → ℝ) (p:I → Seam) (a:ℝ):Prop where
 decay (i:I):(p i).HasDecay a
 norm (k:ℕ):ExpLin u (fun i => (p i).decayNorm a k)
lemma expLin_norm_of_le {k:ℕ} {g:I → ℝ} (hg:ExpLin u g)
  (h : ∀ i,(p i).decayNorm a k≤g i):
  ExpLin u (fun i => (p i).decayNorm a k):=by
 apply hg.of_le'
 intro i
 rw [abs_of_nonneg ((p i).decayNorm_nonneg a k)]
 exact h i
namespace CtrlDecay
lemma mono (hp:CtrlDecay u p a) (h:b≤a):CtrlDecay u p b where
 decay i:=(hp.decay i).mono h
 norm k:=expLin_norm_of_le (hp.norm k) (fun i => (hp.decay i).norm_mono h k)
lemma const (u:I → ℝ) {p:Seam} (hp:p.HasDecay a):
  CtrlDecay u (fun _ => p) a where
 decay _:=hp
 norm _:=ExpLin.const _ _
lemma add (hp:CtrlDecay u p a) (hq:CtrlDecay u q a):
  CtrlDecay u (fun i => p i+q i) a where
 decay i:=(hp.decay i).add (hq.decay i)
 norm k:=expLin_norm_of_le ((hp.norm k).add (hq.norm k))
  (fun i => (hp.decay i).norm_add (hq.decay i) k)
lemma neg (hp:CtrlDecay u p a):
  CtrlDecay u (fun i => -p i) a where
 decay i:=(hp.decay i).neg
 norm k:=expLin_norm_of_le (hp.norm k)
  (fun i => (hp.decay i).norm_neg k)
lemma transpose (hp:CtrlDecay u p a):
  CtrlDecay u (fun i => (p i).transpose) a where
 decay i:=(hp.decay i).transpose
 norm k:=expLin_norm_of_le (hp.norm k)
  (fun i => (hp.decay i).norm_transpose k)
lemma smul (hp:CtrlDecay u p a) {c:I → ℝ} (hc:ExpLin u c):
  CtrlDecay u (fun i => c i•p i) a where
 decay i:=(hp.decay i).smul (c i)
 norm k:=expLin_norm_of_le (hc.abs.mul (hp.norm k))
  (fun i => (hp.decay i).norm_smul (c i) k)
lemma reindex (hp:CtrlDecay u p a) (r:J → I) (hr:Lin v (u∘r)):
  CtrlDecay v (fun j => p (r j)) a where
 decay _:=hp.decay _
 norm k:=((hp.norm k).comp r).mono hr
lemma ite (hp:CtrlDecay u p a) (hq:CtrlDecay u q a)
  (t:I → Prop) [DecidablePred t]:
  CtrlDecay u (fun i => if t i then p i else q i) a where
 decay i:=by split; exact hp.decay i; exact hq.decay i
 norm k:=(ExpLin.ite t (hp.norm k) (hq.norm k)).congr (fun _ => by split <;> rfl)
end CtrlDecay
instance:Controls Seam where
 controlled u p:=
  (∃ F, ∀ i,(p i).AtLevel F) ∧ ∃ a>1/2,CtrlDecay u p a
 const u p:=by
  obtain ⟨F,hF⟩:=p.level
  obtain ⟨_,ha,hp⟩:=p.smooth
  exact ⟨⟨F,fun _ => hF⟩,_,ha, .const u hp⟩
 add:=by
  rintro _ _ _ _ ⟨⟨F,hF⟩,_,ha,hp⟩ ⟨⟨K,hK⟩,_,hb,hq⟩
  exact ⟨⟨F⊔K,fun i => ((hF i).mono le_sup_left).add ((hK i).mono le_sup_right)⟩,_,
   lt_min ha hb,(hp.mono (min_le_left ..)).add (hq.mono (min_le_right ..))⟩
 neg:=by
  rintro _ _ _ ⟨⟨F,hF⟩,_,ha,hp⟩
  exact ⟨⟨F,fun i => (hF i).neg⟩,_,ha,hp.neg⟩
 ite:=by
  rintro _ _ _ _ t _ ⟨⟨F,hF⟩,_,ha,hp⟩ ⟨⟨K,hK⟩,_,hb,hq⟩
  refine ⟨⟨F⊔K,fun i => ?_⟩,_,
   lt_min ha hb,(hp.mono (min_le_left ..)).ite (hq.mono (min_le_right ..)) t⟩
  dsimp only
  split
  · exact (hF i).mono le_sup_left
  · exact (hK i).mono le_sup_right
 reindex:=by
  rintro _ _ _ _ _ r hr ⟨⟨F,hF⟩,_,ha,hp⟩
  exact ⟨⟨F,fun _ => hF _⟩,_,ha,hp.reindex r hr⟩
end Seam
namespace Controlled
lemma seam_level (hp:Controlled u p) : ∃ F, ∀ i,(p i).AtLevel F:=hp.1
lemma seam_decay (hp:Controlled u p) : ∃ a>1/2,Seam.CtrlDecay u p a:=hp.2
lemma seam_decay_of_le (hp:Controlled u p) (ha:a≤1/2):Seam.CtrlDecay u p a:=by
 obtain ⟨_,hb,h⟩:=hp.seam_decay
 exact h.mono (ha.trans hb.le)
lemma seam_transpose (hp:Controlled u p):
  Controlled u (fun i => (p i).transpose):=by
 obtain ⟨⟨F,hF⟩,_,ha,hp⟩:=hp
 exact ⟨⟨F,fun i => (hF i).transpose⟩,_,ha,hp.transpose⟩
lemma seam_smul (hp:Controlled u p) {c:I → ℝ} (hc:ExpLin u c):
  Controlled u (fun i => c i•p i):=by
 obtain ⟨⟨F,hF⟩,_,ha,hp⟩:=hp
 exact ⟨⟨F,fun i => (hF i).smul (c i)⟩,_,ha,hp.smul hc⟩
end Controlled
namespace Seam
instance:ControlsFlip Seam where
 rev_control:=Controlled.seam_transpose
instance:ControlsSMul Seam where
 smul_control hc hp:=hp.seam_smul hc
def Short (u:I → ℝ) (p:I → Seam):Prop:=
 ∃ L,Lin u L ∧ ∀ i z,p i z≠0 → |z.t| ≤ L i
namespace Short
end Short
end Seam
end
section
namespace Profile.HasDecay
variable {a:ℝ} {p:Profile}
lemma abs_mu_le (h:p.HasDecay a) (ha:1/2<a):
  |p.mu| ≤ p.decayNorm a 0*(2/(a-1/2)):=
 p.abs_mu_le.trans (h.bound.mu_abs_le ha)
lemma abs_nu_le (h:p.HasDecay a) (ha:1/2<a):
  |p.nu| ≤ p.decayNorm a 0*(2/(a-1/2)):=
 p.abs_nu_le.trans (h.bound.nu_abs_le ha)
end Profile.HasDecay
namespace Seam
instance:Mass Seam ℝ where
 mass:=
  { toFun:=fun p => p.mu
    map_zero':=Profile.mu_zero
    map_add':=fun _ _ => Profile.mu_add ..
    monotone':=fun _ _ h => Profile.mu_mono h }
variable (p:Seam)
end Seam
open CurveBSD.BSD.Bound
variable {I:Type} {u:I → ℝ} {p:I → Seam}
lemma Controlled.seam_mu (hp:Controlled u p):ExpLin u (fun i => (p i).mu):=by
 obtain ⟨a,ha,h⟩:=hp.seam_decay
 exact ((h.norm 0).mul (ExpLin.const u _)).of_le' (fun i => (h.decay i).abs_mu_le ha)
instance:ControlsMass Seam where
 mass_control:=Controlled.seam_mu
end
end CurveBSD.BSD.P2
section
open Filter
open Real.Bound
namespace CurveBSD.BSD.P2
open Real CurveBSD.BSD.Bound Real.Bound Filter Topology
namespace Seam
def cut (p:Seam) (T:ℝ):Seam:=
 p.win (P1.cutoff T) (P1.cutoff.decay T)
variable (p q:Seam) (T:ℝ)
@[simp] lemma cut_apply (z:TimeAxis):
  p.cut T z=P1.cutoff T z.t*p z:=rfl
lemma signal_cut:(p.cut T).signal=P1.cutSignal p.signal T:=
 signal_win p _ _
def cutLinear (T:ℝ):Seam →ₗ[ℝ] Seam where
 toFun p:=p.cut T
 map_add' _ _:=ext (fun _ => mul_add ..)
 map_smul' _ _:=ext (fun _ => mul_left_comm ..)
@[simp] lemma cutLinear_apply:cutLinear T p=p.cut T:=rfl
@[simp] lemma zero_cut:cut 0 T=0:=map_zero (cutLinear T)
@[simp] lemma add_cut:(p+q).cut T=p.cut T+q.cut T:=map_add (cutLinear T) p q
@[simp] lemma neg_cut:(-p).cut T = -(p.cut T):=map_neg (cutLinear T) p
@[simp] lemma sub_cut:(p-q).cut T=p.cut T-q.cut T:=map_sub (cutLinear T) p q
@[simp] lemma smul_cut (c:ℝ):(c•p).cut T=c•p.cut T:=
 map_smul (cutLinear T) c p
@[simp] lemma transpose_cut:p.transpose.cut T=(p.cut T).transpose:=by
 apply Seam.ext; intro z
 rw [cut_apply,toProfile_transpose,toProfile_transpose,Profile.transpose_apply,
  Profile.transpose_apply,cut_apply,TimeType.inv_t,P1.cutoff.neg,mul_left_comm]
@[simp] lemma rev_cut:(rev p).cut T=rev (p.cut T):=transpose_cut p T
variable {p q T}
lemma cut_atLevel {F:Level} (hp:p.AtLevel F) (T:ℝ):(p.cut T).AtLevel F:=
 atLevel_win hp _ _
lemma cut_support {z} (h:p.cut T z≠0) : |z.t| < T+1:=
 P1.cutoff.support (left_ne_zero_of_mul h)
lemma cut_compact (p:Seam) (T:ℝ):(p.cut T).Compact:=
 ⟨T+1,fun _ h => (cut_support h).le⟩
lemma cut_nonneg (hp:0≤p) (T:ℝ):0≤p.cut T:=
 fun z => mul_nonneg (P1.cutoff.nonneg ..) (hp z)
lemma cut_le (hp:0≤p) (T:ℝ):p.cut T≤p:=
 fun z => mul_le_of_le_one_left (hp z) (P1.cutoff.le_one ..)
lemma cut_decay (p:Seam) (T a:ℝ):(p.cut T).HasDecay a:=
 (p.cut T).smooth.hasDecay_of_compact (p.cut_compact T) _
variable {a b:ℝ}
lemma tendsto_cut_tail_norm_of_lt (hp:p.HasDecay a) (h:b<a) (k:ℕ):
  Tendsto (fun T => (p-p.cut T).decayNorm b k) atTop (𝓝 0):=by
 simp only [Profile.decayNorm,toProfile_sub,Profile.signal_sub,signal_cut]
 exact hp.decay.tendsto_tail h k
lemma tendsto_cut_tail_norm (p:Seam) (hb:b≤1/2) (k:ℕ):
  Tendsto (fun T => (p-p.cut T).decayNorm b k) atTop (𝓝 0):=by
 obtain ⟨a,ha,hp⟩:=p.smooth
 exact tendsto_cut_tail_norm_of_lt hp (lt_of_le_of_lt hb ha) k
lemma tendsto_mu_cut (p:Seam):
  Tendsto (fun T => (p.cut T).mu) atTop (𝓝 p.mu):=by
 obtain ⟨a,ha,hp⟩:=p.smooth
 obtain ⟨b,hb,h⟩:=exists_between ha
 apply tendsto_iff_dist_tendsto_zero.mpr
 have ht:=(tendsto_cut_tail_norm_of_lt hp h 0).mul_const (2/(b-1/2))
 rw [zero_mul] at ht
 refine squeeze_zero (fun _ => dist_nonneg) (fun T => ?_) ht
 rw [dist_comm,Real.dist_eq, ← Profile.mu_sub]
 exact ((hp.mono h.le).sub (p.cut_decay T b)).abs_mu_le hb
lemma tendsto_nu_cut (p:Seam):
  Tendsto (fun T => (p.cut T).nu) atTop (𝓝 p.nu):=by
 simpa using p.transpose.tendsto_mu_cut
end Seam
variable {I:Type} {u:I → ℝ} {p:I → Seam} {a b:ℝ}
namespace Seam.CtrlDecay
end Seam.CtrlDecay
end CurveBSD.BSD.P2
end
namespace CurveBSD.BSD.P2
open CurveBSD.BSD.Bound P1
namespace Profile
variable {a M r:ℝ} {p:Profile} {F:Level}
lemma factors_signal_iff:
  Function.FactorsThrough p.signal F.res ↔ p.AtLevel F:=by
 constructor
 · intro h x y he
   have ht:x.t=y.t:=by simpa using congrArg TimeType.t he
   have hs:=congrFun (h (show F.res x.g=F.res y.g from congrArg TimeType.g he)) x.t
   rw [signal,signal,ht] at hs
   have hs':=mul_left_cancel₀ (Real.exp_ne_zero _) hs
   have hx:(⟨y.t,x.g⟩:TimeAxis)=x:=TimeType.ext ht.symm rfl
   rwa [hx] at hs'
 · intro h g g' he
   funext x
   exact congrArg (Real.exp (x/2) * ·) (h (TimeType.ext rfl he))
lemma AtLevel.factors_signal (h:p.AtLevel F):Function.FactorsThrough p.signal F.res:=
 factors_signal_iff.mpr h
private lemma _hull_nonneg (hb:Bound a M p):0≤M:=
 (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)).trans (hb 1)
def hull (p:Profile) (r:ℝ):Seam:=
 if hr:0<r then
  Seam.ofSignal (fun g => smoothHull r (p.signal g))
   (by
    obtain ⟨F,hF⟩:=p.level
    exact ⟨F,fun _ _ h => congrArg _ (hF.factors_signal h)⟩)
   (by
    obtain ⟨a,ha,M,hb⟩:=p.tail
    exact ⟨a,ha,(decay_smoothHull (fun g x => hb ⟨x,g⟩) (by linarith)
     (_hull_nonneg hb) hr).1⟩)
 else 0
lemma AtLevel.hull (hp:p.AtLevel F) (r:ℝ):(p.hull r).AtLevel F:=by
 unfold Profile.hull
 split
 · exact Seam.atLevel_ofSignal (fun _ _ h => congrArg _ (hp.factors_signal h))
 · exact AtLevel.zero
lemma hull_signal (p:Profile) (hr:0<r):
  (p.hull r).signal=fun g => smoothHull r (p.signal g):=by
 rw [hull,dite_eq_left hr,Seam.signal_ofSignal]
lemma signal_bounded (p:Profile) (g:GQ) : ∃ M, ∀ x, |p.signal g x| ≤ M:=by
 obtain ⟨a,ha,M,hb⟩:=p.tail
 refine ⟨M,fun x => le_trans ?_ (hb ⟨x,g⟩)⟩
 exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
  (mul_nonneg (by linarith) (abs_nonneg _)))
lemma hull_support {z:TimeAxis} (h:p.hull r z≠0):
  ∃ x,dist x z.t<r∧p ⟨x,z.g⟩≠0:=by
 have hr:0<r:=by
  by_contra hn
  exact h (by rw [hull,dite_eq_right hn]; rfl)
 have hs:(p.hull r).signal z.g z.t≠0:=mul_ne_zero (Real.exp_ne_zero _) h
 rw [hull_signal p hr] at hs
 obtain ⟨x,hx,hs'⟩:=smoothHull_support (p.signal_bounded z.g) hr hs
 exact ⟨x,hx,right_ne_zero_of_mul hs'⟩
@[simp] lemma hull_zero (r:ℝ):hull 0 r=0:=by
 apply Seam.ext; intro z
 by_contra hn
 obtain ⟨_,_,h⟩:=hull_support hn
 exact h rfl
end Profile
variable {I:Type} {u:I → ℝ}
namespace Seam
def upper (p:Seam):Seam:=(|p.toProfile|).hull 1
@[simp] lemma upper_zero:upper 0=0:=by simp [upper]
lemma atLevel_upper {p:Seam} {F:Level} (hp:p.AtLevel F):
  p.upper.AtLevel F:=
 hp.abs.hull 1
end Seam
end CurveBSD.BSD.P2
section
open Filter
namespace CurveBSD.BSD.P2.Wild
open Filter Topology Real
open scoped Pointwise
variable {F E:Level}
variable {X Y I J:Set F.Time} {x y:F.Time} {r s h k:ℝ}
def wind (r:ℝ):Set F.Time:=
 {x | x.t∈Set.Icc (-r) r∧x.g=1}
lemma mem_wind:x∈wind r ↔ x.t∈Set.Icc (-r) r∧x.g=1 := .rfl
lemma wind_mono (hrs : r ≤ s) : wind r ⊆ (wind s : Set F.Time) :=
 fun _ h => ⟨Set.Icc_subset_Icc (neg_le_neg hrs) hrs h.1,h.2⟩
lemma wind_one (hr:0≤r):(1:F.Time)∈wind r:=⟨⟨neg_nonpos.mpr hr,hr⟩,rfl⟩
lemma wind_image:
  wind r=(fun t => (⟨t,1⟩:F.Time)) '' Set.Icc (-r) r:=by
 ext x
 refine ⟨fun h => ⟨_,h.1,TimeType.ext rfl h.2.symm⟩,?_⟩
 rintro ⟨_,h,rfl⟩
 exact ⟨h,rfl⟩
lemma wind_compact:IsCompact (wind r:Set F.Time):=by
 rw [wind_image]
 exact isCompact_Icc.image (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => (1:F.G)) continuous_id continuous_const)
lemma wind_zero:wind 0=(1:Set F.Time):=by rw [wind_image]; simp; rfl
lemma wind_mul (hx:x∈wind r) (hy:y∈wind s):x*y∈wind (r+s):=
 ⟨⟨by simpa [add_comm] using add_le_add hx.1.1 hy.1.1,add_le_add hx.1.2 hy.1.2⟩,
  by simp [hx.2,hy.2]⟩
lemma wind_comm (hx:x∈wind r) (y:F.Time):x*y=y*x:=
 TimeType.ext (add_comm _ _) (by simp [hx.2])
lemma inv_wind:(wind r:Set F.Time)⁻¹=wind r:=by
 ext
 simp [Set.mem_inv,mem_wind,neg_le,and_comm]
def tube (r:ℝ) (X:Set F.Time):Set F.Time:=wind r*X
lemma tube_zero (X:Set F.Time):tube 0 X=X:=by rw [tube,wind_zero,one_mul]
lemma tube_mono (hrs : r ≤ s) (h : X ⊆ Y) : tube r X ⊆ tube s Y :=
 Set.mul_subset_mul (wind_mono hrs) h
lemma tube_self (hr:0≤r) (X:Set F.Time):X⊆tube r X:=by
 simpa only [tube_zero] using tube_mono hr (Set.Subset.refl X)
lemma tube_compact (h:IsCompact X):IsCompact (tube r X):=
 wind_compact.mul h
lemma tube_tube:tube r (tube s X)⊆tube (r+s) X:=by
 rintro _ ⟨x,hx,_,⟨y,hy,z,hz,rfl⟩,rfl⟩
 exact ⟨x*y,wind_mul hx hy,z,hz,mul_assoc ..⟩
lemma tube_mul (r:ℝ) (X Y:Set F.Time):tube r X*Y=tube r (X*Y):=mul_assoc ..
lemma tube_one (r:ℝ):tube r (1:Set F.Time)=wind r:=mul_one _
lemma wind_nhds (hr:0<r):wind r∈𝓝 (1:F.Time):=by
 change TimeType.t ⁻¹' Set.Icc (-r) r∩TimeType.g ⁻¹' ({1}:Set F.G)∈𝓝 (1:F.Time)
 exact inter_mem (TimeType.continuous_t.continuousAt.preimage_mem_nhds
  (Icc_mem_nhds (neg_lt_zero.mpr hr) hr))
  (TimeType.continuous_g.continuousAt.preimage_mem_nhds
   (isOpen_discrete ({1}:Set F.G) |>.mem_nhds rfl))
lemma tube_interior (hr:0<r) (X:Set F.Time):X⊆interior (tube r X):=by
 refine Set.Subset.trans ?_ ((isOpen_interior.mul_right).subset_interior_iff.mpr
  (Set.mul_subset_mul interior_subset (Set.Subset.refl X)))
 exact fun x hx => ⟨1,mem_interior_iff_mem_nhds.mpr (wind_nhds hr),x,hx,one_mul x⟩
lemma exists_tube (h:IsCompact X) (o:IsOpen Y) (hx:X⊆Y):
  ∃ r>0,tube r X⊆Y:=by
 obtain ⟨u,v,hu,_,h1,hv,hp⟩:=generalized_tube_lemma
  (isCompact_singleton (X:=F.Time) (x:=1)) h (o.preimage continuous_mul) (by
   rintro ⟨x,y⟩ ⟨rfl:x=1,hy⟩
   simpa using hx hy)
 have c:Continuous fun t => (⟨t,1⟩:F.Time):=(TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => (1:F.G)) continuous_id continuous_const)
 obtain ⟨r,hr,hs⟩:=Metric.nhds_basis_closedBall.mem_iff.mp
  ((c.continuousAt (x:=0)).preimage_mem_nhds (hu.mem_nhds (h1 rfl)))
 rw [closedBall_eq_Icc,zero_sub,zero_add, ← Set.image_subset_iff, ← wind_image] at hs
 exact ⟨r,hr,Set.mul_subset_iff.mpr fun x hx y hy =>
  hp (show (x,y)∈_ from ⟨hs hx,hv hy⟩)⟩
lemma eventually_pos : ∀ᶠ r:ℝ in 𝓝[>] 0,0<r:=
 self_mem_nhdsWithin
lemma small:Tendsto (fun r:ℝ => r) (𝓝[>] 0) (𝓝 0):=
 tendsto_id.mono_left nhdsWithin_le_nhds
lemma mul_small {k:ℝ} (hk:0<k):Tendsto (fun r:ℝ => k*r) (𝓝[>] 0) (𝓝[>] 0):=
 tendsto_nhdsWithin_iff.mpr
  ⟨by simpa using small.const_mul k,eventually_pos.mono fun _ hr => mul_pos hk hr⟩
namespace Good
lemma meas (h:Good J):MeasurableSet J:=h.1.measurableSet
lemma finite (h:Good J):gammaTotal F J≠⊤:=(gammaTotal_lt_top F h.1 h.2).ne
lemma inv (h:Good J):Good J⁻¹:=⟨h.1.inv,by simpa using h.2⟩
lemma tube_eventually (h:Good J) : ∀ᶠ d in 𝓝[>] 0,Good (tube d J):=by
 obtain ⟨r,hr,hx⟩:=exists_tube h.1 (isOpen_compl_singleton (x:=1))
  (fun y hy he => h.2 ((show y=1 from he) ▸ hy))
 filter_upwards [small.eventually (ge_mem_nhds hr)] with d hd
 exact ⟨tube_compact h.1,fun h => hx (tube_mono hd .rfl h) rfl⟩
end Good
structure Cap (F:Level) (p:Profile) (h:ℝ):Prop where
 reg:p.Regular F
 bound (x:F.Time):p.down F x≤h
def On (p:Profile) (X:Set F.Time):Prop:=
 ∀ ⦃x⦄,p.down F x≠0 → x∈X
def Floor (p:Profile) (X:Set F.Time) (h:ℝ):Prop:=
 ∀ ⦃x⦄,x∈X → h≤p.down F x
variable {p q:Profile}
lemma Cap.down_nn (hp:Cap F p h) (x:F.Time):0≤p.down F x:=
 hp.reg.nonneg _
lemma Cap.nn (hp:Cap F p h):0≤h:=(hp.down_nn 1).trans (hp.bound _)
lemma Cap.bound' (hp:Cap F p h) (x):p x≤h:=
 (hp.reg.atLevel.down_resTime x).symm.le.trans (hp.bound _)
lemma Cap.smul (hp:Cap F p h) (hr:0≤r):Cap F (r•p) (r*h):=
 ⟨hp.reg.smul hr,fun _ => mul_le_mul_of_nonneg_left (hp.bound _) hr⟩
lemma On.mono (hp:On p X) (h:X⊆Y):On p Y:=fun _ hx => h (hp hx)
lemma On.smul (hp:On p X) (r:ℝ):On (r•p) X:=
 fun _ hx => hp (right_ne_zero_of_mul hx)
lemma Floor.mono (hp:Floor p X h) (hY:Y⊆X) (le:k≤h):
  Floor p Y k:=fun _ hx => le.trans (hp (hY hx))
lemma Floor.smul (hp:Floor p X h) (hr:0≤r):
  Floor (r•p) X (r*h):=fun _ hx => mul_le_mul_of_nonneg_left (hp hx) hr
lemma Floor.thicken (hf:Floor p X h) (hp:p.Regular F)
  (hX:IsCompact X) (lt:k<h):
  ∀ᶠ d in 𝓝[>] 0,Floor p (tube d X) k:=by
 have c:LowerSemicontinuous (p.down F):=hp.lsc.lsc.comp F.continuous_liftTime
 obtain ⟨r,hr,h⟩:=exists_tube hX (c.isOpen_preimage k)
  (fun _ hx => lt.trans_le (hf hx))
 filter_upwards [small.eventually (ge_mem_nhds hr)] with d hd y hy
 exact le_of_lt (h (tube_mono hd .rfl hy))
lemma plateau_cont (hX:IsCompact X) (hr:0<r) (hh:0≤h):
  ∃ p,Cap F p h∧On p (tube r X)∧Floor p X h ∧
   Continuous (p.down F):=by
 obtain ⟨p,hn,hs,hc,ha,hu,hf,hb⟩:=Profile.exists_bump_level F
  (hX.image F.continuous_liftTime)
  ((isOpen_interior (s:=tube r X)).preimage F.continuous_resTime)
  (by rintro _ ⟨x,hx,rfl⟩; simpa using tube_interior hr X hx)
  (fun _ hx _ e => by simpa only [Set.mem_preimage, ← e] using hx)
 refine ⟨h•p,⟨Profile.Regular.smul
  ⟨⟨⟨hn,hc⟩,hs.continuous.lowerSemicontinuous⟩,hs.bv,ha⟩ hh,
  fun _ => mul_le_of_le_one_right hh (hb _)⟩,On.smul ?_ _, ?_, ?_⟩
 · intro x hx
   have:F.resTime (F.liftTime x)∈tube r X:=
    interior_subset (hu (subset_closure hx))
   simpa using this
 · intro x hx
   change h≤h*p _
   rw [hf _ ⟨x,hx,rfl⟩,mul_one]
 · exact continuous_const.mul (hs.continuous.comp F.continuous_liftTime)
lemma plateau (hX:IsCompact X) (hr:0<r) (hh:0≤h):
  ∃ p,Cap F p h∧On p (tube r X)∧Floor p X h:=
 let ⟨p,pc,on',fl,_⟩:=plateau_cont hX hr hh; ⟨p,pc,on',fl⟩
def Into (F:Level) (p q u v:Profile):Prop:=
 ∃ g:Profile,g.Regular F∧g.TestPair p u ∧
  ∀ x y:TimeAxis,0<q x → 0<g (y*x⁻¹) →
   x.R*q x+y.R*g (y*x⁻¹)≤y.R*v y
lemma ratio (x y:TimeAxis) {d c c':ℝ} (hd:x.t-y.t≤d) (hc:0≤c)
  (h:c'≤c):x.R*c'≤y.R*(c*exp d):=by
 calc
  _≤x.R*c:=mul_le_mul_of_nonneg_left h x.R_pos.le
  _=y.R*(c*exp (x.t-y.t)):=by
   rw [exp_sub]
   unfold TimeType.R
   field_simp
  _≤_:=mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hd) hc) y.R_pos.le
variable {u v:Profile} {a b c:ℝ}
variable {d:ℝ}
def puff (g:F.G) (a b h:ℝ):Profile:=
 if lt:a<b then h•(TimeCell.mk F g a b lt).openProfile else 0
open scoped Classical in
lemma puff_down (g:F.G) (lt:a<b) (x:F.Time):
  (puff g a b h).down F x =
   if x.t∈Set.Ioo a b∧x.g=g then h else 0:=by
 have g_eq:F.res (F.liftTime x).g=x.g:=congrArg TimeType.g (F.resTime_liftTime x)
 rw [puff,dite_eq_left lt,Profile.down,Profile.smul_apply,TimeCell.openProfile_apply,
  TimeCell.interior_set]
 simp [Set.indicator,TimeCell.band,g_eq]
lemma puff_cap (g:F.G) (lt:a<b) (hh:0≤h):
  Cap F (puff g a b h) h:=by
 refine ⟨?_,fun x => by rw [puff_down g lt]; split <;> [exact le_rfl; exact hh]⟩
 rw [puff,dite_eq_left lt]
 let c:=TimeCell.mk F g a b lt
 exact Profile.Regular.smul
  ⟨⟨⟨c.openProfile_nonneg,c.compact_openProfile⟩,c.lowerSemicontinuous_openProfile⟩,
   c.bv_openProfile,c.atLevel_openProfile⟩ hh
lemma puff_on (g:F.G) (lt:a<b):On (puff g a b h)
  {x:F.Time | x.t∈Set.Icc a b∧x.g=g}:=by
 intro x hx
 rw [puff_down g lt] at hx
 split at hx
 next h => exact ⟨⟨h.1.1.le,h.1.2.le⟩,h.2⟩
 exact (hx rfl).elim
lemma puff_mu (g:F.G) (lt:a<b):
  (puff g a b h).mu=h*((b-a)/F.degree):=by
 rw [puff,dite_eq_left lt,Profile.mu_smul,TimeCell.mu_openProfile]
 rfl
def pip (F:Level) (d:ℝ):Profile:=puff (1:F.G) 0 d d
def bud (d:ℝ):Set F.Time:={x | x.t∈Set.Icc 0 d∧x.g=1}
lemma bud_compact (hd:0<d):IsCompact (bud d:Set F.Time):=
 (Strip.mk 0 d (1:F.G) hd.le).compact
lemma bud_low (x:F.Time) (hx:x∈bud d):0≤x.t:=hx.1.1
lemma bud_high (x:F.Time) (hx:x∈bud d):x.t≤d:=hx.1.2
lemma bud_wind:bud d⊆(wind d:Set F.Time):=by
 intro x hx
 have lo:=bud_low x hx
 have hi:=bud_high x hx
 exact ⟨⟨by linarith,hi⟩,hx.2⟩
lemma pip_cap (hd:0<d):Cap F (pip F d) d:=puff_cap _ hd hd.le
lemma pip_on (hd:0<d):On (pip F d) (bud d:Set F.Time):=puff_on _ hd
lemma pip_mu (hd:0<d):(pip F d).mu=d*(d/F.degree):=by
 rw [pip,puff_mu _ hd,sub_zero]
lemma pip_pos (hd:0<d):0<(pip F d).mu:=by
 rw [pip_mu hd]
 exact mul_pos hd (div_pos hd (by exact_mod_cast F.degree_pos))
lemma into_of_enlargement
  (hp:Cap F p a) (hq:q.Regular F) (cx:IsCompact X)
  (hx:On p X) (hr : ∀ x∈X,x.t≤r)
  (hu:Cap F u c) (hv:v.Regular F) (cy:IsCompact Y)
  (hy:On u Y) (hs : ∀ y∈Y,s≤y.t)
  (hd:0<d) (floor : ∀ x∈X, ∀ y∈Y, ∀ z,0<q.down F z → ∀ w∈wind d,
   c+(a+q.down F z)*exp (r-s+d)≤v.down F (w*(y*(x⁻¹*z)))):
  Into F p q u v:=by
 obtain ⟨g,hg,on_g,val_g⟩:=plateau (cy.mul cx.inv) hd
  (add_nonneg hu.nn (mul_nonneg hp.nn (exp_pos (r-s+d)).le))
 refine ⟨g,hg.reg,?_,?_⟩
 · intro x y xp yp
   have h1:=hx ((hp.reg.atLevel.down_resTime x).trans_ne xp.ne')
   have h2:=hy ((hu.reg.atLevel.down_resTime y).trans_ne yp.ne')
   refine (add_le_add (ratio x y ((sub_le_sub (hr _ h1) (hs _ h2)).trans
    (le_add_of_nonneg_right hd.le)) hp.nn (hp.bound' x))
    (mul_le_mul_of_nonneg_left (hu.bound' y) y.R_pos.le)).trans ?_
   rw [add_comm, ← mul_add, ← hg.reg.atLevel.down_resTime,map_mul,map_inv]
   exact mul_le_mul_of_nonneg_left
    (val_g (Set.mul_mem_mul h2 (Set.inv_mem_inv.mpr h1))) y.R_pos.le
 · intro z t zp tp
   obtain ⟨w,hw,_,⟨y,hy,e,he,rfl⟩,eq⟩:=on_g
    ((hg.reg.atLevel.down_resTime _).trans_ne tp.ne')
   have h:z.t-t.t≤r-s+d:=by
    have ht:w.t+(y.t+e.t)=t.t + -z.t:=congrArg TimeType.t eq
    have low : -e.t≤r:=hr e⁻¹ he
    linarith [hs y hy,hw.1.1]
   refine (add_le_add (ratio z t h zp.le le_rfl)
    (mul_le_mul_of_nonneg_left (hg.bound' _) t.R_pos.le)).trans ?_
   rw [add_comm, ← mul_add,add_assoc, ← add_mul, ← hv.atLevel.down_resTime,
    ← hq.atLevel.down_resTime]
   have f:=floor e⁻¹ he y hy (F.resTime z) (by rwa [hq.atLevel.down_resTime]) w hw
   dsimp only at eq
   rw [inv_inv, ← mul_assoc y, ← mul_assoc,eq, ← map_mul,inv_mul_cancel_right] at f
   exact mul_le_mul_of_nonneg_left f t.R_pos.le
structure Thin (p:Profile) (x:F.Time) (d:ℝ):Prop where
 cap:Cap F p d
 region:On p (tube d {x})
lemma pip_thin (hd:0<d):Thin (pip F d) (1:F.Time) d:=by
 constructor
 · exact pip_cap hd
 · rw [show ({1}:Set F.Time)=1 from rfl,tube_one]
   exact (pip_on hd).mono bud_wind
lemma tube_mem_nhds (hd:0<d) (x:F.Time):tube d {x}∈𝓝 x:=
 mem_interior_iff_mem_nhds.mp (tube_interior hd _ (Set.mem_singleton x))
lemma tube_le_nhds {U:Set F.Time} (h:U∈𝓝 x):
  ∀ᶠ d in 𝓝[>] 0,tube d {x}⊆U:=by
 obtain ⟨r,hr,hs⟩:=exists_tube isCompact_singleton isOpen_interior
  (Set.singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr h))
 filter_upwards [small.eventually (ge_mem_nhds hr)] with d hd
 exact ((tube_mono hd .rfl).trans hs).trans interior_subset
lemma tube_of_inv_mul (h:x⁻¹*y∈wind d):y∈tube d {x}:=
 ⟨_,h,x,rfl,(wind_comm h x).trans (mul_inv_cancel_left ..)⟩
lemma inv_mul_of_tube (h:y∈tube d {x}):x⁻¹*y∈wind d:=by
 obtain ⟨z,hz,_,rfl':_=x,rfl⟩:=h
 dsimp only
 rwa [rfl',wind_comm hz,inv_mul_cancel_left]
lemma wind_inv (h:x∈wind d):x⁻¹∈wind d:=
 Set.mem_inv.mp (by rwa [inv_wind])
lemma tube_swap (h:y∈tube d {x}):x∈tube d {y}:=by
 apply tube_of_inv_mul
 simpa using wind_inv (inv_mul_of_tube h)
lemma tube_iff_mem (x y:F.Time) (d:ℝ):
  y∈tube d {x} ↔ |y.t-x.t| ≤ d∧y.g=x.g:=by
 rw [show y∈tube d {x} ↔ x⁻¹*y∈wind d from ⟨inv_mul_of_tube,tube_of_inv_mul⟩]
 simp [mem_wind,abs_le,sub_eq_neg_add,eq_comm,inv_mul_eq_one]
lemma pip_le (h:F≤E) (hd:0<d):
  pip E d≤pip F d:=by
 rw [((pip_cap hd).reg.atLevel.le_iff_down ((pip_cap hd).reg.atLevel.mono h))]
 intro x
 rw [← (pip_cap hd).reg.atLevel.down_restrTime h,pip,puff_down _ hd,pip,puff_down _ hd]
 split
 next hx =>
  rw [ite_eq_left ⟨hx.1,by simp [hx.2]⟩]
 · split
   · exact hd.le
   · exact le_rfl
def Over (v:Profile) (H:F.Time → ℝ):Prop:=
 ∃ δ>0, ∀ x,0<H x → ∀ w∈wind δ,δ+(δ+H x)*exp δ≤v.down F (w*x)
variable {H H':F.Time → ℝ}
lemma Over.mono (h:Over v H) (he:H'≤H):Over v H':=by
 obtain ⟨δ,pos,g⟩:=h
 refine ⟨δ,pos,fun x hx w hw => le_trans ?_ (g x (hx.trans_le (he x)) w hw)⟩
 gcongr
 exact he x
lemma Over.le (h:Over v H) (hv:v.Regular F):H≤v.down F:=by
 obtain ⟨δ,pos,g⟩:=h
 intro x
 rcases le_or_gt (H x) 0 with hx|hx
 · exact hx.trans (hv.nonneg _)
 specialize g x hx 1 (wind_one pos.le)
 rw [one_mul] at g
 rw [← add_zero (H x),add_comm, ← mul_one (H x)]
 refine le_trans ?_ g
 gcongr
 · exact le_add_of_nonneg_left pos.le
 · exact one_le_exp pos.le
lemma Over.into
  (ov:Over v H) (hv:v.Regular F)
  (hp:Cap F p a) (hq:q.Regular F) (cx:IsCompact X)
  (hx:On p X) (hr : ∀ x∈X,x.t≤r)
  (fee : ∀ x∈X, ∀ z,0<q.down F z → (a+q.down F z)*exp r≤H (x⁻¹*z)):
  ∀ᶠ d in 𝓝[>] 0,Into F p q (pip F d) v:=by
 obtain ⟨δ,hδ,h⟩:=ov
 filter_upwards [eventually_pos,small.eventually (ge_mem_nhds (half_pos hδ))] with d hd hd'
 have le:d≤δ:=hd'.trans (half_le_self hδ.le)
 apply into_of_enlargement hp hq cx hx hr (pip_cap hd) hv (bud_compact hd)
  (pip_on hd) bud_low hd
 intro x hx y hy z hz w hw
 rw [sub_zero,exp_add, ← mul_assoc, ← mul_assoc w]
 have fee:=fee x hx z hz
 have hp:=(mul_pos (add_pos_of_nonneg_of_pos hp.nn hz) (exp_pos r)).trans_le fee
 refine le_trans ?_ (h _ hp _ (wind_mono (by linarith) (wind_mul hw (bud_wind hy))))
 exact add_le_add le (mul_le_mul (fee.trans (le_add_of_nonneg_left hδ.le))
  (exp_le_exp.mpr le) (exp_pos _).le (add_nonneg hδ.le hp.le))
def view (q:Profile) (x y:F.Time):=q.down F (x*y)*x.R
@[simp] lemma view_one (q:Profile):view q (1:F.Time)=q.down F:=by
 ext; simp [view]
lemma Over.thin
  (ov:Over v (view q x)) (hv:v.Regular F) (hq:q.Regular F):
  ∀ᶠ d in 𝓝[>] 0, ∀ p,Thin p x d → ∀ᶠ e in 𝓝[>] 0,Into F p q (pip F e) v:=by
 obtain ⟨δ,hδ,h⟩:=ov
 filter_upwards [eventually_pos,small.eventually (ge_mem_nhds (div_pos hδ
  (by norm_num:(0:ℝ)<3))),((small.mul_const x.R).eventually
   (ge_mem_nhds (by simpa using hδ)))] with d hd le size p th
 filter_upwards [eventually_pos,small.eventually (ge_mem_nhds hd)] with e he ed
 refine into_of_enlargement th.cap hq (tube_compact isCompact_singleton) th.region
  (r:=x.t+d) (fun j hj => ?_) (pip_cap he) hv (bud_compact he) (pip_on he) bud_low hd ?_
 · linarith [(abs_le.mp ((tube_iff_mem _ _ _).mp hj).1).2]
 intro j hj y hy z hz w hw
 have mem:=wind_mul (wind_mul hw (bud_wind hy)) (inv_mul_of_tube (tube_swap hj))
 have pay:=h (x⁻¹*z) (by simpa [view] using mul_pos hz x.R_pos)
  _ (wind_mono (by linarith) mem)
 simp only [view,mul_assoc,mul_inv_cancel_left] at pay
 rw [sub_zero,add_assoc,exp_add, ← mul_assoc]
 refine le_trans ?_ pay
 gcongr
 · linarith
 · exact add_nonneg hδ.le (mul_nonneg hz.le x.R_pos.le)
 · rw [add_mul]
   exact add_le_add size le_rfl
 · linarith
lemma from_floor
  (hp:Cap F p a) (hq:q.Regular F) (cx:IsCompact X)
  (hx:On p X) (hr : ∀ x∈X,r≤x.t)
  (hJ:Good J) (fl:Floor q (X*J) b)
  (hk:k<(b-a)*exp r):
  ∀ᶠ d in 𝓝[>] 0, ∀ v:Profile,Cap F v k → On v (tube d J) →
   ∀ᶠ e in 𝓝[>] 0,Into F (pip F e) v p q:=by
 have h:a+k*exp (-r)<b:=by
  rwa [add_comm, ← lt_sub_iff_add_lt,exp_neg, ← div_eq_mul_inv,
   div_lt_iff₀ (exp_pos _)]
 obtain ⟨m,hm,lt⟩:=exists_between h
 have tend:Tendsto (fun d => a+(d+k)*exp (d-r+d)) (𝓝[>] 0) (𝓝 (a+k*exp (-r))):=by
  simpa using ((small.add_const k).mul ((small.sub_const r).add small).rexp).const_add a
 filter_upwards [eventually_pos,(mul_small (by norm_num:(0:ℝ)<3)).eventually
  (fl.thicken hq (cx.mul hJ.1) lt)] with d hd fl v hv onv
 filter_upwards [eventually_pos,small.eventually (ge_mem_nhds hd),
  tend.eventually (ge_mem_nhds hm)] with e he ed cost
 refine into_of_enlargement (pip_cap he) hv.reg (bud_compact he) (pip_on he) bud_high
  hp hq cx hx hr he ?_
 intro y hy x hx z hz w hw
 refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
  (add_le_add le_rfl (hv.bound z)) (exp_pos _).le)) (cost.trans (fl ?_))
 obtain ⟨t,ht,j,hj,rfl⟩:=onv hz.ne'
 refine ⟨w*(y⁻¹*t),wind_mono (by linarith) (wind_mul hw
  (wind_mul (wind_inv (bud_wind hy)) ht)),x*j,Set.mul_mem_mul hx hj, ?_⟩
 dsimp only
 rw [mul_assoc, ← mul_assoc _ x j,wind_comm (wind_mul (wind_inv (bud_wind hy)) ht) x,
  mul_assoc,mul_assoc]
end CurveBSD.BSD.P2.Wild
end
section
open Filter
namespace CurveBSD.BSD.P2
namespace Wild
open MeasureTheory Filter Topology Set Real Function
open scoped Pointwise
variable {F E:Level} {J K:Set F.Time}
structure Test (F:Level) where
 p:Profile
 reg:p.Regular F
 cont:Continuous (p.down F)
 quiet:p.down F =ᶠ[𝓝 1] 0
lemma Test.ext {F:Level} {a₁ a₂:Test F}
  (h1:a₁.p=a₂.p):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Test.mk.injEq]
 exact h1
namespace Test
variable (t u:Test F)
def f:F.Time → ℝ:=t.p.down F
lemma nonneg:0≤t.f:=fun _ => t.reg.nonneg _
lemma good:Good (tsupport t.f):=
 ⟨t.reg.compact.hasCompactSupport_down F,notMem_tsupport_iff_eventuallyEq.mpr t.quiet⟩
instance:Zero (Test F):=⟨⟨0,.zero,continuous_const,.rfl⟩⟩
instance:Add (Test F) where
 add t u:=⟨t.p+u.p,t.reg.add u.reg,t.cont.add u.cont,
  (t.quiet.and u.quiet).mono fun _ ⟨h,k⟩ => (congrArg₂ (·+·) h k).trans (add_zero _)⟩
instance:Min (Test F) where
 min t u:=⟨t.p⊓u.p,t.reg.inf u.reg,t.cont.inf u.cont,
  (t.quiet.and u.quiet).mono fun _ ⟨h,k⟩ => (congrArg₂ min h k).trans (min_self _)⟩
def scale (a:ℝ) (h:0≤a):Test F:=
 ⟨a•t.p,t.reg.smul h,continuous_const.mul t.cont,
  t.quiet.mono fun _ hx => (congrArg (a * ·) hx).trans (mul_zero _)⟩
@[simp] lemma zero_p:(0:Test F).p=0:=rfl
@[simp] lemma add_p:(t+u).p=t.p+u.p:=rfl
@[simp] lemma inf_p:(t⊓u).p=t.p⊓u.p:=rfl
@[simp] lemma scale_p (a h):(t.scale a h).p=a•t.p:=rfl
@[simp] lemma zero_f:(0:Test F).f=0:=rfl
@[simp] lemma add_f:(t+u).f=t.f+u.f:=rfl
@[simp] lemma inf_f:(t⊓u).f=t.f⊓u.f:=rfl
@[simp] lemma scale_f (a h):(t.scale a h).f=a•t.f:=rfl
def raise (t:Test F) (le:F≤E):Test E:=
 ⟨t.p,t.reg.mono le,
  (t.cont.comp (Level.continuous_restrTime le)).congr (t.reg.atLevel.down_restrTime le),
  ((Level.continuous_restrTime le).continuousAt.eventually
   (show ∀ᶠ x in 𝓝 (Level.restrTime le 1),t.p.down F x=0 by rw [map_one]; exact t.quiet)).mono
   fun x hx => (t.reg.atLevel.down_restrTime le x).symm.trans hx⟩
lemma raise_f (le:F≤E) (x):(t.raise le).f x=t.f (Level.restrTime le x):=
 (t.reg.atLevel.down_restrTime le x).symm
end Test
variable {H:F.Time → ℝ}
structure High (H:F.Time → ℝ):Prop where
 nonneg:0≤H
 meas:Measurable H
 good:Good (tsupport H)
 bound : ∃ b, ∀ x,H x≤b
 usc : ∀ᵐ x ∂(gammaTotal F),UpperSemicontinuousAt H x
lemma Test.high (t:Test F):High t.f:=by
 refine ⟨t.nonneg,t.cont.measurable,t.good,?_,
  .of_forall t.cont.upperSemicontinuous⟩
 obtain ⟨b,h⟩:=t.p.bounded
 exact ⟨b,fun _ => (le_abs_self _).trans (h _)⟩
lemma Good.tsupp (h:Good J) (he:support H⊆J):Good (tsupport H):=by
 have sub:tsupport H⊆J:=closure_minimal he h.1.isClosed
 exact h.mono (h.1.of_isClosed_subset (isClosed_tsupport _) sub) sub
lemma Good.high (h:Good J) {b:ℝ} (hb:0≤b):High (J.indicator fun _ => b):=
 ⟨indicator_nonneg (fun _ _ => hb),
  measurable_const.indicator h.meas,
  h.tsupp (support_indicator_subset ..),⟨b,fun x => by
   by_cases m:x∈J <;> simp [m,hb]⟩,
  .of_forall (h.1.isClosed.upperSemicontinuous_indicator hb)⟩
lemma Good.integrable (h:Good J) (me:Measurable H) (su:support H⊆J)
  (bdd : ∃ b, ∀ x, |H x| ≤ b):
  Integrable H (gammaTotal F):=by
 obtain ⟨b,bdd⟩:=bdd
 have i:Integrable (J.indicator fun _ => b) (gammaTotal F):=
  (integrable_indicator_iff h.meas).mpr (integrableOn_const h.finite)
 refine i.mono' me.aestronglyMeasurable (.of_forall fun x => ?_)
 by_cases m:x∈J
 · simpa [m] using bdd x
 · simp [m,show H x=0 from not_not.mp fun h => m (su h)]
lemma High.integrable (h:High H):Integrable H (gammaTotal F):=
 h.good.integrable h.meas subset_closure <|
  h.bound.imp fun _ b x => (abs_of_nonneg (h.nonneg x)).le.trans (b x)
def High.cls (h:High H):F.Time →₁[gammaTotal F] ℝ:=h.integrable.toL1 H
def Test.cls (t:Test F):=t.high.cls
namespace High
private def price (d h:ℝ):=d+(d+h)*exp d
private lemma price_mono (d:ℝ):Monotone (price d):=by
 intro x y le
 unfold price
 gcongr
private lemma thicken (h:High H) {d:ℝ} (hd:0<d)
  (big:Good (tube (3*d) (tsupport H))):
  ∃ t:Test F,Over t.p H∧On t.p (tube (3*d) (tsupport H)) ∧
   ∀ x b,(∀ z∈tube (4*d) {x},H z≤b) → t.f x≤price d b:=by
 have nn {x:F.Time} {b} (hb : ∀ z∈tube (4*d) {x},H z≤b):0≤price d b:=by
  have:0≤b:=(h.nonneg x).trans (hb x (tube_self (by positivity) _ rfl))
  unfold price
  positivity
 let P (s:Set F.Time) := ∃ p:Profile,p.Regular F∧Continuous (p.down F) ∧
   On p (tube (3*d) (tsupport H)) ∧
   (∀ x b,(∀ z∈tube (4*d) {x},H z≤b) → p.down F x≤price d b) ∧
   ∀ x∈s, ∀ w∈wind d,price d (H x)≤p.down F (w*x)
 suffices make:P (tsupport H) by
  obtain ⟨p,r,c,s,u,l⟩:=make
  exact ⟨⟨p,r,c,notMem_tsupport_iff_eventuallyEq.mp (big.tsupp s).2⟩,
   ⟨d,hd,fun x a => l x (subset_closure a.ne')⟩,s,u⟩
 apply h.good.1.induction_on (p:=P)
 · exact ⟨0,.zero,continuous_const,fun _ ne => (ne rfl).elim,
    fun _ _ => nn,fun _ he => he.elim⟩
 · rintro _ _ sub ⟨p,pr,pc,ps,pu,pl⟩
   exact ⟨p,pr,pc,ps,pu,fun x hx => pl x (sub hx)⟩
 · rintro _ _ ⟨p,pr,pc,ps,pu,pl⟩ ⟨q,qr,qc,qs,qu,ql⟩
   refine ⟨p⊔q,pr.sup qr,pc.sup qc,?_,
    fun x b hb => max_le (pu x b hb) (qu x b hb), ?_⟩
   · intro x hx
     rw [Profile.down_sup] at hx
     rcases max_choice (p.down F x) (q.down F x) with e | e
     · exact ps (e.symm.trans_ne hx)
     · exact qs (e.symm.trans_ne hx)
   · rintro x (hx|hx) w hw
     · exact (pl x hx w hw).trans (le_max_left ..)
     · exact (ql x hx w hw).trans (le_max_right ..)
 intro x hx
 let s:=tube d {x}
 refine ⟨s,mem_nhdsWithin_of_mem_nhds (tube_mem_nhds hd x), ?_⟩
 let b:=sSup (H '' s)
 have bd:BddAbove (H '' s):=by
  obtain ⟨c,g⟩:=h.bound
  exact ⟨c,by rintro _ ⟨z,_,rfl⟩; exact g z⟩
 have upper z (hz:z∈s):H z≤b:=le_csSup bd (mem_image_of_mem H hz)
 have xs:x∈s:=tube_self hd.le _ rfl
 have bn:0≤b:=(h.nonneg x).trans (upper _ xs)
 obtain ⟨p,g,onp,fl,c⟩:=plateau_cont
  (show IsCompact (tube d s) from tube_compact (tube_compact isCompact_singleton)) hd
  (show 0≤price d b by unfold price; positivity)
 have on':On p (tube (3*d) {x}):=
  onp.mono (tube_tube.trans (tube_tube.trans (tube_mono (by linarith) .rfl)))
 refine ⟨p,g.reg,c,on'.mono (tube_mono le_rfl (singleton_subset_iff.mpr hx)),
  ?_,fun z hz w hw => (price_mono d (upper z hz)).trans (fl ⟨w,hw,z,hz,rfl⟩)⟩
 intro y a ha
 by_cases ne:p.down F y=0
 · exact ne.le.trans (nn ha)
 refine (g.bound y).trans (price_mono d (csSup_le ⟨_,mem_image_of_mem H xs⟩ ?_))
 rintro _ ⟨z,hz,rfl⟩
 have hor:=tube_mono (le_refl d) (singleton_subset_iff.mpr (tube_swap (on' ne))) hz
 exact ha z (tube_mono (by linarith) .rfl (tube_tube hor))
private lemma sequence (h:High H):
  ∃ (t:ℕ → Test F) (J:Set F.Time) (b:ℝ),Good J ∧
   (∀ n,Over (t n).p H) ∧
   (∀ n x,(t n).f x≤J.indicator (fun _ => b) x) ∧
   ∀ x,UpperSemicontinuousAt H x → Tendsto (fun n => (t n).f x) atTop (𝓝 (H x)):=by
 obtain ⟨r,hr,g⟩:=(eventually_pos.and
  ((mul_small (by norm_num:(0:ℝ)<3)).eventually h.good.tube_eventually)).exists
 obtain ⟨d,lim,spec⟩:=exists_seq_forall_of_frequently
  (eventually_pos.and (small.eventually (ge_mem_nhds hr))).frequently
 have sub n:tube (3*d n) (tsupport H)⊆tube (3*r) (tsupport H):=
  tube_mono (mul_le_mul_of_nonneg_left (spec n).2 (by norm_num)) .rfl
 choose t ov su bd using fun n => h.thicken (spec n).1
  (g.mono (tube_compact h.good.1) (sub n))
 obtain ⟨b,upper⟩:=h.bound
 refine ⟨t,_,price r b,g,ov,?_,?_⟩
 · intro n x
   by_cases hx:x∈tube (3*r) (tsupport H)
   · rw [indicator_of_mem hx]
     refine (bd n x b (fun _ _ => upper _)).trans ?_
     have le:=(spec n).2
     have bn:0≤b:=(h.nonneg x).trans (upper _)
     unfold price
     gcongr
   · rw [indicator_of_notMem hx]
     exact le_of_eq (not_not.mp fun ne => hx (sub n (su n ne)))
 · intro x c
   refine tendsto_order.mpr ⟨fun _ lt => .of_forall fun n =>
    lt.trans_le ((ov n).le (t n).reg x), ?_⟩
   intro a lt
   obtain ⟨k,hk,lt⟩:=exists_between lt
   have nh:{y | H y<k}∈𝓝 x:=c _ hk
   have tend:Tendsto (fun d => price d k) (𝓝[>] 0) (𝓝 k):=by
    simpa [price] using small.add ((small.add_const k).mul small.rexp)
   filter_upwards [((mul_small (by norm_num:(0:ℝ)<4)).comp lim).eventually
    (tube_le_nhds nh),(tend.comp lim).eventually (gt_mem_nhds lt)] with n close low
   exact (bd n x k (fun _ hz => le_of_lt (close hz))).trans_lt low
end High
lemma distL {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α → ℝ}
  (hf:Integrable f μ) (hg:Integrable g μ):
  dist (hf.toL1 f) (hg.toL1 g) = ∫ x, |f x-g x| ∂μ:=by
 rw [dist_eq_norm, ← Integrable.toL1_sub,Integrable.norm_toL1_eq_lintegral_enorm,
  ← integral_norm_eq_lintegral_enorm (hf.sub hg).aestronglyMeasurable]
 simp
lemma High.approx (h:High H):
  ∃ t:ℕ → Test F,(∀ n,Over (t n).p H)∧Tendsto (fun n => (t n).cls) atTop (𝓝 h.cls):=by
 obtain ⟨t,J,b,g,ov,bd,lim⟩:=h.sequence
 refine ⟨t,ov,?_⟩
 rw [tendsto_iff_dist_tendsto_zero]
 simp_rw [Test.cls,cls,distL]
 rw [show (0:ℝ) = ∫ _:F.Time,(0:ℝ) ∂(gammaTotal F) by simp]
 apply tendsto_integral_of_dominated_convergence (J.indicator fun _ => b)
 · intro n
   exact (continuous_abs.measurable.comp ((t n).high.meas.sub h.meas)).aestronglyMeasurable
 · exact (integrable_indicator_iff g.meas).mpr (integrableOn_const g.finite)
 · intro n
   refine .of_forall fun x => ?_
   rw [Real.norm_eq_abs,abs_abs]
   have le:H x≤(t n).f x:=(ov n).le (t n).reg x
   rw [abs_of_nonneg (sub_nonneg.mpr le)]
   exact (sub_le_self _ (h.nonneg x)).trans (bd n x)
 · filter_upwards [h.usc] with x hx
   simpa using ((lim x hx).sub_const (H x)).abs
lemma Test.ae (t:Test F):t.cls =ᵐ[gammaTotal F] t.f:=
 t.high.integrable.coeFn_toL1
namespace Test
@[simp] lemma cls_zero:(0:Test F).cls=0:=Integrable.toL1_zero (by simp)
@[simp] lemma cls_add (t u:Test F):(t+u).cls=t.cls+u.cls:=
 Integrable.toL1_add _ _ t.high.integrable u.high.integrable
def pair (p:Test F×Test F):=p.1.cls-p.2.cls
@[simp] lemma pair_add (p q:Test F×Test F):pair (p+q)=pair p+pair q:=by
 simp [pair]; abel
private lemma ind_approx (g:Good J) (b:ℝ):
  indicatorConstLp 1 g.meas g.finite b∈closure (range pair):=by
 rw [← posPart_sub_negPart b, ← indicatorConstLp_sub]
 obtain ⟨u,_,hu⟩:=(g.high (posPart_nonneg b)).approx
 obtain ⟨v,_,hv⟩:=(g.high (negPart_nonneg b)).approx
 exact isClosed_closure.mem_of_tendsto (hu.sub hv)
  (.of_forall fun n => subset_closure ⟨(u n,v n),rfl⟩)
lemma dense:DenseRange (pair (F:=F)):=by
 refine Lp.induction ENNReal.one_ne_top (fun f => f∈closure (range (pair (F:=F))))
  ?_ ?_ isClosed_closure
 · intro b s hs hfin
   rw [Lp.simpleFunc.coe_indicatorConst]
   obtain ⟨r,_,rg,rl⟩:=exists_seq_strictAnti_tendsto' (show (0:ENNReal)<1 from zero_lt_one)
   choose K sub cp low using fun n => (hs.diff (measurableSet_singleton 1)).exists_isCompact_sdiff_lt
    ((measure_mono sdiff_subset).trans_lt hfin).ne (rg n).1.ne'
   have good n:Good (K n):=⟨cp n,fun h => (sub n h).2 rfl⟩
   have err:Tendsto (fun n => gammaTotal F (symmDiff (K n) s)) atTop (𝓝 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds rl
     (fun _ => bot_le) (fun n => ?_)
    rw [symmDiff_of_le ((sub n).trans sdiff_subset),
     ← measure_sdiff_null (gammaTotal_one F),Set.sdiff_sdiff_comm]
    exact (low n).le
   exact isClosed_closure.mem_of_tendsto (tendsto_indicatorConstLp_set
    (ht:=fun n => (good n).meas) (hμt:=fun n => (good n).finite)
    ENNReal.one_ne_top err) (.of_forall fun n => ind_approx (good n) b)
 · intro _ _ _ _ _ hx hy
   refine map_mem_closure₂ continuous_add hx hy ?_
   rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
   exact ⟨_,pair_add p q⟩
private lemma extend_additive
  {X Y Z:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [Add X]
  {i:X → Y} (dr:DenseRange i) (ia : ∀ x y,i (x+y)=i x+i y)
  {f:X → Z} (fa : ∀ x y,f (x+y)=f x+f y)
  (fd : ∀ x y,dist (f x) (f y)≤dist (i x) (i y)):
  ∃ T:Y →L[ℝ] Z, ∀ x,T (i x)=f x:=by
 let:PseudoMetricSpace X := .induced i inferInstance
 have ui:=(show Isometry i from fun _ _ => rfl).isUniformInducing
 have uf:UniformContinuous f:=LipschitzWith.uniformContinuous (K:=1)
  (.of_dist_le_mul (fun x y => by rw [NNReal.coe_one,one_mul]; exact fd x y))
 let e:=(ui.isDenseInducing dr).extend f
 have ec:Continuous e:=(uniformContinuous_uniformly_extend ui dr uf).continuous
 have ei x:e (i x)=f x:=uniformly_extend_of_ind ui dr uf x
 have ea : ∀ x y,e (x+y)=e x+e y:=
  dr.induction_on₂ (isClosed_eq (ec.comp continuous_add)
   ((ec.comp continuous_fst).add (ec.comp continuous_snd)))
   (fun x y => by rw [← ia,ei,ei,ei,fa])
 have ez:e 0=0:=by simpa using (ea 0 0).symm
 exact ⟨(⟨⟨e,ez⟩,ea⟩:Y →+ Z).toRealLinearMap ec,ei⟩
lemma integral_cls (t:Test F):L1.integralCLM t.cls = ∫ x,t.f x ∂(gammaTotal F):=
 by rw [← L1.integral_eq,L1.integral_eq_integral]; exact integral_congr_ae t.ae
lemma extension {Y:Type*} [CostSpace Y]
  (d:Test F → Y) (mono : ∀ t u,t.f≤u.f → d t≤d u)
  (charge : ∀ t,cost (d t) = ∫ x,t.f x ∂(gammaTotal F))
  (plus : ∀ t u,d (t+u)=d t+d u):
  ∃ D:(F.Time →₁[gammaTotal F] ℝ) →L[ℝ] Y,
   (∀ t:Test F,D t.cls=d t) ∧
   (∀ x,cost (D x)=L1.integralCLM x) ∧
   (∀ x, ‖D x‖ ≤ ‖x‖)∧(∀ x,0≤x → 0≤D x):=by
 have lip (t u:Test F) : ‖d t-d u‖ ≤ ‖t.cls-u.cls‖ := by
  let m:=t⊓u
  rw [← dist_eq_norm, ← dist_eq_norm,cls,cls,High.cls,High.cls,distL]
  refine (dist_triangle _ (d m) _).trans ?_
  rw [dist_comm (d t),
   dist_eq_cost_sub (mono m t inf_le_left),
   dist_eq_cost_sub (mono m u inf_le_right),charge,charge,charge,
   ← integral_sub' t.high.integrable m.high.integrable,
   ← integral_sub' u.high.integrable m.high.integrable,
   ← integral_add (t.high.integrable.sub m.high.integrable)
    (u.high.integrable.sub m.high.integrable)]
  refine le_of_eq (integral_congr_ae (.of_forall fun x => ?_))
  change t.f x-min (t.f x) (u.f x)+(u.f x-min (t.f x) (u.f x)) = |t.f x-u.f x|
  rcases le_total (t.f x) (u.f x) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
 let e (p:Test F×Test F):=d p.1-d p.2
 have add p q:e (p+q)=e p+e q:=by simp [e,plus]; abel
 have ed p q:dist (e p) (e q)≤dist (pair p) (pair q):=by
  have l:=lip (p.1+q.2) (q.1+p.2)
  rw [plus,plus,cls_add,cls_add] at l
  rw [dist_eq_norm,dist_eq_norm,pair,pair]
  dsimp only [e]
  convert! l using 2 <;> abel
 obtain ⟨D,h⟩:=extend_additive dense pair_add add ed
 have c : ∀ x,cost (D x)=L1.integralCLM x:=by
  intro x
  refine dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (fun p => ?_)
  rw [h]
  dsimp only [e]
  rw [map_sub,pair,map_sub,charge,charge,integral_cls,integral_cls]
 have n : ∀ x, ‖D x‖ ≤ ‖x‖ := by
  intro x
  refine dense.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) (fun p => ?_)
  rw [h]
  exact lip _ _
 refine ⟨D,?_,c,n,?_⟩
 · have z:d 0=0:=by
    have zz:(0:Test F)+0=0:=Test.ext (add_zero _)
    simpa [zz] using (plus 0 0).symm
   intro t
   simpa [pair,e,z] using h (t,0)
 · intro x hx
   suffices D x = |D x| from this.symm ▸ abs_nonneg (D x)
   apply eq_of_cost (le_abs_self _)
   refine le_antisymm (cost_mono (le_abs_self _)) ?_
   rw [← norm_eq_cost (abs_nonneg _),norm_abs_eq_norm,c]
   refine (n x).trans ?_
   rw [L1.norm_eq_integral_norm, ← L1.integral_eq,L1.integral_eq_integral]
   exact le_of_eq (integral_congr_ae (((Lp.coeFn_nonneg x).mpr hx).mono
    fun _ h => Real.norm_of_nonneg h))
end Test
end Wild
end CurveBSD.BSD.P2
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter Topology
namespace BSD.Common
namespace Sch
variable {K:Type} [Field K] {X:Sch K}
lemma map_rational_support {F:Type} [Field F] {i:K →+* F}
  {x:X.pts K} {y:X.pt i} (h:X.support y=X.support x):
  X.map i rfl x=y:=by
 obtain ⟨s,e,a,b⟩:=exists_map_localPt_of_eq (x:=x) rfl
 obtain ⟨t,g,u,v⟩:=exists_map_localPt_of_eq h
 have k:i.comp s=t:=by
  ext z
  have hz:s (algebraMap K _ (s z)-z)=0:=
   (map_sub ..).trans (sub_eq_zero.mpr (DFunLike.congr_fun e _))
  rw [← not_ne_iff, ← isUnit_iff_ne_zero,isUnit_map_iff, ← isUnit_map_iff t,
   isUnit_iff_ne_zero,not_ne_iff,map_sub,sub_eq_zero] at hz
  exact (DFunLike.congr_fun g (s z)).symm.trans hz
 conv_lhs => arg 4; rw [← a]
 rw [map_map]
 exact (X.map_congr k _).trans u
lemma support_inj_rational:
  Function.Injective (X.support (f:=algebraMap K K)):=by
 intro x y h
 exact (X.map_id x).symm.trans (map_rational_support h.symm)
namespace Cartier
variable [AlgebraicGeometry.IsIntegral X.scheme.left]
lemma generic_zero (D:X.Cartier):D (genericPoint _)=0:=by
 obtain ⟨f,h⟩:=eqn_surjective _ (D (genericPoint _))
 rw [← h,eqn_zero_iff_regular]
 exact ⟨X.stalkFF_generic.2 _,X.stalkFF_generic.2 _⟩
variable [SmoothOfRelativeDimension 1 X.scheme.hom] [QuasiCompact X.scheme.hom]
lemma support_finite (D:X.Cartier):{p | D p≠0}.Finite:=
 finite_of_closed (D.isOpen_eq 0).isClosed_compl
  (fun e => (e.ge (Set.mem_univ _)) D.generic_zero)
lemma exists_of_finite (d : ∀ p:X.scheme.left,Equation p)
  (h:{p | d p≠0}.Finite) : ∃ D:X.Cartier, ∀ p,D p=d p:=by
 refine ⟨.mk d ?_,fun _ => rfl⟩
 intro p
 obtain ⟨f,e⟩:=eqn_surjective _ (d p)
 let S:={q | eqn q f≠d q}
 have hS:S.Finite:=(h.union (principal f).support_finite).subset (by
  intro q hq
  by_cases a:d q=0
  · exact .inr (fun b => hq (b.trans a.symm))
  · exact .inl a)
 have c:IsClosed S:=by
  rw [← Set.biUnion_of_singleton S]
  refine hS.isClosed_biUnion fun q hq => closed_of_ne_generic ?_
  rintro rfl
  obtain ⟨g,a⟩:=eqn_surjective _ (d (genericPoint _))
  exact hq ((principal f).generic_zero.trans ((principal g).generic_zero.symm.trans a))
 refine ⟨f, ?_⟩
 filter_upwards [c.isOpen_compl.mem_nhds (show p∈Sᶜ from fun l => l e)] with q hq
 exact of_not_not hq
lemma exists_point (x:X.pts K):
  ∃ D:X.Cartier,D.coeff x=1 ∧ ∀ p,p≠X.support x → D p=0:=by
 classical
 obtain ⟨a,ha⟩:=(Equation.ord (X.support x)).surjective 1
 obtain ⟨D,h⟩:=exists_of_finite (Pi.single (X.support x) a)
  ((Set.finite_singleton (X.support x)).subset (fun p hp => of_not_not (fun l =>
   hp (Pi.single_eq_of_ne (show p≠X.support x from l) _))))
 exact ⟨D,by rw [coeff,h,Pi.single_eq_same];exact ha,fun p l => by rw [h,Pi.single_eq_of_ne l]⟩
def point (x:X.pts K):X.Cartier:=(exists_point x).choose
@[simp] theorem coeff_point_same (x:X.pts K):(point x).coeff x=1:=
 (exists_point x).choose_spec.1
lemma point_apply_zero {x:X.pts K} {p} (h:p≠X.support x):
  point x p=0:=
 (exists_point x).choose_spec.2 _ h
lemma coeff_point_of_ne {x y:X.pts K} (h:y≠x):
  (point x).coeff y=0:=
 coeff_eq_zero.mpr (point_apply_zero (fun e => h (support_inj_rational e)))
lemma point_nonneg (x:X.pts K):0≤point x:=by
 intro p
 by_cases h:p=X.support x
 · subst p
   apply (OrderIsoClass.map_le_map_iff (Equation.ord _)).mp
   change (0:X.Cartier).coeff x≤(point x).coeff x
   simp
 · rw [point_apply_zero h];exact le_rfl
def toWeil:X.Cartier →+ (X.pts K →₀ ℤ) where
 toFun D := .ofSupportFinite D.coeff
  ((D.support_finite.preimage support_inj_rational.injOn).subset
   (fun _ h => mt coeff_eq_zero.mpr h))
 map_zero':=Finsupp.ext fun _ => coeff_zero
 map_add' _ _:=Finsupp.ext fun _ => coeff_add _ _
@[simp] theorem toWeil_apply (D:X.Cartier) (x:X.pts K):
  toWeil D x=D.coeff x:=rfl
@[simp] theorem toWeil_point (x:X.pts K):
  toWeil (point x)=Finsupp.single x 1:=by
 ext y
 by_cases h:y=x
 · subst y; simp
 · rw [toWeil_apply,coeff_point_of_ne h,Finsupp.single_eq_of_ne h]
@[simp] theorem coeff_nsmul (n:ℕ) (D:X.Cartier) (x:X.pts K):
  (n•D).coeff x=n*D.coeff x:=by
 rw [← toWeil_apply,map_nsmul,Finsupp.smul_apply,toWeil_apply,nsmul_eq_mul]
@[simp] theorem coeff_zsmul (n:ℤ) (D:X.Cartier) (x:X.pts K):
  (n•D).coeff x=n*D.coeff x:=by
 rw [← toWeil_apply,map_zsmul,Finsupp.smul_apply,toWeil_apply,zsmul_eq_mul,Int.cast_id]
lemma toWeil_surjective:Function.Surjective (toWeil (X:=X)):=by
 intro d
 induction d using Finsupp.induction with
 | zero => exact ⟨0,map_zero _⟩
 | single_add x n d _ _ ih =>
   obtain ⟨D,rfl⟩:=ih
   refine ⟨n•point x+D, ?_⟩
   rw [map_add,map_zsmul,toWeil_point,Finsupp.smul_single]
   simp
def deg [IsAlgClosed K] (D:X.Cartier):ℤ:=
 (toWeil D).sum fun _ i => i
end Cartier
variable [IsAlgClosed K] [AlgebraicGeometry.IsIntegral X.scheme.left]
 [SmoothOfRelativeDimension 1 X.scheme.hom]
lemma exists_support_nongeneric {p:X.scheme.left} (hp:p≠genericPoint _):
  ∃ x:X.pts K,X.support x=p:=by
 have:=SmoothOfRelativeDimension.smooth 1 X.scheme.hom
 exact range_support.ge (closed_of_ne_generic hp)
lemma infinite_points_smooth:Infinite (X.pts K):=by
 have:=SmoothOfRelativeDimension.smooth 1 X.scheme.hom
 apply not_finite_iff_infinite.mp
 intro fin
 have c:IsClosed (Set.range (X.support (f:=algebraMap K K))):=by
  rw [Set.range_eq_iUnion]
  exact isClosed_iUnion_of_finite fun x => closed_of_ne_generic (support_ne_generic_curve x)
 obtain ⟨x,e⟩:=c.closure_eq.le (dense_support (genericPoint _))
 exact support_ne_generic_curve x e
namespace Cartier
lemma le_coeff {D E:X.Cartier}:
  D≤E ↔ ∀ x,D.coeff x≤E.coeff x:=by
 refine ⟨fun h _ => coeff_mono h,fun h p => ?_⟩
 by_cases hp:p=genericPoint _
 · rw [hp,generic_zero,generic_zero]
 · obtain ⟨x,rfl⟩:=exists_support_nongeneric hp
   exact (OrderIsoClass.map_le_map_iff (Equation.ord _)).mp (h x)
lemma nonneg_coeff {D:X.Cartier}:
  0≤D ↔ ∀ x,0≤D.coeff x:=by
 simp only [le_coeff,coeff_zero]
variable [QuasiCompact X.scheme.hom]
@[simp] theorem deg_zero:(0:X.Cartier).deg=0:=by simp [deg]
@[simp] theorem deg_add (D E:X.Cartier):
  (D+E).deg=D.deg+E.deg:=by
 classical
 rw [deg,map_add,Finsupp.sum_add_index (by simp) (by simp)]
 rfl
def degHom:X.Cartier →+ ℤ:=⟨⟨deg,deg_zero⟩,deg_add⟩
@[simp] theorem deg_neg (D:X.Cartier):(-D).deg = -D.deg:=
 map_neg degHom _
@[simp] theorem deg_sub (D E:X.Cartier):(D-E).deg=D.deg-E.deg:=
 map_sub degHom _ _
@[simp] theorem deg_nsmul (n:ℕ) (D:X.Cartier):
  (n•D).deg=n*D.deg:=
 (map_nsmul degHom _ _).trans (nsmul_eq_mul ..)
@[simp] theorem deg_zsmul (n:ℤ) (D:X.Cartier):
  (n•D).deg=n*D.deg:=
 map_zsmul degHom _ _
@[simp] theorem deg_point (x:X.pts K):
  (point x).deg=1:=by simp [deg]
lemma deg_nonneg {D:X.Cartier} (h:0≤D):0≤D.deg:=
 Finsupp.sum_nonneg (fun _ _ => nonneg_coeff.mp h _)
lemma point_le {D:X.Cartier} (h:0≤D) {x} (k:0<D.coeff x):
  point x≤D:=by
 rw [le_coeff]
 intro y
 by_cases e:y=x
 · rw [e,coeff_point_same];omega
 · rw [coeff_point_of_ne e];exact nonneg_coeff.mp h _
lemma exists_point_le {D:X.Cartier} (h:0≤D) (hne:D≠0):
  ∃ x,point x≤D:=by
 by_contra! a
 apply hne
 apply le_antisymm _ h
 rw [le_coeff]
 intro x; rw [coeff_zero]
 exact le_of_not_gt (fun k => a x (point_le h k))
lemma deg_mono {D E:X.Cartier} (h:D≤E):D.deg≤E.deg:=by
 simpa using deg_nonneg (sub_nonneg.mpr h)
lemma induction_nonneg {P:X.Cartier → Prop} {D:X.Cartier} (h:0≤D) (zero:P 0)
  (step : ∀ D x,0≤D → P D → P (D+point x)):P D:=by
 induction n:D.deg.toNat using Nat.strong_induction_on generalizing D with
 | _ n ih =>
   by_cases e:D=0
   · exact e ▸ zero
   obtain ⟨x,hx⟩:=exists_point_le h e
   have k:=sub_nonneg.mpr hx
   simpa using step _ x k (ih _ (by
    have:=deg_nonneg k
    rw [deg_sub,deg_point] at *
    omega) k rfl)
lemma induction_le {P:X.Cartier → Prop} {D E:X.Cartier} (h:D≤E) (base:P D)
  (step : ∀ A x,D≤A → P A → P (A+point x)):P E:=by
 rw [← add_sub_cancel D E]
 refine induction_nonneg (P:=fun B => P (D+B)) (sub_nonneg.mpr h) (by simpa) ?_
 intro A x k l
 rw [← add_assoc]
 exact step _ _ (by simpa) l
lemma exists_ge (D E:X.Cartier) : ∃ A,D≤A∧E≤A:=by
 obtain ⟨A,h⟩:=toWeil_surjective (toWeil D⊔toWeil E)
 exact ⟨A,le_coeff.mpr (show toWeil D≤toWeil A from h ▸ le_sup_left),
  le_coeff.mpr (show toWeil E≤toWeil A from h ▸ le_sup_right)⟩
end Cartier
end Sch
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
namespace BSD.Common.Intersection
open AlgebraicGeometry
variable {K F:Type} [Field K] [Field F] [Algebra K F]
variable {G H:GS K} [IsProper G.scheme.hom] [IsProper H.scheme.hom]
namespace Place
variable (v:Place K F)
abbrev incl:v.val →+* F:=algebraMap _ _
lemma comm:v.incl.comp v.base=algebraMap K F:=rfl
def points (G:GS K) [IsProper G.scheme.hom]:G.pt v.base ≃+ G.pts F:=
 AddEquiv.ofBijective (G.map v.incl v.comm) (G.map_bijective_valuation v.comm)
variable (P:Biext G H)
def IsWeight (x:(P.obj (algebraMap K F)).E) (γ:v.Γˣ):Prop:=
 ∃ (y:(P.obj v.base).E) (r:Fˣ),
  r•x=P.map v.incl v.comm y∧γ=principal K F r v
lemma weight_exists (x:(P.obj (algebraMap K F)).E):
  ∃ γ,v.IsWeight P x γ:=by
 let y:=P.pick ((v.points G).symm ((P.obj _).fst x))
  ((v.points H).symm ((P.obj _).snd x))
 refine ⟨_,y,_,(P.obj _).ratio_smul ?_ ?_,rfl⟩
 · rw [P.fst_map,P.fst_pick]
   exact (v.points G).apply_symm_apply _
 · rw [P.snd_map,P.snd_pick]
   exact (v.points H).apply_symm_apply _
def weight (x:(P.obj (algebraMap K F)).E):v.Γˣ:=
 (v.weight_exists P x).choose
lemma isWeight (x:(P.obj (algebraMap K F)).E):v.IsWeight P x (v.weight P x):=
 (v.weight_exists P x).choose_spec
omit [IsProper H.scheme.hom] [IsProper G.scheme.hom] in
lemma fst_local {x:(P.obj (algebraMap K F)).E} {y:(P.obj v.base).E} {r:Fˣ}
  (h:r•x=P.map v.incl v.comm y):
  G.map v.incl v.comm ((P.obj _).fst y)=(P.obj _).fst x:=by
 rw [← P.fst_map, ← h]
 simp
omit [IsProper H.scheme.hom] [IsProper G.scheme.hom] in
lemma snd_local {x:(P.obj (algebraMap K F)).E} {y:(P.obj v.base).E} {r:Fˣ}
  (h:r•x=P.map v.incl v.comm y):
  H.map v.incl v.comm ((P.obj _).snd y)=(P.obj _).snd x:=
 v.fst_local P.flip h
lemma weight_eq {x:(P.obj (algebraMap K F)).E} {γ:v.Γˣ}
  (h:v.IsWeight P x γ):v.weight P x=γ:=by
 obtain ⟨y,r,h,e⟩:=h
 obtain ⟨z,s,g,d⟩:=v.isWeight P x
 let u:=(P.obj _).ratio z y
 have hu:u•y=z:=
  (P.obj _).ratio_smul
   ((v.points G).injective ((v.fst_local P g).trans (v.fst_local P h).symm))
   ((v.points H).injective ((v.snd_local P g).trans (v.snd_local P h).symm))
 have he:s=Units.map v.incl.toMonoidHom u*r:=by
  apply (P.obj _).smul_injective x
  dsimp only
  rw [g,mul_smul,h, ← P.map_smul,hu]
 rw [e,d,he,map_mul,Pi.mul_apply]
 have:principal K F (Units.map v.incl.toMonoidHom u) v=1:=
  Units.ext <| v.val.valuation_unit u
 rw [this,one_mul]
lemma weight_smul (x:(P.obj (algebraMap K F)).E) (a:Fˣ):
  v.weight P (a•x)=v.weight P x*principal K F (a⁻¹) v:=by
 obtain ⟨y,r,h,e⟩:=v.isWeight P x
 apply v.weight_eq
 exact ⟨y,r*a⁻¹,by rw [mul_smul,inv_smul_smul,h],by rw [e,map_mul,Pi.mul_apply]⟩
lemma weight_h {x y:(P.obj (algebraMap K F)).E}
  (h:(P.obj _).snd x=(P.obj _).snd y):
  v.weight P ((P.obj _).h.add x y)=v.weight P x*v.weight P y:=by
 obtain ⟨z,r,hx,e⟩:=v.isWeight P x
 obtain ⟨w,s,hy,d⟩:=v.isWeight P y
 apply v.weight_eq
 refine ⟨(P.obj _).h.add z w,r*s, ?_,by rw [e,d,map_mul,Pi.mul_apply]⟩
 have he:(P.obj _).snd z=(P.obj _).snd w:=
  (v.points H).injective (((v.snd_local P hx).trans h).trans (v.snd_local P hy).symm)
 rw [P.map_h _ _ he, ← hx, ← hy,(P.obj _).h_add_smul _ _ h]
lemma weight_flip (x:(P.obj (algebraMap K F)).E):
  v.weight P.flip x=v.weight P x:=
 v.weight_eq _ (v.isWeight P x)
end Place
variable (P:Biext G H)
def pairClass (a:G.pts F) (b:H.pts F):Cl K F:=
 toCl K F (fun v => v.weight P (P.pick a b))
lemma pairClass_eq (a:G.pts F) (b:H.pts F)
  (x:(P.obj (algebraMap K F)).E) (ha:(P.obj _).fst x=a)
  (hb:(P.obj _).snd x=b):
  pairClass P a b=toCl K F (fun v => v.weight P x):=by
 let r:=(P.obj _).ratio (P.pick a b) x
 have h:r•x=P.pick a b:=
  (P.obj _).ratio_smul (by rw [ha,P.fst_pick]) (by rw [hb,P.snd_pick])
 rw [pairClass, ← h,toCl_eq]
 exact ⟨r⁻¹,funext fun v => (v.weight_smul ..).trans (mul_comm ..)⟩
lemma pairClass_flip (a:G.pts F) (b:H.pts F):
  pairClass P.flip b a=pairClass P a b:=
 (pairClass_eq P.flip b a (P.pick a b) (P.snd_pick ..) (P.fst_pick ..)).trans
  (congrArg (toCl K F) (funext fun v => v.weight_flip ..))
lemma pairClass_add (a a':G.pts F) (b:H.pts F):
  pairClass P (a+a') b=pairClass P a b*pairClass P a' b:=by
 let x:=P.pick a b
 let y:=P.pick a' b
 have h:(P.obj _).snd x=(P.obj _).snd y:=by simp [x,y]
 rw [pairClass_eq P _ _ ((P.obj _).h.add x y) (by simp [x,y]) (by simp [x,y])]
 rw [pairClass,pairClass,← map_mul]
 exact congrArg (toCl K F) (funext fun v => v.weight_h P h)
lemma pairClass_add' (a:G.pts F) (b b':H.pts F):
  pairClass P a (b+b')=pairClass P a b*pairClass P a b':=by
 rw [← pairClass_flip,pairClass_add,pairClass_flip,pairClass_flip]
end BSD.Common.Intersection
namespace BSD.Common.Intersection
open AlgebraicGeometry CategoryTheory
structure Embedding {K:Type} [Field K] (A:GS K) where
 P:Biext A A
 n:ℕ
 size:ℕ
 s:Fin size → ((P.diagonal (𝟙 _))^n).Section
 presents : ∃ E,LineBundle.Presents s E
namespace Embedding
variable {K:Type} [Field K] {A:GS K} (e:Embedding A)
variable {R S:Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
variable {f:K →+* R} {g:K →+* S}
abbrev line:=e.P.diagonal (𝟙 _)
def frame (a:A.pt f):(e.line.fiber a).Frame:=Classical.ofNonempty
abbrev total (a:A.pt f):(e.line^e.n).Total f:=
 ⟨a,(e.frame a).pow e.n⟩
def coord (a:A.pt f) (i:Fin e.size):R:=
 (e.total a).coord (e.s i)
lemma exists_unit (a:A.pt f) : ∃ i,IsUnit (e.coord a i):=by
 by_contra! h
 have:Ideal.span (Set.range (e.coord a))≤IsLocalRing.maximalIdeal R:=
  Ideal.span_le.mpr (Set.range_subset_iff.mpr h)
 have eq:Ideal.span (Set.range (e.coord a))=⊤:=
  LineBundle.Generated.coords e.presents.choose_spec.generated (e.total a)
 exact (Ideal.IsMaximal.ne_top (by infer_instance)) (top_unique (eq ▸ this))
abbrev trans {a:A.pt f} {b:A.pt g} (u:R →+* S) (hu:u.comp f=g)
  (h:A.map u hu a=b):(e.line.fiber b).Frame:=
 (e.line.map u hu h).frame (e.frame a)
def scale {a:A.pt f} {b:A.pt g} (u:R →+* S) (hu:u.comp f=g)
  (h:A.map u hu a=b):Sˣ:=
 (e.trans u hu h).ratio (e.frame b)
lemma coord_map {a:A.pt f} {b:A.pt g} (u:R →+* S) (hu:u.comp f=g)
  (h:A.map u hu a=b) (i:Fin e.size):
  e.coord b i=((e.scale u hu h^e.n:Sˣ):S)*u (e.coord a i):=by
 let r:=e.scale u hu h
 have hr:r•e.frame b=e.trans u hu h:=LineMod.Frame.ratio_smul ..
 have he:((e.line^e.n).map u hu h).frame (e.total a).frame =
   r^e.n•(e.total b).frame:=
  ((e.line.map u hu h).frame_pow _ _).trans
   ((congrArg (fun x => LineMod.Frame.pow x e.n) hr.symm).trans
    ((e.frame b).smul_pow _ _))
 have hc:=((e.line^e.n).map u hu h).coord (e.total a).frame ((e.s i).app a)
 rw [he,(e.s i).naturality,LineMod.Frame.coord_smul] at hc
 change u (e.coord a i)=_ * e.coord b i at hc
 rw [hc, ← mul_assoc,Units.mul_inv,one_mul]
def diagonal (a:A.pt f):(e.P.obj f).E:=
 e.P.frame.symm ⟨(a,a),e.frame a⟩
lemma scale_diagonal {a:A.pt f} {b:A.pt g} (u:R →+* S) (hu:u.comp f=g)
  (h:A.map u hu a=b):
  e.scale u hu h•e.diagonal b=e.P.map u hu (e.diagonal a):=by
 subst b
 apply e.P.frame.injective
 rw [e.P.frame_smul,e.P.frame_map]
 simp only [diagonal,Equiv.apply_symm_apply]
 exact congrArg (LineBundle.TotalRaw.mk _) (LineMod.Frame.ratio_smul ..)
variable {F:Type} [Field F] [Algebra K F]
def system (a:A.pts F):LinSys K F where
 space:=Submodule.span K (Set.range (e.coord a))
 fg:=Submodule.fg_span (Set.finite_range _)
 ne:=by
  obtain ⟨i,hi⟩:=e.exists_unit a
  intro h
  have:e.coord a i∈Submodule.span K (Set.range (e.coord a)):=
   Submodule.subset_span (Set.mem_range_self i)
  rw [h] at this
  exact hi.ne_zero this
lemma coord_mem (a:A.pts F) (i:Fin e.size):
  e.coord a i∈(e.system a).space:=
 Submodule.subset_span (Set.mem_range_self i)
variable [IsProper A.scheme.hom]
lemma values_system (a:A.pts F):
  (e.system a).values=(fun v => v.weight e.P (e.diagonal a))^e.n:=by
 funext v
 rw [Pi.pow_apply]
 obtain ⟨b,h⟩:=(v.points A).surjective a
 let r:=e.scale v.incl v.comm h
 let d:=r^e.n
 have w:v.weight e.P (e.diagonal a)=principal K F r v:=
  v.weight_eq _ ⟨_,_,e.scale_diagonal _ _ h,rfl⟩
 rw [w, ← Pi.pow_apply, ← map_pow]
 apply Units.ext
 change _=v.ord d
 apply LinSys.value_eq_of_span (f:=e.coord a) _ rfl
 · obtain ⟨i,hi⟩:=e.exists_unit b
   use i
   rw [e.coord_map v.incl v.comm h,map_mul]
   have hi':v.ord (v.incl (e.coord b i))=1:=
    (v.val.valuation_eq_one_iff _).mp hi
   rw [hi',mul_one]
 · intro i
   rw [e.coord_map v.incl v.comm h,map_mul]
   exact (mul_le_mul_right (v.val.valuation_le_one _) _).trans_eq (mul_one _)
lemma cl_system (a:A.pts F):
  LinSys.cl (e.system a)=pairClass e.P a a^e.n:=by
 rw [pairClass_eq _ _ _ (e.diagonal a) (e.P.fst_frame_symm _) (e.P.snd_frame_symm _)]
 change toCl _ _ (e.system a).values=_
 rw [e.values_system,map_pow]
end Embedding
end BSD.Common.Intersection
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.Intersection
namespace Embedding
open AlgebraicGeometry CategoryTheory
variable {K:Type} [Field K] {A:GS K} (e:Embedding A)
section BC
open LineBundle MvPolynomial
variable {L:Type} [Field L]
lemma presents_bc {X:Sch K} {M:LineBundle X} {ι:Type} {s:ι → M.Section}
  {E} (h:Presents s E) (f:K →+* L):
  Presents (fun i => (s i).bc f) (MvPolynomial.map f '' E) where
 generated:=Generated.bc h.generated f
 vanishes u:=by
  rintro _ ⟨p,hp,rfl⟩
  rw [eval₂_map]
  exact h.vanishes u p hp
 lift v gen van:=by
  apply h.lift v gen
  intro p hp
  rw [← eval₂_map]
  exact van _ (Set.mem_image_of_mem _ hp)
abbrev bc (f:K →+* L):Embedding (A.bc f) where
 P:=e.P.bc f
 n:=e.n
 size:=e.size
 s i:=(e.s i).bc f
 presents:=⟨_,presents_bc e.presents.choose_spec f⟩
end BC
variable {F:Type} [Field F] [Algebra K F]
lemma descends (a:A.pts F) (L:IntermediateField K F)
  (h:(e.system a).ratios⊆L):
  ∃ b:A.pts L,A.mapPts L.val b=a:=by
 obtain ⟨j,hj⟩:=e.exists_unit a
 let t:=hj.unit•e.total a
 have ht (i):t.coord (e.s i)∈L:=by
  apply h
  refine ⟨_,e.coord_mem a j,hj.ne_zero,?_⟩
  rw [LineBundle.Total.smul_coord]
  change hj.unit.val*((hj.unit⁻¹).val*e.coord a i)∈_
  rw [← mul_assoc,Units.mul_inv,one_mul]
  exact e.coord_mem a i
 let v:Fin e.size → L:=fun i => ⟨_,ht i⟩
 have gen:Ideal.span (Set.range v)=⊤:=by
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.subset_span
  refine ⟨j,Subtype.ext ?_⟩
  change t.coord _=1
  rw [LineBundle.Total.smul_coord]
  exact Units.inv_mul _
 obtain ⟨E,hE⟩:=e.presents
 let f:=L.val.toRingHom
 have comm:f.comp (algebraMap K L)=algebraMap K F:=rfl
 have van (p) (hp:p∈E):MvPolynomial.eval₂ (algebraMap K L) v p=0:=by
  apply f.injective
  rw [MvPolynomial.eval₂_comp_left,map_zero]
  exact hE.vanishes _ _ hp
 obtain ⟨w,hw⟩:=(hE.lift v gen van).exists
 let M:=e.line^e.n
 have eq:M.mapTotal f comm w=t:=by
  refine (hE.lift _ (LineBundle.Generated.coords hE.generated t) (hE.vanishes t)).unique ?_ rfl
  funext i
  rw [LineBundle.mapTotal_coord]
  exact congrArg f (congrFun hw i)
 exact ⟨w.point,congrArg LineBundle.TotalRaw.point eq⟩
lemma space_system (a:A.pts F):(e.system a).space=Submodule.span K (Set.range (e.coord a)):=rfl
lemma system_map {L:Type} [Field L] [Algebra K L] (u:F →ₐ[K] L) (a:A.pts F):
  ∃ r:Lˣ,e.system (A.mapPts u a)=LinSys.line K r*LinSys.map u (e.system a):=by
 let b:=A.mapPts u a
 have comm:u.toRingHom.comp (algebraMap K F)=algebraMap K L:=
  RingHom.ext u.commutes
 have eq:A.map u.toRingHom comm a=b:=rfl
 let r:=e.scale _ _ eq^e.n
 refine ⟨r,LinSys.space_injective ?_⟩
 rw [space_system,LinSys.space_mul,LinSys.space_line,LinSys.space_map,space_system,
  Submodule.span_singleton_mul,Submodule.pointwise_smul_def,
  Submodule.map_span,Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
 congr 2
 exact funext (e.coord_map _ _ eq)
lemma vol_system_map (L:Type) [Field L] [Algebra K L] [Algebra F L]
  [IsScalarTower K F L] [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K L]
  [Module.Finite F L] (a:A.pts F):
  (e.system (A.mapPts (IsScalarTower.toAlgHom K F L) a)).vol =
   Module.finrank F L*(e.system a).vol:=by
 obtain ⟨_,h⟩:=e.system_map (IsScalarTower.toAlgHom K F L) a
 rw [h,LinSys.vol_line_mul,LinSys.vol_map]
lemma attained (a:A.pts F) (v:Place K F):
  ∃ i,v.ord (e.coord a i)=(e.system a).values v:=by
 obtain ⟨j,_⟩:=e.exists_unit a
 obtain ⟨i,_,hi⟩:=Finset.univ.exists_max_image (fun i => v.ord (e.coord a i))
  ⟨j,Finset.mem_univ _⟩
 exact ⟨i,(LinSys.value_eq_of_span _ (e.space_system a) _ ⟨i,le_rfl⟩
  (fun k => hi k (Finset.mem_univ k))).symm⟩
lemma cl_of_coord (a b:A.pts F) (r:Fˣ) (n:ℕ)
  (h : ∀ i,e.coord b i=r*e.coord a i^n):
  LinSys.cl (e.system b)=LinSys.cl (e.system a)^n:=by
 change toCl _ _ _=toCl _ _ _^n
 rw [← map_pow,toCl_eq]
 refine ⟨r,funext fun v => Units.ext ?_⟩
 change _=v.ord r*((e.system a).values v:v.Γ)^n
 apply LinSys.value_eq_of_span _ (e.space_system b)
 · obtain ⟨i,hi⟩:=e.attained a v
   exact ⟨i,by rw [h,map_mul,map_pow,hi]⟩
 · intro i
   rw [h,map_mul,map_pow]
   exact mul_le_mul_right (pow_le_pow_left' (LinSys.le_value _ v (e.coord_mem a i)) _) _
variable [IsProper A.scheme.hom]
def pairing:(A.pts F) →+ (A.pts F) →+ Additive (Cl K F):=
 AddMonoidHom.mk' (fun a =>
  AddMonoidHom.mk' (fun b => Additive.ofMul (pairClass e.P a b^e.n))
   (by intros; rw [pairClass_add',mul_pow]; rfl))
  (fun a a' => AddMonoidHom.ext fun b => by
   change Additive.ofMul (pairClass e.P (a+a') b^e.n)=_
   rw [pairClass_add,mul_pow]; rfl)
abbrev cl (a:A.pts F):=Additive.ofMul (LinSys.cl (e.system a))
lemma cl_eq (a:A.pts F):e.cl a=e.pairing a a:=
 congrArg Additive.ofMul (e.cl_system a)
lemma cl_para (a b:A.pts F):
  e.cl (a+b)+e.cl (a-b)=2•(e.cl a+e.cl b):=by
 simp [cl_eq]
 abel
lemma cl_nsmul (a:A.pts F) (n:ℕ):
  e.cl (n•a)=(n^2)•e.cl a:=by
 rw [sq,mul_smul]
 simp [cl_eq]
variable [Algebra.EssFiniteType K F]
lemma degree_para (U:LinSys K F) (a b:A.pts F):
  U.degree (e.system (a+b))+U.degree (e.system (a-b)) =
   2*(U.degree (e.system a)+U.degree (e.system b)):=by
 rw [← LinSys.degree_mul,← LinSys.degree_mul,← LinSys.degree_pow]
 apply LinSys.degree_eq_of_cl
 rw [map_mul,map_pow,map_mul]
 exact e.cl_para a b
lemma vol_nsmul (a:A.pts F) (n:ℕ):
  (e.system (n•a)).vol=n^(2*trdim K F)*(e.system a).vol:=by
 rw [pow_mul,← Nat.cast_pow,← LinSys.vol_pow]
 apply LinSys.vol_eq_of_cl
 rw [map_pow]
 exact e.cl_nsmul a n
lemma vol_neg (a:A.pts F):(e.system (-a)).vol=(e.system a).vol:=by
 apply LinSys.vol_eq_of_cl
 change e.cl (-a)=e.cl a
 simp [cl_eq]
open Polynomial
private def Bound (p:ℚ[X]) (d:ℕ) (x:ℚ):Prop:=
 p.natDegree≤d∧p.coeff d=x
private lemma Bound.mul {p q:ℚ[X]} {d e:ℕ} {x y:ℚ}
  (h:Bound p d x) (g:Bound q e y):Bound (p*q) (d+e) (x*y):=
 ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 g.1),by
  rw [coeff_mul_add_eq_of_natDegree_le h.1 g.1,h.2,g.2]⟩
private lemma Bound.prod {ι:Type} {p:ι → ℚ[X]} {d:ι → ℕ} {x:ι → ℚ}
  (h : ∀ i,Bound (p i) (d i) (x i)) (s:Finset ι):
  Bound (∏ i∈s,p i) (∑ i∈s,d i) (∏ i∈s,x i):=by
 induction s using Finset.cons_induction with
 | empty => simp [Bound]
 | cons i s _ ih =>
   rw [Finset.prod_cons,Finset.sum_cons,Finset.prod_cons]
   exact (h i).mul ih
private lemma Bound.factor {p:ℚ[X]} {d:ℕ} {x:ℚ}
  (h:Bound p d x) (n:ℕ):
  Bound (p^n*C ((n.factorial:ℚ)⁻¹)) (n*d) (x^n/n.factorial):=by
 have hn:Bound (p^n) (n*d) (x^n):=
  ⟨natDegree_pow_le_of_le _ h.1,by rw [coeff_pow_of_natDegree_le h.1,h.2]⟩
 rw [← Nat.add_zero (n*d),div_eq_mul_inv]
 exact hn.mul (by simp [Bound])
lemma poly_vol (a b:A.pts F):
  ∃ P:ℚ[X],P.natDegree≤2*trdim K F ∧
   P.coeff (2*trdim K F)=(e.system b).vol ∧
   ∀ t:ℤ,(e.system (a+t•b)).vol=P.eval (t:ℚ):=by
 obtain ⟨I,_,k,tot,v⟩:=LinSys.vol_formula_cl ![e.system a,e.system b,e.system (a+b)]
 let p:Fin 3 → ℚ[X] := ![1-X,X^2-X,X]
 let l:Fin 3 → ℤ := ![0,1,0]
 have hp (i):Bound (p i) 2 (l i):=by
  fin_cases i <;> constructor
  all_goals norm_num [p,l,coeff_X_pow,coeff_X,coeff_one]
  all_goals compute_degree!
 let g c := ∏ i,p i^k c i*C (((k c i).factorial:ℚ)⁻¹)
 have hg (c):Bound (g c) (2*trdim K F) (∏ i,(l i:ℚ)^k c i/(k c i).factorial):=by
  rw [mul_comm,← tot c,Finset.sum_mul]
  exact Bound.prod (fun i => (hp i).factor (k c i)) _
 refine ⟨∑ c,g c,natDegree_sum_le_of_forall_le _ _ (fun c _ => (hg c).1), ?_,?_⟩
 · rw [v l _ (by simp [l,Fin.prod_univ_three]),finsetSum_coeff]
   exact Finset.sum_congr rfl fun c _ => (hg c).2
 intro t
 let z := ![1-t,t^2-t,t]
 have hz (i):(p i).eval (t:ℚ)=(z i:ℚ):=by fin_cases i <;> simp [p,z]
 rw [v z]
 · simp only [g,eval_finsetSum,eval_prod,eval_mul,eval_pow,eval_C,hz,div_eq_mul_inv]
 · rw [Fin.prod_univ_three]
   change e.cl (a+t•b)=(1-t)•e.cl a+(t^2-t)•e.cl b+t•e.cl (a+b)
   simp [cl_eq,sq,zsmul_add,sub_smul,mul_smul]
   abel
end Embedding
end CurveBSD.BSD.Common.Intersection
end
end
