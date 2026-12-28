import Conjectures.Goldbach.Bsd386Dispersion.Volume059
import Conjectures.Goldbach.Bsd386Dispersion.Volume067
import Conjectures.Goldbach.Bsd386Dispersion.Volume068
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
open Filter
namespace CurveBSD
open Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace BSD.H.BN
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι} {L D:Type}
def passes (A:Archive K D) (u:ℝ) (θ:Temp) (F:Factor Point K L)
  (c:Base) (s:L → D):Prop:=
 ∀ (S:Shot K) (r:S.L → L),LocalTF θ S.p →
  Factor.pull r F∣S.bg → S.bg.Bdd S.p →
   (S.bg*Factor.pull (s∘r) (Factor.map (shift c) (A.factor θ))).price S.p ≤
    S.bg.price S.p + ↑((0:ℝ)+u)
lemma slide_twice (F:Factor Point K L) (c d):
  Factor.map (shift d) (Factor.map (shift c) F)=Factor.map (shift (c+d)) F:=by
 rw [Factor.map_map]
 have e:(fun x => shift d (shift c x))=shift (c+d):=by
  funext x; refine Space.ext ?_ (PiLp.ext fun i => ?_) <;> simp [shift,add_assoc]
 rw [e]
lemma passes_shift {A:Archive K D} {u θ F c} {s:L → D} (h:passes A u θ F c s) (d):
  passes A u θ (Factor.map (shift d) F) (c+d) s:=by
 intro S r ok dvd bdd
 have inv:S.p.Invariant (shift (-d)):=ok.invariant _ (isometry_add_right _)
 have dvd':=map_dvd (Factor.map (shift (-d))) dvd
 rw [Factor.pull_map,slide_twice,add_neg_cancel] at dvd'
 have e:shift 0=id:=by
  simp only [shift,add_zero]
  rfl
 rw [e,Factor.map_id] at dvd'
 have bdd':(Factor.map (shift (-d)) S.bg).Bdd S.p:=
  Factor.bdd_of_eq ((Factor.price_invariant inv _).trans bdd.price_eq)
 rw [← Factor.price_invariant inv,← Factor.price_invariant inv S.bg,map_mul,
  ← Factor.pull_map,slide_twice,add_neg_cancel_right]
 exact h {S with bg:=Factor.map (shift (-d)) S.bg} r ok dvd' bdd'
def test (A:Archive K D) (u:ℝ):Standard K D where
 accepts θ:=passes A u θ
 dvd h e S r k d:=h S r k ((map_dvd _ e).trans d)
 pull h _ f S r k d:=h S (f∘r) k (by rw [Factor.pull_pull] at d; exact d)
 shift:=passes_shift
lemma passes_iff (A:Archive K D) (F:Reel ι K L) (c:ι → Base) (s:L → D):
  (∀ u>0, ∀ᶠ i in z.ul,passes A u (z.t i) (F i) (c i) s) ↔
   (∀ τ:Trial z F,(bg τ.v).Clears →
    (bg τ.v).Upper (pull (τ.feed s) (showAt c A z)) 0):=by
 let R (u:ℝ) i (S:Shot K) (r:S.L → L):=
  (S.bg*Factor.pull (s∘r) (showAt c A z i)).price S.p ≤
   S.bg.price S.p + ↑((0:ℝ)+u)
 exact ⟨fun h τ k u hu => (each_trial (R u)).mp (h u hu) τ k,
  fun h u hu => (each_trial (R u)).mpr fun τ k => h τ k u hu⟩
def suite (t:TestWord K D) (b:ℝ):Set (Standard K D):=
 {p | ∃ a<b, ∃ u>0,p=test ((device t).probe a) u}
lemma Port.suite_iff [Finite L] {F:Reel ι K L} {c} {s:L → D}
  (M:Port z F) (live:z.Live F) (held:z.Holds F (locs c) s)
  (t:TestWord K D) (b:ℝ):
  Deep b (((M.eval c).comp s).hear t) ↔
   ∀ p∈suite t b, ∀ᶠ i in z.ul,p.accepts (z.t i) (F i) (c i) s:=by
 rw [M.criterion live held]
 constructor
 · rintro h _ ⟨a,l,u,hue,rfl⟩
   exact (passes_iff _ _ _ _).mpr (fun τ k => h τ k a l) u hue
 · intro h τ k a l
   exact (passes_iff _ _ _ _).mp (fun u hu => h _ ⟨a,l,u,hu,rfl⟩) τ k
variable [IsUltrametricDist K] [CompleteSpace K]
def chosen [Finite L] [Nonempty L] (z:Zoom ι) (F:Reel ι K L):Port z F:=
 Classical.choice Port.inhabited_port
variable (K) in
def bands:Bands K where
 alg z F:=(chosen z F).band
 eval z F:=(chosen z F).eval
 probe t b:=((device t).probe b).factor
lemma attach_ping (c:ι → Base) (s:L → D) (t:TestWord K D) (b:ℝ):
  Reel.attach c s ((bands K).probeReel z t b)=Reel.pull s (ping z c t b):=
 (Reel.pull_shift ((bands K).probeReel z t b) s c).symm
variable (K) in
lemma valid:(bands K).Laws where
 interp t θ _ _ _ _ _ e:=(device t).interp θ e
 atom t b:=⟨suite t b,fun live held => (chosen _ _).suite_iff live held t b⟩
 displaced v h k d e:=(chosen _ _).displaced v h k d e
 transport:=(chosen _ _).transport
 force live held dvd:=by
  rw [attach_ping] at dvd
  exact (chosen _ _).force live held dvd ping_enforces
 fee good held hv hg bound:=by
  rw [attach_ping]
  exact (chosen _ _).ping_range good held hv hg bound
variable (K) in
def release:BandKit K:=⟨_,valid K⟩
def unlocked [Finite L] [Nonempty L] (A:BandKit K) (e:A=release K)
  (z:Zoom ι) (F:Reel ι K L):Port z F where
 band:=A.val.alg z F
 eval:=A.val.eval z F
 deep_iff live u h t b:=by subst A; exact (chosen z F).deep_iff live u h t b
 transport:=A.property.transport
end BSD.H.BN
end CurveBSD
end
namespace CurveBSD.BSD.H
section
noncomputable def bandKit (K:Type)
  [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]:
  BandKit K:=by
 exact BN.release K
end
namespace BN
lemma released (K:Type) [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]:
  bandKit K=release K:=by
 rfl
end CurveBSD.BSD.H.BN
noncomputable section
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H
open MeasureTheory
open scoped RealInnerProductSpace
variable {ι κ K D L M:Type} [NontriviallyNormedField K]
 [IsUltrametricDist K] [CompleteSpace K]
def wordProbe (w:TestWord K D) (b:ℝ) (t:Temp):Factor Point K D:=
 (bandKit K).val.probe w b t
namespace Zoom
def probe (z:Zoom ι) (w:TestWord K D) (b:ℝ):Reel ι K D:=
 fun i ↦ wordProbe w b (z.t i)
@[simp] lemma probe_apply (z:Zoom ι) (w:TestWord K D) (b:ℝ) (i:ι):
  z.probe w b i=wordProbe w b (z.t i):=rfl
variable [Finite L] [Nonempty L]
def alg (z:Zoom ι) (F:Reel ι K L) (c:ι → Base):BandAlg K:=
 (bandKit K).val.alg z F c
def eval (z:Zoom ι) (F:Reel ι K L) (c:ι → Base):Listener L (z.alg F c):=
 (bandKit K).val.eval z F c
def mic (z:Zoom ι) (F:Reel ι K L) (c:ι → Base) (s:L → D):
  Listener D (z.alg F c):=
 (z.eval F c).comp s
@[simp] lemma mic_id (z:Zoom ι) (F:Reel ι K L) (c):
  z.mic F c id=z.eval F c:=rfl
@[simp] lemma mic_apply (z:Zoom ι) (F:Reel ι K L) (c) (s:L → D) (f):
  z.mic F c s f=z.eval F c (fun l ↦ f (s l)):=rfl
@[simp] lemma mic_comp (z:Zoom ι) (F:Reel ι K L) (c)
  (s:L → D) (u:D → M):
  (z.mic F c s).comp u=z.mic F c (fun l ↦ u (s l)):=rfl
variable {z:Zoom ι} {F:Reel ι K L} {c:ι → Base} {s:L → D}
lemma Live.displaced {x:L → K} {P:Page}
  {d:ι → Plane} {b b':ℝ} {U:Cell}
  (v:z.Live F) (h:z.Holds F (locs c) x)
  (k:z.Holds F (fun i ↦ P.place (d i+(c i).plane)) x)
  (deep : ∀ l,Deep b (x l))
  (bound : ∀ᶠ i in z.ul, ∀ q∈U,b'≤b+⟪d i,q⟫):
  Deep b' ((z.alg F c).pr.proj P U (z.eval F c x)):=
 (bandKit K).property.displaced v h k deep bound
lemma Live.shuttle {c':ι → Base} {d:Base}
  (v:z.Live F) (e : ∀ᶠ i in z.ul,c' i=c i+d):
  ∃ s:Shuttle (z.alg F c) (z.alg F c'),
   ∀ {x:L → K} (_:z.Holds F (locs c) x) (_:z.Holds F (locs c') x)
    (P:Page) {U:Cell} {h:ℝ} (_ : ∀ q∈U,⟪Base.plane d,q⟫≤h),
    s.Rel h
     ((z.alg F c).pr.proj P U (z.eval F c x))
     ((z.alg F c').pr.proj P U (z.eval F c' x)):=
 (bandKit K).property.transport v e
lemma Live.force_probe {w:TestWord K D} {b:ℝ}
  (v:z.Live F) (h:z.Holds F (locs c) s)
  (dvd : ∀ᶠ i in z.ul,Reel.attach c s (z.probe w b) i∣F i):
  Deep b ((z.mic F c s).hear w):=
 (bandKit K).property.force v h dvd
end Zoom
lemma ClosedTest.standards {T:MicTest K D} (h:ClosedTest T):
  ∃ S:Set (Standard K D),
   ∀ {ι L:Type} [Finite L] [Nonempty L]
    {z:Zoom ι} {F:Reel ι K L} {c} {s:L → D},
    z.Live F → z.Holds F (locs c) s →
    (T (z.mic F c s) ↔ ∀ p∈S, ∀ᶠ i in z.ul,p.accepts (z.t i) (F i) (c i) s):=
 (bandKit K).val.closed_by_standards (bandKit K).property.atom h
namespace Standard
omit [IsUltrametricDist K] [CompleteSpace K] in
lemma transport {p:Standard K D} {t:Temp} {F:Factor Point K L}
  {G:Factor Point K M} {c c':Base} {s:L → D} {s':M → D}
  (h:p.accepts t F c s)
  (r : ∃ f:M → L,s'=s∘f ∧
   Factor.map (Space.map (· + (c'-c))) (Factor.pull f F)∣G):
  p.accepts t G c' s':=by
 obtain ⟨f,rfl,d⟩:=r
 simpa using p.dvd (p.shift (p.pull h f) (c'-c)) d
end Standard
namespace Zoom
variable [Finite L] [Nonempty L] [Finite M] [Nonempty M]
 {z:Zoom ι} {w:Zoom κ} {F:Reel ι K L} {c:ι → Base}
 {s:L → D} {s':M → D}
lemma Live.refines {r:κ → ι} {G:Reel κ K M} {c':κ → Base}
  (v:z.Live F) (v':w.Live G) (h:z.Holds F (locs c) s)
  (hr:Tendsto r w.ul z.ul)
  (t : ∀ᶠ j in w.ul,z.t (r j)=w.t j)
  (e : ∀ᶠ j in w.ul, ∃ f:M → L,s'=s∘f ∧
   Factor.map (Space.map (· + (c' j-c (r j)))) (Factor.pull f (F (r j)))∣G j):
  (w.mic G c' s').Refines (z.mic F c s):=by
 have k:w.Holds G (locs c') s':=by
  filter_upwards [hr.eventually h,e] with j holds eq
  obtain ⟨f,rfl,d⟩:=eq
  have k:=((holds.pull f).map _).dvd d
  change (G j).Holds ((c (r j))+(c' j-c (r j))).place (s∘f) at k
  simpa using k
 intro u b d
 obtain ⟨S,test⟩:=(ClosedTest.hear u b).standards
 refine (test v' k).mpr (fun p hp ↦ ?_)
 filter_upwards [hr.eventually ((test v h).mp d p hp),t,e] with j a ht he
 rw [← ht]
 exact Standard.transport a he
lemma Live.refines_reindex {r:κ → ι} {G:Reel κ K L}
  (v:z.Live F) (v':w.Live G) (h:z.Holds F (locs c) s)
  (hr:Tendsto r w.ul z.ul)
  (t : ∀ᶠ j in w.ul,z.t (r j)=w.t j)
  (d : ∀ᶠ j in w.ul,F (r j)∣G j):
  (w.mic G (c∘r) s).Refines (z.mic F c s):=by
 refine v.refines v' h hr t ?_
 filter_upwards [d] with j dvd
 refine ⟨id,rfl,?_⟩
 simpa [show (Space.map (fun x ↦ x):Point → Point)=id from rfl] using dvd
lemma Live.refines_dvd {G:Reel ι K L}
  (v:z.Live F) (v':z.Live G) (h:z.Holds F (locs c) s)
  (d : ∀ᶠ i in z.ul,F i∣G i):
  (z.mic G c s).Refines (z.mic F c s):=
 v.refines_reindex v' h tendsto_id (.of_forall fun _ ↦ rfl) d
lemma Live.refines_attach {G:Reel ι K M}
  (v:z.Live F) (v':z.Live G) (h:z.Holds F (locs c) s)
  {d:ι → Base} {f:M → L}
  (dvd : ∀ᶠ i in z.ul,Reel.attach d f F i∣G i):
  (z.mic G (c+d) (s∘f)).Refines (z.mic F c s):=by
 refine v.refines v' h tendsto_id (.of_forall fun _ ↦ rfl) ?_
 filter_upwards [dvd] with i e
 exact ⟨f,rfl,by simpa using e⟩
lemma Live.refines_pull {G:Reel ι K M}
  (v:z.Live F) (v':z.Live G) (h:z.Holds F (locs c) s) {f:M → L}
  (dvd : ∀ᶠ i in z.ul,Reel.pull f F i∣G i):
  (z.mic G c (s∘f)).Refines (z.mic F c s):=by
 have t:=v.refines_attach v' h (d:=0) (f:=f) (by rw [Reel.attach_zero]; exact dvd)
 rw [add_zero] at t
 exact t
end Zoom
lemma ClosedTest.product {T:MicTest K D} [Finite L] [Nonempty L] {s:L → D}
  {z:Zoom ι} {u:Ultrafilter κ} {F:κ → Reel ι K L} {c:κ → ι → Base}
  (test:ClosedTest T)
  (eventual : ∀ᶠ j in (u:Filter κ),z.Live (F j)∧z.Holds (F j) (locs (c j)) s ∧
   T (z.mic (F j) (c j) s)):
  T ((z.product u).mic (fun p ↦ F p.1 p.2) (fun p ↦ c p.1 p.2) s):=by
 obtain ⟨_,t⟩:=test.standards
 have h:(z.product u).Holds (fun p ↦ F p.1 p.2) (locs (fun p ↦ c p.1 p.2)) s:=
  Zoom.eventually_product.mpr (eventual.mono fun _ e ↦ e.2.1)
 have v:(z.product u).Live (fun p ↦ F p.1 p.2):=
  Zoom.eventually_product.mpr (eventual.mono fun _ e ↦ e.1)
 exact (t v h).mpr fun p hp ↦ Zoom.eventually_product.mpr
  (eventual.mono fun _ e ↦ (t e.1 e.2.1).mp e.2.2 p hp)
lemma Cell.Lam_finite {V:Cell} (h:0∉V):Lam (V:Set Plane)<⊤:=
 BSD.H.Lam_finite (Cell.eventually_notMem h)
namespace Lens
variable [Finite L] [Nonempty L] {l:Lens ι K} {F:Reel ι K L}
 {c:ι → Base} {s:L → D} {w:TestWord K D} {b a:ℝ} {P:Page} {V:Cell}
lemma Good.probe_fee
  (hF:l.Good F) (h:l.Holds F (locs c) s)
  (hv:0∉V)
  {g:Plane → ℝ} (hg:Integrable g Lam)
  (bound : ∀ᵐ q ∂Lam,0≤g q ∧
   (q∈V → (l.alg F c).DeepAt P q (b-g q) ((l.mic F c s).hear w))):
  l.Range F (Reel.attach c s (l.probe (.proj P V w) b)) 0 (∫ q,g q ∂Lam):=
 (bandKit K).property.fee hF h hv hg bound
lemma Good.probe
  (hF:l.Good F) (h:l.Holds F (locs c) s)
  (hv:0∉V)
  (lo:Deep a ((l.mic F c s).hear (.proj P V w))) (b:ℝ):
  l.Range F (Reel.attach c s (l.probe (.proj P V w) b)) 0
   (Lam.real (V:Set Plane)*max (b-a) 0):=by
 classical
 let g:=(V:Set Plane).indicator (fun _ ↦ max (b-a) 0)
 have i:Integrable g Lam:=
  (integrable_indicator_iff V.measurableSet).mpr
   (integrableOn_const (Cell.Lam_finite hv).ne)
 have e:(∫ q,g q ∂Lam)=Lam.real (V:Set Plane)*max (b-a) 0:=by
  simp [g,integral_indicator V.measurableSet]
 rw [← e]
 refine hF.probe_fee h hv i (.of_forall fun q ↦ ⟨?_,fun m ↦ .of m ?_⟩)
 · exact Set.indicator_nonneg (fun _ _ ↦ le_max_right ..) _
 · apply lo.mono
   rw [show g q=max (b-a) 0 from Set.indicator_of_mem m _]
   linarith [le_max_left (b-a) 0]
end Lens
end BSD.H
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter
namespace BSD.H
variable {ι κ K L M D E:Type}
namespace Zoom
variable [CommMonoidWithZero K]
def play (z:Zoom ι) (c:ι → Base) (s:L → D):
  Reel Temp K D →* Reel ι K L:=
 (Reel.attach c s).comp (Reel.reindex z.t)
variable (z:Zoom ι) (c:ι → Base) (s:L → D)
lemma play_def (X:Reel Temp K D):
  z.play c s X=Reel.attach c s (Reel.reindex z.t X):=
 rfl
@[simp] lemma play_apply (X:Reel Temp K D) (i:ι):
  z.play c s X i =
   Factor.map (Space.map (· + c i)) (Factor.pull s (X (z.t i))):=
 rfl
@[simp] lemma play_pull (f:D → E) (X:Reel Temp K E):
  z.play c s (Reel.pull f X)=z.play c (fun l => f (s l)) X:=by
 simp [play_def,Reel.attach_def]
@[simp] lemma play_attach (d:Temp → Base) (f:D → E) (X:Reel Temp K E):
  z.play c s (Reel.attach d f X)=z.play ((fun i => d (z.t i))+c) (fun l => f (s l)) X:=by
 simp [play_def,Reel.attach_def,Reel.pull_shift]
@[simp] lemma play_shift (d:Temp → Base) (X:Reel Temp K D):
  z.play c s (Reel.shift d X)=z.play ((fun i => d (z.t i))+c) s X:=by
 simpa using play_attach z c s d id X
lemma play_zero (X:Reel Temp K D):
  z.play 0 s X=Reel.pull s (Reel.reindex z.t X):=by
 simp [play_def]
lemma play_id (X:Reel Temp K L):
  z.play c id X=Reel.shift c (Reel.reindex z.t X):=by
 simp [play_def]
lemma play_id_zero (X:Reel Temp K L):
  z.play 0 id X=Reel.reindex z.t X:=by
 simp [play_def]
@[simp] lemma play_record (d:Temp → Base) (f:D → E):
  z.play c s (K:=K) (Reel.record (locs d) f) =
   Reel.record (locs ((fun i => d (z.t i))+c)) (fun l => f (s l)):=
 Reel.attach_record_locs s c f (fun i => d (z.t i))
@[simp] lemma play_record_zero (f:D → E):
  z.play c s (K:=K) (Reel.record 0 f)=Reel.record (locs c) (fun l => f (s l)):=
 Reel.attach_record_zero s c f
end Zoom
variable [NontriviallyNormedField K]
abbrev Gaze (K D:Type) [NontriviallyNormedField K]:=
 (A:BandAlg K) → Listener D A → Prop
namespace Gaze
lemma ext {P Q:Gaze K D}
  (h : ∀ {A:BandAlg K} (m:Listener D A),P A m ↔ Q A m):
  P=Q:=
 funext fun _ => funext fun m => propext (h m)
variable {A:BandAlg K} (m:Listener D A)
@[simp] lemma top:(⊤:Gaze K D) A m:=trivial
@[simp] lemma inf (P Q:Gaze K D):
  (P⊓Q) A m ↔ P A m∧Q A m:=Iff.rfl
@[simp] lemma iInf {I:Sort*} (P:I → Gaze K D):
  (⨅ i,P i) A m ↔ ∀ i,P i A m:=by simp
def pull (P:Gaze K D) (f:E → D):Gaze K E:=
 fun _ l => P _ (l.comp f)
@[simp] lemma pull_apply (P:Gaze K E) (f:D → E):
  P.pull f A m ↔ P A (m.comp f):=Iff.rfl
@[simp] lemma pull_id (P:Gaze K D):P.pull id=P:=rfl
@[simp] lemma pull_pull (P:Gaze K D) (f:E → D) (g:L → E):
  (P.pull f).pull g=P.pull (fun l => f (g l)):=rfl
@[simp] lemma top_pull (f:E → D):pull (K:=K) ⊤ f=⊤:=rfl
@[simp] lemma inf_pull (P Q:Gaze K D) (f:E → D):
  pull (P⊓Q) f=P.pull f⊓Q.pull f:=rfl
@[simp] lemma iInf_pull {I:Sort*} (P:I → Gaze K D) (f:E → D):
  pull (⨅ i,P i) f = ⨅ i,(P i).pull f:=by
 apply ext; simp
def Persistent (P:Gaze K D):Prop:=
 ∀ ⦃A B:BandAlg K⦄ ⦃a:Listener D A⦄ ⦃b:Listener D B⦄,
  b.Refines a → P A a → P B b
namespace Persistent
variable {P Q:Gaze K D}
lemma top:Persistent (K:=K) (D:=D) ⊤:=by
 intro _ _ _ _ _ _
 trivial
lemma inf (h:P.Persistent) (g:Q.Persistent):Persistent (P⊓Q):=
 fun _ _ _ _ r a => ⟨h r a.1,g r a.2⟩
lemma pull (h:P.Persistent) (f:E → D):(P.pull f).Persistent:=
 fun _ _ _ _ r => h (r.comp _)
lemma extend [IsUltrametricDist K] [CompleteSpace K] [Finite L] [Nonempty L]
  {z:Zoom ι} {F G:Reel ι K L} {c:ι → Base} {s:L → D}
  (h:P.Persistent) (fl:z.Live F) (gl:z.Live G)
  (sh:z.Holds F (locs c) s) (dvd : ∀ᶠ i in z.ul,F i∣G i):
  P _ (z.mic F c s) → P _ (z.mic G c s):=
 h (fl.refines_dvd gl sh dvd)
end Persistent
end Gaze
variable [IsUltrametricDist K] [CompleteSpace K]
structure Detector (P:Gaze K D) (X:Reel Temp K D):Prop where
 persistent:P.Persistent
 enforce {ι L:Type} [Finite L] [Nonempty L]
  {z:Zoom ι} {F:Reel ι K L} {c:ι → Base} {s:L → D}
  (live:z.Live F) (held:z.Holds F (locs c) s)
  (dvd : ∀ᶠ i in z.ul,z.play c s X i∣F i):
  P _ (z.mic F c s)
 safe {ι L:Type} [Finite L] [Nonempty L]
  {l:Lens ι K} {F:Reel ι K L} {c:ι → Base} {s:L → D}
  (good:l.Good F) (held:l.Holds F (locs c) s):
  l.Good (F*l.play c s X)∧l.press F≤l.press (F*l.play c s X)
 free {ι L:Type} [Finite L] [Nonempty L]
  {l:Lens ι K} {F:Reel ι K L} {c:ι → Base} {s:L → D}
  (good:l.Good F) (held:l.Holds F (locs c) s)
  (ok:P _ (l.mic F c s)):
  l.press (F*l.play c s X)≤l.press F
namespace Detector
variable {P Q:Gaze K D} {X Y:Reel Temp K D}
lemma one:Detector (K:=K) (D:=D) ⊤ 1 where
 persistent := .top
 enforce _ _ _:=trivial
 safe good _:=by simp [good]
 free _ _ _:=by simp
lemma congr (h:Detector P X)
  (e : ∀ {A:BandAlg K} (m:Listener D A),P A m ↔ Q A m):
  Detector Q X:=
 Gaze.ext e ▸ h
lemma mul (h:Detector P X) (g:Detector Q Y):
  Detector (P⊓Q) (X*Y) where
 persistent:=h.persistent.inf g.persistent
 enforce live held dvd:=by
  rw [map_mul] at dvd
  exact ⟨h.enforce live held (dvd.mono fun _ d => dvd_of_mul_right_dvd d),
   g.enforce live held (dvd.mono fun _ d => dvd_of_mul_left_dvd d)⟩
 safe good held:=by
  rw [map_mul, ← mul_assoc]
  have t:=h.safe good held
  have u:=g.safe t.1 (held.mul _)
  exact ⟨u.1,t.2.trans u.2⟩
 free good held ok:=by
  rw [map_mul, ← mul_assoc]
  have t:=(h.safe good held).1
  exact (g.free t (held.mul _) (g.persistent.extend good.live t.live held
   (.of_forall fun _ => dvd_mul_right ..) ok.2)).trans (h.free good held ok.1)
lemma pull (h:Detector P X) (f:E → D):
  Detector (P.pull f) (Reel.pull f X) where
 persistent:=h.persistent.pull f
 enforce live held dvd:=h.enforce live (held.comp f) (by simpa using dvd)
 safe good held:=by simpa using h.safe good (held.comp f)
 free good held ok:=by simpa using h.free good (held.comp f) ok
lemma prod {I:Type*} (s:Finset I) {P:I → Gaze K D} {X:I → Reel Temp K D}
  (h : ∀ i∈s,Detector (P i) (X i)):
  Detector (⨅ i∈s,P i) (∏ i∈s,X i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using one (K:=K) (D:=D)
 | insert a s ha ih =>
   simp only [Finset.forall_mem_insert] at h
   rw [Finset.prod_insert ha]
   refine (h.1.mul (ih h.2)).congr fun m => ?_
   simp only [Gaze.inf,Gaze.iInf,Finset.forall_mem_insert]
lemma prod_univ {I:Type*} [Fintype I] {P:I → Gaze K D} {X:I → Reel Temp K D}
  (h : ∀ i,Detector (P i) (X i)):
  Detector (⨅ i,P i) (∏ i,X i):=by
 simpa using prod Finset.univ fun i _ => h i
variable [Finite L] [Nonempty L]
 {l:Lens ι K} {F:Reel ι K L} {c:ι → Base} {s:L → D}
lemma good (h:Detector P X)
  (hF:l.Good F) (held:l.Holds F (locs c) s):
  l.Good (F*l.play c s X):=
 (h.safe hF held).1
lemma enforces (h:Detector P X)
  (hF:l.Good F) (held:l.Holds F (locs c) s):
  P _ (l.mic (F*l.play c s X) c s):=
 h.enforce (h.good hF held).live (held.mul _) (.of_forall fun _ => dvd_mul_left ..)
lemma press_le (h:Detector P X) (g:Detector Q Y) (le:Q≤P)
  (hF:l.Good F) (held:l.Holds F (locs c) s):
  l.press (F*l.play c s X)≤l.press (F*l.play c s Y):=by
 refine (g.safe (h.good hF held) (held.mul _)).2.trans ?_
 rw [mul_right_comm]
 exact h.free (g.good hF held) (held.mul _) (le _ _ (g.enforces hF held))
lemma press_eq (h:Detector P X) (g:Detector P Y)
  (hF:l.Good F) (held:l.Holds F (locs c) s):
  l.press (F*l.play c s X)=l.press (F*l.play c s Y):=
 (h.press_le g le_rfl hF held).antisymm (g.press_le h le_rfl hF held)
end Detector
lemma detector_record_zero (s:D → E):
  Detector (K:=K) ⊤ (Reel.record 0 s) where
 persistent := .top
 enforce _ _ _:=trivial
 safe good held:=by
  rw [Zoom.play_record_zero]
  have e:=(held.comp s).mul_record
  exact ⟨good.congr e.symm,(Lens.press_congr e.symm).le⟩
 free _ held _:=by
  rw [Zoom.play_record_zero]
  exact (Lens.press_congr (held.comp s).mul_record).le
lemma Detector.add_record {P:Gaze K D} {X:Reel Temp K D}
  (h:Detector P X) (s:D → E):
  Detector P (Reel.record 0 s*X):=by
 simpa using (detector_record_zero s).mul h
end BSD.H
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H
open NumberField MeasureTheory Filter
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K]
variable {ι L D E:Type}
abbrev jog (c:ι → Base) (x:Base):ι → Base:=fun i => x+c i
@[simp] lemma jog_apply (c:ι → Base) (x i):jog c x i=x+c i:=rfl
@[simp] lemma jog_zero (c:ι → Base):jog c 0=c:=by ext; simp
lemma zero_jog (x):jog (0:ι → Base) x=(fun _ => x):=by ext; simp
@[simp] lemma jog_jog (c:ι → Base) (x y):jog (jog c x) y=jog c (y+x):=by
 ext; simp [add_assoc]
structure Stain where
 h:Plane → ℝ
 j:Plane → ℝ
lemma Stain.ext {a₁ a₂:Stain}
  (h1:a₁.h=a₂.h) (h2:a₁.j=a₂.j):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Stain.mk.injEq]
 exact ⟨h1,h2⟩
namespace Stain
variable (x y z:Stain)
instance:Zero Stain:=⟨⟨0,0⟩⟩
def both (f:Plane → ℝ):Stain:=⟨f,f⟩
def linear (u:Base):Stain:=both (pitch u)
def branch (f:Plane → ℝ):Stain:=⟨0,f⟩
def join:Stain:=⟨fun q => max (x.h q) (y.h q),fun q => max (x.j q) (y.j q)⟩
def meet:Stain:=⟨fun q => min (x.h q) (y.h q),fun q => min (x.j q) (y.j q)⟩
def shift (u:Base):Stain:=⟨x.h+pitch u,x.j+pitch u⟩
@[simp] lemma zero_h:(0:Stain).h=0:=rfl
@[simp] lemma both_h (f):(both f).h=f:=rfl
@[simp] lemma linear_h (u):(linear u).h=pitch u:=rfl
@[simp] lemma branch_h (f):(branch f).h=0:=rfl
@[simp] lemma join_h (q):(x.join y).h q=max (x.h q) (y.h q):=rfl
@[simp] lemma meet_h (q):(x.meet y).h q=min (x.h q) (y.h q):=rfl
@[simp] lemma shift_h (u q):(x.shift u).h q=x.h q+pitch u q:=rfl
@[simp] lemma zero_j:(0:Stain).j=0:=rfl
@[simp] lemma both_j (f):(both f).j=f:=rfl
@[simp] lemma linear_j (u):(linear u).j=pitch u:=rfl
@[simp] lemma branch_j (f):(branch f).j=f:=rfl
@[simp] lemma join_j (q):(x.join y).j q=max (x.j q) (y.j q):=rfl
@[simp] lemma meet_j (q):(x.meet y).j q=min (x.j q) (y.j q):=rfl
@[simp] lemma shift_j (u q):(x.shift u).j q=x.j q+pitch u q:=rfl
@[simp] lemma linear_zero:linear 0=0:=by apply Stain.ext <;> funext q <;> simp
lemma join_comm:x.join y=y.join x:=by apply Stain.ext <;> funext q <;> simp [max_comm]
lemma join_assoc:(x.join y).join z=x.join (y.join z):=by apply Stain.ext <;> funext q <;> simp [max_assoc]
@[simp] lemma shift_zero:x.shift 0=x:=by apply Stain.ext <;> funext q <;> simp
@[simp] lemma shift_shift (u v):(x.shift u).shift v=x.shift (u+v):=by
 apply Stain.ext <;> funext q <;> simp [add_assoc]
@[simp] lemma shift_linear (u v):(linear u).shift v=linear (u+v):=by apply Stain.ext <;> funext q <;> simp
structure Fit (s:Shell p):Prop where
 ih:Integrable x.h s.μ
 ij:Integrable x.j s.μ
 le:x.h ≤ᵐ[s.μ] x.j
variable {s:Shell p} {x y}
lemma Fit.both {f} (hf:Integrable f s.μ):(both f).Fit s:=
 ⟨hf,hf,.of_forall fun _ => le_rfl⟩
lemma Fit.branch {f} (hf:Integrable f s.μ) (hf':0 ≤ᵐ[s.μ] f):
  (branch f).Fit s:=
 ⟨integrable_zero ..,hf,hf'⟩
lemma Fit.linear {u}:(linear u).Fit s := .both (s.integrable_pitch u)
lemma Fit.zero:(0:Stain).Fit s := .both (integrable_zero ..)
lemma Fit.join (hx:x.Fit s) (hy:y.Fit s):(x.join y).Fit s:=
 ⟨hx.ih.sup hy.ih,hx.ij.sup hy.ij,hx.le.mp (hy.le.mono fun _ h g => max_le_max g h)⟩
lemma Fit.shift (hx:x.Fit s) (u):(x.shift u).Fit s:=
 ⟨hx.ih.add (s.integrable_pitch u),hx.ij.add (s.integrable_pitch u),
  hx.le.mono fun _ h => add_le_add h le_rfl⟩
end Stain
structure BoxShape (p:Nat.Primes) (K:Type) [Field K] where
 shell:Shell p
 page:Page
 σ:K →+* CPlus p
 m:ℕ
namespace BoxShape
variable (a:BoxShape p K)
structure Width (M:ℕ):Prop where
 pos:0<M
 dvd:p.val^a.m∣M
def γ (M:ℕ):ℝ:=Module.finrank ℚ K * Real.log M/Real.log p-a.m
def area (M:ℕ) (x:Stain):ℝ:=
 ∫ q,(a.γ M*x.h q+a.m*x.j q) ∂a.shell.μ
def diff (M:ℕ) (x y:Stain):ℝ:=
 ∫ q,(a.γ M*max (y.h q-x.h q) 0+a.m*max (y.j q-x.j q) 0) ∂a.shell.μ
end BoxShape
def BandAlg.GFull (A:BandAlg (CPlus p)) (P:Page) (q:Plane)
  (h:ℝ) (w:Twist (Font p A) K):Prop:=
 ∀ ⦃ι:Type⦄ (b:Module.Basis ι ℤ (𝓞 K)) (i:ι) (k:ℕ),
  A.GDepth P q k h (Twist.coeff b i w)
namespace BoxShape
variable (a:BoxShape p K)
structure Clear {A:BandAlg (CPlus p)} (q:Plane) (h j:ℝ)
  (w:Twist (Font p A) K):Prop where
 full:A.GFull a.page q h w
 tint:A.GTint a.page q 0 a.σ a.m j w
def Reads {A:BandAlg (CPlus p)} (w:Twist (Font p A) K)
  (u:Base) (x:Stain):Prop:=
 ∀ᵐ q ∂a.shell.μ,a.Clear q (x.h q-pitch u q) (x.j q-pitch u q) w
def gaze (z:D → 𝓞 K) (f:Plane → ℝ):Gaze (CPlus p) D:=
 fun A l => ∀ᵐ q ∂a.shell.μ,A.GTint a.page q 0 a.σ a.m (f q) (l.readK z)
end BoxShape
structure Zoom.Bounds [Finite L] [Nonempty L] (Z:Zoom ι) (F:Reel ι (CPlus p) L)
  (c:ι → Base) (s:L → 𝓞 K) (a:BoxShape p K) (x:Stain):Prop where
 live:Z.Live F
 somewhere : ∃ u:Base,Z.Holds F (locs (jog c u)) s
 read {u:Base} (h:Z.Holds F (locs (jog c u)) s):
  a.Reads ((Z.eval F (jog c u)).readK s) u x
structure BoxOp (a:BoxShape p K) (z:D → 𝓞 K) (X:Reel Temp (CPlus p) D)
  (u:Base) (x:Stain):Prop where
 injective:Function.Injective z
 fit:x.Fit a.shell
 floor:pitch u ≤ᵐ[a.shell.μ] x.h
 held (t:Temp):(X t).Holds u.place id
 enforce {ι L:Type} [Finite L] [Nonempty L]
  {Z:Zoom ι} {F:Reel ι (CPlus p) L} {c:ι → Base} {s:L → D}
  (live:Z.Live F) (dvd : ∀ᶠ i in Z.ul,Z.play c s X i∣F i):
  Z.Bounds F c (fun l => z (s l)) a x
 safe {ι L:Type} [Finite L] [Nonempty L]
  {l:Lens ι (CPlus p)} {F:Reel ι (CPlus p) L} {c:ι → Base} {s:L → D}
  {v:Base} (h:l.Good F) (held:l.Holds F (locs (jog c v)) s):
  l.Good (F*l.play c s X)∧0≤l.inc F (l.play c s X)
 fee {ι L:Type} [Finite L] [Nonempty L]
  {l:Lens ι (CPlus p)} {F:Reel ι (CPlus p) L} {c:ι → Base} {s:L → D}
  {y:Stain} (h:l.Good F)
  (old:l.Bounds F c (fun i => z (s i)) a y) (fy:y.Fit a.shell)
  {M:ℕ} (hM:a.Width M) {I:Type} {b:Module.Basis I ℤ (𝓞 K)}
  (cube : ∀ i,InCube b M (z (s i))):
  l.inc F (l.play c s X)≤a.diff M y x
namespace BoxShape
variable (a:BoxShape p K) (M:ℕ) (x y z:Stain)
lemma gamma_add:a.γ M+a.m=Module.finrank ℚ K * Real.log M/Real.log p:=
 sub_add_cancel ..
variable {x y}
lemma integrable_area (hx:x.Fit a.shell):
  Integrable (fun q => a.γ M*x.h q+a.m*x.j q) a.shell.μ:=
 (hx.ih.const_mul _).add (hx.ij.const_mul _)
lemma integrable_diff (hx:x.Fit a.shell) (hy:y.Fit a.shell):
  Integrable (fun q => a.γ M*max (y.h q-x.h q) 0 +
   a.m*max (y.j q-x.j q) 0) a.shell.μ:=
 (((hy.ih.sub hx.ih).sup (integrable_zero ..)).const_mul _).add
  (((hy.ij.sub hx.ij).sup (integrable_zero ..)).const_mul _)
lemma area_linear (u:Base):a.area M (.linear u)=0:=by
 simp [area, ← add_mul,integral_const_mul,Shell.integral_pitch]
lemma area_pair (u v:Base):
  a.area M ((Stain.linear u).join (.linear v)) =
   dist u v*(Module.finrank ℚ K * Real.log M):=by
 have hp:Real.log p≠0:=(Real.log_pos (by exact_mod_cast p.property.one_lt)).ne'
 simp only [area,Stain.join_h,Stain.join_j,Stain.linear_h,Stain.linear_j,
  ← add_mul,gamma_add,integral_const_mul,Shell.integral_max_pitch]
 field_simp
lemma diff_eq (hx:x.Fit a.shell) (hy:y.Fit a.shell):
  a.diff M x y=a.area M (x.join y)-a.area M x:=by
 rw [diff,area,area, ← integral_sub (a.integrable_area M (hx.join hy))
  (a.integrable_area M hx)]
 congr 1; ext q
 have alg (r s:ℝ):max (s-r) 0=max r s-r:=by
  rw [← max_sub_sub_right,sub_self,max_comm]
 simp only [Stain.join_h,Stain.join_j,alg]
 ring
lemma diff_eq_of_le (hx:x.Fit a.shell) (hy:y.Fit a.shell)
  (h:x.h ≤ᵐ[a.shell.μ] y.h) (j:x.j ≤ᵐ[a.shell.μ] y.j):
  a.diff M x y=a.area M y-a.area M x:=by
 rw [diff_eq a M hx hy]
 congr 1; apply integral_congr_ae
 filter_upwards [h,j] with q h j
 simp [max_eq_right h,max_eq_right j]
lemma diff_shift (x y:Stain) (u:Base):
  a.diff M (x.shift u) (y.shift u)=a.diff M x y:=by
 simp [diff]
variable {a M}
lemma Width.gamma_nonneg (hw:a.Width M):0≤a.γ M:=by
 have hp:(0:ℝ)<p:=by exact_mod_cast p.property.pos
 have hlog:=Real.log_pos (show (1:ℝ)<p by exact_mod_cast p.property.one_lt)
 have hpM:(p:ℝ)^a.m≤M:=by exact_mod_cast Nat.le_of_dvd hw.pos hw.dvd
 have hd:(1:ℝ)≤Module.finrank ℚ K:=by
  exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
 rw [γ,sub_nonneg,le_div_iff₀ hlog]
 refine le_trans ?_ (le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast hw.pos)) hd)
 rw [← Real.log_pow]
 exact Real.log_le_log (pow_pos hp _) hpM
end BoxShape
open scoped Topology
lemma dist_jog (c:ι → Base) (u v:Base) (i):
  dist (locs (jog c u) i) (locs (jog c v) i)=dist u v:=by
 have e:Isometry Base.place:=Space.isometry_ofBase
 simp [e.dist_eq]
variable {c:ι → Base} {v:Base} [Finite L] {s:L → D} in
lemma Lens.Good.record_safe {R:Type} [NormedField R] {l:Lens ι R} {F:Reel ι R L}
  (h:l.Good F) (hs:l.Holds F (locs (jog c v)) s) (u):
  l.Good (F*Reel.record (locs (jog c u)) s) ∧
   0≤l.inc F (Reel.record (locs (jog c u)) s):=
 have r:=h.record_range hs (.of_forall fun i => (dist_jog c v u i).le)
 ⟨r.1,r.2⟩
lemma Shell.exists_opposites (s:Shell p):
  ∃ d:ℕ → Base, ∀ q∈s.region,
   Tendsto (fun n => max (pitch (d n) q) (pitch (-d n) q)) atTop atTop:=by
 refine ⟨fun n => (n:ℝ)•s.axis.val,fun q hq => ?_⟩
 simpa [← abs_eq_max_neg,abs_mul] using
  (tendsto_natCast_atTop_atTop.atTop_mul_const
   (s.pos.trans hq.1:0 < |horizontal s.axis q|))
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H
open MeasureTheory
variable {ι I K L D:Type} [Fintype I]
namespace Zoom
section
variable [Field K]
def mask (z:Zoom ι) (c:ι → Base) (P:Page) (M:Mask Plane I)
  (x:L → K):Reel ι K L:=
 fun i ↦ M.fac (z.t i) (fun v ↦ P.place (v+(c i).plane)) x
variable (z:Zoom ι) (c:ι → Base) (P:Page) (M:Mask Plane I) (x:L → K)
@[simp] lemma mask_apply (i):
  z.mask c P M x i=M.fac (z.t i) (fun v ↦ P.place (v+(c i).plane)) x:=rfl
@[simp] lemma pull_mask (r:D → L):
  Reel.pull r (z.mask c P M x)=z.mask c P M (fun d ↦ x (r d)):=
 funext fun _ ↦ Mask.pull_fac ..
@[simp] lemma shift_mask (d):
  Reel.shift d (z.mask c P M x)=z.mask (c+d) P M x:=by
 ext; simp only [Reel.shift_apply,mask_apply,Mask.map_fac,Pi.add_apply,map_add,
  ← add_assoc,P.place_add_ofBase]
@[simp] lemma attach_mask (d) (r:D → L):
  Reel.attach d r (z.mask c P M x)=z.mask (c+d) P M (fun k ↦ x (r k)):=by
 simp [Reel.attach_def]
end
end Zoom
variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
 [Finite L] [Nonempty L] {F:Reel ι K L} {c:ι → Base}
 {P:Page} {U:Cell} {M:Mask Plane I} {x:L → K} {b:ℝ}
namespace Zoom
variable {z:Zoom ι}
lemma Live.force_mask_var {μ:ι → Mask Plane I}
  (v:z.Live F) (h:z.Holds F (locs c) x)
  (proper : ∀ᶠ i in z.ul,(μ i).Proper)
  (dvd : ∀ᶠ i in z.ul,z.mask c P (μ i) x i∣F i)
  (bound : ∀ᶠ i in z.ul, ∀ q∈U,b≤(μ i).profile q):
  Deep b ((z.alg F c).pr.proj P U (z.eval F c x)):=by
 exact (let _:=proper
  (BN.unlocked _ (BN.released K) z F).mask_force v h
   (dvd.mono fun i d => by rw [Reel.pull_apply,BN.Masking.obs,Mask.pull_fac]; exact d) bound)
lemma Live.force_mask
  (v:z.Live F) (h:z.Holds F (locs c) x) (proper:M.Proper)
  (dvd : ∀ᶠ i in z.ul,z.mask c P M x i∣F i)
  (bound : ∀ q∈U,b≤M.profile q):
  Deep b ((z.alg F c).pr.proj P U (z.eval F c x)):=
 v.force_mask_var h (.of_forall fun _ ↦ proper) dvd (.of_forall fun _ ↦ bound)
end Zoom
open scoped RealInnerProductSpace
lemma Cell.separate {x y:Plane} (e:x≠y):
  ∃ U V:Cell,x∈U∧y∈V∧Disjoint U V:=by
 have lt:⟪y-x,x⟫<⟪y-x,y⟫:=by
  rw [← sub_pos, ← inner_sub_right,real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e.symm))
 obtain ⟨b,xby,hb⟩:=(Set.Ioo_infinite lt).exists_notMem_finset ({0}:Finset ℝ)
 have n:b≠0:=by simpa using hb
 exact ⟨_,_,(Cell.mem_cut n).mpr xby.1,
  (Cell.mem_cut (neg_ne_zero.mpr n)).mpr (by rw [inner_neg_left]; exact neg_lt_neg xby.2),
  Cell.disjoint_cut _ n⟩
lemma Cell.exists_mem_subset {x:Plane} {s:Set Plane} (h:s∈𝓝 x):
  ∃ U:Cell,x∈U∧(U:Set Plane)⊆s:=by
 obtain ⟨r,hr,hb⟩:=Metric.mem_nhds_iff.mp h
 have sep (y:Metric.sphere x r):x≠y.val:=
  (dist_pos.mp (hr.trans_eq (Metric.mem_sphere.mp y.property).symm)).symm
 choose U V hx hy dis using fun y ↦ Cell.separate (sep y)
 obtain ⟨t,cover⟩:=(isCompact_sphere x r).elim_finite_subcover
  (fun y ↦ (V y:Set Plane)) (fun y ↦ (V y).isOpen)
  (fun y m ↦ Set.mem_iUnion.mpr ⟨⟨y,m⟩,hy ⟨y,m⟩⟩)
 have m:=(Cell.mem_finset_inf t U).mpr (fun y _ ↦ hx y)
 refine ⟨_,m,fun y n ↦ hb ?_⟩
 by_contra h
 have le:r≤dist y x:=not_lt.mp h
 obtain ⟨z,mz,e⟩:=(t.inf U).convex.isPreconnected.intermediate_value m n
  (f:=fun w ↦ dist w x) (by fun_prop) ⟨by simpa using hr.le,le⟩
 obtain ⟨i,mi,v⟩:=Set.mem_iUnion₂.mp (cover e)
 exact Cell.disjoint_iff.mp (dis i) ((Cell.mem_finset_inf t U).mp mz i mi) v
lemma Zoom.Live.deepAt_mask {z:Zoom ι}
  (v:z.Live F) (h:z.Holds F (locs c) x) (proper:M.Proper)
  (dvd : ∀ᶠ i in z.ul,z.mask c P M x i∣F i)
  (q:Plane):
  (z.alg F c).DeepAt P q (M.profile q) (z.eval F c x):=by
 intro a lt
 obtain ⟨V,m,e⟩:=Cell.exists_mem_subset
  ((M.continuous_profile.tendsto q) (le_mem_nhds lt))
 exact ⟨_,m,v.force_mask h proper dvd (fun _ n ↦ e n)⟩
namespace Lens
variable {l:Lens ι K}
lemma Good.mask_fee
  (hF:l.Good F) (h:l.Holds F (locs c) x)
  (deep : ∀ i,Deep b (x i))
  (proper:M.Proper)
  (finite:Integrable (fun q ↦ max (M.profile q-b) 0) Lam)
  {g:Plane → ℝ} (hg:Integrable g Lam)
  (bound : ∀ᵐ q ∂Lam,0≤g q ∧
   (l.alg F c).DeepAt P q (M.profile q-g q) (l.eval F c x)):
  l.Range F (l.mask c P M x) 0 (∫ q,g q ∂Lam):=by
 exact (by
  have e:l.mask c P M x=Reel.pull x (BN.Masking.obs l.toZoom c P fun _ => M):=
   funext fun i => (Mask.pull_fac _ _ _ id _).symm
  rw [e]
  exact (BN.unlocked _ (BN.released K) _ _).mask_range hF h deep proper finite hg bound)
lemma Good.mask
  (hF:l.Good F) (h:l.Holds F (locs c) x)
  (deep : ∀ i,Deep b (x i))
  (proper:M.Proper)
  (finite:Integrable (fun q ↦ max (M.profile q-b) 0) Lam)
  (P:Page):
  l.Range F (l.mask c P M x) 0 (∫ q,max (M.profile q-b) 0 ∂Lam):=by
 refine hF.mask_fee h deep proper finite finite (.of_forall fun q ↦ ⟨le_max_right ..,
  .of_deep (((l.eval F c).deep deep).mono ?_)⟩)
 linarith [le_max_left (M.profile q-b) 0]
lemma Good.mask_free
  (hF:l.Good F) (h:l.Holds F (locs c) x)
  (deep : ∀ i,Deep b (x i))
  (proper:M.Proper)
  (finite:Integrable (fun q ↦ max (M.profile q-b) 0) Lam)
  (bound : ∀ᵐ q ∂Lam,(l.alg F c).DeepAt P q (M.profile q) (l.eval F c x)):
  l.Range F (l.mask c P M x) 0 0:=by
 simpa using hF.mask_fee (P:=P) h deep proper finite (g:=fun _ ↦ 0)
  (by simp) (by simpa using bound)
end Lens
lemma Mask.integrable_excess {C:ℝ} (h:M.profile 0<b)
  (bdd : ∀ q,M.profile q≤C):
  Integrable (fun q ↦ max (M.profile q-b) 0) Lam:=by
 let s:={q | b<M.profile q}
 have i:Integrable (s.indicator (fun _ ↦ max (C-b) 0)) Lam:=by
  have f:Lam s<⊤:=
   Lam_finite (mem_of_superset ((M.continuous_profile.tendsto _) (ge_mem_nhds h))
    fun q m ↦ not_lt.mpr (show M.profile q≤b from m))
  exact (integrable_indicator_iff
   (measurableSet_lt measurable_const M.continuous_profile.measurable)).mpr
   (integrableOn_const f.ne)
 refine i.mono' ((M.continuous_profile.sub continuous_const).max continuous_const).aestronglyMeasurable
  (.of_forall fun q ↦ ?_)
 rw [Real.norm_of_nonneg (le_max_right ..)]
 by_cases m:q∈s
 · rw [Set.indicator_of_mem m]
   exact max_le_max (sub_le_sub_right (bdd q) _) le_rfl
 · rw [Set.indicator_of_notMem m,max_le_iff]
   exact ⟨sub_nonpos.mpr (not_lt.mp m),le_rfl⟩
omit [Fintype I] in
private lemma mask_id (μ:Mask Plane I):
  μ.map (Pair.mapX id)=μ:=by
 have e (c:Clause Plane):c.map (Pair.mapX id)=c:=by
  rw [show (@Pair.mapX Plane Plane id)=id from rfl]
  cases c
  simp [Clause.map]
 exact Mask.ext (e _) (funext fun _ ↦ e _)
omit [IsUltrametricDist K] [CompleteSpace K] [Finite L] [Nonempty L] in
lemma Zoom.Interp.mask (z:Zoom ι) (c:ι → Base) (P:Page) (x:L → K)
  {r:ℝ} {A B C:Mask Plane I}
  (hA:A.Proper) (hB:B.Proper) (hC:C.Proper)
  (hi:Mask.Interp r A B C)
  (hc : ∀ j q,(C.clause j).profile q =
   (1-r)*(A.clause j).profile q+r*(B.clause j).profile q)
  (hp : ∀ q,C.profile q=(1-r)*A.profile q+r*B.profile q):
  z.Interp r (z.mask c P A x) (z.mask c P B x) (z.mask c P C x):=by
 refine .of_forall fun i ↦ ?_
 have hb:=Mask.interp_base (z.t i) hA hB hC (by positivity) hc hp
 have e:=Mask.fac_interp (z.t i) x (f:=id) (g:=id) (h:=id)
  (by simpa only [mask_id] using hi) hb
 have g:Isometry fun v:Plane ↦ P.place (v+(c i).plane):=
  P.isometry.comp (isometry_add_right _)
 simpa only [Zoom.mask_apply,Mask.map_fac,id_eq] using e.isometry g
end BSD.H
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace BSD.H.Blot
abbrev Spin:=Base ≃ₗᵢ[ℝ] Base
structure Form where
 I:Type
 [fin:Fintype I]
 a:Option I → Pair Base
 neg:(a none).2<0
 f:Plane → ℝ
 profile:IsProfile f
 le (q i) : f q ≤ max 0 ((a i).eval q.fst)
 eq (q) : ∃ i,f q=max 0 ((a i).eval q.fst)
noncomputable instance projection2429L39p1:BsdAux.TypeOf (@Form.fin) := @Form.fin
lemma form {f} (h:IsProfile f) : ∃ F:Form,f=F.f:=by
 obtain ⟨g,⟨s,hs,lo,has⟩,neg,e⟩:=h.1
 obtain ⟨a,ha,eq⟩:=has 0
 let d:Option s → Pair Base:=(Option.elim · a Subtype.val)
 have:=hs.fintype
 refine ⟨⟨s,d,?_,f,h,?_,?_⟩,rfl⟩
 · change a.2<0
   simpa [eq] using neg
 · intro q i
   rw [e]
   refine max_le_max le_rfl (lo q _ ?_)
   cases i with
   | none => exact ha
   | some i => exact i.property
 · intro q
   obtain ⟨b,hb,eq⟩:=has q
   exact ⟨some ⟨b,hb⟩,(e q).trans (congrArg _ eq)⟩
namespace Form
variable (F:Form) (R:Spin)
def foot:Set Base:=insert 0 (Set.range fun i => (F.a i).1)
lemma finite:F.foot.Finite:=(Set.finite_range _).insert _
def target:Plane → ℝ:=fun q => F.f (Span.map R.symm.toLinearIsometry q)
def offset (i:Option F.I):Base:=R (F.a i).1
lemma isProfile:IsProfile (F.target R):=F.profile.rotate _
lemma target_le (q i):
  F.target R q ≤ max 0 (⟪(F.offset R i).plane, q⟫ + (F.a i).2) := by
 rw [← inner_adj,adj_plane]
 simpa [Pair.eval,target,offset,R.inner_map_eq_flip] using
  F.le (Span.map R.symm.toLinearIsometry q) i
lemma target_eq (q:Plane):
  ∃ i,F.target R q=max 0 (⟪(F.offset R i).plane,q⟫+(F.a i).2):=by
 obtain ⟨i,h⟩:=F.eq (Span.map R.symm.toLinearIsometry q)
 use i
 rw [← inner_adj,adj_plane]
 simpa [Pair.eval,target,offset,R.inner_map_eq_flip] using h
def stretch (w:ℝ) (q:Plane):ℝ:=w*F.target R (w⁻¹•q)
lemma measurable (w):Measurable (F.stretch R w):=
 (continuous_const.mul ((F.isProfile R).continuous.comp (by fun_prop))).measurable
lemma nonneg {w} (pos:0<w) (q):0≤F.stretch R w q:=
 mul_nonneg pos.le ((F.isProfile R).nonneg _)
lemma integrable {w} (pos:0<w):Integrable (F.stretch R w) Lam:=by
 obtain ⟨b,h⟩:=(F.isProfile R).bounded
 let s:=Function.support (F.stretch R w)
 have ht:Tendsto (fun q:Plane => w⁻¹•q) (𝓝 0) (𝓝 0):=by
  simpa using (continuous_const_smul (T:=Plane) w⁻¹).tendsto 0
 have away:sᶜ∈𝓝 0:=by
  filter_upwards [ht.eventually (F.isProfile R).away] with q hq
  simp [s,stretch,hq]
 have:Integrable (s.indicator (fun _ => w*b)) Lam:=
  (integrable_indicator_iff (measurableSet_support (F.measurable R w))).mpr
   (integrableOn_const (Lam_finite away).ne)
 refine this.mono' (F.measurable R w).aestronglyMeasurable (.of_forall fun q => ?_)
 rw [Real.norm_of_nonneg (F.nonneg R pos q)]
 by_cases hq:q∈s
 · rw [Set.indicator_of_mem hq]
   exact mul_le_mul_of_nonneg_left (h _) pos.le
 · rw [Set.indicator_of_notMem hq]
   exact le_of_eq (not_not.mp hq)
variable (w:ℝ) (t:Temp)
def tweak (t:Temp) (r:ℝ):ℝ:=
 if r=0 then -(t:ℝ)⁻¹ else r
lemma tweak_ne (r):tweak t r≠0:=by
 unfold tweak
 split
 · exact neg_ne_zero.mpr (by positivity)
 · assumption
lemma tweak_le (r):tweak t r≤r:=by
 unfold tweak
 split
 · subst r; exact neg_nonpos.mpr (by positivity)
 · exact le_rfl
lemma tweak_lim {ι:Type} (z:Zoom ι) (r):
  Tendsto (fun i => tweak (z.t i) r) z.ul (𝓝 r):=by
 by_cases h:r=0
 · subst r; simpa [tweak] using (tendsto_inv_atTop_zero.comp z.grow).neg
 · simp [tweak,h]
def edge (i:Option F.I):Pair Base:=((F.a i).1,tweak t (w*(F.a i).2))
def ink:Mask Base F.I:=
 ⟨.single (F.edge w t none),fun i =>
  let e:=F.edge w t (some i)
  ⟨if 0<e.2 then e else 0,[e,0]⟩⟩
lemma pairs (i p):
  p∈((F.ink w t).clause i).pairs ↔ p=F.edge w t i∨(i≠none∧p=0):=by
 cases i with
 | none => simp [ink]
 | some i =>
   simp only [ink,Mask.clause_some]
   split <;> simp
   tauto
lemma inside {i p} (h:p∈((F.ink w t).clause i).pairs):p.1∈F.foot:=by
 rcases (F.pairs ..).mp h with rfl|⟨_,rfl⟩
 · exact .inr ⟨i,rfl⟩
 · exact .inl rfl
def castMask:Mask Plane F.I:=
 (F.ink w t).map (Pair.mapX (Base.plane.comp R.toLinearIsometry))
variable {w}
lemma proper (pos:0<w):(F.ink w t).Proper:=by
 constructor
 · intro i
   have ne:(F.edge w t (some i)).2≠0:=tweak_ne _ _
   simp only [ink]
   split
   · simp only [Clause.Proper,List.mem_cons,List.not_mem_nil,or_false]
     rintro _ (rfl|rfl)
     · exact .inr rfl
     · exact .inl (by assumption)
   · simp only [Clause.Proper,List.mem_cons,List.not_mem_nil,or_false]
     rintro _ (rfl|rfl)
     · exact .inl (ne.lt_of_le (not_lt.mp ‹_›))
     · exact .inr rfl
 · intro i
   have neg:(F.edge w t none).2<0:=
    (tweak_le ..).trans_lt (mul_neg_of_pos_of_neg pos F.neg)
   simp only [ink,Clause.single_pairs,List.mem_singleton]
   rintro _ rfl
   split
   · exact .inl (neg.trans ‹_›)
   · exact .inl neg
lemma cast_proper (pos:0<w):(F.castMask R w t).Proper:=
 (F.proper t pos).mapX _
lemma cast_base (pos:0<w):
  (F.castMask R w t).base t=(F.ink w t).base t:=
 Mask.base_mapX _ _ _ (F.proper t pos) (by positivity)
lemma cast_profile (pos:0<w) (q):
  (F.castMask R w t).profile q≤F.stretch R w q:=by
 obtain ⟨i,h⟩:=F.target_eq R (w⁻¹•q)
 refine (Mask.le_clause _ q i).trans ((Clause.profile_le ..).mpr ?_)
 rw [castMask,Mask.map_clause,Clause.map_pairs]
 intro _ hp'
 obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hp'
 rcases (F.pairs ..).mp hp with rfl|⟨_,rfl⟩
 · rw [stretch,h,real_inner_smul_right]
   refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) pos.le)
   rw [mul_add,mul_inv_cancel_left₀ pos.ne']
   exact add_le_add le_rfl (tweak_le ..)
 · simpa [Pair.eval] using F.nonneg R pos q
end Form
end BSD.H.Blot
namespace BSD.H.Blot
open BN BN.World
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι} {v:View K z} {D:Type}
structure Venue (v:View K z) (D:Type) where
 c:ι → Base
 r:Feed v D
 vocal:Vocal c r
namespace Venue
variable (e:Venue v D)
def plug (R:Spin):Plug v D:=
 ⟨e.r,fun i => shift (e.c i)∘Space.map R,
  fun _ => (shift_iso _).injective.comp (Space.isometry_map R.isometry).injective,0⟩
@[simp]
lemma plug_row (R:Spin) (i u):((e.plug R).row i u).2=u.2:=zero_add _
lemma plug_base (R:Spin) (i x):
  (e.plug R).f i (Base.place x)=Base.place (e.c i+R x):=by
 rw [add_comm]; rfl
def emit (w:World v):(D → K) →ₐ[K] BN.bounded w e.c:=
 (beam e.r).codRestrict _ fun _ => e.vocal.air.mono bot_le _
variable {w:World v}
def speaker (T:Theater w):Listener D (T.band e.c):=
 ⟨(T.eval e.c).comp (e.emit w),fun h =>
  T.deep (((e.vocal.cheap h).val).mono bot_le)⟩
lemma deep_iff (T:Theater w) (t b):
  Deep b ((e.speaker T).hear t) ↔ Pin w e.c e.r t b:=by
 refine (T.deep_iff e.c (e.emit w) t b).trans ?_
 exact ⟨fun h s l x => h s x l,fun h s x l => h s l x⟩
def Already (Q:Gaze K D):Prop:=
 ∀ (w:World v) (T:Theater w),Q _ (e.speaker T)
end Venue
def spun (R:Spin) (a:Archive K D):Reel Temp K D:=
 Reel.map (fun _ => Space.map R) a.factor
def placed (z:Zoom ι) (c:ι → Base) (R:Spin) (a:Archive K D):Reel ι K D:=
 z.play c id (spun R a)
lemma play {L:Type} (z:Zoom ι) (c:ι → Base) (s:L → D) (R:Spin) (a:Archive K D):
  z.play c s (spun R a)=Reel.pull s (placed z c R a):=by
 ext; simp [placed,Factor.pull_map]
lemma Venue.mount (e:Venue v D) (R:Spin) (a:Archive K D):
  (account (a.mount (e.plug R))).Logs (bg v*pull e.r (placed z e.c R a)) (a.base z):=by
 refine .of_forall fun i => ?_
 change (v.s i).bg*(a.mount _).factor i =
  (v.s i).bg*Factor.pull (e.r i) (placed _ _ _ _ i)*_
 rw [a.factor_mount,mul_assoc]
 simp [placed,spun,Factor.pull_map]
 rfl
structure Rate (w r:World v) (b:ι → ℝ) (fee:ℝ) (discount:Prop):Prop where
 bill:Bill w r b
 toll (s:w.Sound):Toll w r b fee
 free (s:w.Sound) (d:discount):Toll w r b 0
namespace Rate
variable {w r s:World v} {b c:ι → ℝ} {f g:ℝ} {D:Prop}
lemma empty:Rate w ⊥ 0 0 D:=
 ⟨.free _ _,fun _ => .of_le bot_le,fun _ _ => .of_le bot_le⟩
lemma step (h:Rate ⊥ w b f D) (k:Rate w r c g D):
  Rate ⊥ (r ++ w) (c+b) (g+f) D:=by
 rw [← append_bot w] at k
 exact ⟨k.bill.before h.bill,
  fun s => (k.toll ((h.toll s).sound s)).before (h.toll s),
  fun s d => (k.free ((h.toll s).sound s) d).both_free (h.free s d)⟩
end Rate
structure Plot (Q S:Gaze K D) (R:Spin) (a:Archive K D) (fee:ℝ)
  (e:Venue v D):Prop where
 rate:Rate ⊥ (a.mount (e.plug R)) (a.base z) fee (e.Already Q)
 show_test (T:Theater (a.mount (e.plug R))):S _ (e.speaker T)
variable {L:Type} [Finite L] {F:Reel ι K L} {c:ι → Base} {s:L → D}
def booth (τ:Trial z F) (held:z.Holds F (locs c) s):Venue τ.v D:=
 ⟨c,_,τ.vocal held⟩
variable [IsUltrametricDist K] [CompleteSpace K]
lemma booth_refines [Nonempty L] (τ:Trial z F) (live:z.Live F)
  (held:z.Holds F (locs c) s) {w:World τ.v} (T:Theater w):
  ((booth τ held).speaker T).Refines (z.mic F c s):=by
 intro t b h
 rw [Venue.deep_iff]
 intro r _ x render
 exact ((unlocked _ (released K) z F).word live held t).mp h τ r x render
lemma detector {Q S:Gaze K D} (persist:Q.Persistent)
  (close:ClosedTest (fun l => S _ l)) (imp:S≤Q)
  {a:Archive K D} {R:Spin} (fee:ℝ)
  (h : ∀ {ι:Type} {z:Zoom ι} {v:View K z} (e:Venue v D),Plot Q S R a fee e):
  Detector Q (spun R a) where
 persistent:=persist
 enforce {ι L} _ _ {z F c s} live held dvd:=by
  refine imp _ _ (close _ fun t b entails => ?_)
  rw [play] at dvd
  refine (unlocked _ (released K) z F).force live held dvd ?_
  intro v r ok
  let e:Venue v D:=⟨c,r,ok⟩
  refine ⟨_,_,e.mount R a,fun sound => ?_⟩
  obtain ⟨T⟩:=sound.theater
  exact (e.deep_iff T ..).mp (entails _ ((h e).show_test T))
 safe {ι L} _ _ {l F c s} good held:=by
  have:l.Range F (l.play c s (spun R a)) 0 fee:=by
   rw [play]
   refine range_offer good (fun τ sound => ?_)
   let e:=booth τ held
   exact ⟨_,_,e.mount R a,(h e).rate.bill,(h e).rate.toll sound⟩
  exact ⟨this.good,sub_nonneg.mp this.lo⟩
 free {ι L} _ _ {l F c s} good held ok:=by
  have:l.Range F (l.play c s (spun R a)) 0 0:=by
   rw [play]
   refine range_offer good (fun τ sound => ?_)
   let e:=booth τ held
   refine ⟨_,_,e.mount R a,(h e).rate.bill,(h e).rate.free sound (fun _ T => ?_)⟩
   exact persist (booth_refines τ good.live held T) ok
  exact sub_nonpos.mp this.hi
end BSD.H.Blot
namespace BSD.H.Blot
open BN BN.World
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι} {v:View K z} {D:Type}
def baseWire:(D → K) →+* Wire K D:=
 RingHom.pi fun _ => Signal.C
def Frame (F:Form) (N:ℕ):Set Row:=
 {r | (loc r).1∈Base.place '' F.foot∧r.2<N}
def cabinet (F:Form) (N:ℕ):Subring (Wire K D) :=
 { carrier:={x | ∀ t,Signal.vars (x t)⊆Frame F N}
 , add_mem' h k t:=(Signal.vars_add ..).trans (Set.union_subset (h t) (k t))
 , mul_mem' h k t:=(Signal.vars_mul ..).trans (Set.union_subset (h t) (k t))
 , neg_mem' h t:=by simpa using h t
 , zero_mem' t:=by simp
 , one_mem' t:=by rw [Pi.one_apply,← map_one Signal.C,Signal.vars_C]; simp }
structure InBox (F:Form) (N:ℕ) (a:Archive K D):Prop where
 vars (t):Bose.vars (a.t t)⊆Frame F N
 taps (t) : ∀ x∈a.t t,x.2.1∈Base.place '' F.foot
variable {F:Form} {M N:ℕ}
lemma frame_mono (h:N≤M):Frame F N⊆Frame F M:=
 fun _ k => ⟨k.1,k.2.trans_le h⟩
lemma cabinet_mono (h:N≤M):
  cabinet (K:=K) (D:=D) F N≤cabinet F M:=
 fun _ k t => (k t).trans (frame_mono h)
lemma baseWire_mem (x:D → K):baseWire x∈cabinet F N:=by
 intro t
 change (Signal.C x).vars⊆_
 simp
lemma cabinet_low {x:Wire K D} (h:x∈cabinet F N) (e:Venue v D) (R):
  Low (fun _ => N) ((e.plug R).play x):=by
 intro i r hr
 obtain ⟨s,hs,rfl⟩:=Signal.vars_rename _ _ hr
 simpa using (h _ (Signal.vars_pull _ _ hs)).2
namespace InBox
variable {a b:Archive K D}
lemma empty:InBox F N (.empty:Archive K D):=
 ⟨by simp [Archive.empty],by simp [Archive.empty]⟩
lemma mono (h:InBox F N a) (l:N≤M):InBox F M a:=
 ⟨fun t => (h.vars t).trans (frame_mono l),h.taps⟩
lemma append (h:InBox F N a) (k:InBox F N b):InBox F N (a ++ b) where
 vars t:=by
  change Bose.vars (a.t t ++ b.t t)⊆_
  rw [Bose.vars_append]
  exact Set.union_subset (h.vars t) (k.vars t)
 taps t x hx:=(List.mem_append.mp hx).elim (h.taps t x) (k.taps t x)
lemma on (h:InBox F N a) (t):(a.factor t).On (Base.place '' F.foot):=
 (Bose.fac_on _ _ (fun _ hr => (h.vars _ hr).1) (h.taps t)).mul (Factor.on_cash _)
lemma trim (h:InBox F N a) (e:Venue v D) (R):
  Trim (fun _ => N) (a.mount (e.plug R)):=by
 intro i r hr
 obtain ⟨s,hs,rfl⟩:=Bose.vars_rename _ _ hr
 rw [Bose.vars_move] at hs
 simpa using (h.vars _ (Bose.vars_pull _ _ hs)).2
end InBox
def centerRing (e:Venue v D) (w:World v):Subring (Run v) :=
 { carrier:={x | Cheap w (locs e.c) 0 x}
 , zero_mem':=Cheap.zero
 , one_mem':=Cheap.one
 , add_mem':=Cheap.add
 , neg_mem':=Cheap.neg
 , mul_mem' h k:=(Cheap.mul h k).lower (by simp) }
def Venue.side (e:Venue v D) (F:Form) (R:Spin) (j):=
 fun i => e.c i+F.offset R j
structure Wet (e:Venue v D) (w:World v) (F:Form) (R:Spin) (m:ℝ)
  (j:Option F.I) (x:Run v):Prop where
 center:x∈centerRing e w
 side:Val w (e.side F R j) (m*(F.a j).2) x
namespace Wet
variable {e:Venue v D} {w s:World v} {R:Spin} {m:ℝ} {j:Option F.I} {x:Run v}
lemma zero:Wet e w F R m j 0:=⟨Cheap.zero,.zero⟩
lemma mono (h : Wet e w F R m j x) (l : w ≤ s) : Wet e s F R m j x :=
 ⟨Cheap.mono h.center l,h.side.mono l⟩
lemma neg (h:Wet e w F R m j x):Wet e w F R m j (-x):=
 ⟨neg_mem h.center,h.side.neg⟩
lemma by_tap (ch:x∈centerRing e w)
  (h : ∀ i,(x i,(F.edge m (z.t i) j).mapX ((e.plug R).f i∘Base.place))∈w.t i):
  Wet e w F R m j x:=by
 refine ⟨ch,fun b l => ?_⟩
 intro s hs
 apply Cap.of_le
 filter_upwards [hs,(Form.tweak_lim z _).eventually (le_mem_nhds l)] with i hi li
 have hi':=hi (h i)
 simp only [Form.edge,Pair.mapX,Function.comp_apply,Venue.plug_base] at hi'
 exact le_of_eq (Bose.price_lower _ _ _ _ (tpos _) hi' li)
end Wet
structure Drop (K D:Type) [NontriviallyNormedField K] where
 form:Form
 m:ℝ
 pos : 0 < m
 N:ℕ
 x:Wire K D
 bound:x∈cabinet form N
namespace Drop
variable (d:Drop K D)
def count:ℕ:=d.N+Fintype.card d.form.I
def row (t:Temp) (j:d.form.I):Row:=
 ((d.form.ink d.m t).loc Base.place j,d.N+((Fintype.equivFin _) j).val)
def bead (j:d.form.I):Wire K D:=
 fun t => Signal.X (d.row t j)
def output:Option d.form.I → Wire K D
 | none => d.x + ∑ j,d.bead j
 | some j => -d.bead j
lemma sum_output : ∑ j,d.output j=d.x:=by
 simp [Fintype.sum_option,output]
def page:Archive K D:=
 ⟨fun t => (d.form.ink d.m t).taps Base.place (d.row t) (d.x t),
  fun t => (d.form.ink d.m t).base t⟩
lemma le_count:d.N≤d.count:=Nat.le_add_right ..
lemma frame (t j):d.row t j∈Frame d.form d.count:=by
 constructor
 · exact ⟨_,d.form.inside d.m t (i:=some j) (by simp),rfl⟩
 · exact Nat.add_lt_add_left (Fin.isLt _) _
lemma inBox:InBox d.form d.count d.page where
 vars t:=by
  refine (Mask.vars_taps ..).trans (Set.union_subset ?_
   ((d.bound t).trans (frame_mono d.le_count)))
  rintro _ ⟨j,rfl⟩; exact d.frame t j
 taps t x hx:=by
  rcases List.mem_append.mp hx with h|h
  · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
    exact ⟨_,d.form.inside d.m t (i:=none) hp,rfl⟩
  · obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp h
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hj
    exact ⟨_,d.form.inside d.m t (i:=some j) (List.mem_cons_of_mem _ hp),rfl⟩
lemma bead_mem (j):d.bead j∈cabinet d.form d.count:=
 fun t => (Signal.vars_X _).trans (Set.singleton_subset_iff.mpr (d.frame t j))
lemma output_mem (j):d.output j∈cabinet d.form d.count:=by
 cases j with
 | none => exact add_mem (cabinet_mono d.le_count d.bound) (sum_mem fun j _ => d.bead_mem j)
 | some j => exact neg_mem (d.bead_mem j)
variable (e:Venue v D) (R:Spin)
private lemma transfer {a:Archive K D} {x:Wire K D} {i p}
  (h:(x (z.t i),Pair.mapX Base.place p)∈a.t (z.t i)):
  ((e.plug R).play x i,Pair.mapX ((e.plug R).f i∘Base.place) p)
   ∈ (a.mount (e.plug R)).t i:=
 List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem h))
private lemma bead_pair (j i p)
  (h:p∈[d.form.edge d.m (z.t i) (some j),0]):
  ((e.plug R).play (d.bead j) i,Pair.mapX ((e.plug R).f i∘Base.place) p)
   ∈ (d.page.mount (e.plug R)).t i:=
 transfer e R (List.mem_append_right _ (List.mem_flatMap.mpr
  ⟨j,by simp,List.mem_map.mpr ⟨p,h,rfl⟩⟩))
lemma wet_bead (j):
  Wet e (d.page.mount (e.plug R)) d.form R d.m (some j) ((e.plug R).play (d.bead j)):=by
 apply Wet.by_tap _ (fun i => d.bead_pair e R j i _ (by simp))
 refine Cheap.of_mem (.of_forall fun i => ?_)
 simpa only [Pair.mapX,Prod.fst_zero,Function.comp_apply,Venue.plug_base,map_zero,add_zero] using!
  d.bead_pair e R j i 0 (by simp)
lemma wet {w:World v} (ch:(e.plug R).play d.x∈centerRing e w) (j):
  Wet e (d.page.mount (e.plug R) ++ w) d.form R d.m j ((e.plug R).play (d.output j)):=by
 cases j with
 | none =>
   apply Wet.by_tap
   · rw [output,map_add,map_sum]
     exact add_mem (Cheap.mono ch right)
      (sum_mem fun j _ => Cheap.mono (d.wet_bead e R j).center left)
   · intro i
     rw [append_t]
     refine List.mem_append_left _ (transfer e R (List.mem_append_left _
      (List.mem_map.mpr ⟨_,by exact List.mem_cons_self,?_⟩)))
     simp [Mask.tested,output,bead,Form.ink]
 | some j =>
   rw [output,map_neg]
   exact (d.wet_bead e R j).neg.mono left
variable (P:Page)
def job:Job v d.form.I:=
 ⟨e.c,P,fun i => d.form.castMask R d.m (z.t i),(e.plug R).play d.x⟩
def rows (i:ι):d.form.I → Row:=
 (e.plug R).row i∘d.row (z.t i)
lemma base:d.page.base z=(d.job e R P).base:=
 funext fun _ => (d.form.cast_base R _ d.pos).symm
private lemma station (i) (p:Pair Base):
  (p.mapX (fun x => Base.plane (R x))).mapX (place e.c P i) =
   p.mapX ((e.plug R).f i∘Base.place):=by
 simp [Pair.mapX,Venue.plug_base,place,← map_add]
 rw [add_comm]
lemma mount:d.page.mount (e.plug R)=(d.job e R P).taps (d.rows e R):=by
 apply World.ext; funext i
 dsimp only [page,Archive.mount,Plug.tape,job,Job.taps]
 rw [Mask.pull_taps,Mask.move_taps,Mask.rename_taps,Plug.run]
 simp [Form.castMask,Mask.taps,rows,Function.comp_def,station]
lemma fits {w:World v} (tr:Trim (fun _ => d.N) w):
  (d.job e R P).Fits w (d.rows e R):=by
 refine Job.fits (d.job e R P) tr (cabinet_low d.bound e R) (fun i => ?_) (fun i j => ?_) (fun i j => ?_)
 · refine ((e.plug R).inj_row _).comp ?_
   intro j k h
   exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel (congrArg Prod.snd h)))
 · exact (station e R P i ((d.form.ink d.m _).row j).head).symm
 · simp [rows,row]
def fee:ℝ := ∫ q,d.form.stretch R d.m q ∂Lam
lemma rate {w:World v} (tr:Trim (fun _ => d.N) w)
  (ch:(e.plug R).play d.x∈centerRing e w) {discount:Prop}
  (high:w.Sound → discount → ∀ᵐ q ∂Lam,
   OpenAt w e.c P ((e.plug R).play d.x) q (d.form.stretch R d.m q)):
  Rate w (d.page.mount (e.plug R)) (d.page.base z) (d.fee R) discount:=by
 rw [d.mount e R P,d.base e R P]
 have fit:=d.fits e R P tr
 have proper:(d.job e R P).proper:=
  .of_forall fun _ => d.form.cast_proper R _ d.pos
 let f:=d.form.stretch R d.m
 have bound : ∀ᶠ i in z.ul, ∀ q,((d.job e R P).M i).profile q≤f q:=
  .of_forall fun _ => d.form.cast_profile R _ d.pos
 have nonneg:=d.form.nonneg R d.pos
 have int:=d.form.integrable R d.pos
 have cheap:Cheap w (locs (d.job e R P).c) 0 (d.job e R P).x:=ch
 refine ⟨fit.bill proper,fun _ => ?_,fun sound disc => ?_⟩
 · refine Job.upper_read proper cheap.flat int (.of_forall nonneg) ?_ _ fit
   filter_upwards [bound] with i h
   exact .of_forall fun q => sub_nonpos.mpr (h q)
 · rw [← integral_zero (μ:=(Lam:Measure Plane)) (G:=ℝ)]
   refine Job.upper_germ proper (d.form.measurable ..) bound cheap ?_
    (g:=fun _ => 0) (by simp) ?_ _ fit
   · simpa [max_eq_left (nonneg _)] using int
   · filter_upwards [high sound disc] with q h
     exact ⟨le_rfl,by rw [sub_zero]; exact h⟩
end Drop
end BSD.H.Blot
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
def cheap (T:Tape A) (w:ℝ) (p:Profile) (δ:ℝ):Prop:=
 -cutDeg (T.kernel w p)≤w*p.nu+δ*p.mu
structure Lens (T:Tape A) (w:ℝ) (z:TimeAxis) where
 p:Profile
 lsc:p.Lsc
 pos:0<p.mu
 bound:p.mu≤w
 k_rat:Rational (T.kernel w p)
namespace Lens
variable {T:Tape A} {w:ℝ} {z:TimeAxis} {F:Level}
private lemma small (F:Level) (z:TimeAxis) {ε:ℝ} (he:0<ε):
  ∃ δ>0, ∀ p:Profile,p.Within F z δ → p.mu≤ε:=by
 let c:TimeCell:=⟨F,F.res z.g,z.t-1,z.t+1,by linarith⟩
 obtain ⟨d,hd,h⟩:=shrink c.closedProfile.mu he
 refine ⟨_,lt_min hd one_pos,fun p hp => ?_⟩
 rw [← Profile.mu_smul] at h
 refine (Profile.mu_mono ?_).trans h
 intro x
 rw [Profile.smul_apply]
 by_cases hx:p x=0
 · rw [hx]
   exact mul_nonneg hd.le (c.closedProfile_nonneg _)
 · have h1:=abs_le.mp ((hp.radius _ hx).trans (min_le_right ..))
   have mem:x∈closure c.set:=by
    rw [TimeCell.closure_set]
    exact ⟨⟨sub_le_comm.mp (by linarith only [h1]),by dsimp [c]; linarith only [h1]⟩,hp.colour _ hx⟩
   simpa [c.closedProfile_apply,mem] using (hp.height _).trans (min_le_left ..)
section
variable (q:Lens T w z)
abbrev k:=T.kernel w q.p
abbrev m:=q.p.mu
abbrev ξ:=q.p.nu
def height := ⨆ x,q.p x
lemma ξpos:0<q.ξ:=
 (Profile.nu_nonneg q.lsc.nonneg).lt_of_ne' (fun h =>
  q.pos.ne' ((Profile.mu_eq_zero_iff q.lsc.nonneg).mpr ((Profile.nu_eq_zero_iff q.lsc.nonneg).mp h)))
include q in
lemma wp:0<w:=q.pos.trans_le q.bound
include q in
lemma mass_obj [T.Base]:P2.H.mass (T.obj w)=w:=by rw [T.mass_obj,posPart_eq_self.mpr q.wp.le]
lemma sz [T.Base]:size q.k=w-q.m:=by
 rw [k,T.size_kernel _ q.lsc.nonneg,posPart_eq_self.mpr (sub_nonneg.mpr q.bound)]
lemma codim [T.Base]:P2.H.mass (T.obj w)-size q.k=q.m:=by rw [q.mass_obj,q.sz,sub_sub_cancel]
lemma le_height (x):q.p x≤q.height:=
 le_ciSup (by
  obtain ⟨c,h⟩:=q.p.bounded
  exact ⟨c,by rintro _ ⟨y,rfl⟩; exact (le_abs_self _).trans (h y)⟩) x
end
def band (F:Level) (δ:ℝ):Set (Lens T w z):=
 {q | q.p.Within F z δ∧cheap T w q.p δ}
private lemma band_sub {E} {a b:ℝ} (h:E≤F) (d:a≤b):
  (band F a:Set (Lens T w z))⊆band E b:=by
 rintro q ⟨near,c⟩
 refine ⟨⟨(near.mono d).height,(near.mono d).radius,fun x hx => ?_⟩,
  c.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right d q.pos.le))⟩
 simpa using congrArg (Level.restr h) (near.colour x hx)
variable (T w z) in
def focus (F:Level):Filter (Lens T w z):=
 ⨅ δ∈Set.Ioi (0:ℝ),𝓟 (band F δ)
variable (T w z) in
def deep:Filter (Lens T w z) := ⨅ F:Level,focus T w z F
lemma basis:(focus T w z F).HasBasis (0 < ·) (band F):=
 hasBasis_biInf_principal (S:=Set.Ioi 0)
  (fun _ hd _ he => ⟨_,show (0:ℝ)<_ from lt_min hd he,band_sub le_rfl (min_le_left ..),
   band_sub le_rfl (min_le_right ..)⟩)
  Set.nonempty_Ioi
lemma focus_anti:Antitone (focus T w z):=fun _ _ h =>
 iInf_mono fun _ => iInf_mono fun _ => principal_mono.mpr (band_sub h le_rfl)
lemma deeper (F):deep T w z≤focus T w z F:=iInf_le _ _
lemma band_mem {δ} (hd:0<δ):band F δ∈focus T w z F:=
 basis.mem_of_mem hd
lemma near {δ} (hd:0<δ) : ∀ᶠ q in focus T w z F,q.p.Within F z δ:=
 mem_of_superset (band_mem hd) (fun _ h => h.1)
variable (T w z F)
lemma tendsto_m:Tendsto m (focus T w z F) (𝓝 0):=by
 refine tendsto_order.mpr ⟨fun _ h => .of_forall fun q => h.trans q.pos,fun ε he => ?_⟩
 obtain ⟨δ,hd,h⟩:=small F z (half_pos he)
 exact (near hd).mono fun q hq => (h _ hq).trans_lt (half_lt_self he)
lemma ratio:Tendsto (fun q => q.ξ/q.m) (focus T w z F) (𝓝 z.R):=by
 have t:Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
 refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
 · have h:Tendsto (fun d => Real.exp (z.t-d)) (𝓝[>] (0:ℝ)) (𝓝 z.R):=by
    simpa [TimeType.R] using (t.const_sub z.t).rexp
   obtain ⟨d,hd,lt⟩:=(eventually_mem_nhdsWithin.and (h.eventually_const_lt ha)).exists
   filter_upwards [near hd] with q hq
   refine lt.trans_le ((le_div_iff₀ q.pos).mpr ?_)
   rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _),div_eq_mul_inv,mul_comm q.ξ, ← Real.exp_neg]
   exact Profile.mu_le_of_support q.lsc.nonneg
    (fun x hx => by linarith only [abs_le.mp (hq.radius _ hx)])
 · have h:Tendsto (fun d => Real.exp (z.t+d)) (𝓝[>] (0:ℝ)) (𝓝 z.R):=by
    simpa [TimeType.R] using (t.const_add z.t).rexp
   obtain ⟨d,hd,lt⟩:=(eventually_mem_nhdsWithin.and (h.eventually_lt_const ha)).exists
   filter_upwards [near hd] with q hq
   exact ((div_le_iff₀ q.pos).mpr (Profile.nu_le_of_support q.lsc.nonneg
    (fun x hx => by linarith only [abs_le.mp (hq.radius _ hx)]))).trans_lt lt
lemma tendsto_height:Tendsto height (focus T w z F) (𝓝 0):=by
 refine tendsto_order.mpr ⟨fun _ h => .of_forall fun q => h.trans_le
  ((q.lsc.nonneg _).trans (q.le_height 1)),fun ε he => ?_⟩
 exact (near (half_pos he)).mono fun q hq =>
  (ciSup_le hq.height).trans_lt (half_lt_self he)
variable {T w z F}
lemma pass {ι:Type*} {l:Filter ι} {p:ι → Profile} {P:Profile → Prop}
  (h : ∀ᶠ q in focus T w z F,P q.p)
  (hw:0<w) (ok : ∀ᶠ i in l,(p i).Lsc∧0<(p i).mu∧Rational (T.kernel w (p i)))
  (near' : ∀ δ>0, ∀ᶠ i in l,(p i).Within F z δ)
  (cost : ∀ δ>0, ∀ᶠ i in l,cheap T w (p i) δ):
  ∀ᶠ i in l,P (p i):=by
 obtain ⟨δ,hd,H⟩:=basis.mem_iff.mp h
 obtain ⟨η,he,hle⟩:=small F z hw
 filter_upwards [ok,near' δ hd,near' η he,cost δ hd] with i hi nd ne c
 exact @H ⟨_,hi.1,hi.2.1,hle _ ne,hi.2.2⟩ ⟨nd,c⟩
variable [Shifts A] [T.Good]
lemma pass_pulse {P:Profile → Prop} {B:ℕ → FreqBox}
  (h : ∀ᶠ q in focus T w z F,P q.p) (hw:0<w) (hb:ThinBox z.t B):
  ∀ᶠ n in atTop,P ((B n).pulse F (F.res z.g)):=by
 let p n:=(B n).pulse F (F.res z.g)
 refine pass h hw (.of_forall fun n => ⟨(B n).lsc_pulse .., (B n).mu_pulse_pos ..,
  T.rational_kernel_pulse ..⟩) (fun δ hd => hb.within_pulse F hd) fun δ hd => ?_
 let c:=T.rates (some F)
 have t:Tendsto (fun n => ((p n).nu/(p n).mu)*(c*((B n).h*(B n).len⁻¹))) atTop (𝓝 0):=by
  simpa using (hb.tendsto_nu_div_mu_pulse F (F.res z.g)).mul
   (hb.tendsto_h_mul_inv.const_mul c)
 filter_upwards [t.eventually_le_const hd,hb.tendsto_μ.eventually_le_const hw] with n hn hw
 rw [div_mul_eq_mul_div,div_le_iff₀ ((B n).mu_pulse_pos ..)] at hn
 refine (T.cost_bound_pulse hw ..).trans ?_
 unfold p c at *
 linarith only [hn]
variable (T z F)
lemma focus_ne (hw:0<w):(focus T w z F).NeBot:=by
 refine ⟨fun e => ?_⟩
 exact (pass_pulse (P:=fun _ => False)
  (show ∀ᶠ _ in focus T w z F,False by simp [e])
  hw (FreqBox.testBox_thin z.t)).exists.choose_spec
lemma deep_ne (hw:0<w):(deep T w z).NeBot:=by
 have:=focus_ne T z Classical.ofNonempty hw
 have:=Filter.NeBot.nonempty (focus T w z Classical.ofNonempty)
 exact iInf_neBot_of_directed (fun F E =>
  ⟨F⊔E,focus_anti le_sup_left,focus_anti le_sup_right⟩) (fun F => focus_ne T z F hw)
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
variable [Shifts A] [H.Good A] {X:A.C} [Neutral X]
variable {T:Tape A} [T.Good] {w:ℝ} {z:TimeAxis} {F:Level}
open Film Lens
def Bounded (d:Depth A):Prop:=
 ∀ (L:Level) (W:Stripe L) b, ∀ᶠ n in atTop,d.Coprm (W.depth A b n)
def Ready (f:TimeAxis → Cut X) (p:Profile) (z:TimeAxis) (e:ℝ):=
 ∀ (G:Germ), ∀ b>0,b≤p (z*G.θ⁻¹)*z.R →
  dirDist (G.bar b (fun n => f (low n))) (G.bar b (fun _ => f z))≤b*e
structure Slots (q:Lens T w z) (f:TimeAxis → Cut X) (p:Profile) (e δ:ℝ) where
 d:ℝ → Depth A
 bounded (n):Bounded (d n)
 disjoint {s}:Bounded s → ∀ᶠ n in atTop,s.Coprm (d n)
 fixed {x y:Cut (T.obj w ⊗ X)}:Visible x → Visible y →
  Tendsto (fun n => (d n).excess x y) atTop (𝓝 0)
 cost : ∀ᶠ n in atTop,(d n).cost/z.R∈Set.Icc (p.mu-δ) p.mu
 bare : ∀ ε>0, ∀ᶠ n in atTop,
  (d n).fee (T.kernel w (p.right (low n))) q.k≤ε
 mark : ∀ ε>0, ∀ᶠ n in atTop,
  (d n).fee (box (T.kernel w (p.right (low n))) (f (low n))) (box q.k (f z)) ≤
   q.m*z.R*(p.mu*e)+ε
omit [H.Good A] in
lemma Bounded.zero:Bounded (0:Depth A):=by simp [Bounded]
omit [H.Good A] in
lemma Bounded.add {s d:Depth A} (hs:Bounded s) (hd:Bounded d):Bounded (s+d):=by
 intro F W b
 filter_upwards [hs F W b,hd F W b] with n h k
 exact h.add_left k
variable {p:Profile} {e δ:ℝ} {f:TimeAxis → Cut X}
section
variable {ι:Type*} {s:Finset ι} {W:ι → Stripe F} {b:ι → ℝ}
variable (pos : ∀ j∈s,0<b j)
 (disj:(s:Set ι).Pairwise (fun i j => Disjoint (W i).set (W j).set))
include pos disj
private lemma fee {u v:ℝ → Cut X}
  (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n)) (r:ℝ)
  (h : ∀ j∈s, ∀ G:Germ,G.θ∈(W j).set →
   dirDist (G.bar (b j) u) (G.bar (b j) v)≤b j*r)
  {ε:ℝ} (he:0<ε):
  ∀ᶠ n in atTop,
   (∑ j∈s,(W j).depth A (b j) n).fee (u n) (v n) ≤
   (∑ j∈s,b j*(W j).κ)*r+ε:=by
 obtain ⟨η,hη,hη'⟩:=shrink s.card he
 filter_upwards [(eventually_all_finset s).mpr (fun j hj =>
  (W j).mean_fee_le (pos j hj).le hu hv (h j hj) hη)] with n hn
 rw [Depth.fee_sum (hu n) (hv n) (fun _ hi _ hj h => Stripe.depth_coprm _ (disj hi hj h) ..)]
 refine (Finset.sum_le_sum hn).trans ?_
 rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm _ η,Finset.sum_mul]
 refine add_le_add (Finset.sum_le_sum (fun j _ => le_of_eq ?_)) hη'
 ring
private lemma pack (q:Lens T w z)
  (hp:0≤p) (act:Act f) (he:0≤e) (ready:Ready f p z e)
  (budget : ∀ᶠ n in atTop,
   (∑ j∈s,((W j).depth A (b j) n).cost)/z.R∈Set.Icc (p.mu-δ) p.mu)
  (room : ∀ j∈s, ∀ θ∈(W j).set,b j≤p (z*θ⁻¹)*z.R ∧
   ∀ x,0<q.p x → b j≤(p (x*θ⁻¹)-q.p x)*x.R):
  Nonempty (Slots q f p e δ):=by
 let u n:=T.kernel w (p.right (low n))
 have vu n:Visible (u n):=(Act.kernel T w hp).visible _
 have vk:Visible q.k:=q.k_rat.visible
 have hit j (hj:j∈s) (G:Germ) (hg:G.θ∈(W j).set):
   dirDist (G.bar (b j) u) (G.bar (b j) (fun _ => q.k))=0:=by
  have h:=G.fuse T w (pos j hj).le le_rfl hp q.lsc.nonneg
   (by simpa using (room j hj G.θ hg).2)
  apply dirDist_eq_zero.mpr
  simpa [kernel_zero] using h
 have cop n i (hi:i∈s) j (hj:j∈s) (h:i≠j):=
  Stripe.depth_coprm A (disj hi hj h) (b i) (b j) n
 refine ⟨⟨fun n => ∑ j∈s,(W j).depth A (b j) n,
  ?_,?_,?_,by simpa only [Depth.cost_sum] using budget,?_,?_⟩⟩
 · intro n K H c
   filter_upwards [(eventually_all_finset s).mpr (fun j _ =>
    H.eventually_depth_coprm A (W j) n)] with m hm
   exact (Depth.coprm_sum_right (fun j hj => hm j hj c (b j))).symm
 · intro d hd
   filter_upwards [(eventually_all_finset s).mpr (fun j _ => hd _ (W j) (b j))] with n hn
   exact Depth.coprm_sum_right hn
 · intro x y hx hy
   simp_rw [Depth.excess_sum hx hy (cop _)]
   rw [← Finset.sum_const_zero (s:=s)]
   refine tendsto_finsetSum _ fun j hj => ?_
   convert ((((W j).tendsto_cost A (pos j hj).le).const_mul (dirDist x y)).sub
    ((W j).fee_const (pos j hj).le hx hy)) using 2
   · rfl
   ring
 · intro ε he
   simpa using fee pos disj vu (fun _ => vk) 0 (fun j hj G hg => by rw [hit j hj G hg,mul_zero]) he
 · intro ε hε
   have total:(∑ j∈s,b j*(W j).κ)≤p.mu*z.R:=
    le_of_tendsto (tendsto_finsetSum s (fun j hj => (W j).tendsto_cost A (pos j hj).le))
     (budget.mono (fun _ h => (div_le_iff₀ z.R_pos).mp h.2))
   have vf n:=act.visible (low n)
   refine (fee pos disj (fun n => (vu n).box (vf n)) (fun _ => vk.box (act.visible z))
    (q.m*e) ?_ hε).mono ?_
   · intro j hj G hg
     have mr:meanRank G.ω (fun _ => q.k)=size q.k:=
      tendsto_nhds_unique (lim_rank ..) tendsto_const_nhds
     refine (dirDist_triangle ..).trans ((add_le_add
      (G.dir_bar_box_left_le _ vu (fun _ => vk) vf)
      (G.dir_bar_box_right _ (fun _ => vk) vf (fun _ => act.visible z)).le).trans ?_)
     rw [hit j hj G hg,zero_mul,zero_add,mr,q.codim,mul_left_comm (b j)]
     exact mul_le_mul_of_nonneg_left (ready G _ (pos j hj) (room j hj _ hg).1) q.pos.le
   · intro n h
     refine h.trans (add_le_add ?_ le_rfl)
     exact (mul_le_mul_of_nonneg_right total (mul_nonneg q.pos.le he)).trans_eq (by ring)
end
variable (T w z) in
lemma slots (hp:p.Lsc) (level:p.AtLevel F) (act:Act f) (he:0≤e)
  (ready:Ready f p z e) (hd:0<δ):
  ∀ᶠ q in focus T w z F,Nonempty (Slots q f p e δ):=by
 obtain ⟨m,s,sle,area⟩ : ∃ (m:Mesh) (s:Step F m),
   s.prof≤p∧p.mu-δ<s.prof.mu:=by
  obtain ⟨i,h⟩:=((hp.rises_inner level Mesh.tendsto_test).mu.eventually
   (lt_mem_nhds (sub_lt_self _ hd))).exists
  exact ⟨_,_,hp.toBasic.inner_le _ _,h⟩
 let J:=m.stripe (F:=F)
 let budget (ρ:ℝ) := ∑ j∈s.supp,
  (s.h j-ρ)*Real.exp (z.t-ρ)*((J j).κ-(2*ρ/F.degree))
 have eq:budget 0=s.prof.mu*z.R:=by
  simp [budget,s.mu_prof,Finset.sum_mul,TimeType.R,mul_right_comm _ (Real.exp _),J]
 have lim:Tendsto budget (𝓝[>] 0) (𝓝 (budget 0)):=by
  refine Continuous.continuousWithinAt ?_
  unfold budget
  fun_prop
 obtain ⟨ρ,hρ,short,len,good,gain⟩ : ∃ ρ:ℝ,0<ρ∧ρ<m.d/2∧ρ<0.27 ∧
   (∀ j∈s.supp,ρ<s.h j)∧(p.mu-δ)*z.R<budget ρ:=by
  refine (show ∀ᶠ ρ in 𝓝[>] (0:ℝ),_ from ?_).exists
  have i:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,i.eventually (gt_mem_nhds (half_pos m.pos)),
   i.eventually (gt_mem_nhds (show (0:ℝ)<0.27 by norm_num)),
   (eventually_all_finset s.supp).mpr (fun j hj =>
    i.eventually (gt_mem_nhds ((s.mem_supp j).mp hj))),
   lim.eventually (lt_mem_nhds ((mul_lt_mul_of_pos_right area z.R_pos).trans_eq eq.symm))]
  exact fun ρ h g k u v => ⟨h,g,k,u,v⟩
 let I:Stripe F:=⟨z.t-ρ,z.t+ρ,F.res z.g,by linarith only [hρ],by linarith only [len]⟩
 let W j:=(J j).window I
 let b j:=(s.h j-ρ)*Real.exp (z.t-ρ)
 have pos j (hj:j∈s.supp):0<b j:=
  mul_pos (sub_pos.mpr (good j hj)) (Real.exp_pos _)
 have il:I.len=2*ρ:=by unfold Stripe.len; dsimp [I]; ring
 have fit j:I.len<(J j).len:=by simp [il,J]; linarith only [short]
 have send j:(W j).Sends (J j) I:=Stripe.window_sends (fit j)
 have kw j:(W j).κ=(J j).κ-I.κ:=Stripe.window_sends_κ (fit j)
 filter_upwards [near (half_pos hρ)] with q hq
 refine pack pos (W:=W) (fun i _ j _ ne =>
  (send i).disjoint (send j) (m.disjoint ne)) q hp.nonneg act he ready ?_ ?_
 · have slot j (hj:j∈s.supp):
     b j*(W j).κ<s.h j*(J j).κ*z.R:=by
    rw [mul_right_comm (s.h j)]
    refine mul_lt_mul'' ?_ ((kw j).trans_lt (sub_lt_self _ I.κ_pos))
     (pos j hj).le (W j).κ_pos.le
    exact mul_lt_mul'' (sub_lt_self _ hρ) (Real.exp_lt_exp.mpr (sub_lt_self _ hρ))
     (sub_nonneg.mpr (good j hj).le) (Real.exp_nonneg _)
   have lim j (hj:j∈s.supp):=(W j).tendsto_cost A (pos j hj).le
   have lo:(p.mu-δ)*z.R < ∑ j∈s.supp,b j*(W j).κ:=by
    simpa only [kw,show I.κ=2*ρ/F.degree by rw [Stripe.κ,il]] using gain
   filter_upwards [(tendsto_finsetSum _ lim).eventually (le_mem_nhds lo),
    (eventually_all_finset s.supp).mpr (fun j hj =>
     (lim j hj).eventually_le_const (slot j hj))] with n low hi
   refine ⟨(le_div_iff₀ z.R_pos).mpr low,(div_le_iff₀ z.R_pos).mpr
    ((Finset.sum_le_sum hi).trans ?_)⟩
   simpa only [s.mu_prof,Finset.sum_mul] using
    mul_le_mul_of_nonneg_right (Profile.mu_mono sle) z.R_pos.le
 · intro j hj θ ht
   have bound (x:TimeAxis) (hx : |x.t-z.t| ≤ ρ/2) (hg:F.res x.g=F.res z.g)
     (h:ℝ) (hh:h≤ρ/2):b j≤(p (x*θ⁻¹)-h)*x.R:=by
    have lt:=abs_le.mp hx
    have l:z.t-ρ<x.t:=by linarith only [lt,hρ]
    have r:x.t<z.t+ρ:=by linarith only [lt,hρ]
    have mem:x∈I.set:=(I.mem_set x).mpr ⟨⟨l.le,r⟩,hg⟩
    have shift:=(I.mul_mem_shift_set x θ⁻¹).mpr mem
    rw [map_inv] at shift
    have key:=(s.prof_on (Stripe.le_def.mp (send j (F.resTime θ) ht) shift)).symm.trans_le (sle _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr l.le) (sub_nonneg.mpr (good j hj).le)
     |>.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub key (by linarith only [hρ,hh])) x.R_pos.le)
   exact ⟨by simpa using bound z (by simp [(half_pos hρ).le]) rfl 0 (half_pos hρ).le,
    fun x hx => bound x (hq.radius x hx.ne') (hq.colour x hx.ne') _ (hq.height x)⟩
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
open MeasureTheory
lemma exists_mass (F:Level) {b:ℝ} (hb:0≤b):
  ∃ p:Profile,p.Lsc∧p.AtLevel F∧p.mu=b:=by
 let B:=FreqBox.testBox 0 0
 have pos:=B.mu_pulse_pos F 1
 refine ⟨_,(B.lsc_pulse ..).smul (div_nonneg hb pos.le),(B.atLevel_pulse F 1).smul _, ?_⟩
 rw [Profile.mu_smul,div_mul_cancel₀ _ pos.ne']
variable [Shifts A] [H.Good A] {X:A.C} [Neutral X]
lemma Pay.rank {cap Y:Cut X} {f:TimeAxis → Cut X} {r a:ℝ}
  (hp:Pay cap r (fun n => f (low n)) a)
  (hf:Act f) (hr:0≤r) (hy:Rational Y) (hle:Y≤cap):
  cutChi Y r≤r*size (f 1)+a:=by
 refine le_of_forall_pos_le_add fun ε he => ?_
 obtain ⟨δ,hd,hd'⟩:=Far.shrink (r+1) he
 obtain ⟨n,S,_,d,h⟩:=(hp.use δ hd).exists
 apply (h Y hy hle).trans
 have g : size (Y ⊓ S) ≤ size (f 1) + δ := by
  rw [← hf.rank (low n)]
  exact (size_mono inf_le_right).trans (sub_le_iff_le_add'.mp ((size_sub_le_dist ..).trans d))
 unfold cutChi
 linarith only [cutDeg_nonpos (Y⊓S),hd',mul_le_mul_of_nonneg_left g hr]
section
variable (T:Tape A) [T.Good] (w:ℝ)
lemma kernel_chi_cyl {p:Profile} (hp:p.Lsc)
  {Y:Cut (T.obj w ⊗ X)} (hy:Rational Y) (hle:Y≤cylL (T.kernel w p) X):
  cutChi Y p.nu≤0:=by
 obtain ⟨q,hq,_,hm⟩:=exists_mass Classical.ofNonempty (posPart_nonneg w)
 obtain ⟨C,hC⟩:=p.bounded
 have b:=visible_bot X
 have pay:=pay_test T w hp (fun x => (le_abs_self _).trans (hC x)) hq.toBasic b
  Cheap.bot le_rfl one_pos (by simp [dirDist])
 have k:=(T.kernel_eq_bot_iff w hq.nonneg).mpr (hm ▸ le_posPart _)
 have h:=Pay.rank (f:=fun z => box (T.kernel w (q.right z)) ⊥) pay
   ((Act.kernel T w hq.nonneg).pair Act.bot)
  (Profile.nu_nonneg hp.nonneg) hy (by rw [box_bot]; exact hle)
 simpa [k,box_bot] using h
lemma kernel_chi {p:Profile} (hp:p.Lsc)
  {Y:Cut (T.obj w)} (hy:Rational Y) (hle:Y≤T.kernel w p):
  cutChi Y p.nu≤0:=by
 have u:=rational_top (𝟙_ A.C)
 simpa [cutChi,hy.cutDeg_tensor u,deg_eq_zero] using
  kernel_chi_cyl T w hp (hy.tensor u) (tensorCut_mono hle le_rfl)
lemma kernel_vanish {p:Profile} (hp:p.Lsc):Hcut (T.kernel w p) p.nu=0:=
 le_antisymm (Hcut_le fun _ => kernel_chi T w hp) (Hcut_nonneg ..)
end
namespace Lens
variable (T:Tape A) [T.Good] (w:ℝ) (z:TimeAxis) (F:Level)
omit [Shifts A] [H.Good A] [T.Good] in
lemma tendsto_ξ:Tendsto ξ (focus T w z F) (𝓝 0):=by
 simpa only [fun q:Lens T w z => div_mul_cancel₀ q.ξ (show q.m≠0 from q.pos.ne'),mul_zero] using
  (ratio T w z F).mul (tendsto_m T w z F)
lemma chi:
  Tendsto (fun q => cutChi q.k q.ξ/q.m) (focus T w z F) (𝓝 0):=by
 refine tendsto_order.mpr ⟨fun a ha => ?_,fun _ ha => .of_forall fun q =>
  (div_nonpos_of_nonpos_of_nonneg (kernel_chi T w q.lsc q.k_rat le_rfl) q.pos.le).trans_lt ha⟩
 have h:=half_pos (neg_pos.mpr ha)
 filter_upwards [band_mem h,(tendsto_ξ T w z F).eventually_lt_const h] with q hq e
 rw [lt_div_iff₀ q.pos,cutChi,q.sz]
 have c : -cutDeg q.k≤w*q.ξ + -a/2*q.m:=hq.2
 linarith only [c,mul_lt_mul_of_pos_right e q.pos]
lemma cost_lim:
  Tendsto (fun q => -cutDeg q.k/q.m) (focus T w z F) (𝓝 (z.R*w)):=by
 have t:=((ratio T w z F).mul ((tendsto_m T w z F).const_sub w)).sub (chi T w z F)
 rw [sub_zero,sub_zero] at t
 refine t.congr fun q => ?_
 rw [cutChi,q.sz]
 ring
lemma start {B:Cut X} (hb:Rational B):
  Tendsto (fun q => cutChi (box q.k B) q.ξ/q.m) (focus T w z F)
   (𝓝 (cutDeg B+z.R*(w*size B))):=by
 have t:=((chi T w z F).mul_const (P2.H.mass X-size B)).add
  (((ratio T w z F).mul_const (w*size B)).const_add (cutDeg B))
 rw [zero_mul,zero_add] at t
 refine t.congr fun q => ?_
 rw [cutChi,cutChi,box_degree q.k_rat hb,box_size,q.mass_obj,q.sz]
 field_simp [show q.m≠0 from q.pos.ne']
 ring
end Lens
open Lens
variable (T:Tape A) [T.Good] (w:ℝ) (z:TimeAxis) {B:Cut X}
private lemma Test.pays (hb:Visible B) (t:Test X) (y:TimeAxis):
  ∃ a,Tendsto a (deep T w z) (𝓝 (t.b*dirDist B (t.target.f z)+t.loss)) ∧
  ∀ᶠ q in deep T w z,
   Pay (box q.k B) q.ξ (lo (t.rect T w) y) (q.ξ*a q):=by
 obtain ⟨F,h,hf⟩:=t.margin
 let D:=dirDist B (t.target.f z)+t.e
 let s:=volume.real (Function.support (t.p.right y))
 refine ⟨fun q => D*(t.b+q.height*s),?_,?_⟩
 · rw [show _+t.loss=D*t.b by unfold loss D; ring]
   simpa using ((((tendsto_height T w z F).mul_const s).const_add t.b).const_mul D).mono_left (deeper F)
 apply (deeper F)
 filter_upwards [near hf.pos,near (Real.log_pos one_lt_two)] with q nh nr
 simp only [lo_def,rect, ← Profile.right_right]
 rw [← mul_assoc,show t.b=(t.p.right y).mu from (Profile.mu_right ..).symm]
 refine pay_test T w q.lsc q.le_height (t.basic.right y) hb (t.target.act.cheap y)
  (add_nonneg (dirDist_nonneg ..) t.price) one_pos ?_
 intro G x hx high b hb' hle
 refine (dirDist_triangle _ (G.bar b (fun _ => t.target.f z)) _).trans ?_
 rw [show D=_+t.e from rfl,mul_add]
 refine add_le_add (G.dir_bar_const hb'.le hb (t.target.act.visible z)).le ?_
 apply (dirDist_le_dist ..).trans
 apply hf.test G z y (x*y⁻¹) hx _ b hb'
 · have R:=Real.exp_le_exp.mpr (sub_le_iff_le_add.mp ((abs_le.mp (nr.radius _ high.ne')).2))
   rw [Real.exp_add,Real.exp_log (by norm_num:(0:ℝ)<2)] at R
   apply hle.trans
   rw [show 8*h*z.R=(1+1)*(h+h)*(2*z.R) by ring]
   have low:(t.p.right y) x≤h:=by
    obtain ⟨_,_,g,h⟩:=hf.height
    exact (h _).trans g.le
   exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add low (nh.height _)) (by norm_num))
    R (Real.exp_pos _).le (by have:=hf.pos; positivity)
 · rw [inv_mul_cancel_right]
   exact ⟨nh.radius _ high.ne',nh.colour _ high.ne'⟩
variable {T w} {U:Cut (T.obj w ⊗ X)} {ts:List (Test X)}
private lemma Solution.pays (s:Solution T w ts U) (hb:Visible B):
  ∃ f,Act f∧f 1=U ∧
  ∃ a,Tendsto a (deep T w z) (𝓝 (toll (bill ts z) B+loss ts)) ∧
  ∀ᶠ q in deep T w z,Pay (box q.k B) q.ξ (fun n => f (low n)) (q.ξ*a q):=by
 induction s with
 | nil =>
   exact ⟨_,Act.top,rfl,fun _ => 0,by simp; exact tendsto_const_nhds,
    .of_forall (fun q => by rw [mul_zero]; exact Pay.top)⟩
 | cons t y _ ih =>
   obtain ⟨f,hf,rfl,a,k,g⟩:=ih
   obtain ⟨b,l,h⟩:=t.pays T w z hb y
   rw [loss_cons,toll_bill,add_add_add_comm]
   refine ⟨_,((t.rect_act T w).move y).inf hf,by simp,_,l.add k, ?_⟩
   filter_upwards [h,g] with q hq gq
   rw [mul_add]
   exact hq.inf gq
lemma Solution.lower (s:Solution T w ts U):
  (offer z (bill ts z)).value ⊤ w ≤ size U + loss ts := by
 refine Game.value_le _ fun B hb => ?_
 rw [offer_score]
 rcases le_or_gt w 0 with hw|hw
 · exact (sub_nonpos.mpr ((add_nonpos (div_nonpos_of_nonpos_of_nonneg (cutDeg_nonpos _) z.R_pos.le)
    (mul_nonpos_of_nonpos_of_nonneg hw (size_nonneg _))).trans (toll_nonneg ..))).trans
    (add_nonneg (size_nonneg _) (loss_nn _))
 obtain ⟨f,hf,rfl,a,k,g⟩:=s.pays z hb.rat.visible
 have:=deep_ne T z hw
 let F:Level:=Classical.ofNonempty
 have h:cutDeg B+z.R*(w*size B)≤z.R*(size (f 1)+(toll (bill ts z) B+loss ts)):=by
  refine le_of_tendsto_of_tendsto ((start T w z F hb.rat).mono_left (deeper F))
   (((ratio T w z F).mono_left (deeper F)).mul (k.const_add _)) ?_
  filter_upwards [g] with q hq
  rw [div_mul_eq_mul_div,mul_add]
  exact div_le_div_of_nonneg_right (Pay.rank (f:=f) hq hf q.ξpos.le
   (box_rat q.k_rat hb.rat) le_rfl) q.pos.le
 rw [sub_le_iff_le_add, ← le_sub_iff_add_le,div_le_iff₀ z.R_pos]
 linear_combination h
end BSD.P2.Tape.K10.Far
end CurveBSD
end
end
section
noncomputable section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable [Shifts A] {T:Tape A} [T.Good] {w:ℝ} {z:TimeAxis} {F:Level}
abbrev block (T:Tape A) (w:ℝ) (p:Profile) (n:ℝ):=
 T.kernel w (p.right (low n))
namespace Lens
abbrev glass (q:Lens T w z):=face q.k
scoped instance (q:Lens T w z):Bundle q.glass:=q.k_rat.bundle_face
lemma glass_mass (q:Lens T w z):P2.H.mass q.glass=q.m:=
 q.k_rat.mass_face.trans q.codim
variable {p:Profile}
variable (T w z F) in
lemma crossing (hp:p.Basic) (hm:p.mu<w):
  ∀ᶠ q in focus T w z F, ∀ᶠ n in atTop,block T w p n⊔q.k=⊤:=by
 obtain ⟨L,hL⟩:=hp.compact
 filter_upwards [(tendsto_m T w z F).eventually_le_const (sub_pos.mpr hm)] with q hq
 obtain ⟨U,hU⟩:=q.lsc.compact
 filter_upwards [eventually_gt_atTop (L+U)] with n hn
 let r:=p.right (low n)
 have hr:0≤r:=(Profile.right_nonneg ..).mpr hp.nonneg
 have eq:r⊔q.p=r+q.p:=by
  apply Profile.ext; intro x
  change r x⊔q.p x=r x+q.p x
  by_cases h:r x=0
  · rw [h,zero_add]; exact sup_eq_right.mpr (q.lsc.nonneg x)
  have e:q.p x=0:=by
   by_contra h'
   have g:=abs_le.mp (hL (x*(low n)⁻¹) (by simpa [r] using h))
   simp at g
   linarith only [g,abs_le.mp (hU x h'),hn]
  rw [e,add_zero]; exact sup_eq_left.mpr (hr x)
 have s:=size_inf_add_size_sup (T.kernel w r) q.k
 rw [q.sz,← T.kernel_sup w hr q.lsc.nonneg,eq,T.size_kernel w hr,
  T.size_kernel w (add_nonneg hr q.lsc.nonneg),Profile.mu_add,
  show r.mu=p.mu from Profile.mu_right ..] at s
 rw [posPart_of_nonneg (sub_nonneg.mpr (by change p.mu+q.m≤w; linarith only [hq])),
  posPart_of_nonneg (sub_nonneg.mpr hm.le)] at s
 by_contra ne
 have lt:=size_strictMono (lt_of_le_of_ne le_top ne)
 rw [size_top, ← P2.H.mass,q.mass_obj] at lt
 linarith only [lt,s]
variable [H.Good A]
variable (T w z) in
lemma slots_bare {δ} (hp:p.Lsc) (hF:p.AtLevel F) (hd:0<δ):
  ∀ᶠ q in focus T w z F, ∀ ε>0, ∀ᶠ n in atTop, ∃ d:Depth A,
   z.R*(p.mu-δ)≤d.cost∧d.cost≤z.R*p.mu∧d.fee (block T w p n) q.k≤ε:=by
 have ready:Ready (fun _ => (⊥:Cut (T.obj w))) p z 0:=by
  intro G b _ _; rw [mul_zero]; exact (dirDist_eq_zero.mpr le_rfl).le
 filter_upwards [slots T w z hp hF Act.bot le_rfl ready hd] with q ⟨s⟩ ε he
 filter_upwards [s.cost,s.bare ε he] with n h g
 exact ⟨_,(le_div_iff₀' z.R_pos).mp h.1,(div_le_iff₀' z.R_pos).mp h.2,g⟩
variable (T w z) in
private lemma gain {δ} (hp:p.Lsc) (hF:p.AtLevel F) (hm:p.mu<w) (hd:0<δ):
  ∀ᶠ q in focus T w z F, ∀ Y,Rational Y → q.k≤Y →
   (w-size Y)*(z.R*(p.mu-δ)) ≤ -cutDeg Y:=by
 have cheap':Cheap (block T w p):=by
  simpa only [lo_def,one_mul] using (Act.kernel T w hp.nonneg).cheap 1
 filter_upwards [crossing T w z F hp.toBasic hm,slots_bare T w z hp hF hd] with q cr s Y hy le
 refine le_of_forall_pos_le_add fun ε he => ?_
 obtain ⟨η,hη,r⟩:=shrink (2*z.R*p.mu+2) he
 obtain ⟨n,hB,⟨d,lo,hi,bare⟩,A',ha,dr,c⟩:=
  (cr.and ((s η hη).and (cheap'.point hη))).exists
 let B:=block T w p n
 have eq:dirDist B Y=w-size Y:=by
  have e:B⊔Y=⊤:=top_unique (hB.ge.trans (sup_le_sup_left le _))
  rw [dirDist_eq_size_sup_sub,e,size_top,← P2.H.mass,q.mass_obj]
 have tra:dirDist B Y≤η+dirDist A' Y:=
  (dirDist_triangle ..).trans (add_le_add ((dirDist_le_dist ..).trans dr) le_rfl)
 have fee:d.fee A' Y≤η*d.cost+η:=
  (dirDist_triangle _ (d.sp B) _).trans (add_le_add
   ((d.fee_le ha.visible (cheap'.visible n)).trans (mul_le_mul_of_nonneg_right
    ((dirDist_le_dist ..).trans ((dist_comm ..).trans_le dr)) d.cost_nonneg))
   ((dirDist_mono le_rfl (d.sp_mono q.k_rat.visible hy.visible le)).trans bare))
 rw [← eq]
 refine (mul_le_mul_of_nonneg_left lo (dirDist_nonneg ..)).trans
  ((mul_le_mul_of_nonneg_right tra d.cost_nonneg).trans ?_)
 have bound:=d.excess_le ha hy
 unfold Depth.excess at bound
 linarith only [r,fee,bound,(abs_le.mp c).1,
  cutDeg_nonpos (A'⊓Y),cutDeg_nonpos (A'⊔Y),
  mul_le_mul_of_nonneg_left hi hη.le]
omit [Shifts A] [T.Good] [H.Good A] in
private lemma chi_pull (q:Lens T w z) {Y:Cut q.glass} (hy:Rational Y) (b:ℝ):
  cutChi (pullCut (faceπ q.k) Y) b=cutChi Y b+cutChi q.k b:=by
 let π:T.obj w ⟶ q.glass:=faceπ q.k
 have bot:pullCut π ⊥=q.k:=q.k_rat.pull_faceπ_bot
 have deg:=(rational_bot _).cutDeg_pull_epi π
 rw [bot,cutDeg_bot,zero_add] at deg
 change cutChi (pullCut π Y) _=_
 unfold cutChi
 rw [size_pullCut,pushCut_top_of_epi,top_inf_eq,bot,hy.cutDeg_pull_epi,deg]
 ring
omit [Shifts A] [T.Good] [H.Good A] in
lemma H0_glass {q:Lens T w z} {Y} (hy:Rational Y) (le:q.k≤Y) (b:ℝ):
  cutChi Y b≤H0 q.glass b+cutChi q.k b:=by
 have h:=hy.push (faceπ q.k)
 have k:=chi_pull q h b
 rw [pullCut_pushCut,q.k_rat.pull_faceπ_bot,sup_eq_right.mpr le] at k
 exact k.trans_le (add_le_add (h.le_H0 _) le_rfl)
variable (T w z F)
lemma slopes {b:ℝ} (hb:b<z.R*w) : ∀ᶠ q in focus T w z F,SlopesGE q.glass b:=by
 by_cases hw:0<w
 swap
 · exact Eventually.of_forall (fun q => (hw q.wp).elim)
 obtain ⟨t,ht,h⟩:=exists_between (max_lt hw ((div_lt_iff₀' z.R_pos).mpr hb))
 obtain ⟨p,hp,hF,rfl⟩:=exists_mass F ((le_max_left ..).trans ht.le)
 filter_upwards [gain T w z hp hF h (sub_pos.mpr ((le_max_right ..).trans_lt ht))] with q gain
 refine le_antisymm ?_ (H1_nonneg ..)
 unfold H1
 refine sub_nonpos.mpr (H0_le_cuts fun Y hy => ?_)
 have le:q.k≤pullCut (faceπ q.k) Y:=
  q.k_rat.pull_faceπ_bot.ge.trans (pullCut_mono _ bot_le)
 have c:=gain _ (hy.pull _) le
 rw [sub_sub_cancel,mul_div_cancel₀ _ z.R_pos.ne'] at c
 have yp:=chi_pull q hy (-b)
 unfold cutChi at yp
 rw [q.sz] at yp
 unfold cutChi H.chi
 rw [q.glass_mass,show deg q.glass = -cutDeg q.k from deg_face q.k]
 linarith only [c,yp]
lemma deviation_lim:
  Tendsto (fun q => deviation q.glass (z.R*w)/q.m) (focus T w z F) (𝓝 0):=by
 let c:=z.R*w
 refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall
  (fun q => hb.trans_le (div_nonneg (deviation_nonneg ..) q.pos.le)), ?_⟩
 intro ε he
 have lt:c-ε/3<c:=sub_lt_self _ (by positivity)
 filter_upwards [slopes T w z F lt,(cost_lim T w z F).eventually
  (gt_mem_nhds (show c<c+ε/3 by linarith only [he]))]
  with q (h:H1 q.glass (-(c-ε/3))=0) (d : -cutDeg q.k/q.m<_)
 have le:=H1_sub_H1_le q.glass (neg_le_neg lt.le)
 rw [h,q.glass_mass] at le
 have eq:=H0_sub_H1 q.glass (-c)
 rw [H.chi,q.glass_mass,show deg q.glass = -cutDeg q.k from deg_face q.k] at eq
 change deviation _ c/_<_
 rw [deviation,div_lt_iff₀ q.pos]
 linarith only [eq,le,(div_lt_iff₀ q.pos).mp d]
lemma focused {x:ℝ} (g:F.G) {B:ℕ → FreqBox}
  (hB:ThinBox x B) (hw:0<w):
  Tendsto (fun n =>
   let P:=(B n).pole (.single F g)
   deviation (face (T.cut w P)) (Real.exp x*w)/P.width)
   atTop (𝓝 0):=by
 obtain ⟨a,rfl⟩:=F.surjective_res g
 let z:TimeAxis:=⟨x,a⟩
 refine tendsto_iff_forall_eventually_mem.mpr fun S hS => ?_
 simpa only [kernel_pulse,FreqBox.width_pole_single,FreqBox.mu_pulse] using!
  pass_pulse (P:=fun p => deviation (face (T.kernel w p)) (z.R*w)/p.mu∈S)
   ((deviation_lim T w z F).eventually hS) hw hB
end Lens
end BSD.P2.Tape.K10.Far
end CurveBSD
end
end
noncomputable section
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
open Film MeasureTheory
variable {F:Level}
private lemma opens {m:Mesh} (s:Step F m):
  ∃ q : Profile, q.Lsc ∧ q ≤ s.prof ∧ q.mu = s.prof.mu := by
 let C i:=(m.stripe (F:=F) i).cell
 have l i:(C i).openProfile.Lsc:=
  ⟨⟨(C i).openProfile_nonneg,(C i).compact_openProfile⟩,
   (C i).lowerSemicontinuous_openProfile⟩
 refine ⟨∑ i∈s.supp,s.h i•(C i).openProfile,
  Profile.Lsc.sum (fun i _ => (l i).smul (s.nn _)),
  Finset.sum_le_sum (fun i _ =>
   smul_le_smul_of_nonneg_left ((C i).openProfile_le .left) (s.nn i)), ?_⟩
 simp_rw [Step.prof,Stripe.packet,Profile.mu_sum,Profile.mu_smul,
  TimeCell.mu_openProfile,TimeCell.mu_profile]
 rfl
open scoped Profile.MassTopology
private lemma step {p:Profile} (hp:0≤p) (hF:p.AtLevel F)
    {ε C:ℝ} (he:0<ε) (hc:1<C):
    ∃ (m:Mesh) (s:Step F m),s.prof.mu=p.mu∧dist p s.prof≤ε∧m.d≤ε ∧
      ∀ i, ∃ z∈closure (m.stripe i).set,s.h i≤C*p z:=by
  obtain ⟨u,hu,cov⟩:=Profile.exists_steps hp hF Mesh.tendsto_test
  have mesh:=Mesh.tendsto_test.eventually_le_const he
  rcases (Profile.mu_nonneg hp).eq_or_lt with hz|pos
  · obtain ⟨n,hn⟩:=mesh.exists
    refine ⟨_,(u n).scale (a:=0) le_rfl, ?_, ?_,hn,fun i => ?_⟩
    · rw [Step.scale_prof,zero_smul,Profile.mu_zero,hz]
    · rw [Step.scale_prof,zero_smul,Profile.dist_mass,sub_zero,abs_of_nonneg hp, ← hz]; exact he.le
    · obtain ⟨z,hz,_⟩:=cov n i
      exact ⟨z,hz,by rw [Step.scale_h,zero_mul]
                     exact mul_nonneg (zero_lt_one.trans hc).le (hp z)⟩
  have mu:=(Profile.continuous_mu.tendsto p).comp hu
  have a:=(tendsto_const_nhds (x:=p.mu)).div mu pos.ne'
  rw [div_self pos.ne'] at a
  have r:=(tendsto_const_nhds (x:=p)).dist (a.smul hu)
  rw [one_smul,dist_self] at r
  obtain ⟨n,hn,pn,an,rn⟩:=(mesh.and ((mu.eventually (lt_mem_nhds pos)).and
    ((a.eventually_le_const hc).and (r.eventually_le_const he)))).exists
  change 0<(u n).prof.mu at pn
  refine ⟨_,(u n).scale (div_nonneg pos.le pn.le),?_,by rwa [Step.scale_prof],hn,fun i => ?_⟩
  · rw [Step.scale_prof,Profile.mu_smul,div_mul_cancel₀ _ pn.ne']
  · obtain ⟨z,hz,k⟩:=cov n i
    exact ⟨z,hz,mul_le_mul an k ((u n).nn _) (zero_lt_one.trans hc).le⟩
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good] (w:ℝ)
private lemma polish_aux (E:Level) {p:Profile} (hp:0≤p)
  {ε C:ℝ} (he:0<ε) (hc:1<C):
  ∃ q:Profile,q.Lsc∧q.mu=p.mu∧dist p q≤ε∧Free (block T w q) ∧
   ∀ x, ∃ y,CloseTime E ε y x∧q x≤C*p y:=by
 obtain ⟨L,hL⟩:=p.level
 obtain ⟨F,e,l⟩:=exists_ge_ge E L
 obtain ⟨m,s,a,d,len,cov⟩:=step hp (hL.mono l) he hc
 obtain ⟨q,hq,le,eq⟩:=opens s
 have dz:dist s.prof q=0:=by
  rw [Profile.dist_mass,abs_of_nonneg (sub_nonneg.mpr le),Profile.mu_sub,eq,sub_self]
 refine ⟨q,hq,eq.trans a,(dist_triangle ..).trans ((add_le_add d dz.le).trans_eq (add_zero _)), ?_,?_⟩
 · have e:block T w s.prof=block T w q:=by
    funext n
    refine dist_le_zero.mp ((T.dist_kernel_le _
     ((Profile.right_nonneg ..).mpr s.prof_nonneg)
     ((Profile.right_nonneg ..).mpr hq.nonneg)).trans ?_)
    rw [← Profile.dist_mass,Profile.dist_right,dz]
   rw [← e]
   exact T.low_step s w
 · intro x
   have hx:=m.mem_stripe F x
   obtain ⟨y,hy,h⟩:=cov (m.index F x)
   refine ⟨y,CloseTime.mono ?_ e len,(le x).trans ((s.prof_on hx).trans_le h)⟩
   replace hx:=subset_closure hx
   rw [Stripe.mem_closure] at hx hy
   refine ⟨?_,hy.2.trans hx.2.symm⟩
   rw [abs_le, ← m.stripe_len (m.index F x),Stripe.len]
   constructor <;> linarith only [hx.1.1,hx.1.2,hy.1.1,hy.1.2]
lemma polish {p:Profile} (hp:0≤p) {ε:ℝ} (he:0<ε):
  ∃ q:Profile,q.Lsc∧q.mu=p.mu ∧
   dist (T.kernel w p) (T.kernel w q)≤ε∧Free (block T w q):=by
 obtain ⟨q,hq,a,d,h,_⟩:=polish_aux T w Classical.ofNonempty hp he one_lt_two
 exact ⟨q,hq,a,(T.dist_kernel_le w hp hq.nonneg).trans (by rwa [← Profile.dist_mass]),h⟩
variable {X:A.C} [Neutral X]
private lemma better (t:Test X) {ε} (he:0<ε):
  ∃ s:Test X,s.p.Lsc∧s.loss=t.loss∧s.radius=t.radius∧s.charge=t.charge ∧
   ∀ z,dist (t.rect T w z) (s.rect T w z)≤ε:=by
 obtain ⟨F,h,g⟩:=t.margin
 obtain ⟨c,hc,lt,b⟩:=g.height
 obtain ⟨k,hk,kh⟩:=exists_between lt
 obtain ⟨a,ha,ak⟩:=exists_between hk
 obtain ⟨η,hη,r⟩:=shrink (P2.H.mass X) he
 have C:1<a/c:=(one_lt_div hc).mpr ha
 have pos:=zero_lt_one.trans C
 obtain ⟨p,hp,eq,d,_,safe⟩:=
  polish_aux T w F t.basic.nonneg (lt_min hη (sub_pos.mpr kh)) C
 have mar:Margin t.target.f p t.e:=by
  refine ⟨F,k,hc.trans hk,⟨a,hc.trans ha,ak,fun x => ?_⟩,
   fun G z y x hx u B hB le => ?_⟩
  · obtain ⟨v,_,hv⟩:=safe x
    exact hv.trans ((mul_le_mul_of_nonneg_left (b v) pos.le).trans_eq
     (div_mul_cancel₀ _ hc.ne'))
  · obtain ⟨v,cl,hv⟩:=safe x
    refine g.test G z y v (pos_of_mul_pos_right (hx.trans_le hv) pos.le)
     ((((cl.right y).right _).trans u).mono le_rfl ?_) _ hB (le.trans ?_)
    · exact le_sub_iff_add_le.mp (min_le_right ..)
    · gcongr
      exact z.R_pos.le
 refine ⟨⟨t.target,p,hp.toBasic,t.e,t.price,mar⟩,hp,?_,?_,?_,fun z => ?_⟩
 · simp [Test.loss,Test.b,eq]
 · simp [Test.radius,Test.b,eq]
 · funext z; simp [Test.charge,Test.b,eq]
 · rw [Test.rect,Test.rect]; dsimp
   rw [dist_box_left]
   refine (mul_le_mul_of_nonneg ?_ (sub_le_self _ (size_nonneg _)) dist_nonneg
    (mass_nonneg _)).trans r
   refine (T.dist_kernel_le w ((Profile.right_nonneg ..).mpr t.basic.nonneg)
    ((Profile.right_nonneg ..).mpr hp.nonneg)).trans ?_
   rw [← Profile.dist_mass,Profile.dist_right]
   exact (le_min_iff.mp d).1
lemma polish_tests (ts:List (Test X)) {ε} (he:0<ε):
  ∃ us:List (Test X),(∀ t∈us,t.p.Lsc)∧loss us=loss ts∧variance us=variance ts ∧
   bill us=bill ts ∧ ∀ Y,Solution T w us Y → ∃ Z,Solution T w ts Z∧dist Z Y≤ε:=by
 induction ts generalizing ε with
 | nil =>
   exact ⟨[],by simp,rfl,rfl,rfl,fun Y h => ⟨Y,h,by simpa using he.le⟩⟩
 | cons t ts ih =>
   obtain ⟨s,ls,m,n,b,near⟩:=better T w t (half_pos he)
   obtain ⟨us,lu,f,g,k,H⟩:=ih (half_pos he)
   refine ⟨s::us,by simpa using And.intro ls lu,by simp [m,f],by simp [n,g],
    by funext; simp [b,k], ?_⟩
   intro Y hy
   cases hy; rename_i z _ h
   obtain ⟨Z,p,q⟩:=H _ h
   exact ⟨_,.cons _ z p,(dist_inf_le_add ..).trans
    ((add_le_add (near z) q).trans_eq (add_halves _))⟩
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Filter Topology CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
variable {A:Arith} {X:A.C}
namespace Lens
variable {T:Tape A} {w:ℝ} {z:TimeAxis} (q:Lens T w z)
abbrev shield (X:A.C):=cylL q.k X
abbrev arrow (X:A.C):T.obj w ⊗ X ⟶ q.glass ⊗ X:=H.faceπ q.k ▷ X
abbrev proj (Y:Cut (T.obj w ⊗ X)):=pushCut (q.arrow X) Y
abbrev pull (V:Cut (q.glass ⊗ X)):=pullCut (q.arrow X) V
structure Pair (X:A.C) where
 source:Fees (T.obj w ⊗ X)
 dest:Fees (q.glass ⊗ X)
 bot:dest.due ⊥=0
 depth_eq:source.depth=dest.depth
 compat {V}:Rational V → source.due (q.pull V)=dest.due V
instance:Zero (q.Pair X) where
 zero:=⟨0,0,rfl,rfl,fun _ => rfl⟩
def Pair.plus {q:Lens T w z} (p r:q.Pair X) (h:p.dest.depth.Coprm r.dest.depth):
  q.Pair X:=
 ⟨p.source.plus r.source (by rwa [p.depth_eq,r.depth_eq]),p.dest.plus r.dest h,
  by simp [Fees.plus,p.bot,r.bot],congrArg₂ (· + ·) p.depth_eq r.depth_eq,
  fun hv => congrArg₂ (· + ·) (p.compat hv) (r.compat hv)⟩
lemma shield_rat (X:A.C):Rational (q.shield X):=
 q.k_rat.tensor (rational_top X)
lemma pull_bot (X:A.C):q.pull ⊥=q.shield X:=by
 rw [pull, ← bot_tensorCut _ (⊤:Cut X),arrow,pullCut_whiskerRight,
   q.k_rat.pull_faceπ_bot]
 rfl
lemma pull_proj (Y:Cut (T.obj w ⊗ X)):
  q.pull (q.proj Y)=q.shield X⊔Y:=by
 rw [pull,proj,pullCut_pushCut, ← q.pull_bot]
lemma pull_cyl (x:Cut X):
  q.pull (cylR _ x)=box q.k x:=by
 have e:q.proj (cylR _ x)=cylR _ x:=by
  rw [proj,arrow,cylR,cylR,pushCut_whiskerRight,pushCut_top_of_epi]
 rw [← e,pull_proj]
 rfl
lemma dist_box (x:Cut X) (Y:Cut (T.obj w ⊗ X)):
  dist (box q.k x) (q.shield X⊔Y)≤dist (cylR _ x) (q.proj Y):=by
 rw [← q.pull_cyl, ← q.pull_proj]
 exact dist_pullCut_le ..
variable [Shifts A] [T.Good] [H.Good A]
def single [Bundle X] (d:Depth A) {x:Cut X} (hx:Visible x):q.Pair X where
 source:=Fees.single d (box q.k x)
 dest:=Fees.single d (cylR _ x)
 bot:=by simp [Fees.single,d.sp_eq (rational_bot _),Depth.spec_bot]
 depth_eq:=rfl
 compat {V} hv:=by
  simp only [Fees.single]
  rw [← q.pull_cyl]
  exact d.fee_pull _ hv.visible (((rational_top _).visible).tensor hx)
lemma projected [Neutral X] (p:q.Pair X) {Y:Cut (T.obj w ⊗ X)} (hy:Rational Y):
  cutDeg Y-p.source.due Y+q.ξ*size (Y⊓q.shield X) ≤
   cutDeg (q.proj Y)-p.dest.due (q.proj Y):=by
 have vp (V:Cut (q.glass ⊗ X)) (hv:Rational V):
   cutDeg (q.pull V)-p.source.due (q.pull V) =
    cutDeg V-p.dest.due V+deg (Limits.kernel (q.arrow X)):=by
  rw [p.compat hv,pull,hv.cutDeg_pull_epi]
  abel
 have c:=p.source.super hy (q.shield_rat X)
 have k:=vp ⊥ (rational_bot _)
 rw [q.pull_bot,p.bot,cutDeg_bot] at k
 rw [k,sup_comm, ← q.pull_proj Y,vp _ (hy.push _)] at c
 have sl:=kernel_chi_cyl T w q.lsc (hy.inf (q.shield_rat X)) inf_le_right
 rw [cutChi] at sl
 linarith only [sl,c,p.source.nonneg (Y⊓q.shield X)]
structure Sharp (X:A.C) (ε:ℝ):Prop where
 tiny:q.m*P2.H.mass X + |1-q.ξ/q.m/z.R| * (w*P2.H.mass X)≤ε
 err:deviation q.glass (z.R*w)/z.R*P2.H.mass X≤q.m*ε
 small:q.m≤1
variable (T w z) in
lemma sharp (X:A.C) {ε:ℝ} (he:0<ε):
  ∀ᶠ q in deep T w z,q.Sharp X ε:=by
 obtain ⟨F⟩:=(inferInstance:Nonempty Level)
 have a:=(tendsto_m T w z F).mono_left (deeper F)
 have b:=(ratio T w z F).mono_left (deeper F)
 have c:=(deviation_lim T w z F).mono_left (deeper F)
 have h:=(a.mul_const (P2.H.mass X)).add
  (((b.div_const z.R).const_sub 1).abs.mul_const (w*P2.H.mass X))
 have d:=(c.div_const z.R).mul_const (P2.H.mass X)
 simp only [div_self z.R_pos.ne',sub_self,abs_zero,zero_mul,add_zero] at h
 simp only [zero_div,zero_mul] at d
 filter_upwards [h.eventually (ge_mem_nhds he),d.eventually (ge_mem_nhds he),
  a.eventually (ge_mem_nhds zero_lt_one)] with q t e s
 refine ⟨t, ?_,s⟩
 rw [mul_comm q.m, ← div_le_iff₀ q.pos,mul_div_right_comm,div_right_comm]
 exact e
variable {q} in
lemma Sharp.chi [Neutral X] {ε:ℝ} (hs:q.Sharp X ε) (p:q.Pair X)
  {Y:Cut (T.obj w ⊗ X)} (hy:Rational Y):
  (cutDeg Y-p.source.due Y)/z.R+q.m*(size Y-ε) ≤
   (cutDeg (q.proj Y)-p.dest.due (q.proj Y))/z.R:=by
 let U:=Y⊓q.shield X
 have h:=size_cut_le (q.proj Y)
 rw [mass_tensor,q.glass_mass,proj,size_pushCut, ← pull,q.pull_bot] at h
 have s:=size_cut_le U
 rw [mass_tensor,q.mass_obj] at s
 have l:size Y-ε≤q.ξ/q.m/z.R*size U:=by
  linarith only [h,hs.tiny,mul_le_mul (le_abs_self (1-q.ξ/q.m/z.R)) s
   (size_nonneg U) (abs_nonneg _)]
 rw [le_div_iff₀ z.R_pos,add_mul,div_mul_cancel₀ _ z.R_pos.ne']
 refine le_trans (add_le_add le_rfl ?_) (q.projected p hy)
 have:=q.pos
 have:=z.R_pos
 field_simp at l
 rw [mul_comm q.m]
 exact l
end Lens
end BSD.P2.Tape.K10.Far
end CurveBSD
end
namespace CurveBSD.BSD.H.Row
open Mat Flat
open scoped Classical ENNReal
variable {P I J K:Type} [Fintype I] [Field K] {A B C D:Shape J}
def tray (x:I → Mat A B K):Mat (A*gray I) B K:=
 fun j => Matrix.of fun a b => x a.2 j a.1 b
lemma tray_right (x:I → Mat A B K) (b:Mat B D K):
  tray (fun i => (Mat.mm (x i) b))=(Mat.mm (tray x) b):=rfl
lemma tray_left (a:Mat C A K) (x:I → Mat A B K):
  tray (fun i => (Mat.mm a (x i)))=(Mat.mm (((Mat.kron a 1))) (tray x)):=by
 apply Mat.ext; rintro j ⟨c,i⟩ b
 simp [mm_apply,Matrix.mul_apply,tray,Matrix.one_apply]
 refine Eq.trans ?_ (Fintype.sum_prod_type (fun p:A j×(gray I:Shape J) j =>
  if i=p.2 then a j c p.1*x p.2 j p.1 b else 0)).symm
 simp
namespace Market
lemma w_reindex (n:Market J P K)
  {F:Deck P A} {H:Deck P C} (G:Deck P B) {d s}
  (e:Reindex A C) (he:F.Inlay H (fun j => e j))
  (x:Mat A B K) (y:Mat C B K) (hy : ∀ j a b,y j (e j a) b=x j a b):
  n.w d s H G y=n.w d s F G x:=by
 have eq:y=(Mat.mm (graph K (fun j => e j)) x):=by
  apply Mat.ext; intro j c b
  obtain ⟨a,rfl⟩:=(e j).surjective c
  rw [mm_apply,hy,graph_mul_apply _ (e j).injective]
 rw [eq,w,w,Deck.cost_inlay_left n.p he]
variable (n:Market J P K)
 (S:Deck P (gray I:Shape J)) (d:ℝ)
 (F:Deck P A) (G:Deck P B) (H:Deck P C) (L:Deck P D)
def taste (x:I → Mat A B K):=n.w d 0 (F.prod S) G (tray x)
variable {n S d F G H L}
lemma taste_mono (h:n.Plain S) (hd:0<d) {a:Mat C A K} {b:Mat B D K}
  (ha:n.Free H F a) (hb:n.Free G L b) (x:I → Mat A B K):
  n.taste S d H L (fun i => (Mat.mm a ((Mat.mm (x i) b))))≤n.taste S d F G x:=by
 rw [taste,tray_left,tray_right]
 exact ((ha.kron h.id).left hd _ _).trans (hb.right hd _ _)
lemma taste_mul {x:Mat A B K} {y:I → Mat C D K}
  (hx:n.w d 0 F G x ≠ ∞) (hy:n.taste S d H L y ≠ ∞):
  n.taste S d (F.prod H) (G.prod L) (fun i => Mat.kron x (y i))=n.w d 0 F G x*n.taste S d H L y:=by
 have k:=w_kron hx hy
 rw [add_zero] at k
 refine Eq.trans ?_ k
 symm; refine n.w_reindex _ (.assoc _ _ _) (F.inlay_assoc H S) _ _ ?_
 exact fun _ _ _ => rfl
end Market
structure Stereo (m:Hub J K) (P:Type) where
 p:J → TF P K
 inc:Base → P
 compat (j) (a:Ten Base K):p j (a.push inc)=m.p j a
namespace Stereo
variable {m:Hub J K} (g:Stereo m P)
abbrev market:Market J P K:=⟨m.u,g.p⟩
lemma cost (F:Deck Base A) (G:Deck Base B) (x:Mat A B K):
  (F.map g.inc).cost (G.map g.inc) g.market.p x=F.cost G m.p x:=by
 funext j
 rw [Deck.cost,Deck.cost,Deck.tensor_map]; exact g.compat ..
lemma free {F:Deck Base A} {G:Deck Base B} {x:Mat A B K}
  (h:m.Free F G x):g.market.Free (F.map g.inc) (G.map g.inc) x:=by
 rw [Market.Free,g.cost]; exact h
variable (r:Pulse m) (S:Format P I)
abbrev shelf:Deck P (gray I:Shape J):=Deck.full fun _ => S
def hear (F:Col m A) (G:Col m B) (x:I → Mat A B K):=
 g.market.taste (shelf S) r.d (F.deck.map g.inc) ((G.deck.atPos r.remote).map g.inc) x
lemma bid (F:Col m A) (G:Col m B) (x:Mat A B K):
  r.bid F G x=g.market.w r.d 0 (F.deck.map g.inc) ((G.deck.atPos r.remote).map g.inc) x:=by
 rw [Market.w,g.cost]; rfl
variable {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
lemma mono (x:I → Mat A B K) {a b} (ha:H.Free F a) (hb:G.Free L b):
  g.hear r S H L (fun i => (Mat.mm a ((Mat.mm (x i) b))))≤g.hear r S F G x:=
 Market.taste_mono (g.market.plain_full _) r.pos (g.free ha.raw) (g.free (hb.place _)) x
lemma perm {e:Reindex A C} {f:Reindex B D}
  (he:H.Free F (e.mat K)) (hf:L.Free G (f.mat K))
  (x:I → Mat A B K) (y:I → Mat C D K)
  (h : ∀ i j a b,x i j a b=y i j (e j a) (f j b)):
  g.hear r S F G x=g.hear r S H L y:=by
 apply le_antisymm
 · apply le_trans _ (g.mono r S y he.tr hf)
   have:(fun i => (Mat.mm ((e.mat K).tr) ((Mat.mm (y i) (f.mat K)))))=x:=by funext i; apply Mat.ext; intro j a b; simp [h]
   rw [this]
 · apply le_trans _ (g.mono r S x he hf.tr)
   have:(fun i => (Mat.mm (e.mat K) ((Mat.mm (x i) ((f.mat K).tr)))))=y:=by funext i; apply Mat.ext; intro j a b; simp [h]
   rw [this]
lemma cross {x:Mat A B K} {z:I → Mat C D K}
  (hx:r.FiniteBid F G x) (hz:g.hear r S H L z ≠ ∞):
  g.hear r S (F.prod H) (G.prod L) (fun i => Mat.kron x (z i)) =
   r.bid F G x*g.hear r S H L z:=by
 rw [hear,g.bid]
 have k:=hx.ne
 rw [g.bid] at k
 simp only [Col.prod,Deck.atPos,Deck.map_prod]
 exact Market.taste_mul k hz
def play (x:I → Mat A B K):=g.hear r S (m.here A) (m.here B) x
lemma play_eq (x:I → Mat A B K):
  g.play r S x =
   g.market.taste (shelf S) r.d (.leg (g.inc 0) _) (.leg (g.inc r.remote) _) x:=by
 have h (A:Shape J) (f:Base → P):
   (Deck.leg (f 0) A).Inlay ((m.here A).deck.map f) (fun _ a => a):=by
  rw [← Deck.map_leg]
  exact Deck.Inlay.map (by intro j p a b; simp) _
 have a:=(h A g.inc).prod (shelf (J:=J) S).inlay_id
 have b:=h B (fun z => g.inc (z+r.remote))
 dsimp only [play,hear,Market.taste,Market.w,Deck.atPos]
 rw [Deck.map_map]
 congr 1
 simpa using Deck.cost_inlay g.market.p a b (tray x)
end Stereo
end CurveBSD.BSD.H.Row
section
open Filter
namespace CurveBSD
open Filter Set Topology
namespace BSD.H.Restrict
open SharedCat P2 P2.Score P2.Primary
structure Plate (u:Ultrafilter ℕ) where
 I:Type
 n:I → ℕ
 v:Ultrafilter I
 tendsto:Tendsto n ↑v ↑u
structure Lens (Y:Type) where
 C:Y
 w:ℝ
 w_pos:0<w
 Δ:ℝ
 Δ_pos:0<Δ
namespace Lens
variable {Y:Type} (R:Lens Y)
 [CompleteLattice Y]
def zoom (g:Score Y):Score Y:=g.scale R.Δ⁻¹
abbrev Piece:=Iic R.C
variable [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
def sample (g:Score Y):Score R.Piece:=(R.zoom g).restrict R.C
def rank:ℝ:=R.w*size R.C
def loss (g:Score Y) (a:ℝ):ℝ:=
 R.w * ∫ x,(max (a-x) 0)^2 ∂(R.sample g).law
def cross (g g':Score Y) (a t b:ℝ):ℝ:=
 R.w*((((R.sample g⊔const a)⊓const t).trace) +
  (((R.sample g'⊔const t)⊓const b).shift (-t)).trace)
def reading (g:Score Y) (a b t:ℝ):ℝ:=
 R.w*(((R.sample g⊔const a)⊓const b).call t)
end Lens
variable {u:Ultrafilter ℕ}
structure Microscope (Y:ℕ → Type) (p:Plate u) where
 row : ∀ i,Lens (Y (p.n i))
structure Relay (X:ℕ → Type) [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
  [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)] (u:Ultrafilter ℕ) where
 S:Type
 [lat:CompleteLattice S]
 [met:MetricSpace S]
 [len:LengthLattice S]
 [complete:CompleteSpace S]
 tr:Transport u (fun n => (X n)ᵒᵈ) Sᵒᵈ
noncomputable instance projection2128L77p1:BsdAux.TypeOf (@Relay.lat) := @Relay.lat
noncomputable instance projection2128L77p2:BsdAux.TypeOf (@Relay.met) := @Relay.met
noncomputable instance projection2128L77p3:BsdAux.TypeOf (@Relay.len) := @Relay.len
noncomputable instance projection2128L77p4:BsdAux.TypeOf (@Relay.complete) := @Relay.complete
variable {p:Plate u} {Y:ℕ → Type} (M:Microscope Y p)
 [∀ n,CompleteLattice (Y n)]
abbrev Microscope.Piece (i):=(M.row i).Piece
def Microscope.CostLE (h : ∀ n,Y n → WithTop ℝ)
  (x : ∀ i,M.Piece i) (B:ℝ):Prop:=
 ∃ r:p.I → ℝ,
  (∀ i,h (p.n i) (x i)≤((r i*(M.row i).Δ:ℝ):WithTop ℝ)) ∧
  ∀ d,B<d → ∀ᶠ i in p.v,(M.row i).w*r i<d
variable [∀ n,MetricSpace (Y n)] [∀ n,LengthLattice (Y n)] [∀ n,CompleteSpace (Y n)]
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
structure Microscope.Sharp (W:ℝ)
  (G : ∀ n,Score (X n) → Score (Y n))
  (h : ∀ n,Y n → WithTop ℝ):Prop where
 rank:Tendsto (fun i => (M.row i).rank) ↑p.v (𝓝 W)
 cost:M.CostLE h ⊤ 0
 loss : ∀ (f : ∀ n,Score (X n)) (a b:ℝ),a≤b →
  (∀ n,const a≤f n∧f n≤const b) →
  Tendsto (fun i => (M.row i).loss (G _ (f (p.n i))) a) ↑p.v (𝓝 0)
 cross : ∀ (f g : ∀ n,Score (X n)) (a t b:ℝ),a≤t → t≤b →
  (∀ n,const a≤f n∧f n≤const b) →
  (∀ n,const a≤g n∧g n≤const b) →
  ∀ ε:ℝ,0<ε → ∀ᶠ i in p.v,
   (M.row i).cross (G _ (f (p.n i))) (G _ (g (p.n i))) a t b ≤
    (f (p.n i)⊔g (p.n i)).trace+ε
def Relay.Sees (R:Relay X u) (G : ∀ n,Score (X n) → Score (Y n)):Prop:=
 ∀ (f : ∀ n,Score (X n)) (a b:ℝ),a≤b →
  (∀ n,const a≤f n∧f n≤const b) →
  ∀ t,Tendsto (fun i => (M.row i).reading (G _ (f (p.n i))) a b t) ↑p.v
   (𝓝 ((R.tr.send fun n => (f n).op).op.call t))
end BSD.H.Restrict
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Set Filter Topology
namespace BSD.H.Restrict
open SharedCat
private lemma factor {L:Type} [Lattice L] [BoundedOrder L]
  (s:L → ℝ) (sb:s ⊥=0) (sm:Monotone s)
  (sv : ∀ x y,s (x⊓y)+s (x⊔y)=s x+s y):
  ∃ (T:Type) (_:Lattice T) (_:BoundedOrder T)
   (_:MetricSpace T) (_:LengthLattice T)
   (q:BoundedLatticeHom L T),
   Function.Surjective q ∧ ∀ x,size (q x)=s x:=by
 let R (x y : L) := s x ≤ s (x ⊓ y)
 have mono {x y} (h : R x y) : s x ≤ s y := le_trans h (sm inf_le_right)
 have ofle {x y:L} (h:x≤y):R x y:=by simp [R,inf_eq_left.mpr h]
 have dual {x y} : R x y ↔ s (x ⊔ y) ≤ s y := by
  unfold R; constructor <;> intro h <;> linarith only [h,sv x y]
 have left {x y z:L} (h:x≤y) (k:R y z):R x z:=
  dual.mpr ((sm (sup_le_sup h le_rfl)).trans (dual.mp k))
 have right {x y z:L} (h:R x y) (k:y≤z):R x z:=
  le_trans h (sm (inf_le_inf le_rfl k))
 have trans {x y z} (h:R x y) (k:R y z):R x z:=
  le_trans h (le_trans (left inf_le_right k)
   (sm (inf_le_inf inf_le_left le_rfl)))
 have meet {x y z} (h:R x y) (k:R x z):R x (y⊓z):=by
  unfold R
  rw [← inf_assoc]
  exact le_trans h (left inf_le_left k)
 have join {x y z} (h:R x z) (k:R y z):R (x⊔y) z:=by
  rw [dual,sup_assoc]
  exact le_trans (dual.mp (right h le_sup_right)) (dual.mp k)
 let A (x:L):={z | R z x}
 let T:=range A
 let q (x:L):T:=⟨A x,x,rfl⟩
 let p (a:T):=a.2.choose
 have qp (a:T):q (p a)=a:=Subtype.ext a.2.choose_spec
 have qle {x y}:q x≤q y ↔ R x y:=
  ⟨fun h => h (ofle le_rfl),fun h _ k => trans k h⟩
 have qmono:Monotone q:=fun _ _ h => qle.mpr (ofle h)
 have qmeet {a:T} {x y} (hx:a≤q x) (hy:a≤q y):a≤q (x⊓y):=by
  rw [← qp a,qle] at hx hy ⊢
  exact meet hx hy
 have qjoin {a:T} {x y} (hx:q x≤a) (hy:q y≤a):q (x⊔y)≤a:=by
  rw [← qp a,qle] at hx hy ⊢
  exact join hx hy
 let:Lattice T:={
  (inferInstance:PartialOrder T) with
  inf:=fun a b => q (p a⊓p b)
  sup:=fun a b => q (p a⊔p b)
  inf_le_left:=fun a _ => le_trans (qmono inf_le_left) (qp a).le
  inf_le_right:=fun _ b => le_trans (qmono inf_le_right) (qp b).le
  le_sup_left:=fun a _ => le_trans (qp a).ge (qmono le_sup_left)
  le_sup_right:=fun _ b => le_trans (qp b).ge (qmono le_sup_right)
  le_inf:=fun a b c h k => qmeet (h.trans (qp b).ge) (k.trans (qp c).ge)
  sup_le:=fun a b _ h k => qjoin (le_trans (qp a).le h) (le_trans (qp b).le k) }
 let:BoundedOrder T:={
  bot:=q ⊥
  top:=q ⊤
  bot_le:=fun a => le_trans (qmono bot_le) (qp a).le
  le_top:=fun a => le_trans (qp a).ge (qmono le_top) }
 have sq (x):s (p (q x))=s x:=
  le_antisymm (mono (qle.mp (qp _).le)) (mono (qle.mp (qp _).ge))
 have hs:IsSize (fun a => s (p a)):=by
  refine ⟨(sq _).trans sb, ?_, ?_⟩
  · intro a b h
    rw [← qp a, ← qp b] at h
    have h₁:=qle.mp h.le
    have h₂ : ¬ R (p b) (p a):=mt qle.mpr h.not_ge
    unfold R at h₂
    rw [inf_comm] at h₂
    exact lt_of_le_of_lt h₁ (not_le.mp h₂)
  · intro a b
    exact (congrArg₂ (· + ·) (sq _) (sq _)).trans (sv ..)
 let Q:BoundedLatticeHom L T:={
  toFun:=q
  map_inf':=fun _ _ => le_antisymm (le_inf (qmono inf_le_left) (qmono inf_le_right))
   (qmeet inf_le_left inf_le_right)
  map_sup':=fun _ _ => le_antisymm (qjoin le_sup_left le_sup_right)
   (sup_le (qmono le_sup_left) (qmono le_sup_right))
  map_bot':=rfl
  map_top':=rfl }
 exact ⟨T,_,_,hs.metricSpace,hs.lengthLattice,Q,fun a => ⟨_,qp a⟩,sq⟩
variable {I:Type}
private lemma diagonal {l:Filter I} {N:I → ℕ} (hl:Tendsto N l atTop)
  {P:ℕ → I → Prop} (hp : ∀ k, ∀ᶠ n in l,P k n):
  ∃ f,Tendsto f l atTop ∧ ∀ᶠ n in l,P (f n) n:=by
 classical
 let f n:=Nat.findGreatest (fun k => P k n) (N n)
 refine ⟨f,tendsto_atTop.mpr fun k => ?_,?_⟩
 · filter_upwards [hp k,hl.eventually (eventually_ge_atTop k)] with n hn hkn
   exact Nat.le_findGreatest hkn hn
 · filter_upwards [hp 0] with n hn
   exact Nat.findGreatest_spec (P:=fun k => P k n) (Nat.zero_le (N n)) hn
section
variable {v:Ultrafilter I}
lemma ul_bdd {g:I → ℝ} {a b:ℝ} (h : ∀ᶠ n in v,g n∈Icc a b):
  ∃ r,Tendsto g ↑v (𝓝 r):=
 let ⟨r,_,hr⟩:=isCompact_Icc.ultrafilter_le_nhds (v.map g)
  (le_principal_iff.mpr h)
 ⟨r,hr⟩
section
variable {L:I → Type} [∀ i,Lattice (L i)] [∀ i,BoundedOrder (L i)]
structure Pool (v:Ultrafilter I) (s : ∀ i,L i → ℝ) where
 T:Type
 [lat:CompleteLattice T]
 [met:MetricSpace T]
 [len:LengthLattice T]
 [complete:CompleteSpace T]
 q:BoundedLatticeHom (∀ i,L i) T
 surj:Function.Surjective q
 size_limit : ∀ x,Tendsto (fun i => s i (x i)) ↑v (𝓝 (size (q x)))
noncomputable instance projection2130L142p1:BsdAux.TypeOf (@Pool.lat) := @Pool.lat
noncomputable instance projection2130L142p2:BsdAux.TypeOf (@Pool.met) := @Pool.met
noncomputable instance projection2130L142p3:BsdAux.TypeOf (@Pool.len) := @Pool.len
noncomputable instance projection2130L142p4:BsdAux.TypeOf (@Pool.complete) := @Pool.complete
variable {s : ∀ i,L i → ℝ}
lemma Pool.congr (P:Pool v s) {x y} (h : ∀ᶠ i in v,x i=y i):P.q x=P.q y:=by
 suffices dist (P.q x) (P.q y)=0 by exact dist_eq_zero.mp this
 rw [LengthLattice.dist_eq,← SupHomClass.map_sup, ← InfHomClass.map_inf,sub_eq_zero]
 exact tendsto_nhds_unique (P.size_limit _) ((P.size_limit _).congr' (h.mono fun i hi => by simp [hi]))
lemma Pool.mono (P:Pool v s) {x y} (h : ∀ᶠ i in v,x i≤y i):P.q x≤P.q y:=by
 rw [← inf_eq_left,← InfHomClass.map_inf]
 exact P.congr (h.mono fun _ => inf_eq_left.mpr)
private lemma complete_aux {T:Type} [Lattice T] [BoundedOrder T] [MetricSpace T] [LengthLattice T]
  (q:BoundedLatticeHom (∀ i,L i) T)
  (hs : ∀ x,Tendsto (fun i => s i (x i)) ↑v (𝓝 (size (q x))))
  {N:I → ℕ} (hv:Tendsto N ↑v atTop) (hq:Function.Surjective q):
  CompleteSpace T:=by
 let ρ i a b:=s i (a⊔b)-s i (a⊓b)
 have lim x y:Tendsto (fun i => ρ i (x i) (y i)) ↑v (𝓝 (dist (q x) (q y))):=by
  rw [LengthLattice.dist_eq,← SupHomClass.map_sup, ← InfHomClass.map_inf]
  exact (hs _).sub (hs _)
 apply Metric.complete_of_cauchySeq_tendsto
 intro f hf
 choose x hx using fun k => hq (f k)
 have hp (k:ℕ) : ∀ᶠ n in v, ∀ m≤k,
   ρ n (x m n) (x k n)≤dist (f m) (f k)+1/(k+1:ℝ):=by
  refine (eventually_all_finite (finite_Iic k)).mpr (fun m _ => ?_)
  rw [← hx, ← hx]
  exact (lim _ _).eventually (ge_mem_nhds (lt_add_of_pos_right _ (by positivity)))
 obtain ⟨d,hd,he⟩:=diagonal hv hp
 let y (i:I):=x (d i) i
 refine ⟨q y,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
 obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hf (ε/3) (by positivity)
 filter_upwards [eventually_ge_atTop N] with m hm
 rw [← hx]
 suffices dist (q (x m)) (q y)≤ε/3+ε/3 from this.trans_lt (by linarith only [hε])
 apply le_of_tendsto (lim _ _)
 filter_upwards [he,hd.eventually (eventually_ge_atTop m),
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd).eventually
   (ge_mem_nhds (by positivity:0<ε/3))] with n he hn hε'
 exact (he m hn).trans (add_le_add (hN m hm _ (hm.trans hn)).le hε')
lemma pool {N:I → ℕ} (hv:Tendsto N ↑v atTop)
  {B:ℝ} (hb : ∀ᶠ i in v,s i ⊤≤B)
  (bot : ∀ i,s i ⊥=0) (mono : ∀ i,Monotone (s i))
  (val_eq : ∀ i x y,s i (x⊓y)+s i (x⊔y)=s i x+s i y):
  Nonempty (Pool v s):=by
 have hconv (x : ∀ i,L i) : ∃ r,Tendsto (fun i => s i (x i)) ↑v (𝓝 r):=
  ul_bdd (a:=0) (hb.mono fun i hi => ⟨(bot i).ge.trans (mono i bot_le),
   (mono i le_top).trans hi⟩)
 choose σ hs using hconv
 have sb:σ ⊥=0:=tendsto_nhds_unique (hs _) (tendsto_const_nhds.congr fun i => (bot i).symm)
 have sm:Monotone σ:=fun x y h =>
  le_of_tendsto_of_tendsto' (hs x) (hs y) fun i => mono i (h i)
 have sv (x y):σ (x⊓y)+σ (x⊔y)=σ x+σ y:=by
  apply tendsto_nhds_unique ((hs _).add (hs _))
  exact ((hs x).add (hs y)).congr fun i => (val_eq _ _ _).symm
 obtain ⟨T,_,_,_,_,q,hq,hsize⟩:=factor σ sb sm sv
 simp only [← hsize] at hs
 have:=complete_aux q hs hv hq
 exact ⟨@Pool.mk _ _ _ _ _ _ T LengthLattice.completeLattice _ _ _ q hq hs⟩
end
namespace Microscope
variable {u:Ultrafilter ℕ} {p:Plate u}
 {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)]
 [∀ n,MetricSpace (Y n)] [∀ n,LengthLattice (Y n)]
 (M:Microscope Y p)
structure Film extends Pool p.v (fun i (x:M.Piece i) => (M.row i).w*size x) where
 cofinal : ↑u≤(atTop:Filter ℕ)
lemma film (hu : ↑u≤(atTop:Filter ℕ)) {W:ℝ}
  (hr:Tendsto (fun i => (M.row i).rank) ↑p.v (𝓝 W)):
  Nonempty M.Film:=by
 refine Nonempty.map (fun P => ⟨P,hu⟩) (pool (p.tendsto.mono_right hu)
  (hr.eventually (ge_mem_nhds (lt_add_one _))) (fun i => by simp)
  (fun i _ _ h => mul_le_mul_of_nonneg_left (size_mono h) (M.row i).w_pos.le)
  (fun _ _ _ => by rw [← mul_add, ← mul_add,size_inf_add_size_sup]))
namespace Film
variable {M} (F:M.Film)
lemma dist_limit (x y):
  Tendsto (fun i => (M.row i).w*dist (x i) (y i)) ↑p.v (𝓝 (dist (F.q x) (F.q y))):=by
 simp only [LengthLattice.dist_eq,mul_sub]
 rw [← SupHomClass.map_sup, ← InfHomClass.map_inf]
 exact (F.size_limit _).sub (F.size_limit _)
lemma mass:Tendsto (fun i => (M.row i).rank) ↑p.v (𝓝 (size (⊤:F.T))):=by
 rw [← TopHomClass.map_top F.q]
 exact F.size_limit ⊤
def Good (k : ∀ n,Y n → WithTop ℝ) (X:F.T) (b:ℝ):Prop:=
 ∃ x,F.q x=X∧M.CostLE k x b
variable {F} {k : ∀ n,Y n → WithTop ℝ}
lemma Good.mono {X b c} (h:F.Good k X b) (le:b≤c):F.Good k X c:=
 let ⟨x,hx,r,hk,hr⟩:=h
 ⟨x,hx,r,hk,fun d hd => hr d (le.trans_lt hd)⟩
lemma Good.nonneg {X b} (h:F.Good k X b) (hk : ∀ n y,0≤k n y):0≤b:=by
 obtain ⟨x,_,r,hx,hr⟩:=h
 have h0 (i):0≤r i:=by
  have hi:0≤r i*(M.row i).Δ:=
   WithTop.coe_le_coe.mp (le_trans (hk _ _) (hx i))
  exact nonneg_of_mul_nonneg_left hi (M.row i).Δ_pos
 by_contra! hb
 obtain ⟨n,hn⟩:=(hr 0 hb).exists
 exact hn.not_ge (mul_nonneg (M.row n).w_pos.le (h0 n))
lemma Good.closed {X b}
  (h : ∀ ε:ℝ,0<ε → ∃ Z,dist Z X<ε∧F.Good k Z (b+ε/2)):
  F.Good k X b:=by
 obtain ⟨x,rfl⟩:=F.surj X
 let ε (m:ℕ):=1/(m+1:ℝ)
 have hε (m):0<ε m:=by unfold ε; positivity
 have hp (m):
   ∃ (z : ∀ i,M.Piece i) (r:p.I → ℝ),
    (∀ i,k (p.n i) (z i)≤((r i*(M.row i).Δ:ℝ):WithTop ℝ)) ∧
    ∀ᶠ i in p.v,(M.row i).w*dist (z i) (x i)<ε m∧(M.row i).w*r i<b+ε m:=by
  obtain ⟨_,hd,z,rfl,r,hz,hr⟩:=h (ε m) (hε m)
  exact ⟨z,r,hz,((F.dist_limit z x).eventually (gt_mem_nhds hd)).and
   (hr _ (by linarith only [hε m]))⟩
 choose z r hz hr using hp
 obtain ⟨d,hd,hp⟩:=diagonal (p.tendsto.mono_right F.cofinal) hr
 have ht:Tendsto (ε∘d) ↑p.v (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
 refine ⟨fun i => z (d i) i, ?_,fun i => r (d i) i,fun i => hz _ i, ?_⟩
 · exact dist_le_zero.mp (le_of_tendsto_of_tendsto (F.dist_limit _ _) ht
    (hp.mono fun _ hn => hn.1.le))
 · intro c hc
   filter_upwards [hp,ht.eventually (gt_mem_nhds (sub_pos.mpr hc))] with n hn hd'
   exact hn.2.trans (lt_sub_iff_add_lt'.mp hd')
end Film
end Microscope
end
end BSD.H.Restrict
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {K:Type} [Field K]
namespace Sch.FpqcEpi
variable {X Y Z:Sch R}
end Sch.FpqcEpi
namespace GS
section
variable {G H:GS R} (u:G ⟶ H)
end
variable {G H:GS K} (u:G ⟶ H)
lemma IsSmooth.of_sd [G.IsSmooth] [H.LocallyFiniteType]
  [IsSchemeTheoreticallyDominant u.scheme.left] [QuasiCompact u.scheme.left]:H.IsSmooth:=by
 let a:=algebraMap K (AlgebraicClosure K)
 have:IsSchemeTheoreticallyDominant (u.bc a).scheme.left:=Sch.sd_bc u.space a
 have:QuasiCompact (u.bc a).scheme.left:=prop_bc (@QuasiCompact) u inferInstance a
 haveI:AlgebraicGeometry.Smooth (G.bc a).scheme.hom:=
  GS.IsSmooth.onModel (G.bc a) (G.bc a).model
 have:=SmoothIntegral.reduced (G.bc a).scheme.hom
 have:=IsSchemeTheoreticallyDominant.isReduced (u.bc a).scheme.left
 have:=(H.bc a).isSmooth_ac
 exact IsSmooth.of_bc H a
local instance:IsZariskiLocalAtTarget (@Flat:MorphismProperty Scheme.{0}):=
 HasRingHomProperty.instIsZariskiLocalAtTarget (@Flat:MorphismProperty Scheme.{0})
local instance:IsZariskiLocalAtTarget (@IsFinite:MorphismProperty Scheme.{0}):=
 @HasAffineProperty.instIsZariskiLocalAtTarget _ _
  IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
local instance:IsZariskiLocalAtTarget (@IsAffineHom:MorphismProperty Scheme.{0}):=
 @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
local instance:MorphismProperty.IsStableUnderComposition (@IsAffineHom:MorphismProperty Scheme.{0}) where
 comp_mem _ _ _ _:=inferInstance
lemma FpqcExact.flat {B:GS K} {j:B ⟶ G} {q:G ⟶ H} (h:FpqcExact j q):
  Flat q.scheme.left:=
 h.prop (@Flat) inferInstance
lemma fpqcExact_of_dom [G.FiniteType] [H.IsSmooth] [IsDominant u.scheme.left]:
  FpqcExact (kerι u) u:=by
 obtain ⟨_,_⟩:=flat_surj_dom u
 exact FpqcExact.ker (Sch.fpqcEpi_flat u.space (.inl u.quasiCompact))
structure ImageFactor {A:GS K} (q:G ⟶ A) (i:A ⟶ H):Prop where
 fac:q ≫ i=u
 fpqcEpi:FpqcEpi q
 closed:IsClosedImmersion i.scheme.left
lemma LocallyFiniteType.of_closed [H.LocallyFiniteType] [IsClosedImmersion u.scheme.left]:
  G.LocallyFiniteType:=by
 have:LocallyOfFiniteType G.scheme.hom:=by rw [← Over.w u.scheme]; infer_instance
 exact ⟨G.model,this⟩
lemma exists_image [G.FiniteType] [G.IsSmooth] [H.LocallyFiniteType]:
  ∃ (A:GS K) (q:G ⟶ A) (i:A ⟶ H),ImageFactor u q i:=by
 have:=u.quasiCompact
 obtain ⟨A,q,i,_,hi,e⟩:=exists_schematic_image u
 have:=LocallyFiniteType.of_closed i
 have:=q.quasiCompact
 have:=IsSmooth.of_sd q
 exact ⟨A,q,i,e,(fpqcExact_of_dom q).fpqcEpi,hi⟩
namespace ImageFactor
variable {u} {A:GS K} {q:G ⟶ A} {i:A ⟶ H} (h:ImageFactor u q i)
include h
lemma mono:Mono i:=
 have:=h.closed
 (mono_scheme_iff _).mp inferInstance
lemma fpqcExact:FpqcExact (kerι u) q:=by
 refine ⟨fun _ _ _ ↦ Subtype.ext, ?_,h.fpqcEpi⟩
 intro S _ f x
 rw [← ((mono_iff_app i).mp h.mono f).eq_iff,map_zero, ← GS.comp_app,h.fac]
 exact ⟨fun e ↦ ⟨⟨x,e⟩,rfl⟩,fun ⟨y,e⟩ ↦ by rw [← e]; exact y.prop⟩
variable [H.LocallyFiniteType]
end ImageFactor
variable [G.FiniteType] [G.IsSmooth] [H.LocallyFiniteType]
lemma prop_of_ker (P:MorphismProperty Scheme.{0})
  [P.IsStableUnderBaseChange] [P.DescendsAlong fpqcMap]
  [P.IsStableUnderComposition] [IsZariskiLocalAtTarget P]
  (hc:(@IsClosedImmersion:MorphismProperty Scheme)≤P)
  (hk:P (ker u).scheme.hom):P u.scheme.left:=by
 obtain ⟨A,q,i,h⟩:=exists_image u
 rw [← h.fac,scheme_comp,Over.comp_left]
 exact P.comp_mem _ _ (h.fpqcExact.prop P hk) (hc _ _ _ h.closed)
lemma finite_of_ker (hk:IsFinite (ker u).scheme.hom):IsFinite u.scheme.left:=
 prop_of_ker u (@IsFinite) (fun _ _ _ _ ↦ inferInstance) hk
end GS
end BSD.Common
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {K:Type} [Field K]
open Scheme.IdealSheafData in
lemma reduced_vanishing {X:Scheme.{0}} (Z:TopologicalSpace.Closeds X):
  AlgebraicGeometry.IsReduced (vanishingIdeal Z).subscheme:=by
 rw [AlgebraicGeometry.IsReduced.iff_of_openCover _
  (vanishingIdeal Z).subschemeCover.openCover]
 intro V
 change X.affineOpens at V
 change AlgebraicGeometry.IsReduced (Spec (.of (_ ⧸ (vanishingIdeal Z).ideal V)))
 apply (affine_isReduced_iff _).mpr
 exact (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)
namespace Sch
variable {X Y Z:Sch R}
lemma closed_sub_of_scheme {W:Scheme.{0}} (i:W ⟶ X.scheme.left)
  [IsClosedImmersion i] [AlgebraicGeometry.IsReduced W]:
  ∃ (Y:Sch R) (j:Y ⟶ X),AlgebraicGeometry.IsReduced Y.scheme.left ∧
   IsClosedImmersion j.scheme.left∧Set.range j.scheme.left=Set.range i:=by
 let T:=Over.mk (i ≫ X.scheme.hom)
 let v:T ⟶ X.scheme:=Over.homMk i rfl
 let Y:=(toOver R).objPreimage T
 let e:Y.scheme ≅ T:=(toOver R).objObjPreimageIso T
 let j:Y ⟶ X:=(toOver R).preimage (e.hom ≫ v)
 let f:Y.scheme.left ⟶ W:=e.hom.left
 have:IsIso f:=inferInstanceAs (IsIso ((Over.forget _).map e.hom))
 have hj:j.scheme.left=f ≫ i:=
  congrArg Over.Hom.left ((toOver R).map_preimage _)
 refine ⟨Y,j,isReduced_of_isOpenImmersion f,?_⟩
 rw [hj]
 exact ⟨inferInstance,f.surjective.range_comp i⟩
open Scheme.IdealSheafData in
lemma exists_reduced_closed (s:Set X.scheme.left) (hs:IsClosed s):
  ∃ (Y:Sch R) (j:Y ⟶ X),AlgebraicGeometry.IsReduced Y.scheme.left ∧
   IsClosedImmersion j.scheme.left∧Set.range j.scheme.left=s:=by
 have:=reduced_vanishing ⟨s,hs⟩
 have h:=closed_sub_of_scheme (vanishingIdeal ⟨s,hs⟩).subschemeι
 rw [range_subschemeι] at h
 exact h
lemma lift_closed_scheme {A B C:Scheme.{0}} (i:B ⟶ C) [IsClosedImmersion i]
  (f:A ⟶ C) [AlgebraicGeometry.IsReduced A]
  (h:Set.range f⊆Set.range i) : ∃ g,g ≫ i=f:=by
 have:Surjective (pullback.snd i f):=⟨fun a ↦ by
  obtain ⟨b,hb⟩:=h (Set.mem_range_self a)
  obtain ⟨_, -, ha⟩:=Scheme.Pullback.exists_preimage_pullback _ _ hb
  exact ⟨_,ha⟩⟩
 have:=isIso_of_isClosedImmersion_of_surjective (pullback.snd i f)
 exact ⟨inv (pullback.snd i f) ≫ pullback.fst i f,by
  rw [Category.assoc,pullback.condition,IsIso.inv_hom_id_assoc]⟩
lemma lift_closed (i:Y ⟶ Z) [IsClosedImmersion i.scheme.left]
  (u:X ⟶ Z) [AlgebraicGeometry.IsReduced X.scheme.left]
  (h:Set.range u.scheme.left⊆Set.range i.scheme.left):
  ∃ v:X ⟶ Y,v ≫ i=u:=by
 obtain ⟨g,hg⟩:=lift_closed_scheme _ _ h
 let v:X.scheme ⟶ Y.scheme:=Over.homMk g
  (by rw [← Over.w i.scheme, ← Category.assoc,hg,Over.w])
 refine ⟨(toOver R).preimage v,(toOver R).map_injective ?_⟩
 rw [Functor.map_comp,Functor.map_preimage]
 ext1
 exact hg
lemma range_app_closed (i:Y ⟶ Z) [IsClosedImmersion i.scheme.left]
  {f:R →+* S} [IsReduced S] (x:Z.pt f):
  x∈Set.range (i.app f) ↔ Set.range (Z.probe x)⊆Set.range i.scheme.left:=by
 rw [i.mem_range_app]
 refine ⟨?_,lift_closed_scheme _ _⟩
 rintro ⟨p,h⟩
 rw [← h]
 exact Set.range_comp_subset_range p i.scheme.left
lemma range_app_field (i:Y ⟶ Z) [IsClosedImmersion i.scheme.left]
  {f:R →+* K} (x:Z.pt f):
  x∈Set.range (i.app f) ↔ Z.support x∈Set.range i.scheme.left:=by
 rw [range_app_closed]
 refine ⟨fun h ↦ h ⟨_,rfl⟩,fun h ↦ ?_⟩
 rintro _ ⟨z,rfl⟩
 rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
 exact h
end Sch
section Perfect
variable [PerfectField K]
lemma geomReduced_perfect {X:Scheme.{0}} (f:X ⟶ Spec (.of K))
  [LocallyOfFiniteType f] [AlgebraicGeometry.IsReduced X]:
  GeometricallyReduced f:=by
 have:=LocallyOfFiniteType.isLocallyNoetherian f
 let U:=f.smoothLocus
 have:Smooth (U.ι ≫ f):=by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique fun x _ ↦ x.prop
 have h:=SmoothIntegral.geomReduced (U.ι ≫ f)
 have:IsDominant U.ι:=by
  constructor
  change Dense (Set.range _)
  rw [U.range_ι]
  exact f.dense_smoothLocus_of_perfectField
 have:=IsSchemeTheoreticallyDominant.of_isDominant U.ι
 constructor
 intro L _ y W p q he
 have:Flat p:=MorphismProperty.of_isPullback he.flip inferInstance
 have:AlgebraicGeometry.IsReduced (pullback U.ι p):=
  GeometricallyReduced.geometrically_isReduced _ _ _
   ((IsPullback.of_hasPullback U.ι p).paste_vert he)
 exact IsSchemeTheoreticallyDominant.isReduced (pullback.snd U.ι p)
lemma Sch.reduced_prod (X Y:Sch K) [LocallyOfFiniteType X.scheme.hom]
  [LocallyOfFiniteType Y.scheme.hom] [AlgebraicGeometry.IsReduced X.scheme.left]
  [AlgebraicGeometry.IsReduced Y.scheme.left]:
  AlgebraicGeometry.IsReduced (X.prod Y).scheme.left:=by
 have:GeometricallyReduced (prodFst X Y).scheme.left:=
  prodFst_prop _ (geomReduced_perfect Y.scheme.hom)
 have:Flat (prodFst X Y).scheme.left:=prodFst_prop _ inferInstance
 have:=LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
 exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (prodFst X Y).scheme.left
namespace GS
variable (G:GS K) [G.LocallyFiniteType]
lemma isSmooth_perfect [AlgebraicGeometry.IsReduced G.scheme.left]:G.IsSmooth:=
 have:=geomReduced_perfect G.scheme.hom
 G.isSmooth_of_geomReduced
private lemma subgroup_aux (s:Set G.scheme.left) (hs:IsClosed s)
  (hz:G.space.support (0:G.pts K)∈s)
  (hsub : ∀ {Y:Sch K} (i:Y ⟶ G.space)
   [IsClosedImmersion i.scheme.left]
   [AlgebraicGeometry.IsReduced (Y.prod Y).scheme.left]
   [LocallyOfFiniteType (Y.prod Y).scheme.hom],
   Set.range i.scheme.left=s → ∃ d,d ≫ i=Sch.cross i i ≫ G.diffHom):
  ∃ (H:GS K) (i:H ⟶ G),H.IsSmooth∧IsClosedImmersion i.scheme.left ∧
   Set.range i.scheme.left=s:=by
 obtain ⟨Y,i,_,_,rfl⟩:=Sch.exists_reduced_closed s hs
 obtain ⟨z,-⟩:=(Sch.range_app_field i _).mpr hz
 have:Mono i:=(Sch.mono_scheme_iff _).mp inferInstance
 have:LocallyOfFiniteType Y.scheme.hom:=by rw [← Over.w i.scheme]; infer_instance
 have:LocallyOfFiniteType (Y.prod Y).scheme.hom:=by
  have:LocallyOfFiniteType (Sch.prodFst Y Y).scheme.left:=Sch.prodFst_prop _ inferInstance
  rw [← Over.w (Sch.prodFst Y Y).scheme]
  infer_instance
 have:=Y.reduced_prod Y
 obtain ⟨d,hd⟩:=hsub i rfl
 obtain ⟨H,j,e⟩:=of_subgroup_diff i ⟨z⟩ d hd
 cases e
 have:H.LocallyFiniteType:=⟨H.model,inferInstanceAs (LocallyOfFiniteType H.scheme.hom)⟩
 exact ⟨H,j,H.isSmooth_perfect,inferInstance,rfl⟩
lemma exists_reduction:
  ∃ (H:GS K) (i:H ⟶ G),H.IsSmooth∧IsClosedImmersion i.scheme.left ∧
   Surjective i.scheme.left:=by
 obtain ⟨H,i,hs,hi,h⟩:=subgroup_aux G Set.univ isClosed_univ (Set.mem_univ _)
  (fun i _ _ _ h ↦ Sch.lift_closed _ _ (h.symm ▸ Set.subset_univ _))
 exact ⟨_,i,hs,hi,⟨Set.range_eq_univ.mp h⟩⟩
end GS
end Perfect
namespace GS
variable [IsAlgClosed K] (G:GS K) [G.LocallyFiniteType]
end GS
end BSD.Common
end CurveBSD
end
end
