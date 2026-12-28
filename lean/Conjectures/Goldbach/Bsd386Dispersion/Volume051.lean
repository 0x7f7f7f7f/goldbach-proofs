import Conjectures.Goldbach.Bsd386Dispersion.Volume046
import Conjectures.Goldbach.Bsd386Dispersion.Volume048
import Conjectures.Goldbach.Bsd386Dispersion.Volume049
import Conjectures.Goldbach.Bsd386Dispersion.Volume050
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD
open Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace BSD.H.BN
open Arena
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι}
variable {L D:Type}
structure Trial (z:Zoom ι) (F:Reel ι K L) where
 v:View K z
 r (i:ι):(v.s i).L → L
 dvd : ∀ᶠ i in z.ul,Factor.pull (r i) (F i)∣(v.s i).bg
def beam {v:View K z} (r : ∀ i,(v.s i).L → L):(L → K) →ₐ[K] Run v:=
 (sym v).comp (AlgHom.pi fun i => AlgHom.pi fun l => Pi.evalAlgHom K _ (r i l))
@[simp] lemma beam_apply {v:View K z} (r : ∀ i,(v.s i).L → L) (x:L → K) (i):
  beam (v:=v) r x i=Signal.C (fun l => x (r i l)):=rfl
namespace Trial
variable {F:Reel ι K L}
def lamp (τ:Trial z F):(L → K) →ₐ[K] Run τ.v:=beam τ.r
lemma holds (τ:Trial z F) {p s} (h:z.Holds F p (s:L → D)):
  ∀ᶠ i in z.ul,(τ.v.s i).bg.Holds (p i) (fun l => s (τ.r i l)):=by
 filter_upwards [h,τ.dvd] with _ h d using (h.pull _).dvd d
lemma cheap (τ:Trial z F) {w:World τ.v} {p} {x:L → K} {b}
  (h:z.Holds F p x) (dp : ∀ l,Deep b (x l)):
  Cheap w p b (τ.lamp x):=
 .held (a:=fun i l => x (τ.r i l)) (τ.holds h) (.of_forall fun _ _ => dp _)
def initial [Finite L] (z:Zoom ι) (F:Reel ι K L) (p:ι → Flat.TF Point K)
  (ok : ∀ᶠ i in z.ul,LocalTF (z.t i) (p i)):Trial z F:=
 ⟨⟨fun i => { L:=L,p:=p i,bg:=F i },ok⟩,fun _ => id,
  .of_forall fun i => by rw [Factor.pull_id]⟩
end Trial
lemma ev_choose {α:Type*} {p:ι → α → Prop} {f:Filter ι} [f.NeBot]
  (h : ∀ᶠ i in f, ∃ a,p i a) : ∃ r:ι → α, ∀ᶠ i in f,p i (r i):=by
 obtain ⟨_,a,_⟩:=h.exists
 have:Nonempty α:=⟨a⟩
 obtain ⟨_,m,k⟩:=eventually_iff_exists_mem.mp h
 choose! r hr using k
 exact ⟨r,eventually_iff_exists_mem.mpr ⟨_,m,hr⟩⟩
lemma finite_deep [Finite L] (x:L → K) : ∃ b, ∀ i,Deep b (x i):=by
 choose b db using fun i => Deep.exists_deep (x i)
 obtain ⟨d,le⟩:=(Set.finite_range b).bddBelow
 exact ⟨d,fun i => (db i).mono (le ⟨_,rfl⟩)⟩
lemma Trial.bounded [Finite L] {F:Reel ι K L} (τ:Trial z F)
  {w:World τ.v} {x:L → K} {c} (h:z.Holds F (locs c) x):
  Bounded w c (τ.lamp x):=by
 obtain ⟨_,d⟩:=finite_deep x
 exact (τ.cheap h d).val.bounded
private lemma coarse (F:Factor Point K L) (p:Point):
  ∃ r:L → L,F.Holds p r ∧ ∀ x:L → K,F.Holds p x → ∀ l,x (r l)=x l:=by
 let key (l:L) (x:{x:L → K // F.Holds p x}):=x.val l
 choose f h using fun t:Set.range key => t.property
 refine ⟨fun l => f ⟨key l,_,rfl⟩,fun _ _ e => congrArg f
  (Subtype.ext (funext fun x => x.property e)),?_⟩
 intro x hx l
 exact congrFun (h ⟨key l,_,rfl⟩) ⟨x,hx⟩
variable [Finite L]
structure Port (z:Zoom ι) (F:Reel ι K L) where
 band:(ι → Base) → BandAlg K
 eval (c):Listener L (band c)
 deep_iff {α:Type} {c} (live:z.Live F) (u:α → L → K)
   (held : ∀ i,z.Holds F (locs c) (u i)) (t:Word K α) b:
  Deep b (t.eval (band c) (fun i => eval c (u i))) ↔
   ∀ (τ:Trial z F) (w:World τ.v) x,
    Render w c (fun i => τ.lamp (u i)) t x → Val w c b x
 transport {c c'} {d:Base} (live:z.Live F) (eq : ∀ᶠ i in z.ul,c' i=c i+d):
  ∃ s:Shuttle (band c) (band c'),
   ∀ {x:L → K} (_:z.Holds F (locs c) x) (_:z.Holds F (locs c') x)
    (P:Page) {U:Cell} {h:ℝ} (_ : ∀ q∈U,⟪Base.plane d,q⟫≤h),
    s.Rel h ((band c).pr.proj P U (eval c x)) ((band c').pr.proj P U (eval c' x))
namespace Port
variable {F:Reel ι K L}
private lemma exists_live (live:z.Live F):Nonempty (Port z F):=by
 have anchor : ∃ τ:Trial z F,(⊥:World τ.v).Sound:=by
  obtain ⟨p,h⟩:=ev_choose live
  refine ⟨Trial.initial _ _ p (h.mono fun _ => And.left),?_⟩
  filter_upwards [h] with i hi
  rw [World.bot_joint]
  exact hi.2
 let A:Arena K z:=⟨Trial z F,Trial.v,fun _ => ⊥,anchor⟩
 have one (c:ι → Base):
   ∃ (D:Core A c) (e:Listener L D.band), ∀ s x,
    z.Holds F (locs c) x → D.Holds s (e x) (Trial.lamp s.j x):=by
  choose r hr k using fun i => coarse (F i) (locs c i)
  let a (τ:Trial z F):(L → K) →ₐ[K] Run τ.v:=beam (fun i l => r i (τ.r i l))
  have bnd (x) : ∃ b, ∀ τ,Val (A.seed τ) c b (a τ x):=by
   obtain ⟨b,g⟩:=finite_deep x
   refine ⟨b,?_⟩
   intro (τ:Trial z F)
   refine (Cheap.held (a:=fun i l => x (r i (τ.r i l))) ?_
    (.of_forall fun _ _ => g _)).val
   filter_upwards [τ.dvd] with i d l m h
   exact congrArg x (((hr i).pull _).dvd d h)
  obtain ⟨D,e,h⟩:=Core.with_eval (A:=A) (c:=c) a bnd
  refine ⟨D,Listener.ofFinite e,fun s x hx => ?_⟩
  apply (h s x).congr
  let τ:Trial z F:=s.j
  filter_upwards [hx] with i hi
  exact congrArg Signal.C (funext fun l => k i _ hi (τ.r i l))
 choose core e h using one
 refine ⟨⟨fun c => (core c).band,e, ?_, ?_⟩⟩
 · intro α c _ u held t b
   rw [Core.deep_iff (fun τ i => Trial.lamp τ (u i)) (fun s i => h c s _ (held i))]
   exact ⟨fun k τ w => k ⟨τ,w,bot_le⟩,fun k s => k s.j s.w⟩
 · intro c c' d _ eq
   obtain ⟨s,l⟩:=(core c).shuttle (core c') eq
   exact ⟨s,fun {x} held held' P {U b} bd =>
    l P U b (.of_forall fun z => ⟨_,h c z x held,h c' z x held'⟩) bd⟩
private lemma dummy [IsUltrametricDist K] [CompleteSpace K] [Nonempty L]:
    ∃ D:BandAlg K,Nonempty (Listener L D):=by
  classical
  let m (U:Cell):K →+ K:=if 0∈U then AddMonoidHom.id K else 0
  have prism : ∃ p:Prism K, ∀ P U,p.proj P U=m U:=by
    refine ⟨⟨fun _ U => m U,?_,?_,?_,?_,?_⟩,fun _ _ => rfl⟩
    · simp [m]
    · intro P U V x
      by_cases u:0∈U <;> by_cases v:0∈V <;> simp [m,u,v]
    · intro P S J t V h x
      by_cases z:0∈S
      · obtain ⟨i,mi,u⟩:=h.exists_mem_zero z
        rw [Finset.sum_eq_single_of_mem i mi]
        · simp [m,z,u]
        intro j mj n
        have:0∉V j:=fun v => Cell.disjoint_iff.mp (h.disjoint mj mi n) v u
        simp [m,this]
      · rw [Finset.sum_eq_zero]
        · simp [m,z]
        intro j mj
        have:0∉V j:=fun v => z (h.le mj v)
        simp [m,this]
    · intro P U J s V x hx nz
      have u:0∈U:=by by_contra n; simp [m,n] at nz
      refine ⟨fun _ => 0, ?_,by simpa⟩
      intro i mi
      by_contra n
      have:x i=0:=by rw [← hx i mi]; simp [m,n]
      exact nz (by rw [Finset.prod_eq_zero mi this,map_zero])
    · intro P Q d e _ b x
      by_cases l:b=0
      · simp [l,m]
      by_cases h:0<b <;> simp [m,Cell.mem_cut l,h]
  obtain ⟨p,mp⟩:=prism
  have le P U x : ‖p.proj P U x‖ ≤ ‖x‖ := by
    by_cases h:0∈U <;> simp [mp,m,h]
  have sc P U (r:K) x:p.proj P U (r•x)=r•p.proj P U x:=by
    by_cases h:0∈U <;> simp [mp,m,h]
  let D:BandAlg K:={ carrier:=K,norm_pow:=norm_pow,pr:=p,
                            proj_norm_le:=le,proj_smul:=sc }
  exact ⟨D,⟨Listener.ofFinite (Pi.evalAlgHom K _ (Classical.ofNonempty:L))⟩⟩
lemma inhabited_port [Nonempty L] [IsUltrametricDist K] [CompleteSpace K]:
  Nonempty (Port z F):=by
 by_cases v:z.Live F
 · exact exists_live v
 obtain ⟨D,⟨e⟩⟩:=dummy (K:=K) (L:=L)
 exact ⟨⟨fun _ => D,fun _ => e,fun n => (v n).elim,fun n => (v n).elim⟩⟩
variable (M:Port z F) {c:ι → Base} {P:Page} {U:Cell} {b:ℝ}
lemma word (live:z.Live F) {s:L → D} (held:z.Holds F (locs c) s)
  (t:TestWord K D):
  Deep b (((M.eval c).comp s).hear t) ↔
   ∀ (τ:Trial z F) (w:World τ.v) x,
    Render w c (fun i => τ.lamp (i∘s)) t x → Val w c b x:=
 M.deep_iff live (fun i => i∘s) (fun _ => held.comp _) t b
lemma proj_atom (live:z.Live F) {x:L → K} (held:z.Holds F (locs c) x)
  (read : ∀ (τ:Trial z F) (w:World τ.v),
   Read w c P U (τ.lamp x) (fun _ => b)):
  Deep b ((M.band c).pr.proj P U (M.eval c x)):=by
 have h:=(M.deep_iff live (fun _:Unit => x) (fun _ => held) (.proj P U (.atom ())) b)
 simp only [Word.eval] at h
 refine h.mpr ?_
 intro τ w y r
 rw [Render] at r
 obtain ⟨_,l,p⟩:=r
 rw [Render] at l
 exact ((p.congr l .refl).of_read (read τ w)).val
lemma displaced (live:z.Live F) {x:L → K} (held:z.Holds F (locs c) x)
  {d:ι → Plane} (also:z.Holds F (fun i => place c P i (d i)) x)
  (deep : ∀ l,Deep b (x l)) {a}
  (l : ∀ᶠ i in z.ul, ∀ q∈U,a≤b+⟪d i,q⟫):
  Deep a ((M.band c).pr.proj P U (M.eval c x)):=
 M.proj_atom live held fun τ _ => (τ.cheap also deep).read_var l
lemma germ {α:Type} (live:z.Live F) {u:α → L → K}
  (held : ∀ i,z.Holds F (locs c) (u i)) {t:Word K α}
  {τ:Trial z F} {w:World τ.v} {x:Run τ.v} {q:Plane}
  (r:Render w c (fun i => τ.lamp (u i)) t x)
  (deep:(M.band c).DeepAt P q b (t.eval (M.band c) (fun i => M.eval c (u i)))):
  OpenAt w c P x q b:=by
 intro a l
 obtain ⟨d,ad,db⟩:=exists_between l
 obtain ⟨U,m,g⟩:=deep _ db
 refine ⟨U,m,window_of_piece (r.bounded fun i => τ.bounded (held i)) ad ?_⟩
 intro v y le p
 exact (M.deep_iff live u held (.proj P U t) d).mp (by simpa) τ v y
  ((r.mono le).proj p.part)
end Port
end BSD.H.BN
end CurveBSD
end
section
universe w v u v' u'
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Transport.Rep
open CurveBSD
open CategoryTheory CategoryTheory Limits
variable {I:Type w} {C:I → Type u} {D:Type u'}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable [Category.{v'} D] [Abelian D]
variable {R:Transport C D}
variable {X Y Z : ∀ i,C i} {A B E:D}
variable {x:R.Rep X A} {y:R.Rep Y B} {z:R.Rep Z E}
variable {f f' : ∀ i,X i ⟶ Y i} {a a':A ⟶ B}
variable {g : ∀ i,Y i ⟶ Z i} {b:B ⟶ E}
variable {S S' : ∀ i,Subobject (X i)} {T T':Subobject A}
open Subobject
lemma Sub.unique (h:x.Sub S T) (h':x.Sub S T'):T=T':=
 h.eq.symm.trans h'.eq
lemma top (x:R.Rep X A):x.Sub (fun _ => ⊤) ⊤:=by
 rw [sub_iff,cut_def]
 change ((x.liftSub ⊤).fmap _).push _=_
 simp
 rw [push_top,image_eq_top_iff]
 infer_instance
lemma bot (x:R.Rep X A):x.Sub (fun _ => ⊥) ⊥:=by
 rw [sub_iff,cut_def]
 change ((x.liftSub ⊥).fmap _).push _=_
 simp
lemma eval_liftSub (x:R.Rep X A) (S : ∀ i,Subobject (X i)):
  (x.liftSub S).ambient.evalPi=S:=
 x.liftSub.symm_apply_apply S
lemma Sub.push (h:x.Sub S T) (k:x.Hom y f a):
  y.Sub (fun i => (S i).push (f i)) (T.push a):=by
 have e:y.liftSub (fun i => (S i).push (f i))=(x.liftSub S).push (x.liftHom y f):=by
  apply y.liftSub.symm.injective
  rw [OrderIso.symm_apply_apply,liftSub_symm,ambient_push]
  funext i
  rw [evalPi_push,eval_liftSub]
  rfl
 rw [sub_iff, ← h.eq,cut_def,cut_def,e,fmap_push, ← push_comp,k.comm,push_comp]
lemma Sub.pull {S : ∀ i,Subobject (Y i)} {T:Subobject B}
  (h:y.Sub S T) (k:x.Hom y f a):
  x.Sub (fun i => (S i).pull (f i)) (T.pull a):=by
 have e:x.liftSub (fun i => (S i).pull (f i))=(y.liftSub S).pull (x.liftHom y f):=by
  apply x.liftSub.symm.injective
  rw [OrderIso.symm_apply_apply,liftSub_symm,ambient_pull]
  funext i
  rw [evalPi_pull,eval_liftSub]
  rfl
 rw [sub_iff, ← h.eq, ← k.eq,cut_def,cut_def,e,fmap_pull,push_iso,push_iso,map_def]
 simp [← pull_comp]
lemma Hom.image (h:x.Hom y f a):
  y.Sub (fun i => imageSubobject (f i)) (imageSubobject a):=by
 simpa only [push_top] using x.top.push h
lemma Hom.kernel (h:x.Hom y f a):
  x.Sub (fun i => kernelSubobject (f i)) (kernelSubobject a):=by
 simpa only [pull_bot] using y.bot.pull h
private lemma epiIso {X Y Z:D} (p:X ⟶ Y) (q:X ⟶ Z) [Epi p] [Epi q]
  (h:kernelSubobject p=kernelSubobject q):
  ∃ e:Y ≅ Z,p ≫ e.hom=q:=by
 have k:Subobject.mk q.op=Subobject.mk p.op:=by
  rw [← imageSubobject_mono, ← imageSubobject_mono, ← opp_kernel, ← opp_kernel,h]
 exact ⟨(isoOfMkEqMk _ _ k).unop,Quiver.Hom.op_inj (ofMkLEMk_comp k.le)⟩
lemma exists_of_mono_aux (x:R.Rep X E) [Mono (x.map y f)] [Mono a]
  (h:y.Sub (fun i => imageSubobject (f i)) (imageSubobject a)):
  ∃ z:R.Rep X A,z.Hom y f a:=by
 have q:=(x.hom_map y f).image.unique h
 rw [imageSubobject_mono,imageSubobject_mono] at q
 let e:=isoOfMkEqMk _ _ q
 have ke:e.hom ≫ a=x.map y f:=ofMkLEMk_comp q.le
 exact ⟨x.trans e,of_epi_comp (x.hom_trans e) (by rw [ke]; simpa using x.hom_map y f)⟩
lemma exists_of_epi_aux (y:R.Rep Y E) [Epi (x.map y f)] [Epi a]
  (h:x.Sub (fun i => kernelSubobject (f i)) (kernelSubobject a)):
  ∃ z:R.Rep Y B,x.Hom z f a:=by
 obtain ⟨e,rfl⟩:=epiIso _ _ ((x.hom_map y f).kernel.unique h)
 exact ⟨_,(x.hom_map y f).trans_right e⟩
section Mono
variable (y) (f) [∀ i,Mono (f i)] (a) [Mono a]
 (h:y.Sub (fun i => imageSubobject (f i)) (imageSubobject a))
include h in
lemma exists_of_mono : ∃ x:R.Rep X A,x.Hom y f a:=by
 have:Mono (show X ⟶ Y from f):=(Pi.mono_iff _).mpr inferInstance
 exact exists_of_mono_aux (R.canon X (R.P.prop_of_mono (show X ⟶ Y from f) y.property)) h
def ofMono:R.Rep X A:=
 (y.exists_of_mono f a h).choose
lemma hom_ofMono:(y.ofMono f a h).Hom y f a:=
 (y.exists_of_mono f a h).choose_spec
end Mono
section Epi
variable (x) (f) [∀ i,Epi (f i)] (a) [Epi a]
 (h:x.Sub (fun i => kernelSubobject (f i)) (kernelSubobject a))
include h in
lemma exists_of_epi : ∃ y:R.Rep Y B,x.Hom y f a:=by
 have:Epi (show X ⟶ Y from f):=(Pi.epi_iff _).mpr inferInstance
 exact exists_of_epi_aux (R.canon Y (R.P.prop_of_epi (show X ⟶ Y from f) x.property)) h
def ofEpi:R.Rep Y B:=
 (x.exists_of_epi f a h).choose
end Epi
def Sub.obj (h:x.Sub S T):R.Rep (fun i => ↑(S i)) T:=
 x.ofMono (fun i => (S i).arrow) T.arrow (by simpa only [image_arrow] using h)
lemma Sub.arrow (h:x.Sub S T):h.obj.Hom x (fun i => (S i).arrow) T.arrow:=
 x.hom_ofMono ..
def Sub.quot (h:x.Sub S T):R.Rep (fun i => (S i).quot) T.quot:=
 x.ofEpi (fun i => (S i).proj) T.proj (by simpa only [kernel_proj] using h)
variable {W : ∀ i,Subobject (Y i)} {V:Subobject B}
def Hom.ker (h:x.Hom y f a):R.Rep (fun i => Limits.kernel (f i)) (Limits.kernel a):=
 x.ofMono (fun i => kernel.ι (f i)) (kernel.ι a) (by
  simp only [imageSubobject_mono]
  exact h.kernel)
def Hom.im (h:x.Hom y f a):R.Rep (fun i => Limits.image (f i)) (Limits.image a):=
 y.ofMono (fun i => image.ι (f i)) (image.ι a) (by
  simp only [imageSubobject_mono]
  exact h.image)
end CurveBSD.BSD.SharedCat.Transport.Rep
end
section
universe w v u v' u'
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Transport
open CurveBSD
open CategoryTheory CategoryTheory Limits
variable {I:Type w} {C:I → Type u} {D:Type u'}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable [Category.{v'} D] [Abelian D]
variable {R:Transport C D}
section Post
variable {E:Type*} [Category* E] [Abelian E] (F:D ⥤ E)
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
abbrev post (R:Transport C D) (F:D ⥤ E) [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]:Transport C E where
 P:=R.P
 F:=R.F ⋙ F
 leftExact:=comp_preservesFiniteLimits _ _
 rightExact:=comp_preservesFiniteColimits _ _
namespace Rep
variable {X Y : ∀ i,C i} {A B:D}
def post (x:R.Rep X A):(R.post F).Rep X (F.obj A):=
 ⟨x.property,F.mapIso x.iso⟩
variable {x:R.Rep X A} {y:R.Rep Y B}
end Rep
end Post
abbrev total (F:(∀ i,C i) ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]:
  Transport C D where
 P:=⊤
 F:=(⊤:ObjectProperty (∀ i,C i)).ι ⋙ F
 leftExact:=comp_preservesFiniteLimits _ _
 rightExact:=comp_preservesFiniteColimits _ _
section
variable (F:(∀ i,C i) ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
abbrev totalObj (X : ∀ i,C i):(total F).Rep X (F.obj X):=
 ⟨trivial,Iso.refl _⟩
end
section Eval
variable (i:I) (F:C i ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
local instance:PreservesFiniteLimits (Pi.eval C i ⋙ F):=
 comp_preservesFiniteLimits _ _
local instance:PreservesFiniteColimits (Pi.eval C i ⋙ F):=
 comp_preservesFiniteColimits _ _
abbrev eval:Transport C D:=total (Pi.eval C i ⋙ F)
abbrev evalObj (X : ∀ i,C i):(eval i F).Rep X (F.obj (X i)):=
 totalObj (Pi.eval C i ⋙ F) X
variable {i F}
variable {X Y : ∀ i,C i} {A B:D}
variable {x:(eval i F).Rep X A} {y:(eval i F).Rep Y B}
abbrev Rep.evalIso (x:(eval i F).Rep X A):F.obj (X i) ≅ A:=
 x.iso
end Eval
section Single
variable {E:Type*} [Category* E] [Abelian E]
variable (F:E ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
abbrev ofFunctor:Transport (fun _:Unit => E) D:=
 eval (C:=fun _ => E) () F
abbrev functorObj (X:E):(ofFunctor F).Rep (fun _ => X) (F.obj X):=
 evalObj (C:=fun _ => E) () F _
end Single
end CurveBSD.BSD.SharedCat.Transport
end
section
open CategoryTheory hiding IsPreconnected
namespace CurveBSD.BSD.Common
open AlgebraicGeometry
variable {R S K L:Type} [CommRing R] [CommRing S] [Field K] [Field L]
namespace GS
structure OpenSubgroup (G:GS R) where
 sub:G.space.OpenSub
 zero {K:Type} [Field K] (f:R →+* K):sub.contains (0:G.pt f)
 sub_closed {K:Type} [Field K] {f:R →+* K} {x y:G.pt f}:
  sub.contains x → sub.contains y → sub.contains (x-y)
namespace OpenSubgroup
variable {G H:GS R} (P:G.OpenSubgroup)
lemma zero_mem (f:R →+* S):P.sub.contains (0:G.pt f):=by
 refine (P.sub.testedByFields _).mpr (fun i => ?_)
 change P.sub.contains (G.map i rfl 0)
 rw [map_zero]
 exact P.zero _
lemma sub_mem {f:R →+* S} {x y:G.pt f} (hx:P.sub.contains x) (hy:P.sub.contains y):
  P.sub.contains (x-y):=by
 refine (P.sub.testedByFields _).mpr (fun i => ?_)
 change P.sub.contains (G.map i rfl (x-y))
 rw [map_sub]
 exact P.sub_closed (P.sub.contains_map hx i rfl) (P.sub.contains_map hy i rfl)
def group (f:R →+* S):AddSubgroup (G.pt f) :=
 { carrier:={x | P.sub.contains x}
 , zero_mem':=P.zero_mem _
 , add_mem' {x y} hx hy:=by
    change P.sub.contains _
    simpa using P.sub_mem hx (P.sub_mem (P.zero_mem _) hy)
 , neg_mem' {x} hx:=by
    change P.sub.contains _
    simpa using P.sub_mem (P.zero_mem _) hx }
abbrev obj:GS R where
 pt f:=P.group f
 map i h:=((G.map i h).comp (P.group _).subtype).codRestrict _
  (fun x => P.sub.contains_map x.property i h)
 representable:=P.sub.representable
def ι:P.obj ⟶ G where
 app f:=(P.group f).subtype
 naturality _ _ _:=rfl
lemma ι_injective (f:R →+* S):Function.Injective (P.ι.app f):=
 Subtype.val_injective
instance:IsOpenImmersion P.ι.scheme.left:=
 inferInstanceAs (IsOpenImmersion P.sub.ι.scheme.left)
instance:Mono P.ι where
 right_cancellation _ _ e:=hom_ext fun f x => P.ι_injective f ((congrArg (fun φ:GS.NatHom _ _ => φ.app f x) e))
instance smooth [G.IsSmooth]:P.obj.IsSmooth:=by
 refine ⟨P.obj.model, ?_⟩
 rw [← Over.w P.ι.scheme]
 infer_instance
instance separated [G.Separated]:P.obj.Separated:=by
 refine ⟨P.obj.model, ?_⟩
 rw [← Over.w P.ι.scheme]
 infer_instance
instance lft [G.LocallyFiniteType]:P.obj.LocallyFiniteType:=by
 refine ⟨P.obj.model, ?_⟩
 rw [← Over.w P.ι.scheme]
 infer_instance
instance ft [IsNoetherianRing R] [G.FiniteType]:P.obj.FiniteType:=by
 have:=LocallyOfFiniteType.isLocallyNoetherian G.scheme.hom
 refine ⟨P.obj.model, ?_⟩
 rw [← Over.w P.ι.scheme]
 exact ⟨by infer_instance,by infer_instance⟩
end OpenSubgroup
end GS
lemma component_open {X:Scheme.{0}} [IsLocallyNoetherian X] (x:X):
  IsOpen (connectedComponent x):=by
 rw [isOpen_iff_forall_mem_open]
 intro y hy
 rw [connectedComponent_eq hy]
 obtain ⟨i,z,rfl⟩:=X.affineCover.exists_eq y
 have:AlgebraicGeometry.IsNoetherian (X.affineCover.X i):={}
 exact ⟨_,(X.affineCover.f i).continuous.image_connectedComponent_subset z,
  (X.affineCover.f i).isOpenMap _ (SmoothIntegral.clopen_component z).isOpen,
  z,mem_connectedComponent,rfl⟩
lemma Sch.OpenSub.preconnected_iff {X:Sch R} (P:X.OpenSub):
  PreconnectedSpace P.obj.scheme.left ↔ IsPreconnected (P.opens:Set X.scheme.left):=by
 rw [← P.range_ι,preconnectedSpace_iff_univ, ← Set.image_univ]
 exact P.ι.scheme.left.isOpenEmbedding.isInducing.isPreconnected_image.symm
lemma Sch.geomConnected_of_rat {X:Sch K} [PreconnectedSpace X.scheme.left]
  (x:X.pt (RingHom.id K)):GeometricallyConnected X.scheme.hom:=by
 apply GeomConn.of_section _ (X.probe x)
 rw [X.probe_over,spMap_id]
namespace GS
variable (G:GS K)
def origin:G.scheme.left:=
 G.space.support (0:G.pt (RingHom.id K))
lemma support_zero [IsLocalRing S] (f:K →+* S):
  G.space.support (0:G.pt f)=G.origin:=by
 rw [← map_zero (G.map f (f:=RingHom.id K) rfl)]
 exact Sch.support_map f rfl _
variable [G.LocallyFiniteType]
def originComp:G.space.OpenSub:=
 .ofOpens ⟨connectedComponent G.origin,by
  have:=LocallyOfFiniteType.isLocallyNoetherian G.scheme.hom
  exact component_open _⟩
lemma originComp_set:(G.originComp.opens:Set _)=connectedComponent G.origin:=by
 simp [originComp]
lemma originComp_contains [IsLocalRing S] {f:K →+* S} (x:G.pt f):
  G.originComp.contains x ↔ G.space.support x∈connectedComponent G.origin:=by
 rw [← originComp_set]
 exact G.originComp.contains_local _
lemma originComp_zero [IsLocalRing S] (f:K →+* S):
  G.originComp.contains (0:G.pt f):=by
 rw [originComp_contains,support_zero]
 exact mem_connectedComponent
lemma originComp_geom:GeometricallyConnected G.originComp.obj.scheme.hom:=by
 have:PreconnectedSpace G.originComp.obj.scheme.left:=by
  rw [G.originComp.preconnected_iff,G.originComp_set]
  exact isPreconnected_connectedComponent
 exact Sch.geomConnected_of_rat ⟨_,G.originComp_zero _⟩
lemma originComp_bc (a:K →+* L):
  G.originComp.bc a=(G.bc a).originComp:=by
 have hconn:=G.originComp_geom.geometrically_connectedSpace _ _ _
  (G.originComp.obj.isPullback_bc a)
 have hpre:=(G.originComp.bc a).preconnected_iff.mp hconn.toPreconnectedSpace
 have hcl:IsClopen (G.originComp.opens:Set G.scheme.left):=
  ⟨by rw [originComp_set]; exact isClosed_connectedComponent,G.originComp.opens.isOpen⟩
 have hcl':IsClopen ((G.originComp.bc a).opens:Set (G.bc a).scheme.left):=by
  rw [Sch.OpenSub.opens_bc]
  exact hcl.preimage (G.space.bcProj a).continuous
 have hor:(G.bc a).origin∈(G.originComp.bc a).opens:=
  ((G.originComp.bc a).contains_local (a:=RingHom.id L) _).mp (G.originComp_zero _)
 apply Sch.OpenSub.opens_injective
 apply SetLike.coe_injective
 rw [originComp_set]
 exact Set.Subset.antisymm (hpre.subset_connectedComponent hor)
  (hcl'.connectedComponent_subset hor)
lemma originComp_sub_K {x y:G.pt (RingHom.id K)}
  (h:G.space.support x∈connectedComponent (G.space.support y)):
  G.originComp.contains (x-y):=by
 let t:=G.translate (-y)
 have ht (z:G.pt (RingHom.id K)):t.app _ z=z-y:=by
  rw [translate_app,sub_eq_add_neg]
  exact congrArg (z + ·) (G.map_id (-y))
 have:=t.scheme.left.continuous.image_connectedComponent_subset (G.space.support y)
  (Set.mem_image_of_mem _ h)
 rw [← Sch.support_app, ← Sch.support_app,ht,ht,sub_self] at this
 exact (G.originComp_contains _).mpr this
lemma originComp_rat_bc (a:K →+* L) (x:G.pt a):
  G.originComp.contains x ↔
   (G.bc a).originComp.contains (a:=RingHom.id L) x:=by
 rw [← G.originComp_bc]
abbrev component:G.OpenSubgroup where
 sub:=G.originComp
 zero:=G.originComp_zero
 sub_closed {L} _ {f x y} hx hy:=by
  rw [originComp_rat_bc _ f,originComp_contains] at hx hy
  rw [originComp_rat_bc _ f]
  apply (G.bc f).originComp_sub_K
  rwa [← connectedComponent_eq hy]
instance:G.component.obj.GeomConnected:=
 ⟨_,G.originComp_geom⟩
omit [G.LocallyFiniteType] in
private lemma finite_aux {X:Scheme.{0}} [CompactSpace X] [IsLocallyNoetherian X]
  {α:Type} (f:α → X) (hf : ∀ a b,f a∈connectedComponent (f b) → a=b):Finite α:=by
 obtain ⟨s,hs⟩:=isCompact_univ.elim_finite_subcover connectedComponent
  (fun x:X => component_open x)
  (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_connectedComponent⟩)
 have (a:α) : ∃ x:s,f a∈connectedComponent x.1:=by
  simpa using hs (Set.mem_univ (f a))
 choose g hg using this
 refine Finite.of_injective g (fun a b h => hf a b ?_)
 rw [← connectedComponent_eq (hg b), ← h]
 exact hg a
lemma finite_quotient_component [G.FiniteType] (a:K →+* L) (H:AddSubgroup (G.pt a))
  (h : ∀ x,G.originComp.contains x → x∈H):
  Finite (G.pt a ⧸ H):=by
 have hg:=GS.FiniteType.onModel (G.bc a) (G.bc a).model
 haveI:LocallyOfFiniteType (G.bc a).scheme.hom:=hg.1
 haveI:QuasiCompact (G.bc a).scheme.hom:=hg.2
 have:=LocallyOfFiniteType.isLocallyNoetherian (G.bc a).scheme.hom
 have:=QuasiCompact.compactSpace_of_compactSpace (G.bc a).scheme.hom
 refine finite_aux (X:=(G.bc a).scheme.left)
  (fun x => (G.bc a).space.support (f:=RingHom.id L) (Quotient.out x)) ?_
 intro x y hxy
 rw [← QuotientAddGroup.out_eq' x, ← QuotientAddGroup.out_eq' y,
  QuotientAddGroup.eq_iff_sub_mem]
 exact h _ ((G.originComp_rat_bc a _).mpr ((G.bc a).originComp_sub_K hxy))
end GS
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory
namespace LineBundle
variable {R:Type} [CommRing R] {X:Sch R} (L:LineBundle X)
lemma frames_properties:
  Smooth L.framesProj.scheme.left ∧
  Surjective L.framesProj.scheme.left ∧
  IsAffineHom L.framesProj.scheme.left:=by
 exact L.frames_properties_impl
instance:Smooth L.framesProj.scheme.left:=L.frames_properties.1
instance:Surjective L.framesProj.scheme.left:=L.frames_properties.2.1
instance:IsAffineHom L.framesProj.scheme.left:=L.frames_properties.2.2
end LineBundle
end CurveBSD.BSD.Common
end
section
open Filter
namespace CurveBSD
open MeasureTheory Filter Topology
open Set
namespace BSD.P2.FreqBox
open Real
variable (B:FreqBox)
abbrev a:=exp (-B.y)
abbrev b:=exp (-B.x)
lemma a_pos:0<B.a:=exp_pos _
lemma b_pos:0<B.b:=exp_pos _
lemma a_lt_b:B.a<B.b:=exp_lt_exp.mpr (neg_lt_neg B.xy)
lemma len_eq:B.len=Real.log B.b-Real.log B.a:=by
 rw [a,b,len,log_exp,log_exp]; ring
lemma ν_eq:B.ν=B.h*(B.a⁻¹-B.b⁻¹):=by
 rw [a,b,ν,exp_neg,exp_neg,inv_inv,inv_inv]
lemma b_lt (p:Nat.Primes):B.b<(p:ℕ)*B.a:=by
 have two:(2:ℝ)≤(p:ℕ):=by exact_mod_cast p.prop.two_le
 refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right two B.a_pos.le)
 rw [← div_lt_iff₀ B.a_pos,a,b,← exp_sub,show -B.x - -B.y=B.len by unfold len; ring]
 exact (lt_log_iff_exp_lt (by norm_num:(0:ℝ)<2)).mp (B.len_le'.trans_lt log_two)
lemma exp_mem {r} (hr:0<r) : -Real.log r∈B.band ↔ r∈Ioc B.a B.b:=by
 simp only [band,mem_Ico,mem_Ioc,a,b, ← lt_log_iff_exp_lt hr, ← log_le_iff_le_exp hr]
 rw [←le_neg,neg_lt,and_comm]
def asBand:H.Band:=⟨B.a,B.b,B.a_pos,B.a_lt_b⟩
lemma band_len:B.asBand.len=B.len:=
 (Real.log_div B.b_pos.ne' B.a_pos.ne').trans B.len_eq.symm
lemma band_ν:B.ν=B.h*B.asBand.mass:=by
 rw [H.Band.mass,one_div,one_div]
 exact B.ν_eq
end BSD.P2.FreqBox
namespace BSD.H.Model
open P2
variable (p:Nat.Primes)
def belt:Set ℝ:=Ioc 1 (p:ℕ)
def ringMeasure:=Lam.restrict (belt p)
instance:IsFiniteMeasure (ringMeasure p):=
 ⟨by rw [ringMeasure,Measure.restrict_apply_univ]; exact Lam_finite_Ioc zero_lt_one _⟩
lemma measurable_belt:MeasurableSet (belt p):=measurableSet_Ioc
lemma belt_ae : ∀ᵐ r ∂ringMeasure p,r∈belt p:=ae_restrict_mem (measurable_belt p)
lemma belt_pos {r} (h:r∈belt p):0<r:=zero_lt_one.trans h.1
lemma p_one:(1:ℝ)<(p:ℕ):=by exact_mod_cast p.prop.one_lt
lemma p_pos:(0:ℝ)<(p:ℕ):=zero_lt_one.trans (p_one p)
lemma ring_integrable:Integrable (fun r => r) (ringMeasure p):=integrable_Lam zero_lt_one _
lemma ring_integral : ∫ r,r ∂ringMeasure p=Real.log (p:ℕ):=by
 simp only [ringMeasure,belt,integral_Lam zero_lt_one (p_one p).le,Real.log_one,sub_zero]
abbrev stretch (j:ℤ):=((p:ℕ):ℝ)^j
lemma stretch_pos (j):0<stretch p j:=zpow_pos (p_pos p) _
lemma stretch_succ (j):stretch p (j+1)=stretch p j*(p:ℕ):=
 zpow_add_one₀ (p_pos p).ne' _
lemma stretch_mono:StrictMono (stretch p):=zpow_right_strictMono₀ (p_one p)
variable (B:FreqBox)
def slice (j:ℤ):Set ℝ:=
 Ioc (B.a/stretch p j) (B.b/stretch p j)
lemma measurable_slice (j):MeasurableSet (slice p B j):=measurableSet_Ioc
lemma mem_slice {r j}:
  r∈slice p B j ↔ stretch p j*r∈Ioc B.a B.b:=by
 rw [slice,mem_Ioc,mem_Ioc,div_lt_iff₀' (stretch_pos p j),le_div_iff₀' (stretch_pos p j)]
lemma slice_unique {r i j} (hi:r∈slice p B i) (hj:r∈slice p B j):i=j:=by
 wlog h:i≤j generalizing i j
 · exact (this hj hi (by omega)).symm
 rw [mem_slice] at hi hj
 have hr:0<r:=pos_of_mul_pos_right (B.a_pos.trans hi.1) (stretch_pos p i).le
 by_contra! e
 have hm:=mul_le_mul_of_nonneg_right ((stretch_mono p).monotone (show i+1≤j by omega)) hr.le
 rw [stretch_succ,mul_comm (stretch p _),mul_assoc] at hm
 exact (B.b_lt p).not_ge ((mul_le_mul_of_nonneg_left hi.1.le (p_pos p).le).trans (hm.trans hj.2))
def tile (j:ℤ):Set ℝ:=
 Ioc (stretch p j) (stretch p (j+1))∩Ioc B.a B.b
private lemma measurable_tile (j):MeasurableSet (tile p B j):=
 measurableSet_Ioc.inter measurableSet_Ioc
private lemma mem_tile {r j}:
  stretch p j*r∈tile p B j ↔ r∈belt p∧r∈slice p B j:=by
 rw [tile,mem_inter_iff,mem_slice,mem_Ioc,belt,mem_Ioc,stretch_succ]
 rw [mul_le_mul_iff_right₀ (stretch_pos p j)]
 nth_rw 1 [← mul_one (stretch p j)]
 rw [mul_lt_mul_iff_right₀ (stretch_pos p j)]
 rfl
lemma finite_tiles:Set.Finite {j | (tile p B j).Nonempty}:=by
 obtain ⟨i,hi⟩:=exists_mem_Ioc_zpow B.a_pos (p_one p)
 obtain ⟨k,hk⟩:=exists_mem_Ioc_zpow B.b_pos (p_one p)
 refine (finite_Icc i k).subset ?_
 rintro j ⟨r,h,g⟩
 have e:=(stretch_mono p).lt_iff_lt.mp (hi.1.trans (g.1.trans_le h.2))
 have f:=(stretch_mono p).lt_iff_lt.mp (h.1.trans_le (g.2.trans hk.2))
 exact ⟨by omega,by omega⟩
def jumps:Finset ℤ:=(finite_tiles p B).toFinset
lemma jump_mem {r j} (hr:r∈belt p) (h:r∈slice p B j):j∈jumps p B:=
 (finite_tiles p B).mem_toFinset.mpr ⟨_,(mem_tile p B).mpr ⟨hr,h⟩⟩
private lemma tile_union : ⋃ j∈jumps p B,tile p B j=Ioc B.a B.b:=by
 ext x
 simp only [mem_iUnion,exists_prop]
 constructor
 · rintro ⟨j,_,_,g⟩
   exact g
 · intro h
   obtain ⟨j,hj⟩:=exists_mem_Ioc_zpow (B.a_pos.trans h.1) (p_one p)
   exact ⟨j,(finite_tiles p B).mem_toFinset.mpr ⟨_,hj,h⟩,hj,h⟩
private lemma tile_disjoint:Pairwise (Function.onFun Disjoint (tile p B)):=by
 intro i j hij
 apply Set.disjoint_left.mpr
 rintro x ⟨h,_⟩ ⟨g,_⟩
 have e:=(stretch_mono p).lt_iff_lt.mp (h.1.trans_le g.2)
 have f:=(stretch_mono p).lt_iff_lt.mp (g.1.trans_le h.2)
 omega
private lemma tile_integral (j:ℤ) {f:ℝ → ℝ} (hf:IntegrableOn f (tile p B j) Lam):
  IntegrableOn (fun r => f (stretch p j*r)/stretch p j) (slice p B j) (ringMeasure p) ∧
  ∫ r in slice p B j,f (stretch p j*r)/stretch p j ∂ringMeasure p =
  ∫ x in tile p B j,f x ∂Lam:=by
 have pos:=stretch_pos p j
 have pre:(fun x:ℝ => stretch p j•x) ⁻¹' tile p B j =
   slice p B j∩belt p:=by ext; exact (mem_tile p B).trans and_comm
 have emb:MeasurableEmbedding (fun x:ℝ => stretch p j•x):=
  (Homeomorph.mulLeft₀ _ pos.ne').measurableEmbedding
 have mp:=(Lam_dilate (E:=ℝ) pos).restrict_preimage (measurable_tile p B j)
 rw [pre,Measure.restrict_smul] at mp
 rw [IntegrableOn,integral_div,ringMeasure,Measure.restrict_restrict (measurable_slice p B j)]
 constructor
 · have h:=hf.smul_measure (c:=ENNReal.ofReal (stretch p j)) ENNReal.ofReal_ne_top
   exact ((mp.integrable_comp h.aestronglyMeasurable).mpr h).div_const _
 · have h:=mp.integral_comp emb f
   rw [integral_smul_measure,ENNReal.toReal_ofReal pos.le,smul_eq_mul] at h
   exact (div_eq_iff pos.ne').mpr (h.trans (mul_comm ..))
lemma band_integral {f g:ℝ → ℝ} (hf:IntegrableOn f (Ioc B.a B.b) Lam)
  (on_ : ∀ r∈belt p, ∀ j,r∈slice p B j → g r=f (stretch p j*r)/stretch p j)
  (off : ∀ r∈belt p,(∀ j,r∉slice p B j) → g r=0):
  Integrable g (ringMeasure p) ∧
   ∫ r,g r ∂ringMeasure p = ∫ x in Ioc B.a B.b,f x ∂Lam:=by
 let k j:=(slice p B j).indicator (fun r => f (stretch p j*r)/stretch p j)
 have tj j:IntegrableOn f (tile p B j) Lam:=hf.mono_set inter_subset_right
 have kj j:Integrable (k j) (ringMeasure p):=
  (integrable_indicator_iff (measurable_slice ..)).mpr (tile_integral p B j (tj j)).1
 have h:(fun r => ∑ j∈jumps p B,k j r) =ᵐ[ringMeasure p] g:=by
  filter_upwards [belt_ae p] with r hr
  by_cases h : ∃ j,r∈slice p B j
  · obtain ⟨j,h⟩:=h
    rw [Finset.sum_eq_single_of_mem j (jump_mem p B hr h),on_ r hr j h]
    · exact indicator_of_mem h _
    exact fun i _ e => indicator_of_notMem (fun hi => e (slice_unique p B hi h)) _
  · push Not at h
    rw [off r hr h]
    exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (h i) _
 refine ⟨(integrable_finsetSum _ fun j _ => kj j).congr h, ?_⟩
 rw [← integral_congr_ae h,integral_finsetSum _ (fun j _ => kj j),
  ← tile_union p B,integral_biUnion_finset _ (fun _ _ => measurable_tile ..)
   (tile_disjoint p B |>.set_pairwise _) (fun j _ => tj j)]
 refine Finset.sum_congr rfl fun j _ => ?_
 dsimp only [k]
 rw [integral_indicator (measurable_slice ..)]
 exact (tile_integral p B j (tj j)).2
end BSD.H.Model
end CurveBSD
end
namespace CurveBSD.BSD.H.Gates.Fan
variable {W:Type} [CommRing W] [Shop W] {α:Type} [Fintype α]
variable {M:Clock W} {D:α → ℝ} {d:ℕ} {s:Scene W α}
variable {x y z:Slot} {l k:Line} {q:Bool} {A B:Triple Span}
lemma Fit.switch {T V R} (p:Preliminary s x y z l k q A B T V R)
  (f:Fit M D d s) (r:Trio x y z)
  (pt:1≤T) (fine:1/V≤(1/T)/4) (et:T≤M d) (er:R≤M d):
  Spread M D d (d+2) s (fun t =>
   (∀ i b,b≠k.axis → Keep s t i b) ∧
   ∃ (n:Line),n.axis=k.axis ∧
   ∃ (L c:ℝ), |L| ≤ 2*T*T ∧
    ∀ i, ∃ J:Span,J.bound (M (d+2))∧Holds t i n J ∧
     (i=z → J.b-L*(A i).a+(1/T)/4≤c) ∧
     (i≠z → c≤J.a-L*(A i).a)):=by
 have e:M d≤M (d+2):=M.mono (by omega)
 have bd (i):=(p.bB i).mono (et.trans e)
 have bb (i):=(p.bounded i).mono (er.trans e)
 have ht:=zero_lt_one.trans_le pt
 obtain ⟨L,b,hL,fit⟩:=p.interpolate r ht
 rcases le_total (-((1/T)/2)) (b+L*(A z).a) with high|low
 · refine .pure f (by omega) ⟨fun _ _ _ => .refl,
    k.paired q,rfl,L,b,hL,fun i => ?_⟩
   by_cases hi:i=z
   · subst i
     exact ⟨B z,bd z,p.here,fun _ => by
       linarith [p.neg,one_div_pos.mpr ht],
      fun h => (h rfl).elim⟩
   · exact ⟨⟨(B i).a,_,(B i).ok.trans (bd i).2⟩,
      ⟨(bd i).1,le_rfl⟩,(p.off hi).paired (bb i) q,
      fun h => (hi h).elim,fun _ => (fit i hi).symm.le⟩
 · refine (f.negative z k.rev).map ?_
   rintro t ⟨e',-,q',vz⟩
   refine ⟨fun i a h => e' i a (.inr h),k.rev.paired q',rfl,
    -L,-b-(1/T)/4,by rwa [abs_neg],fun i => ?_⟩
   by_cases hi:i=z
   · subst i
     refine ⟨⟨-M (d+2),0,neg_nonpos.mpr (M.nn _)⟩,
      ⟨le_rfl,M.nn _⟩,vz.mono le_rfl (neg_nonpos.mpr (one_div_nonneg.mpr (M.nn _))),
      fun _ => ?_,fun h => (h rfl).elim⟩
     dsimp; linarith only [low]
   · have u:_≤(B i).b:=(bd i).1.trans (B i).ok
     refine ⟨⟨-(B i).b,_,neg_le.mpr u⟩,
      ⟨neg_le_neg (bd i).2,le_rfl⟩,
      ((p.off hi).rev.paired (bb i) q').keep (e' i _ (.inl hi)),
      fun h => (hi h).elim,fun _ => ?_⟩
     dsimp
     have:(B i).b-(B i).a≤(1/T)/4:=(p.wB i).trans fine
     linarith only [this,fit i hi]
private lemma fine_clock (M:Clock W) (i):
  1/M (i+1)≤(1/M i)/4:=by
 have e:M i*4≤M (i+1):=
  (mul_le_mul_of_nonneg_left (le_trans (by norm_num) (M.huge _)) (M.nn _)).trans
   (M.step_mul (by omega))
 rw [div_div]
 exact one_div_le_one_div_of_le (mul_pos (M.pos i) (by norm_num)) e
private lemma error_clock {L h} (M:Clock W) (i)
  (hl : |L| ≤ 2*M i*M i) (hh:1/M i≤h):
  (1+|L|)*(5/M (i+1))≤(1/M i)/4*h:=by
 have hp:=M.pos i
 have hp':=M.pos (i+1)
 calc
  _≤(3*M i*M i)*(5/M (i+1)):=by
   gcongr
   linarith [one_le_pow₀ (n:=2) (M.one i)]
  _≤(1/M i)/4*(1/M i):=by
   have b:60*M i^4≤M (i+1):=by
    calc
     _≤M i^5:=by
      rw [pow_succ' _ 4]
      gcongr
      linarith [M.huge i]
     _≤_:=M.step (by omega) (by decide)
   field_simp
   linarith only [b]
  _≤_:=by gcongr
def Certificate (s:Scene W α) (h T:ℝ) (z:Slot) (a b:Fin 7):=
 ∃ (l n:Line),l.axis=a∧n.axis=b ∧
 ∃ A B:Triple Span,
  (∀ i,(A i).bound T)∧(∀ i,(B i).bound T) ∧
  (∀ i,Holds s i l (A i))∧(∀ i,Holds s i n (B i))∧Separates h T z A B
variable {a b:Fin 7} {h:ℝ}
omit [Shop W] [Fintype α] in
lemma Certificate.keep {T U} {s':Scene W α}
  (c:Certificate s h T z a b) (p:0<T) (e:T≤U)
  (ka : ∀ i,Keep s s' i a) (kb : ∀ i,Keep s s' i b):
  Certificate s' h U z a b:=by
 obtain ⟨l,n,rfl,rfl,A,B,ba,bb,wa,wb,sep⟩:=c
 exact ⟨_,_,rfl,rfl,_,_,fun i => (ba i).mono e,fun i => (bb i).mono e,
  fun i => (wa i).keep (ka i),fun i => (wb i).keep (kb i),sep.mono p e⟩
lemma Fit.certificate (f:Fit M D d s) (z:Slot)
  (ne:a≠b) (hh:1/M d≤h):
  Spread M D d (d+41) s (fun t =>
   Away s t a b∧Certificate t h (M (d+41)) z a b):=by
 obtain ⟨x,y,r⟩:=trio z
 refine (f.preliminary (k:=⟨b,default⟩) r ne).bind (by omega) ?_
 rintro u fu ⟨ku,l,rfl,q,A,B,p⟩
 refine (fu.switch p r (M.one _) (fine_clock M (d+8))
  (M.mono (by omega)) (M.mono (by omega))).bind (by omega) ?_
 rintro v fv ⟨kv,n,en,L,c,hl,g⟩
 change n.axis=b at en
 subst b
 choose C bc wc up low using g
 refine (fv.trim_all (fun _ => n) (fun _ => rfl) C
  (fun i => (bc i).mono (M.mono (by omega))) wc).map ?_
 rintro t ⟨kt,-,E,sub,wd,wt⟩
 refine ⟨fun i j ja jb => (ku i j ja jb).trans ((kv i j jb).trans (kt i j jb)),
  l,n,rfl,rfl,A,E,
  fun i => (p.bA i).mono (M.mono (by omega)),
  fun i => ((bc i).sub (sub i)).mono (M.mono (by omega)),
  fun i => (p.hA i).keep ((kv i _ ne).trans (kt i _ ne)),
  wt, ?_⟩
 refine Separates.mono ?_ (M.pos (d+9)) (M.mono (by omega))
 have err:=error_clock M (d+8) hl
  ((one_div_le_one_div_of_le (M.pos d) (M.mono (by omega))).trans hh)
 refine separates_of_gap
  (div_pos (one_div_pos.mpr (M.pos _)) (by norm_num)) err p.wA
  (fun i => (wd i).trans (one_div_le_one_div_of_le (M.pos _) (M.mono (by omega))))
  (fun i hi => ?_)
 linarith only [up z rfl,low i hi,(sub i).1,(sub z).2,(E z).ok]
end CurveBSD.BSD.H.Gates.Fan
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.H
open BSD.H.Bundles BSD.SharedCat CategoryTheory CategoryTheory MonoidalCategory
variable {A:Arith} (X:A.C) [Bundle X]
lemma call_cutD (s:ℝ):(cutD X).call s=H0 X (-s):=by
 unfold Degree.call H0 Hcut betweenH
 congr 1
 ext v
 simp only [Set.mem_ofPred_eq,bot_le,le_top,true_and,cutD_rat]
 apply exists_congr; intro x; apply and_congr_right; intro hx
 rw [cutD_val hx,cutChi,neg_mul,sub_eq_add_neg]
lemma put_cutD (s:ℝ):(cutD X).put s=H1 X (-s):=by
 rw [Degree.put,call_cutD,cutD_top,size_cut_top,H1,chi,neg_mul, ← sub_eq_add_neg]
lemma law_cutD:(cutD X).law=sigma X:=
 (cutD X).law_eq (integrable_sigma X) fun s ↦ by
  rw [call_cutD,H0_eq_integral]
  simp only [sub_eq_add_neg]
lemma FrameCompat.tensorSlope (A:Arith) [FrameCompat A]:TensorSlope A where
 sigma_tensor X Y _ _:=by
  rw [← law_cutD, ← law_cutD, ← law_cutD]
  exact (FrameCompat.frame X Y).law_eq
end CurveBSD.BSD.P2.H
end
noncomputable section
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology
namespace BSD.P2.Tape
open H SharedCat
variable {A:Arith} {w v:ℝ}
private def rehearsal (n:ℕ):Beat:=
 ⟨⟨2,by decide⟩,⟨3,by decide⟩,by intro e; exact (by decide:(2:ℕ)≠3) (congrArg (fun p:Nat.Primes => p.val) e),n,by positivity⟩
namespace Rhythm
variable (R:Rhythm A) {d e:Beat}
private def next (w) (h:d.a≤e.a) (hr:e.r=d.r) (ht:e.t=d.t):
  R.V w d ⟶ R.V w e:=
 R.lift w e (R.fst w d ≫ R.radix d.r _ _) (R.snd w d ≫ R.radix d.t _ _) (by
  let z:=w+d.a+e.a
  have h':w+d.a≤w+e.a:=by gcongr
  rw [hr,ht,Category.assoc,Category.assoc,
   R.radix_comm (v':=z) _ _ h' (e.le _) (by unfold z; ring),
   R.radix_comm (v':=z) d.t d.r h' (e.le _) (by unfold z; ring)]
  have hz:w+d.a+d.a≤z:=by unfold z; gcongr
  have hz':z≤w+e.a+e.a:=by unfold z; gcongr
  rw [← R.radix_comp_assoc d.t (d.le _) hz,
   ← R.radix_comp_assoc d.r (d.le _) hz,
   R.condition_assoc,
   R.radix_comm (v':=z) d.t d.r hz hz' (by unfold z; ring)])
private lemma rehearsal_le (n:ℕ):(rehearsal n).a≤(rehearsal (n+1)).a:=
 Nat.cast_le.mpr n.le_succ
private def step (w n):R.V w (rehearsal n) ⟶ R.V w (rehearsal (n+1)):=
 R.next w (rehearsal_le n) rfl rfl
private lemma step_fst (w n):
  R.step w n ≫ R.fst _ _ =
  R.fst _ _ ≫ R.radix (rehearsal n).r _ _:=by
 unfold step Rhythm.next
 apply lift_fst
private lemma step_fst_assoc (w n)
  {BXZ} (BXw:_ ⟶ BXZ):
  R.step w n ≫ R.fst _ _ ≫ BXw=R.fst _ _ ≫ R.radix (rehearsal n).r _ _ ≫ BXw:=by
 apply BX.Follow.two
 apply step_fst <;> assumption
private local instance bxStepMono (w n):Mono (R.step w n):=by
 refine @mono_of_mono _ _ _ _ _ _ (R.fst _ _) ?_
 rw [step_fst]
 have:=R.mono_radix (rehearsal n).r
  (add_le_add le_rfl (rehearsal_le n):w+_≤_)
 infer_instance
private local instance bxShiftMono (d:Beat) (r) (h:w≤v):Mono (R.shift d r h):=by
 refine @mono_of_mono _ _ _ _ _ _ (R.fst _ _) ?_
 rw [shift_fst]
 have:=R.mono_radix r (by gcongr:w+d.a≤v+d.a)
 infer_instance
private lemma step_shift (r) (h:w≤v) (n:ℕ):
  R.step w n ≫ R.shift _ r h=R.shift _ r h ≫ R.step v n:=by
 rw [← cancel_mono (R.fst _ _),Category.assoc,Category.assoc,
  shift_fst,step_fst_assoc,step_fst,shift_fst_assoc,
  R.radix_comm _ r _ _ (v':=v+(rehearsal n).a) (by ring)] <;>
  gcongr
 exact rehearsal_le _
private lemma step_shift_assoc (r) (h:w≤v) (n:ℕ)
  {BXZ} (BXw:_ ⟶ BXZ):
  R.step w n ≫ R.shift _ r h ≫ BXw=R.shift _ r h ≫ R.step v n ≫ BXw:=by
 apply BX.Follow.two
 apply step_shift <;> assumption
private lemma balance {m:ℝ}
  (h:P2.H.mass (R.obj (w+d.a))=m)
  (h':P2.H.mass (R.obj (w+d.a+d.a))=m):
  P2.H.mass (R.V w d)=m ∧
   2*deg (R.obj (w+d.a))-deg (R.obj (w+d.a+d.a))≤deg (R.V w d):=by
 let f:R.obj (w+d.a) ⊞ R.obj (w+d.a) ⟶ R.obj (w+d.a+d.a):=
  (R.koszul w d).g
 let e:R.V w d ≅ Limits.kernel f:=
  (R.koszul w d).cyclesIsKernel.conePointUniqueUpToIso (limit.isLimit _)
 have hi:P2.H.mass (imageSubobject f:A.C)=P2.H.mass (R.obj (w+d.a+d.a)):=by
  apply le_antisymm (mass_le_of_mono (imageSubobject f).arrow)
  have le:=mass_le_of_mono (R.fst w d)
  rw [mass_iso e,mass_kernel,mass_biprod] at le
  linarith
 refine ⟨?_, ?_⟩
 · rw [mass_iso e,mass_kernel,mass_biprod,hi,h,h']
   ring
 · rw [deg_iso e,deg_kernel,deg_biprod,two_mul]
   exact sub_le_sub_left (deg_le_of_mono (imageSubobject f).arrow hi) _
end Rhythm
variable {T:Tape A} [T.Base] {p q t:Profile}
namespace Echo
variable (hp:T.Echo p)
private lemma late (w) : ∀ᶠ n in atTop,
  P2.H.mass (hp.rhythm.V w (rehearsal n))=p.mu ∧
  2*deg (hp.rhythm.obj (w+n))-deg (hp.rhythm.obj (w+n+n)) ≤
   deg (hp.rhythm.V w (rehearsal n)):=by
 filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (p.mu-w))] with n hn
 have hl:p.mu≤w+(rehearsal n).a:=by
  rw [add_comm, ← sub_le_iff_le_add]
  exact hn
 exact hp.rhythm.balance (hp.mass hl) (hp.mass (hl.trans ((rehearsal n).le _)))
private lemma tends (w):Tendsto (fun n:ℕ =>
  2*deg (hp.rhythm.obj (w+n))-deg (hp.rhythm.obj (w+n+n))) atTop
  (𝓝 (w*p.nu+T.overtone p)):=by
 have h:Tendsto (fun u => deg (hp.rhythm.obj u)-u*p.nu) atTop
   (𝓝 (T.overtone p)):=by
  simpa only [Tuned.rhythm,deg_face] using hp.tendsto
 have hv:Tendsto (fun n:ℕ => w+(n:ℝ)) atTop atTop:=
  tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
 have hud:=h.comp (hv.atTop_add_atTop tendsto_natCast_atTop_atTop)
 have key:=(((h.comp hv).const_mul 2).sub hud).const_add (w*p.nu)
 simp only [Function.comp_def,two_mul,add_sub_cancel_right] at key
 refine key.congr ?_
 intro
 ring
private lemma tends_good (hw:0≤w):
  Tendsto (fun n => deg (hp.rhythm.V w (rehearsal n))) atTop
   (𝓝 (w*p.nu+T.overtone p)):=
 (hp.tends w).congr fun _ => (hp.rhythm.deg_V _ hw).symm
private lemma converges (w):
  ∃ x,Tendsto (fun n => deg (hp.rhythm.V w (rehearsal n))) atTop (𝓝 x):=by
 let u:=max w 0
 obtain ⟨N,hN⟩:=eventually_atTop.mp ((hp.late w).and (hp.late u))
 refine ⟨_,(tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciSup ?_ ?_)⟩
 · refine monotone_nat_of_le_succ fun n => ?_
   rw [show n+1+N=n+N+1 by omega]
   letI:Mono (hp.rhythm.step w (n+N)):=Rhythm.bxStepMono hp.rhythm w (n+N)
   exact deg_le_of_mono (hp.rhythm.step _ _) ((hN _ (by omega)).1.1.trans
    (hN _ (by omega)).1.1.symm)
 · obtain ⟨x,hx⟩:=(hp.tends_good (le_max_right w 0)).bddAbove_range
   refine ⟨x, ?_⟩
   rintro _ ⟨n,rfl⟩
   have h:=hN (n+N) (by omega)
   let f:=hp.rhythm.shift (rehearsal (n+N)) (rehearsal 0).r (le_max_left w 0)
   letI:Mono f:=Rhythm.bxShiftMono hp.rhythm (rehearsal (n+N)) (rehearsal 0).r (le_max_left w 0)
   exact (deg_le_of_mono f (h.1.1.trans h.2.1.symm)).trans (hx ⟨_,rfl⟩)
private lemma build [ChainComplete A] (w):
  Nonempty (Canopy (fun n => hp.rhythm.V w (rehearsal n)) (hp.rhythm.step w)):=by
 obtain ⟨x,h⟩:=hp.converges w
 apply exists_canopy _ _ _ h
 filter_upwards [hp.late w,(tendsto_add_atTop_nat 1).eventually (hp.late w)] with n hn hn'
 letI:Mono (hp.rhythm.step w n):=Rhythm.bxStepMono hp.rhythm w n
 exact isIso_of_mono_of_len_le _ (hn'.1.trans hn.1.symm).le
variable (hq:T.Echo q) (h:q ≤ᵐ[volume] p)
private def res (w):hp.rhythm.obj w ⟶ hq.rhythm.obj w:=
 faceMap (𝟙 _) _ _
include h in
private lemma π_res (w):hp.π w ≫ hp.res hq w=hq.π w:=
 (faceπ_faceMap (hq.rational _) (by
  rw [pushCut_id]
  exact T.kernel_anti_ae _ hq.nonneg hp.nonneg h)).trans (Category.id_comp _)
include h in
private lemma π_res_assoc (w)
  {BXZ} (BXw:_ ⟶ BXZ):
  hp.π w ≫ hp.res hq w ≫ BXw=hq.π w ≫ BXw:=by
 apply BX.Follow.one
 apply π_res <;> assumption
include h in
private lemma res_radix (r) (l:w≤v):
  hp.res hq w ≫ hq.rhythm.radix r w v =
   hp.rhythm.radix r w v ≫ hp.res hq v:=by
 rw [← cancel_epi (hp.π _),hp.π_res_assoc hq h,hq.faceπ_radix _ l,
  hp.faceπ_radix_assoc _ l,hp.π_res hq h]
include h in
private lemma res_radix_assoc (r) (l:w≤v)
  {BXZ} (BXw:_ ⟶ BXZ):
  hp.res hq w ≫ hq.rhythm.radix r w v ≫ BXw=hp.rhythm.radix r w v ≫ hp.res hq v ≫ BXw:=by
 apply BX.Follow.two
 apply res_radix <;> assumption
private def slice (w d):hp.rhythm.V w d ⟶ hq.rhythm.V w d:=
 Classical.epsilon fun g =>
  g ≫ hq.rhythm.fst _ _=hp.rhythm.fst _ _ ≫ hp.res hq _
include h in
private lemma slice_fst (w d):
  hp.slice hq w d ≫ hq.rhythm.fst _ _=hp.rhythm.fst _ _ ≫ hp.res hq _:=by
 unfold slice
 refine Classical.epsilon_spec
  (p:=fun g => g ≫ _=_) ⟨_,hq.rhythm.lift_fst _ _ _ (hp.rhythm.snd _ _ ≫ hp.res hq _) ?_⟩
 rw [Category.assoc,Category.assoc,hp.res_radix hq h _ (d.le _),
  hp.res_radix hq h _ (d.le _),hp.rhythm.condition_assoc]
include h in
private lemma slice_fst_assoc (w d)
  {BXZ} (BXw:_ ⟶ BXZ):
  hp.slice hq w d ≫ hq.rhythm.fst _ _ ≫ BXw=hp.rhythm.fst _ _ ≫ hp.res hq _ ≫ BXw:=by
 apply BX.Follow.two
 apply slice_fst <;> assumption
include h in
private lemma step_slice (w n):
  hp.rhythm.step w n ≫ hp.slice hq _ _ =
   hp.slice hq _ _ ≫ hq.rhythm.step w n:=by
 rw [← cancel_mono (hq.rhythm.fst _ _),Category.assoc,Category.assoc,
  hp.slice_fst hq h,Rhythm.step_fst_assoc,Rhythm.step_fst,
  hp.slice_fst_assoc hq h,hp.res_radix hq h]
 gcongr
 exact Rhythm.rehearsal_le _
include h in
private lemma step_slice_assoc (w n)
  {BXZ} (BXw:_ ⟶ BXZ):
  hp.rhythm.step w n ≫ hp.slice hq _ _ ≫ BXw=hp.slice hq _ _ ≫ hq.rhythm.step w n ≫ BXw:=by
 apply BX.Follow.two
 apply step_slice <;> assumption
include h in
private lemma unit_slice (w d):
  hp.rhythm.unit w d ≫ hp.slice hq _ _=hp.res hq w ≫ hq.rhythm.unit _ _:=by
 rw [← cancel_mono (hq.rhythm.fst _ _),Category.assoc,Category.assoc,
  hp.slice_fst hq h,Rhythm.unit_fst_assoc,Rhythm.unit_fst,
  hp.res_radix hq h _ (d.le _)]
include h in
private lemma unit_slice_assoc (w d)
  {BXZ} (BXw:_ ⟶ BXZ):
  hp.rhythm.unit w d ≫ hp.slice hq _ _ ≫ BXw=hp.res hq w ≫ hq.rhythm.unit _ _ ≫ BXw:=by
 apply BX.Follow.two
 apply unit_slice <;> assumption
private lemma slice_self (w d):hp.slice hp w d=𝟙 _:=by
 have e:hp.res hp (w+d.a)=𝟙 _:=faceMap_id _
 rw [← cancel_mono (hp.rhythm.fst _ _),hp.slice_fst hp (EventuallyEq.rfl.le),e,
  Category.comp_id,Category.id_comp]
include h in
private lemma slice_comp (ht:T.Echo t) (k:t ≤ᵐ[volume] q) (w d):
  hp.slice hq w d ≫ hq.slice ht w d=hp.slice ht w d:=by
 have e:hp.res hq (w+d.a) ≫ hq.res ht (w+d.a)=hp.res ht (w+d.a):=by
  rw [← cancel_epi (hp.π _),hp.π_res_assoc hq h,hq.π_res ht k,hp.π_res ht (k.trans h)]
 rw [← cancel_mono (ht.rhythm.fst _ _),Category.assoc,
  hq.slice_fst ht k,hp.slice_fst_assoc hq h,e,hp.slice_fst ht (k.trans h)]
include h in
private lemma slice_comp_assoc (ht:T.Echo t) (k:t ≤ᵐ[volume] q) (w d)
  {BXZ} (BXw:_ ⟶ BXZ):
  hp.slice hq w d ≫ hq.slice ht w d ≫ BXw=hp.slice ht w d ≫ BXw:=by
 apply BX.Follow.one
 apply slice_comp <;> assumption
include h in
private lemma slice_shift (d r) (l:w≤v):
  hp.slice hq w d ≫ hq.rhythm.shift d r l =
   hp.rhythm.shift d r l ≫ hp.slice hq v d:=by
 rw [← cancel_mono (hq.rhythm.fst _ _),Category.assoc,Category.assoc,
  Rhythm.shift_fst,hp.slice_fst_assoc hq h,hp.res_radix hq h,hp.slice_fst hq h,
  Rhythm.shift_fst_assoc]
 gcongr
include h in
private lemma slice_shift_assoc (d r) (l:w≤v)
  {BXZ} (BXw:_ ⟶ BXZ):
  hp.slice hq w d ≫ hq.rhythm.shift d r l ≫ BXw=hp.rhythm.shift d r l ≫ hp.slice hq v d ≫ BXw:=by
 apply BX.Follow.two
 apply slice_shift <;> assumption
end Echo
namespace Choir
private structure Balcony (T:Tape A) [T.Base] where
 obj (w:ℝ) (p:Profile):A.C
 bundle (w:ℝ) (p:Profile):Bundle (obj w p)
 row {p:Profile} (hp:T.Echo p) (w:ℝ) (n:ℕ):hp.rhythm.V w (rehearsal n) ⟶ obj w p
 step {p:Profile} (hp:T.Echo p) (w:ℝ) (n:ℕ):
  hp.rhythm.step w n ≫ row hp w (n+1)=row hp w n
 large {p:Profile} (hp:T.Echo p) (w:ℝ):
  ∀ᶠ n in atTop,IsIso (A.η.map (row hp w n))
 tight {p:Profile} (hp:T.Echo p) (w:ℝ):
  Tendsto (fun n => deg (hp.rhythm.V w (rehearsal n))) atTop (𝓝 (deg (obj w p)))
noncomputable instance projection1454L315p1:BsdAux.TypeOf (@Balcony.bundle) := @Balcony.bundle
private lemma Balcony.step_assoc (b:Balcony T) {p:Profile}
  (hp:T.Echo p) (w:ℝ) (n:ℕ) {BXZ:A.C} (BXw:b.obj w p ⟶ BXZ):
  hp.rhythm.step w n ≫ b.row hp w (n+1) ≫ BXw=b.row hp w n ≫ BXw:=
 BX.Follow.one (b.step hp w n) BXw
variable (b:Balcony T) (hp:T.Echo p) (hq:T.Echo q)
namespace Balcony
private local instance bxBalconyNonempty [ChainComplete A]:Nonempty (Balcony T):=by
 have roof (w:ℝ) (p:Profile) : ∃ X:A.C,Bundle X ∧
   ∀ hp:T.Echo p, ∃ f : ∀ n,hp.rhythm.V w (rehearsal n) ⟶ X,
    (∀ n,hp.rhythm.step w n ≫ f (n+1)=f n) ∧
    (∀ᶠ n in atTop,IsIso (A.η.map (f n))) ∧
    Tendsto (fun n => deg (hp.rhythm.V w (rehearsal n))) atTop (𝓝 (deg X)):=by
  by_cases h:T.Echo p
  · obtain ⟨c⟩:=h.build w
    exact ⟨_,c.bundle,fun _ => ⟨_,c.comp,c.large,c.tight⟩⟩
  · exact ⟨T.obj w,inferInstance,fun hp => False.elim (h hp)⟩
 choose X bun hx using roof
 choose f hf hg he using hx
 exact ⟨⟨X,bun,fun hp w => f w _ hp,fun hp w => hf w _ hp,
  fun hp w => hg w _ hp,fun hp w => he w _ hp⟩⟩
private def roof (w):Canopy (fun n => hp.rhythm.V w (rehearsal n)) (hp.rhythm.step w):=
 ⟨_,b.bundle w _,b.row hp w,b.step hp w,b.large hp w,b.tight hp w⟩
private local instance (w n):Mono (b.row hp w n):=by
 obtain ⟨m,hi,le⟩:=((b.large hp w).and (eventually_ge_atTop n)).exists
 have hm:Mono (b.row hp w m):=Bundle.mono_of_map inferInstance inferInstance
 clear hi
 induction le using Nat.decreasingInduction with
 | self => exact hm
 | of_succ k _ ih =>
   rw [← b.step]
   letI:Mono (hp.rhythm.step w k):=Rhythm.bxStepMono hp.rhythm w k
   infer_instance
include hp in
private lemma ext {Y:A.C} [Bundle Y] {g h:b.obj w p ⟶ Y}
  (he : ∀ n,b.row hp w n ≫ g=b.row hp w n ≫ h):g=h:=
 (b.roof hp w).ext he
open Classical in
private abbrev showpiece:Arrangement T where
 X:=b.obj
 bundle:=b.bundle
 ι w p:=if hp:T.Echo p then hp.rhythm.unit _ _ ≫ b.row hp w 0 else 0
 φ r w v p:=
  if h:T.Echo p∧w≤v then
   (b.roof h.1 w).desc fun n => h.1.rhythm.shift _ r h.2 ≫ b.row h.1 v n
  else 0
 restrict w p q:=
  if h:T.Echo p∧T.Echo q then
   (b.roof h.1 w).desc fun n => h.1.slice h.2 _ _ ≫ b.row h.2 w n
  else 0
private lemma unit (w):b.showpiece.ι w p=hp.rhythm.unit _ _ ≫ b.row hp w 0:=by
 unfold showpiece
 exact dite_eq_left hp
private lemma row_φ (r) (l:w≤v) (n):
  b.row hp w n ≫ b.showpiece.φ r w v p =
   hp.rhythm.shift _ r l ≫ b.row hp v n:=by
 dsimp [showpiece]
 erw [dite_eq_left (And.intro hp l)]
 refine (b.roof hp w).ι_desc _ ?_ n
 intro i
 rw [Rhythm.step_shift_assoc,b.step]
private lemma row_φ_assoc (r) (l:w≤v) (n)
  {BXZ} (BXw:_ ⟶ BXZ):
  b.row hp w n ≫ b.showpiece.φ r w v p ≫ BXw=hp.rhythm.shift _ r l ≫ b.row hp v n ≫ BXw:=by
 apply BX.Follow.two
 apply row_φ <;> assumption
private lemma row_res (h:q ≤ᵐ[volume] p) (w n):
  b.row hp w n ≫ b.showpiece.restrict w p q =
   hp.slice hq _ _ ≫ b.row hq w n:=by
 dsimp [showpiece]
 erw [dite_eq_left (And.intro hp hq)]
 refine (b.roof hp w).ι_desc _ ?_ n
 intro i
 rw [hp.step_slice_assoc hq h,b.step]
private lemma row_res_assoc (h:q ≤ᵐ[volume] p) (w n)
  {BXZ} (BXw:_ ⟶ BXZ):
  b.row hp w n ≫ b.showpiece.restrict w p q ≫ BXw=hp.slice hq _ _ ≫ b.row hq w n ≫ BXw:=by
 apply BX.Follow.two
 apply row_res <;> assumption
include hp in
private lemma laws:Laws b.showpiece p where
 rank w:=by
  obtain ⟨n,hi,e,_⟩:=((b.large hp w).and (hp.late w)).exists
  exact (len_iso (asIso (A.η.map (b.row hp w n)))).symm.trans e
 degree_ge w:=le_of_tendsto_of_tendsto (hp.tends w) (b.tight hp w)
  ((hp.late w).mono fun _ h => h.2)
 degree hw:=tendsto_nhds_unique (b.tight hp _) (hp.tends_good hw)
 mono_ι w:=by
  rw [b.unit hp]
  change Mono (hp.rhythm.unit _ _ ≫ b.row hp w 0)
  infer_instance
 mono_φ r w v l:=by
  obtain ⟨n,hi⟩:=(b.large hp w).exists
  let f:=b.row hp w n
  let g:b.obj w p ⟶ b.obj v p:=b.showpiece.φ r w v p
  have:Mono (f ≫ g):=by
   unfold f g
   rw [b.row_φ hp r l]
   letI:Mono (hp.rhythm.shift (rehearsal n) r l):=Rhythm.bxShiftMono hp.rhythm (rehearsal n) r l
   infer_instance
  have:Mono (A.η.map g):=by
   rw [← IsIso.inv_hom_id_assoc (A.η.map f) (A.η.map g), ← Functor.map_comp]
   infer_instance
  exact Bundle.mono_of_map (b.bundle ..) this
 self r w:=by
  refine b.ext hp fun n => ?_
  have e:hp.rhythm.shift (rehearsal n) r (le_refl w)=𝟙 _:=by
   rw [← cancel_mono (hp.rhythm.fst _ _),Rhythm.shift_fst,Rhythm.radix_self,
    Category.id_comp,Category.comp_id]
  rw [b.row_φ hp r (le_refl w),e,Category.id_comp,Category.comp_id]
 comp r w v u h k:=by
  refine b.ext hp fun n => ?_
  have e:hp.rhythm.shift (rehearsal n) r h ≫ hp.rhythm.shift _ r k =
    hp.rhythm.shift _ r (h.trans k):=by
   rw [← cancel_mono (hp.rhythm.fst _ _),Category.assoc,Rhythm.shift_fst,
    Rhythm.shift_fst_assoc,Rhythm.shift_fst,Rhythm.radix_comp] <;> gcongr
  rw [b.row_φ_assoc hp r h,b.row_φ hp r k, ← Category.assoc,e,b.row_φ hp r (h.trans k)]
 commute r s w v u v' h k e:=by
  refine b.ext hp fun n => ?_
  have h':w≤v':=by linarith
  have k':v'≤u:=by linarith
  have sq:hp.rhythm.shift (rehearsal n) r h ≫ hp.rhythm.shift _ s k =
    hp.rhythm.shift _ s h' ≫ hp.rhythm.shift _ r k':=by
   rw [← cancel_mono (hp.rhythm.fst _ _),Category.assoc,Category.assoc,
    Rhythm.shift_fst,Rhythm.shift_fst,Rhythm.shift_fst_assoc,Rhythm.shift_fst_assoc,
    Rhythm.radix_comm _ r s (v':=v'+(rehearsal n).a) _ _ (by linarith)] <;> gcongr
  rw [b.row_φ_assoc hp r h,b.row_φ hp s k,
   b.row_φ_assoc hp s h',b.row_φ hp r k', ← Category.assoc,sq,Category.assoc]
 face r w v h:=by
  rw [b.unit hp,b.unit hp]
  change (hp.rhythm.unit _ _ ≫ b.row hp w 0) ≫ _ =
   hp.rhythm.radix r w v ≫ hp.rhythm.unit _ _ ≫ _
  rw [Category.assoc,b.row_φ hp r h,Rhythm.unit_shift_assoc]
 res_self w:=by
  refine b.ext hp fun n => ?_
  rw [b.row_res hp hp (EventuallyEq.rfl.le),hp.slice_self,
   Category.id_comp,Category.comp_id]
 res_comp hq ht h k w:=by
  refine b.ext hp fun n => ?_
  rw [b.row_res_assoc hp hq h,b.row_res hq ht k,hp.slice_comp_assoc hq h ht k,
   b.row_res hp ht (k.trans h)]
 res_φ hq h r w v l:=by
  refine b.ext hp fun n => ?_
  rw [b.row_res_assoc hp hq h,b.row_φ hq r l,hp.slice_shift_assoc hq h,
   b.row_φ_assoc hp r l,b.row_res hp hq h]
 res_face hq h w:=by
  rw [b.unit hp,b.unit hq]
  change (hp.rhythm.unit _ _ ≫ b.row hp w 0) ≫ _ =
   hp.res hq w ≫ hq.rhythm.unit _ _ ≫ _
  rw [Category.assoc,b.row_res hp hq h,hp.unit_slice_assoc hq h]
end Balcony
lemma assemble [ChainComplete A] (T:Tape A) [T.Base]:
  ∃ S:Arrangement T, ∀ p,T.Echo p → Laws S p:=by
 obtain ⟨b⟩:=(Balcony.bxBalconyNonempty (T:=T):Nonempty (Balcony T))
 exact ⟨b.showpiece,fun _ => b.laws⟩
end Choir
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology
namespace BSD.P2.Tape
open H
variable {A:Arith}
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
lemma Choir.exists_arrangement:
  ∃ S:Arrangement T, ∀ p,T.Echo p → Laws S p:=by
 exact @Choir.assemble A (H.Good.walk A) T _
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology
namespace BSD.P2.Tape
open H
variable {A:Arith}
variable [Shifts A] [H.Good A] {T:Tape A} [T.Good] {p q t:Profile} {w v u:ℝ}
namespace Echo
open Choir
variable (hp:T.Echo p)
include hp
private lemma laws:Laws (arrangement T) p:=
 Classical.epsilon_spec (exists_arrangement T) p hp
lemma mass_slot (w):P2.H.mass (T.slot w p)=p.mu:=
 hp.laws.rank w
lemma deg_slot_ge (w):w*p.nu+T.overtone p≤deg (T.slot w p):=
 hp.laws.degree_ge w
lemma deg_slot (hw:0≤w):deg (T.slot w p)=w*p.nu+T.overtone p:=
 hp.laws.degree hw
lemma mono_toSlot (w):Mono (T.toSlot w p):=
 hp.laws.mono_ι w
lemma mono_slotRadix (r) (h:w≤v):Mono (T.slotRadix r w v p):=
 hp.laws.mono_φ r h
lemma slotRadix_comp (r) (h:w≤v) (k:v≤u):
  T.slotRadix r w v p ≫ T.slotRadix r v u p=T.slotRadix r w u p:=
 hp.laws.comp r h k
lemma slotRadix_comp_assoc (r) (h:w≤v) (k:v≤u)
  {BXZ} (BXw:_ ⟶ BXZ):
  T.slotRadix r w v p ≫ T.slotRadix r v u p ≫ BXw=T.slotRadix r w u p ≫ BXw:=by
 apply BX.Follow.one
 apply slotRadix_comp <;> assumption
lemma slotRadix_comm (r s) {v'} (h:w≤v) (k:v≤u) (e:v-w=u-v'):
  T.slotRadix r w v p ≫ T.slotRadix s v u p =
   T.slotRadix s w v' p ≫ T.slotRadix r v' u p:=
 hp.laws.commute r s h k e
lemma slotRadix_comm_assoc (r s) {v'} (h:w≤v) (k:v≤u) (e:v-w=u-v')
  {BXZ} (BXw:_ ⟶ BXZ):
  T.slotRadix r w v p ≫ T.slotRadix s v u p ≫ BXw=T.slotRadix s w v' p ≫ T.slotRadix r v' u p ≫ BXw:=by
 apply BX.Follow.two
 apply slotRadix_comm <;> assumption
lemma toSlot_slotRadix (r) (h:w≤v):
  T.toSlot w p ≫ T.slotRadix r w v p =
   faceMap (T.radix r w v) _ _ ≫ T.toSlot v p:=
 hp.laws.face r h
lemma toSlot_slotRadix_assoc (r) (h:w≤v)
  {BXZ} (BXw:_ ⟶ BXZ):
  T.toSlot w p ≫ T.slotRadix r w v p ≫ BXw=faceMap (T.radix r w v) _ _ ≫ T.toSlot v p ≫ BXw:=by
 apply BX.Follow.two
 apply toSlot_slotRadix <;> assumption
lemma slotRestrict_comp (hq:T.Echo q) (ht:T.Echo t)
  (le1:q ≤ᵐ[volume] p) (le2:t ≤ᵐ[volume] q) (w):
  T.slotRestrict w p q ≫ T.slotRestrict w q t=T.slotRestrict w p t:=
 hp.laws.res_comp hq ht le1 le2 w
lemma slotRestrict_comp_assoc (hq:T.Echo q) (ht:T.Echo t) (le1:q ≤ᵐ[volume] p) (le2:t ≤ᵐ[volume] q) (w)
  {BXZ} (BXw:_ ⟶ BXZ):
  T.slotRestrict w p q ≫ T.slotRestrict w q t ≫ BXw=T.slotRestrict w p t ≫ BXw:=by
 apply BX.Follow.one
 apply slotRestrict_comp <;> assumption
lemma slotRestrict_slotRadix (hq:T.Echo q)
  (le:q ≤ᵐ[volume] p) (r) (h:w≤v):
  T.slotRestrict w p q ≫ T.slotRadix r w v q =
   T.slotRadix r w v p ≫ T.slotRestrict v p q:=
 hp.laws.res_φ hq le r h
lemma slotRestrict_slotRadix_assoc (hq:T.Echo q) (le:q ≤ᵐ[volume] p) (r) (h:w≤v)
  {BXZ} (BXw:_ ⟶ BXZ):
  T.slotRestrict w p q ≫ T.slotRadix r w v q ≫ BXw=T.slotRadix r w v p ≫ T.slotRestrict v p q ≫ BXw:=by
 apply BX.Follow.two
 apply slotRestrict_slotRadix <;> assumption
lemma toSlot_restrict (hq:T.Echo q) (le:q ≤ᵐ[volume] p) (w):
  T.toSlot w p ≫ T.slotRestrict w p q =
   faceMap (𝟙 _) _ _ ≫ T.toSlot w q:=
 hp.laws.res_face hq le w
lemma toSlot_restrict_assoc (hq:T.Echo q) (le:q ≤ᵐ[volume] p) (w)
  {BXZ} (BXw:_ ⟶ BXZ):
  T.toSlot w p ≫ T.slotRestrict w p q ≫ BXw=faceMap (𝟙 _) _ _ ≫ T.toSlot w q ≫ BXw:=by
 apply BX.Follow.two
 apply toSlot_restrict <;> assumption
lemma eval_slotRadix (r) (h:w≤v):
  T.eval w p ≫ T.slotRadix r w v p=T.radix r w v ≫ T.eval v p:=by
 rw [eval,Category.assoc,hp.toSlot_slotRadix r h,faceπ_faceMap_assoc (hp.rational _)]
 · rfl
 rw [pushCut_le_iff,T.pull_radix_kernel r h hp.nonneg]
lemma eval_slotRadix_assoc (r) (h:w≤v)
  {BXZ} (BXw:_ ⟶ BXZ):
  T.eval w p ≫ T.slotRadix r w v p ≫ BXw=T.radix r w v ≫ T.eval v p ≫ BXw:=by
 apply BX.Follow.two
 apply eval_slotRadix <;> assumption
lemma eval_restrict (hq:T.Echo q) (le:q ≤ᵐ[volume] p) (w):
  T.eval w p ≫ T.slotRestrict w p q=T.eval w q:=by
 rw [eval,Category.assoc,hp.toSlot_restrict hq le,faceπ_faceMap_assoc (hq.rational _)]
 · rw [Category.id_comp]
   rfl
 rw [pushCut_id]
 exact T.kernel_anti_ae _ hq.nonneg hp.nonneg le
lemma eval_restrict_assoc (hq:T.Echo q) (le:q ≤ᵐ[volume] p) (w)
  {BXZ} (BXw:_ ⟶ BXZ):
  T.eval w p ≫ T.slotRestrict w p q ≫ BXw=T.eval w q ≫ BXw:=by
 apply BX.Follow.one
 apply eval_restrict <;> assumption
lemma pull_eval_bot (w):pullCut (T.eval w p) ⊥=T.kernel w p:=by
 have:=hp.mono_toSlot w
 rw [eval,pullCut_comp,pullCut_bot_of_mono,(hp.rational w).pull_faceπ_bot]
lemma iso_generic_slotRadix (r) (h:w≤v):
  IsIso (A.η.map (T.slotRadix r w v p)):=by
 have:=hp.mono_slotRadix r h
 apply SharedCat.isIso_of_mono_of_len_le
 change P2.H.mass _ ≤ P2.H.mass _
 rw [hp.mass_slot,hp.mass_slot]
omit [Shifts A] [H.Good A] [T.Good] in
lemma mass_face [T.Base] (hw:p.mu≤w):P2.H.mass (face (T.kernel w p))=p.mu:=
 hp.toTuned.mass hw
lemma iso_generic_toSlot (hw:p.mu≤w):IsIso (A.η.map (T.toSlot w p)):=by
 have:=hp.mono_toSlot w
 apply SharedCat.isIso_of_mono_of_len_le
 change P2.H.mass _ ≤ P2.H.mass _
 rw [hp.mass_face hw,hp.mass_slot]
lemma iso_toSlot (hw:p.mu≤w)
  (he : -cutDeg (T.kernel w p)=w*p.nu+T.overtone p):IsIso (T.toSlot w p):=by
 have:=hp.mono_toSlot w
 apply isIso_of_mono_of_deg_le
 · rw [hp.mass_face hw,hp.mass_slot]
 · rw [deg_face,he,hp.deg_slot ((Profile.mu_nonneg hp.nonneg).trans hw)]
lemma tendsto_loss_toSlot:
  Tendsto (fun w => deg (T.slot w p)-deg (face (T.kernel w p))) atTop (𝓝 0):=by
 have h:=hp.tendsto.const_sub (T.overtone p)
 rw [sub_self] at h
 refine h.congr' ?_
 filter_upwards [eventually_ge_atTop (0:ℝ)] with w hw
 rw [hp.deg_slot hw,deg_face]
 abel
end Echo
structure AffineSlot (T:Tape A) (p:Profile) (e:ℝ):Prop extends T.Tuned p where
 affine {w:ℝ}:p.mu<w → -cutDeg (T.kernel w p)=(w-p.mu)*p.nu+e
namespace AffineSlot
variable {e:ℝ} (hp:T.AffineSlot p e)
include hp
section
omit [Shifts A] [H.Good A] [T.Good]
lemma tendsto:
  Tendsto (fun w => -cutDeg (T.kernel w p)-w*p.nu) atTop (𝓝 (e-p.mu*p.nu)):=by
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [eventually_gt_atTop p.mu] with w hw
 rw [hp.affine hw]
 ring
lemma echo:T.Echo p where
 toTuned:=hp.toTuned
 limit:=⟨_,hp.tendsto⟩
lemma overtone:T.overtone p=e-p.mu*p.nu:=hp.tendsto.limUnder_eq
end
lemma iso_toSlot (hw:p.mu<w):IsIso (T.toSlot w p):=
 hp.echo.iso_toSlot hw.le (by rw [hp.affine hw,hp.overtone]; ring)
end AffineSlot
end BSD.P2.Tape
end CurveBSD
end
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology
namespace BSD.P2.Tape
open H
variable {A:Arith} [Shifts A]
structure Sharp (T:Tape A) (p:Profile):Prop extends T.Echo p where
 captures (r:Nat.Primes) {w v:ℝ} (h:w≤v) (ε:ℝ) (he:0<ε):
  ∃ D,deg (T.slot v p)-deg (T.slot w p) ≤
   (A.shiftP r D).defect (T.slotRadix r w v p)+ε
variable [H.Good A] {T:Tape A} [T.Good] {p q:Profile} {w v u:ℝ}
lemma Echo.defect_slotRadix_le (hp:T.Echo p) (d:Depth A) (r) (h:w≤v):
  d.defect (T.slotRadix r w v p)≤deg (T.slot v p)-deg (T.slot w p):=by
 have:=hp.iso_generic_slotRadix r h
 exact d.defect_le _
lemma Echo.defect_move (hp:T.Echo p) (d:Depth A) (r s) {w'}
  (h:w≤v) (k:v≤u) (e:v-w=u-w'):
  d.defect (T.slotRadix r w' u p) ≤
   d.defect (T.slotRadix r w v p)+d.defect (T.slotRadix s v u p):=
 d.defect_slide (hp.slotRadix_comm r s h k e).symm
  (by rw [hp.mass_slot,hp.mass_slot]) (by rw [hp.mass_slot,hp.mass_slot])
namespace Sharp
variable (hp:T.Sharp p)
include hp
lemma defect_off (r) (h:w≤v) {d:Depth A} (off : ∀ D,d.Coprm (A.shiftP r D)):
  d.defect (T.slotRadix r w v p)=0:=by
 refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (d.defect_nonneg _)
 obtain ⟨D,hD⟩:=hp.captures r h ε he
 have ha:=hp.defect_slotRadix_le (d+A.shiftP r D) r h
 rw [Depth.defect_add _ (by rw [hp.mass_slot,hp.mass_slot]) (off D)] at ha
 linarith only [ha,hD]
lemma iso_red_slotRadix (r) (h:w≤v) {d:Depth A} (off : ∀ D,d.Coprm (A.shiftP r D)):
  IsIso (d.redMap (T.slotRadix r w v p)):=
 d.iso_of_defect_nonpos _ (by rw [hp.mass_slot,hp.mass_slot]) (hp.defect_off r h off).le
lemma degree (w):deg (T.slot w p)=w*p.nu+T.overtone p:=by
 rcases le_total 0 w with hw|hw
 · exact hp.toEcho.deg_slot hw
 refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (hp.deg_slot_ge w)
 let r:Nat.Primes:=Classical.ofNonempty
 obtain ⟨s,ne⟩:=exists_ne r
 have k:0 ≤ -w:=neg_nonneg.mpr hw
 obtain ⟨D,hD⟩:=hp.captures r k ε he
 have h:=hp.defect_move (A.shiftP r D) r s hw k (show 0-w = -w-0 by ring)
 rw [hp.defect_off s k (A.shiftP_coprm ne.symm D),add_zero] at h
 linarith only [hD,h,hp.defect_slotRadix_le (A.shiftP r D) r hw,hp.deg_slot k,hp.deg_slot le_rfl]
lemma gap_slotRadix (r) (h:w≤v) (ε:ℝ) (he:0<ε):
  ∃ D,GapLE ((A.shiftP r D).down _) (imageSubobject (T.slotRadix r w v p)) ε:=by
 obtain ⟨D,hD⟩:=hp.captures r h ε he
 have:=hp.iso_generic_slotRadix r h
 exact ⟨D,(Depth.gapLE_down_image_iff ..).mpr hD⟩
variable (hq:T.Echo q) (le:q ≤ᵐ[volume] p)
include hq le
private lemma gap_res_high (ε:ℝ) (he:0<ε):
  ∀ᶠ v in atTop,GapLE ⊤ (imageSubobject (T.slotRestrict v p q)) ε:=by
 filter_upwards [eventually_ge_atTop q.mu,hq.tendsto_loss_toSlot.eventually (gt_mem_nhds he)]
  with v hv low
 have:=hq.iso_generic_toSlot hv
 have:=(hq.rational v).bundle_face
 refine ((Depth.gap_image_gen_iso (T.toSlot v q)).weaken low.le).mono le_rfl ?_
 rw [← Subobject.image_comp_epi (faceπ _) (T.toSlot v q), ← eval,
  ← hp.eval_restrict hq le,Subobject.image_comp]
 exact Subobject.push_le_image ..
private lemma push_charge (r) (h:w≤v) {d:Depth A} {ε}
  (hc:GapLE (d.down _) (imageSubobject (T.slotRadix r w v p)) ε):
  GapLE (d.onSub (imageSubobject (T.slotRestrict v p q)))
   ((imageSubobject (T.slotRestrict w p q)).push (T.slotRadix r w v q)) ε:=by
 rw [← Subobject.image_comp,hp.slotRestrict_slotRadix hq le r h,Subobject.image_comp,
  ← Subobject.push_top (T.slotRestrict v p q),d.onSub_push,d.onSub_top]
 exact hc.push _
private lemma gap_res (r:Nat.Primes) (w) (ε:ℝ) (he:0<ε):
  ∃ D,GapLE ((A.shiftP r D).down _) (imageSubobject (T.slotRestrict w p q)) ε:=by
 obtain ⟨v,h,low⟩:=((eventually_ge_atTop w).and
  (hp.gap_res_high hq le _ (half_pos he))).exists
 obtain ⟨D,hD⟩:=hp.gap_slotRadix r h _ (half_pos he)
 have:=hq.mono_slotRadix r h
 refine ⟨D,(gapLE_push_mono_iff (T.slotRadix r w v q)).mp ?_⟩
 have hh:=((A.shiftP r D).gapLE_onSub_iff.mpr low).trans (hp.push_charge hq le r h hD)
 rw [add_halves] at hh
 refine hh.mono ?_ le_rfl
 rw [← Depth.onSub_top, ← Depth.onSub_push]
 exact Depth.onSub_mono _ le_top
lemma epi_slotRestrict (w):Epi (T.slotRestrict w p q):=by
 refine Subobject.image_eq_top_iff.mp (top_unique (le_of_gapLE_eps fun ε he => ?_))
 let r:Nat.Primes:=Classical.ofNonempty
 obtain ⟨s,ne⟩:=exists_ne r
 obtain ⟨D,hD⟩:=hp.gap_res hq le r w _ (half_pos he)
 obtain ⟨E,hE⟩:=hp.gap_res hq le s w _ (half_pos he)
 simpa only [sup_idem,(A.shiftP_coprm ne.symm D E).down_sup,add_halves] using hD.sup hE
lemma gap_restrict (r) (h:w≤v) {d:Depth A} {ε}
  (hc:GapLE (d.down _) (imageSubobject (T.slotRadix r w v p)) ε):
  GapLE (d.down _) (imageSubobject (T.slotRadix r w v q)) ε:=by
 have hh:=hp.push_charge hq le r h hc
 rw [Subobject.image_eq_top_iff.mpr (hp.epi_slotRestrict hq le w),
  Subobject.image_eq_top_iff.mpr (hp.epi_slotRestrict hq le v),
  Depth.onSub_top,Subobject.push_top] at hh
 exact hh
lemma restrict:T.Sharp q:=by
 refine ⟨hq, ?_⟩
 intro r w v h ε he
 obtain ⟨D,hD⟩:=hp.gap_slotRadix r h ε he
 have:=hq.iso_generic_slotRadix r h
 refine ⟨D,(Depth.gapLE_down_image_iff ..).mp ?_⟩
 exact hp.gap_restrict hq le r h hD
end Sharp
end BSD.P2.Tape
end CurveBSD
end
noncomputable section
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits
namespace BSD.P2
open H SharedCat
namespace FreqBox
variable {B:FreqBox} {p:Nat.Primes} {w v:ℝ}
lemma width_pole_le_μ (B:FreqBox) (t:Tint):(B.pole t).width≤B.μ:=
 (Pole.width_le_width (B.pole_le_all t)).trans_eq B.width_pole_all
lemma Active.μ_lt (h:B.Active p w):B.μ<w:=(B.μ_lt_active p).trans_le h
lemma Active.pos (h:B.Active p w):0<w:=B.μ_pos.trans h.μ_lt
lemma Active.mono (h:B.Active p w) (hv:w≤v):B.Active p v:=le_trans h hv
lemma Active.of_le (h:B.Active p w) {C:FreqBox} (hle:C.h≤B.h):C.Active p w:=
 le_trans (mul_le_mul_of_nonneg_right hle (logPeriod_pos _).le) h
lemma band_period (B:FreqBox) (p:Nat.Primes):
  B.band⊆Set.Ico B.x (B.x+logPeriod p):=
 Set.Ico_subset_Ico_right (by linarith only [lt_logPeriod p,B.len_le])
lemma half_sup (B:FreqBox) (t:Tint):
  B.halfL.pole t⊔B.halfR.pole t=B.pole t:=by
 refine le_antisymm (sup_le (pole_mono B.halfL_le _) (pole_mono B.halfR_le _)) ?_
 rintro (x|z)
 · simp
 · rw [pole_inr]
   split
   next h =>
    rcases (B.half_union.symm.subset h.1) with l | r
    · refine le_sup_of_le_left ?_
      show B.h≤B.halfL.pole t (.inr z)
      rw [pole_inr,ite_eq_left ⟨l,h.2⟩]; exact le_rfl
    · refine le_sup_of_le_right ?_
      show B.h≤B.halfR.pole t (.inr z)
      rw [pole_inr,ite_eq_left ⟨r,h.2⟩]; exact le_rfl
   next => exact (le_sup_of_le_left (pole_nonneg _ _)) _
end FreqBox
variable {A:Arith} {X Y:A.C} {w v:ℝ} {P Q:Pole}
namespace H.Depth
variable (d:Depth A)
lemma kernel_redMap_faceπ (s:Cut X):
  kernelSubobject (d.redMap (faceπ s))=d.spec s:=by
 rw [redMap_kernel_epi,faceπ,Subobject.kernel_proj]; rfl
lemma image_redMap_faceMap {s:Cut X} {t:Cut Y} {f:X ⟶ Y} (ht:Rational t)
  (h:pushCut f s≤t):
  imageSubobject (d.redMap (faceMap f s t)) =
   (imageSubobject (d.redMap f)).push (d.redMap (faceπ t)):=by
 simpa only [redMap_comp,Subobject.image_comp,
   Subobject.image_eq_top_iff.mpr (show Epi (d.redMap (faceπ s)) from inferInstance),
   Subobject.push_top]
  using congrArg (fun g => imageSubobject (d.redMap g)) (faceπ_faceMap ht h)
end H.Depth
namespace Tape
open FreqBox
variable (T:Tape A)
section Base
variable [T.Base]
lemma spec_cut_antitone (d:Depth A) (w:ℝ) (hP:0≤P) (h:P≤Q):
  d.spec (T.cut w Q)≤d.spec (T.cut w P):=
 d.spec_mono (T.rational_cut _ (hP.trans h)) (T.rational_cut _ hP) (T.cut_antitone _ hP h)
lemma colen_spec_cut (d:Depth A) (hP:0≤P) (hw:P.width≤w):
  colen (d.spec (T.cut w P))=P.width*d.cost:=by
 rw [d.colen_spec (T.rational_cut _ hP),T.size_cut_of_le hP hw,T.mass_obj,
  posPart_eq_self.mpr ((Pole.width_nonneg hP).trans hw),sub_sub_cancel]
lemma colen_spec_box (d:Depth A) (B:FreqBox) (t:Tint) (hw:B.μ≤w):
  colen (d.spec (T.cut w (B.pole t)))=B.μ/t.deg*d.cost:=by
 rw [T.colen_spec_cut d (B.pole_nonneg t) ((B.width_pole_le_μ t).trans hw),B.width_pole t]
lemma spec_cut_sup (d:Depth A) (w:ℝ) (hP:0≤P) (hQ:0≤Q)
  (span:d.spec (T.cut w P)⊔d.spec (T.cut w Q)=⊤):
  d.spec (T.cut w (P⊔Q))=d.spec (T.cut w P)⊓d.spec (T.cut w Q):=by
 rw [T.cut_sup w hP hQ,d.spec_inf (T.rational_cut _ hP) (T.rational_cut _ hQ) span]
lemma radial_mass (h:w≤v) (hQ:0≤Q) (hw:Q.width≤w):
  P2.H.mass (face (T.cut w Q))=P2.H.mass (face (T.cut v Q)):=by
 rw [T.mass_face_cut_of_le hQ hw,T.mass_face_cut_of_le hQ (hw.trans h)]
lemma defect_radial_eq (p:Nat.Primes) (d:Depth A)
  (h:w≤v) (hQ:0≤Q) (hw:Q.width≤w):
  d.defect (T.radial p w v Q) =
   colen (d.spec (T.cut v Q)⊔d.spec (T.cut v ((v-w)•Pole.atBase (.finite p)))):=by
 rw [radial,d.defect_eq_colen _ (T.radial_mass h hQ hw),
  d.image_redMap_faceMap (T.rational_cut _ hQ) (T.push_radix_cut_le p h hQ),
  colen_push,d.kernel_redMap_faceπ,d.redMap_image,T.image_radix p h]; rfl
end Base
variable [Shifts A] [T.Good] {B C:FreqBox} {p:Nat.Primes}
lemma spec_span {ι:Type} {s:Finset ι} {t Cs f}
  (test:PeriodTest p B s t Cs f) (hs:s.Nonempty) (act:B.Active p w) (D:ℝ):
  (A.shiftP p D).spec (T.cut w (B.pole t)) ⊔
   (A.shiftP p D).spec (s.inf' hs (fun i => T.cut w ((Cs i).pole (f i))))=⊤:=by
 rw [Depth.sup_spec_eq_top_iff]
 have h:=(T.period act.pos).span test hs act t.allowed_univ D
 rw [T.cut_zero,sat_top] at h
 exact top_unique h
lemma spec_span_period (act:B.Active p w) (x:ℝ) (b:B.band⊆Set.Ico x (x+logPeriod p))
  (c:C.band⊆Set.Ico x (x+logPeriod p))
  (eq:C.h=B.h) (disj:Disjoint B.band C.band) (t u:Tint) (D:ℝ):
  (A.shiftP p D).spec (T.cut w (B.pole t)) ⊔
   (A.shiftP p D).spec (T.cut w (C.pole u))=⊤:=by
 have test:PeriodTest p B {(0:ℕ)} .all (fun _ => C) (fun _ => .all):=
  .period x _ b (fun _ _ => c) (fun _ _ => eq) (fun _ _ => disj) (by simp)
 have h:=T.spec_span test (Finset.singleton_nonempty _) act D
 rw [Finset.inf'_singleton] at h
 exact top_unique (h.symm.trans_le (sup_le_sup
  (T.spec_cut_antitone _ _ (B.pole_nonneg t) (B.pole_le_all t))
  (T.spec_cut_antitone _ _ (C.pole_nonneg u) (C.pole_le_all u))))
lemma spec_half_span (act:B.Active p w) {d:Depth A} {D:ℝ} (hd:d≤A.shiftP p D)
  (t:Tint):
  d.spec (T.cut w (B.halfL.pole t))⊔d.spec (T.cut w (B.halfR.pole t))=⊤:=
 Depth.sup_spec_eq_top_of_le hd (T.spec_span_period (show B.halfL.Active p w from act) _
  ((le_iff.mp B.halfL_le).1.trans (B.band_period p))
  ((le_iff.mp B.halfR_le).1.trans (B.band_period p)) rfl B.half_disjoint t t D)
lemma spec_half (act:B.Active p w) {d:Depth A} {D:ℝ} (hd:d≤A.shiftP p D)
  (t:Tint):
  d.spec (T.cut w (B.pole t)) =
   d.spec (T.cut w (B.halfL.pole t))⊓d.spec (T.cut w (B.halfR.pole t)):=by
 rw [← T.spec_cut_sup _ _ (pole_nonneg _ _) (pole_nonneg _ _) (T.spec_half_span act hd t),
  half_sup]
omit [Shifts A] [T.Good] in
private lemma spec_le_of_nonpos (q:Shift A) {D:ℝ} (h:D≤0)
  {x y:Cut (T.obj w)}:(q D).spec x≤(q D).spec y:=by
 simp [Depth.spec_le_iff,q.of_nonpos h]
lemma spec_digit (r:Route) (B:FreqBox) {s:ℝ} (hs:s≤w)
  {d:Depth A} (hd:d≤A.sector r.sec (B.digitDur r.prime s)):
  d.spec (T.cut w (s•r.target.pole))≤d.spec (T.cut w (B.pole r.tint)):=by
 apply Depth.spec_le_of_le hd
 rcases lt_or_ge (B.h*logPeriod r.prime) s with h|h
 · have hw:0<w:=(mul_pos B.pos (logPeriod_pos _)).trans_le (h.le.trans hs)
   refine le_trans ?_ (T.spec_cut_antitone _ _ (B.pole_nonneg r.tint)
    (Q:=(B.h*logPeriod r.prime)•r.pool B.x) ?_)
   · rw [Depth.spec_le_iff]
     exact (T.period hw).digit r B.x r.tint.allowed_univ
      (mul_pos B.pos (logPeriod_pos _)) h hs
   · rintro (y|z)
     · rw [pole_inl,Pole.smul_apply,r.pool_isAnchor,mul_zero]
     · rw [pole_inr]
       split
       · rename_i hz
         have hg:z.g∈r.group:=by
          cases r with
          | whole => trivial
          | single F v g =>
            change _•_=_
            rw [show F.res z.g=g from hz.2]
         rw [Pole.smul_apply,Route.pool_inr,ite_eq_left ⟨B.band_period _ hz.1,hg⟩,
          mul_inv_cancel_right₀ (logPeriod_pos _).ne']
       · exact (smul_nonneg (mul_pos B.pos (logPeriod_pos _)).le (r.pool_nonneg _)) _
 · exact T.spec_le_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (sub_nonpos.mpr h))
lemma spec_digit_whole (p:Nat.Primes) (B:FreqBox) (t:Tint) {s:ℝ} (hs:s≤w)
  {d:Depth A} (hd:d≤A.shiftP p (B.digitDur p s)):
  d.spec (T.cut w (s•Pole.atBase (.finite p)))≤d.spec (T.cut w (B.pole t)):=
 (T.spec_digit (.whole p) B hs hd).trans (T.spec_cut_antitone d w (B.pole_nonneg t)
  (B.pole_le_all t))
lemma spec_cross (r:Route) (i:ℤ) (unram:r.Unram)
  (band:(B.trans (i*logPeriod r.prime)).band=C.band)
  (act:C.Active r.prime w)
  {d:Depth A} (hd:d≤A.sector r.sec (B.crossDur r.prime C)):
  d.spec (T.cut w (C.pole (r.turn i)))≤d.spec (T.cut w (B.pole r.tint)):=by
 apply Depth.spec_le_of_le hd
 rcases lt_or_ge B.h C.h with h|h
 · rw [Depth.spec_le_iff]
   exact (T.period act.pos).cross r i B C unram r.tint.allowed_univ band h act
 · have hp:=logPeriod_pos r.prime
   exact T.spec_le_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
end Tape
end BSD.P2
end CurveBSD
end
namespace CurveBSD.BSD.P2.Tape
open H SharedCat FreqBox Real
variable {A:Arith} [Shifts A] (T:Tape A) [T.Good]
variable {B:FreqBox} {w v:ℝ}
lemma deg_face_le (t:Tint) (hw:B.μ≤w):
  deg (face (T.cut w (B.pole t)))≤B.bound t T.rates w:=by
 rw [deg_face]; exact T.cost_bound B t hw
variable (q:Nat.Primes) (t:Tint)
private lemma halves (act:B.Active q v) (D:ℝ):
  let d:=A.shiftP q D
  ∀ U:CategoryTheory.Subobject (d.red (T.obj v)),
   colen (d.spec (T.cut v (B.halfL.pole t))⊔U) +
    colen (d.spec (T.cut v (B.halfR.pole t))⊔U) ≤
   colen (d.spec (T.cut v (B.pole t))⊔U):=by
 intro d U
 rw [T.spec_half act (le_refl d) t, ← colen_inf]
 · exact colen_anti (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _))
 · exact top_unique ((T.spec_half_span act (le_refl d) t).symm.trans_le
    (sup_le_sup le_sup_left le_sup_left))
lemma colen_spec_digit_ge {s:ℝ} (act:B.Active q s) (hs:s≤v)
  {D:ℝ} (hD:exp B.y*(s-B.h*logPeriod q)≤D):
  let d:=A.shiftP q D
  B.ν*((s-B.h*logPeriod q)/t.deg) ≤
   colen (d.spec (T.cut v (B.pole t))⊔d.spec (T.cut v (s•Pole.atBase (.finite q)))):=by
 intro d
 have h : 0 ≤ s - B.h * logPeriod q := sub_nonneg.mpr act
 apply B.bisect_ν (div_nonneg h t.cast_deg_pos.le)
  (fun C => colen (d.spec (T.cut v (C.pole t))⊔d.spec (T.cut v (s•Pole.atBase (.finite q)))))
 · intro C hc eq
   have hc':C.x≤B.y:=C.xy.le.trans (band_subset.mp hc.1).2
   have hdur:C.digitDur q s≤D:=by
    rw [digitDur,eq]
    exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hc') h).trans hD
   refine le_trans ?_ (Depth.colen_sup_spec_mono ((A.shiftP q).monotone hdur) _ _)
   rw [sup_eq_left.mpr (T.spec_digit_whole q C t hs le_rfl),
    T.colen_spec_box _ _ _ (((act.of_le hc.2).mono hs).μ_lt.le)]
   rw [Shift.cost_apply,Arith.shiftP,A.weight_shiftBase,one_mul,digitDur,eq]
   · exact le_of_eq (by ring)
   · rw [digitDur,eq]
     exact mul_nonneg (exp_pos _).le h
 · intro C hc _
   exact T.halves q t ((act.of_le hc.2).mono hs) D _
lemma defect_radial_ge (hw:B.μ≤w) (h:w≤v):
  B.bound t T.rates v-B.bound t T.rates (w+B.h*logPeriod q) ≤
   (A.shiftP q (exp B.y*(v-w-B.h*logPeriod q))).defect (T.radial q w v (B.pole t)):=by
 refine le_trans (b:=B.ν*((v-w-B.h*logPeriod q)/t.deg)) ?_ ?_
 · unfold bound; exact le_of_eq (by ring)
 rcases le_total (B.h*logPeriod q) (v-w) with act|h'
 · rw [T.defect_radial_eq q _ h (pole_nonneg _ _) ((B.width_pole_le_μ t).trans hw)]
   exact T.colen_spec_digit_ge q t act (sub_le_self _ (B.μ_pos.le.trans hw)) le_rfl
 · exact le_trans (mul_nonpos_of_nonneg_of_nonpos B.ν_pos.le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') t.cast_deg_pos.le))
    (Depth.defect_nonneg _ _)
end CurveBSD.BSD.P2.Tape
end
section
open Filter
namespace CurveBSD
open Set Filter Topology MeasureTheory
open scoped Classical
namespace BSD.P2
namespace FreqBox
variable (B:FreqBox) (F:Level) (g:F.G)
lemma pulse_ae_eq:B.pulse F g =ᵐ[volume] (fun z => B.pole (.single F g) (.inr z)):=by
 filter_upwards [Filter.eventuallyEqSet_iff.mp (B.cell F g).interior_ae_eq] with z hz
 rw [pulse_apply,pole_single_inr]
 have he:z.t∈Ioo B.x B.y∧F.res z.g=g ↔ z.t∈B.band∧F.res z.g=g:=by
  simpa only [TimeCell.interior_set] using! hz
 exact if_congr he rfl rfl
end FreqBox
namespace Tape
open H
variable {A:Arith} (T:Tape A)
lemma kernel_pulse [T.Base] (w) (B:FreqBox) (F:Level) (g:F.G):
  T.kernel w (B.pulse F g)=T.cut w (B.pole (.single F g)):=
 T.kernel_eq_cut w (B.pulse_nonneg F g) (B.pole_nonneg _) (B.isAnchor_pole _) (B.pulse_ae_eq F g)
lemma rational_kernel_pulse [T.Base] (w) (B:FreqBox) (F:Level) (g:F.G):
  Rational (T.kernel w (B.pulse F g)):=by
 rw [T.kernel_pulse]
 exact T.rational_cut w (B.pole_nonneg _)
lemma cost_bound_pulse [Shifts A] [T.Good] {B:FreqBox} {w} (hw:B.μ≤w)
  (F:Level) (g:F.G):
  -cutDeg (T.kernel w (B.pulse F g)) ≤
  (B.pulse F g).nu*(w+T.rates (some F)*B.h*B.len⁻¹):=by
 rw [T.kernel_pulse,FreqBox.nu_pulse]
 exact T.cost_bound B (.single F g) hw
end Tape
end BSD.P2
end CurveBSD
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Real Filter Set
open scoped Topology
universe u
structure Bourse where
 Panel (I:Type) [Fintype I]:Type u
 price {I:Type} [Fintype I]:Panel I → (I → ℝ) → ℝ
 pair {I J:Type} [Fintype I] [Fintype J]:Panel I → Panel J → Panel (I×J)
 stack {I:Type} [Fintype I] (X:Panel I):Stack (price X)
 factor {I J:Type} [Fintype I] [Fintype J] (X:Panel I) (Y:Panel J)
  (a:I → ℝ) {b:J → ℝ}:0≤b →
  price (pair X Y) (fun k => a k.1*b k.2)=price X a*price Y b
 rotate {I J:Type} [Fintype I] [Fintype J] (X:Panel I) (Y:Panel J)
  (a:I×J → ℝ):
  price (pair X Y) a=price (pair Y X) (fun k => a (k.2,k.1))
 assoc {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
  (X:Panel I) (Y:Panel J) (Z:Panel K) (a:(I×J)×K → ℝ):
  price (pair (pair X Y) Z) a =
   price (pair X (pair Y Z)) (fun k => a ((k.1,k.2.1),k.2.2))
variable {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
private def tilt (f:(I → ℝ) → ℝ) (a:I → ℝ) (t:ℝ):=
 f (fun i => exp (t*a i))/f 1
private lemma small {f:(I → ℝ) → ℝ} (hf:Regular f) {a:I → ℝ} {c}
  (hc:expect f a<c):
  ∃ t,0<t∧tilt f a t≤exp (c*t):=by
 have d:HasDerivAt (tilt f a) (expect f a) 0:=by
  have e:HasDerivAt (fun t => fun i => exp (t*a i)) a 0:=
   hasDerivAt_pi.mpr fun i => by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (a i)).exp
  have df:=hf.diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 e (by ext; simp)
  rw [← hf.mul] at df
  unfold tilt
  simpa [hf.pos.ne'] using df.div_const (f 1)
 have z:tilt f a 0=1:=by simp [tilt,show (fun _:I => (1:ℝ))=1 from rfl,hf.pos.ne']
 obtain ⟨t,ht,h⟩:=(eventually_mem_nhdsWithin.and
  (d.tendsto_slope_zero_right.eventually (ge_mem_nhds hc))).exists
 simp only [zero_add,smul_eq_mul,inv_mul_le_iff₀ (show 0<t from ht),z] at h
 exact ⟨t,ht,by linarith [add_one_le_exp (c*t)]⟩
namespace Bourse
variable (M:Bourse.{u})
variable {X:M.Panel I} {Y:M.Panel J} {Z:M.Panel K}
lemma fst (X:M.Panel I) (Y:M.Panel J) (a):
  M.price (M.pair X Y) (a∘Prod.fst)=M.price X a*M.price Y 1:=by
 simpa [Function.comp_def] using M.factor X Y a zero_le_one
lemma snd (X:M.Panel I) (Y:M.Panel J) (a):
  M.price (M.pair X Y) (a∘Prod.snd)=M.price Y a*M.price X 1:=by
 rw [M.rotate]
 exact M.fst ..
lemma joint (hX:Regular (M.price X)) (hY:Regular (M.price Y)):
  Regular (M.price (M.pair X Y)):=
 hX.joint hY (M.stack _) (M.fst X Y) (M.snd X Y)
private lemma tilt_add (X:M.Panel I) (Y:M.Panel J) (a b t):
  tilt (M.price (M.pair X Y)) (fun k => a k.1+b k.2) t =
   tilt (M.price X) a t*tilt (M.price Y) b t:=by
 have e:M.price (M.pair X Y) 1=_:=M.fst X Y 1
 simp only [tilt,mul_add,exp_add,e]
 rw [M.factor X Y (fun i => exp (t*a i)) (b:=fun j => exp (t*b j))
  (fun _ => (exp_pos _).le),div_mul_div_comm]
private def corr (X:M.Panel I) (Z:M.Panel K) (a:I → ℝ) (g:K → ℝ):=
 expect (M.price (M.pair X Z)) (fun k => a k.1*g k.2)
private lemma corr_add (hX:Regular (M.price X)) (hY:Regular (M.price Y))
  (hZ:Regular (M.price Z)) (a b g):
  M.corr (M.pair X Y) Z (fun k => a k.1+b k.2) g =
   M.corr X Z a g+M.corr Y Z b g:=by
 let p:(I×J)×K → I×K:=fun k => (k.1.1,k.2)
 let q:(I×J)×K → J×K:=fun k => (k.1.2,k.2)
 have hx u:M.price (M.pair (M.pair X Y) Z) (u∘p) =
   M.price (M.pair X Z) u*M.price Y 1:=by
  let v:=u∘Prod.swap
  rw [M.rotate]
  refine (M.assoc Z X Y (v∘Prod.fst)).symm.trans ?_
  rw [M.fst,M.rotate]; rfl
 have hy u:M.price (M.pair (M.pair X Y) Z) (u∘q) =
   M.price (M.pair Y Z) u*M.price X 1:=by
  rw [M.assoc]; exact M.snd ..
 have h:=M.joint (M.joint hX hY) hZ
 unfold corr
 rw [← (M.joint hX hZ).marginal h p _ hx, ← (M.joint hY hZ).marginal h q _ hy, ← map_add]
 congr 1
 ext; exact add_mul ..
private lemma replicate (hX:Regular (M.price X)) (hZ:Regular (M.price Z))
  (a g) (n:ℕ) (hn:1≤n):
  ∃ (J:Type) (_:Fintype J) (Y:M.Panel J) (S:J → ℝ),
   Regular (M.price Y) ∧
   (∀ t,tilt (M.price Y) S t=tilt (M.price X) a t^n) ∧
   M.corr Y Z S g=n*M.corr X Z a g:=by
 induction n,hn using Nat.le_induction with
 | base => exact ⟨I,inferInstance,X,a,hX,by simp⟩
 | succ n hn ih =>
   obtain ⟨J,inst,Y,S,hY,e,k⟩:=ih
   refine ⟨_,_,M.pair Y X,fun j => S j.1+a j.2,M.joint hY hX,
    fun t => by rw [M.tilt_add,e,pow_succ], ?_⟩
   rw [M.corr_add hY hX hZ,k]; push_cast; ring
private lemma markov (hY:Regular (M.price Y)) (S:J → ℝ) (t b:ℝ):
  expect (M.price Y) (fun i => max (t*(S i-b)) 0) ≤
   exp (-t*b)*tilt (M.price Y) S t:=by
 have u:=hY.support (fun i => exp (t*S i))
 apply le_trans _ (mul_le_mul_of_nonneg_left u (exp_pos _).le)
 rw [← smul_eq_mul, ← map_smul]
 apply hY.mono
 intro i
 rw [Pi.smul_apply,smul_eq_mul, ← exp_add]
 exact max_le (by linarith [add_one_le_exp (-t*b+t*S i)]) (exp_pos _).le
private lemma test (hY:Regular (M.price Y)) (hZ:Regular (M.price Z))
  (S:J → ℝ) (t b:ℝ) {g:K → ℝ} (hg:0≤g) (hg':g≤1):
  t*(M.corr Y Z S g-b*expect (M.price Z) g) ≤
   exp (-t*b)*tilt (M.price Y) S t:=by
 have h:=M.joint hY hZ
 apply le_trans _ (M.markov hY S t b)
 rw [← hY.marginal h _ _ (M.fst Y Z), ← hZ.marginal h _ _ (M.snd Y Z),
  ← smul_eq_mul, ← smul_eq_mul, ← map_smul,corr, ← map_sub, ← map_smul]
 apply h.mono
 rintro ⟨i,j⟩
 change t * (S i * g j - b * g j) ≤ max (t * (S i-b)) 0
 rw [← sub_mul, ← mul_assoc]
 exact (mul_le_mul (le_max_left ..) (hg' j) (hg j) (le_max_right ..)).trans_eq (mul_one _)
private lemma corr_le (hX:Regular (M.price X)) (hZ:Regular (M.price Z))
  (a:I → ℝ) {g:K → ℝ} (hg:0≤g) (hg':g≤1):
  M.corr X Z a g≤expect (M.price X) a*expect (M.price Z) g:=by
 apply ge_of_tendsto ((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (expect (M.price X) a)))).mul_const _)
 filter_upwards [eventually_mem_nhdsWithin] with c hc
 obtain ⟨t,ht,e⟩:=small hX hc
 suffices t*(M.corr X Z a g-c*expect (M.price Z) g)≤0 from
  sub_nonpos.mp (nonpos_of_mul_nonpos_right this ht)
 apply ge_of_tendsto tendsto_one_div_atTop_nhds_zero_nat
 filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
 obtain ⟨J,inst,Y,S,hY,p,k⟩:=M.replicate hX hZ a g n hn
 rw [le_div_iff₀ (by positivity:(0:ℝ)<n)]
 have r:=M.test hY hZ S t (n*c) hg hg'
 rw [k,p] at r
 apply le_trans (le_trans (le_of_eq (by ring)) r)
 have u:0≤tilt (M.price X) a t:=
  div_nonneg (hX.stack.nonneg _) hX.pos.le
 apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u e _) (exp_pos _).le).trans_eq
 rw [← exp_nat_mul, ← exp_add]; ring_nf; simp
private lemma corr_eq (hX:Regular (M.price X)) (hZ:Regular (M.price Z))
  (a:I → ℝ) {g:K → ℝ} (hg:0≤g) (hg':g≤1):
  M.corr X Z a g=expect (M.price X) a*expect (M.price Z) g:=by
 apply le_antisymm (M.corr_le hX hZ a hg hg')
 have h:=M.corr_le hX hZ (-a) hg hg'
 rw [corr,map_neg,neg_mul, ← neg_le_neg_iff,neg_neg, ← map_neg] at h
 simpa [corr, ← Pi.neg_def] using h
lemma partial_derivative [DecidableEq I] [DecidableEq K]
  (hX:Regular (M.price X)) (hZ:Regular (M.price Z))
  (i:I) (j:K):
  fderiv ℝ (M.price (M.pair X Z)) 1 (Pi.single (i,j) 1) =
   fderiv ℝ (M.price X) 1 (Pi.single i 1)*fderiv ℝ (M.price Z) 1 (Pi.single j 1):=by
 have eq:(Pi.single (i,j) 1:I×K → ℝ) =
   fun k => (Pi.single i 1:I → ℝ) k.1*(Pi.single j 1:K → ℝ) k.2:=by
  ext ⟨a,b⟩
  by_cases h:b=j <;> simp [Pi.single_apply,h]
 have e:=M.corr_eq hX hZ (Pi.single i 1) (g:=Pi.single j 1)
  (fun k => by simp [Pi.single_apply]; split <;> norm_num)
  (fun k => by simp [Pi.single_apply]; split <;> norm_num)
 unfold corr at e
 have one:M.price (M.pair X Z) 1=_:=M.fst X Z 1
 rw [← (M.joint hX hZ).mul, ← hX.mul, ← hZ.mul,eq,e,one]
 ring
end Bourse
end CurveBSD.BSD.H.Row.Exchange
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Topology Mat
open scoped Classical ENNReal
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
namespace Reindex
def tag (A:Shape J):Reindex (A+A) ((1+1)*A):=fun _ =>
 { toFun
   | .inl a => (.inl (),a)
   | .inr a => (.inr (),a)
   invFun
   | (.inl _,a) => .inl a
   | (.inr _,a) => .inr a
   left_inv:=by rintro (_|_) <;> rfl
   right_inv:=by rintro ⟨_|_,_⟩ <;> rfl }
def distrib (A B C:Shape J):Reindex ((A+B)*C) (A*C+B*C):=
 fun _ => Equiv.sumProdDistrib ..
lemma distrib_nat {E F:Shape J} (x:Mat A B K) (y:Mat C D K) (z:Mat E F K):
  (Mat.mm ((distrib A C E).mat K) ((Mat.kron (bidi x y) z))) =
   (Mat.mm (bidi ((Mat.kron x z)) ((Mat.kron y z))) ((distrib B D F).mat K)):=by
 apply Mat.ext; intro j a b
 rw [mm_apply,mm_apply,mat_mm_apply,mm_mat_apply,kron_apply]
 rcases a with ⟨a,e⟩|⟨c,e⟩ <;> rcases b with ⟨b|d,f⟩
 · rfl
 · exact zero_mul _
 · exact zero_mul _
 · rfl
end Reindex
namespace Mat
def tagBlock (A:Shape J) (r s t u:J → K):Mat (A+A) (A+A) K:=
 block (r•1) (s•1) (t•1) (u•1)
lemma tag_nat (A:Shape J) (r s t u:J → K):
  (Mat.mm ((Reindex.tag A).mat K) (tagBlock A r s t u)) =
   (Mat.mm ((Mat.kron (tagBlock (1:Shape J) r s t u) (1:Mat A A K))) ((Reindex.tag A).mat K)):=by
 have h (v:J → K) (j a b):
   (v•(1:Mat A A K)) j a b =
   (v•(1:Mat 1 1 K)) j () ()*(1:Mat A A K) j a b:=by
  simp
 apply Mat.ext; intro j a b
 rw [mm_apply,mm_apply,Reindex.mat_mm_apply,Reindex.mm_mat_apply,kron_apply]
 rcases a with ⟨_|_,a⟩ <;> rcases b with b|b
 · exact h r j a b
 · exact h s j a b
 · exact h t j a b
 · exact h u j a b
end Mat
namespace Deck
variable (G:Deck Base A)
abbrev double (p:Base):Deck Base (A+A):=
 ((leg p (1+1)).prod G).subset (fun j => Reindex.tag A j) (fun _ => Equiv.injective _)
lemma double_inlay (p:Base):
  (G.double p).Inlay ((leg p (1+1)).prod G) (fun j => Reindex.tag A j):=
 inlay_subset _ _ _
lemma double_stack (p:Base):G.Stack G (G.double p) p where
 inl _ _ _ _:=⟨fun e => e.2,fun e => ⟨fun _ => rfl,e⟩⟩
 inr _ _ _ _:=⟨fun e => e.2,fun e => ⟨fun _ => rfl,e⟩⟩
 tagged _ _ _ e:=by cases e.1 rfl
lemma inlay_distrib (H:Deck Base B) (p):
  ((G.double p).prod H).Inlay ((G.prod H).double p)
   (fun j => Reindex.distrib A A B j):=by
 intro j q x y
 rcases x with ⟨_|_,_⟩ <;> rcases y with ⟨_|_,_⟩ <;>
  exact ⟨fun e => ⟨⟨e.1,e.2.1⟩,e.2.2⟩,fun e => ⟨e.1.1,e.1.2,e.2⟩⟩
end Deck
namespace Hub
variable {G:Deck Base A}
lemma Near.double {s} (h:m.Near s G) {p} (hp:p∈s):
  m.Near s (G.double p):=
 (near_leg (A:=1+1) hp).prod h
lemma plain_double (h:m.Plain G) (p):m.Plain (G.double p):=
 ((m.plain_leg p _).prod h).of_reindex (Reindex.tag A).symm (G.double_inlay p).symm
lemma free_double (h:m.Plain G) {r s t u} {p q}
  (ht:m.Free (.leg p _) (.leg q _) (tagBlock 1 r s t u)):
  m.Free (G.double p) (G.double q) (tagBlock A r s t u):=by
 have hi (x):m.Free ((Deck.leg x _).prod G) (G.double x) ((Reindex.tag A).mat K):=
  (plain_double h x).inlay (G.double_inlay x)
 have g:=(hi p).tr.mm ((ht.kron h).mm (hi q))
 rw [← tag_nat,Reindex.tr_mat,Reindex.sx_assoc] at g
 exact g
lemma free_shear (h:m.Plain G) (p):
  m.Free (G.double p) (G.double p) (block 1 0 1 1):=by
 rw [show block 1 0 1 1=tagBlock A (K:=K) 1 0 1 1 by simp [tagBlock]]
 refine free_double h ?_
 simp only [tagBlock,one_smul,zero_smul]
 apply Market.free_leg
 refine .of_forall fun j a b => ?_
 rw [block_apply,Mat.one_apply]
 rcases a with _|_ <;> rcases b with _|_ <;>
  simp [Matrix.one_apply] <;> split <;> simp
end Hub
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Flat Filter Mat Real
open scoped Topology ENNReal Classical
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
structure Tester (m:Hub J K) (A:Shape J) where
 normer:J → ℝ
 col:Shape J
 deck:Deck Base col
 mat:Mat A col K
namespace Tester
abbrev ten (r:Tester m A) (s:Tester m B):Tester m (A*B) where
 normer:=r.normer+s.normer
 col:=r.col*s.col
 deck:=r.deck.prod s.deck
 mat:=(Mat.kron r.mat s.mat)
def bill (r:Tester m A) (d n) (F:Deck Base B) (x:Mat B A K):=
 m.w d (n+r.normer) F r.deck ((Mat.mm x r.mat))
def EqualVia (r:Tester m A) (s:Tester m B) (f:Mat B A K):Prop:=
 ∀ d n {C} (F:Deck Base C) x,r.bill d n F x=s.bill d n F ((Mat.mm x f.tr))
def Climb (r s:Tester m A):Prop:=
 ∀ {d},0<d → ∀ n {B} (F:Deck Base B) x,s.bill d n F x≤r.bill d n F x
variable {r r':Tester m A} {s s':Tester m B}
private lemma equal (u:Reindex A B) (v:Reindex r.col s.col)
  (h:r.deck.Inlay s.deck (fun j => v j)) (k:(Mat.mm (u.mat K) r.mat)=(Mat.mm s.mat (v.mat K)))
  (e:r.normer=s.normer):r.EqualVia s (u.mat K):=by
 intro d n C F x
 rw [bill,bill,e,Reindex.tr_mat, ← m.w_reix_right F v h,mm_assoc x,
   ← u.sx_assoc r.mat,k]
 simp
lemma swap (r:Tester m A) (s:Tester m B):
  (r.ten s).EqualVia (s.ten r) ((Reindex.swap A B).mat K):=
 equal _ _ (r.deck.inlay_swap s.deck) (Reindex.swap_nat r.mat s.mat) (add_comm ..)
lemma assoc (r:Tester m A) (s:Tester m B) (t:Tester m C):
  ((r.ten s).ten t).EqualVia (r.ten (s.ten t)) ((Reindex.assoc A B C).mat K):=
 equal _ _ (r.deck.inlay_assoc s.deck t.deck) (Reindex.assoc_nat r.mat s.mat t.mat)
  (add_assoc ..)
private lemma bill_bend (r:Tester m A) (s:Tester m B)
  (d n) (F:Deck Base C) (x):
  (r.ten s).bill d n F x =
   s.bill d (n+r.normer) (F.prod r.deck) ((Mat.mm x ((Mat.kron r.mat (1:Mat B B K))))).bend:=by
 simp only [bill,ten,add_assoc]
 rw [← bend_mm,m.w_bend,mm_assoc,kron_mm,mm_one,one_mm]
lemma Climb.ten (hr:r.Climb r') (hs:s.Climb s'):
  (r.ten s).Climb (r'.ten s'):=by
 intro d hd n C F x
 apply le_trans (b:=(r'.ten s).bill d n F x)
 · rw [bill_bend,bill_bend]
   exact hs hd ..
 · rw [swap r',swap r,bill_bend,bill_bend]
   exact hr hd ..
abbrev double (r:Tester m A) (p:Base):Tester m (A+A) where
 normer:=tariff 2 ‖p‖ + r.normer
 col:=r.col+r.col
 deck:=r.deck.double p
 mat:=bidi r.mat r.mat
lemma distrib (r:Tester m A) (s:Tester m B) (p:Base):
  ((r.double p).ten s).EqualVia ((r.ten s).double p) ((Reindex.distrib A A B).mat K):=
 equal _ _ (r.deck.inlay_distrib s.deck p) (Reindex.distrib_nat r.mat r.mat s.mat)
  (add_assoc ..)
private def tag (m:Hub J K) (p:Base):Tester m (1+1) where
 normer:=tariff 2 ‖p‖
 col:=1+1
 deck:=Deck.leg p _
 mat:=1
private lemma via_tag (r:Tester m A) (p:Base):
  (r.double p).EqualVia ((tag m p).ten r) ((Reindex.tag A).mat K):=by
 refine equal _ _ (r.deck.double_inlay p) ?_ rfl
 simp only [tag,double,ten]
 apply Mat.ext; intro j a b
 rw [mm_apply,mm_apply,Reindex.mat_mm_apply,Reindex.mm_mat_apply,kron_apply,Mat.one_apply,Matrix.one_apply]
 rcases a with ⟨_|_,a⟩ <;> rcases b with b|b
 · rw [ite_eq_left (by rfl),one_mul]; rfl
 · rw [ite_eq_right (by intro k; cases k),zero_mul]; rfl
 · rw [ite_eq_right (by intro k; cases k),zero_mul]; rfl
 · rw [ite_eq_left (by rfl),one_mul]; rfl
lemma Climb.double (hr:r.Climb r') {p q:Base} (h : ‖q‖ = ‖p‖ + ‖q-p‖):
  (r.double p).Climb (r'.double q):=by
 have ht:(tag m p).Climb (tag m q):=by
  intro d hd n C F x
  have e:((1+1:Shape J)).card=2:=by ext; change Fintype.card (Unit⊕Unit)=2; decide
  simp only [bill,tag,h,tariff_add]
  have:=m.w_move (n:=n+tariff 2 ‖p‖) F (.leg p _) hd (q-p) x (1:Mat (1+1) (1+1) K)
  rw [Deck.atPos_leg,add_sub_cancel,e,add_assoc] at this
  exact this
 intro d hd n C F x
 rw [via_tag,via_tag]
 exact ht.ten hr hd ..
end Tester
end CurveBSD.BSD.H.Row.Exchange
end
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Flat Filter Topology Mat
open scoped Classical ENNReal
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
open Plane
structure Probe (m:Hub J K) (e:Axis) (d:ℝ) (A:Shape J) extends Tester m A where
 hd:0<d
 near:m.Near (segment ℝ 0 (pos e d)) deck
 plain:m.Plain deck
namespace Probe
variable {e:Axis} {d:ℝ} (r:Probe m e d A)
lemma edge (F:Col m B):m.Edge 0 (pos e d) F.deck r.deck d:=by
 simpa [abs_of_pos r.hd] using Hub.edge_of_near
  (F.near.mono (Set.singleton_subset_iff.mpr (left_mem_segment ℝ 0 (pos e d)))) r.near
abbrev double:Probe m e d (A+A) where
 toTester:=r.toTester.double (pos e d)
 hd:=r.hd
 near:=r.near.double (right_mem_segment ..)
 plain:=Hub.plain_double r.plain _
lemma exists_eval : ∃ f:Plane m A → ℝ≥0∞, ∀ {B} (F:Col m B) x,
  f (span F x)=m.w d r.normer F.deck r.deck (Mat.mm x.tr r.mat):=by
 apply exists_lift
 intro B C F G x y h
 obtain ⟨g,hg,rfl⟩:=span_le.mp h
 rw [tr_mm,mm_assoc]
 exact hg.tr.raw.left r.hd ..
def eval:Plane m A → ℝ≥0∞ := r.exists_eval.choose
lemma eval_span (F:Col m B) (x):
  r.eval (span F x)=m.w d r.normer F.deck r.deck ((Mat.mm x.tr r.mat)):=
 r.exists_eval.choose_spec ..
lemma double_span (F:Col m B) (x):
  2*r.double.eval (span F x)=m.w d r.normer F.deck (r.deck.double (pos e d))
   ((Mat.mm x.tr (bidi r.mat r.mat))):=by
 have k:r.double.normer=(fun _ => d*Real.log 2)+r.normer:=by
  ext j; simp [double,Tester.double,tariff,abs_of_pos r.hd]
 have f:fire d (↑(d*Real.log 2))=2:=by
  rw [fire_coe,mul_div_cancel_left₀ _ r.hd.ne',Real.exp_log (by norm_num)]
  norm_num
 rw [eval_span,k,Market.w, ← f, ← weight_add_const]
 exact weight_add_real (fun _ => d*Real.log 2)
lemma mono:Monotone r.eval:=by
 intro p q
 induction p using Plane.induction; induction q using Plane.induction
 intro h
 obtain ⟨g,hg,rfl⟩:=span_le.mp h
 rw [eval_span,eval_span,tr_mm,mm_assoc]
 exact hg.tr.raw.left r.hd ..
@[simp] theorem bot:r.eval ⊥=0:=by
 rw [← span_zero (m.here 0),eval_span]; simp
lemma eval_shift (v) (p:Plane m A):
  r.eval (shift v p)=fire d (↑v)*r.eval p:=by
 induction p using Plane.induction
 rw [shift_span,eval_span,eval_span,tr_smul,smul_mm,m.w_cash]
lemma double_sum (p q:Plane m A):
  2*r.double.eval (p.sum q)=r.eval p+r.eval q:=by
 induction p using Plane.induction; induction q using Plane.induction
 rw [sum_span,double_span,eval_span,eval_span,tr_bidi,bidi_mm]
 exact (r.double.edge _).bidi r.hd (Col.stack _ _).raw (r.deck.double_stack _) ..
lemma triangle {p:Plane m (A+A)} {q:Plane m A}
  (h:act (inr A A K) q≤p):
  r.eval (act (fst A A K) p)+r.eval q≤2*r.double.eval p:=by
 refine le_trans ?_ (congrArg (fun p => 2*r.double.eval p) (show p⊔act (inr A A K) q=p from
  sup_eq_left.mpr h)).le
 induction p using Plane.induction; induction q using Plane.induction
 rename_i B F x C G y
 have e:(Mat.mm ((cols x ((Mat.mm (inr A A K) y))).tr) (bidi r.mat r.mat)) =
   block ((Mat.mm (((Mat.mm (fst A A K) x)).tr) r.mat))
    ((Mat.mm (((Mat.mm (snd A A K) x)).tr) r.mat)) 0 ((Mat.mm y.tr r.mat)):=by
  rw [tr_cols,tr_mm]
  apply ext_rows <;> apply ext_cols <;> simp
 rw [act_span,act_span,sup_span,double_span,e,eval_span,eval_span]
 exact (r.double.edge _).block r.hd (F.stack G).raw (r.deck.double_stack _) ..
private lemma shear (p:Plane m (A+A)):
  2*r.double.eval (act (block 1 1 0 1) p)≤2*r.double.eval p:=by
 induction p using Plane.induction
 rw [act_span,double_span,double_span,tr_mm,tr_block,mm_assoc]
 have e:(Mat.mm ((block 1 0 1 1:Mat (A+A) (A+A) K)) (bidi r.mat r.mat)) =
   (Mat.mm (bidi r.mat r.mat) (block 1 0 1 1)):=by simp [bidi,block_mm]
 rw [tr_one,tr_zero,e,← mm_assoc]
 exact (Hub.free_shear r.plain _).right r.hd ..
private lemma mix {p q u:Plane m A} (hp:u≤p) (hq:u≤q) (t:Mat A A K):
  act (inr A A K) (act t u)≤act (inl A A K) p⊔act (rows 1 t) q:=by
 rw [act_act,show (Mat.mm (inr A A K) t) = -inl A A K+rows 1 t by apply ext_rows <;> simp]
 exact (act_add _ _ _).trans (by rw [act_neg]; exact sup_le_sup (act_mono _ hp) (act_mono _ hq))
lemma mix_le {p q u:Plane m A} (hp:u≤p) (hq:u≤q) (t:Mat A A K):
  r.eval (p⊔q)+r.eval (act t u) ≤
   2*r.double.eval (act (inl A A K) p⊔act (rows 1 t) q):=by
 simpa using r.triangle (mix hp hq t)
lemma submod {p q u:Plane m A} (hp:u≤p) (hq:u≤q):
  r.eval (p⊔q)+r.eval u≤r.eval p+r.eval q:=by
 rw [← r.double_sum p q]
 refine le_trans ?_ (r.shear _)
 have h:=r.mix_le hp hq 1
 rw [act_one] at h
 rw [Plane.sum,act_sup,act_act,act_act,block_inl,block_inr,rows_eq,mm_one,mm_zero,add_zero]
 exact h
lemma sup (p q:Plane m A):r.eval (p⊔q)≤r.eval p+r.eval q:=by
 simpa using r.submod (p:=p) (q:=q) bot_le bot_le
abbrev ten (s:Probe m e d B):Probe m e d (A*B) where
 toTester:=r.toTester.ten s.toTester
 hd:=r.hd
 near:=r.near.prod s.near
 plain:=r.plain.prod s.plain
lemma eval_ten (s:Probe m e d B) {p q} (hp:r.eval p ≠ ∞) (hq:s.eval q ≠ ∞):
  (r.ten s).eval (p.ten q)=r.eval p*s.eval q:=by
 induction p using Plane.induction; induction q using Plane.induction
 rw [eval_span] at hp hq
 rw [ten_span,eval_span,eval_span,eval_span,tr_kron]
 simp only [ten,Tester.ten,kron_mm]
 exact Market.w_kron hp hq
private lemma eval_bill (F:Col m B) (x):
  r.eval (span F x)=r.bill d 0 F.deck x.tr:=by
 rw [Tester.bill,zero_add,eval_span]
variable {r}
lemma via {s:Probe m e d B} {f}
  (h:r.toTester.EqualVia s.toTester f) (p:Plane m A):
  s.eval (act f p)=r.eval p:=by
 induction p using Plane.induction
 rw [act_span,eval_bill,eval_bill,tr_mm,h]
lemma climb {c:ℝ} {s:Probe m e c A}
  (h:s.toTester.Climb r.toTester) (p):
  r.eval p ^ (d/c) ≤ s.eval p := by
 induction p using Plane.induction
 rw [eval_bill,Tester.bill,m.w_rpow _ _ r.hd s.hd,eval_bill]
 exact h s.hd ..
end Probe
end CurveBSD.BSD.H.Row.Exchange
end
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Flat Filter Mat Real
open scoped Topology ENNReal Classical
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
open Plane
variable {e:Axis} {d:ℝ} {r:Probe m e d A} {s:Probe m e d B}
structure Item (r:Probe m e d A) where
 val:Plane m A
 fin:r.eval val ≠ ∞
lemma Item.ext {r:Probe m e d A} {a₁ a₂:Item r}
  (h1:a₁.val=a₂.val):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Item.mk.injEq]
 exact h1
namespace Item
instance:PartialOrder (Item r):=PartialOrder.lift val (fun _ _ => Item.ext)
lemma le {p q:Item r}:p≤q ↔ p.val≤q.val:=Iff.rfl
instance:OrderBot (Item r) where
 bot:=⟨⊥,by simp⟩
 bot_le _:=le.mpr bot_le
instance:SemilatticeSup (Item r) where
 sup p q:=⟨p.val⊔q.val,
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨p.fin,q.fin⟩) (r.sup ..)⟩
 le_sup_left _ _:=le.mpr le_sup_left
 le_sup_right _ _:=le.mpr le_sup_right
 sup_le _ _ _ h k:=le.mpr (sup_le (le.mp h) (le.mp k))
def ten (p:Item r) (q:Item s):Item (r.ten s):=
 ⟨p.val.ten q.val,by rw [r.eval_ten _ p.fin q.fin]; exact ENNReal.mul_ne_top p.fin q.fin⟩
def worth (p:Item r):=(r.eval p.val).toReal
@[simp] theorem bot:(⊥:Item r).val=⊥:=rfl
@[simp] theorem sup (p q:Item r):(p⊔q).val=p.val⊔q.val:=rfl
variable (p p':Item r) (q q':Item s)
@[simp] theorem val_ten:(p.ten q).val=p.val.ten q.val:=rfl
lemma nonneg:0≤p.worth:=ENNReal.toReal_nonneg
@[simp] theorem worth_bot:(⊥:Item r).worth=0:=by simp [worth]
lemma worth_ten:(p.ten q).worth=p.worth*q.worth:=by
 rw [worth,val_ten,r.eval_ten _ p.fin q.fin,ENNReal.toReal_mul]; rfl
lemma mono:Monotone (worth (r:=r)):=
 fun _ y h => ENNReal.toReal_mono y.fin (r.mono (le.mp h))
lemma submod {z} (h:z≤p) (k:z≤p'):
  (p⊔p').worth+z.worth≤p.worth+p'.worth:=by
 rw [worth,worth,worth,worth, ← ENNReal.toReal_add (p⊔p').fin z.fin,
   ← ENNReal.toReal_add p.fin p'.fin]
 exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨p.fin,p'.fin⟩)
  (r.submod (le.mp h) (le.mp k))
lemma via {f} (h:r.toTester.EqualVia s.toTester f) (e:act f p.val=q.val):
  p.worth=q.worth:=by rw [worth,worth,← e,Probe.via h]
@[simp] theorem bot_ten:(⊥:Item r).ten q=⊥:=by
 apply Item.ext
 simp only [val_ten,bot]
 simpa using (kron_ten (⊥:Plane m A) q.val (0:Mat A A K) (1:Mat B B K)).symm
@[simp] theorem ten_bot:p.ten (⊥:Item s)=⊥:=by
 apply Item.ext
 simp only [val_ten,bot]
 simpa using (kron_ten p.val (⊥:Plane m B) (1:Mat A A K) (0:Mat B B K)).symm
@[simp] theorem sup_ten:(p⊔p').ten q=p.ten q⊔p'.ten q:=
 Item.ext (Plane.sup_ten ..)
@[simp] theorem ten_sup:p.ten (q⊔q')=p.ten q⊔p.ten q':=
 Item.ext (Plane.ten_sup ..)
lemma ten_le {p p':Item r} {q q':Item s} (h:p≤p') (k:q≤q'):
  p.ten q≤p'.ten q':=
 le.mpr (Plane.ten_le (le.mp h) (le.mp k))
def resize (c:ℝ) (p:Item r):Item r:=
 if 0<c then
  ⟨shift (d*log c) p.val,by rw [r.eval_shift]; exact ENNReal.mul_ne_top (fire_ne_top _ _) p.fin⟩
 else ⊥
variable {c a:ℝ}
lemma resize_pos (hc:0<c):(resize c p).val=shift (d*log c) p.val:=by
 rw [resize,ite_eq_left hc]
lemma resize_nonpos (hc:c≤0):resize c p=⊥:=ite_eq_right hc.not_gt
@[simp] theorem resize_zero:resize 0 p=⊥:=resize_nonpos p le_rfl
@[simp] theorem resize_one:resize 1 p=p:=Item.ext (by simp [resize_pos])
@[simp] theorem resize_bot (c:ℝ):resize c (⊥:Item r)=⊥:=by
 rcases lt_or_ge 0 c with h|h
 · exact Item.ext (by simp [resize_pos _ h,shift,scale])
 · exact resize_nonpos _ h
lemma worth_resize (hc:0≤c):(resize c p).worth=c*p.worth:=by
 rcases hc.eq_or_lt with rfl|hc
 · simp
 rw [worth,resize_pos _ hc,r.eval_shift,fire_coe,mul_div_cancel_left₀ _ r.hd.ne',
  exp_log hc,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]
 rfl
lemma resize_mul (hc:0≤c) (a:ℝ):resize c (resize a p)=resize (c*a) p:=by
 rcases lt_or_ge 0 a with ha|ha
 · rcases hc.eq_or_lt with rfl|hc
   · simp
   · exact Item.ext (by rw [resize_pos _ hc,resize_pos _ ha,resize_pos _ (mul_pos hc ha),
      shift_shift,log_mul hc.ne' ha.ne',mul_add])
 · rw [resize_nonpos _ ha,resize_nonpos _ (mul_nonpos_of_nonneg_of_nonpos hc ha),resize_bot]
lemma resize_mul' (ha:0≤a) (c:ℝ):resize c (resize a p)=resize (c*a) p:=by
 rcases lt_or_ge 0 c with hc|hc
 · exact resize_mul _ hc.le _
 · rw [resize_nonpos _ hc,resize_nonpos _ (mul_nonpos_of_nonpos_of_nonneg hc ha)]
lemma resize_mono:Monotone (fun c => resize c p):=by
 intro a c h
 rcases lt_or_ge 0 a with ha|ha
 · apply le.mpr
   rw [resize_pos _ ha,resize_pos _ (ha.trans_le h)]
   exact shift_le _ (mul_le_mul_of_nonneg_left (log_le_log ha h) r.hd.le)
 · dsimp; rw [resize_nonpos _ ha]; exact bot_le
@[simp] theorem resize_sup (c:ℝ):resize c (p⊔p')=resize c p⊔resize c p':=by
 rcases lt_or_ge 0 c with hc|hc
 · exact Item.ext (by simp [resize_pos _ hc])
 · simp [resize_nonpos _ hc]
@[simp] theorem resize_ten (c:ℝ):(resize c p).ten q=resize c (p.ten q):=by
 rcases lt_or_ge 0 c with hc|hc
 · exact Item.ext (by simp [resize_pos _ hc])
 · simp [resize_nonpos _ hc]
@[simp] theorem ten_resize (c:ℝ):p.ten (resize c q)=resize c (p.ten q):=by
 rcases lt_or_ge 0 c with hc|hc
 · exact Item.ext (by simp [resize_pos _ hc])
 · simp [resize_nonpos _ hc]
lemma scale_product (hc:0≤c) (a:ℝ):
  (resize a p).ten (resize c q)=resize (a*c) (p.ten q):=by
 rw [resize_ten,ten_resize,resize_mul' _ hc]
lemma act_resize {f:Mat B A K} (h:act f p.val=q.val) (c):
  act f (resize c p).val=(resize c q).val:=by
 rcases lt_or_ge 0 c with hc|hc
 · rw [resize_pos _ hc,resize_pos _ hc,act_shift,h]
 · simp [resize_nonpos _ hc]
def diag:Item r.double:=
 ⟨p.val.sum p'.val,by
  have h:=ENNReal.add_ne_top.mpr ⟨p.fin,p'.fin⟩
  rw [← r.double_sum] at h
  intro k
  exact h (by rw [k]; simp)⟩
@[simp] theorem val_diag:(p.diag p').val=p.val.sum p'.val:=rfl
lemma worth_diag:2*(p.diag p').worth=p.worth+p'.worth:=by
 unfold worth
 rw [← ENNReal.toReal_add p.fin p'.fin, ← r.double_sum,ENNReal.toReal_mul]
 norm_num
lemma resize_diag (c:ℝ):
  resize c (p.diag p')=(resize c p).diag (resize c p'):=by
 apply Item.ext
 rcases lt_or_ge 0 c with h|h
 · simp [resize_pos _ h]
 · simp [resize_nonpos _ h,Plane.sum]
lemma diag_sup (v w:Item r):
  p.diag v⊔p'.diag w=(p⊔p').diag (v⊔w):=by
 apply Item.ext
 simp [Plane.sum,sup_sup_sup_comm]
structure Tri (x:Item r.double) (p q:Item r):Prop where
 fst_eq:act (fst A A K) x.val=p.val
 rhs:act (inr A A K) q.val≤x.val
lemma diag_tri:Tri (p.diag p') p p':=⟨by simp,le_sup_right⟩
def distribute (x:Item (r.double.ten s)):Item (r.ten s).double:=
 ⟨act ((Reindex.distrib A A B).mat K) x.val,by
  rw [Probe.via (r:=(r.double.ten s)) (s:=(r.ten s).double)
   (Tester.distrib r.toTester s.toTester _)]
  exact x.fin⟩
lemma worth_distribute (x:Item (r.double.ten s)):x.worth=x.distribute.worth:=
 x.via _ (Tester.distrib r.toTester s.toTester _) rfl
lemma distribute_sup (x y:Item (r.double.ten s)):
  (x⊔y).distribute=x.distribute⊔y.distribute:=
 Item.ext (act_sup ..)
lemma distribute_resize (x:Item (r.double.ten s)) (c):
  (resize c x).distribute=resize c x.distribute:=
 Item.ext (x.act_resize x.distribute rfl c)
variable {x y:Item r.double} {p p'}
lemma Tri.worth (h:Tri x p p'):
  p.worth+p'.worth≤2*x.worth:=by
 have k:=r.triangle h.rhs
 rw [h.fst_eq] at k
 have k:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) x.fin) k
 simpa [Item.worth,ENNReal.toReal_add p.fin p'.fin] using k
lemma Tri.sup {v w} (h:Tri x p p') (k:Tri y v w):
  Tri (x⊔y) (p⊔v) (p'⊔w):=
 ⟨by simp [h.fst_eq,k.fst_eq],by simpa using sup_le_sup h.rhs k.rhs⟩
lemma Tri.resize (h:Tri x p p') (c):
  Tri (resize c x) (resize c p) (resize c p'):=by
 refine ⟨x.act_resize p h.fst_eq _, ?_⟩
 rcases lt_or_ge 0 c with k|k
 · rw [resize_pos _ k,resize_pos _ k,act_shift]; exact shift_mono _ h.rhs
 · simp [resize_nonpos _ k]
lemma Tri.ten (h:Tri x p p') (q:Item s):
  Tri (x.ten q).distribute (p.ten q) (p'.ten q):=by
 let f:=(Reindex.distrib A A B).mat K
 have e:(Mat.mm (fst _ _ _) f)=(Mat.kron (fst A A K) (1:Mat B B K)):=by
  apply Mat.ext; intro j i k
  rw [mm_apply,Reindex.mm_mat_apply,kron_apply]
  rcases i with ⟨a,b⟩
  rcases k with ⟨c|c,d⟩ <;> simp [Reindex.distrib,Equiv.sumProdDistrib,Matrix.one_apply]
  · change fst (A*B) (A*B) K j (a,b) (Sum.inl (c,d))=_
    rw [fst_inl_apply]
    have pair:(a,b)=(c,d) ↔ a=c∧b=d:=Prod.mk.injEq .. |>.to_iff
    split_ifs <;> tauto
  · exact fst_inr_apply ..
 have e':inr _ _ _=(Mat.mm f ((Mat.kron (inr A A K) (1:Mat B B K)))):=by
  apply Mat.ext; intro j i k
  rw [mm_apply,Reindex.mat_mm_apply,kron_apply]
  rcases k with ⟨c,d⟩
  rcases i with ⟨a,b⟩|⟨a,b⟩ <;> simp [Reindex.distrib,Equiv.sumProdDistrib,inr_inr_apply,Matrix.one_apply]
  have pair:(c,d)=(a,b) ↔ c=a∧d=b:=Prod.mk.injEq .. |>.to_iff
  split_ifs <;> first
   | tauto
   | exact (if_pos ‹b=d›).symm
   | exact (if_neg ‹¬ b=d›).symm
 constructor
 · change act _ (act f (x.val.ten q.val))=_
   rw [act_act,e,kron_ten,h.fst_eq,act_one]; rfl
 · rw [e',val_ten, ← act_act,kron_ten,act_one]
   exact act_mono _ (Plane.ten_le h.rhs le_rfl)
end Item
end CurveBSD.BSD.H.Row.Exchange
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory Limits BSD.SharedCat
variable {A:Arith} {X:A.C} {S T:Subobject X} {L U:Cut X}
lemma mass_grade (h:S≤T):
  mass (S.grade T)=mass (T:A.C)-mass (S:A.C):=by
 exact eq_sub_of_add_eq' (mass_shortExact (Subobject.gradeSC_shortExact h)).symm
lemma deg_grade (h:S≤T):
  deg (S.grade T)=subdeg T-subdeg S:=by
 exact eq_sub_of_add_eq' (deg_shortExact (Subobject.gradeSC_shortExact h)).symm
lemma subdeg_ofGrade (S T:Subobject X) (R:Subobject (S.grade T)):
  subdeg (S.ofGrade T R)=subdeg R+subdeg S:=by
 rw [Subobject.ofGrade,subdeg_pull_epi,subdeg_push_mono, ← subdeg_kernelSubobject,
  Subobject.kernel_proj]
lemma mass_ofGrade (S T:Subobject X) (R:Subobject (S.grade T)):
  mass (S.ofGrade T R:A.C)=mass (R:A.C)+mass (S:A.C):=by
 rw [← size_liftCut,Subobject.ofGrade,liftCut_pull,liftCut_push,
  size_pullCut,pushCut_top_of_epi,top_inf_eq,size_pushCut_mono,
  size_liftCut,pullCut_proj_bot,size_liftCut]
lemma mass_cutGrade (hl:Rational L) (hu:Rational U) (h:L≤U):
  mass (cutGrade L U)=size U-size L:=by
 rw [cutGrade,mass_grade (hl.sat_mono hu h),hu.mass_sat,hl.mass_sat]
lemma deg_cutGrade (hl:Rational L) (hu:Rational U) (h:L≤U):
  deg (cutGrade L U)=cutDeg U-cutDeg L:=
 deg_grade (hl.sat_mono hu h)
lemma Saturated.bundle_grade (hs:Saturated S) (T:Subobject X):
  Bundle (S.grade T):=by
 have:=hs.bundle
 unfold Subobject.grade
 infer_instance
instance [Bundle S.quot]:Bundle (S.grade T):=
 (show Saturated S from inferInstanceAs (Bundle S.quot)).bundle_grade _
lemma Rational.bundle_cutGrade (hl:Rational L) (U:Cut X):
  Bundle (cutGrade L U):=
 hl.saturated.bundle_grade _
lemma cutGradeOut_le_iff (P Q:Cut (cutGrade L U)):
  cutGradeOut L U P≤cutGradeOut L U Q ↔ P≤Q:=by
 rw [cutGradeOut,cutGradeOut,pullCut_le_pullCut_iff,pushCut_le_pushCut_iff]
lemma cutGradeOut_mono (L U:Cut X):Monotone (cutGradeOut L U):=
 fun P Q => (cutGradeOut_le_iff P Q).mpr
lemma cutGradeOut_bot (hl:Rational L) (U:Cut X):
  cutGradeOut L U ⊥=L:=by
 rw [cutGradeOut,pushCut_bot,pullCut_proj_bot,hl.liftCut_sat]
lemma cutGradeOut_top (hl:Rational L) (hu:Rational U) (h:L≤U):
  cutGradeOut L U ⊤=U:=by
 rw [cutGradeOut,pushCut_top,Subobject.image_gradeι,liftCut_push,
  pullCut_pushCut,pullCut_proj_bot,hl.liftCut_sat,hu.liftCut_sat,sup_eq_right.mpr h]
lemma le_cutGradeOut (hl:Rational L) (Q:Cut (cutGrade L U)):
  L≤cutGradeOut L U Q:=
 (cutGradeOut_bot hl U).ge.trans (cutGradeOut_mono _ _ bot_le)
lemma cutGradeOut_le (hl:Rational L) (hu:Rational U) (h:L≤U)
  (Q:Cut (cutGrade L U)):
  cutGradeOut L U Q≤U:=
 (cutGradeOut_mono _ _ le_top).trans (cutGradeOut_top hl hu h).le
lemma size_cutGradeOut (hl:Rational L) (Q:Cut (cutGrade L U)):
  size (cutGradeOut L U Q)=size Q+size L:=by
 rw [cutGradeOut,size_pullCut,pushCut_top_of_epi,top_inf_eq,pullCut_proj_bot,
  hl.liftCut_sat,size_pushCut_mono]
lemma rational_cutGradeOut {Q:Cut (cutGrade L U)}:
  Rational (cutGradeOut L U Q) ↔ Rational Q:=by
 rw [cutGradeOut,rational_pull_iff,rational_push_iff]
lemma Rational.cutGradeOut {Q:Cut (cutGrade L U)} (hq:Rational Q):
  Rational (cutGradeOut L U Q):=
 rational_cutGradeOut.mpr hq
lemma sat_cutGradeOut (hl:Rational L) (hu:Rational U) (h:L≤U)
  {Q:Cut (cutGrade L U)} (hq:Rational Q):
  sat (cutGradeOut L U Q)=(sat L).ofGrade (sat U) (sat Q):=by
 rw [cutGradeOut,Subobject.ofGrade,(hq.push _).sat_pull,hq.sat_push_mono]
 rw [Subobject.image_gradeι]
 apply hu.saturated.push _ (saturated_image_of_epi _)
 rw [Subobject.kernel_proj]
 exact hl.sat_mono hu h
lemma cutDeg_cutGradeOut (hl:Rational L) (hu:Rational U) (h:L≤U)
  {Q:Cut (cutGrade L U)} (hq:Rational Q):
  cutDeg (cutGradeOut L U Q)=cutDeg Q+cutDeg L:=by
 simp only [← subdeg_sat,sat_cutGradeOut hl hu h hq,subdeg_ofGrade]
lemma Rational.cutGradeIn {P:Cut X} (hp:Rational P) (L U:Cut X):
  Rational (cutGradeIn L U P):=
 (hp.push (sat L).proj).pull _
@[simp]
lemma cutGradeIn_out (L U:Cut X) (Q:Cut (cutGrade L U)):
  cutGradeIn L U (cutGradeOut L U Q)=Q:=by
 rw [cutGradeOut,cutGradeIn,pushCut_pullCut_of_epi,pullCut_pushCut_of_mono]
lemma cutGradeOut_in_eq (hl:Rational L) (hu:Rational U) (P:Cut X):
  cutGradeOut L U (cutGradeIn L U P)=(L⊔U)⊓(L⊔P):=by
 rw [cutGradeOut,cutGradeIn,pushCut_pullCut,pullCut_inf,pullCut_pushCut]
 rw [pushCut_top,Subobject.image_gradeι,liftCut_push,pullCut_pushCut,pullCut_proj_bot,
  hl.liftCut_sat,hu.liftCut_sat]
variable {P:Cut X}
lemma cutGradeOut_in (hl:Rational L) (hu:Rational U) (h:L≤P) (k:P≤U):
  cutGradeOut L U (cutGradeIn L U P)=P:=by
 rw [cutGradeOut_in_eq hl hu,sup_eq_right.mpr (h.trans k),sup_eq_right.mpr h,
  inf_eq_right.mpr k]
lemma size_cutGradeIn (hl:Rational L) (hu:Rational U) (h:L≤P) (k:P≤U):
  size (cutGradeIn L U P)=size P-size L:=by
 rw [eq_sub_iff_add_eq, ← size_cutGradeOut hl,cutGradeOut_in hl hu h k]
lemma cutDeg_cutGradeIn (hl:Rational L) (hu:Rational U) (hp:Rational P)
  (h:L≤P) (k:P≤U):
  cutDeg (cutGradeIn L U P)=cutDeg P-cutDeg L:=by
 rw [eq_sub_iff_add_eq, ← cutDeg_cutGradeOut hl hu (h.trans k) (hp.cutGradeIn L U),
  cutGradeOut_in hl hu h k]
noncomputable def cutGradeTopIso (L:Cut X):
  cutGrade L ⊤ ≅ (sat L).quot:=by
 rw [cutGrade,sat_top]
 exact asIso ((sat L).gradeι ⊤)
end CurveBSD.BSD.P2.H
end
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Real MeasureTheory Filter Set
open scoped Topology
def flag (c:ℝ):Bool → ℝ
 | false => 1
 | true => c
def slate (c u v:ℝ):Bool×Bool → ℝ
 | (false,false) => 1
 | (false,true) => u
 | (true,false) => v
 | (true,true) => c
lemma Stack.add {I:Type} [Fintype I] {f:(I → ℝ) → ℝ}
  (h:Stack f) (x y):f (x+y)≤f x+f y:=by
 have a:(0:ℝ)≤1/2:=by norm_num
 have k:=h.convex.2 (mem_univ x) (mem_univ y) a a (by norm_num)
 rw [← smul_add,h.hom _ a,smul_eq_mul,smul_eq_mul] at k
 linarith
lemma Stack.profile {f:(Bool → ℝ) → ℝ} (h:Stack f)
  (unit:f (Pi.single true 1)=1):Profile (f∘flag) where
 convex:=by
  convert! h.linear (flag 0) (Pi.single true 1) using 1
  ext
  dsimp only [Function.comp_apply]
  congr 1
  ext i; cases i <;> simp [flag]
 mono:=fun _ _ k => h.mono (by intro i; cases i; exact le_rfl; exact k)
 clipped:=by
  intro c hc
  dsimp
  rw [← h.clip]
  congr 1
  ext i; cases i <;> simp [flag,hc]
 excess:=by
  intro x y k
  have l:=h.add (flag x) ((y-x)•Pi.single true 1)
  rw [h.hom _ (sub_nonneg.mpr k),unit,show flag x+(y-x)•Pi.single true 1=flag y by
   ext i; cases i <;> simp [flag]] at l
  dsimp; linarith
 bound c:=by
  rcases le_total c 0 with hc|hc
  · exact hc.trans (h.nonneg _)
  have k:c•(Pi.single true 1:Bool → ℝ)≤flag c:=by
   intro i; cases i <;> simp [flag]
  simpa only [h.hom _ hc,unit,mul_one,Function.comp_apply] using h.mono k
private lemma recenter {f g:(Bool → ℝ) → ℝ}
  (hf:Stack f) (hg:Stack g) (pf:Profile (f∘flag))
  {v a:ℝ} (hv:0<v) (df:HasDerivAt (f∘flag) a v)
  (eg : ∀ x,g x=f (flag v*x)):
  Regular g ∧
   fderiv ℝ g 1 (Pi.single false 1)=f (flag v)-v*a ∧
   fderiv ℝ g 1 (Pi.single true 1)=v*a:=by
 have p:HasDerivAt (fun t:ℝ => g (1+t•Pi.single false 1)) (f (flag v)-v*a) 0:=by
  have id:=(hasDerivAt_id' (0:ℝ)).const_add 1
  have h:=id.mul (df.comp_of_eq 0 ((hasDerivAt_const (0:ℝ) v).fun_div id (by simp)) (by simp))
  simp only [Function.comp_apply,add_zero,div_one,one_mul,one_pow,mul_one,
   zero_sub,mul_neg] at h
  rw [sub_eq_add_neg,mul_comm v]
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (-1:ℝ)<0 by norm_num)] with t ht
  have hp:0<1+t:=by linarith
  dsimp
  rw [eg, ← hf.hom _ hp.le]
  congr 1
  ext i; cases i <;> simp [flag]
  field_simp
 have q:HasDerivAt (fun t:ℝ => g (1+t•Pi.single true 1)) (v*a) 0:=by
  have h:=df.comp_of_eq 0 (((hasDerivAt_id' (0:ℝ)).const_add 1).const_mul v) (by simp)
  simp only [mul_one] at h
  rw [mul_comm]
  apply h.congr_of_eventuallyEq (.of_forall fun t => ?_)
  dsimp
  rw [eg]
  congr 1
  ext i; cases i <;> simp [flag]
 have r:Regular g:=by
  refine ⟨hg, ?_,hg.diff ?_⟩
  · rw [eg,mul_one]; exact hv.trans_le (pf.bound _)
  · rintro (_|_)
    · exact p.differentiableAt
    · exact q.differentiableAt
 rw [← r.mul, ← r.mul]
 exact ⟨r,(r.line _).unique p,(r.line _).unique q⟩
private lemma uncenter {H:ℝ → ℝ} {v a:ℝ} (hv:0<v)
  (d:HasDerivAt (fun t => H (v*(1+t))) (v*a) 0):
  HasDerivAt H a v:=by
 have k:=d.comp_of_eq v (((hasDerivAt_id' v).div_const v).sub_const 1)
  (by simp [hv.ne'])
 simpa [Function.comp_def,show ∀ x,v*(x/v)=x by intro; field_simp,show v*a*v⁻¹=a by field_simp] using k
lemma flag_nonneg {u:ℝ} (hu:0≤u):0≤flag u:=by
 intro i; cases i; exact zero_le_one; exact hu
lemma Bourse.slice (M:Bourse) (X Y:M.Panel Bool)
  (pX:Profile (M.price X∘flag)) (pY:Profile (M.price Y∘flag))
  (scale : ∀ (a b:Bool → ℝ),0≤a → 0≤b →
   ∃ X' Y',(∀ x,M.price X' x=M.price X (a*x)) ∧
    (∀ x,M.price Y' x=M.price Y (b*x)) ∧
    ∀ x,M.price (M.pair X' Y') x=M.price (M.pair X Y)
     (fun k => a k.1*b k.2*x k))
  (c:ℝ):
  Slice (M.price X∘flag) (M.price Y∘flag) c
   (fun u v => M.price (M.pair X Y) (slate c u v)):=by
 have h:=M.stack (M.pair X Y)
 constructor
 · intro v
   convert! h.linear (slate c 0 v) (Pi.single (false,true) 1) using 1
   ext u; congr 1; ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate]
 · intro u
   convert! h.linear (slate c u 0) (Pi.single (true,false) 1) using 1
   ext v; congr 1; ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate]
 · intro u u' v v' a b
   have join:slate c u' v⊔slate c u v'=slate c u' v':=by
    ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate,a,b]
   have meet:slate c u' v⊓slate c u v'=slate c u v:=by
    ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate,a,b]
   rw [← join, ← meet]
   exact h.submod ..
 · rintro u v hu _ rfl
   refine Eq.trans ?_ (M.factor X Y (flag v) (flag_nonneg hu.le))
   congr 1
   ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate,flag,mul_comm]
 · rintro u v a b hu hv rfl ha hb
   obtain ⟨X',Y',ex,ey,eq⟩:=scale _ _ (flag_nonneg hv.le) (flag_nonneg hu.le)
   obtain ⟨hx,dx,dx'⟩:=recenter (M.stack _) (M.stack _) pX hv ha ex
   obtain ⟨hy,dy,dy'⟩:=recenter (M.stack _) (M.stack _) pY hu hb ey
   have d i j:=(M.joint hx hy).line (Pi.single (i,j) 1)
   simp only [(M.joint hx hy).mul,M.partial_derivative hx hy] at d
   constructor
   · apply uncenter hu
     dsimp
     rw [mul_left_comm, ← dy', ← dx]
     exact (d false true).congr_of_eventuallyEq (.of_forall fun t => by
      dsimp; rw [eq]; congr 1
      ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate,flag,mul_comm])
   · apply uncenter hv
     dsimp
     rw [mul_left_comm,mul_comm _ (v*a), ← dx', ← dy]
     exact (d true false).congr_of_eventuallyEq (.of_forall fun t => by
      dsimp; rw [eq]; congr 1
      ext ⟨i,j⟩; cases i <;> cases j <;> simp [slate,flag,mul_comm])
end CurveBSD.BSD.H.Row.Exchange
end
section
namespace CurveBSD.BSD.H.Slot
open NumberField Twist Real
namespace Echo
variable {p:Nat.Primes} {K:Type} [Field K]
variable {σ σ':K →+* CPlus p}
def Small (σ:K →+* CPlus p):Prop := ∀ x:𝓞 K, ‖σ x‖ ≤ 1
lemma eval_small (hs:Small σ) (j:ℤ) (x:Twist (Ink p) K):
  ‖eval j σ x‖ ≤ 1:=by
 induction x using Twist.induction with
 | zero => simp
 | add x y hx hy =>
   rw [map_add]
   exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
 | simple r x =>
   rw [eval_smul,eval_inc,Algebra.algebraMap_self_apply,norm_mul]
   exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (Font.norm_ghost_le ..)) (hs x)
def ball (hs:Small σ) (j:ℤ):Twist (Ink p) K →+* BallRing (CPlus p):=
 (eval j σ).codRestrict _ (eval_small hs j)
lemma ball_left (hs:Small σ) (j) (r:Ink p):
  ball hs j (algebraMap _ (Twist (Ink p) K) r)=Font.ghostPlus j r:=
 Subtype.ext (eval_left ..)
open WittVector hiding eval
def cast:BallRing (CPlus p) →+* ModP (BallRing (CPlus p)) p:=Ideal.Quotient.mk _
lemma cast_eq {x y:BallRing (CPlus p)}:
  cast x=cast y ↔ ‖(x:CPlus p)-y‖ ≤ (p:ℝ)⁻¹:=by
 rw [cast,Ideal.Quotient.eq,Ideal.mem_span_singleton]
 simpa only [pow_one] using! (BallRing.p_pow_dvd p (x-y) 1)
open Font in
lemma cast_ghost (r:Ink p) (j:ℤ):
  cast (ghostPlus j r)=Tilt.stage 0 (Tilt.phi j (digit 0 r)):=by
 change Ideal.Quotient.mk _ (Tilt.eval (witt (phi j r)))=_
 rw [Tilt.mk_eval,coeff_witt,Nat.cast_zero,Tilt.phi_zero,digit_phi]
def Advance (σ σ':K →+* CPlus p) (i:ℕ):Prop:=
 ∀ x:𝓞 K, ‖σ' x-σ x^(p:ℕ)^i‖ ≤ (p:ℝ)⁻¹
lemma echo (hs:Small σ) (hs':Small σ') {i:ℕ}
  (h:Advance σ σ' i) (j:ℤ) (x:Twist (Ink p) K):
  ‖eval (j+i) σ' x-eval j σ x^(p:ℕ)^i‖ ≤ (p:ℝ)⁻¹:=by
 suffices cast (ball hs' (j+i) x)=cast (ball hs j x)^(p:ℕ)^i by
  rw [← map_pow,cast_eq] at this
  exact this
 induction x using Twist.induction with
 | zero => simp [p.2.ne_zero]
 | add x y hx hy => rw [map_add,map_add,map_add,map_add,add_pow_char_pow,hx,hy]
 | simple r x =>
   rw [Twist.smul_eq,map_mul,map_mul,map_mul,map_mul,mul_pow]
   congr 1
   · rw [ball_left,ball_left,cast_ghost,cast_ghost,add_comm j,
      Tilt.phi_add,Tilt.phi_nat,map_pow]
   · rw [← map_pow,cast_eq]
     change ‖eval (j+i) σ' (inc (Ink p) x)-eval j σ (inc (Ink p) x)^(p:ℕ)^i‖ ≤ _
     rw [eval_inc,eval_inc]
     exact h x
variable [NumberField K]
lemma span_of_eval (j:ℤ) (σ:K →+* CPlus p) {x y:Twist (Ink p) K}
  (h : ‖eval j σ x‖ ≤ ‖eval j σ y‖):
  ∃ r s,x=Ink.beta j σ*r+y*s:=by
 let a:=eval j σ x/eval j σ y
 have ha : ‖a‖ ≤ 1:=by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
 have he:eval j σ x=eval j σ y*a:=by
  by_cases hy:eval j σ y=0
  · rw [hy,norm_zero] at h
    rw [hy,zero_mul,norm_le_zero_iff.mp h]
  · exact (mul_div_cancel₀ _ hy).symm
 obtain ⟨s,hs⟩:=Ink.ghost_surj j a ha
 let t:=algebraMap (Ink p) (Twist (Ink p) K) s
 have hq:eval j σ (x-y*t)=0:=by
  rw [map_sub,map_mul,eval_left,hs,he,sub_self]
 obtain ⟨r,hr⟩:=(Ink.beta_dvd ..).mpr hq
 exact ⟨r,t,sub_eq_iff_eq_add.mp hr⟩
lemma coprime_of_eval (j:ℤ) (σ:K →+* CPlus p) {x:Twist (Ink p) K}
  (h:1 ≤ ‖eval j σ x‖):IsCoprime (Ink.beta j σ) x:=by
 obtain ⟨r,s,e⟩:=span_of_eval (x:=1) (y:=x) j σ (by simpa)
 exact ⟨r,s,by rw [mul_comm r,mul_comm s]; exact e.symm⟩
lemma coprime_inc (j:ℤ) (σ:K →+* CPlus p) {x:𝓞 K} (h:1 ≤ ‖σ x‖):
  IsCoprime (Ink.beta j σ) (inc (Ink p) x):=
 coprime_of_eval j σ (by rw [eval_inc]; exact h)
lemma coprime_beta (j:ℤ) (hs':Small σ') {x:𝓞 K} (h:1 ≤ ‖σ x-σ' x‖):
  IsCoprime (Ink.beta j σ) (Ink.beta j σ'):=by
 obtain ⟨s,hs⟩:=Ink.ghost_surj j _ (hs' x)
 let y:=inc (Ink p) x-algebraMap (Ink p) (Twist (Ink p) K) s
 have hy (τ):eval j τ y=τ x-σ' x:=by rw [map_sub,eval_inc,eval_left,hs]; rfl
 have he:=coprime_of_eval (x:=y) j σ (by rwa [hy])
 exact he.of_isCoprime_of_dvd_right ((Ink.beta_dvd ..).mpr (by rw [hy,sub_self]))
lemma span_shade (j:ℤ) (σ:K →+* CPlus p) {x:Twist (Ink p) K}
  {t:ℝ} (ht:0≤t)
  (h : ‖eval j σ x‖ ≤ exp (-((p:ℝ)^j*t))):
  ∃ r s,x=Ink.beta j σ*r+algebraMap _ _ (Ink.shade p t)*s:=
 span_of_eval j σ (by rw [eval_left,Ink.norm_ghost_shade,posPart_of_nonneg ht]; exact h)
lemma span_p (j:ℤ) (σ:K →+* CPlus p) {t:ℝ} (ht:0≤t)
  (h:(p:ℝ)^j*t≤log p):
  ∃ r s,(p:Twist (Ink p) K)=Ink.beta j σ*r+algebraMap _ _ (Ink.shade p t)*s:=by
 apply span_shade j σ ht
 have hnorm : ‖(p:CPlus p)‖ = (p:ℝ)⁻¹:=by
  simpa using WPrime.norm_mul_p (p:=p) (1:CPlus p)
 rw [map_natCast,hnorm]
 exact le_trans (by rw [exp_neg,exp_log (Ink.p_pos p)]) (exp_le_exp.mpr (neg_le_neg h))
def Pair (j:ℤ) (σ:K →+* CPlus p) (j':ℤ) (σ':K →+* CPlus p):Prop:=
 (∃ i:ℕ,j'=j+i∧Advance σ σ' i) ∨
 (∃ i:ℕ,j=j'+i∧Advance σ' σ i)
lemma span_echo {j j':ℤ} (hs:Small σ) (hs':Small σ') (he:Pair j σ j' σ')
  {t:ℝ} (ht:0≤t) (h:(p:ℝ)^j*t≤log p) (h':(p:ℝ)^j'*t≤log p):
  ∃ r s,Ink.beta j' σ' =
   Ink.beta j σ*r+algebraMap _ _ (Ink.shade p t)*s:=by
 apply span_shade j σ ht
 have hh {u:ℝ} (hu:u≤log p):(p:ℝ)⁻¹≤exp (-u):=
  le_trans (by rw [exp_neg,exp_log (Ink.p_pos p)]) (exp_le_exp.mpr (neg_le_neg hu))
 rcases he with ⟨i,rfl,hi⟩ | ⟨i,rfl,hi⟩
 · have he:=echo hs hs' hi j (Ink.beta (j+i) σ')
   rw [Ink.eval_beta,zero_sub,norm_neg,norm_pow] at he
   have hp:=pow_ne_zero i p.2.ne_zero
   apply le_of_pow_le_pow_left₀ hp (exp_pos _).le
   rw [← exp_nat_mul,Nat.cast_pow,mul_neg,← mul_assoc,mul_comm ((p:ℝ)^i)]
   rw [zpow_add₀ (Ink.p_pos p).ne',zpow_natCast] at h'
   exact he.trans (hh h')
 · have he:=echo hs' hs hi j' (Ink.beta j' σ')
   rw [Ink.eval_beta,zero_pow (pow_ne_zero i p.2.ne_zero),sub_zero] at he
   exact he.trans (hh h)
end CurveBSD.BSD.H.Slot.Echo
end
namespace CurveBSD
open Polynomial Real
namespace BSD.P2.Collision
variable {F:Level}
def val (F:Level):F →+* Qbar:=algebraMap F Qbar
@[simp] lemma val_apply (x:F):val F x=x:=rfl
def gauge (F:Level) (v:Place F):Gauge F where
 H:=Pole.H.down F v
 av:=(F.above v).abs.comp (val F).injective
 cases:=by rw [Pole.down_eq,Pole.H_inl]; split <;> simp
 ultra h:=by
  rw [Pole.down_eq,Pole.H_inl] at h
  split at h
  · exact (one_ne_zero h).elim
  intro x y
  exact AbsPlace.nonarch ‹_› _ _
lemma gauge_av (v:Place F) (x:F):
  (gauge F v).av x=(F.above v).abs x:=rfl
lemma gauge_norm (v:Place F) (x:F):
  (gauge F v).av x = ‖algebraMap F v.Completion x‖ := by
 rw [gauge_av,AbsPlace.abs_coe,Level.res_above]
@[simp] lemma gauge_res (v:AbsPlace) (x:F):
  (gauge F (v.res F)).av x=v.abs x:=by rw [gauge_norm,AbsPlace.abs_coe]
@[simp] lemma gauge_finite (v:FPlace F):
  (gauge F (.finite v)).H=0:=by
 rw [gauge]
 dsimp only
 rw [Pole.down_eq,Pole.H_inl,ite_eq_right (AbsPlace.not_isArch_of_res (Level.res_above _))]
@[simp] lemma gauge_infinite (v:IPlace F):
  (gauge F (.infinite v)).H=1:=by
 rw [gauge]
 dsimp only
 rw [Pole.down_eq,Pole.H_inl,ite_eq_left (AbsPlace.isArch_of_res (Level.res_above _))]
lemma down_H (v:Place F):Pole.H.down F v=(gauge F v).H:=rfl
structure Price (F:Level) (K n:ℕ) (p:Pole) (s:ℝ) (x:F[X]):Prop where
 deg:x.natDegree≤n
 paid (v:Place F) (i:ℕ):(gauge F v).av (x.coeff i) ≤
  exp (K * p.down F v+s*(gauge F v).H)
variable {K n:ℕ} {p q:Pole} {s t:ℝ} {x y:F[X]}
lemma Price.paid' (hx:Price F K n p 0 x) (v:Place F) (i:ℕ):
  (gauge F v).av (x.coeff i)≤exp (K * p.down F v):=by simpa using hx.paid v i
lemma Gauge.av_nat_price {R:Type*} [Field R] (v:Gauge R) (i:ℕ):
  v.av i≤exp (i*v.H):=by
 rcases v.cases with h|h
 · rw [h,mul_zero,exp_zero]
   exact (v.ultra h).apply_natCast_le_one (map_zero_le v.av 1) (map_one v.av)
 · rw [h,mul_one]
   exact (v.av_nat i).trans (le_trans (by linarith) (add_one_le_exp (i:ℝ)))
end BSD.P2.Collision
end CurveBSD
end
