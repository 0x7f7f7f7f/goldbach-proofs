import Conjectures.Goldbach.Bsd386Dispersion.Volume051
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.QuadraticDiscriminant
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
open World
structure Archive (K D:Type) [CommSemiring K] where
 t:Temp → Tape K D
 charge:Temp → ℝ
abbrev Wire (K D:Type) [CommSemiring K]:=Temp → Vec K D
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι} {v:View K z}
variable {D:Type}
abbrev Feed (v:View K z) (D:Type):=(i:ι) → (v.s i).L → D
structure Plug (v:View K z) (D:Type) where
 feed:Feed v D
 f:ι → Point → Point
 inj (i):Function.Injective (f i)
 off:ι → ℕ
def shift (c:Base):Point → Point:=Space.map (· + c)
lemma shift_iso (c:Base):Isometry (shift c):=
 Space.isometry_map (isometry_add_right _)
lemma shift_origin (c:Base):shift c 0=c.place:=by
 rw [← Space.ofBase_zero,shift,Space.map_ofBase,zero_add]
namespace Plug
def center (c:ι → Base) (r:Feed v D) (off:ι → ℕ):Plug v D:=
 ⟨r,fun i => shift (c i),fun i => (shift_iso (c i)).injective,off⟩
variable (e:Plug v D)
def row (i:ι) (r:Row):Row:=
 (r.1.mapX (e.f i),e.off i+r.2)
lemma inj_row (i:ι):Function.Injective (e.row i):=by
 intro a b h
 exact Prod.ext (Prod.ext (e.inj i (congrArg (fun r => r.1.1) h))
  (congrArg (fun r => r.1.2) h)) (Nat.add_left_cancel (congrArg Prod.snd h))
def play:Wire K D →+* Run v:=
 RingHom.pi fun i => (Signal.rename (e.row i)).comp
  ((Signal.pull (e.feed i)).comp (Pi.evalRingHom _ (z.t i)))
lemma run (x:Wire K D) (i):
  e.play x i=Signal.rename (e.row i) (Signal.pull (e.feed i) (x (z.t i))):=rfl
lemma play_X (u:Temp → Row):
  e.play (fun t => Signal.X (u t)) =
   rowX v (fun i => e.row i (u (z.t i))):=by
 funext i
 simp [run,rowX]
lemma play_C (x:D → K):
  e.play (fun _ => Signal.C x)=beam e.feed x:=by
 funext i
 simp [run]
def tape (i:ι) (a:Tape K D):Tape K (v.s i).L:=
 Bose.rename (e.row i) (Bose.move (Pair.mapX (e.f i)) (Bose.pull (e.feed i) a))
lemma tape_mask {I:Type} [Fintype I] (i:ι) (M:Mask Plane I)
  (g:Plane → Point) (u:I → Row) (x:Wire K D):
  e.tape i (M.taps g u (x (z.t i))) =
   M.taps (e.f i∘g) (e.row i∘u) (e.play x i):=by
 rw [tape,Mask.pull_taps,Mask.move_taps,Mask.rename_taps]
 rfl
lemma tape_append (i:ι) (a b:Tape K D):
  e.tape i (a ++ b)=e.tape i a ++ e.tape i b:=by
 simp only [tape,Bose.pull,Bose.move,Bose.rename,List.map_append]
lemma unnormalized (i:ι) (a:Tape K D):
  Bose.fac (z.t i) loc (e.tape i a) =
   Factor.map (e.f i) (Factor.pull (e.feed i) (Bose.fac (z.t i) loc a)):=by
 rw [← Bose.fac_pull,← Bose.fac_move]
 exact Bose.fac_rename _ _ (e.inj_row i).injOn (fun _ _ => rfl)
lemma offset (i:ι) (a:Tape K D) {r} (h:r∈Bose.vars (e.tape i a)):
  e.off i≤r.2:=by
 obtain ⟨_,_,rfl⟩:=Bose.vars_rename _ _ h
 exact Nat.le_add_right ..
end Plug
def Colors (n:ι → ℕ) (S:ι → Set Row):Prop:=
 ∀ i, ∀ r∈S i,r.2<n i
abbrev Trim (n:ι → ℕ) (w:World v):Prop:=Colors n w.vars
abbrev Low (n:ι → ℕ) (x:Run v):Prop:=Colors n (fun i => Signal.vars (x i))
namespace Colors
variable {n m:ι → ℕ} {S T:ι → Set Row} {w r:World v} {x y:Run v}
lemma exists_colors (f : ∀ i,(S i).Finite) : ∃ n,Colors n S:=by
 choose n h using fun i => ((f i).image Prod.snd).bddAbove
 exact ⟨fun i => n i+1,fun i _ m => Nat.lt_succ_of_le (h i ⟨_,m,rfl⟩)⟩
lemma mono (h:Colors m S) (l : ∀ i,m i≤n i):Colors n S:=
 fun i r mr => lt_of_lt_of_le (h i r mr) (l i)
lemma sub (h:Colors n T) (l : ∀ i,S i⊆T i):Colors n S:=
 fun i r mr => h i r (l i mr)
lemma union (h:Colors n S) (k:Colors n T):Colors n (fun i => S i∪T i):=by
 rintro i r (l|l)
 exacts [h i _ l,k i _ l]
lemma bot:Trim n (⊥:World v):=by
 intro i; simp [vars]
end Colors
section
open CurveBSD.BSD.H.BN.Colors
variable {n m:ι → ℕ} {S T:ι → Set Row} {w r:World v} {x y:Run v}
lemma trim_append:
  Trim n (w ++ r) ↔ Trim n w∧Trim n r:=by
 simp only [Trim,Colors,append_vars,Set.mem_union,or_imp,forall_and]
end
namespace Colors
variable {n m:ι → ℕ} {S T:ι → Set Row} {w r:World v} {x y:Run v}
lemma append (h:Trim n w) (k:Trim n r):Trim n (w ++ r):=
 trim_append.mpr ⟨h,k⟩
lemma beam (r:Feed v D) (x:D → K):Low n (beam (v:=v) r x):=by
 intro i; simp
lemma row {r} (h : ∀ i,(r i:Row).2<n i):Low n (rowX v r):=by
 intro i j m
 obtain rfl:=Set.mem_singleton_iff.mp (Signal.vars_X _ m)
 exact h _
lemma add (h:Low n x) (k:Low n y):Low n (x+y):=
 (h.union k).sub fun _ => Signal.vars_add ..
lemma mul (h:Low n x) (k:Low n y):Low n (x*y):=
 (h.union k).sub fun _ => Signal.vars_mul ..
lemma neg (h:Low n x):Low n (-x):=by
 apply h.sub
 simp
lemma job {I:Type} [Fintype I] (j:Job v I) (hx:Low n j.x)
  {u:ι → I → Row} (h : ∀ i k,(u i k).2<n i):
  Trim n (j.taps u):=by
 intro i r m
 rcases j.vars_taps u i m with ⟨k,rfl⟩ | s
 exacts [h i k,hx i r s]
end Colors
lemma Job.fits {I:Type} (j:Job v I) {n:ι → ℕ} {w:World v}
  (hw:Trim n w) (hx:Low n j.x)
  {u:ι → I → Row} (hi : ∀ i,Function.Injective (u i))
  (hl : ∀ i k,loc (u i k)=(j.M i).loc (place j.c j.P i) k)
  (hn : ∀ i k,n i≤(u i k).2):
  j.Fits w u:=by
 refine .of_forall fun i => ⟨hi i,hl i,?_,?_⟩ <;>
  refine Set.disjoint_left.mpr ?_ <;>
  rintro _ ⟨k,rfl⟩ m
 exacts [not_lt_of_ge (hn i k) (hw i _ m),not_lt_of_ge (hn i k) (hx i _ m)]
namespace Archive
def factor (a:Archive K D) (t:Temp):Factor Point K D:=
 Bose.fac t loc (a.t t)*Factor.cash (-a.charge t)
def mount (a:Archive K D) (e:Plug v D):World v:=
 ⟨fun i => e.tape i (a.t (z.t i))⟩
def base (a:Archive K D) (z:Zoom ι) (i:ι):ℝ:=a.charge (z.t i)
lemma factor_mount (a:Archive K D) (e:Plug v D) (i):
  (a.mount e).factor i =
   Factor.map (e.f i) (Factor.pull (e.feed i) (a.factor (z.t i))) *
    Factor.cash (a.base z i):=by
 simpa [mount,World.factor,factor,base,mul_assoc,← Factor.cash_add] using
  e.unnormalized i (a.t (z.t i))
lemma joint_mount (a:Archive K D) (e:Plug v D)
  {w:World v} (h:Trim e.off w) (i):
  (a.mount e ++ w).joint i =
   w.joint i*Factor.map (e.f i) (Factor.pull (e.feed i) (a.factor (z.t i))) *
    Factor.cash (a.base z i):=by
 rw [joint_append,factor_mount,mul_assoc]
 exact Set.disjoint_left.mpr fun r m n =>
  not_lt_of_ge (e.offset i _ m) (h i r n)
instance:Append (Archive K D):=
 ⟨fun a b => ⟨fun t => a.t t ++ b.t t,a.charge+b.charge⟩⟩
@[simp] lemma mount_append (a b:Archive K D) (e:Plug v D):
  (a ++ b).mount e=a.mount e ++ b.mount e:=by
 refine World.ext (funext fun i => ?_); exact e.tape_append ..
@[simp] lemma base_append (a b:Archive K D):
  (a ++ b).base z=a.base z+b.base z:=rfl
def empty:Archive K D:=⟨fun _ => [],0⟩
@[simp] lemma mount_empty (e:Plug v D):empty.mount e=⊥:=rfl
@[simp] lemma base_empty:(empty:Archive K D).base z=0:=rfl
def tap (x:Wire K D) (b:ℝ):Archive K D:=
 ⟨fun t => [(x t,(0,b))],0⟩
lemma mount_tap (x:Wire K D) (b:ℝ) (c:ι → Base) (r:Feed v D) (off):
  (tap x b).mount (.center c r off) =
   BN.tap ((Plug.center (v:=v) c r off).play x) (fun i => (locs c i,b)):=by
 refine World.ext (funext fun i => ?_)
 rw [tap_t]
 change _=[(_,(Base.place (c i),b))]
 rw [← shift_origin]
 rfl
@[simp] lemma base_tap (x:Wire K D) (b):(tap x b).base z=0:=rfl
end Archive
end BSD.H.BN
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace BSD.H.BN
open World Plug
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι} {v:View K z} {D:Type}
def OnAir (w:World v) (c:ι → Base) (r:Feed v D):Prop:=
 ∀ x,Bounded w c (beam (v:=v) r x)
lemma OnAir.mono {w s : World v} {c} {r : Feed v D} (h : OnAir w c r) (l : w ≤ s) :
  OnAir s c r:=
 fun x => (h x).mono l
def mark (off:ι → ℕ) (m:ℕ) (i:ι):=off i+m
lemma mark_mono {m n : ℕ} {off : ι → ℕ} (l : m ≤ n) (i) : mark off m i ≤ mark off n i :=
 Nat.add_le_add_left l _
def Computes (a:Archive K D) (x:Wire K D) (t:TestWord K D) (m n:ℕ):Prop:=
 ∀ {ι:Type} {z:Zoom ι} {v:View K z} {w:World v} {c} {r:Feed v D},
  OnAir w c r → ∀ {off},Trim (mark off m) w →
  Bill w (a.mount (.center c r off)) (a.base z) ∧
  Toll w (a.mount (.center c r off)) (a.base z) 0 ∧
  Trim (mark off n) (a.mount (.center c r off) ++ w) ∧
  Low (mark off n) ((center (v:=v) c r off).play x) ∧
  Render (a.mount (.center c r off) ++ w) c (beam r) t ((center c r off).play x)
def ComputesWord (t:TestWord K D):Prop:=
 ∀ m, ∃ n,m≤n ∧ ∃ a x,Computes a x t m n
namespace ComputesWord
variable {t s:TestWord K D}
lemma input (x:D → K)
  (h : ∀ {ι:Type} {z:Zoom ι} {v:View K z} {w:World v} {c} {r:Feed v D},
   Render w c (beam r) t (beam r x)):
  ComputesWord t:=by
 refine fun _ => ⟨_,le_rfl,.empty,fun _ => Signal.C x,?_⟩
 intro _ _ _ _ _ _ _ _ k
 rw [Archive.mount_empty,Archive.base_empty,bot_append,play_C]
 exact ⟨.free _ _, .of_le bot_le,k,Colors.beam _ _,h⟩
lemma atom (x:D → K):ComputesWord (.atom x):=input x (.atom x)
lemma scalar (x:K):ComputesWord (.const (α:=D → K) x):=by
 refine input (algebraMap K (D → K) x) ?_
 intro _ _ _ _ _ _
 rw [AlgHom.commutes]
 exact .scalar _
lemma add (h:ComputesWord t) (k:ComputesWord s):ComputesWord (.add t s):=by
 intro m
 obtain ⟨_,l,A,x,u⟩:=h m
 obtain ⟨_,l',B,y,v⟩:=k _
 refine ⟨_,l.trans l',B ++ A,x+y, ?_⟩
 intro _ _ _ _ _ _ ok _ c
 obtain ⟨b,f,t,p,r⟩:=u ok c
 obtain ⟨b',f',t',p',r'⟩:=v (ok.mono right) t
 rw [Archive.mount_append,Archive.base_append,map_add,assoc]
 exact ⟨b'.before b,f'.both_free f,t',
  (p.mono (mark_mono l')).add p',(r.mono right).add r'⟩
lemma mul (h:ComputesWord t) (k:ComputesWord s):ComputesWord (.mul t s):=by
 intro m
 obtain ⟨_,l,A,x,u⟩:=h m
 obtain ⟨_,l',B,y,v⟩:=k _
 refine ⟨_,l.trans l',B ++ A,x*y, ?_⟩
 intro _ _ _ _ _ _ ok _ c
 obtain ⟨b,f,t,p,r⟩:=u ok c
 obtain ⟨b',f',t',p',r'⟩:=v (ok.mono right) t
 rw [Archive.mount_append,Archive.base_append,map_mul,assoc]
 exact ⟨b'.before b,f'.both_free f,t',
  (p.mono (mark_mono l')).mul p',(r.mono right).mul r'⟩
lemma of_render (h:ComputesWord t)
  (k : ∀ {ι:Type} {z:Zoom ι} {v:View K z} {w:World v} {c u y},
   Render w c u t y → Render w c u s y):
  ComputesWord s:=by
 intro m
 obtain ⟨_,l,a,x,u⟩:=h m
 refine ⟨_,l,a,x,?_⟩
 intro _ _ _ _ _ _ ok _ c
 obtain ⟨b,f,t,p,r⟩:=u ok c
 exact ⟨b,f,t,p,k r⟩
lemma split (h:ComputesWord t) (P:Page) {U} (s:Splitter U):
  ComputesWord (.proj P U t):=by
 intro m
 obtain ⟨n,l,a,x,k⟩:=h m
 let r (t:Temp) (i:Unit):Row:=((s.m t).loc P.place i,n)
 let b:Archive K D:=
  ⟨fun t => (s.m t).taps P.place (r t) (x t),fun t => (s.m t).base t⟩
 let y:Wire K D:=fun t => Signal.X (r t ())
 refine ⟨n+1,l.trans (Nat.le_succ _),b ++ a,splitOut s.flag x y, ?_⟩
 intro ι z v w c p ok off hw
 obtain ⟨bill,toll,tr,lo,ren⟩:=k ok hw
 have bd:=ren.bounded (ok.mono right)
 let e:Plug v D:=center c p off
 let u (i:ι):=e.row i∘r (z.t i)
 let j:=s.job c P (e.play x)
 have ee i:e.f i∘P.place=place c P i:=
  funext fun _ => (P.place_add_ofBase _ _).symm
 have hl i t:loc (u i t)=(s.m (z.t i)).loc (place c P i) t:=by
  rw [← ee]; rfl
 have fit:=j.fits tr lo (u:=u) (fun _ _ _ _ => rfl) hl (fun _ _ => le_rfl)
 have bm:b.mount e=j.taps u:=by
  refine World.ext (funext fun i => (e.tape_mask ..).trans ?_)
  rw [ee]; rfl
 have play:e.play (splitOut s.flag x y) =
   splitOut s.flag (e.play x) (rowX v (fun i => u i ())):=by
  have:e.play y=rowX v (fun i => u i ()):=e.play_X _
  cases s.flag <;> simp [splitOut,this]
 have succ:=mark_mono (off:=off) (Nat.le_succ n)
 have uu i t : (u i t).2 < mark off (n+1) i := Nat.lt_succ_self _
 have row:Low (mark off (n+1)) (rowX v (fun i => u i ())):=
  Colors.row fun i => uu i ()
 rw [Archive.mount_append,Archive.base_append,bm,play,assoc]
 refine ⟨(fit.bill s.proper_job).before bill,
  (s.upper bd u fit).both_free toll,
  (Colors.job j (lo.mono succ) uu).append (tr.mono succ), ?_,
  (ren.mono right).proj ((s.piece u (.of_forall hl) ?_).part)⟩
 · cases s.flag
   exacts [row.neg,(lo.mono succ).add row]
 · exact World.le.mp (left (w:=j.taps u))
lemma proj (h:ComputesWord t) (P:Page) (U:Cell):
  ComputesWord (.proj P U t):=by
 induction U using Cell.induction_on with
 | top =>
   exact h.of_render fun r => r.proj Patch.top
 | inf_cut _ d _ l ih =>
   obtain ⟨s⟩:=splitter d l
   refine (ih.split P s).of_render ?_
   intro _ _ _ _ _ _ _
   simp only [Render]
   rintro ⟨_,⟨_,r,f⟩,g⟩
   exact ⟨_,r,f.inf g⟩
lemma all (t:TestWord K D):ComputesWord t:=by
 induction t with
 | const => exact scalar _
 | atom => exact atom _
 | add _ _ x y => exact x.add y
 | mul _ _ x y => exact x.mul y
 | proj _ _ _ x => exact x.proj _ _
end ComputesWord
structure Device (t:TestWord K D) where
 a:Archive K D
 x:Wire K D
 runs {ι:Type} {z:Zoom ι} {v:View K z} {w:World v} {c} {r:Feed v D}
   (ok:OnAir w c r) {off} (hw:Trim off w):
  Bill w (a.mount (.center c r off)) (a.base z) ∧
  Toll w (a.mount (.center c r off)) (a.base z) 0 ∧
  Render (a.mount (.center c r off) ++ w) c (beam r) t ((center c r off).play x)
lemma device_exists (t:TestWord K D):Nonempty (Device t):=by
 obtain ⟨_,_,a,x,h⟩:=ComputesWord.all t 0
 refine ⟨⟨a,x,?_⟩⟩
 intro _ _ _ _ _ _ ok _ hw
 obtain ⟨b,f,_,_,r⟩:=h ok hw
 exact ⟨b,f,r⟩
def device (t:TestWord K D):=Classical.choice (device_exists t)
def Pin (w:World v) (c:ι → Base) (r:Feed v D) (t:TestWord K D) (b:ℝ):Prop:=
 ∀ s, w ≤ s → ∀ x, Render s c (beam r) t x → Val s c b x
namespace Device
variable {t:TestWord K D} {c:ι → Base} {r:Feed v D} {w:World v} {off:ι → ℕ}
variable (d:Device t)
def probe (b:ℝ):Archive K D:=Archive.tap d.x b ++ d.a
lemma interp (t:Temp) {u a b c:ℝ} (e:c=(1-u)*a+u*b):
  Factor.Interp u ((d.probe a).factor t) ((d.probe b).factor t) ((d.probe c).factor t):=by
 refine .mul (Bose.fac_interp _ ?_ (fun _ _ => .refl ..)) ?_
 · exact Zip3.cons ⟨rfl,rfl,.refl ..,e⟩ (Zip3.of_refl fun _ _ => .refl ..)
 · apply Factor.Interp.refl
lemma bill (ok:OnAir w c r) (tr:Trim off w) (b:ℝ):
  Bill w ((d.probe b).mount (.center c r off)) ((d.probe b).base z):=by
 rw [probe,Archive.mount_append,Archive.base_append,Archive.base_tap]
 exact Bill.before (.free _ _) (d.runs ok tr).1
lemma toll (ok:OnAir w c r) (tr:Trim off w) {b h}
  (k : ∀ s, w ≤ s → ∀ x, Render s c (beam r) t x →
   Toll s (tap x fun i => (locs c i,b)) 0 h):
  Toll w ((d.probe b).mount (.center c r off)) ((d.probe b).base z) h:=by
 obtain ⟨_,f,p⟩:=d.runs ok tr
 rw [probe,Archive.mount_append,Archive.mount_tap,Archive.base_append,Archive.base_tap]
 simpa using (k _ right _ p).before f
lemma toll_pin (ok:OnAir w c r) (tr:Trim off w) {a b}
  (h:Pin w c r t b) (l:a<b):
  Toll w ((d.probe a).mount (.center c r off)) ((d.probe a).base z) 0:=
 d.toll ok tr fun s e x p => Free.toll (h s e x p a l)
lemma pin (ok:OnAir w c r) (tr:Trim off w) (b):
  Pin ((d.probe b).mount (.center c r off) ++ w) c r t b:=by
 obtain ⟨_,_,p⟩:=d.runs ok tr
 rw [probe,Archive.mount_append,Archive.mount_tap,assoc]
 intro s le x q
 exact ((p.mono (right.trans le)).like q (ok.mono (right.trans (right.trans le)))).val
  (Cheap.val (Free.of_le (left.trans le)))
lemma pin_of_toll (ok:OnAir w c r) {b:ℝ}
  (h : ∀ a < b, ∀ s, w ≤ s → ∀ off, Trim off s →
   Toll s ((d.probe a).mount (.center c r off)) ((d.probe a).base z) 0):
  Pin w c r t b:=by
 intro s l x p a ha u k
 obtain ⟨q,hq,qb⟩:=exists_between ha
 obtain ⟨off,fresh⟩:=Colors.exists_colors ((tap x fun i => (locs c i,a)) ++ u).finite
 have tr:=(trim_append.mp fresh).2
 have m:=ok.mono (l.trans k)
 have ch:=d.pin m tr q _ le_rfl x (p.mono (k.trans right)) a hq
 exact (Free.toll ch).peel (h q qb u (l.trans k) off tr)
  (d.bill (m.mono right) fresh q)
end Device
end BSD.H.BN
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory AlgebraicGeometry
variable {R:Type} [CommRing R] {X Y:Sch R}
namespace LineBundle.Section
variable {L:LineBundle X} (s:L.Section)
instance:IsClosedImmersion s.hom.scheme.left:=by
 have:IsClosedImmersion (s.hom.scheme.left ≫ L.vectorProj.scheme.left):=by
  rw [← Over.comp_left, ← Sch.scheme_comp,hom_proj,Sch.scheme_id,Over.id_left]; infer_instance
 exact IsClosedImmersion.of_comp _ L.vectorProj.scheme.left
variable {S T:Type} [CommRing S] [CommRing T] {f:R →+* S} {g:R →+* T}
lemma zero_map {x:X.pt f} (hx:s.app x=0)
  (i:S →+* T) (h:i.comp f=g):
  s.app (X.map i h x)=0:=by
 rw [← s.naturality i h rfl,hx,map_zero]
lemma zero_hom_eq {x:X.pt f} (hx:s.app x=0):
  s.hom.app _ x=(0:L.Section).hom.app _ x:=
 congrArg (VecRaw.mk x) hx
lemma of_hom_eq_zero {x y:X.pt f}
  (h:s.hom.app _ x=(0:L.Section).hom.app _ y):
  x=y∧s.app x=0:=by
 obtain ⟨rfl,e⟩:=VecRaw.mk.inj h
 exact ⟨rfl,e.eq⟩
abbrev zeroLocus:Sch R where
 pt f:={x:X.pt f // s.app x=0}
 map i h x:=⟨X.map i h x.val,s.zero_map x.property i h⟩
 representable:=by
  refine SchemeModel.of_bijective (Sch.fiberProd s.hom (0:L.Section).hom)
   (fun _ x => ⟨(x.val,x.val),s.zero_hom_eq x.property⟩) (fun _ _ _ => rfl) ?_
  intro S _ f
  constructor
  · intro x y e
    exact Subtype.ext (congrArg (fun z => z.val.1) e)
  · rintro ⟨⟨x,y⟩,h⟩
    change s.hom.app _ x=(0:L.Section).hom.app _ y at h
    obtain ⟨rfl,e⟩:=s.of_hom_eq_zero h
    exact ⟨⟨_,e⟩,rfl⟩
def zeroι:s.zeroLocus ⟶ X where
 app _:=Subtype.val
 naturality _ _ _:=rfl
lemma zero_pb:
  Sch.PtPullback s.zeroι s.zeroι s.hom (0:L.Section).hom where
 w:=Sch.hom_ext fun _ z => s.zero_hom_eq z.property
 ext h _:=Subtype.ext h
 lift x y h:=by
  obtain ⟨rfl,e⟩:=s.of_hom_eq_zero h
  exact ⟨⟨_,e⟩,rfl,rfl⟩
instance:IsClosedImmersion s.zeroι.scheme.left:=
 MorphismProperty.of_isPullback s.zero_pb.scheme (by infer_instance)
lemma zeroι_range (x:X.pt f):
  x∈Set.range (s.zeroι.app f) ↔ s.app x=0:=
 ⟨by rintro ⟨z,rfl⟩; exact z.property,fun e => ⟨⟨x,e⟩,rfl⟩⟩
def zeroLift (u:Y ⟶ X) (h:s.pull u=0):Y ⟶ s.zeroLocus where
 app _ y:=⟨u.app _ y,congrArg (fun q:(L.pull u).Section => q.app y) h⟩
 naturality _ _ _:=Subtype.ext (u.naturality ..)
@[simp] lemma zeroLift_ι (u:Y ⟶ X) (h:s.pull u=0):
  s.zeroLift u h ≫ s.zeroι=u:=rfl
lemma factors_zeroι (u:Y ⟶ X):
  s.pull u=0 ↔ ∃ v,v ≫ s.zeroι=u:=
 ⟨fun h => ⟨_,zeroLift_ι _ _ h⟩,by
  rintro ⟨v,rfl⟩
  exact LineBundle.Section.ext fun y => (v.app _ y).property⟩
lemma range_zeroι_scheme:
  Set.range s.zeroι.scheme.left=(s.basicOpen.opens:Set X.scheme.left)ᶜ:=by
 ext p
 change _ ↔ p∉s.basicOpen.opens
 constructor
 · rintro ⟨q,rfl⟩
   obtain ⟨K,_,a,x,rfl⟩:=Sch.exists_support_field q
   rw [← Sch.support_app, ← Sch.OpenSub.contains_local,mem_basicOpen_field]
   exact not_not_intro x.property
 · obtain ⟨K,_,a,x,rfl⟩:=Sch.exists_support_field p
   rw [← Sch.OpenSub.contains_local,mem_basicOpen_field]
   intro h
   obtain ⟨y,rfl⟩:=(s.zeroι_range x).mpr (not_not.mp h)
   exact ⟨_,(Sch.support_app _ y).symm⟩
lemma eq_zero_of_basicOpen_bot [IsReduced X.scheme.left] (h:s.basicOpen=⊥):s=0:=by
 have:Surjective s.zeroι.scheme.left:=⟨Set.range_eq_univ.mp (by
  rw [range_zeroι_scheme,h,Sch.OpenSub.opens_bot]
  exact Set.compl_empty)⟩
 have hi:IsIso s.zeroι:=(Sch.isIso_scheme_iff _).mp
  (isIso_of_isClosedImmersion_of_surjective s.zeroι.scheme.left)
 exact (s.factors_zeroι (𝟙 X)).mpr ⟨_,IsIso.inv_hom_id _⟩
lemma exists_mem_basicOpen [IsReduced X.scheme.left] (hs:s≠0):
  ∃ p,p∈s.basicOpen.opens:=by
 by_contra! h
 refine hs (s.eq_zero_of_basicOpen_bot ((Sch.OpenSub.orderIso X).injective ?_))
 change s.basicOpen.opens=(⊥:X.OpenSub).opens
 rw [Sch.OpenSub.opens_bot]
 exact le_bot_iff.mp (fun _ hp => (h _ hp).elim)
lemma mul_ne_zero {M:LineBundle X} [IsIntegral X.scheme.left]
  (t:M.Section) (hs:s≠0) (ht:t≠0):s.mul t≠0:=by
 have a:=s.exists_mem_basicOpen hs
 have b:=t.exists_mem_basicOpen ht
 obtain ⟨p,hp⟩:=nonempty_preirreducible_inter s.basicOpen.opens.isOpen
  t.basicOpen.opens.isOpen a b
 intro e
 change p∈s.basicOpen.opens⊓t.basicOpen.opens at hp
 rw [← Sch.OpenSub.opens_inf, ← basicOpen_mul,e,basicOpen_zero,
  Sch.OpenSub.opens_bot] at hp
 exact hp
end LineBundle.Section
end CurveBSD.BSD.Common
end
namespace CurveBSD.BSD.Common
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {K:Type} [Field K]
variable {ι:Type}
namespace PS.Point.Coords
variable {p:PS.Point ι R} {x y:ι → R}
lemma smul_eq (h:p.Coords x) (h':p.Coords y):
  ∃ a:R,IsUnit a∧a•x=y:=by
 refine ⟨_,(LineMod.Generates.iff_coord h'.frame).mp h.frame.spans, ?_⟩
 ext i
 rw [Pi.smul_apply,smul_eq_mul,mul_comm, ← smul_eq_mul, ← map_smul, ← h.frame_coord,
  LineMod.Frame.coord_smul_val,frame_coord]
end PS.Point.Coords
namespace Cubic
structure Point (W:WeierstrassCurve R) where
 proj:PS.Point (Fin 3) R
 valid {A:Type} [CommRing A] (f:R →+* A) {v:Fin 3 → A}:
  (proj.map f).Coords v → (W.map f).toProjective.Equation v
lemma Point.ext {W:WeierstrassCurve R} {a₁ a₂:Point W}
  (h1:a₁.proj=a₂.proj):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Point.mk.injEq]
 exact h1
namespace Point
variable {W:WeierstrassCurve R}
lemma valid_of_coords {p:Point W} {v} (h:p.proj.Coords v):
  W.toProjective.Equation v:=by
 apply p.valid (.id R)
 simpa
open WeierstrassCurve.Projective
def mkCoords (v:Fin 3 → R) (h:Ideal.span (Set.range v)=⊤)
  (eqn:W.toProjective.Equation v):Point W where
 proj := .mkPts v h
 valid f _ e:=by
  obtain ⟨a,ha,rfl⟩:=((PS.Point.coords_mkPts v h).map f).smul_eq e
  exact (equation_smul _ ha).mpr (eqn.map f)
def map (p:Point W) (f:R →+* S) {V:WeierstrassCurve S}
  (h:W.map f=V):Point V where
 proj:=p.proj.map f
 valid g _ e:=by
  subst V
  rw [PS.Point.map_map] at e
  exact p.valid (g.comp f) e
variable {V:WeierstrassCurve S}
@[simp] theorem proj_map (p:Point W) (f:R →+* S) (h:W.map f=V):
  (p.map f h).proj=p.proj.map f:=rfl
lemma span_top (v:Fin 3 → R) (i:Fin 3) (e:v i=1):
  Ideal.span (Set.range v)=⊤:=
 (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨i,e⟩)
def affine (x y:R) (h:W.toAffine.Equation x y):Point W:=
 mkCoords ![x,y,1] (span_top _ 2 rfl) ((equation_some ..).mpr h)
lemma coords_affine (x y:R) (h:W.toAffine.Equation x y):
  (affine x y h).proj.Coords ![x,y,1]:=PS.Point.coords_mkPts _ (span_top _ 2 rfl)
lemma affine_eq_affine {x y x' y':R} {h:W.toAffine.Equation x y}
  {h':W.toAffine.Equation x' y'}:
  affine x y h=affine x' y' h' ↔ x=x'∧y=y':=by
 constructor
 · intro e
   have a:=coords_affine _ _ h
   rw [e] at a
   have k:=a.cross (coords_affine _ _ h')
   constructor
   · simpa using k 0 2
   · simpa using k 1 2
 · rintro ⟨rfl,rfl⟩; rfl
lemma map_affine (f:R →+* S) (e:W.map f=V)
  (x y:R) (h:W.toAffine.Equation x y):
  (affine x y h).map f e=affine (f x) (f y) (by subst V; exact h.map f):=by
 apply Point.ext
 rw [proj_map]
 apply ((coords_affine _ _ h).map f).unique
 simpa [← Function.comp_def,comp_fin3] using
  (coords_affine (W:=V) _ _ (show V.toAffine.Equation (f x) (f y) from by subst V; exact h.map f))
def origin (W:WeierstrassCurve R):Point W:=
 mkCoords ![0,1,0] (span_top _ 1 rfl) equation_zero
lemma coords_origin (W:WeierstrassCurve R):
  (origin W).proj.Coords ![0,1,0]:=PS.Point.coords_mkPts _ (span_top _ 1 rfl)
lemma affine_ne_origin [Nontrivial R] (x y:R) (h:W.toAffine.Equation x y):
  affine x y h≠origin W:=by
 intro e
 have a:=coords_affine _ _ h
 rw [e] at a
 simpa using a.cross (coords_origin W) 2 1
lemma map_origin (f:R →+* S) (e:W.map f=V):
  (origin W).map f e=origin V:=by
 apply Point.ext
 rw [proj_map]
 apply ((coords_origin W).map f).unique
 simpa [← Function.comp_def,comp_fin3] using coords_origin V
lemma inChart_iff (p:Point W):
  p.proj.InChart 2 ↔ ∃ x y h,p=affine x y h:=by
 constructor
 · intro hp
   let x:=hp.normed 0
   let y:=hp.normed 1
   have c:p.proj.Coords ![x,y,1]:=by
    rw [← hp.self,fin3_def]
    exact hp.coords
   have e:=(equation_some ..).mp (valid_of_coords c)
   exact ⟨x,y,e,Point.ext (c.unique (coords_affine x y e))⟩
 · rintro ⟨x,y,h,rfl⟩
   exact ((coords_affine x y h).inChart_iff 2).mpr isUnit_one
section field
variable {F:WeierstrassCurve K}
lemma cases_field (p:Point F):
  p=origin F ∨ ∃ x y h,p=affine x y h:=by
 by_cases h:p.proj.InChart 2
 · exact Or.inr (p.inChart_iff.mp h)
 obtain ⟨i,hi⟩:=p.proj.exists_inChart
 rw [hi.coords.inChart_iff,isUnit_iff_ne_zero,not_not] at h
 have hx:=X_eq_zero_of_Z_eq_zero (valid_of_coords hi.coords) h
 have hi':i=1:=by
  have e:=hi.self
  fin_cases i
  · exact absurd (hx.symm.trans e) zero_ne_one
  · rfl
  · exact absurd (h.symm.trans e) zero_ne_one
 subst i
 left
 apply Point.ext
 apply hi.coords.unique
 rw [← fin3_def hi.normed,hx,hi.self,h]
 exact coords_origin F
def interp:F.toAffine.Point → Point F
 | .zero => origin _
 | .some _ _ h => affine _ _ h.1
lemma interp_some {x y:K} (h:F.toAffine.Nonsingular x y):
  interp (.some x y h)=affine x y h.1:=rfl
lemma interp_bijective [F.IsElliptic]:Function.Bijective (interp (F:=F)):=by
 constructor
 · rintro (_ | _) (_ | _) h
   · rfl
   · rw [interp_some] at h
     exact (affine_ne_origin _ _ _ h.symm).elim
   · rw [interp_some] at h
     exact (affine_ne_origin _ _ _ h).elim
   · rw [interp_some,interp_some] at h
     obtain ⟨rfl,rfl⟩:=affine_eq_affine.mp h
     rfl
 · intro p
   rcases p.cases_field with rfl | ⟨x,y,h,rfl⟩
   · exact ⟨0,rfl⟩
   · exact ⟨.mk h,rfl⟩
end field
end Point
end Cubic
end CurveBSD.BSD.Common
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
namespace LineMod.Frame
variable {M N:LineMod R} (e f g:M.Frame) (e' f':N.Frame)
lemma ratio_self:e.ratio e=1:=Units.ext e.coord_val
lemma ratio_inv:(e.ratio f)⁻¹=f.ratio e:=Units.ext rfl
lemma ratio_trans:e.ratio f*f.ratio g=e.ratio g:=by
 rw [eq_ratio_iff,SemigroupAction.mul_smul,ratio_smul,ratio_smul]
lemma ratio_map (a:M.LEq N):(e.map a).ratio (f.map a)=e.ratio f:=
 Units.ext (f.coord_map a e.val)
lemma ratio_mul:
  (e.mul e').ratio (f.mul f')=(e.ratio f)*(e'.ratio f'):=
 Units.ext (f.coord_mul f' e.val e'.val)
lemma ratio_frame {P:LineMod S} {i:R →+* S} (u:Trans i M P):
  (u.frame e).ratio (u.frame f) =
   Units.map i.toMonoidHom (e.ratio f):=
 Units.ext (u.coord f e.val).symm
lemma ratio_dual:e.dual.ratio f.dual=(e.ratio f)⁻¹:=by
 rw [ratio_inv]
 exact Units.ext ((f.dual_coord _).trans (e.pair_dual _))
lemma ratio_smul_left (a:Rˣ):(a•e).ratio f=a*e.ratio f:=by
 symm
 rw [eq_ratio_iff,SemigroupAction.mul_smul,ratio_smul]
def ofNe {K:Type} [Field K] {P:LineMod K} (x:P) (hx:x≠0):P.Frame:=
 ⟨x,(P.isFrame_field x).mpr hx⟩
end LineMod.Frame
namespace LineBundle
variable {X:Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]
 {L M:LineBundle X} {p:X.scheme.left}
def germFF (L:LineBundle X) (p:X.scheme.left):
  LineMod.Trans (X.stalkFF p).toRingHom (L.fiber (X.localPt p)) (L.fiber X.eta):=
 L.map _ (X.stalkFF p).comp_algebraMap (X.map_stalkFF p)
lemma germFF_injective (L:LineBundle X) (p:X.scheme.left):
  Function.Injective (L.germFF p):=by
 intro a b h
 let f:(L.fiber (X.localPt p)).Frame:=Classical.ofNonempty
 apply f.coord.injective
 apply X.stalkFF_injective p
 exact ((L.germFF p).coord f a).trans (h ▸ ((L.germFF p).coord f b).symm)
lemma Section.germFF_app (s:L.Section) (p:X.scheme.left):
  L.germFF p (s.app (X.localPt p))=s.app X.eta:=
 s.naturality _ _ _
def RegularAt (x:L.fiber X.eta) (p:X.scheme.left):Prop:=
 x∈Set.range (L.germFF p)
def rationalCoord (e:(L.fiber (X.localPt p)).Frame):
  L.fiber X.eta ≃ₗ[X.ff] X.ff:=
 ((L.germFF p).frame e).coord
lemma rationalCoord_germFF (e:(L.fiber (X.localPt p)).Frame) (a):
  rationalCoord e (L.germFF p a)=X.stalkFF p (e.coord a):=
 ((L.germFF p).coord e a).symm
lemma regularAt_iff_coord (x:L.fiber X.eta) (e:(L.fiber (X.localPt p)).Frame):
  RegularAt x p ↔ Sch.RegularFnAt (rationalCoord e x) p:=by
 constructor
 · rintro ⟨z,rfl⟩
   exact ⟨_,(rationalCoord_germFF e z).symm⟩
 · rintro ⟨a,h⟩
   refine ⟨e.coord.symm a,(rationalCoord e).injective ?_⟩
   rw [rationalCoord_germFF,LinearEquiv.apply_symm_apply,h]
variable {x:L.fiber X.eta}
private lemma vector_map (z:L.fiber (X.localPt p)):
  L.vectors.mapPts (X.stalkFF p) ⟨X.localPt p,z⟩ =
   ⟨X.eta,L.germFF p z⟩:=
 L.mapVec_mk _ _ _ z
private lemma regularAt_iff_extends:
  RegularAt x p ↔ Sch.ExtendsAt (𝟙 X) L.vectorProj ⟨X.eta,x⟩ p:=by
 constructor
 · rintro ⟨z,rfl⟩
   exact ⟨_,vector_map z,rfl⟩
 · rintro ⟨⟨q,z⟩,m,rfl⟩
   exact ⟨_,(VecRaw.mk.inj ((vector_map (p:=p) z).symm.trans m)).2.eq⟩
lemma isOpen_regularAt (x:L.fiber X.eta):
  IsOpen {p | RegularAt x p}:=by
 simp only [regularAt_iff_extends]
 exact Sch.ExtendsAt.isOpen
lemma exists_section_iff:
  (∃ s:L.Section,s.app X.eta=x) ↔ ∀ p,RegularAt x p:=by
 constructor
 · rintro ⟨s,rfl⟩ p; exact ⟨_,s.germFF_app p⟩
 · intro h
   obtain ⟨f,k,e⟩:=Sch.ExtendsAt.exists_hom (regularAt_iff_extends.mp <| h ·)
   obtain ⟨s,rfl⟩:=L.exists_vectorLift k
   exact ⟨s,(VecRaw.mk.inj e).2.eq⟩
lemma eval_eta_injective (L:LineBundle X):
  Function.Injective (L.evalSection X.eta):=by
 intro s t h
 apply Section.hom_injective
 exact Sch.hom_ext_eta_rel L.vectorProj (by simp) (congrArg (VecRaw.mk X.eta) h)
lemma Section.ext_eta {s t:L.Section} (h:s.app X.eta=t.app X.eta):
  s=t:=
 L.eval_eta_injective h
def BasisAt (x:L.fiber X.eta) (p:X.scheme.left):Prop:=
 ∃ e:(L.fiber (X.localPt p)).Frame,L.germFF p e.val=x
lemma BasisAt.regularAt (h:BasisAt x p):RegularAt x p:=
 h.elim fun _ e => ⟨_,e⟩
lemma basisAt_germFF (z:L.fiber (X.localPt p)):
  BasisAt (L.germFF p z) p ↔ (L.fiber (X.localPt p)).IsFrame z:=by
 simp only [BasisAt,(L.germFF_injective p).eq_iff,LineMod.isFrame_iff_exists]
lemma Section.basisAt_iff (s:L.Section):
  BasisAt (s.app X.eta) p ↔ p∈s.basicOpen.opens:=by
 rw [← s.germFF_app p,basisAt_germFF, ← Sch.OpenSub.contains_localPt]
 rfl
lemma basisAt_frame_iff
  (e:(L.fiber X.eta).Frame):
  BasisAt e.val p ↔ RegularAt e.val p∧RegularAt (L:=L⁻¹) e.dual.val p:=by
 constructor
 · intro h
   refine ⟨h.regularAt, ?_⟩
   obtain ⟨f,hf⟩:=h
   have k:(L.germFF p).frame f=e:=LineMod.Frame.ext hf
   rw [← k, ← (L.germFF p).dual_frame]
   exact ⟨f.dual.val,rfl⟩
 · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
   have h:(L.fiber (X.localPt p)).pair y x=1:=by
    apply X.stalkFF_injective p
    rw [map_one]
    have t:=(L.germFF p).pair_dual y x
    change (L.fiber X.eta).pair ((L⁻¹).germFF p y) (L.germFF p x)=_ at t
    rw [hx,hy,e.pair_dual,e.coord_val] at t
    exact t.symm
   obtain ⟨f,rfl⟩:=LineMod.Frame.of_pair h
   exact ⟨f,hx⟩
lemma BasisAt.ne_zero (h:BasisAt x p):x≠0:=by
 obtain ⟨e,rfl⟩:=h
 exact ((L.fiber X.eta).isFrame_field _).mp ((L.germFF p).frame e).spans
lemma isOpen_basisAt (x:L.fiber X.eta):
  IsOpen {p | BasisAt x p}:=by
 by_cases hx:x=0
 · have e:{p | BasisAt x p} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun _ h => BasisAt.ne_zero h hx)
   rw [e]
   exact isOpen_empty
 · change IsOpen {p | BasisAt (LineMod.Frame.ofNe x hx).val p}
   simp only [basisAt_frame_iff]
   exact (isOpen_regularAt _).inter (isOpen_regularAt _)
section Pull
variable {Y:Sch R} [AlgebraicGeometry.IsIntegral Y.scheme.left]
 (i:Y ⟶ X) [IsDominant i.scheme.left]
 {q:Y.scheme.left}
def pullFF (L:LineBundle X):
  LineMod.Trans i.ffMap.toRingHom (L.fiber X.eta) ((L.pull i).fiber Y.eta):=
 L.map _ i.ffMap.comp_algebraMap i.map_ffMap
def pullGerm (L:LineBundle X) (h:i.scheme.left q=p):
  LineMod.Trans (i.stalkMap h).toRingHom (L.fiber (X.localPt p)) ((L.pull i).fiber (Y.localPt q)):=
 L.map _ (i.stalkMap h).comp_algebraMap (i.map_stalkMap h)
end Pull
end LineBundle
end BSD.Common
end CurveBSD
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter Topology
namespace BSD.Common.LineBundle
open Sch
variable {R:Type} [CommRing R] {X Y:Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]
abbrev RFrame (L:LineBundle X):=(L.fiber X.eta).Frame
variable {L M:LineBundle X} {p:X.scheme.left}
def divAt (s:L.RFrame) (p:X.scheme.left):Equation p:=
 eqn p (s.ratio ((L.germFF p).frame Classical.ofNonempty))
lemma divAt_eq (s:L.RFrame) (e:(L.fiber (X.localPt p)).Frame):
  divAt s p=eqn p (s.ratio ((L.germFF p).frame e)):=by
 unfold divAt
 rw [← s.ratio_trans ((L.germFF p).frame e),eqn_mul,LineMod.Frame.ratio_frame]
 exact (congrArg (_ + ·) (eqn_ffUnit p (e.ratio Classical.ofNonempty))).trans (add_zero _)
lemma divAt_smul (s:L.RFrame) (u:X.ffˣ):
  divAt (u•s) p=eqn p u+divAt s p:=by
 simp only [divAt,LineMod.Frame.ratio_smul_left,eqn_mul]
lemma divAt_dual (s:L.RFrame):
  divAt (L:=L⁻¹) s.dual p = -divAt s p:=by
 let e:(L.fiber (X.localPt p)).Frame:=Classical.ofNonempty
 rw [divAt_eq (L:=L⁻¹) _ e.dual,divAt_eq s e]
 change eqn p (s.dual.ratio ((L.germFF p).dual.frame e.dual))=_
 rw [(L.germFF p).dual_frame,s.ratio_dual,eqn_inv]
lemma divAt_nonneg (s:L.RFrame):
  0≤divAt s p ↔ RegularAt s.val p:=by
 let e:(L.fiber (X.localPt p)).Frame:=Classical.ofNonempty
 rw [divAt_eq s e,eqn_nonneg,regularAt_iff_coord _ e]
 rfl
lemma divAt_zero (s:L.RFrame):
  divAt s p=0 ↔ BasisAt s.val p:=by
 rw [basisAt_frame_iff, ← divAt_nonneg, ← divAt_nonneg (L:=L⁻¹),
  divAt_dual,neg_nonneg,and_comm, ← le_antisymm_iff]
def div (L:LineBundle X) (s:L.RFrame):X.Cartier:=
 .mk (divAt s) (by
  intro p
  obtain ⟨f,hf⟩:=eqn_surjective p (divAt s p)
  have hz (q):eqn q f=divAt s q ↔ BasisAt (f⁻¹•s).val q:=by
   rw [← divAt_zero,divAt_smul,eqn_inv]
   exact (neg_add_eq_zero).symm
  exact ⟨f,mem_of_superset ((isOpen_basisAt _).mem_nhds ((hz _).mp hf)) (fun _ => (hz _).mpr)⟩)
lemma div_apply (s:L.RFrame) (e:(L.fiber (X.localPt p)).Frame):
  L.div s p=eqn p (s.ratio ((L.germFF p).frame e)):=
 divAt_eq s e
lemma div_nonneg (s:L.RFrame):
  0≤L.div s ↔ ∃ t:L.Section,t.app X.eta=s.val:=by
 rw [Cartier.le_def,exists_section_iff]
 exact forall_congr' (fun _ => divAt_nonneg _)
lemma div_apply_zero (s:L.RFrame):
  L.div s p=0 ↔ BasisAt s.val p:=
 divAt_zero s
lemma div_smul (s:L.RFrame) (u:X.ffˣ):
  L.div (u•s)=Cartier.principal u+L.div s:=
 Cartier.ext (fun _ => divAt_smul s u)
lemma div_mul (s:L.RFrame) (t:M.RFrame):
  (L*M).div (s.mul t)=L.div s+M.div t:=by
 apply Cartier.ext
 intro p
 let e:(L.fiber (X.localPt p)).Frame:=Classical.ofNonempty
 let f:(M.fiber (X.localPt p)).Frame:=Classical.ofNonempty
 rw [Cartier.add_apply,div_apply (L:=L*M) _ (e.mul f),div_apply s e,div_apply t f,
  show ((L*M).germFF p).frame (e.mul f) =
     ((L.germFF p).frame e).mul ((M.germFF p).frame f)
   from LineMod.Trans.frame_tensor .., LineMod.Frame.ratio_mul,eqn_mul]
lemma div_o:(1:LineBundle X).div .o=0:=by
 apply Cartier.ext
 intro p
 rw [div_apply (L:=1) _ .o,
   show ((1:LineBundle X).germFF p).frame .o = .o from LineMod.Trans.frame_one,
   LineMod.Frame.ratio_self]
 rfl
lemma div_pow (s:L.RFrame) (n:ℕ):(L^n).div (s.pow n)=n•L.div s:=by
 induction n with
 | zero => exact div_o.trans (zero_smul ..).symm
 | succ n ih =>
   rw [succ_nsmul, ← ih]
   exact div_mul (L:=L^n) (s.pow n) s
lemma Iso.div_map (a:L.Iso M) (s:L.RFrame):
  M.div (s.map (a.app X.eta))=L.div s:=by
 apply Cartier.ext
 intro p
 let e:(L.fiber (X.localPt p)).Frame:=Classical.ofNonempty
 rw [div_apply _ (e.map (a.app _)),div_apply s e,
   show (M.germFF p).frame (e.map (a.app _))=((L.germFF p).frame e).map (a.app _)
    from LineMod.Frame.ext (a.naturality _ _ _ _),LineMod.Frame.ratio_map]
end BSD.Common.LineBundle
namespace BSD.Common
variable {R:Type} [CommRing R] {X:Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]
namespace Sch.Cartier
def sections (D:X.Cartier):Submodule R X.ff :=
 { carrier:={x | ∀ p f,eqn p f=D p → RegularFnAt (x*f.val) p}
 , zero_mem' _ _ _:=⟨0,by simp⟩
 , add_mem':=by
    intro x y hx hy p f e
    obtain ⟨a,ha⟩:=hx p f e
    obtain ⟨b,hb⟩:=hy p f e
    exact ⟨a+b,by rw [map_add,ha,hb,add_mul]⟩
 , smul_mem':=by
    intro c x hx p f e
    obtain ⟨a,ha⟩:=hx p f e
    exact ⟨c•a,by rw [map_smul,ha,smul_mul_assoc]⟩ }
lemma val_mem_sections (D:X.Cartier) (x:X.ffˣ):
  x.val∈D.sections ↔ 0≤principal x+D:=by
 constructor
 · intro h p
   obtain ⟨f,hf⟩:=eqn_surjective p (D p)
   rw [zero_apply,add_apply,principal_apply, ← hf, ← eqn_mul,eqn_nonneg]
   exact h p f hf
 · intro h p f hf
   exact (eqn_nonneg (f:=x*f)).mp (by rw [eqn_mul,hf]; exact h p)
lemma one_mem_sections (D:X.Cartier):
  1∈D.sections ↔ 0≤D:=by
 simpa using D.val_mem_sections 1
lemma sections_mono {D E:X.Cartier} (h:D≤E):
  D.sections≤E.sections:=by
 rintro x
 by_cases hx:x=0
 · simp [hx]
 lift x to X.ffˣ using isUnit_iff_ne_zero.mpr hx
 rw [val_mem_sections,val_mem_sections]
 exact fun k => k.trans (by gcongr)
end Sch.Cartier
namespace LineBundle
variable {L:LineBundle X}
def toRat (s:L.RFrame):L.Section →ₗ[R] X.ff where
 toFun t:=s.coord (t.app X.eta)
 map_add' _ _:=map_add _ _ _
 map_smul' c t:=by
  rw [Section.smul_app,map_smul,smul_eq_mul,RingHom.id_apply,Algebra.smul_def]
lemma toRat_injective (s:L.RFrame):Function.Injective (toRat s):=
 fun _ _ e => L.eval_eta_injective (s.coord.injective e)
lemma range_toRat (s:L.RFrame):(toRat s).range=(L.div s).sections:=by
 ext x
 by_cases hx:x=0
 · simp [hx]
 lift x to X.ffˣ using isUnit_iff_ne_zero.mpr hx
 rw [Sch.Cartier.val_mem_sections, ← div_smul,div_nonneg]
 exact exists_congr (fun t => eq_comm.trans ((s.eq_coord_iff _ _).trans eq_comm))
def sectionsEquiv (s:L.RFrame):L.Section ≃ₗ[R] (L.div s).sections:=
 (LinearEquiv.ofInjective _ (toRat_injective s)).trans (LinearEquiv.ofEq _ _ (range_toRat s))
@[simp] theorem sectionsEquiv_apply (s:L.RFrame) (t:L.Section):
  (sectionsEquiv s t).val=toRat s t:=rfl
end LineBundle
end BSD.Common
end CurveBSD
end
namespace CurveBSD.BSD.P1
open MeasureTheory Common
open scoped Matrix.Norms.Frobenius
structure BVSignal {J:Type*} (f:J → ℝ → ℝ):Prop where
 integrable (g:J):Integrable (f g)
 bv (g:J):BoundedVariationOn (f g) Set.univ
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
variable (f h:Gal(K/ℚ) → ℝ → ℝ)
def spectralEnergy:ℝ:=
 (∑ r:Irr Gal(K/ℚ), ∑' y:ℝ,(mult r y:ℝ) * ‖fourier r f (center y)‖ ^ 2)/2
def PacketEq:Prop:=
 ∀ (r:Irr Gal(K/ℚ)) (y:ℝ),mult r y≠0 →
  fourier r f (center y)=fourier r h (center y)
lemma spectralEnergy_nonneg : 0 ≤ spectralEnergy K f :=
 div_nonneg
  (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  (by norm_num)
variable {K f h}
lemma PacketEq.spectralEnergy_eq (he:PacketEq K f h):
  spectralEnergy K f=spectralEnergy K h:=by
 unfold spectralEnergy
 refine congrArg (· / 2) (Finset.sum_congr rfl (fun r _ ↦ tsum_congr fun y ↦ ?_))
 by_cases hy:mult r y=0
 · simp [hy]
 · rw [he r y hy]
end CurveBSD.BSD.P1
section
namespace CurveBSD.BSD.H.Packet
open Real
def slack (C:ℕ) (N:ℝ):ℕ:=
 ⌈4+2*C*log N⌉₊
lemma log_two_bounds:0.5≤log 2∧log 2≤1:=by
 constructor
 · convert one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2) using 1; norm_num
 · linarith [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
lemma slack_width (C:ℕ) {N:ℝ} (h:0<N) {p:ℝ} (hp:2≤p):
  4*N^C≤p^slack C N:=by
 rw [← log_le_log_iff (by positivity) (by positivity),
  log_mul (by norm_num) (by positivity),log_pow,log_pow]
 have lo:=log_le_log (by norm_num) hp
 have four:log 4=(2:ℕ)*log 2:=by rw [← log_pow]; norm_num
 push_cast at four
 have ceil : 4 + 2*C*log N ≤ slack C N := Nat.le_ceil _
 linarith only [four,log_two_bounds.2,ceil,mul_le_mul_of_nonneg_left
  (log_two_bounds.1.trans lo) (Nat.cast_nonneg (slack C N))]
structure Schedule where
 w:Wave
 S:Surface
 C:ℕ
 R:ℝ
 rig:Rig S C R
 m:ℕ
 power : ∃ k:ℕ,m=2^k
namespace Schedule
variable (p:Schedule)
lemma pos:0<p.m:=by
 obtain ⟨k,e⟩:=p.power
 rw [e]; positivity
lemma one_m:1≤(p.m:ℝ):=by exact_mod_cast p.pos
lemma big:10000≤(p.C:ℝ):=by exact_mod_cast p.rig.big
lemma span:1≤p.R+p.w.L:=by linarith [p.rig.grain,p.w.one]
def P:=8*(p.C:ℝ)^2
def W:=5*p.P*(p.R+p.w.L)
def wage:=22*p.P*p.W*p.S.d*p.m
lemma P_big:10000≤p.P:=by
 calc
  _≤8*(10000:ℝ)^2:=by norm_num
  _≤_:=by unfold P; gcongr; exact p.big
lemma P_pos:0<p.P:=by linarith [p.P_big]
lemma P_le:p.P≤p.W:=
 (le_mul_of_one_le_left p.P_pos.le (show (1:ℝ)≤5 by norm_num)).trans
  (le_mul_of_one_le_right (mul_nonneg (by norm_num) p.P_pos.le) p.span)
lemma W_pos:0<p.W:=p.P_pos.trans_le p.P_le
lemma wage_pos:0<p.wage:=
 mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) p.P_pos) p.W_pos) p.S.pos)
  (Nat.cast_pos.mpr p.pos)
def r (z:ℕ):ℕ:=p.C*z*8
def Q (z:ℕ):ℝ:=2^(p.r z)
def δ (z):=1/p.Q z
def N (z):=p.Q z*exp (10000+p.R+p.w.L)
def b (z):=slack p.C (p.N z)
lemma earn (z):(p.C:ℝ)*p.r z=p.P*z:=by
 unfold r P
 push_cast
 ring
lemma rp {z} (hz:0<z):0<p.r z:=by
 have hp:=p.rig.big
 have:0<p.C:=by omega
 unfold r; positivity
lemma Q_big {z:ℕ} (hz:0<z):2*p.C*exp (16*z)*(z:ℝ)^2≤p.Q z:=by
 have zo:1≤(z:ℝ):=by exact_mod_cast hz
 have e (x:ℝ):x≤exp x:=by linarith [add_one_le_exp x]
 calc
  _≤exp (2*p.C)*exp (16*z)*exp z^2:=by gcongr <;> apply e
  _≤_:=by
   rw [← exp_add,← exp_nat_mul,← exp_add,Q,
    ← log_le_log_iff (by positivity) (by positivity),log_exp,log_pow,r]
   push_cast
   have lo:=mul_le_mul_of_nonneg_left log_two_bounds.1 (show 0≤p.C*(z:ℝ) by positivity)
   linarith only [lo,le_mul_of_one_le_right (Nat.cast_nonneg p.C) zo,
    mul_le_mul_of_nonneg_right p.big (Nat.cast_nonneg z)]
lemma Q_pos (z):0<p.Q z:=by unfold Q; positivity
lemma Q_one (z):1≤p.Q z:=one_le_pow₀ (by norm_num)
lemma fine {z} (hz:0<z):p.C≤p.Q z:=by
 calc
  _≤2*p.C*(1:ℝ)*1:=by linarith [p.big]
  _≤_:=le_trans (by
   gcongr
   · exact one_le_exp (by positivity)
   · exact one_le_pow₀ (by exact_mod_cast hz)) (p.Q_big hz)
lemma δ_pos (z):0<p.δ z:=one_div_pos.mpr (p.Q_pos z)
lemma δ_one (z):p.δ z≤1:=div_le_self (by norm_num) (p.Q_one z)
lemma precision (z):p.Q z≤p.N z:=
 le_mul_of_one_le_right (p.Q_pos z).le (one_le_exp (by linarith [p.span]))
lemma N_pos (z):0<p.N z:=(p.Q_pos z).trans_le (p.precision z)
lemma base (z):10000*exp p.R≤p.N z:=by
 calc
  _≤exp 10000*exp p.R:=by gcongr; linarith [add_one_le_exp 10000]
  _≤1*exp (10000+p.R+p.w.L):=by
   rw [← exp_add,one_mul,exp_le_exp]; linarith [p.w.one]
  _≤_:=by unfold N; gcongr; exact p.Q_one _
lemma room (z):(0+1/p.N z)*3<p.δ z/exp p.w.L:=by
 rw [N,exp_add,δ]
 have q:=p.Q_pos z
 field_simp
 linarith [add_one_le_exp (10000+p.R),p.rig.grain]
lemma width (z):4*p.N z^p.C≤2^p.b z:=
 slack_width _ (p.N_pos z) le_rfl
lemma slack_bound {z} (hz:0<z):(p.b z:ℝ)+p.r z≤p.W*z:=by
 have cz:10000≤(p.C:ℝ)*z:=
  p.big.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hz))
 let J:=p.R+p.w.L
 have J1:1≤J:=p.span
 have jm:(p.C:ℝ)*z≤p.C*z*J:=le_mul_of_one_le_right (by positivity) J1
 have lg:log (p.N z)≤10*(p.C*z*J):=by
  rw [N,log_mul (p.Q_pos _).ne' (exp_pos _).ne',Q,log_pow,r,log_exp]
  rw [add_assoc]
  push_cast
  linarith only [jm,cz,show J≤p.C*z*J from le_mul_of_one_le_left
   (by linarith) (by linarith),mul_le_mul_of_nonneg_left log_two_bounds.2
   (show 0≤(p.C:ℝ)*z by positivity)]
 have lg0:=log_nonneg ((p.Q_one z).trans (p.precision z))
 have size:(p.b z:ℝ)≤4+2*p.C*log (p.N z)+1:=
  (Nat.ceil_lt_add_one (by positivity)).le
 have boost:(p.C:ℝ)*z*J≤p.C*(p.C*z*J):=
  le_mul_of_one_le_left (by linarith) (by linarith [p.big])
 rw [W,P,r]
 push_cast
 linarith only [boost,size,jm,cz,mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg p.C)]
structure Step (z v o n:ℕ) (s t:ℝ):Prop where
 scale:0<z
 wide:0<v
 gap:2*s≤t
 regime:
  (s=p.P/(4*(z:ℝ)^2)∧t=p.P/(z:ℝ)^2∧o=0∧n=0) ∨
  (s=p.P*z∧t≤p.P*exp (16*z)∧o=p.b z∧n=p.m*p.b z+p.r z ∧
   z^3≤p.m∧p.C*p.r z≤v)
namespace Step
variable {p} {z v o n:ℕ} {s t:ℝ} (h:p.Step z v o n s t)
include h
lemma one:1≤(z:ℝ):=by exact_mod_cast h.scale
lemma offset:o≤p.b z:=by rcases h.regime with ⟨_,_,rfl,_⟩|⟨_,_,rfl,_⟩ <;> omega
lemma limit:n≤p.m*p.b z+p.r z:=by
 rcases h.regime with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl,_⟩ <;> omega
lemma earn (hn : 0 < n) : p.C * p.r z ≤ v ∧ p.C * p.r z ≤ s := by
 rcases h.regime with ⟨_,_,_,rfl⟩|⟨rfl,_,_,_,_,cash⟩
 · omega
 exact ⟨cash,(p.earn _).le⟩
lemma lower : p.P / (4*(z:ℝ)^2) ≤ s := by
 rcases h.regime with ⟨rfl,_⟩|⟨rfl,_⟩
 · exact le_rfl
 exact le_trans (div_le_self p.P_pos.le (one_le_mul_of_one_le_of_one_le
  (by norm_num) (one_le_pow₀ h.one))) (le_mul_of_one_le_right p.P_pos.le h.one)
lemma upper:t≤p.P*exp (16*z):=by
 rcases h.regime with ⟨_,rfl,_⟩|⟨_,hi,_⟩
 · exact le_trans (div_le_self p.P_pos.le (one_le_pow₀ h.one))
    (le_mul_of_one_le_right p.P_pos.le (one_le_exp (by positivity)))
 exact hi
lemma nonneg : 0 ≤ s := le_trans (div_nonneg p.P_pos.le (by positivity)) h.lower
lemma le:s≤t:=by linarith [h.nonneg,h.gap]
lemma scale_gap : 24 * p.δ z ≤ s / 2 := by
 have z2:(z:ℝ)^2≤p.Q z:=le_trans
  (le_mul_of_one_le_left (by positivity) <|
   one_le_mul_of_one_le_of_one_le (by linarith [p.big]) (one_le_exp (by positivity)))
  (p.Q_big h.scale)
 have q:=p.Q_pos z
 have zp:=h.scale
 apply le_trans _ (div_le_div_of_nonneg_right h.lower (by norm_num))
 rw [δ]
 field_simp
 linarith only [mul_le_mul z2 (show 192≤p.P by linarith [p.P_big]) (by norm_num) q.le]
lemma fine:p.C*(5+t)*p.δ z*(z:ℝ)^2≤p.P:=by
 have a:5≤p.P*exp (16*z):=
  le_trans (by linarith [p.P_big]) (le_mul_of_one_le_right p.P_pos.le (one_le_exp (by positivity)))
 have tot:5+t≤2*p.P*exp (16*z):=by linarith only [h.upper,a]
 have q:=p.Q_pos z
 rw [δ]
 field_simp
 linear_combination
  (p.C*(z:ℝ)^2)*tot+mul_le_mul_of_nonneg_left (p.Q_big h.scale) p.P_pos.le
lemma bulk:p.m*p.b z+(p.r z:ℝ)≤p.m*(p.W*z):=by
 linear_combination
  (p.m:ℝ)*p.slack_bound h.scale+(p.r z:ℝ)*p.one_m
lemma cancellation:
  t*(p.r z+p.m*((p.b z:ℝ)-o)) +
   (t-s)*(p.m*(o:ℝ)-n)≤p.P*p.W*p.m/z:=by
 have P:=p.P_pos
 have W:=p.W_pos
 have zp:=h.scale
 rcases h.regime with ⟨_,rfl,rfl,rfl⟩|⟨rfl,_,rfl,rfl,small,_⟩
 · simp only [Nat.cast_zero,mul_zero,sub_zero,add_zero]
   apply (le_div_iff₀ (by positivity)).mpr
   rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
   apply (div_le_iff₀ (by positivity)).mpr
   linear_combination (p.P*z)*h.bulk
 · apply (le_div_iff₀ (by positivity)).mpr
   push_cast
   have e:(p.r z:ℝ)≤p.W*z:=le_trans (le_add_of_nonneg_left (by positivity)) (p.slack_bound zp)
   have low:(z:ℝ)^3≤p.m:=by exact_mod_cast small
   linear_combination (p.P*(z:ℝ)^2)*e+(p.P*p.W)*low
private lemma small {x y:ℝ} (hx:x≤p.S.d*(p.m*(p.W*z)))
  (xp:0≤x) (hy:y≤p.C*(5+t)):
  x*y*p.δ z≤p.P*p.W*p.S.d*p.m/z:=by
 have d:=p.S.pos
 have W:=p.W_pos
 have kp:0≤p.C*(5+t):=mul_nonneg (by positivity)
  (add_nonneg (by norm_num) (h.nonneg.trans h.le))
 apply (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hy xp).trans
  (mul_le_mul_of_nonneg_right hx kp)) (p.δ_pos z).le).trans
 apply (le_div_iff₀ (Nat.cast_pos.mpr h.scale)).mpr
 linear_combination (p.S.d*p.m*p.W)*h.fine
lemma error {V U radix:ℝ} (f:V≤4)
  (ideal:U≤p.S.d*(p.m*(o:ℝ)-n)*log 2+8*p.m*p.δ z)
  (digits:radix≤(p.r z+p.m*((p.b z:ℝ)-o))*log 2+11*p.δ z):
  p.C*(p.m+p.S.d*n)*(1+(V+t))/p.Q z +
   t*p.S.d*radix+(t-s)*U≤p.wage/z:=by
 have d:=p.S.pos
 have W:=p.W_pos
 have P:=p.P_pos
 have st:=sub_nonneg.mpr h.le
 have tp:=h.nonneg.trans h.le
 have log0:0≤log 2:=by positivity
 have marker:=(mul_le_mul_of_nonneg_left h.cancellation log0).trans
  (mul_le_of_le_one_left (by positivity) log_two_bounds.2)
 have vol:1≤p.W*z:=one_le_mul_of_one_le_of_one_le
  (by linarith [p.P_big,p.P_le]) h.one
 have deg:p.S.d≤p.S.d*(p.m*(p.W*z)):=
  le_mul_of_one_le_right d.le (one_le_mul_of_one_le_of_one_le p.one_m vol)
 have mul:(p.m:ℝ)≤p.S.d*(p.m*(p.W*z)):=
  (le_mul_of_one_le_right (by positivity) vol).trans
   (le_mul_of_one_le_left (by positivity) p.S.one_le_d)
 have count:p.S.d*n≤p.S.d*(p.m*(p.W*z)):=
  mul_le_mul_of_nonneg_left (le_trans (by exact_mod_cast h.limit) h.bulk) d.le
 have charge:p.C*(1+(V+t))≤p.C*(5+t):=
  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
 have k:t≤p.C*(5+t):=le_trans (by linarith:t≤5+t)
  (le_mul_of_one_le_left (by linarith) (by linarith [p.big]))
 have l:t-s≤p.C*(5+t):=(sub_le_self _ h.nonneg).trans k
 have u:=h.small mul (by positivity) charge
 have u':=h.small count (by positivity) charge
 have g:=h.small deg (by positivity) k
 have w:=h.small mul (by positivity) l
 unfold wage
 rw [div_eq_mul_one_div,← δ]
 linear_combination (t*p.S.d)*digits+(t-s)*ideal+p.S.d*marker +
  u+u'+11*g+8*w
end CurveBSD.BSD.H.Packet.Schedule.Step
end
section
open Filter
namespace CurveBSD.BSD.H.Packet.Schedule
open Real
variable (p:Schedule)
def side (v:ℕ):=2^(p.m*v)
lemma side_pos (v):0<p.side v:=pow_pos (by decide) _
lemma dvd {v} (hv:0<v):2^p.m∣p.side v:=
 pow_dvd_pow _ (le_mul_of_one_le_right (by omega) hv)
def radix (z o:ℕ):ℕ:=(2^p.r z+11)*2^(p.m*(p.b z-o))
lemma radix_two (z o):2≤p.radix z o:=
 le_trans (le_trans (by decide:2≤11) (Nat.le_add_left ..))
  (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ (by decide)))
lemma spare {z o} (offset:o≤p.b z) (v):
  (2^p.r z+10)*p.side (v+p.b z)≤(p.radix z o-1)*p.side (v+o):=by
 have hp:0<2^(p.m*(p.b z-o)):=by positivity
 have r:(2^p.r z+10)*2^(p.m*(p.b z-o))≤p.radix z o-1:=by
  rw [radix,show (2^p.r z+11)=(2^p.r z+10)+1 from rfl,add_mul _ 1,one_mul]
  omega
 apply le_trans _ (Nat.mul_le_mul_right _ r)
 rw [side,side,mul_assoc,← pow_add,← mul_add,
  show p.b z-o+(v+o)=v+p.b z by omega]
lemma digits {z o} (offset:o≤p.b z):
  log (p.radix z o)≤(p.r z+p.m*((p.b z:ℝ)-o))*log 2+11*p.δ z:=by
 have q:=p.Q_pos z
 have d:log (p.Q z+11)-log (p.Q z)≤11*p.δ z:=by
  rw [← log_div (by positivity) q.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans_eq
  rw [add_div,div_self q.ne',δ]
  ring
 rw [Q,log_pow] at d
 unfold radix
 push_cast
 rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_mul,Nat.cast_sub offset]
 linarith only [d]
def pair (v:ℕ) (s y:ℝ):=
 p.S.pair (p.w.req 1 (2^v) y) p.w.a s
variable {p} {z v o n:ℕ} {s t:ℝ}
lemma Step.compare (h:p.Step z v o n s t)
  {x y} (room:Room (p.w.I x) (p.w.I y) p.w.L (p.δ z)):
  p.w.B p.S p.m (p.side (v+o)) t x-p.w.B p.S p.m (p.side (v+o)) s x ≤
   p.m*(p.pair v t y-p.pair v s y)+p.wage/z:=by
 obtain ⟨low,gap,len⟩:=p.w.diff p.S room (p.δ_pos z).le
 obtain ⟨l,r⟩:=p.w.spool room (show 0<1 by decide) p.pos le_rfl
  (p.N_pos z) (p.room z) (r:=p.m) (by simp) (by simp)
 have fp:=(p.w.floor_pos p.S x).le
 let g:Spin p.C p.R:={
  e:=p.w.e
  m:=p.m
  v:=v
  b:=p.b z
  I:=p.w.band 1 y
  J:=p.w.band p.m x
  N:=p.N z
  prime:=Or.inl rfl
  power:=p.power
  base:=p.base z
  cost:=(p.fine h.scale).trans (p.precision z)
  ternary:=by simp
  width:=by simpa using p.width z
  left:=l
  right:=r
  a:=p.w.a
  pos:=p.w.pos
  mild:=⟨_,p.w.mild x,rfl⟩
  r:=p.r z
  rp:=p.rp h.scale
  fine:=p.fine h.scale
  precision:=p.precision z
  P:=p.w.floor p.S x+s
  P':=p.w.floor p.S x+t
  prices:=⟨add_nonneg fp h.nonneg,add_le_add le_rfl h.le⟩
  n:=n
  limit:=h.limit
  earn:=fun hn => ⟨(h.earn hn).1,(h.earn hn).2.trans (le_add_of_nonneg_left fp)⟩ }
 have slot:g.slot.Regular:=
  p.w.regular (m:=1) (n:=2^v) (by decide) (by positivity) Nat.prime_two
   (pow_dvd_pow _ h.wide) y
 have tg (N):g.target.resize N=p.w.req p.m N x:=by
  rw [Spool.target,mul_one]
  rfl
 have ft:p.S.floor g.target g.a=p.w.floor p.S x:=by
  change p.S.floor (g.target.resize 0) p.w.a=_
  rw [tg,p.w.floor_req p.S p.pos]
 have fs:p.S.floor g.slot g.a=p.w.floor p.S y:=
  p.w.floor_req p.S (by decide:0<1) (2^v) y
 have narrow:p.side (v+o)≤g.side:=by
  change p.side (v+o)≤p.side (v+p.b z)
  unfold side
  gcongr
  exact h.offset
 have reg:(g.target.resize (p.side (v+o))).Regular:=by
  rw [tg]
  exact p.w.regular p.pos (p.side_pos _) Nat.prime_two
   (p.dvd (Nat.add_pos_left h.wide _)) _
 have full:g.enlarged.Regular:=by
  rw [Spin.enlarged,tg]
  exact p.w.regular p.pos (mul_pos (by positivity) g.side_pos) Nat.prime_two
   (dvd_mul_of_dvd_right (p.dvd (Nat.add_pos_left h.wide (p.b z))) _) _
 have trade:=p.rig.trade g slot narrow (p.radix_two z o) (p.spare h.offset v)
  reg full h.nonneg h.gap (by rw [ft]) (by rw [ft])
  (by rw [ft,fs]; exact low)
  (by rw [ft,fs]; exact gap.trans (add_le_add le_rfl h.scale_gap))
 rw [tg] at trade
 apply trade.trans
 apply add_le_add le_rfl
 rw [Spin.loss,g.qval]
 refine h.error (p.w.floor_le p.S x) ?_ (p.digits h.offset)
 change (p.w.req _ _ _).U _-p.m*(p.w.req 1 (2^v) y).U _-p.S.d*n*_≤_
 rw [p.w.ideal p.S p.pos,p.w.ideal p.S (by decide:0<1),side]
 push_cast
 rw [log_pow,log_pow]
 push_cast
 linear_combination (p.m:ℝ)*len
end Schedule
open Filter Real MeasureTheory intervalIntegral Topology
namespace Wave
variable (w:Wave) (S:Surface)
def total (l:ℝ) (m n:ℕ) (s:ℝ):=
 ∫ x in (0:ℝ)..l,w.B S m n s x
variable {m n : ℕ} {s l : ℝ} (hl : l ∈ Set.Icc 0 3) (hs : 0 ≤ s) (hm : 0 < m)
include hs
lemma persistent (m) (hn:0<n) {ε:ℝ} (he:0<ε):
  ∀ᶠ N:ℕ in atTop, ∀ x,w.B S m n s x≤w.B S m N s x+ε:=by
 have err:Tendsto (fun N:ℕ => s*(S.d*(2*n/N))) atTop (𝓝 0):=by
  simpa using (((tendsto_const_nhds (x:=(2*n:ℝ))).div_atTop
   tendsto_natCast_atTop_atTop).const_mul S.d).const_mul s
 filter_upwards [eventually_gt_atTop 0,err.eventually (gt_mem_nhds he)] with N hp e x
 have h:=S.bill_narrow (r:=w.req m N x) w.pos.le hs hp hn
 rw [w.share,one_mul] at h
 exact h.trans (add_le_add le_rfl e.le)
include hl hm
lemma integral' (hn:0<n):IntervalIntegrable (w.B S m n s) volume 0 l:=
 (w.integral S hs hm hn).mono_set (by
  rw [Set.uIcc_of_le hl.1,Set.uIcc_of_le (by norm_num)]
  exact Set.Icc_subset_Icc le_rfl hl.2)
lemma total_upper (hn:0<n) {x:ℝ} (h : ∀ y,w.B S m n s y≤x):
  w.total S l m n s≤l*x:=by
 apply (integral_mono hl.1 (w.integral' S hl hs hm hn) intervalIntegrable_const h).trans
 simp
lemma total_mono (hn:0<n) {t} (ht:s≤t):
  w.total S l m n s≤w.total S l m n t:=
 integral_mono hl.1 (w.integral' S hl hs hm hn) (w.integral' S hl (hs.trans ht) hm hn)
  (fun _ => S.bill_mono w.pos.le hs ht hn)
lemma total_persistent (hn:0<n) {x} (hx:x<w.total S l m n s):
  ∀ᶠ N in atTop,x<w.total S l m N s:=by
 let ε:=(w.total S l m n s-x)/4
 have he:0<ε:=by unfold ε; linarith
 filter_upwards [eventually_gt_atTop 0,w.persistent S hs m hn he] with N hp e
 have hi:=w.integral' S hl hs hm hp
 have i:=integral_mono hl.1 (w.integral' S hl hs hm hn) (hi.add intervalIntegrable_const) e
 rw [integral_add hi intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at i
 change w.total S l m n s≤w.total S l m N s+l*ε at i
 unfold ε at *
 linarith only [i,mul_le_mul_of_nonneg_right hl.2 he.le,he]
lemma total_close {N:ℕ → ℕ} (hN:Tendsto N atTop atTop)
  {g:ℕ → ℝ} {u} (hg:Tendsto g atTop (𝓝 u))
  (le : ∀ᶠ v in atTop,w.total S l m (N v) s≤g v)
  (n) (hn:0<n):w.total S l m n s≤u:=by
 by_contra! k
 obtain ⟨x,hx,xk⟩:=exists_between k
 obtain ⟨v,low,p,q⟩:=((hN.eventually (w.total_persistent S hl hs hm hn xk)).and
  (le.and (hg.eventually (gt_mem_nhds hx)))).exists
 exact q.not_ge (low.le.trans p)
def ceiling (l:ℝ) (m:ℕ) (s:ℝ):=
 ⨆ n:{n:ℕ // 0<n},w.total S l m n s
lemma total_tendsto {u} (h : ∀ n,0<n → w.total S l m n s≤u):
  Tendsto (fun n => w.total S l m n s) atTop (𝓝 (w.ceiling S l m s)):=by
 have:Nonempty {n:ℕ // 0<n}:=⟨⟨1,by decide⟩⟩
 rw [tendsto_order]
 constructor
 · intro x hx
   obtain ⟨n,hn⟩:=exists_lt_of_lt_ciSup hx
   exact w.total_persistent S hl hs hm n.prop hn
 · intro x hx
   filter_upwards [eventually_gt_atTop 0] with n hp
   exact lt_of_le_of_lt (le_ciSup (by use u; rintro _ ⟨k,rfl⟩; exact h k k.prop)
    (show {n:ℕ // 0<n} from ⟨n,hp⟩)) hx
end Wave
namespace Schedule
variable (p:Schedule)
def F (n:ℕ) (s:ℝ):=p.w.total p.S 2 p.m n s
def G (v:ℕ) (s:ℝ) := ∫ x in (0:ℝ)..3,p.pair v s x
lemma two:(2:ℝ)∈Set.Icc 0 3:=by constructor <;> norm_num
lemma pair_integral (v) {s} (hs : 0 ≤ s) :
  IntervalIntegrable (p.pair v s) volume 0 3:=by
 have i {r} (h:0≤r):=p.w.integral p.S (m:=1) (n:=2^v) h (by decide) (by positivity)
 exact (i hs).add (i (by positivity : 0 ≤ s/2))
variable {p} {z v o n:ℕ} {s t:ℝ}
lemma Step.transfer (h:p.Step z v o n s t):
  p.F (p.side (v+o)) t-p.F (p.side (v+o)) s ≤
   p.m*(p.G v t-p.G v s)+2*(p.wage/z):=by
 have i {r} (hr:0≤r):=p.w.integral' p.S two hr p.pos (p.side_pos (v+o))
 have st:=h.nonneg.trans h.le
 unfold F Wave.total G
 rw [← integral_sub (i st) (i h.nonneg),
  ← integral_sub (p.pair_integral v st) (p.pair_integral v h.nonneg)]
 have δ:=(p.δ_pos z).le
 have top:2+p.δ z≤3:=by linarith [p.δ_one z]
 refine integral_shift_le two.1 ((i st).sub (i h.nonneg))
  ((p.pair_integral v st).sub (p.pair_integral v h.nonneg)) ?_ δ top
  (Nat.cast_nonneg p.m) ?_
 · intro x
   exact sub_nonneg.mpr (p.S.pair_mono p.w.pos.le h.nonneg h.le
    (by exact pow_pos (by decide:0<2) v))
 · intro x hx upper
   exact h.compare (p.w.next hx δ (by linarith))
variable (p)
lemma unit (hs : 0 ≤ s) (hn : 0 < n) (x) :
  p.w.B p.S 1 n s x≤14*p.R:=by
 have one:0<1:=by decide
 obtain ⟨q,hq,d,a⟩:=p.rig.unit p.w.e _ (p.w.two one x) n hn
 apply (p.S.bill_le p.w.pos.le hs hq).trans
 rw [Surface.cost,posPart_eq_zero.mpr d,mul_zero,add_zero]
 rw [p.w.band_a one,Nat.cast_one,one_mul,mul_right_comm] at a
 have low:=mul_le_mul_of_nonneg_left (p.w.mild x).lower
  (mul_nonneg p.w.pos.le (p.S.X_nonneg hq))
 linarith only [a,low,p.rig.grain]
lemma G_nonneg (hs : 0 ≤ s) (v) : 0 ≤ p.G v s :=
 integral_nonneg (by norm_num) fun x _ => add_nonneg
  (p.w.nonneg p.S hs 1 (by positivity:0<2^v) x)
  (p.w.nonneg p.S (by positivity : 0 ≤ s/2) 1 (by positivity) x)
lemma three:(3:ℝ)∈Set.Icc 0 3:=by constructor <;> norm_num
lemma slot_le (hs : 0 ≤ s) (n) (hn : 0 < n) :
  p.w.total p.S 3 1 n s≤3*(14*p.R):=
 p.w.total_upper p.S three hs (by decide) hn (p.unit hs hn)
def cap (s):=p.w.ceiling p.S 3 1 s+p.w.ceiling p.S 3 1 (s/2)
lemma cap_le (hs : 0 ≤ s) : p.cap s ≤ 84 * p.R := by
 have:Nonempty {n:ℕ // 0<n}:=⟨⟨1,by decide⟩⟩
 have k {r} (h:0≤r):p.w.ceiling p.S 3 1 r≤3*(14*p.R):=
  ciSup_le fun n => p.slot_le h _ n.prop
 unfold cap
 linarith only [k hs,k (by positivity : 0 ≤ s/2)]
lemma G_tendsto (hs : 0 ≤ s) : Tendsto (fun v => p.G v s) atTop (𝓝 (p.cap s)) := by
 have k {r} (h:0≤r):=p.w.total_tendsto p.S three h (by decide:0<1) (p.slot_le h)
 have half : 0 ≤ s/2 := by positivity
 refine (((k hs).add (k half)).comp (tendsto_pow_atTop_atTop_of_one_lt
  (by decide:1<(2:ℕ)))).congr' (.of_forall fun v => ?_)
 have i {r} (h:0≤r):=p.w.integral p.S h (by decide:0<1) (by positivity:0<2^v)
 exact (integral_add (i hs) (i half)).symm
end CurveBSD.BSD.H.Packet.Schedule
end
section
open Filter
namespace CurveBSD.BSD.H.Packet
def DyadicLimit (m:ℕ) (s:ℝ):Prop:=
 ∀ x:ℝ,0≤x → m≤x^3 → s≤Real.exp (8*x)
namespace Schedule
open Real Filter Topology
private lemma doubling {f:ℕ → Prop} (e : ∀ᶠ z in atTop,f z)
  (h : ∀ z,0<z → f (2*z) → f z):f 1:=by
 by_contra k
 have bad (i:ℕ) : ¬f (2^i):=by
  induction i with
  | zero => exact k
  | succ i ih =>
    rw [pow_succ']
    exact mt (h _ (by positivity)) ih
 obtain ⟨i,good⟩:=((tendsto_pow_atTop_atTop_of_one_lt (by decide:1<2)).eventually e).exists
 exact bad i good
variable (p:Schedule)
lemma side_limit (o:ℕ):Tendsto (fun v => p.side (v+o)) atTop atTop:=
 tendsto_atTop_mono (f:=fun v:ℕ => 2^v)
  (fun _ => Nat.pow_le_pow_right (by decide)
   (Nat.le_trans (Nat.le_add_right ..) (Nat.le_mul_of_pos_left _ p.pos)))
  (tendsto_pow_atTop_atTop_of_one_lt (by decide))
lemma low {v:ℕ} (hv:0<v):
  p.F (p.side v) p.P≤p.m*p.G v p.P+4*p.wage:=by
 let s (z:ℕ):=p.P/(z:ℝ)^2
 let f (z:ℕ):=p.F (p.side v) (s z)≤p.m*p.G v (s z)+4*(p.wage/z)
 suffices f 1 by simpa [f,s]
 have nn z : 0 ≤ s z := div_nonneg p.P_pos.le (by positivity)
 apply doubling
 · let A:=p.S.d*log (p.side v)
   filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*p.P*A/(4*p.wage)))] with z hz big
   dsimp only [f]
   refine le_trans ?_ (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) (p.G_nonneg (nn _) _)))
   have trivial:=p.w.total_upper p.S two (nn z) p.pos (p.side_pos v)
    (p.w.upper p.S (nn z) _ (p.side_pos v))
   apply trivial.trans
   have wage:=p.wage_pos
   have k:=(div_le_iff₀ (by positivity)).mp big
   change 2*(p.P/(z:ℝ)^2*A)≤_
   field_simp
   linarith only [k]
 · intro z hz hi
   have eq:s (2*z)=s z/4:=by unfold s; push_cast; ring
   have step:p.Step z v 0 0 (s (2*z)) (s z):=
    ⟨hz,hv,by linarith [nn z],Or.inl ⟨by rw [eq]; unfold s; ring,rfl,rfl,rfl⟩⟩
   have t:=step.transfer
   rw [Nat.add_zero] at t
   unfold f at *
   push_cast at hi
   linear_combination hi+t
def Paid (z:ℕ) (s:ℝ):Prop:=
 ∀ n,0<n → p.F n s≤p.m*p.cap s+(8*p.wage-4*(p.wage/z))
lemma start:p.Paid 1 p.P:=by
 intro n hn
 rw [Nat.cast_one,div_one,show 8*p.wage-4*p.wage=4*p.wage by ring]
 exact p.w.total_close p.S two p.P_pos.le p.pos (p.side_limit 0)
  (((p.G_tendsto p.P_pos.le).const_mul _).add_const _)
  ((eventually_gt_atTop 0).mono fun _ => p.low) n hn
lemma high {z:ℕ} (hz:0<z) (small:z^3≤p.m)
  (paid:p.Paid z (p.P*z))
  {t:ℝ} (low:2*(p.P*z)≤t) (hi:t≤p.P*exp (16*z)):
  p.Paid (2*z) t:=by
 let s:=p.P*z
 have hs : 0 ≤ s := mul_nonneg p.P_pos.le (by positivity)
 have ht:0≤t:=le_trans (mul_nonneg (by norm_num) hs) low
 let limit:=p.m*p.cap t+(8*p.wage-4*(p.wage/((2*z:ℕ):ℝ)))
 have k:=(((p.G_tendsto ht).sub (p.G_tendsto hs)).sub_const
  (p.cap t-p.cap s)).const_mul (p.m:ℝ)
 have l:=k.const_add limit
 rw [sub_self,mul_zero,add_zero] at l
 refine p.w.total_close p.S two ht p.pos (p.side_limit (p.b z)) l ?_
 filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (p.C*p.r z)] with v hv w
 have step:p.Step z v (p.b z) (p.m*p.b z+p.r z) s t:=
  ⟨hz,hv,low,Or.inr ⟨rfl,hi,rfl,rfl,small,w⟩⟩
 change p.F _ _≤_
 dsimp only [limit]
 push_cast
 linear_combination step.transfer+paid _ (p.side_pos (v+p.b z))
lemma finish {s:ℝ} (limit:DyadicLimit p.m s) : ∃ z t,s≤t∧p.Paid z t:=by
 let f (z:ℕ):=z^3≤p.m → p.Paid z (p.P*z) → ∃ z t,s≤t∧p.Paid z t
 suffices f 1 by exact this p.pos (by simpa using p.start)
 apply doubling
 · filter_upwards [eventually_gt_atTop p.m] with z hz small
   exact (hz.not_ge ((Nat.le_self_pow (by decide:3≠0) z).trans small)).elim
 · intro z hz ih small paid
   have mid:2*(p.P*z)≤p.P*exp (16*z):=by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ p.P_pos.le
    linarith [add_one_le_exp (16*z),Nat.cast_nonneg (α:=ℝ) z]
   by_cases next:(2*z)^3≤p.m
   · apply ih next
     rw [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]
     exact p.high hz small paid le_rfl mid
   · refine ⟨_,_,?_,p.high hz small paid mid le_rfl⟩
     refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by linarith [p.P_big]))
     rw [show 16*(z:ℝ)=8*(2*z) by ring]
     apply limit _ (by positivity)
     exact_mod_cast (not_le.mp next).le
end Schedule
def dyadicCost (C:ℕ):=84+56320*(C:ℝ)^4
lemma dyadicCost_pos (C):0<dyadicCost C:=by unfold dyadicCost; positivity
lemma Schedule.bound (p : Schedule) {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s)
  (limit:DyadicLimit p.m s):
  p.F n s≤dyadicCost p.C*p.S.d*(p.R+p.w.L)*p.m:=by
 obtain ⟨z,t,hi,paid⟩:=p.finish limit
 apply (p.w.total_mono p.S Schedule.two hs p.pos hn hi).trans
 apply (paid n hn).trans
 have w:=p.wage_pos
 have c:=p.cap_le (hs.trans hi)
 calc
  _≤p.m*(84*(p.S.d*(p.R+p.w.L)))+8*p.wage:=by
   refine add_le_add (mul_le_mul_of_nonneg_left (c.trans ?_) (by positivity))
    (sub_le_self _ (by positivity))
   refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
   exact le_trans (by linarith [p.w.one]) (le_mul_of_one_le_left (by linarith [p.span]) p.S.one_le_d)
  _=_:=by rw [dyadicCost,wage,W,P]; ring
variable {S:Surface} {C:ℕ} {R:ℝ} {m:ℕ}
lemma Rig.dyadic (h:Rig S C R) (w:Wave) (power : ∃ k:ℕ,m=2^k)
  {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) (limit : DyadicLimit m s) :
  w.total S 2 m n s≤dyadicCost C*S.d*(R+w.L)*m:=
 Schedule.bound ⟨w,S,C,R,h,m,power⟩ hn hs limit
open Filter MeasureTheory Topology intervalIntegral
private lemma frequently_low {A:ℝ} (ha:0<A) (f:ℕ → ℝ → ℝ)
  (nonneg : ∀ n,0<n → ∀ x,0≤f n x)
  (hi : ∀ n,0<n → IntervalIntegrable (f n) volume 0 2)
  (hu : ∀ n,0<n → (∫ x in (0:ℝ)..2,f n x)≤A):
  ∃ x∈Set.Icc 0 2, ∃ᶠ n in atTop,f n x<A:=by
 by_contra! h
 let g n x:=min (f n x) A
 have ig {n} (hn:0<n):IntervalIntegrable (g n) volume 0 2:=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp (hi n hn)).inf
   (intervalIntegrable_iff.mp intervalIntegrable_const))
 have t:Tendsto (fun n => ∫ x in (0:ℝ)..2,g n x) atTop (𝓝 (∫ _x in (0:ℝ)..2,A)):=by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
   (fun _ => A) _ _ intervalIntegrable_const
  · refine .of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    apply tendsto_const_nhds.congr'
    filter_upwards [h x ⟨hx.1.le,hx.2⟩] with n hn
    exact (min_eq_right hn).symm
  · exact (eventually_gt_atTop 0).mono fun n hn =>
     (intervalIntegrable_iff.mp (ig hn)).1
  · refine (eventually_gt_atTop 0).mono fun n hn => .of_forall fun x _ => ?_
    rw [Real.norm_of_nonneg (le_min (nonneg n hn x) ha.le)]
    exact min_le_right ..
 rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at t
 have k:2*A≤A:=le_of_tendsto t ((eventually_gt_atTop 0).mono fun n hn =>
  (integral_mono (by norm_num) (ig hn) (hi n hn) (fun _ => min_le_left ..)).trans (hu n hn))
 linarith
lemma Wave.shared {ι:Type} [Fintype ι] (w:Wave)
  (S:ι → Surface) (rig : ∀ i,Rig (S i) C R)
  (power : ∃ k:ℕ,m=2^k) {A:ℝ} (ha:0<A)
  {s : ℝ} (hs : 0 ≤ s) (limit : DyadicLimit m s)
  (budget:dyadicCost C*(∑ i,(S i).d)*(R+w.L)*m≤A):
  ∃ x∈Set.Icc 0 2, ∀ i n,0<n →
   ∃ q,(S i).feasible (w.req m n x) q ∧
    w.a*(w.req m n x).X (S i).d q≤3*A ∧
    s*(w.req m n x).D (S i).d q≤3*A:=by
 have hm : 0 < m := by obtain ⟨k,e⟩ := power; rw [e]; positivity
 let f n x := ∑ i,w.B (S i) m n s x
 have hi i {n} (hn:0<n):=w.integral' (S i) Schedule.two hs hm hn
 have nng {n} (hn:0<n) x i:=w.nonneg (S i) hs m hn x
 have nn n (hn:0<n) x:0≤f n x:=Finset.sum_nonneg fun i _ => nng hn x i
 have int n (hn:0<n):IntervalIntegrable (f n) volume 0 2:=by
  simpa [f,← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ (fun i _ => hi i hn)
 have hu n (hn:0<n):(∫ x in (0:ℝ)..2,f n x)≤A:=by
  unfold f
  rw [integral_finsetSum (fun i _ => hi i hn)]
  apply le_trans _ budget
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (rig i).dyadic w power hn hs limit
 obtain ⟨x,hx,low⟩:=frequently_low ha f nn int hu
 refine ⟨x,hx,fun i n hn => ?_⟩
 obtain ⟨k,kf,kp,kb⟩:=(low.and_eventually ((eventually_gt_atTop 0).and
  (w.persistent (S i) hs m hn ha))).exists
 have u:w.B (S i) m k s x≤A:=
  (Finset.single_le_sum (fun j _ => nng kp x j) (Finset.mem_univ i)).trans kf.le
 obtain ⟨q,hq,b⟩:=(S i).near_bill (r:=w.req m n x) w.a s hn ha
 have low:(S i).cost (w.req m n x) w.a s q≤3*A:=b.trans (by
  change w.B _ _ _ _ _+A≤_
  linarith only [kb x,u])
 refine ⟨q,hq,(LE.le.trans ?_ low),(LE.le.trans ?_ low)⟩
 · exact le_add_of_nonneg_right (mul_nonneg hs (posPart_nonneg _))
 · exact le_add_of_nonneg_of_le (mul_nonneg w.pos.le ((S i).X_nonneg hq))
    (mul_le_mul_of_nonneg_left (le_max_left ..) hs)
end CurveBSD.BSD.H.Packet
end
namespace CurveBSD.BSD.H.Row
open Flat Mat
open scoped Classical ENNReal
variable {J K I:Type} [Field K] {m:Hub J K}
 {A B C D A' B' C' D':Shape J}
namespace Mat
def inter (A B C D:Shape J) (K:Type) [Field K]:
  Mat ((A+C)+(B+D)) ((A+B)+(C+D)) K:=
 rows (bidi (fst A B K) (fst C D K)) (bidi (snd A B K) (snd C D K))
lemma inter_alt:
  inter A B C D K=cols (bidi (inl A C K) (inl B D K)) (bidi (inr A C K) (inr B D K)):=by
 apply ext_rows <;> apply ext_cols <;> simp [inter]
@[simp] theorem bidi_zero:
  bidi (0:Mat A B K) (0:Mat C D K)=0:=by apply ext_rows <;> simp
lemma inter_inter:(Mat.mm (inter A C B D K) (inter A B C D K))=1:=by
 rw [inter,inter_alt]
 apply ext_rows <;> apply ext_cols <;> simp [bidi_mm]
variable (x:Mat A B K) (y:Mat A D K) (z:Mat C B K) (w:Mat C D K)
lemma inter_block (x':Mat A' B' K) (y':Mat A' D' K) (z':Mat C' B' K) (w':Mat C' D' K):
  (Mat.mm (inter _ _ _ _ K) ((Mat.mm (bidi (block x y z w) (block x' y' z' w')) (inter _ _ _ _ K)))) =
   block (bidi x x') (bidi y y') (bidi z z') (bidi w w'):=by
 rw [inter,inter_alt]
 apply ext_rows <;> apply ext_cols <;> simp [bidi_mm]
def splitR (A C E:Shape J) (K:Type) [Field K]:
  Mat (A*E+C*E) ((A+C)*E) K:=
 rows ((Mat.kron (fst A C K) 1)) ((Mat.kron (snd A C K) 1))
lemma splitR_cancel (A C E:Shape J):
  (Mat.mm ((splitR A C E K).tr) (splitR A C E K))=1:=by
 rw [splitR,tr_rows,cols_rows,tr_kron,tr_kron,kron_mm,kron_mm,
  tr_fst,tr_snd,tr_one,one_mm,← add_kron,sum_proj,kron_one]
lemma splitR_block (t:Mat A' B' K):
  (Mat.mm (splitR _ _ _ K) ((Mat.mm ((Mat.kron (block x y z w) t)) ((splitR _ _ _ K).tr)))) =
   block ((Mat.kron x t)) ((Mat.kron y t)) ((Mat.kron z t)) ((Mat.kron w t)):=by
 apply ext_rows <;> apply ext_cols <;> simp [splitR,kron_mm]
lemma splitR_bidi (t:Mat A' B' K):
  (Mat.mm (splitR _ _ _ K) ((Mat.mm ((Mat.kron (bidi x w) t)) ((splitR _ _ _ K).tr)))) =
   bidi ((Mat.kron x t)) ((Mat.kron w t)):=by
 rw [bidi,splitR_block,zero_kron,zero_kron]; rfl
lemma sandwichBack (t:Mat C D K)
  {a:Mat C A K} {b:Mat A C K}
  {c:Mat B D K} {d:Mat D B K}
  (hab:(Mat.mm b a)=1) (hcd:(Mat.mm c d)=1)
  (h:(Mat.mm a (Mat.mm x c))=t):
  (Mat.mm b (Mat.mm t d))=x:=by
 rw [← h,mm_assoc,mm_assoc,hcd,mm_one,← mm_assoc,hab,one_mm]
end Mat
namespace Col
variable (F:Col m A) (G:Col m B) (H:Col m C) (L:Col m D)
lemma free_inter:
  ((F.sum H).sum (G.sum L)).Free ((F.sum G).sum (H.sum L)) (inter A B C D K):=
 ((F.free_fst G).bidi (H.free_fst L)).rows ((F.free_snd G).bidi (H.free_snd L))
lemma free_splitR:
  ((F.prod H).sum (G.prod H)).Free ((F.sum G).prod H) (splitR A B C K):=
 ((F.free_fst G).kron H.free_one).rows ((F.free_snd G).kron H.free_one)
end Col
end CurveBSD.BSD.H.Row
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
namespace BSD.H2
open CAT
variable {G:Rig} {A B C:G} {X:Raw G}
def cross (x x':X.pt A) (y y':X.pt B):ℝ:=
 (dist ((Device.ten _ x y)) ((Device.ten _ x' y'))^2-dist x x'^2-dist y y'^2)/2
def Centered (x:X.pt A):Prop:=
 cross 0 x 0 x=0
namespace Raw
class Geo (X:Raw G):Prop where
 complete (A:G):CompleteSpace (X.pt A)
 cat (A:G):CAT0 (X.pt A)
noncomputable instance projection2163L35p1:BsdAux.TypeOf (@Geo.complete) := @Geo.complete
noncomputable instance projection2163L35p2:BsdAux.TypeOf (@Geo.cat) := @Geo.cat
instance (X:Raw G) (A:G):Nonempty (X.pt A):=⟨0⟩
class AllTight (X:Raw G):Prop where
 tight (A:G):Tight (X.pt A)
noncomputable instance projection2163L42p1:BsdAux.TypeOf (@AllTight.tight) := @AllTight.tight
class Conical (X:Raw G) [X.Geo]:Prop where
 cone (A:G):IsCone (X.pt A)
noncomputable instance projection2163L48p1:BsdAux.TypeOf (@Conical.cone) := @Conical.cone
class Factor (X:Raw G):Prop where
 eq {A B:G} (x x':X.pt A) (y y':X.pt B):
  cross x x' y y'=(vol x'-vol x)*(vol y'-vol y)
end Raw
structure Places where
 place:Type
 weight:place → ℝ
 pos : ∀ v,0<weight v
instance:CoeSort Places Type:=⟨Places.place⟩
structure HeightSystem (P:Places) (G:Rig) where
 gen:Raw G
 loc:P → Raw G
 [gen_geo:gen.Geo]
 [gen_tight:gen.AllTight]
 [gen_cone:gen.Conical]
 [gen_factor:gen.Factor]
 [loc_geo (v:P):(loc v).Geo]
 R (v:P) {A:G}:gen.pt A → (loc v).pt A
 dist_R (v:P) {A:G} (x y:gen.pt A):
  dist (R v x) (R v y)≤dist x y
 norm_R (v:P) {A:G} (x:gen.pt A):
  dist 0 (R v x)=dist 0 x
 R_shift (v:P) {A:G} (t) (x:gen.pt A):
  R v (shift t x)=shift t (R v x)
 R_act (v:P) {A B:G} (e:A ≅ B) (x):R v ((Device.act _ e x))=(Device.act _ e (R v x))
 R_ten (v:P) {A B:G} (x:gen.pt A) (y:gen.pt B):
  R v ((Device.ten _ x y))=(Device.ten _ (R v x) (R v y))
 R_blk (v:P) {A B C:G} (s:SumFrame A B C) (x y):
  R v (Raw.blk _ s x y)=(Raw.blk _ s (R v x) (R v y))
noncomputable instance projection2163L85p1:BsdAux.TypeOf (@HeightSystem.gen_geo) := @HeightSystem.gen_geo
noncomputable instance projection2163L85p2:BsdAux.TypeOf (@HeightSystem.gen_tight) := @HeightSystem.gen_tight
noncomputable instance projection2163L85p3:BsdAux.TypeOf (@HeightSystem.gen_cone) := @HeightSystem.gen_cone
noncomputable instance projection2163L85p4:BsdAux.TypeOf (@HeightSystem.gen_factor) := @HeightSystem.gen_factor
noncomputable instance projection2163L85p5:BsdAux.TypeOf (@HeightSystem.loc_geo) := @HeightSystem.loc_geo
namespace HeightSystem
@[simp] theorem rewrite2163L90p1:BsdAux.TypeOf (@norm_R) := @norm_R
@[simp] theorem rewrite2163L90p2:BsdAux.TypeOf (@R_shift) := @R_shift
@[simp] theorem rewrite2163L90p3:BsdAux.TypeOf (@R_act) := @R_act
@[simp] theorem rewrite2163L90p4:BsdAux.TypeOf (@R_ten) := @R_ten
@[simp] theorem rewrite2163L90p5:BsdAux.TypeOf (@R_blk) := @R_blk
variable {P:Places} (S:HeightSystem P G) (v:P) {D E:G}
@[simp] theorem R_zero (D:G):S.R v (0:S.gen.pt D)=0:=by
 rw [eq_comm, ← dist_eq_zero,norm_R,dist_self]
@[simp] theorem vol_R (x:S.gen.pt D):vol (S.R v x)=vol x:=by
 have h:vol (S.R v x)-vol (0:(S.loc v).pt D) =
   vol x-vol (0:S.gen.pt D):=by
  rw [Raw.vol_sub,Raw.vol_sub, ← R_shift,dist_comm _ 0,norm_R,
   dist_comm (S.R v _),norm_R,dist_comm x 0,dist_comm (shift 1 x)]
 simpa using h
lemma lipschitz_R (D:G):LipschitzWith 1 (S.R v (A:=D)):=
 LipschitzWith.of_dist_le_mul fun x y => by simpa using S.dist_R v x y
lemma continuous_R (D:G):Continuous (S.R v (A:=D)):=
 (S.lipschitz_R v D).continuous
@[simp] theorem cross_zero_R (x:S.gen.pt D) (y:S.gen.pt E):
  cross 0 (S.R v x) 0 (S.R v y)=cross 0 x 0 y:=by
 rw [cross,cross, ← R_ten]
 simp only [Raw.ten_zero_zero,norm_R]
@[simp] theorem centered_R (x:S.gen.pt D):
  Centered (S.R v x) ↔ Centered x:=by simp [Centered]
end HeightSystem
private lemma preserves_scale {Y:Type*} [MetricSpace Y] [CAT0 Y] [Zero Y] [IsCone Y]
  (f:ℝ → Y) (hz:f 0=0)
  (h : ∀ {s t:ℝ},s∈Set.Icc 0 1 → 0≤t → mix s (f 0) (f t)=f (s*t))
  {t:ℝ} (ht:0≤t):
  f t=scale t (f 1):=by
 rcases le_total t 1 with ht' | ht'
 · simpa [hz,mix_zero_eq_scale ⟨ht,ht'⟩] using (h ⟨ht,ht'⟩ zero_le_one).symm
 have ht0:0<t:=zero_lt_one.trans_le ht'
 have hi:t⁻¹∈Set.Icc 0 1:=⟨by positivity,inv_le_one_of_one_le₀ ht'⟩
 have hh:=h hi ht
 rw [hz,mix_zero_eq_scale hi,inv_mul_cancel₀ ht0.ne'] at hh
 rw [← hh,scale_scale ht hi.1,mul_inv_cancel₀ ht0.ne',scale_one]
section Geometry
variable {Y Z W:Type*} [MetricSpace Y] [MetricSpace Z] [MetricSpace W]
lemma map_mix_of_dist [Busemann Y] [Busemann Z]
  (f:Y → Z) (c:ℝ) (h : ∀ x y,dist (f x) (f y)=c*dist x y)
  (t:ℝ) (x y:Y):
  f (mix t x y)=mix t (f x) (f y):=by
 refine IsMix.unique ?_ (clip_mem t) (isMix_mix_clip ..)
 constructor
 · rw [h,h,(isMix_mix_clip ..).left]
   exact (mul_left_comm ..).le
 · rw [h,h,(isMix_mix_clip ..).right]
   exact (mul_left_comm ..).le
private lemma isometry_mix [Busemann Y] [Busemann Z]
  {f:Y → Z} (h:Isometry f) (t:ℝ) (x y:Y):
  f (mix t x y)=mix t (f x) (f y):=
 map_mix_of_dist f 1 (fun x y => by simpa using h.dist_eq x y) t x y
variable [CAT0 Y] [Zero Y] [IsCone Y] [CAT0 Z] [Zero Z] [IsCone Z]
 [CAT0 W] [Zero W] [IsCone W]
lemma map₂_scale (f:Y → Z → W) (hz:f 0 0=0)
  (h : ∀ t x x' y y',f (mix t x x') (mix t y y')=mix t (f x y) (f x' y'))
  (t:ℝ) (x y):
  f (scale t x) (scale t y)=scale t (f x y):=by
 simpa using preserves_scale (fun t => f (scale t x) (scale t y)) (by simp [hz])
  (fun hs ht => by
   rw [← h,scale_zero,scale_zero,mix_zero_eq_scale hs,mix_zero_eq_scale hs,
    scale_scale hs.1 ht,scale_scale hs.1 ht]) (le_max_right t 0)
lemma map_scale_of_mix (f:Y → Z) (hz:f 0=0)
  (h : ∀ t x y,f (mix t x y)=mix t (f x) (f y))
  (t:ℝ) (x:Y):f (scale t x)=scale t (f x):=
 map₂_scale (fun x (_:Y) => f x) hz (fun _ _ _ _ _ => h ..) t x x
end Geometry
namespace Raw
variable [X.Geo] {t:ℝ}
lemma act_mix (e:A ≅ B) (t:ℝ) (x y:X.pt A):
  (Device.act _ e (mix t x y))=mix t ((Device.act _ e x)) ((Device.act _ e y)):=
 isometry_mix (X.isometry_act e) ..
lemma ten_mix_left (t:ℝ) (x:X.pt A) (y y':X.pt B):
  (Device.ten _ x (mix t y y'))=mix t ((Device.ten _ x y)) ((Device.ten _ x y')):=
 isometry_mix (Device.isometry_ten_left x B) ..
lemma ten_mix_right (t:ℝ) (x x':X.pt A) (y:X.pt B):
  (Device.ten _ (mix t x x') y)=mix t ((Device.ten _ x y)) ((Device.ten _ x' y)):=
 isometry_mix (Device.isometry_ten_right A y) ..
private lemma ten_mix_aux (ht:t∈Set.Icc 0 1)
  (x x':X.pt A) (y y':X.pt B):
  dist ((Device.ten _ x y)) ((Device.ten _ (mix t x x') (mix t y y'))) ≤
   t*dist ((Device.ten _ x y)) ((Device.ten _ x' y')):=by
 apply le_of_sq_le_sq _ (mul_nonneg ht.1 dist_nonneg)
 rw [ten_mix_right]
 refine (dist_mix_sq_le ht ..).trans ?_
 rw [Device.dist_ten_left,Device.dist_ten_right,dist_mix_left ht,ten_mix_left]
 have h:=dist_mix_sq_le ht ((Device.ten _ x y)) ((Device.ten _ x' y)) ((Device.ten _ x' y'))
 rw [Device.dist_ten_right,Device.dist_ten_left] at h
 linarith only [mul_le_mul_of_nonneg_left h ht.1]
lemma ten_mix (t:ℝ) (x x':X.pt A) (y y':X.pt B):
  (Device.ten _ (mix t x x') (mix t y y'))=mix t ((Device.ten _ x y)) ((Device.ten _ x' y')):=by
 rw [← mix_clip, ← mix_clip t y]
 refine IsMix.unique ?_ (clip_mem t) (isMix_mix_clip ..)
 refine ⟨ten_mix_aux (clip_mem t) .., ?_⟩
 rw [dist_comm,dist_comm ((Device.ten _ x y)), ← mix_flip, ← mix_flip _ y' y]
 exact ten_mix_aux (in_flip (clip_mem t)) ..
lemma ten_mid (x x':X.pt A) (y y':X.pt B):
  (Device.ten _ (mid x x') (mid y y'))=mid ((Device.ten _ x y)) ((Device.ten _ x' y')):=ten_mix ..
lemma diagonals (x x':X.pt A) (y y':X.pt B):
  dist ((Device.ten _ x y)) ((Device.ten _ x' y'))^2+dist ((Device.ten _ x y')) ((Device.ten _ x' y))^2 =
   2*dist x x'^2+2*dist y y'^2:=by
 have h:=quad_strong ((Device.ten _ x y)) ((Device.ten _ x y')) ((Device.ten _ x' y')) ((Device.ten _ x' y))
 rw [← ten_mid, ← ten_mid,mid_comm y' y,dist_self,
  Device.dist_ten_left,Device.dist_ten_right,Device.dist_ten_left,Device.dist_ten_right,
  dist_comm x' x,dist_comm y' y] at h
 have k:=quad_strong ((Device.ten _ x y)) ((Device.ten _ x y')) ((Device.ten _ x' y)) ((Device.ten _ x' y'))
 rw [← ten_mid, ← ten_mid,mid_self,mid_self,
  Device.dist_ten_right,Device.dist_ten_right,Device.dist_ten_left,Device.dist_ten_left,
  Device.dist_ten_left,dist_comm ((Device.ten _ x' y'))] at k
 linarith only [h,k]
lemma blk_mix (s:SumFrame A B C) (t:ℝ) (x x':X.pt A) (y y':X.pt B):
  (Raw.blk _ s (mix t x x') (mix t y y'))=mix t (Raw.blk _ s x y) (Raw.blk _ s x' y'):=by
 refine IsMix.unique ?_ (clip_mem t) (isMix_mix_clip ..)
 constructor
 · apply le_of_sq_le_sq _ (mul_nonneg (clip_mem t).1 dist_nonneg)
   rw [dist_blk_sq,mul_pow,dist_blk_sq,
    (isMix_mix_clip ..).left,(isMix_mix_clip ..).left]
   exact le_of_eq (by ring)
 · apply le_of_sq_le_sq _ (mul_nonneg (in_flip (clip_mem t)).1 dist_nonneg)
   rw [dist_blk_sq,mul_pow,dist_blk_sq,
    (isMix_mix_clip ..).right,(isMix_mix_clip ..).right]
   exact le_of_eq (by ring)
lemma blk_mid (s:SumFrame A B C) (x x':X.pt A) (y y':X.pt B):
  (Raw.blk _ s (mid x x') (mid y y'))=mid (Raw.blk _ s x y) (Raw.blk _ s x' y'):=blk_mix ..
lemma act_mid (e:A ≅ B) (x x':X.pt A):
  (Device.act _ e (mid x x'))=mid ((Device.act _ e x)) ((Device.act _ e x')):=act_mix ..
variable [X.Conical]
lemma ten_scale (t:ℝ) (x:X.pt A) (y:X.pt B):
  (Device.ten _ (scale t x) (scale t y))=scale t ((Device.ten _ x y)):=
 map₂_scale X.ten (X.ten_zero_zero ..) ten_mix ..
lemma blk_scale (s:SumFrame A B C) (t:ℝ) (x:X.pt A) (y:X.pt B):
  (Raw.blk _ s (scale t x) (scale t y))=scale t (Raw.blk _ s x y):=
 map₂_scale (X.blk s) (X.blk_zero s) (blk_mix s) ..
lemma act_scale (e:A ≅ B) (t:ℝ) (x:X.pt A):
  (Device.act _ e (scale t x))=scale t ((Device.act _ e x)):=
 map_scale_of_mix (X.act e) (X.act_zero e) (act_mix e) ..
lemma ten_plus (x x':X.pt A) (y y':X.pt B):
  (Device.ten _ (plus x x') (plus y y'))=plus ((Device.ten _ x y)) ((Device.ten _ x' y')):=by
 rw [plus,plus,plus,ten_scale,ten_mid]
lemma blk_plus (s:SumFrame A B C) (x x':X.pt A) (y y':X.pt B):
  (Raw.blk _ s (plus x x') (plus y y'))=plus (Raw.blk _ s x y) (Raw.blk _ s x' y'):=by
 rw [plus,plus,plus,blk_scale,blk_mid]
lemma plus_cyl (x:X.pt A) (y:X.pt B):
  plus ((Device.ten _ x 0)) ((Device.ten _ 0 y))=(Device.ten _ x y):=by
 rw [← ten_plus]; simp
end Raw
@[simp] theorem pair_act (e:A ≅ B) (x x':X.pt A):
  pair ((Device.act _ e x)) ((Device.act _ e x'))=pair x x':=by
 rw [pair,pair, ← X.act_zero e,Device.dist_act,Device.dist_act,Device.dist_act]
lemma pair_blk (s:SumFrame A B C) (x:X.pt A) (y:X.pt B) (x' y'):
  pair (Raw.blk _ s x y) (Raw.blk _ s x' y')=share A B*pair x x'+share B A*pair y y':=by
 rw [pair,pair,pair, ← X.blk_zero s,Raw.dist_blk_sq,Raw.dist_blk_sq,Raw.dist_blk_sq]
 ring
lemma dist_ten_sq (x x':X.pt A) (y y':X.pt B):
  dist ((Device.ten _ x y)) ((Device.ten _ x' y'))^2 =
   dist x x'^2+dist y y'^2+2*cross x x' y y':=by
 unfold cross; ring
lemma norm_ten_sq (x:X.pt A) (y:X.pt B):
  dist 0 ((Device.ten _ x y))^2 =
   dist 0 x^2+dist 0 y^2+2*cross 0 x 0 y:=by
 simpa using dist_ten_sq 0 x 0 y
lemma pair_ten [X.Factor] (x:X.pt A) (y:X.pt B) (x' y'):
  pair ((Device.ten _ x y)) ((Device.ten _ x' y')) =
   pair x x'+pair y y'+vol x*vol y'+vol y*vol x':=by
 rw [pair,pair,pair,norm_ten_sq,norm_ten_sq,dist_ten_sq]
 simp only [Raw.Factor.eq,vol_zero]
 ring
lemma centered_iff [X.Factor] (x:X.pt A):
  Centered x ↔ vol x=0:=by simp [Centered,Raw.Factor.eq]
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.Monoidal
namespace BSD.H2
open CAT
variable {G H K:Rig}
namespace Raw
structure Embedding (X:Raw G) (Y:Raw H)
  (F:G ⥤ H) [F.Additive] [F.Braided] (c:ℝ) where
 pos:0<c
 map {A:G}:X.pt A → Y.pt (F.obj A)
 dist_map {A} (x y:X.pt A):dist (map x) (map y)=c*dist x y
 map_zero (A):map (0:X.pt A)=0
 map_sup {A} (x y:X.pt A):map (x⊔y)=map x⊔map y
 map_inf {A} (x y:X.pt A):map (x⊓y)=map x⊓map y
 map_shift {A} (t) (x:X.pt A):map (shift t x)=shift (c*t) (map x)
 map_act {A B} (e:A ≅ B) (x:X.pt A):map ((Device.act _ e x))=(Device.act _ (F.mapIso e) (map x))
 map_ten {A B} (x:X.pt A) (y:X.pt B):
  map ((Device.ten _ x y))=(Device.act _ (μIso F A B) (((Device.ten _ (map x) (map y)))))
 map_blk {A B C} (s:SumFrame A B C) (x y):map (Raw.blk _ s x y)=(Raw.blk _ (s.image F) (map x) (map y))
namespace Embedding
@[simp] theorem rewrite2167L47p1:BsdAux.TypeOf (@map_zero) := @map_zero
@[simp] theorem rewrite2167L47p2:BsdAux.TypeOf (@map_sup) := @map_sup
@[simp] theorem rewrite2167L47p3:BsdAux.TypeOf (@map_inf) := @map_inf
@[simp] theorem rewrite2167L47p4:BsdAux.TypeOf (@map_shift) := @map_shift
@[simp] theorem rewrite2167L47p5:BsdAux.TypeOf (@map_act) := @map_act
@[simp] theorem rewrite2167L47p6:BsdAux.TypeOf (@map_ten) := @map_ten
@[simp] theorem rewrite2167L47p7:BsdAux.TypeOf (@map_blk) := @map_blk
@[simp] theorem rewrite2167L47p8:BsdAux.TypeOf (@dist_map) := @dist_map
variable {X:Raw G} {Y:Raw H}
 {F:G ⥤ H} [F.Additive] [F.Braided] {c:ℝ}
 (f:X.Embedding Y F c) {A B C:G}
@[simp] theorem norm_map (x:X.pt A):dist 0 (f.map x)=c*dist 0 x:=by
 simpa using f.dist_map 0 x
@[simp] theorem map_inj (x y:X.pt A):f.map x=f.map y ↔ x=y:=by
 rw [← dist_eq_zero,dist_map,mul_eq_zero,or_iff_right f.pos.ne',dist_eq_zero]
@[simp] theorem map_le (x y:X.pt A):f.map x≤f.map y ↔ x≤y:=by
 rw [← sup_eq_right, ← map_sup,map_inj,sup_eq_right]
lemma mono (A:G):Monotone (f.map (A:=A)):=fun _ _ => (map_le ..).mpr
@[simp] theorem vol_map (x:X.pt A):vol (f.map x)=c*vol x:=by
 have h:=congrArg (· ^ 2) (f.dist_map (shift 1 x) 0)
 rw [map_shift,dist_sq_shift,dist_map,map_zero,vol_zero,
  mul_pow c (dist (shift 1 x) 0),dist_sq_shift,vol_zero,mass_eq,mass_eq] at h
 apply mul_left_cancel₀ f.pos.ne'
 linarith only [h]
@[simp] theorem map_proj (s:SumFrame A B C) (z:X.pt C):
  f.map ((Raw.proj _) s z)=(Raw.proj _) (s.image F) (f.map z):=
 (grade_map _ _ _ _ _ f.map_sup f.map_inf (f.map_blk s) z).1.symm
@[simp] theorem map_restr (s:SumFrame A B C) (z:X.pt C):
  f.map ((Raw.restr _) s z)=(Raw.restr _) (s.image F) (f.map z):=
 (grade_map _ _ _ _ _ f.map_sup f.map_inf (f.map_blk s) z).2.symm
@[simp] theorem pair_map (x y:X.pt A):
  pair (f.map x) (f.map y)=c^2*pair x y:=by
 rw [pair,pair,norm_map,norm_map,dist_map]
 ring
@[simp] theorem cross_map (x x':X.pt A) (y y':X.pt B):
  cross (f.map x) (f.map x') (f.map y) (f.map y')=c^2*cross x x' y y':=by
 rw [cross,cross, ← Y.dist_act (μIso F A B), ← map_ten, ← map_ten,dist_map,dist_map,dist_map]
 ring
@[simp] theorem centered_map (x:X.pt A):Centered (f.map x) ↔ Centered x:=by
 rw [Centered, ← f.map_zero A,cross_map,mul_eq_zero,
  or_iff_right (pow_ne_zero _ f.pos.ne')]
 rfl
lemma continuous (A:G):Continuous (f.map (A:=A)):=
 (LipschitzWith.of_dist_le_mul (K:=⟨c,f.pos.le⟩) fun _ _ => (dist_map ..).le).continuous
include f in
lemma factor [Y.Factor]:X.Factor:=by
 constructor
 intro A B x x' y y'
 apply mul_left_cancel₀ (pow_ne_zero 2 f.pos.ne')
 rw [← f.cross_map,Factor.eq]
 simp only [vol_map]; ring
section
variable [X.Geo] [Y.Geo]
@[simp] theorem map_mix (t:ℝ) (x y:X.pt A):
  f.map (mix t x y)=mix t (f.map x) (f.map y):=
 map_mix_of_dist _ c f.dist_map ..
@[simp] theorem map_mid (x y:X.pt A):
  f.map (mid x y)=mid (f.map x) (f.map y):=f.map_mix ..
variable [X.Conical] [Y.Conical]
@[simp] theorem map_scale (t:ℝ) (x:X.pt A):
  f.map (scale t x)=scale t (f.map x):=
 map_scale_of_mix _ (f.map_zero _) f.map_mix ..
@[simp] theorem map_plus (x y:X.pt A):
  f.map (plus x y)=plus (f.map x) (f.map y):=by
 rw [plus,plus,map_scale,map_mid]
end
def refl (X:Raw G):X.Embedding X (𝟭 G) 1 where
 pos:=one_pos
 map x:=x
 dist_map x y:=(one_mul _).symm
 map_zero _:=rfl
 map_sup _ _:=rfl
 map_inf _ _:=rfl
 map_shift t x:=by rw [one_mul]
 map_act _ _:=rfl
 map_ten _ _:=(X.act_refl _).symm
 map_blk _ _ _:=rfl
def trans {Z:Raw K} {D:H ⥤ K} [D.Additive] [D.Braided] {d:ℝ}
  (g:Y.Embedding Z D d) {s:ℝ} (h:s=d*c):
  X.Embedding Z (F ⋙ D) s where
 pos:=h.symm ▸ mul_pos g.pos f.pos
 map x:=g.map (f.map x)
 dist_map x y:=(g.dist_map ..).trans (by rw [dist_map,h,mul_assoc])
 map_zero A:=by rw [map_zero,map_zero]
 map_sup x y:=by rw [map_sup,map_sup]
 map_inf x y:=by rw [map_inf,map_inf]
 map_shift t x:=by rw [map_shift,map_shift,h,mul_assoc]
 map_act e x:=by rw [map_act,map_act]; rfl
 map_ten x y:=by rw [map_ten,map_act,map_ten, ← Device.act_trans]; rfl
 map_blk s x y:=by rw [map_blk,map_blk]; rfl
end Embedding
end Raw
variable {P:Places}
structure HeightSystem.Embedding (S:HeightSystem P G) (T:HeightSystem P H) (c:ℝ) where
 F:G ⥤ H
 [additive:F.Additive]
 [braided:F.Braided]
 cnt_obj (A):cnt (F.obj A)=cnt A
 gen:S.gen.Embedding T.gen F c
 loc (v:P):(S.loc v).Embedding (T.loc v) F c
 map_R (v) {A} (x:S.gen.pt A):(loc v).map (S.R v x)=T.R v (gen.map x)
namespace HeightSystem.Embedding
noncomputable instance projection2167L169p1:BsdAux.TypeOf (@additive) := @additive
noncomputable instance projection2167L169p2:BsdAux.TypeOf (@braided) := @braided
@[simp] theorem rewrite2167L170p1:BsdAux.TypeOf (@cnt_obj) := @cnt_obj
@[simp] theorem rewrite2167L170p2:BsdAux.TypeOf (@map_R) := @map_R
abbrev refl (S:HeightSystem P G):S.Embedding S 1 where
 F:=𝟭 _
 cnt_obj _:=rfl
 gen := .refl _
 loc _ := .refl _
 map_R _ _ _:=rfl
variable {S:HeightSystem P G} {T:HeightSystem P H} {U:HeightSystem P K} {c d s:ℝ}
abbrev trans (f:S.Embedding T c) (g:T.Embedding U d) (h:s=d*c):
  S.Embedding U s where
 F:=f.F ⋙ g.F
 cnt_obj A:=(g.cnt_obj _).trans (f.cnt_obj A)
 gen:=f.gen.trans g.gen h
 loc v:=(f.loc v).trans (g.loc v) h
 map_R v _ x:=(congrArg (g.loc v).map (f.map_R v x)).trans (g.map_R ..)
end HeightSystem.Embedding
namespace Raw
variable (X:Raw H) (F:G ⥤ H) [F.Additive] [F.Braided]
def pull:Raw G where
 toDevice:=X.toDevice.pull F
 zero A:=X.zero (F.obj A)
 lattice A:=X.lattice (F.obj A)
 shifted A:=X.shifted (F.obj A)
 loose A:=X.loose (F.obj A)
 based A:=X.based (F.obj A)
 mass_eq A:=X.mass_eq (F.obj A)
 act_zero e:=X.act_zero (F.mapIso e)
 act_sup e:=X.act_sup (F.mapIso e)
 act_shift e:=X.act_shift (F.mapIso e)
 ten_zero_zero A B:=(congrArg (X.act (μIso F A B)) (X.ten_zero_zero ..)).trans (X.act_zero _)
 sup_ten {A B} x x' y:=(congrArg (X.act (μIso F A B)) (X.sup_ten x x' y)).trans (X.act_sup ..)
 inf_ten {A B} x x' y:=(congrArg (X.act (μIso F A B)) (X.inf_ten x x' y)).trans (act_inf ..)
 shift_ten {A B} t x y:=
  (congrArg (X.act (μIso F A B)) (X.shift_ten t x y)).trans (X.act_shift ..)
 blk s:=X.blk (s.image F)
 proj s:=X.proj (s.image F)
 restr s:=X.restr (s.image F)
 blk_zero s:=X.blk_zero (s.image F)
 blk_sup s:=X.blk_sup (s.image F)
 blk_inf s:=X.blk_inf (s.image F)
 blk_shift s:=X.blk_shift (s.image F)
 dist_blk_sq s x y x' y':=(X.dist_blk_sq (s.image F) x y x' y').trans (by
  rw [share_map F s.gd,share_map F s.gd.symm]
  rfl)
 blk_swap s:=X.blk_swap (s.image F)
 blk_assoc s l r x y z:=by
  rw [SumFrame.image_assoc]
  exact X.blk_assoc ..
 act_mapIso_blk s t e f x y:=by
  change X.act (F.mapIso _) _=_
  rw [← SumFrame.image_mapIso]
  exact X.act_mapIso_blk ..
 blk_ten {A B C D} s x y z:=by
  change X.act (μIso F C D) (X.ten (X.blk (s.image F) x y) z)=_
  erw [X.blk_ten, ← s.right_μIso F D]
  exact X.act_mapIso_blk ..
 shear_id {A} _ s x y h:=by
  change X.act (F.mapIso _) _=_
  rw [SumFrame.map_shearIso,F.map_id]
  exact X.shear_id _ h
 le_upper s:=X.le_upper (s.image F)
 upper_le s:=X.upper_le (s.image F)
 lower_le s:=X.lower_le (s.image F)
 le_lower s:=X.le_lower (s.image F)
def pullEmb:(X.pull F).Embedding X F 1 where
 pos:=one_pos
 map x:=x
 dist_map _ _:=(one_mul _).symm
 map_zero _:=rfl
 map_sup _ _:=rfl
 map_inf _ _:=rfl
 map_shift _ _:=by rw [one_mul]; rfl
 map_act _ _:=rfl
 map_ten _ _:=rfl
 map_blk _ _ _:=rfl
instance [X.Geo]:(X.pull F).Geo where
 complete A:=inferInstanceAs (CompleteSpace (X.pt (F.obj A)))
 cat A:=inferInstanceAs (CAT0 (X.pt (F.obj A)))
instance [X.AllTight]:(X.pull F).AllTight where
 tight A:=inferInstanceAs (Tight (X.pt (F.obj A)))
instance [X.Geo] [X.Conical]:(X.pull F).Conical where
 cone A:=inferInstanceAs (IsCone (X.pt (F.obj A)))
instance [X.Factor]:(X.pull F).Factor:=(X.pullEmb F).factor
end Raw
namespace HeightSystem
variable (S:HeightSystem P H) (F:G ⥤ H) [F.Additive] [F.Braided]
abbrev pull:HeightSystem P G where
 gen:=S.gen.pull F
 loc v:=(S.loc v).pull F
 R v _ x:=S.R v x
 dist_R v _:=S.dist_R v
 norm_R v _:=S.norm_R v
 R_shift v _:=S.R_shift v
 R_act v _ _ e:=S.R_act v (F.mapIso e)
 R_ten v A B _ _:=
  (S.R_act v (μIso F A B) _).trans (congrArg ((S.loc v).act _) (S.R_ten ..))
 R_blk v _ _ _ s:=S.R_blk v (s.image F)
abbrev pullEmb (hc : ∀ A,cnt (F.obj A)=cnt A):(S.pull F).Embedding S 1 where
 F:=F
 cnt_obj:=hc
 gen:=S.gen.pullEmb F
 loc v:=(S.loc v).pullEmb F
 map_R _ _ _:=rfl
end HeightSystem
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Preadditive Limits
namespace BSD.SumFrame
variable {C:Type*} {D:Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
 {A B X:C} (s:SumFrame A B X) (F:C ⥤ D) [F.Additive]
lemma image_fst:(s.image F).fst=F.map s.fst:=rfl
lemma image_snd:(s.image F).snd=F.map s.snd:=rfl
end BSD.SumFrame
namespace BSD.H2
universe u v u' v'
section
variable {C:Type u} [Category.{v} C] [Preadditive C]
variable {D:Type u'} [Category.{v'} D] [Preadditive D]
inductive Copies (A:C):ℕ → C → Type (max u v)
| one:Copies A 1 A
| more {n B E} (b:Copies A n B) (s:SumFrame A B E):Copies A (n+1) E
namespace Copies
variable {A B E:C} {m n:ℕ}
theorem pos (a : Copies A m B) : 0 < m := by cases a <;> simp
@[simp] def image (F:C ⥤ D) [F.Additive] {m B}:
  Copies A m B → Copies (F.obj A) m (F.obj B)
 | one => one
 | more b s => more (image F b) (s.image F)
def ι {m B}:Copies A m B → Fin m → (A ⟶ B)
 | one => fun _ => 𝟙 A
 | more b s => Fin.cases s.inl (fun j => ι b j ≫ s.inr)
def π {m B}:Copies A m B → Fin m → (B ⟶ A)
 | one => fun _ => 𝟙 A
 | more b s => Fin.cases s.fst (fun j => s.snd ≫ π b j)
variable (a:Copies A m B) (s:SumFrame A B E)
@[simp] theorem ι_one (A:C) (i):(one (A:=A)).ι i=𝟙 A:=by rw [ι]
@[simp] theorem π_one (A:C) (i):(one (A:=A)).π i=𝟙 A:=by rw [π]
@[simp] theorem ι_zero:(more a s).ι 0=s.inl:=by simp [ι]
@[simp] theorem π_zero:(more a s).π 0=s.fst:=by simp [π]
@[simp] theorem ι_succ (i):(more a s).ι i.succ=a.ι i ≫ s.inr:=by simp [ι]
@[simp] theorem π_succ (i):(more a s).π i.succ=s.snd ≫ a.π i:=by simp [π]
@[simp]
lemma ι_π (i j):a.ι i ≫ a.π j=if i=j then 𝟙 _ else 0:=by
 induction a with
 | one => simp [Subsingleton.elim i j]
 | more _ _ ih =>
   cases i using Fin.cases <;> cases j using Fin.cases <;> simp [ih,(Fin.succ_ne_zero _).symm]
@[simp] lemma ι_π_assoc (i j)
  {BXZ} (BXw:_ ⟶ BXZ):
  a.ι i ≫ a.π j ≫ BXw=(if i=j then 𝟙 _ else 0) ≫ BXw:=by
 apply BX.Follow.one
 apply ι_π <;> assumption
variable (b:Copies A n E) (M:Matrix (Fin n) (Fin m) ℤ)
def mat:B ⟶ E := ∑ i,a.π i ≫ ∑ j,M j i•b.ι j
lemma ι_mat (i):a.ι i ≫ a.mat b M = ∑ j,M j i•b.ι j:=by
 rw [mat,comp_sum]
 simp [ite_comp]
@[simp]
lemma ι_mat_π (i j):
  a.ι i ≫ a.mat b M ≫ b.π j=M j i•𝟙 _:=by
 rw [← Category.assoc,ι_mat]
 simp [sum_comp,apply_ite]
@[simp] lemma ι_mat_π_assoc (i j)
  {BXZ} (BXw:_ ⟶ BXZ):
  a.ι i ≫ a.mat b M ≫ b.π j ≫ BXw=(M j i•𝟙 _) ≫ BXw:=by
 have bxDiagram:a.ι i ≫ a.mat b M ≫ b.π j=M j i•𝟙 _:=by
  apply ι_mat_π <;> assumption
 simpa only [Category.assoc,Category.id_comp,Category.comp_id] using eq_whisker bxDiagram BXw
@[simp] theorem mat_one (A:C) (M:Matrix (Fin 1) (Fin 1) ℤ):
  one.mat one M=M 0 0•𝟙 A:=by simp [mat]
variable (F:C ⥤ D) [F.Additive]
lemma map_ι (i):F.map (a.ι i)=(a.image F).ι i:=by
 induction a with
 | one => simp
 | more _ _ ih => cases i using Fin.cases <;> simp [ih,SumFrame.image_inl,SumFrame.image_inr]
lemma map_π (i):F.map (a.π i)=(a.image F).π i:=by
 induction a with
 | one => simp
 | more _ _ ih => cases i using Fin.cases <;> simp [ih,SumFrame.image_fst,SumFrame.image_snd]
lemma map_mat:F.map (a.mat b M)=(a.image F).mat (b.image F) M:=by
 simp [mat,F.map_zsmul,map_ι,map_π]
end Copies
end
variable {G:Rig} {X:Raw G} {A B C D:G} {n:ℕ}
namespace Copies
variable (a:Copies A n B)
include a in
lemma gd:Gd A B:=by
 cases a with
 | one => exact .refl _
 | more _ s => exact s.gd₁
include a in
lemma cnt_eq:cnt B=n*cnt A:=by
 induction a with
 | one => simp
 | more _ s ih => rw [s.cnt_eq,ih,add_mul,one_mul,add_comm]
include a in
lemma wt_eq:wt B=n*wt A:=by
 simp [wt,a.cnt_eq]
lemma exists_of_pos (A:G) (hn:0<n) : ∃ B,Nonempty (Copies A n B):=by
 induction n with
 | zero => simp at hn
 | succ n ih =>
   by_cases h:n=0
   · subst n
     exact ⟨_,⟨one⟩⟩
   obtain ⟨_,⟨a⟩⟩:=ih (Nat.pos_of_ne_zero h)
   obtain ⟨_,⟨s⟩⟩:=a.gd.sum
   exact ⟨_,⟨more a s⟩⟩
@[simp] def rep {n B}:Copies A n B → X.pt A → X.pt B
 | one,x => x
 | more b s,x => (Raw.blk _ s x (rep b x))
variable (x y:X.pt A)
@[simp] theorem rep_zero:a.rep (0:X.pt A)=0:=by induction a <;> simp_all
@[simp] theorem rep_shift (t):a.rep (shift t x)=shift t (a.rep x):=by
 induction a <;> simp_all [Raw.blk_shift]
@[simp] theorem vol_rep:vol (a.rep x)=vol x:=by
 induction a <;> simp_all [← add_mul]
@[simp] theorem rep_sup:a.rep (x⊔y)=a.rep x⊔a.rep y:=by
 induction a <;> simp_all [Raw.blk_sup]
@[simp] theorem rep_inf:a.rep (x⊓y)=a.rep x⊓a.rep y:=by
 induction a <;> simp_all [Raw.blk_inf]
@[simp] theorem dist_rep:dist (a.rep x) (a.rep y)=dist x y:=by
 induction a with
 | one => simp
 | more _ _ ih =>
   apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
   simp [Raw.dist_blk_sq,ih, ← add_mul]
@[simp] theorem rep_inj:a.rep x=a.rep y ↔ x=y:=by
 rw [← dist_eq_zero,dist_rep,dist_eq_zero]
@[simp] theorem rep_le:a.rep x≤a.rep y ↔ x≤y:=by
 rw [← sup_eq_right, ← rep_sup,rep_inj,sup_eq_right]
end Copies
structure Law where
 a:ℕ
 b:ℕ
 m:ℕ
 M:Fin m → Matrix (Fin b) (Fin a) ℤ
 W:Matrix (Fin b) (Fin a) ℤ
 k:ℝ
 c:ℝ
namespace Law
section
variable {α:Type*} [SemilatticeSup α]
@[simp] def stack (u:α):{n:ℕ} → (Fin n → α) → α
 | 0,_ => u
 | _+1,f => f 0⊔stack u (fun i => f i.succ)
lemma stack_le (u:α) (f:Fin n → α) (t:α):
  stack u f≤t ↔ u≤t ∧ ∀ i,f i≤t:=by
 induction n with
 | zero => simp
 | succ n ih => rw [stack,sup_le_iff,ih,Fin.forall_fin_succ,and_left_comm]
end
def img {a b:ℕ} (p:Copies A a B) (q:Copies A b C) (s:SumFrame B C D)
  (x:X.pt A) (z:X.pt B) (M:Matrix (Fin b) (Fin a) ℤ):X.pt C:=
 (Raw.proj _) s.swap ((Device.act _ (s.shearIso (p.mat q M)) ((Raw.blk _ s z (q.rep x)))))
variable (L:Law) (p:Copies A L.a B) (q:Copies A L.b C) (s:SumFrame B C D)
 (x:X.pt A) (z:X.pt B) (v:ℝ)
def den:X.pt C:=stack (q.rep x) (fun i => img p q s x z (L.M i))
def num:X.pt C:=den L p q s x z⊔shift (-L.k*v) (img p q s x z L.W)
lemma den_le (t:X.pt C):
  L.den p q s x z≤t ↔ q.rep x≤t ∧ ∀ i,img p q s x z (L.M i)≤t:=
 stack_le ..
def Holds:Prop:=
 p.rep x ≤ z → z ≤ shift v (p.rep x) →
  (vol (L.num p q s x z v)-vol (L.den p q s x z))*L.b≤L.c*v
end Law
def Raw.Obeys (X:Raw G) (L:Law):Prop:=
 ∀ ⦃A B C D:G⦄ (p:Copies A L.a B) (q:Copies A L.b C) (s:SumFrame B C D)
  (x:X.pt A) (z:X.pt B) {v:ℝ},0<v → L.Holds p q s x z v
variable {I:Type*} {H:I → Rig} {Y : ∀ i,Raw (H i)}
structure SpanLaws (X:Raw G) (Y : ∀ i,Raw (H i)) where
 F (i:I):G ⥤ H i
 [additive (i):(F i).Additive]
 r:I → ℝ
 pos i:0<r i
 good:I → Prop
 rel {A:G}:X.pt A → (∀ i,(Y i).pt ((F i).obj A)) → Prop
 sup {A:G} {x y:X.pt A} {a b}:
  rel x a → rel y b → rel (x⊔y) (fun i => a i⊔b i)
 inf {A:G} {x y:X.pt A} {a b}:
  rel x a → rel y b → rel (x⊓y) (fun i => a i⊓b i)
 move {A:G} (t) {x:X.pt A} {a}:
  rel x a → rel (shift t x) (fun i => shift (r i*t) (a i))
 act {A B:G} (e:A ≅ B) {x:X.pt A} {a}:
  rel x a → rel ((Device.act _ e x)) (fun i => (Device.act _ ((F i).mapIso e) (a i)))
 blk {A B C:G} (s:SumFrame A B C) {x:X.pt A} {y:X.pt B} {a b}:
  rel x a → rel y b → rel (Raw.blk _ s x y) (fun i => (Raw.blk _ ((s.image (F i))) (a i) (b i)))
 proj {A B C:G} (s:SumFrame A B C) {z:X.pt C} {a}:
  rel z a → rel ((Raw.proj _) s z) (fun i => (Raw.proj _) (s.image (F i)) (a i))
 gap {A:G} {x y:X.pt A} {a b} {t}:
  rel x a → rel y b → (∀ i,good i → vol (a i)-vol (b i)≤r i*t) →
   vol x-vol y≤t
namespace SpanLaws
noncomputable instance projection2169L300p1:BsdAux.TypeOf (@additive) := @additive
open Law
variable (T:SpanLaws X Y)
lemma rep (p:Copies A n B) {x:X.pt A} {a} (h:T.rel x a):
  T.rel (p.rep x) (fun i => (p.image (T.F i)).rep (a i)):=by
 induction p with
 | one => simpa using h
 | more _ s ih => simpa using T.blk s h ih
lemma stack_rel {x:X.pt A} {a} (h:T.rel x a) (y:Fin n → X.pt A)
  {b : ∀ i,Fin n → (Y i).pt ((T.F i).obj A)} (hy : ∀ j,T.rel (y j) (fun i => b i j)):
  T.rel (stack x y) (fun i => stack (a i) (b i)):=by
 induction n with
 | zero => simpa using h
 | succ n ih =>
   simp only [stack]
   exact T.sup (hy 0) (ih _ fun j => hy j.succ)
lemma holds (L:Law) (h : ∀ i,T.good i → (Y i).Obeys L)
  (p:Copies A L.a B) (q:Copies A L.b C) (s:SumFrame B C D)
  {x:X.pt A} {z:X.pt B} (hx : ∃ a,T.rel x a) (hz : ∃ b,T.rel z b)
  {v:ℝ} (hv:0<v):
  L.Holds p q s x z v:=by
 intro hz₁ hz₂
 obtain ⟨a,ha⟩:=hx
 let p':=fun i => p.image (T.F i)
 let q':=fun i => q.image (T.F i)
 let s':=fun i => s.image (T.F i)
 let v':=fun i => T.r i*v
 have hv' (i):0<v' i:=mul_pos (T.pos i) hv
 obtain ⟨b,hb,hl,hr⟩ : ∃ b,T.rel z b∧(∀ i,(p' i).rep (a i)≤b i) ∧
   ∀ i, b i ≤ shift (v' i) ((p' i).rep (a i)) := by
  obtain ⟨b,hb⟩:=hz
  have t:=T.rep p ha
  have h':=T.sup t (T.inf hb (T.move v t))
  rw [inf_of_le_left hz₂,sup_of_le_right hz₁] at h'
  refine ⟨_,h',fun _ => le_sup_left,fun i => sup_le ?_ inf_le_right⟩
  simpa using shift_mono (hv' i).le (le_refl ((p' i).rep (a i)))
 have hi (M):T.rel (img p q s x z M)
   (fun i => img (p' i) (q' i) (s' i) (a i) (b i) M):=by
  have:=T.proj s.swap (T.act (s.shearIso (p.mat q M)) (T.blk s hb (T.rep q ha)))
  simp only [SumFrame.map_shearIso,Copies.map_mat] at this
  exact this
 have hd:T.rel (L.den p q s x z)
   (fun i => L.den (p' i) (q' i) (s' i) (a i) (b i)):=
  T.stack_rel (T.rep q ha) _ fun j => hi (L.M j)
 have hn:T.rel (L.num p q s x z v)
   (fun i => L.num (p' i) (q' i) (s' i) (a i) (b i) (v' i)):=by
  simp only [num,v',mul_left_comm (-L.k) (T.r _)]
  exact T.sup hd (T.move _ (hi L.W))
 have hbpos:0<(L.b:ℝ):=Nat.cast_pos.mpr q.pos
 apply (le_div_iff₀ hbpos).mp
 apply T.gap hn hd
 intro i hi
 rw [← mul_div_assoc,mul_left_comm,le_div_iff₀ hbpos]
 exact h i hi (p' i) (q' i) (s' i) (a i) (b i) (hv' i) (hl i) (hr i)
lemma obeys (L:Law) (h : ∀ i,T.good i → (Y i).Obeys L)
  (hex : ∀ {A:G} (x:X.pt A), ∃ a,T.rel x a):
  X.Obeys L:=
 fun _ _ _ _ p q s x z => T.holds L h p q s (hex x) (hex z)
end SpanLaws
lemma Raw.obeys_of_map {H:Rig} {Y:Raw H} {L:Law} (h:Y.Obeys L)
  (F:G ⥤ H) [F.Additive] (f : ∀ {A:G},X.pt A → Y.pt (F.obj A)) {c:ℝ} (hc:0<c)
  (hSup : ∀ {A:G} (x y:X.pt A),f (x⊔y)=f x⊔f y)
  (hInf : ∀ {A:G} (x y:X.pt A),f (x⊓y)=f x⊓f y)
  (hMove : ∀ {A:G} t (x:X.pt A),f (shift t x)=shift (c*t) (f x))
  (hAct : ∀ {A B:G} (e:A ≅ B) (x:X.pt A),f ((Device.act _ e x))=(Device.act _ (F.mapIso e) (f x)))
  (hBlk : ∀ {A B C:G} (s:SumFrame A B C) (x y),f (Raw.blk _ s x y)=(Raw.blk _ (s.image F) (f x) (f y)))
  (hGap : ∀ {A:G} (x y:X.pt A),vol (f x)-vol (f y)=c*(vol x-vol y)):
  X.Obeys L:=by
 let T:SpanLaws X (fun _:Unit => Y):={
  F:=fun _ => F
  r:=fun _ => c
  pos:=fun _ => hc
  good:=fun _ => True
  rel:=fun x a => f x=a ()
  sup:=fun ha hb => by rw [hSup,ha,hb]
  inf:=fun ha hb => by rw [hInf,ha,hb]
  move:=fun _ _ _ h => by rw [hMove,h]
  act:=fun _ _ _ h => by rw [hAct,h]
  blk:=fun _ _ _ _ _ h g => by rw [hBlk,h,g]
  proj:=fun {_ _ _} s {z _} h => by
   beta_reduce
   rw [← h]
   exact (Raw.grade_map _ _ _ _ _ hSup hInf (hBlk s) z).1.symm
  gap:=fun {A x y _ _ _} h g ht =>
   le_of_mul_le_mul_left (by rw [← hGap,h,g]; exact ht () trivial) hc
 }
 exact T.obeys L (fun _ _ => h) (fun x => ⟨fun _ => f x,rfl⟩)
lemma Raw.Embedding.obeys {H:Rig} {Y:Raw H} {F:G ⥤ H} [F.Additive] [F.Braided]
  {c:ℝ} (f:X.Embedding Y F c) {L:Law} (h:Y.Obeys L):
  X.Obeys L:=
 Raw.obeys_of_map h F f.map f.pos f.map_sup f.map_inf f.map_shift f.map_act f.map_blk
  (by intros; simp [mul_sub])
end BSD.H2
end CurveBSD
end
section
private noncomputable abbrev regionClosure {α:Type*} [TopologicalSpace α] (s:Set α):=closure s
open CategoryTheory
open Filter
namespace CurveBSD
open CategoryTheory MonoidalCategory Filter Filter Topology
namespace BSD.H2
open CAT
variable {G H:Rig} {X:Raw G}
namespace Raw
namespace Embedding
variable {A:G}
variable {Y:Raw H} {F:G ⥤ H} [F.Additive] [F.Braided] {c:ℝ} (f:X.Embedding Y F c)
@[simp] theorem map_crop (x:X.pt A) (r:ℝ) (y:X.pt A):
  f.map (crop x r y)=crop (f.map x) (c*r) (f.map y):=by simp [crop]
@[simp] theorem bound_map (x y:X.pt A):Bound (f.map x) (f.map y) ↔ Bound x y:=by
 constructor
 · rintro ⟨r,h,l,u⟩
   refine ⟨r/c,div_nonneg h f.pos.le,(f.map_le ..).mp ?_,(f.map_le ..).mp ?_⟩
   · rwa [map_shift,mul_neg,mul_div_cancel₀ _ f.pos.ne']
   · rwa [map_shift,mul_div_cancel₀ _ f.pos.ne']
 · rintro ⟨r,h,l,u⟩
   exact ⟨c*r,mul_nonneg f.pos.le h,by simpa using f.mono A l,by simpa using f.mono A u⟩
@[simp] theorem near_map (x y:X.pt A):Near (f.map x) (f.map y) ↔ Near x y:=by
 constructor
 · intro h
   have h':=tendsto_iff_dist_tendsto_zero.mp (h.tendsto_crop.comp
    (tendsto_id.const_mul_atTop f.pos))
   simp only [Function.comp_def,id, ← map_crop,dist_map] at h'
   rw [near_iff_tendsto_crop,tendsto_iff_dist_tendsto_zero]
   simpa [mul_assoc,f.pos.ne'] using h'.const_mul (c⁻¹)
 · exact Near.map_of_bound f.map (f.continuous A) fun _ _ => (f.bound_map ..).mpr
include f in
lemma allTight [Y.AllTight]:X.AllTight:=
 ⟨fun _ => ⟨fun _ _ => (f.near_map ..).mp (near _ _)⟩⟩
end Embedding
structure Region (X:Raw G) where
 set (A:G):Set (X.pt A)
 zero_mem (A):0∈set A
 sup_mem {A x y}:x∈set A → y∈set A → x⊔y∈set A
 inf_mem {A x y}:x∈set A → y∈set A → x⊓y∈set A
 shift_mem {A} (t) {x}:x∈set A → shift t x∈set A
 act_mem {A B} (e:A ≅ B) {x}:x∈set A → (Device.act _ e x)∈set B
 ten_mem {A B x y}:x∈set A → y∈set B → (Device.ten _ x y)∈set (A ⊗ B)
 blk_mem {A B C} (s:SumFrame A B C) {x y}:
  x∈set A → y∈set B → (Raw.blk _ s x y)∈set C
 proj_mem {A B C} (s:SumFrame A B C) {z}:z∈set C → (Raw.proj _) s z∈set A
 restr_mem {A B C} (s:SumFrame A B C) {z}:z∈set C → (Raw.restr _) s z∈set B
variable {A B C:G}
namespace Region
variable (p:X.Region)
section Construction
local instance (A:G):Zero (p.set A):=⟨⟨0,p.zero_mem A⟩⟩
local instance (A:G):Lattice (p.set A):=Subtype.lattice
 (fun _ _ => p.sup_mem) (fun _ _ => p.inf_mem)
local instance (A:G):Shifted (p.set A) where
 mass:=mass (X.pt A)
 vol x:=vol x.1
 shift t x:=⟨_,p.shift_mem t x.2⟩
 mass_nonneg:=mass_nonneg
 vol_mono _ _ := @vol_mono (X.pt A) _ _ _ _
 vol_modular x y:=vol_modular x.1 y.1
 shift_zero x:=Subtype.ext (shift_zero x.1)
 shift_shift s t x:=Subtype.ext (shift_shift s t x.1)
 vol_shift t x:=vol_shift t x.1
 shift_mono {_ _ x y} h:=shift_mono (x:=x.1) (y:=y.1) h
local instance (A:G):Loose (p.set A) where
 dist_sq_sort x y z w:=dist_sq_sort x.1 y.1 z.1 w.1
 dist_sq_shift t x y:=dist_sq_shift t x.1 y.1
local instance (A:G):Based (p.set A):=⟨(vol_zero (X:=X.pt A))⟩
def raw:Raw G where
 pt A:=p.set A
 act e x:=⟨_,p.act_mem e x.2⟩
 ten x y:=⟨_,p.ten_mem x.2 y.2⟩
 blk s x y:=⟨_,p.blk_mem s x.2 y.2⟩
 proj s z:=⟨_,p.proj_mem s z.2⟩
 restr s z:=⟨_,p.restr_mem s z.2⟩
 act_refl x:=Subtype.ext (X.act_refl x.1)
 act_trans e f x:=Subtype.ext (X.act_trans e f x.1)
 dist_act e x y:=X.dist_act e x.1 y.1
 dist_ten_left x y z:=X.dist_ten_left x.1 y.1 z.1
 dist_ten_right x y z:=X.dist_ten_right x.1 y.1 z.1
 act_tensor e f x y:=Subtype.ext (X.act_tensor e f x.1 y.1)
 act_assoc x y z:=Subtype.ext (X.act_assoc x.1 y.1 z.1)
 act_braid x y:=Subtype.ext (X.act_braid x.1 y.1)
 mass_eq A:=X.mass_eq A
 act_zero e:=Subtype.ext (X.act_zero e)
 act_sup e x y:=Subtype.ext (X.act_sup e x.1 y.1)
 act_shift e t x:=Subtype.ext (X.act_shift e t x.1)
 ten_zero_zero A B:=Subtype.ext (X.ten_zero_zero A B)
 sup_ten x y z:=Subtype.ext (X.sup_ten x.1 y.1 z.1)
 inf_ten x y z:=Subtype.ext (X.inf_ten x.1 y.1 z.1)
 shift_ten t x y:=Subtype.ext (X.shift_ten t x.1 y.1)
 blk_zero s:=Subtype.ext (X.blk_zero s)
 blk_sup s x y z w:=Subtype.ext (X.blk_sup s x.1 y.1 z.1 w.1)
 blk_inf s x y z w:=Subtype.ext (X.blk_inf s x.1 y.1 z.1 w.1)
 blk_shift s t x y:=Subtype.ext (X.blk_shift s t x.1 y.1)
 dist_blk_sq s x y z w:=X.dist_blk_sq s x.1 y.1 z.1 w.1
 blk_swap s x y:=Subtype.ext (X.blk_swap s x.1 y.1)
 blk_assoc s l r x y z:=Subtype.ext (X.blk_assoc s l r x.1 y.1 z.1)
 act_mapIso_blk s t e f x y:=Subtype.ext (X.act_mapIso_blk s t e f x.1 y.1)
 blk_ten s x y z:=Subtype.ext (X.blk_ten s x.1 y.1 z.1)
 shear_id s x y h:=Subtype.ext (X.shear_id s (x:=x.1) (y:=y.1) h)
 le_upper s z:=X.le_upper s z.1
 upper_le s z x:=X.upper_le s z.1 x.1
 lower_le s z:=X.lower_le s z.1
 le_lower s z y:=X.le_lower s z.1 y.1
end Construction
def emb:p.raw.Embedding X (𝟭 G) 1 where
 pos:=one_pos
 map x:=x.1
 dist_map _ _:=(one_mul _).symm
 map_zero _:=rfl
 map_sup _ _:=rfl
 map_inf _ _:=rfl
 map_shift t _:=by rw [one_mul]; rfl
 map_act _ _:=rfl
 map_ten _ _:=(X.act_refl _).symm
 map_blk _ _ _:=rfl
instance [X.AllTight]:p.raw.AllTight:=p.emb.allTight
instance [X.Factor]:p.raw.Factor:=p.emb.factor
lemma geo [X.Geo] (hc : ∀ A,IsClosed (p.set A))
  (hm : ∀ A,MixClosed (p.set A)):p.raw.Geo where
 complete A:=(hc A).completeSpace_coe
 cat A:=inferInstanceAs (CAT0 (p.set A))
lemma conical [X.Geo] [X.Conical] [p.raw.Geo]
  (h : ∀ {A} t,Set.MapsTo (scale t) (p.set A) (p.set A)):p.raw.Conical where
 cone A:=by
  constructor
  refine ⟨fun t x => ⟨_,h t x.2⟩, ?_⟩
  exact
   { zero:=fun x => Subtype.ext (scale_zero x.1)
     one:=fun x => Subtype.ext (scale_one x.1)
     ray:=fun x _ _ hs ht => ray_scale x.1 hs ht
     dist_eq:=fun ht x y => dist_scale_scale ht x.1 y.1 }
variable {p}
@[simp] theorem val_zero (p:X.Region) (A:G):(0:p.raw.pt A).1=0:=rfl
@[simp] theorem val_sup (x y:p.raw.pt A):(x⊔y).1=x.1⊔y.1:=rfl
@[simp] theorem val_inf (x y:p.raw.pt A):(x⊓y).1=x.1⊓y.1:=rfl
@[simp] theorem val_shift (t) (x:p.raw.pt A):(shift t x).1=shift t x.1:=rfl
@[simp] theorem val_act (e:A ≅ B) (x:p.raw.pt A):((Device.act _ e x)).1=(Device.act _ e x.1):=rfl
@[simp] theorem val_ten (x:p.raw.pt A) (y:p.raw.pt B):
  ((Device.ten _ x y)).1=(Device.ten _ x.1 y.1):=rfl
@[simp] theorem val_blk (s:SumFrame A B C) (x:p.raw.pt A) (y:p.raw.pt B):
  ((Raw.blk _ s x y)).1=(Raw.blk _ s x.1 y.1):=rfl
@[simp] theorem val_proj (s:SumFrame A B C) (z:p.raw.pt C):
  ((Raw.proj _) s z).1=(Raw.proj _) s z.1:=rfl
@[simp] theorem val_restr (s:SumFrame A B C) (z:p.raw.pt C):
  ((Raw.restr _) s z).1=(Raw.restr _) s z.1:=rfl
lemma near_val (x y:p.raw.pt A):Near x.1 y.1 ↔ Near x y:=
 p.emb.near_map ..
section
variable [X.Geo] [p.raw.Geo]
@[simp] theorem val_mix (t) (x y:p.raw.pt A):(mix t x y).1=mix t x.1 y.1:=
 p.emb.map_mix ..
@[simp] theorem val_mid (x y:p.raw.pt A):(mid x y).1=mid x.1 y.1:=
 p.emb.map_mid ..
variable [X.Conical] [p.raw.Conical]
@[simp] theorem val_scale (t) (x:p.raw.pt A):(scale t x).1=scale t x.1:=
 p.emb.map_scale ..
@[simp] theorem val_plus (x y:p.raw.pt A):(plus x y).1=plus x.1 y.1:=
 p.emb.map_plus ..
end
variable (p)
def closure:X.Region where
 set A:=regionClosure (p.set A)
 zero_mem A:=subset_closure (p.zero_mem A)
 sup_mem hx hy:=map_mem_closure₂ continuous_sup hx hy fun _ h _ => p.sup_mem h
 inf_mem hx hy:=map_mem_closure₂ continuous_inf hx hy fun _ h _ => p.inf_mem h
 shift_mem t _ h:=map_mem_closure (Continuous.h2Shift continuous_id' (continuous_const (y:=t))) h fun _ => p.shift_mem t
 act_mem e _ h:=map_mem_closure (X.continuous_act e) h fun _ => p.act_mem e
 ten_mem hx hy:=map_mem_closure₂ (X.continuous_ten ..) hx hy fun _ h _ => p.ten_mem h
 blk_mem s _ _ hx hy:=
  map_mem_closure₂ (X.continuous_blk s) hx hy fun _ h _ => p.blk_mem s h
 proj_mem s _ h:=map_mem_closure (X.continuous_proj s) h fun _ => p.proj_mem s
 restr_mem s _ h:=map_mem_closure (X.continuous_restr s) h fun _ => p.restr_mem s
end Region
lemma geo_of_allTight (X:Raw G) [X.AllTight]
  (hc : ∀ A,CompleteSpace (X.pt A)):X.Geo:=
 ⟨hc,fun _ => cat0⟩
variable {x x':X.pt A} {y y':X.pt B} {z z':X.pt C}
lemma bound_blk (s:SumFrame A B C) (hx:Bound x x') (hy:Bound y y'):
  Bound (Raw.blk _ s x y) (Raw.blk _ s x' y'):=by
 obtain ⟨r,h,k⟩:=(hx.eventually.and hy.eventually).exists
 apply Bound.of_window (a := -r) (b:=r)
 · rw [← blk_shift]; exact blk_mono s h.1 k.1
 · rw [← blk_shift]; exact blk_mono s h.2 k.2
lemma near_act (e:A ≅ B) (hx:Near x x'):
  Near ((Device.act _ e x)) ((Device.act _ e x')):=
 hx.map _ (X.continuous_act e) (X.act_mono e) (X.act_shift e)
lemma near_ten (hx:Near x x') (hy:Near y y'):
  Near ((Device.ten _ x y)) ((Device.ten _ x' y')):=
 (hx.map _ (Device.isometry_ten_right A y).continuous
  (fun _ _ h => ten_mono h le_rfl) (fun _ _ => X.shift_ten ..)).trans
  (hy.map _ (Device.isometry_ten_left x' B).continuous
   (fun _ _ h => ten_mono le_rfl h) (ten_shift x'))
lemma near_blk (s:SumFrame A B C) (hx:Near x x') (hy:Near y y'):
  Near (Raw.blk _ s x y) (Raw.blk _ s x' y'):=
 map_mem_closure₂ (X.continuous_blk s) hx hy fun _ h _ => bound_blk s h
lemma near_proj (s:SumFrame A B C) (hz:Near z z'):
  Near ((Raw.proj _) s z) ((Raw.proj _) s z'):=
 hz.map _ (X.continuous_proj s) (X.proj_mono s) (proj_shift s)
lemma near_restr (s:SumFrame A B C) (hz:Near z z'):
  Near ((Raw.restr _) s z) ((Raw.restr _) s z'):=
 hz.map _ (X.continuous_restr s) (X.restr_mono s) (restr_shift s)
lemma near_scale [X.Geo] [X.Conical] (t) (hx:Near x x'):
  Near (scale t x) (scale t x'):=by
 rcases le_total t 0 with ht | ht
 · simp [scale_nonpos ht,Near.refl]
 apply hx.map_of_bound _ (Continuous.catScale (continuous_const (y:=t)) continuous_id')
 rintro u v ⟨r, -, l,h⟩
 exact Bound.of_window ((scale_shift ht ..).symm.le.trans (scale_mono t l))
  ((scale_mono t h).trans (scale_shift ht ..).le)
def tightRegion (X:Raw G):X.Region where
 set _:={x | Near 0 x}
 zero_mem _:=Near.refl _
 sup_mem:=Near.sup
 inf_mem:=Near.inf
 shift_mem t _ h:=Near.shift_right h t
 act_mem e _ h:=by simpa using near_act e h
 ten_mem h k:=by simpa using near_ten h k
 blk_mem s _ _ h k:=by simpa using near_blk s h k
 proj_mem s _ h:=by simpa using near_proj s h
 restr_mem s _ h:=by simpa using near_restr s h
abbrev tightPart (X:Raw G):Raw G:=X.tightRegion.raw
instance:X.tightPart.AllTight where
 tight _:=Tight.of_point 0 fun y => (Region.near_val 0 y).mp y.2
instance [∀ A,CompleteSpace (X.pt A)]:X.tightPart.Geo:=
 geo_of_allTight _ fun _ => (isClosed_near_right _).completeSpace_coe
instance [X.Geo] [X.Conical]:X.tightPart.Conical:=
 X.tightRegion.conical fun t _ h => show Near 0 _ by simpa using near_scale t h
end Raw
namespace HeightSystem
variable {P:Places} (S:HeightSystem P G) (p:S.gen.Region) [p.raw.Geo] [p.raw.Conical]
abbrev cut:HeightSystem P G where
 gen:=p.raw
 loc:=S.loc
 R v _ x:=S.R v x.1
 dist_R v _ x y:=S.dist_R v x.1 y.1
 norm_R v _ x:=S.norm_R v x.1
 R_shift v _ t x:=S.R_shift v t x.1
 R_act v _ _ e x:=S.R_act v e x.1
 R_ten v _ _ x y:=S.R_ten v x.1 y.1
 R_blk v _ _ _ s x y:=S.R_blk v s x.1 y.1
abbrev cutEmb:(S.cut p).Embedding S 1 where
 F:=𝟭 _
 cnt_obj _:=rfl
 gen:=p.emb
 loc _:=Raw.Embedding.refl _
 map_R _ _ _:=rfl
end HeightSystem
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
namespace BSD.H2
open CAT
variable {G:Rig} {X:Raw G} {A B C D:G}
lemma cross_comm (x x':X.pt A) (y y':X.pt B):
  cross x x' y y'=cross y y' x x':=by
 rw [cross,cross, ← X.dist_act (β_ A B),Device.act_braid,Device.act_braid]
 ring
lemma cross_symm (x x':X.pt A) (y y':X.pt B):
  cross x' x y' y=cross x x' y y':=by
 rw [cross,cross,dist_comm,dist_comm x' x,dist_comm y' y]
@[simp] theorem cross_self_left (x:X.pt A) (y y':X.pt B):
  cross x x y y'=0:=by simp [cross]
@[simp] theorem cross_self_right (x x':X.pt A) (y:X.pt B):
  cross x x' y y=0:=by simp [cross]
@[simp] theorem cross_act_left (e:A ≅ C) (x x':X.pt A) (y y':X.pt B):
  cross ((BSD.H2.Device.act _ e x)) ((BSD.H2.Device.act _ e x')) y y'=cross x x' y y':=by
 rw [cross,cross, ← Device.act_whiskerRight, ← Device.act_whiskerRight,
  Device.dist_act,Device.dist_act]
@[simp] theorem cross_act_right (x x':X.pt A) (e:B ≅ C) (y y':X.pt B):
  cross x x' ((BSD.H2.Device.act _ e y)) ((BSD.H2.Device.act _ e y'))=cross x x' y y':=by
 rw [cross_comm,cross_act_left,cross_comm]
end H2
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.H2
open CAT
variable {G:Rig} {X:Raw G} {A B C D:G}
lemma Continuous.hCross {I:Type*} [TopologicalSpace I]
  {x x':I → X.pt A} {y y':I → X.pt B}
  (hx:Continuous x) (hx':Continuous x') (hy:Continuous y) (hy':Continuous y'):
  Continuous (fun i => cross (x i) (x' i) (y i) (y' i)):=by
 have t:=X.continuous_ten A B
 have d:=(t.comp (hx.prodMk hy)).dist (t.comp (hx'.prodMk hy'))
 exact (((d.pow 2).sub ((hx.dist hx').pow 2)).sub ((hy.dist hy').pow 2)).div_const 2
end
namespace BSD
namespace H2
open CAT
variable {G:Rig} {X:Raw G} {A B C D:G}
lemma cross_shift (x x':X.pt A) (t:ℝ) (y y':X.pt B):
  cross x (shift t x') y y'=cross x x' y y'+t*(vol y'-vol y):=by
 rw [cross_symm,cross_symm x' x,cross,cross,Raw.shift_ten,
  dist_sq_shift,dist_sq_shift,Raw.vol_ten,Raw.vol_ten,Raw.mass_eq,Raw.mass_eq]
 ring
lemma cross_blk_left (s:SumFrame A B C) (x:X.pt A) (y:X.pt B) (x' y')
  (z z':X.pt D):
  cross (BSD.H2.Raw.blk _ s x y) (BSD.H2.Raw.blk _ s x' y') z z' =
   share A B*cross x x' z z'+share B A*cross y y' z z':=by
 rw [cross,cross,cross,Raw.blk_ten,Raw.blk_ten,Raw.dist_blk_sq,Raw.dist_blk_sq,
  share_tensor_right,share_tensor_right]
 linarith only [congrArg (· * dist z z'^2) (add_share A B)]
lemma cross_nonneg {x x':X.pt A} {y y':X.pt B} (hx:x≤x') (hy:y≤y'):
  0≤cross x x' y y':=by
 have h:=dist_sq_sort ((BSD.H2.Device.ten _ x y)) ((BSD.H2.Device.ten _ x y')) ((BSD.H2.Device.ten _ x' y')) ((BSD.H2.Device.ten _ x y'))
 have h₁:(BSD.H2.Device.ten _ x y)≤(BSD.H2.Device.ten _ x y'):=Raw.ten_mono le_rfl hy
 have h₂:(BSD.H2.Device.ten _ x y')≤(BSD.H2.Device.ten _ x' y'):=Raw.ten_mono hx le_rfl
 rw [inf_eq_left.mpr h₁,inf_eq_right.mpr h₂,sup_eq_right.mpr h₁,sup_eq_left.mpr h₂,
  Device.dist_ten_left,Device.dist_ten_right,dist_self,dist_ten_sq] at h
 linarith only [h]
variable [X.Geo]
lemma cross_flip_right (x x':X.pt A) (y y':X.pt B):
  cross x x' y' y = -cross x x' y y':=by
 rw [cross,cross,dist_comm y' y]
 linarith only [Raw.diagonals x x' y y']
lemma cross_flip_left (x x':X.pt A) (y y':X.pt B):
  cross x' x y y' = -cross x x' y y':=by
 rw [cross_symm,cross_flip_right]
private def residue (x x':X.pt A) (y y':X.pt B) (z z':X.pt C):ℝ:=
 cross ((BSD.H2.Device.ten _ x y)) ((BSD.H2.Device.ten _ x' y')) z z'-cross x x' z z'-cross y y' z z'
omit [X.Geo] in
private lemma residue_cycle (x x':X.pt A) (y y':X.pt B) (z z':X.pt C):
  residue x x' y y' z z'=residue y y' z z' x x':=by
 have h:=dist_ten_sq ((BSD.H2.Device.ten _ x y)) ((BSD.H2.Device.ten _ x' y')) z z'
 rw [← X.dist_act (α_ _ _ _),Device.act_assoc,Device.act_assoc,dist_ten_sq,
  dist_ten_sq y,dist_ten_sq x] at h
 rw [residue,residue,cross_comm x,cross_comm ((BSD.H2.Device.ten _ y z)),cross_comm y y' x]
 linarith only [h]
private lemma residue_anti (x x':X.pt A) (y y':X.pt B) (z z':X.pt C):
  residue x x' y y' z z' = -residue y y' z z' x' x:=by
 rw [residue_cycle,residue,residue]
 simp only [cross_flip_right _ _ x x']
 ring
lemma cross_ten_left (x:X.pt A) (y:X.pt B) (x' y') (z z':X.pt C):
  cross ((BSD.H2.Device.ten _ x y)) ((BSD.H2.Device.ten _ x' y')) z z'=cross x x' z z'+cross y y' z z':=by
 have h:residue x x' y y' z z'=residue x' x y' y z' z:=by
  rw [residue,residue,cross_symm,cross_symm x' x z' z,cross_symm y' y z' z]
 rw [residue_anti x' x,residue_anti y' y,residue_anti z' z,residue] at h
 linarith only [h]
lemma cross_ten_right (x x':X.pt A) (y:X.pt B) (z:X.pt C) (y' z'):
  cross x x' ((BSD.H2.Device.ten _ y z)) ((BSD.H2.Device.ten _ y' z'))=cross x x' y y'+cross x x' z z':=by
 rw [cross_comm,cross_ten_left,cross_comm y,cross_comm z]
omit [X.Geo] in
private lemma amplify (f : ∀ {B:G},X.pt B → X.pt B → ℝ)
  (double : ∀ {B:G} (y y':X.pt B),2*f y y'≤f ((BSD.H2.Device.ten _ y y)) ((BSD.H2.Device.ten _ y' y')))
  (M:ℝ) (bd : ∀ {B:G} (y y':X.pt B),f y y'≤M)
  (y y':X.pt B):f y y'≤0:=by
 have h (n:ℕ):2^n*f y y'≤M:=by
  induction n generalizing B with
  | zero => simpa using bd y y'
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (double ..) (by positivity)).trans (ih ..)
 by_contra! hp
 obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (M/f y y') (show (1:ℝ)<2 by norm_num)
 exact ((div_lt_iff₀ hp).mp hn).not_ge (h n)
private lemma concat (x w x':X.pt A) (y y':X.pt B):
  cross x x' y y'-cross w x' y y'-cross x w y y'≤0:=by
 refine amplify (fun a b => cross x x' a b-cross w x' a b-cross x w a b) ?_
  (2*dist x w*dist x' w) ?_ y y'
 · intro B a b
   simp only [cross_ten_right]
   linarith only
 · intro B a b
   have h:=quad ((BSD.H2.Device.ten _ x a)) ((BSD.H2.Device.ten _ w a)) ((BSD.H2.Device.ten _ x' b)) ((BSD.H2.Device.ten _ w b))
   rw [Device.dist_ten_left,Device.dist_ten_right,Device.dist_ten_right,
    dist_ten_sq,dist_ten_sq,dist_ten_sq] at h
   have k:=quad w x x' w
   rw [dist_self,dist_comm w x] at k
   linarith only [h,k]
lemma add_cross_left (x w x':X.pt A) (y y':X.pt B):
  cross x w y y'+cross w x' y y'=cross x x' y y':=by
 have h:=concat w x x' y y'
 rw [cross_flip_left x w] at h
 linarith only [h,concat x w x' y y']
lemma add_cross_right (x x':X.pt A) (y w y':X.pt B):
  cross x x' y w+cross x x' w y'=cross x x' y y':=by
 rw [cross_comm x,cross_comm x x' w,add_cross_left,cross_comm]
private lemma cross_submod (x u v:X.pt A) (y y':X.pt B):
  cross x (u⊓v) y y'+cross x (u⊔v) y y'≤cross x u y y'+cross x v y y':=by
 apply sub_nonpos.mp
 refine amplify (fun a b => cross x (u⊓v) a b+cross x (u⊔v) a b -
  (cross x u a b+cross x v a b)) ?_ ((dist x u^2+dist x v^2)/2) ?_ y y'
 · intro B a b
   simp only [cross_ten_right]; linarith only
 · intro B a b
   have h:=dist_sq_sort ((BSD.H2.Device.ten _ x a)) ((BSD.H2.Device.ten _ x a)) ((BSD.H2.Device.ten _ u b)) ((BSD.H2.Device.ten _ v b))
   rw [inf_idem,sup_idem, ← Raw.inf_ten, ← Raw.sup_ten,
    dist_ten_sq,dist_ten_sq,dist_ten_sq,dist_ten_sq] at h
   linarith only [h,sq_nonneg (dist x (u⊓v)),sq_nonneg (dist x (u⊔v))]
lemma cross_modular (x u v:X.pt A) (y y':X.pt B):
  cross x (u⊓v) y y'+cross x (u⊔v) y y'=cross x u y y'+cross x v y y':=by
 have h:=cross_submod x u v y' y
 simp only [cross_flip_right _ _ y y'] at h
 linarith only [h,cross_submod x u v y y']
lemma cross_grade (s:SumFrame A B C) (z:X.pt C) (y y':X.pt D):
  share A B*cross 0 ((BSD.H2.Raw.proj _) s z) y y'+share B A*cross 0 ((BSD.H2.Raw.restr _) s z) y y' =
   cross 0 z y y':=by
 have h:=cross_modular (X.blk s 0 0) z (BSD.H2.Raw.blk _ s ((BSD.H2.Raw.restr _) s.swap z) ((BSD.H2.Raw.proj _) s.swap z)) y y'
 obtain ⟨hs,hi⟩:=Raw.window s (X.lower_le s z) (X.le_upper s z)
 rw [hs,hi,cross_blk_left,cross_blk_left,cross_blk_left,Raw.blk_zero] at h
 linarith only [h]
private lemma cross_convex {t:ℝ} (ht:t∈Set.Icc 0 1)
  (x u v:X.pt A) (y y':X.pt B):
  cross x (mix t u v) y y'≤(1-t)*cross x u y y'+t*cross x v y y':=by
 apply sub_nonpos.mp
 refine amplify (fun a b => cross x (mix t u v) a b -
  ((1-t)*cross x u a b+t*cross x v a b)) ?_
  (((1-t)*dist x u^2+t*dist x v^2-t*(1-t)*dist u v^2)/2) ?_ y y'
 · intro B a b
   simp only [cross_ten_right]; linarith only
 · intro B a b
   have h:=dist_mix_sq_le ht ((BSD.H2.Device.ten _ x a)) ((BSD.H2.Device.ten _ u b)) ((BSD.H2.Device.ten _ v b))
   rw [← Raw.ten_mix_right,Device.dist_ten_right,
    dist_ten_sq,dist_ten_sq,dist_ten_sq] at h
   linarith only [h,sq_nonneg (dist x (mix t u v))]
lemma cross_mix {t:ℝ} (ht:t∈Set.Icc 0 1)
  (x u v:X.pt A) (y y':X.pt B):
  cross x (mix t u v) y y'=(1-t)*cross x u y y'+t*cross x v y y':=by
 have h:=cross_convex ht x u v y' y
 simp only [cross_flip_right _ _ y y'] at h
 linarith only [h,cross_convex ht x u v y y']
lemma cross_self_nonneg (x x':X.pt A):0≤cross x x' x x':=by
 have h (n:ℕ):0≤dist x x'^2+(2^n-1)*cross x x' x x':=by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    have k:=ih ((BSD.H2.Device.ten _ x x)) ((BSD.H2.Device.ten _ x' x'))
    rw [dist_ten_sq,cross_ten_left,cross_ten_right] at k
    rw [pow_succ (2:ℝ)]
    linarith only [k]
 by_contra! hp
 obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (1+dist x x'^2 / -cross x x' x x')
  (show (1:ℝ)<2 by norm_num)
 rw [← lt_sub_iff_add_lt',div_lt_iff₀ (neg_pos.mpr hp)] at hn
 linarith only [hn,h n]
lemma cross_scale_exists (t:ℝ) (x x':X.pt A):
  ∃ C:G, ∃ a b:X.pt C, ∀ {B:G} (y y':X.pt B),
   cross a b y y'=t*cross x x' y y':=by
 have pow (n:ℕ):
   ∃ C:G, ∃ a b:X.pt C, ∀ {B:G} (y y':X.pt B),
    cross a b y y'=2^n*cross x x' y y':=by
  induction n with
  | zero => exact ⟨_,x,x',by simp⟩
  | succ n ih =>
    obtain ⟨C,a,b,h⟩:=ih
    refine ⟨_,(BSD.H2.Device.ten _ a a),(BSD.H2.Device.ten _ b b), ?_⟩
    intro D y y'
    rw [cross_ten_left,h,pow_succ]
    ring
 obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt |t| (show (1:ℝ)<2 by norm_num)
 obtain ⟨C,a,b,h⟩:=pow n
 have hab {B:G} (y y':X.pt B):
   cross a (mix (|t| / 2^n) a b) y y' = |t| * cross x x' y y':=by
  rw [cross_mix ⟨by positivity,(div_le_one (by positivity)).mpr hn.le⟩,
   cross_self_left,mul_zero,zero_add,h, ← mul_assoc,div_mul_cancel₀ _ (by positivity)]
 rcases le_total 0 t with ht | ht
 · refine ⟨_,a,mix (|t| / 2^n) a b, ?_⟩
   intro D y y'
   rw [hab,abs_of_nonneg ht]
 · refine ⟨_,mix (|t| / 2^n) a b,a, ?_⟩
   intro D y y'
   rw [cross_flip_left,hab,abs_of_nonpos ht,neg_mul,neg_neg]
lemma cross_sq_le (x x':X.pt A) (y y':X.pt B):
  cross x x' y y'^2≤cross x x' x x'*cross y y' y y':=by
 have h:discrim (cross x x' x x') (2*cross x x' y y') (cross y y' y y')≤0:=by
  apply discrim_le_zero
  intro t
  obtain ⟨C,a,b,h⟩:=cross_scale_exists t x x'
  have e:=cross_self_nonneg ((BSD.H2.Device.ten _ a y)) ((BSD.H2.Device.ten _ b y'))
  rw [cross_ten_left,cross_ten_right,cross_ten_right,cross_comm y y' a,
   h,h,cross_comm x x' a,h] at e
  linarith only [e]
 unfold discrim at h
 linarith only [h]
lemma cross_zero_of_self {x x':X.pt A} (h:cross x x' x x'=0)
  (y y':X.pt B):cross x x' y y'=0:=by
 have k:=cross_sq_le x x' y y'
 rw [h,zero_mul] at k
 exact sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _))
variable {x x':X.pt A} {y y':X.pt B}
lemma Centered.cross_zero (hx:Centered x) (y y':X.pt B):
  cross 0 x y y'=0:=cross_zero_of_self hx ..
lemma Centered.cross_between (hx:Centered x) (hx':Centered x') (y y':X.pt B):
  cross x x' y y'=0:=by
 rw [← add_cross_left x 0,cross_flip_left,hx.cross_zero,hx'.cross_zero,neg_zero,zero_add]
lemma Centered.vol_eq_zero (hx:Centered x):vol x=0:=by
 have h:=hx.cross_zero 0 (shift 1 (0:X.pt A))
 rw [cross_comm,cross_shift] at h
 simpa using h
omit [X.Geo] in
@[simp] theorem centered_zero:Centered (0:X.pt A):=cross_self_left ..
omit [X.Geo] in
lemma isClosed_centered:IsClosed {x:X.pt A | Centered x}:=by
 unfold Centered
 exact isClosed_eq (CurveBSD.Continuous.hCross continuous_const continuous_id'
  continuous_const continuous_id') continuous_const
omit [X.Geo] in
@[simp] theorem centered_act (e:A ≅ B) (x:X.pt A):
  Centered ((BSD.H2.Device.act _ e x)) ↔ Centered x:=by
 unfold Centered
 rw [← X.act_zero e,cross_act_left,cross_act_right]
omit [X.Geo] in
lemma Centered.act (hx:Centered x) (e:A ≅ B):Centered ((BSD.H2.Device.act _ e x)):=
 (centered_act ..).2 hx
lemma Centered.mix (hx:Centered x) (hx':Centered x') (t:ℝ):
  Centered (mix t x x'):=by
 rw [Centered, ← mix_clip,cross_mix (clip_mem _),hx.cross_zero,hx'.cross_zero]
 simp
lemma Centered.ten (hx:Centered x) (hy:Centered y):
  Centered ((BSD.H2.Device.ten _ x y)):=by
 rw [Centered, ← X.ten_zero_zero A B,cross_ten_left,hx.cross_zero,hy.cross_zero,zero_add]
@[simp] theorem centered_ten_self (x:X.pt A):
  Centered ((BSD.H2.Device.ten _ x x)) ↔ Centered x:=by
 refine ⟨fun h => ?_,fun h => h.ten h⟩
 rw [Centered, ← X.ten_zero_zero A A,cross_ten_left,cross_ten_right] at h
 unfold Centered
 linarith only [h]
lemma Centered.dist_ten (hx:Centered x) (hx':Centered x') (y y':X.pt B):
  dist ((BSD.H2.Device.ten _ x y)) ((BSD.H2.Device.ten _ x' y'))^2=dist x x'^2+dist y y'^2:=by
 rw [dist_ten_sq,hx.cross_between hx',mul_zero,add_zero]
def PureMean (x:X.pt A):Prop:=Centered (shift (-vol x) x)
lemma pureMean_iff (x:X.pt A):
  PureMean x ↔ ∀ {B:G} (y y':X.pt B),cross 0 x y y'=vol x*(vol y'-vol y):=by
 constructor
 · intro hx B y y'
   have k:=Centered.cross_zero hx y y'
   rw [cross_shift] at k
   linarith only [k]
 · intro hx
   rw [PureMean,Centered,cross_shift,hx]
   ring
lemma PureMean.eq (hx:PureMean x) (y y':X.pt B):
  cross 0 x y y'=vol x*(vol y'-vol y):=(pureMean_iff x).mp hx ..
lemma PureMean.between (hx:PureMean x) (hx':PureMean x') (y y':X.pt B):
  cross x x' y y'=(vol x'-vol x)*(vol y'-vol y):=by
 rw [← add_cross_left x 0,cross_flip_left,hx.eq,hx'.eq]
 ring
lemma Centered.pureMean (hx:Centered x):PureMean x:=by
 simpa [PureMean,hx.vol_eq_zero]
omit [X.Geo] in
lemma PureMean.act (hx:PureMean x) (e:A ≅ B):PureMean ((BSD.H2.Device.act _ e x)):=by
 rwa [PureMean,Raw.vol_act, ← Raw.act_shift,centered_act]
lemma PureMean.ten (hx:PureMean x) (hy:PureMean y):
  PureMean ((BSD.H2.Device.ten _ x y)):=by
 rw [PureMean,Raw.vol_ten,neg_add, ← shift_shift, ← Raw.ten_shift, ← Raw.shift_ten]
 exact Centered.ten hx hy
lemma PureMean.blk (hx:PureMean x) (hy:PureMean y) (s:SumFrame A B C):
  PureMean (BSD.H2.Raw.blk _ s x y):=by
 rw [pureMean_iff]
 intro D z z'
 rw [Raw.vol_blk, ← X.blk_zero s,cross_blk_left,hx.eq,hy.eq]
 ring
omit [X.Geo] in
@[simp] theorem pureMean_shift (t:ℝ) (x:X.pt A):PureMean (shift t x) ↔ PureMean x:=by
 simp [PureMean]
omit [X.Geo] in
lemma pureMean_of_factor [X.Factor] (x:X.pt A):PureMean x:=by
 simp [PureMean,centered_iff]
lemma Raw.factor_of_center
  (h : ∀ {A:G} (x:X.pt A),vol x=0 → Centered x):X.Factor:=by
 have k {A:G} (x:X.pt A):PureMean x:=h _ (by simp)
 exact ⟨fun x x' => (k x).between (k x')⟩
omit [X.Geo] in
@[simp] theorem HeightSystem.pureMean_R {P:Places} (S:HeightSystem P G) (v:P) (x:S.gen.pt A):
  PureMean (S.R v x):=by
 rw [PureMean,HeightSystem.vol_R, ← HeightSystem.R_shift,HeightSystem.centered_R]
 exact pureMean_of_factor _
lemma cross_scale [X.Conical] {t:ℝ} (ht:0≤t)
  (x:X.pt A) (y y':X.pt B):
  cross 0 (scale t x) y y'=t*cross 0 x y y':=by
 have small (s:ℝ) (hs:s∈Set.Icc 0 1) (z:X.pt A):
   cross 0 (scale s z) y y'=s*cross 0 z y y':=by
  rw [← mix_zero_eq_scale hs,cross_mix hs,cross_self_left,mul_zero,zero_add]
 rcases le_total t 1 with h | h
 · exact small t ⟨ht,h⟩ x
 · have hp:0<t:=zero_lt_one.trans_le h
   have k:=small t⁻¹ ⟨by positivity,inv_le_one_of_one_le₀ h⟩ (scale t x)
   rw [scale_scale (by positivity) ht,inv_mul_cancel₀ hp.ne',scale_one] at k
   rw [k,mul_inv_cancel_left₀ hp.ne']
lemma Centered.scale [X.Conical] (hx:Centered x) (t:ℝ):
  Centered (scale t x):=by
 rw [← scale_max,Centered,cross_scale (le_max_right ..),hx.cross_zero,mul_zero]
end BSD.H2
end CurveBSD
end
end
