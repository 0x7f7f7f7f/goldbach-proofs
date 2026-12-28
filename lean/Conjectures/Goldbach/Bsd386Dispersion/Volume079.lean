import Conjectures.Goldbach.Bsd386Dispersion.Volume071
import Conjectures.Goldbach.Bsd386Dispersion.Volume075
import Mathlib.Order.Extension.Well
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD
open Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace BSD.H.Blot
open BN BN.World
open Font
structure Scene (p:Nat.Primes) (D:Type) where
 F:Form
 x:D → Ink p
 k:ℕ
 h:ℕ
 precise (q):wPrecise p h k (F.f q)
namespace Scene
variable {p:Nat.Primes} {D:Type} (s:Scene p D) (R:Spin) (P:Page)
def wt (i:ℕ):ℝ:=(p:ℝ)^i*wScale p s.h
lemma pos (i):0<s.wt i:=by
 have:0<(p:ℝ):=by exact_mod_cast p.property.pos
 exact mul_pos (pow_pos this _) (wScale_pos ..)
lemma sharp (q):wPrecise p s.h s.k (s.F.target R q):=s.precise _
def spot:Gaze (CPlus p) D:=
 fun A m => ∀ᵐ q ∂Lam,A.GDepth P q s.k (s.F.target R q) (m.font s.x)
def dry:Gaze (CPlus p) D:=
 fun A m => ∀ (U : Cell) (q : Plane) (_ : q ∈ U) b (_ : ∀ r ∈ U, b ≤ s.F.target R r),
  Depth s.k b (A.fontProj P U (m.font s.x))
lemma persistent:(s.spot R P).Persistent:=by
 intro _ _ _ _ h ok
 filter_upwards [ok] with q oq using h.gDepth oq
lemma closed:ClosedTest (fun m => s.dry R P _ m):=by
 unfold dry
 iterate 5 (apply ClosedTest.all; intro)
 apply ClosedTest.depth
lemma local_lower {q b} (lt:b<s.F.target R q):
  ∀ᶠ U in cells q, ∀ r ∈ U, b ≤ s.F.target R r := by
 obtain ⟨U,h,k⟩:=Cell.exists_mem_subset
  (((s.F.isProfile R).continuous.tendsto q) (le_mem_nhds lt))
 filter_upwards [cells_le h] with _ le _ hr using k (le hr)
lemma dry_le : s.dry R P ≤ s.spot R P := by
 intro A m good
 refine .of_forall fun q b lt => ?_
 obtain ⟨U,h,k⟩:=cells_exists (s.local_lower R lt)
 exact ⟨_,h,good U q h b k⟩
variable {A:BandAlg (CPlus p)} {n:ℕ}
def Color (x:WittVector p A):Prop:=
 ∀ U : Cell, ∀ b, (∀ q ∈ U, b ≤ s.F.target R q) →
  WDepth s.k (wScale p s.h) b (A.wProj P (U.dilate (wScale p s.h)) x)
lemma sum_color {I:Type} [Fintype I] {x:I → WittVector p A}
  (h : ∀ i,s.Color R P (x i)):s.Color R P (∑ i,x i):=by
 intro U b le
 rw [map_sum]
 exact WDepth.sum fun i _ => h i U b le
def residual (m:Listener D A) (x:WittVector p A):WittVector p A:=
 liftW s.h (m.font s.x)-x
variable {m:Listener D A} {x:WittVector p A}
lemma finish (h:s.Color R P x) (quiet:WQuiet s.k (s.residual m x)):s.dry R P _ m:=by
 intro U q hq b le
 refine (A.wDepth_proj P U _ ((s.sharp R q).mono le_rfl (le q hq))).mp ?_
 have t:=quiet.proj P (U.dilate (wScale p s.h))
 rw [residual,map_sub,wQuiet_sub] at t
 intro i hi
 rw [t i hi]
 exact h U b le i hi
lemma deficit (less:n<s.k) (h:s.Color R P x)
  (quiet:WQuiet n (s.residual m x)) (ok:s.spot R P _ m):
  ∀ᵐ q ∂Lam,A.DeepAt P q (s.F.stretch R (s.wt n) q) ((s.residual m x).coeff n):=by
 have tend:Tendsto (fun q:Plane => (s.wt n)⁻¹•q) (ae Lam) (ae Lam):=by
  refine (Lam_dilate (inv_pos.mpr (s.pos n))).quasiMeasurePreserving.tendsto_ae.mono_right ?_
  intro t ht
  rw [mem_ae_iff] at ht ⊢
  simp [ht]
 filter_upwards [tend.eventually ok] with q hq b lt
 have lt':=(div_lt_iff₀' (s.pos n)).mpr lt
 obtain ⟨U,mq,low,d⟩:=cells_exists ((s.local_lower R lt').and (hq.cells lt'))
 have prec:=(s.sharp R _).mono le_rfl lt'.le
 have dep:WDepth s.k (wScale p s.h) (b/s.wt n)
   (A.wProj P (U.dilate (wScale p s.h)) (s.residual m x)):=by
  rw [residual,map_sub]
  exact ((A.wDepth_proj P U _ prec).mpr d).sub (h _ _ low)
 refine ⟨U.dilate (s.wt n),Cell.mem_dilate.mpr mq, ?_⟩
 rw [wt,Cell.dilate_mul,← quiet.coeff_proj]
 nth_rw 1 [← mul_div_cancel₀ b (s.pos n).ne']
 exact dep n less
variable {ι:Type} {z:Zoom ι} {v:View (CPlus p) z} {e:Venue v D} {w:World v}
private lemma lift_bound {c:ι → Base} (a:ℕ → Run v) (ha : ∀ i,BN.Bounded w c (a i)):
  ∃ y:WittVector p (BN.bounded w c), ∀ i,(y.coeff i).val=a i:=
 ⟨WittVector.mk p fun i => ⟨_,ha i⟩,fun _ => rfl⟩
lemma color_wet (T:Theater w) (j)
  (y:WittVector p (BN.bounded w e.c))
  (wet : ∀ i,Wet e w s.F R (s.wt i) j (y.coeff i).val):
  s.Color R P (WittVector.map (T.eval _).toRingHom y):=by
 intro U b le
 have pos:=wScale_pos p s.h
 rcases le_or_gt b 0 with nonpos|posb
 · refine WDepth.proj (WDepth.mono ?_ pos.le nonpos) _ _
   intro i hi
   rw [mul_zero,WittVector.map_coeff]
   exact T.deep (x:=y.coeff i) (Cheap.val (wet i).center)
 let d:=s.F.offset R j
 let c:=e.side s.F R j
 let r:=(s.F.a j).2
 have bound : ∀ q∈U,⟪Base.plane (-d),q⟫≤r-b:=by
  intro q hq
  have h:b≤⟪Base.plane d,q⟫+r:=
   (le_max_iff.mp ((le q hq).trans (s.F.target_le R q j))).resolve_left (not_le.mpr posb)
  rw [map_neg,inner_neg_left]
  linarith only [h]
 obtain ⟨Y,eqY⟩:=lift_bound (c:=c) _ (fun i => (wet i).side.bounded)
 have deep:WDepth s.k (wScale p s.h) r (WittVector.map (T.eval _).toRingHom Y):=by
  intro i hi
  rw [WittVector.map_coeff]
  exact T.deep (x:=Y.coeff i) (by rw [eqY]; exact (wet i).side)
 obtain ⟨sh,t⟩:=T.transport (c:=c) (c':=e.c) (d := -d)
  (.of_forall fun i => (add_neg_cancel_right (e.c i) d).symm)
 rw [show b=r-(r-b) by ring]
 refine sh.wDepth_proj ?_ pos bound deep
 intro i _ V a bd
 rw [ghost_map,ghost_map]
 apply t _ _ _ P V a bd
 have eq:WittVector.map (BN.bounded w c).val.toRingHom Y =
   WittVector.map (BN.bounded w e.c).val.toRingHom y:=by
  apply WittVector.ext
  intro l
  rw [WittVector.map_coeff,WittVector.map_coeff]
  exact eqY _
 exact (ghost_map _ Y i).symm.trans
  ((congrArg (WittVector.ghostComponent i) eq).trans (ghost_map _ y i))
abbrev Stack (s:Scene p D):=
 Option s.F.I → WittVector p (Wire (CPlus p) D)
def error (y:s.Stack):WittVector p (Wire (CPlus p) D):=
 WittVector.map baseWire (lifts s.h s.x) - ∑ j,y j
def Unspools (y:s.Stack) (e:Venue v D) (w:World v):Prop:=
 ∀ j i,Wet e w s.F R (s.wt i) j ((e.plug R).play ((y j).coeff i))
lemma correction {J M L I:Type} [CommRing J] [CommRing M] [CommRing L]
  [Fintype I] (x:WittVector p J) (a:I → WittVector p J)
  (y:WittVector p M) (b:I → WittVector p M) (f:J →+* L) (g:M →+* L)
  (h : ∀ i,f (x.coeff i)=g (y.coeff i))
  (t : ∀ j i,f ((a j).coeff i)=g ((b j).coeff i)) (i):
  f ((x - ∑ j,a j).coeff i)=g ((y - ∑ j,b j).coeff i):=by
 have h':WittVector.map f x=WittVector.map g y:=
  WittVector.ext fun _ => by rw [WittVector.map_coeff,WittVector.map_coeff,h]
 have t' (j):WittVector.map f (a j)=WittVector.map g (b j):=
  WittVector.ext fun _ => by rw [WittVector.map_coeff,WittVector.map_coeff,t]
 rw [← WittVector.map_coeff,← WittVector.map_coeff]
 simp only [map_sub,map_sum,h',t']
private lemma total (y:s.Stack) (wet:s.Unspools R y e w)
  (T:Theater w):
  ∃ x:WittVector p (T.band e.c),s.Color R P x ∧
   ∀ i, ∃ u:BN.bounded w e.c,u.val=(e.plug R).play ((s.error y).coeff i) ∧
    (s.residual (e.speaker T) x).coeff i=T.eval _ u:=by
 choose a ha using fun j =>
  lift_bound _ (fun i => (Cheap.val (wet j i).center).bounded)
 let b:=fun j => WittVector.map (T.eval e.c).toRingHom (a j)
 refine ⟨∑ j,b j,s.sum_color R P (fun j =>
  s.color_wet R P T j _ (fun i => by rw [ha]; exact wet j i)), ?_⟩
 let x:=WittVector.map (e.emit w).toRingHom (lifts s.h s.x)
 intro i
 refine ⟨(x - ∑ j,a j).coeff i,?_,?_⟩
 · refine correction x a _ y (BN.bounded w e.c).val.toRingHom
    (e.plug R).play (fun i => ?_) ha _
   dsimp only [x]
   rw [WittVector.map_coeff,WittVector.map_coeff]
   exact ((e.plug R).play_C _).symm
 · rw [residual,Listener.liftW_font]
   refine (correction x a _ b (T.eval e.c).toRingHom (RingHom.id _)
    (fun i => ?_) (fun j i => ?_) _).symm
   · dsimp only [x]
     rw [WittVector.map_coeff,WittVector.map_coeff]
     rfl
   · dsimp only [b]
     rw [WittVector.map_coeff]
     rfl
lemma transfer {y:s.Stack} (quiet:WQuiet n (s.error y))
  (wet:s.Unspools R y e w) (T:Theater w):
  (n=s.k → s.dry R P _ (e.speaker T)) ∧
  (n<s.k → e.Already (s.spot R P) → ∀ᵐ q ∂Lam,
   OpenAt w e.c P ((e.plug R).play ((s.error y).coeff n)) q
    (s.F.stretch R (s.wt n) q)):=by
 obtain ⟨x,h,t⟩:=s.total R P y wet T
 have quiet':WQuiet n (s.residual (e.speaker T) x):=by
  intro i hi
  obtain ⟨u,eq,out⟩:=t i
  rw [quiet i hi,map_zero] at eq
  rw [out,show u=0 from Subtype.ext eq,map_zero]
 constructor
 · rintro rfl; exact s.finish R P h quiet'
 · intro less done
   obtain ⟨u,eq,out⟩:=t n
   rw [← eq]
   filter_upwards [s.deficit R P less h quiet' (done _ T)] with q deep
   rw [out] at deep
   exact T.germ deep
lemma correction_mem {J I:Type} [CommRing J] [Fintype I]
  {U:Subring J} {x:WittVector p J} {a:I → WittVector p J}
  (h : ∀ i,x.coeff i∈U) (t : ∀ j i,(a j).coeff i∈U) (i):
  (x - ∑ j,a j).coeff i∈U:=by
 let y:WittVector p U:=WittVector.mk p fun i => ⟨_,h i⟩
 let b:=fun j => WittVector.mk p fun i => (⟨_,t j i⟩:U)
 have eq:=correction x a y b (RingHom.id _) U.subtype (fun _ => rfl) (fun _ _ => rfl) i
 rw [RingHom.id_apply] at eq
 rw [eq]; exact Subtype.coe_prop _
lemma error_mem {U:Subring (Wire (CPlus p) D)} {y:s.Stack}
  (h : ∀ f,(∀ d,Deep 0 (f d)) → baseWire f∈U)
  (t : ∀ j i,(y j).coeff i∈U) (i):
  (s.error y).coeff i∈U:=by
 refine correction_mem (fun i => ?_) t i
 rw [WittVector.map_coeff]
 apply h; intro d
 change Deep _ ((liftW _ _).coeff i)
 rw [coeff_liftW,Deep.zero_iff]
 exact Tilt.sharp_norm_le_one _
lemma error_center {y:s.Stack} (wet:s.Unspools R y e w) (i):
  (e.plug R).play ((s.error y).coeff i)∈centerRing e w:=by
 refine s.error_mem (U:=(centerRing e w).comap (e.plug R).play)
  (fun f h => ?_) (fun j k => (wet j k).center) i
 change (e.plug R).play (fun _ => Signal.C f)∈centerRing e w
 rw [Plug.play_C]
 exact (e.vocal.cheap h).mono bot_le
end Scene
end BSD.H.Blot
namespace BSD.H.Blot
open BN BN.World
namespace Scene
variable {p:Nat.Primes} {D:Type} {s:Scene p D}
structure Draft (s:Scene p D) (n:ℕ) where
 N:ℕ
 page:Archive (CPlus p) D
 box:InBox s.F N page
 fee:Spin → ℝ
 y:s.Stack
 quiet:WQuiet n (s.error y)
 tail (j i) (h : n ≤ i) : (y j).coeff i = 0
 bound (j i):(y j).coeff i∈cabinet s.F N
 deploy {ι:Type} {z:Zoom ι} {v:View (CPlus p) z} (e:Venue v D)
   (R:Spin) (P:Page):
   Rate ⊥ (page.mount (e.plug R)) (page.base z) (fee R)
    (e.Already (s.spot R P))∧s.Unspools R y e (page.mount (e.plug R))
section
variable {M J:Type} [CommRing M] {n:ℕ}
lemma sum_coeff_of_quiet (a:J → WittVector p M) (h : ∀ j,WQuiet n (a j))
  (t:Finset J):
  (∑ j∈t,a j).coeff n = ∑ j∈t,(a j).coeff n:=by
 classical
 induction t using Finset.induction_on with
 | empty => simp
 | @insert i t ht ih =>
   rw [Finset.sum_insert ht,add_comm,(h i).coeff_add,ih,Finset.sum_insert ht,add_comm]
lemma renew [Fintype J] {x:WittVector p M} {a b:J → WittVector p M}
  (h:WQuiet n (x - ∑ j,a j)) (tail : ∀ j,(a j).coeff n=0)
  (lo : ∀ j i,i<n → (b j).coeff i=(a j).coeff i)
  (hi : ∑ j,(b j).coeff n=(x - ∑ j,a j).coeff n):
  WQuiet (n+1) (x - ∑ j,b j):=by
 have q (j):WQuiet n (b j-a j):=wQuiet_sub.mpr (lo j)
 have r:WQuiet n ((x - ∑ j,a j) - ∑ j,(b j-a j)):=h.sub (.sum fun j _ => q j)
 rw [show x - ∑ j,b j=(x - ∑ j,a j) - ∑ j,(b j-a j) by
  rw [Finset.sum_sub_distrib]; abel]
 intro i ilt
 rcases (Nat.lt_succ_iff.mp ilt).eq_or_lt with rfl|lt
 · rw [r.coeff_of_sub,sum_coeff_of_quiet _ q,← hi]
   simp_rw [fun j => (q j).coeff_of_sub,tail,sub_zero,sub_self]
 · exact r i lt
end
namespace Draft
def empty (s:Scene p D):Draft s 0 where
 N:=0
 page := .empty
 box := .empty
 fee:=fun _ => 0
 y:=fun _ => 0
 quiet _ h:=by omega
 tail _ _ _:=by simp
 bound _ _:=by simp
 deploy _ _ _:=by
  rw [Archive.mount_empty,Archive.base_empty]
  refine ⟨Rate.empty,fun j i => ?_⟩
  simpa using Wet.zero
variable {n:ℕ} (a:Draft s n)
def drop:Drop (CPlus p) D where
 form:=s.F
 m:=s.wt n
 pos:=s.pos n
 N:=a.N
 x:=(s.error a.y).coeff n
 bound:=s.error_mem (fun _ _ => baseWire_mem _) a.bound n
def update:s.Stack:=
 fun j => WittVector.mk p fun i =>
  if i=n then a.drop.output j else (a.y j).coeff i
lemma update_n (j):(a.update j).coeff n=a.drop.output j:=ite_eq_left rfl
lemma update_ne (j i) (ne:i≠n):
  (a.update j).coeff i=(a.y j).coeff i:=ite_eq_right ne
lemma update_quiet:WQuiet (n+1) (s.error a.update):=by
 refine renew a.quiet (fun j => a.tail j n le_rfl)
  (fun j i h => a.update_ne _ _ h.ne) ?_
 simp_rw [update_n]
 exact a.drop.sum_output
variable {ι:Type} {z:Zoom ι} {v:View (CPlus p) z} {e:Venue v D} {w:World v}
variable (e:Venue v D) (R:Spin) (P:Page)
lemma update_wet (wet:s.Unspools R a.y e w):
  s.Unspools R a.update e (a.drop.page.mount (e.plug R) ++ w):=by
 intro j i
 by_cases h:i=n
 · subst i
   rw [update_n]
   exact a.drop.wet e R (s.error_center R wet n) j
 · rw [update_ne _ _ _ h]
   exact (wet j i).mono right
lemma next_rate (lt:n<s.k):
  Rate (a.page.mount (e.plug R)) (a.drop.page.mount (e.plug R)) (a.drop.page.base z)
   (a.drop.fee R) (e.Already (s.spot R P)):=by
 have wet:=(a.deploy e R P).2
 refine a.drop.rate e R P (a.box.trim e R) (s.error_center R wet n) ?_
 intro sound ok
 obtain ⟨T⟩:=sound.theater
 exact (s.transfer R P a.quiet wet T).2 lt ok
def next (lt:n<s.k):Draft s (n+1) where
 N:=a.drop.count
 page:=a.drop.page ++ a.page
 box:=a.drop.inBox.append (a.box.mono a.drop.le_count)
 fee:=fun R => a.drop.fee R+a.fee R
 y:=a.update
 quiet:=a.update_quiet
 tail j i h:=by
  rw [update_ne _ _ _ (by omega)]
  exact a.tail _ _ (by omega)
 bound j i:=by
  by_cases h:i=n
  · subst i; rw [update_n]
    exact a.drop.output_mem _
  · rw [update_ne _ _ _ h]
    exact cabinet_mono a.drop.le_count (a.bound j i)
 deploy e R P:=by
  rw [Archive.mount_append,Archive.base_append]
  obtain ⟨rate,wet⟩:=a.deploy e R P
  exact ⟨rate.step (a.next_rate e R P lt),a.update_wet e R wet⟩
lemma achieves (a:Draft s s.k) (R:Spin) (P:Page):
  Detector (s.spot R P) (spun R a.page):=by
 refine detector (s.persistent R P) (s.closed R P) (s.dry_le R P)
  (a.fee R) (fun e => ?_)
 obtain ⟨rate,wet⟩:=a.deploy e R P
 exact ⟨rate,fun T => (s.transfer R P a.quiet wet T).1 rfl⟩
lemma make (s : Scene p D) {n} (l : n ≤ s.k) : Nonempty (Draft s n) := by
 induction n with
 | zero => exact ⟨empty s⟩
 | succ n ih =>
   obtain ⟨a⟩:=ih (by omega)
   exact ⟨a.next l⟩
end Draft
end Scene
variable {p:Nat.Primes} {D:Type}
lemma realize {f:Plane → ℝ}
  (hf:IsProfile f) (x:D → Ink p) (k:ℕ):
  ∃ B:Reel Temp (CPlus p) D,
   (∃ s:Set Base,s.Finite ∧ ∀ t,(B t).On (Base.place '' s)) ∧
   ∀ (R:Base ≃ₗᵢ[ℝ] Base) (P:Page),
    Detector (fun A m => ∀ᵐ q ∂Lam,
     A.GDepth P q k (f (Span.map R.symm.toLinearIsometry q)) (m.font x))
     (Reel.map (fun _ => Space.map R) B):=by
 obtain ⟨F,rfl⟩:=form hf
 obtain ⟨c,hc⟩:=hf.bounded
 obtain ⟨h,hh⟩:=exists_wPrecise p k c
 obtain ⟨a⟩:=Scene.Draft.make ⟨F,x,k,h,fun q => hh.mono le_rfl (hc q)⟩ le_rfl
 exact ⟨_,⟨_,F.finite,a.box.on⟩,a.achieves⟩
end BSD.H.Blot
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Probe
open H SharedCat
variable {A:Arith}
structure Block (F:Level) (z:TimeAxis) where
 B:FreqBox
namespace Block
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable {F:Level} {z:TimeAxis} {a b:ℝ}
variable (P:Block F z)
def p:=P.B.pulse F (F.res z.g)
def m:=P.p.mu
def M (a:ℝ):=T.slot a P.p
def evaluate (a:ℝ):T.obj a ⟶ P.M T a:=T.eval a P.p
lemma spoken:T.Spoken P.p:=T.spoken_pulse ..
lemma rank:P2.H.mass (P.M T a)=P.m:=(P.spoken T).mass_slot a
instance:Bundle (P.M T a):=by unfold M; infer_instance
lemma pull:pullCut (P.evaluate T a) ⊥=T.kernel a P.p:=(P.spoken T).pull_eval_bot _
lemma slope₀:SlopesGE (P.M T P.B.μ) 0:=by
 have le:P.p.mu≤P.B.μ:=by
  rw [p,FreqBox.mu_pulse]
  exact div_le_self P.B.μ_pos.le (by exact_mod_cast F.degree_pos)
 have:=(P.spoken T).iso_generic_toSlot le
 have:Epi (A.η.map (T.eval P.B.μ P.p)):=by
  rw [Tape.eval,Functor.map_comp]; infer_instance
 unfold M
 exact (semistable_zero _).ge.of_genEpi (T.eval ..)
variable (r:Nat.Primes)
def base (x:ℝ):=(P.B.digitDur r x)⁺
lemma radix_down (h:a≤b):
  imageSubobject (T.slotRadix r a b P.p) ≤
   (A.shiftP r (P.base r (b-a))).down _:=by
 let d:=A.shiftP r (P.B.digitDur r (b-a))
 have e:A.shiftP r (P.base r (b-a))=d:=by
  unfold base d
  rcases le_total (P.B.digitDur r (b-a)) 0 with g | g
  · rw [posPart_eq_zero.mpr g,Shift.of_nonpos _ g,Shift.map_zero]
  · rw [posPart_of_nonneg g]
 rw [e,← d.kernel_π,← Subobject.pull_bot,← Subobject.push_le_iff_le_pull,← d.redMap_image]
 rw [p,T.red_slotRadix_zero_pulse P.B F _ r h (le_refl d)]
 simp
lemma slope (ha:P.B.μ≤a):
  SlopesGE (P.M T a) (P.base r (a-P.B.μ)):=by
 let x:=P.base r (a-P.B.μ)
 let d:=A.shiftP r x
 let f:=T.slotRadix r P.B.μ a P.p
 have:IsIso (A.η.map f):=(P.spoken T).iso_generic_slotRadix _ ha
 have gen:liftCut (imageSubobject f)=⊤:=by
  rw [liftCut_image,Subobject.image_eq_top_iff]; infer_instance
 have ini:SlopesGE (T.slot P.B.μ P.p) 0:=P.slope₀ T
 have q:=(ini.of_epi (factorThruImageSubobject f)).H1_zero
 have low:H1 (d.down (T.slot a P.p):A.C) (-0)≤0:=
  (H1_sub_le_sub (P.radix_down T r ha) (gen.ge.trans' le_top) _).trans q.le
 have c:d.cost=x:=by
  rw [Shift.cost_apply _ (show 0≤x from posPart_nonneg _),Arith.shiftP,A.weight_shiftBase,one_mul]
 rw [d.H1_down (T.slot a P.p),neg_zero,zero_sub,c] at low
 exact low.antisymm (H1_nonneg ..)
lemma m_pos:0<P.m:=FreqBox.mu_pulse_pos ..
lemma nu_pos:0<P.p.nu:=FreqBox.nu_pulse_pos ..
def ceiling (a:ℝ):=
 P.p.nu*(a+T.rates (some F)*P.B.h*P.B.len⁻¹)/P.m
def error (a:ℝ):=deviation (P.M T a) (z.R*a)/P.m
lemma error_bound (ha:P.B.μ≤a):
  P.error T a≤P.ceiling T a-P.base r (a-P.B.μ) + |z.R*a-P.base r (a-P.B.μ)| := by
 let v:=P.base r (a-P.B.μ)
 have floor:H1 (P.M T a) (-v)=0:=P.slope T r ha
 have fee:deg (P.M T a)≤P.ceiling T a*P.m:=by
  rw [ceiling,div_mul_cancel₀ _ P.m_pos.ne']
  exact T.deg_slot_pulse_le ..
 have d:deviation (P.M T a) v=deg (P.M T a)-v*P.m:=by
  rw [deviation,floor,add_zero, ← sub_zero (H0 ..), ← floor,H0_sub_H1,chi,rank]
  ring
 rw [error,div_le_iff₀ P.m_pos]
 refine (deviation_triangle _ _ v).trans ?_
 rw [d,rank,add_mul,sub_mul]
 exact add_le_add_left (sub_le_sub_right fee _) _
def cross (t:ℝ):=(Real.exp P.B.x*(t-P.B.h))⁺
structure Flight (F:Level) (z:TimeAxis) where
 b:ℕ → Block F z
 thin:ThinBox z.t (fun n => (b n).B)
namespace Flight
variable (L:Flight F z)
lemma cross {t:ℝ} (ht:0≤t):
  Tendsto (fun n => (L.b n).cross t) atTop (𝓝 (z.R*t)):=by
 have h:Tendsto (fun n => (L.b n).cross t) atTop (𝓝 (z.R*(t-0))⁺):=
  (L.thin.tendsto_x.rexp.mul (L.thin.tendsto_h.const_sub t)).max tendsto_const_nhds
 rwa [sub_zero,posPart_of_nonneg (mul_nonneg z.R_pos.le ht)] at h
lemma varying_base {s:ℕ → ℝ} {t:ℝ} (hs:Tendsto s atTop (𝓝 t)) (ht:0≤t):
  Tendsto (fun n => (L.b n).base r (s n)) atTop (𝓝 (z.R*t)):=by
 have h:Tendsto (fun n => (L.b n).base r (s n)) atTop (𝓝 (z.R*(t-0*logPeriod r))⁺):=
  (L.thin.tendsto_x.rexp.mul (hs.sub (L.thin.tendsto_h.mul_const _))).max tendsto_const_nhds
 rwa [zero_mul,sub_zero,posPart_of_nonneg (mul_nonneg z.R_pos.le ht)] at h
lemma base {t:ℝ} (ht:0≤t):
  Tendsto (fun n => (L.b n).base r t) atTop (𝓝 (z.R*t)):=
 L.varying_base r tendsto_const_nhds ht
lemma ratio:Tendsto (fun n => (L.b n).p.nu/(L.b n).m) atTop (𝓝 z.R):=
 L.thin.tendsto_nu_div_mu_pulse ..
lemma nu:Tendsto (fun n => (L.b n).p.nu) atTop (𝓝 0):=
 L.thin.tendsto_nu_pulse ..
omit [H.Good A] in
lemma ceiling:
  Tendsto (fun n => (L.b n).ceiling T a) atTop (𝓝 (z.R*a)):=by
 have lim:=L.ratio.mul ((L.thin.tendsto_h_mul_inv.const_mul (T.rates (some F))).const_add a)
 simpa only [Block.ceiling,mul_zero,add_zero,mul_assoc,div_mul_eq_mul_div] using lim
include r in
lemma error (ha:0<a):
  Tendsto (fun n => (L.b n).error T a) atTop (𝓝 0):=by
 have l:=L.thin.tendsto_μ.const_sub a
 rw [sub_zero] at l
 have g:=L.varying_base r l ha.le
 have f:=((L.ceiling T (a:=a)).sub g).add (g.const_sub (z.R*a)).abs
 rw [sub_self,abs_zero,add_zero] at f
 refine squeeze_zero' (.of_forall fun n => div_nonneg (deviation_nonneg ..) (m_pos _).le) ?_ f
 filter_upwards [L.thin.tendsto_μ.eventually (ge_mem_nhds ha)] with n hn
 exact error_bound T _ r hn
end Flight
end Block
end BSD.P2.Edges.Probe
end CurveBSD
end
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
noncomputable section
universe u
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
section
variable {G:Type u} [SmallCategory G] [Abelian G]
 {A B:G} (s:BinSum A B)
lemma jointly {a:Subobject A} {b:Subobject B} {c:Subobject s.pt}
  (hl:Subobject.MapsTo s.inl a c) (hr:Subobject.MapsTo s.inr b c)
  (hf:Subobject.MapsTo s.fst c a) (hs:Subobject.MapsTo s.snd c b):
  c=s.subobj a b:=by
 refine le_antisymm ?_ (sup_le hl hr)
 rw [BinSum.subobj_eq_pull,le_inf_iff, ← Subobject.push_le_iff_le_pull,
  ← Subobject.push_le_iff_le_pull]
 exact ⟨hf,hs⟩
lemma pair_size [Length G] (a:Subobject A) (b:Subobject B):
  size (s.subobj a b)=size a+size b:=
 (len_iso ((s.subSum a b).iso (.std ..))).trans (len_biprod _ _)
lemma pair_inf (a a':Subobject A) (b b':Subobject B):
  s.subobj a b⊓s.subobj a' b'=s.subobj (a⊓a') (b⊓b'):=by
 simp only [BinSum.subobj_eq_pull,Subobject.pull_inf]
 exact inf_inf_inf_comm ..
lemma pair_graph (f:A ⟶ B) (b:Subobject B):
  s.subobj (b.pull f) ⊤=s.subobj ⊥ ⊤ ⊔
   (imageSubobject (s.inl+f ≫ s.inr)⊓s.subobj ⊤ b):=by
 have e:s.inl+f ≫ s.inr=s.lift (𝟙 A) f:=by
  simp only [BinSum.lift,Category.id_comp]
 simp only [e,BinSum.subobj_eq_pull,Subobject.pull_top,inf_top_eq,top_inf_eq,
  Subobject.pull_bot]
 rw [← Subobject.pull_push, ← Subobject.push_pull, ← Subobject.pull_comp _ s.snd,
  BinSum.lift_snd, ← Subobject.push_comp,BinSum.lift_fst,Subobject.push_id]
end
variable {R G:Type u} [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [SmallCategory G] [Abelian G] {F:R ⥤ G} [F.Additive]
  {X Y:R}
variable (F) in
abbrev fork (X Y:R):BinSum (F.obj X) (F.obj Y):=
 { (BinSum.std X Y).image F with
   pt:=F.obj (X ⊞ Y)
   inl:=F.map biprod.inl
   inr:=F.map biprod.inr
   fst:=F.map biprod.fst
   snd:=F.map biprod.snd }
variable (F) in
lemma graph_pull (f:F.obj X ⟶ F.obj Y) (b:Subobject (F.obj Y)):
  sumCut F (b.pull f) (⊤:Subobject (F.obj Y)) =
   sumCut F ⊥ ⊤⊔(graphCut F f⊓sumCut F ⊤ b):=
 pair_graph (fork F X Y) f b
variable (F) in
lemma size_sum [Length G] (a:Subobject (F.obj X)) (b:Subobject (F.obj Y)):
  size (sumCut F a b)=size a+size b:=
 pair_size (fork F X Y) a b
variable [MonoidalCategory R] [MonoidalPreadditive R]
variable (F) in
abbrev prodFork (Z X Y:R):
  BinSum (F.obj (Z ⊗ X)) (F.obj (Z ⊗ Y)):=
 { (BinSum.std X Y).image (tensorLeft Z ⋙ F) with
   pt:=F.obj (Z ⊗ (X ⊞ Y))
   inl:=F.map (Z ◁ biprod.inl)
   inr:=F.map (Z ◁ biprod.inr)
   fst:=F.map (Z ◁ biprod.fst)
   snd:=F.map (Z ◁ biprod.snd) }
variable (c:Cyl F) {Z:R}
omit [Preadditive R] [HasBinaryBiproducts R] [F.Additive] [MonoidalPreadditive R] in
private lemma left_maps (a:Subobject (F.obj Z)) (f:X ⟶ Y):
  Subobject.MapsTo (F.map (Z ◁ f)) (c.left X a) (c.left Y a):=by
 simpa only [id_tensorHom] using c.left_maps f (f:=𝟙 Z) (a:=a) (b:=a)
  (by rw [F.map_id]; exact .id a)
lemma left_split (a:Subobject (F.obj Z)) (X Y:R):
  c.left (X ⊞ Y) a=(prodFork F Z X Y).subobj (c.left X a) (c.left Y a):=by
 refine jointly (prodFork F Z X Y) ?_ ?_ ?_ ?_
 · exact left_maps c a (biprod.inl:X ⟶ X ⊞ Y)
 · exact left_maps c a (biprod.inr:Y ⟶ X ⊞ Y)
 · exact left_maps c a (biprod.fst:X ⊞ Y ⟶ X)
 · exact left_maps c a (biprod.snd:X ⊞ Y ⟶ Y)
noncomputable local instance projection2507L120p1:BsdAux.TypeOf (@preservesBinaryBiproduct_of_preservesBiproduct) := @preservesBinaryBiproduct_of_preservesBiproduct
variable (F) in
lemma push_distrib (Z X Y:R) (a b):
  ((prodFork F Z X Y).subobj a b).push (F.map ((tensorLeft Z).mapBiprod X Y).hom) =
   sumCut F a b:=by
 change (a.push (F.map ((tensorLeft Z).map biprod.inl)) ⊔
   b.push (F.map ((tensorLeft Z).map biprod.inr))).push _=_
 rw [Subobject.push_sup, ← Subobject.push_comp, ← Subobject.push_comp,
  ← F.map_comp, ← F.map_comp]
 let T:=tensorLeft Z
 have l:T.map biprod.inl ≫ (T.mapBiprod X Y).hom=biprod.inl:=by
  rw [T.mapBiprod_hom]
  ext <;> simp [← T.map_comp]
 have r:T.map biprod.inr ≫ (T.mapBiprod X Y).hom=biprod.inr:=by
  rw [T.mapBiprod_hom]
  ext <;> simp [← T.map_comp]
 rw [l,r,sumCut]
 rfl
variable [SymmetricCategory R]
lemma right_split (Z:R) (a:Subobject (F.obj X)) (b:Subobject (F.obj Y)):
  c.right Z (sumCut F a b)=(prodFork F Z X Y).subobj (c.right Z a) (c.right Z b):=by
 rw [sumCut,Cyl.right_sup,Cyl.right_push,Cyl.right_push]
 rfl
lemma rect_split (z:Subobject (F.obj Z)) (a:Subobject (F.obj X))
  (b:Subobject (F.obj Y)):
  c.rect z (sumCut F a b)=(prodFork F Z X Y).subobj (c.rect z a) (c.rect z b):=by
 rw [Cyl.rect,left_split,right_split,pair_inf]
 rfl
end Election
end BSD.H.Bundles
end
noncomputable section
universe u
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
structure Trial (P:Setup) where
 J:P.R
 g:Angle P J
 l:P.Cut J
 u:P.Cut J
 lt:l<u
 err:ℝ
 err_pos:0<err
 err_le:err≤1
 band:g.d.Band l u err
namespace Trial
variable {P:Setup} (t:Trial P) {X Y Z:P.R}
open Functor.LaxMonoidal
lemma exists_trial (P:Setup) {e:ℝ} (he:0<e) (he':e≤1):
  ∃ t:Trial P,t.err=e:=by
 let X:=𝟙_ P.R
 let g:Angle P X:=⟨P.base X,[],0⟩
 refine ⟨⟨X,g,⊥,⊤, ?_,e,he,he', ?_⟩,rfl⟩
 · refine lt_of_le_of_ne bot_le fun h ↦ ?_
   have h':=congrArg size h
   rw [P.size_top,P.unit,size_bot] at h'
   exact zero_ne_one h'
 · rw [show g.d=P.d (P.base X) by simp [g,Angle.d]]
   exact Degree.band_full (P.ready.base_nonpos X) (P.ready.base_top X) he.le
def S:=Subobject.grade t.l t.u
def m:=size t.u-size t.l
lemma pos:0<t.m:=sub_pos.mpr (size_strictMono t.lt)
lemma len_S:len t.S=t.m:=by
 rw [S,len_grade,dirDist,inf_of_le_right t.lt.le]
 rfl
abbrev M:=pref P.F t.S
abbrev Cut (X:P.R):=Subobject (t.M.obj X)
lemma len_M (X:P.R):len (t.M.obj X)=t.m*P.m X:=by
 rw [pref_obj,len_tensor,len_S,Setup.m]
lemma top_size (X:P.R):size (⊤:t.Cut X)=t.m*P.m X:=by
 rw [size_top,len_M]
abbrev c:=Cyl.byObject P.F t.S
lemma left (Y:P.R) (a:t.Cut X):
  size (t.c.left Y a)=size a*P.m Y:=
 Cyl.size_byObject_left ..
lemma right (X:P.R) (b:t.Cut Y):
  size (t.c.right X b)=P.m X*size b:=
 Cyl.size_byObject_right ..
def old (a:P.Cut X):t.Cut X:=(⊤:Subobject t.S).tensor a
lemma old_top (X:P.R):t.old (⊤:P.Cut X)=⊤:=Subobject.tensor_top_top ..
lemma old_bot (X:P.R):t.old (⊥:P.Cut X)=⊥:=Subobject.tensor_bot ..
lemma left_old (Y:P.R) (a:P.Cut X):
  t.c.left Y (t.old a)=t.old (P.c.left Y a):=by
 rw [old,Cyl.byObject_left_tensor,Cyl.ofBraided_left,old]
lemma right_old (X:P.R) (b:P.Cut Y):
  t.c.right X (t.old b)=t.old (P.c.right X b):=by
 rw [old,Cyl.byObject_right_tensor,Cyl.ofBraided_right,old]
lemma rect_old (a:t.Cut X) (b:P.Cut Y):
  size (t.c.rect a (t.old b))=size a*size b:=
 Cyl.size_byObject_rect_right ..
def k:t.S ⟶ t.l.quot:=Subobject.gradeι t.l t.u
instance:Mono t.k:=inferInstanceAs (Mono (Subobject.gradeι t.l t.u))
def raw (a:t.Cut X):Subobject (P.F.obj t.J ⊗ P.F.obj X):=
 (a.push (t.k ▷ P.F.obj X)).pull (t.l.proj ▷ P.F.obj X)
def lift (a:t.Cut X):P.Cut (t.J ⊗ X):=
 (t.raw a).push (μ P.F t.J X)
lemma lift_inf (a b:t.Cut X):t.lift (a⊓b)=t.lift a⊓t.lift b:=by
 simp only [lift,raw,Subobject.push_inf,Subobject.pull_inf]
lemma lift_sup (a b:t.Cut X):t.lift (a⊔b)=t.lift a⊔t.lift b:=by
 simp only [lift,raw,Subobject.push_sup,Subobject.pull_sup]
lemma lift_le_iff {a b:t.Cut X}:t.lift a≤t.lift b ↔ a≤b:=by
 rw [lift,lift,raw,raw,Subobject.push_le_push_iff,Subobject.pull_le_pull_iff,
  Subobject.push_le_push_iff]
lemma lift_old (a:P.Cut X):
  t.lift (t.old a)=P.c.left X t.l⊔P.c.rect t.u a:=by
 have h:imageSubobject t.k=t.u.push t.l.proj:=Subobject.image_gradeι ..
 rw [lift,raw,old,Subobject.push_tensor_whiskerRight,Subobject.push_top,h,
  ← Subobject.push_tensor_whiskerRight,Subobject.pull_push,Subobject.kernel_whiskerRight,
  Subobject.kernel_proj,Subobject.push_sup,Cyl.ofBraided_rect,Cyl.ofBraided_left_eq]
lemma lift_bot (X:P.R):t.lift (⊥:t.Cut X)=P.c.left X t.l:=by
 rw [← t.old_bot,lift_old,Cyl.rect_bot,sup_bot_eq]
lemma lift_top (X:P.R):t.lift (⊤:t.Cut X)=P.c.left X t.u:=by
 rw [← t.old_top,lift_old,Cyl.rect_top,sup_of_le_right (P.c.left_mono _ t.lt.le)]
lemma lo (a:t.Cut X):P.c.left X t.l≤t.lift a:=by
 rw [← t.lift_bot,lift_le_iff]
 exact bot_le
lemma hi (a:t.Cut X):t.lift a≤P.c.left X t.u:=by
 rw [← t.lift_top,lift_le_iff]
 exact le_top
lemma lift_cont:Continuous (t.lift (X:=X)):=
 (continuous_push _).comp ((continuous_pull _).comp (continuous_push _))
lemma size_lift (a:t.Cut X):
  size (t.lift a)=size a+size t.l*P.m X:=by
 rw [lift,raw,size_push_of_mono,size_pull]
 have h:imageSubobject (t.l.proj ▷ P.F.obj X)=⊤:=
  Subobject.image_eq_top_iff.mpr inferInstance
 rw [h,top_inf_eq,Subobject.kernel_whiskerRight,Subobject.kernel_proj,
  size_tensor,size_top,size_push_of_mono,add_comm,Setup.m]
private lemma onto {A B C D:P.G} (i:A ⟶ B) (q:C ⟶ B) (f:C ⟶ D) [IsIso f]
  (z:Subobject D)
  (h:(((⊥:Subobject A).push i).pull q).push f≤z)
  (k:z≤(((⊤:Subobject A).push i).pull q).push f):
  ∃ a:Subobject A,((a.push i).pull q).push f=z:=by
 rw [Subobject.push_bot,Subobject.pull_bot,Subobject.push_le_iff_le_pull] at h
 rw [← Subobject.pull_le_pull_iff f,Subobject.pull_push_of_mono,Subobject.push_top,
  ← Subobject.push_le_iff_le_pull] at k
 refine ⟨((z.pull f).push q).pull i, ?_⟩
 rw [Subobject.push_pull_of_le k,Subobject.pull_push,sup_of_le_right h,
  Subobject.push_pull_of_epi]
lemma lift_onto {z:P.Cut (t.J ⊗ X)}
  (h:P.c.left X t.l≤z) (k:z≤P.c.left X t.u) : ∃ a,t.lift a=z:=by
 rw [← lift_bot] at h
 rw [← lift_top] at k
 exact onto _ _ _ _ h k
lemma lift_maps (a:t.Cut X) (b:t.Cut Y) (f:X ⟶ Y):
  Subobject.MapsTo (P.F.map (t.J ◁ f)) (t.lift a) (t.lift b) ↔
   Subobject.MapsTo (t.M.map f) a b:=by
 rw [lift,lift,raw,raw,Subobject.MapsTo, ← Subobject.push_comp,
  ← μ_natural_right,Subobject.push_comp,Subobject.push_le_push_iff,
  ← Subobject.push_le_iff_le_pull, ← Subobject.push_comp,whisker_exchange,
  Subobject.push_comp,Subobject.push_pull_of_epi, ← Subobject.push_comp,
  ← whisker_exchange,Subobject.push_comp,Subobject.push_le_push_iff]
 rfl
lemma lift_push (a:t.Cut X) (i:X ≅ Y):
  (t.lift a).push (P.F.map (t.J ◁ i.hom))=t.lift (a.push (t.M.map i.hom)):=by
 apply le_antisymm
 · exact (t.lift_maps ..).mpr (.push ..)
 · rw [← Subobject.push_le_push_iff (P.F.map (t.J ◁ i.inv)),
    ← Subobject.push_comp, ← Functor.map_comp, ← whiskerLeft_comp,Iso.hom_inv_id,
    whiskerLeft_id,CategoryTheory.Functor.map_id,Subobject.push_id]
   apply (t.lift_maps ..).mpr
   rw [Subobject.MapsTo, ← Subobject.push_comp, ← Functor.map_comp,Iso.hom_inv_id,
    CategoryTheory.Functor.map_id,Subobject.push_id]
private lemma extend_push {A B:P.G} (f:A ⟶ B) (Y:P.R)
  (u:Subobject (A ⊗ P.F.obj X)):
  ((Cyl.byObject P.F A).left Y u).push (f ▷ P.F.obj (X ⊗ Y)) =
   (Cyl.byObject P.F B).left Y (u.push (f ▷ P.F.obj X)):=by
 rw [Cyl.byObject_left,Cyl.prefIso_hom, ← Subobject.push_comp,
  Category.assoc,whisker_exchange, ← associator_naturality_left_assoc,
  Subobject.push_comp,Subobject.push_tensor_whiskerRight,
  Cyl.byObject_left,Cyl.prefIso_hom]
private lemma raw_left_le (a:t.Cut X) (Y:P.R):
  (Cyl.byObject P.F (P.F.obj t.J)).left Y (t.raw a)≤t.raw (t.c.left Y a):=by
 rw [raw,raw, ← Subobject.push_le_iff_le_pull,extend_push,extend_push,
  Subobject.push_pull_of_epi]
private lemma left_raw (a:t.Cut X) (Y:P.R):
  (P.c.left Y (t.lift a)).push (P.F.map (α_ t.J X Y).hom) =
   ((Cyl.byObject P.F (P.F.obj t.J)).left Y (t.raw a)).push (μ P.F t.J (X ⊗ Y)):=by
 rw [lift,Cyl.ofBraided_left_eq, ← Subobject.push_tensor_whiskerRight,
  ← Subobject.push_comp (μ P.F (t.J ⊗ X) Y), ← Subobject.push_comp,
  associativity,Cyl.byObject_left,Cyl.prefIso_hom, ← Subobject.push_comp,
  Category.assoc]
lemma lift_left (a:t.Cut X) (Y:P.R):
  (P.c.left Y (t.lift a)).push (P.F.map (α_ t.J X Y).hom) =
   t.lift (t.c.left Y a):=by
 have h:(P.c.left Y (t.lift a)).push (P.F.map (α_ t.J X Y).hom) ≤
   t.lift (t.c.left Y a):=by
  rw [left_raw,lift]
  exact Subobject.push_mono _ (raw_left_le ..)
 by_contra hn
 apply (size_strictMono (lt_of_le_of_ne h hn)).ne
 rw [size_push_of_mono,P.left,size_lift,size_lift,t.left]
 have hm:P.m (X ⊗ Y)=P.m X*P.m Y:=by
  rw [← P.size_top, ← P.c.left_top,P.left,P.size_top]
 rw [hm,add_mul,mul_assoc]
end Trial
end Election
end BSD.H.Bundles
end
noncomputable section
universe u
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
namespace Trial
variable {P:Setup} (t:Trial P) {X Y Z:P.R}
lemma rat_lo (x:P.Mark X):
  (t.g.times x).d.Rat (t.lift (⊥:t.Cut X)):=by
 rw [lift_bot]
 exact t.g.rat_left x t.band.low
lemma rat_hi (x:P.Mark X):
  (t.g.times x).d.Rat (t.lift (⊤:t.Cut X)):=by
 rw [lift_top]
 exact t.g.rat_left x t.band.high
def d (x:P.Mark X):Degree (t.Cut X):=
 (t.g.times x).d.pull t.lift t.lift_cont t.lift_inf t.lift_sup
  (t.rat_lo x) (t.rat_hi x)
lemma apply (x:P.Mark X) (a):
  t.d x a=(t.g.times x).d (t.lift a) + ↑(-(t.g.times x).d.val (t.lift ⊥)):=by
 rw [d,Degree.pull_apply]
lemma rat (x:P.Mark X) (a):(t.d x).Rat a ↔ (t.g.times x).d.Rat (t.lift a):=by
 rw [d,Degree.pull_rat]
lemma val (x:P.Mark X) {a} (ha:(t.d x).Rat a):
  (t.d x).val a=(t.g.times x).d.val (t.lift a)-(t.g.times x).d.val (t.lift ⊥):=by
 rw [d,Degree.pull_val]
 exact (t.rat _ _).mp ha
lemma invariant {x:P.Mark X} {y:P.Mark Y} {i:X ≅ Y}
  (hi:P.D.Structural x y i) (a:t.Cut X):
  t.d y (a.push (t.M.map i.hom))=t.d x a:=by
 have h (b):
   (t.g.times y).d (t.lift (b.push (t.M.map i.hom)))=(t.g.times x).d (t.lift b):=by
  rw [← t.lift_push,t.g.times_invariant hi]
 rw [apply,apply,h]
 have h₀:=h ⊥
 rw [Subobject.push_bot] at h₀
 simp only [Degree.val,h₀]
private lemma lift_sum (a:t.Cut X) (b:t.Cut Y):
  t.lift (sumCut t.M a b)=(prodFork P.F t.J X Y).subobj (t.lift a) (t.lift b):=
 jointly (prodFork P.F t.J X Y)
  ((t.lift_maps _ _ biprod.inl).mpr ((fork t.M X Y).mapsTo_inl a b))
  ((t.lift_maps _ _ biprod.inr).mpr ((fork t.M X Y).mapsTo_inr a b))
  ((t.lift_maps _ _ biprod.fst).mpr ((fork t.M X Y).mapsTo_fst a b))
  ((t.lift_maps _ _ biprod.snd).mpr ((fork t.M X Y).mapsTo_snd a b))
private lemma score_sum (p:Tilt (P.Cut Z))
  (a:P.Cut (Z ⊗ X)) (b:P.Cut (Z ⊗ Y)):
  (p.via (P.c.left _)).score ((prodFork P.F Z X Y).subobj a b) =
   (p.via (P.c.left X)).score a+(p.via (P.c.left Y)).score b:=by
 induction p with
 | nil => simp
 | cons i p ih =>
   simp only [Tilt.via_cons,Tilt.score_cons]
   rw [ih,left_split,pair_inf,pair_size,mul_add]
   exact add_add_add_comm _ _ _ _
private lemma angle_sum (g:Angle P Z) (x:P.Mark X) (y:P.Mark Y)
  (a:P.Cut (Z ⊗ X)) (b:P.Cut (Z ⊗ Y)):
  (g.times (P.D.add x y)).d ((prodFork P.F Z X Y).subobj a b) =
   (g.times x).d a+(g.times y).d b:=by
 have h:=P.scheme.invariant (P.ready.distrib_left g.mark x y) ((prodFork P.F Z X Y).subobj a b)
 erw [push_distrib P.F Z X Y a b,P.scheme.sum] at h
 rw [Angle.apply,Angle.apply,Angle.apply]
 simp only [Angle.times,Angle.cost]
 rw [← h,score_sum,pair_size,mul_add, ← sub_add_sub_comm,WithBot.coe_add]
 exact add_add_add_comm _ _ _ _
lemma sum (x:P.Mark X) (y:P.Mark Y) (a:t.Cut X) (b:t.Cut Y):
  t.d (P.D.add x y) (sumCut t.M a b)=t.d x a+t.d y b:=by
 have e (a b):
   (t.g.times (P.D.add x y)).d (t.lift (sumCut t.M a b)) =
    (t.g.times x).d (t.lift a)+(t.g.times y).d (t.lift b):=by
  rw [lift_sum,angle_sum]
 have e₀:
   (t.g.times (P.D.add x y)).d.val (t.lift ⊥) =
    (t.g.times x).d.val (t.lift ⊥)+(t.g.times y).d.val (t.lift ⊥):=by
  rw [← WithBot.coe_eq_coe,WithBot.coe_add,(t.rat_lo _).coe,(t.rat_lo _).coe,
   (t.rat_lo _).coe, ← e]
  simp [sumCut]
 rw [apply,e,e₀,neg_add,WithBot.coe_add,apply,apply]
 exact add_add_add_comm _ _ _ _
def scheme:Scheme P.D t.M where
 degree:=t.d
 invariant:=t.invariant
 sum:=t.sum
lemma degree_old (x:P.Mark X) {a:P.Cut X} (ha:(P.d x).Rat a):
  t.d x (t.old a) = ↑(t.m*(P.d x).val a):=by
 obtain ⟨h,k⟩:=t.g.tile x t.lt.le t.band.low t.band.high ha
 rw [t.band.center,sub_self,zero_mul,zero_add] at k
 rw [apply,lift_old,lift_bot, ← h.coe, ← WithBot.coe_add, ← sub_eq_add_neg,k,m]
lemma rat_old (x:P.Mark X) {a} (ha:(P.d x).Rat a):
  (t.d x).Rat (t.old a):=Degree.rat_of_le (t.degree_old x ha).ge
lemma val_old (x:P.Mark X) {a} (ha:(P.d x).Rat a):
  (t.d x).val (t.old a)=t.m*(P.d x).val a:=by
 rw [← WithBot.coe_eq_coe,(t.rat_old x ha).coe,t.degree_old x ha]
lemma top (x:P.Mark X):(t.d x).val ⊤=t.m*(P.d x).val ⊤:=by
 rw [← t.old_top,t.val_old x (P.d x).rat_top]
private lemma lift_degree_left (x:P.Mark X) (y:P.Mark Y) {a} (ha:(t.d x).Rat a):
  (t.g.times (P.mul x y)).d (t.lift (t.c.left Y a)) =
   ↑((t.g.times x).d.val (t.lift a)*P.m Y+size (t.lift a)*(P.d y).val ⊤):=by
 rw [← t.lift_left,Angle.times_assoc,Angle.left _ _ ((t.rat x _).mp ha)]
lemma degree_left (x:P.Mark X) (y:P.Mark Y) {a} (ha:(t.d x).Rat a):
  t.d (P.mul x y) (t.c.left Y a) =
   ↑((t.d x).val a*P.m Y+size a*(P.d y).val ⊤):=by
 have h:
   (t.g.times (P.mul x y)).d.val (t.lift ⊥) =
    (t.g.times x).d.val (t.lift ⊥)*P.m Y+size (t.lift (⊥:t.Cut X))*(P.d y).val ⊤:=by
  rw [← WithBot.coe_eq_coe,(t.rat_lo _).coe, ← t.lift_degree_left x y (t.d x).rat_bot,
   Cyl.left_bot]
 rw [apply,t.lift_degree_left x y ha,h,val _ _ ha, ← WithBot.coe_add,
  WithBot.coe_eq_coe,size_lift,size_lift,size_bot]
 ring
lemma degree_right (x:P.Mark X) (y:P.Mark Y) {b} (hb:(t.d y).Rat b):
  t.d (P.mul x y) (t.c.right X b) =
   ↑((t.d y).val b*P.m X+size b*(P.d x).val ⊤):=by
 rw [Cyl.right,t.invariant (P.D.braid y x),t.degree_left y x hb]
lemma rat_left (x:P.Mark X) (y:P.Mark Y) {a} (ha:(t.d x).Rat a):
  (t.d (P.mul x y)).Rat (t.c.left Y a):=
 Degree.rat_of_le (t.degree_left x y ha).ge
lemma rat_right (x:P.Mark X) (y:P.Mark Y) {b} (hb:(t.d y).Rat b):
  (t.d (P.mul x y)).Rat (t.c.right X b):=
 Degree.rat_of_le (t.degree_right x y hb).ge
lemma val_left (x:P.Mark X) (y:P.Mark Y) {a} (ha:(t.d x).Rat a):
  (t.d (P.mul x y)).val (t.c.left Y a) =
   (t.d x).val a*P.m Y+size a*(P.d y).val ⊤:=by
 rw [← WithBot.coe_eq_coe,(t.rat_left x y ha).coe,t.degree_left x y ha]
lemma val_right (x:P.Mark X) (y:P.Mark Y) {b} (hb:(t.d y).Rat b):
  (t.d (P.mul x y)).val (t.c.right X b) =
   (t.d y).val b*P.m X+size b*(P.d x).val ⊤:=by
 rw [← WithBot.coe_eq_coe,(t.rat_right x y hb).coe,t.degree_right x y hb]
lemma base_support (X:P.R):(t.d (P.base X)).Supported (-t.err) t.err:=by
 rw [Degree.support_iff]
 intro a ha
 have h:=(t.g.band X t.band).bound (t.lift a) (t.lo a) (t.hi a)
  ((t.rat _ _).mp ha)
 rw [← t.lift_top, ← t.lift_bot,size_lift,size_lift,size_lift,size_bot] at h
 rw [t.val _ ha,t.val _ (t.d (P.base X)).rat_top,sub_sub_sub_cancel_right]
 rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,sub_zero] at h
 exact h
lemma variation (x y:P.Mark X):
  ∃ r,0≤r ∧ ∀ t:Trial P,(t.d x).CostLe (t.d y) r:=by
 obtain ⟨r,hr,h⟩:=P.ready.variation x y
 refine ⟨r,hr,fun t ↦ ?_⟩
 have w:=t.g.costLe x y (h _ t.g.mark)
 have e (a):(t.d x).Rat a ↔ (t.d y).Rat a:=by rw [rat,rat,w.rat]
 refine ⟨e,fun {a b} le ha hb ↦ ?_⟩
 have k:=w.bound (t.lift_le_iff.mpr le) ((t.rat x a).mp ha) ((t.rat x b).mp hb)
 rw [size_lift,size_lift,add_sub_add_right_eq_sub] at k
 rw [t.val x hb,t.val x ha,t.val y ((e b).mp hb),t.val y ((e a).mp ha),
  sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
 exact k
lemma bounds (x:P.Mark X):
  ∃ r,0≤r ∧ ∀ t:Trial P,(t.d x).Supported (-r) r:=by
 obtain ⟨r,hr,h⟩:=variation (P.base X) x
 refine ⟨1+r,add_nonneg (by norm_num) hr,fun t ↦ ?_⟩
 exact ((h t).support (t.base_support X)).mono (by linarith only [t.err_le])
  (by linarith only [t.err_le])
end Trial
end Election
end BSD.H.Bundles
end
end CurveBSD
end
noncomputable section
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
namespace Trial
variable {P:Setup} (t:Trial P) {X Y Z:P.R}
def bump (x:P.Mark X) (p:Tilt (t.Cut X)) (r:ℝ):Angle P (t.J ⊗ X):=
 (t.g.times x).bump (p.via t.lift) r
lemma bump_push (x:P.Mark X) (p:Tilt (t.Cut X)) (r:ℝ) (y:P.Mark Y) (a):
  (t.bump (P.mul x y) (p.via (t.c.left Y)) r).d (a.push (P.F.map (α_ t.J X Y).hom)) =
   ((t.bump x p r).times y).d a:=by
 refine Angle.invariant (g:=(t.bump x p r).times y)
  (h:=t.bump (P.mul x y) (p.via (t.c.left Y)) r)
  (P.D.alpha t.g.mark x y) ?_ rfl a
 simp only [bump,Angle.bump,Angle.times,Tilt.via_append,Tilt.via_via,
  Function.comp_def,Cyl.left_assoc,t.lift_left]
lemma bump_rat (x:P.Mark X) (p:Tilt (t.Cut X)) (r:ℝ) (a):
  (t.bump x p r).d.Rat (t.lift a) ↔ (((t.d x).tilt p).tax r).Rat a:=by
 simp only [bump,Angle.bump_d,Degree.tax_rat,Degree.tilt_rat,t.rat]
private lemma score_lift (p:Tilt (t.Cut X)) (a):
  (p.via t.lift).score (t.lift a) =
   p.score a+p.weight*(size t.l*P.m X):=by
 induction p with
 | nil => simp
 | cons i p ih =>
   simp only [Tilt.via_cons,Tilt.score_cons,ih,Tilt.weight_cons,← lift_inf,size_lift]
   ring
private lemma bump_val (x:P.Mark X) (p:Tilt (t.Cut X)) (r:ℝ)
  {a} (ha:(((t.d x).tilt p).tax r).Rat a):
  (t.bump x p r).d.val (t.lift a) =
   (((t.d x).tilt p).tax r).val a +
   ((t.g.times x).d.val (t.lift ⊥)+(p.weight-r)*(size t.l*P.m X)):=by
 rw [Degree.tax_rat,Degree.tilt_rat] at ha
 have h:=(t.rat _ _).mp ha
 rw [bump,Angle.bump_d,Degree.tax_val _ _ (h.tilt _),Degree.tax_val _ _ (ha.tilt _),
  Degree.tilt_val _ _ h,Degree.tilt_val _ _ ha,val _ _ ha,size_lift,score_lift]
 ring
lemma bump_diff (x:P.Mark X) (p:Tilt (t.Cut X)) (r:ℝ)
  {a b} (ha:(((t.d x).tilt p).tax r).Rat a) (hb:(((t.d x).tilt p).tax r).Rat b):
  (t.bump x p r).d.val (t.lift a)-(t.bump x p r).d.val (t.lift b) =
   (((t.d x).tilt p).tax r).val a-(((t.d x).tilt p).tax r).val b:=by
 rw [bump_val _ _ _ _ ha,bump_val _ _ _ _ hb,add_sub_add_right_eq_sub]
lemma bump_band (x:P.Mark X) (p:Tilt (t.Cut X)) (r:ℝ) {a b e}
  (h:(((t.d x).tilt p).tax r).Band a b e):
  (t.bump x p r).d.Band (t.lift a) (t.lift b) e where
 le:=t.lift_le_iff.mpr h.le
 low:=(t.bump_rat ..).mpr h.low
 high:=(t.bump_rat ..).mpr h.high
 center:=by rw [← sub_eq_zero,t.bump_diff x p r h.low h.high,h.center,sub_self]
 bound z h₁ h₂ hz:=by
  obtain ⟨z,rfl⟩:=t.lift_onto ((t.lo _).trans h₁) (h₂.trans (t.hi _))
  rw [lift_le_iff] at h₁ h₂
  rw [bump_rat] at hz
  rw [size_lift,size_lift,size_lift,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,
   t.bump_diff x p r h.high hz,t.bump_diff x p r hz h.low]
  exact h.bound z h₁ h₂ hz
def axis {B:P.R} (b:P.Mark B) (p:Tilt (t.Cut B)) (x:P.Mark X):
  Degree (t.Cut (B ⊗ X)):=
 (t.d (P.mul b x)).tilt (p.via (t.c.left X))
structure Step {B:P.R} (b:P.Mark B) (p:Tilt (t.Cut B)) where
 low:t.Cut B
 high:t.Cut B
 lt:low<high
 r:ℝ
 band:(((t.d b).tilt p).tax r).Band low high t.err
namespace Step
variable {t} {B:P.R} {b:P.Mark B} {p:Tilt (t.Cut B)} (k:Step t b p)
abbrev new:Trial P where
 J:=t.J ⊗ B
 g:=t.bump b p k.r
 l:=t.lift k.low
 u:=t.lift k.high
 lt:=lt_of_le_not_ge (t.lift_le_iff.mpr k.lt.le)
  (fun h ↦ k.lt.not_ge (t.lift_le_iff.mp h))
 err:=t.err
 err_pos:=t.err_pos
 err_le:=t.err_le
 band:=t.bump_band b p k.r k.band
lemma mass:k.new.m=size k.high-size k.low:=by
 change size (t.lift _)-size (t.lift _)=_
 rw [size_lift,size_lift,add_sub_add_right_eq_sub]
abbrev L (X:P.R):=t.c.left X k.low
abbrev U (X:P.R):=t.c.left X k.high
lemma le (X:P.R):k.L X≤k.U X:=t.c.left_mono X k.lt.le
def rot (a:k.new.Cut X):P.Cut (t.J ⊗ B ⊗ X):=
 (k.new.lift a).push (P.F.map (α_ t.J B X).hom)
lemma rot_le {a b':k.new.Cut X}:
  k.rot a≤k.rot b' ↔ a≤b':=by
 rw [rot,rot,Subobject.push_le_push_iff,lift_le_iff]
lemma rot_inj:Function.Injective (k.rot (X:=X)):=
 fun _ _ h ↦ le_antisymm (k.rot_le.mp h.le) (k.rot_le.mp h.ge)
lemma rot_bot (X:P.R):k.rot (⊥:k.new.Cut X)=t.lift (k.L X):=by
 rw [rot,lift_bot]
 exact t.lift_left k.low X
lemma rot_top (X:P.R):k.rot (⊤:k.new.Cut X)=t.lift (k.U X):=by
 rw [rot,lift_top]
 exact t.lift_left k.high X
lemma rot_onto {z:t.Cut (B ⊗ X)} (h:k.L X≤z) (h':z≤k.U X):
  ∃ a,k.rot a=t.lift z:=by
 rw [← t.lift_le_iff, ← k.rot_bot,rot,Subobject.push_le_iff_le_pull,lift_bot] at h
 rw [← t.lift_le_iff, ← k.rot_top,rot,
  ← Subobject.pull_le_pull_iff (P.F.map (α_ t.J B X).hom),
  Subobject.pull_push_of_mono,lift_top] at h'
 obtain ⟨a,ha⟩:=k.new.lift_onto h h'
 exact ⟨a,by rw [rot,ha,Subobject.push_pull_of_epi]⟩
lemma rot_maps (a:k.new.Cut X) (b':k.new.Cut Y) (f:X ⟶ Y):
  Subobject.MapsTo (P.F.map (t.J ◁ B ◁ f)) (k.rot a) (k.rot b') ↔
   Subobject.MapsTo (k.new.M.map f) a b':=by
 rw [rot,rot,Subobject.MapsTo, ← Subobject.push_comp, ← P.F.map_comp,
  ← associator_naturality_right,P.F.map_comp,Subobject.push_comp,
  Subobject.push_le_push_iff]
 exact k.new.lift_maps a b' f
def turn (z:t.Cut (B ⊗ X)) (Y:P.R):t.Cut (B ⊗ X ⊗ Y):=
 (t.c.left Y z).push (t.M.map (α_ B X Y).hom)
lemma rot_left {a:k.new.Cut X} {z} (h:k.rot a=t.lift z) (Y:P.R):
  k.rot (k.new.c.left Y a)=t.lift (turn z Y):=by
 rw [turn, ← t.lift_push, ← t.lift_left, ← h,rot,rot, ← k.new.lift_left,
  Cyl.left_push]
 simp only [← Subobject.push_comp, ← P.F.map_comp,Category.assoc]
 rw [pentagon]
def bar (z:t.Cut (B ⊗ X)):t.Cut (B ⊗ X):=k.L X⊔(k.U X⊓z)
lemma bar_lo (z:t.Cut (B ⊗ X)):k.L X≤k.bar z:=le_sup_left
lemma bar_hi (z:t.Cut (B ⊗ X)):k.bar z≤k.U X:=
 sup_le (k.le X) inf_le_left
private lemma absorb {Λ:Type*} [Lattice Λ] [IsModularLattice Λ]
  {l L U u:Λ} (h:l≤L) (i:L≤U) (j:U≤u) (w:Λ):
  L⊔U⊓w=L⊔U⊓(l⊔u⊓w):=by
 rw [inf_comm U (l⊔_),sup_inf_assoc_of_le _ (h.trans i), ← sup_assoc,
  sup_of_le_left h,inf_comm _ U, ← inf_assoc,inf_of_le_left j]
lemma rot_old (a:P.Cut X):
  k.rot (k.new.old a)=t.lift (k.bar (t.c.right B (t.old a))):=by
 rw [rot,lift_old,Subobject.push_sup,Cyl.rect,Subobject.push_inf]
 have h:=t.lift_left k.low X
 have i:=t.lift_left k.high X
 rw [h,i,Cyl.right_assoc,right_old,bar,lift_sup,lift_inf,lift_old,Cyl.rect]
 exact absorb (t.lo _) (t.lift_le_iff.mpr (k.le X)) (t.hi _) _
def grade (z:t.Cut (B ⊗ X)):k.new.Cut X:=
 (k.rot_onto (k.bar_lo z) (k.bar_hi z)).choose
lemma rot_grade (z:t.Cut (B ⊗ X)):
  k.rot (k.grade z)=t.lift (k.bar z):=
 (k.rot_onto (k.bar_lo z) (k.bar_hi z)).choose_spec
lemma grade_mono:Monotone (k.grade (X:=X)):=by
 intro z z' h
 rw [← k.rot_le,rot_grade,rot_grade,lift_le_iff]
 exact sup_le_sup le_rfl (inf_le_inf le_rfl h)
private lemma size_change {a a':k.new.Cut X} {z z'}
  (h:k.rot a=t.lift z) (h':k.rot a'=t.lift z'):
  size a-size a'=size z-size z':=by
 have e:=congrArg₂ (· - ·) (congrArg size h) (congrArg size h')
 simpa only [rot,size_push_of_mono,k.new.size_lift a,k.new.size_lift a',
  t.size_lift,add_sub_add_right_eq_sub] using e
lemma size_grade_bar (z:t.Cut (B ⊗ X)):
  size (k.grade z)=size (k.bar z)-size (k.L X):=by
 simpa only [size_bot,sub_zero] using k.size_change (k.rot_grade z) (k.rot_bot X)
lemma size_grade (z:t.Cut (B ⊗ X)):
  size (k.grade z)=size (k.U X⊓z)-size (k.L X⊓z):=by
 rw [size_grade_bar,bar]
 have h:=size_inf_add_size_sup (k.L X) (k.U X⊓z)
 rw [← inf_assoc,inf_of_le_left (k.le X)] at h
 linarith only [h]
private lemma left_maps (z:t.Cut B) (f:X ⟶ Y):
  Subobject.MapsTo (t.M.map (B ◁ f)) (t.c.left X z) (t.c.left Y z):=by
 simpa only [id_tensorHom] using t.c.left_maps f (f:=𝟙 B) (a:=z) (b:=z)
  (by rw [t.M.map_id]; exact .id z)
lemma grade_maps {z:t.Cut (B ⊗ X)} {z':t.Cut (B ⊗ Y)} {f:X ⟶ Y}
  (h:Subobject.MapsTo (t.M.map (B ◁ f)) z z'):
  Subobject.MapsTo (k.new.M.map f) (k.grade z) (k.grade z'):=by
 rw [← rot_maps,rot_grade,rot_grade,lift_maps]
 exact (left_maps k.low f).sup ((left_maps k.high f).inf h)
lemma turn_bar (z:t.Cut (B ⊗ X)) (Y:P.R):
  turn (k.bar z) Y=k.bar (turn z Y):=by
 simp only [turn,bar,L,U,Cyl.left_sup,Cyl.left_inf,Subobject.push_sup,
  Subobject.push_inf]
 exact congrArg₂ (· ⊔ ·) (t.c.left_assoc X Y k.low)
  (congrArg₂ (· ⊓ ·) (t.c.left_assoc X Y k.high) rfl)
lemma grade_turn (z:t.Cut (B ⊗ X)) (Y:P.R):
  k.grade (turn z Y)=k.new.c.left Y (k.grade z):=by
 apply k.rot_inj
 rw [rot_grade,rot_left k (k.rot_grade z),turn_bar]
def dot (a:t.Cut X):k.new.Cut X:=
 k.grade (t.c.right B a)
lemma dot_old (a:P.Cut X):k.dot (t.old a)=k.new.old a:=by
 apply k.rot_inj
 rw [dot,rot_grade,rot_old]
lemma dot_pull (f:X ⟶ Y) (a:t.Cut Y):
  k.dot (a.pull (t.M.map f))≤(k.dot a).pull (k.new.M.map f):=by
 rw [dot,dot,Cyl.right_pull, ← Subobject.push_le_iff_le_pull]
 exact k.grade_maps (.pull _ _)
lemma dot_left (Y:P.R) (a:t.Cut X):
  k.dot (t.c.left Y a)=k.new.c.left Y (k.dot a):=by
 rw [dot,dot, ← grade_turn,turn,Cyl.middle_assoc]
lemma low_rat:(t.d b).Rat k.low:=by simpa using k.band.low
lemma high_rat:(t.d b).Rat k.high:=by simpa using k.band.high
lemma L_rat (x:P.Mark X):(t.axis b p x).Rat (k.L X):=
 (t.rat_left b x k.low_rat).tilt _
lemma U_rat (x:P.Mark X):(t.axis b p x).Rat (k.U X):=
 (t.rat_left b x k.high_rat).tilt _
private lemma deg_rot (x:P.Mark X) (a):
  (k.new.g.times x).d (k.new.lift a) =
   (t.bump (P.mul b x) (p.via (t.c.left X)) k.r).d (k.rot a):=
 (t.bump_push b p k.r x (k.new.lift a)).symm
lemma grade_rat_iff (x:P.Mark X) (z:t.Cut (B ⊗ X)):
  (k.new.d x).Rat (k.grade z) ↔ (t.axis b p x).Rat (k.bar z):=by
 rw [rat,Degree.Rat,k.deg_rot,k.rot_grade, ← Degree.Rat,bump_rat,Degree.tax_rat]
 rfl
lemma bar_rat (x:P.Mark X) {z} (h:(t.axis b p x).Rat z):
  (t.axis b p x).Rat (k.bar z):=
 (k.L_rat x).sup ((k.U_rat x).inf h)
lemma grade_rat (x:P.Mark X) {z} (h:(t.axis b p x).Rat z):
  (k.new.d x).Rat (k.grade z):=
 (k.grade_rat_iff x z).mpr (k.bar_rat x h)
private lemma deg_val_rot (x:P.Mark X) (a):
  (k.new.g.times x).d.val (k.new.lift a) =
   (t.bump (P.mul b x) (p.via (t.c.left X)) k.r).d.val (k.rot a):=by
 rw [Degree.val,Degree.val,k.deg_rot]
lemma val_grade (x:P.Mark X) {z} (h:(t.axis b p x).Rat z):
  (t.axis b p x).val (k.bar z)-(t.axis b p x).val (k.L X) =
   (k.new.d x).val (k.grade z)+k.r*size (k.grade z):=by
 rw [k.new.val x (k.grade_rat x h),k.deg_val_rot,k.deg_val_rot,rot_grade,rot_bot,
  t.bump_diff (P.mul b x) (p.via (t.c.left X)) k.r
   ((k.bar_rat x h).tax k.r) ((k.L_rat x).tax k.r), ← axis,
  Degree.tax_val _ _ (k.bar_rat x h),Degree.tax_val _ _ (k.L_rat x),size_grade_bar]
 ring
lemma increment (x:P.Mark X) {z} (h:(t.axis b p x).Rat z):
  (t.axis b p x).val (k.U X⊓z)-(t.axis b p x).val (k.L X⊓z) ≤
   (k.new.d x).val (k.grade z)+k.r*size (k.grade z):=by
 have g:=Degree.val_super (k.L_rat x) ((k.U_rat x).inf h)
 rw [← inf_assoc,inf_of_le_left (k.le X)] at g
 rw [← k.val_grade x h,bar]
 linarith only [g]
end Step
end Trial
end Election
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
namespace Trial
variable {P:Setup} (t:Trial P) {X Y Z:P.R}
def w:=t.m⁻¹
lemma wpos:0<t.w:=inv_pos.mpr t.pos
lemma wnn:0≤t.w:=t.wpos.le
lemma wm:t.w*t.m=1:=inv_mul_cancel₀ t.pos.ne'
lemma w_mul (r:ℝ):t.w*(t.m*r)=r:=by rw [← mul_assoc,t.wm,one_mul]
lemma scaled_top (X:P.R):t.w*size (⊤:t.Cut X)=P.m X:=by
 rw [t.top_size,t.w_mul]
structure Draw {B:P.R} (b:P.Mark B) (p:Tilt (t.Cut B)) where
 bins:((t.d b).tilt p).Bins
 lo:ℝ
 hi:ℝ
 le:lo≤hi
 fine:bins.Fine lo hi t.err
namespace Draw
variable {t} {B:P.R} {b:P.Mark B} {p:Tilt (t.Cut B)} (d:Draw t b p)
abbrev Ix:=Fin d.bins.n
def step (j:d.Ix):Step t b p where
 low:=d.bins.p j
 high:=d.bins.p (j.val+1)
 lt:=d.bins.lt j.isLt
 r:=d.bins.mid j
 band:=d.fine.band j.isLt
abbrev atStep (j:d.Ix):=(d.step j).new
abbrev r (j:d.Ix):=(d.step j).r
lemma lower (j:d.Ix):d.lo≤d.r j:=d.fine.lower j.isLt
lemma upper (j:d.Ix):d.r j≤d.hi:=d.fine.upper j.isLt
lemma exists_draw {a c:ℝ} (le:a≤c) (h:((t.d b).tilt p).Supported a c) (s:ℝ):
  ∃ d:Draw t b p,d.lo=a∧d.hi=c ∧
   ∃ j≤d.bins.n,d.bins.p j=((t.d b).tilt p).level s:=by
 obtain ⟨bins,fine,hj⟩:=h.bins s t.err_pos
 exact ⟨⟨bins,a,c,le,fine⟩,rfl,rfl,hj⟩
def μ (j:d.Ix):=t.w*(d.atStep j).m
lemma nneg (j:d.Ix):0≤d.μ j:=mul_nonneg t.wnn (d.atStep j).pos.le
lemma μw (j:d.Ix):d.μ j*(d.atStep j).w=t.w:=by
 rw [μ,mul_assoc,mul_comm _ (d.atStep j).w,wm,mul_one]
lemma μw_mul (j:d.Ix) (a:ℝ):d.μ j*((d.atStep j).w*a)=t.w*a:=by
 rw [← mul_assoc,μw]
lemma μ_len (j:d.Ix):d.μ j=t.w*d.bins.len j:=by
 rw [μ,Step.mass]; rfl
lemma sum : ∑ j,d.μ j=P.m B:=by
 simp only [d.μ_len, ← Finset.mul_sum]
 rw [Fin.sum_univ_eq_sum_range,Degree.Bins.sum_len,d.bins.top,scaled_top]
private lemma sum_mid_comp (f:ℝ → ℝ):
  ∑ j,d.μ j*f (d.r j) =
   t.w * ∑ i∈Finset.range d.bins.n,d.bins.len i*f (d.bins.mid i):=by
 rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
 refine Finset.sum_congr rfl (fun j _ ↦ ?_)
 rw [μ_len,mul_assoc]
 rfl
lemma sum_r:
  ∑ j,d.μ j*d.r j=(P.d b).val ⊤+t.w*p.score ⊤:=by
 rw [sum_mid_comp d (fun z ↦ z),d.bins.sum_len_mid le_rfl,d.bins.top,
  Degree.tilt_val _ _ (t.d b).rat_top,t.top,mul_add,t.w_mul]
lemma conv {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
  [CompleteSpace L] (E:Degree L) (s:ℝ):
  ∑ j,d.μ j*E.call (s-d.r j)≤t.w*((t.d b).tilt p).conv E s:=by
 rw [sum_mid_comp d (fun z ↦ E.call (s-z))]
 exact mul_le_mul_of_nonneg_left (d.bins.le_conv E s) t.wnn
lemma size_grades (z:t.Cut (B ⊗ X)):
  ∑ j,size ((d.step j).grade z)=size z:=by
 let f (n:ℕ):=size (t.c.left X (d.bins.p n)⊓z)
 simp only [Step.size_grade]
 change ∑ j:d.Ix,(f (j.val+1)-f j.val)=_
 rw [Fin.sum_univ_eq_sum_range (fun n ↦ f (n+1)-f n),Finset.sum_range_sub]
 simp [f,d.bins.bot,d.bins.top]
lemma degree_grades (x:P.Mark X) {z} (h:(t.axis b p x).Rat z):
  (t.axis b p x).val z ≤ ∑ j,
   (((d.atStep j).d x).val ((d.step j).grade z)+d.r j*size ((d.step j).grade z)):=by
 apply le_trans _ (Finset.sum_le_sum fun j _ ↦ (d.step j).increment x h)
 let f (n:ℕ):=(t.axis b p x).val (t.c.left X (d.bins.p n)⊓z)
 change _ ≤ ∑ j:d.Ix,(f (j.val+1)-f j.val)
 rw [Fin.sum_univ_eq_sum_range (fun n ↦ f (n+1)-f n),Finset.sum_range_sub]
 simp [f,d.bins.bot,d.bins.top]
lemma tilt_grades (q:Tilt (t.Cut X)) (z:t.Cut (B ⊗ X)):
  (q.via (t.c.right B)).score z ≤
   ∑ j,(q.via (d.step j).dot).score ((d.step j).grade z):=by
 induction q with
 | nil => simp
 | cons i q ih =>
   simp only [Tilt.via_cons,Tilt.score_cons,Finset.sum_add_distrib, ← Finset.mul_sum]
   refine add_le_add (mul_le_mul_of_nonneg_left ?_ i.2.coe_nonneg) ih
   rw [← d.size_grades]
   refine Finset.sum_le_sum fun j _ ↦ size_mono ?_
   exact le_inf ((d.step j).grade_mono inf_le_left) ((d.step j).grade_mono inf_le_right)
abbrev outDeg (x:P.Mark X) (q:Tilt (t.Cut X)) (j:d.Ix):=
 ((d.atStep j).d x).tilt (q.via (d.step j).dot)
lemma out_rat (x:P.Mark X) (q:Tilt (t.Cut X)) {z}
  (h:(t.axis b p x).Rat z) (j:d.Ix):
  (d.outDeg x q j).Rat ((d.step j).grade z):=
 ((d.step j).grade_rat x h).tilt _
lemma grades (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ) {z}
  (h:(t.axis b p x).Rat z):
  t.w*(((t.axis b p x).tilt (q.via (t.c.right B))).val z-s*size z) ≤
   ∑ j,d.μ j*((d.atStep j).w *
    ((d.outDeg x q j).val ((d.step j).grade z)-(s-d.r j)*size ((d.step j).grade z))):=by
 simp only [μw_mul]
 rw [Degree.tilt_val _ _ h, ← Finset.mul_sum]
 apply mul_le_mul_of_nonneg_left _ t.wnn
 refine (sub_le_sub (add_le_add (d.degree_grades x h) (d.tilt_grades q z)) le_rfl).trans ?_
 rw [← Finset.sum_add_distrib, ← d.size_grades,Finset.mul_sum,
  ← Finset.sum_sub_distrib]
 refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
 rw [outDeg,Degree.tilt_val _ _ ((d.step j).grade_rat x h)]
 ring
lemma product (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ):
  t.w*((t.axis b p x).tilt (q.via (t.c.right B))).call s ≤
   ∑ j,d.μ j*((d.atStep j).w*(d.outDeg x q j).call (s-d.r j)):=by
 have h:=((t.axis b p x).tilt (q.via (t.c.right B))).wins_level s
 have hz:=(Degree.tilt_rat ..).mp h.rat
 rw [← h.2]
 refine (d.grades x q s hz).trans (Finset.sum_le_sum fun j _ ↦ ?_)
 exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
  (Degree.le_call (d.out_rat x q hz j) _) (d.atStep j).wnn) (d.nneg j)
end Draw
def Q (a:t.Cut X):=t.w*size a
lemma Q_nn (a:t.Cut X):0≤t.Q a:=mul_nonneg t.wnn (size_nonneg _)
lemma Q_le (a:t.Cut X):t.Q a≤P.m X:=by
 rw [Q, ← t.scaled_top]
 exact mul_le_mul_of_nonneg_left (size_mono le_top) t.wnn
def gap (a:t.Cut X) (b:t.Cut Y):=t.Q (t.c.rect a b)-t.Q a*t.Q b
def bias (p:Tilt (t.Cut X)) (b:t.Cut Y):=
 t.w*(p.via (t.c.left Y)).score (t.c.right X b)-t.w*p.score ⊤*t.Q b
lemma Q_right (X:P.R) (a:t.Cut Y):t.Q (t.c.right X a)=P.m X*t.Q a:=by
 rw [Q,right,Q]; ring
lemma gap_top (X:P.R) (b:t.Cut Y):t.gap (⊤:t.Cut X) b=0:=by
 rw [gap,Cyl.top_rect,Q_right,show t.Q (⊤:t.Cut X)=_ from t.scaled_top X,sub_self]
lemma gap_bot (X:P.R) (b:t.Cut Y):t.gap (⊥:t.Cut X) b=0:=by
 rw [gap,Cyl.bot_rect,Q,Q]
 simp
namespace Draw
private lemma partial_bound (c r:ℕ → ℝ) (n:ℕ) (G l h:ℝ)
  (le:l≤h) (cz:c 0=0) (cn:c n=0) (bound : ∀ i≤n,c i≤G)
  (hr : ∀ i<n,l≤r i∧r i≤h)
  (anti : ∀ i,i+1<n → r (i+1)≤r i):
  ∑ i∈Finset.range n,r i*(c (i+1)-c i)≤(h-l)*G:=by
 let u (i:ℕ):=if i<n then r i else l
 let f (i:ℕ):=u i*(c i-G)
 have step (i:ℕ) (hi:i<n):u (i+1)≤r i:=by
  unfold u
  split
  · exact anti i ‹_›
  · exact (hr i hi).1
 calc
  _ ≤ ∑ i∈Finset.range n,(f (i+1)-f i):=by
   refine Finset.sum_le_sum fun i hi ↦ ?_
   rw [Finset.mem_range] at hi
   have g:=mul_le_mul_of_nonpos_right (step i hi) (sub_nonpos.mpr (bound _ hi))
   unfold f
   rw [show u i=_ from ite_eq_left hi]
   linarith only [g]
  _≤_:=by
   rw [Finset.sum_range_sub]
   have z:u 0≤h:=by
    unfold u
    split
    · exact (hr _ ‹_›).2
    · exact le
   unfold f
   rw [cn,cz,show u n=_ from ite_eq_right (lt_irrefl n)]
   have nn:0≤G:=cn ▸ bound n le_rfl
   linarith only [mul_le_mul_of_nonneg_right z nn]
variable {t} {B:P.R} {b:P.Mark B} {p:Tilt (t.Cut B)} (d:Draw t b p)
def nextQ (a:t.Cut X) (j:d.Ix):=(d.atStep j).Q ((d.step j).dot a)
lemma meanQ (a:t.Cut X):
  ∑ j,d.μ j*d.nextQ a j=P.m B*t.Q a:=by
 simp only [nextQ,Q,μw_mul,Step.dot]
 rw [← Finset.mul_sum,d.size_grades,t.right]
 ring
lemma gap_step (a:t.Cut X) (j:d.Ix):
  t.gap (d.bins.p (j.val+1)) a-t.gap (d.bins.p j.val) a =
   d.μ j*(d.nextQ a j-t.Q a):=by
 rw [nextQ,Q,Step.dot,mul_sub,μw_mul,Step.size_grade,μ,Step.mass]
 change t.gap (d.step j).high a-t.gap (d.step j).low a=_
 simp only [gap,Q,Cyl.rect,Step.U,Step.L]
 ring
lemma gap_bound (a:t.Cut X) (i:ℕ) (hi:i≤d.bins.n):
  |t.gap (d.bins.p i) a| ≤ ∑ j,d.μ j * |d.nextQ a j-t.Q a| := by
 let f (n:ℕ):=t.gap (d.bins.p n) a
 have z:f 0=0:=by simp [f,d.bins.bot,t.gap_bot]
 calc
  _ = |∑ k∈Finset.range i,(f (k+1)-f k)| := by
   rw [Finset.sum_range_sub,z,sub_zero]
  _ ≤ ∑ k∈Finset.range i, |f (k+1)-f k| := Finset.abs_sum_le_sum_abs ..
  _ ≤ ∑ k∈Finset.range d.bins.n, |f (k+1)-f k| :=
   Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) (fun _ _ _ ↦ abs_nonneg _)
  _=_:=by
   rw [← Fin.sum_univ_eq_sum_range]
   refine Finset.sum_congr rfl fun j _ ↦ ?_
   unfold f
   rw [gap_step d a j,abs_mul,abs_of_nonneg (d.nneg _)]
def maxId (a:t.Cut X):=
 (Finset.exists_max_image (Finset.range (d.bins.n+1)) (fun i ↦ t.gap (d.bins.p i) a)
  ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩).choose
def peak (a:t.Cut X):=t.gap (d.bins.p (d.maxId a)) a
lemma peak_max (a:t.Cut X):
  d.maxId a≤d.bins.n ∧ ∀ i≤d.bins.n,t.gap (d.bins.p i) a≤d.peak a:=by
 simpa only [peak,maxId,Finset.mem_range,Nat.lt_succ_iff] using
  (Finset.exists_max_image (Finset.range (d.bins.n+1)) (fun i ↦ t.gap (d.bins.p i) a)
   ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩).choose_spec
lemma cov_bound (a:t.Cut X):
  ∑ j,d.r j*(d.μ j*(d.nextQ a j-t.Q a))≤(d.hi-d.lo)*d.peak a:=by
 let c (i:ℕ):=t.gap (d.bins.p i) a
 simp only [← gap_step]
 change ∑ j:d.Ix,d.bins.mid j*(c (j.val+1)-c j)≤_
 rw [Fin.sum_univ_eq_sum_range (fun i ↦ d.bins.mid i*(c (i+1)-c i))]
 refine partial_bound _ _ _ _ _ _ d.le ?_ ?_ (d.peak_max a).2
  (fun _ h ↦ ⟨d.fine.lower h,d.fine.upper h⟩) ?_
 · simp [c,d.bins.bot,gap_bot]
 · simp [c,d.bins.top,gap_top]
 · exact fun i h ↦ d.bins.mid_anti i.le_succ h
end Draw
def score (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ) (a:t.Cut X):=
 t.w*(((t.d x).tilt q).val a-s*size a)
def pay (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ) (a:t.Cut X):ℝ:=by
 classical
 exact if (t.d x).Rat a then max (t.score x q s a) (-1) else -1
lemma pay_ge (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ) (a:t.Cut X):
  -1≤t.pay x q s a:=by
 unfold pay
 split
 · exact le_max_right _ _
 · exact le_rfl
lemma score_le {x:P.Mark X} (q:Tilt (t.Cut X)) (s:ℝ) {a} (ha:(t.d x).Rat a):
  t.score x q s a≤t.pay x q s a:=by
 rw [pay,ite_eq_left ha]
 exact le_max_left _ _
lemma good_pay {x:P.Mark X} {q:Tilt (t.Cut X)} {s:ℝ} {a}
  (ha : -1<t.pay x q s a):
  (t.d x).Rat a∧t.pay x q s a=t.score x q s a:=by
 unfold pay at *
 split at ha
 · rename_i h
   rw [ite_eq_left h]
   exact ⟨h,max_eq_left ((lt_max_iff.mp ha).resolve_right (lt_irrefl _)).le⟩
 · exact absurd ha (lt_irrefl _)
def call (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ):=
 t.w*((t.d x).tilt q).call s
lemma call_nn (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ):
  0≤t.call x q s:=
 mul_nonneg t.wnn (Degree.call_nonneg ..)
lemma pay_le (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ) (a):
  t.pay x q s a≤t.call x q s:=by
 have h : -1≤t.call x q s:=(by norm_num:(-1:ℝ)≤0).trans (t.call_nn ..)
 unfold pay
 split
 · rename_i ha
   exact max_le (mul_le_mul_of_nonneg_left (Degree.le_call (ha.tilt q) s) t.wnn) h
 · exact h
lemma best (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ):
  t.pay x q s (((t.d x).tilt q).level s)=t.call x q s:=by
 apply le_antisymm (t.pay_le ..)
 have h:=((t.d x).tilt q).wins_level s
 rw [call, ← h.2]
 exact t.score_le q s ((Degree.tilt_rat ..).mp h.rat)
lemma call_dist (x:P.Mark X) (q:Tilt (t.Cut X)) (s r:ℝ):
  dist (t.call x q s) (t.call x q r)≤P.m X*dist s r:=by
 rw [call,call,Real.dist_eq, ← mul_sub,abs_mul,abs_of_nonneg t.wnn,
  ← t.scaled_top,mul_assoc]
 exact mul_le_mul_of_nonneg_left (((t.d x).tilt q).call_lipschitz.dist_le_mul s r) t.wnn
lemma call_bound (x:P.Mark X) (u s:ℝ):
  ∃ K, ∀ (t:Trial P) (q:Tilt (t.Cut X)),q.weight=u → t.call x q s≤K:=by
 obtain ⟨r,-,h⟩:=bounds x
 refine ⟨P.m X*dist s (r+u),fun t q e ↦ ?_⟩
 have hz:t.call x q (r+u)=0:=by
  rw [call, ← e,((h t).tilt q).call,mul_zero]
 simpa [hz,abs_of_nonneg (t.call_nn _ _ _)] using t.call_dist x q s (r+u)
private lemma tilt_right (Z:P.R) (q:Tilt (t.Cut X)) (a:t.Cut X):
  (q.via (t.c.right Z)).score (t.c.right Z a)=P.m Z*q.score a:=by
 induction q with
 | nil => simp
 | cons i q ih =>
   simp only [Tilt.via_cons,Tilt.score_cons,ih]
   rw [← Cyl.right_inf,right]
   ring
private lemma axis_score {B:P.R} (b:P.Mark B) (p:Tilt (t.Cut B))
  (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ) {a} (ha:(t.d x).Rat a):
  t.w*(((t.axis b p x).tilt (q.via (t.c.right B))).val (t.c.right B a) -
    s*size (t.c.right B a)) =
   P.m B*t.score x q s a+t.bias p a +
    ((P.d b).val ⊤+t.w*p.score ⊤)*t.Q a:=by
 have h:=t.rat_right b x ha
 rw [axis,Degree.tilt_val _ _ (h.tilt _),Degree.tilt_val _ _ h,t.val_right b x ha,
  tilt_right,right,score,bias,Q,Degree.tilt_val _ _ ha]
 ring
namespace Draw
variable {t} {B:P.R} {b:P.Mark B} {p:Tilt (t.Cut B)} (d:Draw t b p)
def nextPay (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ) (a:t.Cut X) (j:d.Ix):=
 (d.atStep j).pay x (q.via (d.step j).dot) s ((d.step j).dot a)
private lemma nextPay_bound (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ)
  {a} (ha:(t.d x).Rat a) (j:d.Ix):
  (d.atStep j).w *
    ((d.outDeg x q j).val ((d.step j).dot a)-(s-d.r j)*size ((d.step j).dot a)) ≤
   d.nextPay x q s a j+d.r j*d.nextQ a j:=by
 have h:((d.atStep j).d x).Rat ((d.step j).dot a):=
  (d.step j).grade_rat x ((t.rat_right b x ha).tilt _)
 rw [nextPay]
 apply le_trans _ (add_le_add ((d.atStep j).score_le _ _ h) le_rfl)
 rw [outDeg,score,nextQ,Q]
 exact le_of_eq (by ring)
lemma bias_le (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ)
  {a} (ha : -1<t.pay x q s a):
  P.m B*t.pay x q s a+t.bias p a ≤
   (∑ j,d.μ j*d.nextPay x q s a j) +
   ∑ j,d.r j*(d.μ j*(d.nextQ a j-t.Q a)):=by
 obtain ⟨ha,e⟩:=t.good_pay ha
 have k:=d.grades x q s ((t.rat_right b x ha).tilt _)
 rw [t.axis_score b p x q s ha, ← d.sum_r,Finset.sum_mul] at k
 rw [e]
 refine (le_sub_iff_add_le.mpr k).trans ?_
 rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro j _
 rw [← Step.dot]
 refine (sub_le_sub (mul_le_mul_of_nonneg_left (d.nextPay_bound x q s ha j) (d.nneg j))
  le_rfl).trans ?_
 exact le_of_eq (by ring)
lemma mean_pay (x:P.Mark X) (q:Tilt (t.Cut X)) (s:ℝ)
  {a} (ha : -1<t.pay x q s a):
  P.m B*t.pay x q s a+t.bias p a-(d.hi-d.lo)*d.peak a ≤
   ∑ j,d.μ j*d.nextPay x q s a j:=
 sub_le_iff_le_add.mpr ((d.bias_le x q s ha).trans (add_le_add le_rfl (d.cov_bound a)))
end Draw
end Trial
end Election
end BSD.H.Bundles
end CurveBSD
end
end
section
noncomputable section
universe u
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
namespace Election
variable {P:Setup} {X Y:P.R}
open scoped NNReal
mutual
 inductive Req (P:Setup):P.R → Type u
  | mk {X:P.R} (mark:P.Mark X) (s:ℝ) (n:ℕ)
     (ref:Fin n → Aim P X) (weight:Fin n → ℝ≥0):Req P X
 inductive Aim (P:Setup):P.R → Type u
  | old {X:P.R} (a:P.Cut X):Aim P X
  | direct {X:P.R} (i:Req P X):Aim P X
  | left {X:P.R} (Y:P.R) (i:Req P X):Aim P (X ⊗ Y)
  | pull {X Y:P.R} (f:X ⟶ Y) (i:Req P Y):Aim P X
end
namespace Req
def mark:Req P X → P.Mark X
 | .mk x _ _ _ _ => x
def price:Req P X → ℝ
 | .mk _ s _ _ _ => s
def refs:Req P X → Tilt (Aim P X)
 | .mk _ _ _ ref weight => List.ofFn fun k ↦ (ref k,weight k)
def form (x:P.Mark X) (q:Tilt (Aim P X)) (s:ℝ):Req P X:=
 .mk x s q.length (fun k ↦ (q.get k).1) (fun k ↦ (q.get k).2)
@[simp] theorem form_mark (x:P.Mark X) (q) (s):(form x q s).mark=x:=rfl
@[simp] theorem form_price (x:P.Mark X) (q) (s):(form x q s).price=s:=rfl
@[simp] theorem form_refs (x:P.Mark X) (q) (s):(form x q s).refs=q:=List.ofFn_get q
end Req
structure Key (P:Setup) where
 X:P.R
 req:Req P X
def Req.key (i:Req P X):Key P:=⟨_,i⟩
def Aim.Uses:{X:P.R} → Aim P X → Key P → Prop
 | _, .old _ => fun _ ↦ False
 | _, .direct i => fun k ↦ k=i.key
 | _, .left _ i => fun k ↦ k=i.key
 | _, .pull _ i => fun k ↦ k=i.key
namespace Key
def dep (j i:Key P):Prop := ∃ a∈i.req.refs,a.1.Uses j
private lemma acc (i:Req P X):Acc dep i.key:=by
 refine Req.rec
  (motive_1:=fun _ r ↦ Acc dep r.key)
  (motive_2:=fun _ a ↦ ∀ j,a.Uses j → Acc dep j)
  ?_ ?_ ?_ ?_ ?_ i
 · intro X x s n f g ih
   constructor
   rintro j ⟨a,ha,h⟩
   change a∈List.ofFn (fun k ↦ (f k,g k)) at ha
   obtain ⟨k,rfl⟩:=List.mem_ofFn.mp ha
   exact ih k j h
 · intro X a j h; exact False.elim h
 · intro X i ih j h; exact (show j=i.key from h).symm ▸ ih
 · intro X Y i ih j h; exact (show j=i.key from h).symm ▸ ih
 · intro X Y f i ih j h; exact (show j=i.key from h).symm ▸ ih
private lemma wf (P:Setup):WellFounded (α:=Key P) dep:=
 ⟨fun i ↦ acc i.req⟩
lemma exists_order (P:Setup):
  ∃ _ : LinearOrder (Key P), WellFoundedLT (Key P) ∧ ∀ j i : Key P, dep j i → j < i := by
 have:=wf P
 obtain ⟨s,hs,hw⟩:=WellFounded.exists_well_order_ge (α:=Key P) dep
 exact ⟨IsWellOrder.linearOrder s,show WellFounded s from inferInstance,hs⟩
instance:LinearOrder (Key P):=(exists_order P).choose
instance:WellFoundedLT (Key P):=(exists_order P).choose_spec.1
theorem lt {j i : Key P} (h : dep j i) : j < i :=
 (exists_order P).choose_spec.2 j i h
end Key
lemma Req.earlier (i:Req P X) {a} (ha:a∈i.refs) {j} (h:a.1.Uses j):
  j < i.key :=
 Key.lt ⟨a,ha,h⟩
structure Ballot (P:Setup) where
 t:Trial P
 sub (k:Key P):t.Cut k.X
namespace Ballot
variable (v:Ballot P)
abbrev get (i:Req P X):v.t.Cut X:=v.sub i.key
def eval:{X:P.R} → Aim P X → v.t.Cut X
 | _, .old a => v.t.old a
 | _, .direct i => v.get i
 | _, .left Y i => v.t.c.left Y (v.get i)
 | _, .pull f i => (v.get i).pull (v.t.M.map f)
def q (i:Req P X):Tilt (v.t.Cut X):=i.refs.via v.eval
def primary (i:Req P X):=v.t.pay i.mark (v.q i) i.price (v.get i)
def secondary (i:Req P X):=v.t.Q (v.get i)
end Ballot
abbrev Index (P:Setup):=Key P ×ₗ Bool
def first (k:Key P):Index P:=toLex (k,false)
def second (k:Key P):Index P:=toLex (k,true)
lemma lt_first {l:Index P} {k:Key P}:l<first k ↔ (ofLex l).1<k:=by
 rw [Prod.Lex.lt_iff]
 simp [first]
lemma lt_second {l:Index P} {k:Key P}:
  l<second k ↔ l<first k∨l=first k:=by
 rw [lt_first,Prod.Lex.lt_iff]
 obtain ⟨⟨i,b⟩,rfl⟩:=toLex.surjective l
 cases b <;> simp [first,second]
def Ballot.pts (v:Ballot P) (l:Index P):ℝ:=
 if (ofLex l).2 then v.secondary (ofLex l).1.req else v.primary (ofLex l).1.req
def contest (P:Setup):Contest (Index P) (Ballot P) where
 pts l v:=v.pts l
 bounds l:=by
  let k:=(ofLex l).1
  unfold Ballot.pts
  by_cases h:(ofLex l).2=true
  · refine ⟨0,P.m k.X,fun v ↦ ?_⟩
    rw [ite_eq_left h]
    exact ⟨v.t.Q_nn _,v.t.Q_le _⟩
  · obtain ⟨K,hK⟩:=Trial.call_bound k.req.mark k.req.refs.weight k.req.price
    refine ⟨-1,K,fun v ↦ ?_⟩
    rw [ite_eq_right h]
    exact ⟨v.t.pay_ge .., (v.t.pay_le ..).trans (hK _ _ (Tilt.weight_via ..))⟩
 err v:=v.t.err
 pos v:=v.t.err_pos
 seed η h:=by
  obtain ⟨t,ht⟩:=Trial.exists_trial P (lt_min h one_pos) (min_le_right ..)
  exact ⟨⟨t,fun _ ↦ ⊥⟩,ht.le.trans (min_le_left ..)⟩
lemma pts_first (i:Req P X):
  (contest P).pts (first i.key)=fun v ↦ v.primary i:=rfl
lemma pts_second (i:Req P X):
  (contest P).pts (second i.key)=fun v ↦ v.secondary i:=rfl
def result (P:Setup):(contest P).Result:=
 (contest P).exists_result.some
def Setup.u (P:Setup):Ultrafilter (Ballot P):=(result P).u
def Req.ξ (i:Req P X):=(result P).ξ (first i.key)
def Req.ρ (i:Req P X):=(result P).ξ (second i.key)
lemma Setup.error (P:Setup):
  Tendsto (fun v:Ballot P ↦ v.t.err) P.u (𝓝 0):=
 (result P).small
lemma Req.tendsto_primary (i:Req P X):
  Tendsto (fun v:Ballot P ↦ v.primary i) P.u (𝓝 i.ξ):=
 (result P).tendsto (first i.key)
lemma Req.tendsto_secondary (i:Req P X):
  Tendsto (fun v:Ballot P ↦ v.secondary i) P.u (𝓝 i.ρ):=
 (result P).tendsto (second i.key)
namespace Ballot
variable (v:Ballot P) (i:Req P X)
abbrev change (a:v.t.Cut X):Ballot P where
 t:=v.t
 sub:=Function.update v.sub i.key a
lemma change_self (a):(v.change i a).get i=a:=Function.update_self ..
theorem change_get (a) (j : Req P Y) (h : j.key < i.key) :
  (v.change i a).get j=v.get j:=Function.update_of_ne h.ne ..
theorem change_eval (a) (c : Aim P Y) (h : ∀ k, c.Uses k → k < i.key) :
  (v.change i a).eval c=v.eval c:=by
 cases c with
 | old => rfl
 | direct j => exact change_get v i a j (h _ rfl)
 | left _ j => rw [eval,eval,change_get v i a j (h _ rfl)]
 | pull _ j => rw [eval,eval,change_get v i a j (h _ rfl)]
theorem change_q (a) (j : Req P Y) (h : j.key ≤ i.key) :
  (v.change i a).q j=v.q j:=by
 unfold q Tilt.via
 apply List.map_congr_left
 intro c hc
 rw [change_eval v i a c.1 (fun _ h' ↦ (j.earlier hc h').trans_le h)]
lemma change_primary (a):
  (v.change i a).primary i=v.t.pay i.mark (v.q i) i.price a:=by
 rw [primary,change_q v i a i le_rfl,change_self]
lemma change_secondary (a):
  (v.change i a).secondary i=v.t.Q a:=by
 rw [secondary,change_self]
lemma change_old (a) {l} (h:l<first i.key):
  (contest P).pts l (v.change i a)=(contest P).pts l v:=by
 rw [lt_first] at h
 change (v.change i a).pts l=v.pts l
 unfold pts
 split
 · rw [secondary,secondary,change_get v i a _ h]
 · rw [primary,primary,change_get v i a _ h,change_q v i a _ h.le]
def call:=v.t.call i.mark (v.q i) i.price
def best:Ballot P:=v.change i (((v.t.d i.mark).tilt (v.q i)).level i.price)
lemma primary_best:(v.best i).primary i=v.call i:=by
 rw [best,change_primary,Trial.best,call]
end Ballot
namespace Req
variable (i:Req P X)
lemma le_ξ {f:Ballot P → ℝ} {r:ℝ} (hf:Tendsto f P.u (𝓝 r))
  (h : ∀ᶠ v in P.u, f v ≤ v.call i) : r ≤ i.ξ := by
 refine (result P).le (first i.key) (fun v ↦ v.best i) P.error ?_ hf ?_
 · intro l hl
   exact ((result P).tendsto l).congr
    (fun v ↦ (v.change_old i _ hl).symm)
 · filter_upwards [h] with v hv
   exact hv.trans (v.primary_best i).ge
theorem nn : 0 ≤ i.ξ :=
 i.le_ξ tendsto_const_nhds (Eventually.of_forall fun v ↦ v.t.call_nn ..)
lemma active : ∀ᶠ v:Ballot P in P.u, -1<v.primary i:=
 i.tendsto_primary.eventually (lt_mem_nhds (by linarith only [i.nn]))
lemma le_ρ (a : ∀ v:Ballot P,v.t.Cut X)
  (ha : ∀ᶠ v:Ballot P in P.u,(v.t.d i.mark).Rat (a v))
  (h:Tendsto (fun v:Ballot P ↦ v.t.score i.mark (v.q i) i.price (a v)) P.u (𝓝 i.ξ))
  {r} (hr : Tendsto (fun v : Ballot P ↦ v.t.Q (a v)) P.u (𝓝 r)) : r ≤ i.ρ := by
 refine (result P).le (second i.key) (fun v ↦ v.change i (a v)) P.error ?_ hr
  (by
   rw [pts_second]
   exact Eventually.of_forall fun v ↦ (v.change_secondary i (a v)).ge)
 intro l hl
 rcases lt_second.mp hl with ho|rfl
 · exact ((result P).tendsto l).congr (fun v ↦ (v.change_old i _ ho).symm)
 · rw [pts_first]
   change Tendsto (fun v:Ballot P ↦ (v.change i (a v)).primary i) P.u (𝓝 i.ξ)
   refine h.congr' ?_
   have hn := h.eventually (le_mem_nhds (show -1 < i.ξ by linarith only [i.nn]))
   filter_upwards [ha,hn] with v hv hs
   rw [Ballot.change_primary,Trial.pay,ite_eq_left hv,max_eq_left hs]
end Req
namespace Ballot
variable (v:Ballot P) {B:P.R} {b:P.Mark B}
 {p:Tilt (v.t.Cut B)} (k:v.t.Step b p)
abbrev after:Ballot P where
 t:=k.new
 sub j:=k.dot (v.sub j)
lemma eval_le (c:Aim P X):
  k.dot (v.eval c)≤(v.after k).eval c:=by
 cases c with
 | old a => exact (k.dot_old a).le
 | direct i => exact le_rfl
 | left Y i => exact (k.dot_left Y (v.get i)).le
 | pull f i => exact k.dot_pull f (v.get i)
private lemma score_le (q:Tilt (Aim P X)) (a:k.new.Cut X):
  ((q.via v.eval).via k.dot).score a≤(q.via (v.after k).eval).score a:=by
 induction q with
 | nil => exact le_rfl
 | cons c q ih =>
   rw [Tilt.via_cons,Tilt.via_cons,Tilt.via_cons,Tilt.score_cons,Tilt.score_cons]
   refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.2.coe_nonneg) ih
   exact size_mono (inf_le_inf le_rfl (v.eval_le k c.1))
lemma pay_le (i:Req P X):
  k.new.pay i.mark ((v.q i).via k.dot) i.price (k.dot (v.get i)) ≤
   (v.after k).primary i:=by
 let a:=k.dot (v.get i)
 change k.new.pay _ _ _ a≤k.new.pay i.mark ((v.after k).q i) i.price a
 rw [Trial.pay,Trial.pay]
 split
 · rename_i h
   rw [Trial.score,Trial.score,Degree.tilt_val _ _ h,Degree.tilt_val _ _ h]
   exact max_le_max (mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add le_rfl (v.score_le k i.refs a)) le_rfl) k.new.wnn) le_rfl
 · exact le_rfl
lemma primary_bound (i:Req P X) (h : -1<v.primary i) (d:v.t.Draw b p):
  P.m B*v.primary i+v.t.bias p (v.get i)-(d.hi-d.lo)*d.peak (v.get i) ≤
   ∑ j,d.μ j*(v.after (d.step j)).primary i:=
 (d.mean_pay i.mark (v.q i) i.price h).trans (Finset.sum_le_sum fun j _ ↦
  mul_le_mul_of_nonneg_left (v.pay_le (d.step j) i) (d.nneg j))
lemma secondary_eq (i:Req P X) (d:v.t.Draw b p):
  (∑ j,d.μ j*(v.after (d.step j)).secondary i)=P.m B*v.secondary i:=
 d.meanQ (v.get i)
end Ballot
namespace Mixture
variable {I:Type*} {u:Filter I} {J:I → Type*} [∀ i,Fintype (J i)]
  (p:Mixture u J) (v : ∀ i,J i → Ballot P)
structure Concentrated (k:Key P):Prop where
 pri:p.Hits (fun i j ↦ (v i j).primary k.req) k.req.ξ
 sec:p.Hits (fun i j ↦ (v i j).secondary k.req) k.req.ρ
variable (err:p.Small (fun i j ↦ (v i j).t.err))
  (q:Req P X)
  (early : ∀ k<q.key,p.Concentrated v k)
include early
lemma hit {l} (h:l<first q.key):
  p.Hits (fun i j ↦ (contest P).pts l (v i j)) ((result P).ξ l):=by
 obtain ⟨⟨k,b⟩,rfl⟩:=toLex.surjective l
 have hc:=early k (lt_first.mp h)
 cases b
 · exact hc.pri
 · exact hc.sec
include err
lemma overshoot_primary:
  p.Small (fun i j ↦ max ((v i j).primary q-q.ξ) 0):=by
 have h:=p.overshoot (result P) (first q.key) v err
  (fun _ ↦ p.hit v q early)
 rw [pts_first] at h
 exact h
lemma overshoot_secondary
  (h:p.Hits (fun i j ↦ (v i j).primary q) q.ξ):
  p.Small (fun i j ↦ max ((v i j).secondary q-q.ρ) 0):=by
 have earlier (l) (hl:l<second q.key):
   p.Hits (fun i j ↦ (contest P).pts l (v i j)) ((result P).ξ l):=by
  rcases lt_second.mp hl with ho|rfl
  · exact p.hit v q early ho
  · rw [pts_first]
    exact h
 have k:=p.overshoot (result P) (second q.key) v err earlier
 rw [pts_second] at k
 exact k
lemma overshoot_call:
  p.Small (fun i j ↦ max ((v i j).call q-q.ξ) 0):=by
 have e (l) (hl:l<first q.key):
   p.Hits (fun i j ↦ (contest P).pts l ((v i j).best q)) ((result P).ξ l):=by
  simp only [Ballot.best,Ballot.change_old _ _ _ hl]
  exact p.hit v q early hl
 have h:=p.overshoot (result P) (first q.key) (fun i j ↦ (v i j).best q) err e
 simp only [pts_first,Ballot.primary_best] at h
 exact h
end Mixture
end Election
end BSD.H.Bundles
end CurveBSD
end
end
noncomputable section
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
namespace Envelope
open SharedCat
def mulW (x y:Weight):Weight:=
 toLex (rankPart x*rankPart y,degreePart x*rankPart y+rankPart x*degreePart y)
lemma weight_ext {x y:Weight} (h:rankPart x=rankPart y) (k:degreePart x=degreePart y):
  x=y:=ofLex.injective (Prod.ext h k)
lemma mulW_add (x y z:Weight):mulW (x+y) z=mulW x z+mulW y z:=by
 apply weight_ext <;> simp [rankPart,degreePart,mulW]
 all_goals ring
lemma numerical {C:Type*} [Category* C] [Abelian C] (L:Len C Weight)
    (h:L.Faithful) (S:ShortComplex C):
    S.ShortExact ↔ L.rk S.f=L S.X₁∧L.rk S.g=L S.X₃∧L S.X₂=L S.X₁+L S.X₃:=by
  have hc (w:Weight):AddLECancellable w:=Contravariant.AddLECancellable
  constructor
  · intro hs
    have:=hs.mono_f
    have:=hs.epi_g
    exact ⟨L.rk_of_mono _,L.rk_of_epi _,L.len_shortExact hs⟩
  · rintro ⟨a,b,c⟩
    refine {mono_f:=(L.rk_eq_len_source_iff h _ (hc _)).mp a
            epi_g:=(L.rk_eq_len_target_iff h _ (hc _)).mp b
            exact:=S.exact_iff_image_eq_kernel.mpr ?_}
    refine L.eq_of_le_of_size_le h (Subobject.image_le_kernel_iff.mpr S.zero) ?_ (hc _)
    rw [L.size_imageSubobject, ← (hc (L.rk S.g)).add_le_add_iff_right]
    rw [L.size_kernel_add_rk,a,b,c]
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  {s:Scheme D F}
namespace Interval
def cutW (A:Interval s) (x:Subobject A.g):=toLex (size x,A.dg.val x)
end Interval
namespace Seed
variable (K:Seed s) {A B:Interval s}
lemma wt_j (A:Interval s):K.weight (K.j.obj A)=A.cutW ⊤:=
 weight_ext ((K.rank_eq _).trans (size_top A.g).symm) (K.deg_j A)
lemma wt_kernel (f:A ⟶ B):K.weight (kernel (K.j.map f))=A.cutW (Interval.kerSet f):=by
 rw [← K.weight.len_iso (PreservesKernel.iso K.j _),wt_j]
 refine weight_ext ?_ (Interval.d_kernel f)
 change size (⊤:Subobject (kernel f).g)=size (Interval.kerSet f)
 rw [size_top]
 exact (len_iso (PreservesKernel.iso (Interval.generic s) f)).trans
  (size_kernelSubobject _).symm
variable [MonoidalCategory G] [SymmetricCategory G] [TensorExact G]
  [F.Braided]
  [Length.Complete G] [Fact s.Framed]
lemma cut_tensor (A C:Interval s) {x} (hx:A.dg.Rat x):
  (A ⊗ C).cutW (x.tensor ⊤)=mulW (A.cutW x) (C.cutW ⊤):=
 weight_ext ((A.frame C).size_l x) ((A.frame C).val_l hx)
lemma wt_j_tensor (A C:Interval s):
  K.weight (K.j.obj (A ⊗ C))=mulW (K.weight (K.j.obj A)) (K.weight (K.j.obj C)):=by
 rw [wt_j,wt_j,wt_j, ← cut_tensor A C A.dg.rat_top,Subobject.tensor_top_top]
lemma rk_j_tensor (f:A ⟶ B) (C:Interval s):
  K.weight.rk (K.j.map (f ▷ C)) =
   mulW (K.weight.rk (K.j.map f)) (K.weight (K.j.obj C)):=by
 have ker:Interval.kerSet (f ▷ C)=(Interval.kerSet f).tensor ⊤:=
  Subobject.kernel_whiskerRight ((Interval.generic s).map f) C.g
 apply add_left_cancel (a:=K.weight (kernel (K.j.map (f ▷ C))))
 rw [K.weight.len_kernel_add_rk,wt_j_tensor,
  ← K.weight.len_kernel_add_rk (K.j.map f),mulW_add,wt_kernel,wt_kernel,ker,
  cut_tensor A C (Interval.rat_kerSet f),K.wt_j C]
lemma tensor_condition:Regular.TensorCondition K.j:=by
 intro A S h
 rw [numerical K.weight K.faithful] at h ⊢
 dsimp only [ShortComplex.map,tensorRight,Functor.flip,curriedTensor] at h ⊢
 rw [rk_j_tensor,rk_j_tensor,wt_j_tensor,wt_j_tensor,wt_j_tensor,
  h.1,h.2.1,h.2.2,mulW_add]
 exact ⟨rfl,rfl,rfl⟩
def agreement:Regular.Agreement K.j (Interval.generic s) K.η where
 iso _:=Iso.refl _
 nat {A B} f:=by
  change (Interval.generic s).map f ≫ 𝟙 _=𝟙 _ ≫ K.η.map (K.j.map f)
  rw [Category.comp_id,Category.id_comp]
  exact (K.η_j f).symm
noncomputable def extension:
  Regular.Plus K.j (Interval.generic s) K.η K.agreement:=
 (Regular.lift_tensor _ _ _ K.agreement (fun _ _ => K.span) K.tensor_condition).some
instance:MonoidalCategory K.C:=K.extension.monoidal
instance:SymmetricCategory K.C:=K.extension.symmetric
instance:TensorRightExact K.C:=K.extension.rightExact
instance:K.j.Braided:=K.extension.braided
instance:K.η.Braided:=K.extension.braidedF
open Functor.LaxMonoidal Functor.Monoidal
lemma unit:ε K.η ≫ K.η.map (ε K.j)=𝟙 _:=by
 rw [K.extension.unit]
 exact Category.id_comp (𝟙 _)
lemma mul (A B:Interval s):
  μ K.η (K.j.obj A) (K.j.obj B) ≫ K.η.map (μ K.j A B)=𝟙 _:=by
 have e:(𝟙 (K.η.obj (K.j.obj A)) ⊗ₘ 𝟙 (K.η.obj (K.j.obj B))) ≫
    μ K.η (K.j.obj A) (K.j.obj B) ≫ K.η.map (μ K.j A B)=𝟙 _:=
  (K.extension.mul _ _).trans (Category.id_comp (𝟙 _))
 rw [id_tensorHom_id,Category.id_comp] at e
 exact e
variable {K} {X Y:K.C}
lemma Bundle.tensor (hX:Bundle X) (hY:Bundle Y):Bundle (X ⊗ Y):=by
 obtain ⟨A,⟨i⟩⟩:=hX.exists_iso
 obtain ⟨B,⟨j⟩⟩:=hY.exists_iso
 exact (K.bundle_j _).sub ((i ⊗ᵢ j) ≪≫ μIso K.j A B).hom
lemma wt_tensor_bundles (hX:Bundle X) (hY:Bundle Y):
  K.weight (X ⊗ Y)=mulW (K.weight X) (K.weight Y):=by
 obtain ⟨A,⟨i⟩⟩:=hX.exists_iso
 obtain ⟨B,⟨j⟩⟩:=hY.exists_iso
 rw [K.weight.len_iso ((i ⊗ᵢ j) ≪≫ μIso K.j A B),
  K.weight.len_iso i,K.weight.len_iso j,K.wt_j_tensor]
lemma mono_tensor_bundle {Z} (hX:Bundle X) (hY:Bundle Y) (f:X ⟶ Z) [Mono f]:
  Mono (f ▷ Y):=by
 apply (hX.tensor hY).mono
 have m:Mono (K.η.map f ▷ K.η.obj Y ≫ μ K.η _ _):=by infer_instance
 rw [μ_natural_left] at m
 rw [← IsIso.inv_hom_id_assoc (μ K.η X Y) (K.η.map (f ▷ Y))]
 infer_instance
lemma wt_tensor (hY:Bundle Y) (X:K.C):
  K.weight (X ⊗ Y)=mulW (K.weight X) (K.weight Y):=by
 obtain ⟨A,p,hp⟩:=K.cover X
 have hj:=K.bundle_j A
 have hk:=hj.sub (kernel.ι p)
 let S:=ShortComplex.mk _ _ (kernel.condition p)
 have hs:S.ShortExact := .mk' (ShortComplex.exact_kernel p)
  (inferInstanceAs (Mono (kernel.ι p))) hp
 have h:=((tensorRight Y).preservesFiniteColimits_iff_forall_exact_map_and_epi).mp
  inferInstance S hs
 have t:(S.map (tensorRight Y)).ShortExact:=
  .mk' h.1 (mono_tensor_bundle hk hY (kernel.ι p)) h.2
 have w:K.weight (K.j.obj A ⊗ Y)=K.weight (kernel p ⊗ Y)+K.weight (X ⊗ Y):=
  K.weight.len_shortExact t
 rw [wt_tensor_bundles hj hY,wt_tensor_bundles hk hY,
  ← K.weight.len_kernel_add_len p,mulW_add] at w
 exact (add_left_cancel w).symm
lemma Bundle.flat (hY:Bundle Y):TensorFlat Y:=by
 have:PreservesFiniteLimits (tensorRight Y):=by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hs
  let T:=S.map (tensorRight Y)
  have w:K.weight T.X₂=K.weight T.X₁+K.weight T.X₃:=by
   change K.weight (S.X₂ ⊗ Y)=K.weight (S.X₁ ⊗ Y)+K.weight (S.X₃ ⊗ Y)
   rw [wt_tensor hY,wt_tensor hY,wt_tensor hY,K.weight.len_shortExact hs,mulW_add]
  obtain ⟨h,hg⟩:=((tensorRight Y).preservesFiniteColimits_iff_forall_exact_map_and_epi).mp
   inferInstance S hs
  change Epi T.g at hg
  rw [← K.weight.rk_add_rk (S:=T) h,K.weight.rk_of_epi T.g] at w
  exact ⟨h,(K.weight.rk_eq_len_source_iff K.faithful T.f Contravariant.AddLECancellable).mp
   (add_right_cancel w)⟩
 exact ⟨preservesFiniteLimits_of_natIso
  (BraidedCategory.tensorLeftIsoTensorRight Y).symm,this⟩
lemma deg_tensor (hX:Bundle X) (Y:K.C):
  K.deg (X ⊗ Y)=K.rank X*K.deg Y+K.deg X*K.rank Y:=by
 rw [deg_iso (β_ X Y),mul_comm _ (K.deg Y),mul_comm (K.deg X), ← rank_eq, ← rank_eq]
 exact congrArg degreePart (wt_tensor hX Y)
instance [Linear ℚ G]:Linear ℚ K.C:=ratLinear (by
 intro n hn Z
 obtain ⟨A,p,hp⟩:=K.cover Z
 have:Mono (n•𝟙 (K.j.obj A)):=by
  apply (K.bundle_j A).mono
  rw [K.η.map_nsmul,K.η.map_id]
  have:=isIso_nsmul_id n hn (K.η.obj (K.j.obj A))
  infer_instance
 have:=K.weight.isIso_of_mono_of_len_le K.faithful
  (n•𝟙 (K.j.obj A)) le_rfl Contravariant.AddLECancellable
 have:Epi (n•𝟙 Z):=
  epi_of_epi_fac (show p ≫ (n•𝟙 Z)=(n•𝟙 _) ≫ p by
   rw [Preadditive.comp_nsmul,Preadditive.nsmul_comp,Category.comp_id,Category.id_comp])
 exact K.weight.isIso_of_epi_of_len_le K.faithful _ le_rfl Contravariant.AddLECancellable)
lemma Neutral.tensor (hX:Neutral X) (hY:Neutral Y):Neutral (X ⊗ Y):=by
 obtain ⟨A,⟨i⟩⟩:=hX.1.exists_iso
 obtain ⟨B,⟨j⟩⟩:=hY.1.exists_iso
 apply Neutral.of_iso ((i ⊗ᵢ j) ≪≫ μIso K.j A B)
 obtain ⟨a,b⟩:=(K.neutral_j A).mp (Neutral.of_iso i.symm hX)
 obtain ⟨c,d⟩:=(K.neutral_j B).mp (Neutral.of_iso j.symm hY)
 exact (K.neutral_j _).mpr ⟨(A.d_mul B).trans (by rw [a,c]; simp),
  (A.frame B).no_pos b d⟩
variable (K)
lemma neutral_unit [Length.Multiplicative G]:Neutral (𝟙_ K.C):=by
 let I:=𝟙_ (Interval s)
 apply Neutral.of_iso (εIso K.j)
 have d:I.d=0:=by
  have h:=I.d_mul I
  change (𝟙_ (Interval s) ⊗ I).d=I.d*len (𝟙_ G)+len (𝟙_ G)*I.d at h
  rw [len_unit,Interval.d_iso (λ_ I),mul_one,one_mul] at h
  simpa using h.symm
 refine (K.neutral_j I).mpr ⟨d,fun x => ?_⟩
 have eq:x.tensor (⊤:Subobject I.g)=Subobject.tensor (⊤:Subobject I.g) x:=by
  change Subobject (𝟙_ G) at x
  have e:(λ_ (𝟙_ G)).hom=(ρ_ (𝟙_ G)).hom:=by monoidal
  change x.tensor (⊤:Subobject (𝟙_ G))=Subobject.tensor (⊤:Subobject (𝟙_ G)) x
  apply Subobject.push_injective (λ_ (𝟙_ G)).hom
  rw [Subobject.push_top_tensor_leftUnitor,e,Subobject.push_tensor_top_rightUnitor]
 have h:=(I.frame I).rect x x
 rw [← eq,inf_idem] at h
 have e:=((I.frame I).size_l x).symm.trans h
 by_cases z:size x=0
 · rw [size_eq_zero.mp z,Degree.bot]
   exact le_rfl
 · rw [size_eq_size_top.mp (mul_left_cancel₀ z e).symm, ← I.coe_d,d]
abbrev aboveData [Length.Multiplicative G] [Linear ℚ G]:OverArith K.asFiberCat where
 iLinearC:=inferInstanceAs (Linear ℚ K.C)
 iMonoidalCategoryC:=inferInstanceAs (MonoidalCategory K.C)
 iSymmetricCategoryC:=inferInstanceAs (SymmetricCategory K.C)
 iBraided:=inferInstanceAs K.η.Braided
 iηLim:=inferInstanceAs (PreservesFiniteLimits K.η)
 iηColim:=inferInstanceAs (PreservesFiniteColimits K.η)
 iTensorC:=inferInstanceAs (TensorRightExact K.C)
 degFn:=K.deg
 deg_shortExact:=deg_short_exact
 deg_pos_torsion X h n:=lt_of_not_ge fun h' => n (isZero_of_deg h h')
 largest_torsion:=K.largest
 bundle_cover X:=by
  obtain ⟨A,p,hp⟩:=K.cover X
  exact ⟨_,K.bundle_j A,p,hp⟩
 tensor_bundle _ _:=Bundle.tensor
 bundle_left X h:=(Bundle.flat h).leftLim
 bundle_right X h:=(Bundle.flat h).rightLim
 deg_tensor X Y h:=deg_tensor h Y
 deg_bounded _:=Bundle.bounded
 degree_usc _:=Bundle.usc
 tensor_neutral _ _:=Neutral.tensor
 neutral_unit:=K.neutral_unit
 torsionSize _:=torsion_size
end Seed
end Envelope
end BSD.H.Bundles
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
open scoped NNReal
namespace BSD.H2
open CAT
variable {P:H2.Places} {G:Rig} {A B C:G}
namespace HeightSystem
variable (S:HeightSystem P G)
lemma monotone_R (v:P) (A:G):Monotone (S.R v (A:=A)):=
 Raw.monotone_of_blk _ (S.R_act v) (S.R_blk v) _
def solar (A:G) (v:P):Solar (S.gen.pt A) ((S.loc v).pt A) where
 toFun:=S.R v
 monotone':=S.monotone_R v _
 shift':=S.R_shift v
 norm':=S.norm_R v
 dist_le':=S.dist_R v
@[simp] theorem solar_apply (v:P) (x:S.gen.pt A):S.solar A v x=S.R v x:=rfl
@[simp] theorem R_tenPow (v:P) (x:S.gen.pt A) (n:ℕ):
  S.R v (tenPow x n)=tenPow (S.R v x) n:=
 map_tenPow _ (S.R_zero v _) (S.R_ten v) ..
@[simp] theorem R_test (v:P) (m:Test A):
  S.R v (m.eval S.gen)=m.eval (S.loc v):=by
 induction m <;> simp [*]
def Q (T:Finset P) (x y:S.gen.pt A):ℝ:=
 ∑ v∈T,P.weight v*(S.solar A v).defect x y
lemma Q_nonneg (T:Finset P) (x y:S.gen.pt A):0≤S.Q T x y:=
 Finset.sum_nonneg fun v _ =>
  mul_nonneg (P.pos v).le ((S.solar A v).defect_nonneg ..)
@[simp] theorem Q_empty (x y:S.gen.pt A):S.Q ∅ x y=0:=Finset.sum_empty
@[simp] theorem Q_singleton (v:P) (x y:S.gen.pt A):
  S.Q {v} x y=P.weight v*(S.solar A v).defect x y:=
 Finset.sum_singleton ..
structure Admissible (L : ∀ {A},S.gen.pt A → ℝ → Prop):Prop where
 test {A:G} (m:Test A):L (m.eval S.gen) 0
 ten {A B:G} {x:S.gen.pt A} {y:S.gen.pt B} {a b}:
  L x a → L y b → L ((BSD.H2.Device.ten _ x y)) (a+b)
 bound {A:G} {x:S.gen.pt A} {a}:L x a → ∀ T (m:Test A),S.Q T x (m.eval S.gen)≤a
structure Maximal (h : ∀ {A},S.gen.pt A → WithTop ℝ):Prop where
 test {A:G} (m:Test A):h (m.eval S.gen)=0
 act {A B:G} (e:A ≅ B) (x):h ((BSD.H2.Device.act _ e x))=h x
 ten {A B:G} (x:S.gen.pt A) (y:S.gen.pt B):h ((BSD.H2.Device.ten _ x y))=h x+h y
 bound (T) {A:G} (x:S.gen.pt A) (m:Test A) : ↑(S.Q T x (m.eval S.gen))≤h x
 witness {A:G} {x:S.gen.pt A} {a:ℝ} : ↑a<h x →
  ∃ k:ℕ,k≠0 ∧ ∃ (B:G) (y:S.gen.pt B) (b:ℝ),h y ≤ ↑b ∧
   ∃ (T:Finset P) (m:Test (tPow A k ⊗ B)),
    k*a+b<S.Q T ((BSD.H2.Device.ten _ (tenPow x k) y)) (m.eval S.gen)
end HeightSystem
structure HSystem (P:Places) (G:Rig) extends toSystem:HeightSystem P G where
 h {A:G}:gen.pt A → WithTop ℝ
 maximal:toSystem.Maximal h
namespace HSystem
variable (S:HSystem P G)
@[simp] theorem h_test (m:Test A):S.h (m.eval S.gen)=0:=S.maximal.test _
@[simp] theorem h_zero (A:G):S.h (0:S.gen.pt A)=0:=S.h_test (.zero A)
@[simp] theorem h_act (e:A ≅ B) (x):S.h ((BSD.H2.Device.act _ e x))=S.h x:=
 S.maximal.act e x
@[simp] theorem h_ten (x:S.gen.pt A) (y:S.gen.pt B):
  S.h ((BSD.H2.Device.ten _ x y))=S.h x+S.h y:=
 S.maximal.ten ..
@[simp] theorem h_tenPow (x:S.gen.pt A) (n:ℕ):
  S.h (tenPow x n)=(n:ℝ≥0)•S.h x:=by
 induction n with
 | zero => simp [tenPow_zero]
 | succ n ih => rw [tenPow_succ,h_ten,ih,Nat.cast_succ,add_smul,one_smul]
@[simp] theorem h_shift (t:ℝ) (x:S.gen.pt A):S.h (shift t x)=S.h x:=by
 let m:Test (𝟙_ G) := .shift t (.zero _)
 have e:(BSD.H2.Device.act _ (λ_ A) (((BSD.H2.Device.ten _ (m.eval S.gen) x))))=shift t x:=by
  unfold m
  rw [Test.eval_shift,Test.eval_zero,Raw.shift_ten,Raw.act_shift,Raw.act_leftUnitor]
 rw [← e,h_act,h_ten,h_test,zero_add]
lemma h_nonneg (x:S.gen.pt A):0≤S.h x:=by
 simpa using S.maximal.bound ∅ x (.zero A)
lemma defect_test_le (v:P) {x:S.gen.pt A} {a:ℝ} (ha:S.h x ≤ ↑a) (m:Test A):
  (S.solar A v).defect x (m.eval S.gen)≤a/P.weight v:=by
 rw [le_div_iff₀' (P.pos v), ← S.toSystem.Q_singleton, ← WithTop.coe_le_coe]
 exact (S.maximal.bound ..).trans ha
lemma admissible:S.Admissible (fun x a => S.h x ≤ ↑a) where
 test m:=by rw [h_test,WithTop.coe_zero]
 ten ha hb:=by rw [h_ten,WithTop.coe_add]; exact add_le_add ha hb
 bound ha T m:=WithTop.coe_le_coe.mp ((S.maximal.bound ..).trans ha)
lemma minimal_bounds (L : ∀ {A},S.gen.pt A → ℝ → Prop)
  (contains : ∀ {A} {x:S.gen.pt A} {a:ℝ},S.h x ≤ ↑a → L x a)
  (ten : ∀ {A B} {x:S.gen.pt A} {y:S.gen.pt B} {a b},
   L x a → L y b → L ((BSD.H2.Device.ten _ x y)) (a+b))
  (bound : ∀ {A} {x:S.gen.pt A} {a},L x a → ∀ T (m:Test A),
   S.Q T x (m.eval S.gen)≤a)
  {x:S.gen.pt A} {a} (hx:L x a):S.h x ≤ ↑a:=by
 by_contra! e
 obtain ⟨k,_,B,y,b,hy,T,m,h⟩:=S.maximal.witness e
 have p (n:ℕ):L (tenPow x n) (n*a):=by
  induction n with
  | zero => apply contains; simp [tenPow_zero]
  | succ n ih => rw [tenPow_succ,Nat.cast_succ,add_mul,one_mul]; exact ten ih hx
 exact h.not_ge (bound (ten (p k) (contains hy)) T m)
lemma minimal_scaled (c:ℝ≥0) (hc:c≠0)
  (k : ∀ {A},S.gen.pt A → WithTop ℝ)
  (le : ∀ {A} (x:S.gen.pt A),k x≤c•S.h x)
  (ten : ∀ {A B} (x:S.gen.pt A) (y:S.gen.pt B),
   k ((BSD.H2.Device.ten _ x y))≤k x+k y)
  (bound : ∀ T {A} (x:S.gen.pt A) (m:Test A),
   c•(↑(S.Q T x (m.eval S.gen)):WithTop ℝ)≤k x)
  (x:S.gen.pt A):k x=c•S.h x:=by
 refine le_antisymm (le x) ?_
 suffices S.h x≤c⁻¹•k x by
  have z:=Cost.smul_le this c
  rwa [← mul_smul,mul_inv_cancel₀ hc,one_smul] at z
 refine Cost.upper fun a ha =>
  S.minimal_bounds (fun x a => k x≤c•(↑a:WithTop ℝ))
   (fun h => (le _).trans (Cost.smul_le h c))
   (fun hx hy => (ten ..).trans (by
    rw [WithTop.coe_add,smul_add]
    exact add_le_add hx hy))
   (fun h T m => WithTop.coe_le_coe.mp ((Cost.smul_le_iff hc).mp ((bound ..).trans h))) ?_
 rw [← ha,← mul_smul,mul_inv_cancel₀ hc,one_smul]
end HSystem
def shareN (A B:G):ℝ≥0:=⟨share A B,(share_pos ..).le⟩
@[simp] theorem coe_shareN (A B:G):(shareN A B:ℝ)=share A B:=rfl
lemma shareN_pos (A B:G):0<shareN A B:=share_pos ..
@[simp] theorem shareN_ne (A B:G):shareN A B≠0:=(shareN_pos ..).ne'
@[simp] theorem add_shareN (A B:G):shareN A B+shareN B A=1:=by
 ext
 simp
@[simp] theorem shareN_self (A:G):shareN A A=1/2:=by
 ext
 simp
@[simp] theorem shareN_tensor_right (A B C:G):shareN (A ⊗ C) (B ⊗ C)=shareN A B:=by
 ext
 simp
@[simp] theorem shareN_tensor_left (A B C:G):shareN (C ⊗ A) (C ⊗ B)=shareN A B:=by
 ext
 simp
end H2
section
open CurveBSD.BSD.H2
open CAT
variable {P:H2.Places} {G:Rig} {A B C:G}
lemma SumFrame.cnt_shareN (s:SumFrame A B C):
  cnt C*shareN A B=cnt A:=by
 ext
 simpa [wt] using s.wt_share
end
namespace H2
open CAT
variable {P:H2.Places} {G:Rig} {A B C:G}
lemma Cost.shareN_top (A B:G) (x y:WithTop ℝ):
  shareN A B•x+shareN B A•y=⊤ ↔ x=⊤∨y=⊤:=by
 simp [Cost.smul_eq_top]
namespace HeightSystem
variable (S:HeightSystem P G) (T:Finset P)
lemma Q_mono {T T':Finset P} (h:T⊆T') (x y:S.gen.pt A):
  S.Q T x y≤S.Q T' x y:=
 Finset.sum_le_sum_of_subset_of_nonneg h fun v _ _ =>
  mul_nonneg (P.pos v).le ((S.solar A v).defect_nonneg ..)
@[simp] theorem Q_shift_left (t:ℝ) (x y:S.gen.pt A):
  S.Q T (shift t x) y=S.Q T x y:=by simp [Q]
@[simp] theorem Q_shift_right (t:ℝ) (x y:S.gen.pt A):
  S.Q T x (shift t y)=S.Q T x y:=by simp [Q]
lemma Q_scale {t:ℝ} (ht:0≤t) (x y:S.gen.pt A):
  S.Q T (scale t x) y=t*S.Q T x y:=by
 simp only [Q,Solar.defect_scale _ ht,Finset.mul_sum]
 exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
@[simp] theorem Q_self (x:S.gen.pt A):S.Q T x x=0:=by simp [Q]
@[simp] theorem Q_zero_left (y:S.gen.pt A):S.Q T 0 y=0:=by simp [Q]
@[simp] theorem Q_zero_right (x:S.gen.pt A):S.Q T x 0=0:=by simp [Q]
lemma Q_diff (x y m:S.gen.pt A):
  S.Q T x m-S.Q T y m≤(∑ v∈T,P.weight v)*(2*dist x y*dist 0 m):=by
 unfold Q
 rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
 apply Finset.sum_le_sum
 intro v _
 rw [← mul_sub,Solar.defect,Solar.defect]
 apply mul_le_mul_of_nonneg_left _ (P.pos v).le
 have h:=(abs_le.mp ((S.solar A v).J_sub_left x y ((S.solar A v) m))).2
 rw [Solar.norm] at h
 have h':=(abs_le.mp ((Solar.id _).J_sub_left x y m)).1
 rw [Solar.id_J,Solar.id_J] at h'
 linarith only [h,h']
lemma Q_continuous {α:Type*} [TopologicalSpace α] {x y:α → S.gen.pt A}
  (hx:Continuous x) (hy:Continuous y):
  Continuous (fun i => S.Q T (x i) (y i)):=by
 unfold Q Solar.defect
 exact continuous_finsetSum T fun v _ => continuous_const.mul
  (((S.solar A v).J_continuous hx ((S.solar A v).continuous.comp hy)).sub
   (CurveBSD.Continuous.catPair hx hy))
end HeightSystem
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
open Filter
namespace CurveBSD
open Filter Filter Topology CategoryTheory MonoidalCategory
namespace BSD.H2
open CAT
lemma Solar.J_limit {X Y:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
  [CAT0 X] [IsCone X]
  [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] [CAT0 Y] [CompleteSpace Y]
  (R:Solar X Y) (x:X) (z:Y):
  Tendsto (fun t => pair (R (scale t x)) z/t) atTop (𝓝 (R.J x z)):=by
 have h:Tendsto (fun t:ℝ => (dist 0 z^2/2)/t) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop tendsto_id
 have h':=h.const_add (R.J x z)
 rw [add_zero] at h'
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
 · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
   exact (le_div_iff₀' ht).mpr (R.J_le_pair ht.le ..)
 · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
   rw [div_le_iff₀' ht,mul_add,mul_div_cancel₀ _ ht.ne']
   exact R.pair_le_J ht.le ..
variable {P:Places} {G:Rig} {A B C:G}
section Cross
variable {X:Raw G} [X.Geo]
lemma pair_ten_cross (x:X.pt A) (y:X.pt B) (x' y'):
  pair ((Device.ten _ x y)) ((Device.ten _ x' y')) =
   pair x x'+pair y y'+cross 0 x 0 y'+cross 0 y 0 x':=by
 rw [pair,pair,pair,norm_ten_sq,norm_ten_sq,dist_ten_sq,
  ← add_cross_left x 0 x' y y',cross_flip_left 0 x,
  ← add_cross_right 0 x y 0 y',cross_flip_right 0 x 0 y,
  ← add_cross_right 0 x' y 0 y',cross_flip_right 0 x' 0 y,
  cross_comm 0 y 0 x']
 ring
lemma cross_tenPow_left (x x':X.pt A) (y y':X.pt B) (n:ℕ):
  cross (tenPow x n) (tenPow x' n) y y'=n*cross x x' y y':=by
 induction n with
 | zero => simp [tenPow_zero]
 | succ n ih => rw [tenPow_succ,tenPow_succ,cross_ten_left,ih,Nat.cast_succ,add_mul,one_mul]
lemma dist_sq_tenPow (x x':X.pt A) (n:ℕ):
  dist (tenPow x n) (tenPow x' n)^2 =
   n*dist x x'^2+n*(n-1:ℝ)*cross x x' x x':=by
 induction n with
 | zero => simp [tenPow_zero]
 | succ n ih =>
   rw [tenPow_succ,tenPow_succ,dist_ten_sq,ih,cross_tenPow_left,Nat.cast_succ]
   ring
lemma pair_tenPow (x y:X.pt A) (n:ℕ):
  pair (tenPow x n) (tenPow y n)=n*pair x y+n*(n-1:ℝ)*cross 0 x 0 y:=by
 induction n with
 | zero => simp [tenPow_zero]
 | succ n ih =>
   rw [tenPow_succ,tenPow_succ,pair_ten_cross,ih,
    cross_comm 0 x 0 (tenPow y n),
    ← tenPow_zero_state X A,cross_tenPow_left,cross_tenPow_left,
    cross_comm 0 y 0 x,Nat.cast_succ]
   ring
end Cross
namespace HeightSystem
variable (S:HeightSystem P G) (v:P) (T:Finset P)
@[simp] theorem J_act (e:A ≅ B) (x:S.gen.pt A) (z:(S.loc v).pt A):
  (S.solar B v).J ((Device.act _ e x)) ((Device.act _ e z))=(S.solar A v).J x z:=by
 apply tendsto_nhds_unique ((S.solar B v).J_limit ..)
 simpa only [solar_apply, ← Raw.act_scale,S.R_act,pair_act] using (S.solar A v).J_limit x z
lemma J_blk (s:SumFrame A B C)
  (x:S.gen.pt A) (y:S.gen.pt B)
  (z:(S.loc v).pt A) (w:(S.loc v).pt B):
  (S.solar C v).J (Raw.blk _ s x y) (Raw.blk _ s z w) =
   share A B*(S.solar A v).J x z+share B A*(S.solar B v).J y w:=by
 apply tendsto_nhds_unique ((S.solar C v).J_limit ..)
 apply ((((S.solar A v).J_limit x z).const_mul _).add
  (((S.solar B v).J_limit y w).const_mul _)).congr
 intro t
 rw [← Raw.blk_scale,solar_apply,solar_apply,solar_apply,S.R_blk,pair_blk]
 ring
lemma pair_R_ten (x:S.gen.pt A) (y:S.gen.pt B)
  (z:(S.loc v).pt A) (w:(S.loc v).pt B):
  pair ((Device.ten _ (S.R v x) (S.R v y))) ((Device.ten _ z w)) =
   pair (S.R v x) z+pair (S.R v y) w+vol x*vol w+vol y*vol z:=by
 rw [pair_ten_cross,(S.pureMean_R v x).eq,(S.pureMean_R v y).eq,
  S.vol_R,S.vol_R,vol_zero,vol_zero,sub_zero,sub_zero]
lemma J_ten (x:S.gen.pt A) (y:S.gen.pt B)
  (z:(S.loc v).pt A) (w:(S.loc v).pt B):
  (S.solar (A ⊗ B) v).J ((Device.ten _ x y)) ((Device.ten _ z w)) =
   (S.solar A v).J x z+(S.solar B v).J y w+vol x*vol w+vol y*vol z:=by
 apply tendsto_nhds_unique ((S.solar _ v).J_limit ..)
 apply (((((S.solar A v).J_limit x z).add
  ((S.solar B v).J_limit y w)).add_const _).add_const _).congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
 rw [← Raw.ten_scale,solar_apply,solar_apply,solar_apply,S.R_ten,S.pair_R_ten,
  vol_scale ht.le,vol_scale ht.le,add_div,add_div,add_div,mul_assoc t,mul_assoc t,
  mul_div_cancel_left₀ _ ht.ne',mul_div_cancel_left₀ _ ht.ne']
@[simp] theorem defect_act (e:A ≅ B) (x y:S.gen.pt A):
  (S.solar B v).defect ((Device.act _ e x)) ((Device.act _ e y))=(S.solar A v).defect x y:=by
 simp [Solar.defect]
lemma defect_blk (s:SumFrame A B C)
  (x:S.gen.pt A) (y:S.gen.pt B) (z w):
  (S.solar C v).defect (Raw.blk _ s x y) (Raw.blk _ s z w) =
   share A B*(S.solar A v).defect x z+share B A*(S.solar B v).defect y w:=by
 simp only [Solar.defect,solar_apply,R_blk,J_blk,pair_blk]
 ring
@[simp] theorem defect_ten (x:S.gen.pt A) (y:S.gen.pt B) (z w):
  (S.solar (A ⊗ B) v).defect ((Device.ten _ x y)) ((Device.ten _ z w)) =
   (S.solar A v).defect x z+(S.solar B v).defect y w:=by
 simp only [Solar.defect,solar_apply,R_ten,J_ten,pair_ten,vol_R]
 ring
@[simp] theorem Q_act (e:A ≅ B) (x y:S.gen.pt A):
  S.Q T ((Device.act _ e x)) ((Device.act _ e y))=S.Q T x y:=by simp [Q]
@[simp] theorem Q_ten (x:S.gen.pt A) (y:S.gen.pt B) (z w):
  S.Q T ((Device.ten _ x y)) ((Device.ten _ z w))=S.Q T x z+S.Q T y w:=by
 simp [Q,mul_add,Finset.sum_add_distrib]
@[simp] theorem Q_tenPow (x y:S.gen.pt A) (n:ℕ):
  S.Q T (tenPow x n) (tenPow y n)=n*S.Q T x y:=by
 induction n with
 | zero => simp [tenPow_zero]
 | succ n ih => rw [tenPow_succ,tenPow_succ,Q_ten,ih,Nat.cast_succ,add_mul,one_mul]
lemma Jsum_act (e:A ≅ B) (x:S.gen.pt A) (z : ∀ v,(S.loc v).pt A):
  Jsum P.weight (S.solar B) T (fun v => (Device.act _ e (z v))) ((Device.act _ e x)) =
   Jsum P.weight (S.solar A) T z x:=by simp [Jsum]
lemma Jsum_blk (s:SumFrame A B C)
  (x:S.gen.pt A) (y:S.gen.pt B)
  (z : ∀ v,(S.loc v).pt A) (w : ∀ v,(S.loc v).pt B):
  Jsum P.weight (S.solar C) T (fun v => (Raw.blk _ s (z v) (w v))) (Raw.blk _ s x y) =
   share A B*Jsum P.weight (S.solar A) T z x +
   share B A*Jsum P.weight (S.solar B) T w y:=by
 simp only [Jsum,Finset.mul_sum,← Finset.sum_add_distrib,J_blk]
 apply Finset.sum_congr rfl
 intros
 ring
lemma Jsum_ten (x:S.gen.pt A) (y:S.gen.pt B)
  (z : ∀ v,(S.loc v).pt A) (w : ∀ v,(S.loc v).pt B):
  Jsum P.weight (S.solar (A ⊗ B)) T (fun v => (Device.ten _ (z v) (w v))) ((Device.ten _ x y)) =
   Jsum P.weight (S.solar A) T z x +
   Jsum P.weight (S.solar B) T w y +
   vol x * ∑ v∈T,P.weight v*vol (w v) +
   vol y * ∑ v∈T,P.weight v*vol (z v):=by
 simp only [Jsum,Finset.mul_sum,← Finset.sum_add_distrib,J_ten]
 apply Finset.sum_congr rfl
 intros
 ring
end HeightSystem
variable {X:Raw G}
section Scale
variable [X.Geo] [X.Conical]
end Scale
section Factor
variable [X.Geo] [X.Factor]
lemma dist_sq_tenPow_factor (x y:X.pt A) (n:ℕ):
  dist (tenPow x n) (tenPow y n)^2 =
   n*dist x y^2+n*(n-1:ℝ)*(vol x-vol y)^2:=by
 rw [dist_sq_tenPow,Raw.Factor.eq]
 ring
lemma thin_factor (x y:X.pt A) (n:ℕ):
  ∃ t:ℝ,dist (tenPow x n) (shift t (tenPow y n))^2≤dist x y^2*n:=by
 refine ⟨n*(vol x-vol y), ?_⟩
 rw [dist_comm,dist_sq_shift,dist_sq_tenPow_factor,vol_tenPow,vol_tenPow,
  Raw.mass_eq,dist_comm y x]
 linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (vol x-vol y))]
lemma norm_sq_tenPow_factor {x:X.pt A} (hx:vol x=0) (n:ℕ):
  dist 0 (tenPow x n)^2=n*dist 0 x^2:=by
 rw [← tenPow_zero_state X A,dist_sq_tenPow_factor,hx,vol_zero]
 ring
end Factor
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
open Filter
namespace CurveBSD
open CategoryTheory MonoidalCategory
open scoped NNReal
namespace BSD.H2
open CAT Budgeting Raw
variable {P:Places} {G:Rig} {A B:G}
namespace HeightSystem
variable (S:HeightSystem P G)
def cost (x:S.gen.pt A):WithTop ℝ:=
 ⨆ a:Finset P×Test A,(↑(S.Q a.1 x (a.2.eval S.gen)):WithTop ℝ)
lemma le_cost (T:Finset P) (x:S.gen.pt A) (m:Test A):
  ↑(S.Q T x (m.eval S.gen))≤S.cost x:=by
 unfold cost
 refine le_ciSup (f:=fun a:Finset P×Test A => (↑(S.Q a.1 x (a.2.eval S.gen)):WithTop ℝ)) (OrderTop.bddAbove _) (T,m)
lemma cost_le {x:S.gen.pt A} {a:WithTop ℝ}
  (h : ∀ T (m:Test A), ↑(S.Q T x (m.eval S.gen))≤a):
  S.cost x≤a:=by
 have:Nonempty (Test A):=⟨.zero _⟩
 exact ciSup_le fun _ => h ..
lemma cost_nonneg (x:S.gen.pt A):0≤S.cost x:=by
 simpa using S.le_cost ∅ x (.zero A)
lemma of_lt_cost {x:S.gen.pt A} {a:ℝ} (ha : ↑a<S.cost x):
  ∃ (T:Finset P) (m:Test A),a<S.Q T x (m.eval S.gen):=by
 by_contra! h
 exact ha.not_ge (S.cost_le fun T m => WithTop.coe_le_coe.mpr (h T m))
lemma cost_pair {x:S.gen.pt A} {y:S.gen.pt B} {a b:ℝ}
  (ha : ↑a<S.cost x) (hb : ↑b<S.cost y) (T:Finset P):
  ∃ U,T⊆U ∧ ∃ (m:Test A) (n:Test B),
   a≤S.Q U x (m.eval S.gen)∧b≤S.Q U y (n.eval S.gen):=by
 classical
 obtain ⟨T₁,m,hm⟩:=S.of_lt_cost ha
 obtain ⟨T₂,n,hn⟩:=S.of_lt_cost hb
 refine ⟨T∪(T₁∪T₂),Finset.subset_union_left,m,n,
  hm.le.trans (S.Q_mono ?_ _ _),hn.le.trans (S.Q_mono ?_ _ _)⟩
 · exact Finset.subset_union_left.trans Finset.subset_union_right
 · exact Finset.subset_union_right.trans Finset.subset_union_right
private lemma cost_le_act (e:A ≅ B) (x:S.gen.pt A):
  S.cost x≤S.cost ((Device.act _ e x)):=
 S.cost_le fun T m => by simpa using S.le_cost T ((Device.act _ e x)) (.act e m)
lemma cost_act (e:A ≅ B) (x:S.gen.pt A):
  S.cost ((Device.act _ e x))=S.cost x:=
 le_antisymm (by simpa using S.cost_le_act e.symm ((Device.act _ e x))) (S.cost_le_act ..)
def floorCost:S.gen.Orbit → WithTop ℝ:=
 Orbit.lift _ S.cost_act
@[simp] theorem floorCost_orb (x:S.gen.pt A):
  S.floorCost (S.gen.orb x)=S.cost x:=rfl
lemma demand:Demand S.floorCost where
 nonneg:=Orbit.induction fun _ x => S.cost_nonneg x
 mul:=by
  refine Orbit.induction fun A x => Orbit.induction fun B y => ?_
  rw [← orb_ten,floorCost_orb,floorCost_orb,floorCost_orb]
  refine Cost.lower_add fun a b ha hb => ?_
  obtain ⟨T,_,m,n,hm,hn⟩:=S.cost_pair ha hb ∅
  apply le_trans _ (S.le_cost T ((Device.ten _ x y)) (m.ten n))
  rw [Test.eval_ten,Q_ten]
  exact WithTop.coe_le_coe.mpr (add_le_add hm hn)
variable {S}
lemma Admissible.exists_maximal {L : ∀ {A},S.gen.pt A → ℝ → Prop}
  (H:S.Admissible L):
  ∃ h,S.Maximal h ∧ ∀ {A} {x:S.gen.pt A} {a},L x a → h x ≤ ↑a:=by
 let D (z:S.gen.Orbit) (a:ℝ) := ∃ (A:G) (x:S.gen.pt A),S.gen.orb x=z∧L x a
 have b:Budget S.floorCost D:=by
  refine ⟨⟨_,_,orb_unit S.gen,H.test (.zero _)⟩, ?_, ?_⟩
  · rintro _ _ _ _ ⟨_,x,rfl,hx⟩ ⟨_,y,rfl,hy⟩
    exact ⟨_,_,orb_ten x y,H.ten hx hy⟩
  · rintro _ _ ⟨_,x,rfl,hx⟩
    exact S.cost_le fun T m => WithTop.coe_le_coe.mpr (H.bound hx T m)
 obtain ⟨g,p,k⟩:=price_exists S.demand b
 refine ⟨fun x => g (S.gen.orb x),⟨?_,?_,?_,?_,?_⟩,fun hx => k ⟨_,_,rfl,hx⟩⟩
 · intro A m
   exact le_antisymm (k (a:=0) ⟨_,_,rfl,H.test m⟩)
    ((S.cost_nonneg _).trans (p.covers (S.gen.orb _)))
 · intros; rw [orb_act]
 · intros; rw [orb_ten,p.tensor]
 · intro T A x m
   exact (S.le_cost T x m).trans (p.covers (S.gen.orb _))
 · intro A x a ha
   obtain ⟨n,z,c,hn,hc,h⟩:=p.witness ha
   induction z using Orbit.induction with
   | _ B y =>
     rw [← orb_tenPow,← orb_ten,floorCost_orb] at h
     exact ⟨n,hn,B,y,c,hc,S.of_lt_cost h⟩
end HeightSystem
namespace HSystem
variable (S:HSystem P G)
def orbHeight:S.gen.Orbit → WithTop ℝ:=
 Orbit.lift _ S.h_act
@[simp] theorem orbHeight_orb (x:S.gen.pt A):S.orbHeight (S.gen.orb x)=S.h x:=rfl
lemma cost_le_h (x:S.gen.pt A):S.cost x≤S.h x:=
 S.cost_le fun T m => S.maximal.bound T x m
lemma price:Price S.floorCost S.orbHeight where
 neutral:=S.h_zero _
 tensor:=Orbit.induction fun _ x => Orbit.induction fun _ y => S.h_ten x y
 covers:=Orbit.induction fun _ x => S.cost_le_h x
 witness {z}:=by
  induction z using Orbit.induction with
  | _ A x =>
    intro a ha
    obtain ⟨k,hk,B,y,b,hy,T,m,h⟩:=S.maximal.witness (x:=x) ha
    refine ⟨k,S.gen.orb y,b,hk,hy,?_⟩
    rw [← orb_tenPow,← orb_ten,HeightSystem.floorCost_orb]
    exact (WithTop.coe_lt_coe.mpr h).trans_le (S.le_cost T _ m)
lemma amplify {x:S.gen.pt A} {a:ℝ} (ha : ↑a<S.h x):
  ∃ C,0≤C ∧ ∀ (n:ℕ) {D} (z w:S.gen.pt D),
   S.gen.orb z=S.gen.orb x^n →
   ∀ b:ℝ,S.h w ≤ ↑b →
   n*a≤b+C*Real.sqrt n*dist z w:=by
 obtain ⟨k,hk,B,y,c,hy,T,m,h⟩:=S.maximal.witness ha
 let m₀:=m.shift (-vol (m.eval S.gen))
 let M:=m₀.eval S.gen
 have hv:vol M=0:=by simp [M,m₀]
 have h₀:k*a+c≤S.Q T ((Device.ten _ (tenPow x k) y)) M:=by
  simpa [M,m₀] using h.le
 let W := ∑ v∈T,P.weight v
 have hW:0≤W:=Finset.sum_nonneg fun v _ => (P.pos v).le
 refine ⟨W*(2*dist 0 M),by positivity, ?_⟩
 intro n D z w hz b hw
 have oi:S.gen.orb ((Device.ten _ (tenPow z k) (tenPow y n))) =
   S.gen.orb (tenPow ((Device.ten _ (tenPow x k) y)) n):=by
  simp only [orb_ten,orb_tenPow,hz,mul_pow,← pow_mul]
  rw [mul_comm n k]
 obtain ⟨e,he⟩:=orb_eq.mp oi
 let X:=tenPow ((Device.ten _ (tenPow x k) y)) n
 let Y:=(Device.act _ e (((Device.ten _ (tenPow w k) (tenPow y n)))))
 have hd:dist X Y≤k*dist z w:=by
  rw [show X=_ from he.symm]
  unfold Y
  rw [Device.dist_act,Device.dist_ten_right]
  exact dist_tenPow_le ..
 have hM:dist 0 (tenPow M n)=Real.sqrt n*dist 0 M:=by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [norm_sq_tenPow_factor hv,mul_pow,Real.sq_sqrt (by positivity)]
 have ht:=S.Q_diff T X Y (tenPow M n)
 rw [hM] at ht
 have lo:n*(k*a+c)≤S.Q T X (tenPow M n):=by
  unfold X
  rw [HeightSystem.Q_tenPow]
  exact mul_le_mul_of_nonneg_left h₀ (by positivity)
 have hi:S.Q T Y (tenPow M n)≤k*b+n*c:=by
  unfold M
  rw [← Test.eval_pow, ← WithTop.coe_le_coe]
  refine (S.maximal.bound ..).trans ?_
  unfold Y
  rw [h_act,h_ten,h_tenPow,h_tenPow]
  simpa only [Cost.smul_coe,NNReal.coe_natCast,WithTop.coe_add] using add_le_add (Cost.smul_le hw (k:ℝ≥0)) (Cost.smul_le hy (n:ℝ≥0))

 have err:=mul_le_mul_of_nonneg_left hd
  (show 0≤W*2*Real.sqrt n*dist 0 M by positivity)
 apply (mul_le_mul_iff_right₀ (show 0<(k:ℝ) by positivity)).mp
 linarith only [err,lo,hi,ht]
open Filter Filter Topology
lemma lsc_h (A:G):LowerSemicontinuous (fun x:S.gen.pt A => S.h x):=by
 intro x b hb
 change b<S.h x at hb
 obtain ⟨r,rfl,_⟩:=WithTop.lt_iff_exists_coe.mp hb
 obtain ⟨a,ra,ha⟩:=Cost.between hb
 rw [WithTop.coe_lt_coe] at ra
 obtain ⟨C,_,h⟩:=S.amplify ha
 have lim:Tendsto (fun w => r+C*dist x w) (𝓝 x) (𝓝 r):=by
  have hc:Continuous (fun w => r+C*dist x w):=by fun_prop
  simpa using hc.tendsto x
 filter_upwards [(tendsto_order.mp lim).2 a ra] with w hw
 by_contra! bad
 exact hw.not_ge (by simpa using h 1 x w (pow_one _).symm r bad)
lemma h_double_le (s:SumFrame A A B) (x y:S.gen.pt A):
  S.h (Raw.blk _ s x y) ≤ shareN A A • S.h x + shareN A A • S.h y := by
 refine Cost.upper_lin (shareN_ne A A) (shareN_ne A A) fun a b ha hb =>
  Cost.lower fun c hc => ?_
 obtain ⟨L,_,gap⟩:=S.amplify hc
 rw [coe_shareN,share_self,WithTop.coe_le_coe, ← sub_nonpos]
 refine balance_gap (C:=dist x y^2) (L:=L) fun n => ?_
 obtain ⟨E,_,m,e,d⟩:=balance s (sq_nonneg _) (thin_factor x y) n
 refine ⟨_,d,?_⟩
 have h:=gap (2*n) (tenPow (Raw.blk _ s x y) _)
  ((Device.act _ e (((Device.ten _ (((Device.ten _ (tenPow x n) (tenPow y n)))) (m.eval S.gen))))))
  (orb_tenPow ..) (n*a+n*b) (by
   rw [h_act,h_ten,h_ten,h_tenPow,h_tenPow,h_test,ha,hb,Cost.smul_coe,Cost.smul_coe,
    NNReal.coe_natCast, ← WithTop.coe_add,add_zero])
 rw [Nat.cast_mul,Nat.cast_ofNat] at h
 linarith only [h]
end HSystem
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
structure GaugeFix (R A B:Type) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] where
 i:A →ₐ[R] B
 j:A →ₐ[R] B
 s:B →ₗ[R] A
 split (a:A):j (s (j a-i a))-i (s (j a-i a))=j a-i a
variable {R A B:Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
namespace GaugeFix
abbrev near (I:Ideal R) (a:A):=a∈I.map (algebraMap R A)
variable {I:Ideal R}
lemma map_near (f:A →ₗ[R] B) {a} (h:near I a):near I (f a):=by
 have le:=Submodule.smul_top_le_comap_smul_top I f
 rw [Ideal.smul_top_eq_map,Ideal.smul_top_eq_map] at le
 exact le h
lemma nil_near (hI:IsNilpotent I) {a:A} (h:near I a):IsNilpotent a:=by
 obtain ⟨n,e⟩:=hI
 have k:=Ideal.pow_mem_pow h n
 rw [← Ideal.map_pow,e,Ideal.zero_eq_bot,Ideal.map_bot] at k
 exact ⟨n,k⟩
lemma mul_near {a b:A} {n:ℕ} (h:near (I^n) a) (k:near I b):
  near (I^(n+1)) (a*b):=by
 rw [near,pow_succ,Ideal.map_mul]
 exact Ideal.mul_mem_mul h k
variable (g:GaugeFix R A B)
def d:=g.j.toLinearMap-g.i.toLinearMap
def p:=g.d.comp g.s
@[simp] lemma pd (u:A):g.p (g.d u)=g.d u:=g.split u
@[simp] lemma pp (D:B):g.p (g.p D)=g.p D:=g.pd _
def Adj (u:A) (D E:B):Prop:=
 g.i u*(1+E)=g.j u*(1+D)
lemma Adj.trans {g:GaugeFix R A B} {u v:A} {D E H:B}
  (h:g.Adj u D E) (k:g.Adj v E H):g.Adj (u*v) D H:=by
 rw [Adj,map_mul,map_mul,mul_assoc,k,mul_left_comm,h,mul_left_comm,mul_assoc]
private lemma step (hI:IsNilpotent I) {D:B} (hD:near I D)
  (n:ℕ) (hp:near (I^n) (g.p D)):
  ∃ u E,IsUnit u∧g.Adj u D E∧near I E∧near (I^(n+1)) (g.p E):=by
 let w:=g.s (g.p D)
 have hw:near I w:=map_near _ (map_near _ hD)
 have hn:near (I^n) w:=map_near _ hp
 let u:=1-w
 have hu:IsUnit u:=(nil_near hI hw).isUnit_one_sub
 obtain ⟨E,e⟩ : ∃ E,g.Adj u D E:=by
  obtain ⟨z,hz⟩:g.i u∣g.j u*(1+D):=(hu.map g.i).dvd
  exact ⟨z-1,by rw [Adj,add_sub_cancel,hz]⟩
 have eq:E=D-g.p D+(g.i w*E-g.j w*D):=by
  have p:g.j w-g.i w=g.p D:=g.pp D
  simp only [Adj,u,map_sub,map_one] at e
  rw [← p]
  linear_combination e
 have hE:near I E:=by
  rw [eq]
  exact add_mem (sub_mem hD (map_near _ hD))
   (sub_mem (Ideal.mul_mem_right _ _ (map_near g.i.toLinearMap hw)) (Ideal.mul_mem_left _ _ hD))
 refine ⟨u,E,hu,e,hE,?_⟩
 rw [eq,map_add,map_sub,g.pp,sub_self,zero_add]
 exact map_near _ (sub_mem
  (mul_near (map_near g.i.toLinearMap hn) hE)
  (mul_near (map_near g.j.toLinearMap hn) hD))
lemma normalize (hI:IsNilpotent I) {D:B} (hD:near I D):
  ∃ u E,IsUnit u∧g.Adj u D E∧near I E∧g.p E=0:=by
 have hw (n:ℕ) : ∃ u E,IsUnit u∧g.Adj u D E∧near I E∧near (I^n) (g.p E):=by
  induction n with
  | zero => exact ⟨1,D,isUnit_one,by simp [Adj],hD,by simp [near,Ideal.map_top]⟩
  | succ n ih =>
    obtain ⟨u,E,hu,ha,hE,p⟩:=ih
    obtain ⟨v,F,hv,hb,k⟩:=g.step hI hE n p
    exact ⟨_,_,hu.mul hv,ha.trans hb,k⟩
 obtain ⟨n,e⟩:=hI
 simpa [near,e] using hw n
lemma unique
  (scalars : ∀ u,g.i u=g.j u → ∃ c,algebraMap R A c=u)
  (hI:IsNilpotent I) {D E:B} (hD:near I D) (hE:near I E)
  (pD:g.p D=0) (pE:g.p E=0)
  {u:A} (hu:IsUnit u) (h:g.Adj u D E):
  D=E:=by
 let w:=g.s (g.d u)
 have:g.d (u-w)=0:=by rw [map_sub]; exact sub_eq_zero.mpr (g.pd u).symm
 obtain ⟨c,hc⟩:=scalars _ (sub_eq_zero.mp this).symm
 have eu:u=w+algebraMap R A c:=by rw [hc]; abel
 have eq:g.d u=g.p (g.i w*E-g.j w*D):=by
  have a:g.d u=g.i u*E-g.j u*D:=by
   change g.j u-g.i u=_
   rw [Adj] at h
   linear_combination -h
  rw [← g.pd u,a,eu,map_add,map_add,g.i.commutes,g.j.commutes, add_mul,add_mul,← Algebra.smul_def,← Algebra.smul_def,

   map_sub,map_add,map_add,map_sub,map_smul,map_smul,pD,pE,smul_zero,add_zero,add_zero]
 have nearer (n:ℕ):near (I^n) (g.d u):=by
  induction n with
  | zero => simp [near,Ideal.map_top]
  | succ n ih =>
    have hw:=map_near g.s ih
    rw [eq]
    exact map_near _ (sub_mem
     (mul_near (map_near g.i.toLinearMap hw) hE)
     (mul_near (map_near g.j.toLinearMap hw) hD))
 obtain ⟨n,e⟩:=hI
 have dz:g.d u=0:=by simpa [near,e] using nearer n
 rw [Adj,show g.j u=g.i u from sub_eq_zero.mp dz] at h
 exact add_left_cancel ((hu.map g.i).mul_right_inj.mp h.symm)
lemma exists_split {K:Type} [Field K] [Algebra K A] [Algebra K B]
  (i j:A →ₐ[K] B):
  ∃ s:B →ₗ[K] A, ∀ a:A,j (s (j a-i a))-i (s (j a-i a))=j a-i a:=by
 let d:=j.toLinearMap-i.toLinearMap
 obtain ⟨l,h⟩:=d.rangeRestrict.exists_rightInverse_of_surjective
  (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
 obtain ⟨s,rfl⟩:=l.exists_extend
 exact ⟨s,fun a => congrArg Subtype.val (DFunLike.congr_fun h (d.rangeRestrict a))⟩
open TensorProduct
def bc (S:Type) [CommRing S] [Algebra R S]:
  GaugeFix S (S ⊗[R] A) (S ⊗[R] B) where
 i:=Algebra.TensorProduct.map (AlgHom.id _ _) g.i
 j:=Algebra.TensorProduct.map (AlgHom.id _ _) g.j
 s:=LinearMap.baseChange S g.s
 split a:=by
  induction a using TensorProduct.inductionOn with
  | tmul x a =>
    simp only [Algebra.TensorProduct.map_tmul, ← tmul_sub,LinearMap.baseChange_tmul,g.split]
    rfl
  | add a b ha hb =>
    rw [map_add,map_add,add_sub_add_comm,map_add,map_add,map_add,add_sub_add_comm,ha,hb]
lemma bc_i {S:Type} [CommRing S] [Algebra R S] (x:S) (a:A):
  (g.bc S).i (x ⊗ₜ[R] a)=x ⊗ₜ[R] g.i a:=Algebra.TensorProduct.map_tmul ..
lemma bc_j {S:Type} [CommRing S] [Algebra R S] (x:S) (a:A):
  (g.bc S).j (x ⊗ₜ[R] a)=x ⊗ₜ[R] g.j a:=Algebra.TensorProduct.map_tmul ..
lemma bc_p {S:Type} [CommRing S] [Algebra R S] (x:S) (b:B):
  (g.bc S).p (x ⊗ₜ[R] b)=x ⊗ₜ[R] g.p b:=by
 change (g.bc S).j (g.s.baseChange S (x ⊗ₜ[R] b)) -
  (g.bc S).i (g.s.baseChange S (x ⊗ₜ[R] b))=_
 rw [LinearMap.baseChange_tmul,bc_i,bc_j, ← tmul_sub]
 rfl
end GaugeFix
noncomputable local instance projection460L189p1:BsdAux.TypeOf (@Test.algebra) := @Test.algebra
open TensorProduct CategoryTheory
variable {S T:Test R}
namespace Test
variable (A)
def tensorMap (i:S ⟶ T):(S ⊗[R] A) →+* (T ⊗[R] A):=
 (Algebra.TensorProduct.map i.alg (AlgHom.id _ _)).toRingHom
lemma tensorMap_tmul (i:S ⟶ T) (x:S) (a:A):
  tensorMap A i (x ⊗ₜ[R] a)=i.φ x ⊗ₜ[R] a:=
 Algebra.TensorProduct.map_tmul ..
lemma tensorMap_over (i:S ⟶ T):
  (tensorMap A i).comp (algebraMap S _)=(algebraMap T _).comp i.φ:=
 RingHom.ext fun x => tensorMap_tmul A i x 1
lemma tensorMap_surjective {i:S ⟶ T} (h:Function.Surjective i.φ):
  Function.Surjective (tensorMap A i):=
 LinearMap.rTensor_surjective A (g:=i.alg.toLinearMap) h
lemma tensorMap_ker {i:S ⟶ T} (h:Function.Surjective i.φ):
  RingHom.ker (tensorMap A i)=(RingHom.ker i.φ).map (algebraMap S _):=
 Algebra.TensorProduct.rTensor_ker i.alg h
lemma tensorMap_near {I:Ideal S} {J:Ideal T}
  (i:S ⟶ T) (he:I.map i.φ≤J)
  {x} (hx:GaugeFix.near I x):
  GaugeFix.near J (tensorMap A i x):=by
 have h:=Ideal.mem_map_of_mem (tensorMap A i) hx
 rw [Ideal.map_map,tensorMap_over,← Ideal.map_map] at h
 exact Ideal.map_mono he h
end Test
lemma GaugeFix.bc_p_map (g:GaugeFix R A B) (i:S ⟶ T) (x:S ⊗[R] B):
  (g.bc T).p (Test.tensorMap B i x)=Test.tensorMap B i ((g.bc S).p x):=by
 induction x using TensorProduct.inductionOn with
 | tmul => rw [Test.tensorMap_tmul,bc_p,bc_p,Test.tensorMap_tmul]
 | add => simp_all
lemma Test.tensorMap_repr {ι:Type*} (b:Module.Basis ι R A)
  (i:S ⟶ T) (x:S ⊗[R] A) (k:ι):
  (b.baseChange T).repr (Test.tensorMap A i x) k=i.φ ((b.baseChange S).repr x k):=by
 induction x using TensorProduct.inductionOn with
 | tmul =>
   rw [Test.tensorMap_tmul,Module.Basis.baseChange_repr_tmul,Module.Basis.baseChange_repr_tmul]
   exact (map_smul i.alg _ _).symm
 | add => simp_all
end CurveBSD.BSD.Common
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory CategoryTheory Limits SharedCat CurveBSD.BSD.P2.Count CountCat Filter
namespace Count
variable {L:Type*} [CompleteLattice L]
def Regular (g:ℝ → L):Prop:=
 ∃ f:Score L,f.Bounded∧f.level=g
open Classical in
def regularize (g:ℝ → L):Score L:=
 if h:Regular g then h.choose else 0
lemma Regular.level {g:ℝ → L} (h:Regular g):
  (regularize g).level=g:=by
 rw [regularize,dite_eq_left h]; exact h.choose_spec.2
variable {σ:Scale} (c:Coords σ) (F:Level) (p d:Pole)
def roomCut (q:Pole):Subobject (room c F p):=
 imageSubobject (roomIncl c F q p)
open Classical in
def pinScore:Score (Subobject (room c F p)):=
 if d.IsPin∧0<d then
  regularize (fun t => roomCut c F p (p-t⁺ • d))
 else 0
end Count
namespace Canvas
variable (C:Canvas) {ι:Type} [Fintype ι] [DecidableEq ι]
 (P:ι → Pencil) (a:ι → ℚ) (p:Pole)
abbrev obj:CountCat (C.scale ι):=room (C.coords P a) C.F p
lemma len_obj:len (C.obj P a p)=volume a⁺ / C.c*p.width⁺ := by
 rw [len_room,volume_coords]
 have h:(C.F.degree:ℝ)≠0:=by exact_mod_cast C.F.degree_pos.ne'
 rw [mul_comm (C.F.degree:ℝ), ← div_div,div_mul_cancel₀ _ h]
abbrev read (I:Index) (x:Lists I (Box P a)):(C.obj P a p).Test I:=
 roomRead (C.coords P a) C.F p I x
variable (i:ι) (b:(P i).Point)
def JetTest (m:ℕ → ℕ) (U:Subobject (C.obj P a p)):Prop:=
 ∀ (I:Index) (x:Lists I (Box P a)),BB (C.scale ι) C.F p x →
  (In (C.read P a p I x) U ↔
   ∀ᶠ r in pairs (C.scale ι) I,Vanish P (degrees P a r.n) i b (m r.n) (delta x r))
open Classical in
def jetCut (m:ℕ → ℕ):Subobject (C.obj P a p):=
 if h : ∃ U,C.JetTest P a p i b m U then h.choose else ⊥
def jetScore:Score (Subobject (C.obj P a p)):=
 regularize fun t => C.jetCut P a p i b (rows t)
def mark:Marker P → Score (Subobject (C.obj P a p))
 | .pin d => pinScore (C.coords P a) C.F p d
 | .jet i b => C.jetScore P a p i b
end CurveBSD.BSD.P2.Canvas
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
open BSD.P2.Count
open Filter
namespace BSD.H2
structure Lab (σ:Scale) where
 label:Label σ
abbrev Label.lab {σ:Scale} (A:Label σ):Lab σ:=⟨A⟩
namespace Lab
variable {σ:Scale} {A B C:Lab σ}
instance:CoeFun (Lab σ) (fun _ => ℕ → Letter):=⟨fun A => A.label⟩
abbrev carrier (A:Lab σ) (n:ℕ):Type:=A n
abbrev Map (A B:Lab σ):=Label.Map A.label B.label
abbrev IndexOf (I:Lab σ):Index where
 val:=I.carrier
 fintype _:=Fintype.ofFinite _
abbrev Test (A I:Lab σ):=Reduced σ (IndexOf I) A.carrier
abbrev test (A I:Lab σ):Map I A →+ Test A I:=
 Reduced.mk σ (IndexOf I) A.carrier
variable {I:Lab σ}
abbrev reindex {J:Lab σ} (p:Map J I):Test A I →+ Test A J:=Reduced.reindex p
def Natural {X Y:Lab σ} (u : ∀ I:Lab σ,X.Test I →+ Y.Test I):Prop:=
 ∀ (I J:Lab σ) (p : ∀ n,J n → I n) (x:X.Test I),
  reindex p (u I x)=u J (reindex p x)
def homGroup (X Y:Lab σ):AddSubgroup (∀ I:Lab σ,X.Test I →+ Y.Test I) :=
 { carrier:={u | Natural (X:=X) (Y:=Y) u}
 , zero_mem' _ _ p _:=map_zero (reindex p)
 , add_mem' {u v} hu hv I J p x:=by
    simp only [Pi.add_apply,AddMonoidHom.add_apply,map_add,hu I J p x,hv I J p x]
 , neg_mem' {u} hu I J p x:=by
    simp only [Pi.neg_apply,AddMonoidHom.neg_apply,map_neg,hu I J p x] }
instance:SmallCategory (Lab σ) where
 Hom X Y:=homGroup X Y
 id _:=⟨fun _ => AddMonoidHom.id _,fun _ _ _ _ => rfl⟩
 comp u v:=⟨fun I => (v.1 I).comp (u.1 I),fun I J p x =>
  (v.2 I J p (u.1 I x)).trans (congrArg (v.1 J) (u.2 I J p x))⟩
variable {X Y Z:Lab σ}
def app (I:Lab σ) (u:X ⟶ Y):X.Test I →+ Y.Test I:=u.1 I
lemma naturality (u:X ⟶ Y) {I J:Lab σ} (p : ∀ n,J n → I n) (x:X.Test I):
  reindex p (app I u x)=app J u (reindex p x):=u.2 I J p x
lemma hom_ext {u v:X ⟶ Y}
  (h : ∀ I x,app I u x=app I v x):u=v:=
 Subtype.ext <| funext fun I => AddMonoidHom.ext (h I)
def mkHom (u : ∀ I,X.Test I →+ Y.Test I)
  (hu:Natural (X:=X) (Y:=Y) u):X ⟶ Y:=⟨u,hu⟩
instance:Preadditive (Lab σ) :=
 { homGroup X Y:=inferInstanceAs (AddCommGroup (homGroup X Y))
 , add_comp _ _ _ u v w:=hom_ext fun I x => map_add (app I w) (app I u x) (app I v x)
 , comp_add _ _ _ _ _ _:=rfl }
@[simp] theorem app_id (I:Lab σ) (x:X.Test I):app I (𝟙 X) x=x:=rfl
@[simp] theorem app_comp (I:Lab σ) (u:X ⟶ Y) (v:Y ⟶ Z) (x:X.Test I):
  app I (u ≫ v) x=app I v (app I u x):=rfl
@[simp] theorem app_add (I:Lab σ) (u v:X ⟶ Y) (x:X.Test I):
  app I (u+v) x=app I u x+app I v x:=rfl
@[simp] theorem app_sub (I:Lab σ) (u v:X ⟶ Y) (x:X.Test I):
  app I (u-v) x=app I u x-app I v x:=rfl
@[simp] theorem app_zero (I:Lab σ) (x:X.Test I):app I (0:X ⟶ Y) x=0:=rfl
abbrev prod (A B:Lab σ):=(A.label ⊗ B.label).lab
open Reduced (mk_surj mk_eq_mk)
def universal (X:Lab σ):X.Test X:=
 X.test _ (fun _ x => x)
lemma hom_ext_universal {u v:X ⟶ Y}
  (h:app X u X.universal=app X v X.universal):u=v:=by
 apply hom_ext
 intro I x
 obtain ⟨x,rfl⟩:=mk_surj x
 change app I u (reindex x X.universal)=app I v (reindex x X.universal)
 rw [← naturality,h,naturality]
def Rep (u:X ⟶ Y) (f : ∀ n,X n → Y n):Prop:=
 app X u X.universal=Y.test X f
lemma exists_rep (u:X ⟶ Y) : ∃ f,Rep u f:=by
 obtain ⟨f,h⟩:=mk_surj (app X u X.universal)
 exact ⟨f,h.symm⟩
namespace Rep
variable {u v:X ⟶ Y} {f g : ∀ n,X n → Y n}
lemma app_test (h:Rep u f) (x : ∀ n,I n → X n):
  app I u (X.test I x)=Y.test I (fun n i => f n (x n i)):=by
 change app I u (reindex x X.universal)=_
 unfold Rep at h
 rw [← naturality,h]; rfl
lemma eq_iff (h:Rep u f) (k:Rep v g):
  u=v ↔ cost σ (f-g)=0:=by
 unfold Rep at *
 rw [←mk_eq_mk (I:=X.IndexOf), ← h, ← k]
 exact ⟨fun e => by rw [e],hom_ext_universal⟩
lemma congr (h:Rep u f) (k:cost σ (f-g)=0):Rep u g:=
 h.trans ((mk_eq_mk ..).mpr k)
lemma comp {v:Y ⟶ Z} {g} (h:Rep u f) (k:Rep v g):
  Rep (u ≫ v) (fun n => g n∘f n):=by
 unfold Rep at h ⊢
 rw [app_comp,h]
 exact k.app_test _
lemma add (h:Rep u f) (k:Rep v g):Rep (u+v) (f+g):=by
 unfold Rep at *
 rw [app_add,h,k,map_add]
lemma sub (h:Rep u f) (k:Rep v g):Rep (u-v) (f-g):=by
 unfold Rep at *
 rw [app_sub,h,k,map_sub]
lemma id:Rep (𝟙 X) (fun _ x => x):=rfl
lemma zero:Rep (0:X ⟶ Y) 0:=by rw [Rep,app_zero,map_zero]
end Rep
def byRep (X Y:Lab σ) (f : ∀ n,X n → Y n):X ⟶ Y:=by
 classical
 exact if h:AlmostAdd σ f then mkHom (fun I => h.reduced I.IndexOf)
  (fun I J p x => by obtain ⟨x,rfl⟩:=mk_surj x; rfl) else 0
variable {f : ∀ n,X n → Y n}
lemma rep_byRep (h:AlmostAdd σ f):Rep (byRep X Y f) f:=by
 rw [byRep,dite_eq_left h]; rfl
lemma test_eq_test {x y:Map I X}:
  test X I x=test X I y ↔ cost σ (x-y)=0:=
 mk_eq_mk (I:=I.IndexOf) x y
lemma Rep.almostAdd {u:X ⟶ Y} (h:Rep u f):AlmostAdd σ f:=
 aux (I:=X.prod X) (fun _ => Prod.fst) (fun _ => Prod.snd)
where
 aux {I:Lab σ} (x y:Map I X):
   cost σ ((fun n i => f n ((x+y) n i)) -
    ((fun n i => f n (x n i))+(fun n i => f n (y n i))))=0:=by
  rw [← test_eq_test (X:=Y) (I:=I),map_add,
    ← h.app_test, ← h.app_test, ← h.app_test,map_add,map_add]
def ofAdd (X Y:Lab σ) (f : ∀ n,X n →+ Y n):X ⟶ Y:=
 byRep X Y (fun n => f n)
lemma rep_ofAdd (f : ∀ n,X n →+ Y n):
  Rep (ofAdd X Y f) (fun n => f n):=
 rep_byRep (.of_eventually (Eventually.of_forall fun _ => map_add _))
lemma Rep.ext {u v:X ⟶ Y} {f g} (h:Rep u f) (k:Rep v g)
  (eq : ∀ n x,f n x=g n x):u=v:=
 hom_ext_universal (h.trans ((congrArg _ (funext fun n => funext (eq n))).trans k.symm))
def frame (X Y:Lab σ):SumFrame X Y (X.prod Y):=
 let P:=X.prod Y
 let fst:=ofAdd P X (fun n => .fst (X n) (Y n))
 have rfst:Rep fst (fun _ => Prod.fst):=rep_ofAdd _
 let snd:=ofAdd P Y (fun n => .snd (X n) (Y n))
 have rsnd:Rep snd (fun _ => Prod.snd):=rep_ofAdd _
 let inl:=ofAdd X P (fun n => .inl (X n) (Y n))
 have rinl:Rep inl (fun _ => (fun x => (x,0))):=rep_ofAdd _
 let inr:=ofAdd Y P (fun n => .inr (X n) (Y n))
 have rinr:Rep inr (fun _ => (fun y => (0,y))):=rep_ofAdd _
 { fst,snd,inl,inr
   inl_fst:=(rinl.comp rfst).ext .id (fun _ _ => rfl)
   inl_snd:=(rinl.comp rsnd).ext .zero (fun _ _ => rfl)
   inr_fst:=(rinr.comp rfst).ext .zero (fun _ _ => rfl)
   inr_snd:=(rinr.comp rsnd).ext .id (fun _ _ => rfl)
   total:=((rfst.comp rinl).add (rsnd.comp rinr)).ext .id fun _ z =>
    Prod.ext (add_zero z.1) (zero_add z.2) }
namespace Rep
lemma fst:Rep (frame X Y).fst (fun _ => Prod.fst):=
 rep_ofAdd _
lemma snd:Rep (frame X Y).snd (fun _ => Prod.snd):=
 rep_ofAdd _
lemma inl:Rep (frame X Y).inl (fun _ => (fun x => (x,0))):=
 rep_ofAdd _
lemma inr:Rep (frame X Y).inr (fun _ => (fun y => (0,y))):=
 rep_ofAdd _
lemma neg {u:X ⟶ Y} (h:Rep u f):Rep (-u) (-f):=by
 simpa only [zero_sub] using Rep.zero.sub h
lemma of_eq {u:X ⟶ Y} (h:Rep u f) {g:Map X Y}
  (eq : ∀ n x,f n x=g n x):Rep u g:=
 h.trans (congrArg _ (funext fun n => funext (eq n)))
end Rep
open CategoryTheory.Limits
lemma unit_isZero:IsZero (𝟙_ (Label σ)).lab:=
 (IsZero.iff_id_eq_zero _).mpr (Rep.id.ext .zero (fun _ _ => rfl))
instance:HasZeroObject (Lab σ):=⟨_,unit_isZero⟩
instance:HasBinaryBiproducts (Lab σ):=
 ⟨fun X Y => hasBinaryBiproduct_of_total (frame X Y).bin.toBinaryBicone (frame X Y).total⟩
instance:HasFiniteBiproducts (Lab σ):=
 have:HasFiniteProducts (Lab σ):=hasFiniteProducts_of_has_binary_and_terminal
 HasFiniteBiproducts.of_hasFiniteProducts
end Lab
end BSD.H2
end CurveBSD
end
end
