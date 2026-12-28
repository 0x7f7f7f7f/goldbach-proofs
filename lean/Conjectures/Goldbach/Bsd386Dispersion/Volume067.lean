import Conjectures.Goldbach.Bsd386Dispersion.Volume060
import Conjectures.Goldbach.Bsd386Dispersion.Volume062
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
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι} {v:View K z} {L D:Type}
variable {c:ι → Base} {r:Feed v D} {w:World v} {b:ℝ} {t:TestWord K D}
structure Vocal (c:ι → Base) (r:Feed v D):Prop where
 air:OnAir ⊥ c r
 cheap {x:D → K} {b} (h : ∀ i,Deep b (x i)):
  Cheap (⊥:World v) (locs c) b (beam r x)
lemma Vocal.of_supply [Finite L] {r:Feed v L} {s:L → D}
  (held : ∀ᶠ i in z.ul,(v.s i).bg.Holds (locs c i) (s∘r i)):
  Vocal c (offer (v:=v) r s):=by
 have cheap (x:D → K) (a:ℝ) (h : ∀ l,Deep a (x (s l))):
   Cheap (⊥:World v) (locs c) a (beam (offer r s) x):=by
  rw [show beam (v:=v) (offer r s) x=sym v (fun i l => x (s (r i l))) from
   funext fun i => by rw [beam_apply,sym_apply]; rfl]
  refine Cheap.held ?_ (.of_forall fun i l => h _)
  filter_upwards [held] with i hi l m e
  exact congrArg x (hi e)
 refine ⟨fun x => ?_,fun h => cheap _ _ fun _ => h _⟩
 obtain ⟨_,d⟩:=finite_deep (x∘s)
 exact (cheap x _ d).val.bounded
lemma Trial.vocal [Finite L] {F:Reel ι K L} (τ:Trial z F)
  {s:L → D} (held:z.Holds F (locs c) s):
  Vocal c (τ.feed s):=
 Vocal.of_supply (τ.holds held)
def Enforces (z:Zoom ι) (c:ι → Base) (G:Reel ι K D) (t:TestWord K D) (b:ℝ):Prop:=
 ∀ ⦃v:View K z⦄ (r:Feed v D),Vocal c r →
  ∃ w:World v, ∃ a,(account w).Logs (bg v*pull r G) a ∧
   (w.Sound → Pin w c r t b)
lemma Enforces.upper {G:Reel ι K D} (h:Enforces z c G t b)
  (ok:Vocal c r) (k:(bg v*pull r G).Clears) {a} (l:a<b):
  (bg v*pull r G).Upper (pull r (ping z c t a)) 0:=by
 obtain ⟨_,_,e,p⟩:=h _ ok
 exact ((p (e.clears k)).upper (ok.air.mono bot_le) l).transfer e
lemma Enforces.from_ledger [Finite L] {G:Reel ι K D} (h:Enforces z c G t b)
  (A:Ledger v) {r:Feed v L} {s:L → D}
  (held : ∀ᶠ i in z.ul,(A.f i).Holds (locs c i) (s∘r i))
  (k:(A*pull (offer r s) G).Clears) {a} (l:a<b):
  (A*pull (offer r s) G).Upper (pull (offer r s) (ping z c t a)) 0:=
 h.upper (Vocal.of_supply (v:=relight A) (r:=r) (s:=s) held) k l
lemma erase {A B:Ledger v} {p:ι → Point}
  (held : ∀ᶠ i in z.ul,(A.f i).Holds (p i) (r i))
  (dvd : ∀ᶠ i in z.ul,B.f i∣A.f i):
  ∃ C:Ledger v,(∀ᶠ i in z.ul,(C.f i).Holds (p i) (r i))∧(C*B).Logs A 0:=by
 classical
 let q i:=if e:B.f i∣A.f i then Exists.choose e else 1
 refine ⟨⟨fun i => Factor.record (p i) (r i)*q i⟩,
  .of_forall (fun i => (Factor.holds_record _ _).mul _),?_⟩
 filter_upwards [held,dvd] with i h d
 have e:A.f i=B.f i*q i:=by
  rw [show q i=Exists.choose d by simp [q,d]]
  exact Exists.choose_spec d
 change Factor.record (p i) (r i)*q i*B.f i=A.f i*Factor.cash 0
 rw [mul_assoc,mul_comm (q i),← e,mul_comm _ (A.f i),h.mul_record,Factor.cash_zero,mul_one]
lemma Port.force [Finite L] {F:Reel ι K L} (M:Port z F) (live:z.Live F)
  {G:Reel ι K D} {s:L → D} (held:z.Holds F (locs c) s)
  (dvd : ∀ᶠ i in z.ul,Reel.pull s G i∣F i)
  (h:Enforces z c G t b):
  Deep b (((M.eval c).comp s).hear t):=by
 rw [M.criterion live held]
 intro τ k a l
 have d : ∀ᶠ i in z.ul,(pull (τ.feed s) G).f i∣(bg τ.v).f i:=by
  filter_upwards [dvd,τ.dvd] with i m n
  apply dvd_trans _ n
  have e:=map_dvd (Factor.pull (τ.r i)) m
  rw [Reel.pull_apply,Factor.pull_pull] at e
  exact e
 obtain ⟨A,sup,e⟩:=erase (r:=τ.feed s) (τ.holds held) d
 exact (h.from_ledger A sup (e.clears k) l).transfer e
lemma centered_bot (a:Archive K D) (c) (r:Feed v D):
  (account (a.mount (.center c r 0))).Logs (bg v*pull r (showAt c a z)) (a.base z):=by
 simpa using centered_log a c r (off:=0) Colors.bot
lemma ping_enforces:Enforces z c (ping z c t b) t b:=by
 intro v r ok
 refine ⟨_,_,centered_bot _ c r,fun _ => ?_⟩
 simpa using (device t).pin ok.air (off:=0) Colors.bot b
namespace Port
lemma germ_feed [Finite L] {F:Reel ι K L} (M:Port z F) (live:z.Live F)
  {s:L → D} (held:z.Holds F (locs c) s)
  {τ:Trial z F} {w:World τ.v} {x:Run τ.v} {P q}
  (r:Render w c (beam (τ.feed s)) t x)
  (deep:(M.band c).DeepAt P q b (((M.eval c).comp s).hear t)):
  OpenAt w c P x q b:=by
 have e:(beam (v:=τ.v) (τ.feed s):(D → K) → _)=fun y => τ.lamp (y∘s):=
  funext (τ.feed_beam s)
 rw [e] at r
 exact M.germ live (fun i => held.comp i) r deep
lemma ping_range [Finite L] {F:Reel ι K L} {l:Lens ι K}
  (M:Port l.toZoom F) (good:l.Good F) {s:L → D}
  (held:l.Holds F (locs c) s)
  {U:Cell} {P:Page} (away:0∉U)
  {g:Plane → ℝ} (hg:Integrable g Lam)
  (bound : ∀ᵐ q ∂Lam,0≤g q ∧
   (q∈U → (M.band c).DeepAt P q (b-g q) (((M.eval c).comp s).hear t))):
  l.Range F (Reel.pull s (ping l.toZoom c (.proj P U t) b)) 0 (∫ q,g q ∂Lam):=by
 let d:=device (.proj P U t)
 apply range_offer good
 intro τ _
 refine ⟨_,_,centered_bot (d.probe b) c (τ.feed s),d.bill (τ.air held) Colors.bot b,
  d.toll (τ.air held) Colors.bot ?_⟩
 intro w _ x r
 have e:=r
 rw [Render] at e
 obtain ⟨_,k,p⟩:=e
 refine p.toll_germ (k.bounded (τ.air held)) away hg ?_
 filter_upwards [bound] with q h
 refine ⟨h.1,fun m => M.germ_feed good.live held r ?_⟩
 simpa using (h.2 m).proj U
end Port
namespace Masking
variable {I:Type} [Fintype I]
def obs (z:Zoom ι) (c:ι → Base) (P:Page) (M:ι → Mask Plane I):Reel ι K K:=
 fun i => (M i).fac (z.t i) (place c P i) id
def job (r:Feed v K) (c:ι → Base) (P:Page) (M:ι → Mask Plane I):Job v I:=
 ⟨c,P,M,beam r id⟩
variable {M:ι → Mask Plane I} {r:Feed v K} {P:Page}
lemma logs {u} (fit:(job r c P M).Fits ⊥ u):
  (account ((job r c P M).taps u)).Logs (bg v*pull r (obs z c P M)) (job r c P M).base:=by
 filter_upwards [fit] with i h
 simp only [account,joint,factor,Job.taps,job,beam_apply,id_eq,Ledger.f_mul,bg,pull,obs]
 rw [Mask.taps_const _ (M i) (place c P i) _ _ h.inj h.loc,Mask.pull_fac,Mask.fac]
 simp [Job.base,mul_assoc,← Factor.cash_add]
lemma enforces {U:Cell}
  (bound : ∀ᶠ i in z.ul, ∀ q∈U,b≤(M i).profile q):
  Enforces z c (obs z c P M:Reel ι K K) (.proj P U (.atom id)) b:=by
 intro v r _
 obtain ⟨_,f⟩:=(job r c P M).any_fits ⊥
 refine ⟨_,_,logs f,?_⟩
 intro _ w le x ren
 rw [Render] at ren
 obtain ⟨_,k,p⟩:=ren
 rw [Render] at k
 have rd:=Job.read (f:=fun _ => b) (S:=U) le
  (by filter_upwards [f] with i h; exact h.loc) bound
 simp only [job] at rd
 exact ((p.congr k .refl).of_read rd).val
end Masking
namespace Port
open Masking
variable {I:Type} [Fintype I] [Finite L] {F:Reel ι K L} {P:Page} {x:L → K}
lemma mask_force (A:Port z F) (live:z.Live F)
  {U:Cell} {M:ι → Mask Plane I} (held:z.Holds F (locs c) x)
  (dvd : ∀ᶠ i in z.ul,Reel.pull x (obs z c P M) i∣F i)
  (bound : ∀ᶠ i in z.ul, ∀ q∈U,b≤(M i).profile q):
  Deep b ((A.band c).pr.proj P U (A.eval c x)):=by
 simpa using A.force live held dvd (enforces bound)
lemma mask_range {l:Lens ι K} {M:Mask Plane I}
  (A:Port l.toZoom F)
  (good:l.Good F) (held:l.Holds F (locs c) x)
  (deep : ∀ i,Deep b (x i))
  (proper:M.Proper)
  (finite:Integrable (fun q => max (M.profile q-b) 0) Lam)
  {g:Plane → ℝ} (hg:Integrable g Lam)
  (bound : ∀ᵐ q ∂Lam,0≤g q ∧
   (A.band c).DeepAt P q (M.profile q-g q) (A.eval c x)):
  l.Range F (Reel.pull x (obs l.toZoom c P fun _ => M)) 0 (∫ q,g q ∂Lam):=by
 refine range_offer good ?_
 intro τ _
 let j:=job (τ.feed x) c P (fun _ => M)
 have hp:j.proper := .of_forall fun _ => proper
 obtain ⟨_,f⟩:=j.any_fits ⊥
 refine ⟨_,_,logs f,f.bill hp,?_⟩
 have ch:Cheap ⊥ (locs j.c) b j.x:=by
  simp only [j,job,τ.feed_beam]
  exact τ.cheap held deep
 refine Job.upper_germ hp M.continuous_profile.measurable
  (.of_forall fun _ _ => le_rfl) ch finite hg ?_ _ f
 simp only [j,job]
 filter_upwards [bound] with q h
 refine ⟨h.1,A.germ_feed good.live held (Render.atom id) ?_⟩
 simpa using h.2
end Port
end BSD.H.BN
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable (W:WeierstrassCurve R)
private abbrev L (R:Type) [CommRing R]:=PS.hyperplane R (Fin 3)
private def mono3 (R:Type) [CommRing R] (i j k:Fin 3):((L R)^3).Section:=
 let a:=(PS.coord R i).pow 1
 let b:=(PS.coord R j).pow 1
 let c:=(PS.coord R k).pow 1
 (a.gmul' b (d:=2) rfl).gmul' c rfl
private lemma mono3_read {f:R →+* S} (u:(L R).Total f) (i j k:Fin 3):
  u.read (mono3 R i j k) =
   u.coord (PS.coord R i)*u.coord (PS.coord R j)*u.coord (PS.coord R k):=by
 simp [mono3,L]
private def eqn:((L R)^3).Section:=
 let m:=mono3 R
 m 1 1 2+W.a₁•m 0 1 2+W.a₃•m 1 2 2 -
  (m 0 0 0+W.a₂•m 0 0 2+W.a₄•m 0 2 2+W.a₆•m 2 2 2)
private lemma eqn_app_coord (f:R →+* S)
  (p:PS.Point (Fin 3) S) (v:Fin 3 → S) (h:p.Coords v):
  (eqn W).app (f:=f) p=0 ↔ (W.map f).toProjective.Equation v:=by
 let u:(L R).Total f:=⟨p,h.frame⟩
 have i (i):u.coord (PS.coord R i)=v i:=h.frame_coord i
 refine (map_eq_zero_iff _ (u.pow 3).frame.coord.injective).symm.trans ?_
 change u.read (eqn W)=0 ↔ _
 simp only [eqn,map_sub,map_add,LineBundle.Total.read_smul,mono3_read,i]
 rw [WeierstrassCurve.Projective.equation_iff]
 simp only [WeierstrassCurve.toProjective,WeierstrassCurve.map]
 ring_nf
private def zeroPt (f:R →+* S) (p:Point (W.map f)):
  (eqn W).zeroLocus.pt f:=by
 refine ⟨p.proj, ?_⟩
 refine ((eqn W).of_hom_eq_zero (x:=p.proj) (y:=p.proj) ?_).2
 apply Sch.pt_ext_local
 intro T _ _ i
 rw [← Sch.NatHom.naturality, ← Sch.NatHom.naturality]
 apply LineBundle.Section.zero_hom_eq
 obtain ⟨j,h⟩:=(p.proj.map i).exists_inChart
 exact (eqn_app_coord W (i.comp f) _ _ h.coords).mpr (p.valid i h.coords)
private lemma zeroBij (f:R →+* S):Function.Bijective (zeroPt W f):=by
 constructor
 · intro p p' h
   exact Point.ext (congrArg Subtype.val h)
 · rintro ⟨p,h⟩
   refine ⟨⟨p, ?_⟩,rfl⟩
   intro T _ i v e
   exact (eqn_app_coord W (i.comp f) _ _ e).mp ((eqn W).zero_map h i rfl)
section
lemma map_triangle {f:R →+* S} {g:R →+* T} {i:S →+* T}
  (h:i.comp f=g):(W.map f).map i=W.map g:=
 congrArg (fun k => W.map k) h
lemma reprSpace:Nonempty (SchemeModel
  (fun {S} _ (f:R →+* S) => Point (W.map f))
  (fun i h x => x.map i (map_triangle W h))):=
 SchemeModel.of_bijective (eqn W).zeroLocus (zeroPt W) (fun _ _ _ => rfl) (zeroBij W)
abbrev space:Sch R where
 pt f:=Point (W.map f)
 map i h x:=x.map i (map_triangle W h)
 representable:=reprSpace W
def embed:space W ⟶ PS R (Fin 3) where
 app _ p:=p.proj
 naturality _ _ _:=rfl
instance:IsClosedImmersion (embed W).scheme.left:=by
 let j:space W ⟶ (eqn W).zeroLocus:=⟨zeroPt W,fun _ _ _ => rfl⟩
 have hj:=(Sch.isIso_scheme_iff j).mpr ((Sch.isIso_iff_app _).mpr (zeroBij W))
 change IsClosedImmersion (j ≫ (eqn W).zeroι).scheme.left
 rw [Sch.scheme_comp,Over.comp_left]
 infer_instance
instance:IsProper (space W).scheme.hom:=by
 rw [← Over.w (embed W).scheme]
 infer_instance
structure Law where
 group {A:Type} [CommRing A] (V:WeierstrassCurve A) [V.IsElliptic]:
  AddCommGroup (Point V)
 zero {A:Type} [CommRing A] (V:WeierstrassCurve A) [V.IsElliptic]:
  letI:=group V; (0:Point V) = .origin V
 map_add {A B:Type} [CommRing A] [CommRing B]
   (V:WeierstrassCurve A) [V.IsElliptic] (p r:Point V) (i:A →+* B):
  letI:=group V; letI:=group (V.map i)
  (p+r).map i rfl=p.map i rfl+r.map i rfl
 interp_add {K:Type} [Field K] [DecidableEq K]
   (V:WeierstrassCurve K) [V.IsElliptic] (p r:V.toAffine.Point):
  letI:=group V
  Point.interp (p+r)=Point.interp p+Point.interp r
end
end CurveBSD.BSD.Common.Cubic
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {K:Type} [Field K]
open Polynomial
open WeierstrassCurve.Projective
inductive Plane
 | xy
 | yx
 | xz
 deriving DecidableEq
instance:Fintype Plane where
 elems:={.xy, .yx, .xz}
 complete i:=by cases i <;> simp
namespace Plane
def vec (i:Plane) (x y:R):Fin 3 → R:=
 match i with
 | .xy => ![x,y,1]
 | .yx => ![y,x,1]
 | .xz => ![x,1,y]
def index:Plane → Fin 3
 | .xy | .yx => 2
 | .xz => 1
variable (i:Plane)
@[simp] theorem vec_index (x y:R):i.vec x y i.index=1:=by cases i <;> rfl
lemma comp_vec (f:R →+* S) (x y:R):
  f∘i.vec x y=i.vec (f x) (f y):=by
 cases i <;> simp [vec,comp_fin3]
lemma exists_vec (v:Fin 3 → R) (h:v i.index=1):
  ∃ x y:R,v=i.vec x y:=by
 rw [← fin3_def v]
 cases i <;> simp [index] at h <;> rw [h] <;> exact ⟨_,_,rfl⟩
lemma vec_unique {p:PS.Point (Fin 3) R} {x y x' y':R}
  (h:p.Coords (i.vec x y)) (h':p.Coords (i.vec x' y')):
  x=x'∧y=y':=by
 have e (j):=h.cross h' j i.index
 simp only [vec_index,mul_one,one_mul] at e
 cases i
 · exact ⟨e 0,e 1⟩
 · exact ⟨e 1,e 0⟩
 · exact ⟨e 0,e 2⟩
variable (W:WeierstrassCurve R)
abbrev poly:R[X][X]:=
 match i with
 | .xy => W.toAffine.polynomial
 | .yx =>
    C X^2+(C (C W.a₁)*X+C (C W.a₃))*C X -
     (X^3+C (C W.a₂)*X^2+C (C W.a₄)*X+C (C W.a₆))
 | .xz =>
    X+C (C W.a₁)*C X*X+C (C W.a₃)*X^2 -
     (C X^3+C (C W.a₂)*C X^2*X +
      C (C W.a₄)*C X*X^2+C (C W.a₆)*X^3)
lemma eval₂_poly (g:R[X] →+* S) (y:S):
  (i.poly W).eval₂ g y=0 ↔
   (W.map (g.comp C)).toProjective.Equation (i.vec (g X) y):=by
 rw [equation_iff]
 cases i <;> simp [poly,vec,WeierstrassCurve.Affine.polynomial,eval₂_pow] <;> ring_nf
abbrev A:=AdjoinRoot (i.poly W)
def x:i.A W:=AdjoinRoot.of _ X
def y:i.A W:=AdjoinRoot.root _
abbrev base:R →+* i.A W:=algebraMap _ _
lemma equation:
  (W.map (i.base W)).toProjective.Equation (i.vec (i.x W) (i.y W)):=
 (i.eval₂_poly ..).mp (AdjoinRoot.eval₂_root _)
lemma exists_lift (f:R →+* S) (u v:S)
  (h:(W.map f).toProjective.Equation (i.vec u v)):
  ∃ g:i.A W →+* S,g.comp (i.base W)=f∧g (i.x W)=u∧g (i.y W)=v:=by
 have z:(i.poly W).eval₂ (eval₂RingHom f u) v=0:=by
  rw [eval₂_poly]
  simpa
 refine ⟨AdjoinRoot.lift _ _ z, ?_, ?_, ?_⟩
 · ext r
   change AdjoinRoot.lift _ _ z (AdjoinRoot.of _ (C r))=_
   simp
 · simp [x]
 · simp [y]
lemma ringHom_ext {g g':i.A W →+* S} (e:g.comp (i.base W)=g'.comp (i.base W))
  (ex:g (i.x W)=g' (i.x W)) (ey:g (i.y W)=g' (i.y W)):
  g=g':=AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (DFunLike.congr_fun e) ex) ey
lemma span_top (u v:S):Ideal.span (Set.range (i.vec u v))=⊤:=
 Point.span_top _ _ (i.vec_index ..)
def pt:(space W).pt (i.base W):=
 Point.mkCoords _ (span_top ..) (i.equation W)
lemma coords:(i.pt W).proj.Coords (i.vec (i.x W) (i.y W)):=
 PS.Point.coords_mkPts _ (span_top ..)
lemma coords_map {f:R →+* S} (g:i.A W →+* S) (e:g.comp (i.base W)=f):
  ((space W).map g e (i.pt W)).proj.Coords (i.vec (g (i.x W)) (g (i.y W))):=by
 rw [← comp_vec]
 exact (i.coords W).map g
lemma range_iff (f:R →+* S) (p:(space W).pt f):
  p∈Set.range (((space W).ofPt (i.pt W)).app f) ↔ p.proj.InChart i.index:=by
 constructor
 · rintro ⟨⟨g,e⟩,rfl⟩
   exact ((i.coords_map W g e).inChart_iff _).mpr (by simp)
 · intro h
   obtain ⟨u,v,k⟩:=i.exists_vec _ h.self
   have c:=h.coords
   rw [k] at c
   obtain ⟨g,e,rfl,rfl⟩:=i.exists_lift W f u v (Point.valid_of_coords c)
   exact ⟨⟨g,e⟩,Point.ext ((i.coords_map W g e).unique c)⟩
abbrev chart:(space W).AffChart where
 S:=i.A W
 a:=i.base W
 pt:=i.pt W
 openImmersion:=by
  let U:=(Sch.OpenSub.ofHom (PS.incl R i.index)).pull (embed W)
  let j:=(space W).ofPt (i.pt W)
  have h {S:Type} [CommRing S] (f:R →+* S) (p:(space W).pt f):
    p∈Set.range (j.app f) ↔ U.contains p:=
   (i.range_iff W f p).trans (PS.range_incl R i.index f _).symm
  let k:=U.lift j (fun g => (h ..).mp ⟨g,rfl⟩)
  have hk:IsIso k.scheme.left:=by
   rw [Sch.isIso_scheme_iff,Sch.isIso_iff_app]
   intro S _ f
   constructor
   · rintro ⟨g,e⟩ ⟨g',e'⟩ H
     have K:(space W).map g e (i.pt W)=(space W).map g' e' (i.pt W):=
      congrArg Subtype.val H
     have c:=i.coords_map W g e
     rw [K] at c
     obtain ⟨r,s⟩:=i.vec_unique c (i.coords_map W g' e')
     exact Subtype.ext (i.ringHom_ext W (e.trans e'.symm) r s)
   · rintro ⟨p,d⟩
     obtain ⟨g,rfl⟩:=(h ..).mpr d
     exact ⟨g,rfl⟩
  apply (Sch.prop_probe_iff (@IsOpenImmersion) _).mpr
  change IsOpenImmersion (k ≫ U.ι).scheme.left
  rw [Sch.scheme_comp,Over.comp_left]
  infer_instance
lemma chart_contains {f:R →+* S} (p:(space W).pt f):
  (i.chart W).contains p ↔ p.proj.InChart i.index:=
 ((i.chart W).contains_iff_range _).trans (i.range_iff W f p)
lemma coords_lift {f:R →+* S} {p:(space W).pt f} (h:(i.chart W).contains p):
  p.proj.Coords (i.vec ((i.chart W).lift h (i.x W)) ((i.chart W).lift h (i.y W))):=by
 have a:=i.coords_map W _ ((i.chart W).lift_a h)
 erw [(i.chart W).map_lift h] at a
 exact a
lemma lift_xy {f:R →+* S} {p:(space W).pt f} (h:(i.chart W).contains p)
  {u v:S} (c:p.proj.Coords (i.vec u v)):
  (i.chart W).lift h (i.x W)=u∧(i.chart W).lift h (i.y W)=v:=
 i.vec_unique (i.coords_lift W h) c
lemma xy_contains {f:R →+* S} (p:(space W).pt f):
  (xy.chart W).contains p ↔ ∃ u v h,p=Point.affine u v h:=
 (xy.chart_contains W p).trans (Point.inChart_iff p)
lemma xz_contains_origin (f:R →+* S):
  (xz.chart W).contains (f:=f) (.origin _):=
 (xz.chart_contains W _).mpr
  (((Point.coords_origin _).inChart_iff 1).mpr isUnit_one)
lemma isAtlas:Sch.IsAtlas (fun j:Plane => j.chart W):=by
 apply Sch.IsAtlas.of_exists_contains_field
 intro K _ f p
 rcases Point.cases_field p with e | e
 · rw [e]
   exact ⟨xz,xz_contains_origin W f⟩
 · exact ⟨xy,(xy_contains W p).mpr e⟩
instance:LocallyOfFinitePresentation (space W).scheme.hom:=by
 apply ((isAtlas W).ringProp_iff (@LocallyOfFinitePresentation)).mpr
 intro j
 change (j.base W).FinitePresentation
 exact RingHom.finitePresentation_algebraMap.mpr (AdjoinRoot.finitePresentation _)
lemma xy_domain [IsDomain R]:IsDomain (xy.chart W).S:=
 inferInstanceAs (IsDomain W.toAffine.CoordinateRing)
def d:i.A W:=AdjoinRoot.mk _ (derivative (i.poly W))
def grad (v:Fin 3 → R):R:=
 MvPolynomial.eval v (match i with
  | .xy => W.toProjective.polynomialY
  | .yx => W.toProjective.polynomialX
  | .xz => W.toProjective.polynomialZ)
lemma eval₂_derivative (g:R[X] →+* S) (v:S):
  (derivative (i.poly W)).eval₂ g v =
   i.grad (W.map (g.comp C)) (i.vec (g X) v):=by
 cases i <;>
  simp only [grad,eval_polynomialY,eval_polynomialX,eval_polynomialZ] <;>
  simp [poly,WeierstrassCurve.Affine.polynomial,vec,derivative_mul,derivative_pow,
   eval₂_pow,map_ofNat] <;>
  ring
lemma map_d (f:R →+* S) (g:i.A W →+* S) (e:g.comp (i.base W)=f):
  g (i.d W)=i.grad (W.map f) (i.vec (g (i.x W)) (g (i.y W))):=by
 subst f
 rw [d, ← AdjoinRoot.aeval_eq,aeval_def,hom_eval₂,eval₂_derivative]
 rfl
end Plane
namespace Point
variable {W:WeierstrassCurve R}
def factor (W:WeierstrassCurve R) (x z:R):R:=
 1+W.a₁*x+W.a₃*z-(W.a₂*x^2+W.a₄*x*z+W.a₆*z^2)
@[simp] theorem factor_zero (W:WeierstrassCurve R):factor W 0 0=1:=by simp [factor]
lemma equation_xz (W:WeierstrassCurve R) (x z:R):
  W.toProjective.Equation ![x,1,z] ↔ z*factor W x z=x^3:=by
 rw [equation_iff, ← sub_eq_zero (a:=z*_)]
 simp [factor]
 ring_nf
def near (x z:R) (h:z*factor W x z=x^3):Point W:=
 mkCoords _ (span_top ![x,1,z] 1 rfl) ((equation_xz ..).mpr h)
lemma coords_near (x z:R) (h:z*factor W x z=x^3):
  (near x z h).proj.Coords ![x,1,z]:=PS.Point.coords_mkPts _ (span_top _ 1 rfl)
@[simp] theorem near_eq_near {x z u v:R} {h k}:
  near (W:=W) x z h=near u v k ↔ x=u∧z=v:=by
 constructor
 · intro e
   have a:=coords_near x z h
   rw [e] at a
   exact Plane.xz.vec_unique a (coords_near u v k)
 · rintro ⟨rfl,rfl⟩; rfl
end Point
end CurveBSD.BSD.Common.Cubic
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {K:Type} [Field K]
open Polynomial
namespace Hypersurface
variable [Algebra R S]
lemma lift_simple (p:R[X]) (I:Ideal S) (hI:I^2=⊥) (x:S ⧸ I)
  (hx:aeval x p=0) (d:IsUnit (aeval x (derivative p))):
  ∃! y:S,(Ideal.Quotient.mkₐ R I) y=x∧aeval y p=0:=by
 let q:=Ideal.Quotient.mkₐ R I
 obtain ⟨a,rfl⟩:=Ideal.Quotient.mkₐ_surjective R I x
 rw [aeval_algHom_apply] at hx d
 have u:=(IsNilpotent.isUnit_quotient_mk_iff (I:=I) ⟨2,hI⟩).mp d
 let v:S := -(aeval a p * ↑u.unit⁻¹)
 have qv:q v=0:=by dsimp [v]; rw [map_neg,map_mul,hx,zero_mul,neg_zero]
 have e:aeval a (derivative p)*v = -aeval a p:=by
  dsimp [v]; rw [mul_neg,mul_left_comm,u.mul_val_inv,mul_one]
 have n (w:S) (h:q w=0):w^2=0:=
  hI.le (Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp h) 2)
 refine ⟨a+v,⟨by rw [map_add,qv,add_zero], ?_⟩, ?_⟩
 · rw [aeval_add_of_sq_eq_zero _ _ _ (n _ qv),e,add_neg_cancel]
 · rintro y ⟨h,k⟩
   rw [← show a+(y-a)=y by abel,aeval_add_of_sq_eq_zero _ _ _
    (n _ (by rw [map_sub,h,sub_self]))] at k
   exact sub_eq_iff_eq_add'.mp (u.mul_right_inj.mp ((eq_neg_of_add_eq_zero_right k).trans e.symm))
variable (p:R[X])
abbrev D:=AdjoinRoot.mk p (derivative p)
abbrev B:=Localization.Away (D p)
def gen:B p:=algebraMap _ _ (AdjoinRoot.root p)
lemma eval_gen (f:B p →ₐ[R] S):
  aeval (f (gen p)) p=0∧IsUnit (aeval (f (gen p)) (derivative p)):=by
 simp only [gen,aeval_algHom_apply,aeval_algebraMap_apply,AdjoinRoot.aeval_eq,
  AdjoinRoot.mk_self,map_zero,true_and]
 exact (IsLocalization.Away.algebraMap_isUnit (D p)).map f
lemma ext {f g:B p →ₐ[R] S} (h:f (gen p)=g (gen p)):f=g:=
 IsLocalization.algHom_ext (Submonoid.powers (D p)) (AdjoinRoot.algHom_ext h)
lemma exists_lift (x:S) (h:aeval x p=0) (u:IsUnit (aeval x (derivative p))):
  ∃ f:B p →ₐ[R] S,f (gen p)=x:=by
 let g:=AdjoinRoot.liftAlgHom p (Algebra.ofId R S) x h
 have e:g (AdjoinRoot.root p)=x:=
  AdjoinRoot.liftAlgHom_root p (Algebra.ofId R S) x h
 rw [← e,aeval_algHom_apply,AdjoinRoot.aeval_eq] at u
 refine ⟨IsLocalization.Away.liftAlgHom (D p) u, ?_⟩
 simpa [gen]
lemma etale:Algebra.Etale R (B p):=by
 rw [Algebra.etale_iff]
 refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_,
  Algebra.FinitePresentation.trans R (AdjoinRoot p) _⟩
 intro S _ _ I hI
 rw [Function.bijective_iff_existsUnique]
 intro f
 obtain ⟨h,d⟩:=eval_gen p f
 obtain ⟨y,⟨r,z⟩,k⟩:=lift_simple p I hI _ h d
 rw [← r,aeval_algHom_apply] at d
 obtain ⟨g,rfl⟩:=exists_lift p y z ((IsNilpotent.isUnit_quotient_mk_iff (I:=I) ⟨2,hI⟩).mp d)
 exact ⟨g,ext p r,fun l hl => ext p (k _ ⟨DFunLike.congr_fun hl (gen p),(eval_gen p l).1⟩)⟩
end Hypersurface
namespace Plane
variable (i:Plane) (W:WeierstrassCurve R)
def good:=(i.chart W).away (i.d W)
theorem good_le : i.good W ≤ i.chart W := (i.chart W).away_le _
lemma good_contains {f:R →+* S} {p:(space W).pt f} {x y:S}
  (c:p.proj.Coords (i.vec x y)):
  (i.good W).contains p ↔ IsUnit (i.grad (W.map f) (i.vec x y)):=by
 have h:=(i.chart_contains W p).mpr ((c.inChart_iff _).mpr (by simp))
 obtain ⟨rfl,rfl⟩:=i.lift_xy W h c
 erw [← i.map_d W _ _ ((i.chart W).lift_a h)]
 exact (i.chart W).contains_away_iff _ h
def first:R[X] →+* (i.good W).S:=
 algebraMap _ (Hypersurface.B (i.poly W))
lemma first_comp:(i.first W).comp C=(i.good W).a:=rfl
lemma etale:(i.first W).Etale:=
 (RingHom.etale_algebraMap (S:=Hypersurface.B (i.poly W))).mpr (Hypersurface.etale _)
lemma smooth:SmoothOfRelativeDimension 1 (spMap (i.good W).a):=by
 have:Etale (spMap (i.first W)):=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (i.etale W)
 have:SmoothOfRelativeDimension 1 (spMap (C:R →+* R[X])):=by
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  change RingHom.IsStandardSmoothOfRelativeDimension 1 (C:R →+* R[X])
  let e:=MvPolynomial.uniqueAlgEquiv R Unit
  rw [show C=e.toRingEquiv.toRingHom.comp MvPolynomial.C from
   RingHom.ext fun r => (e.commutes r).symm]
  apply RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1
  simpa using (Sch.AffineSpace.standard_C (R:=R) (ι:=Unit))
 rw [← first_comp,spMap_comp]
 exact inferInstanceAs (SmoothOfRelativeDimension (0+1) _)
lemma xz_good_origin (f:R →+* S):
  (xz.good W).contains (f:=f) (.origin _):=by
 rw [xz.good_contains W (x:=0) (y:=0) (Point.coords_origin _)]
 unfold grad; rw [WeierstrassCurve.Projective.eval_polynomialZ]; simp [vec]
end Plane
open Plane
open WeierstrassCurve.Projective
namespace Point
variable {W:WeierstrassCurve R} {F:WeierstrassCurve K}
def Regular (p:Point W):Prop:=
 ∀ {K:Type} [Field K] (i:R →+* K) (v:Fin 3 → K),(p.proj.map i).Coords v →
  (W.map i).toProjective.Nonsingular v
lemma Regular.map {p:Point W} (h:p.Regular) (i:R →+* S)
  {V:WeierstrassCurve S} (e:W.map i=V):(p.map i e).Regular:=by
 intro K _ f v c
 rw [proj_map,PS.Point.map_map] at c
 subst V
 exact h (f.comp i) v c
lemma regular_of_field {p:Point W}
  (h : ∀ {K:Type} [Field K] (i:R →+* K),(p.map i rfl).Regular):p.Regular:=by
 intro K _ i v c
 exact h i (.id K) v (by rwa [PS.Point.map_id])
lemma regular_field_iff {p:Point F} {v:Fin 3 → K} (c:p.proj.Coords v):
  p.Regular ↔ F.toProjective.Nonsingular v:=by
 constructor
 · intro h; exact h (.id K) v (by simpa)
 · intro h L _ i u d
   obtain ⟨a,ha,rfl⟩:=(c.map i).smul_eq d
   exact (nonsingular_smul _ ha).mpr
    ((map_nonsingular F.toProjective i.injective v).mpr h)
lemma regular_affine {x y:K} (h:F.toAffine.Equation x y):
  (affine x y h).Regular ↔ F.toAffine.Nonsingular x y:=
 (regular_field_iff (coords_affine x y h)).trans (nonsingular_some ..)
lemma regular_origin (W:WeierstrassCurve R):(origin W).Regular:=by
 apply regular_of_field
 intro K _ i
 rw [map_origin,regular_field_iff (coords_origin _)]
 exact nonsingular_zero
lemma regular_of_isElliptic [W.IsElliptic] (p:Point W):p.Regular:=by
 apply regular_of_field
 intro K _ i
 rcases (p.map i rfl).cases_field with e | ⟨x,y,h,e⟩
 · rw [e]; exact regular_origin _
 · rw [e,regular_affine]
   exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp h
end Point
variable (W:WeierstrassCurve R)
lemma regular_field_iff {f:R →+* K} (p:(space W).pt f):
  p.Regular ↔ ∃ i:Plane,(i.good W).contains p:=by
 constructor
 · intro h
   rcases Point.cases_field p with e | ⟨x,y,u,rfl⟩
   · rw [e]; exact ⟨xz,xz_good_origin W f⟩
   have c:=Point.coords_affine x y u
   rw [Point.regular_field_iff c,nonsingular_iff_of_Z_ne_zero one_ne_zero] at h
   rcases h.2 with a|a
   · exact ⟨yx,(yx.good_contains W (x:=y) (y:=x) c).mpr (isUnit_iff_ne_zero.mpr a)⟩
   · exact ⟨xy,(xy.good_contains W (x:=x) (y:=y) c).mpr (isUnit_iff_ne_zero.mpr a)⟩
 · rintro ⟨i,m⟩
   have c:=i.coords_lift W (Sch.AffChart.contains_mono (i.good_le W) m)
   rw [Point.regular_field_iff c]
   refine ⟨Point.valid_of_coords c, ?_⟩
   have h:=((i.good_contains W c).mp m).ne_zero
   cases i
   · exact Or.inr (.inl h)
   · exact Or.inl h
   · exact Or.inr (.inr h)
abbrev regOpen:(space W).OpenSub where
 contains p:=p.Regular
 definesOpen:=by
  let U:=Sch.OpenSub.ofOpens (⨆ i:Plane,(i.good W).opens)
  have t:Sch.TestedByFields (X:=space W) (fun p => p.Regular):=
   fun _ => ⟨fun h _ _ i => h.map i rfl,fun h => Point.regular_of_field h⟩
  rw [t.congr U.testedByFields]
  · exact U.definesOpen
  intro K _ f p
  rw [regular_field_iff,U.contains_local,Sch.OpenSub.opens_ofOpens,
   TopologicalSpace.Opens.mem_iSup]
  exact exists_congr fun i => (i.good W).contains_iff p
lemma regular_iff {f:R →+* S} {g:R →+* T} [IsLocalRing S] [IsLocalRing T]
  (i:S →+* T) (e:i.comp f=g) [IsLocalHom i] (p:(space W).pt f):
  ((space W).map i e p).Regular ↔ p.Regular:=
 (regOpen W).contains_map_local_iff p i e
lemma regular_of_good (i:Plane) {f:R →+* S} {p:(space W).pt f}
  (h:(i.good W).contains p):p.Regular:=by
 apply ((regOpen W).testedByFields p).mpr
 intro K _ j
 exact (regular_field_iff W _).mpr ⟨i,(i.good W).contains_map h j rfl⟩
def regChart (i:Plane):(regOpen W).obj.AffChart where
 S:=(i.good W).S
 a:=(i.good W).a
 pt:=⟨(i.good W).pt,regular_of_good W i (i.good W).contains_pt⟩
 openImmersion:=by
  refine @IsOpenImmersion.of_comp _ _ _ _ (regOpen W).ι.scheme.left _ ?_
  rw [← Sch.probe_app]
  exact (i.good W).openImmersion
lemma regAtlas:Sch.IsAtlas (regChart W):=by
 apply Sch.IsAtlas.of_exists_contains_field
 intro K _ f p
 obtain ⟨i,h⟩:=(regular_field_iff W p.val).mp p.property
 refine ⟨i,((regChart W i).contains_iff_range p).mpr ?_⟩
 obtain ⟨g,e⟩:=((i.good W).contains_iff_range p.val).mp h
 exact ⟨g,Subtype.ext e⟩
local instance:MorphismProperty.RespectsIso
  (@SmoothOfRelativeDimension 1:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
local instance:IsZariskiLocalAtSource
  (@SmoothOfRelativeDimension 1:MorphismProperty Scheme.{0}):=
 HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
lemma smooth_regOpen:SmoothOfRelativeDimension 1 (regOpen W).obj.scheme.hom:=
 ((regAtlas W).prop_iff (@SmoothOfRelativeDimension 1)).mpr fun i => i.smooth W
lemma quasi_compact_regOpen:QuasiCompact (regOpen W).obj.scheme.hom:=
 (regAtlas W).quasiCompact
lemma isIso_regOpen [W.IsElliptic]:IsIso (regOpen W).ι:=by
 rw [Sch.isIso_iff_app]
 exact fun _ => ⟨Subtype.val_injective,fun x => ⟨⟨x,Point.regular_of_isElliptic x⟩,rfl⟩⟩
lemma smooth_space [W.IsElliptic]:
  SmoothOfRelativeDimension 1 (space W).scheme.hom:=by
 have:=(Sch.isIso_scheme_iff _).mpr (isIso_regOpen W)
 rw [← MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1)
  (regOpen W).ι.scheme.left,Over.w]
 exact smooth_regOpen W
lemma Point.regular_map_iff [IsLocalRing R] [IsLocalRing S]
  (i:R →+* S) [IsLocalHom i] {V:WeierstrassCurve S} (h:W.map i=V) (p:Point W):
  (p.map i h).Regular ↔ p.Regular:=by
 subst V
 exact regular_iff W (f := .id R) i rfl p
end CurveBSD.BSD.Common.Cubic
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {K:Type} [Field K]
open Plane Order
variable (W:WeierstrassCurve K)
def infinity:(space W).scheme.left:=
 (space W).support (f := .id K) (.origin _)
lemma xy_compl:
  ((xy.chart W).opens:Set (space W).scheme.left)ᶜ={infinity W}:=by
 ext z
 change z∉(xy.chart W).opens ↔ z=infinity W
 constructor
 · obtain ⟨L,_,f,p,rfl⟩:=Sch.exists_support_field z
   rw [← Sch.AffChart.contains_iff,xy_contains]
   intro h
   have e:=(Point.cases_field p).resolve_right h
   rw [e]
   rw [← show (space W).map (f := .id K) (g:=f) f rfl (.origin _) = .origin _
    from Point.map_origin f rfl,Sch.support_map]
   rfl
 · rintro rfl
   rw [infinity, ← Sch.AffChart.contains_iff,xy_contains]
   rintro ⟨x,y,h,e⟩
   exact Point.affine_ne_origin x y h e.symm
lemma infinity_coheight:coheight (infinity W)=1:=by
 let x:(regOpen W).obj.pt (.id K):=⟨_,Point.regular_origin _⟩
 let y:=(regOpen W).obj.support x
 let j:=(regOpen W).ι.scheme.left
 have e:infinity W=j y:=Sch.support_app (regOpen W).ι x
 have c:IsClosed ({y}:Set _):=preimage_closedPoints_subset
  j.isOpenEmbedding.injective j.continuous (show IsClosed ({j y}:Set _) from by
   rw [← e, ← xy_compl]
   exact (xy.chart W).opens.isOpen.isClosed_compl)
 have:=smooth_regOpen W
 have:=SmoothOfRelativeDimension.smooth 1 (regOpen W).obj.scheme.hom
 rw [e, ← Krull.coheight_eq j,Sch.coheight_support x c,Sch.finrank_tangent _ 1,Nat.cast_one]
lemma xy_dense:Dense ((xy.chart W).opens:Set (space W).scheme.left):=by
 intro z
 by_cases h:z∈((xy.chart W).opens:Set (space W).scheme.left)ᶜ
 · rw [xy_compl,Set.mem_singleton_iff] at h
   subst z
   have : ¬ IsMax (infinity W):=by rw [← coheight_eq_zero,infinity_coheight]; exact one_ne_zero
   obtain ⟨x,hx⟩:=not_isMax_iff.mp this
   have hx':x∈((xy.chart W).opens:Set (space W).scheme.left):=by
    rw [← Set.notMem_compl_iff,xy_compl,Set.mem_singleton_iff]
    exact ne_of_gt hx
   exact closure_mono (Set.singleton_subset_iff.mpr hx')
    (specializes_iff_mem_closure.mp hx.le)
 · exact subset_closure (Set.notMem_compl_iff.mp h)
lemma space_irreducible:IrreducibleSpace (space W).scheme.left:=by
 have h:=xy_domain W
 have:AlgebraicGeometry.IsIntegral (Spec (.of (xy.chart W).S)):=
  (affine_isIntegral_iff _).mpr h
 apply (irreducibleSpace_def _).mpr
 rw [Set.top_eq_univ, ← (xy_dense W).closure_eq]
 exact (show IsIrreducible (Set.range ((space W).probe (xy.chart W).pt)) from by
  rw [← Set.image_univ]
  exact ((irreducibleSpace_def _).mp inferInstance).image _ ((space W).probe (xy.chart W).pt).continuous.continuousOn).closure
private lemma reduced_of_hit {X Y:Scheme.{0}} [AlgebraicGeometry.IsReduced X]
  (f:X ⟶ Y) [IsOpenImmersion f] (z:Y) (h:z∈Set.range f):
  IsReduced (Y.presheaf.stalk z):=by
 obtain ⟨x,rfl⟩:=h
 exact isReduced_of_injective _ (ConcreteCategory.bijective_of_isIso (f.stalkMap x)).injective
lemma space_integral:AlgebraicGeometry.IsIntegral (space W).scheme.left:=by
 have:=space_irreducible W
 have:AlgebraicGeometry.IsReduced (space W).scheme.left:=by
  refine @isReduced_of_isReduced_stalk _ ?_
  intro z
  by_cases h:z∈(xy.chart W).opens
  · have:AlgebraicGeometry.IsIntegral (Spec (.of (xy.chart W).S)):=
     (affine_isIntegral_iff _).mpr (xy_domain W)
    haveI:=(xy.chart W).openImmersion
    exact reduced_of_hit ((space W).probe (xy.chart W).pt) z h
  · have:=smooth_regOpen W
    have:=SmoothOfRelativeDimension.smooth 1 (regOpen W).obj.scheme.hom
    have:=SmoothIntegral.reduced (regOpen W).obj.scheme.hom
    apply reduced_of_hit (regOpen W).ι.scheme.left
    have h':z∈((xy.chart W).opens:Set (space W).scheme.left)ᶜ:=h
    rw [xy_compl,Set.mem_singleton_iff] at h'
    rw [h',(regOpen W).range_ι]
    exact ((regOpen W).contains_local _).mp (Point.regular_origin _)
 exact isIntegral_of_irreducibleSpace_of_isReduced _
lemma geomInt (X:Sch R)
  (h : ∀ {K:Type} [Field K] (f:R →+* K),
   AlgebraicGeometry.IsIntegral (X.bc f).scheme.left):
  GeometricallyIntegral X.scheme.hom:=by
 constructor
 have:ObjectProperty.IsClosedUnderIsomorphisms AlgebraicGeometry.IsIntegral.{0}:=
  ⟨fun e _ => AlgebraicGeometry.IsIntegral.of_isIso e.hom⟩
 refine geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_
 intro L _ x
 obtain ⟨f,rfl⟩ : ∃ f,spMap f=x:=⟨_,spMap_spPreimage _⟩
 have:=h f
 change AlgebraicGeometry.IsIntegral (X.model.bc f).obj.left
 exact AlgebraicGeometry.IsIntegral.of_isIso
  (Sch.compareModel (X.bc f).model (X.model.bc f)).hom.left
instance (V:WeierstrassCurve R):GeometricallyIntegral (space V).scheme.hom:=
 geomInt (space V) (fun f => space_integral (V.map f))
lemma regOpen_integral:AlgebraicGeometry.IsIntegral (regOpen W).obj.scheme.left:=by
 have:=space_integral W
 have:Nonempty (regOpen W).obj.scheme.left:=
  ⟨(regOpen W).obj.support (f := .id K) ⟨_,Point.regular_origin _⟩⟩
 exact isIntegral_of_isOpenImmersion (regOpen W).ι.scheme.left
section
abbrev SmPoint (V:WeierstrassCurve R):=
 {p:Point V // p.Regular}
namespace SmPoint
variable {V:WeierstrassCurve R}
lemma ext {p q:SmPoint V} (h:p.val=q.val):p=q:=
 Subtype.ext h
def map (p:SmPoint V) (i:R →+* S) {U:WeierstrassCurve S}
  (e:V.map i=U):SmPoint U:=
 ⟨p.val.map i e,Point.Regular.map p.property i e⟩
lemma val_map (p:SmPoint V) (i:R →+* S) {U:WeierstrassCurve S}
  (e:V.map i=U):(p.map i e).val=p.val.map i e:=rfl
def origin (V:WeierstrassCurve R):SmPoint V:=⟨_,Point.regular_origin _⟩
lemma map_origin (i:R →+* S) {U:WeierstrassCurve S} (e:V.map i=U):
  (origin V).map i e=origin U:=ext (Point.map_origin i e)
variable {W}
def interpFn (p:W.toAffine.Point):SmPoint W:=
 ⟨Point.interp p,by
  cases p with
  | zero => exact Point.regular_origin _
  | some _ _ h => exact (Point.regular_affine h.1).mpr h⟩
lemma interpBij:Function.Bijective (interpFn (W:=W)):=by
 constructor
 · intro p q h
   have e:Point.interp p=Point.interp q:=congrArg Subtype.val h
   cases p <;> cases q
   · rfl
   · rw [Point.interp_some] at e
     exact (Point.affine_ne_origin _ _ _ e.symm).elim
   · rw [Point.interp_some] at e
     exact (Point.affine_ne_origin _ _ _ e).elim
   · rw [Point.interp_some,Point.interp_some] at e
     obtain ⟨rfl,rfl⟩:=Point.affine_eq_affine.mp e
     rfl
 · rintro ⟨p,h⟩
   rcases p.cases_field with rfl | ⟨x,y,k,rfl⟩
   · exact ⟨0,rfl⟩
   · exact ⟨.some x y ((Point.regular_affine k).mp h),rfl⟩
def interp (W:WeierstrassCurve K):W.toAffine.Point ≃ SmPoint W:=
 Equiv.ofBijective interpFn interpBij
lemma val_interp_some {x y:K} (h:W.toAffine.Nonsingular x y):
  (interp W (.some x y h)).val = .affine x y h.1:=rfl
end SmPoint
variable (V:WeierstrassCurve R)
abbrev smSpace:Sch R where
 pt f:=SmPoint (V.map f)
 map i h x:=x.map i (map_triangle V h)
 representable:=(regOpen V).obj.representable
def incl:smSpace V ⟶ space V:=(regOpen V).ι
instance:IsOpenImmersion (incl V).scheme.left:=
 inferInstanceAs (IsOpenImmersion (regOpen V).ι.scheme.left)
instance [V.IsElliptic]:IsIso (incl V):=isIso_regOpen V
instance:SmoothOfRelativeDimension 1 (smSpace V).scheme.hom:=smooth_regOpen V
instance:Smooth (smSpace V).scheme.hom:=SmoothOfRelativeDimension.smooth 1 _
instance:QuasiCompact (smSpace V).scheme.hom:=quasi_compact_regOpen V
instance:IsSeparated (smSpace V).scheme.hom:=by
 rw [← Over.w (incl V).scheme]
 infer_instance
instance:GeometricallyIntegral (smSpace V).scheme.hom:=
 geomInt (smSpace V) (fun f => regOpen_integral (V.map f))
instance [IsDomain R] [IsNoetherianRing R]:
  AlgebraicGeometry.IsIntegral (smSpace V).scheme.left:=
 GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (smSpace V).scheme.hom
end
end CurveBSD.BSD.Common.Cubic
end
namespace CurveBSD.BSD.P2.Profile
open Common P1
variable (p q:Profile) (F:Level)
def signalDown (g:F.G) (t:ℝ):ℝ:=
 Real.exp (t/2)*p.down F ⟨t,g⟩
def fourier (r:Irr F.G) (y:ℝ):r.Mat:=
 P1.fourier r (p.signalDown F) (center y)
def IsNull:Prop:=
 let F:=p.level.choose
 ∀ (r:Irr F.G) (y:ℝ),mult r y≠0 → p.fourier F r y=0
def energy:ℝ:=
 let F:=p.level.choose
 spectralEnergy F (p.signalDown F)
def cross:ℝ:=(p+q).energy-p.energy-q.energy
lemma isNull_def:p.IsNull ↔
  let F:=p.level.choose
  ∀ (r:Irr F.G) (y:ℝ),mult r y≠0 → p.fourier F r y=0:=by
 rfl
lemma energy_def:p.energy=spectralEnergy p.level.choose (p.signalDown p.level.choose):=by
 rfl
lemma energy_nonneg:0≤p.energy:=
 spectralEnergy_nonneg _ _
lemma energy_add:(p+q).energy=p.energy+q.energy+p.cross q:=by
 unfold cross
 ring
lemma cross_comm:p.cross q=q.cross p:=by
 unfold cross
 rw [add_comm p]
 ring
@[simp] lemma signalDown_zero:signalDown 0 F=0:=by
 ext
 simp [signalDown,down]
@[simp] lemma signalDown_add:(p+q).signalDown F=p.signalDown F+q.signalDown F:=by
 ext; exact mul_add ..
@[simp] lemma signalDown_sub:(p-q).signalDown F=p.signalDown F-q.signalDown F:=by
 ext; exact mul_sub ..
@[simp] lemma signalDown_neg:(-p).signalDown F = -p.signalDown F:=by
 ext; exact mul_neg ..
@[simp] lemma signalDown_smul (a:ℝ):(a•p).signalDown F=a•p.signalDown F:=by
 ext; exact mul_left_comm ..
lemma AtLevel.signalDown_res {p F} (hp:AtLevel p F) (g:GQ) (t:ℝ):
  p.signalDown F (F.res g) t=p.bal ⟨t,g⟩:=
 congrArg _ (hp.down_resTime ⟨t,g⟩)
end CurveBSD.BSD.P2.Profile
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.Tape
open CurveBSD
open H SharedCat Film
namespace Rest
open CategoryTheory CategoryTheory Real Set OrderDual
variable {A:Arith} {T:Tape A}
variable {σ:Shift A} {D w:ℝ} {p:Nat.Primes} {F:Level}
variable {I J:Stripe F} {H a b η l t:ℝ}
open MeasureTheory
variable [Shifts A] [P2.H.Good A] [T.Good]
variable {u s:ℝ}
def Sector (σ:Shift A) (p:Nat.Primes):Prop:=
 σ=A.shiftP p ∨ ∃ (E:Level) (v:FPlace E),v.p=p∧σ=A.shiftAt E (.finite v)
omit [P2.H.Good A] in
lemma Sector.le (hp:Sector σ p) (D):σ D≤A.shiftP p D:=by
 rcases hp with rfl|⟨E,v,rfl,rfl⟩
 · exact le_rfl
 · exact A.shiftAt_le_shiftP E v D
private lemma transfer {R:Profile} (hr:T.Spoken R) (hle:σ D≤A.shiftP p D)
  (hw:w≤u) {v} (hv:w≤v):
  (σ D).defect (T.slotRadix p w u R) =
   (σ D).defect (T.slotRadix p v (v+(u-w)) R):=by
 let z:=v+(u-w)
 have hz:u≤z:=by unfold z; linarith only [hv]
 obtain ⟨q,hq⟩:=exists_ne p
 have off (t):=Depth.Coprm.of_le_left (A.shiftP_coprm hq.symm D t) hle
 have j:=congrArg (σ D).redMap (hr.slotRadix_comm p q hw hz
  (v':=v) (by dsimp [z]; ring))
 rw [Depth.redMap_comp,Depth.redMap_comp] at j
 have:=hr.iso_red_slotRadix q hv off
 have:=hr.iso_red_slotRadix q hz off
 have eq:=congrArg (fun f => Limits.kernelSubobject f) j
 rw [Subobject.kernel_comp,Subobject.kernel_comp,
  Subobject.kernel_eq_bot_iff.mpr inferInstance,Subobject.pull_bot] at eq
 rw [Depth.defect,Depth.defect,eq, ← dist_bot_eq_size,
  ← dist_bot_eq_size (Limits.kernelSubobject _)]
 have hb:Subobject.pull ((σ D).redMap (T.slotRadix q w v R)) ⊥=⊥:=by
  rw [Subobject.pull_bot,Subobject.kernel_eq_bot_iff.mpr inferInstance]
 rw [← hb,(Torsion.isometry_pull _).dist_eq]
variable [ChainComplete A]
private lemma Active.charge (h:Active T σ D w p F H)
  (hw:w≤u) (ha:a∈Icc 0 H)
  {R:Profile} (hr:T.Spoken R) (hk:I.packet a =ᵐ[volume] R):
  size (W T σ D u I l t a)-size (φ p w (W T σ D u I l t a)) ≤
   (σ D).defect (T.slotRadix p w u R):=by
 have mu {v} (j:Active T σ D v p F H):
   X T σ D v I a=toDual (T.muted (σ D) v R):=by
  rw [← (T.spoken_packet I ha.1).muted_congr hr.toEcho hk,
   T.muted_packet _ ha.1 (j.fits ha.2) (j.at_p D)]
  rfl
 have xeq {v} (j:Active T σ D v p F H):
   size (X T σ D v I a)=σ.weight*I.κ*a*D:=by
  simpa only [P_full,inf_top_eq] using
   (j.grid I).rect ha (d:=D) ⟨j.time,le_rfl⟩
 have g:=h.larger hw
 apply (φ_loss_mono p w (g.W_le ha)).trans
 rw [xeq g, ← xeq h, ← dist_eq_size_sub (φ_packet hw ha.1),mu h,mu g]
 change dist (T.muted _ _ _) ((T.muted _ _ _).pull _)≤_
 rw [muted,muted, ← Subobject.pull_comp, ← Depth.redMap_comp,
  ← hr.eval_slotRadix p hw,Depth.redMap_comp,Subobject.pull_comp]
 apply (Torsion.dist_pull_le ..).trans
 rw [Subobject.pull_bot,dist_comm,dist_bot_eq_size]
 exact le_rfl
omit [P2.H.Good A] in
lemma Active.gap (h:Active T σ D w p F H) (e:Att p w u s)
  (ha:a∈Icc 0 H) (ht:a≤t-s)
  (hD:exp I.y*logPeriod p*t≤D):
  size (W T σ D u I (logPeriod p) t a) -
   size (W T σ D w I (logPeriod p) (t-s) a) =
   σ.weight*I.ικ*logPeriod p*a*s:=by
 have hp:=logPeriod_pos p
 have hs:=sub_le_self t e.nonneg
 rw [(h.larger e.le).area hp ha (ht.trans hs) hD,h.area hp ha ht
  ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hD)]
 ring
section
variable {R:Profile} (e:Att p w u s) (hu:F.Unram p) (ha:0≤a)
  (hr:T.Spoken R) (hk:I.packet a =ᵐ[volume] R)
include e hu ha hr hk
private lemma accounted (hp:Sector σ p)
  (hD:exp I.y*logPeriod p*(a+s)≤D):
  σ.weight*I.ικ*logPeriod p*a*s ≤
   (σ D).defect (T.slotRadix p w u R):=by
 let v:=max w ((a+s)*logPeriod p)
 rw [transfer hr (hp.le D) e.le (show w≤v from le_max_left ..)]
 have r:Att p v (v+(u-w)) s:=
  ⟨e.nonneg,by rw [add_sub_cancel_left,e.eq]⟩
 have hh:=add_nonneg ha e.nonneg
 have h:Active T σ D v p F (a+s):=
  ⟨le_trans (mul_nonneg (mul_nonneg (exp_pos _).le (logPeriod_pos _).le) hh) hD,
   hp.le,hu,hh,le_max_right ..⟩
 have hm:a∈Icc 0 (a+s):=⟨ha,le_add_of_nonneg_right e.nonneg⟩
 rw [← h.gap r hm (by simp) hD]
 exact (sub_le_sub_left (size_mono (h.attenuate r le_rfl hm)) _).trans
  (h.charge r.le hm hr hk)
lemma defect_prime (hD:exp I.y*logPeriod p*(a+s)≤D):
  (A.shiftP p D).defect (T.slotRadix p w u R) =
   deg (T.slot u R)-deg (T.slot w R) ∧
  (A.shiftP p D).defect (T.slotRadix p w u R) =
   (A.shiftP p).weight*I.ικ*logPeriod p*a*s:=by
 have lower:=accounted e hu ha hr hk (Or.inl rfl) hD
 have hν:(I.packet a).nu=R.nu:=
  integral_congr_ae (by filter_upwards [hk] with z hz; rw [hz])
 have cost:deg (T.slot u R)-deg (T.slot w R) =
   (A.shiftP p).weight*I.ικ*logPeriod p*a*s:=by
  rw [hr.slot_degree,hr.slot_degree,add_sub_add_right_eq_sub, ← sub_mul,e.eq,
   ← hν,I.nu_packet]
  simp [Arith.shiftP]
  ring
 have:=hr.iso_generic_slotRadix p e.le
 have eq:=le_antisymm (Depth.defect_le (A.shiftP p D) _) (cost.trans_le lower)
 exact ⟨eq,eq.trans cost⟩
open Filter in
lemma defect_sharp (hp:Sector σ p)
  (hD:exp I.y*logPeriod p*(a+s)≤D):
  (σ D).defect (T.slotRadix p w u R)=σ.weight*I.ικ*logPeriod p*a*s:=by
 have eq:=(defect_prime e hu ha hr hk hD).2
 rcases hp with rfl|⟨E,v,hv,rfl⟩
 · exact eq
 obtain ⟨S,hS⟩ : ∃ S:Finset (FPlace E), ∀ v,v∈S ↔ v.p=p:=by
  have b : ∀ᶠ v:FPlace E in cofinite,v.p≠p:=
   FPlace.tendsto_p.eventually (show ∀ᶠ q in cofinite,q≠p by simp)
  have f:{v:FPlace E | ¬ v.p≠p}.Finite:=b
  exact ⟨f.toFinset,by simp⟩
 have sm:=A.sum_shiftAt_eq_shiftP E p S hS
 have mw : ∑ z∈S,(A.shiftAt E (.finite z)).weight=(A.shiftP p).weight:=by
  simpa only [Depth.cost_sum,Shift.cost_apply _ zero_le_one,one_mul,mul_one]
   using congrArg Depth.cost (sm 1)
 refine ((Finset.sum_eq_sum_iff_of_le (fun z hz => accounted e hu ha hr hk
  (Or.inr ⟨E,z,(hS z).mp hz,rfl⟩) hD)).mp ?_ v ((hS v).mpr hv)).symm
 simp only [← Finset.sum_mul]
 rw [mw, ← Depth.defect_sum,sm,eq]
 · rw [hr.mass_slot,hr.mass_slot]
 · exact fun _ _ _ _ h => A.shiftAt_finite_coprm E h D D
end
namespace Active
variable (h:Active T σ D w p F H)
include h
private lemma full_aux (hp:Sector σ p)
  (e:Att p w u s) (ht:t≤H) (ha:a∈Icc 0 H) (hat:a≤t-s)
  (hD:exp I.y*logPeriod p*t≤D):
  φ p w (W T σ D u I (logPeriod p) t a) =
   W T σ D w I (logPeriod p) (t-s) a:=by
 apply eq_of_le_of_size_le (h.attenuate e ht ha)
 have hD':=(mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp hat)
  (mul_pos (exp_pos I.y) (logPeriod_pos p)).le).trans hD
 have sq:=defect_sharp e h.unram ha.1 (T.spoken_packet I ha.1) (Filter.EventuallyEq.refl _ _)
  hp hD'
 rw [← h.gap e ha hat hD] at sq
 exact (sub_le_sub_iff_left _).mp
  ((h.charge e.le ha (T.spoken_packet I ha.1) (Filter.EventuallyEq.refl _ _)).trans_eq sq)
lemma full (hp:Sector σ p)
  (e:Att p w u s) (ht:t≤H) (ha:a∈Icc 0 H)
  (hD:exp I.y*logPeriod p*t≤D):
  φ p w (W T σ D u I (logPeriod p) t a) =
   W T σ D w I (logPeriod p) (t-s) a:=by
 rcases le_total a (t-s) with r|r
 · exact h.full_aux hp e ht ha r hD
 apply le_antisymm (h.attenuate e ht ha)
 rcases le_total (t-s) 0 with z|z
 · rw [h.vanish (logPeriod_pos p) ha z]
   exact bot_le
 have hb:t-s∈Icc 0 H:=⟨z,r.trans ha.2⟩
 refine (h.shrink (logPeriod_pos p) ha hb le_rfl).trans ?_
 rw [← h.full_aux hp e ht hb le_rfl hD]
 exact φ_mono ((h.larger e.le).age_mono (logPeriod_pos p) z r ha.2)
end Active
end Rest
end CurveBSD.BSD.P2.Tape
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.Tape
open CurveBSD
open H SharedCat Film
namespace Rest
open CategoryTheory CategoryTheory Real Set OrderDual
variable {A:Arith} {T:Tape A}
variable {σ:Shift A} {D w:ℝ} {p:Nat.Primes} {F:Level}
variable {I J:Stripe F} {H a b η l t:ℝ}
open Filter
open scoped Topology
variable {q s u:ℝ}
private lemma advance {U V B:Box T σ D u}
  (h:U≤V) (hb:φ p w (V⊓B)≤φ p w U)
  (old : size (U ⊓ B) ≤ size U - size (φ p w U)) :
  size (V ⊓ B) ≤ size V - size (φ p w V) := by
 have r:=φ_loss_mono p w (sup_le h (inf_le_left (b:=B)))
 have k:φ p w (U⊔(V⊓B))=φ p w U:=
    (φ_gc (T:=T) (σ:=σ) (D:=D) (p:=p) (w:=w) (u:=u)).l_sup.trans (sup_eq_left.mpr hb)
 rw [k] at r
 have m:=size_inf_add_size_sup U (V⊓B)
 rw [← inf_assoc,inf_eq_left.mpr h] at m
 linarith only [m,r,old]
namespace Active
variable [Shifts A] [ChainComplete A] [T.Good]
variable [P2.H.Good A]
variable (h:Active T σ D w p F H)
include h
private lemma charge_intersection (hp:Sector σ p) (k:Paired σ p I J q)
  (ha:a∈Icc 0 H) (hb:b∈Icc 0 H)
  (hD:exp I.y*logPeriod p*H≤D) (e:Att p w u s)
  (hs:b<s) (hH:a≤H-s):
  size (W T σ D u I (logPeriod p) H a⊓X T σ D u J b) ≤
   σ.weight*I.ικ*logPeriod p*a*s:=by
 let U (t:ℝ):=W T σ D u I (logPeriod p) t a
 let B:=X T σ D u J b
 let δ:=(q-1)*(s-b)
 have hδ:0<δ:=mul_pos (sub_pos.mpr k.gap) (sub_pos.mpr hs)
 have lp:=logPeriod_pos p
 have g:=h.larger e.le
 rw [← h.gap e ha hH hD, ← h.full hp e le_rfl ha hD]
 suffices ∀ n:ℕ, ∀ t≤H,t≤n*δ →
   size (U t ⊓ B) ≤ size (U t) - size (φ p w (U t)) by
  obtain ⟨n,hn⟩:=exists_nat_gt (H/δ)
  exact this n H le_rfl ((div_le_iff₀ hδ).mp hn.le)
 intro n
 induction n with
 | zero =>
   intro t _ ht
   rw [show U t=⊥ from g.vanish lp ha (by simpa using ht),
    φ_gc.l_bot]
   simp
 | succ n ih =>
   intro t ht hr
   have step:=sub_le_self t hδ.le
   have low:=step.trans ht
   rw [Nat.cast_succ,add_mul,one_mul,← sub_le_iff_le_add] at hr
   refine advance (g.time_mono lp ha step) ?_ (ih (t-δ) low hr)
   rw [h.full hp e low ha
      ((mul_le_mul_of_nonneg_left low (by positivity)).trans hD),
    ← h.W_clip lp ha.1 ha.2 le_rfl]
   apply le_inf
   · rw [h.match_W k ((sub_le_self _ e.nonneg).trans low),sub_right_comm]
     refine le_trans ?_ (h.age_mono k.scale hb.1 hb.2 le_rfl)
     apply le_trans _ (h.extra e k.gap ht hb)
     apply φ_mono
     rw [← g.W_clip k.scale hb.1 hb.2 le_rfl, ← g.match_W k ht]
     exact inf_le_inf (g.age_mono lp ha.1 ha.2 le_rfl) le_rfl
   · exact (φ_mono (inf_le_left.trans (g.W_le ha))).trans (φ_packet e.le ha.1)
omit [P2.H.Good A] in
private lemma extend (ha:a∈Icc 0 H) {d} (hd:d∈Icc 0 D)
  (hi:a≤H-d/(exp I.x*logPeriod p)):
  size (X T σ d w I a⊓X T σ d w J b) ≤
   size (W T σ D w I (logPeriod p) H a⊓X T σ D w J b):=by
 apply le_trans _ (size_mono (inf_le_inf
  (h.rect_le_W ha ha.1 le_rfl hd hi)
  (show X T σ D w J b⊓P T σ D w d≤_ from inf_le_left)))
 apply le_of_eq
 rw [X_prefix (σ.monotone hd.2),X_prefix (σ.monotone hd.2)]
 unfold X
 rw [← toDual_sup, ← toDual_sup, ← Subobject.pull_sup]
 simp only [size_toDual,← colen_eq,colen_pull]
end Active
section
variable [Shifts A] [ChainComplete A] [T.Good]
variable [P2.H.Good A]
variable (hp:Sector σ p) (hu:F.Unram p) (k:Paired σ p I J q)
 (ha:0≤a) (hb:0≤b)
include hp hu k ha hb
lemma overlap_upper (hD:0≤D):
  ∀ᶠ u in atTop,size (X T σ D u I a⊓X T σ D u J b) ≤
   σ.weight*I.ικ*logPeriod p*a*b:=by
 have lp:=logPeriod_pos p
 let r:=D/(exp I.x*logPeriod p)
 have hr:0≤r:=by unfold r; positivity
 let K:=a+b+r+1
 have ha':a∈Icc 0 K:=⟨ha,by unfold K; linarith only [hb,hr]⟩
 have hb':b∈Icc 0 K:=⟨hb,by unfold K; linarith only [ha,hr]⟩
 let D':=max D (exp I.y*logPeriod p*K)
 filter_upwards [eventually_ge_atTop (K * logPeriod p+(b+1)*logPeriod p)] with u hu'
 apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
  (s:=Ioi b) (continuous_const.mul continuous_id').continuousAt)
 filter_upwards [Ioo_mem_nhdsGT (lt_add_one b)] with s hs
 let w:=u-s*logPeriod p
 have h:Active T σ D' w p F K:=
  ⟨le_max_of_le_left hD,hp.le,hu,ha.trans ha'.2,
   le_sub_iff_add_le.mpr ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hs.2.le lp.le)).trans hu')⟩
 have e:Att p w u s:=⟨hb.trans hs.1.le,sub_sub_cancel ..⟩
 refine le_trans ?_ (h.charge_intersection hp k ha' hb' (le_max_right ..)
  e hs.1 (by unfold K; linarith only [hr,hs.2]))
 apply (h.larger e.le).extend ha' ⟨hD,le_max_left ..⟩
 change a≤a+b+r+1-r
 linarith only [hb]
lemma span (hD:exp I.y*logPeriod p*(a+b)≤D):
  ∀ᶠ u in atTop,Active T σ D u p F (a+b) ∧
   size (X T σ D u I a⊓X T σ D u J b) =
    σ.weight*I.ικ*logPeriod p*a*b ∧
   W T σ D u I (logPeriod p) (a+b) (a+b) =
    W T σ D u I (logPeriod p) (a+b) a ⊔
    W T σ D u J (logPeriod p/q) (a+b) b:=by
 have lp:=logPeriod_pos p
 have hs:=add_nonneg ha hb
 have ha':a∈Icc 0 (a+b):=⟨ha,le_add_of_nonneg_right hb⟩
 have hb':b∈Icc 0 (a+b):=⟨hb,le_add_of_nonneg_left ha⟩
 have hd:=(mul_nonneg (mul_pos (exp_pos _) lp).le hs).trans hD
 filter_upwards [overlap_upper (T:=T) hp hu k ha hb hd,
  eventually_ge_atTop ((a+b)*logPeriod p)] with u upper wide
 have h:Active T σ D u p F (a+b):=⟨hd,hp.le,hu,hs,wide⟩
 let Z:=W T σ D u I (logPeriod p) (a+b) (a+b)
 let U:=W T σ D u I (logPeriod p) (a+b) a
 let V:=W T σ D u J (logPeriod p/q) (a+b) b
 have sub:U⊔V≤Z:=
  sup_le (h.age_mono lp ha ha'.2 le_rfl)
   ((h.age_mono k.scale hb hb'.2 le_rfl).trans_eq (h.match_W k le_rfl).symm)
 have exact_area:size (U⊓V)+size (U⊔V) =
   σ.weight*I.ικ*logPeriod p*a*b+size Z:=by
  rw [size_inf_add_size_sup]
  unfold U V Z
  rw [h.area lp ha' ha'.2 hD,h.area lp h.bound le_rfl hD,
   h.area k.scale hb' hb'.2 (by rwa [k.hi]),k.area_coeff]
  ring
 have le : size (U ⊓ V) ≤ size (X T σ D u I a ⊓ X T σ D u J b) :=
  size_mono (inf_le_inf (h.W_le ha') (h.W_le hb'))
 have balance {x y z r:ℝ} (hx:x≤z) (hy:y≤r) (e:x+y=z+r):
   x=z∧y=r:=by constructor <;> linarith only [hx,hy,e]
 obtain ⟨el,er⟩:=balance (le.trans upper) (size_mono sub) exact_area
 exact ⟨h,le_antisymm upper (el.symm.trans_le le),(eq_of_le_of_size_eq sub er).symm⟩
lemma interpolate {L:Stripe F} (hL:L=I∨L=J)
  {c d:ℝ} (hc:0≤c) (hc':c≤a+b)
  (hD:exp I.y*logPeriod p*(a+b)≤D)
  (hd:d≤exp I.x*logPeriod p*(a+b-c))
  (hle:σ d≤σ D)
  (w:ℝ):
  (T.muted (σ D) w (I.packet a)⊓T.muted (σ D) w (J.packet b)).push
    (Depth.proj hle _)≤T.muted (σ d) w (L.packet c):=by
 obtain ⟨u,⟨h,_,hspan⟩,hw⟩:=((span (T:=T) hp hu k ha hb hD).and (eventually_ge_atTop w)).exists
 have lp:=logPeriod_pos p
 let d':=exp I.x*logPeriod p*(a+b-c)
 have m:=mul_pos (exp_pos I.x) lp
 have hd':d'∈Icc 0 D:=
  ⟨mul_nonneg m.le (sub_nonneg.mpr hc'),
   ((mul_le_mul_of_nonneg_left (sub_le_self _ hc) m.le).trans
   (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr I.xy.le) lp.le) h.height)).trans hD⟩
 have et:c≤a+b-d'/(exp I.x*logPeriod p):=
  le_sub_comm.mpr ((div_le_iff₀' m).mpr le_rfl)
 have ha':=le_add_of_nonneg_right (a:=a) hb
 have hb':=le_add_of_nonneg_left (a:=b) ha
 have high:T.muted (σ D) u (I.packet a)⊓T.muted (σ D) u (J.packet b) ≤
   (T.muted (σ d) u (L.packet c)).pull (Depth.proj hle _):=by
  rw [T.muted_packet _ ha (h.fits ha') (hp.le _),T.muted_packet _ hb (h.fits hb') (hp.le _),
   T.muted_packet _ hc (h.fits hc') (hp.le _)]
  suffices X T σ D u L c⊓P T σ D u d≤X T σ D u I a⊔X T σ D u J b by
   rw [X_prefix hle] at this
   exact this
  refine le_trans ?_ (hspan.trans_le
   (sup_le_sup (h.W_le ⟨ha,ha'⟩) (h.W_le ⟨hb,hb'⟩)))
  apply le_trans (inf_le_inf le_rfl (Pm T σ D u hd))
  rcases hL with rfl|rfl
  · exact h.rect_le_W h.bound hc hc' hd' et
  · rw [h.match_W k le_rfl]
    exact h.rect_le_W h.bound hc hc' hd' (by rwa [k.lo])
 obtain ⟨r,hr⟩:=exists_ne p
 have off y z:=Depth.Coprm.of_le_left (A.shiftP_coprm hr.symm y z) (hp.le _)
 rw [Subobject.push_le_iff_le_pull,
  ← (T.spoken_packet _ ha).pull_radix_muted r hw (off D),
  ← (T.spoken_packet _ hb).pull_radix_muted r hw (off D),
  ← (T.spoken_packet _ hc).pull_radix_muted r hw (off d),
  ← Subobject.pull_inf, ← Subobject.pull_comp, ← Depth.proj_naturality,Subobject.pull_comp]
 exact Subobject.pull_mono _ high
end
end Rest
namespace Rest
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good] {F:Level}
lemma interpolate_muted
  {E:Level} {v:FPlace F} (v':FPlace E)
  (hp:v'.p=v.p)
  (hve : ∀ s,A.shiftAt E (.finite v') s≤A.shiftAt F (.finite v) s)
  (hu : F.Unram v.p) {i : ℤ} (hi : 0 < i)
  {I J L:Stripe F}
  (hJ:I.shift (F.jump v i)=J)
  (hL:L=I∨L=J)
  {a b c D d:ℝ} (ha:0≤a) (hb:0≤b)
  (hc:0≤c) (hc':c≤a+b)
  (hD:Real.exp I.y*logPeriod v.p*(a+b)≤D)
  (hd:d≤Real.exp I.x*logPeriod v.p*(a+b-c))
  (hle:A.shiftAt E (.finite v') d≤A.shiftAt E (.finite v') D)
  (w:ℝ):
  let s:=A.shiftAt E (.finite v')
  (T.muted (s D) w (I.packet a)⊓T.muted (s D) w (J.packet b)).push (Depth.proj hle _) ≤
   T.muted (s d) w (L.packet c):=by
 let:=H.Good.walk A
 apply interpolate (p:=v.p) (q:=(F.jump v i).R) (Or.inr ⟨E,v',hp,rfl⟩) hu
  _ ha hb hL hc hc' hD hd hle
 refine ⟨?_,v,i,rfl,hve,hJ,rfl⟩
 apply Real.one_lt_exp_iff.mpr
 rw [Level.jump_t]
 exact mul_pos (by exact_mod_cast hi) (logPeriod_pos _)
lemma packet_deficit (v:FPlace F)
  (hu:F.Unram v.p) (U:Stripe F)
  {ι:Type} (s:Finset ι) (k:ι → ℤ) (hk : ∀ i∈s,k i≤0)
  (a:ι → ℝ) (ha : ∀ i∈s,0≤a i)
  (w) (hw:(∑ i∈s,a i)*logPeriod v.p≤w) (D):
  let η i:=Real.exp U.x*(F.jump v (k i)).R*logPeriod v.p
  let d:=A.shiftAt F (.finite v) D
  let X i:=d.spec (T.K w (U.shift (F.jump v (k i))) (a i))
  ∑ i∈s,η i*a i≤D →
   F.mass (.finite v)*U.κ *
    (∑ i∈s, ∑ j∈s,if k i<k j then η i*a i*a j else 0) ≤
    (∑ i∈s,colen (X i))-colen (s.inf X):=by
 let:=H.Good.walk A
 exact deficit_many T v hu U s k hk a ha w hw D
end Rest
end CurveBSD.BSD.P2.Tape
end
section
open CurveBSD
namespace CurveBSD.BSD.P2.Tape
open CurveBSD
open H SharedCat Film
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good] {F:Level}
lemma interpolate_muted
  {E:Level} {v:FPlace F} (v':FPlace E)
  (hp:v'.p=v.p)
  (hve : ∀ s,A.shiftAt E (.finite v') s≤A.shiftAt F (.finite v) s)
  (hu : F.Unram v.p) {i : ℤ} (hi : 0 < i)
  {I J L:Stripe F}
  (hJ:I.shift (F.jump v i)=J)
  (hL:L=I∨L=J)
  {a b c D d:ℝ} (ha:0≤a) (hb:0≤b)
  (hc:0≤c) (hc':c≤a+b)
  (hD:Real.exp I.y*logPeriod v.p*(a+b)≤D)
  (hd:d≤Real.exp I.x*logPeriod v.p*(a+b-c))
  (hle:A.shiftAt E (.finite v') d≤A.shiftAt E (.finite v') D)
  (w:ℝ):
  let s:=A.shiftAt E (.finite v')
  (T.muted (s D) w (I.packet a)⊓T.muted (s D) w (J.packet b)).push (Depth.proj hle _) ≤
   T.muted (s d) w (L.packet c):=by
 exact Rest.interpolate_muted T v' hp hve hu hi hJ hL ha hb hc hc' hD hd hle w
lemma packet_deficit (v:FPlace F)
  (hu:F.Unram v.p) (U:Stripe F)
  {ι:Type} (s:Finset ι) (k:ι → ℤ) (hk : ∀ i∈s,k i≤0)
  (a:ι → ℝ) (ha : ∀ i∈s,0≤a i)
  (w) (hw:(∑ i∈s,a i)*logPeriod v.p≤w) (D):
  let η i:=Real.exp U.x*(F.jump v (k i)).R*logPeriod v.p
  let d:=A.shiftAt F (.finite v) D
  let X i:=d.spec (T.K w (U.shift (F.jump v (k i))) (a i))
  ∑ i∈s,η i*a i≤D →
   F.mass (.finite v)*U.κ *
    (∑ i∈s, ∑ j∈s,if k i<k j then η i*a i*a j else 0) ≤
    (∑ i∈s,colen (X i))-colen (s.inf X):=by
 exact Rest.packet_deficit T v hu U s k hk a ha w hw D
end CurveBSD.BSD.P2.Tape
end
section
open Filter
open CurveBSD
namespace CurveBSD.BSD.P2
open CurveBSD
open Filter Topology Set Film SharedCat H
namespace Tape.K10.Far
open scoped Profile.MassTopology
open Real
variable {A:Arith} [Shifts A] [H.Good A]
variable (G:Germ) (T:Tape A) [T.Good] (w:ℝ)
variable {p q r:Profile} {b d:ℝ}
inductive Side | high | low
def ringAt (b:ℝ) (s:Side) (p:Profile):G.Stage b (T.obj w):=
 match s with
 | .high => G.bar b (fun _ => T.kernel w p)
 | .low => G.bar b (fun n => T.kernel w (after p G.θ n))
lemma ringAt_zero (b s):ringAt G T w b s 0=⊤:=by
 cases s <;> simp [ringAt,after,Germ.bar_top]
lemma ringAt_anti (b s) (hp:0≤p) (h:p≤q):
  ringAt G T w b s q≤ringAt G T w b s p:=by
 cases s <;> simp only [ringAt]
 · exact G.bar_mono b (fun _ => T.visible_kernel _ (hp.trans h))
    (fun _ => T.visible_kernel _ hp) (fun _ => T.kernel_antitone w hp h)
 · exact G.bar_mono b (fun _ => T.visible_kernel _ (after_nonneg (hp.trans h) _ _))
    (fun _ => T.visible_kernel _ (after_nonneg hp _ _))
    (fun _ => T.kernel_antitone w (after_nonneg hp _ _) (fun _ => h _))
lemma ringAt_sup (hb:0≤b) (s) (hp:0≤p) (hq:0≤q):
  ringAt G T w b s (p⊔q)=ringAt G T w b s p⊓ringAt G T w b s q:=by
 cases s with
 | high =>
   simp only [ringAt,T.kernel_sup w hp hq]
   exact G.bar_const_inf hb (T.visible_kernel _ hp) (T.visible_kernel _ hq)
 | low =>
   simp only [ringAt,show ∀ n,after (p⊔q) G.θ n=after p G.θ n⊔after q G.θ n from
    fun _ => Profile.ext (fun _ => rfl),
    T.kernel_sup w (after_nonneg hp _ _) (after_nonneg hq _ _)]
   exact G.bar_cheap_inf hb (T.cheap_kernel _ (by simpa using hp))
    (T.cheap_kernel _ (by simpa using hq))
lemma ringAt_tendsto (hb:0≤b) (s) (hp:0≤p) {ι:Type*} {l:Filter ι} {f:ι → Profile}
  (hf : ∀ i,0≤f i) (h:Tendsto f l (𝓝 p)):
  Tendsto (fun i => ringAt G T w b s (f i)) l (𝓝 (ringAt G T w b s p)):=by
 rw [tendsto_iff_dist_tendsto_zero]
 have t:=(tendsto_iff_dist_tendsto_zero.mp h).const_mul b
 rw [mul_zero] at t
 refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) t
 cases s <;> simp only [ringAt]
 · exact G.dist_bar_le hb (fun _ => T.visible_kernel _ (hf i))
    (fun _ => T.visible_kernel _ hp) (fun _ => T.dist_kernel_le w (hf i) hp)
 · refine G.dist_bar_le hb (fun _ => T.visible_kernel _ (after_nonneg (hf i) _ _))
    (fun _ => T.visible_kernel _ (after_nonneg hp _ _)) (fun n => ?_)
   refine (T.dist_kernel_le _ (after_nonneg (hf i) _ _) (after_nonneg hp _ _)).trans ?_
   rw [← Profile.dist_mass,after,after,Profile.dist_right,Profile.dist_right]
def Rings (h:d≤b) (p q r:Profile):=
 ∀ s,G.π h (ringAt G T w b .high p⊓ringAt G T w b .low q)≤ringAt G T w d s r
lemma rings_zero (h:d≤b) (p q):Rings G T w h p q 0:=fun s => by
 rw [ringAt_zero]
 exact le_top
omit [H.Good A] in
lemma Germ.continuous_π (h:d≤b) {X:A.C} [Bundle X]:
  Continuous (G.π h (X:=X)):=by
 refine (LipschitzWith.of_dist_le_mul (K:=1) fun x y => ?_).continuous
 rw [NNReal.coe_one,one_mul,dist_eq_dirDist_add,dist_eq_dirDist_add]
 exact add_le_add (G.dir_π ..) (G.dir_π ..)
namespace Rings
variable {G T w} {h:d≤b}
lemma widen (R:Rings G T w h p q r) (hp:0≤p) (hq:0≤q)
  {p' q'} (pp:p≤p') (qq:q≤q'):
  Rings G T w h p' q' r:=
 fun _ => (G.π_mono h (inf_le_inf (ringAt_anti _ _ _ _ _ hp pp)
  (ringAt_anti _ _ _ _ _ hq qq))).trans (R _)
lemma sup (hd:0≤d) (hr:0≤r) {r'} (hr':0≤r')
  (R:Rings G T w h p q r) (S:Rings G T w h p q r'):
  Rings G T w h p q (r⊔r'):=by
 intro s
 rw [ringAt_sup _ _ _ hd s hr hr']
 exact le_inf (R s) (S s)
lemma close (hd:0≤d) (hp:0≤p) (hq:0≤q) (hr:0≤r)
  {ι:Type*} {l:Filter ι} [l.NeBot] {P Q R:ι → Profile}
  (nnP : ∀ i,0≤P i) (nnQ : ∀ i,0≤Q i) (nnR : ∀ i,0≤R i)
  (tp:Tendsto P l (𝓝 p)) (tq:Tendsto Q l (𝓝 q)) (tr:Tendsto R l (𝓝 r))
  (event : ∀ᶠ i in l,Rings G T w h (P i) (Q i) (R i)):
  Rings G T w h p q r:=by
 intro s
 have hb:=hd.trans h
 exact le_of_tendsto_of_tendsto ((G.continuous_π h).continuousAt.tendsto.comp
  ((ringAt_tendsto _ _ _ hb _ hp nnP tp).inf_nhds
   (ringAt_tendsto _ _ _ hb _ hq nnQ tq)))
  (ringAt_tendsto _ _ _ hd s hr nnR tr) (event.mono fun _ hi => hi s)
end Rings
variable {F:Level} (I:Stripe F) {u v c:ℝ}
private lemma actual (hu:0≤u) (hv:0≤v) (hc:0≤c) (hc':c≤u+v)
  (long:exp I.y*(u+v)≤b)
  (short:d≤exp I.x*(u+v-c))
  (h:d≤b):
  ∀ᶠ s:Chair in cofinite, ∀ n r,
   r=I.packet c∨r=after (I.packet c) (s.θ n) n →
   (T.muted (s.slice A b) w (I.packet u) ⊓
    T.muted (s.slice A b) w (after (I.packet v) (s.θ n) n)).push
    (Depth.proj (s.slice_mono A h) _)≤T.muted (s.slice A d) w r:=by
 filter_upwards [Chair.eventually_lower F A] with s hs n r hr
 obtain ⟨V,hp,hun,theta,m⟩:=hs
 let J:=I.shift (F.jump V 1)⁻¹
 have hi:J.shift (F.jump V 1)=I:=by simp [J]
 have eq (a):after (I.packet a) (s.θ n) n=J.packet a:=by
  rw [after,I.right_packet,Stripe.right_packet,Stripe.shift_shift,map_inv,theta,Level.θ,
   mul_inv_rev,inv_mul_cancel_right]
 rw [eq] at hr
 obtain ⟨L,hl,rfl⟩ : ∃ L,(L=J∨L=I)∧r=L.packet c:=by
  rcases hr with hr | hr
  · exact ⟨I,.inr rfl,hr⟩
  · exact ⟨J,.inl rfl,hr⟩
 have hpe:s.v.p=V.p:=s.over.trans hp.symm
 have mm a:A.shiftAt _ (.finite s.v) a≤A.shiftAt _ (.finite V) a:=by
  have k:=m (a/tick V.p)
  unfold Chair.slice Level.slice at k
  rwa [hpe,mul_div_cancel₀ _ (tick_pos _).ne'] at k
 have scale z a:exp (z+((F.jump V 1)⁻¹).t)*logPeriod V.p*a =
   tick s.v.p*(exp z*a):=by
  have pos:(0:ℝ)<V.p:=by exact_mod_cast V.p.prop.pos
  simp [tick,hpe,exp_add,exp_neg,logPeriod,exp_log pos]
  ring
 rw [eq,inf_comm]
 rw [add_comm u v] at hc' long short
 refine T.interpolate_muted (D:=tick s.v.p*b) (d:=tick s.v.p*d)
  s.v hpe mm hun zero_lt_one hi hl hv hu hc hc' ?_ ?_ (s.slice_mono A h) w
 · exact (scale _ _).trans_le (mul_le_mul_of_nonneg_left long (tick_pos _).le)
 · exact (mul_le_mul_of_nonneg_left short (tick_pos _).le).trans_eq (scale _ _).symm
lemma rings_packet_small (hu:0≤u) (hv:0≤v) (hc:0≤c)
  (long:exp I.y*(u+v)≤b)
  (short:d≤exp I.x*(u+v-c))
  (hd:0≤d) (h:d≤b) (hw:(u+v)*I.κ≤w):
  Rings G T w h (I.packet u) (I.packet v) (I.packet c):=by
 have hc':c≤u+v:=
  sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (exp_pos _)).mp (hd.trans short))
 have small a (ha:a≤u+v):(I.packet a).mu≤w:=by
  rw [I.mu_packet]
  exact (mul_le_mul_of_nonneg_right ha I.κ_pos.le).trans hw
 have event:=G.tendsto_cofinite.eventually (actual T w I hu hv hc hc' long short h)
 intro s
 cases s <;>
  simp only [ringAt,replacement_high T G b (T.spoken_packet I hu).toEcho
   (small _ (le_add_of_nonneg_right hv)),
   replacement_low T G I hv (small _ (le_add_of_nonneg_left hu)) (hd.trans h),
   ← Germ.lift_inf,Germ.π_lift]
 · rw [replacement_high T G d (T.spoken_packet I hc).toEcho (small _ hc')]
   exact G.lift_le (event.mono fun _ hi => hi _ _ (.inl rfl))
 · rw [replacement_low T G I hc (small _ hc') hd]
   exact G.lift_le (event.mono fun _ hi => hi _ _ (.inr rfl))
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology Set Film SharedCat H
namespace Tape.K10.Far
open scoped Profile.MassTopology
open Real
variable {A:Arith} [Shifts A] [H.Good A]
variable (G:Germ) (T:Tape A) [T.Good] (w:ℝ)
variable {p q r:Profile} {b d:ℝ}
lemma Rings.step (hd:0≤d) {h:d≤b} {F:Level} {m:Mesh} (S:Step F m)
  (each : ∀ i,0<S.h i → Rings G T w h p q ((m.stripe i).packet (S.h i))):
  Rings G T w h p q S.prof:=by
 rcases S.supp.eq_empty_or_nonempty with he|hne
 · rw [S.prof_eq_zero he]
   exact rings_zero G T w h _ _
 rw [S.prof_eq_sup hne (Finset.Subset.refl _)]
 have all : ∀ i∈S.supp,0≤(m.stripe i).packet (S.h i) ∧
   Rings G T w h p q ((m.stripe i).packet (S.h i)):=
  fun i hi => ⟨Stripe.packet_nonneg _ (S.nn i),each i ((S.mem_supp i).mp hi)⟩
 exact (Finset.sup'_induction hne (fun i => (m.stripe i).packet (S.h i))
  (p:=fun r => 0≤r∧Rings G T w h p q r)
  (fun _ h₁ _ h₂ => ⟨le_sup_of_le_left h₁.1,Rings.sup hd h₁.1 h₂.1 h₁.2 h₂.2⟩) all).2
section Shrink
private lemma shrink_bounds {F:Level} (I:Stripe F) {δ:ℝ} (hδ:I.len≤δ)
  {z} (hz:z∈closure I.set) {u U v V a C:ℝ}
  (hu:0≤U) (hv:0≤V) (hu':U≤u) (hv':V≤v)
  (hC:0<C)
  (shrink : C ≤ max (exp (-δ) * (U+V) - exp δ * (u+v-a)) 0)
  (cond:0<a → (u+v)*z.R≤b∧d≤(u+v-a)*z.R)
  (hd:0≤d):
  exp I.y*(exp (-δ)*U+exp (-δ)*V)≤b ∧
   d≤exp I.x*(exp (-δ)*U+exp (-δ)*V-C):=by
 rw [← mul_add]
 have hs:=(le_max_iff.mp shrink).resolve_right hC.not_ge
 have hvu:=add_nonneg hu hv
 have ha:0<a:=by
  by_contra! hn
  have e:exp (-δ)*(U+V)≤exp δ*(u+v-a):=
   mul_le_mul (exp_le_exp.mpr (by linarith only [I.len_pos,hδ]))
    ((add_le_add hu' hv').trans (by linarith only [hn])) hvu (exp_pos _).le
  exact (hC.trans_le hs).not_ge (sub_nonpos.mpr e)
 obtain ⟨lo,hi⟩:=cond ha
 have hv'': 0≤u+v-a:=
  (mul_nonneg_iff_of_pos_right (exp_pos _)).mp (hd.trans hi)
 obtain ⟨⟨hx,hy⟩,_⟩:=(I.mem_closure z).mp hz
 unfold Stripe.len at hδ
 constructor
 · rw [← mul_assoc, ← exp_add,mul_comm]
   refine le_trans (mul_le_mul_of_nonneg_left (c:=z.R)
    (exp_le_exp.mpr (by linarith only [hx,hδ])) hvu) ?_
   exact (mul_le_mul_of_nonneg_right (add_le_add hu' hv') (exp_pos _).le).trans lo
 · calc
    d≤(u+v-a)*exp (I.x+δ):=hi.trans
     (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hy,hδ])) hv'')
    _≤_:=by
     rw [exp_add,mul_comm,mul_assoc]
     exact mul_le_mul_of_nonneg_left (le_sub_comm.mp hs) (exp_pos _).le
private lemma rings_shrink (hd:0≤d) (h:d≤b)
  (cond : ∀ z,0<r z →
   (p z+q z)*z.R≤b∧d≤(p z+q z-r z)*z.R)
  (hw:0<w)
  {P Q:Profile} (hP:P.Usc) (hQ:Q.Usc) (pp:P≤p) (qq:Q≤q)
  {δ:ℝ} (hδ:0<δ):
  Rings G T w h P Q ((exp (-δ)•(P+Q)-exp δ•(p+q-r))⊔0):=by
 let R:=(exp (-δ)•(P+Q)-exp δ•(p+q-r))⊔0
 have rn:0≤R:=le_sup_right
 obtain ⟨F,pF,qF,rF⟩ : ∃ F,P.AtLevel F∧Q.AtLevel F∧R.AtLevel F:=by
  obtain ⟨K,k⟩:=P.level
  obtain ⟨L,l⟩:=Q.level
  obtain ⟨M,m⟩:=R.level
  obtain ⟨N,kn,ln⟩:=directed_of LE.le K L
  obtain ⟨F,nf,mf⟩:=directed_of LE.le N M
  exact ⟨_,k.mono (kn.trans nf),l.mono (ln.trans nf),m.mono mf⟩
 obtain ⟨S,tr,sample⟩:=Profile.exists_steps rn rF Mesh.tendsto_test
 obtain ⟨M,hM⟩:=(exp (-δ)•(P+Q)).bounded
 refine Rings.close hd hP.nonneg hQ.nonneg rn
  (fun _ => Step.prof_nonneg _) (fun _ => Step.prof_nonneg _) (fun _ => Step.prof_nonneg _)
  (hP.tendsto_outer_mass pF Mesh.tendsto_test)
  (hQ.tendsto_outer_mass qF Mesh.tendsto_test) tr ?_
 have small:=((Mesh.tendsto_test.div_const F.degree).const_mul M)
 rw [zero_div,mul_zero] at small
 filter_upwards [Mesh.tendsto_test.eventually_le_const hδ,
  small.eventually_le_const hw] with n hm hs
 apply Rings.step G T w hd
 intro i hi
 let I:=(Mesh.test n).stripe i
 obtain ⟨z,hz,hc⟩:=sample n i
 have u:=hP.nonneg z
 have v:=hQ.nonneg z
 obtain ⟨long,short⟩:=shrink_bounds I (by simpa [I] using hm) hz u v
  (pp z) (qq z) hi hc (cond z) hd
 have u':=mul_nonneg (exp_pos (-δ)).le u
 have v':=mul_nonneg (exp_pos (-δ)).le v
 have size:(exp (-δ)*P z+exp (-δ)*Q z)*I.κ≤w:=by
  rw [← mul_add]
  have hz':exp (-δ)*(P z+Q z)≤M:=le_trans (le_abs_self _) (hM z)
  refine (mul_le_mul_of_nonneg_right hz' I.κ_pos.le).trans ?_
  simpa [I,Stripe.κ] using hs
 have incl (X:Profile) (hX:X.Usc):I.packet (exp (-δ)*X z) ≤
   (hX.outer F (Mesh.test n)).prof:=by
  refine le_trans (Stripe.packet_mono le_rfl ?_ ((hX.outer F _).nn i))
   ((hX.outer F _).packet_le i)
  rw [hX.outer_h]
  exact (mul_le_of_le_one_left (hX.nonneg z) (exp_le_one_iff.mpr (neg_nonpos.mpr hδ.le))).trans
   (hX.le_sample I hz)
 exact (rings_packet_small G T w I u' v' hi.le long short hd h size).widen
  (I.packet_nonneg u') (I.packet_nonneg v') (incl _ hP) (incl _ hQ)
private lemma minorSeq (hp:0≤p):
  ∃ P:ℕ → Profile,Tendsto P atTop (𝓝 p)∧(∀ n,(P n).Usc) ∧ ∀ n,P n≤p:=by
 obtain ⟨F,hF⟩:=p.level
 choose P l _ u dist using fun n => Profile.exists_usc hp hF (Mesh.test n).pos
 exact ⟨P,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
  (fun i => (dist i).le) Mesh.tendsto_test),u,l⟩
end Shrink
lemma interpolation (hd:0≤d) (h:d≤b) (hp:0≤p) (hq:0≤q) (hr:0≤r)
  (cond : ∀ z,0<r z →
   (p z+q z)*z.R≤b∧d≤(p z+q z-r z)*z.R):
  Rings G T w h p q r:=by
 rcases le_or_gt w 0 with hw|hw
 · have e:(⊤:Cut (T.obj w))=⊥:=by
    rw [← T.kernel_zero w]
    exact (T.kernel_eq_bot_iff _ le_rfl).mpr (by simpa)
   have k (p'):T.kernel w p'=⊤:=
    le_antisymm le_top (e.trans_le bot_le)
   intro s
   suffices ringAt G T w d s r=⊤ by rw [this]; exact le_top
   cases s <;> simp [ringAt,k,Germ.bar_top]
 obtain ⟨P,tp,uP,pp⟩:=minorSeq hp
 obtain ⟨Q,tq,uQ,qq⟩:=minorSeq hq
 have δ:=Mesh.tendsto_test
 have:IsTopologicalAddGroup Profile:=SeminormedAddCommGroup.toIsTopologicalAddGroup
 have:ContinuousSub Profile:=IsTopologicalAddGroup.to_continuousSub
 have tr:=((δ.neg.rexp.smul (tp.add tq)).sub
  (δ.rexp.smul (tendsto_const_nhds (x:=p+q-r)))).sup_nhds (tendsto_const_nhds (x:=0))
 rw [neg_zero,exp_zero,one_smul,one_smul,sub_sub_cancel,sup_of_le_left hr] at tr
 exact Rings.close hd hp hq hr (fun i => (uP i).nonneg) (fun i => (uQ i).nonneg)
  (fun _ => le_sup_right) tp tq tr (Eventually.of_forall fun i =>
   rings_shrink G T w hd h cond hw (uP i) (uQ i) (pp i) (qq i) (Mesh.test i).pos)
lemma after_right (p:Profile) (θ:TimeAxis) (n:ℝ):
  after (p.right θ) θ n=p.right (low n):=by
 simp [after,Profile.right_right]
private lemma fusion (hd:0≤d) (hp:0≤p) (hq:0≤q) (hr:0≤r)
  (cond : ∀ x,0<r x → d≤(p x+q (x*G.θ⁻¹)-r x)*x.R) (s):
  G.bar d (fun n => T.kernel w p⊓T.kernel w (q.right (low n)))≤ringAt G T w d s r:=by
 obtain ⟨M,hM⟩:=(p+q.right G.θ).bounded_R
 have h:=le_max_left d M
 refine le_trans ?_ (interpolation G T w hd h hp
  (show 0≤q.right G.θ by simpa using hq) hr (fun z hz => ⟨?bound,cond z hz⟩) s)
 case bound =>
  rw [mul_comm]
  exact le_max_of_le_right ((le_abs_self _).trans (hM z))
 have V:=T.visible_kernel w hp
 have U:=(T.cheap_kernel w hq).visible
 have I n:=V.inf (U n)
 rw [← G.π_bar h I]
 apply G.π_mono
 simp only [ringAt,after_right]
 exact le_inf (G.bar_mono _ I (fun _ => V) (fun _ => inf_le_left))
  (G.bar_mono _ I U (fun _ => inf_le_right))
lemma Song.fuse {b} (hb:0≤b) (hp:0≤p) (hq:0≤q) (hr:0≤r)
  (cond : ∀ x,0<r x → b≤(p x+q (x*G.θ⁻¹)-r x)*x.R):
  G.bar b (fun n => T.kernel w p⊓T.kernel w (q.right (low n))) ≤
   G.bar b (fun _ => T.kernel w r):=by
 simpa only [ringAt] using fusion G T w hb hp hq hr cond Side.high
lemma Song.fuse_low {b} (hb:0≤b) (hp:0≤p) (hq:0≤q) (hr:0≤r)
  (cond : ∀ x,0<r x → b≤(p (x*G.θ)+q x-r x)*(x*G.θ).R):
  G.bar b (fun n => T.kernel w p⊓T.kernel w (q.right (low n))) ≤
   G.bar b (fun n => T.kernel w (r.right (low n))):=by
 simpa only [ringAt,after_right] using fusion G T w hb hp hq
  (show 0≤r.right G.θ by simpa using hr) (fun x hx => by
   simpa [Profile.right_apply] using cond (x*G.θ⁻¹) hx) Side.low
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology Set Film SharedCat H
namespace Tape.K10.Far
namespace Price
open Ledger Real MeasureTheory
variable {A:Arith} [Shifts A] [H.Good A]
variable (T:Tape A) [T.Good] (w:ℝ)
variable {X:A.C} [Neutral X] {U:Cut X} {u:ℝ → Cut X}
variable {p q:Profile} {t h δ D:ℝ}
def ceiling (p:Profile) (U:Cut X):=
 box (T.kernel w p) U
def trap (q:Profile) (u:ℝ → Cut X) (n:ℝ):=
 box (T.kernel w (q.right (low n))) (u n)
omit [H.Good A] [Neutral X] in
lemma trap_zero (u:ℝ → Cut X):trap T w 0 u=⊤:=by
 funext n
 simp [trap]
lemma stair (hq:0≤q) (hu:Cheap u):
  Stair (fun t => trap T w (t•q) u):=by
 constructor
 · exact fun t ht => (T.cheap_kernel w (smul_nonneg ht hq)).box hu
 · intro t t' ht le n
   have h:t•q≤t'•q:=fun z => mul_le_mul_of_nonneg_right le (hq z)
   exact box_mono (T.kernel_antitone _
    (by rw [Profile.right_nonneg]; exact smul_nonneg ht hq)
    (by rw [Profile.right_le_right]; exact h)) le_rfl
 · simpa using trap_zero T w u
def MonoHeight (q:Profile) := ∀ z,q z≠0 → q z=1
lemma MonoHeight.nonneg (one:MonoHeight q):0≤q:=by
 intro z
 change 0≤q z
 by_cases h:q z=0
 · exact h.ge
 · rw [one z h]; exact zero_le_one
private lemma approach (G:Germ) (hp:0≤p) (hq:0≤q) (qp:q≤p)
  (hU:Visible U) (hu:Cheap u) (b):
  dirDist (G.bar b (fun _ => ceiling T w p U))
   (G.bar b (fun n => ceiling T w q (u n))) ≤
    q.mu*dirDist (G.bar b (fun _ => U)) (G.bar b u):=by
 have vp:=T.visible_kernel w hp
 have vq:=T.visible_kernel w hq
 unfold ceiling
 refine (dirDist_mono
  (G.bar_mono b (fun _ => vp.box hU) (fun _ => vq.box hU)
   (fun _ => box_mono (T.kernel_antitone w hq qp) le_rfl)) le_rfl).trans ?_
 rw [G.dir_bar_box_right b (fun _ => vq) (fun _ => hU) hu.visible]
 refine mul_le_mul_of_nonneg_right ?_ (dirDist_nonneg ..)
 rw [tendsto_nhds_unique (lim_rank ..) tendsto_const_nhds,T.size_kernel w hq,T.mass_obj]
 rw [sub_le_iff_le_add]
 exact sup_le (by linarith only [le_posPart (w-q.mu)])
  (add_nonneg (Profile.mu_nonneg hq) (posPart_nonneg _))
private lemma bridge (G:Germ) {d b α:ℝ}
  (one:MonoHeight q) (hu:Cheap u)
  (hd:0≤d) (h:d≤b) (ha:0≤α)
  (bounds : ∀ y,q y≠0 →
   (t+α)*(y*G.θ).R≤b∧d≤(α-δ)*(y*G.θ).R):
  Bridges (fun s => trap T w (s•q) u) t δ G h
   (G.bar b (fun n => ceiling T w ((α•q).right G.θ) (u n))):=by
 intro s s' hs le hop ht
 have hq:=one.nonneg
 have l:=smul_nonneg hs hq
 have r:=smul_nonneg (hs.trans le) hq
 have aq:0≤(α•q).right G.θ:=by rw [Profile.right_nonneg]; exact smul_nonneg ha hq
 have lq:0≤(s•q).right G.θ:=by rwa [Profile.right_nonneg]
 have rq:0≤(s'•q).right G.θ:=by rwa [Profile.right_nonneg]
 unfold trap ceiling
 rw [inf_comm]
 refine G.π_inf_box h (fun _ => T.visible_kernel _ aq) (T.cheap_kernel _ l).visible
  (T.cheap_kernel _ r).visible hu.visible ?_
 suffices R:Rings G T w h ((α•q).right G.θ) ((s•q).right G.θ) ((s'•q).right G.θ) by
  simpa only [ringAt,after_right] using R .low
 apply interpolation G T w hd h aq lq rq
 intro z hz
 simp only [Profile.right_apply,Profile.smul_apply] at hz ⊢
 have ne:q (z*G.θ⁻¹)≠0:=by intro e; rw [e,mul_zero] at hz; exact lt_irrefl _ hz
 rw [one _ ne,mul_one,mul_one,mul_one]
 obtain ⟨long,short⟩:=bounds _ ne
 rw [inv_mul_cancel_right] at long short
 exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith only [ht,le]) (TimeType.R_pos _).le)
  long,short.trans (mul_le_mul_of_nonneg_right (by linarith only [hop]) (TimeType.R_pos _).le)⟩
variable {F:Level} {I:Stripe F} {x:TimeAxis}
lemma solo (hp:p.Lsc) (pf:p.AtLevel F) (bound : ∀ z,p z≤h)
  (ht:0≤t) (one:MonoHeight q) (sub:Function.support q⊆I.set)
  (hx:q x≠0) (len:I.len≤δ)
  (hU:Visible U) (hu:Cheap u) (hd:0≤D)
  (quote : ∀ (G:Germ) (α b:ℝ),0<α → α≤p (x*G.θ) →
   (t+α)*(x*G.θ).R≤b →
   b≤exp δ*((t+α)*(x*G.θ).R) →
    dirDist (G.bar b (fun _ => U)) (G.bar b u)≤b*D):
  Pay (ceiling T w p U) (∫ z,soft p δ z) (trap T w (t•q) u)
   ((t+h)*q.mu*(p.nu*exp δ*D)):=by
 have hδ:=I.len_pos.trans_le len
 let V:=closure (Function.support q)
 have m:V⊆closure I.set:=closure_mono sub
 have c:IsCompact V:=I.cell.isCompact_closure_set.of_isClosed_subset isClosed_closure m
 have vx:x∈V:=subset_closure hx
 obtain ⟨C⟩:=clockwork hp pf bound ht c vx m len
 have nn:=mul_nonneg (Profile.mu_nonneg one.nonneg) hd
 have vis:Visible (ceiling T w p U):=(T.visible_kernel _ hp.nonneg).box hU
 let err θ:=C.loss θ*(q.mu*D)
 refine Pay.raise (Pay.lower
  ((stair T w one.nonneg hu).pay ht hδ vis C.d err C.d_int C.d_cpt C.d_bound
   (C.loss_int.mul_const _) C.loss_cpt.mul_right
   (fun θ => mul_nonneg (C.loss_nn θ) nn) ?step) C.short_total) ?cost
 case cost =>
  unfold err
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right C.loss_total nn).trans_eq (by ring)
 case step =>
  intro G pos
  obtain ⟨α,b,ha,bd,e,h,hi⟩:=C.data _ pos
  have a0:=hδ.trans ha
  refine ⟨b,bd,_,bridge T w G one hu pos.le bd a0.le
   (fun y hy => (h y (subset_closure hy)).2),?_⟩
  let r:=(α•q).right G.θ
  have rn:0≤r:=by
   unfold r
   rw [Profile.right_nonneg]
   exact smul_nonneg a0.le one.nonneg
  have rp:r≤p:=by
   intro z
   change α*q (z*G.θ⁻¹)≤p z
   by_cases hz:q (z*G.θ⁻¹)=0
   · rw [hz,mul_zero]
     exact hp.nonneg _
   rw [one _ hz,mul_one]
   simpa using (h _ (subset_closure hz)).1
  refine (approach T w G hp.nonneg rn rp hU hu b).trans ?_
  refine (mul_le_mul_of_nonneg_left (quote _ _ _ a0 (h x vx).1 (h x vx).2.1 hi)
   (Profile.mu_nonneg rn)).trans_eq ?_
  unfold err r
  rw [e,Profile.mu_right,Profile.mu_smul]
  ring
end Price
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology Set Film SharedCat H
namespace Tape.K10.Far
open MeasureTheory
variable {A:Arith} [Shifts A] [H.Good A]
 {X:A.C} [Neutral X]
variable (T:Tape A) [T.Good] (w:ℝ)
variable {p q r:Profile}
namespace Price
open Real
variable {U:Cut X} {u:ℝ → Cut X}
variable {δ D η h C:ℝ} {V W:Set TimeAxis}
private def Covered (U:Cut X) (u:ℝ → Cut X) (p q:Profile)
  (δ h C:ℝ) (V:Set TimeAxis):Prop:=
 ∃ r v:Profile,0≤r ∧
  (∀ z∈V,v z=1 ∧ |r z-q z| ≤ δ) ∧
  (∀ z∉V,v z=0∧r z=0) ∧
  Pay (ceiling T w p U) (∫ z,soft p δ z) (trap T w r u) ((r.mu+h*v.mu)*C)
variable {T w}
section
omit [H.Good A]
private lemma covered_empty:Covered T w U u p q δ h C ∅ := by
 refine ⟨0,0,le_rfl,fun _ hz => hz.elim,fun _ _ => ⟨rfl,rfl⟩,?_⟩
 rw [trap_zero,Profile.mu_zero,mul_zero,add_zero,zero_mul]
 exact Pay.top
private lemma Covered.union (g:Covered T w U u p q δ h C V) (j:Covered T w U u p q δ h C W)
  (dis:Disjoint V W):Covered T w U u p q δ h C (V∪W):=by
 obtain ⟨r,v,hr,r1,r0,pr⟩:=g
 obtain ⟨s,j,hs,s1,s0,ps⟩:=j
 refine ⟨r+s,v+j,add_nonneg hr hs,?_,?_,?_⟩
 · rintro z (hz|hz)
   · obtain ⟨a,b⟩:=s0 z (dis.notMem_of_mem_left hz)
     simpa only [Profile.add_apply,a,b,add_zero] using r1 z hz
   · obtain ⟨a,b⟩:=r0 z (dis.notMem_of_mem_right hz)
     simpa only [Profile.add_apply,a,b,zero_add] using s1 z hz
 · intro z hz
   obtain ⟨a,b⟩:=r0 z (fun x => hz (.inl x))
   obtain ⟨c,d⟩:=s0 z (fun x => hz (.inr x))
   simp [a,b,c,d]
 · have eq:trap T w (r+s) u=fun n => trap T w r u n⊓trap T w s u n:=by
    have sup:r+s=r⊔s:=by
     apply Profile.ext; intro z
     rw [Profile.add_apply,Profile.sup_apply]
     by_cases hz:z∈V
     · rw [(s0 z (dis.notMem_of_mem_left hz)).2,add_zero,max_eq_left (show 0≤r z from hr z)]
     · rw [(r0 z hz).2, zero_add,max_eq_right (show 0 ≤ s z from hs z)]
    funext n
    unfold trap
    rw [sup,Profile.right_sup,T.kernel_sup,inf_box]
    all_goals rwa [Profile.right_nonneg]
   rw [eq,Profile.mu_add,Profile.mu_add]
   exact (pr.inf ps).raise (le_of_eq (by ring))
private lemma covered_partition {ι:Type*} (label:TimeAxis → ι)
  (fin:(label '' V).Finite)
  (one : ∀ i,(V∩label ⁻¹' {i}).Nonempty → Covered T w U u p q δ h C (V∩label ⁻¹' {i})):
  Covered T w U u p q δ h C V:=by
 suffices R : ∀ s:Set ι,s.Finite → Covered T w U u p q δ h C (V∩label ⁻¹' s) by
  simpa only [inter_eq_self_of_subset_left (subset_preimage_image label V)] using R _ fin
 intro s hs
 induction s,hs using Set.Finite.induction_on with
 | empty => simpa only [preimage_empty,inter_empty] using covered_empty
 | @insert i s hi _ ih =>
   rw [← singleton_union,preimage_union,inter_union_distrib_left]
   rcases (V∩label ⁻¹' {i}).eq_empty_or_nonempty with h | h
   · rwa [h,empty_union]
   · refine (one i h).union ih (Set.disjoint_left.mpr fun z x y => hi ?_)
     exact (show label z=i from x.2) ▸ (show label z∈s from y.2)
variable (q) (F:Level) (m:Mesh)
private def label (z:TimeAxis):=(m.index F z, ⌊q z/m.d⌋)
variable {q}
private lemma label_finite (hq:q.Basic):
  (label q F m '' Function.support q).Finite:=by
 obtain ⟨L,l⟩:=hq.compact
 obtain ⟨M,a⟩:=q.bounded
 refine ((m.finite_meet F L).prod (finite_Icc 0 ⌊M/m.d⌋)).subset ?_
 rintro _ ⟨z,hz,rfl⟩
 refine ⟨⟨z,m.mem_stripe F z,l z hz⟩,Int.floor_nonneg.mpr (div_nonneg (hq.nonneg z) m.pos.le),
  Int.floor_mono (div_le_div_of_nonneg_right ((le_abs_self _).trans (a z)) m.pos.le)⟩
variable {F}
private lemma label_same {x y} (e:label q F m x=label q F m y):
  |q x-q y| ≤ m.d:=by
 have k : ⌊q x/m.d⌋ = ⌊q y/m.d⌋ := congrArg Prod.snd e
 have r:=Int.floor_eq_iff.mp k
 have s:=Int.floor_eq_iff.mp (rfl : ⌊q y/m.d⌋ = _)
 rw [← div_le_one m.pos, ← abs_of_pos m.pos, ← abs_div,sub_div,abs_le]
 constructor <;> linarith only [r.1,r.2,s.1,s.2]
private lemma label_meas:Measurable (label q F m):=by
 unfold label Mesh.index
 have f:Measurable (fun x:ℝ => ⌊x⌋):=Int.floor_mono.measurable
 refine (Measurable.prodMk (f.comp (TimeType.measurable_t.div_const m.d)) ?_).prodMk
  (f.comp (q.measurable.div_const m.d))
 change Measurable (fun z => (F.resTime z).g)
 exact TimeType.measurable_g.comp F.continuous_resTime.measurable
private lemma label_indicator (hq:q.Basic) (hf:q.AtLevel F) (i:Index F×ℤ):
  let V:=Function.support q∩label q F m ⁻¹' {i}
  ∃ v:Profile,MonoHeight v∧Function.support v=V:=by
 intro V
 have mv:MeasurableSet V:=
  (measurableSet_support q.measurable).inter (label_meas m (measurableSet_singleton _))
 have ma:Measurable (V.indicator (1:TimeAxis → ℝ)):=measurable_const.indicator mv
 refine ⟨⟨V.indicator 1,⟨F,?_⟩,fun g => ma.comp (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => g) continuous_id continuous_const).measurable,?_⟩,?_,?_⟩
 · intro x y e
   have k:label q F m x=label q F m y:=by
    unfold label Mesh.index
    rw [hf e,← F.resTime_t x,← F.resTime_g x,e]
    rfl
   have m:x∈V ↔ y∈V:=by
    change q x≠0∧label _ _ _ _=_ ↔ q y≠0∧label _ _ _ _=_
    rw [hf e,k]
   by_cases hx:x∈V
   · rw [indicator_of_mem hx,indicator_of_mem (m.mp hx)]; rfl
   · rw [indicator_of_notMem hx,indicator_of_notMem (mt m.mpr hx)]
 · obtain ⟨L,l⟩:=hq.compact
   refine Profile.Tail.of_compact ⟨L,fun z hz => l z (mem_of_indicator_ne_zero hz).1⟩ ⟨1,?_⟩
   intro z
   by_cases hz:z∈V <;> simp [hz]
 · change ∀ z,(V.indicator 1 z:ℝ)≠0 → _
   exact fun z hz => indicator_of_mem (mem_of_indicator_ne_zero hz) _
 · change Function.support (V.indicator (1:TimeAxis → ℝ))=_
   simp
def Quote (p q:Profile) (U:Cut X) (u:ℝ → Cut X) (D η:ℝ):Prop:=
 ∀ (G:Germ) x,0<q x → ∀ (α b:ℝ),0<α → α≤p (x*G.θ) →
  (q x+α)*(x*G.θ).R≤b → b≤(1+η)*((q x+α)*(x*G.θ).R) →
   dirDist (G.bar b (fun _ => U)) (G.bar b u)≤b*D
end
variable (m:Mesh)
variable (T w)
private lemma covered (hp:p.Lsc) (bound : ∀ x,p x≤h) (hq:q.Basic)
  (hU:Visible U) (hu:Cheap u) (hd:0≤D) (small:exp m.d≤1+η)
  (quote:Quote p q U u D η):
  Covered T w U u p q m.d h (p.nu*exp m.d*D) (Function.support q):=by
 obtain ⟨F,pf,qf⟩:=Profile.common_level p q
 apply covered_partition (label q F m) (label_finite F m hq)
 rintro i ⟨x,hx⟩
 have ht:=lt_of_le_of_ne (show 0≤q x from hq.nonneg x) (Ne.symm hx.1)
 obtain ⟨v,one,eq⟩:=label_indicator m hq qf i
 rw [← eq] at hx ⊢
 have lab z (hz:z∈Function.support v):label q F m z=i:=by
  rw [eq] at hz
  exact hz.2
 refine ⟨q x•v,v,smul_nonneg ht.le one.nonneg,?_,?_,?_⟩
 · intro z hz
   refine ⟨one z hz,?_⟩
   rw [Profile.smul_apply,one z hz,mul_one]
   exact label_same m ((lab x hx).trans (lab z hz).symm)
 · intro z hz
   have ez:v z=0:=not_ne_iff.mp hz
   simp [ez]
 · have sub:Function.support v⊆(m.stripe i.1).set:=by
    intro z hz
    exact (m.index_eq ..).mp (congrArg Prod.fst (lab z hz))
   rw [Profile.mu_smul,← add_mul]
   apply solo T w hp pf bound ht.le one sub hx (m.stripe_len _).le hU hu hd
   intro G α b ha hap h₁ h₂
   exact quote G x ht α b ha hap h₁ (h₂.trans (mul_le_mul_of_nonneg_right small
    (mul_nonneg (add_pos ht ha).le (TimeType.R_pos _).le)))
lemma pay_exact (hp:p.Lsc) (bound : ∀ x,p x≤h) (hq:q.Basic)
  (hU:Visible U) (hu:Cheap u) (hd:0≤D) (hη:0<η)
  (quote:Quote p q U u D η):
  Pay (ceiling T w p U) p.nu (trap T w q u)
   (p.nu*D*(q.mu+h*volume.real (Function.support q))):=by
 let V:=volume.real (Function.support q)
 let price δ:=(q.mu+δ*V+h*V)*(p.nu*exp δ*D)
 rw [show p.nu*D*(q.mu+h*V)=price 0 by simp [price,mul_comm]]
 refine Pay.close (fun ε hε => ?_)
 have t:Tendsto (fun n => (Mesh.test n).d) atTop (𝓝[>] 0):=
  tendsto_nhdsWithin_iff.mpr ⟨Mesh.tendsto_test,.of_forall fun n => (Mesh.test n).pos⟩
 have high:=((integral_soft hp).comp t).eventually
  (le_mem_nhds (show p.nu-ε<p.nu from sub_lt_self _ hε))
 have cheap:=((show Continuous price by unfold price; fun_prop).tendsto' _ _ rfl |>.comp
  Mesh.tendsto_test).eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
 have small:=((continuous_exp.tendsto _).comp Mesh.tendsto_test).eventually (ge_mem_nhds
  (show exp 0<1+η by rw [exp_zero]; exact lt_add_of_pos_right _ hη))
 have close:=((Mesh.tendsto_test.mul_const V).mul_const (P2.H.mass X)).eventually (ge_mem_nhds
  (show 0*V*P2.H.mass X<ε by simpa))
 obtain ⟨n,h1,h2,h3,h4⟩:=(high.and (cheap.and (small.and close))).exists
 let m:=Mesh.test n
 obtain ⟨r,v,hr,inV,outV,hpay⟩:=covered T w m hp bound hq hU hu hd h3 quote
 have vV:v.mu=V:=by
  have eq:v.toFun=(Function.support q).indicator 1:=by
   funext z
   by_cases hz:z∈Function.support q
   · rw [indicator_of_mem hz]
     exact (inV z hz).1
   · rw [indicator_of_notMem hz]
     exact (outV z hz).1
  rw [Profile.mu,eq]
  exact integral_indicator_one (measurableSet_support q.measurable)
 have near : |r-q|.mu≤m.d*V:=by
  rw [← vV,← Profile.mu_smul]
  refine Profile.mu_mono (fun z => ?_)
  rw [Profile.abs_apply,Profile.sub_apply,Profile.smul_apply]
  by_cases hz:z∈Function.support q
  · rw [(inV z hz).1,mul_one]
    exact (inV z hz).2
  · rw [(outV z hz).1,(outV z hz).2,show q z=0 from not_ne_iff.mp hz]
    simp
 refine ⟨_,(hpay.lower h1).raise (le_trans ?_ h2),.of_forall (fun k => ?_)⟩
 · rw [vV]
   refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl)
    (mul_nonneg (mul_nonneg (Profile.nu_nonneg hp.nonneg) (exp_pos _).le) hd)
   rw [add_comm,← sub_le_iff_le_add,← Profile.mu_sub]
   exact (Profile.mu_mono (le_abs_self _)).trans near
 · unfold trap
   rw [dist_box_left]
   refine (mul_le_mul_of_nonneg_left (sub_le_self _ (size_nonneg _)) dist_nonneg).trans
    ((mul_le_mul_of_nonneg_right ?_ (mass_nonneg X)).trans h4)
   refine (T.dist_kernel_le w (by rwa [Profile.right_nonneg])
    (by rw [Profile.right_nonneg]; exact hq.nonneg)).trans ?_
   rwa [← Profile.right_sub,← Profile.right_abs,Profile.mu_right]
end Price
lemma Price.pay_test {U:Cut X} {u:ℝ → Cut X} {h D η:ℝ}
  (hp:p.Lsc) (bound : ∀ x,p x≤h) (hq:q.Basic)
  (hU:Visible U) (hu:Cheap u) (hd:0≤D) (hη:0<η)
  (quote : ∀ (G:Germ) x,0<q x → 0<p (x*G.θ) →
   ∀ b,0<b → b≤(1+η)*(q x+p (x*G.θ))*(x*G.θ).R →
    dirDist (G.bar b (fun _ => U)) (G.bar b u)≤b*D):
  Pay (box (T.kernel w p) U) p.nu
   (fun n => box (T.kernel w (q.right (low n))) (u n))
   (p.nu*D*(q.mu+h*volume.real (Function.support q))):=by
 refine Price.pay_exact T w hp bound hq hU hu hd hη ?_
 intro G x hx α b ha hap lo hi
 have r:=TimeType.R_pos (x*G.θ)
 refine quote G x hx (ha.trans_le hap) b ((mul_pos (add_pos hx ha) r).trans_le lo)
  (hi.trans ?_)
 rw [← mul_assoc]
 gcongr
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology Set Film SharedCat H
namespace Tape.K10.Far
open MeasureTheory
variable {A:Arith} [Shifts A] [H.Good A]
 {X:A.C} [Neutral X]
variable (G:Germ) (T:Tape A) [T.Good] (w:ℝ)
variable {p q r:Profile}
lemma Germ.fuse {b} (hb:0≤b) (hp:0≤p) (hq:0≤q) (hr:0≤r)
  (cond : ∀ x,0<r x → b≤(p x+q (x*G.θ⁻¹)-r x)*x.R):
  G.bar b (fun n => T.kernel w p⊓T.kernel w (q.right (low n))) ≤
   G.bar b (fun _ => T.kernel w r):=by
 exact Song.fuse G T w hb hp hq hr cond
lemma Germ.fuse_low {b} (hb:0≤b) (hp:0≤p) (hq:0≤q) (hr:0≤r)
  (cond : ∀ x,0<r x → b≤(p (x*G.θ)+q x-r x)*(x*G.θ).R):
  G.bar b (fun n => T.kernel w p⊓T.kernel w (q.right (low n))) ≤
   G.bar b (fun n => T.kernel w (r.right (low n))):=by
 exact Song.fuse_low G T w hb hp hq hr cond
lemma pay_test {U:Cut X} {u:ℝ → Cut X} {h D η:ℝ}
  (hp:p.Lsc) (bound : ∀ x,p x≤h) (hq:q.Basic)
  (hU:Visible U) (hu:Cheap u) (hd:0≤D) (hη:0<η)
  (quote : ∀ (G:Germ) x,0<q x → 0<p (x*G.θ) →
   ∀ b,0<b → b≤(1+η)*(q x+p (x*G.θ))*(x*G.θ).R →
    dirDist (G.bar b (fun _ => U)) (G.bar b u)≤b*D):
  Pay (box (T.kernel w p) U) p.nu
   (fun n => box (T.kernel w (q.right (low n))) (u n))
   (p.nu*D*(q.mu+h*volume.real (Function.support q))):=by
 exact Price.pay_test T w hp bound hq hU hu hd hη quote
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open H SharedCat
variable {A:Arith}
variable [Shifts A] {X Y:A.C}
abbrev lo (f:TimeAxis → Cut X) (y:TimeAxis):ℝ → Cut X:=
 fun n => f (y*low n)
omit [Shifts A] in
lemma lo_def (f:TimeAxis → Cut X) (y:TimeAxis):
  lo f y=fun n => f (y*low n):=rfl
omit [Shifts A] in
lemma visible_of_cheap {f:TimeAxis → Cut X} (h : ∀ y,Cheap (lo f y)) (z):
  Visible (f z):=by
 simpa [lo] using (h (z*(low 0)⁻¹)).visible 0
variable [Neutral X] [Neutral Y] {f g:TimeAxis → Cut X}
def Match (f:TimeAxis → Cut X):=
 ∀ ε>0, ∃ δ>0, ∀ (G:Germ) (z:TimeAxis), ∀ b>0,b/z.R≤δ →
  dist (G.bar b (fun _ => f z)) (G.bar b (lo f (z*G.θ⁻¹)))≤b*ε
structure Act (f:TimeAxis → Cut X):Prop where
 continuous:Continuous f
 cheap : ∀ y,Cheap (lo f y)
 match':Match f
namespace Act
lemma visible (hf:Act f) : ∀ z,Visible (f z):=visible_of_cheap hf.cheap
lemma move (hf:Act f) (u:TimeAxis):Act (fun z => f (u*z)) where
 continuous:=hf.continuous.comp (continuous_const.mul continuous_id)
 cheap y:=by simpa only [lo_def, ← mul_assoc] using hf.cheap (u*y)
 match' ε he:=by
  obtain ⟨δ,hδ,h⟩:=hf.match' ε he
  refine ⟨_,mul_pos hδ u.R_pos,fun G z b hb hle => ?_⟩
  simpa only [lo_def, ← mul_assoc] using h G (u*z) b hb (by
   rw [TimeType.mul_R,mul_comm, ← div_div]
   exact (div_le_iff₀ u.R_pos).mpr hle)
lemma clear {s:Cut X} (hs:Clear s):Act (fun _ => s) where
 continuous:=continuous_const
 cheap _ := .const hs
 match' ε he:=⟨1,one_pos,fun G z b hb _ => by simpa [lo] using (mul_pos hb he).le⟩
lemma top:Act (fun _ => (⊤:Cut X)):=clear (clear_top _)
lemma bot:Act (fun _ => (⊥:Cut X)):=clear (clear_bot _)
variable [H.Good A]
lemma inf (hf:Act f) (hg:Act g):Act (fun z => f z⊓g z) where
 continuous:=hf.continuous.inf hg.continuous
 cheap y:=(hf.cheap y).inf (hg.cheap y)
 match' ε he:=by
  obtain ⟨δ,hδ,h⟩:=hf.match' _ (half_pos he)
  obtain ⟨η,hη,h'⟩:=hg.match' _ (half_pos he)
  refine ⟨_,lt_min hδ hη,fun G z b hb hle => ?_⟩
  obtain ⟨h1,h2⟩:=le_min_iff.mp hle
  rw [G.bar_const_inf hb.le (hf.visible z) (hg.visible z),
   G.bar_cheap_inf hb.le (hf.cheap _) (hg.cheap _), ← add_halves ε,mul_add]
  exact (dist_inf_le_add ..).trans (add_le_add (h _ _ _ hb h1) (h' _ _ _ hb h2))
lemma sup (hf:Act f) (hg:Act g):Act (fun z => f z⊔g z) where
 continuous:=hf.continuous.sup hg.continuous
 cheap y:=(hf.cheap y).sup (hg.cheap y)
 match' ε he:=by
  obtain ⟨δ,hδ,h⟩:=hf.match' _ (half_pos he)
  obtain ⟨η,hη,h'⟩:=hg.match' _ (half_pos he)
  refine ⟨_,lt_min hδ hη,fun G z b hb hle => ?_⟩
  obtain ⟨h1,h2⟩:=le_min_iff.mp hle
  rw [G.bar_const_sup hb.le (hf.visible z) (hg.visible z),
   G.bar_cheap_sup hb.le (hf.cheap _) (hg.cheap _), ← add_halves ε,mul_add]
  exact (dist_sup_le_add ..).trans (add_le_add (h _ _ _ hb h1) (h' _ _ _ hb h2))
open Limits
omit [H.Good A] in
lemma morphism (φ:Cut X → Cut Y) (hf : ∀ z,Visible (f z))
  (h : ∀ (G:Germ) (b:ℝ) {u v:ℝ → Cut X},(∀ n,Visible (u n)) →
   (∀ n,Visible (v n)) →
   dirDist (G.bar b (fun n => φ (u n))) (G.bar b (fun n => φ (v n))) =
    dirDist (G.bar b u) (G.bar b v)):
  Match (fun z => φ (f z)) ↔ Match f:=by
 have e (G:Germ) (b z y):
   dist (G.bar b (fun _ => φ (f z))) (G.bar b (lo (fun u => φ (f u)) y)) =
    dist (G.bar b (fun _ => f z)) (G.bar b (lo f y)):=by
  rw [dist_eq_dirDist_add,dist_eq_dirDist_add]
  exact congrArg₂ _ (h _ _ (fun _ => hf _) (fun _ => hf _)) (h _ _ (fun _ => hf _) (fun _ => hf _))
 simp only [Match,e]
lemma matched_push (i:X ⟶ Y) [Mono i] (hf : ∀ z,Visible (f z)):
  Match (fun z => pushCut i (f z)) ↔ Match f:=
 morphism (pushCut i) hf (fun G b => G.dir_bar_push b i (saturated_image i))
lemma matched_pull (p:Y ⟶ X) [Epi p] (hf : ∀ z,Visible (f z)):
  Match (fun z => pullCut p (f z)) ↔ Match f:=
 morphism (pullCut p) hf (fun G b => G.dir_bar_pull b p)
lemma push (hf:Act f) (p:X ⟶ Y):Act (fun z => pushCut p (f z)) where
 continuous:=(continuous_pushCut p).comp hf.continuous
 cheap y:=(hf.cheap y).push p
 match':=by
  let a:=factorThruImage p
  have e:a ≫ image.ι p=p:=image.fac p
  rw [← e]
  simp only [pushCut_comp]
  have ra (z):=(hf.visible z).push a
  rw [matched_push _ ra, ← matched_pull a ra]
  simp only [pullCut_pushCut]
  exact ((clear ((clear_bot _).pull a)).sup hf).match'
lemma pull (hf:Act f) (p:Y ⟶ X):Act (fun z => pullCut p (f z)) where
 continuous:=(continuous_pullCut p).comp hf.continuous
 cheap y:=(hf.cheap y).pull p
 match':=by
  let a:=image.ι p
  have e:factorThruImage p ≫ a=p:=image.fac p
  rw [← e]
  simp only [pullCut_comp]
  have ra (z):=(hf.visible z).pull a
  rw [matched_pull _ ra, ← matched_push a ra]
  simp only [pushCut_pullCut]
  exact ((clear ((clear_top _).push a)).inf hf).match'
private lemma rank_match (hf:Act f) (G:Germ) (z:TimeAxis):
  size (f z)=meanRank G.ω (lo f (z*G.θ⁻¹)):=by
 rw [← dist_le_zero]
 refine le_of_forall_pos_le_add fun ε he => ?_
 obtain ⟨δ,hδ,h⟩:=hf.match' ε he
 have hb:=mul_pos hδ z.R_pos
 have g:=(dist_size_le ..).trans (h G z _ hb (mul_div_cancel_right₀ _ z.R_pos.ne').le)
 rw [G.size_bar hb.le (fun _ => hf.visible z) tendsto_const_nhds,
  G.size_bar hb.le (hf.cheap _).visible (lim_rank ..),
  Real.dist_eq, ← mul_sub,abs_mul,abs_of_pos hb] at g
 rw [Real.dist_eq,zero_add]
 exact le_of_mul_le_mul_left g hb
lemma rank (hf:Act f) (z):size (f z)=size (f 1):=by
 have h y:size (f y)=meanRank (Ultrafilter.of atTop) (lo f 1):=by
  obtain ⟨G,hG,hω⟩:=exists_germ y _ (Ultrafilter.of_le _)
  simpa [hG,hω] using hf.rank_match G y
 exact (h z).trans (h 1).symm
lemma dir (hf:Act f) (hg:Act g) (z):
  dirDist (f z) (g z)=dirDist (f 1) (g 1):=by
 rw [dirDist,dirDist,hf.rank z,(hf.inf hg).rank z]
lemma isometry (hf:Act f) (hg:Act g) (z):dist (f z) (g z)=dist (f 1) (g 1):=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add,hf.dir hg z,hg.dir hf z]
end Act
lemma shrink (x:ℝ) {ε:ℝ} (he:0<ε) : ∃ d>0,d*x≤ε:=by
 rcases le_or_gt x 0 with hx | hx
 · exact ⟨1,one_pos,by simpa using hx.trans he.le⟩
 · exact ⟨_,div_pos he hx,(div_mul_cancel₀ _ hx.ne').le⟩
variable [H.Good A]
namespace Germ
variable (G:Germ) {u v:ℝ → Cut X} {s t:ℝ → Cut Y}
lemma dir_pair (b)
  (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n))
  (hs : ∀ n,Visible (s n)) (ht : ∀ n,Visible (t n)):
  dirDist (G.bar b (fun n => box (u n) (s n))) (G.bar b (fun n => box (v n) (t n))) ≤
   dirDist (G.bar b u) (G.bar b v)*P2.H.mass Y+P2.H.mass X*dirDist (G.bar b s) (G.bar b t):=by
 refine (dirDist_triangle ..).trans (add_le_add (G.dir_bar_box_left_le _ hu hv hs) ?_)
 rw [G.dir_bar_box_right _ hv hs ht]
 exact mul_le_mul_of_nonneg_right (sub_le_self _ (meanRank_nonneg ..)) (dirDist_nonneg ..)
lemma dist_pair (b)
  (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n))
  (hs : ∀ n,Visible (s n)) (ht : ∀ n,Visible (t n)):
  dist (G.bar b (fun n => box (u n) (s n))) (G.bar b (fun n => box (v n) (t n))) ≤
   dist (G.bar b u) (G.bar b v)*P2.H.mass Y+P2.H.mass X*dist (G.bar b s) (G.bar b t):=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add,dist_eq_dirDist_add,add_mul,mul_add, add_add_add_comm]

 exact add_le_add (G.dir_pair _ hu hv hs ht) (G.dir_pair _ hv hu ht hs)
end Germ
namespace Act
lemma pair (hf:Act f) {g:TimeAxis → Cut Y} (hg:Act g):
  Act (fun z => box (f z) (g z)) where
 continuous:=continuous_iff_continuousAt.mpr (fun z =>
  box_tendsto (hf.continuous.tendsto z) (hg.continuous.tendsto z))
 cheap y:=(hf.cheap y).box (hg.cheap y)
 match' ε he:=by
  obtain ⟨d,hd,hle⟩:=shrink (P2.H.mass Y+P2.H.mass X) he
  obtain ⟨δ,hδ,h⟩:=hf.match' d hd
  obtain ⟨η,hη,h'⟩:=hg.match' d hd
  refine ⟨_,lt_min hδ hη,fun G z b hb hb' => ?_⟩
  obtain ⟨h1,h2⟩:=le_min_iff.mp hb'
  refine (G.dist_pair _ (fun _ => hf.visible z) (hf.cheap (z*G.θ⁻¹)).visible
   (fun _ => hg.visible z) (hg.cheap (z*G.θ⁻¹)).visible).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (h _ _ _ hb h1) (mass_nonneg _))
   (mul_le_mul_of_nonneg_left (h' _ _ _ hb h2) (mass_nonneg _))) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hle hb.le)
  exact le_of_eq (by ring)
lemma tensor {g:TimeAxis → Cut Y} (hf:Act f) (hg:Act g):
  Act (fun z => (BSD.P2.H.tensorCut (f z) (g z))):=by
 have h:=(hf.pair (bot (X:=Y))).inf (bot.pair hg)
 simpa only [box_bot,bot_box, ← tensorCut_eq_inf] using h
lemma unwrap (cheap : ∀ y,Cheap (lo f y))
  (approx : ∀ ε>0, ∃ Y:A.C, ∃ _:Neutral Y,
   ∃ (u:TimeAxis → Cut Y) (m:ℝ) (g:TimeAxis → Cut (Y ⊗ X)),
   Act u ∧ 0 < m ∧ (∀ z, P2.H.mass Y - size (u z) = m) ∧ Act g ∧
   ∀ z, dist (box (u z) (f z)) (g z) ≤ m * ε) :
  Act f where
 cheap:=cheap
 continuous:=by
  refine continuous_iff_continuousAt.mpr fun z => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨Y,_,u,m,g,hu,hm,sz,hg,h⟩:=approx (ε/3) (by positivity)
  have c:Continuous (fun y => dist (box (u y) (f z)) (g y)):=by
   have:=hu.continuous
   have:=hg.continuous
   unfold box
   exact ((box_continuous (X := Y) (Y := X)).comp (hu.continuous.prodMk (continuous_const (y := f z)))).dist hg.continuous
  have hz : dist (box (u z) (f z)) (g z) < m * (ε - ε/3) :=
   (h _).trans_lt (mul_lt_mul_of_pos_left (by linarith) hm)
  filter_upwards [(c.tendsto z).eventually_lt_const hz] with y hy
  rw [dist_comm] at hy
  rw [← mul_lt_mul_iff_right₀ hm, ← sz y, ← dist_box_right,sz]
  exact (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt (h _) hy).trans_le
   (le_of_eq (by ring)))
 match' ε he:=by
  obtain ⟨Y,_,u,m,g,hu,hm,sz,hg,h⟩:=approx (ε/4) (by positivity)
  have vf:=visible_of_cheap cheap
  have ep : 0 < m * (ε/4) := by positivity
  obtain ⟨d,hd,hd'⟩:=shrink (P2.H.mass X) ep
  obtain ⟨δ,hδ,h₁⟩:=hg.match' _ ep
  obtain ⟨η,hη,h₂⟩:=hu.match' d hd
  refine ⟨_,lt_min hδ hη,fun G z b hb hle => ?_⟩
  obtain ⟨hb₁,hb₂⟩:=le_min_iff.mp hle
  apply le_of_mul_le_mul_left _ hm
  have e:meanRank G.ω (fun _ => u z)=size (u z):=
   tendsto_nhds_unique (lim_rank ..) tendsto_const_nhds
  let y:=z*G.θ⁻¹
  rw [dist_eq_dirDist_add,mul_add]
  have e₁:=G.dir_bar_box_right b (fun _ => hu.visible z)
   (fun _ => vf z) (cheap y).visible
  have e₂:=G.dir_bar_box_right b (fun _ => hu.visible z)
   (cheap y).visible (fun _ => vf z)
  rw [e,sz] at e₁ e₂
  rw [← e₁, ← e₂, ← dist_eq_dirDist_add]
  have a:=G.dist_bar_le hb.le (fun _ => (hu.visible z).box (vf z))
   (fun _ => hg.visible z) (fun _ => h z)
  have c:=G.dist_bar_le hb.le (fun n => ((hu.cheap y).visible n).box ((cheap y).visible n))
   (hg.cheap y).visible (fun _ => h _)
  have l:=G.dist_pair b (fun _ => hu.visible z) (hu.cheap y).visible (cheap y).visible (cheap y).visible
  rw [dist_self,mul_zero,add_zero] at l
  have l:=l.trans (mul_le_mul_of_nonneg_right (h₂ _ _ _ hb hb₂) (mass_nonneg _))
  rw [dist_comm] at c l
  rw [mul_assoc] at l
  have l:=l.trans (mul_le_mul_of_nonneg_left hd' hb.le)
  have l:=(dist_triangle ..).trans (add_le_add c l)
  have l:=(dist_triangle ..).trans (add_le_add (h₁ _ _ _ hb hb₁) l)
  exact (dist_triangle ..).trans ((add_le_add a l).trans (le_of_eq (by ring)))
lemma close (h : ∀ ε>0, ∃ g,Act g ∧ ∀ z,dist (f z) (g z)≤ε):Act f:=by
 apply unwrap
 · intro y
   refine Cheap.close fun ε he => ?_
   obtain ⟨_,hg,h⟩:=h ε he
   exact ⟨_,hg.cheap y,fun _ => h _⟩
 · intro ε he
   obtain ⟨_,hg,h⟩:=h ε he
   refine ⟨𝟙_ A.C,inferInstance,_,1,_,bot,one_pos,by simp,bot.pair hg,fun z => ?_⟩
   rw [dist_box_right]
   simpa using h z
lemma closed:IsClosed {f:TimeAxis → Cut X | Act f}:=by
 rw [← closure_subset_iff_isClosed]
 intro f hf
 refine close fun ε he => ?_
 obtain ⟨g,hg,hd⟩:=mem_closure_iff.mp hf {g | dist (f 1) (g 1)<ε}
  (isOpen_lt (by fun_prop) continuous_const) (by simpa)
 refine ⟨g,hd,fun z => ?_⟩
 have e:dist (f z) (g z)=dist (f 1) (g 1):=
  closure_minimal
   (show {u | Act u}⊆{u:TimeAxis → Cut X | dist (u z) (g z)=dist (u 1) (g 1)}
    from fun _ hu => Act.isometry hu hd z)
   (isClosed_eq (by fun_prop) (by fun_prop)) hf
 exact e.le.trans (le_of_lt hg)
end Act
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
open H SharedCat
variable {A:Arith}
open MeasureTheory
private lemma trim {p:Profile} (hp:0≤p) {ε:ℝ} (he:0<ε):
  ∃ δ>0, ∃ r:Profile,0≤r∧r≤p∧p.mu-r.mu≤ε ∧
   ∀ x,0<r x → δ≤(p x-r x)*x.R:=by
 obtain ⟨d,_,hd,hd0⟩:=exists_seq_strictAnti_tendsto (0:ℝ)
 let f n (x:TimeAxis):=max 0 (p x-d n/x.R)
 have nn n x:0≤f n x:=le_max_left ..
 have le n x:f n x≤p x:=
  max_le (hp _) (sub_le_self _ (div_nonneg (hd n).le x.R_pos.le))
 obtain ⟨F,hF⟩:=p.level
 let r (n):Profile:=
  { toFun:=f n
    level':=⟨F,fun {x y} e => by
     have eq:x.R=y.R:=by simpa using congrArg TimeType.R e
     simp only [f,hF e,eq]⟩
    meas:=fun g => measurable_const.max ((p.meas g).sub (measurable_const.div
     (show Measurable Real.exp from by fun_prop)))
    tail:=p.tail.mono (fun x => by rw [abs_of_nonneg (nn ..)]; exact (le n x).trans (le_abs_self _)) }
 have h:Tendsto (fun n => (r n).mu) atTop (𝓝 p.mu):=by
  refine tendsto_integral_of_dominated_convergence p (fun n => (r n).measurable.aestronglyMeasurable)
   p.integrable (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (nn ..)]
    exact le n x
  · simpa only [zero_div,sub_zero,max_eq_right (show 0≤p x from hp _)] using
     (tendsto_const_nhds (x:=(0:ℝ))).max ((hd0.div_const x.R).const_sub (p x))
 obtain ⟨n,hn⟩:=(h.eventually_const_le (sub_lt_self p.mu he)).exists
 refine ⟨d n,hd n,r n,nn n,le n,sub_le_comm.mp hn,fun x hx => ?_⟩
 have e:r n x=p x-d n/x.R:=(max_choice ..).resolve_left hx.ne'
 rw [e,sub_sub_cancel,div_mul_cancel₀ _ x.R_ne_zero]
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good] (w:ℝ)
lemma collision {p q:Profile} (hp:0≤p) (hq:0≤q) {ε:ℝ} (he:0<ε):
  ∃ δ>0, ∀ (G:Germ) (z:TimeAxis), ∀ b>0,b/z.R≤δ →
   dirDist
    (G.bar b (fun n => T.kernel w (p.right z) ⊓
     T.kernel w (q.right (z*G.θ⁻¹*low n))))
    (G.bar b (fun _ => T.kernel w ((p+q).right z)))≤b*ε:=by
 have hpq:=add_nonneg hp hq
 obtain ⟨δ,hδ,r,hr,le,hμ,h⟩:=trim hpq he
 refine ⟨δ,hδ,fun G z b hb hle => ?_⟩
 have rz:=(r.right_nonneg z).mpr hr
 have cz:=((p+q).right_nonneg z).mpr hpq
 have d:=G.dir_bar_const hb.le (T.visible_kernel w rz) (T.visible_kernel w cz)
 apply le_trans (dirDist_mono _ le_rfl) (d.le.trans ?_)
 · simp only [← Profile.right_right]
   apply G.fuse T w hb.le ((p.right_nonneg _).mpr hp)
    ((Profile.right_nonneg _ _).mpr ((q.right_nonneg _).mpr hq)) rz
   intro x hx
   simp only [Profile.right_apply]
   rw [inv_inv,inv_mul_cancel_right]
   rw [← div_le_div_iff_of_pos_right z.R_pos,mul_div_assoc]
   simpa only [TimeType.mul_R,TimeType.inv_R,div_eq_mul_inv,Profile.add_apply]
    using hle.trans (h (x*z⁻¹) hx)
 · refine mul_le_mul_of_nonneg_left ((T.dirDist_kernel_le _ rz cz).trans ?_) hb.le
   rw [posPart_of_nonneg (sub_nonneg.mpr ((Profile.right_le_right ..).mpr le)),
    Profile.mu_sub,Profile.mu_right,Profile.mu_right]
   exact hμ
open scoped Profile.MassTopology in
lemma Act.kernel {p:Profile} (hp:0≤p):Act (fun z => T.kernel w (p.right z)) where
 continuous:=by
  have nn z:=(p.right_nonneg z).mpr hp
  refine continuous_iff_continuousAt.mpr fun z => T.tendsto_kernel w (nn z) (.of_forall nn) ?_
  simpa only [Profile.dist_mass] using
   tendsto_iff_dist_tendsto_zero.mp (p.track_continuous.tendsto z)
 cheap y:=by
  simp only [lo_def, ← Profile.right_right]
  exact T.cheap_kernel w ((p.right_nonneg _).mpr hp)
 match' ε he:=by
  have nn z:=(p.right_nonneg z).mpr hp
  obtain ⟨δ,hδ,h⟩:=collision T w le_rfl hp (half_pos he)
  refine ⟨δ,hδ,fun G z b hb hle => ?_⟩
  specialize h G z b hb hle
  simp only [zero_add,Profile.right_zero,kernel_zero,top_inf_eq] at h
  have s (y:ℝ → TimeAxis):size (G.bar b (fun n => T.kernel w (p.right (y n)))) =
    b*(w-p.mu)⁺ := by
   apply G.size_bar hb.le (fun _ => T.visible_kernel _ (nn _))
   simp_rw [T.size_kernel w (nn _),Profile.mu_right]
   exact tendsto_const_nhds
  rw [dist_eq_dirDist_add, ← add_halves ε,mul_add]
  refine add_le_add ?_ h
  refine le_trans (le_of_eq ?_) h
  rw [dirDist,dirDist,inf_comm,lo_def,s,s]
variable {X Y:A.C} [Neutral X] [Neutral Y]
structure Fuse (M:Cut X) (f:TimeAxis → Cut X) (C:Cut X):Prop where
 mask:Visible M
 act:Act f
 target:Visible C
 bound : ∀ (G:Germ),G.θ=1 → ∀ ε>0, ∀ᶠ b in 𝓝[>] (0:ℝ),
  dirDist (G.bar b (fun n => M⊓f (low n))) (G.bar b (fun _ => C))≤b*ε
lemma Fuse.kernel {p q:Profile} (hp:0≤p) (hq:0≤q):
  Fuse (T.kernel w p) (fun z => T.kernel w (q.right z)) (T.kernel w (p+q)) where
 mask:=T.visible_kernel w hp
 act:=Act.kernel T w hq
 target:=T.visible_kernel w (add_nonneg hp hq)
 bound G hG ε he:=by
  obtain ⟨δ,hδ,h⟩:=collision T w hp hq he
  filter_upwards [Ioc_mem_nhdsGT hδ] with b hb
  simpa only [Profile.right_one,hG,inv_one,one_mul] using
   h G 1 b hb.1 (by simpa using hb.2)
variable {f:TimeAxis → Cut X}
omit [H.Good A] in
lemma Act.blank (hf:Act f):Fuse ⊤ f (f 1) where
 mask:=visible_top _
 act:=hf
 target:=hf.visible 1
 bound G hG ε he:=by
  obtain ⟨δ,hδ,h⟩:=hf.match' ε he
  filter_upwards [Ioc_mem_nhdsGT hδ] with b hb
  simp only [top_inf_eq]
  apply (dirDist_le_dist ..).trans
  rw [dist_comm]; simpa [lo_def,hG] using h G 1 b hb.1 (by simpa using hb.2)
lemma Fuse.transfer {M C:Cut X} {N D:Cut Y} {g:TimeAxis → Cut Y}
  (hf:Fuse M f C) (hg:Fuse N g D) {Z:Cut (X ⊗ Y)} (hZ:Clear Z):
  dirDist (Z⊓((BSD.P2.H.tensorCut M N))) (box C D)≤dirDist Z (box (f 1) (g 1)):=by
 apply le_of_forall_pos_le_add
 intro ε he
 obtain ⟨G,hG,_⟩:=exists_germ 1 _ (Ultrafilter.of_le _)
 obtain ⟨d,hd,hd'⟩:=shrink (P2.H.mass Y+P2.H.mass X) he
 obtain ⟨b,hf',hg',hb⟩:=((hf.bound G hG d hd).and ((hg.bound G hG d hd).and
  (eventually_mem_nhdsWithin))).exists
 change 0<b at hb
 have v:=hZ.1.visible.inf (hf.mask.tensor hg.mask)
 apply le_of_mul_le_mul_left _ hb
 rw [← G.dir_bar_const hb.le v (hf.target.box hg.target),mul_add]
 have x n:=hf.mask.inf (hf.act.visible (low n))
 have y n:=hg.mask.inf (hg.act.visible (low n))
 refine (dirDist_triangle ..).trans (add_le_add ?_
  ((G.dir_pair b x (fun _ => hf.target) y (fun _ => hg.target)).trans ?_))
 · refine G.dir_bar_le hb.le (fun _ => v) (fun n => (x n).box (y n)) (fun n => ?_)
   rw [inf_comm]
   exact (dirDist_mono le_rfl (box_mask ..)).trans ((dirDist_inf_left_le ..).trans
    ((Act.clear hZ).dir (hf.act.pair hg.act) (low n)).le)
 · refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hf' (mass_nonneg _))
    (mul_le_mul_of_nonneg_left hg' (mass_nonneg _))) ?_
   convert mul_le_mul_of_nonneg_left hd' hb.le using 1
   ring
lemma Act.transfer (hf:Act f) {Z:Cut (T.obj w ⊗ X)} (hZ:Clear Z)
  {m p : Profile} (hm : 0 ≤ m) (hp : 0 ≤ p) (z) :
  dirDist (Z⊓cylL (T.kernel w m) X) (box (T.kernel w (m+p)) (f z)) ≤
   dirDist Z (box (T.kernel w p) (f z)):=by
 simpa only [Profile.right_one,mul_one,cylL] using (Fuse.kernel T w hm hp).transfer (hf.move z).blank hZ
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable [Shifts A] {X:A.C} [Neutral X] {f:TimeAxis → Cut X}
structure Target (X:A.C) [Neutral X] where
 f:TimeAxis → Cut X
 act:Act f
structure Safe (f:TimeAxis → Cut X) (p:Profile) (e:ℝ) (F:Level) (h:ℝ):Prop where
 pos:0<h
 height : ∃ c,0<c∧c<h ∧ ∀ x,p x≤c
 test (G:Germ) (z y x:TimeAxis):0<p x → CloseTime F h (x*y*G.θ) z →
  ∀ b>0,b≤8*h*z.R →
  dist (G.bar b (fun _ => f z)) (G.bar b (lo f y))≤b*e
def Margin (f:TimeAxis → Cut X) (p:Profile) (e:ℝ):=
 ∃ F h,Safe f p e F h
end Far
end K10
end Tape
section
open CurveBSD.BSD.P2.Tape
open CurveBSD.BSD.P2.Tape.K10
open CurveBSD.BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable [Shifts A] {X:A.C} [Neutral X] {f:TimeAxis → Cut X}
lemma CloseTime.right {F:Level} {x y:TimeAxis} {δ} (h:CloseTime F δ x y) (z:TimeAxis):
  CloseTime F δ (x*z) (y*z):=by
 simpa using h.mul (CloseTime.refl (x:=z) le_rfl)
end
namespace Tape
namespace K10
namespace Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable [Shifts A] {X:A.C} [Neutral X] {f:TimeAxis → Cut X}
section
variable [H.Good A] {F:Level} {e:ℝ}
private lemma skin (hf:Act f) (he:0<e) {s:ℝ} (hs:0<s)
  (near : ∀ u,CloseTime F s 1 u → dist (f 1) (f u)≤e/2):
  ∃ d>0, ∀ p:Profile,p.Within F 1 d → Margin f p e:=by
 obtain ⟨δ,hδ,h⟩:=hf.match' _ (half_pos he)
 let d:=min (s/3) (δ/16)
 have hd:0<d:=by unfold d; positivity
 refine ⟨d,hd,fun p hp => ⟨F,2*d,by positivity,⟨d,hd,by linarith only [hd],hp.height⟩,
  fun G z y x hx hz b hb hle => ?_⟩⟩
 have le:b/z.R≤δ:=
  ((div_le_iff₀ z.R_pos).mpr hle).trans (by linarith only [show d≤δ/16 from min_le_right ..])
 rw [← add_halves e,mul_add]
 refine (dist_triangle ..).trans (add_le_add (h _ _ _ hb le)
  (G.dist_bar_le hb.le (hf.cheap _).visible (hf.cheap _).visible fun n => ?_))
 let u:=(z*G.θ⁻¹)*y⁻¹
 have c:CloseTime F (2*d) x u:=by
  simpa using ((hz.right G.θ⁻¹).right y⁻¹)
 have x1:CloseTime F d x 1:=⟨hp.radius x hx.ne',hp.colour x hx.ne'⟩
 have l:=near u ((x1.symm.trans c).mono le_rfl
  (by linarith only [show d ≤ s/3 from min_le_left ..]))
 have a:=hf.isometry (hf.move u) (y*low n)
 rw [mul_one, ← mul_assoc,show u*y=_ from inv_mul_cancel_right ..] at a
 rw [dist_comm]
 exact a.le.trans l
lemma Act.thin (hf:Act f) (he:0<e):
  ∃ F:Level, ∃ d>0, ∀ p:Profile,p.Within F 1 d → Margin f p e:=by
 obtain ⟨F,s,hs,h⟩:=CloseTime.exists_subset
  ((hf.continuous.tendsto 1) (Metric.ball_mem_nhds _ (half_pos he)))
 exact ⟨F,skin hf he hs fun u hu => (dist_comm ..).trans_le (le_of_lt (h hu))⟩
lemma Act.thin_level (hf:Act f) (lev:Function.FactorsThrough f F.resTime)
  (he:0<e):
  ∃ d>0, ∀ p:Profile,p.Within F 1 d → Margin f p e:=by
 obtain ⟨_,s,hs,h⟩:=CloseTime.exists_subset
  ((hf.continuous.tendsto 1) (Metric.ball_mem_nhds _ (half_pos he)))
 refine skin hf he hs (fun u hu => ?_)
 let v:TimeAxis:=⟨u.t,1⟩
 have eq:f u=f v:=lev (TimeType.ext rfl hu.color.symm)
 rw [eq,dist_comm]
 exact le_of_lt (h (show CloseTime _ _ 1 v from ⟨hu.time,rfl⟩))
end
private lemma height (p:Profile) : ∃ c,0<c ∧ ∀ x,p x≤c:=by
 obtain ⟨B,hB⟩:=p.bounded
 exact ⟨max B 1,lt_max_of_lt_right one_pos,
  fun x => (le_abs_self _).trans ((hB x).trans (le_max_left B 1))⟩
lemma Margin.clear (x:Cut X) (p:Profile):Margin (fun _ => x) p 0:=by
 obtain ⟨c,hp,h⟩:=height p
 exact ⟨Classical.ofNonempty,c+1,by positivity,⟨c,hp,by simp,h⟩,by simp [lo_def]⟩
structure Test (X:A.C) [Neutral X] where
 target:Target X
 p:Profile
 basic:p.Basic
 e:ℝ
 price:0≤e
 margin:Margin target.f p e
def prior {p:Profile} (hp:p.Basic):Test X:=
 ⟨⟨_,Act.bot⟩,p,hp,0,le_rfl,Margin.clear _ _⟩
namespace Test
variable (t:Test X) (T:Tape A) (w:ℝ)
def rect (y:TimeAxis):=
 box (T.kernel w (t.p.right y)) (t.target.f y)
def b:=t.p.mu
lemma b_nn:0≤t.b:=Profile.mu_nonneg t.basic.nonneg
def loss:=t.b*t.e
lemma loss_nn:0≤t.loss:=mul_nonneg t.b_nn t.price
open scoped Classical in
def radius:=if ∀ z,t.target.f z=⊥ then 0 else t.b
lemma rad:0≤t.radius∧t.radius≤t.b:=by
 unfold radius
 split <;> simp [b_nn]
def charge (z:TimeAxis):Cut X×ℝ≥0:=⟨t.target.f z,t.b,t.b_nn⟩
lemma rect_act [H.Good A] [T.Good]:Act (t.rect T w):=
 (Act.kernel T w t.basic.nonneg).pair t.target.act
end Test
variable (T:Tape A) (w:ℝ)
inductive Solution:List (Test X) → Cut (T.obj w ⊗ X) → Prop
 | nil:Solution [] ⊤
 | cons (t:Test X) (y:TimeAxis) {ts} {U} (h:Solution ts U):
   Solution (t :: ts) (t.rect T w y⊓U)
variable {T w} {U V:Cut (T.obj w ⊗ X)} {ts us:List (Test X)}
lemma solution_append:Solution T w (ts ++ us) U ↔
  ∃ V W,Solution T w ts V∧Solution T w us W∧U=V⊓W:=by
 induction ts generalizing U with
 | nil =>
   refine ⟨fun h => ⟨_,_,.nil,h,by simp⟩, ?_⟩
   rintro ⟨_,_,⟨⟩,h,rfl⟩
   simpa
 | cons t ts ih =>
   constructor
   · rintro k; cases k; rename_i y _ h
     obtain ⟨_,_,v,w,rfl⟩:=ih.mp h
     exact ⟨_,_,.cons _ y v,w,(inf_assoc ..).symm⟩
   · rintro ⟨_,_,k,w,rfl⟩
     cases k; rename_i y _ v
     rw [inf_assoc]
     exact .cons _ y (ih.mpr ⟨_,_,v,w,rfl⟩)
lemma Solution.append (h:Solution T w ts U) (k:Solution T w us V):
  Solution T w (ts ++ us) (U⊓V):=
 solution_append.mpr ⟨_,_,h,k,rfl⟩
lemma Solution.orbit [T.Good] [H.Good A] (h:Solution T w ts U):
  ∃ f,Act f∧f 1=U ∧ ∀ z,Solution T w ts (f z):=by
 induction h with
 | nil => exact ⟨_,Act.top,rfl,fun _ => .nil⟩
 | cons t y _ ih =>
   obtain ⟨f,hf,rfl,s⟩:=ih
   exact ⟨_,((t.rect_act T w).move y).inf hf,by simp,fun z => .cons _ _ (s z)⟩
variable (ts us)
def bill (z:TimeAxis):Tilt (Cut X):=ts.map (·.charge z)
def loss:=(ts.map Test.loss).sum
def variance:=(ts.map (fun t => t.radius^2)).sum
lemma loss_nn:0≤loss ts:=by
 exact List.sum_nonneg (by simp [Test.loss_nn])
lemma var_nn:0≤variance ts:=by
 exact List.sum_nonneg (by simp [sq_nonneg])
variable (t:Test X)
@[simp] lemma loss_nil:loss ([]:List (Test X))=0:=rfl
@[simp] lemma var_nil:variance ([]:List (Test X))=0:=rfl
@[simp] lemma loss_cons:loss (t::ts)=t.loss+loss ts:=rfl
@[simp] lemma var_cons:variance (t::ts)=t.radius^2+variance ts:=rfl
@[simp] lemma loss_append:loss (ts ++ us)=loss ts+loss us:=by simp [loss]
@[simp] lemma var_append:variance (ts ++ us)=variance ts+variance us:=by simp [variance]
@[simp] lemma bill_nil (z:TimeAxis):bill ([]:List (Test X)) z=[]:=rfl
@[simp] lemma bill_cons (z:TimeAxis):bill (t::ts) z=t.charge z :: bill ts z:=rfl
@[simp] lemma bill_append (z:TimeAxis):bill (ts ++ us) z=bill ts z ++ bill us z:=
 List.map_append
@[simp] lemma toll_bill (z:TimeAxis) (U:Cut X):
  toll (bill (t::ts) z) U=t.b*dirDist U (t.target.f z)+toll (bill ts z) U:=by
 rw [bill_cons,toll_cons]; rfl
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open CurveBSD Filter
namespace CurveBSD.BSD.H2
open CurveBSD
open Set Filter Filter Topology CAT SharedCat MeasureTheory
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
variable [CAT0 X] [Zero X] [IsCone X] [Based X]
lemma disp_scale (ht:0<t) (x y:X):
  disp (scale t x) (scale t y)=(disp x y).map (fun u => t*u):=by
 refine disp_eq_map ((disp_integrable x y).const_mul t) (fun a => ?_)
 obtain ⟨s,rfl⟩ : ∃ s,a=t*s:=⟨a/t,(mul_div_cancel₀ a ht.ne').symm⟩
 rw [← scale_shift ht.le,gap_scale_scale ht.le,← disp_call,← integral_const_mul]
 refine integral_congr_ae (Eventually.of_forall fun u => ?_)
 simp only [posPart_def,← mul_sub,mul_max_of_nonneg _ _ ht.le,mul_zero]
lemma disp_scale_right (ht:0<t) (x:X):
  disp 0 (scale t x)=(disp 0 x).map (fun u => t*u):=by
 simpa using disp_scale ht 0 x
def ramp (n t:ℝ) (x:X):=
 (shift 1 (scale n (shift (-t) x))⊓shift 1 0)⊔0
def rampR (n t u:ℝ):=max (min (1+n*(u-t)) 1) 0
lemma continuous_rampR (n t:ℝ):Continuous (rampR n t):=by
 unfold rampR; fun_prop
lemma rampR_bounds (n t u:ℝ):rampR n t u∈Icc 0 1:=
 ⟨le_max_right .., max_le (min_le_right ..) zero_le_one⟩
lemma rampR_tendsto (t u:ℝ):Tendsto (fun n => rampR n t u) atTop
  (𝓝 ((Ici t).indicator (fun _ => (1:ℝ)) u)):=by
 by_cases h:t≤u
 · rw [indicator_of_mem (mem_Ici.mpr h)]
   refine tendsto_const_nhds.congr' ?_
   filter_upwards [eventually_ge_atTop 0] with n hn
   rw [rampR,min_eq_right,max_eq_left zero_le_one]
   exact le_add_of_nonneg_right (mul_nonneg hn (sub_nonneg.mpr h))
 · rw [indicator_of_notMem (mt mem_Ici.mp h)]
   refine tendsto_const_nhds.congr' ?_
   filter_upwards [eventually_ge_atTop (1/(t-u))] with n hn
   rw [rampR,max_eq_right]
   exact (min_le_left ..).trans (by
    linarith only [(div_le_iff₀ (sub_pos.mpr (not_le.mp h))).mp hn])
lemma disp_ramp {n:ℝ} (hn:0<n) (t:ℝ) (x:X):
  disp 0 (ramp n t x)=(disp 0 x).map (rampR n t):=by
 have hs (y:X):disp 0 (y⊔0)=(disp 0 y).map (fun u => max u 0):=by
  simpa using disp_sup_shift 0 y 0
 rw [ramp,hs,disp_inf_shift,disp_shift_right,disp_scale_right hn,disp_shift_right]
 iterate 4 rw [Measure.map_map (by fun_prop) (by fun_prop)]
 congr 1
 ext u
 simp [rampR,sub_eq_add_neg,add_comm]
section
omit [Based X]
section
omit [Loose X]
lemma ramp_nonneg (n t:ℝ) (x:X):0≤ramp n t x:=le_sup_right
lemma ramp_le (n t : ℝ) (x : X) : ramp n t x ≤ shift 1 0 :=
 sup_le inf_le_right (le_shift_self zero_le_one _)
lemma bound_ramp (n t:ℝ) (x:X):Bound 0 (ramp n t x):=
 Bound.of_window (a:=0) (by rw [shift_zero]; exact ramp_nonneg ..) (ramp_le ..)
end
lemma ramp_mono (n:ℝ) (hst:s≤t) (hxy:x≤y):
  ramp n t x≤ramp n s y:=
 sup_le_sup (inf_le_inf
  (monotone_shift _ (scale_mono _ (shift_mono (neg_le_neg hst) hxy))) le_rfl) le_rfl
lemma ramp_anti (t:ℝ) (x:X):Antitone (fun n => ramp n t x):=by
 have e (n:ℝ):ramp n t x=shift 1 (scale n (shift (-t) x⊓0))⊔0:=by
  simp [ramp,scale_inf]
 intro _ _ h
 simp only [e]
 exact sup_le_sup (monotone_shift _ (scale_anti_nonpos inf_le_right h)) le_rfl
end
lemma tendsto_moment_ramp (t:ℝ) (x:X) {k:ℕ} (hk:k≠0):
  Tendsto (fun n => ∫ u,u^k ∂disp 0 (ramp n t x)) atTop
   (𝓝 ((disp 0 x).real (Ici t))):=by
 have hl:Tendsto (fun n => ∫ u,rampR n t u^k ∂disp 0 x) atTop
   (𝓝 (∫ u,(Ici t).indicator (fun _ => (1:ℝ)) u ∂disp 0 x)):=by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
   (Eventually.of_forall fun n => ((continuous_rampR n t).pow k).aestronglyMeasurable) (Eventually.of_forall fun n =>
    Eventually.of_forall fun u => ?_) (integrable_const _) (Eventually.of_forall fun u => ?_)
  · obtain ⟨h₁,h₂⟩:=rampR_bounds n t u
    rw [Real.norm_of_nonneg (pow_nonneg h₁ _)]
    exact pow_le_one₀ h₁ h₂
  · convert (rampR_tendsto t u).pow k using 2
    simp [indicator,hk]
 rw [integral_indicator_const _ measurableSet_Ici,smul_eq_mul,mul_one] at hl
 refine hl.congr' ?_
 filter_upwards [eventually_gt_atTop 0] with n hn
 rw [disp_ramp hn,integral_map (continuous_rampR n t).aemeasurable (by fun_prop)]
variable [CompleteSpace X]
lemma exists_threshold (t:ℝ) (x:X):
  ∃ u:Inds X,Tendsto (fun n => ramp n t x) atTop (𝓝 u.val) ∧
   size u=(disp 0 x).real (Ici t):=by
 obtain ⟨u,-,hu⟩:=exists_isGLB_anti (ramp_anti t x)
  ⟨0,by rintro _ ⟨n,rfl⟩; exact ramp_nonneg ..⟩
 have hv:vol u=(disp 0 x).real (Ici t):=
  tendsto_nhds_unique hu.h2Vol (by simpa using tendsto_moment_ramp t x one_ne_zero)
 refine ⟨⟨u,⟨ge_of_tendsto' hu (fun _ => ramp_nonneg ..),
  le_of_tendsto' hu (fun _ => ramp_le ..), ?_⟩⟩,hu,hv⟩
 rw [hv]
 refine tendsto_nhds_unique_of_eventuallyEq
  ((tendsto_const_nhds.dist hu).pow 2) (tendsto_moment_ramp t x (by decide:2≠0)) ?_
 exact Eventually.of_forall fun _ => (bound_ramp ..).near.disp_sq.symm
def threshold (t:ℝ) (x:X):Inds X:=(exists_threshold t x).choose
lemma tendsto_ramp (t:ℝ) (x:X):
  Tendsto (fun n => ramp n t x) atTop (𝓝 (threshold t x).val):=
 (exists_threshold t x).choose_spec.1
lemma size_threshold (t:ℝ) (x:X):
  size (threshold t x)=(disp 0 x).real (Ici t):=
 (exists_threshold t x).choose_spec.2
lemma threshold_le_ramp (n t:ℝ) (x:X):
  (threshold t x).val≤ramp n t x:=
 le_of_tendsto (tendsto_ramp t x) ((eventually_ge_atTop n).mono fun _ h => ramp_anti t x h)
lemma threshold_mono (hst:s≤t) (hxy:x≤y):
  threshold t x≤threshold s y:=
 Inds.val_le.mp (le_of_tendsto_of_tendsto' (tendsto_ramp t x) (tendsto_ramp s y)
  (fun n => ramp_mono n hst hxy))
lemma antitone_threshold (x:X):Antitone fun t => threshold t x:=
 fun _ _ h => threshold_mono h le_rfl
lemma threshold_shift (t r:ℝ) (x:X):
  threshold t (shift r x)=threshold (t-r) x:=
 Inds.val_injective (tendsto_nhds_unique_of_eventuallyEq
  (tendsto_ramp ..) (tendsto_ramp ..) (Eventually.of_forall fun n => by
   simp only [ramp,shift_shift,show -(t-r) = -t+r by ring]))
lemma threshold_scale (t:ℝ) (hr:0<r) (x:X):
  threshold t (scale r x)=threshold (t/r) x:=by
 apply Inds.val_injective
 refine tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp t (scale r x))
  ((tendsto_ramp (t/r) x).comp (tendsto_id.atTop_mul_const hr)) ?_
 filter_upwards [eventually_ge_atTop 0] with n hn
 change ramp n t (scale r x)=ramp (n*r) (t/r) x
 rw [ramp,ramp, ← scale_scale hn hr.le,scale_shift hr.le,mul_neg,mul_div_cancel₀ _ hr.ne']
lemma threshold_top (h:shift t 0≤x):threshold t x=⊤:=by
 rw [← size_eq_size_top,size_threshold,Inds.size_top,← disp_real_univ 0 x]
 refine measureReal_congr ((disp_ae_lower h).mono ?_)
 intro a ha
 exact ⟨fun _ => trivial,fun _ => ha⟩
lemma threshold_bot (h : x ≤ shift s 0) (hst : s < t) : threshold t x = ⊥ := by
 rw [← size_eq_zero,size_threshold,← measureReal_empty (μ:=disp 0 x)]
 refine measureReal_congr ((disp_ae_upper h).mono ?_)
 intro a ha
 exact ⟨(ha.trans_lt hst).not_ge,False.elim⟩
lemma threshold_zero (t:ℝ):
  threshold t (0:X)=if t≤0 then ⊤ else ⊥:=by
 split
 · exact threshold_top (shift_le_self (by assumption) _)
 · exact threshold_bot (s:=0) (by simp) (not_le.mp (by assumption))
lemma threshold_one_ind (u:Inds X):threshold 1 u.val=u:=by
 apply eq_of_le_of_size_eq
 · rw [← Inds.val_le]
   exact (threshold_le_ramp 1 1 u.val).trans (by simp [ramp,u.le,u.nonneg])
 · rw [size_threshold,← u.isInd.vol_eq_tail zero_lt_one le_rfl,Inds.vol_val]
lemma threshold_ind (u:Inds X) (t:ℝ):
  threshold t u.val=if t≤0 then ⊤ else if t≤1 then u else ⊥:=by
 split
 · exact threshold_top ((shift_le_self (by assumption) _).trans u.nonneg)
 split
 · rename_i h k
   symm; apply eq_of_le_of_size_eq
   · simpa [threshold_one_ind] using antitone_threshold u.val k
   · rw [size_threshold, ← u.isInd.vol_eq_tail (not_le.mp h) k,Inds.vol_val]
 · exact threshold_bot u.le (not_le.mp (by assumption))
variable [Tight X]
section
omit [CompleteSpace X] [Based X]
lemma ramp_inf (n t:ℝ) (x y:X):
  ramp n t (x⊓y)=ramp n t x⊓ramp n t y:=by
 simp only [ramp,shift_inf,scale_inf]
 have e (a b c:X):(a⊓b)⊓c=(a⊓c)⊓(b⊓c):=by
  simp [inf_assoc]
 have d (a b:X):(a⊓b)⊔0=(a⊔0)⊓(b⊔0):=by
  simpa [sup_comm (0:X)] using (distrib_scalar (near _ a) (near _ b) 0).1
 rw [e,d]
lemma ramp_sup (n t:ℝ) (x y:X):
  ramp n t (x⊔y)=ramp n t x⊔ramp n t y:=by
 simp only [ramp,shift_sup,scale_sup]
 have d (a b:X):(a⊔b)⊓shift 1 0=(a⊓shift 1 0)⊔(b⊓shift 1 0):=by
  simpa [inf_comm (shift 1 (0:X))] using (distrib_scalar (near _ a) (near _ b) 1).2
 rw [d]
 simp [sup_assoc]
end
@[simp] theorem threshold_inf (t:ℝ) (x y:X):
  threshold t (x⊓y)=threshold t x⊓threshold t y:=by
 apply Inds.val_injective
 rw [Inds.val_inf]
 exact tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp t (x⊓y))
  ((tendsto_ramp t x).inf_nhds (tendsto_ramp t y)) (Eventually.of_forall fun _ => ramp_inf ..)
@[simp] theorem threshold_sup (t:ℝ) (x y:X):
  threshold t (x⊔y)=threshold t x⊔threshold t y:=by
 apply Inds.val_injective
 rw [Inds.val_sup]
 exact tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp t (x⊔y))
  ((tendsto_ramp t x).sup_nhds (tendsto_ramp t y)) (Eventually.of_forall fun _ => ramp_sup ..)
end CurveBSD.BSD.H2
end
namespace CurveBSD
open Set
namespace BSD.P2
open SharedCat
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y:Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
namespace RoomLink
variable {R:X → Y → Prop} (h:RoomLink R) {a c:X} {b d:Y}
include h
variable [CompleteSpace X] [CompleteSpace Y]
variable {M:Type*}
open Score
lemma eval (hc:IsClosed {p:X×Y | R p.1 p.2}) (ht:R ⊤ ⊤)
  {f:M → Score X} {g:M → Score Y}
  (hr : ∀ m t,R ((f m).level t) ((g m).level t)) (e:Term M):
  ∀ t,R ((e.eval f).level t) ((e.eval g).level t):=by
 induction e with
 | atom => exact hr _
 | const s =>
   intro t
   by_cases h' : t ≤ s <;> simp [h', ht, h.bot]
 | shift _ _ ih => simpa using (fun _ => ih _)
 | scale _ c ih =>
   intro t
   rcases le_or_gt c 0 with hc|hc
   · simp [scale_of_nonpos _ hc]
     split <;> [exact ht; exact h.bot]
   · simp [level_scale _ hc,ih]
 | inf _ _ ih jh =>
   intro t
   exact h.inf (ih t) (jh t)
 | add _ _ ih jh =>
   simp only [Term.eval,level_add]
   intro t
   refine h.iInf hc ht fun a => h.iInf hc ht fun b => ?_
   by_cases hab:a+b<t
   · simp [hab]; exact h.sup (ih a) (jh b)
   · simp [hab,ht]
lemma size_eval (ht:R ⊤ ⊤) {f:M → Score X} {g:M → Score Y}
  (hr : ∀ m t,R ((f m).level t) ((g m).level t)) (e:Term M) (t):
  size ((e.eval f).level t)=size ((e.eval g).level t):=
 h.closure_rel.size_eq (h.closure_rel.eval isClosed_closure (subset_closure ht)
  (fun m t => subset_closure (hr m t)) e t)
lemma law {r:Term M → ℝ → ℝ} {x:M → ℝ → X} {y:M → ℝ → Y}
  (hab:R a b) (hr : ∀ m t,R (x m t) (y m t)) (hl:Law r a x):Law r b y:=by
 let u (m:M) (t:ℝ):Iic b:=⟨y m t,(h.le_iff (hr m t) hab).mp (hl.le m t)⟩
 have valid (m:M):Score.Valid (u m):=by
  apply valid_of_rank_match _ (hl.scores m)
  · intro t; rw [size_Iic,size_Iic,hl.level]; exact (h.size_eq (hr m t)).symm
  · exact (h.size_eq hab).symm
  · intro s t hst
    apply (h.le_iff (hr m t) (hr m s)).mp
    rw [← hl.level, ← hl.level]
    exact (hl.scores m).antitone hst
 let g m:=Score.ofValid _ (valid m)
 refine ⟨g,fun _ _ => rfl,fun e t => ?_⟩
 rw [← hl.size_eval]
 refine ((h.initial a b).size_eval hab ?_ _ _).symm
 intro m t
 rw [hl.level]
 exact hr ..
lemma models {ι:Type} {P:ι → Pencil} {r w} {s:Table P X} {t:Table P Y}
  (hc : ∀ {A},0≤A → R (s.cut A) (t.cut A)) (hj : ∀ i x a,R (s.jet i x a) (t.jet i x a))
  (hs:s.Models r w):t.Models r w where
 sup ha hb:=(h.eq_iff (hc (ha.trans le_sup_left)) (h.inf (hc ha) (hc hb))).mp (hs.sup ha hb)
 size_eq ha:=(h.size_eq (hc ha)).symm.trans (hs.size_eq ha)
 jet_le i x a:=(h.le_iff (hj i x a) (hc le_rfl)).mp (hs.jet_le ..)
 law ha:=by
  refine h.law (hc ha) ?_ (hs.law ha)
  intro m a
  cases m with
  | pin d =>
    simp only [Table.raw]
    split_ifs with h'
    · exact hc (add_nonneg ha (smul_nonneg (posPart_nonneg _) h'.2.le))
    · exact hc ha
    · exact h.bot
  | jet i x => exact h.inf (hj _ _ _) (hc ha)
end RoomLink
end BSD.P2
end CurveBSD
end
