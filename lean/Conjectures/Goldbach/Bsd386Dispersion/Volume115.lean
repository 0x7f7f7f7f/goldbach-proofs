import Conjectures.Goldbach.Bsd386Dispersion.Volume114
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.NumberTheory.Chebyshev
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.H
section
open scoped NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ M A I:Type}
namespace Config
def Fixed (W:Config F Λ) (p:ℝ):Prop:=
 ∀ ⦃A:Type⦄ (X:Stock F A) (f:A → Λ) (a:Base) (V:Config F A),
  markSum ((W.pull f).shift a) (fun o T => X.chargeObs o (T+V))=p
namespace Fixed
lemma zero:Fixed (0:Config F Λ) 0:=by
 intro A X f a V
 simp
variable {W V:Config F Λ} {p q:ℝ}
lemma add (h:W.Fixed p) (k:V.Fixed q):Fixed (W+V) (p+q):=by
 intro A X f a S
 rw [pull_add_config,shift_add_config,markSum_add]
 simp_rw [add_comm (shift a (pull f W)) _,add_assoc]
 rw [h,k]
lemma sum (s:Finset I) {W:I → Config F Λ} {p:I → ℝ}
  (h : ∀ i,(W i).Fixed (p i)):
  Fixed (∑ i∈s,W i) (∑ i∈s,p i):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
 | insert _ _ hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h _).add ih
lemma record (x) (f:Λ → M):Fixed ({Obs.record x f}:Config F Λ) 0:=by
 intro A X g a S; rw [pull_singleton,shift_singleton,markSum_singleton,Stock.chargeObs,ite_eq_left]; rfl
lemma table (x) (f:Λ → M) (d:Table F M):
  Fixed ({(⟨_,f,.tab d⟩,⟨x,1⟩)}:Config F Λ) d.charge:=by
 intro A X g a S
 rw [pull_singleton,shift_singleton,markSum_singleton,Stock.chargeObs,ite_eq_right]
 · rfl
 · exact one_ne_zero
lemma pull (h:W.Fixed p) (g:M → Λ):(W.pull g).Fixed p:=by
 intro A X f a S
 rw [pull_pull]; exact h X _ a S
lemma bill (h:W.Fixed p) (X:Stock F Λ) (a):X.bill (W.shift a)=p:=by
 simpa [Stock.bill] using h X id a 0
end Fixed
def play (W:Config F Λ) (d:ℝ≥0) (v:FPlace F):=(W.dilate d).reel v
variable (d:ℝ≥0) (v:FPlace F)
lemma play_pull (W:Config F Λ) (f:M → Λ):
  (W.pull f).play d v=Reel.pull f (W.play d v):=by
 simp [play,dil_pull]
lemma play_add (W V:Config F Λ):
  play (W+V) d v=W.play d v*V.play d v:=by simp [play]
lemma play_sum (s:Finset I) (W:I → Config F Λ):
  play (∑ i∈s,W i) d v = ∏ i∈s,(W i).play d v:=by simp [play,dil_sum,reel_sum]
lemma play_record (x:Base) (f:Λ → M):
  play {Obs.record x.place f} d v=Reel.record (fun _ => Base.place ((d:ℝ)•x)) f:=by
 simp only [play,dil_singleton,Obs.dil_record_base,reel_record]
 rfl
end Config
namespace Approx
structure Mid (F:Type) [Field F] [NumberField F] [Places F] (Λ:Type) where
 sym:Type
 X:Stock F sym
 tag:sym → Λ
 extra:Config F sym
 paid:extra.Fixed 0
namespace Mid
variable (Y:Mid F Λ) (Z:Mid F M)
def height:=Y.X.height
def base (u:Submean F):=u.lens.press (Y.X.reel u.place)
def run (a:Base) (d:ℝ≥0) (v:FPlace F):Reel DeskIx (CPlus v.p) Λ:=
 Reel.push (Y.tag∘Y.X.sym) (Reel.shift (fun _ => (d:ℝ)•a) (Y.X.reel v) *
  Reel.pull Y.X.sym (Y.extra.play d v))
abbrev change (e:M ≃ Λ):Mid F M:=
 { Y with tag:=e.symm∘Y.tag }
lemma run_change (e:M ≃ Λ) (a d v):
  (Y.change e).run a d v=Reel.pull e (Y.run a d v):=
 Reel.push_emerge ..
abbrev pair:Mid F (Λ×M) where
 sym:=Y.sym×Z.sym
 X:=Y.X.prod Z.X
 tag t:=(Y.tag t.1,Z.tag t.2)
 extra:=Y.extra.pull Prod.fst+Z.extra.pull Prod.snd
 paid:=(add_zero (0:ℝ)) ▸ (Y.paid.pull Prod.fst).add (Z.paid.pull Prod.snd)
lemma height_pair:(Y.pair Z).height≤Y.height+Z.height:=Y.X.height_prod Z.X
lemma base_pair (u):(Y.pair Z).base u=Y.base u+Z.base u:=by
 unfold base pair; dsimp only
 rw [Y.X.reel_prod]
 exact ((Y.X.good u).prod (Z.X.good u)).2
lemma run_pair (a d v):
  (Y.pair Z).run a d v=Reel.pair (Y.run a d v) (Z.run a d v):=by
 simp only [run,pair,Config.play_add,Config.play_pull,Stock.reel_prod]
 rw [← Reel.push_pair]
 conv_rhs => rw [← Reel.pair_mul, ← Reel.shift_pair]; simp only [Reel.pair,Reel.pull_pull]
 rw [map_mul (Reel.pull _),Reel.pull_pull,Reel.pull_pull]
 rfl
def socket (a:Base) (W:Config F Λ):Config F Y.sym:=
 (Y.extra+W.pull Y.tag).shift (-a)
lemma socket_bill (a:Base) {W:Config F Λ} {p:ℝ} (h:W.Fixed p):
  Y.X.bill (Y.socket a W)=p:=by
 simpa only [socket,zero_add] using (Y.paid.add (h.pull Y.tag)).bill Y.X (-a)
variable [Finite Λ]
lemma runs_through (a d) (u:Submean F) (W:Config F Λ):
  u.lens.press (Y.run a d u.place*W.play d u.place)-Y.base u =
   Y.X.through (some u) ((Y.socket a W).dilate d):=by
 rw [run, ← Reel.push_mul,Lens.press_push]
 rw [← u.lens.press_shift _ (fun _ => d•(-a))]
 rw [← (Y.X.range u _).eq,Lens.inc,socket,Config.dil_shift,
  Config.reel_shift,Reel.pull_shift,Config.dil_add,Config.dil_pull,Config.reel_add,
  Config.reel_pull,map_mul (Reel.pull _),Reel.pull_pull]
 have e:(fun _:DeskIx => (d:ℝ)•a)+(fun _ => d•(-a))=0:=
  funext fun _ => show d•a+d•(-a)=0 by rw [smul_neg,add_neg_cancel]
 rw [mul_assoc,map_mul,Reel.shift_shift,e,Reel.shift_zero]
 rfl
def gain (a:Base) (W:Config F Λ) (d:ℝ≥0) (u:Submean F):=
 u.lens.press (Y.run a d u.place*W.play d u.place)-Y.base u
lemma gap (a:Base) (s:Finset (FPlace F)) {W:Config F Λ} {p:ℝ} (h:W.Fixed p):
  ∃ r:ℝ,
   (∀ (d:ℝ≥0) (u:Submean F),Y.gain a W d u≤d*r) ∧
   (∑ v:s,wf v.val*(r-Y.gain a W 1 (.full v.val)))≤Y.height+p:=by
 refine ⟨Y.X.through none (Y.socket a W),fun d u => ?_, ?_⟩
 · rw [gain,runs_through, ← Stock.through_dilate]
   exact Stock.through_le_global ..
 · have eq (v:FPlace F):Y.gain a W 1 (.full v) =
     Y.X.through (some (.full v)) (Y.socket a W):=by
    unfold gain
    rw [Y.runs_through a 1 (.full v) W,Config.dil_one]
   simp only [eq]
   rw [← Y.socket_bill a h]
   have e:=Finset.sum_attach s (fun v => wf v*(Y.X.through none (Y.socket a W) -
    Y.X.through (some (.full v)) (Y.socket a W)))
   exact e.le.trans (Y.X.cost (Y.socket a W) s)
end Mid
namespace Mid
variable {W:Config F Λ} [Finite Λ] [Nonempty Λ]
abbrev full (h:W.Fixed 0):Mid F Λ where
 sym:=Λ
 X:=Stock.full F Λ
 tag:=id
 extra:=W
 paid:=h
@[simp] lemma height_full (h:W.Fixed 0):(full h).height=0:=
 Stock.height_full
@[simp] lemma base_full (h:W.Fixed 0) (u):(full h).base u=0:=by
 unfold base full
 dsimp only
 rw [Stock.reel_full]
 exact (u.lens.record_id _).2
lemma run_full (h:W.Fixed 0) (a d v):
  (full h).run a d v =
   Reel.record (fun _ => Base.place ((d:ℝ)•a)) id*W.play d v:=by
 simp only [run,full,Stock.reel_full,Reel.shift_record_zero]
 change Reel.push (id:Λ → Λ) (_*Reel.pull id _)=_
 rw [Reel.push_id,Reel.pull_id]; rfl
abbrev plus (X:Stock F A) {V:Config F (Λ×A)} (h:V.Fixed 0):
  Mid F Λ where
 sym:=Λ×A
 X:=(Stock.full F Λ).prod X
 tag:=Prod.fst
 extra:=V
 paid:=h
variable (X:Stock F A) {V:Config F (Λ×A)} (h:V.Fixed 0)
lemma height_plus:(plus X h).height≤X.height:=by
 simpa only [plus,height,Stock.height_full,zero_add] using (Stock.full F Λ).height_prod X
lemma base_plus (u):(plus X h).base u=u.lens.press (X.reel u.place):=by
 unfold base plus
 dsimp only
 rw [Stock.reel_prod,Stock.reel_full]
 refine ((u.lens.record_id (L:=Λ) 0).1.prod (X.good u)).2.trans ?_
 rw [(u.lens.record_id _).2,zero_add]
lemma run_plus (a d v):
  (plus X h).run a d v =
   Reel.push Prod.fst
    (Reel.record (fun _ => Base.place ((d:ℝ)•a)) Prod.fst *
     Reel.pull Prod.snd (Reel.shift (fun _ => (d:ℝ)•a) (X.reel v)) *
     Reel.pull (fun p => (p.1,X.sym p.2)) (V.play d v)):=by
 simp only [run,plus,Stock.reel_prod,Stock.reel_full,
  Reel.pull_record,Reel.pull_shift]
 erw [map_mul (Reel.shift (fun _ => (d:ℝ)•a)),Reel.shift_record_zero]
 rfl
end Mid
end Approx
end
namespace Approx
open scoped NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ M:Type} {s:Finset (FPlace F)}
abbrev World (s:Finset (FPlace F)) (Λ:Type):=
 ∀ v:s,Reel DeskIx (CPlus v.val.p) Λ
namespace World
def pair (X:World s Λ) (Y:World s M):World s (Λ×M):=
 fun v => Reel.pair (X v) (Y v)
def change (X:World s Λ) (e:M ≃ Λ):World s M:=
 fun v => Reel.pull e (X v)
def reps (J:Type) [Fintype J] (X:World s Λ):World s (J → Λ):=
 fun v => Reel.reps J (X v)
instance:One (World s Λ):=⟨fun _ => 1⟩
def mass (s:Finset (FPlace F)) := ∑ v:s,wf v.val
variable [Finite Λ] [Finite M]
variable {a:Base} {c:ℝ≥0} {L S:World s Λ} {L' S':World s M} {p q:ℝ}
def Stable (L:World s Λ):Prop:=
 ∀ u:Submean F, ∀ hu:u.place∈s,u.lens.Stable (L ⟨_,hu⟩)
def Link (a:Base) (c:ℝ≥0) (L S:World s Λ) (p:ℝ):Prop:=
 ∃ (Y:Mid F Λ) (i j:ℝ),
  Y.height+mass s*(j-i)≤p ∧
  ∀ u:Submean F, ∀ hu:u.place∈s,
   u.lens.Depth (L ⟨_,hu⟩) (Y.run a c u.place)
    (Y.base u+c*i-u.lens.pin (L ⟨_,hu⟩)) ∧
   u.lens.Depth (Y.run a 1 u.place) (S ⟨_,hu⟩)
    (u.lens.pin (S ⟨_,hu⟩)-Y.base u-j)
structure Cert (a:Base) (c:ℝ≥0) (L S:World s Λ) (p:ℝ):Prop where
 long:L.Stable
 short:S.Stable
 lanes : ∃ n:ℕ,0<n ∧ ∀ k:ℕ,0<k → n∣k →
  Link a c (L.reps (Fin k)) (S.reps (Fin k)) (k*p)
lemma Link.change (h:Link a c L S p) (e:M ≃ Λ):
  Link a c (L.change e) (S.change e) p:=by
 obtain ⟨Y,i,j,r,g⟩:=h
 refine ⟨Y.change e,i,j,r,fun u hu => ?_⟩
 simp only [World.change,Mid.run_change,Lens.pin_equiv]
 exact ⟨(g u hu).1.equiv e,(g u hu).2.equiv e⟩
lemma Link.pair [Nonempty Λ] [Nonempty M] (h:Link a c L S p) (k:Link a c L' S' q):
  Link a c (L.pair L') (S.pair S') (p+q):=by
 obtain ⟨Y,i,j,r,g⟩:=h
 obtain ⟨Y',i',j',r',g'⟩:=k
 refine ⟨Y.pair Y',i+i',j+j',?_,fun u hu => ?_⟩
 · linarith only [r,r',Y.height_pair Y']
 obtain ⟨b,e⟩:=g u hu
 obtain ⟨b',e'⟩:=g' u hu
 simp only [World.pair,Mid.run_pair,Mid.base_pair,
  b.left.pin_pair b'.left,e.right.pin_pair e'.right]
 constructor
 · convert b.pair b' using 1; ring
 · convert e.pair e' using 1; ring
lemma Link.unit [Unique Λ] (a:Base) (c:ℝ≥0):
  Link a c (1:World s Λ) 1 0:=by
 have record (v:FPlace F) x:
   (Reel.record x id:Reel DeskIx (CPlus v.p) Λ)=1:=by
  rw [show (id:Λ → Λ)=fun _ => default by funext; exact Subsingleton.elim ..,
   Reel.record_const]
 refine ⟨.full .zero,0,0,by simp,fun u hu => ?_⟩
 have t (d):Config.play (0:Config F Λ) d u.place=1:=Config.reel_zero _
 rw [Mid.run_full,Mid.run_full,t,t,record,record,mul_one,Mid.base_full,
  show (1:World s Λ) ⟨_,hu⟩=1 from rfl,Lens.pin,record,mul_one,
  (u.lens.good_one).2,mul_zero,add_zero,sub_zero,sub_zero]
 exact ⟨u.lens.stable_unit.refl,u.lens.stable_unit.refl⟩
variable (J:Type) [Fintype J]
lemma Link.reps [Nonempty Λ] (h:Link a c L S p):
  Link a c (L.reps J) (S.reps J) (Fintype.card J*p):=by
 classical
 induction e:Fintype.card J using Nat.strong_induction_on generalizing J with
 | ind n ih =>
 subst n
 cases isEmpty_or_nonempty J with
 | inl _ =>
   have zero (X:World s Λ):X.reps J=1:=
    funext fun _ => Reel.reps_empty ..
   rw [zero,zero,Fintype.card_eq_zero,Nat.cast_zero,zero_mul]
   exact unit a c
 | inr ne =>
   let j:=ne.some
   let I:={i // i≠j}
   have lt:Fintype.card I<Fintype.card J:=
    Fintype.card_subtype_lt (x:=j) (by simp)
   have g:=(h.pair (ih _ lt I rfl)).change (Equiv.piSplitAt j (fun _ => Λ))
   have val:Fintype.card J*p=p+Fintype.card I*p:=by
    simpa [I] using Fintype.sum_eq_add_sum_subtype_ne (fun _ => p) j
   rw [val]
   convert g using 1 <;> exact funext fun _ => Reel.reps_split ..
lemma Link.cert [Nonempty Λ] (h:Link a c L S p):Cert a c L S p:=by
 refine ⟨?_,?_,1,by decide,fun k _ _ => by simpa using h.reps (Fin k)⟩
 · obtain ⟨_,_,_,_,g⟩:=h; exact fun u hu => (g u hu).1.left
 · obtain ⟨_,_,_,_,g⟩:=h; exact fun u hu => (g u hu).2.right
lemma Cert.pair [Nonempty Λ] [Nonempty M] (h:Cert a c L S p) (k:Cert a c L' S' q):
  Cert a c (L.pair L') (S.pair S') (p+q):=by
 obtain ⟨l,s,n,hn,h⟩:=h
 obtain ⟨l',s',n',hn',k⟩:=k
 refine ⟨fun u hu => (l u hu).pair (l' u hu),fun u hu => (s u hu).pair (s' u hu),
  n*n',Nat.mul_pos hn hn',fun m hm d => ?_⟩
 rw [mul_add]
 convert ((h m hm (dvd_of_mul_right_dvd d)).pair (k m hm (dvd_of_mul_left_dvd d))).change
  (Equiv.arrowProdEquivProdArrow ..) using 1 <;>
   exact funext fun _ => Reel.reps_pair ..
lemma Cert.reps [Nonempty Λ] (h:Cert a c L S p):
  Cert a c (L.reps J) (S.reps J) (Fintype.card J*p):=by
 obtain ⟨l,s,n,pos,h⟩:=h
 refine ⟨fun u hu => (l u hu).reps J,fun u hu => (s u hu).reps J,
  n,pos,fun k hk d => ?_⟩
 rw [mul_left_comm]
 convert ((h k hk d).reps J).change (Equiv.piComm (fun _ _ => Λ)) using 1
 all_goals
  funext v
  simp only [World.reps,World.change,Reel.reps_def,map_prod,Reel.pull_pull]
  rw [Finset.prod_comm]; rfl
def test (s:Finset (FPlace F)) (W:Config F Λ) (d:ℝ≥0):World s Λ:=
 fun v => W.play d v.val
def net (L T:World s Λ) (u:Submean F) (hu:u.place∈s):=
 u.lens.press (L ⟨_,hu⟩*T ⟨_,hu⟩)-u.lens.pin (L ⟨_,hu⟩)
lemma Stable.net_reps [Nonempty Λ] {T:World s Λ} (h:L.Stable) (k:T.Stable) (u hu):
  (L.reps J).net (T.reps J) u hu=Fintype.card J*L.net T u hu:=by
 unfold net reps
 rw [← map_mul,(((h u hu).cross (k u hu)).reps J).2,(h u hu).pin_reps J,mul_sub]
variable [Nonempty Λ]
lemma Link.exchange (h:Link a c L S p) (hc:0<(c:ℝ)) {W:Config F Λ}
  (paid:W.Fixed q)
  (hl:(test s W c).Stable) (hs:(test s W 1).Stable)
  (u:Submean F) (hu:u.place∈s):
  mass s*(L.net (test s W c) u hu/c) ≤
   (∑ v:s,wf v.val*S.net (test s W 1) (.full v.val) v.property)+(p+q):=by
 obtain ⟨Y,i,j,h,g⟩:=h
 obtain ⟨r,hi,lo⟩:=Y.gap a s paid
 have l:L.net (test s W c) u hu/c≤r-i:=by
  apply (div_le_iff₀ hc).mpr
  have d:=(g u hu).1.le (hl u hu)
  specialize hi c u
  unfold Mid.gain at hi
  unfold net
  unfold test at *
  linarith only [hi,d]
 have short (v:Submean F) (hv:v.place∈s):
   r-i≤S.net (test s W 1) v hv+(r-Y.gain a W 1 v+(j-i)):=by
  have d:=(g v hv).2.le (hs v hv)
  unfold net Mid.gain
  unfold test at *
  linarith only [d]
 have est:=Finset.sum_le_sum (s:=Finset.univ) fun (v:s) _ =>
  mul_le_mul_of_nonneg_left (l.trans (short (.full v.val) v.property)) (wf_pos v.val).le
 simp only [mul_add,Finset.sum_add_distrib, ← Finset.sum_mul] at est
 rw [← mass] at est
 exact est.trans (add_le_add le_rfl (by linarith only [h,lo]))
omit [Nonempty Λ] in
lemma Stable.reps (h:L.Stable):(L.reps J).Stable:=
 fun u hu => (h u hu).reps J
lemma Cert.exchange (h:Cert a c L S p) (hc:0<(c:ℝ)) {W:Config F Λ}
  (paid:W.Fixed q)
  (hl:(test s W c).Stable) (hs:(test s W 1).Stable)
  (u:Submean F) (hu:u.place∈s):
  mass s*(L.net (test s W c) u hu/c) ≤
   (∑ v:s,wf v.val*S.net (test s W 1) (.full v.val) v.property)+(p+q):=by
 obtain ⟨k,hk,g⟩:=h.lanes
 specialize g k hk (dvd_refl _)
 let V := ∑ i:Fin k,W.pull (fun f:Fin k → Λ => f i)
 have bill:V.Fixed (k*q):=by
  simpa using Config.Fixed.sum Finset.univ (fun i => paid.pull (fun f:Fin k → Λ => f i))
 have tests (d):test s V d=(test s W d).reps (Fin k):=by
  funext v
  simp [test,V,World.reps,Config.play_sum,Config.play_pull,Reel.reps_def]
 have e:=g.exchange hc bill (by rw [tests];exact hl.reps _) (by rw [tests];exact hs.reps _) u hu
 simp_rw [tests,h.long.net_reps _ hl,h.short.net_reps _ hs,Fintype.card_fin] at e
 rw [mul_div_assoc] at e
 simp_rw [mul_left_comm _ (k:ℝ), ← Finset.mul_sum, ← mul_add] at e
 exact le_of_mul_le_mul_left e (by positivity)
end World
end CurveBSD.BSD.H.Approx
section
open Filter
namespace CurveBSD.BSD.H.Packet
open Real Filter
private lemma sweep (e : Axis) {t : ℝ} (ht : 400 ≤ t) {m : ℕ} (hm : 0 < m) :
  ∃ w:Wave,w.e=e∧w.a=exp t/m∧w.L=6*t ∧
   ∀ x∈Set.Icc 0 2, ∃ θ:ℝ,0<θ∧θ<exp (-5*t) ∧
    (w.band m x).a=exp t*(1-θ)∧(w.band m x).b=exp t*(3/2+θ):=by
 let s:=exp (-(6*t))
 have pos:0<s:=exp_pos _
 have small:s≤1/400:=by
  unfold s; rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (6*t)])
 obtain ⟨w,E,a,L,on⟩:=Wave.affine e (by positivity:0<exp t/m)
  (by linarith:1≤6*t) (1-s) (3/2+s) s (by linarith)
  (by unfold s; rw [← exp_add]; simp) (by linarith) (by linarith) (by linarith) (by linarith)
 refine ⟨w,E,a,L,?_⟩
 rintro x ⟨l,r⟩
 obtain ⟨l',r'⟩:=on x ⟨l,by linarith⟩
 rw [w.band_a hm,w.band_b hm,a,l',r',mul_div_cancel₀ _ (by positivity)]
 refine ⟨(x+1)*s,by positivity,?_,by ring,by ring⟩
 calc
  _<exp t*s:=by gcongr; linarith [add_one_le_exp t]
  _=_:=by unfold s; rw [← exp_add]; congr 1; ring
private lemma afford {m t K x : ℝ} (hm : 0 ≤ m) (ht : 400 ≤ t)
  (cost:6*K≤t) (hi:m*exp (-t/2)≤2)
  (ok:exp (8*t)*x≤3*(K*t*m)):x≤exp (-t):=by
 have tp:0<t:=by linarith
 rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hi
 apply le_of_mul_le_mul_left _ (exp_pos (8*t))
 calc
  _≤t/2*t*m:=by linear_combination ok+(t/2*m)*cost
  _≤t/2*t*(2*exp (t/2)):=by gcongr
  _=t^2*exp (t/2):=by ring
  _≤exp t^2*exp (t/2):=by gcongr; linarith [add_one_le_exp t]
  _≤_:=by rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]; push_cast; linarith
variable {F:Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
lemma moving_impl (e:Axis) (b:Basis F):
  ∃ C:ℝ,0<C ∧ ∀ᶠ t:ℝ in atTop, ∀ m:ℕ,
   (∃ k : ℕ, m = 2^k) → t^3 ≤ m → m * exp (-t/2) ≤ 2 →
   ∃ (θ:ℝ) (I:Band),0<θ∧θ<exp (-5*t) ∧
    I.a=exp t*(1-θ)∧I.b=exp t*(3/2+θ) ∧
    ∀ (g:F →ₐ[ℚ] F) (n:ℕ),0<n →
     ∃ q,Possible b g ⟨.full e,⟨I,m⟩,n⟩ q ∧
      (Module.finrank ℚ F:ℝ)*log n-m*I.len-exp (-t)≤q.E ∧
      q.h-(m*I.mass/(Module.finrank ℚ F:ℝ))*q.E≤C*t*(m*exp (-t/2))^2:=by
 let S (g:F →ₐ[ℚ] F):=market b g
 let:=Fintype.ofFinite (F →ₐ[ℚ] F)
 obtain ⟨R,gr⟩:=Grain.exists_for b
 let c:=dyadicCost rigCost * ∑ g,(S g).d
 have cn:0≤c:=mul_nonneg (dyadicCost_pos _).le
  (Finset.sum_nonneg fun g _ => (S g).pos.le)
 let K:=7*c+1
 have kp:0<K:=by unfold K; positivity
 refine ⟨3*K,by positivity,?_⟩
 filter_upwards [eventually_ge_atTop 400,eventually_ge_atTop R,eventually_ge_atTop (6*K)]
  with t ht tr cost m power lo hi
 have tp:0<t:=by linarith
 have limit:DyadicLimit m (exp (8*t)):=by
  intro y hy h
  have:t≤y:=by by_contra! lt; exact (lo.trans h).not_gt (by gcongr)
  gcongr
 have hm : 0 < m := by obtain ⟨k,e⟩ := power; rw [e]; positivity
 obtain ⟨w,E,a,L,u⟩:=sweep e ht hm
 have budget:c*(R+w.L)*m≤K * t*m:=by
  rw [L]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold K
  linarith only [mul_le_mul_of_nonneg_left tr cn,tp]
 obtain ⟨x,hx,shared⟩:=w.shared S (fun g => market_rig g gr le_rfl) power
  (by positivity) (by positivity) limit budget
 obtain ⟨θ,p,r,l,b'⟩:=u x hx
 subst e
 refine ⟨θ,w.band m x,p,r,l,b',?_⟩
 intro g n hn
 obtain ⟨q,hq,X,D⟩:=shared g n hn
 refine ⟨q,hq,?_,?_⟩
 · have k:=afford (by positivity) ht cost hi D
   rw [Request.D,Request.U,w.share,one_mul] at k
   exact sub_le_comm.mp k
 · apply le_of_mul_le_mul_left _ w.pos
   refine X.trans_eq ?_
   rw [a,mul_pow (m:ℝ),pow_two (exp _),← exp_add,add_halves,exp_neg]
   field_simp
end CurveBSD.BSD.H.Packet
end
section
open Filter
namespace CurveBSD.BSD.H.Packet
variable {F:Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
open Real Filter
omit [IsGalois ℚ F] in
lemma anchor (e:Axis) (b:Basis F) (I:Band)
  (ha:I.a=1) (hb:I.b=3/2):
  ∃ C:ℝ,0<C ∧ ∀ (g:F →ₐ[ℚ] F) (n:ℕ),0<n →
   ∃ q,Possible b g ⟨.full e,⟨I,1⟩,n⟩ q ∧
    (Module.finrank ℚ F:ℝ)*log n-I.len≤q.E ∧
    q.h-(I.mass/(Module.finrank ℚ F:ℝ))*q.E≤C:=by
 exact fixed_anchor F e b I ha hb
lemma moving (e:Axis) (b:Basis F):
  ∃ C:ℝ,0<C ∧ ∀ᶠ t:ℝ in atTop, ∀ m:ℕ,
   (∃ k : ℕ, m = 2^k) → t^3 ≤ m → m * exp (-t/2) ≤ 2 →
   ∃ (θ:ℝ) (I:Band),0<θ∧θ<exp (-5*t) ∧
    I.a=exp t*(1-θ)∧I.b=exp t*(3/2+θ) ∧
    ∀ (g:F →ₐ[ℚ] F) (n:ℕ),0<n →
     ∃ q,Possible b g ⟨.full e,⟨I,m⟩,n⟩ q ∧
      (Module.finrank ℚ F:ℝ)*log n-m*I.len-exp (-t)≤q.E ∧
      q.h-(m*I.mass/(Module.finrank ℚ F:ℝ))*q.E≤C*t*(m*exp (-t/2))^2:=by
 exact moving_impl e b
end CurveBSD.BSD.H.Packet
end
section
open Filter
namespace CurveBSD.BSD.P1.Bands
open H Filter NumberField
open Real (exp log)
def amplitude (t:ℝ) (n:ℕ):ℝ:=n*exp (-t/2)
def Eligible (t:ℝ) (n:ℕ):Prop:=
 (∃ k:ℕ,n=2^k)∧t^3≤n∧amplitude t n≤2
def Allowed (T t:ℝ) (n:ℕ):Prop:=T≤t∧Eligible t n
private lemma exp_lim:Tendsto (fun t => exp (-5*t)) atTop (nhds 0):=
 Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
structure Calendar (K:Type) [Field K] [NumberField K] [Places K] where
 e:Axis
 basis:Packet.Basis K
 C:ℝ
 pos:0<C
 T:ℝ
 large:1536*dg K≤T
 w:ℝ → ℕ → Window
 anchor : ∀ n,w 0 n = .anchor
 valid : ∀ {t n},Allowed T t n →
  (w t n).t=t∧(w t n).m=n∧0<(w t n).θ
 ready : ∀ t n g,((w t n).slot g).Ready e basis (w t n).loss (C*(w t n).cost)
namespace Calendar
lemma exists_calendar (K:Type) [Field K] [NumberField K] [Places K] [IsGalois ℚ K]:
  Nonempty (Calendar K):=by
 let e:Axis:=⟨EuclideanSpace.basisFun (Fin 4) ℝ 0,by simp⟩
 let b:=RingOfIntegers.basis K
 obtain ⟨C₀,h₀,start⟩:=Packet.anchor e b Window.anchor.band Window.anchor_a Window.anchor_b
 obtain ⟨C,hC,move⟩:=Packet.moving e b
 let D:=max C₀ C
 have hD:0<D:=h₀.trans_le (le_max_left ..)
 obtain ⟨T,h⟩:=eventually_atTop.1
  ((eventually_ge_atTop (1536*dg K)).and
   ((exp_lim.eventually (ge_mem_nhds (show (0:ℝ)<1/100 by norm_num))).and move))
 have T3:3≤T:=by linarith only [one_le_dg (K:=K),(h T le_rfl).1]
 have get (t m) : ∃ w:Window,(t=0 → w = .anchor) ∧
   (Allowed T t m → w.t=t∧w.m=m∧0<w.θ) ∧
   ∀ g,(w.slot g).Ready e b w.loss (D*w.cost):=by
  by_cases a:Allowed T t m
  · obtain ⟨ht,dy,lo,hi⟩:=a
    obtain ⟨θ,I,θp,tiny,ae,be,packets⟩:=(h t ht).2.2 m dy lo hi
    have tp:0<t:=by linarith only [T3,ht]
    have mp : 0 < m := Nat.cast_pos.mp ((pow_pos tp _).trans_le lo)
    let w:Window:=
     ⟨t,m,θ,⟨θp.le,tiny.le.trans (h t ht).2.1⟩,tiny,mp,hi, .inr (T3.trans ht)⟩
    rw [show I=w.band from Band.ext ae be] at packets
    refine ⟨w,fun hz => (tp.ne' hz).elim,fun _ => ⟨rfl,rfl,θp⟩,fun g n hn => ?_⟩
    obtain ⟨q,p,elev,ex⟩:=packets g.toAlgHom n hn
    rw [Window.loss,ite_eq_right (show 0<w.t from tp).ne']
    refine ⟨q,p,elev,ex.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
     (le_max_right ..) w.cost_nn))⟩
    rw [mul_assoc,w.later_cost tp]; exact le_rfl
  refine ⟨.anchor,fun _ => rfl,fun ha => (a ha).elim,fun g n hn => ?_⟩
  obtain ⟨q,p,elev,ex⟩:=start g.toAlgHom n hn
  rw [Window.loss,ite_eq_left (show Window.anchor.t=0 from rfl),Window.anchor_cost,mul_one,
   Slot.ell,Slot.μ,show (Window.anchor.slot g).m=1 from rfl,
   Nat.cast_one,one_mul,one_mul,sub_zero]
  exact ⟨q,p,elev,ex.trans (le_max_left ..)⟩
 choose w anchor valid ready using get
 exact ⟨⟨e,b,D,hD,T,(h T le_rfl).1,w,fun n => anchor 0 n rfl, @valid,ready⟩⟩
def Separate (S:Finset ℝ):=
 (S:Set ℝ).Pairwise (fun x y => 3 ≤ |x-y|)
lemma Separate.gap {S} (h:Separate S) {x y} (hx:x∈S) (hy:y∈S) (lt:x<y):
  x+3≤y:=by
 have k:3 ≤ |x-y| := h hx hy lt.ne
 rw [abs_of_neg (by linarith)] at k; linarith
private lemma Separate.decay {S} (h:Separate S) {a} (lo : ∀ t∈S,a≤t):
  ∑ t∈S,exp (-t/3)≤2*exp (-a/3):=by
 induction S using Finset.induction_on_min generalizing a with
 | empty => rw [Finset.sum_empty]; positivity
 | insert t S lt ih =>
   have mt:=Finset.mem_insert_self t S
   have sub:=Finset.subset_insert t S
   rw [Finset.sum_insert (fun m => (lt t m).false)]
   apply le_trans (add_le_add le_rfl (ih (h.mono sub)
    (fun x m => h.gap mt (sub m) (lt x m))))
   have d:2*exp (-(t+3)/3)≤exp (-t/3):=by
    rw [show -t/3=3/3 + -(t+3)/3 by ring,Real.exp_add]
    gcongr
    linarith only [Real.add_one_le_exp (3/3)]
   have d':exp (-t/3)≤exp (-a/3):=Real.exp_le_exp.mpr (by linarith only [lo t mt])
   linarith only [d,d']
variable {K:Type} [Field K] [NumberField K] [Places K]
 (c:Calendar K) {s:Finset ℝ}
lemma T3:3≤c.T:=by linarith only [one_le_dg (K:=K),c.large]
lemma Tpos:0<c.T:=by linarith only [c.T3]
def θ (t n):=(c.w t n).θ
variable {t:ℝ} {n:ℕ}
lemma theta (a:Allowed c.T t n):0<c.θ t n∧c.θ t n<exp (-5*t):=
 ⟨(c.valid a).2.2,(c.w t n).tiny.trans_le (by rw [(c.valid a).1])⟩
lemma amp (a:Allowed c.T t n):(c.w t n).amp=amplitude t n:=by
 rw [Window.amp,amplitude,(c.valid a).1,(c.valid a).2.1]
lemma cost (a:Allowed c.T t n):(c.w t n).cost=t*amplitude t n^2:=by
 have tp:0<(c.w t n).t:=by rw [(c.valid a).1]; exact c.Tpos.trans_le a.1
 rw [Window.later_cost _ tp,(c.valid a).1,c.amp a]
def plan (m:ℝ → ℕ) (g:ℝ → Gal(K/ℚ)):Plan K:=
 fun t => (c.w t (m t)).slot (if t=0 then 1 else g t)
lemma plan_zero (m g):c.plan m g 0=Window.anchor.slot 1:=by
 rw [plan,ite_eq_left rfl,c.anchor]
variable {m:ℝ → ℕ}
lemma narrow (h : ∀ᶠ t in atTop,Allowed c.T t (m t)):
  Tendsto (fun t => c.θ t (m t)) atTop (nhds 0):=
 tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds exp_lim
  (h.mono fun _ a => (c.theta a).1.le) (h.mono fun _ a => (c.theta a).2.le)
lemma plan_later (g) (a:Allowed c.T t (m t)):
  c.plan m g t=(c.w t (m t)).slot (g t):=by
 rw [plan,ite_eq_right (c.Tpos.trans_le a.1).ne']
variable (later : ∀ t∈s,Allowed c.T t (m t))
include later
lemma notin:0∉s:=fun i => c.Tpos.not_ge (later 0 i).1
lemma test (g):(c.plan m g).test (insert 0 s)=unitBand 0 0 1 +
  ∑ t∈s,amplitude t (m t)•unitBand (c.θ t (m t)) t (g t):=by
 rw [Plan.test_insert _ (c.notin later),c.plan_zero,Window.test,Window.anchor_amp,one_smul]
 congr 1
 exact Finset.sum_congr rfl (fun t i => by
  rw [c.plan_later g (later t i),Window.test,c.amp (later t i),(c.valid (later t i)).1]
  rfl)
lemma total:
  (∑ t∈insert 0 s,(c.w t (m t)).cost)=1 + ∑ t∈s,t*amplitude t (m t)^2:=by
 rw [Finset.sum_insert (c.notin later),c.anchor,Window.anchor_cost]
 exact congrArg (1 + ·) (Finset.sum_congr rfl (fun t i => c.cost (later t i)))
lemma time (i:t∈insert 0 s):(c.w t (m t)).t=t:=by
 rcases Finset.mem_insert.mp i with rfl|i
 · rw [c.anchor]; rfl
 exact (c.valid (later t i)).1
lemma slack (i:t∈insert 0 s) (tp:0<t):
  1536*dg K≤(c.w t (m t)).t:=by
 rw [c.time later i]
 exact c.large.trans (later _ ((Finset.mem_insert.mp i).resolve_left tp.ne')).1
variable (sep:Separate s) (g:ℝ → Gal(K/ℚ))
include sep
lemma separate:Separate (insert 0 s):=by
 intro x hx y hy ne
 rcases Finset.mem_insert.mp hx with rfl|hx <;> rcases Finset.mem_insert.mp hy with rfl|hy
 · exact (ne rfl).elim
 · simpa [zero_sub] using (show 3 ≤ |y| from c.T3.trans ((later y hy).1.trans (le_abs_self y)))
 · simpa using c.T3.trans ((later x hx).1.trans (le_abs_self x))
 · exact sep hx hy ne
lemma plan_ready:(c.plan m g).Ready (insert 0 s) c.e c.basis
  (fun t => (c.w t (m t)).loss) (fun t => c.C*(c.w t (m t)).cost) where
 zero:=Finset.mem_insert_self ..
 nn t i:=by rw [← c.time later i]; exact Window.nn _
 slot t _:=c.ready t _ _
 pair t i t' j h:=by
  apply Window.sep
  rw [c.time later i,c.time later j]; exact (c.separate later sep).gap i j h
 starts t i _:=by
  simpa [plan,Window.slot,c.time later i,div_eq_mul_inv] using (c.w t (m t)).a
 pay t i tp:=by
  rw [c.plan_zero,Window.anchor_μ]
  simpa only [plan,c.time later i] using! Window.pay _ _ (c.slack later i tp)
lemma rate:(c.plan m g).rate (insert 0 s)*dg K≤8:=by
 rw [Plan.rate,div_mul_cancel₀ _ dg_pos.ne']
 calc
  _ ≤ ∑ t∈insert 0 s,4*exp (-t/3):=Finset.sum_le_sum (fun t i =>
   (Window.μ_decay _ _).trans (by
    rw [c.time later i]
    gcongr 4*exp ?_
    linarith only [(c.plan_ready later sep g).nn t i]))
  _≤_:=by
   rw [← Finset.mul_sum]
   have d:=(c.separate later sep).decay (c.plan_ready later sep g).nn
   norm_num at d
   linarith only [d]
variable [IsGalois ℚ K]
lemma l2:
  l2Sq ((c.plan m g).test (insert 0 s)) ≤
   2*(1 + ∑ t∈s,t*amplitude t (m t)^2):=by
 rw [Plan.l2 (c.plan_ready later sep g).spaced, ← c.total later,Finset.mul_sum]
 exact Finset.sum_le_sum fun _ _ => Window.l2 _ _
omit [IsGalois ℚ K] in
lemma errors {a} (lo : ∀ t∈s,a≤t):
  ∑ t∈(insert 0 s),((c.plan m g) t).error t ((c.plan m g).rate (insert 0 s)) (c.w t (m t)).loss ≤
   160*exp (-a/3):=by
 rw [Finset.sum_insert (c.notin later),c.anchor]
 have eq:((c.plan m g) 0).error 0 ((c.plan m g).rate (insert 0 s)) Window.anchor.loss=0:=by
  simp [Slot.error,Window.loss,Window.anchor,friction]
 rw [eq,zero_add]
 calc
  _ ≤ ∑ t∈s,80*exp (-t/3):=Finset.sum_le_sum (fun t i => by
   have wt:=(c.valid (later t i)).1
   have tp:0<(c.w t (m t)).t:=wt.symm ▸ c.Tpos.trans_le (later t i).1
   simpa only [wt,c.plan_later g (later t i)] using
    Window.error _ (g t) (c.rate later sep g) tp)
  _≤_:=by rw [← Finset.mul_sum]; linarith only [sep.decay lo]
lemma fine:
  ∃ N q,Stream.Terms (c.plan m g) (insert 0 s) c.e c.basis (fun t => (c.w t (m t)).loss)
    (fun t => c.C*(c.w t (m t)).cost) N q ∧
   ∀ a,(∀ t∈s,a≤t) →
    dg K * pSum K (cut K) ((c.plan m g).test (insert 0 s)) ((c.plan m g).test (insert 0 s)) ≤
     (∑ t∈(insert 0 s),((c.plan m g) t).pole ((c.plan m g).rate (insert 0 s))) +
     (((c.plan m g) 0).excess (q 0)+c.C * ∑ t∈s,(c.w t (m t)).cost) +
     160*exp (-a/3):=by
 obtain ⟨N,q,h,ar⟩:=(c.plan_ready later sep g).bound
 refine ⟨N,q,h,fun a lo => ar.trans (add_le_add (add_le_add le_rfl ?_)
  (c.errors later sep g lo))⟩
 rw [Finset.sum_insert (c.notin later),Finset.mul_sum]
 exact add_le_add le_rfl (Finset.sum_le_sum (fun t i => h.ht t (Finset.mem_insert_of_mem i)))
lemma bound:
  let l:=c.plan m g
  let u:=insert 0 s
  dg K * pSum K (cut K) (l.test u) (l.test u) ≤
   (∑ t∈u,(l t).pole (l.rate u)) +
    (c.C+22)*(1 + ∑ t∈s,t*amplitude t (m t)^2):=by
 obtain ⟨_,q,h,ar⟩:=c.fine later sep g
 apply (ar _ (fun t i => (later t i).1)).trans
 have h₀:=h.ht 0 (Finset.mem_insert_self ..)
 rw [c.anchor,Window.anchor_cost,mul_one] at h₀
 have e:160*exp (-c.T/3)≤22:=by
  rw [neg_div,Real.exp_neg, ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (c.T/3),c.large,one_le_dg (K:=K)]
 rw [← c.total later,Finset.sum_insert (f:=fun t => (c.w t (m t)).cost) (c.notin later),
  c.anchor,Window.anchor_cost]
 have p:0 ≤ ∑ t∈s,(c.w t (m t)).cost:=Finset.sum_nonneg fun _ _ => Window.cost_nn _
 linear_combination h₀+e+22*p
end Calendar
end CurveBSD.BSD.P1.Bands
end
section
open Filter
namespace CurveBSD.BSD.P1.Bands
open Filter Set
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
private def Uniform [Places K] (R:ℝ):Prop:=
 ∀ f:Gal(K/ℚ) → ℝ → ℝ,BVTest f → ∀ E,0≤E →
  dg K * pSum K (cut K) f f≤dg K * (mass f (1/2)*mass f (-1/2))+E →
  -R*l2Sq f-E≤weil K f
private lemma uniform [Places K] : ∃ R:ℝ,0<R∧Uniform K R:=by
 obtain ⟨C,hC,y⟩:=yTerm_lower
 refine ⟨C + ∑' j : ↥((cut K)ᶜ),primeWeight j,add_pos_of_pos_of_nonneg hC
  (tsum_nonneg fun j => (primeWeight_pos _).le),fun f hf E nn le => ?_⟩
 have p : pSum K (cut K) f f ≤ mass f (1/2) * mass f (-1/2) + E := by
  apply (mul_le_mul_iff_right₀ (dg_pos (K:=K))).mp
  rw [mul_add]
  exact le.trans (add_le_add le_rfl (le_mul_of_one_le_left nn one_le_dg))
 rw [hf.weil_eq]
 linarith only [p,y K f hf,hf.pTerm_le_pSum_add (tail K)]
variable {K}
private lemma Uniform.result [Places K] {R A V:ℝ} (r:0<R) (u:Uniform K R)
  (nn:0≤A*V)
  {f:Gal(K/ℚ) → ℝ → ℝ} (bv:BVTest f) (l2:l2Sq f≤2*V)
  (p:dg K * pSum K (cut K) f f≤dg K * (mass f (1/2)*mass f (-1/2))+A*V):
  -(2*R+A)*V≤weil K f:=by
 linear_combination (u f bv _ nn p)+(mul_le_mul_of_nonneg_left l2 r.le)
private lemma Plan.pole_le (L:Plan K) (S:Finset ℝ):
  ∑ t∈S,(L t).pole (L.rate S) ≤
   dg K * (mass (L.test S) (1/2)*mass (L.test S) (-1/2)):=by
 rw [Plan.mass_plus,Plan.mass_minus, ← mul_assoc,mul_div_cancel₀ _ dg_pos.ne',
  mul_comm (∑ _∈_,_),Finset.mul_sum]
 exact Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right
  (sub_le_self _ (div_nonneg (L t).μ_pos.le dg_pos.le)) (L t).ell_pos.le)
lemma Calendar.weil_bound [Places K] (c:Calendar K):
  ∃ C:ℝ,0<C ∧ ∀ (s:Finset ℝ) (m:ℝ → ℕ),(∀ t∈s,Allowed c.T t (m t)) →
   Separate s → ∀ g:ℝ → Gal(K/ℚ),
    -C*(1 + ∑ t∈s,t*amplitude t (m t)^2) ≤
     weil K (unitBand 0 0 1 + ∑ t∈s,amplitude t (m t)•unitBand (c.θ t (m t)) t (g t)):=by
 obtain ⟨R,hR,u⟩:=uniform K
 have:=c.pos
 refine ⟨2*R+(c.C+22),by positivity,fun s m later sep g => ?_⟩
 rw [← c.test later]
 apply u.result hR _ ((c.plan m g).bv _) (c.l2 later sep g)
 · exact (c.bound later sep g).trans (add_le_add (Plan.pole_le ..) le_rfl)
 · rw [← c.total later]
   exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Window.cost_nn _)
namespace Two
variable [Places K] (c:Calendar K) {t:ℝ} {n:ℕ}
 (ht:Allowed c.T t n) (g:Gal(K/ℚ))
include ht
omit [IsGalois ℚ K] in
private lemma sep:((Window.anchor.slot (1:Gal(K/ℚ)))).band.b≤((Window.slot (c.w t n) g)).band.a:=
 Window.sep _ _ (by simpa [Window.anchor,(c.valid ht).1] using (c.T3.trans ht.1))
omit [IsGalois ℚ K] in
private lemma sepN:((Window.anchor.slot (1:Gal(K/ℚ)))).band.b≤((Window.slot (Window.narrow (c.w t n)) g)).band.a:=
 Window.sep _ _ (by simpa [Window.narrow,Window.anchor,(c.valid ht).1] using (c.T3.trans ht.1))
private lemma pair:
  dg K * pSum K (cut K) ((Window.anchor.slot (1:Gal(K/ℚ)))).test ((Window.slot (c.w t n) g)).test ≤
   (((Window.slot (c.w t n) g)).μ*((Window.anchor.slot (1:Gal(K/ℚ)))).ell+((Window.anchor.slot (1:Gal(K/ℚ)))).μ*((Window.slot (c.w t n) g)).ell)/dg K+(c.C+22)*(1+t*amplitude t n^2):=by
 let m (_:ℝ):=n
 have late : ∀ x∈({t}:Finset ℝ),Allowed c.T x (m x):=by simpa using ht
 have h:=c.bound late (by simp [Calendar.Separate]) (fun _ => g)
 dsimp only at h
 rw [Plan.test_insert _ (c.notin late),Plan.test_singleton,Plan.rate,
  Finset.sum_insert (c.notin late),Finset.sum_insert (c.notin late),
  Finset.sum_singleton,Finset.sum_singleton,Finset.sum_singleton,
  c.plan_zero,c.plan_later _ (late t (by simp))] at h
 rw [Slot.prime_two (sep c ht g),Slot.pole,Slot.pole] at h
 dsimp only [m] at h
 linear_combination h
omit ht [IsGalois ℚ K] in
private lemma surplus:
  (((Window.slot (c.w t n) g)).μ*((Window.anchor.slot (1:Gal(K/ℚ)))).ell+((Window.anchor.slot (1:Gal(K/ℚ)))).μ*((Window.slot (c.w t n) g)).ell)/dg K ≤
   (((Window.slot (Window.narrow (c.w t n)) g)).μ*((Window.anchor.slot (1:Gal(K/ℚ)))).ell+((Window.anchor.slot (1:Gal(K/ℚ)))).μ*((Window.slot (Window.narrow (c.w t n)) g)).ell)/dg K+6:=by
 rw [add_comm _ (6:ℝ), ← sub_le_iff_le_add, ← sub_div]
 apply (div_le_iff₀ dg_pos).mpr
 have a1:((Window.anchor.slot (1:Gal(K/ℚ)))).ell≤1:=by
  simpa [Window.anchor] using Window.ell Window.anchor (1:Gal(K/ℚ))
 have a0:=((Window.anchor.slot (1:Gal(K/ℚ)))).ell_pos
 have nn:=((c.w t n)).small.1
 have h:((c.w t n)).m*((c.w t n)).θ≤2:=
  le_trans (mul_le_mul_of_nonneg_left (((c.w t n)).tiny.le.trans (Real.exp_le_exp.mpr
   (show -5*((c.w t n)).t ≤ -((c.w t n)).t/2 by linarith only [((c.w t n)).nn]))) ((c.w t n)).mpos.le)
   ((c.w t n)).amp_le
 have hm:=mul_le_mul (((c.w t n)).narrow_μ g) a1 a0.le (by positivity)
 rw [Window.anchor_μ]
 linarith only [h,hm,((c.w t n)).narrow_ell g,one_le_dg (K:=K)]
private lemma prime:
  dg K * pSum K (cut K) ((Window.anchor.slot (1:Gal(K/ℚ)))).test ((Window.slot (Window.narrow (c.w t n)) g)).test ≤
   (((Window.slot (Window.narrow (c.w t n)) g)).μ*((Window.anchor.slot (1:Gal(K/ℚ)))).ell+((Window.anchor.slot (1:Gal(K/ℚ)))).μ*((Window.slot (Window.narrow (c.w t n)) g)).ell)/dg K+(c.C+28)*(1+t*amplitude t n^2):=by
 have le:pSum K (cut K) ((Window.anchor.slot (1:Gal(K/ℚ)))).test ((Window.slot (Window.narrow (c.w t n)) g)).test≤pSum K (cut K) ((Window.anchor.slot (1:Gal(K/ℚ)))).test ((Window.slot (c.w t n) g)).test:=by
  have add:=((Window.anchor.slot (1:Gal(K/ℚ)))).bv.pSum_add_right (((Window.slot (c.w t n) g)).bv.sub ((Window.slot (Window.narrow (c.w t n)) g)).bv) ((Window.slot (Window.narrow (c.w t n)) g)).bv (cut K)
  rw [sub_add_cancel] at add
  rw [add]
  exact le_add_of_nonneg_left (pSum_nonneg ((Window.anchor.slot (1:Gal(K/ℚ)))).nonneg
   (sub_nonneg.mpr (((c.w t n)).narrow_test g)) _)
 refine ((mul_le_mul_of_nonneg_left le dg_pos.le).trans (pair c ht g)).trans ?_
 linarith only [surplus (t:=t) (n:=n) c g,
  mul_nonneg (c.Tpos.trans_le ht.1).le (sq_nonneg (amplitude t n))]
private lemma bound:
  let f:=((Window.anchor.slot (1:Gal(K/ℚ)))).test+((Window.slot (Window.narrow (c.w t n)) g)).test
  dg K * pSum K (cut K) f f≤dg K * (mass f (1/2)*mass f (-1/2))+(c.C+28)*(1+t*amplitude t n^2):=by
 dsimp only
 rw [Slot.prime_two (sepN c ht g)]
 refine (prime c ht g).trans (add_le_add ?_ le_rfl)
 rw [((Window.anchor.slot (1:Gal(K/ℚ)))).bv.mass_add ((Window.slot (Window.narrow (c.w t n)) g)).bv,((Window.anchor.slot (1:Gal(K/ℚ)))).bv.mass_add ((Window.slot (Window.narrow (c.w t n)) g)).bv,
  Slot.mass_plus,Slot.mass_plus,Slot.mass_minus,Slot.mass_minus]
 have:=dg_pos (K:=K)
 field_simp
 linear_combination mul_nonneg ((Window.slot (Window.narrow (c.w t n)) g)).ell_pos.le ((Window.slot (Window.narrow (c.w t n)) g)).μ_pos.le +
  mul_nonneg ((Window.anchor.slot (1:Gal(K/ℚ)))).ell_pos.le ((Window.anchor.slot (1:Gal(K/ℚ)))).μ_pos.le
private lemma l2:l2Sq (((Window.anchor.slot (1:Gal(K/ℚ)))).test+((Window.slot (Window.narrow (c.w t n)) g)).test)≤2*(1+t*amplitude t n^2):=by
 rw [Slot.l2_two (sepN c ht g),Slot.l2,Slot.l2,mul_add, ← c.cost ht]
 apply add_le_add
 · have h:=Window.anchor.l2 (1:Gal(K/ℚ))
   rw [Window.anchor_cost] at h
   exact h
 exact ((c.w t n)).narrow.l2 g
private lemma result {R} (hR:0<R) (u:Uniform K R):
  -(2*R+(c.C+28))*(1+t*amplitude t n^2)≤weil K
   (unitBand 0 0 1+amplitude t n•unitBand 0 t g):=by
 have eq:((Window.anchor.slot (1:Gal(K/ℚ)))).test+((Window.slot (Window.narrow (c.w t n)) g)).test=unitBand 0 0 1+amplitude t n•unitBand 0 t g:=by
  rw [Window.test,Window.test,Window.anchor_amp,one_smul,Window.narrow_amp,
   c.amp ht]
  simp [Window.anchor,Window.narrow,(c.valid ht).1]
 rw [← eq]
 have:=c.pos
 have:=c.Tpos.trans_le ht.1
 exact u.result hR (by positivity) (((Window.anchor.slot (1:Gal(K/ℚ)))).bv.add ((Window.slot (Window.narrow (c.w t n)) g)).bv) (l2 c ht g)
  (bound c ht g)
end Two
lemma Calendar.weil_two [Places K] (c:Calendar K):
  ∃ C:ℝ,0<C ∧ ∀ t n,Allowed c.T t n → ∀ g:Gal(K/ℚ),
   -C*(1+t*amplitude t n^2) ≤
    weil K (unitBand 0 0 1+amplitude t n•unitBand 0 t g):=by
 obtain ⟨R,hR,u⟩:=uniform K
 have:=c.pos
 exact ⟨2*R+(c.C+28),by positivity,fun t n ht g => Two.result c ht g hR u⟩
open Real (exp)
private lemma next_pow {x:ℝ} (hx:1≤x):
  ∃ k:ℕ,x≤2^k∧(2:ℝ)^k<2*x:=by
 obtain ⟨k,lo,hi⟩:=exists_nat_pow_near hx (show (1:ℝ)<2 by norm_num)
 rcases lo.eq_or_lt with eq|lt
 · exact ⟨k,eq.ge,by linarith⟩
 exact ⟨k+1,hi.le,by rw [pow_succ']; linarith⟩
private lemma choose_band (T:ℝ) : ∀ᶠ t in atTop, ∀ r∈Icc 1 t,
  ∃ n:ℕ,Allowed T t n∧1≤r*amplitude t n∧r*amplitude t n<2:=by
 have limit:Tendsto (fun t => exp (t/2)/(t/2)^4) atTop atTop:=
  (Real.tendsto_exp_div_pow_atTop 4).comp (tendsto_id.atTop_div_const (by norm_num))
 filter_upwards [eventually_ge_atTop T,limit.eventually (eventually_ge_atTop 16)]
  with t ht big r hr
 have rp:=zero_lt_one.trans_le hr.1
 have tp:=rp.trans_le hr.2
 have le:t^3≤exp (t/2)/r:=by
  rw [le_div_iff₀ rp]
  rw [le_div_iff₀ (by positivity)] at big
  linear_combination big+mul_le_mul_of_nonneg_left hr.2 (pow_nonneg tp.le 3)
 obtain ⟨k,hi,lo⟩:=next_pow ((one_le_pow₀ (hr.1.trans hr.2)).trans le)
 let n:=2^k
 have cast:(n:ℝ)=2^k:=by simp [n]
 have amp:r*amplitude t n=2^k/(exp (t/2)/r):=by
  rw [amplitude,cast,neg_div,Real.exp_neg]
  field_simp
 have up:r*amplitude t n<2:=by
  rw [amp,div_lt_iff₀ (by positivity)]
  exact lo
 refine ⟨n,⟨ht,⟨k,rfl⟩, ?_, ?_⟩, ?_,up⟩
 · rw [cast]; exact le.trans hi
 · exact (le_mul_of_one_le_left (by unfold amplitude; positivity) hr.1).trans up.le
 · rw [amp,le_div_iff₀ (by positivity),one_mul]; exact hi
variable (K)
lemma weil_two_band:
  ∃ C:ℝ,0<C ∧ ∀ᶠ t in atTop, ∃ b∈Ico (1:ℝ) 2, ∀ g:Gal(K/ℚ),
   -C*(1+t)≤weil K (unitBand 0 0 1+b•unitBand 0 t g):=by
 obtain ⟨_⟩:=Places.nonempty K
 obtain ⟨c⟩:=Calendar.exists_calendar K
 obtain ⟨C,pos,h⟩:=c.weil_two
 refine ⟨4*C,by positivity, ?_⟩
 filter_upwards [choose_band c.T,eventually_ge_atTop 1] with t get ht
 obtain ⟨n,a,lo,hi⟩:=get 1 ⟨le_rfl,ht⟩
 rw [one_mul] at lo hi
 refine ⟨_,⟨lo,hi⟩,fun g => le_trans ?_ (h t n a g)⟩
 have sq:=pow_le_pow_left₀ (zero_le_one.trans lo) hi.le 2
 linarith only [mul_le_mul_of_nonneg_left sq
  (mul_nonneg pos.le (zero_le_one.trans ht)),pos]
lemma weil_many_band:
  ∃ (C T:ℝ) (b θ:ℝ → ℝ),0<C ∧
   (∀ t,T≤t → 1≤t*b t∧t*b t≤2) ∧
   (∀ t,θ t∈Icc 0 (1/100))∧Tendsto θ atTop (nhds 0) ∧
   ∀ s:Finset ℝ,(∀ t∈s,T≤t) →
    (s:Set ℝ).Pairwise (fun x y => 3 ≤ |x-y|) → ∀ g:ℝ → Gal(K/ℚ),
    -C*(1 + ∑ t∈s,t*b t^2) ≤
     weil K (unitBand 0 0 1 + ∑ t∈s,b t•unitBand (θ t) t (g t)):=by
 obtain ⟨_⟩:=Places.nonempty K
 obtain ⟨c⟩:=Calendar.exists_calendar K
 obtain ⟨C,pos,h⟩:=c.weil_bound
 obtain ⟨T,get⟩:=eventually_atTop.1 ((choose_band c.T).and (eventually_ge_atTop 1))
 choose! m allowed lo hi using
  fun t ht => (get t ht).1 t ⟨(get t ht).2,le_rfl⟩
 exact ⟨C,T,(fun t => amplitude t (m t)),(fun t => c.θ t (m t)),pos,
  fun t ht => ⟨lo t ht,(hi t ht).le⟩,fun _ => Window.small _,
  c.narrow ((eventually_ge_atTop T).mono allowed),
  fun s late => h s m (fun t i => allowed t (late t i))⟩
end CurveBSD.BSD.P1.Bands
end
end
section
open Filter
namespace CurveBSD.BSD.P1
open Filter Set
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
lemma weil_two_band:
  ∃ C:ℝ,0<C ∧ ∀ᶠ t in atTop, ∃ b∈Ico (1:ℝ) 2, ∀ g:Gal(K/ℚ),
   -C*(1+t)≤weil K (unitBand 0 0 1+b•unitBand 0 t g):=by
 exact Bands.weil_two_band K
lemma weil_many_band:
  ∃ (C T:ℝ) (b θ:ℝ → ℝ),0<C ∧
   (∀ t,T≤t → 1≤t*b t∧t*b t≤2) ∧
   (∀ t,θ t∈Icc 0 (1/100))∧Tendsto θ atTop (nhds 0) ∧
   ∀ s:Finset ℝ,(∀ t∈s,T≤t) →
    (s:Set ℝ).Pairwise (fun x y => 3 ≤ |x-y|) → ∀ g:ℝ → Gal(K/ℚ),
    -C*(1 + ∑ t∈s,t*b t^2) ≤
     weil K (unitBand 0 0 1 + ∑ t∈s,b t•unitBand (θ t) t (g t)):=by
 exact Bands.weil_many_band K
end CurveBSD.BSD.P1
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P1.Location
open Common Filter Set
open scoped ComplexConjugate
lemma unitBand_shift {G:Type} (θ t:ℝ) (g:G):
  unitBand θ t g=fun h x ↦ unitBand θ 0 g h (x-t):=by
 funext h x
 by_cases hg:h=g
 · simp [hg,unitBand_self]
 · simp [unitBand_eq_zero _ _ hg]
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
private def M (s:ℂ):ℂ:=
 (Nat.card Gal(K/ℚ):ℂ)⁻¹^2*bandMellin 0 s*bandMellin 0 (1-s)
omit [IsGalois ℚ K] in
private lemma M_ne {s:ℂ} (hs:InStrip s):M K s≠0:=
 mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (NeZero.ne _)))
  (bandMellin_ne_zero (by norm_num) hs.2))
  (bandMellin_ne_zero (by norm_num) (inStrip_one_sub.mpr hs).2)
omit [IsGalois ℚ K] in
private lemma mixed (g:Gal(K/ℚ)) (t:ℝ) (r:Irr Gal(K/ℚ)) (s:ℂ):
  weilH r (unitBand 0 t g⁻¹) (unitBand 0 0 1) s =
   M K s*r.char g*Complex.exp ((s-1/2)*t):=by
 rw [weilH,fourier_unitBand,fourier_unitBand,inv_inv,inv_one,map_one,
  Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,
  Matrix.mul_smul,mul_one,Matrix.trace_smul,Matrix.trace_smul,Irr.trace_matrix]
 simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,smul_eq_mul,
  ← starRingEnd_apply,map_mul,map_inv₀,map_natCast, ← bandMellin_conj,map_sub,
  map_one,starRingEnd_self_apply,M]
 ring
private def coeff (z:ℂ):Gal(K/ℚ) → ℂ:=
 ∑ r:Irr Gal(K/ℚ),((signedOrder r (z+1/2):ℂ)*M K (z+1/2))•r.char
private lemma project (r:Irr Gal(K/ℚ)) (z:ℂ):
  r.coeff (coeff K z)=signedOrder r (z+1/2)*M K (z+1/2):=by
 classical
 simp [coeff,Irr.coeff_char]
private lemma ne_coeff {z:ℂ} {g:Gal(K/ℚ)} (h:coeff K z g≠0):
  ∃ r:Irr Gal(K/ℚ),signedOrder r (z+1/2)≠0:=by
 by_contra! h'
 exact h (by simp [coeff,h',-one_div])
private lemma coeff_bound (z:ℂ) (g:Gal(K/ℚ)) (h:coeff K z g≠0):
  z.re≤1/2:=by
 obtain ⟨_,hr⟩:=ne_coeff K h
 have:=(inStrip_of_signedOrder_ne_zero hr).2
 simp at this
 linarith
private lemma coeff_real (x:ℝ):
  ∑ g,coeff K x g=0:=by
 have h:=project K 1 x
 rw [Irr.coeff_apply] at h
 have hn:signedOrder (K:=K) 1 (x+1/2)=0:=by
  simpa using signedOrder_one_real (K:=K) (x+1/2)
 simpa [hn,-one_div] using h
private lemma coeff_finite (R:ℝ):
  {z:ℂ | ‖z‖ ≤ R ∧ ∃ g,coeff K z g≠0}.Finite:=by
 suffices ∀ᶠ z in cofinite, ∀ r:Irr Gal(K/ℚ), ‖z‖ ≤ R → signedOrder r (z+1/2)=0 by
  rw [← compl_compl {z | _}, ← mem_cofinite]
  filter_upwards [this] with z hz
  rintro ⟨hR,g,hg⟩
  obtain ⟨r,hr⟩:=ne_coeff K hg
  exact hr (hz r hR)
 rw [eventually_all]
 intro r
 have hs:=(Equiv.addRight (1/2:ℂ)).summable_iff.mpr (signedOrder_summable r)
 filter_upwards [hs.tendsto_cofinite_zero.eventually
  (gt_mem_nhds (show 0<1/(1+|R|)^2 by positivity))] with z hz
 intro hR
 by_contra hne
 change |(signedOrder r (z+1/2):ℝ)| / (1 + |(z+1/2).im|)^2<_ at hz
 rw [show (z+1/2).im=z.im by simp] at hz
 refine (not_le.mpr hz) ?_
 gcongr ?_/(1 + ?_)^2
 · exact_mod_cast Int.one_le_abs hne
 · exact (Complex.abs_im_le_norm z).trans (hR.trans (le_abs_self _))
private lemma coeff_series (g:Gal(K/ℚ)) (t:ℝ):
  HasSum (fun z ↦ coeff K z g*Complex.exp (z*t))
   (∑ r,weilSum r (unitBand 0 t g⁻¹) (unitBand 0 0 1)):=by
 have hs:=hasSum_sum fun r (_:r∈Finset.univ) ↦
  (Equiv.addRight (1/2:ℂ)).hasSum_iff.mpr
   ((unitBand_bvTest 0 t g⁻¹).hasSum_weilSum (unitBand_bvTest 0 0 1) r)
 refine hs.congr_fun (fun z ↦ ?_)
 rw [coeff,Finset.sum_apply,Finset.sum_mul]
 refine Finset.sum_congr rfl fun r _ ↦ ?_
 simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,Equiv.coe_addRight,
  mixed,add_sub_cancel_right,mul_assoc]
private lemma coeff_summable (g:Gal(K/ℚ)):
  Summable (fun z ↦ coeff K z g):=by
 simpa using (coeff_series K g 0).summable
private lemma sum_smul (r:Irr Gal(K/ℚ)) (b:ℝ) (f h:Gal(K/ℚ) → ℝ → ℝ):
  weilSum r (b•f) h=b*weilSum r f h:=by
 rw [weilSum,weilSum, ← tsum_mul_left]
 refine tsum_congr fun s ↦ ?_
 rw [weilH,fourier_smul, ← Complex.coe_smul,Matrix.smul_mul,Matrix.trace_smul,
  smul_eq_mul,weilH]
 ring
private lemma sum_smul_right (r:Irr Gal(K/ℚ)) (b:ℝ) (f h:Gal(K/ℚ) → ℝ → ℝ):
  weilSum r f (b•h)=b*weilSum r f h:=by
 rw [weilSum_conj,sum_smul,map_mul,Complex.conj_ofReal, ← weilSum_conj]
private lemma weil_smul (b:ℝ) (f:Gal(K/ℚ) → ℝ → ℝ):
  weil K (b•f)=b^2*weil K f:=by
 apply Complex.ofReal_injective
 simp only [Complex.ofReal_mul,Complex.ofReal_pow,ofReal_weil,sum_smul,sum_smul_right,
  ← Finset.mul_sum]
 ring
private def v (g:Gal(K/ℚ)) (t:ℝ):=
 ∑' z,coeff K z g*Complex.exp (z*t)
private lemma cross (g:Gal(K/ℚ)) (t b:ℝ):
  (weil K (unitBand 0 0 1+b•unitBand 0 t g⁻¹):ℂ) =
   ↑(b^2*weil K (unitBand 0 0 g⁻¹)+weil K (unitBand 0 0 1):ℝ)+b*v K g t:=by
 rw [add_comm,((unitBand_bvTest 0 t g⁻¹).smul b).weil_add (unitBand_bvTest _ _ _),
  weil_smul,Complex.ofReal_add]
 refine congrArg₂ (fun x y:ℂ => x+y) ?_ ?_
 · rw [unitBand_shift,weil_shift]
 · simp only [v,sum_smul, ← Finset.mul_sum,(coeff_series K g t).tsum_eq]
private lemma initial (T:ℝ):
  ∃ B:ℝ, ∀ (g:Gal(K/ℚ)) (t:ℝ),0≤t → t≤T → ‖v K g t‖ ≤ B:=by
 let C (g) := ∑' z, ‖coeff K z g‖ * Real.exp (T/2)
 obtain ⟨B,hB⟩:=(finite_range C).bddAbove
 refine ⟨B,fun g t ht hT ↦ le_trans ?_ (hB (mem_range_self g))⟩
 refine tsum_of_norm_bounded
  (((coeff_summable K g).norm.mul_right _).hasSum) (fun z ↦ ?_)
 by_cases h:coeff K z g=0
 · simp [h]
 simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
  Complex.ofReal_im,mul_zero,sub_zero]
 gcongr
 linarith only [mul_le_mul_of_nonneg_right (coeff_bound K z g h) ht,hT]
open scoped ComplexOrder in
private lemma coeff_lower:
  ∃ C:ℝ, ∀ (g:Gal(K/ℚ)) (t:ℝ),0≤t →
   ((-C*(1+t):ℝ):ℂ)≤v K g t:=by
 obtain ⟨C,hC,hc⟩:=weil_two_band K
 obtain ⟨T,hT⟩:=eventually_atTop.1 hc
 obtain ⟨A,hA⟩:=(finite_range fun g ↦ weil K (unitBand 0 0 g)).bddAbove
 have ha (g):weil K (unitBand 0 0 g) ≤ |A| :=
  (hA (mem_range_self g)).trans (le_abs_self _)
 obtain ⟨B,hB⟩:=initial K T
 let D:=max (C+5 * |A|) B
 have hd:C+5 * |A| ≤ D:=le_max_left ..
 have hd0:0≤D:=le_trans (by positivity) hd
 refine ⟨D,fun g t ht ↦ ?_⟩
 have him:0=(v K g t).im:=by
  simpa only [Complex.ofReal_one,one_mul,Complex.add_im,Complex.ofReal_im,zero_add]
   using congrArg Complex.im (cross K g t 1)
 refine ⟨?_,him⟩
 rw [Complex.ofReal_re]
 rcases le_total T t with h|h
 · obtain ⟨b,⟨lo,hi⟩,hb⟩:=hT t h
   have he:=congrArg Complex.re (cross K g t b)
   simp only [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul] at he
   have hx:=(hb g⁻¹).trans_eq he
   have hp:0<b:=zero_lt_one.trans_le lo
   have hd':b^2*weil K (unitBand 0 0 g⁻¹)≤2^2 * |A| :=
    (mul_le_mul_of_nonneg_left (ha _) (sq_nonneg _)).trans (by gcongr)
   apply (mul_le_mul_iff_right₀ hp).mp
   have ht1:0≤1+t:=by positivity
   linarith only [hd',hx,ha 1,mul_nonneg (abs_nonneg A) ht,
    mul_le_mul_of_nonneg_right (hd.trans (le_mul_of_one_le_left hd0 lo)) ht1]
 · have hn : |(v K g t).re| ≤ D:=(Complex.abs_re_le_norm _).trans
    ((hB g t ht h).trans (le_max_right ..))
   linarith only [(abs_le.mp hn).1,mul_nonneg hd0 ht]
private lemma residue (r:Irr Gal(K/ℚ)) (z:ℂ) (hz:0<z.re):
  (signedOrder r (z+1/2):ℂ)*M K (z+1/2)=0:=by
 obtain ⟨C,h⟩:=coeff_lower K
 refine landau (fun g z ↦ coeff K z g) (coeff_summable K) (fun g z ↦ coeff_bound K z g)
  (coeff_finite K) (fun x _ ↦ coeff_real K x) h
  (fun g ↦ (Nat.card Gal(K/ℚ):ℂ)⁻¹*r.char g⁻¹)
  (fun w ↦ (signedOrder r (w+1/2):ℂ)*M K (w+1/2)) (fun w ↦ ?_) z hz
 rw [← project,Irr.coeff_apply,Finset.mul_sum]
 exact Finset.sum_congr rfl fun _ _ ↦ by ring
variable {K}
private lemma le_half {r:Irr Gal(K/ℚ)} {s:ℂ} (h:signedOrder r s≠0):
  s.re≤1/2:=by
 by_contra! hs
 have he:=residue K r (s-1/2) (by simpa using hs)
 rw [sub_add_cancel] at he
 exact (mul_ne_zero (Int.cast_ne_zero.mpr h)
  (M_ne K (inStrip_of_signedOrder_ne_zero h))) he
lemma locate {r:Irr Gal(K/ℚ)} {s:ℂ} (h:signedOrder r s≠0):
  s.re=1/2:=by
 have h':signedOrder r (1-conj s)≠0:=by rwa [signedOrder_reflect]
 have:=le_half h'
 rw [Complex.sub_re,Complex.conj_re,Complex.one_re] at this
 linarith [le_half h]
end CurveBSD.BSD.P1.Location
end
section
open Filter
namespace CurveBSD.BSD.P1.Location
open Common Filter Set Recurrence DivArray
open scoped Matrix.Norms.Frobenius Topology
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
private def Z (θ t:ℝ) (g:Gal(K/ℚ)):DivArray K:=packet K (unitBand θ t g)
private def coeffZ (i:DivIndex K):ℂ:=
 (Nat.card Gal(K/ℚ):ℂ)⁻¹*bandMellin 0 (center i.2)
private lemma radial:Radial (Z (K:=K) 0) coeffZ:=by
 intro t g i
 rw [Z,(unitBand_bvTest ..).packet_apply,fourier_unitBand,
  ← Complex.coe_smul,smul_smul,coeffZ]
 rw [show center i.2-1/2=Complex.I*i.2 by unfold center; ring]
 congr 1
 ring
private lemma Z_phase (θ t:ℝ) (g:Gal(K/ℚ)):
  Z θ t g=phase (shiftPhase t) (Z θ 0 g):=by
 rw [Z,unitBand_shift]
 exact (BVSignal.of_bvTest (unitBand_bvTest ..)).packet_shift t
private lemma recurrent_Z (g:Gal(K/ℚ)):Recurrent (fun t ↦ Z 0 t g):=by
 rw [show (fun t ↦ Z 0 t g)=(fun t ↦ phase (shiftPhase t) (Z 0 0 g)) from
  funext fun t ↦ Z_phase ..]
 exact Recurrent.of_compact_group shiftPhase shiftPhase_add _ (continuous_phase _)
private lemma continuous_Z (g:Gal(K/ℚ)):ContinuousAt (fun θ ↦ Z θ 0 g) 0:=by
 let c := ‖(Nat.card Gal(K/ℚ):ℂ)⁻¹‖
 let d:=fun r:Irr Gal(K/ℚ) ↦ c*36 * √r.d
 refine DivArray.tendsto (DivIndex.decay_summable d) ?_ (fun i ↦ ?_)
 · filter_upwards [Metric.ball_mem_nhds 0 (show (0:ℝ)<1/100 by norm_num)] with θ hθ i
   rw [Z,(unitBand_bvTest ..).packet_apply]
   refine norm_packetAt_le d i ?_
   have hθ' : |θ| ≤ 1/100:=by simpa using (Metric.mem_ball.mp hθ).le
   have hm:=norm_bandMellin_le (s:=center i.2) hθ' (by norm_num)
   rw [center_im] at hm
   rw [fourier_unitBand,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,
    norm_smul,norm_matrix,norm_mul]
   dsimp only [d,c]
   rw [mul_div_right_comm,mul_div_assoc]
   gcongr
 · simp only [Z,(unitBand_bvTest _ _ _).packet_apply,fourier_unitBand]
   exact tendsto_const_nhds.smul ((tendsto_const_nhds.mul
    (continuousAt_bandMellin _)).smul tendsto_const_nhds)
private lemma tendsto_sub {θ:ℝ → ℝ} (ht:Tendsto θ atTop (𝓝 0)) (g:Gal(K/ℚ)):
  Tendsto (fun t ↦ ‖Z (θ t) t g-Z 0 t g‖) atTop (𝓝 0):=by
 have h:=(continuous_Z g).tendsto.comp ht
 rw [tendsto_iff_norm_sub_tendsto_zero] at h
 exact h.congr fun t ↦ by
  rw [Z_phase (θ t) t,Z_phase 0 t, ← phase_sub,norm_phase]
  rfl
private lemma q_many (s:Finset ℝ) (b θ:ℝ → ℝ) (g:ℝ → Gal(K/ℚ)):
  q (Z 0 0 1 + ∑ t∈s,b t•Z (θ t) t (g t)) =
   weil K (unitBand 0 0 1 + ∑ t∈s,b t•unitBand (θ t) t (g t)):=by
 let f:=fun t ↦ unitBand (θ t) t (g t)
 have h₀:=unitBand_bvTest 0 0 (1:Gal(K/ℚ))
 have hf (t):BVTest (f t):=unitBand_bvTest ..
 have hs:BVTest (∑ t∈s,b t•f t):=BVTest.sum fun t _ ↦ (hf t).smul _
 symm
 refine ((BVSignal.of_bvTest (h₀.add hs)).packet_q_of_location
  (fun _ _ ↦ locate)).symm.trans (congrArg q ?_)
 rw [h₀.packet_add hs,BVTest.packet_sum (fun t _ ↦ (hf t).smul (b t))]
 exact congrArg (_ + ·) (Finset.sum_congr rfl fun t _ ↦ (hf t).packet_smul (b t))
open scoped NNReal in
private lemma q_cone:
  closure (Submodule.span ℝ≥0 (range (Function.uncurry (Z (K:=K) 0))):Set (DivArray K)) ⊆
   {Y | 0≤q Y}:=by
 obtain ⟨C,T,b,θ,hC,hb,_,ht,hl⟩:=weil_many_band K
 refine positive (T:=max T 1) (z:=Z 0) (e:=fun t g ↦ ‖Z (θ t) t g-Z 0 t g‖)
  q continuous_q q_smul recurrent_Z (tendsto_sub ht) (show (0:ℝ)<3 by norm_num)
  Weight.harmonic (fun t h ↦ hb t ((le_max_left ..).trans h)) (Z 0 0 1) hC.le ?_
 intro s hs hp g
 refine ⟨fun t ↦ Z (θ t) t (g t),fun _ _ ↦ le_rfl, ?_⟩
 have hlb t ht:=(le_max_left ..).trans (hs t ht)
 dsimp only
 rw [q_many]
 exact hl s hlb hp g
private lemma trivial_weight:DivIndex.weight (K:=K) (1,0)=0:=by
 have h:signedOrder (K:=K) 1 (center 0)=0:=by
  simpa [center] using signedOrder_one_real (K:=K) (1/2)
 simp [DivIndex.weight,DivIndex.coeff,h]
private lemma time_cont (g:Gal(K/ℚ)):Continuous (fun t => Z 0 t g):=by
 have c:Continuous shiftPhase:=
  continuous_pi fun _ => by unfold shiftPhase; fun_prop
 exact ((continuous_phase (Z 0 0 g)).comp c).congr (fun _ => (Z_phase _ _ _).symm)
private lemma coeff_nonneg (i : DivIndex K) : 0 ≤ i.coeff := by
 refine Radial.signed_coeff_nonneg i time_cont radial trivial_weight q_cone ?_ ?_
 · simp only [coeffZ, ← conj_center,bandMellin_conj,norm_mul,RCLike.norm_conj]
 · exact mul_ne_zero (inv_ne_zero (NeZero.ne _))
    (bandMellin_ne_zero (by norm_num) (by norm_num))
theorem nonneg (r : Irr Gal(K/ℚ)) (s : ℂ) : 0 ≤ signedOrder r s := by
 by_cases hr:r=1
 · subst r; exact signedOrder_one_nonneg s
 obtain he|hne:=eq_or_ne (signedOrder r s) 0
 · exact he.ge
 rw [← center_im_eq (locate hne)]
 have hc : (0:ℝ) ≤ signedOrder r (center s.im) := coeff_nonneg (r,s.im)
 exact_mod_cast hc
end CurveBSD.BSD.P1.Location
end
end
namespace CurveBSD.BSD.P1
section
open Common
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
lemma signedOrder_location {r:Irr Gal(K/ℚ)} {s:ℂ} (h:signedOrder r s≠0):
  s.re=1/2:=by
 exact Location.locate h
lemma signedOrder_nonneg (r:Irr Gal(K/ℚ)) (s:ℂ):
  0 ≤ signedOrder r s := by
 exact Location.nonneg r s
lemma mult_eq_signedOrder (r:Irr Gal(K/ℚ)) (y:ℝ):
  (mult r y:ℤ)=signedOrder r (center y):=
 Int.toNat_of_nonneg (signedOrder_nonneg ..)
end
section
open Common
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K] (r:Irr Gal(K/ℚ))
lemma signedOrder_center (y:ℝ):
  signedOrder r (center y)=mult r y:=by
 exact (Int.toNat_of_nonneg (signedOrder_nonneg r _)).symm
lemma signedOrder_not_center {s} (h:s∉Set.range center):
  signedOrder r s=0:=by
 exact not_not.mp (fun h' => h ⟨_,center_im_eq (signedOrder_location h')⟩)
lemma mult_summable:Summable fun y => (mult r y:ℝ)/(1 + |y|)^2:=by
 simpa [Function.comp_def,signedOrder_center] using
  (signedOrder_summable r).comp_injective center_injective
lemma mult_one_zero:mult (K:=K) 1 0=0:=by
 have h:=signedOrder_one_real (K:=K) (1/2)
 rw [show ((1/2:ℝ):ℂ)=center 0 by simp [center],signedOrder_center] at h
 exact_mod_cast h
end
end CurveBSD.BSD.P1
noncomputable section
namespace CurveBSD.BSD.P1
open Common Set MeasureTheory
open scoped Matrix.Norms.Frobenius
section
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
lemma spectralEnergy_eq_weil (f:Gal(K/ℚ) → ℝ → ℝ):
  spectralEnergy K f=weil K f:=by
 rw [weil_of_location K f (fun _ _ ↦ signedOrder_location)]
 simp [spectralEnergy, ← mult_eq_signedOrder]
variable {K} {f:Gal(K/ℚ) → ℝ → ℝ}
end
namespace Difference
section
variable {J:Type} {f:J → ℝ → ℝ} {a L δ:ℝ}
private def On (f:J → ℝ → ℝ) (a L:ℝ):Prop:=
 ∀ g x,f g x≠0 → x∈Icc a (a+L)
private def step (δ:ℝ) (f:J → ℝ → ℝ):J → ℝ → ℝ:=
 f+(-Real.exp (-δ/2))•(fun g x ↦ f g (x-δ))
variable {n:ℝ}
private def tilted (a n:ℝ) (f:J → ℝ → ℝ) (g:J) (x:ℝ):=
 (Real.exp (n*(a-x))*f g x)^2
private def diff (δ:ℝ) (f:J → ℝ → ℝ):ℕ → J → ℝ → ℝ
 | 0 => f
 | k+1 => step δ (diff δ f k)
private def rate (L:ℝ):ℝ:=1/4*Real.exp (-L)^2
end
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {f:Gal(K/ℚ) → ℝ → ℝ} {δ:ℝ}
section
omit [IsGalois ℚ K]
end
private def cost (L:ℝ):=
 ∑ j∈(finite_primeTime_le L).toFinset,primeWeight j
end Difference
end CurveBSD.BSD.P1
end
namespace CurveBSD.BSD.P1.Impl
open NumberField Common ArtinRep MFunc
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
lemma poisson (r:Irr Gal(K/ℚ)) {a:ℝ} (ha:3/2≤a) (v:ℝ):
  HasSum (fun u:ℝ => (mult r u:ℝ)*(a/(a^2+(u-v)^2)))
   (logDeriv (xi r.artin) (center v+a)).re:=by
 have hc (s) (h:(xi r.artin).ord s≠0):s.re=1/2:=by
  by_cases h':s∈Set.range center
  · obtain ⟨_,rfl⟩:=h'
    simp
  exact (h (by rw [← signedOrder_eq,signedOrder_not_center _ h'])).elim
 simpa only [← signedOrder_eq,signedOrder_center,Int.cast_natCast] using
  (xi_had _).poisson (xi_fe _) hc ha v
lemma mult_summable_poisson (r:Irr Gal(K/ℚ)) {a:ℝ} (ha:3/2≤a) (v:ℝ):
  Summable fun u:ℝ => (mult r u:ℝ)*(a/(a^2+(u-v)^2)):=
 (poisson r ha v).summable
lemma mult_poisson:
  ∃ C:ℝ,0<C ∧ ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
   (a:ℝ),3/2≤a → ∀ v:ℝ,
   (∑ r:Irr Gal(K/ℚ),(r.d:ℝ) * ∑' u:ℝ,(mult r u:ℝ)*(a/(a^2+(u-v)^2))) ≤
    C*(Real.log |(discr K:ℝ)| + Module.finrank ℚ K * Real.log (2+a + |v|)):=by
 obtain ⟨C,hC,h⟩:=xi_ld_bound
 refine ⟨C,hC,?_⟩
 intro K _ _ _ a ha v
 let A:=(triv K).coind ℚ
 have he (s):(xi A).ord s = ∑ r:Irr Gal(K/ℚ),(r.d:ℤ)*signedOrder r s:=by
  simp [A,ord_combo (regular ℚ K),signedOrder_eq]
 have hc (s) (hs:(xi A).ord s≠0):s.re=1/2:=by
  by_cases h':s∈Set.range center
  · obtain ⟨_,rfl⟩:=h'
    simp
  simp [he,signedOrder_not_center _ h'] at hs
 have hd:=(xi_had A).poisson (xi_fe _) hc ha v
 rw [← hd.unique ((hasSum_sum fun r _ =>
  (mult_summable_poisson r ha v).hasSum.mul_left (r.d:ℝ)).congr_fun (by
   intro u; simp [he,signedOrder_center,Finset.sum_mul,mul_assoc]))]
 apply (Complex.re_le_norm _).trans
 rw [← logConductor_coind_triv, ← show A.dim=Module.finrank ℚ K by simp [A]]
 let z:=center v+a
 have hz:z.re=1/2+a:=by simp [z]
 have hi:z.im=v:=by simp [z]
 have hr:2≤z.re:=by linarith
 have hi':=Complex.abs_im_le_norm z
 have hu:=Complex.norm_le_abs_re_add_abs_im z
 rw [hi] at hi'
 rw [hi,abs_of_pos (by linarith:0<z.re)] at hu
 exact h A z hr _ (by linarith [abs_nonneg v]) (by linarith [abs_nonneg v])
  (by linarith [Complex.re_le_norm z])
end Impl
section
open NumberField Common
lemma mult_poisson:
  ∃ C:ℝ,0<C ∧ ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
   (a:ℝ),3/2≤a → ∀ v:ℝ,
   (∑ r:Irr Gal(K/ℚ),(r.d:ℝ) * ∑' u:ℝ,(mult r u:ℝ)*(a/(a^2+(u-v)^2))) ≤
    C*(Real.log |(discr K:ℝ)| + Module.finrank ℚ K * Real.log (2+a + |v|)):=by
 exact Impl.mult_poisson
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
lemma mult_summable_poisson (r:Irr Gal(K/ℚ)) {a:ℝ} (ha:3/2≤a) (v:ℝ):
  Summable fun u:ℝ => (mult r u:ℝ)*(a/(a^2+(u-v)^2)):=by
 exact Impl.mult_summable_poisson r ha v
lemma mult_count:
  ∃ C:ℝ,0<C ∧ ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
   (v:ℝ) (s:Finset ℝ),(∀ u∈s, |u-v| ≤ 1) →
   (∑ r:Irr Gal(K/ℚ),(r.d:ℝ) * ∑ u∈s,(mult r u:ℝ)) ≤
    C*(Real.log |(discr K:ℝ)| + Module.finrank ℚ K * Real.log (2 + |v|)):=by
 obtain ⟨C,hC,h⟩:=mult_poisson
 refine ⟨3*(C*2),by positivity,fun K _ _ _ v s hs => ?_⟩
 rw [mul_assoc]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left ((h K (3/2) le_rfl v).trans ?_) (by norm_num))
 · rw [Finset.mul_sum]
   refine Finset.sum_le_sum fun r _ => ?_
   rw [mul_left_comm]
   refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mult_summable_poisson r le_rfl v).sum_le_tsum s (fun _ _ => by positivity))
    (by norm_num))) (by positivity)
   rw [Finset.mul_sum]
   refine Finset.sum_le_sum fun u hu => ?_
   rw [mul_left_comm]
   apply le_mul_of_one_le_right (by positivity)
   rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
   nlinarith [(abs_le.mp (hs u hu)).1,(abs_le.mp (hs u hu)).2]
 · have hD:0≤Real.log |(discr K:ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
   rw [mul_assoc,mul_add (2:ℝ),mul_left_comm (2:ℝ) (Module.finrank ℚ K:ℝ)]
   have hl:Real.log (2+3/2 + |v|)≤2*Real.log (2 + |v|):=by
    rw [two_mul, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith [abs_nonneg v]
   exact mul_le_mul_of_nonneg_left (add_le_add (by linarith)
    (mul_le_mul_of_nonneg_left hl (by positivity))) hC.le
variable (K)
lemma mult_density:
  ∃ D:ℝ,0<D ∧ ∀ (v:ℝ) (s:Finset ℝ),(∀ u∈s, |u-v| ≤ 1) →
   (∑ u∈s,((∑ r:Irr Gal(K/ℚ),mult r u:ℕ):ℝ))≤D*Real.log (2 + |v|):=by
 obtain ⟨C,hC,h⟩:=mult_count
 have hD:0≤Real.log |(discr K:ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
 have h2:0<Real.log 2:=Real.log_pos (by norm_num)
 have hd:0<Module.finrank ℚ K:=Module.finrank_pos
 refine ⟨C*(Real.log |(discr K:ℝ)| / Real.log 2+Module.finrank ℚ K),
  by positivity,fun v s hs => ?_⟩
 refine le_trans ?_ ((h K v s hs).trans ?_)
 · simp_rw [Nat.cast_sum]
   rw [Finset.sum_comm]
   exact Finset.sum_le_sum fun r _ => le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast (show 1≤r.d from r.d_pos))
 · rw [mul_assoc,add_mul,div_mul_eq_mul_div]
   apply mul_le_mul_of_nonneg_left _ hC.le
   apply add_le_add_left
   rw [le_div_iff₀ h2]
   exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by simp)) hD
end
end CurveBSD.BSD.P1
noncomputable section
namespace CurveBSD.BSD.P2.Profile.Core
open P1 Common
open scoped Matrix Matrix.Norms.Frobenius
variable {p q:Profile} {F K:Level}
private def term (p:Profile) (F:Level) (r:Irr F.G) (y:ℝ):ℝ:=
 (mult r y:ℝ) * ‖p.fourier F r y‖ ^ 2
private def infl (h:F≤K):Irr F.G → Irr K.G:=
 Irr.inflate (Level.restr h) (Level.surjective_restr h)
private lemma signal_infl (hp:p.AtLevel F) (h:F≤K):
  p.signalDown K=p.signalDown F∘(Level.restr h):=by
 funext g t
 exact congrArg _ (hp.down_restrTime h ⟨t,g⟩).symm
private lemma term_infl (hp:p.AtLevel F) (h:F≤K) (r:Irr F.G) (y:ℝ):
  term p K (infl h r) y=term p F r y:=by
 rw [term,term,infl,mult_inflate _ _ (Level.incl h) (Level.incl_restr h),
  matrix_norm_sq,matrix_norm_sq,Profile.fourier,Profile.fourier,signal_infl hp h]
 let f:=fun g ↦ laplace (fun t ↦ p.signalDown F g t) (center y-1/2)
 exact congrArg (fun x:ℂ ↦ (mult r y:ℝ)*x.re)
  (Irr.pairing_inflate _ (Level.surjective_restr h) r f f)
private lemma term_new (hp:p.AtLevel F) (h:F≤K) {r:Irr K.G}
  (hr:r∉Set.range (infl h)) (y:ℝ):
  term p K r y=0:=by
 let f:=fun g ↦ laplace (fun t ↦ p.signalDown F g t) (center y-1/2)
 rw [term,Profile.fourier,signal_infl hp h]
 change _ * ‖r.fourier (f ∘ Level.restr h)‖ ^ 2 = 0
 simp [Irr.fourier_new _ _ f hr]
private lemma spectralEnergy_infl (hp:p.AtLevel F) (h:F≤K):
  spectralEnergy F (p.signalDown F)=spectralEnergy K (p.signalDown K):=by
 change (∑ r, ∑' y,term p F r y)/2=(∑ r, ∑' y,term p K r y)/2
 congr 1
 apply Fintype.sum_of_injective (infl h) (Irr.inflate_injective _ _)
 · intro r hr
   simp [term_new hp h hr]
 · intro r
   simp [term_infl hp h]
private lemma null_infl (hp:p.AtLevel F) (h:F≤K):
  (∀ r y,term p F r y=0) ↔ (∀ r y,term p K r y=0):=by
 constructor
 · intro t r y
   by_cases hr:r∈Set.range (infl h)
   · obtain ⟨s,rfl⟩:=hr
     rw [term_infl hp h,t]
   · exact term_new hp h hr y
 · intro t r y
   rw [← term_infl hp h,t]
lemma energy_eq_spectral (hp:p.AtLevel F):
  p.energy=spectralEnergy F (p.signalDown F):=by
 rw [energy_def]
 exact (spectralEnergy_infl p.level.choose_spec le_sup_left).trans
  (spectralEnergy_infl hp le_sup_right).symm
private lemma term_eq_zero (r:Irr F.G) (y:ℝ):
  term p F r y=0 ↔ (mult r y≠0 → p.fourier F r y=0):=by
 simp [term,imp_iff_not_or]
lemma isNull_iff (hp:p.AtLevel F):
  p.IsNull ↔ ∀ r y,mult r y≠0 → p.fourier F r y=0:=by
 simp only [isNull_def, ← term_eq_zero]
 exact (null_infl p.level.choose_spec le_sup_left).trans (null_infl hp le_sup_right).symm
lemma fourier_add (p q:Profile) (F:Level) (r:Irr F.G) (y:ℝ):
  (p+q).fourier F r y=p.fourier F r y+q.fourier F r y:=by
 rw [Profile.fourier,signalDown_add]
 exact fourier_add_center r (p.integrable_balDown_slice F) (q.integrable_balDown_slice F) y
lemma fourier_smul (p:Profile) (F:Level) (r:Irr F.G) (y:ℝ) (a:ℝ):
  (a•p).fourier F r y=a•p.fourier F r y:=by
 rw [Profile.fourier,Profile.fourier,signalDown_smul,P1.fourier_smul]
lemma fourier_transpose (hp:p.AtLevel F) (r:Irr F.G) (y:ℝ):
  p.transpose.fourier F r y=(p.fourier F r y)ᴴ:=by
 have he:p.transpose.signalDown F=(fun g x ↦ p.signalDown F g⁻¹ (-x)):=by
  funext g x
  exact hp.balDown_transpose ⟨x,g⟩
 rw [Profile.fourier,Profile.fourier,he,P1.fourier_reflect]
 simp
private lemma shift_eq (r:Irr F.G) (f:F.G → ℝ → ℝ) (t:ℝ) (s:ℂ):
  P1.fourier r (Real.exp (t/2)•fun g x ↦ f g (x-t)) s =
   Complex.exp (s*t)•P1.fourier r f s:=by
 rw [P1.fourier_smul,P1.fourier_shift, ← Complex.coe_smul,smul_smul,
  Complex.ofReal_exp, ← Complex.exp_add]
 push_cast
 ring_nf
lemma fourier_left (hp:p.AtLevel F) (r:Irr F.G) (y:ℝ) (z:TimeAxis):
  (p.left z).fourier F r y =
   Complex.exp (center y*z.t)•(p.fourier F r y*r.matrix ((F.res z.g)⁻¹)):=by
 rw [Profile.fourier,Profile.fourier, ← P1.fourier_left, ← shift_eq]
 congr 1
 funext g x
 rw [Pi.smul_apply,Pi.smul_apply,sub_eq_add_neg,add_comm x]
 exact hp.balDown_left z ⟨x,g⟩
lemma fourier_right (hp:p.AtLevel F) (r:Irr F.G) (y:ℝ) (z:TimeAxis):
  (p.right z).fourier F r y =
   Complex.exp (center y*z.t)•(r.matrix ((F.res z.g)⁻¹)*p.fourier F r y):=by
 rw [Profile.fourier,Profile.fourier, ← P1.fourier_right, ← shift_eq]
 congr 1
 funext g x
 rw [Pi.smul_apply,Pi.smul_apply,sub_eq_add_neg]
 exact hp.balDown_right z ⟨x,g⟩
private lemma signal_bv (hp:p.BV) (F:Level):BVSignal (p.signalDown F):=
 ⟨p.integrable_balDown_slice F,hp.balDown F⟩
lemma fourier_summable (hp:p.BV) (F:Level) (r:Irr F.G):
  Summable (fun y:ℝ => (mult r y:ℝ) * ‖p.fourier F r y‖ ^ 2):=by
 simpa [DivIndex.coeff,signedOrder_center,Profile.fourier] using
  ((signal_bv hp F).packet_hasSum_norm.summable.prod_factor r).mul_right 2
private lemma energy_norm (hp:p.BV) (hpF:p.AtLevel F):
  p.energy = ‖packet F (p.signalDown F)‖ ^ 2:=by
 rw [energy_eq_spectral hpF,(signal_bv hp F).packet_norm_of_mult]
 exact fun r y ↦ (signedOrder_center r y).symm
private lemma cross_inner (hp:p.BV) (hq:q.BV) (hpF:p.AtLevel F) (hqF:q.AtLevel F):
  p.cross q=2*inner ℝ (packet F (p.signalDown F)) (packet F (q.signalDown F)):=by
 change (p+q).energy-p.energy-q.energy=_
 rw [energy_norm (hp.add hq) (hpF.add hqF),energy_norm hp hpF,energy_norm hq hqF,
  signalDown_add,(signal_bv hp F).packet_add (signal_bv hq F),norm_add_sq_real]
 ring
lemma cross_add_left {s:Profile} (hp:p.BV) (hq:q.BV) (hs:s.BV):
  (p+q).cross s=p.cross s+q.cross s:=by
 obtain ⟨F,hpF,hqF,hsF⟩ : ∃ F,p.AtLevel F∧q.AtLevel F∧s.AtLevel F:=by
  obtain ⟨L,hpL,hqL⟩:=p.common_level q
  obtain ⟨M,hsM⟩:=s.level
  exact ⟨L⊔M,hpL.mono le_sup_left,hqL.mono le_sup_left,hsM.mono le_sup_right⟩
 rw [cross_inner (hp.add hq) hs (hpF.add hqF) hsF,
  cross_inner hp hs hpF hsF,cross_inner hq hs hqF hsF,
  signalDown_add,(signal_bv hp F).packet_add (signal_bv hq F),inner_add_left,mul_add]
lemma cross_smul_left (hp:p.BV) (hq:q.BV) (a:ℝ):
  (a•p).cross q=a*p.cross q:=by
 obtain ⟨F,hpF,hqF⟩:=p.common_level q
 rw [cross_inner (hp.smul a) hq (hpF.smul a) hqF,cross_inner hp hq hpF hqF,
  signalDown_smul,(signal_bv hp F).packet_smul,real_inner_smul_left,mul_left_comm]
lemma abs_cross_le (hp:p.BV) (hq:q.BV):
  |p.cross q| ≤ 2 * √(p.energy) * √(q.energy):=by
 obtain ⟨F,hpF,hqF⟩:=p.common_level q
 rw [cross_inner hp hq hpF hqF,energy_norm hp hpF,energy_norm hq hqF,
  Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),abs_mul,
  abs_of_pos (by norm_num:(0:ℝ)<2),mul_assoc]
 exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by norm_num)
end Core
section
open P1 Common
open scoped Matrix Matrix.Norms.Frobenius
variable {p q:Profile} {F:Level}
lemma AtLevel.energy_eq_spectral (hp:p.AtLevel F):
  p.energy=spectralEnergy F (p.signalDown F):=by
 exact Core.energy_eq_spectral hp
lemma AtLevel.energy_eq (hp:p.AtLevel F):
  p.energy=(∑ r:Irr F.G, ∑' y:ℝ,(mult r y:ℝ) * ‖p.fourier F r y‖ ^ 2)/2:=
 hp.energy_eq_spectral
lemma AtLevel.isNull_iff (hp:p.AtLevel F):
  p.IsNull ↔ ∀ (r:Irr F.G) (y:ℝ),mult r y≠0 → p.fourier F r y=0:=by
 exact Core.isNull_iff hp
lemma BV.fourier_summable (hp:p.BV) (F:Level) (r:Irr F.G):
  Summable (fun y:ℝ => (mult r y:ℝ) * ‖p.fourier F r y‖ ^ 2):=by
 exact Core.fourier_summable hp F r
section
variable (p q) (F:Level) (r:Irr F.G) (y:ℝ)
@[simp] lemma fourier_add:(p+q).fourier F r y=p.fourier F r y+q.fourier F r y:=by
 exact Core.fourier_add p q F r y
@[simp] lemma fourier_smul (a:ℝ):(a•p).fourier F r y=a•p.fourier F r y:=by
 exact Core.fourier_smul p F r y a
def fourierLinear:Profile →ₗ[ℝ] r.Mat where
 toFun p:=p.fourier F r y
 map_add' _ _:=fourier_add ..
 map_smul' _ _:=fourier_smul ..
@[simp] lemma fourierLinear_apply:fourierLinear F r y p=p.fourier F r y:=rfl
@[simp] lemma fourier_zero:fourier 0 F r y=0:=map_zero (fourierLinear F r y)
@[simp] lemma fourier_neg:(-p).fourier F r y = -p.fourier F r y:=map_neg (fourierLinear F r y) p
@[simp] lemma fourier_sub:(p-q).fourier F r y=p.fourier F r y-q.fourier F r y:=
 map_sub (fourierLinear F r y) p q
lemma fourier_sum {ι:Type*} (s:Finset ι) (p:ι → Profile):
  (∑ i∈s,p i).fourier F r y = ∑ i∈s,(p i).fourier F r y:=map_sum (fourierLinear F r y) ..
end
namespace IsNull
@[simp] lemma zero:IsNull 0:=by
 simp [isNull_def]
lemma fourier_eq_zero (hp:p.IsNull) (hpF:p.AtLevel F)
  (r:Irr F.G) (y:ℝ):mult r y≠0 → p.fourier F r y=0:=
 hpF.isNull_iff.mp hp r y
lemma add (hp:p.IsNull) (hq:q.IsNull):(p+q).IsNull:=by
 obtain ⟨F,hpF,hqF⟩:=p.common_level q
 refine (hpF.add hqF).isNull_iff.mpr fun r y hy ↦ ?_
 rw [fourier_add,hp.fourier_eq_zero hpF r y hy,hq.fourier_eq_zero hqF r y hy,add_zero]
lemma smul (hp:p.IsNull) (a:ℝ):(a•p).IsNull:=by
 obtain ⟨F,hpF⟩:=p.level
 refine (hpF.smul a).isNull_iff.mpr fun r y hy ↦ ?_
 rw [fourier_smul,hp.fourier_eq_zero hpF r y hy,smul_zero]
end IsNull
def nulls:Submodule ℝ Profile :=
 { carrier:={p | p.IsNull}
 , zero_mem':=IsNull.zero
 , add_mem':=IsNull.add
 , smul_mem' a _ hp:=IsNull.smul hp a }
@[simp] lemma mem_nulls:p∈nulls ↔ p.IsNull := .rfl
@[simp] lemma isNull_neg_iff:(-p).IsNull ↔ p.IsNull:=nulls.neg_mem_iff
lemma AtLevel.isNull_sub_iff (hp:p.AtLevel F) (hq:q.AtLevel F):
  (p-q).IsNull ↔ ∀ (r:Irr F.G) (y:ℝ),mult r y≠0 →
   p.fourier F r y=q.fourier F r y:=by
 simp only [(hp.sub hq).isNull_iff,fourier_sub,sub_eq_zero]
lemma AtLevel.isNull_sub_iff_packetEq (hp:p.AtLevel F) (hq:q.AtLevel F):
  (p-q).IsNull ↔ PacketEq F (p.signalDown F) (q.signalDown F):=hp.isNull_sub_iff hq
lemma IsNull.energy_eq (h:(p-q).IsNull):p.energy=q.energy:=by
 obtain ⟨F,hp,hq⟩:=p.common_level q
 rw [hp.energy_eq_spectral,hq.energy_eq_spectral]
 exact ((hp.isNull_sub_iff_packetEq hq).mp h).spectralEnergy_eq
@[simp] lemma energy_zero:energy 0=0:=by
 obtain ⟨F,hF⟩:=(0:Profile).level
 simp [hF.energy_eq]
lemma IsNull.energy_eq_zero (hp:p.IsNull):p.energy=0:=
 (IsNull.energy_eq (q:=0) (by simpa using hp)).trans energy_zero
lemma BV.fourier_le_energy (hp:p.BV) (hpF:p.AtLevel F) (r:Irr F.G) (y:ℝ):
  (mult r y:ℝ) * ‖p.fourier F r y‖ ^ 2≤2*p.energy:=by
 rw [hpF.energy_eq,mul_div_cancel₀ _ (by norm_num:(2:ℝ)≠0)]
 exact ((hp.fourier_summable F r).le_tsum y (fun _ _ ↦ by positivity)).trans
  (Finset.single_le_sum (f:=fun r => ∑' y,(mult r y:ℝ) * ‖p.fourier F r y‖ ^ 2)
   (fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity) (Finset.mem_univ r))
lemma BV.energy_eq_zero (hp:p.BV):p.energy=0 ↔ p.IsNull:=by
 refine ⟨fun he ↦ ?_,IsNull.energy_eq_zero⟩
 obtain ⟨F,hF⟩:=p.level
 refine hF.isNull_iff.mpr fun r y hy ↦ ?_
 have h:=hp.fourier_le_energy hF r y
 rw [he,mul_zero] at h
 by_contra hn
 exact (not_lt_of_ge h) (by positivity)
lemma transfer_sq (hp:p.AtLevel F) (hq:q.AtLevel F) (c:ℝ)
  (he : ∀ (r:Irr F.G) (y:ℝ), ‖p.fourier F r y‖ ^ 2=c * ‖q.fourier F r y‖ ^ 2):
  p.energy=c*q.energy∧(q.IsNull → p.IsNull):=by
 constructor
 · rw [hp.energy_eq,hq.energy_eq, ← mul_div_assoc,Finset.mul_sum]
   congr 1
   refine Finset.sum_congr rfl fun r _ ↦ ?_
   rw [← tsum_mul_left]
   exact tsum_congr fun y ↦ by rw [he,mul_left_comm]
 · intro h
   refine hp.isNull_iff.mpr fun r y hy ↦ ?_
   have he':=he r y
   rw [h.fourier_eq_zero hq r y hy] at he'
   simpa using he'
@[simp] lemma energy_smul (p:Profile) (a:ℝ):(a•p).energy=a^2*p.energy:=by
 obtain ⟨F,hp⟩:=p.level
 exact (transfer_sq (hp.smul a) hp (a^2) (fun r y ↦ by
  rw [fourier_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs])).1
@[simp] lemma energy_neg (p:Profile):(-p).energy=p.energy:=by
 simpa using energy_smul p (-1)
namespace AtLevel
lemma fourier_transpose (hp:p.AtLevel F) (r:Irr F.G) (y:ℝ):
  p.transpose.fourier F r y=(p.fourier F r y)ᴴ:=by
 exact Core.fourier_transpose hp r y
lemma fourier_left (hp:p.AtLevel F) (r:Irr F.G) (y:ℝ) (z:TimeAxis):
  (p.left z).fourier F r y =
   Complex.exp (center y*z.t)•(p.fourier F r y*r.matrix ((F.res z.g)⁻¹)):=by
 exact Core.fourier_left hp r y z
lemma fourier_right (hp:p.AtLevel F) (r:Irr F.G) (y:ℝ) (z:TimeAxis):
  (p.right z).fourier F r y =
   Complex.exp (center y*z.t)•(r.matrix ((F.res z.g)⁻¹)*p.fourier F r y):=by
 exact Core.fourier_right hp r y z
lemma fourier_U (hp:p.AtLevel F) (r:Irr F.G) (y:ℝ) (z:TimeAxis):
  (p.U z).fourier F r y =
   Complex.exp (Complex.I*y*z.t)•(r.matrix ((F.res z.g)⁻¹)*p.fourier F r y):=by
 rw [Profile.U,fourier_smul,hp.fourier_right, ← Complex.coe_smul (Real.exp _),
  Complex.ofReal_exp,smul_smul, ← Complex.exp_add]
 rw [center]
 push_cast
 ring_nf
end AtLevel
private lemma transfer_transpose (p:Profile):
  p.transpose.energy=p.energy∧(p.IsNull → p.transpose.IsNull):=by
 obtain ⟨F,hp⟩:=p.level
 simpa only [one_mul] using transfer_sq hp.transpose hp 1 (fun r y ↦ by
  rw [hp.fourier_transpose,Matrix.frobenius_norm_conjTranspose,one_mul])
@[simp] lemma energy_transpose (p:Profile):p.transpose.energy=p.energy:=
 (transfer_transpose p).1
lemma IsNull.transpose (h:p.IsNull):p.transpose.IsNull:=
 (transfer_transpose p).2 h
@[simp] lemma isNull_transpose_iff:p.transpose.IsNull ↔ p.IsNull:=
 ⟨fun h ↦ by simpa using h.transpose,IsNull.transpose⟩
private lemma center_exp_sq (y:ℝ) (z:TimeAxis):
  ‖Complex.exp (center y*z.t)‖ ^ 2=z.R:=by
 rw [Complex.norm_exp, ← Real.exp_nat_mul,TimeType.R]
 congr 1
 simp
private lemma transfer_left (p:Profile) (z:TimeAxis):
  (p.left z).energy=z.R*p.energy∧(p.IsNull → (p.left z).IsNull):=by
 obtain ⟨F,hp⟩:=p.level
 refine transfer_sq (hp.left z) hp _ (fun r y ↦ ?_)
 rw [hp.fourier_left,norm_smul,norm_mul_of_unitary,mul_pow,center_exp_sq]
 rw [← r.matrix_inv, ← map_mul,mul_inv_cancel,map_one]
private lemma transfer_right (p:Profile) (z:TimeAxis):
  (p.right z).energy=z.R*p.energy∧(p.IsNull → (p.right z).IsNull):=by
 obtain ⟨F,hp⟩:=p.level
 refine transfer_sq (hp.right z) hp _ (fun r y ↦ ?_)
 rw [hp.fourier_right,norm_smul,norm_mul_of_unitary_left,mul_pow,center_exp_sq]
 rw [← r.matrix_inv, ← map_mul,inv_mul_cancel,map_one]
@[simp] lemma energy_left (p:Profile) (z:TimeAxis):(p.left z).energy=z.R*p.energy:=
 (transfer_left p z).1
@[simp] lemma energy_right (p:Profile) (z:TimeAxis):(p.right z).energy=z.R*p.energy:=
 (transfer_right p z).1
@[simp] lemma energy_U (p:Profile) (z:TimeAxis):(p.U z).energy=p.energy:=by
 rw [U,energy_smul,energy_right,TimeType.R, ← Real.exp_nat_mul, ← mul_assoc,
  ← Real.exp_add]
 push_cast
 ring_nf
 simp
@[simp] lemma cross_zero (p:Profile):p.cross 0=0:=by simp [cross]
@[simp] lemma zero_cross (p:Profile):cross 0 p=0:=by simp [cross]
@[simp] lemma cross_self (p:Profile):p.cross p=2*p.energy:=by
 rw [cross, ← two_smul ℝ,energy_smul]
 ring
namespace BV
lemma cross_add_left {s:Profile} (hp:p.BV) (hq:q.BV) (hs:s.BV):
  (p+q).cross s=p.cross s+q.cross s:=by
 exact Core.cross_add_left hp hq hs
lemma cross_smul_left (hp:p.BV) (hq:q.BV) (a:ℝ):
  (a•p).cross q=a*p.cross q:=by
 exact Core.cross_smul_left hp hq a
lemma abs_cross_le (hp:p.BV) (hq:q.BV):
  |p.cross q| ≤ 2 * √(p.energy) * √(q.energy):=by
 exact Core.abs_cross_le hp hq
lemma cross_smul_right (hp:p.BV) (hq:q.BV) (a:ℝ):
  p.cross (a•q)=a*p.cross q:=by
 rw [cross_comm,hq.cross_smul_left hp,cross_comm q]
lemma cross_neg_right (hp:p.BV) (hq:q.BV):p.cross (-q) = -p.cross q:=by
 simpa using hp.cross_smul_right hq (-1)
lemma energy_sub (hp:p.BV) (hq:q.BV):
  (p-q).energy=p.energy+q.energy-p.cross q:=by
 rw [sub_eq_add_neg,energy_add,energy_neg,hp.cross_neg_right hq,sub_eq_add_neg]
lemma abs_sqrt_energy_sub_le (hp:p.BV) (hq:q.BV):
  |√(p.energy) - √(q.energy)| ≤ √((p-q).energy):=by
 refine Real.le_sqrt_of_sq_le ?_
 rw [sq_abs,sub_sq,Real.sq_sqrt p.energy_nonneg,Real.sq_sqrt q.energy_nonneg,hp.energy_sub hq]
 linarith [(le_abs_self _).trans (hp.abs_cross_le hq)]
end BV
end
section
variable (p q:Profile)
def contact:ℝ:=
 p.mu*q.nu+q.mu*p.nu-p.cross q
lemma contact_comm:p.contact q=q.contact p:=by
 unfold contact
 rw [add_comm,cross_comm]
@[simp] lemma contact_zero:p.contact 0=0:=by simp [contact]
@[simp] lemma zero_contact:contact 0 p=0:=by simp [contact]
lemma contact_self:p.contact p=2*(p.mu*p.nu-p.energy):=by
 rw [contact,cross_self]
 ring
@[simp] lemma contact_transpose:p.transpose.contact q.transpose=p.contact q:=by
 simp only [contact,mu_transpose,nu_transpose,cross, ← transpose_add,energy_transpose]
 ring
@[simp] lemma contact_left (z:TimeAxis):(p.left z).contact (q.left z)=z.R*p.contact q:=by
 simp only [contact,mu_left,nu_left,cross, ← left_add,energy_left]
 ring
@[simp] lemma contact_right (z:TimeAxis):(p.right z).contact (q.right z)=z.R*p.contact q:=by
 simp only [contact,mu_right,nu_right,cross, ← right_add,energy_right]
 ring
@[simp] lemma contact_U (z:TimeAxis):(p.U z).contact (q.U z)=p.contact q:=by
 have h (a b:ℝ):Real.exp (-z.t/2)*a*(Real.exp (z.t/2)*b)=a*b:=by
  rw [mul_mul_mul_comm, ← Real.exp_add,neg_div,neg_add_cancel,Real.exp_zero,one_mul]
 simp only [contact,mu_U,nu_U,cross, ← U_add,energy_U,h]
variable {p q} {r:Profile}
namespace BV
lemma contact_add_left (hp:p.BV) (hq:q.BV) (hr:r.BV):
  (p+q).contact r=p.contact r+q.contact r:=by
 simp only [contact,mu_add,nu_add,hp.cross_add_left hq hr]
 ring
lemma contact_add_right (hp:p.BV) (hq:q.BV) (hr:r.BV):
  p.contact (q+r)=p.contact q+p.contact r:=by
 rw [contact_comm,hq.contact_add_left hr hp,contact_comm q,contact_comm r]
lemma contact_smul_left (hp:p.BV) (hq:q.BV) (a:ℝ):
  (a•p).contact q=a*p.contact q:=by
 simp only [contact,mu_smul,nu_smul,hp.cross_smul_left hq]
 ring
lemma contact_smul_right (hp:p.BV) (hq:q.BV) (a:ℝ):
  p.contact (a•q)=a*p.contact q:=by
 rw [contact_comm,hq.contact_smul_left hp,contact_comm]
variable {ι:Type*} {s:Finset ι} {f:ι → Profile}
lemma contact_sum_right (hp:p.BV) (hf : ∀ i∈s,(f i).BV):
  p.contact (∑ i∈s,f i) = ∑ i∈s,p.contact (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   simp only [Finset.forall_mem_insert] at hf
   rw [Finset.sum_insert ha,hp.contact_add_right hf.1 (sum hf.2),Finset.sum_insert ha,ih hf.2]
lemma contact_sum_left (hf : ∀ i∈s,(f i).BV) (hp:p.BV):
  (∑ i∈s,f i).contact p = ∑ i∈s,(f i).contact p:=by
 rw [contact_comm,hp.contact_sum_right hf]
 simp_rw [contact_comm p]
end BV
end
end Profile
namespace Displacement
open P1 Common MeasureTheory Set
variable {F:Level} {p q:Profile}
lemma test (hp:p.Phase F):BVTest (p.signalDown F):=
 hp.bv.test_balDown hp.compact F
lemma mass_mu (hp:p.AtLevel F):P1.mass (p.signalDown F) (-1/2)=p.mu:=by
 let:=Fintype.ofFinite F.G
 rw [mass_def,Nat.card_eq_fintype_card,hp.mu_eq,
  TimeType.integral_eq_sum (p.integrable_down F)]
 have e (x:ℝ) : -1/2*x+x/2=0:=by ring
 simp only [Profile.signalDown, ← mul_assoc, ← Real.exp_add,e,Real.exp_zero,one_mul,smul_eq_mul]
lemma mass_nu (hp:p.AtLevel F):P1.mass (p.signalDown F) (1/2)=p.nu:=by
 let:=Fintype.ofFinite F.G
 rw [mass_def,Nat.card_eq_fintype_card,hp.nu_eq,
  TimeType.integral_eq_sum (p.integrable_R_down F)]
 have e (x:ℝ):1/2*x+x/2=x:=by ring
 simp only [Profile.signalDown, ← mul_assoc, ← Real.exp_add,e,TimeType.R,smul_eq_mul]
lemma cross_eq (hp:p.Phase F) (hq:q.Phase F):
  p.cross q=p.mu*q.nu+q.mu*p.nu
   + yPair F (p.signalDown F) (q.signalDown F)
   + yPair F (q.signalDown F) (p.signalDown F)
   - pSum F univ (p.signalDown F) (q.signalDown F)
   - pSum F univ (q.signalDown F) (p.signalDown F):=by
 rw [Profile.cross,(hp.level.add hq.level).energy_eq_spectral,
  hp.level.energy_eq_spectral,hq.level.energy_eq_spectral,
  Profile.signalDown_add,spectralEnergy_eq_weil,spectralEnergy_eq_weil,spectralEnergy_eq_weil,
  (test hp).mixed_formula (test hq),mass_nu hp.level,mass_nu hq.level,
  mass_mu hp.level,mass_mu hq.level]
 ring
section
variable (F) (p q:Profile)
lemma corr_wave {L:Common.Law F.G} (hL:L.IsCentral) (t:ℝ):
  Real.exp (-t/2)*corr L (p.signalDown F) (q.signalDown F) t =
   L.expect (fun g ↦ wave F p q ⟨t,g⟩):=by
 let:=Fintype.ofFinite F.G
 rw [corr_eq_right hL]
 simp only [wave,Law.uniform_apply,Nat.card_eq_fintype_card,
  TimeType.integral_eq_sum (wave_integrable F p q _),Law.expect_eq,
  smul_eq_mul,Finset.mul_sum]
 refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
 rw [mul_left_comm]
 congr 1
 rw [mul_left_comm]
 congr 1
 rw [← integral_const_mul]
 refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
 have he:(⟨x,i⟩:F.Time).R=Real.exp (-t/2)*Real.exp (x/2)*Real.exp ((x+t)/2):=by
  rw [← Real.exp_add, ← Real.exp_add,show -t/2+x/2+(x+t)/2=x by ring]
  rfl
 dsimp only
 rw [Profile.signalDown,Profile.signalDown,he,
  show (⟨x,i⟩:F.Time)*⟨t,g⟩=⟨x+t,i*g⟩ from rfl]
 ring
lemma pCorr_wave (j:PrimeIndex):
  pCorr F j (p.signalDown F) (q.signalDown F) =
   Real.log j.1*(frobLaw F j.1 j.2).expect (fun g ↦ wave F p q ⟨primeTime j,g⟩):=by
 rw [pCorr,primeWeight,mul_assoc,corr_wave F p q (isCentral_frobLaw _ _ _)]
lemma pCorr_band (j:PrimeIndex):
  pCorr F j (p.signalDown F) (q.signalDown F)=primeBand F j.1 j.2 p q:=by
 rw [pCorr_wave]; rfl
end
end CurveBSD.BSD.P2.Displacement
section
open Filter
open scoped ContDiff
namespace CurveBSD.BSD.P2.Amplification
open Profile Filter
open scoped Topology
variable {F:Level} {P:Set Nat.Primes} {E:Profile → ℝ}
variable {p q r:Profile}
namespace Smooth
open scoped Classical Matrix.Norms.Frobenius
open Common MeasureTheory Real
def radius (n:ℕ):ℝ:=1/(n+1:ℝ)
lemma radius_le (n:ℕ):radius n≤1:=
 (div_le_one (by positivity)).mpr (by simp)
variable (F) (n:ℕ)
def bump:ContDiffBump (0:ℝ) where
 rIn:=radius n/2
 rOut:=radius n
 rIn_pos:=by unfold radius; positivity
 rIn_lt_rOut:=half_lt_self (by unfold radius; positivity)
def k:=(bump n).normed volume
lemma k_smooth:ContDiff ℝ ∞ (k n):=(bump n).contDiff_normed
lemma k_compact:HasCompactSupport (k n):=(bump n).hasCompactSupport_normed
lemma k_nonneg (x):0≤k n x:=(bump n).nonneg_normed x
lemma k_integrable:Integrable (k n):=(bump n).integrable_normed
lemma k_mass : ∫ t,k n t=1:=(bump n).integral_normed
lemma k_supp {x} (hx:k n x≠0) : |x| ≤ radius n:=by
 change x∈Function.support (k n) at hx
 rw [k,ContDiffBump.support_normed_eq,Metric.mem_ball,dist_zero_right] at hx
 exact hx.le
def raw (z:TimeAxis):=
 if F.res z.g=1 then exp (-(z.t/2))*(Fintype.card F.G*k n z.t) else 0
lemma raw_level:Function.FactorsThrough (raw F n) F.resTime:=by
 intro x y h
 have ht:x.t=y.t:=by simpa using congrArg TimeType.t h
 have hg:F.res x.g=F.res y.g:=congrArg TimeType.g h
 rw [raw,raw,ht,hg]
lemma raw_supp (z) (hz:raw F n z≠0) : |z.t| ≤ radius n:=
 k_supp n (by contrapose! hz; simp [raw,hz])
def seed:Seam:=Seam.ofCompact (raw F n) ⟨F,raw_level F n⟩
 (fun g ↦ by
  simp only [raw]
  split_ifs
  · exact (by fun_prop:ContDiff ℝ ∞ (fun t ↦ exp (-(t/2)))).mul
     (contDiff_const.mul (k_smooth n))
  · exact contDiff_const)
 ⟨_,raw_supp F n⟩
def A:Profile:=(seed F n).toProfile
lemma A_smooth:(A F n).Smooth:=(seed F n).smooth
lemma A_supp:(A F n).RadialSupp (radius n):=raw_supp F n
lemma A_good:Good F (A F n):=by
 refine ⟨fun z ↦ ?_,⟨_,A_supp F n⟩,raw_level F n,(A_smooth F n).bv⟩
 change 0≤raw F n z
 have:=k_nonneg n z.t
 unfold raw
 split_ifs <;> positivity
lemma A_bal (z):
  (A F n).bal z=if F.res z.g=1 then Fintype.card F.G*k n z.t else 0:=by
 change exp _*raw F n z=_
 simp [raw, ← mul_assoc, ← exp_add]
private lemma integrate_slot {f:ℝ → ℝ} (hf:Integrable f) (g:F.G):
  ∫ z:TimeAxis,
   (if F.res z.g=g then Fintype.card F.G*f z.t else 0) = ∫ t,f t:=by
 let v (x:F.Time):=if x.g=g then Fintype.card F.G*f x.t else 0
 have hi:Integrable v:=
  ((TimeType.measurePreserving_t.integrable_comp_of_integrable hf).const_mul _).indicator (s:={x | x.g=g})
   (measurableSet_eq_fun (f:=TimeType.g) TimeType.measurable_g measurable_const)
 refine (integral_res F hi.1).trans ?_
 rw [TimeType.integral_eq_sum hi,Finset.sum_eq_single g,smul_eq_mul]
 · simp [v,integral_const_mul]
 · intro _ _ hx; simp [v,hx]
 · simp
variable {F}
lemma smooth_signal (hp:Good F p) (g:GQ):
  (p.convolve (A F n)).signal g =
   convolution (p.signal g) (k n) (ContinuousLinearMap.mul ℝ ℝ) volume:=by
 ext t
 have hi:Integrable (fun s ↦ p.signal g s*k n (t-s)):=
  (k_compact n).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
   (p.integrable_bal_slice g).locallyIntegrable (k_smooth n).continuous t
 rw [signal,bal_convolve]
 refine Eq.trans ?_ (integrate_slot F hi (F.res g))
 congr 1
 ext z
 simp only [A_bal,TimeType.mul_g,TimeType.inv_g,map_mul,map_inv,inv_mul_eq_one,
  TimeType.mul_t,TimeType.inv_t]
 split_ifs with hz
 · rw [← hp.level.signalDown_res z.g z.t,hz,hp.level.signalDown_res,
    show -z.t+t=t-z.t by ring,signal,mul_left_comm]
 · rw [mul_zero]
lemma smoothed (hp:Good F p):(p.convolve (A F n)).Smooth:=by
 apply Profile.Smooth.of_compact (hp.convolve (A_good F n)).compact
 intro g
 change ContDiff ℝ ∞ ((p.convolve (A F n)).rawFibers g)
 rw [rawFibers_eq,Pi.mul_apply,smooth_signal n hp]
 exact ContDiff.mul (show ContDiff ℝ ∞ (fun x:ℝ => Real.exp (-(1/2)*x)) by fun_prop) ((k_compact n).contDiff_convolution_right _
  (p.integrable_bal_slice g).locallyIntegrable (k_smooth n))
open P1
def phase (y:ℝ) (f:ℝ → ℝ) (t:ℝ):ℂ:=Complex.exp ((center y-1/2)*t)*f t
lemma norm_phase (y:ℝ) (f:ℝ → ℝ) (t:ℝ) : ‖phase y f t‖ = ‖f t‖ := by
 simp [phase,Complex.norm_exp]
lemma phase_integrable (y:ℝ) {f:ℝ → ℝ} (hf:Integrable f):
  Integrable (phase y f):=
 hf.mono (by unfold phase; have:=hf.1; fun_prop)
  (ae_of_all _ fun _ ↦ (norm_phase ..).le)
def multiplier (y:ℝ):ℂ := ∫ t,phase y (k n) t
lemma norm_multiplier (y) : ‖multiplier n y‖ ≤ 1:=by
 rw [← k_mass n]
 exact norm_integral_le_of_norm_le (k_integrable n) (ae_of_all _ fun t ↦ by
  rw [norm_phase,norm_of_nonneg (k_nonneg n _)])
lemma phase_conv (y) (f h:ℝ → ℝ):
  phase y (convolution f h (ContinuousLinearMap.mul ℝ ℝ) volume) =
   convolution (phase y f) (phase y h) (ContinuousLinearMap.mul ℝ ℂ) volume:=by
 ext1 t
 rw [phase,convolution_def,convolution_def, ← integral_complex_ofReal,
  ← integral_const_mul]
 congr 1
 ext1 s
 change _*(((f s*h (t-s):ℝ):ℂ))=_*phase y h (t-s)
 unfold phase
 rw [Complex.ofReal_mul,mul_mul_mul_comm _ (f s:ℂ), ← Complex.exp_add,
  ← mul_add]
 simp
lemma fourier_smoothed (hp:Good F p) (r:Irr F.G) (y):
  (p.convolve (A F n)).fourier F r y=multiplier n y•p.fourier F r y:=by
 unfold Profile.fourier P1.fourier fourierC
 rw [← map_smul]
 congr 1
 ext1 g
 let x:=(F.liftTime ⟨0,g⟩).g
 change ∫ t,phase y ((p.convolve (A F n)).signal x) t =
  multiplier n y * ∫ t,phase y (p.signal x) t
 have hi:Integrable (p.signal x):=p.integrable_bal_slice x
 rw [smooth_signal n hp x,phase_conv,
  integral_convolution _ (phase_integrable y hi)
   (phase_integrable y (k_integrable n)),mul_comm (multiplier n y)]
 rfl
lemma energy_smoothed (hp:Good F p):
  (p.convolve (A F n)).energy≤p.energy:=by
 have hq:=hp.convolve (A_good F n)
 rw [hq.level.energy_eq,hp.level.energy_eq]
 refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
 refine (hq.bv.fourier_summable F r).tsum_le_tsum (fun y ↦ ?_) (hp.bv.fourier_summable F r)
 rw [fourier_smoothed n hp,norm_smul]
 gcongr
 exact mul_le_of_le_one_left (norm_nonneg _) (norm_multiplier n y)
def polish (F:Level) (n:ℕ) (p:Profile):=
 ((p.convolve (A F n)).convolve (A F n)).convolve (A F n)
lemma polish_good (hp:Good F p):Good F (polish F n p):=
 let ha:=A_good F n
 ((hp.convolve ha).convolve ha).convolve ha
lemma polish_supp {R:ℝ} (hp:p.RadialSupp R):
  (polish F n p).RadialSupp (R+3):=
 let ha:=A_supp F n
 (((hp.convolve ha).convolve ha).convolve ha).mono (by linarith [radius_le n])
lemma polish_energy (hp:Good F p):(polish F n p).energy≤p.energy:=
 let ha:=A_good F n
 (energy_smoothed n ((hp.convolve ha).convolve ha)).trans
  ((energy_smoothed n (hp.convolve ha)).trans (energy_smoothed n hp))
private lemma dist_smoothed (hp:Good F p) {g:GQ} {t a b:ℝ}
  (h : ∀ s,dist t s≤radius n → dist (p.signal g s) a≤b):
  dist ((p.convolve (A F n)).signal g t) a≤b:=by
 have hi:Integrable (fun s ↦ p.signal g s*k n (t-s)):=
  (k_compact n).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
   (p.integrable_bal_slice g).locallyIntegrable (k_smooth n).continuous t
 have hj:Integrable (fun s ↦ k n (t-s)):=(k_integrable n).comp_sub_left t
 have hm (x:ℝ):(∫ s,x*k n (t-s))=x:=by
  rw [integral_const_mul,integral_sub_left_eq_self,k_mass,mul_one]
 rw [smooth_signal n hp,convolution_def]
 change dist (∫ s,p.signal g s*k n (t-s)) a≤b
 rw [dist_eq_norm_sub, ← hm a, ← hm b, ← integral_sub hi (hj.const_mul a)]
 refine norm_integral_le_of_norm_le (hj.const_mul b) (ae_of_all _ fun s ↦ ?_)
 rw [← sub_mul,norm_mul,norm_of_nonneg (k_nonneg n _)]
 by_cases he:k n (t-s)=0
 · simp [he]
 · exact mul_le_mul_of_nonneg_right (h s (k_supp n he)) (k_nonneg n _)
lemma dist_polish (hp:Good F p) (z:TimeAxis) {a b:ℝ}
  (h : ∀ s,dist s z.t≤3*radius n → dist (p.bal ⟨s,z.g⟩) a≤b):
  dist ((polish F n p).bal z) a≤b:=by
 have ha:=A_good F n
 change dist ((polish F n p).signal z.g z.t) a≤b
 refine dist_smoothed n ((hp.convolve ha).convolve ha) fun v hv ↦
  dist_smoothed n (hp.convolve ha) fun u hu ↦
  dist_smoothed n hp fun s hs ↦ h s ?_
 rw [dist_comm]
 linarith [dist_triangle z.t v u,dist_triangle z.t u s]
lemma polish_pointwise (hp:Good F p):
  ∀ᵐ z,Tendsto (fun n ↦ (polish F n p).bal z) atTop (𝓝 (p.bal z)):=by
 filter_upwards [hp.bv.ae_continuousAt] with z hz
 have hc:ContinuousAt p.bal z:=by unfold bal; exact (Real.continuous_exp.comp (TimeType.continuous_t.div_const 2)).continuousAt.mul hz
 have ht:Tendsto (fun s ↦ p.bal ⟨s,z.g⟩) (𝓝 z.t) (𝓝 (p.bal z)):=
  hc.tendsto.comp ((show Continuous (fun s ↦ (⟨s,z.g⟩:TimeAxis)) from (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => z.g) continuous_id continuous_const)).tendsto _)
 have ht':Tendsto (fun n ↦ 3*radius n) atTop (𝓝 0):=by
  simpa [radius] using (tendsto_one_div_add_atTop_nhds_zero_nat
   (𝕜:=ℝ)).const_mul 3
 refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
 obtain ⟨δ,hδ,h⟩:=Metric.tendsto_nhds_nhds.mp ht _ (half_pos hε)
 filter_upwards [ht'.eventually_lt_const hδ] with n hn
 exact lt_of_le_of_lt (dist_polish n hp z fun s hs ↦ (h (hs.trans_lt hn)).le)
  (half_lt_self hε)
private lemma off (n:ℕ) {R:ℝ} (hs:p.RadialSupp R)
  (z) (hz:z∉slab (R+3)):
  polish F n p z=0∧p z=0:=
 ⟨not_ne_iff.mp (mt (polish_supp n hs z) hz),
  not_ne_iff.mp (mt (hs.mono (show R≤R+3 by linarith) z) hz)⟩
lemma polish_signal (hp:Good F p):
  Tendsto (fun n ↦ ∫ z,dist ((polish F n p).bal z) (p.bal z)) atTop (𝓝 0):=by
 obtain ⟨R,hR⟩:=hp.compact
 obtain ⟨C,hC⟩:=p.bounded_bal
 rw [← integral_zero (α:=TimeAxis) (μ:=volume) (G:=ℝ)]
 refine tendsto_integral_of_dominated_convergence _ (fun n ↦
  ((polish F n p).integrable_bal.sub p.integrable_bal).norm.1)
  (integrable_slab (R+3) (C+C)) ?_ ?_
 · intro n
   refine ae_of_all _ fun z ↦ ?_
   rw [norm_of_nonneg dist_nonneg]
   by_cases hz:z∈slab (R+3)
   · rw [Set.indicator_of_mem hz]
     exact dist_polish n hp z fun s _ ↦
      (dist_le_norm_add_norm ..).trans (add_le_add (hC _) (hC _))
   · obtain ⟨h1,h2⟩:=off (F:=F) n hR z hz
     simp [hz,bal,h1,h2]
 · filter_upwards [polish_pointwise hp] with z hz
   exact tendsto_iff_dist_tendsto_zero.mp hz
lemma polish_profile (hp:Good F p):
  Tendsto (fun n ↦ ∫ z, |polish F n p z-p z|) atTop (𝓝 0):=by
 obtain ⟨R,hR⟩:=hp.compact
 have ht:=(polish_signal hp).const_mul (exp ((R+3)/2))
 rw [mul_zero] at ht
 refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) ht
 rw [← integral_const_mul]
 refine integral_mono ((polish F n p).integrable.sub p.integrable).norm
  (((polish F n p).integrable_bal.sub p.integrable_bal).norm.const_mul _) (fun z ↦ ?_)
 change |polish F n p z-p z| ≤ _ * |(polish F n p).bal z-p.bal z|
 rw [bal,bal, ← mul_sub,abs_mul,abs_of_pos (exp_pos _), ← mul_assoc, ← exp_add]
 by_cases hz:z∈slab (R+3)
 · apply le_mul_of_one_le_left (abs_nonneg _)
   change |z.t| ≤ R+3 at hz
   exact one_le_exp (by linarith [(abs_le.mp hz).1])
 · obtain ⟨h1,h2⟩:=off (F:=F) n hR z hz
   simp [h1,h2]
end Smooth
open Smooth
lemma upper_via_smooth (h:Bounds F P E)
  (triple : ∀ {a b c},Good F a → a.Smooth → Good F b → b.Smooth → Good F c → c.Smooth →
   E ((a.convolve b).convolve c)=((a.convolve b).convolve c).energy)
  (hp:Good F p):E p≤p.energy:=by
 obtain ⟨R,hR⟩:=hp.compact
 apply le_of_forall_lt_imp_le_of_dense
 intro x hx
 obtain ⟨n,hn⟩:=(h.lsc hp (fun n ↦ polish_good n hp)
  ⟨_,fun n ↦ polish_supp n hR⟩ (polish_profile hp) x hx).exists
 have ha:=A_good F n
 have hs:=A_smooth F n
 exact hn.trans ((triple (hp.convolve ha) (smoothed n hp) ha hs ha hs).le.trans
  (polish_energy n hp))
end CurveBSD.BSD.P2.Amplification
end
section
open MeasureTheory
namespace CurveBSD.BSD.P2.Displacement
open P1 Common MeasureTheory MeasureTheory Set
open scoped Real ComplexConjugate ENNReal
def selector (t:ℝ):=if t=0 then (1/2:ℝ) else if 0<t then 1 else 0
lemma selector_neg (t:ℝ):selector (-t)=1-selector t:=by
 unfold selector
 split_ifs <;> try linarith
 all_goals exfalso; grind
lemma selector_mem (t:ℝ):selector t∈Icc 0 1:=by
 unfold selector; split_ifs <;> norm_num
lemma measurable_selector:Measurable selector:=
 measurable_const.ite (measurableSet_singleton _) (measurable_const.ite measurableSet_Ioi measurable_const)
structure Off (F:Level) (p q:Profile):Prop where
 hp:p.Phase F
 hq:q.Phase F
 hd : ∀ᵐ x,p x*q x=0
namespace Off
variable {F:Level} {p q:Profile}
lemma measurable_wave:Measurable (wave F p q):=
 (measurable_kernel F p q).stronglyMeasurable.integral_prod_left'.measurable
lemma wave_inv (y:F.Time):
  wave F q p y⁻¹=y.R*wave F p q y:=by
 rw [wave, ← integral_mul_right_eq_self _ y,wave, ← integral_const_mul]
 refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
 simp only [TimeType.mul_R,mul_inv_cancel_right]
 ring
lemma point_central:(Law.point (1:F.G)).IsCentral:=by
 classical
 intro x g
 simp [Law.point_apply,mul_inv_eq_one]
variable (h:Off F p q)
include h
lemma flip:Off F q p:=⟨h.hq,h.hp,by simpa only [mul_comm] using h.hd⟩
lemma nonneg (y:F.Time):0≤wave F p q y:=
 wave_nonneg F h.hp.nonneg h.hq.nonneg y
lemma wave_one:wave F p q 1=0:=by
 apply integral_eq_zero_of_ae
 filter_upwards [(h.hp.level.ae_down_iff h.hq.level (fun x y ↦ x*y=0)).mpr h.hd] with x hx
 rw [Pi.zero_apply,mul_one,mul_assoc,hx,mul_zero]
lemma compact:HasCompactSupport (wave F p q):=by
 obtain ⟨R,hR⟩:=wave_support F h.hp.compact h.hq.compact
 exact .of_support_subset_isCompact (TimeType.isCompact_preimage_t (s:=Icc (-R) R) isCompact_Icc)
  (fun y hy ↦ abs_le.mp (le_of_not_gt fun e ↦ hy (hR y e)))
lemma linear : ∃ C, ∀ t, |wave F p q ⟨t,1⟩| ≤ C * |t| := by
 obtain ⟨R,hR⟩:=wave_support F h.hp.compact h.hq.compact
 obtain ⟨D,hD⟩:=(test h.hp).lipschitz_corr (test h.hq)
 let L:=Law.point (1:F.G)
 let f:=corr L (p.signalDown F) (q.signalDown F)
 have e (t):Real.exp (-t/2)*f t=wave F p q ⟨t,1⟩:=by
  simpa using corr_wave F p q point_central t
 have e₀:=e 0
 change _=wave F p q 1 at e₀
 simp only [neg_zero,zero_div,Real.exp_zero,one_mul,h.wave_one] at e₀
 refine ⟨Real.exp (R/2)*D,fun t ↦ ?_⟩
 by_cases ht:R < |t|
 · rw [hR _ ht]; simp only [abs_zero]; positivity
 rw [← e,abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc]
 gcongr
 · exact (neg_le_abs t).trans (not_lt.mp ht)
 · simpa [← Real.dist_eq,e₀] using
    (show dist (f t) (f 0)≤D*dist t 0 from (hD L).dist_le_mul t 0)
lemma integrable_wave:Integrable (wave F p q) (gammaTotal F):=by
 obtain ⟨_,hc⟩:=wave_bounded F p q
 obtain ⟨_,hd⟩:=h.linear
 exact integrable_gammaTotal F measurable_wave h.compact hc hd
lemma integrable_wave_local (w:Place F):Integrable (wave F p q) (gamma F w):=by
 obtain ⟨_,hc⟩:=wave_bounded F p q
 obtain ⟨_,hd⟩:=h.linear
 exact integrable_gamma F w measurable_wave h.compact hc hd
lemma integrable_kernel:
  Integrable (kernel F p q) (volume.prod (gammaTotal F)):=by
 refine (integrable_prod_iff' (measurable_kernel F p q).aestronglyMeasurable).mpr
  ⟨ae_of_all _ (wave_integrable F p q), ?_⟩
 simp only [Real.norm_of_nonneg (kernel_nonneg h.hp.nonneg h.hq.nonneg _)]
 exact h.integrable_wave
end Off
variable (F:Level) (p q:Profile)
def front (y:F.Time):=selector y.t*wave F p q y
lemma integrable_front_of {μ:Measure F.Time} (hi:Integrable (wave F p q) μ):
  Integrable (front F p q) μ:=by
 apply hi.bdd_mul (c:=1) (measurable_selector.comp TimeType.measurable_t).aestronglyMeasurable
 filter_upwards with y
 rw [Function.comp_apply,Real.norm_of_nonneg (selector_mem _).1]
 exact (selector_mem _).2
def half:ℝ := ∫ y,front F p q y ∂gammaTotal F
variable {F p q}
private lemma total_inv {f:F.Time → ℝ≥0∞} (hf:Measurable f):
  (∫⁻ x,ENNReal.ofReal x⁻¹.R*f x⁻¹ ∂gammaTotal F) =
   ∫⁻ x,f x ∂gammaTotal F:=by
 rw [lintegral_gammaTotal,lintegral_gammaTotal]
 simp only [lintegral_gamma_inv F _ hf]
namespace Off
variable (h:Off F p q)
include h
lemma integrable_front:Integrable (front F p q) (gammaTotal F):=
 integrable_front_of F p q h.integrable_wave
lemma integrable_front_local (w:Place F):Integrable (front F p q) (gamma F w):=
 integrable_front_of F p q (h.integrable_wave_local w)
lemma integral_kernel:
  (∫ z,kernel F p q z ∂volume.prod (gammaTotal F))=half F p q+half F q p:=by
 rw [integral_prod_symm _ h.integrable_kernel]
 change (∫ y,wave F p q y ∂gammaTotal F)=_
 rw [half,half, ← sub_eq_iff_eq_add', ← integral_sub h.integrable_wave h.integrable_front]
 have ha (y):0≤wave F p q y-front F p q y:=
  sub_nonneg.mpr (mul_le_of_le_one_left (h.nonneg _) (selector_mem _).2)
 have hb (y):0≤front F q p y:=mul_nonneg (selector_mem _).1 (h.flip.nonneg _)
 have hm:Measurable (front F q p):=
  (measurable_selector.comp TimeType.measurable_t).mul measurable_wave
 rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg ha) (integral_nonneg hb)]
 rw [ofReal_integral_eq_lintegral_ofReal (h.integrable_wave.sub' h.integrable_front) (ae_of_all _ ha),
  ofReal_integral_eq_lintegral_ofReal h.flip.integrable_front (ae_of_all _ hb),
  ← total_inv hm.ennreal_ofReal]
 refine lintegral_congr fun y ↦ ?_
 rw [← ENNReal.ofReal_mul y⁻¹.R_pos.le,front,front,wave_inv,TimeType.inv_R,TimeType.inv_t,
  selector_neg,mul_left_comm y.R⁻¹,inv_mul_cancel_left₀ (TimeType.R_ne_zero _)]
 ring_nf
end Off
variable (F p q)
def sheet (r:Irr F.G) (y:ℝ):ℂ:=
 weilH r (q.signalDown F) (p.signalDown F) (center y)/(2*π)
def pulse (r:Irr F.G) (t:ℝ):ℂ:=
 ∫ y,Complex.exp (-center y*t)*sheet F p q r y
lemma pulse_zero (r:Irr F.G):pulse F p q r 0 = ∫ y,sheet F p q r y:=by simp [pulse]
variable {F p q}
namespace Off
variable (h:Off F p q)
include h
lemma integrable_sheet (r:Irr F.G):Integrable (sheet F p q r):=by
 unfold sheet weilH
 simp only [conj_center,one_sub_center,neg_neg]
 exact ((test h.hp).integrable_fourier_pair (test h.hq) r).div_const _
lemma central {L:Common.Law F.G} (hL:L.IsCentral) (t:ℝ):
  ∑ r:Irr F.G,L.expect r.char*pulse F p q r t =
   ↑(L.expect fun g ↦ wave F p q ⟨t,g⟩):=by
 rw [← corr_wave F p q hL,Complex.ofReal_mul,(test h.hp).corr_formula (test h.hq) hL,
  Finset.mul_sum]
 refine Finset.sum_congr rfl fun r _ ↦ ?_
 rw [mul_div_assoc,mul_left_comm (↑(Real.exp _):ℂ)]
 congr 1
 rw [pulse, ← integral_div, ← integral_const_mul]
 refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
 simp only [sheet,weilH,conj_center,one_sub_center,neg_neg,Complex.ofReal_exp]
 rw [show -P1.center y*t = ↑(-t/2:ℝ) + -Complex.I*y*t by
  unfold P1.center; push_cast; ring,Complex.exp_add]
 ring
lemma pulse_dim (t:ℝ):
  ∑ r:Irr F.G,r.d*pulse F p q r t = ↑(wave F p q ⟨t,1⟩):=by
 simpa [Irr.char_one] using h.central point_central t
lemma pulse_cancel:
  ∑ r:Irr F.G,r.d*pulse F p q r 0=0:=by
 rw [h.pulse_dim,show (⟨0,1⟩:F.Time)=1 from rfl,h.wave_one,Complex.ofReal_zero]
end Off
end CurveBSD.BSD.P2.Displacement
end
section
open MeasureTheory
namespace CurveBSD.BSD.P2.Displacement
open P1 Common MeasureTheory MeasureTheory Set
variable {F:Level} {p q:Profile}
lemma mass_finite {l:Nat.Primes} (w:AbovePrime F l):
  F.mass (.finite w.val)=(Nat.card (AbovePrime F l):ℝ)⁻¹:=
 degWeight_above w
variable (F p q)
def conductorPair:=
 ∑ r:Irr F.G,r.artin.logConductor*((pulse F p q r 0).re/2)
def finitePart (l:Nat.Primes):=
 ∑ v:AbovePrime F l,F.mass (.finite v.val) *
  ∫ y,front F p q y ∂gamma F (.finite v.val)
namespace Off
variable {F p q} (h:Off F p q)
private def band (F:Level) (p q:Profile) (v:FPlace F) (j:ℤ):=
 ∫ y,front F p q y ∂atomBand v j
include h
private lemma hasSum_band (v:FPlace F):
  HasSum (band F p q v) (∫ y,front F p q y ∂gamma F (.finite v)):=
 hasSum_integral_measure (μ:=atomBand v) (h.integrable_front_local (.finite v))
private lemma band_eq [Fintype F.G] (v:FPlace F) (j):
  band F p q v j =
   ∑ g,weight v j g *
    (selector (j*Real.log v.p)*wave F p q ⟨j*Real.log v.p,g⟩):=by
 have hi:Integrable (front F p q) (atomBand v j):=
  (h.integrable_front_local (.finite v)).mono_measure (Measure.le_sum (atomBand v) j)
 rw [band,atomBand]
 unfold atomBand at hi
 rw [← (hasSum_integral_measure hi).tsum_eq,tsum_fintype]
 simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (weight_nonneg ..),
  front,smul_eq_mul]
 rfl
private lemma band_neg (v:FPlace F) {j:ℤ} (hj:j<0):band F p q v j=0:=by
 let:=Fintype.ofFinite F.G
 have ht:j*Real.log v.p<0:=
  mul_neg_of_neg_of_pos (by exact_mod_cast hj) (log_prime_pos _)
 simp [h.band_eq,selector,ht.ne,not_lt_of_ge ht.le]
private lemma band_pos (v:FPlace F) {j:ℤ} (hj:0<j):
  band F p q v j=Real.log v.p *
   (v.frobDist ℚ j).expect (fun g ↦ wave F p q ⟨j*Real.log v.p,g⟩):=by
 let:=Fintype.ofFinite F.G
 have ht:0<j*Real.log v.p:=
  mul_pos (by exact_mod_cast hj) (log_prime_pos _)
 rw [h.band_eq,Law.expect_eq]
 simp only [selector,ite_eq_right ht.ne',ite_eq_left ht,one_mul,weight,ite_eq_right hj.ne',
  min_eq_left (Real.one_le_exp_iff.mpr ht.le),mul_one,mul_assoc,smul_eq_mul,Finset.mul_sum]
private lemma band_zero (v:FPlace F):
  IntegrableOn
   (fun u ↦ (v.ramDist ℚ u).expect (fun g ↦ wave F p q ⟨0,g⟩))
   (Ioi (-1:ℝ)) ∧
  band F p q v 0=Real.log v.p/2 *
   ∫ u in Ioi (-1:ℝ),(v.ramDist ℚ u).expect (fun g ↦ wave F p q ⟨0,g⟩):=by
 let:=Fintype.ofFinite F.G
 simp only [h.band_eq,Int.cast_zero,zero_mul,Law.expect_eq,smul_eq_mul]
 have hz:wave F p q ⟨0,1⟩=0:=h.wave_one
 have hi (g) (_:g∈Finset.univ):
   Integrable (fun u ↦ v.ramDist ℚ u g*wave F p q ⟨0,g⟩)
    (volume.restrict (Ioi (-1:ℝ))):=by
  by_cases hg:g=1
  · simp [hg,hz]
  exact (integrableOn_ramDist v hg).integrable.mul_const _
 refine ⟨integrable_finsetSum _ hi, ?_⟩
 rw [integral_finsetSum _ hi,Finset.mul_sum]
 refine Finset.sum_congr rfl fun g _ ↦ ?_
 rw [integral_mul_const,weight,selector,ite_eq_left rfl,ite_eq_left rfl]
 split
 · subst g; simp [hz]
 · ring
private lemma ram (l:Nat.Primes) (u:ℝ):
  (ramLaw F l u).expect (fun g ↦ wave F p q ⟨0,g⟩) =
   -∑ r:Irr F.G,r.artin.codim (ratPlace l) u*(pulse F p q r 0).re:=by
 have he:=h.central (isCentral_ramLaw F l u) 0
 simp_rw [Irr.expect_ramLaw,sub_mul] at he
 rw [Finset.sum_sub_distrib,h.pulse_cancel,zero_sub] at he
 rw [← Complex.ofReal_re ((ramLaw F l u).expect _), ← he]
 simp only [Complex.neg_re,Complex.re_sum,Complex.re_ofReal_mul]
private def batch (F:Level) (p q:Profile) (l:Nat.Primes) (j:ℤ):=
 ∑ v:AbovePrime F l,F.mass (.finite v.val)*band F p q v.val j
private lemma batch_pos (l:Nat.Primes) (j:ℕ+):
  batch F p q l j=pCorr F (l,j) (p.signalDown F) (q.signalDown F):=by
 rw [batch,pCorr_wave,expect_frobLaw,smul_eq_mul]
 have hj:0<(j:ℤ):=by exact_mod_cast j.pos
 simp only [h.band_pos _ hj,mass_finite,place_above,primeTime,Int.cast_natCast,Finset.mul_sum,
  mul_left_comm (Real.log _)]
private lemma batch_zero (l:Nat.Primes):
  batch F p q l 0 =
   -∑ r:Irr F.G,Real.log l*r.artin.conductorExp (ratPlace l) *
    ((pulse F p q r 0).re/2):=by
 trans Real.log l/2 * ∫ u in Ioi (-1:ℝ),
  (ramLaw F l u).expect (fun g ↦ wave F p q ⟨0,g⟩)
 · unfold batch
   simp only [(h.band_zero _).2,expect_ramLaw,mass_finite,place_above,smul_eq_mul]
   rw [integral_const_mul,integral_finsetSum]
   · simp only [Finset.mul_sum,mul_left_comm (Real.log l/2)]
   · exact fun v _ ↦ (h.band_zero _).1
 simp_rw [h.ram]
 rw [integral_neg,integral_finsetSum,mul_neg,Finset.mul_sum]
 · congr 1
   refine Finset.sum_congr rfl fun r _ ↦ ?_
   rw [integral_mul_const,ArtinRep.conductorExp]
   ring
 · exact fun r _ ↦ (r.artin.integrableOn_codim _).integrable.mul_const _
private lemma hasSum_batch_zero:
  HasSum (fun l ↦ batch F p q l 0) (-conductorPair F p q):=by
 have hc (r:Irr F.G):HasSum (fun l:Nat.Primes ↦ Real.log l*r.artin.conductorExp (ratPlace l))
   r.artin.logConductor:=r.artin.hasSum_logConductor
 exact HasSum.congr_fun (hasSum_sum (fun r (_:r∈Finset.univ) ↦
  (hc r).mul_right ((pulse F p q r 0).re/2))).neg h.batch_zero
private lemma finitePart_eq (l):
  finitePart F p q l =
   (∑' j,pCorr F (l,j) (p.signalDown F) (q.signalDown F))+batch F p q l 0:=by
 have hs:HasSum (batch F p q l) (finitePart F p q l):=
  hasSum_sum fun v _ ↦ (h.hasSum_band _).mul_left _
 have hi:Function.Injective (fun j:ℕ+ ↦ (j:ℤ)):=fun _ _ hj ↦
  Subtype.ext (Int.ofNat_inj.mp hj)
 rw [← hs.tsum_eq,hs.summable.tsum_eq_add_tsum_ite 0,add_comm, ← hi.tsum_eq]
 · congr 1
   refine tsum_congr fun j ↦ ?_
   rw [ite_eq_right (by exact_mod_cast j.pos.ne'),h.batch_pos]
 · intro j hj
   have hj':0<j:=by
    by_contra! he
    rcases he.eq_or_lt with rfl | hneg
    · exact hj (by simp)
    · exact hj (by simp [batch,h.band_neg _ hneg])
   exact ⟨⟨j.toNat,by omega⟩,Int.toNat_of_nonneg hj'.le⟩
lemma tsum_finitePart:
  (∑' l,finitePart F p q l) =
   pSum F univ (p.signalDown F) (q.signalDown F)-conductorPair F p q:=by
 have hs:=(test h.hp).summable_pCorr (test h.hq)
 rw [pSum_univ,hs.tsum_prod,sub_eq_add_neg]
 exact (HasSum.congr_fun (hs.prod.hasSum.add h.hasSum_batch_zero) h.finitePart_eq).tsum_eq
end Off
def infinitePart:=
 ∑' v:IPlace F,F.mass (.infinite v) * ∫ y,front F p q y ∂gamma F (.infinite v)
private lemma split_places {f:Place F → ℝ} (hf:Summable f):
  (∑' w,f w) =
   (∑' l, ∑ v:AbovePrime F l,f (.finite v)) + ∑' w,f (.infinite w):=by
 let e:FPlace F⊕IPlace F ≃ Place F:=
  ⟨Sum.elim Place.finite Place.infinite,fun
   | .finite v => .inl v
   | .infinite v => .inr v,by rintro (_|_) <;> rfl,by rintro (_|_) <;> rfl⟩
 have hs:=e.summable_iff.mpr hf
 have hl:=hs.comp_injective Sum.inl_injective
 rw [← e.tsum_eq f]
 refine (hl.tsum_sum (hs.comp_injective Sum.inr_injective)).trans ?_
 exact congrArg (· + ∑' w,f (.infinite w)) (tsum_places hl)
variable {F p q}
lemma Off.half_split (h:Off F p q):
  half F p q=(∑' l,finitePart F p q l)+infinitePart F p q:=by
 have hs:=hasSum_integral_gammaTotal F h.integrable_front
 rw [half, ← hs.tsum_eq,split_places F hs.summable]
 rfl
lemma Off.half_eq (h:Off F p q):
  half F p q =
   pSum F univ (p.signalDown F) (q.signalDown F)-conductorPair F p q+infinitePart F p q:=by
 rw [h.half_split,h.tsum_finitePart]
structure Forward (F:Level) (p q:Profile):Prop extends Off F p q where
 forward : ∀ y:F.Time,y.t≤0 → wave F p q y=0
namespace Forward
variable (h:Forward F p q)
include h
lemma front_eq:front F p q=wave F p q:=by
 funext y
 rcases le_or_gt y.t 0 with hy|hy
 · rw [front,h.forward y hy,mul_zero]
 simp [front,selector,hy,hy.ne']
lemma band_rev (l:Nat.Primes) (j:ℕ):primeBand F l j q p=0:=by
 apply primeBand_wave_zero
 intro g
 rw [← inv_inv (⟨_,g⟩:F.Time),Off.wave_inv,h.forward,mul_zero]
 rw [TimeType.inv_t,neg_nonpos]
 exact mul_nonneg (by positivity) (log_prime_pos _).le
lemma finitePart_eq (l:Nat.Primes):
  finitePart F p q l=primeSum F l univ p q:=by
 rw [h.toOff.finitePart_eq,primeSum_univ]
 have hz (g):wave F p q ⟨0,g⟩=0:=h.forward _ le_rfl
 have hb:Off.batch F p q l 0=0:=by
  simp [Off.batch,(h.toOff.band_zero _).2,hz]
 simp only [pCorr_band,hb,add_zero,h.band_rev]
end Forward
end CurveBSD.BSD.P2.Displacement
end
section
open MeasureTheory
namespace CurveBSD.BSD.P2.Displacement
open P1 Common MeasureTheory MeasureTheory Set
open scoped Real
variable {F:Level} {p q:Profile}
lemma mass_infinite (w:IPlace F):
  F.mass (.infinite w)=(Nat.card (IPlace F):ℝ)⁻¹:=by
 let v:=w.below ℚ
 let V:={w:IPlace F // w.below ℚ=v}
 let:=Fintype.ofFinite V
 have he (w':V):w'.val.relDegree ℚ=w.localDegree:=by
  obtain ⟨σ,e⟩:=IPlace.exists_smul_eq (show w.below ℚ=w'.val.below ℚ from Subsingleton.elim ..)
  rw [← e,IPlace.relDegree_smul,IPlace.relDegree_rat]
 have eq:V ≃ IPlace F:=Equiv.subtypeUnivEquiv (fun _ ↦ Subsingleton.elim ..)
 change (w.localDegree:ℝ)/Module.finrank ℚ F=_
 rw [← Nat.card_congr eq,Nat.card_eq_fintype_card, ← v.sum_relDegree F,
  Finset.sum_congr rfl (fun w _ ↦ he w),Finset.sum_const,Finset.card_univ,smul_eq_mul,
  Nat.cast_mul]
 have hw:0<(w.localDegree:ℝ):=by exact_mod_cast w.localDegree_pos
 field_simp
namespace Off
variable (h:Off F p q)
private def radial (F:Level) (p q:Profile) (t:ℝ):=
 idDensity t*wave F p q ⟨t,1⟩ +
  conjDensity t*(archLaw F).expect (fun g ↦ wave F p q ⟨t,g⟩)
include h
private lemma infinite_eq:
  infinitePart F p q = ∫ t in Ioi (0:ℝ),radial F p q t:=by
 let:=Fintype.ofFinite (IPlace F)
 have hi (w:IPlace F):=(integrable_gamma_infinite_iff w _).mp
  (h.integrable_front_local (.infinite w))
 rw [infinitePart,tsum_fintype]
 simp only [mass_infinite,integral_gamma_infinite _ (h.integrable_front_local (.infinite _))]
 simp_rw [← Finset.mul_sum]
 have he (w:IPlace F):=integral_add (hi w).1 (hi w).2
 simp_rw [← he]
 rw [← integral_finsetSum, ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
 swap
 · exact fun w _ ↦ (hi w).1.add (hi w).2
 let:=nonempty_iPlace F
 have hc:(Fintype.card (IPlace F):ℝ)≠0:=by exact_mod_cast Fintype.card_pos.ne'
 apply integral_congr_ae
 filter_upwards [show ∀ᵐ t:ℝ,t≠0 from by simp [ae_iff]] with t ht
 simp only [front,selector,indicator,mem_Ioi,ht,ite_false]
 split
 · rw [radial,expect_archLaw]
   simp only [one_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Nat.card_eq_fintype_card,nsmul_eq_mul, ← Finset.mul_sum,smul_eq_mul]
   rw [mul_add,inv_mul_cancel_left₀ hc,mul_left_comm (conjDensity t)]
 · simp
private lemma integrable_log (r:Irr F.G):
  Integrable (fun y ↦ ‖sheet F p q r y‖ * Real.log (2 + |y|)):=by
 obtain ⟨C,hC,hl⟩:=archLogDeriv_lower
 have hi:Integrable (fun y ↦ sheet F p q r y*archLogDeriv r (P1.center y)):=by
  simp only [sheet,div_mul_eq_mul_div]
  exact ((test h.hq).integrable_arch (test h.hp) r).div_const _
 apply (((hi.norm.div_const (r.d:ℝ)).add
  ((h.integrable_sheet r).norm.mul_const C)).mul_const 2).mono'
 · exact (h.integrable_sheet r).norm.aestronglyMeasurable.mul
    (show Measurable (fun y:ℝ ↦ Real.log (2 + |y|)) from by fun_prop).aestronglyMeasurable
 · filter_upwards with y
   rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.log_nonneg
    (show 1≤2 + |y| by linarith [abs_nonneg y]))),Pi.add_apply,norm_mul,
    mul_div_assoc, ← mul_add,mul_assoc]
   have hd:0<(r.d:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
   have hm:=(le_div_iff₀' hd).mpr ((hl F r y).trans (Complex.re_le_norm _))
   exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
open ArchTime
private lemma spectral_slot (r:Irr F.G):
  (∫ y,sheet F p q r y*archLogDeriv r (P1.center y)) =
   pulse F p q r 0*tail r + ∫ t in Ioi (0:ℝ),beat r (sheet F p q r) t:=by
 rw [pulse_zero]; exact pairing (h.integrable_sheet r) (h.integrable_log r) r
private lemma spectral:
  yPair F (p.signalDown F) (q.signalDown F) =
   conductorPair F p q+(∫ t in Ioi (0:ℝ), ∑ r,beat r (sheet F p q r) t).re:=by
 trans (∑ r, ∫ y,sheet F p q r y*archLogDeriv r (P1.center y)).re
 · rw [yPair,Complex.re_sum]
   refine Finset.sum_congr rfl fun r _ ↦ ?_
   simp only [sheet,div_mul_eq_mul_div,integral_div]
   rw [← Complex.div_ofReal_re]
   push_cast
   rfl
 simp only [h.spectral_slot,Finset.sum_add_distrib,Complex.add_re]
 rw [integral_finsetSum]
 swap
 · exact fun r _ ↦ integrable_beat (h.integrable_sheet r) (h.integrable_log r) r
 congr 1
 simp only [tail,mul_add, ← mul_assoc,Finset.sum_add_distrib]
 simp only [mul_comm (pulse _ _ _ _ 0), ← Finset.sum_mul,h.pulse_cancel,zero_mul,add_zero,
  Complex.re_sum]
 unfold conductorPair
 refine Finset.sum_congr rfl fun r _ ↦ ?_
 rw [div_mul_eq_mul_div]
 simp [mul_div_assoc]
omit h
private def multiplier (F:Level) (r:Irr F.G) (t:ℝ):ℂ:=
 idDensity t*r.d+conjDensity t*(archLaw F).expect r.char
private lemma multiplier_eq (r:Irr F.G) {t:ℝ} (ht:0<t):
  multiplier F r t=multt r t:=by
 unfold multt
 have h₁:(1:ℂ)-Complex.exp (-t)≠0:=by
  exact_mod_cast show (1:ℝ)-Real.exp (-t)≠0 from
   (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))).ne'
 have h₂:(1:ℂ)+Complex.exp (-t)≠0:=by
  exact_mod_cast show (1:ℝ)+Real.exp (-t)≠0 by positivity
 rw [multiplier,idDensity_of_pos ht,conjDensity,Irr.expect_archLaw,dim]
 push_cast
 rw [show 1-Complex.exp (-2*t)=(1-Complex.exp (-t))*(1+Complex.exp (-t)) by
  rw [show -2*(t:ℂ) = -t + -t by ring,Complex.exp_add]; ring]
 field_simp
 ring
include h
private lemma beat_eq (r:Irr F.G) {t:ℝ} (ht:0<t):
  beat r (sheet F p q r) t =
   spike t*(r.d*pulse F p q r 0)-multiplier F r t*pulse F p q r t:=by
 rw [multiplier_eq r ht,pulse_zero]
 exact ArchTime.beat_eq (h.integrable_sheet r) r ht
private lemma sum_beat {t:ℝ} (ht:0<t):
  (∑ r,beat r (sheet F p q r) t) = -↑(radial F p q t):=by
 simp only [h.beat_eq _ ht,Finset.sum_sub_distrib, ← Finset.mul_sum,h.pulse_cancel,mul_zero,
  zero_sub]
 simp only [radial,multiplier,add_mul,mul_assoc,Finset.sum_add_distrib, ← Finset.mul_sum]
 rw [h.pulse_dim,h.central (isCentral_archLaw F),Complex.ofReal_add,
  Complex.ofReal_mul,Complex.ofReal_mul]
private lemma completion:
  yPair F (p.signalDown F) (q.signalDown F) =
   conductorPair F p q-infinitePart F p q:=by
 rw [h.spectral,h.infinite_eq, ← Complex.ofReal_re (∫ t in Ioi (0:ℝ),radial F p q t),
  ← integral_complex_ofReal,sub_eq_add_neg, ← Complex.neg_re, ← integral_neg]
 congr 2
 exact setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ h.sum_beat ht)
private lemma half_final:
  half F p q=pSum F univ (p.signalDown F) (q.signalDown F)
   - yPair F (p.signalDown F) (q.signalDown F):=by
 rw [h.half_eq,h.completion]
 ring
end Off
lemma off_diagonal (hp:p.Phase F) (hq:q.Phase F) (hd : ∀ᵐ x,p x*q x=0):
  Integrable (kernel F p q) (volume.prod (gammaTotal F)) ∧
  p.contact q = ∫ z,kernel F p q z ∂volume.prod (gammaTotal F):=by
 have h:Off F p q:=⟨hp,hq,hd⟩
 refine ⟨h.integrable_kernel, ?_⟩
 rw [h.integral_kernel,h.half_final,h.flip.half_final,Profile.contact,cross_eq hp hq]
 ring
end CurveBSD.BSD.P2.Displacement
end
section
open Filter
open MeasureTheory
namespace CurveBSD.BSD.P2.Displacement
open P1 Common MeasureTheory MeasureTheory Real Set Filter Asymptotics
variable {F:Level} {p q:Profile}
namespace Forward
variable (h:Forward F p q)
include h
private lemma contact_eq:
  p.contact q=(∑' l,primeSum F l univ p q)+infinitePart F p q:=by
 have hi:=off_diagonal h.hp h.hq h.hd
 rw [hi.2,integral_prod_symm _ hi.1]
 trans half F p q
 · rw [half,h.front_eq]
   rfl
 simp only [h.toOff.half_split,h.finitePart_eq]
private lemma error_eq (primes:Set Nat.Primes) (J:Set ℕ+):
  primePair F primes J p q-p.cross q =
   infinitePart F p q+(∑' l : ↥(primesᶜ),primeSum F l J p q) +
    ∑' l,primeSum F l Jᶜ p q:=by
 have he:=h.contact_eq
 simp only [Profile.contact, ← primeSum_add_compl F _ J h.hp.compact h.hq.compact] at he
 have hs J:=summable_primeSum F J h.hp.compact h.hq.compact
 rw [(hs J).tsum_add (hs Jᶜ),
  ← ((hs J).subtype (· ∈ primes)).tsum_add_tsum_compl ((hs J).subtype (· ∈ primesᶜ))] at he
 unfold primePair
 linarith only [he]
end Forward
private structure Slice (F:Level) (p q:Profile) (a R C:ℝ):Prop extends Off F p q where
 radius:0≤R
 height:0≤C
 gap:1≤a-R
 support : ∀ y:F.Time,y.t∉Icc (a-R) (a+R) → wave F p q y=0
 upper : ∀ y,wave F p q y≤C*exp (-a/2)
private lemma eventual_slice (hp:p.Phase F) (hq:q.Phase F):
  ∃ R C, ∀ᶠ a in atTop,Slice F p (q.U ⟨a,1⟩) a R C:=by
 obtain ⟨C,hC⟩:=wave_bounded F p q
 obtain ⟨R,hR⟩:=wave_support F hp.compact hq.compact
 obtain ⟨u,hu⟩:=hp.compact
 obtain ⟨v,hv⟩:=hq.compact
 refine ⟨|R|, C, ?_⟩
 filter_upwards [eventually_gt_atTop (u+v),eventually_ge_atTop (1 + |R|)] with a ha h
 refine ⟨⟨hp,hq.U _, ?_⟩,abs_nonneg _,(abs_nonneg _).trans (hC 1),by linarith, ?_, ?_⟩
 · filter_upwards with x
   rw [Profile.U_apply]
   by_contra he
   obtain ⟨hx,hq⟩:=mul_ne_zero_iff.mp he
   have h':=hv _ (mul_ne_zero_iff.mp hq).2
   rw [TimeType.mul_t,TimeType.inv_t] at h'
   linarith [hu x hx,le_abs_self x.t,neg_le_abs (x.t + -a)]
 · intro y hy
   rw [wave_U_right,hR,mul_zero]
   by_contra! he
   rw [TimeType.mul_t,abs_le] at he
   exact hy ⟨by linarith [le_abs_self R],by linarith [le_abs_self R]⟩
 · intro y
   rw [wave_U_right,mul_comm C]
   exact mul_le_mul_of_nonneg_left (le_of_abs_le (hC _)) (exp_pos _).le
namespace Slice
variable {a R C:ℝ} (h:Slice F p q a R C)
private lemma avg_le {ι:Type*} [Fintype ι] (f:ι → ℝ) {B:ℝ} (hB:0≤B)
  (hf : ∀ i, |f i| ≤ B):
  |∑ i,(Nat.card ι:ℝ)⁻¹*f i| ≤ B:=by
 cases isEmpty_or_nonempty ι
 · simp [hB]
 have hi:0<(Fintype.card ι:ℝ):=by exact_mod_cast Fintype.card_pos
 rw [← Finset.mul_sum,Nat.card_eq_fintype_card,abs_mul,abs_of_pos (inv_pos.mpr hi),
  inv_mul_le_iff₀ hi]
 simpa using (Finset.abs_sum_le_sum_abs _ _).trans
  (Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ hf i)
include h
private lemma pos:0<a-R:=zero_lt_one.trans_le h.gap
private lemma forward:Forward F p q:=
 ⟨h.toOff,fun y hy ↦ h.support y fun he ↦ (h.pos.trans_le he.1).not_ge hy⟩
private lemma integral_bound (w:Place F):
  |∫ y,front F p q y ∂gamma F w| ≤
   C*exp (-a/2)*(gamma F w).real {y | y.t∈Icc (a-R) (a+R)}:=by
 rw [h.forward.front_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero
  (s:={y:F.Time | y.t∈Icc (a-R) (a+R)}) h.support]
 rw [← Real.norm_eq_abs]
 apply norm_setIntegral_le_of_norm_le_const (gamma_Icc_lt_top w h.pos _)
 intro y _
 rw [norm_of_nonneg (h.toOff.nonneg _)]
 exact h.upper _
private def fee (a R C:ℝ):=C*exp (-a/2)*(4*R+1)
private lemma fee_nonneg:0≤fee a R C:=
 mul_nonneg (mul_nonneg h.height (exp_pos _).le) (by linarith [h.radius])
private lemma arch_bound : |infinitePart F p q| ≤ fee a R C:=by
 let:=Fintype.ofFinite (IPlace F)
 simp only [infinitePart,tsum_fintype,mass_infinite]
 apply avg_le _ h.fee_nonneg
 intro w
 refine (h.integral_bound _).trans (mul_le_mul_of_nonneg_left ?_
  (mul_nonneg h.height (exp_pos _).le))
 apply ENNReal.toReal_le_of_le_ofReal (by linarith [h.radius])
 refine (gamma_infinite_Icc_le w h.pos).trans ?_
 rw [show a+R-(a-R)=2*R by ring, ← ENNReal.ofReal_mul
  (mul_nonneg (by norm_num) (idDensity_nonneg _))]
 apply ENNReal.ofReal_le_ofReal
 have hb:idDensity (a-R)≤1:=by
  apply (idDensity_le zero_lt_one h.gap).trans
  simpa using abs_mul_idDensity_le 1
 linarith [mul_le_mul_of_nonneg_right hb h.radius]
private lemma prime_bound (l:Nat.Primes) (J):
  |primeSum F l J p q| ≤ fee a R C*log l:=by
 have hn J:=primeSum_nonneg F l J h.hp.nonneg h.hq.nonneg
 rw [abs_of_nonneg (hn J)]
 apply le_trans (le_add_of_nonneg_right (hn Jᶜ))
 rw [primeSum_add_compl F l J h.hp.compact h.hq.compact, ← h.forward.finitePart_eq]
 simp only [finitePart,mass_finite]
 apply le_of_abs_le
 apply avg_le _ (mul_nonneg h.fee_nonneg (log_prime_pos _).le)
 intro w
 rw [fee,mul_assoc]
 refine (h.integral_bound _).trans (mul_le_mul_of_nonneg_left ?_
  (mul_nonneg h.height (exp_pos _).le))
 rw [Measure.real,gamma_finite_Icc_eq _ h.pos,place_above,ENNReal.toReal_ofReal
  (mul_nonneg (by positivity) (log_prime_pos _).le)]
 have hl:=le_of_abs_le (card_steps_err (log_prime_pos l)
  (show a-R≤a+R by linarith [h.radius]))
 have hb:1/2≤log l:=by
  apply le_trans _ (log_two_le_log_prime l)
  have e:=log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
  rw [log_inv] at e
  linarith
 linarith [mul_le_mul_of_nonneg_left hb h.radius]
variable {J:Set ℕ+} {d:ℝ}
private lemma late_zero (hd:0≤d) (hJ : ∀ j∉J,1≤d*(j:ℕ))
  {l:Nat.Primes} (hl:d*(a+R)<log l):
  primeSum F l Jᶜ p q=0:=by
 apply primeSum_eq_zero
 intro j hj
 refine ⟨primeBand_wave_zero (fun _ ↦ h.support _ ?_),h.forward.band_rev _ _⟩
 intro hy
 apply hl.not_ge
 calc
  _≤d*(j:ℕ)*log l:=le_mul_of_one_le_left (log_prime_pos _).le (hJ j hj)
  _≤d*(a+R):=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy.2 hd
omit h in
private lemma cheb (L:ℝ):
  ∑ l∈(finite_log_prime_le L).toFinset,log l≤log 4*exp L:=by
 refine le_of_eq_of_le ?_ (Chebyshev.theta_le_log4_mul_x (exp_pos L).le)
 have hm (l:Nat.Primes):log l≤L ↔ l.val ≤ ⌊exp L⌋₊ :=
  (log_le_iff_le_exp (by exact_mod_cast l.prop.pos)).trans (Nat.le_floor_iff (exp_pos L).le).symm
 rw [Chebyshev.theta]
 apply Finset.sum_bij (fun l _ ↦ l.val)
 · intro l hl
   exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨l.prop.pos,
    (hm l).mp ((finite_log_prime_le L).mem_toFinset.mp hl)⟩,l.prop⟩
 · exact fun _ _ _ _ ↦ Subtype.ext
 · intro n hn
   obtain ⟨hn,hp⟩:=Finset.mem_filter.mp hn
   exact ⟨⟨n,hp⟩,(finite_log_prime_le _).mem_toFinset.mpr ((hm _).mpr (Finset.mem_Ioc.mp hn).2),rfl⟩
 · intros; rfl
private lemma late_bound (hd:0≤d) (hJ : ∀ j∉J,1≤d*(j:ℕ)):
  |∑' l,primeSum F l Jᶜ p q| ≤ fee a R C*(log 4*exp (d*(a+R))):=by
 rw [tsum_eq_sum (s:=(finite_log_prime_le (d*(a+R))).toFinset)]
 · refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (cheb _) h.fee_nonneg))
   rw [Finset.mul_sum]
   exact Finset.sum_le_sum fun l _ ↦ h.prime_bound l _
 · exact fun l hl ↦ h.late_zero hd hJ
    (lt_of_not_ge fun he ↦ hl ((finite_log_prime_le _).mem_toFinset.mpr he))
variable {primes:Set Nat.Primes}
private lemma omitted_bound (hS:primesᶜ.Finite) (J):
  |∑' l : ↥(primesᶜ),primeSum F l J p q| ≤
   fee a R C * ∑' l : ↥(primesᶜ),log l.val:=by
 let:=hS.fintype
 rw [tsum_fintype,tsum_fintype,Finset.mul_sum]
 exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun l _ ↦ h.prime_bound _ _)
private def cost (R C d:ℝ) (primes:Set Nat.Primes):=
 C*(4*R+1)*((1 + ∑' l : ↥(primesᶜ),log l.val)+log 4)*exp (d*R)
private lemma bound (hS:primesᶜ.Finite) (hd:0≤d) (hJ : ∀ j∉J,1≤d*(j:ℕ)):
  |primePair F primes J p q-p.cross q| ≤ cost R C d primes*exp ((d-1/2)*|a|):=by
 have ha:0≤a:=by linarith [h.gap,h.radius]
 rw [h.forward.error_eq,abs_of_nonneg ha]
 refine (abs_add_le ..).trans ((add_le_add
  ((abs_add_le ..).trans (add_le_add h.arch_bound (h.omitted_bound hS J)))
  (h.late_bound hd hJ)).trans ?_)
 let S := ∑' l : ↥(primesᶜ),log l.val
 have hs:0≤S:=tsum_nonneg fun _ ↦ (log_prime_pos _).le
 have he:=one_le_exp (mul_nonneg hd (add_nonneg ha h.radius))
 calc
  _≤fee a R C*(1+S+log 4)*exp (d*(a+R)):=by
   change _+fee a R C*S+_≤_
   linear_combination mul_le_mul_of_nonneg_left he
    (mul_nonneg h.fee_nonneg (show 0≤1+S by positivity))
  _=_:=by
   rw [mul_add d,exp_add,show (d-1/2)*a=d*a + -a/2 by ring,exp_add]
   unfold fee cost S
   ring
end Slice
private def Decay (F:Level) (primes:Set Nat.Primes) (J:Set ℕ+) (d:ℝ)
  (L:Filter ℝ) (p q:Profile):Prop:=
 (fun a ↦ primePair F primes J p (q.U ⟨a,1⟩)-p.cross (q.U ⟨a,1⟩))
  =O[L] fun a ↦ exp ((d-1/2)*|a|)
variable {primes:Set Nat.Primes} {J:Set ℕ+} {d:ℝ}
lemma cross_U (p q:Profile) (z:TimeAxis):
  (p.U z).cross (q.U z)=p.cross q:=by
 simp only [Profile.cross, ← Profile.U_add,Profile.energy_U]
private lemma Decay.flip_of {L L':Filter ℝ} (h:Decay F primes J d L p q)
  (hL:Tendsto Neg.neg L' L):Decay F primes J d L' q p:=by
 unfold Decay at *
 apply (h.comp_tendsto hL).congr
 · intro a
   simp only [Function.comp_apply]
   rw [← primePair_U F primes J _ _ a, ← cross_U _ _ ⟨a,1⟩,Profile.U_U,
    show (⟨-a,1⟩:TimeAxis)*⟨a,1⟩=1 by apply TimeType.ext <;> simp,Profile.U_one,
    primePair_comm,Profile.cross_comm]
 · intro a
   simp
private lemma Decay.flip (h:Decay F primes J d (cocompact ℝ) p q):
  Decay F primes J d (cocompact ℝ) q p:=
 h.flip_of (Homeomorph.neg ℝ).map_cocompact.le
private lemma Decay.of_phase
  (hpF:p.AtLevel F) (hp:p.Compact) (hpB:p.BV)
  (hq:q.Compact) (hqB:q.BV)
  (h : ∀ r:Profile,r.Phase F → Decay F primes J d (cocompact ℝ) r q):
  Decay F primes J d (cocompact ℝ) p q:=by
 unfold Decay at *
 have hp':p⁺.Phase F:=⟨posPart_nonneg _,hp.posPart,hpF.posPart,hpB.posPart⟩
 have hn:p⁻.Phase F:=⟨negPart_nonneg _,hp.negPart,hpF.negPart,hpB.negPart⟩
 refine ((h _ hp').sub (h _ hn)).congr (fun a ↦ ?_) (fun _ ↦ rfl)
 rw [sub_eq_iff_eq_add.mp (posPart_sub_negPart p),
  hpB.cross_add_left hn.bv (hqB.U _),
  primePair_add_left F primes J hp hn.compact (hq.U _)]
 ring
variable (hS:primesᶜ.Finite) (hd:0≤d) (hJ : ∀ j∉J,1≤d*(j:ℕ))
include hS hd hJ
private lemma decay_top (hp:p.Phase F) (hq:q.Phase F):
  Decay F primes J d atTop p q:=by
 obtain ⟨R,C,h⟩:=eventual_slice hp hq
 rw [Decay,isBigO_iff]
 refine ⟨Slice.cost R C d primes, ?_⟩
 filter_upwards [h] with a ha
 rw [norm_of_nonneg (exp_pos _).le]
 exact ha.bound hS hd hJ
private lemma decay_phase (hp:p.Phase F) (hq:q.Phase F):
  Decay F primes J d (cocompact ℝ) p q:=by
 rw [cocompact_eq_atBot_atTop]
 exact IsBigO.sup ((decay_top hS hd hJ hq hp).flip_of tendsto_neg_atBot_atTop)
  (decay_top hS hd hJ hp hq)
lemma decay (hpF:p.AtLevel F) (hp:p.Compact) (hpB:p.BV)
  (hqF:q.AtLevel F) (hq:q.Compact) (hqB:q.BV):
  (fun a ↦ primePair F primes J p (q.U ⟨a,1⟩)-p.cross (q.U ⟨a,1⟩))
   =O[cocompact ℝ] (fun a ↦ exp ((d-1/2)*|a|)):=
 Decay.of_phase hpF hp hpB hq hqB fun _ hr ↦
  (Decay.of_phase hqF hq hqB hr.compact hr.bv fun _ hr' ↦ decay_phase hS hd hJ hr' hr).flip
end CurveBSD.BSD.P2.Displacement
end
end
