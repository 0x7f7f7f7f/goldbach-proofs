import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V032
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/
open OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog renaming models_push->mP, models_empty->mE, empty->pE, plot_push->pU, rep_read->pR, push->pT
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel renaming Stage->sT, Sample->sS
open OAI.NumberTheory.RankCircuits.NSA.G31
open OAI.NumberTheory.RankCircuits.Growth renaming Grow->gR
private abbrev EA:=(Sigma (fun _:Unit=>Type))
private abbrev EB:=(Sigma (fun _:EA=>Type))
private abbrev EC:=(Sigma (fun s:EB=>s.1.2->s.2))
private abbrev ED:=(Sigma (fun s:EC=>s.1.1.2))
private abbrev EE:=(Sigma (fun s:ED=>s.1.1.2))
open OAI.NumberTheory.RankCircuits.NSA renaming Legal->Lg, plot_fun->pF,legal_fun->lF,legal_all->lA
namespace OAI.NumberTheory.RankCircuits.NSA
private alias Plot.a:=Plot.app
private alias Legal.a:=Legal.app
private alias Legal.m:=Legal.map
end OAI.NumberTheory.RankCircuits.NSA
private alias OAI.NumberTheory.RankCircuits.NSA.Plot.r:=OAI.NumberTheory.RankCircuits.NSA.Plot.reindex
namespace OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
section
variable {F:Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {g x y z a b c d m n w v:F}
private lemma sumBound32 (h:0 < m) (e:x-y≤m*(a-b)) (p:Grow g m 1)
   (q:AlmostLE g a b):AlmostLE g x y:=by
 apply bound31 (tinyMul31 (x:=max (a-b) 0) q p)
 rw [mul_comm]
 exact e.trans (mul_le_mul_of_nonneg_left (le_max_left ..) h.le)
private lemma sumGrow32 (p:Grow g m 1) (u:x≤m*a) (l: -x≤m*(-b))
   (k:Grow g a v) (j:Grow g b v):Grow g x v:=by
 rcases le_total 0 x with h|h
 · apply Grow.trans _ (by simpa only [one_mul] using p.mul k:Grow g (m*a) v)
   exact Grow.of_abs_le ((abs_of_nonneg h).le.trans (u.trans (le_abs_self _)))
 · apply Grow.trans _ (by simpa only [one_mul] using p.mul j:Grow g (m*b) v)
   rw [mul_neg] at l
   apply Grow.of_abs_le
   rw [abs_of_nonpos h]
   exact l.trans (neg_le_abs _)
private lemma mass32 {l:F} (a:Grow l x 1) (b:Grow g x 1)
   (e:AlmostEq l x y):Grow g y 1:=by
 have r:Much l (x-y) 1:=e
 have s:=r.abs_lt.le
 have j:=Grow.of_abs_le (g:=g) s
 have n:Grow g (-(x-y)) 1:=Grow.trans (Grow.of_abs_le (abs_neg _).le) j
 simpa only [← sub_eq_add_neg,sub_sub_cancel] using b.add n
private lemma big32 (p:Much g 1 x) (a:AlmostEq v x y):Much g 1 y:=by
 intro h
 have e:Much v (x-y) 1:=a
 have f:Grow g (x-y) 1:=Grow.of_abs_le e.abs_lt.le
 exact p (by simpa only [sub_add_cancel] using f.add h)
private lemma div32 (p:Much g 1 x) (k:Grow g a 1):Much g (a/x) 1:=by
 intro h
 have f:=h.mul (Grow.refl x)
 rw [one_mul,div_mul_cancel₀ _ p.nonzero] at f
 exact p (f.trans k)
private lemma error32 (p:Much g 1 x) (k:Grow g a 1) :
   Much g (x*(9*((a+1)/(x*x)))) 1∧Much g (9*((a+1)/(x*x))) 1:=by
 have o:=Grow.refl (g:=g) (1:F)
 have n:Grow g 9 1:=by
   convert Grow.nsmul (g:=g) (1:F) 9 using 1 <;> norm_num
 have m:=n.mul (k.add o)
 rw [one_mul] at m
 have v:=div32 p m
 have w:=div32 p v.grow
 have q:=p.nonzero
 constructor
 · convert v using 1 <;> field_simp
 · convert w using 1 <;> field_simp
end
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.NSA
section
variable {A:Sort*} {B:A->Type*} {C: ∀a,B a->Type*}
 {S T U:Space} [Law A S] [∀ a,Law (B a) T] [∀ a b,Law (C a b) U]
private lemma a3 {f: ∀i x,C i x} {u: ∀i,B i} (hf:Lg f)(hu:Lg u) :
   Lg (fun i=>f i (u i)):=
 lF fun _ _ h=>(hf.m h).a (hu.m h)
end
section
variable {A:Sort*} {B:Type*} {C:B->Type*}
 {S T U:Space} [Law A S] [Law B T] [∀ b,Law (C b) U]
private lemma c3 {f: ∀x,C x} {u:A->B} (hf:Lg f)(hu:Lg u) :
   Lg (fun i=>f (u i)):=
 lF fun _ _ h=>hf.m (hu.m h)
end
section
variable {A:Type*} {B:Type*} {C:A->B->Type*}
 {S T U:Space} [Law A S] [Law B T] [∀ a b,Law (C a b) U]
private lemma f3 {f: ∀i j,C i j} (hf:Lg f):Lg (fun j i=>f i j):=
 lF fun _ _ h=>pF fun _ r _ k=>(hf.m k).a (h.r r)
end
private lemma k3 {α:Sort*} {β:Type*} {S T:Space}
   [Law α S] [Law β T] {x:β} (h:Lg x):Lg (fun _:α=>x):=
 lF fun _ _ _=>h.plot
end OAI.NumberTheory.RankCircuits.NSA
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq->e3, AlmostLE->l3
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA.Scale.R renaming val_le → vl32
-- Unit OAI.NumberTheory.RankCircuits.Square.STA.Paint
section
namespace Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
 {s t:Slot}{x y:(Hy ℝ)}{p:HPrime}{M N:Swatch}
variable {A:z.branch}
namespace Ticket
variable {z}{i:(Hy ℕ)}(a:z.Ticket s x i)(b:z.Ticket s y i)
lemma pull_MM (ha:z.CheapB A):
  (a.root.prod b.root).cold.pull (z.br s A).graph=z.MM s x y A:=by
 have e:(z.br s A).comp (z.ver s (z.powMat z.q (-i))) =
   (z.ver s (z.powMat z.q (-i))).comp (z.br s A):=
  z.br_scalar_comm a.live a.seat.cheapNeg ha
 change (((z.perron s x i).prod (z.perron s y i)).preimage _).zone=_
 rw [MM]
 congr 1
 apply Sub.ext;intro v
 simp [perron]
 rw [← Hom.comp_apply,e,Hom.comp_apply]
 exact ⟨fun h=>a.turnBack.1 h,fun h=>by rw [h]⟩
lemma spec_br (hp:z.Has p)(hm:z.Valid (M p))(hn:z.Valid (N p))
  (ha:z.CheapB A)(hf:z.FliesB s p (M p) (N p) A):
  (a.deck M).Spec (b.deck N) p (z.br s A) (z.brY s p (M p) (N p) A):=by
 refine Spec.of_le hp ?_
 change z.emit s p i x y (M p) (N p)
  ((a.root.prod b.root).cold.pull (z.br s A).graph)<=_
 rw [pull_MM _ _ ha]
 exact z.emit_MM a.live hp a.seat a.wide.width b.wide.width hm hn ha hf
end Ticket
lemma slot_spec_br (hs:z.Live s)(hp:z.Has p)(x y:(Hy ℝ))
  (hm:z.Valid (M p))(hn:z.Valid (N p))
  (ha:z.CheapB A)(hf:z.FliesB s p (M p) (N p) A):
  (z.slot s x M).Spec (z.slot s y N) p (z.br s A) (z.brY s p (M p) (N p) A):=by
 rw [z.slot_eq hs,z.slot_eq hs]
 exact Ticket.spec_br _ _ hp hm hn ha hf
lemma slot_spec_ver (hs:z.Live s)(hp:z.Has p)(x y:(Hy ℝ))
  (hm:z.Valid (M p))(hn:z.Valid (N p)) {A:z.mat}
  (ha:z.Cheap A)(hf:z.FliesV s p (M p) (N p) A):
  (z.slot s x M).Spec (z.slot s y N) p (z.ver s A) (z.verY s p (M p) (N p) A):=
 z.slot_spec_br hs hp x y hm hn (by simpa) hf
abbrev home (s:Slot) (m:Mode):z.curve.Bundle (z.X s) (fun p=>z.Y s p m):=
 z.slot s 0 (.const m)
def paint (s:Slot) (p:HPrime) (m:Mode):(z.X s).Sub->(z.Y s p m).Sub:=
 (z.home s m).red p
lemma legal_home:Lg z.home:=lF fun _ _ s=>pF fun _ r _ m=>
 ((z.legal_slot.m (s.r r)).a (lA (0:Hy Real)).plot).a (Swatch.legal_const.m m)
lemma legal_paint:Lg z.paint:=by
 refine lF fun _ _ s=>pF fun _ B _ p=>pF fun _ D _ m=>?_
 have s:=(s.r B).r D
 have p:=p.r D
 exact ((((Bundle.legal_red (W:=z.curve)).m (z.legal_X.m s)).a
  (pF fun _ r _ j=>((z.legal_Y.m (s.r r)).a j).a (m.r r))).a ((z.legal_home.m s).a m)).a p
lemma spec_to_home (hs:z.Live s)(hp:z.Has p)(x:(Hy ℝ))
  (hm:z.Valid (M p)):
  (z.slot s x M).Spec (z.home s (M p)) p (Hom.id _) (Hom.id _):=by
 rw [← z.changeY_self hs hp hm]
 exact z.slot_spec_change (N:= .const (M p)) hs hp x 0 hm hm (z.sub_refl ..)
lemma spec_from_home (hs:z.Live s)(hp:z.Has p)(x:(Hy ℝ))
  (hm:z.Valid (M p)):
  (z.home s (M p)).Spec (z.slot s x M) p (Hom.id _) (Hom.id _):=by
 rw [← z.changeY_self hs hp hm]
 exact z.slot_spec_change (M:= .const (M p)) hs hp 0 x hm hm (z.sub_refl ..)
lemma slot_red (hs:z.Live s)(hp:z.Has p)(x:(Hy ℝ))
  (hm:z.Valid (M p)):
  (z.slot s x M).red p=z.paint s p (M p):=by
 funext U
 have ident {G:Scale}{κC:HX.Sig G}{C:HX G κC}{X:C.Obj}(V:X.Sub):(Hom.id _).image V=V:=by
  apply Sub.ext;intro x;simp [Hom.mem_image]
 simpa only [ident,paint] using (z.spec_from_home hs hp x hm).red_eq (by intro _ _ _;simp) U
lemma home_spec_ver (hs:z.Live s)(hp:z.Has p)
  {m n:Mode}(hm:z.Valid m)(hn:z.Valid n)
  {A:z.mat}(ha:z.Cheap A)(hf:z.FliesV s p m n A):
  (z.home s m).Spec (z.home s n) p (z.ver s A) (z.verY s p m n A):=
 z.slot_spec_ver (M:= .const m) (N:= .const n) hs hp 0 0 hm hn ha hf
lemma home_spec_br (hs:z.Live s)(hp:z.Has p)
  {m n:Mode}(hm:z.Valid m)(hn:z.Valid n)
  (ha:z.CheapB A)(hf:z.FliesB s p m n A):
  (z.home s m).Spec (z.home s n) p (z.br s A) (z.brY s p m n A):=
 z.slot_spec_br (M:= .const m) (N:= .const n) hs hp 0 0 hm hn ha hf
lemma home_spec_change (hs:z.Live s)(hp:z.Has p)
  {m n:Mode}(hm:z.Valid m)(hn:z.Valid n) (h:z.Sub s p m n):
  (z.home s m).Spec (z.home s n) p (Hom.id _) (z.changeY s p m n):=
 z.slot_spec_change (M:= .const m) (N:= .const n) hs hp 0 0 hm hn h
lemma home_spec_res (hs:z.Live s)(ht:t<=s)(hp:z.Has p)
  {m:Mode}(hm:z.Valid m):
  (z.home s m).Spec (z.home t m) p (z.res s t) (z.resY s t p m):=
 z.slot_spec_res (M:= .const m) hs ht hp 0 0 hm
end Station
end Square
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Coat
section
namespace SQ
open Growth NSA HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station}
namespace Fixture
variable (a:Fixture z)
def base:Swatch where
 atP p:=if p=a.p₀∨p=a.p₁∨p=a.p₂ then .ratio
  else if p≠z.q∧z.k.Ram p then .sep else .canon
 legal:=by
  refine lF fun _ _ h=>?_
  have e:=(legal_internal_eq.a (lA (fixed Nat.Primes))).m h
  refine plot_ite ((legal_or.m (e.a (lA a.p₀).plot)).a
   ((legal_or.m (e.a (lA a.p₁).plot)).a (e.a (lA a.p₂).plot))) (lA _).plot ?_
  refine plot_ite ((legal_and.m (legal_not.m (e.a (lA z.q).plot))).a ?_) (lA _).plot (lA _).plot
  unfold NF.Ram
  apply Transfer.Prog.plot_readProp
  apply pU _ _ _ h
  exact pU _ _ (lA pE).plot (lA z.k).plot
lemma base_at (p):a.base p =
  if p=a.p₀∨p=a.p₁∨p=a.p₂ then Mode.ratio
  else if p≠z.q∧z.k.Ram p then Mode.sep else Mode.canon:=rfl
lemma base₀:a.base a.p₀=.ratio:=by simp [a.base_at]
lemma base₁:a.base a.p₁=.ratio:=by simp [a.base_at]
lemma base₂:a.base a.p₂=.ratio:=by simp [a.base_at]
lemma base_q:a.base z.q=.canon:=by
 simp [a.base_at,a.ne₀.symm,a.ne₁.symm,a.ne₂.symm]
lemma base_big {p:HPrime}(hp: ¬ gR (2) (p.num) (1)):a.base p=.canon:=by
 have n (q:HPrime) (h:gR (2) (q.num) (1)):p≠q:=by rintro rfl;exact hp h
 have nr: ¬ z.k.Ram p:=fun h=>hp (a.ram p h)
 simp [a.base_at,n _ a.num₀,n _ a.num₁,n _ a.num₂,nr]
lemma worn_base:z.Worn a.base:=by
 intro p _
 rw [a.base_at]
 split
 ·exact z.valid_ratio
 split
 ·exact z.valid_sep
 ·exact z.valid_canon
lemma under_base (s):z.Under s .canon a.base:=by
 intro p hp
 rw [a.base_at]
 split
 ·exact ((z.under_sep s).trans (z.under_ratio s)) p hp
 split
 ·exact z.under_sep s p hp
 ·exact z.under_refl s .canon p hp
end Fixture
namespace Setup
variable (k:Setup z)
structure Ready (M:Swatch):Prop where
 worn:z.Worn M
 canon {p:HPrime}:k.Remote p->M p=.canon
lemma ready_canon:k.Ready .canon:=⟨z.worn_canon,fun _=>rfl⟩
lemma ready_base:k.Ready k.base:=
 ⟨k.worn_base,fun h=>k.base_big h.not_small⟩
lemma Ready.twist {k:Setup z}{M:Swatch}(h:k.Ready M)
  {p:HPrime}(hp: ¬ k.Remote p) {e}(he:z.d.Mod (z.load e)):
  k.Ready (M.twist p e):=by
 refine ⟨h.worn.twist p he,?_⟩
 intro q hq
 have ne:q≠p:=by rintro rfl;exact hp hq
 rw [Swatch.twist_at,ite_eq_right ne,h.canon hq]
lemma near₀: ¬ k.Remote k.p₀:=fun h=>h.not_small k.num₀
lemma near₁: ¬ k.Remote k.p₁:=fun h=>h.not_small k.num₁
lemma near₂: ¬ k.Remote k.p₂:=fun h=>h.not_small k.num₂
def pad (e:(Hy ℕ)):=k.base.twist k.p₀ (- (e:(Hy ℤ)))
def offset:=z.step k.p₀ k.W.v
def coat:Swatch:=k.pad k.offset
lemma coat_off {p:HPrime}(hp:p≠k.p₀):k.coat p=k.base p:=by
 rw [coat,pad,Swatch.twist_at,ite_eq_right hp]
lemma coat₀:k.coat k.p₀=Mode.ratio.twist (-(k.offset:(Hy ℤ))):=by
 rw [coat,pad,Swatch.twist_at_self,k.base₀]
lemma coat₁:k.coat k.p₁=.ratio:=(k.coat_off k.ne₀₁.symm).trans k.base₁
lemma coat₂:k.coat k.p₂=.ratio:=(k.coat_off k.ne₀₂.symm).trans k.base₂
lemma coat_q:k.coat z.q=.canon:=(k.coat_off k.ne₀.symm).trans k.base_q
lemma coat_big {p:HPrime}(hp: ¬ gR (2) (p.num) (1)):k.coat p=.canon:=
 (k.coat_off (by rintro rfl;exact hp k.num₀)).trans (k.base_big hp)
lemma fare_offset :
  e3 (z.G.v) (z.fare k.p₀ k.offset) (k.W.v):=
 z.step_approx k.has₀ (zero_le_two.trans k.W.two_le)
lemma ready_pad (e:(Hy ℕ))(he:z.d.Mod (z.fare k.p₀ e)):k.Ready (k.pad e):=
 k.ready_base.twist k.near₀ (by
  rw [z.fare_eq] at he
  have m:=seat31 he (close31 (le31 le_rfl) (le31 le_rfl)) k.p₀.log_bounds.1
  unfold Params.load at *
  rw [hintCast_neg,neg_div]
  exact Scale.Mod.neg m)
lemma ready_coat:k.Ready k.coat:=k.ready_pad _ (by
  have m:z.d.Mod k.W.v:=Scale.le_def.mp ((k.gaps_W.2.2.2.1.trans
   k.gaps_W.2.2.2.2).trans z.gaps_d.1).le
  have e:z.G.Tiny (z.fare k.p₀ k.offset-k.W.v):=k.fare_offset
  have u:z.d.Mod (z.fare k.p₀ k.offset-k.W.v):=
   Growth.Grow.of_abs_le
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt e).le
  simpa only [sub_add_cancel] using u.add m)
lemma base_under_pad (s e):z.Under s k.base (k.pad e):=by
 intro p _
 rw [pad,Swatch.twist_at]
 split
 ·simpa only [← Mode.twist_add,neg_add_cancel,Mode.twist_zero] using
   z.sub_twist s p ((k.base p).twist (-(e:(Hy ℤ)))) e
 ·exact z.sub_refl ..
lemma under_coat (s):z.Under s .canon k.coat:=
 (k.under_base s).trans (k.base_under_pad s k.offset)
end Setup
end SQ
end
-- Unit OAI.NumberTheory.RankCircuits.Tally.Pre
-- Unit OAI.NumberTheory.RankCircuits.Tally.Arithmetic
-- Unit OAI.NumberTheory.RankCircuits.SQ.HPGrid
section
namespace SQ.HP
open Growth NSA
open scoped Classical
variable (G:Scale)
def size:G.R:=G.res (G.v ^ 2)
open NSA.Transfer
private lemma truth32 {j:sT}{x:Hy Prop}
  {s:sS->Prop}(h:Rep j x s):Tr j (Truth x) s:=by
 have e:Truth x↔x=std True:=
  ⟨fun u=>truth_ext (iff_of_true u ((truth_std True).mpr trivial)),
   fun t=>t.symm ▸ (truth_std True).mpr trivial⟩
 exact e.trans ((h.eq_iff (rep_std j True)).trans (by simp))
private lemma na32 {j:sT}{x y:Hy Nat}
  {s t:sS->Nat}(hx:Rep j x s)(hy:Rep j y t):
  Rep j (x+y) (fun i=>s i+t i):=Lift.rep_map₂ (·+·) hx hy
private lemma trIxLe {j:sT}{x y:Hy Nat}
  {s t:sS->Nat}(hx:Rep j x s)(hy:Rep j y t):
  Tr j (x<=y) (fun i=>s i<=t i):=truth32 (Lift.rep_map₂ (· <= ·) hx hy)
private lemma trIxLt {j:sT}{x y:Hy Nat}
  {s t:sS->Nat}(hx:Rep j x s)(hy:Rep j y t):
  Tr j (x < y) (fun i=>s i < t i):=truth32 (Lift.rep_map₂ (· < ·) hx hy)
private lemma count32 (x:Hy Real)(p:0<=x):
  x<=(hnceil x:Hy Real)∧(hnceil x:Hy Real)<=x+1:=by
 obtain ⟨j,s,h⟩:= exists_rep_hy x
 have l:=(truth32 (Lift.rep_map₂ (· <= ·) (rep_std j (0:Real)) h)).mp p
 have c:Rep j (hnceil x) (fun i=> ⌈s i⌉₊):=by
  have u:=mP _ (fun _:Unit=>Real) (fixed Real) pE x _ _ mE h
  exact pR _ (fun _=>Nat) (fun y:Sigma (fun _:Unit=>Real)=> ⌈y.2⌉₊) _ _ _ _ u
 have n:=Lift.rep_map (fun a:Nat=>(a:Real)) c
 have a:=Lift.rep_map₂ (·+·) h (rep_std j (1:Real))
 refine ⟨(truth32 (Lift.rep_map₂ (· <= ·) h n)).mpr (Filter.Eventually.of_forall
  fun i=>Nat.le_ceil _),(truth32 (Lift.rep_map₂ (· <= ·) n a)).mpr ?_⟩
 exact l.mono fun i hi=>(Nat.ceil_lt_add_one hi).le
lemma one_le_size:1<=size G:=by
 have:1<=G.v ^ 2:=by nlinarith [G.two_le]
 unfold size
 have v:G.Mod G.v:=Scale.le_def.mp le_rfl
 rw [← Scale.res_one (G:=G)]
 apply (Scale.res_le_iff G.mod_one (v.pow 2)).mpr
 change G.Tiny (max (1-G.v^2) 0)
 rw [max_eq_right (sub_nonpos.mpr this)]
 exact G.tiny_zero
def count:(Hy ℕ):=hnceil ((G.v ^ 2)^2)
lemma count_bounds :
  (G.v ^ 2)^2<=(count G:(Hy ℝ))∧G.Mod (count G:(Hy ℝ)):=by
 have b:(G.v ^ 2)^2<=(count G:(Hy ℝ)) ∧
   (count G:(Hy ℝ))<=(G.v ^ 2)^2+1:=by
  unfold count
  exact count32 _ (sq_nonneg _)
 have v:G.Mod G.v:=Scale.le_def.mp le_rfl
 refine ⟨b.1, ?_⟩
 obtain ⟨n,hn⟩:= Scale.mod_iff.mp (((v.pow 2).pow 2).add G.mod_one)
 exact Scale.mod_iff.mpr ⟨n,(abs_of_nonneg (trop_hnatCast (count G))).le.trans
  (b.2.trans ((le_abs_self _).trans hn))⟩
def D:Obj:=HFin (count G+1)
instance:G.Small (D G):=by
 apply Scale.small_hFin
 rw [hnatCast_add,hnatCast_one]
 exact (count_bounds G).2.add G.mod_one
instance:HFinite (D G):=G.small_hFinite _
local instance testD32:Testable (D G):=Scale.Small.testable G _
open NSA.Transfer
private lemma rf32 {j:sT}{n:Hy Nat}
  {s:sS->Nat}(h:Rep j n s):
  Rep j (HFin n) (fun i=>Fin (s i)):=by
 have u:=mP Unit (fun _=>Nat) (fixed Nat) pE n _ _ mE h
 exact Prog.rep_readType _ (fun a:Sigma (fun _:Unit=>Nat)=>Fin a.2) _ _ u
private lemma rv32 {j:sT}{n:Hy Nat}
  {s:sS->Nat}{x:HFin n}{u: ∀i,Fin (s i)}
  (hn:Rep j n s)(hx:Rep j x u):Rep j (hval x) (fun i=>(u i).val):=by
 have u1:=mP _ (fun _:Unit=>Nat) (fixed (Nat)) pE (n) _ _ mE hn
 have u2:=mP _ (fun s:(Sigma (fun _:Unit=>Nat))=>Fin s.2) (HFin n) _ (x) _ _ u1 hx
 exact pR _ (fun _:(Sigma (fun s:(Sigma (fun _:Unit=>Nat))=>Fin s.2))=>Nat) (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Nat))=>Fin s.2))=>s.2.val) _ _ _ _ u2
private def ix0 (n:Hy Nat):HFin (n+1):=
 Prog.read _ (fun s:(Sigma (fun _:Unit=>Nat))=>Fin (s.2+1)) (fun _:(Sigma (fun _:Unit=>Nat))=>⟨0,Nat.zero_lt_succ _⟩) (pT _ (fun _:Unit=>Nat) (fixed (Nat)) pE (n)) (HFin (n+1)) (by
  obtain ⟨r0,y0,h0⟩:= (rep_std sT.first (Nat)).exists_rep (n)
  have u1:=mP _ (fun _:Unit=>Nat) (fixed (Nat)) pE (n) _ y0 mE h0
  exact Prog.fits _ _ _ _ _ _ u1 (rf32 (na32 h0 (rep_std r0.stage (1:Nat)))))
private lemma ixStartRep {j:sT}{n:Hy Nat}
  {s:sS->Nat}(hn:Rep j n s):
  Rep j (ix0 n) (fun i=>(⟨0,Nat.zero_lt_succ _⟩: Fin (s i+1))):=by
 have u1:=mP _ (fun _:Unit=>Nat) (fixed (Nat)) pE (n) _ _ mE hn
 exact pR _ (fun s:(Sigma (fun _:Unit=>Nat))=>Fin (s.2+1)) (fun _:(Sigma (fun _:Unit=>Nat))=>⟨0,Nat.zero_lt_succ _⟩) _ _ _ _ u1
private lemma ixStartVal (n:Hy Nat):hval (ix0 n)=0:=by
 obtain ⟨r,s,h⟩:= (rep_std sT.first Nat).exists_rep n
 have a:=rv32 (na32 h (rep_std r.stage (1:Nat))) (ixStartRep h)
 exact (a.eq_iff (rep_std r.stage (0:Nat))).mpr (Filter.Eventually.of_forall fun _=>rfl)
private lemma ixStartStep (n:Hy Nat)(x:HFin (n+1)):
  x=ix0 n ∨ ∃ y:HFin (n+1),hval x=hval y+1:=by
 obtain ⟨r,s,h⟩:= (rep_std sT.first Nat).exists_rep n
 have m:=na32 h (rep_std r.stage (1:Nat))
 obtain ⟨q,u,hx⟩:= (rf32 m).exists_rep x
 have a:=m.reidx q
 have e:=hx.eq_iff (ixStartRep (h.reidx q))
 have f:=tr_ex (HFin (n+1)) (fun i=>Fin (s (q i)+1))
  (fun y=>hval x=hval y+1) (fun i w=>(u i).val=w.val+1) (rf32 a) (by
   intro y z v hv
   have v:=rv32 (a.reidx z) hv
   exact ((rv32 a hx).reidx z).eq_iff (na32 v (rep_std z.stage (1:Nat))))
 refine (tr_or _ _ _ _ e f).mpr (Filter.Eventually.of_forall ?_)
 intro i
 rcases u i with ⟨k,hk⟩
 cases k with
 | zero=>exact Or.inl rfl
 | succ k=>exact Or.inr ⟨⟨k,Nat.lt_of_succ_lt hk⟩,rfl⟩
private def ixEnd (n:Hy Nat):HFin (n+1):=
 Prog.read _ (fun s:(Sigma (fun _:Unit=>Nat))=>Fin (s.2+1)) (fun s:(Sigma (fun _:Unit=>Nat))=>Fin.last s.2) (pT _ (fun _:Unit=>Nat) (fixed (Nat)) pE (n)) (HFin (n+1)) (by
  obtain ⟨r0,y0,h0⟩:= (rep_std sT.first (Nat)).exists_rep (n)
  have u1:=mP _ (fun _:Unit=>Nat) (fixed (Nat)) pE (n) _ y0 mE h0
  exact Prog.fits _ _ _ _ _ _ u1 (rf32 (na32 h0 (rep_std r0.stage (1:Nat)))))
private lemma ixEndRep {j:sT}{n:Hy Nat}
  {s:sS->Nat}(hn:Rep j n s):
  Rep j (ixEnd n) (fun i=>(Fin.last (s i):Fin (s i+1))):=by
 have u1:=mP _ (fun _:Unit=>Nat) (fixed (Nat)) pE (n) _ _ mE hn
 exact pR _ (fun s:(Sigma (fun _:Unit=>Nat))=>Fin (s.2+1)) (fun s:(Sigma (fun _:Unit=>Nat))=>Fin.last s.2) _ _ _ _ u1
private lemma ixEndVal (n:Hy Nat):hval (ixEnd n)=n:=by
 obtain ⟨r,s,h⟩:= (rep_std sT.first Nat).exists_rep n
 have a:=rv32 (na32 h (rep_std r.stage (1:Nat))) (ixEndRep h)
 exact (a.eq_iff h).mpr (Filter.Eventually.of_forall fun _=>rfl)
private lemma ixEndStep (n:Hy Nat)(x:HFin (n+1)):
  x=ixEnd n ∨ ∃ y:HFin (n+1),hval y=hval x+1:=by
 obtain ⟨r,s,h⟩:= (rep_std sT.first Nat).exists_rep n
 have m:=na32 h (rep_std r.stage (1:Nat))
 obtain ⟨q,u,hx⟩:= (rf32 m).exists_rep x
 have a:=m.reidx q
 have e:=hx.eq_iff (ixEndRep (h.reidx q))
 have f:=tr_ex (HFin (n+1)) (fun i=>Fin (s (q i)+1))
  (fun y=>hval y=hval x+1) (fun i w=>w.val=(u i).val+1) (rf32 a) (by
   intro y z v hv
   have v:=rv32 (a.reidx z) hv
   exact v.eq_iff (na32 ((rv32 a hx).reidx z) (rep_std z.stage (1:Nat))))
 refine (tr_or _ _ _ _ e f).mpr (Filter.Eventually.of_forall ?_)
 intro i
 cases lt_or_eq_of_le (Nat.le_of_lt_succ (u i).isLt) with
 | inl h=>exact Or.inr ⟨⟨(u i).val+1,Nat.succ_lt_succ h⟩, rfl⟩
 | inr h=>exact Or.inl (Fin.ext h)
private lemma withinCount (n:Hy Nat)(x:HFin (n+1)):
  hval x<=n:=by
 obtain ⟨r,s,h⟩:= (rep_std sT.first Nat).exists_rep n
 have m:=na32 h (rep_std r.stage (1:Nat))
 obtain ⟨q,u,hx⟩:= (rf32 m).exists_rep x
 exact (trIxLe (rv32 (m.reidx q) hx) (h.reidx q)).mpr
  (Filter.Eventually.of_forall fun i=>Nat.le_of_lt_succ (u i).isLt)
private lemma ixIncrease (n:Hy Nat):n < n+1:=by
 obtain ⟨r,s,h⟩:= (rep_std sT.first Nat).exists_rep n
 exact (trIxLt h (na32 h (rep_std r.stage (1:Nat)))).mpr
  (Filter.Eventually.of_forall fun _=>Nat.lt_succ_self _)
private lemma ixChange (n:Hy Nat)(x a:HFin n)(h:x≠a):
  hval x < hval a+1↔hval x < hval a:=by
 obtain ⟨r,s,hs⟩:= (rep_std sT.first Nat).exists_rep n
 obtain ⟨q,u,hx⟩:= (rf32 hs).exists_rep x
 obtain ⟨l,v,ha⟩:= ((rf32 hs).reidx q).exists_rep a
 have e:=(tr_not _ _ ((hx.reidx l).eq_iff ha)).mp h
 have m:=(hs.reidx q).reidx l
 have p:=rv32 m (hx.reidx l)
 have z:=rv32 m ha
 have f:=tr_iff _ _ _ _ (trIxLt p (na32 z (rep_std l.stage (1:Nat)))) (trIxLt p z)
 refine f.mpr (e.mono ?_)
 intro i hne
 have a:(u (l i)).val≠(v i).val:=fun he=>hne (Fin.ext he)
 omega
def first:D G:=ix0 (count G)
def last:D G:=ixEnd (count G)
instance:Nonempty (D G):=⟨first G⟩
variable {G}
def ix (d:D G):(Hy ℕ):=hval d
def pos (d:D G):G.R:=G.res (ix d:(Hy ℝ))
lemma ix_mod (d:D G):G.Mod (ix d:(Hy ℝ)):=by
 have:(ix d:(Hy ℝ))<=(count G:(Hy ℝ)):=by
  exact hnatCast_le.mpr (withinCount (count G) d)
 exact Growth.Grow.trans
  (Growth.Grow.of_abs_le
   ((abs_of_nonneg (trop_hnatCast (ix d))).le.trans (this.trans (le_abs_self _))))
  (count_bounds G).2
private lemma ra32 {j:sT}{A B:Obj.{0}}
  {s t:sS->Type}(ha:Rep j A s)(hb:Rep j B t):
  Rep j (Arr A B) (fun i=>s i->t i):=by
 have u1:=mP _ (fun _:Unit=>Type) (fixed (Type)) pE (A) _ _ mE ha
 have u2:=mP _ (fun _:EA=>Type) (fixed (Type)) _ (B) _ _ u1 hb
 exact Prog.rep_readType _ (fun s:EB=>s.1.2->s.2) _ _ u2
private lemma ev32 {j:sT}{A B:Obj.{0}}{f:Arr A B}{x:A}
  {s t:sS->Type}{g: ∀i,s i->t i}{u: ∀i,s i}
  (ha:Rep j A s)(hb:Rep j B t)(hf:Rep j f g)(hx:Rep j x u):
  Rep j (ieval f x) (fun i=>g i (u i)):=by
 have u1:=mP _ (fun _:Unit=>Type) (fixed (Type)) pE (A) _ _ mE ha
 have u2:=mP _ (fun _:EA=>Type) (fixed (Type)) _ (B) _ _ u1 hb
 have u3:=mP _ (fun s:EB=>s.1.2->s.2) (Arr A B) _ (f) _ _ u2 hf
 have u4:=mP _ (fun s:EC=>s.1.1.2) (A) _ (x) _ _ u3 hx
 exact pR _ (fun s:ED=>s.1.1.2) (fun s:ED=>s.1.2 s.2) _ _ _ _ u4
private lemma ix32 (G:Scale):Lg (@ix G):=by
 obtain ⟨r,s,h⟩:= (rep_std sT.first Nat).exists_rep (count G+1)
 have a:=rf32 h
 have b:=rep_std r.stage Nat
 obtain ⟨f,e⟩:= (ra32 a b).exists_represented (fun _ i=>i.val)
 have eq:@ix G=ieval f:=by
  funext x
  obtain ⟨q,u,v⟩:= a.exists_rep x
  exact ((rv32 (h.reidx q) v).eq_iff
   (ev32 (a.reidx q) (b.reidx q) (e.reidx q) v)).mpr (Filter.Eventually.of_forall fun _=>rfl)
 rw [eq]
 exact legal_ieval_const _
private lemma legalVal32 (G:Scale):Lg (fun i:D G=>(ix i:Hy Real)):=
 lF fun _ _ h=>Lift.plot_map (fun x:Nat=>(x:Real)) ((ix32 G).m h)
lemma legal_pos:Lg (@pos G):=
 Scale.legal_res_of_mod (legalVal32 G) ix_mod
lemma pos_nonneg (d:D G):0<=pos d:=by
 unfold pos
 rw [← Scale.res_zero (G:=G)]
 apply (Scale.res_le_iff G.mod_zero (ix_mod d)).mpr
 change G.Tiny (max (0-(ix d:Hy Real)) 0)
 rw [max_eq_right (sub_nonpos.mpr (trop_hnatCast _))]
 exact G.tiny_zero
lemma pos_first:pos (first G)=0:=by
 have e:ix (first G)=0:=ixStartVal (count G)
 unfold pos
 rw [e,hnatCast_zero,Scale.res_zero]
lemma pos_last:size G ^ 2<=pos (last G):=by
 unfold size pos
 have v:G.Mod G.v:=Scale.le_def.mp le_rfl
 have e:ix (last G)=count G:=ixEndVal (count G)
 rw [← Scale.res_pow (v.pow 2),e]
 apply (Scale.res_le_iff ((v.pow 2).pow 2) (count_bounds G).2).mpr
 change G.Tiny (max ((G.v ^ 2)^2-(count G:Hy Real)) 0)
 rw [max_eq_right (sub_nonpos.mpr (count_bounds G).1)]
 exact G.tiny_zero
def Step (a b:D G):Prop:=ix b=ix a+1
lemma Step.pos_eq {a b:D G}(h:Step a b):pos b=pos a+1:=by
 have:(ix b:(Hy ℝ))=(ix a:(Hy ℝ))+1:=by
  rw [show ix b=ix a+1 from h,hnatCast_add,hnatCast_one]
 unfold pos
 rw [this,Scale.res_add (ix_mod a) G.mod_one,Scale.res_one]
lemma first_or_step (b:D G):b=first G ∨ ∃ a,Step a b:=
 ixStartStep (count G) b
lemma last_or_step (a:D G):a=last G ∨ ∃ b,Step a b:=
 ixEndStep (count G) a
lemma exists_near {x:G.R}(hx:0<=x)(hx':x<=pos (last G)):
  ∃ d:D G, |pos d-x| <= 1:=by
 obtain ⟨d,hd⟩:= Lg.exists_min
  (f:=fun d:D G=> |pos d-x|)
  (lF fun _ _ h=>Scale.legal_abs.map
   ((Scale.legal_sub.m (legal_pos.m h)).a (lA x).plot))
 refine ⟨d,abs_le.mpr ⟨?_,?_⟩⟩
 ·rcases last_or_step d with h | ⟨b,h⟩
  ·rw [h];linarith
  ·have v:=hd b
   rw [h.pos_eq] at v
   by_contra! k
   rw [abs_of_neg (by linarith),abs_of_neg (by linarith)] at v
   linarith
 ·rcases first_or_step d with h | ⟨a,h⟩
  ·rw [h,pos_first];linarith
  ·have v:=hd a
   rw [h.pos_eq] at v ⊢
   by_contra! k
   rw [abs_of_pos (by linarith),abs_of_pos (by linarith)] at v
   linarith
lemma first_le (F:D G->G.R)
  (mono: ∀a b,Step a b->F a<=F b) (d:D G)
  (hF:Lg F:=by solve_by_elim[lA,k3]):
  F (first G)<=F d:=by
 by_contra h
 let c:=(F (first G)-F d)/(1+pos d)
 have hp:0 < 1+pos d:=by linarith [pos_nonneg d]
 have h₁:0 < c:=div_pos (sub_pos.mpr (lt_of_not_ge h)) hp
 have h₂:F d+c*pos d < F (first G):=by
  have he:c*(1+pos d)=F (first G)-F d:=div_mul_cancel₀ _ hp.ne'
  linarith only [he,h₁]
 obtain ⟨b,hb⟩:= Lg.exists_min (f:=fun x=>F x+c*pos x)
  (a3 (c3 Scale.legal_add hF) (c3 (Scale.legal_mul.a (lA c)) legal_pos))
 rcases first_or_step b with e | ⟨a,e⟩
 ·subst b
  have hx:=hb d
  rw [pos_first,mul_zero,add_zero] at hx
  exact (not_lt_of_ge hx) h₂
 ·have hx:=hb a
  rw [e.pos_eq] at hx
  linarith only [hx,h₁,mono a b e]
lemma linear (F:D G->G.R)(c:G.R)(h₀:F (first G)=0)
  (h: ∀a b,Step a b->F b=F a+c) (d:D G)
  (hF:Lg F:=by solve_by_elim[lA,k3]):
  F d=pos d*c:=by
 have e:=first_le (fun x=>-|F x-pos x*c|)
  (fun a b s=>by rw [s.pos_eq,h a b s,add_mul,one_mul,add_sub_add_right_eq_sub]) d
  (lF fun _ _ g=>Scale.legal_neg.m (Scale.legal_abs.map
   ((Scale.legal_sub.m (hF.m g)).a
    ((Scale.legal_mul.m (legal_pos.m g)).a (lA c).plot))))
 rw [h₀,pos_first] at e
 simp only [sub_zero,zero_mul,sub_self,abs_zero,neg_zero,neg_nonpos,neg_nonneg,h₀] at e
 exact sub_eq_zero.mp (abs_nonpos_iff.mp e)
private def bP (S r θ F d k:G.R):=
 k*F+((d-θ*k)^2+6*k+S^2)*r
private def bQ (S r θ F d k:G.R):=
 k*F+((d-θ*k-1)^2+3+6*k+S^2)*r
section
variable (S r θ F d k:G.R)
private lemma bP_next (hr:0 < r)(hθ:θ<=1):
  (1-θ)*bP S r θ F d k+θ*bQ S r θ F d k+F <
   bP S r θ F d (k+1):=by
 have:0 < (θ^2+6-4*θ)*r:=by exact mul_pos (by nlinarith [sq_nonneg θ]) hr
 unfold bP bQ
 linarith only [this]
private lemma bQ_next (hr:0 < r):
  bP S r θ F (d+1) k+bQ S r θ F d k < 2*bQ S r θ F (d+1) k:=by
 unfold bP bQ
 linarith only [hr]
private lemma bP_init (hS:1<=S)(hr:0 < r) {L:G.R}
  (hL:L<=S*r)(hd:0<=d):
  d*L < bP S r θ F d 0:=by
 unfold bP
 have hp:0 < d^2+S^2-d*S:=by nlinarith [sq_nonneg (d-S),sq_nonneg d]
 linarith only [mul_pos hp hr,mul_le_mul_of_nonneg_left hL hd]
private lemma bQ_init (hr:0 < r)(hθ:0<=θ)(hk:0<=k):
  bP S r θ F 0 k < bQ S r θ F 0 k:=by
 unfold bP bQ
 linarith only [mul_pos (show 0 < 2*(θ*k)+4 by
  linarith [mul_nonneg hθ hk]) hr]
end
private lemma max_pair (f g:D G->D G->G.R)
  (hf:Lg f:=by solve_by_elim[lA,k3])(hg:Lg g:=by solve_by_elim[lA,k3]):
  ∃ C,(∀ d k,f d k<=C)∧(∀ d k,g d k<=C) ∧
   ∃ d k,f d k=C∨g d k=C:=by
 let w:=fun d k=>max (f d k) (g d k)
 have hw:Lg w:=lF fun _ _ h=>pF fun _ r _ u=>
  ((Scale.legal_max (G:=G)).m ((hf.m (h.r r)).a u)).a
   ((hg.m (h.r r)).a u)
 have hc:Lg (fun _:D G=>D G):=k3 (lA _)
 obtain ⟨k,hk,p⟩:= hw.choose_max hc
 obtain ⟨i,q⟩:= (a3 hw hk).exists_max
 refine ⟨w i (k i),fun a b=>(le_max_left ..).trans ((p a b).trans (q a)),
  fun a b=>(le_max_right ..).trans ((p a b).trans (q a)),i,k i,?_⟩
 exact (max_choice _ _).imp Eq.symm Eq.symm
structure Pair (θ F L:G.R)(P Q:D G->D G->G.R):Prop where
 legalP:Lg P
 legalQ:Lg Q
 theta_nonneg:0<=θ
 theta_le_one:θ<=1
 init: ∀d,P d (first G)=pos d*L
 le: ∀d k,Q d k<=P d k
 row: ∀d k k',Step k k'->P d k'<=(1-θ)*P d k+θ*Q d k+F
 col: ∀d d' k,Step d d'->2*Q d' k<=P d' k+Q d k
variable {θ F L:G.R}{P Q:D G->D G->G.R}
private lemma barrier (p:Pair θ F L P Q)(S r:G.R)
  (hS:1<=S)(hr:0 < r)(hL:L<=S*r)
  (x y:D G):
  P x y<=bP S r θ F (pos x) (pos y):=by
 have hp:=p.legalP
 have hq:=p.legalQ
 have hθ:=p.theta_nonneg
 have hθ':=p.theta_le_one
 obtain ⟨C,hP,hQ,d,k,h⟩:= max_pair
  (fun d k=>P d k-bP S r θ F (pos d) (pos k))
  (fun d k=>Q d k-bQ S r θ F (pos d) (pos k))
  (by
   refine lF fun _ _ h=>pF fun _ r₁ _ u=> ?_
   have t:=(legal_pos (G:=G)).m u
   have d:=(legal_pos (G:=G)).m (h.r r₁)
   have z:=((Scale.legal_sub (G:=G)).m d).a
    (((Scale.legal_mul (G:=G)).m (lA θ).plot).a t)
   have w:=(Scale.legal_pow 2).m z
   have v:=((Scale.legal_add (G:=G)).m w).a
    (((Scale.legal_mul (G:=G)).m (lA (6:G.R)).plot).a t)
   have l:=((Scale.legal_add (G:=G)).m v).a (lA (S^2)).plot
   exact ((Scale.legal_sub (G:=G)).m ((hp.m (h.r r₁)).a u)).a
    (((Scale.legal_add (G:=G)).m (((Scale.legal_mul (G:=G)).m t).a (lA F).plot)).a
     (((Scale.legal_mul (G:=G)).m l).a (lA r).plot)))
  (by
   refine lF fun _ _ h=>pF fun _ r₁ _ u=> ?_
   have t:=(legal_pos (G:=G)).m u
   have d:=(legal_pos (G:=G)).m (h.r r₁)
   have z:=((Scale.legal_sub (G:=G)).m d).a
    (((Scale.legal_mul (G:=G)).m (lA θ).plot).a t)
   have y:=((Scale.legal_sub (G:=G)).m z).a (lA (1:G.R)).plot
   have w:=((Scale.legal_add (G:=G)).m ((Scale.legal_pow 2).m y)).a (lA (3:G.R)).plot
   have v:=((Scale.legal_add (G:=G)).m w).a
    (((Scale.legal_mul (G:=G)).m (lA (6:G.R)).plot).a t)
   have l:=((Scale.legal_add (G:=G)).m v).a (lA (S^2)).plot
   exact ((Scale.legal_sub (G:=G)).m ((hq.m (h.r r₁)).a u)).a
    (((Scale.legal_add (G:=G)).m (((Scale.legal_mul (G:=G)).m t).a (lA F).plot)).a
     (((Scale.legal_mul (G:=G)).m l).a (lA r).plot)))
 suffices C < 0 by linarith only [this,hP x y]
 rcases h with h|h
 ·rcases first_or_step k with e | ⟨i,e⟩
  ·rw [e,p.init,pos_first] at h
   linarith only [h,bP_init S r θ F _ hS hr hL (pos_nonneg d)]
  ·have hstep:=bP_next S r θ F (pos d) (pos i) hr hθ'
   rw [← e.pos_eq] at hstep
   linarith only [h,mul_le_mul_of_nonneg_left (hP d i) (sub_nonneg.mpr hθ'),
    mul_le_mul_of_nonneg_left (hQ d i) hθ,p.row d i k e,hstep]
 ·rcases first_or_step d with e | ⟨i,e⟩
  ·have hstep:=bQ_init S r θ F _ hr hθ (pos_nonneg k)
   have hd:pos d=0:=by rw [e,pos_first]
   rw [← hd] at hstep
   linarith only [h,hP d k,p.le d k,hstep]
  ·have hstep:=bQ_next S r θ F (pos i) (pos k) hr
   rw [← e.pos_eq] at hstep
   linarith only [h,hP d k,hQ i k,p.col i d k e,hstep]
private lemma bP_end (S r θ F d k:G.R)(hS:1<=S)(hr:0 < r)
  (hk:S^2<=k)(hd: |d-θ*k| <= 1):
  bP S r θ F d k<=k*(F+8*r):=by
 have:(d-θ*k)^2+6*k+S^2<=8*k:=by
  have u:=sq_le_sq.mpr (hd.trans (le_abs_self (1:G.R)))
  nlinarith
 unfold bP
 linarith only [mul_le_mul_of_nonneg_right this hr.le]
def error (L:G.R):G.R:=9*((L+1)/size G)
lemma Pair.compare (p:Pair θ F L P Q)
  (m c:G.R)(hm:0<=m)(hm':m<=L)
  (lower: ∀d k,pos d*m-pos k*c<=P d k):
  θ*m-c<=F+error L:=by
 let k:=last G
 have hk:=pos_nonneg k
 obtain ⟨d,hd⟩:= exists_near (x:=θ*pos k)
  (mul_nonneg p.theta_nonneg hk)
  (mul_le_of_le_one_left hk p.theta_le_one)
 have hS:=one_le_size G
 have hk':size G ^ 2<=pos k:=pos_last
 let r:=(L+1)/size G
 have hs:0 < size G:=zero_lt_one.trans_le hS
 have hr:0 < r:=div_pos (by linarith only [hm,hm']) hs
 have hL:L<=size G*r:=by
  unfold r
  rw [mul_div_cancel₀ _ hs.ne']
  exact le_add_of_nonneg_right zero_le_one
 have b:=le_trans (lower d k) (le_trans
  (barrier p (size G) r hS hr hL d k) (bP_end _ _ _ _ _ _ hS hr hk' hd))
 have em:(θ*pos k-pos d)*m<=pos k*r:=by
  have hu:size G<=pos k:=by nlinarith only [hk',hS]
  have e:θ*pos k-pos d<=1:=by linarith only [(abs_le.mp hd).1]
  exact (mul_le_of_le_one_left hm e).trans
   (hm'.trans (hL.trans (mul_le_mul_of_nonneg_right hu hr.le)))
 change θ*m-c<=F+9*r
 apply le_of_mul_le_mul_left _ (show 0 < pos k by nlinarith only [hk',hS])
 linarith only [b,em]
end SQ.HP
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Uniform
section
namespace SQ
open NSA Tally
open scoped Classical
section
open Filter NSA.Transfer
variable {I J:NSA.Obj.{0}}{j:sT}{a b:sS->Type}
private lemma finite32 [f:HFinite I] (h:Rep j I a):
  ∀ᶠ i in base j,Finite (a i):=by
 have v:=mP _ (fun _:Unit=>Type) (fixed Type) pE I _ _ mE h
 have u:Tr j (IsHFinite I) (fun i=>Finite (a i)):=
  Prog.tr_readProp _ (fun x:Sigma (fun _:Unit=>Type)=>Finite x.2) _ _ v
 exact u.mp f.out
private lemma univ32 [f:HFinite I] (h:Rep j I a) [u: ∀i,Finite (a i)] :
  Rep j (HFinset.univ I) (fun i=>@Finset.univ (a i) (Fintype.ofFinite (a i))):=by
 have v:=mP _ (fun _:Unit=>Type) (fixed Type) pE I _ _ mE h
 have w:=Prog.models_assumeProof _ (fun x:Sigma (fun _:Unit=>Type)=>Finite x.2) _ _ f _ u v
 exact pR _ (fun x:{z:Sigma (fun _:Unit=>Type) // Finite z.2}=>Finset x.1.2)
  (fun x=>letI:=x.2;letI:=Fintype.ofFinite x.1.2;Finset.univ) _ _ _ _ w
private lemma unif32 [f:HFinite I][e:Nonempty I] (h:Rep j I a)
  [u: ∀i,Finite (a i)][n: ∀i,Nonempty (a i)] :
  Rep j (HDist.unif I) (fun i=>letI:=Fintype.ofFinite (a i);FProb.uniform (Finset.univ:Finset (a i)) Finset.univ_nonempty):=by
 have v:=mP _ (fun _:Unit=>Type) (fixed Type) pE I _ _ mE h
 have w:=mP _ (fun x:Sigma (fun _:Unit=>Type)=>Finset x.2) (HFinset I)
  _ (HFinset.univ I) _ _ v (univ32 h)
 let P:=fun x:Sigma (fun y:Sigma (fun _:Unit=>Type)=>Finset y.2)=>x.2.Nonempty
 have k:=Prog.models_assumeProof _ P (∃ i,i∈HFinset.univ I) _
  ⟨Classical.ofNonempty,HFinset.mem_univ _⟩ _ (fun i=>by
   letI:=Fintype.ofFinite (a i)
   exact Finset.univ_nonempty) w
 exact pR _ (fun x:Subtype P=>FProb x.1.1.2)
  (fun x=>FProb.uniform x.1.2 x.2) _ _ _ _ k
private lemma pr32 {j:sT}{A B:Obj.{0}}
  {s t:sS->Type}(ha:Rep j A s)(hb:Rep j B t):
  Rep j (ProdObj A B) (fun i=>s i × t i):=by
 have u1:=mP _ (fun _:Unit=>Type) (fixed (Type)) pE (A) _ _ mE ha
 have u2:=mP _ (fun _:EA=>Type) (fixed (Type)) _ (B) _ _ u1 hb
 exact Prog.rep_readType _ (fun s:EB=>s.1.2 × s.2) _ _ u2
private lemma map32 {P:HDist I}{u: ∀i,FProb (a i)}{Q:Arr I J}{v: ∀i,a i->b i}
  (x:Rep j I a) (y:Rep j J b) (h:Rep j P u) (k:Rep j Q v):
  Rep j (HDist.map P (fun i=>Q i)) (fun i=>(u i).map (v i)):=by
 unfold HDist.map
 rw [opack_arr]
 have u1:=mP _ (fun _:Unit=>Type) (fixed (Type)) pE (I) _ _ mE x
 have u2:=mP _ (fun _:EA=>Type) (fixed (Type)) _ (J) _ _ u1 y
 have u3:=mP _ (fun s:EB=>FProb s.1.2) (HDist I) _ (P) _ _ u2 h
 have u4:=mP _ (fun s:(Sigma (fun s:EB=>FProb s.1.2))=>s.1.1.2->s.1.2) (Arr I J) _ (Q) _ _ u3 k
 exact pR _ (fun s:(Sigma (fun s:(Sigma (fun s:EB=>FProb s.1.2))=>s.1.1.2->s.1.2))=>FProb s.1.1.2) (fun s:(Sigma (fun s:(Sigma (fun s:EB=>FProb s.1.2))=>s.1.1.2->s.1.2))=>s.1.2.map s.2) _ _ _ _ u4
private lemma product32 {P:HDist I}{u: ∀i,FProb (a i)}{Q:HDist J}{v: ∀i,FProb (b i)}
  (x:Rep j I a) (y:Rep j J b) (h:Rep j P u) (k:Rep j Q v):
  Rep j (HDist.prod P Q) (fun i=>(u i).prod (v i)):=by
 have u1:=mP _ (fun _:Unit=>Type) (fixed (Type)) pE (I) _ _ mE x
 have u2:=mP _ (fun _:EA=>Type) (fixed (Type)) _ (J) _ _ u1 y
 have u3:=mP _ (fun s:EB=>FProb s.1.2) (HDist I) _ (P) _ _ u2 h
 have u4:=mP _ (fun s:(Sigma (fun s:EB=>FProb s.1.2))=>FProb s.1.2) (HDist J) _ (Q) _ _ u3 k
 exact pR _ (fun s:(Sigma (fun s:(Sigma (fun s:EB=>FProb s.1.2))=>FProb s.1.2))=>FProb (s.1.1.1.2 × s.1.1.2)) (fun s:(Sigma (fun s:(Sigma (fun s:EB=>FProb s.1.2))=>FProb s.1.2))=>s.1.2.prod s.2) _ _ _ _ u4
private lemma bij32 {Q:Arr I J}{v: ∀i,a i->b i}
  (x:Rep j I a) (y:Rep j J b) (k:Rep j Q v)
  (e:Function.Bijective (fun i=>Q i)): ∀ᶠ i in base j,Function.Bijective (v i):=by
 have u:Tr j (∀ i l,Q i=Q l->i=l) (fun t=> ∀i l,v t i=v t l->i=l):=by
  refine tr_all _ _ _ _ x fun i r _ h=>tr_all _ _ _ _ (x.reidx r) fun l s _ g=> ?_
  have a':=(x.reidx r).reidx s
  have b':=(y.reidx r).reidx s
  have c:=(k.reidx r).reidx s
  have d:=h.reidx s
  exact tr_arrow _ _ _ _ ((HP.ev32 a' b' c d).eq_iff (HP.ev32 a' b' c g)) (d.eq_iff g)
 have t:Tr j (∀ l, ∃ i,Q i=l) (fun r=> ∀l, ∃ i,v r i=l):=by
  refine tr_all _ _ _ _ y fun l r _ h=>tr_ex _ _ _ _ (x.reidx r) fun i s _ g=> ?_
  exact (HP.ev32 ((x.reidx r).reidx s) ((y.reidx r).reidx s) ((k.reidx r).reidx s) g).eq_iff (h.reidx s)
 exact ((u.mp (fun _ _ h=>e.1 h)).and (t.mp e.2)).mono fun _ p=>⟨fun {_ _}=>p.1 _ _,p.2⟩
private lemma prob32 {A:Type}{P Q:FProb A}(h:P.toFMeasure=Q.toFMeasure):P=Q:=by
 cases P;cases Q;exact (FProb.mk.injEq ..).mpr h
private def uni32 (A:Type) [Finite A][Nonempty A]:=
 letI:=Fintype.ofFinite A
 FProb.uniform (Finset.univ:Finset A) Finset.univ_nonempty
private lemma mu32 {A B:Type}[Finite A][Finite B][Nonempty A][Nonempty B]
  (e:A->B)(he:Function.Bijective e):(uni32 A).map e=uni32 B:=by
 apply prob32
 apply FMeasure.ext
 funext f
 letI:=Fintype.ofFinite A
 letI:=Fintype.ofFinite B
 simp only [uni32,FProb.map,FMeasure.eval_map,FProb.eval_uniform,← Finset.expect_eq_sum_div_card]
 exact Fintype.expect_bijective e he _ _ fun _=>rfl
private lemma pu32 (A B:Type) [Finite A][Finite B][Nonempty A][Nonempty B] :
  uni32 (A × B)=(uni32 A).prod (uni32 B):=by
 apply prob32
 apply FMeasure.ext
 funext f
 letI:=Fintype.ofFinite A
 letI:=Fintype.ofFinite B
 simp only [uni32,FProb.prod,FMeasure.eval_prod,FProb.eval_uniform,← Finset.expect_eq_sum_div_card]
 rw [← Finset.expect_product]
 congr 1
 ext
 simp
end
open NSA.Transfer
private lemma ifst32:Lg (fun (A B:NSA.Obj.{0}) (x:ProdObj A B)=>ifst x):=by
 refine lF fun _ _ a=>pF fun _ r _ b=>pF fun _ u _ x=> ?_
 unfold ifst
 apply Prog.plot_read
 apply pU _ _ _ x
 apply pU _ _ _ (b.r u)
 apply pU _ _ _ ((a.r r).r u)
 exact (lA _).plot
private lemma isnd32:Lg (fun (A B:NSA.Obj.{0}) (x:ProdObj A B)=>isnd x):=by
 refine lF fun _ _ a=>pF fun _ r _ b=>pF fun _ u _ x=> ?_
 unfold isnd
 apply Prog.plot_read
 apply pU _ _ _ x
 apply pU _ _ _ (b.r u)
 apply pU _ _ _ ((a.r r).r u)
 exact (lA _).plot
private lemma pair32 (A B:NSA.Obj.{0}):Lg (@ipair A B):=by
 refine lF fun _ _ a=>pF fun _ r _ b=> ?_
 unfold ipair
 apply Prog.plot_read
 apply pU _ _ _ b
 apply pU _ _ _ (a.r r)
 exact (lA _).plot
variable {G:Scale}{I J:NSA.Obj.{0}}
lemma prod_ne [Nonempty I][Nonempty J]:Nonempty ((NSA.ProdObj I J):NSA.Obj):=
 ⟨ipair Classical.ofNonempty Classical.ofNonempty⟩
lemma arr_ne [Nonempty J]:Nonempty ((NSA.Arr I J):NSA.Obj):=
 ⟨iconst _ Classical.ofNonempty⟩
local instance __u06_prod_ne {A B:NSA.Obj.{0}}[Nonempty A][Nonempty B]:Nonempty ((NSA.ProdObj A B):NSA.Obj):=prod_ne
variable [fi:HFinite I][fj:HFinite J][Nonempty I][Nonempty J]
abbrev avg:(I->G.R)->G.R:=rexpect (HDist.unif I)
variable [Testable I][Testable J]
lemma legal_avg:Lg (avg (G:=G) (I:=I)):=by
 refine lF fun J f hf=> ?_
 exact plot_reval (G:=G) (K:=fun _:J=>I) (μ:=fun _=>HDist.measure (HDist.unif I))
  (mass:=fun _=>inferInstance) (lA I).plot (lA _).plot hf
private lemma ac32 (x:G.R):avg (fun _:I=>x)=x:=
 rexpect_const (HDist.unif I) x
section
variable {f g:I->G.R}
private lemma am32 (p:Lg f)(q:Lg g)(e: ∀i,f i<=g i):
  avg f<=avg g:=reval_mono (HDist.measure (HDist.unif I)) p q e
private lemma aa32 (p:Lg f)(q:Lg g):
  avg f+avg g=avg (fun i=>f i+g i):=(reval_add (HDist.measure (HDist.unif I)) p q).symm
private lemma as32 (p:Lg f)(q:Lg g):
  avg f-avg g=avg (fun i=>f i-g i):=(reval_sub (HDist.measure (HDist.unif I)) p q).symm
private lemma ak32 (c:G.R)(p:Lg f):
  c*avg f=avg (fun i=>c*f i):=(reval_mul (HDist.measure (HDist.unif I)) c p).symm
private lemma pl32 (p:Lg f) (q:Lg g):Lg (fun i=>f i+g i):=
 a3 (c3 (Scale.legal_add (G:=G)) p) q
private lemma ml32 (c:G.R) (p:Lg f):Lg (fun i=>c*f i):=
 c3 ((Scale.legal_mul (G:=G)).a (lA c)) p
private lemma au32 (p:Lg f)(q:Lg g)(c:G.R)(e: ∀i,f i<=g i+c):
  avg f<=avg g+c:=by
 have h:Lg (fun _:I=>c):=k3 (lA c)
 refine (am32 p (pl32 q h) e).trans ?_
 rw [← aa32 q h,ac32]
end
omit [Testable J] in
lemma map_unif (e:I->J)(he:Function.Bijective e)
  (le:Lg e:=by solve_by_elim[lA,k3]):
  HDist.map (HDist.unif I) e=HDist.unif J:=by
 obtain ⟨e,rfl⟩:= le.internal
 obtain ⟨r,a,h⟩:= (rep_std sT.first Type).exists_rep I
 obtain ⟨q,b,k⟩:= (rep_std r.stage Type).exists_rep J
 have x:=h.reidx q
 have w:=((finite32 x).and (finite32 k)).and
  (((tr_nonempty _ _ x).mp ‹Nonempty I›).and ((tr_nonempty _ _ k).mp ‹Nonempty J›))
 obtain ⟨l,_,hl⟩:= NSA.reindex_of_eventually w
 letI: ∀i,Finite (a (q (l i))):=fun i=>(hl i).1.1
 letI: ∀i,Finite (b (l i)):=fun i=>(hl i).1.2
 letI: ∀i,Nonempty (a (q (l i))):=fun i=>(hl i).2.1
 letI: ∀i,Nonempty (b (l i)):=fun i=>(hl i).2.2
 have u:=x.reidx l
 have v:=k.reidx l
 have p:=unif32 u
 have t:=unif32 v
 obtain ⟨z,c,hc⟩:= (HP.ra32 u v).exists_rep e
 have m:=u.reidx z
 have n:=v.reidx z
 exact ((map32 m n (p.reidx z) hc).eq_iff (t.reidx z)).mpr
  ((bij32 m n hc he).mono fun i e'=>mu32 (c i) e')
omit [Testable I][Testable J] in
lemma prod_unif :
  HDist.unif (NSA.ProdObj I J)=HDist.prod (HDist.unif I) (HDist.unif J):=by
 obtain ⟨r,a,h⟩:= (rep_std sT.first Type).exists_rep I
 obtain ⟨q,b,k⟩:= (rep_std r.stage Type).exists_rep J
 have x:=h.reidx q
 have w:=((finite32 x).and (finite32 k)).and
  (((tr_nonempty _ _ x).mp ‹Nonempty I›).and ((tr_nonempty _ _ k).mp ‹Nonempty J›))
 obtain ⟨l,_,hl⟩:= NSA.reindex_of_eventually w
 letI: ∀i,Finite (a (q (l i))):=fun i=>(hl i).1.1
 letI: ∀i,Finite (b (l i)):=fun i=>(hl i).1.2
 letI: ∀i,Nonempty (a (q (l i))):=fun i=>(hl i).2.1
 letI: ∀i,Nonempty (b (l i)):=fun i=>(hl i).2.2
 have u:=x.reidx l
 have v:=k.reidx l
 have p:=unif32 u
 have t:=unif32 v
 exact ((unif32 (pr32 u v)).eq_iff (product32 u v p t)).mpr
  (Filter.Eventually.of_forall fun i=>pu32 (a (q (l i))) (b (l i)))
lemma avg_bij (f:J->G.R)(e:I->J)(he:Function.Bijective e)
  (lf:Lg f:=by solve_by_elim[lA,k3]) (le:Lg e:=by solve_by_elim[lA,k3]):
  avg (fun i=>f (e i))=avg f:=by
 unfold avg
 rw [← rexpect_map _ le lf,map_unif e he le]
lemma avg_prod (f:(NSA.ProdObj I J)->G.R) (lf:Lg f:=by solve_by_elim[lA,k3]):
  avg f=avg (fun i=>avg (fun j=>f (ipair i j))):=by
 unfold avg
 rw [prod_unif,rexpect_prod _ _ lf]
lemma avg_refresh
  (draw:I->J) (write:I->J->I)
  (read: ∀i j,draw (write i j)=j)
  (undo: ∀i j,write (write i j) (draw i)=i)
  (f:I->J->G.R)(hf: ∀i j,f (write i j) j=f i j)
  (ld:Lg draw:=by solve_by_elim[lA,k3]) (lw:Lg write:=by solve_by_elim[lA,k3])
  (lf:Lg f:=by solve_by_elim[lA,k3]):
  avg (fun i=>f i (draw i))=avg (fun i=>avg (f i)):=by
 let e:(NSA.ProdObj I J)->(NSA.ProdObj I J):=
  fun p=>ipair (write (ifst p) (isnd p)) (draw (ifst p))
 have he:Function.Involutive e:=fun p=>by
  simp [e,undo,read]
 have x:=(ifst32.a (lA I)).a (lA J)
 have y:=(isnd32.a (lA I)).a (lA J)
 have d:=c3 ld x
 have m:Lg (fun p:ProdObj I J=>f (ifst p) (draw (ifst p))):=
  lF fun _ _ h=>(lf.m (x.m h)).a (d.m h)
 have u:Lg e:=lF fun _ _ h=>
  ((pair32 I J).m ((lw.m (x.m h)).a (y.m h))).a (d.m h)
 have h:=avg_bij (fun p=>f (ifst p) (draw (ifst p))) e he.bijective m u
 rw [avg_prod (fun i=>f (ifst (e i)) (draw (ifst (e i))))
  (lF fun _ _ h=>m.m (u.m h)),avg_prod _ m] at h
 simpa only [e,ifst_ipair,isnd_ipair,read,hf,avg,rexpect_const] using h.symm
end SQ
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.HPRows
section
namespace SQ.HP
open Growth NSA Tally HX
open scoped Classical
open HX.Obj
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{I:NSA.Obj.{0}}
abbrev Row (G:Scale):=IPred (D G)
open NSA.Transfer
private def chg32 {A B:NSA.Obj.{0}}(f:Arr A B) (k:A) (x:B):Arr A B:=
 Prog.read _ (fun s:EE=>s.1.1.1.1.2->s.1.1.1.2) (fun s:EE=>fun j=>if j=s.1.2 then s.2 else s.1.1.2 j) (pT _ (fun s:ED=>s.1.1.2) (B) (pT _ (fun s:EC=>s.1.1.2) (A) (pT _ (fun s:EB=>s.1.2->s.2) (Arr A B) (pT _ (fun _:EA=>Type) (fixed (Type)) (pT _ (fun _:Unit=>Type) (fixed (Type)) pE (A)) (B)) (f)) (k)) (x)) (Arr A B) (by
  obtain ⟨r0,y0,h0⟩:= (rep_std sT.first (Type)).exists_rep (A)
  have u1:=mP _ (fun _:Unit=>Type) (fixed (Type)) pE (A) _ y0 mE h0
  obtain ⟨r1,y1,h1⟩:= (rep_std r0.stage (Type)).exists_rep (B)
  have u2:=mP _ (fun _:EA=>Type) (fixed (Type)) _ (B) _ y1 (u1.reidx r1) h1
  obtain ⟨r2,y2,h2⟩:= (ra32 (h0.reidx r1) h1).exists_rep (f)
  have u3:=mP _ (fun s:EB=>s.1.2->s.2) (Arr A B) _ (f) _ y2 (u2.reidx r2) h2
  obtain ⟨r3,y3,h3⟩:= ((h0.reidx r1).reidx r2).exists_rep (k)
  have u4:=mP _ (fun s:EC=>s.1.1.2) (A) _ (k) _ y3 (u3.reidx r3) h3
  obtain ⟨r4,y4,h4⟩:= ((h1.reidx r2).reidx r3).exists_rep (x)
  have u5:=mP _ (fun s:ED=>s.1.1.2) (B) _ (x) _ y4 (u4.reidx r4) h4
  exact Prog.fits _ _ _ _ _ _ u5 (ra32 ((((h0.reidx r1).reidx r2).reidx r3).reidx r4) (((h1.reidx r2).reidx r3).reidx r4)))
private lemma rc32 {j:sT}{A B:NSA.Obj.{0}}
  {s t:sS->Type}{f:Arr A B}{k:A}{x:B}
  {g: ∀i,s i->t i}{v: ∀i,s i}{y: ∀i,t i}
  (ha:Rep j A s)(hb:Rep j B t)(hf:Rep j f g)(hk:Rep j k v)(hx:Rep j x y):
  Rep j (chg32 f k x) (fun i (w:s i)=>if w=v i then y i else g i w):=by
 have u1:=mP _ (fun _:Unit=>Type) (fixed (Type)) pE (A) _ _ mE ha
 have u2:=mP _ (fun _:EA=>Type) (fixed (Type)) _ (B) _ _ u1 hb
 have u3:=mP _ (fun s:EB=>s.1.2->s.2) (Arr A B) _ (f) _ _ u2 hf
 have u4:=mP _ (fun s:EC=>s.1.1.2) (A) _ (k) _ _ u3 hk
 have u5:=mP _ (fun s:ED=>s.1.1.2) (B) _ (x) _ _ u4 hx
 exact pR _ (fun s:EE=>s.1.1.1.1.2->s.1.1.1.2) (fun s:EE=>fun j=>if j=s.1.2 then s.2 else s.1.1.2 j) _ _ _ _ u5
private lemma replaceAtIndex_apply {A B:NSA.Obj.{0}}(f:Arr A B)(k:A)(x:B)(j:A):
  chg32 f k x j=if j=k then x else f j:=by
 obtain ⟨r,s,ha⟩:= (rep_std sT.first Type).exists_rep A
 obtain ⟨q,t,hb⟩:= (rep_std r.stage Type).exists_rep B
 obtain ⟨z,g,hf⟩:= (ra32 (ha.reidx q) hb).exists_rep f
 obtain ⟨u,v,hk⟩:= ((ha.reidx q).reidx z).exists_rep k
 obtain ⟨w,y,hx⟩:= ((hb.reidx z).reidx u).exists_rep x
 have sa:=(((ha.reidx q).reidx z).reidx u).reidx w
 have sb:=((hb.reidx z).reidx u).reidx w
 have ef:=(hf.reidx u).reidx w
 have ek:=hk.reidx w
 have e:=rc32 sa sb ef ek hx
 obtain ⟨l,b,hj⟩:= sa.exists_rep j
 have a:=ev32 (sa.reidx l) (sb.reidx l) (e.reidx l) hj
 by_cases h:j=k
 ·rw [ite_eq_left h]
  exact (a.eq_iff (hx.reidx l)).mpr ((hj.eq_iff (ek.reidx l) |>.mp h).mono
   fun _ he=>ite_eq_left he)
 ·rw [ite_eq_right h]
  have c:=ev32 (sa.reidx l) (sb.reidx l) (ef.reidx l) hj
  have d:=(tr_not _ _ (hj.eq_iff (ek.reidx l))).mp h
  exact (a.eq_iff c).mpr (d.mono fun _ he=>ite_eq_right he)
def toggle (d:D G) (r:Row G):Row G:=
 chg32 r d (std (d ∉ r))
lemma toggle_self (d:D G) (r:Row G):d∈toggle d r↔d ∉ r:=by
 change Truth (chg32 r d (std (d ∉ r)) d)↔_
 rw [replaceAtIndex_apply,ite_eq_left rfl,truth_std]
lemma toggle_other {i d:D G}(r:Row G)(h:i≠d):
  i∈toggle d r↔i∈r:=by
 change Truth (chg32 r d (std (d ∉ r)) i)↔Truth (r i)
 rw [replaceAtIndex_apply,ite_eq_right h]
lemma toggle_toggle (d:D G)(r:Row G):
  toggle d (toggle d r)=r:=by
 apply ipred_ext
 intro i
 by_cases h:i=d
 ·rw [h,toggle_self,toggle_self,not_not]
 ·rw [toggle_other _ h,toggle_other _ h]
def Hist (G:Scale) (I:NSA.Obj.{0}):NSA.Obj.{0}:=
 NSA.ProdObj ((NSA.Arr (D G) (Row G))) ((NSA.Arr (D G) I))
instance [HFinite I]:HFinite (Hist G I):=by
 unfold Hist;infer_instance
local instance __u07_prod_ne {A B:NSA.Obj.{0}}[Nonempty A][Nonempty B]:Nonempty ((NSA.ProdObj A B):NSA.Obj):=prod_ne
local instance __u07_arr_ne {A B:NSA.Obj.{0}}[Nonempty B]:Nonempty ((NSA.Arr A B):NSA.Obj):=arr_ne
instance [Nonempty I]:Nonempty (Hist G I):=by
 unfold Hist;infer_instance
def row (h:Hist G I) (k:D G):Row G:=
 ieval (ifst h) k
def draw (h:Hist G I) (k:D G):I:=
 ieval (isnd h) k
def write (k:D G) (h:Hist G I) (i:I):Hist G I:=
 ipair (ifst h) (chg32 (isnd h) k i)
lemma draw_write (k:D G)(h:Hist G I)(i:I):
  draw (write k h i) k=i:=by simp [draw,write,replaceAtIndex_apply]
lemma write_undo (k:D G)(h:Hist G I)(i:I):
  write k (write k h i) (draw h k)=h:=by
 have e:chg32 (chg32 (isnd h) k i) k (draw h k)=isnd h:=by
  apply arr_ext
  intro j
  by_cases hj:j=k <;> simp [replaceAtIndex_apply,hj,draw]
 unfold write
 rw [ifst_ipair,isnd_ipair,e]
 exact ipair_eta h
lemma draw_write_other {j k:D G}(h:Hist G I)(i:I)(e:j≠k):
  draw (write k h i) j=draw h j:=by simp [draw,write,replaceAtIndex_apply,e]
lemma row_write (k:D G)(h:Hist G I)(i:I)(j:D G):
  row (write k h i) j=row h j:=by simp [row,write]
def flipBit (d k:D G) (h:Hist G I):Hist G I:=
 ipair (chg32 (ifst h) k (toggle d (row h k))) (isnd h)
lemma row_flipBit (d k:D G)(h:Hist G I):
  row (flipBit d k h) k=toggle d (row h k):=by simp [row,flipBit,replaceAtIndex_apply]
lemma row_flipBit_other (d:D G) {j k:D G}(h:Hist G I)(e:j≠k):
  row (flipBit d k h) j=row h j:=by simp [row,flipBit,replaceAtIndex_apply,e]
lemma draw_flipBit (d k:D G)(h:Hist G I)(j:D G):
  draw (flipBit d k h) j=draw h j:=by simp [draw,flipBit]
lemma hist_ext {h h':Hist G I}
  (r: ∀j,row h j=row h' j) (s: ∀j,draw h j=draw h' j):h=h':=by
 have a:ifst h=ifst h':=arr_ext r
 have b:isnd h=isnd h':=arr_ext s
 exact (ipair_eta h).symm.trans ((congrArg₂ ipair a b).trans (ipair_eta h'))
lemma flipBit_flipBit (d k:D G)(h:Hist G I):
  flipBit d k (flipBit d k h)=h:=by
 apply hist_ext
 ·intro j
  by_cases e:j=k
  ·rw [e,row_flipBit,row_flipBit,toggle_toggle]
  ·rw [row_flipBit_other _ _ e,row_flipBit_other _ _ e]
 ·intro j;rw [draw_flipBit,draw_flipBit]
abbrev tuples (V:C.Obj):=HX.Obj.pi (fun _i:D G=>V)
abbrev coord (V:C.Obj) (i:D G):HX.Hom (tuples V) V:=
 Hom.eval _ i
def check (V:C.Obj) (r:Row G):HX.Hom (tuples V) V:=
 HX.Hom.sum (fun i=>if i∈r then coord V i else 0)
private lemma ci32 (V:C.Obj)(r:Row G):
  Lg (fun i=>if i∈r then coord V i else 0):=by
 have d:Lg (D G):=lA _
 have m:Lg (inferInstance:G.Small (D G)):=lA _
 have u:Lg (fun _:D G=>V):=lF fun _ _ _=>(lA _).plot
 refine lF fun _ _ h=>plot_ite ?_ ?_ (lA _).plot
 ·exact legal_truth.m ((legal_ieval_const r).m h)
 ·exact ((((Hom.legal_eval (C:=C)).a d).a m).a u).m h
lemma legal_check:Lg (@check G _ C):=by
 refine lF fun _ V v=>pF fun _ r _ y=> ?_
 have x:=v.r r
 have d:Lg (D G):=lA _
 have m:Lg (inferInstance:G.Small (D G)):=lA _
 have q:Plot (fun j (_:D G)=>V (r j)):=pF fun _ u _ _=>x.r u
 have t:=(((HX.Obj.legal_pi (C:=C)).a d).a m).m q
 refine (((((Hom.legal_sum (C:=C)).a d).a m).m t).a x).a ?_
 refine pF fun _ u _ i=>plot_ite ?_ ?_ ?_
 ·exact legal_truth.m ((((legal_ieval.a d).a (lA (fixed Prop))).m (y.r u)).a i)
 ·exact ((((Hom.legal_eval (C:=C)).a d).a m).m (q.r u)).a i
 ·exact ((Hom.legal_zero (C:=C)).m (t.r u)).a (x.r u)
variable {V:C.Obj}
lemma check_mem (U:V.Sub)(r:Row G)(x:(tuples V).El ⊤)
  (hx: ∀i,U.contains (x.eval i)):U.contains (check V r x):=by
 rw [check,Hom.sum_apply (ci32 V r)]
 refine U.sum_mem (I:=D G) (s:=⊤) (fun i=> ?_) (lF fun _ _ h=>
  ((((Hom.legal_apply (C:=C) (s:=⊤)).a (lA (tuples V))).a (lA V)).map
   ((ci32 V r).m h) |>.a (lA x).plot))
 split
 ·exact hx i
 ·simp
lemma check_toggle (V:C.Obj)(d:D G)(r:Row G):
  check V r-check V (toggle d r) =
  if d∈r then coord V d else -coord V d:=by
 rw [check,check, ← Hom.sum_sub (ci32 V r) (ci32 V (toggle d r)),Hom.sum_eq_single d]
 ·by_cases h:d∈r <;> simp [h,toggle_self]
 ·intro j hj
  simp [toggle_other r hj]
lemma check_toggle_ker (V:C.Obj)(d:D G)(r:Row G):
  (check V r).ker⊓(check V (toggle d r)).ker<=(coord V d).ker:=by
 rw [Sub.le_iff]
 intro x hx
 rw [Sub.mem_inf,Hom.mem_ker,Hom.mem_ker] at hx
 have h:(check V r-check V (toggle d r)) x=0:=by
  rw [Hom.sub_apply,hx.1,hx.2,sub_self]
 rw [check_toggle] at h
 rw [Hom.mem_ker]
 split at h
 ·exact h
 ·rwa [Hom.neg_apply,neg_eq_zero] at h
lemma Step.before {a b:D G}(h:Step a b):ix a < ix b:=by
 rw [show ix b=ix a+1 from h]
 exact ixIncrease _
lemma Step.change {a b:D G}(h:Step a b) {i:D G}(hi:i≠a):
  ix i < ix b↔ix i < ix a:=by
 rw [show ix b=ix a+1 from h]
 exact ixChange (count G+1) i a hi
lemma not_first (i:D G): ¬ ix i < ix (first G):=by
 rw [show ix (first G)=0 from ixStartVal (count G)]
 exact not_lt_of_ge zero_le
def cols (U:V.Sub) (d:D G):(tuples V).Sub:=
 Sub.pi fun i=>if ix i < ix d then U else ⊥
lemma legal_cols:Lg (@cols G _ C):=by
 refine lF fun _ _ v=>pF fun _ r _ h=>pF fun _ t _ y=> ?_
 have x:=(v.r r).r t
 have d:Lg (D G):=lA _
 have m:Lg (inferInstance:G.Small (D G)):=lA _
 refine ((((Sub.legal_pi (C:=C)).a d).a m).m ?_).a ?_
 ·exact pF fun _ u _ _=>x.r u
 ·refine pF fun _ u _ i=>plot_ite ?_ ((h.r t).r u) ((Sub.legal_bot (C:=C)).m (x.r u))
  exact legal_truth.m (Lift.plot_map₂ (· < ·) ((ix32 G).m i) ((ix32 G).m (y.r u)))
private lemma co32 (U:V.Sub)(d:D G):
  Lg (fun i:D G=>if ix i < ix d then U else ⊥):=by
 refine lF fun _ _ i=>plot_ite ?_ (lA _).plot (lA _).plot
 exact legal_truth.m (Lift.plot_map₂ (· < ·) ((ix32 G).m i) (lA (ix d)).plot)
lemma cols_mono {U U':V.Sub}(h:U<=U')(d:D G):
  cols U d<=cols U' d:=by
 unfold cols
 refine Sub.pi_mono (I:=D G) (A:=fun _=>V) (fun i=> ?_) (lF fun _ _ _=>(lA V).plot) (co32 U' d)
 split <;> simp [h]
lemma cols_mem (U:V.Sub)(d:D G) {x:(tuples V).El ⊤}
  (hx:(cols U d).contains x) (i:D G):U.contains (x.eval i):=by
 rw [cols,Sub.mem_pi (lF fun _ _ _=>(lA V).plot) (co32 U d)] at hx
 specialize hx i
 split at hx
 ·exact hx
 ·rw [Sub.mem_bot] at hx
  simp [hx]
lemma cols_step (U:V.Sub) {d d':D G}(h:Step d d'):
  cols U d'⊓(coord V d).ker=cols U d:=by
 apply Sub.ext
 intro x
 rw [Sub.mem_inf,Hom.mem_ker,coord,Hom.eval_apply]
 have av:Lg (fun _:D G=>V):=lF fun _ _ _=>(lA _).plot
 rw [cols,cols,Sub.mem_pi av (co32 U d'),Sub.mem_pi av (co32 U d)]
 constructor
 ·rintro ⟨hx,h0⟩ i
  by_cases e:i=d
  ·simp [e,h0]
  ·simpa only [h.change e] using hx i
 ·intro hx
  have h0:x.eval d=0:=by simpa using hx d
  refine ⟨fun i=> ?_,h0⟩
  by_cases e:i=d
  ·simp [e,h0]
  ·simpa only [h.change e] using hx i
lemma cols_dim (U:V.Sub)(d:D G):
  (cols U d).dim=pos d*U.dim:=by
 refine linear (fun i=>(cols U i).dim) U.dim ?_ ?_ d (lF fun _ _ h=>
  ((Sub.legal_dim (C:=C)).a (lA (tuples V))).map
   ((((legal_cols (C:=C)).a (lA V)).a (lA U)).m h))
 ·simp [cols,not_first,Sub.pi_bot]
 ·intro a b h
  have eq:(coord V a).image (cols U b)=U:=by
   rw [cols,coord,Hom.image_eval_pi (lF fun _ _ _=>(lA V).plot) (co32 U b),ite_eq_left h.before]
  have dim:=(coord V a).dim_inf_ker_add_image (cols U b)
  rw [cols_step U h,eq] at dim
  exact dim.symm
def constraints (B:D G->V.Sub) (k:D G):V.Sub:=
 HX.Obj.Sub.meet (fun i=>if ix i < ix k then B i else ⊤)
lemma legal_constraints:Lg (@constraints G _ C):=by
 refine lF fun _ _ v=>pF fun _ r _ h=>pF fun _ t _ y=> ?_
 have x:=(v.r r).r t
 have d:Lg (D G):=lA _
 have m:Lg (inferInstance:G.Small (D G)):=lA _
 refine ((((Sub.legal_meet (C:=C)).a d).a m).m x).a ?_
 refine pF fun _ u _ i=>plot_ite ?_ (((h.r t).r u).a i) ((Sub.legal_top (C:=C)).m (x.r u))
 exact legal_truth.m (Lift.plot_map₂ (· < ·) ((ix32 G).m i) ((ix32 G).m (y.r u)))
private lemma cs32 {B:D G->V.Sub}(h:Lg B)(d:D G):
  Lg (fun i=>if ix i < ix d then B i else ⊤):=by
 refine lF fun _ _ i=>plot_ite ?_ (h.m i) (lA _).plot
 exact legal_truth.m (Lift.plot_map₂ (· < ·) ((ix32 G).m i) (lA (ix d)).plot)
lemma constraints_first (B:D G->V.Sub):
  constraints B (first G)=⊤:=by simp [constraints,not_first]
lemma constraints_congr (k:D G) {B B':D G->V.Sub}
  (h: ∀i,i≠k->B i=B' i):
  constraints B k=constraints B' k:=by
 unfold constraints
 apply congrArg Sub.meet
 funext i
 by_cases e:i=k
 ·simp [e]
 ·rw [h i e]
lemma constraints_step (B:D G->V.Sub) {k k':D G}(s:Step k k')
  (hB:Lg B:=by solve_by_elim[lA,k3]):
  constraints B k'=constraints B k⊓B k:=by
 apply Sub.ext
 intro x
 rw [Sub.mem_inf,constraints,constraints,Sub.mem_meet (cs32 hB k'),Sub.mem_meet (cs32 hB k)]
 constructor
 ·intro h
  refine ⟨fun i=> ?_,by simpa [s.before] using h k⟩
  by_cases e:i=k
  ·simp [e]
  ·simpa only [s.change e] using h i
 ·rintro ⟨h,hk⟩ i
  by_cases e:i=k
  ·simpa [e,s.before] using hk
  ·simpa only [s.change e] using h i
section
variable (A:I->V.Sub)(U:V.Sub)
def K (d k:D G) (h:Hist G I):(tuples V).Sub:=
 cols U d⊓constraints (fun j=>(check V (row h j)).preimage (A (draw h j))) k
def response (d k:D G) (h:Hist G I):V.Sub:=
 (check V (row h k)).image (K A U d k h)
def residual (d k:D G) (h:Hist G I):(tuples V).Sub:=
 K A U d k h⊓(check V (row h k)).ker
end
private lemma arr32:Lg (fun (A B:NSA.Obj.{0})=>Arr A B):=by
 refine lF fun _ _ a=>pF fun _ r _ b=> ?_
 unfold Arr
 apply Prog.plot_readType
 apply pU _ _ _ b
 apply pU _ _ _ (a.r r)
 exact (lA _).plot
private lemma row32:Lg (@row G):=by
 refine lF fun _ _ i=>pF fun _ r _ h=>pF fun _ u _ j=> ?_
 have d:Lg (D G):=lA _
 have a:Lg (Arr (D G) (Row G)):=(arr32.a d).a (lA _)
 have k:=((ifst32.a a).m ((arr32.a d).m (i.r r))).a h
 exact (((legal_ieval.a d).m (lA (Row G)).plot).a (k.r u)).a j
private lemma draw32:Lg (@draw G):=by
 refine lF fun _ _ i=>pF fun _ r _ h=>pF fun _ u _ j=> ?_
 have d:Lg (D G):=lA _
 have a:Lg (Arr (D G) (Row G)):=(arr32.a d).a (lA _)
 have k:=((isnd32.a a).m ((arr32.a d).m (i.r r))).a h
 exact (((legal_ieval.a d).m ((i.r r).r u)).a (k.r u)).a j
private lemma tp32:Lg (@tuples G _ C):=by
 have d:Lg (D G):=lA _
 have m:Lg (inferInstance:G.Small (D G)):=lA _
 exact lF fun _ _ v=>(((HX.Obj.legal_pi (C:=C)).a d).a m).map
  (pF fun _ r _ _=>v.r r)
private lemma block32:Lg (fun (I:NSA.Obj.{0})(V:C.Obj)(A:I->V.Sub)
  (h:Hist G I) (j:D G)=>(check V (row h j)).preimage (A (draw h j))):=by
 refine lF fun _ _ i=>pF fun _ r _ v=>pF fun _ u _ a=>
  pF fun _ w _ h=>pF fun _ y _ j=> ?_
 have b:=(((i.r r).r u).r w).r y
 have x:=((v.r u).r w).r y
 have c:=(h.r y)
 have f:=((legal_check (C:=C)).m x).a (((row32 (G:=G)).m b).a c |>.a j)
 exact ((((Hom.legal_preimage (C:=C)).m ((tp32 (C:=C)).m x)).a x).a f).a
  (((a.r w).r y).a ((((draw32 (G:=G)).m b).a c).a j))
lemma legal_K:Lg (@K G _ C):=by
 refine lF fun _ _ i=>pF fun _ r _ v=>pF fun _ u _ a=>
  pF fun _ w _ p=>pF fun _ l _ d=>pF fun _ y _ k=>
  pF fun _ z _ h=> ?_
 have b:=(((((i.r r).r u).r w).r l).r y).r z
 have x:=((((v.r u).r w).r l).r y).r z
 have c:=(((a.r w).r l).r y).r z
 have q:=((p.r l).r y).r z
 have j:=(d.r y).r z
 have t:=(tp32 (C:=C)).m x
 have m:=(((legal_cols (C:=C)).m x).a q).a j
 have g:=((((block32 (C:=C)).m b).a x).a c).a h
 exact (((Sub.legal_inf (C:=C)).m t).a m).a
  ((((legal_constraints (C:=C)).m t).a g).a (k.r z))
lemma legal_response:Lg (@response G _ C):=by
 refine lF fun _ _ i=>pF fun _ r _ v=>pF fun _ u _ a=>
  pF fun _ w _ p=>pF fun _ l _ d=>pF fun _ y _ k=>
  pF fun _ z _ h=> ?_
 have b:=(((((i.r r).r u).r w).r l).r y).r z
 have x:=((((v.r u).r w).r l).r y).r z
 have c:=(((a.r w).r l).r y).r z
 have q:=((p.r l).r y).r z
 have j:=(d.r y).r z
 have t:=(tp32 (C:=C)).m x
 have m:=(((((((legal_K (C:=C)).m b).a x).a c).a q).a j).a (k.r z)).a h
 have f:=((legal_check (C:=C)).m x).a (((row32 (G:=G)).m b).a h |>.a (k.r z))
 exact ((((Hom.legal_image (C:=C)).m t).a x).a f).a m
lemma legal_residual:Lg (@residual G _ C):=by
 refine lF fun _ _ i=>pF fun _ r _ v=>pF fun _ u _ a=>
  pF fun _ w _ p=>pF fun _ l _ d=>pF fun _ y _ k=>
  pF fun _ z _ h=> ?_
 have b:=(((((i.r r).r u).r w).r l).r y).r z
 have x:=((((v.r u).r w).r l).r y).r z
 have c:=(((a.r w).r l).r y).r z
 have q:=((p.r l).r y).r z
 have j:=(d.r y).r z
 have t:=(tp32 (C:=C)).m x
 have m:=(((((((legal_K (C:=C)).m b).a x).a c).a q).a j).a (k.r z)).a h
 have f:=((legal_check (C:=C)).m x).a (((row32 (G:=G)).m b).a h |>.a (k.r z))
 exact (((Sub.legal_inf (C:=C)).m t).a m).a ((((Hom.legal_ker (C:=C)).m t).a x).a f)
variable (A:I->V.Sub)(U:V.Sub)
lemma K_init (d:D G) (h:Hist G I):K A U d (first G) h=cols U d:=by
 rw [K,constraints_first,inf_top_eq]
lemma K_mono {U U':V.Sub}(hU:U<=U')(d k:D G)(h:Hist G I):
  K A U d k h<=K A U' d k h:=
 inf_le_inf (cols_mono hU d) le_rfl
lemma response_le (d k:D G) (h:Hist G I):response A U d k h<=U:=by
 rw [Sub.le_iff]
 intro y hy
 obtain ⟨x,hx,rfl⟩:= Hom.mem_image.mp hy
 exact check_mem _ _ _ (cols_mem U d (Sub.mem_inf.mp hx).1)
lemma residual_dim (d k:D G)(h:Hist G I):
  (residual A U d k h).dim+(response A U d k h).dim=(K A U d k h).dim:=
 (check V (row h k)).dim_inf_ker_add_image _
lemma response_write (d k:D G)(h:Hist G I)(i:I):
  response A U d k (write k h i)=response A U d k h:=by
 unfold response K
 rw [row_write]
 refine congrArg _ (congrArg (cols U d ⊓ ·) (constraints_congr _ (fun j hj=> ?_)))
 rw [row_write,draw_write_other _ _ hj]
lemma K_flipBit (d k t:D G)(h:Hist G I):
  K A U d k (flipBit t k h)=K A U d k h:=by
 refine congrArg (cols U d ⊓ ·) (constraints_congr _ (fun j hj=> ?_))
 rw [row_flipBit_other _ _ hj,draw_flipBit]
lemma K_col {d d':D G}(s:Step d d')(k:D G)(h:Hist G I):
  K A U d' k h⊓(coord V d).ker=K A U d k h:=by
 rw [K,inf_right_comm,cols_step U s]
 rfl
lemma row_eq (d:D G) {k k':D G}(s:Step k k')(h:Hist G I)
  (hA:Lg A):
  (K A U d k h).dim-(K A U d k' h).dim =
   (response A U d k h).leak (A (draw h k)):=by
 have e:K A U d k' h=K A U d k h⊓(check V (row h k)).preimage (A (draw h k)):=by
  have b:=((((block32 (C:=C)).a (lA I)).a (lA V)).a hA).a (lA h)
  rw [K,constraints_step _ s b,← inf_assoc]
  rfl
 rw [e,response,Hom.leak_image]
 rfl
lemma col_ineq {d d':D G}(s:Step d d')(k:D G)(h:Hist G I):
  (residual A U d' k h).dim +
   (residual A U d' k (flipBit d k h)).dim <=
  (K A U d' k h).dim+(residual A U d k h).dim:=by
 rw [add_comm (K A U d' k h).dim, ← Sub.dim_inf_add_sup]
 unfold residual
 rw [K_flipBit,row_flipBit]
 refine add_le_add (Sub.dim_mono ?_) (Sub.dim_mono (sup_le inf_le_left inf_le_left))
 refine le_inf ?_ (le_trans inf_le_left inf_le_right)
 rw [← K_col A U s]
 exact le_inf (le_trans inf_le_left inf_le_left)
  ((inf_le_inf inf_le_right inf_le_right).trans (check_toggle_ker _ _ _))
end SQ.HP
end
-- Unit OAI.NumberTheory.RankCircuits.Tally.ValBounds
section
namespace Tally.Val
open Growth NSA
open Summator (Valid mass)
variable {G:Scale}{ι:Sort*}
def vale (s:(Hy ℝ)) (x y:G.R):Prop:=l3 (s) (x.val) (y.val)
def vaeq (s:(Hy ℝ)) (x y:G.R):Prop:=e3 (s) (x.val) (y.val)
def vgrow (s k:(Hy ℝ)) (x _:G.R):Prop:=gR (s) (x.val) (k)
def vtiny (s:(Hy ℝ)) (x _:G.R):Prop:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (s) (x.val) (1)
variable (S:(ι->G.R)->G.R) [Summator S]
class SmallMass (S:(ι->G.R)->G.R) [Summator S]
  (s:(Hy ℝ)) (m:G.R) (side:outParam Prop):Prop where
 elim:side->m=mass S->gR (s) ((mass S).val) (1)
instance (priority:=low) (s:(Hy ℝ)) (m:G.R):
  SmallMass S s m (gR (s) (m.val) (1)):=
 ⟨fun h e=>e ▸ h⟩
instance (s:(Hy ℝ)):SmallMass S s 1 True where
 elim _ h:=by rw [← h];exact ⟨0,by simp⟩
instance (m:G.R):SmallMass S G.v m True where
 elim _ _:=(mass S).mod
instance (s:Scale)(m:G.R) {I:Obj}(μ:HMeasure I) [HMeasure.SlimSupport μ]
  [G.ModMass μ][s.ModMass μ] :
  SmallMass (reval μ) s.v m True where
 elim _ _:=by
  change gR (s.v) ((G.res (HMeasure.mass μ)).val) (1)
  exact mass32 (G.mod_mass μ) (s.mod_mass μ) (Scale.res_approx (G.mod_mass μ))
variable (s:(Hy ℝ))(full:Bool)
variable {Q:(ι->Prop)->Prop}[t:Attains S full Q]
variable {m}[d:Display S m]{side}[h:SmallMass S s m side]
include t d h
set_option maxHeartbeats 500000 in
lemma vale_of {f g}(hf:Valid S f)(hg:Valid S g)(b:side)
  {p}(hp:Q p) (pt: ∀i,p i->vale s (f i) (g i)):
  vale s (S f) (S g):=by
 rcases Attains.diff S full hp hf hg with e | ⟨pos,i,hi,e⟩
 ·rw [sub_eq_zero.mp e.2]
  exact le31 le_rfl
 ·have u:=vl32.mpr e
  simp only [Scale.R.val_sub,Scale.R.val_mul] at u
  have q:=Scale.R.val_lt.mpr pos
  rw [Scale.R.val_zero] at q
  exact sumBound32 q u
   (h.elim b d.eq_mass) (pt i hi)
instance:Ascend S (vale s) full where
 Side:=side
 Along:=Q
 surely:=t.sure
 lift b {_ _} hf hg hp:=vale_of S s full hf hg b hp fun _ hi=>hi
instance:Ascend S (vaeq s) full where
 Side:=side
 Along:=Q
 surely:=t.sure
 lift b {_ _} hf hg hp:=
  AlmostLE.antisymm
   (vale_of S s full hf hg b hp fun _ hi=>AlmostEq.le hi)
   (vale_of S s full hg hf b hp fun _ hi=>(AlmostEq.symm hi).le)
instance:Ascend S (vtiny s) full where
 Side:=side
 Along:=Q
 surely:=t.sure
 lift b {f _} hf _ hp:=by
  have cert:=Sums.zero S
  have v: ∀i,vtiny s (f i) 0->vaeq s (f i) 0:=by
   intro i e
   unfold vaeq e3
   rw [Scale.R.val_zero,sub_zero]
   exact e
  have a:=vale_of S s full hf cert.valid b hp (fun i hi=>AlmostEq.le (v i hi))
  have c:=vale_of S s full cert.valid hf b hp (fun i hi=>AlmostEq.le (AlmostEq.symm (v i hi)))
  rw [cert.eq] at a c
  have e:=close31 (g:=s) (x:=(S f).val) (y:=0) a c
  change Much s ((S f).val-0) 1 at e
  rw [sub_zero] at e
  exact e
set_option maxHeartbeats 500000 in
instance (k:(Hy ℝ)):Ascend S (vgrow s k) full where
 Side:=side
 Along:=Q
 surely:=t.sure
 lift b {f _} hf _ hp:=by
  rcases t.bound hp hf with e | ⟨pos,i,hi,ub⟩
  ·rw [e.2]
   exact Growth.Grow.zero _
  have neg:=Sums.neg S (Sums.self S f hf)
  rcases t.bound hp neg.valid with e | ⟨_,j,hj,lb⟩
  ·exact (pos.ne' e.1).elim
  rw [neg.eq] at lb
  have u:=vl32.mpr ub
  have l:=vl32.mpr lb
  simp only [Pi.neg_apply,Scale.R.val_mul,Scale.R.val_neg] at u l
  exact sumGrow32 (h.elim b d.eq_mass) u l hi hj
end Tally.Val
end
-- Unit OAI.NumberTheory.RankCircuits.Tally.Val
-- Unit OAI.NumberTheory.RankCircuits.SQ.Correction.Data
section
namespace SQ
open Growth NSA Tally HX
open scoped Classical
open Square Square.Curve
open HX.Obj
open scoped HX.Sizes
variable {G:Scale}
structure Correction (t:Roof G) where
 remote:HFinset hPrimes
 subset:remote ⊆ t.pays
 samples:NSA.Obj.{0}
 [finite:HFinite samples]
 [nonempty:Nonempty samples]
 [test:Testable samples]
 [hist:Testable (HP.Hist G samples)]
 c:G.R
 nn:0<=c
 le_one:c<=1
abbrev spaceOf (α:Sort*) {S:Space}[Law α S]:Space:=S
namespace Correction
instance {t:Roof G}(q:Correction t):HFinite q.samples:=q.finite
instance {t:Roof G}(q:Correction t):Nonempty q.samples:=q.nonempty
instance {t:Roof G}(q:Correction t):Testable q.samples:=q.test
instance {t:Roof G}(q:Correction t):Testable (HP.Hist G q.samples):=q.hist
variable {t:Roof G}(q:Correction t)
abbrev roof:Roof G where
 h:=t.h
 r:=t.r
 gaps:=t.gaps
 bar:=t.bar
 bar_bounds:=t.bar_bounds
 primes:=t.primes
 pays:=t.pays \ q.remote
 only hp:=t.only (HFinset.mem_sdiff.mp hp).1
instance:t.r.Light q.remote:=Scale.light_of_subset q.subset
instance:G.Light q.remote:=Scale.light_of_subset q.subset
def Idx:NSA.Obj.{0}:=ISub (HFinset.pred q.remote)
instance:t.r.Small q.Idx:=Scale.light_small _ _
instance:G.Small q.Idx:=Scale.light_small _ _
instance:HFinite q.Idx:=G.small_hFinite _
private lemma iv32 {A:NSA.Obj.{0}}(p:IPred A):Lg (fun i:ISub p=>ival i):=by
 refine lF fun _ _ h=>?_
 unfold ival
 apply NSA.Transfer.Prog.plot_read
 apply NSA.Transfer.Prog.plot_push _ _ _ h
 exact (lA _).plot
def prime (i:q.Idx):HPrime:=ival i
private lemma ip32:Lg q.prime:=iv32 _
lemma in_remote (i:q.Idx):q.prime i∈q.remote:=
 HFinset.mem_pred.mp (ival_mem i)
lemma pays (i:q.Idx):q.prime i∈t.pays:=q.subset (q.in_remote i)
lemma mem (i:q.Idx):q.prime i∈t.primes:=t.only (q.pays i)
structure Port (q:Correction t) {κH:HX.Sig G}(H:HX G κH) where
 atPrime:q.Idx->H.Obj
 legal₀:Lg atPrime
 mod_at: ∀i,t.r.Mod (atPrime i).dim
variable {κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{q}
namespace Port
instance:Law (q.Port H) (spaceOf (q.Idx->H.Obj)):=Law.pull atPrime
instance:AllLegal (q.Port H):=⟨fun P=>P.legal₀⟩
lemma legal_atPrime:Lg (@atPrime G t q _ H):=
 lF fun _ _ h=>h
lemma legal_mk:Lg (@mk G t q _ H):=
 lF fun _ _ hx=>
 pF fun _ B _ he=>
 pF fun _ D _ hm=>
  ((hx.r B).r D)
variable {W:Curve C H t}
variable (P:q.Port H)
abbrev total:H.Obj:=HX.Obj.pi (fun i=>P.atPrime i)
lemma mod_total:t.r.Mod P.total.dim:=by
 unfold total;rw [dim_pi P.atPrime P.legal₀]
 exact budget_sum (f:=fun i=>(P.atPrime i).dim) P.mod_at
  (c3 (HX.Obj.legal_dim (C:=H)) P.legal₀)
abbrev Sensor (X':HPrime->H.Obj):= ∀i,HX.Hom (X' (q.prime i)) (P.atPrime i)
variable {X:C.Obj}{X':HPrime->H.Obj}
def peek (a:W.Bundle X X') (n:P.Sensor X') (U:X.Sub) (i:q.Idx):=
 (n i).image (a.red (q.prime i) U)
def read (a:W.Bundle X X') (n:P.Sensor X') (U:X.Sub):P.total.Sub:=
 Sub.pi (P.peek a n U)
lemma legal_peek:Lg (@peek G t q _ C _ H W):=by
 refine lF fun _ _ b=>pF fun _ B _ x=>pF fun _ D _ y=>
  pF fun _ E _ a=>pF fun _ F _ n=>pF fun _ L _ u=>
  pF fun _ M _ i=>?_
 have b:=(((((b.r B).r D).r E).r F).r L).r M
 have x:=((((x.r D).r E).r F).r L).r M
 have y:=(((y.r E).r F).r L).r M
 have a:=((a.r F).r L).r M
 have n:=(n.r L).r M
 have u:=u.r M
 have j:=(ip32 q).m i
 have e:=(((Bundle.legal_red (W:=W)).m x).a y).a a
 have d:=(legal_atPrime (H:=H) (q:=q)).m b
 exact ((((Hom.legal_image (C:=H)).m (y.a j)).a (d.a i)).a (n.a i)).a ((e.a j).a u)
lemma legal_read:Lg (@read G t q _ C _ H W):=by
 refine lF fun _ _ b=>pF fun _ B _ x=>pF fun _ D _ y=>
  pF fun _ E _ a=>pF fun _ F _ n=>pF fun _ L _ u=>?_
 have b:=((((b.r B).r D).r E).r F).r L
 have x:=(((x.r D).r E).r F).r L
 have y:=((y.r E).r F).r L
 have a:=(a.r F).r L
 have n:=n.r L
 have d:=(legal_atPrime (H:=H) (q:=q)).m b
 refine ((((Sub.legal_pi (C:=H)).a (lA q.Idx)).a (lA (inferInstance:G.Small q.Idx))).m d).a ?_
 exact ((((((legal_peek (q:=q) (W:=W)).m b).a x).a y).a a).a n).a u
end Port
variable {W:Curve C H t}
structure Label (q:Correction t)(W:Curve C H t)(X:C.Obj)(X':HPrime->H.Obj) where
 raw:W.Bundle X X'
 port:q.Port H
 sensor:q.samples->port.Sensor X'
 sensorsLegal:Lg sensor
abbrev labelSpace (q:Correction t) (W:Curve C H t):Space.{2}:=
 W.space.prod ((spaceOf (q.Port H)).prod
  ((spaceOf q.samples).hom ((spaceOf q.Idx).hom H.zoneSpace)))
namespace Label
variable {X:C.Obj}{X':HPrime->H.Obj}
instance:Law (q.Label W X X') (q.labelSpace W) where
 code a:=(Law.code a.raw,Law.code a.port,Law.code a.sensor)
instance:AllLegal (q.Label W X X') where
 legal_all a I:=⟨lA a.raw I,lA a.port I,a.sensorsLegal I⟩
lemma legal_raw:Lg (@raw G t _ C _ H q W):=
 lF fun _ _ hV=>
 pF fun _ B _ hV'=>
 pF fun _ D _ ha=>
  ha.1
lemma legal_port:Lg (@port G t _ C _ H q W):=
 lF fun _ _ hV=>
 pF fun _ B _ hV'=>
 pF fun _ D _ ha=>
  ha.2.1
lemma legal_sensor:Lg (@sensor G t _ C _ H q W):=
 lF fun _ _ hV=>
 pF fun _ B _ hV'=>
 pF fun _ D _ ha=>
  ha.2.2
lemma legal_mk:Lg (@mk G t _ C _ H q W):=
 lF fun _ _ hV=>
 pF fun _ B _ hV'=>
 pF fun _ D _ ha=>
 pF fun _ E _ hp=>
 pF fun _ F _ hn=>
 pF fun _ L _ he=>
  ⟨(((ha.r E).r F).r L),((hp.r F).r L),(hn.r L)⟩
lemma legal_hot (a:q.Label W X X'):Lg X':=a.raw.legal_hot
def reading (a:q.Label W X X') (U:X.Sub) (s:q.samples):a.port.total.Sub:=
 a.port.read a.raw (a.sensor s) U
lemma legal_reading:Lg (@reading G t q _ C _ H W):=by
 refine lF fun _ _ x=>pF fun _ B _ y=>pF fun _ D _ a=>
  pF fun _ E _ u=>pF fun _ F _ k=>?_
 have x:=(((x.r B).r D).r E).r F
 have y:=((y.r D).r E).r F
 have a:=(a.r E).r F
 have u:=u.r F
 exact ((((((Port.legal_read (q:=q) (W:=W)).m a.2.1).a x).a y).a a.1).a (((((legal_sensor (W:=W) (q:=q)).m x).a y).a a).a k)).a u
lemma legal_reading_at (a:q.Label W X X')(U:X.Sub):
  Lg (a.reading U):=
 ((((legal_reading (q:=q) (W:=W)).a (lA X)).a a.legal_hot).a (lA a)).a (lA U)
end Label
end Correction
end SQ
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Correction.Carry
section
namespace SQ.Correction
open Growth NSA Tally HX
open scoped Classical
open Square Square.Curve
open HX.Obj
open scoped HX.Sizes
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{W:Curve C H t}{q:Correction t}
variable {X Y Z:C.Obj}{X' Y' Z':HPrime->H.Obj}
abbrev Port.Map (P Q:q.Port H):= ∀i,HX.Hom (P.atPrime i) (Q.atPrime i)
variable {P Q R:q.Port H}
structure Carries (a:W.Bundle X X')(n:P.Sensor X')
  (b:W.Bundle Y Y') (m:Q.Sensor Y') (f:HX.Hom X Y) (g:P.Map Q):Prop where
 compat (i:q.Idx): ∃ f',a.Spec b (q.prime i) f f' ∧
  (g i).comp (n i)=(m i).comp f'
 legal:Legal g:=by solve_by_elim[lA,k3]
 legal_left:Lg n:=by solve_by_elim[lA,k3]
 legal_right:Lg m:=by solve_by_elim[lA,k3]
variable {a:W.Bundle X X'}{b:W.Bundle Y Y'}{c:W.Bundle Z Z'}
 {n:P.Sensor X'}{m:Q.Sensor Y'}{l:R.Sensor Z'}
 {f:HX.Hom X Y}{g:P.Map Q}{f₂:HX.Hom Y Z}{g₂:Q.Map R}
variable (q)
def credit (a:W.Bundle X X')(b:W.Bundle Y Y')
  (f:HX.Hom X Y) (U:X.Sub) (V:Y.Sub):G.R:=
 Scale.sum fun i:q.Idx=>a.refund b f U V (q.prime i)
lemma legal_credit:Lg (@credit G _ C _ H t W q):=by
 refine lF fun _ _ x=>pF fun _ B _ y=>pF fun _ D _ l=>
  pF fun _ E _ d=>pF fun _ F _ a=>pF fun _ L _ b=>
  pF fun _ M _ f=>pF fun _ N _ u=>pF fun _ R _ v=>?_
 have x:=(((((((x.r B).r D).r E).r F).r L).r M).r N).r R
 have y:=((((((y.r D).r E).r F).r L).r M).r N).r R
 have l:=(((((l.r E).r F).r L).r M).r N).r R
 have d:=((((d.r F).r L).r M).r N).r R
 have a:=(((a.r L).r M).r N).r R
 have b:=((b.r M).r N).r R
 have f:=(f.r N).r R
 have u:=u.r R
 have e:=(((((((((Bundle.legal_refund (W:=W)).m x).a y).a l).a d).a a).a b).a f).a u).a v
 refine (((Scale.legal_sum (G:=G)).a (lA q.Idx)).a (lA (inferInstance:G.Small q.Idx))).m ?_
 exact pF fun _ r _ i=>(e.r r).a ((ip32 q).m i)
lemma prime_inj:Function.Injective q.prime:=fun _ _=>ival_inj
lemma exists_prime {p:HPrime}(hp:p∈q.remote): ∃ i,q.prime i=p:=
 ⟨isub p (HFinset.mem_pred.mpr hp),ival_isub ..⟩
lemma sum_remote {r:HPrime->G.R}(hr:Lg r):
  Scale.sum (fun i:q.Idx=>r (q.prime i))=Scale.sumOn q.remote r:=by
 refine Scale.sumOn_bij q.prime (iv32 _) (fun i _=>q.in_remote i)
  (fun _ _ _ _ h=>q.prime_inj h) ?_ hr (fun _ _=>rfl)
 intro p hp
 obtain ⟨i,h⟩:= q.exists_prime hp
 exact ⟨i,by simp,h⟩
lemma credit_add (a:W.Bundle X X')(b:W.Bundle Y Y')
  (f:HX.Hom X Y) (U:X.Sub) (V:Y.Sub):
  Scale.sumOn q.roof.pays (a.refund b f U V)+q.credit a b f U V=a.rebate b f U V:=by
 rw [credit,sum_remote _ (a.legal_refund_p b f U V)]
 exact Scale.sumOn_sdiff (f:=a.refund b f U V) (a.legal_refund_p b f U V) q.subset
lemma credit_le (a:W.Bundle X X')(b:W.Bundle Y Y')
  (f:HX.Hom X Y) (U:X.Sub) (V:Y.Sub):
  q.credit a b f U V<=a.rebate b f U V:=by
 rw [← q.credit_add]
 exact le_add_of_nonneg_left (Scale.sumOn_nonneg (f:=a.refund b f U V) _ (a.legal_refund_p b f U V)
  fun p _=>a.refund_nonneg b f U V p)
variable {q}[W.Sound]
namespace Port
variable (P)(a:W.Bundle X X')(n:P.Sensor X')
lemma peek_bot (i:q.Idx):P.peek a n ⊥ i=⊥:=by
 rw [peek,a.red_bot (q.mem i),Hom.image_bot]
lemma peek_mono (i:q.Idx) {U U':X.Sub}(h:U<=U'):P.peek a n U i<=P.peek a n U' i:=
 (n i).image_mono (a.red_mono (q.mem i) h)
lemma peek_leak (U U':X.Sub)(i:q.Idx):
  (P.peek a n U i).leak (P.peek a n U' i)<=G.res t.bar*U.leak U':=
 ((n i).leak_image_le _ _).trans (a.red_leak (q.mem i) U U')
lemma read_bot:P.read a n ⊥=⊥:=by
 rw [read,show P.peek a n ⊥=fun _=> ⊥ from funext (P.peek_bot a n),Sub.pi_bot]
omit [W.Sound] in
private lemma pk32 (U:X.Sub)(hn:Lg n):Lg (P.peek a n U):=
 ((((((legal_peek (q:=q) (W:=W)).a (lA P)).a (lA X)).a a.legal_hot).a (lA a)).a hn).a (lA U)
lemma read_mono (hn:Lg n:=by solve_by_elim[lA,k3]):Monotone (P.read a n):=by
 exact fun _ _ h=>Sub.pi_mono (fun i=>P.peek_mono a n i h) P.legal₀ (P.pk32 a n _ hn)
lemma read_leak (U U':X.Sub)(hn:Lg n:=by solve_by_elim[lA,k3]):
  (P.read a n U).leak (P.read a n U') <=
   Scale.sum (fun _:q.Idx=>G.res t.bar*U.leak U'):=by
 have l:=P.pk32 a n U hn
 have r:=P.pk32 a n U' hn
 rw [read,read,Sub.leak_pi _ _ P.legal₀ l r]
 exact Scale.sum_mono (lF fun _ _ j=>(((Sub.legal_leak (C:=H)).m (P.legal₀.m j)).a (l.m j)).a (r.m j))
  (k3 (lA _)) (P.peek_leak a n U U')
end Port
namespace Carries
lemma id (a:W.Bundle X X') (n:P.Sensor X')(hn:Lg n:=by solve_by_elim[lA,k3]):
  Carries a n a n (Hom.id _) (fun _=>Hom.id _) where
 compat i:=⟨_,a.spec_id (q.mem i),by simp⟩
 legal:=c3 (Hom.legal_id (C:=H)) P.legal₀
 legal_left:=hn
 legal_right:=hn
lemma comp (h₂:Carries b m c l f₂ g₂)(h:Carries a n b m f g):
  Carries a n c l (f₂.comp f) (fun i=>(g₂ i).comp (g i)) where
 compat i:=by
  obtain ⟨f',s,e⟩:= h.compat i
  obtain ⟨f₂',s₂,e₂⟩:= h₂.compat i
  refine ⟨_,s₂.comp s, ?_⟩
  rw [Hom.comp_assoc,e, ← Hom.comp_assoc,e₂,Hom.comp_assoc]
 legal:=a3 (a3 (a3 (a3 (c3 (Hom.legal_comp (C:=H)) P.legal₀) Q.legal₀) R.legal₀) h₂.legal) h.legal
 legal_left:=h.legal_left
 legal_right:=h₂.legal_right
variable (h:Carries a n b m f g)(U:X.Sub)(V:Y.Sub)
include h
lemma image_peek (i:q.Idx):
  (g i).image (P.peek a n U i)<=Q.peek b m (f.image U) i:=by
 obtain ⟨f',s,e⟩:= h.compat i
 rw [Port.peek,Port.peek, ← Hom.image_comp,e,Hom.image_comp]
 exact (m i).image_mono (s.red_image U)
lemma pass_peek (i:q.Idx):
  (Q.peek b m (f.pass U V) i).leak ((g i).pass (P.peek a n U i) (Q.peek b m V i))
   <= a.refund b f U V (q.prime i):=by
 obtain ⟨f',s,e⟩:= h.compat i
 rw [s.refund_eq]
 unfold Port.peek Hom.pass
 rw [← Hom.image_comp,e,Hom.image_comp, ← Hom.image_sup]
 exact (m i).leak_image_le _ _
lemma image:(Hom.block g).image (P.read a n U)<=Q.read b m (f.image U):=by
 rw [Port.read,Hom.image_block_pi P.legal₀ Q.legal₀ h.legal (P.pk32 a n U h.legal_left)]
 exact Sub.pi_mono (h.image_peek U) Q.legal₀ (Q.pk32 b m _ h.legal_right)
lemma stop :
  P.read a n (f.stop U V)<=(Hom.block g).stop (P.read a n U) (Q.read b m V):=
 le_inf (P.read_mono a n h.legal_left (f.stop_le U V)) (Hom.image_le.mp
  ((h.image _).trans (Q.read_mono b m h.legal_right (f.image_stop U V))))
lemma pass_le :
  (Hom.block g).pass (P.read a n U) (Q.read b m V)<=Q.read b m (f.pass U V):=
 sup_le ((h.image U).trans (Q.read_mono b m h.legal_right (f.image_le_pass U V)))
  (Q.read_mono b m h.legal_right (f.le_pass U V))
omit [W.Sound] in
private lemma imp32:Lg (fun i=>(g i).image (P.peek a n U i)):=lF fun _ _ j=>
 ((((Hom.legal_image (C:=H)).m (P.legal₀.m j)).a (Q.legal₀.m j)).a (h.legal.m j)).a ((P.pk32 a n U h.legal_left).m j)
omit [W.Sound] in
private lemma pp32:Lg (fun i=>(g i).pass (P.peek a n U i) (Q.peek b m V i)):=lF fun _ _ j=>
 (((Sub.legal_sup (C:=H)).m (Q.legal₀.m j)).a ((h.imp32 U).m j)).a ((Q.pk32 b m V h.legal_right).m j)
omit [W.Sound] in
lemma pass_eq :
  (Q.read b m (f.pass U V)).leak ((Hom.block g).pass (P.read a n U) (Q.read b m V)) =
   Scale.sum (fun i=>(Q.peek b m (f.pass U V) i).leak
    ((g i).pass (P.peek a n U i) (Q.peek b m V i))):=by
 rw [← Sub.leak_pi _ _ Q.legal₀ (Q.pk32 b m _ h.legal_right) (h.pp32 U V)]
 unfold Hom.pass Port.read
 rw [Hom.image_block_pi P.legal₀ Q.legal₀ h.legal (P.pk32 a n U h.legal_left),
  Sub.pi_sup Q.legal₀ (h.imp32 U) (Q.pk32 b m V h.legal_right)]
lemma pass :
  (Q.read b m (f.pass U V)).leak ((Hom.block g).pass (P.read a n U) (Q.read b m V))
   <= q.credit a b f U V:=by
 rw [h.pass_eq,credit]
 have r:=Q.pk32 b m (f.pass U V) h.legal_right
 exact Scale.sum_mono (lF fun _ _ j=>(((Sub.legal_leak (C:=H)).m (Q.legal₀.m j)).a (r.m j)).a ((h.pp32 U V).m j))
  (c3 (a.legal_refund_p b f U V) (ip32 q)) (h.pass_peek U V)
lemma leak_image :
  (Q.read b m (f.image U)).leak ((Hom.block g).image (P.read a n U))
   <= q.credit a b f U ⊥:=by
 simpa only [Hom.pass,Port.read_bot,sup_bot_eq] using h.pass U ⊥
lemma grade (M:P.total.Sub)(N:Q.total.Sub):
  (P.read a n (f.stop U V)).leak ((Hom.block g).stop M N)
  +(Q.read b m (f.pass U V)).leak ((Hom.block g).pass M N)
  <= (P.read a n U).leak M+(Q.read b m V).leak N+q.credit a b f U V:=by
 linarith only [Sub.leak_mono_left (h.stop U V) ((Hom.block g).stop M N),h.pass U V,
  (Q.read b m (f.pass U V)).leak_triangle
   ((Hom.block g).pass (P.read a n U) (Q.read b m V)) ((Hom.block g).pass M N),
  (Hom.block g).leak_stop_pass (P.read a n U) M (Q.read b m V) N]
end Carries
end SQ.Correction
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.HP
section
namespace SQ.HP
open Growth NSA Tally HX
open scoped Classical
open HX.Obj
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{I:NSA.Obj.{0}}{V:C.Obj}
def Token (G:Scale) (I:NSA.Obj.{0}):NSA.Obj.{0}:=
 NSA.ProdObj (fixed Bool) (NSA.ProdObj (fixed Bool) (NSA.ProdObj (D G) (NSA.ProdObj (D G) (Hist G I))))
local instance __u12_prod_ne {A B:NSA.Obj.{0}}[Nonempty A][Nonempty B]:Nonempty ((NSA.ProdObj A B):NSA.Obj):=prod_ne
instance [Nonempty I]:Nonempty (Token G I):=by
 unfold Token;infer_instance
instance [HFinite I]:HFinite (Token G I):=by
 unfold Token;infer_instance
def mask (A:I->V.Sub) (t:Token G I):V.Sub:=
 let rest:=isnd (isnd t)
 if ifst t=std true then ⊤
 else if ifst (isnd t)=std true then ⊥
 else response A ⊤ (ifst rest) (ifst (isnd rest)) (isnd (isnd rest))
open NSA.Transfer
private lemma productObj32:Lg (fun (A B:NSA.Obj.{0})=>ProdObj A B):=by
 refine lF fun _ _ a=>pF fun _ r _ b=>?_
 unfold ProdObj
 apply Prog.plot_readType
 apply pU _ _ _ b
 apply pU _ _ _ (a.r r)
 exact (lA _).plot
lemma legal_mask:Lg (@mask G _ C):=by
 refine lF fun _ _ i=>pF fun _ r _ v=>pF fun _ l _ a=>pF fun _ z _ t=>?_
 have s:=((i.r r).r l).r z
 have x:=(v.r l).r z
 have m:=(Sub.legal_top (C:=C)).m x
 have d:Lg (D G):=lA _
 have b:Lg (fixed Bool):=lA _
 have h:=(productObj32.a (lA (Arr (D G) (Row G)))).m ((arr32.a d).m s)
 have y:=(productObj32.a d).m h
 have w:=(productObj32.a d).m y
 have f:=(productObj32.a b).m w
 have p:=((isnd32.a b).m f).a t
 have q:=((isnd32.a b).m w).a p
 have u:=((isnd32.a d).m y).a q
 have e:=legal_internal_eq.a b
 refine plot_ite ((e.m (((ifst32.a b).m f).a t)).a (lA (std true)).plot) m ?_
 refine plot_ite ((e.m (((ifst32.a b).m w).a p)).a (lA (std true)).plot)
  ((Sub.legal_bot (C:=C)).m x) ?_
 have c:=((((legal_response (C:=C)).m s).a x).a (a.r z)).a m
 exact ((c.a (((ifst32.a d).m y).a q)).a
  (((ifst32.a d).m h).a u)).a (((isnd32.a d).m h).a u)
lemma has_top [Nonempty I] (A:I->V.Sub): ∃ t,mask A t=⊤:=by
 exact ⟨ipair (std true) Classical.ofNonempty,by simp [mask]⟩
lemma has_bot [Nonempty I] (A:I->V.Sub): ∃ t,mask A t=⊥:=by
 exact ⟨ipair (std false) (ipair (std true) Classical.ofNonempty),by simp [mask]⟩
lemma has_response (A:I->V.Sub)(d k:D G)(h:Hist G I):
  ∃ t,mask A t=response A ⊤ d k h:=by
 exact ⟨ipair (std false) (ipair (std false) (ipair d (ipair k h))),by simp [mask]⟩
section
variable [HFinite I][Nonempty I]
def cost (A:I->V.Sub) (U:V.Sub):G.R:=
 avg fun i=>U.leak (A i)
def score (A:I->V.Sub) (θ:G.R) (U:V.Sub):=
 θ*U.dim-cost A U
def P (A:I->V.Sub) (U:V.Sub) (d k:D G):G.R:=
 avg fun h=>(K A U d k h).dim
def Q (A:I->V.Sub) (U:V.Sub) (d k:D G):G.R:=
 avg fun h=>(residual A U d k h).dim
end
variable [Testable I][Testable (Hist G I)]
instance:Testable (Token G I):=by
 have:Testable (D G):=Scale.Small.testable G _
 have:Testable (fixed Bool):=by infer_instance
 unfold Token;infer_instance
lemma legal_cost:Lg (@cost G _ C I):=by
 refine lF fun _ _ v=>pF fun _ a f _=>pF fun _ b n _=>
  pF fun _ d _ p=>pF fun J r _ u=>?_
 by_cases e:Nonempty J
 ·letI:HFinite I:=f (b (d (r e.some)))
  letI:Nonempty I:=n (d (r e.some))
  have w:=(((v.r a).r b).r d).r r
  refine (legal_avg (G:=G) (I:=I)).m ?_
  exact pF fun _ l _ h=>(((Sub.legal_leak (C:=C)).m (w.r l)).a
   (u.r l)).a (((p.r r).r l).a h)
 ·unfold Plot;exact Space.empty _ e _
lemma legal_score:Lg (@score G _ C I):=by
 refine lF fun _ _ v=>pF fun _ a _ f=>pF fun _ b _ n=>
  pF fun _ d _ p=>pF fun _ r _ t=>pF fun _ l _ u=>?_
 have w:=((((v.r a).r b).r d).r r).r l
 have m:=(((legal_cost (C:=C) (I:=I)).m (v.r a)).a f).r b |>.a n
 have x:=(((m.r d).a p).r r).r l
 exact (Scale.legal_sub.m ((Scale.legal_mul.m (t.r l)).a
  (((Sub.legal_dim (C:=C)).m w).a u))).a (x.a u)
private lemma pq32
  (F:∀ (V:C.Obj),(I->V.Sub)->V.Sub->D G->D G->Hist G I->(tuples V).Sub)
  (q:Lg F):Lg (fun (V:C.Obj) [HFinite I][Nonempty I] (A:I->V.Sub) (U:V.Sub)
   (d k:D G)=>avg fun h=>(F V A U d k h).dim):=by
 refine lF fun _ _ v=>pF fun _ a f _=>pF fun _ b n _=>
  pF fun _ d _ p=>pF fun _ r _ u=>pF fun _ l _ x=>pF fun J z _ y=>?_
 by_cases e:Nonempty J
 ·letI:HFinite I:=f (b (d (r (l (z e.some)))))
  letI:Nonempty I:=n (d (r (l (z e.some))))
  have w:=((v.r a).r b).r d
  have m:=((((((q.m w).a p).r r).a u).r l).a x).r z |>.a y
  have i:=(tp32 (C:=C)).m (((w.r r).r l).r z)
  refine (legal_avg (G:=G) (I:=Hist G I)).m ?_
  exact pF fun _ t _ h=>((Sub.legal_dim (C:=C)).m (i.r t)).a ((m.r t).a h)
 ·unfold Plot;exact Space.empty _ e _
lemma legal_P:Lg (@P G _ C I):=pq32 _ ((legal_K (C:=C)).a (lA I))
lemma legal_Q:Lg (@Q G _ C I):=pq32 _ ((legal_residual (C:=C)).a (lA I))
variable [HFinite I][Nonempty I]
variable (A:I->V.Sub)(U:V.Sub)
private lemma repK32 (A B:NSA.Obj.{0}) (k:A):Lg (fun (f:Arr A B) (i:B)=>chg32 f k i):=by
 refine lF fun _ _ a=>pF fun _ r _ b=>?_
 unfold chg32
 apply Prog.plot_read
 apply pU _ _ _ b
 apply pU _ _ _ (lA k).plot
 apply pU _ _ _ (a.r r)
 exact (lA _).plot
private lemma wr32 (k:D G):Lg (@write G I k):=by
 have a:Lg (Arr (D G) (Row G)):=lA _
 have b:Lg (Arr (D G) I):=lA _
 have r:=c3 (repK32 _ _ k) ((isnd32.a a).a b)
 have x:=c3 (pair32 (Arr (D G) (Row G)) (Arr (D G) I)) ((ifst32.a a).a b)
 exact lF fun _ _ h=>pF fun _ t _ i=>
  ((x.m h).r t).a (((r.m h).r t).a i)
private lemma fb32 (d k:D G):Lg (@flipBit G I d k):=by
 have a:Lg (Arr (D G) (Row G)):=lA _
 have b:Lg (Arr (D G) I):=lA _
 have u:Lg (D G):=lA _
 have r:=(f3 ((row32 (G:=G)).a (lA I))).a (lA k)
 have p:=c3 ((f3 ((legal_ieval.a u).a (lA (fixed Prop)))).a (lA d)) r
 have t:Lg (fun h:Hist G I=>toggle d (row h k)):=lF fun _ _ x=>
  ((repK32 _ (fixed Prop) d).m (r.m x)).a (legal_std_prop.m (legal_not.m (legal_truth.m (p.m x))))
 exact lF fun _ _ v=>
  ((pair32 (Arr (D G) (Row G)) (Arr (D G) I)).map
   (((repK32 _ (Row G) k).m (((ifst32.a a).a b).m v)).a (t.m v))).a
    (((isnd32.a a).a b).m v)
private lemma kd32 (hA:Lg A) (d k:D G):Lg (fun h=>((K A U d k h).dim)):=
 c3 ((Sub.legal_dim (C:=C)).a (lA (tuples V))) (((((((legal_K (C:=C)).a (lA I)).a (lA V)).a hA).a (lA U)).a (lA d)).a (lA k))
private lemma qd32 (hA:Lg A) (d k:D G):Lg (fun h=>((residual A U d k h).dim)):=
 c3 ((Sub.legal_dim (C:=C)).a (lA (tuples V))) (((((((legal_residual (C:=C)).a (lA I)).a (lA V)).a hA).a (lA U)).a (lA d)).a (lA k))
private lemma rd32 (hA:Lg A) (d k:D G):Lg (fun h=>(response A U d k h)):=
 ((((((legal_response (C:=C)).a (lA I)).a (lA V)).a hA).a (lA U)).a (lA d)).a (lA k)
private lemma cc32 (hA:Lg A):Lg (cost A):=
 ((((legal_cost (C:=C) (I:=I)).a (lA V)).a (lA (inferInstance:HFinite I))).a (lA (inferInstance:Nonempty I))).a hA
private lemma pp32 (hA:Lg A):Lg (P A U):=
 (((((legal_P (C:=C) (I:=I)).a (lA V)).a (lA (inferInstance:HFinite I))).a (lA (inferInstance:Nonempty I))).a hA).a (lA U)
private lemma qq32 (hA:Lg A):Lg (Q A U):=
 (((((legal_Q (C:=C) (I:=I)).a (lA V)).a (lA (inferInstance:HFinite I))).a (lA (inferInstance:Nonempty I))).a hA).a (lA U)
private lemma lk32 (hA:Lg A):Lg (fun i=>U.leak (A i)):=
 c3 (((Sub.legal_leak (C:=C)).a (lA V)).a (lA U)) hA
lemma P_init (hA:Lg A)(d:D G):
  P A U d (first G)=pos d*U.dim:=by
 unfold P
 simp only [K_init,cols_dim,ac32]
lemma P_col (hA:Lg A)(d d' k:D G)(s:Step d d'):
  2*Q A U d' k<=P A U d' k+Q A U d k:=by
 have he:Function.Involutive (@flipBit G I d k):=flipBit_flipBit d k
 have e:Q A U d' k +
   avg (fun h=>(residual A U d' k (flipBit d k h)).dim) <=
   P A U d' k+Q A U d k:=by
  unfold Q P
  have q:=qd32 A U hA d' k
  have f:=c3 q (fb32 d k)
  have p:=kd32 A U hA d' k
  have r:=qd32 A U hA d k
  rw [aa32 q f,aa32 p r]
  exact am32 (pl32 q f) (pl32 p r) (col_ineq A U s k)
 rw [avg_bij _ _ he.bijective (qd32 A U hA d' k) (fb32 d k)] at e
 rw [two_mul];exact e
lemma P_row (hA:Lg A)(d k k':D G)(s:Step k k'):
  P A U d k-P A U d k' =
  avg (fun h=>cost A (response A U d k h)):=by
 calc
  _=avg (fun h=>(response A U d k h).leak (A (draw h k))):=by
   unfold P
   rw [as32 (kd32 A U hA d k) (kd32 A U hA d k')]
   exact congrArg avg (funext fun h=>row_eq A U d s h hA)
  _=_:=avg_refresh (fun h=>draw h k) (write k) (draw_write k) (write_undo k)
   (fun h i=>(response A U d k h).leak (A i))
   (fun h i=>by rw [response_write]) ((f3 ((draw32 (G:=G)).a (lA I))).a (lA k))
   (wr32 k) (lF fun _ _ h=>pF fun _ l _ i=>
    ((((Sub.legal_leak (C:=C)).a (lA V)).map
     (((rd32 A U hA d k).m h).r l))).a (hA.m i))
lemma cost_mono (hA:Lg A) {U U':V.Sub}(h:U<=U'):
  cost A U<=cost A U':=by
 unfold cost
 exact am32 (lk32 A U hA) (lk32 A U' hA) fun _=>Sub.leak_mono_left h _
local instance testHP32:Testable (D G):=Scale.Small.testable G _
lemma P_lower (hA:Lg A)(d k:D G):
  pos d*U.dim-pos k*cost A U<=P A ⊤ d k:=by
 have mono:P A U d k<=P A ⊤ d k:=by
  unfold P
  exact am32 (kd32 A U hA d k) (kd32 A ⊤ hA d k) fun h=>Sub.dim_mono (K_mono A le_top d k h)
 have start:P A U d (first G)+pos (first G)*cost A U =
   pos d*U.dim:=by rw [P_init A U hA,pos_first];simp
 suffices pos d*U.dim<=P A U d k+pos k*cost A U by linarith only [this,mono]
 rw [← start]
 refine first_le (fun j=>P A U d j+pos j*cost A U) ?_ k
  (pl32 ((pp32 A U hA).a (lA d)) (lF fun _ _ i=>
   (Scale.legal_mul.m (legal_pos.m i)).a (lA (cost A U)).plot))
 intro a b s
 have le:P A U d a-P A U d b<=cost A U:=by
  rw [P_row A U hA d a b s]
  have v:Lg (fun _:Hist G I=>cost A U):=k3 (lA _)
  have w:Lg (fun h:Hist G I=>cost A (response A U d a h)):=c3 (cc32 A hA) (rd32 A U hA d a)
  have j:=am32 (G:=G) (I:=Hist G I) w v (fun h=>cost_mono A hA (response_le A U d a h))
  rw [ac32] at j
  exact j
 rw [s.pos_eq]
 linarith only [le]
lemma pair (hA:Lg A) {θ F:G.R}(hθ:0<=θ)(hθ':θ<=1)
  (hF: ∀t,score A θ (mask A t)<=F):
  Pair θ F V.dim (P A ⊤) (Q A ⊤) where
 legalP:=pp32 A ⊤ hA
 legalQ:=qq32 A ⊤ hA
 theta_nonneg:=hθ
 theta_le_one:=hθ'
 init d:=P_init A ⊤ hA d
 le d k:=by
  unfold P Q
  exact am32 (qd32 A ⊤ hA d k) (kd32 A ⊤ hA d k) fun _=>Sub.dim_mono inf_le_left
 row d k k' s:=by
  suffices P A ⊤ d k-avg (fun h=>cost A (response A ⊤ d k h)) <=
    (1-θ)*P A ⊤ d k+θ*Q A ⊤ d k+F by
   linarith only [this,P_row A ⊤ hA d k k' s]
  unfold P Q
  have p:=kd32 A ⊤ hA d k
  have q:=qd32 A ⊤ hA d k
  have u:Lg (fun h:Hist G I=>cost A (response A ⊤ d k h)):=c3 (cc32 A hA) (rd32 A ⊤ hA d k)
  rw [as32 p u,ak32 _ p,ak32 _ q,aa32 (ml32 _ p) (ml32 _ q)]
  have w:Lg (fun h:Hist G I=>(K A ⊤ d k h).dim-cost A (response A ⊤ d k h)):=
   lF fun _ _ i=>(Scale.legal_sub.m (p.m i)).a (u.m i)
  refine au32 w (pl32 (ml32 (1-θ) p) (ml32 θ q)) F ?_
  intro h
  obtain ⟨t,ht⟩:= has_response A d k h
  specialize hF t
  rw [ht,score] at hF
  linarith only [hF,congrArg (fun x:G.R=>θ*x) (residual_dim A ⊤ d k h)]
 col:=P_col A ⊤ hA
lemma score_bot (hA:Lg A) {θ:G.R}(h:θ<=0):
  score A θ U<=score A θ ⊥:=by
 unfold score
 exact sub_le_sub (mul_le_mul_of_nonpos_left (Sub.dim_mono bot_le) h)
  (cost_mono A hA bot_le)
lemma score_top (hA:Lg A) {θ:G.R}(h:1<=θ):
  score A θ U<=score A θ ⊤:=by
 unfold score cost
 have e:Lg (fun _:I=>θ*U.dim):=k3 (lA _)
 have f:Lg (fun _:I=>θ*(⊤:V.Sub).dim):=k3 (lA _)
 have u:=lk32 A U hA
 have v:=lk32 A ⊤ hA
 have j:=as32 e u
 have l:=as32 f v
 rw [ac32] at j l
 rw [j,l]
 refine am32 (a3 (c3 Scale.legal_sub e) u) (a3 (c3 Scale.legal_sub f) v) ?_
 intro i
 rw [Sub.top_leak,Sub.dim_top]
 linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr U.dim_le),
  U.dim_le_add_leak (A i)]
lemma hit (hA:Lg A)(θ:G.R):
  ∃ t:Token G I, ∀U:V.Sub,
   score A θ U<=score A θ (mask A t)+error V.dim:=by
 have he:0<=error V.dim:=by
  unfold error
  exact mul_nonneg (by norm_num) (div_nonneg (add_nonneg V.dim_nonneg zero_le_one)
   (zero_le_one.trans (one_le_size G)))
 rcases le_total θ 0 with h | h
 ·obtain ⟨t,ht⟩:= has_bot A
  exact ⟨t,fun U=>by rw [ht];linarith only [he,score_bot A U hA h]⟩
 rcases le_total 1 θ with h' | h'
 ·obtain ⟨t,ht⟩:= has_top A
  exact ⟨t,fun U=>by rw [ht];linarith only [he,score_top A U hA h']⟩
 obtain ⟨t,ht⟩:= Lg.exists_max (f:=fun t=>score A θ (mask A t))
  (c3 ((((((legal_score (C:=C) (I:=I)).a (lA V)).a (lA (inferInstance:HFinite I))).a (lA (inferInstance:Nonempty I))).a hA).a (lA θ))
   ((((legal_mask (C:=C)).a (lA I)).a (lA V)).a hA))
 refine ⟨t,fun U=>(pair A hA h h' ht).compare U.dim (cost A U)
  U.dim_nonneg U.dim_le (P_lower A U hA)⟩
end SQ.HP
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Penalty
section
namespace SQ
open Growth NSA Tally HX
open scoped Classical
open HX.Obj
open scoped HX.Sizes
variable {G:Scale}{κH:HX.Sig G}{H:HX G κH}{I:NSA.Obj.{0}}
variable {V W:H.Obj}
section
variable [Nonempty I][Testable I]
def low (f:I->G.R):G.R:=
 if h:Lg f then f h.exists_min.choose else 0
lemma low_spec {f:I->G.R}(hf:Lg f):
  (∃ i,f i=low f)∧∀ j,low f<=f j:=by
 rw [low,dite_eq_left hf]
 exact ⟨⟨_,rfl⟩, hf.exists_min.choose_spec⟩
lemma low_eq {f:I->G.R}(hf:Lg f)(i:I)(hi: ∀j,f i<=f j):
  low f=f i:=by
 obtain ⟨⟨k,hk⟩,h⟩:= low_spec hf
 exact le_antisymm (h i) (hk ▸ hi k)
end
lemma legal_low:Lg (@low G):=by
 refine lF (fun _ J hJ=>pF (fun _ u n _=>
  pF (fun _ v t _=>pF (fun P w f hf=> ?_))))
 let I:=fun p:P=>J (u (v (w p)))
 have hI:Plot I:=((hJ.r u).r v).r w
 letI: ∀p,Nonempty (I p):=fun p=>n (v (w p))
 letI: ∀p,Testable (I p):=fun p=>t (w p)
 obtain ⟨i,hi,h⟩:= hf.asLegal.choose_min hI.asLegal
 change Plot (fun p:P=>low (f p))
 rw [show (fun p=>low (f p))=fun p=>f p (i p) from
  funext fun p=>low_eq (hf.legal p) _ (h p)]
 exact hf.a (plot_iff_legal.mpr hi)
def toll (c:G.R) (A M:V.Sub):G.R:=A.leak M+c*M.dim
lemma legal_toll:Lg (@toll G _ H):=by
 refine lF fun _ _ hv=>pF fun _ r _ hc=>pF fun _ u _ ha=>
  pF fun _ v _ hm=> ?_
 have w:=((hv.r r).r u).r v
 have f:=(((Sub.legal_leak (C:=H)).m w).a (ha.r v)).a hm
 have d:=((Sub.legal_dim (C:=H)).m w).a hm
 exact ((Scale.legal_add (G:=G)).m f).a (((Scale.legal_mul (G:=G)).map
  ((hc.r u).r v)).a d)
private lemma lt32 {A:I->V.Sub}(ha:Lg A)(c:G.R)(M:V.Sub):
  Lg (fun i=>toll c (A i) M):=
 lF fun _ _ h=>((((legal_toll (H:=H)).a (lA V)).a
  (lA c)).m (ha.m h)).a (lA M).plot
private lemma ld32 {A:I->V.Sub}(ha:Lg A):Lg (fun i=>(A i).dim):=
 c3 ((Sub.legal_dim (C:=H)).a (lA V)) ha
section
variable [HFinite I][Nonempty I][Testable I][Testable (HP.Hist G I)]
def expected (c:G.R) (A:I->V.Sub) (M:V.Sub):G.R:=
 avg fun i=>toll c (A i) M
def penalty (c:G.R) (A:I->V.Sub):G.R:=
 low fun t=>expected c A (HP.mask A t)
end
lemma legal_expected [Testable I]:Lg (@expected G _ H I):=by
 refine lF fun _ _ hv=>pF fun _ a f _=>pF fun _ b n _=>
  pF fun _ d _ hc=>pF fun _ e _ ha=>pF fun J k _ hm=> ?_
 have w:=((((hv.r a).r b).r d).r e).r k
 have p:=((legal_toll (H:=H)).m w).a ((hc.r e).r k)
 by_cases h:Nonempty J
 ·letI:HFinite I:=f (b (d (e (k h.some))))
  letI:Nonempty I:=n (d (e (k h.some)))
  refine (legal_avg (G:=G) (I:=I)).m ?_
  exact pF fun _ l _ hi=>((p.r l).a (((ha.r k).r l).a hi)).a (hm.r l)
 ·unfold Plot
  exact Space.empty _ h _
lemma legal_penalty [Testable I]:Lg (@penalty G _ H I):=by
 refine lF fun _ _ hv=>pF fun _ a f _=>pF fun _ b n _=>
  pF fun _ d hist _=>pF fun _ e _ hc=>
  pF fun J k _ ha=> ?_
 have w:=((((hv.r a).r b).r d).r e).r k
 by_cases h:Nonempty J
 ·letI:HFinite I:=f (b (d (e (k h.some))))
  letI:Nonempty I:=n (d (e (k h.some)))
  letI:Testable (HP.Hist G I):=hist (e (k h.some))
  have u:=(((((legal_expected (H:=H) (I:=I)).m w).a
   (lA (inferInstance:HFinite I)).plot).a
   (lA (inferInstance:Nonempty I)).plot).a (hc.r k)).a ha
  have q:=(((HP.legal_mask (C:=H)).a (lA I)).m w).a ha
  refine ((((legal_low (G:=G)).a (lA (HP.Token G I))).a
   (lA (inferInstance:Nonempty (HP.Token G I)))).a
   (lA (inferInstance:Testable (HP.Token G I)))).m ?_
  exact pF fun _ r _ ht=>(u.r r).a ((q.r r).a ht)
 ·unfold Plot
  exact Space.empty _ h _
lemma toll_gap (c:G.R)(A M:V.Sub):
  toll c A M=c*A.dim+(1-c)*A.leak M+c*M.leak A:=by
 unfold toll Sub.leak
 rw [inf_comm A]
 ring
lemma toll_nonneg {c:G.R}(hc:0<=c) (A M:V.Sub):0<=toll c A M:=by
 exact add_nonneg (A.leak_nonneg M) (mul_nonneg hc M.dim_nonneg)
lemma toll_floor {c:G.R}(hc:0<=c)(hc':c<=1)(A M:V.Sub):
  c*A.dim<=toll c A M:=by
 rw [toll_gap]
 exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hc') (A.leak_nonneg M))).trans
  (le_add_of_nonneg_right (mul_nonneg hc (M.leak_nonneg A)))
lemma toll_leak (c:G.R)(A B M:V.Sub):
  toll c A M<=A.leak B+toll c B M:=by
 unfold toll
 linarith only [A.leak_triangle B M]
lemma toll_image_le {c:G.R}(hc:0<=c)(f:HX.Hom V W)(A M:V.Sub):
  toll c (f.image A) (f.image M)<=toll c A M:=by
 exact add_le_add (f.leak_image_le A M) (mul_le_mul_of_nonneg_left (f.dim_image_le M) hc)
lemma toll_grade (c:G.R)(f:HX.Hom V W)
  (A:V.Sub) (B:W.Sub) (M:V.Sub) (N:W.Sub):
  toll c (f.stop A B) (f.stop M N)+toll c (f.pass A B) (f.pass M N)
  <= toll c A M+toll c B N:=by
 unfold toll
 linarith only [f.leak_stop_pass A M B N,congrArg (c*·) (f.dim_stop_pass M N)]
variable [HFinite I][Nonempty I][Testable I][Testable (HP.Hist G I)]
private lemma le32 {A:I->V.Sub}(ha:Lg A)(c:G.R):
  Lg (expected c A):=
 (((((legal_expected (H:=H) (I:=I)).a (lA V)).a
  (lA (inferInstance:HFinite I))).a (lA (inferInstance:Nonempty I))).a
   (lA c)).a ha
omit [Testable (HP.Hist G I)] in
private lemma leak32 {A:I->V.Sub}(ha:Lg A)(M:V.Sub):
  Lg (fun i=>M.leak (A i)):=
 c3 (((Sub.legal_leak (C:=H)).a (lA V)).a (lA M)) ha
omit [Testable (HP.Hist G I)] in
private lemma tscore32 {A:I->V.Sub}(ha:Lg A)(M:V.Sub)(c:G.R):
  avg (fun i=>toll c (A i) M)+((1-c)*M.dim-avg (fun i=>M.leak (A i))) =
   avg (fun i=>(A i).dim):=by
 have p:=lt32 ha c M
 have q:=leak32 ha M
 have a:Lg (fun _:I=>(1-c)*M.dim):=k3 (lA _)
 have h:=as32 a q
 rw [ac32] at h
 have b:Lg (fun i=>(1-c)*M.dim-M.leak (A i)):=
  lF fun _ _ u=>((Scale.legal_sub (G:=G)).m (a.m u)).a (q.m u)
 rw [h,aa32 p b]
 apply congrArg avg
 funext i
 unfold toll Sub.leak
 rw [inf_comm M]
 ring
private lemma lm32 {A:I->V.Sub}(ha:Lg A)(c:G.R):
  Lg (fun t=>expected c A (HP.mask A t)):=
 c3 (le32 ha c) ((((HP.legal_mask (C:=H)).a (lA I)).a (lA V)).a ha)
lemma exists_penalty (c:G.R)(A:I->V.Sub)(ha:Lg A):
  ∃ M,penalty c A=expected c A M:=by
 obtain ⟨_,h⟩:= (low_spec (lm32 ha c)).1
 exact ⟨_,h.symm⟩
lemma penalty_le_mask (c:G.R)(A:I->V.Sub)(ha:Lg A)
  (t:HP.Token G I):
  penalty c A<=expected c A (HP.mask A t):=
 (low_spec (lm32 ha c)).2 t
omit [Testable (HP.Hist G I)] in
lemma expected_score (c:G.R)(A:I->V.Sub)(ha:Lg A)(M:V.Sub):
  expected c A M+HP.score A (1-c) M=avg (fun i=>(A i).dim):=by
 exact tscore32 ha M c
lemma penalty_le (c:G.R)(A:I->V.Sub)(ha:Lg A)(M:V.Sub):
  penalty c A<=expected c A M+HP.error V.dim:=by
 obtain ⟨t,h⟩:= HP.hit A ha (1-c)
 linarith only [penalty_le_mask c A ha t,h M,
  expected_score c A ha M,expected_score c A ha (HP.mask A t)]
lemma penalty_nonneg {c:G.R}(hc:0<=c)(A:I->V.Sub)(ha:Lg A):
  0<=penalty c A:=by
 obtain ⟨M,h⟩:= exists_penalty c A ha
 rw [h,expected]
 refine (ac32 (I:=I) (0:G.R)).ge.trans (am32 (k3 (lA _)) (lt32 ha c M) ?_)
 exact fun _=>toll_nonneg hc _ _
lemma penalty_floor {c:G.R}(hc:0<=c)(hc':c<=1)
  (A:I->V.Sub)(ha:Lg A):
  c*avg (fun i=>(A i).dim)<=penalty c A:=by
 obtain ⟨M,h⟩:= exists_penalty c A ha
 rw [h,expected,ak32 c (ld32 ha)]
 exact am32 (ml32 c (ld32 ha)) (lt32 ha c M) fun _=>toll_floor hc hc' _ _
lemma penalty_le_dim (c:G.R)(A:I->V.Sub)(ha:Lg A):
  penalty c A<=avg (fun i=>(A i).dim):=by
 obtain ⟨t,ht⟩:= HP.has_bot A
 refine (penalty_le_mask c A ha t).trans ?_
 rw [ht,expected]
 refine am32 (lt32 ha c ⊥) (ld32 ha) ?_
 intro i
 simp [toll,Sub.leak]
lemma penalty_le_full (c:G.R)(A:I->V.Sub)(ha:Lg A):
  penalty c A<=c*V.dim:=by
 obtain ⟨t,ht⟩:= HP.has_top A
 refine (penalty_le_mask c A ha t).trans ?_
 rw [ht,expected]
 refine (am32 (lt32 ha c ⊤) (k3 (lA (c*V.dim))) ?_).trans (ac32 _).le
 intro i
 simp [toll]
lemma penalty_bot {c:G.R}(hc:0<=c):
  penalty c (fun _:I=>(⊥: V.Sub))=0:=by
 have k:Lg (fun _:I=>(⊥: V.Sub)):=k3 (lA _)
 refine le_antisymm ((penalty_le_dim c _ k).trans ?_) (penalty_nonneg hc _ k)
 simp only [Sub.dim_bot,ac32,le_refl]
lemma penalty_image {c:G.R}(hc:0<=c)(f:HX.Hom V W)
  (A:I->V.Sub)(ha:Lg A) (B:I->W.Sub)(hb:Lg B)
  (u:G.R)(hu: ∀i,(B i).leak (f.image (A i))<=u):
  penalty c B<=penalty c A+u+HP.error W.dim:=by
 obtain ⟨M,h⟩:= exists_penalty c A ha
 rw [h]
 refine (penalty_le c B hb (f.image M)).trans (add_le_add_left ?_ _)
 refine au32 (lt32 hb c (f.image M)) (lt32 ha c M) u ?_
 intro i
 linarith only [hu i,toll_leak c (B i) (f.image (A i)) (f.image M),toll_image_le hc f (A i) M]
lemma penalty_grade (c:G.R)(f:HX.Hom V W)
  (A:I->V.Sub) (B:I->W.Sub)
  (S:I->V.Sub) (P:I->W.Sub) (u:G.R)
  (hu: ∀i,(S i).leak (f.stop (A i) (B i))+(P i).leak (f.pass (A i) (B i))<=u)
  (ha:Lg A:=by solve_by_elim[lA,k3])(hb:Lg B:=by solve_by_elim[lA,k3])
  (hs:Lg S:=by solve_by_elim[lA,k3])(hp:Lg P:=by solve_by_elim[lA,k3]):
  penalty c S+penalty c P <=
   penalty c A+penalty c B+u+HP.error V.dim+HP.error W.dim:=by
 obtain ⟨M,h⟩:= exists_penalty c A ha
 obtain ⟨N,j⟩:= exists_penalty c B hb
 have hstep:expected c S (f.stop M N)+expected c P (f.pass M N) <=
   expected c A M+expected c B N+u:=by
  unfold expected
  have x:=lt32 hs c (f.stop M N)
  have y:=lt32 hp c (f.pass M N)
  have a:=lt32 ha c M
  have b:=lt32 hb c N
  rw [aa32 x y,aa32 a b]
  refine au32 (pl32 x y) (pl32 a b) u ?_
  intro i
  linarith only [hu i,toll_leak c (S i) (f.stop (A i) (B i)) (f.stop M N),
   toll_leak c (P i) (f.pass (A i) (B i)) (f.pass M N),
   toll_grade c f (A i) (B i) M N]
 linarith only [h,j,hstep,penalty_le c S hs (f.stop M N),penalty_le c P hp (f.pass M N)]
end SQ
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.RichPenalty
section
namespace SQ
open Growth NSA Tally HX
open scoped Classical
open HX.Obj
variable {G:Scale}{κH:HX.Sig G}{H:HX G κH}[H.Wealth]
 {I:NSA.Obj.{0}}{P:NSA.Obj.{3}}
 {V:P->H.Obj}{A: ∀p,I->(V p).Sub}
private lemma pm3 {B:Type*}{C:B->Type*}{S T:Space}[Law B S][∀ b,Law (C b) T]
 {f:∀ x,C x}{u:P->B}(h:Lg f)(k:Petit u):Petit (fun i=>f (u i)):=
 ⟨c3 h k.legal,k.small.mp fun i j e=>by rw [eq_of_heq e]⟩
private lemma pc {B:Type*}{S:Space}[Law B S][AllLegal B](x:B):Petit (fun _:P=>x):=
 ⟨k3 (lA x),Knotted.const _⟩
namespace HP
lemma rich_mask {t:P->Token G I}(hv:Petit V)
  (ha:Richly A)(ht:Petit t):
  Richly (fun p=>mask (A p) (t p)):=by
 have top:=pm3 (Sub.legal_top (C:=H)) hv
 have e:=pm3 second_internal.legal ht
 have b:=pm3 second_internal.legal e
 have m:=pm3 second_internal.legal b
 have d:=pm3 first_internal.legal b
 have k:=pm3 first_internal.legal m
 have h:=pm3 second_internal.legal m
 have x:=pm3 (tp32 (C:=H)) hv
 have z:Petit (fun i=>cols (⊤:(V i).Sub) (ifst (isnd (isnd (t i))))):=by
  exact ⟨a3 (a3 (c3 (legal_cols (C:=H)) hv.legal) top.legal) d.legal,
   (hv.small.and d.small).mp fun i j l=>by rw [eq_of_heq l.1,eq_of_heq l.2]⟩
 have g {J:NSA.Obj.{3}}{v:J->H.Obj}{a:J->Hist G I}{j:J->D G}
    (u:Petit v)(p:Petit a)(w:Petit j):Petit (fun i=>check (v i) (row (a i) (j i))):=
  ⟨a3 (c3 (legal_check (C:=H)) u.legal) (a3 (c3 ((row32 (G:=G)).a (lA I)) p.legal) w.legal),
   (u.small.and (p.small.and w.small)).mp fun i l q=>by rw [eq_of_heq q.1,eq_of_heq q.2.1,eq_of_heq q.2.2]⟩
 unfold mask
 dsimp only
 refine Richly.ifRule _ _ _ (internal_equality (first_internal.comp ht.internal) (isInternal_const _ _))
  (Sub.rich_petit hv top) ?_
 refine Richly.ifRule _ _ _ (internal_equality (first_internal.comp e.internal) (isInternal_const _ _))
  (Sub.rich_petit hv (pm3 (Sub.legal_bot (C:=H)) hv)) ?_
 unfold response K constraints
 refine Hom.rich_image x hv (Sub.rich_inf (Sub.rich_petit x z) ?_) (pg x hv (g hv h k))
 refine Sub.rich_meet (D:=fun _=>D G) x (Richly.tuple (pc _) ?_)
 intro J r hr j w
 have y:=hv.pull r hr
 have l:=x.pull r hr
 have u:=h.pull r hr
 have o:=k.pull r hr
 have c:Petit (fun i=>draw (isnd (isnd (isnd (isnd (t (r i)))))) (j i)):=
  ⟨a3 (c3 ((draw32 (G:=G)).a (lA I)) u.legal) w.legal,
   (u.small.and w.small).mp fun i j e=>by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
 refine Richly.ifRule _ _ _ (Petit.predicate ⟨?_,(w.small.and o.small).mp ?_⟩)
  (Hom.rich_preimage l y ((ha.pull r hr).eval c) (pg l y (g y u w)))
  (Sub.rich_petit l (pm3 (Sub.legal_top (C:=H)) l))
 ·exact lF fun _ _ a=>legal_truth.m (Lift.plot_map₂ (· < ·) ((ix32 G).m (w.legal.m a)) ((ix32 G).m (o.legal.m a)))
 ·intro i j e;rw [eq_of_heq e.1,eq_of_heq e.2]
end HP
variable [Testable I]
lemma penalty_low [Nonempty I]{f:P->I->G.R}(l:Lg f)
  (r:Penalty (fun x:NSA.ProdObj P I=>f (ifst x) (isnd x))):
  Penalty (fun p=>low (f p)):=by
 have h (p:P):=low_spec (l.a (lA p))
 refine Reward.is_max (f:=(fun p i=> -f p i))
  (fun p i=>neg_le_neg ((h p).2 i)) (fun p=> ?_) r
 obtain ⟨i,e⟩:= (h p).1
 exact ⟨i,by rw [e]⟩
lemma penalty_penalty [HFinite I][Nonempty I][Testable (HP.Hist G I)]
  {c:P->G.R}(hv:Petit V)
  (ha:Richly (fun p i=>A p i))(hc:Petit c):
  Penalty (fun p=>penalty (c p) (A p)):=by
 change Richly A at ha
 unfold penalty
 refine penalty_low ?_ ?_
 ·refine lF fun _ _ j=>?_
  have v:=hv.legal.m j
  have a:=ha.legal.m j
  have f:=(((((legal_expected (H:=H) (I:=I)).m v).a (lA (inferInstance:HFinite I)).plot).a
   (lA (inferInstance:Nonempty I)).plot).a (hc.legal.m j)).a a
  have g:=(((HP.legal_mask (C:=H)).a (lA I)).m v).a a
  exact pF fun _ r _ t=>(f.r r).a ((g.r r).a t)
 ·have x:=hv.pull (ifst (B:=HP.Token G I)) first_internal
  have a:=ha.pull (ifst (B:=HP.Token G I)) first_internal
  have c:=hc.pull (ifst (B:=HP.Token G I)) first_internal
  have b:=HP.rich_mask x a (second_internal.boxed.petit (Knotted.const _))
  refine RichRules.rexpect_penalty (D:=fun _=>I) (P:=fun _=>HDist.unif I)
   (isInternal_const _ _) (isInternal_const _ _).boxed ?_
  intro J r hr j w
  have v:=x.pull r hr
  have u:=b.pull r hr
  exact ((Sub.twoway_leak v ((a.pull r hr).eval (w.petit (Knotted.const _))) u).add
   ((Sub.twoway_dim v u).mul_left (c.pull r hr).global)).penalty
end SQ
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Correction.Curve
section
namespace SQ.Correction
open Growth NSA Tally HX
open scoped Classical
open Square Square.Curve
open HX.Obj
open scoped HX.Sizes
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{W:Curve C H t}{q:Correction t}
variable {X Y Z:C.Obj}{X' Y' Z':HPrime->H.Obj}
namespace Port
def prod (P Q:q.Port H):q.Port H where
 atPrime i:=HX.Obj.prod (P.atPrime i) (Q.atPrime i)
 legal₀:=a3 (c3 (HX.Obj.legal_prod (C:=H)) P.legal₀) Q.legal₀
 mod_at i:=by
  rw [dim_prod]
  exact (P.mod_at i).add (Q.mod_at i)
lemma legal_prod:Lg (@prod G _ H t q):=by
 refine lF fun _ _ h=>pF fun _ u _ k=> ?_
 have v:=(legal_atPrime (H:=H) (q:=q)).m h
 have w:=(legal_atPrime (H:=H) (q:=q)).m k
 exact pF fun _ r _ p=>((HX.Obj.legal_prod (C:=H)).map
  (((v.r u).r r).a p)).a ((w.r r).a p)
end Port
namespace Label
def cost (a:q.Label W X X') (U:X.Sub):G.R:=penalty q.c (a.reading U)
def mark (a:q.Label W X X') (U:X.Sub):G.R:=a.raw.mark U-a.cost U
def red (a:q.Label W X X'):=a.raw.red
def prod (a:q.Label W X X')(b:q.Label W Y Y'):
  q.Label W (HX.Obj.prod X Y) (fun p=>HX.Obj.prod (X' p) (Y' p)) where
 raw:=Curve.Bundle.prod a.raw b.raw
 port:=a.port.prod b.port
 sensor s i:=(a.sensor s i).prod (b.sensor s i)
 sensorsLegal:=by
  have:Lg X':=a.legal_hot
  have:Lg Y':=b.legal_hot
  refine lF fun _ _ s=>pF fun _ u _ i=>?_
  have p:=(ip32 q).m i
  exact ((((((Hom.legal_prod (C:=H)).m (a.legal_hot.m p)).a (a.port.legal₀.m i)).a
   (b.legal_hot.m p)).a (b.port.legal₀.m i)).a ((a.sensorsLegal.m (s.r u)).a i)).a
   ((b.sensorsLegal.m (s.r u)).a i)
lemma legal_cost:Lg (@cost G _ C _ H t W q):=by
 refine lF fun _ _ x=>pF fun _ B _ y=>pF fun _ D _ a=>
  pF fun _ E _ u=>?_
 have x:=((x.r B).r D).r E
 have y:=(y.r D).r E
 have a:=a.r E
 have p:=(Port.legal_atPrime (H:=H) (q:=q)).m a.2.1
 have v:=(((HX.Obj.legal_pi (C:=H)).a (lA q.Idx)).a (lA (inferInstance:G.Small q.Idx))).m p
 exact ((((((legal_penalty (H:=H) (I:=q.samples)).m v).a (lA q.finite).plot).a
  (lA q.nonempty).plot).a (lA q.hist).plot).a (lA q.c).plot).a
   (((((legal_reading (q:=q) (W:=W)).m x).a y).a a).a u)
lemma legal_mark:Lg (@mark G _ C _ H t W q):=by
 refine lF fun _ _ x=>pF fun _ B _ y=>pF fun _ D _ a=>
  pF fun _ E _ u=>?_
 have x:=((x.r B).r D).r E
 have y:=(y.r D).r E
 have a:=a.r E
 exact (Scale.legal_sub.m (((((Bundle.legal_mark (W:=W)).m x).a y).a a.1).a u)).a
  (((((legal_cost (q:=q) (W:=W)).m x).a y).a a).a u)
lemma legal_red:Lg (@red G _ C _ H t W q):=by
 refine lF fun _ _ x=>pF fun _ B _ y=>pF fun _ D _ a=>?_
 have x:=(x.r B).r D
 have y:=y.r D
 exact (((Bundle.legal_red (W:=W)).m x).a y).a a.1
lemma legal_prod:Lg (@prod G _ C _ H t W q):=by
 refine lF fun _ _ x=>pF fun _ B _ y=>pF fun _ D _ l=>
  pF fun _ E _ d=>pF fun _ F _ a=>pF fun _ L _ b=>?_
 have x:=((((x.r B).r D).r E).r F).r L
 have y:=(((y.r D).r E).r F).r L
 have l:=((l.r E).r F).r L
 have d:=(d.r F).r L
 have a:=a.r L
 refine ⟨((((((Bundle.legal_prod (W:=W)).m x).a y).a l).a d).a a.1).a b.1,
  ((Port.legal_prod (q:=q) (H:=H)).m a.2.1).a b.2.1,?_⟩
 have g:=Port.legal_atPrime (q:=q) (H:=H)
 have f:=(((legal_sensor (q:=q) (W:=W)).m x).a l).a a
 have h:=(((legal_sensor (q:=q) (W:=W)).m y).a d).a b
 have m:=g.m a.2.1
 have n:=g.m b.2.1
 refine pF fun _ r _ s=>pF fun _ t _ i=>?_
 have p:=(ip32 q).m i
 exact ((((((Hom.legal_prod (C:=H)).m (((l.r r).r t).a p)).a (((m.r r).r t).a i)).a
  (((d.r r).r t).a p)).a (((n.r r).r t).a i)).a
  ((((f.r r).r t).a (s.r t)).a i)).a ((((h.r r).r t).a (s.r t)).a i)
def Arrow (a:q.Label W X X')(b:q.Label W Y Y')
  (f:HX.Hom X Y) (f': ∀p,HX.Hom (X' p) (Y' p)):Prop:=
 a.raw.Arrow b.raw f f'∧∃ g:a.port.Map b.port,Lg g ∧
  ∀s i,(g i).comp (a.sensor s i)=(b.sensor s i).comp (f' (q.prime i))
lemma penalty_cost {I:NSA.Obj.{3}}
  {x:I->C.Obj}{y:I->HPrime->H.Obj}
  {a: ∀i,q.Label W (x i) (y i)}{U: ∀i,(x i).Sub}
  (hx:Petit x)(hy:Petit y)(ha:Petit a)(hu:Richly U):
  Penalty (fun i=>(a i).cost (U i)):=by
 have:=W.warm
 unfold cost
 have m:=pt3 (legal_port (q:=q) (W:=W)) hx hy ha
 have f:=pm3 (Port.legal_atPrime (H:=H) (q:=q)) m
 have d:=pm3 (((HX.Obj.legal_pi (C:=H)).a (lA q.Idx)).a (lA (inferInstance:G.Small q.Idx))) f
 refine penalty_penalty d (Richly.tuple (pc _) ?_) (pc _)
 intro J r hr s hs
 refine Sub.rich_pi (D:=fun _=>q.Idx) (f.pull r hr) (Richly.tuple (pc _) ?_)
 intro K t ht j hj
 have x:=(hx.pull r hr).pull t ht
 have y:=(hy.pull r hr).pull t ht
 have b:=(ha.pull r hr).pull t ht
 have l:=hs.pull t ht
 have p:=pm3 (ip32 q) hj
 have u:=pt2 y p
 have v:=pt2 ((f.pull r hr).pull t ht) hj
 have g:Petit (fun i=>(a (r (t i))).sensor (s (t i)) (j i)):=by
  refine ⟨lF fun _ _ k=>(((((legal_sensor (W:=W) (q:=q)).m (x.legal.m k)).a (y.legal.m k)).a (b.legal.m k)).a (l.legal.m k)).a (hj.legal.m k),
   (x.small.and (y.small.and (b.small.and (l.small.and hj.small)))).mp ?_⟩
  rintro i j ⟨e,h,k,o,w⟩
  rw [eq_of_heq o,eq_of_heq w]
  exact (show ∀{X Y:C.Obj}{A B:HPrime->H.Obj}{c:q.Label W X A}{d:q.Label W Y B},
   X=Y->A=B->c≍d->∀ s i,c.sensor s i≍d.sensor s i from
   by rintro _ _ _ _ _ _ rfl rfl e;rw [eq_of_heq e];intros;rfl) (eq_of_heq e) (eq_of_heq h) k _ _
 exact Hom.rich_image u v (Bundle.rich_red x y (pt3 (legal_raw (q:=q) (W:=W)) x y b) p
  ((hu.pull r hr).pull t ht)) (pg u v g)
end Label
def curve (q:Correction t)(W:Curve C H t):Curve C H q.roof where
 Bundle:=q.Label W
 space:=q.labelSpace W
 mark':=Label.mark
 red':=Label.red
 prod':=Label.prod
 Arrow':=Label.Arrow
 legal_hot':=Label.legal_hot
 legal_mark':=Label.legal_mark
 legal_red':=Label.legal_red
 legal_prod':=Label.legal_prod
 fertile:=W.fertile
 warm:=W.warm
 reward_mark':=fun x y a u=>(Bundle.reward_mark x y (pt3 (Label.legal_raw (W:=W) (q:=q)) x y a) u).sub_penalty
  (Label.penalty_cost x y a u)
 rich_red':=fun x y a=>Bundle.rich_red x y (pt3 (Label.legal_raw (W:=W) (q:=q)) x y a)
namespace Label
def out (a:q.Label W X X'):(q.curve W).Bundle X X':=a
lemma legal_out:Lg (@out G _ C _ H t W q):=
 lF fun _ _ hA=>
 pF fun _ B _ hA'=>
 pF fun _ D _ ha=>
  ha
variable (a:q.Label W X X')(b:q.Label W Y Y')
lemma cost_nonneg (U:X.Sub):0<=a.cost U:=
 penalty_nonneg q.nn _ (a.legal_reading_at U)
lemma cost_le_full (U:X.Sub):a.cost U<=q.c*a.port.total.dim:=
 penalty_le_full _ _ (a.legal_reading_at U)
private lemma mono32 {g:Scale}{x y:G.R}(h:g.Mod y)(a:0≤x)(b:x≤y):g.Mod x:=by
 refine mod31 h ?_ (vl32.mpr b)
 simpa only [Scale.R.val_zero] using vl32.mpr a
lemma mod_cost (U:X.Sub):t.r.Mod (a.cost U):=by
 have u:=(a.cost_le_full U).trans (mul_le_of_le_one_left a.port.total.dim_nonneg q.le_one)
 exact mono32 a.port.mod_total (a.cost_nonneg U) u
lemma mark_out (U:X.Sub):a.out.mark U=a.mark U:=rfl
lemma red_out:a.out.red=a.raw.red:=rfl
lemma prod_out:(Curve.Bundle.prod a.out b.out)=(a.prod b).out:=rfl
lemma rebate_out (f:HX.Hom X Y)(U:X.Sub)(V:Y.Sub):
  a.out.rebate b.out f U V+q.credit a.raw b.raw f U V=a.raw.rebate b.raw f U V:=
 q.credit_add a.raw b.raw f U V
lemma spec_iff (p:HPrime)(f:HX.Hom X Y)(f':HX.Hom (X' p) (Y' p)):
  a.out.Spec b.out p f f'↔a.raw.Spec b.raw p f f':=by
 constructor <;> intro h <;> exact ⟨h.mem,h.graph⟩
variable [W.Sound]
lemma cost_bot:a.cost ⊥=0:=by
 rw [cost,show a.reading ⊥=fun _=> ⊥ from funext fun _=>Port.read_bot ..,
  penalty_bot q.nn]
lemma mark_bot:a.mark ⊥=0:=by rw [mark,cost_bot,a.raw.mark_bot,sub_zero]
lemma mark_top:t.r.Mod (a.mark ⊤):=by
 unfold mark
 exact a.raw.mark_top.sub (a.mod_cost ⊤)
lemma mark_upper (U:X.Sub):t.r.Mod (max (a.mark U) 0):=by
 unfold mark
 have h:=vl32.mpr (sub_le_self (a.raw.mark U) (a.cost_nonneg U))
 have m:=a.raw.mark_upper U
 exact mod31 m (le_max_right ..) (max_le_max h le_rfl)
lemma arrow_zero:a.Arrow b 0 (fun _=>0):=
 ⟨a.raw.arrow_zero _,(fun _=>0),
  lF fun _ _ x=>((Hom.legal_zero (C:=H)).m (a.port.legal₀.m x)).a (b.port.legal₀.m x),fun _ _=>by apply Hom.ext;intro x;simp⟩
lemma arrow_id:a.Arrow a (Hom.id _) (fun _=>Hom.id _):=
 ⟨a.raw.arrow_id,(fun _=>Hom.id _),c3 (Hom.legal_id (C:=H)) a.port.legal₀,fun _ _=>by simp⟩
lemma arrow_inl:a.Arrow (a.prod b) (Hom.inl X Y) (fun _=>Hom.inl _ _):=
 ⟨a.raw.arrow_inl b.raw,(fun i=>Hom.inl (a.port.atPrime i) (b.port.atPrime i)),
  a3 (c3 (Hom.legal_inl (C:=H)) a.port.legal₀) b.port.legal₀,fun _ _=>by apply Hom.ext;intro x;simp [prod,Port.prod]⟩
lemma arrow_inr:b.Arrow (a.prod b) (Hom.inr X Y) (fun _=>Hom.inr _ _):=
 ⟨a.raw.arrow_inr b.raw,(fun i=>Hom.inr (a.port.atPrime i) (b.port.atPrime i)),
  a3 (c3 (Hom.legal_inr (C:=H)) a.port.legal₀) b.port.legal₀,fun _ _=>by apply Hom.ext;intro x;simp [prod,Port.prod]⟩
lemma arrow_fst:(a.prod b).Arrow a (Hom.fst X Y) (fun _=>Hom.fst _ _):=
 ⟨a.raw.arrow_fst b.raw,(fun i=>Hom.fst (a.port.atPrime i) (b.port.atPrime i)),
  a3 (c3 (Hom.legal_fst (C:=H)) a.port.legal₀) b.port.legal₀,fun _ _=>by apply Hom.ext;intro x;simp [prod,Port.prod]⟩
lemma arrow_snd:(a.prod b).Arrow b (Hom.snd X Y) (fun _=>Hom.snd _ _):=
 ⟨a.raw.arrow_snd b.raw,(fun i=>Hom.snd (a.port.atPrime i) (b.port.atPrime i)),
  a3 (c3 (Hom.legal_snd (C:=H)) a.port.legal₀) b.port.legal₀,fun _ _=>by apply Hom.ext;intro x;simp [prod,Port.prod]⟩
variable {a b}{c:q.Label W Z Z'}
 {f:HX.Hom X Y}{f': ∀p,HX.Hom (X' p) (Y' p)}
lemma Arrow.add {g g'}(h:a.Arrow b f f')(k:a.Arrow b g g'):
  a.Arrow b (f+g) (fun p=>f' p+g' p):=by
 obtain ⟨hf,g₁,h₁,e₁⟩:= h
 obtain ⟨hg,g₂,h₂,e₂⟩:= k
 refine ⟨hf.add hg,fun i=>g₁ i+g₂ i,lF fun _ _ x=>((((Hom.legal_add (C:=H)).m (a.port.legal₀.m x)).a (b.port.legal₀.m x)).a (h₁.m x)).a (h₂.m x),fun s i=>Hom.ext fun x=> ?_⟩
 simpa using congrArg₂ (·+·) (Hom.congr (e₁ s i) x) (Hom.congr (e₂ s i) x)
lemma Arrow.neg (h:a.Arrow b f f'):
  a.Arrow b (-f) (fun p=> -f' p):=by
 obtain ⟨hf,g,hg,e⟩:= h
 refine ⟨hf.neg,fun i=> -g i,lF fun _ _ x=>(((Hom.legal_neg (C:=H)).m (a.port.legal₀.m x)).a (b.port.legal₀.m x)).a (hg.m x),fun s i=>Hom.ext fun x=> ?_⟩
 simpa using congrArg (-·) (Hom.congr (e s i) x)
lemma Arrow.comp {g g'}(k:b.Arrow c g g')(h:a.Arrow b f f'):
  a.Arrow c (g.comp f) (fun p=>(g' p).comp (f' p)):=by
 obtain ⟨hf,g₁,h₁,e₁⟩:= h
 obtain ⟨hg,g₂,h₂,e₂⟩:= k
 refine ⟨hg.comp hf,fun i=>(g₂ i).comp (g₁ i),a3 (a3 (a3 (a3 (c3 (Hom.legal_comp (C:=H)) a.port.legal₀) b.port.legal₀) c.port.legal₀) h₂) h₁,fun s i=> ?_⟩
 rw [Hom.comp_assoc,e₁, ← Hom.comp_assoc,e₂,Hom.comp_assoc]
end Label
instance [W.Sound]:(q.curve W).Sound where
 mod_dim a:=(Label.raw a).mod_dim
 mark_bot a:=Label.mark_bot a
 mark_top a:=Label.mark_top a
 mark_upper a:=Label.mark_upper a
 red_top a:=(Label.raw a).red_top
 dim_red a:=(Label.raw a).dim_red
 red_mono a:=(Label.raw a).red_mono
 arrow_zero a b:=Label.arrow_zero a b
 arrow_add:=Label.Arrow.add
 arrow_neg:=Label.Arrow.neg
 arrow_id a:=Label.arrow_id a
 arrow_comp:=Label.Arrow.comp
 arrow_inl a b:=Label.arrow_inl a b
 arrow_inr a b:=Label.arrow_inr a b
 arrow_fst a b:=Label.arrow_fst a b
 arrow_snd a b:=Label.arrow_snd a b
 arrow_red h:=h.1.red
instance [H.Rolls][W.IsFree]:(q.curve W).IsFree where
 free_red a:=(Label.raw a).free_red
lemma Port.tiny_error (P:q.Port H):t.h.Tiny (HP.error P.total.dim):=by
 have m:G.Mod G.v:=Scale.le_def.mp le_rfl
 have p:=big32 (Scale.lt_def.mp t.gaps.2.2) (Scale.res_approx m)
 unfold HP.error HP.size
 rw [pow_two,Scale.res_mul m m]
 exact (error32 p (P.mod_total.mono t.gaps.2.1.le)).2
namespace Label
def Compatible (a:q.Label W X X') (b:q.Label W Y Y') (f:HX.Hom X Y):Prop:=
 ∃ g, ∀s,Carries a.raw (a.sensor s) b.raw (b.sensor s) f g
lemma legal_sensor_at (a:q.Label W X X')(s:q.samples):
  Lg (a.sensor s):=by
 exact a.sensorsLegal.a (lA s)
variable {a:q.Label W X X'}{b:q.Label W Y Y'}
 {f:HX.Hom X Y}{f': ∀p,HX.Hom (X' p) (Y' p)}
lemma Arrow.compatible [W.Sound] (h:a.Arrow b f f'):a.Compatible b f:=by
 obtain ⟨hf,g,hg,e⟩:= h
 exact ⟨g,fun s=>⟨fun i=>⟨_,hf.spec (q.mem i),e s i⟩, hg,
  a.legal_sensor_at s,b.legal_sensor_at s⟩⟩
lemma Compatible.grade_cost [W.Sound] (h:a.Compatible b f)(U:X.Sub)(V:Y.Sub):
  l3 (t.h.v) (a.cost (f.stop U V)+b.cost (f.pass U V)) (a.cost U+b.cost V+q.credit a.raw b.raw f U V):=by
 obtain ⟨g,hg⟩:= h
 have:Lg X':=a.legal_hot
 have:Lg Y':=b.legal_hot
 have key:=penalty_grade q.c (Hom.block g)
  (a.reading U) (b.reading V) (a.reading (f.stop U V)) (b.reading (f.pass U V))
  (q.credit a.raw b.raw f U V) (fun s=>by
   unfold reading
   rw [Sub.leak_eq_zero.mpr ((hg s).stop U V),zero_add]
   exact (hg s).pass U V) (a.legal_reading_at _) (b.legal_reading_at _) (a.legal_reading_at _) (b.legal_reading_at _)
 unfold cost
 apply bound31 (a.port.tiny_error.add b.port.tiny_error)
 have h:=vl32.mpr key
 simp only [Scale.R.val_add] at h ⊢
 linarith only [h]
lemma Arrow.grade_mark [W.Graded] (h:a.Arrow b f f')(U:X.Sub)(V:Y.Sub)
  (hu:t.h.Mod (a.mark U))(hv:t.h.Mod (b.mark V)):
  l3 (t.h.v) (a.mark U+b.mark V+a.out.rebate b.out f U V) (a.mark (f.stop U V)+b.mark (f.pass U V)):=by
 unfold mark at *
 have raw:=Graded.grade_mark h.1 U V
  (by simpa only [Scale.R.val_sub,sub_add_cancel] using hu.add ((a.mod_cost U).mono t.gaps.2.1.le))
  (by simpa only [Scale.R.val_sub,sub_add_cancel] using hv.add ((b.mod_cost V).mono t.gaps.2.1.le))
 have g:=h.compatible.grade_cost U V
 apply join31 raw g
 have r:=congrArg Scale.R.val (a.rebate_out b f U V)
 simp only [Scale.R.val_sub,Scale.R.val_add] at r ⊢
 linarith only [r]
end Label
instance [W.Graded]:(q.curve W).Graded where
 grade_mark:=Label.Arrow.grade_mark
end SQ.Correction
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Correction.Pi
section
namespace SQ.Correction
open Growth NSA Tally HX
open scoped Classical
open Square Square.Curve
open HX.Obj
open scoped HX.Sizes
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{W:Curve C H t}{q:Correction t}
variable {X Y Z:C.Obj}{X' Y' Z':HPrime->H.Obj}
variable [W.HasPi]
 {I:NSA.Obj.{0}}[G.Small I][t.r.Small I]
 {A:I->C.Obj}{A':I->HPrime->H.Obj}
 (α: ∀i,q.Label W (A i) (A' i))(hA:Lg A)(hA':Lg A')(hα:Lg α)
namespace Port
def pi (B:I->q.Port H)(hB:Lg B):q.Port H where
 atPrime j:=HX.Obj.pi (fun i=>(B i).atPrime j)
 legal₀:=c3 (((HX.Obj.legal_pi (C:=H)).a (lA I)).a (lA (inferInstance:G.Small I)))
  (f3 (c3 (legal_atPrime (q:=q) (H:=H)) hB))
 mod_at j:=by
  have k:=(f3 (c3 (u:=B) (legal_atPrime (q:=q) (H:=H)) hB)).a (lA j)
  rw [dim_pi _ k]
  refine budget_sum (f:=fun i=>((B i).atPrime j).dim) (fun i=>(B i).mod_at j) ?_
  exact c3 (HX.Obj.legal_dim (C:=H))
   k
lemma legal_pi:Lg (@pi G _ H t q):=by
 refine lF fun _ _ i=>pF fun _ B _ g=>pF fun _ D _ _=>
  pF fun _ E _ b=>pF fun _ F _ _=>?_
 have i:=(((i.r B).r D).r E).r F
 have g:=((g.r D).r E).r F
 have b:=b.r F
 have p:=((HX.Obj.legal_pi (C:=H)).m i).a g
 refine pF fun _ r _ j=>(p.r r).a (pF fun _ s _ k=>?_)
 exact ((legal_atPrime (q:=q) (H:=H)).m (((b.r r).r s).a k)).a (j.r s)
end Port
namespace Label
private lemma ls32 (w:Lg α):Lg (fun i=>(α i).raw):=lF fun _ _ h=>(w.m h).1
private lemma lp32 (w:Lg α):Lg (fun i=>(α i).port):=lF fun _ _ h=>(w.m h).2.1
private lemma lv32 (w:Lg α):Lg (fun j i=>(α i).port.atPrime j):=
 f3 (c3 (Port.legal_atPrime (q:=q) (H:=H)) (lp32 α w))
include hA hA' hα
def pi:q.Label W (HX.Obj.pi (fun i=>A i)) (fun p=>HX.Obj.pi (fun i=>A' i p)) where
 raw:=Bundle.pi (fun i=>(α i).raw) hA hA' (ls32 α hα)
 port:=Port.pi (fun i=>(α i).port) (lp32 α hα)
 sensor s j:=Hom.block (fun i=>(α i).sensor s j)
 sensorsLegal:=by
  refine lF fun _ _ s=>pF fun _ r _ j=>?_
  have u:=(f3 hA').m ((ip32 q).m j)
  have e:=((Hom.legal_block (C:=H)).a (lA I)).a (lA (inferInstance:G.Small I))
  exact ((e.m u).a ((lv32 α hα).m j)).a
   (pF fun _ t _ i=>(((((legal_sensor (W:=W) (q:=q)).m (hA.m i)).a (hA'.m i)).a (hα.m i)).a ((s.r r).r t)).a (j.r t))
omit hA hA' hα in
lemma legal_pi:Lg (@pi G _ C _ H t W q _):=by
 refine lF fun _ _ i=>pF fun _ B _ g=>pF fun _ D _ m=>
  pF fun _ E _ x=>pF fun _ F _ y=>pF fun _ L a b=>
  pF fun _ M _ hx=>pF fun _ N _ hy=>pF fun _ R _ hb=>?_
 have i:=(((((((i.r B).r D).r E).r F).r L).r M).r N).r R
 have g:=((((((g.r D).r E).r F).r L).r M).r N).r R
 have m:=(((((m.r E).r F).r L).r M).r N).r R
 have x:=((((x.r F).r L).r M).r N).r R
 have y:=(((y.r L).r M).r N).r R
 have b:=((b.r M).r N).r R
 have hx:=(hx.r N).r R
 have hy:=hy.r R
 have d:Plot (fun j k=>(a (M (N (R j))) k).raw):=pF fun _ r _ k=>((b.r r).a k).1
 have f:Plot (fun j k=>(a (M (N (R j))) k).port):=pF fun _ r _ k=>((b.r r).a k).2.1
 have h:=(Bundle.legal_pi (W:=W)).m i
 refine ⟨(((((((h.a g).a m).a x).a y).a d).a hx).a hy).a (plot_proof d.legal),
  (((((Port.legal_pi (H:=H) (q:=q)).m i).a g).a m).a f).a (plot_proof f.legal),?_⟩
 ·have e:=((Hom.legal_block (C:=H)).m i).a g
  refine pF fun _ r _ s=>pF fun _ t _ j=>?_
  have p:=(ip32 q).m j
  have v:=(b.r r).r t
  refine ((((e.r r).r t).a (pF fun _ u _ k=>?_)).a (pF fun _ u _ k=>?_)).a
   (pF fun _ u _ k=>?_)
  ·exact ((((y.r r).r t).r u).a k).a (p.r u)
  ·exact ((Port.legal_atPrime (H:=H) (q:=q)).m ((v.r u).a k).2.1).a (j.r u)
  ·exact (((((legal_sensor (W:=W) (q:=q)).m ((((x.r r).r t).r u).a k)).a ((((y.r r).r t).r u).a k)).a ((v.r u).a k)).a ((s.r t).r u)).a (j.r u)
lemma arrow_eval (i:I):
  (pi α hA hA' hα).Arrow (α i) (Hom.eval A i) (fun _=>Hom.eval _ i):=by
 refine ⟨Bundle.arrow_eval (fun k=>(α k).raw) i hA hA' (ls32 α hα),
  (fun j=>Hom.eval (fun k=>(α k).port.atPrime j) i),
  a3 (c3 (((Hom.legal_eval (C:=H)).a (lA I)).a (lA (inferInstance:G.Small I))) (lv32 α hα)) (k3 (lA i)),fun s j=> ?_⟩
 have y:=(f3 hA').a (lA (q.prime j))
 have v:=(lv32 α hα).a (lA j)
 have d:Lg (fun k=>(α k).sensor s j):=lF fun _ _ e=>
  (((((legal_sensor (W:=W) (q:=q)).m (hA.m e)).a (hA'.m e)).a (hα.m e)).a (lA s).plot).a (lA j).plot
 apply Hom.ext;intro x
 simp only [pi,Port.pi,Hom.comp_apply,Hom.eval_apply,Hom.eval_block y v d]
lemma arrow_single (i:I):
  (α i).Arrow (pi α hA hA' hα) (Hom.single A i)
   (fun p=>Hom.single (fun k=>A' k p) i):=by
 refine ⟨Bundle.arrow_single (fun k=>(α k).raw) i hA hA' (ls32 α hα),
  (fun j=>Hom.single (fun k=>(α k).port.atPrime j) i),
  a3 (c3 (((Hom.legal_single (C:=H)).a (lA I)).a (lA (inferInstance:G.Small I))) (lv32 α hα)) (k3 (lA i)),fun s j=> ?_⟩
 have y:=(f3 hA').a (lA (q.prime j))
 have v:=(lv32 α hα).a (lA j)
 have d:Lg (fun k=>(α k).sensor s j):=lF fun _ _ e=>
  (((((legal_sensor (W:=W) (q:=q)).m (hA.m e)).a (hA'.m e)).a (hα.m e)).a (lA s).plot).a (lA j).plot
 apply Hom.ext;intro x
 simp only [pi,Port.pi,Hom.comp_apply,Hom.block_single y v d]
end Label
instance:(q.curve W).HasPi where
 pi':=Label.pi
 legal_pi':=Label.legal_pi
 arrow_eval':=Label.arrow_eval
 arrow_single':=Label.arrow_single
end SQ.Correction
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Correction.Transfer
section
namespace SQ.Correction
open Growth NSA Tally HX
open scoped Classical
open Square Square.Curve
open HX.Obj
open scoped HX.Sizes
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{W:Curve C H t}{q:Correction t}
variable {X Y Z:C.Obj}{X' Y' Z':HPrime->H.Obj}
namespace Label
variable (a:q.Label W X X')(b:q.Label W Y Y')
lemma cost_image (g:HX.Hom a.port.total b.port.total)(U:X.Sub)(V:Y.Sub)
  (u:G.R)(hu: ∀s,(b.reading V s).leak (g.image (a.reading U s))<=u):
  l3 (t.h.v) (b.cost V) (a.cost U+u):=by
 have k:=penalty_image q.nn g _ (a.legal_reading_at U) _ (b.legal_reading_at V) u hu
 unfold cost
 have e:=vl32.mpr k
 simp only [Scale.R.val_add] at e
 exact bound31 b.port.tiny_error (sub_le_iff_le_add'.mpr e)
def peek (U:X.Sub) (s:q.samples):=a.port.peek a.raw (a.sensor s) U
lemma legal_peek:Lg (@peek G _ C _ H t W q):=by
 refine lF fun _ _ x=>pF fun _ B _ y=>pF fun _ D _ a=>
  pF fun _ E _ u=>pF fun _ F _ k=>?_
 have x:=(((x.r B).r D).r E).r F
 have y:=((y.r D).r E).r F
 have a:=(a.r E).r F
 have u:=u.r F
 exact ((((((Port.legal_peek (q:=q) (W:=W)).m a.2.1).a x).a y).a a.1).a (((((legal_sensor (W:=W) (q:=q)).m x).a y).a a).a k)).a u
lemma cost_map (g:a.port.Map b.port)(U:X.Sub)(V:Y.Sub)
  (h: ∀s i,b.peek V s i<=(g i).image (a.peek U s i))(hg:Lg g:=by solve_by_elim[lA,k3]):
  l3 (t.h.v) (b.cost V) (a.cost U):=by
 rw [← add_zero (a.cost U)]
 refine a.cost_image b (Hom.block g) U V 0 (fun s=> ?_)
 have:Lg X':=a.legal_hot
 have:Lg Y':=b.legal_hot
 refine le_of_eq (Sub.leak_eq_zero.mpr ?_)
 change Sub.pi (b.peek V s)<=(Hom.block g).image (Sub.pi (a.peek U s))
 have p:Lg (a.peek U s):=a.port.pk32 a.raw _ U (a.legal_sensor_at s)
 rw [Hom.image_block_pi a.port.legal₀ b.port.legal₀ hg p]
 exact Sub.pi_mono (h s) b.port.legal₀ (lF fun _ _ j=>((((Hom.legal_image (C:=H)).m
  (a.port.legal₀.m j)).a (b.port.legal₀.m j)).a (hg.m j)).a (p.m j))
variable [W.Sound]
lemma cost_cont {U V:X.Sub}(h:t.r.Tiny (V.leak U)):
  l3 (t.r.v) (a.cost V) (a.cost U):=by
 let u:=Scale.sum (fun _:q.Idx=>G.res t.bar*V.leak U)
 have hu:t.r.Tiny u:=by
  unfold u
  rw [Scale.sum_const]
  have rr {x:NSA.fixed Real}(m:t.r.Mod x):t.r.Mod (G.res x).val:=by
   have v:=m.mono (t.gaps.2.1.trans t.gaps.2.2).le
   exact mass32 v m (Scale.res_approx v)
  rw [mul_comm,mul_comm (G.res t.bar)]
  exact (h.mul_mod (rr t.bar_bounds.2)).mul_mod (rr (t.r.small_mod q.Idx))
 have k:=a.cost_image a (Hom.id _) U V u (fun s=>by
  have e:(Hom.id _).image (a.reading U s)=a.reading U s:=by apply Sub.ext;intro x;simp [Hom.mem_image]
  rw [e]
  exact a.port.read_leak a.raw _ V U (a.legal_sensor_at s))
 apply join31 (a:=(a.cost V).val) (b:=(a.cost U+u).val) (c:=u.val) (d:=0)
 ·exact Scale.Tiny.mono (G:=t.h) k t.gaps.2.1.le
 ·exact bound31 hu (by rw [sub_zero])
 ·rw [Scale.R.val_add]
  exact le_of_eq (by abel)
lemma tilt:a.raw.Tilt a.out where
 same_h:=rfl
 same_r:=rfl
 mod_gap U:=by
  rw [mark_out,mark]
  rw [Scale.R.val_sub,sub_right_comm,sub_self,zero_sub]
  exact (a.mod_cost U).neg
 cont {U V} h:=by
  have small {A B:X.Sub}(e:t.r.Tiny (A.delta B)):t.r.Tiny (A.leak B):=by
   intro v
   apply e
   apply Growth.Grow.trans v
   apply Growth.Grow.of_abs_le
   rw [abs_of_nonneg (vl32.mpr (A.leak_nonneg B))]
   exact (vl32.mpr (A.leak_le_delta B)).trans (le_abs_self _)
  have h₁:=small (A:=U) (B:=V) h
  have h₂:=small (A:=V) (B:=U) (by rwa [V.delta_comm U])
  rw [mark_out,mark_out,mark,mark]
  have v:=close31 (a.cost_cont h₂) (a.cost_cont h₁)
  unfold e3 at v ⊢
  simp only [Scale.R.val_sub] at *
  convert v using 1 <;> abel
lemma peek_graphOver {a:q.Label W X X'}{b:q.Label W Y Y'}
  {f:HX.Hom X Y}{g:a.port.Map b.port}{s:q.samples}
  (h:Carries a.raw (a.sensor s) b.raw (b.sensor s) f g) (U:X.Sub) (i:q.Idx):
  (a.prod b).peek (f.graphOver U) s i=(g i).graphOver (a.peek U s i):=by
 obtain ⟨f',sp,e⟩:= h.compat i
 change ((a.sensor s i).prod (b.sensor s i)).image
   ((Curve.Bundle.prod a.raw b.raw).red (q.prime i) (f.graphOver U)) =
  (g i).graphOver ((a.sensor s i).image (a.raw.red (q.prime i) U))
 rw [sp.graphOver,Hom.graphOver_eq_image,Hom.graphOver_eq_image, ← Hom.image_comp,
  ← Hom.image_comp]
 congr 1
 apply Hom.ext
 intro x
 simpa using Hom.congr e.symm x
lemma Compatible.cost_graphOver {a:q.Label W X X'}{b:q.Label W Y Y'}
  {f:HX.Hom X Y}(h:a.Compatible b f) (U:X.Sub):
  e3 (t.h.v) ((a.prod b).cost (f.graphOver U)) (a.cost U):=by
 obtain ⟨g,hg⟩:= h
 have l:Lg g:=(hg (Classical.ofNonempty)).legal
 have upper:=a.cost_map (a.prod b) (fun i=>(Hom.id _).pair (g i)) U (f.graphOver U)
  (fun s i=>by rw [peek_graphOver (hg s),Hom.graphOver_eq_image];exact le_rfl) (by
   have x:=a.port.legal₀
   exact a3 (a3 (a3 (a3 (c3 (Hom.legal_pair (C:=H)) x) x) b.port.legal₀) (c3 (Hom.legal_id (C:=H)) x)) l)
 have lower:=(a.prod b).cost_map a
  (fun i=>Hom.fst _ (b.port.atPrime i)) (f.graphOver U) U
  (fun s i=>by rw [peek_graphOver (hg s)];exact ((g i).fst_image_graphOver _).ge)
  (a3 (c3 (Hom.legal_fst (C:=H)) a.port.legal₀) b.port.legal₀)
 exact close31 upper lower
variable [C.Compact]
lemma affordable (U:X.Sub):
  t.r.Mod (a.out.d U)↔t.r.Mod (a.raw.d U):=
 a.tilt.affordable U
lemma degree {U:X.Sub}(h:t.r.Mod (a.raw.d U)):
  e3 (t.r.v) (a.out.d U) (a.raw.d U-a.cost U):=by
 have k:=a.tilt.degree h
 rw [mark_out,mark] at k
 unfold e3 at k ⊢
 simp only [Scale.R.val_sub] at k ⊢
 convert k using 1 <;> abel
lemma volume :
  e3 (t.r.v) (a.out.vol) (a.raw.vol-a.cost ⊤):=
 a.degree a.raw.mod_vol
lemma pole_affordable (f:HX.Hom X Y):
  t.r.Mod (a.out.pole b.out f)↔t.r.Mod (a.raw.pole b.raw f):=
 (a.out.pole_affordable b.out f).trans
  (((a.prod b).affordable f.graph).trans (a.raw.pole_affordable b.raw f).symm)
lemma pole_change {f:HX.Hom X Y}(hp:t.r.Mod (a.raw.pole b.raw f)):
  e3 (t.r.v) (a.out.pole b.out f) (a.raw.pole b.raw f+(a.prod b).cost f.graph-a.cost ⊤):=by
 have graph:=(a.prod b).degree ((a.raw.pole_affordable b.raw f).mp hp)
 change e3 (t.r.v) (a.out.vol-(a.prod b).out.d f.graph) (a.raw.vol-(a.prod b).raw.d f.graph+(a.prod b).cost f.graph-a.cost ⊤)
 have v:=Scale.Tiny.sub (G:=t.r) a.volume graph
 unfold e3
 unfold Scale.Tiny at v
 convert v using 1 <;> abel
lemma Compatible.pole {a:q.Label W X X'}{b:q.Label W Y Y'}
  {f:HX.Hom X Y}(h:a.Compatible b f)(hp:t.r.Mod (a.raw.pole b.raw f)):
  e3 (t.r.v) (a.out.pole b.out f) (a.raw.pole b.raw f):=by
 have graph:=h.cost_graphOver ⊤
 rw [Hom.graphOver_top] at graph
 have v:=Scale.Tiny.add (G:=t.r) (a.pole_change b hp) (Scale.Tiny.mono (G:=t.h) graph t.gaps.2.1.le)
 unfold e3
 unfold Scale.Tiny at v
 convert v using 1 <;> abel
end Label
end SQ.Correction
end
end OAI.NumberTheory.RankCircuits
end
