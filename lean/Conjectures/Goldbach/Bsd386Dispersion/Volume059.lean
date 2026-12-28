import Conjectures.Goldbach.Bsd386Dispersion.Volume046
import Conjectures.Goldbach.Bsd386Dispersion.Volume050
import Conjectures.Goldbach.Bsd386Dispersion.Volume052
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.Basic.NNReal.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Groupoid.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Topology.Algebra.Ring.Real
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2
open SharedCat H
variable {A:Arith}
namespace Tape
variable (T:Tape A) {X:A.C}
def slotSection (w:ℝ) (p:Profile) (s:Cut X):Cut (T.obj w ⊗ X):=
 T.Γ w s⊔cylL (T.kernel w p) X
def sweep (w:ℝ) (p:Profile) (s:Cut X):Cut (T.obj w ⊗ X):=
 ⨆ (v:ℝ) (P:Pole) (_:0≤P) (_:P.IsPin) (_:v=w+P.width),
  pullCut (T.incl w v P ▷ X) (T.slotSection v p s)
def induced (w:ℝ) (p q:Profile) (s:Cut X):Cut (T.obj w ⊗ X):=
 T.sweep w q s⊓cylL (T.kernel w p) X
end Tape
end BSD.P2
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith}
structure InducedOK (T:Tape A) (F:Level) {X:A.C}
  (w:ℝ) (p q:Profile) (s:Cut X):Prop where
 lo:cylL (T.kernel w q) X≤T.induced w p q s
 hi:T.induced w p q s≤cylL (T.kernel w p) X
 sections:T.Γ w s⊓cylL (T.kernel w p) X≤T.induced w p q s
 rational:Rational (T.induced w p q s)
 rank:size (T.induced w p q s) =
  size (cylL (T.kernel w q) X)+(q.mu-p.mu)*size s
 degree:cutDeg (T.induced w p q s)=cutDeg (cylL (T.kernel w q) X) +
  (cutDeg (T.kernel w p)-cutDeg (T.kernel w q))*size s +
  (q.nu-p.nu)*cutDeg s
 pull_radix (r:Nat.Primes) {v:ℝ} (hv:w≤v):
  pullCut (T.radix r w v ▷ X) (T.induced v p q s)=T.induced w p q s
 join {r:Profile} (hr:r.Regular F) (pr:p≤r) (rq:r≤q):
  sat (T.induced w p r s) =
   sat (T.induced w p q s)⊔sat (cylL (T.kernel w r) X)
end BSD.P2.Tape
end CurveBSD
end
namespace CurveBSD.BSD.H.Bundles.Degree
open BSD.SharedCat Filter Topology Set MeasureTheory
variable {X Y:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
 [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
 {D:Degree X} {E:Degree Y} {a b s t:ℝ}
section Bounds
structure Supported (D:Degree X) (a b:ℝ):Prop where
 put:D.put a=0
 call:D.call b=0
lemma wins_bot:D.Wins s ⊥ ↔ D.call s=0:=by simp [Wins,eq_comm]
lemma wins_top:D.Wins s ⊤ ↔ D.put s=0:=by rw [Wins,and_iff_right (rat_top _),put,sub_eq_zero,eq_comm]
variable (h:D.Supported a b)
include h
lemma Supported.mono (hs:s≤a) (ht:b≤t):D.Supported s t where
 put:=((D.put_mono hs).trans h.put.le).antisymm (D.put_nonneg _)
 call:=((D.call_anti ht).trans h.call.le).antisymm (D.call_nonneg _)
lemma Supported.tilt (p:Tilt X):
  (D.tilt p).Supported a (b+p.weight) where
 put:=by
  apply wins_top.mp
  apply wins_of_ge (rat_top _)
  rw [tilt_val _ _ (rat_top _)]
  apply call_le
  intro x hx
  rw [tilt_rat] at hx
  rw [tilt_val _ _ hx]
  linarith only [p.score_mono (le_top:x≤⊤),le_call hx a,(wins_top.mpr h.put).2]
 call:=by
  apply le_antisymm _ (call_nonneg _ _)
  apply call_le
  intro x hx
  rw [tilt_rat] at hx
  rw [tilt_val _ _ hx]
  have g:=p.score_sub_le x ⊥
  simp [dirDist] at g
  linarith only [g,(le_call hx b).trans h.call.le]
end Bounds
section Interval
variable {x y:X} [Fact (x≤y)]
lemma supported_interval (hx:D.Wins b x) (hy:D.Wins a y):
  (D.interval hx.rat hy.rat).Supported a b where
 call:=by
  apply le_antisymm _ (call_nonneg _ _)
  apply interval_call_le
  intro z h k hz
  linarith only [le_call hz b,hx.2]
 put:=by
  apply wins_top.mp (wins_of_ge (rat_top _) _)
  rw [interval_top,size_Icc,Icc.coe_top]
  apply interval_call_le
  intro z h k hz
  linarith only [le_call hz a,hy.2]
variable [CompleteSpace X] [CompleteSpace Y]
lemma Supported.via (f:X → Y) {r:ℝ} [Fact (f x≤f y)] {hx:D.Rat x} {hy:D.Rat y}
  (h:(D.interval hx hy).Supported a b)
  (fx:E.Rat (f x)) (fy:E.Rat (f y))
  (dx:E.val (f x)=r*D.val x) (dy:E.val (f y)=r*D.val y)
  (sx:size (f x)=r*size x) (sy:size (f y)=r*size y)
  (upper : ∀ p s,(E.tilt (Tilt.via p f)).call s≤r*(D.tilt p).call s):
  (E.interval fx fy).Supported a b:=by
 have c (s:ℝ):(E.interval fx fy).call s≤r*(D.interval hx hy).call s:=by
  have k:=le_of_tendsto_of_tendsto' (gate_limit fx fy s)
   ((gate_limit hx hy s).const_mul r) (fun n ↦ by
    have H:=upper (gate x y n) (s+n)
    rw [show (gate x y n).via f=gate (f x) (f y) n from rfl] at H
    rw [sx]
    linarith only [H])
  rw [sx,dx] at k
  linarith only [k]
 constructor
 · apply le_antisymm _ (put_nonneg _ _)
   rw [Degree.put,interval_top,size_Icc,Icc.coe_top,sx,sy,dx,dy]
   have k:=c a
   rw [← (wins_top.mpr h.put).2,interval_top,size_Icc,Icc.coe_top] at k
   linarith only [k]
 · apply le_antisymm _ (call_nonneg _ _)
   simpa [h.call] using c b
end Interval
section Conv
variable {X' Y':Type*} [Lattice X'] [BoundedOrder X'] [MetricSpace X'] [LengthLattice X']
 [Lattice Y'] [BoundedOrder Y'] [MetricSpace Y'] [LengthLattice Y']
 [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y']
 {D':Degree X'} {E':Degree Y'} {δ η:ℝ}
end Conv
section Bins
def slope (D:Degree X) (x y:X):=(D.val y-D.val x)/(size y-size x)
structure Bins (D:Degree X) where
 n:ℕ
 p:ℕ → X
 bot:p 0=⊥
 top:p n=⊤
 lt {i:ℕ}:i<n → p i<p (i+1)
 rat (i:ℕ):D.Rat (p i)
 dec {i j}:i<j → j<n → D.slope (p j) (p (j+1))<D.slope (p i) (p (i+1))
namespace Bins
variable (B:D.Bins) {i j:ℕ}
def len (i:ℕ):=size (B.p (i+1))-size (B.p i)
def mid (i:ℕ):=D.slope (B.p i) (B.p (i+1))
lemma mid_dec (h:i<j) (k:j<B.n):B.mid j<B.mid i:=B.dec h k
lemma mid_anti (h:i≤j) (k:j<B.n):B.mid j≤B.mid i:=by
 rcases h.eq_or_lt with rfl | h
 · exact le_rfl
 exact (B.mid_dec h k).le
lemma len_pos (h:i<B.n):0<B.len i:=
 sub_pos.mpr (size_strictMono (B.lt h))
lemma len_mid (h:i<B.n):
  B.len i*B.mid i=D.val (B.p (i+1))-D.val (B.p i):=
 mul_div_cancel₀ _ (B.len_pos h).ne'
lemma sum_len (j:ℕ) : ∑ i∈Finset.range j,B.len i=size (B.p j):=by
 simp [len,Finset.sum_range_sub (fun i ↦ size (B.p i)),B.bot]
lemma sum_len_mid (h:j≤B.n):
  ∑ i∈Finset.range j,B.len i*B.mid i=D.val (B.p j):=by
 rw [Finset.sum_congr rfl (fun i hi ↦ B.len_mid ((Finset.mem_range.mp hi).trans_le h)),
  Finset.sum_range_sub (fun i ↦ D.val (B.p i)),B.bot]
 simp
lemma call_le (s:ℝ) (k:j≤B.n):
  ∑ i∈Finset.range j,B.len i*max (B.mid i-s) 0≤D.call s:=by
 induction j with
 | zero => simpa using D.call_nonneg s
 | succ j ih =>
   rcases le_total (B.mid j) s with h | h
   · rw [Finset.sum_range_succ,max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero]
     exact ih (by omega)
   have w (i:ℕ) (hi:i∈Finset.range (j+1)):
     B.len i*max (B.mid i-s) 0=B.len i*B.mid i-s*B.len i:=by
    rw [max_eq_left (sub_nonneg.mpr <| h.trans (B.mid_anti (Nat.lt_succ_iff.mp
     (Finset.mem_range.mp hi)) k))]
    ring
   rw [Finset.sum_congr rfl w,Finset.sum_sub_distrib, ← Finset.mul_sum,sum_len_mid _ k,sum_len]
   exact le_call (B.rat _) s
lemma le_conv [CompleteSpace X] [CompleteSpace Y] (E:Degree Y) (s:ℝ):
  ∑ i∈Finset.range B.n,B.len i*E.call (s-B.mid i)≤D.conv E s:=by
 let f (i:ℕ) (t:ℝ):=B.len i*max (t-(s-B.mid i)) 0
 have fi : ∀ i∈Finset.range B.n,Integrable (f i) E.law:=
  fun i _ ↦ (E.integrable_call _).const_mul _
 have eq (i:ℕ):B.len i*E.call (s-B.mid i) = ∫ t,f i t ∂E.law:=by
  rw [← E.integral_call, ← integral_const_mul]
 rw [Finset.sum_congr rfl (fun i _ ↦ eq i), ← integral_finsetSum _ fi]
 apply integral_mono (integrable_finsetSum _ fi) (D.conv_integrable E s)
 intro t
 simp only [f,show ∀ u:ℝ,t-(s-u)=u-(s-t) from fun u ↦ by ring]
 exact B.call_le _ le_rfl
structure Fine (a b ε:ℝ):Prop where
 lower {i:ℕ}:i<B.n → a≤B.mid i
 upper {i:ℕ}:i<B.n → B.mid i≤b
 supported {i:ℕ} [Fact (B.p i≤B.p (i+1))]:i<B.n →
  (D.interval (B.rat i) (B.rat (i+1))).Supported (B.mid i-ε) (B.mid i+ε)
end Bins
namespace BinConstruction
structure Cell (D:Degree X) (b ε:ℝ) (x y:X):Prop where
 lt:x<y
 upper:D.slope x y≤b
 supported [Fact (x≤y)] (hx:D.Rat x) (hy:D.Rat y):
  (D.interval hx hy).Supported (D.slope x y-ε) (D.slope x y+ε)
structure Path (D:Degree X) (b ε:ℝ) where
 n:ℕ
 p:ℕ → X
 bot:p 0=⊥
 rat (i:ℕ):D.Rat (p i)
 cell {i:ℕ}:i<n → Cell D b ε (p i) (p (i+1))
 dec {i j}:i<j → j<n → D.slope (p j) (p (j+1))<D.slope (p i) (p (i+1))
variable {ε:ℝ} (P:Path D b ε)
private def low (s:ℝ):=
 ∀ i,i<P.n → s≤D.slope (P.p i) (P.p (i+1))
private def here (s:ℝ):=
 P.p P.n=D.level s∧low P s
private def range:Set X:={x | ∃ i≤P.n,P.p i=x}
variable [CompleteSpace X]
private lemma step (hs:s≤b) (hp:D.Wins s (P.p P.n)) (hl:low P s)
  (heq:0<P.n → P.p P.n=D.level s)
  (ht : t ≤ s) (he : s - t ≤ ε) :
  ∃ Q:Path D b ε,here Q t∧range P⊆range Q:=by
 let x:=P.p P.n
 let y:=D.level t
 have xy:x≤y:=hp.le_level.trans (D.level_anti ht)
 rcases xy.eq_or_lt with eq | lt
 · exact ⟨P,⟨eq,fun i hi ↦ ht.trans (hl i hi)⟩,Subset.rfl⟩
 change D.Wins s x at hp
 have hy:D.Wins t y:=D.wins_level t
 have pos:=sub_pos.mpr (size_strictMono lt)
 have lo:t≤D.slope x y:=by
  apply (le_div_iff₀ pos).mpr
  linarith only [hy.2,le_call hp.rat t]
 have up : D.slope x y ≤ s := by
  apply (div_le_iff₀ pos).mpr
  linarith only [hp.2,le_call hy.rat s]
 have dec (i:ℕ) (hi:i<P.n):
   D.slope x y<D.slope (P.p i) (P.p (i+1)):=by
  apply lt_of_lt_of_le _ (hl i hi)
  by_contra! h
  apply lt.not_ge
  rw [show x=D.level s from heq (by omega)]
  apply Wins.le_level
  apply wins_of_ge hy.rat
  linarith only [hp.2,(le_div_iff₀ pos).mp h]
 let p (i:ℕ):=if i≤P.n then P.p i else y
 have old (i:ℕ) (hi:i≤P.n):p i=P.p i:=ite_eq_left hi
 have endp:p (P.n+1)=y:=ite_eq_right (by omega)
 refine ⟨⟨P.n+1,p,(old 0 (Nat.zero_le _)).trans P.bot,?_,?_,?_⟩,⟨endp,?_⟩,?_⟩
 · intro i
   unfold p
   split
   · exact P.rat i
   · exact hy.rat
 · intro i hi
   rw [old i (by omega)]
   rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|h
   · rw [endp]
     exact ⟨lt,up.trans hs,fun _ _ ↦ (supported_interval hp hy).mono
      (by linarith only [up,he]) (by linarith only [lo,he])⟩
   · rw [old _ h]; exact P.cell h
 · intro i j hij hj
   rw [old i (by omega),old (i+1) (by omega),old j (by omega)]
   rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|h
   · rw [endp]; exact dec _ hij
   · rw [old _ h]; exact P.dec hij h
 · intro i hi
   change i<P.n+1 at hi
   change t≤D.slope (p i) (p (i+1))
   rw [old i (by omega)]
   rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|h
   · rw [endp]; exact lo
   · rw [old _ h]; exact ht.trans (hl i h)
 · rintro _ ⟨i,hi,rfl⟩
   exact ⟨i,hi.trans (Nat.le_succ _),old i hi⟩
private theorem lower (he : 0 < ε) (hs : s ≤ b) (hp : here P s) (ht : t ≤ s) :
  ∃ Q:Path D b ε,here Q t∧range P⊆range Q:=by
 obtain ⟨n,hn⟩:=Archimedean.arch (s-t) he
 induction n generalizing t with
 | zero =>
   rw [zero_smul,sub_nonpos] at hn
   exact ⟨P,ht.antisymm hn ▸ hp,Subset.rfl⟩
 | succ n ih =>
   rw [succ_nsmul] at hn
   obtain ⟨Q,hq,k⟩:=ih (t:=min s (t+ε)) (min_le_left ..) (by
    rcases min_choice s (t+ε) with h|h <;> rw [h]
    · rw [sub_self]; exact nsmul_nonneg he.le n
    · linarith)
   obtain ⟨R,hr,l⟩:=step Q ((min_le_left s (t+ε)).trans hs)
    (by rw [hq.1]; exact D.wins_level _) hq.2 (fun _ ↦ hq.1)
    (le_min ht (by linarith)) (by linarith only [min_le_right s (t+ε)])
   exact ⟨R,hr,k.trans l⟩
end BinConstruction
open BinConstruction
lemma Supported.bins [CompleteSpace X] (h:D.Supported a b) (t:ℝ) {ε:ℝ} (he:0<ε):
  ∃ B:D.Bins,B.Fine a b ε ∧ ∃ j≤B.n,B.p j=D.level t:=by
 have l:D.level a=⊤:=top_unique (wins_top.mpr h.put).le_level
 have r (s:ℝ) (hs:b<s):D.level s=⊥:=
  bot_unique ((D.level_le_strict hs).trans (wins_bot.mpr h.call).strict_le)
 rcases lt_or_ge b a with hab|hab
 · have e:(⊥:X)=⊤:=(r a hab).symm.trans l
   let B:D.Bins:=⟨0,fun _ ↦ ⊥,rfl,e,by omega,fun _ ↦ D.rat_bot,by omega⟩
   exact ⟨B,⟨by simp [B],by simp [B],by simp [B]⟩,0,Nat.zero_le _,
    bot_unique (le_top.trans e.ge) |>.symm⟩
 let O:BinConstruction.Path D b ε:=
  ⟨0,fun _ ↦ ⊥,rfl,fun _ ↦ D.rat_bot,by omega,by omega⟩
 obtain ⟨P,hp,-⟩:=step O le_rfl (wins_bot.mpr h.call) (by simp [low,O])
  (by simp [O]) le_rfl (by linarith)
 have k:=min_le_left b (max a t)
 obtain ⟨Q,hq,-⟩:=BinConstruction.lower P he le_rfl hp k
 obtain ⟨R,hr,incl⟩:=BinConstruction.lower Q he k hq (le_min hab (le_max_left ..))
 let B:D.Bins:=⟨R.n,R.p,R.bot,hr.1.trans l,fun h ↦ (R.cell h).lt,R.rat,R.dec⟩
 refine ⟨B,⟨fun h ↦ hr.2 _ h,fun h ↦ (R.cell h).upper,
  fun h ↦ (R.cell h).supported _ _⟩, ?_⟩
 rcases lt_or_ge b t with h | h
 · exact ⟨0,Nat.zero_le _,B.bot.trans (r t h).symm⟩
 rcases le_total t a with g | g
 · exact ⟨B.n,le_rfl,B.top.trans (top_unique (l.ge.trans (D.level_anti g))).symm⟩
 rw [max_eq_right g,min_eq_right h] at hq
 exact incl ⟨Q.n,le_rfl,hq.1⟩
end Bins
end CurveBSD.BSD.H.Bundles.Degree
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2.H.BitDeck
open CategoryTheory CategoryTheory Limits MeasureTheory ProbabilityTheory Set Filter
open scoped ZeroObject
variable {A:Arith}
private lemma quantile (μ:Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
  (x:ℝ) (hx:0<x) (hx':x<1) : ∃ a,μ.real (Ici a)=x:=by
 let f (a:ℝ) := ∫ _y in Ici a,(1:ℝ) ∂μ
 have h:Tendsto f atBot (nhds 1):=by
  simpa [f,Measure.real,Function.comp_def] using
   (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Ici_atBot μ)
 have h':Tendsto f atTop (nhds 0):=tendsto_integral_Ici_zero tendsto_id
 obtain ⟨a,ha⟩:=(h.eventually (lt_mem_nhds hx')).exists
 obtain ⟨b,hab,hb⟩:=((eventually_ge_atTop a).and (h'.eventually (gt_mem_nhds hx))).exists
 have hc:ContinuousOn f (Ici a):=
  (integrable_const _).integrableOn.continuousOn_Ici_primitive_Ici
 obtain ⟨c,_,h⟩:=intermediate_value_Icc' hab (hc.mono Icc_subset_Ici_self)
  (show x∈_ from ⟨le_of_lt hb,le_of_lt ha⟩)
 exact ⟨c,by simpa [f] using h⟩
theorem exists_neutral (D : BitDeck A) {m : ℝ} (hm : 0 ≤ m) :
  ∃ X:A.C,Neutral X∧mass X=m:=by
 rcases hm.eq_or_lt with e | h
 · exact ⟨0,inferInstance,mass_zero.trans e⟩
 obtain ⟨n,hn⟩:=exists_nat_gt m
 have hn':(0:ℝ)<n:=h.trans hn
 let v:=(Real.log (Nat.card Bool)).toNNReal
 have hv:v≠0:=(Real.toNNReal_pos.mpr (Real.log_pos (by simp))).ne'
 have:=nullSingletonClass_gaussianReal (μ:=0) hv
 obtain ⟨a,ha⟩:=quantile (gaussianReal 0 v) (m/n) (div_pos h hn') ((div_lt_one hn').mpr hn)
 let U:=(D.minus Bool).level a
 have hu:Clear U:=D.minus_hyaline Bool a
 have:=hu.neutral
 have hm':mass (sat U:A.C)=m/n:=by
  rw [hu.rational.mass_sat, ← Score.law_Ici,D.minus_law]
  exact ha
 refine ⟨⨁ fun _:Fin n => (sat U:A.C),inferInstance,?_⟩
 simp [mass_biproduct,hm',mul_div_cancel₀ _ hn'.ne']
end CurveBSD.BSD.P2.H.BitDeck
end
noncomputable section
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Probe
open H SharedCat
variable {A:Arith}
variable {X M:A.C}
def fold (X:A.C):X ⊞ X ⟶ X:=biprod.desc (𝟙 _) (𝟙 _)
def both (S T:Subobject X):Subobject (X ⊞ X):=
 S.push biprod.inl⊔T.push biprod.inr
variable (S T:Subobject X) (f:X ⟶ M)
open Subobject
lemma both_deg:subdeg (both S T)=subdeg S+subdeg T:=by
 let i:=S.push (biprod.inl (Y:=X))
 let j:=T.push (biprod.inr (X:=X))
 have h:j≤pull biprod.fst ⊥:=by
  rw [← push_le_iff_le_pull,← push_comp,biprod.inr_fst,push_zero]
 have e:i⊓j=⊥:=by
  apply bot_unique
  apply (inf_le_inf_left i h).trans
  rw [← push_inf_pull, ← pull_comp,biprod.inl_fst,pull_id,inf_bot_eq,push_bot]
 simpa only [both,e,subdeg_bot,add_zero,i,j,subdeg_push_mono] using subdeg_modular i j
lemma both_fold:(both S T).push (fold _)=S⊔T:=by
 simp [both,push_sup, ← push_comp,fold]
variable [Neutral X] [Bundle M]
private lemma loss {V:Subobject M} {d:Depth A} (h:V≤d.down M):
  size (liftCut V)*d.cost≤cutDeg (liftCut V)-subdeg V:=by
 have e:V.push (d.π M)=⊥:=
  bot_unique (by rw [push_le_iff_le_pull,pull_bot,d.kernel_π]; exact h)
 have r:=d.loss_le V
 rwa [e,dirDist,inf_bot_eq,size_bot,sub_zero,d.size_spec (rational_liftCut V)] at r
lemma charge (D:Cut X) {ν:ℝ} (hp:0<ν)
  (price : ∀ Z:Cut X,Rational Z → Z≤pullCut f ⊥ → cutDeg Z+ν*dirDist Z D≤0)
  (w:ℝ) (d:Depth A) (hS:S.push f≤d.down _) (hT:T.push f≤d.down _):
  ν*dirDist (liftCut S⊔liftCut T) D ≤
   P2.H.mass M*(ν+(w-d.cost)⁺)+deviation M w-(subdeg S+subdeg T):=by
 rw [← liftCut_sup, ← both_deg]
 let C:=both S T
 let U:=fold X ≫ f
 let K:=C⊓kernelSubobject U
 let V:=C.push U
 let L:=liftCut V
 let l:=size L
 have img:V=(S⊔T).push f:=by rw [← both_fold, ← push_comp]
 have upper:cutDeg L + -w*l≤deviation M w:=
  ((rational_liftCut V).le_H0 _).trans (H0_le_deviation ..)
 have lower:l*d.cost≤cutDeg L-(subdeg C-subdeg K):=by
  have low:l*d.cost≤cutDeg L-subdeg V:=
   loss (by rw [img,push_sup]; exact sup_le hS hT)
  rwa [← subdeg_push]
 let Z:=liftCut (K.push (fold X))
 have profit:subdeg K≤cutDeg Z:=
  (subdeg_le_push ..).trans (subdeg_le_cutDeg _)
 let Y:=liftCut (S⊔T)
 have zk:Z=Y⊓pullCut f ⊥:=by
  unfold Z Y K U C
  rw [← pull_bot,pull_comp,push_inf_pull,both_fold,liftCut_inf,liftCut_pull,liftCut_bot]
 have codim:dirDist Y Z=l:=by
  unfold l L Y
  rw [img,liftCut_push,pushCut,size_push_eq_dirDist,zk,pullCut,pull_bot]
  rw [dirDist,dirDist, ← inf_assoc,inf_idem]
 have pay:=price Z (rational_liftCut _) (by rw [zk]; exact inf_le_right)
 have triangle:=mul_le_mul_of_nonneg_left (dirDist_triangle Y Z D) hp.le
 rw [codim] at triangle
 have use : l * (ν + (w-d.cost)) ≤ P2.H.mass M * (ν + (w-d.cost)⁺) :=
  mul_le_mul_of_nonneg ((size_mono (show L≤⊤ from le_top)).trans (by rw [size_top]; exact le_rfl))
   (add_le_add_right (le_posPart _) _) (size_nonneg L) (add_nonneg hp.le (posPart_nonneg _))
 linarith only [triangle,use,pay,profit,lower,upper]
lemma charge_lim (D:Cut X) {ν:ℝ} (hp:0<ν)
  (price : ∀ Z:Cut X,Rational Z → Z≤pullCut f ⊥ → cutDeg Z+ν*dirDist Z D≤0)
  (w:ℝ) {d:ℝ → Depth A} {fee r:ℝ} (limit:Tendsto (fun n => (d n).cost) atTop (𝓝 fee))
  {X₁ X₂:ℝ → Subobject X}
  (rank : ∀ n,dirDist (liftCut (X₁ n)⊔liftCut (X₂ n)) D=r)
  (cheap₁:Tendsto (fun n => subdeg (X₁ n)) atTop (𝓝 0))
  (cheap₂:Tendsto (fun n => subdeg (X₂ n)) atTop (𝓝 0))
  (falls₁ : ∀ᶠ n in atTop,(X₁ n).push f≤(d n).down M)
  (falls₂ : ∀ᶠ n in atTop,(X₂ n).push f≤(d n).down M):
  ν * r ≤ P2.H.mass M * (ν + (w - fee)⁺) + deviation M w := by
 have lim:=(((((limit.const_sub w).max (tendsto_const_nhds (x:=0))).const_add ν).const_mul
  (P2.H.mass M)).add_const (deviation M w)).sub (cheap₁.add cheap₂)
 rw [add_zero,sub_zero] at lim
 refine ge_of_tendsto lim ?_
 filter_upwards [falls₁,falls₂] with n i j
 rw [← rank n]
 exact charge _ _ f D hp price w _ i j
end BSD.P2.Edges.Probe
end CurveBSD
end
section
namespace CurveBSD.BSD.H.Packet
open scoped RealInnerProductSpace
structure Toll (B:Sector → ℝ) (fee:ℝ):Prop where
 fee_nonneg:0≤fee
 nonneg (c):0≤B c
 small (c:Sector):c.share=0 → B c=0
 cut (c) {v}:v≠0 → B (c.cut v)+B (c.cut (-v))≤B c
 merge (c) {v}:v≠0 → B c≤B (c.cut v)+B (c.cut (-v))+fee*c.share
 erase {c d:Sector} (axis:d.axis=c.axis)
  (sub : ∀ v∈d.dirs,v≠0 → v∈c.dirs)
  (share:d.share=c.share):B d≤B c
namespace Port
variable {τ:Dial} (p:Port τ) (S:Surface) {I:Band} {a s:ℝ}
lemma doubled {q c} (ha : 0 < a) (hs : 0 ≤ s) (hi : Mild I)
  (hq:S.feasible ((p.req a I c).resize (2*p.n)) q):
  p.bill S a s I c≤Φ a (S.floor (p.req a I c) a+s) q +
   s*(p.req a I c).U S.d+2*s*S.d*c.share:=by
 have r:=p.regular ha hi c
 have r':((p.req a I c).resize (2*p.n)).Regular:=by
  obtain ⟨n,t,h,d,b⟩:=r
  exact ⟨mul_pos (by decide) n,t,h,dvd_mul_of_dvd_right d _,b⟩
 apply (S.trimmed ha.le hs hq r' (by decide:2≤3) (n:=p.n) le_rfl).trans
 apply add_le_add le_rfl
 change s*c.share*S.d*Real.log (3:ℕ)≤_
 push_cast
 have d:=S.pos
 have w:=c.share_nonneg
 linear_combination (s*S.d*c.share)*log3_high
lemma toll (ha : 0 < a) (hs : 0 ≤ s) (hi : Mild I) :
  Toll (p.bill S a s I) (2*s*S.d):=by
 have add (c:Sector) {v} (hv:v≠0):
   (p.req a I (c.cut v)).U S.d+(p.req a I (c.cut (-v))).U S.d =
   (p.req a I c).U S.d:=by
  simp only [p.ideal S ha,vol, ← add_mul, ← mul_add,c.share_cut_add hv]
 have nn:=p.nonneg S ha.le hs I
 refine ⟨mul_nonneg (by positivity) S.pos.le,nn,?_,?_,?_,?_⟩
 · intro c hc
   refine le_antisymm ((S.bill_upper ha.le hs p.safe).trans ?_) (nn c)
   simp [req,hc]
 · intro c v hv
   refine S.le_bill p.safe fun q h => Surface.close a fun ε he => ?_
   obtain ⟨x,y,u,w,e,g⟩:=S.cut h v he
   change S.feasible (p.req a I (c.cut v)) x at u
   change S.feasible (p.req a I (c.cut (-v))) y at w
   apply (add_le_add (S.bill_le ha.le hs u) (S.bill_le ha.le hs w)).trans
   rw [S.cost_regular h (p.regular ha hi c),S.cost_regular u (p.regular ha hi _),
    S.cost_regular w (p.regular ha hi _)]
   simp only [p.floor S ha,Φ]
   linear_combination a*g+s*(add c hv)-(I.mass/S.d+s)*e
 · intro c v hv
   refine Surface.close (a+2) fun ε he => ?_
   obtain ⟨x,u,l⟩:=S.near_bill (r:=p.req a I (c.cut v)) a s p.safe he
   obtain ⟨y,w,r⟩:=S.near_bill (r:=p.req a I (c.cut (-v))) a s p.safe he
   obtain ⟨q,h,e,g⟩:=S.merge_cut (r:=p.req a I c) hv u w he
   apply (p.doubled S ha hs hi h).trans
   rw [S.cost_regular u (p.regular ha hi _)] at l
   rw [S.cost_regular w (p.regular ha hi _)] at r
   simp only [p.floor S ha,Φ,bill] at l r ⊢
   linear_combination l+r+a*g-s*(add c hv)-(I.mass/S.d+s)*e
 · intro c d axis sub share
   refine S.le_bill p.safe fun q h => (S.bill_le ha.le hs (S.restrict_wide h axis sub)).trans_eq ?_
   simp only [Surface.cost,req,Request.X,Request.D,Request.U,Request.width,share]
end Port
namespace Sector
variable {c d:Sector} {v:Base} {q:Plane}
open scoped Classical in
def meet (c d:Sector):Sector:=⟨c.axis,c.dirs∪d.dirs⟩
lemma mem_dirs_meet:v∈(c.meet d).dirs ↔ v∈c.dirs∨v∈d.dirs:=by simp [meet]
lemma region_meet (axis:d.axis=c.axis):
  (c.meet d).region=c.region∩d.region:=by
 ext
 simp only [region,Set.mem_inter_iff,Set.mem_ofPred_eq,mem_dirs_meet,
  or_imp,forall_and,show (c.meet d).axis=c.axis from rfl,axis]
 tauto
lemma mono (axis:d.axis=c.axis) (sub:d.region⊆c.region):
  d.share≤c.share:=
 share_mono fun _ h => ⟨sub h,by rw [axis]⟩
lemma cut_meet (c d:Sector) (v):(c.meet d).cut v=(c.cut v).meet d:=by
 refine Sector.ext rfl ?_
 ext; simp [mem_dirs_meet,or_assoc]
lemma impossible (hv:v≠0) (h:v∈c.dirs) (g : -v∈c.dirs):
  c.share=0:=by
 have same {d} (m:d∈c.dirs):c.cut d=c:=by
  refine Sector.ext rfl ?_
  ext u
  exact (c.mem_dirs_cut _ _).trans (or_iff_right_of_imp fun e => e ▸ m)
 have k:=c.share_cut_add hv
 rw [same h,same g] at k
 linarith
end Sector
namespace Toll
variable {B:Sector → ℝ} {fee:ℝ} (u:Toll B fee)
include u
lemma cut_le (c:Sector) (v):B (c.cut v)≤B c:=by
 by_cases hv:v≠0
 · exact le_trans (le_add_of_nonneg_right (u.nonneg _)) (u.cut c hv)
 have:v=0:=not_not.mp hv
 subst v
 refine u.erase rfl ?_ ?_
 · intro d m n
   exact ((c.mem_dirs_cut _ _).mp m).resolve_left n
 · have r:(c.cut 0).region=c.region:=by ext; simp [Sector.mem_cut]
   exact le_antisymm (Sector.mono rfl r.subset) (Sector.mono rfl r.ge)
lemma meet_le (c d:Sector):B (c.meet d)≤B c:=by
 classical
 rcases d with ⟨e,F⟩
 induction F using Finset.induction with
 | empty =>
   have:c.meet ⟨e,∅⟩=c:=by simp [Sector.meet]
   rw [this]
 | @insert v F _ ih =>
   have:c.meet ⟨e,insert v F⟩=(c.meet ⟨e,F⟩).cut v:=by
    refine Sector.ext rfl ?_
    ext
    simp only [Sector.mem_dirs_meet,Sector.mem_dirs_cut,Finset.mem_insert]
    tauto
   rw [this]
   exact (u.cut_le ..).trans ih
lemma mono {c d:Sector} (axis:d.axis=c.axis) (sub:d.region⊆c.region):
  B d≤B c:=by
 apply le_trans _ (u.meet_le c d)
 have a:d.axis=(c.meet d).axis:=axis
 have r:=(Sector.region_meet axis).trans (Set.inter_eq_self_of_subset_right sub)
 exact u.erase a (fun _ m _ => Sector.mem_dirs_meet.mpr (Or.inr m))
  (le_antisymm (Sector.mono a r.ge) (Sector.mono a.symm r.le))
open scoped Classical in
private lemma tree {ι:Type} [Fintype ι] {d:ι → Sector}
  {w:ι → ℝ} (nw : ∀ i,0≤w i) (one : ∑ i,w i=1)
  {b:ℝ} (hb:0≤b)
  (cover : ∀ q:Plane,(∑ i,if q∈(d i).region then w i else 0)≤b)
  {D:List Base} {c:Sector} (axis : ∀ i,(d i).axis=c.axis)
  (ok : ∀ i v,v∈(d i).dirs → v≠0 →
   v∈D∨v∈c.dirs ∨ -v∈c.dirs):
  ∑ i,w i*B (c.meet (d i))≤b*B c+D.length*(fee*c.share):=by
 induction D generalizing c with
 | nil =>
   simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero]
   rcases (u.nonneg c).eq_or_lt with h|h
   · rw [← h,mul_zero]
     exact Finset.sum_nonpos (fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (nw i) ((u.meet_le ..).trans h.ge))
   obtain ⟨q,hq⟩:=c.share_pos_region
    (c.share_nonneg.lt_of_ne (fun z => h.ne' (u.small c z.symm)))
   apply le_trans _ (mul_le_mul_of_nonneg_right (cover q) h.le)
   rw [Finset.sum_mul]
   refine Finset.sum_le_sum fun i _ => ?_
   split
   · exact mul_le_mul_of_nonneg_left (u.meet_le ..) (nw i)
   rename_i nq
   have pos:0<horizontal (d i).axis q:=by rw [axis]; exact hq.1
   simp only [Sector.region,Set.mem_ofPred_eq,pos,true_and] at nq
   push Not at nq
   obtain ⟨v,m,g⟩:=nq
   have nz:v≠0:=by rintro rfl; simp at g
   have inside:=ok i v m nz
   simp only [List.not_mem_nil,false_or] at inside
   have opp:=inside.resolve_left (fun e => g.not_ge (hq.2 v e))
   rw [u.small _ (Sector.impossible nz (Sector.mem_dirs_meet.mpr (Or.inr m))
    (Sector.mem_dirs_meet.mpr (Or.inl opp))),mul_zero,zero_mul]
 | cons v D ih =>
   by_cases nz:v=0
   · subst v
     have left:=ih axis (by
      intro i v m q
      rcases ok i v m q with a|a
      · exact Or.inl ((List.mem_cons.mp a).resolve_left q)
      exact Or.inr a)
     rw [List.length_cons]
     exact left.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.le_succ _)) (mul_nonneg u.fee_nonneg c.share_nonneg)))
   have split (i):w i*B (c.meet (d i)) ≤
     w i*B ((c.cut v).meet (d i))+w i*B ((c.cut (-v)).meet (d i)) +
     w i*(fee*c.share):=by
    rw [← mul_add, ← mul_add, ← Sector.cut_meet, ← Sector.cut_meet]
    refine mul_le_mul_of_nonneg_left ((u.merge _ nz).trans (add_le_add le_rfl
     (mul_le_mul_of_nonneg_left (Sector.mono rfl ?_) u.fee_nonneg))) (nw i)
    rw [Sector.region_meet (axis i)]
    exact Set.inter_subset_left
   have leaf (s) (hs:v=s ∨ -v=s):=ih (c:=c.cut s) axis (by
    intro i w m q
    have h:=ok i w m q
    rw [List.mem_cons] at h
    rw [Sector.mem_dirs_cut,Sector.mem_dirs_cut]
    rcases h with ((rfl|_)|_) <;> tauto)
   apply (Finset.sum_le_sum (fun i _ => split i)).trans
   rw [Finset.sum_add_distrib,Finset.sum_add_distrib, ← Finset.sum_mul,
    one,List.length_cons,Nat.cast_add,Nat.cast_one]
   linear_combination leaf v (Or.inl rfl)+leaf (-v) (Or.inr rfl)+b*u.cut c nz +
    (D.length*fee)*c.share_cut_add nz
open scoped Classical in
lemma incidence {ι:Type} [Fintype ι] {w:ι → ℝ} (nw : ∀ i,0≤w i)
  (one : ∑ i,w i=1) (e:Axis) (n:ι → Axis) (l r:ℝ)
  {b:ℝ} (hb:0≤b)
  (cover : ∀ q:Plane,(∑ i,if q∈(Sector.slab e (n i) l r).region then w i else 0)≤b):
  ∑ i,w i*B (Sector.slab e (n i) l r) ≤
   b*B (.full e)+2*Fintype.card ι*fee:=by
 let L:=(Finset.univ:Finset ι).toList
 let D:=L.map (fun i => l•e.val-(n i).val) ++ L.map (fun i => (n i).val-r•e.val)
 have len:(D.length:ℝ)=2*Fintype.card ι:=by simp [D,L]; ring
 have h:=u.tree nw one hb cover (c := .full e) (D:=D) (fun _ => rfl) (by
  intro i v m _
  left
  rw [List.mem_append,List.mem_map,List.mem_map]
  rcases Sector.mem_dirs_slab.mp m with rfl|rfl
  · exact Or.inl ⟨i,by simp [L],rfl⟩
  · exact Or.inr ⟨i,by simp [L],rfl⟩)
 have eq (z):(Sector.full e).meet (.slab e z l r) = .slab e z l r:=by
  refine Sector.ext rfl ?_
  ext; simp [Sector.mem_dirs_meet]
 simpa only [eq,len,Sector.share_full,mul_one] using h
variable {e z:Axis}
lemma slab_split (orth:⟪e.val,z.val⟫=0) {l m r:ℝ} (low:l≤m) (high:m≤r):
  B (.slab e z l m)+B (.slab e z m r)≤B (.slab e z l r):=by
 let v:=z.val-m•e.val
 have ne:v≠0:=by
  have h:⟪v,z.val⟫=1:=by
   simp [v,inner_sub_left,real_inner_smul_left,orth,z.prop]
  intro bad
  simp [bad] at h
 apply le_trans _ (u.cut _ ne)
 refine add_le_add (u.mono rfl ?_) (u.mono rfl ?_)
 · intro q h
   refine (Sector.mem_cut _).mpr ⟨?_,h.2 v (Sector.mem_dirs_slab.mpr (Or.inr rfl))⟩
   rw [Sector.mem_slab] at h ⊢
   exact ⟨h.1,h.2.1,h.2.2.trans high⟩
 · intro q h
   refine (Sector.mem_cut _).mpr ⟨?_,h.2 _ (Sector.mem_dirs_slab.mpr (Or.inl (neg_sub ..)))⟩
   rw [Sector.mem_slab] at h ⊢
   exact ⟨h.1,low.trans h.2.1,h.2.2⟩
lemma slab_partition (orth:⟪e.val,z.val⟫=0) (f:ℕ → ℝ) (mono:Monotone f) (k:ℕ):
  ∑ i:Fin k,B (.slab e z (f i) (f (i.val+1)))≤B (.slab e z (f 0) (f k)):=by
 rw [Fin.sum_univ_eq_sum_range (fun i => B (.slab e z (f i) (f (i+1))))]
 induction k with
 | zero =>
   rw [Finset.sum_range_zero]
   exact u.nonneg _
 | succ k ih =>
   rw [Finset.sum_range_succ]
   exact (add_le_add ih le_rfl).trans (u.slab_split orth
    (mono (Nat.zero_le _)) (mono (Nat.le_succ _)))
end CurveBSD.BSD.H.Packet.Toll
end
section
open Filter
namespace CurveBSD.BSD.H.Packet
open Filter Topology MeasureTheory
structure Hood where
 f:Frame → ℝ
 cap:ℝ
 nonneg : ∀ u,0≤f u
 bounded : ∀ u,f u≤cap
namespace Hood
variable (g:Hood)
def env (u):=limsup g.f (𝓝 u)
lemma bdd (u):(𝓝 u).IsBoundedUnder (· ≤ ·) g.f:=
 ⟨g.cap,eventually_map.mpr (.of_forall g.bounded)⟩
lemma le_env (u):g.f u≤g.env u:=
 le_limsup_of_frequently_le (fun h => h.self_of_nhds le_rfl) (g.bdd u)
lemma env_le {u b} (h : ∀ᶠ v in 𝓝 u,g.f v≤b):g.env u≤b:=
 limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
  ⟨0,eventually_map.mpr (.of_forall g.nonneg)⟩) h
lemma usc:UpperSemicontinuous g.env:=by
 intro u b h
 obtain ⟨a,l,r⟩:=exists_between h
 have low:=eventually_lt_of_limsup_lt l (g.bdd u)
 filter_upwards [low.eventually_nhds] with v hv
 exact (g.env_le (hv.mono (fun _ => le_of_lt))).trans_lt r
lemma integrable:Integrable g.env haar:=
 (integrable_const g.cap).mono' g.usc.measurable.aestronglyMeasurable
  (.of_forall fun u => (Real.norm_of_nonneg ((g.nonneg u).trans (g.le_env u))).trans_le
   (g.env_le (.of_forall g.bounded)))
def mean := ∫ u,g.env u ∂haar
end Hood
def Receipt (X:Set ℝ) (m:ℝ) (F:Frame → ℝ → ℝ):Prop:=
 ∃ h:Frame → ℝ,Integrable h haar∧(∫ u,h u ∂haar)=m ∧
  ∀ u, ∀ x∈X,h u≤F u x
namespace Receipt
variable {X:Set ℝ} {m:ℝ} {F:Frame → ℝ → ℝ}
lemma shift (g:Hood) (s:Frame) (fee:ℝ)
  (h : ∀ u, ∀ x∈X, ∀ᶠ v in 𝓝 (u*s),g.f v≤F u x+fee):
  Receipt X (g.mean-fee) F:=by
 have i:Integrable (fun u => g.env (u*s)) haar:=(measurePreserving_mul_right haar s).integrable_comp_of_integrable g.integrable
 refine ⟨fun u => g.env (u*s)-fee,i.sub (integrable_const _), ?_, ?_⟩
 · rw [integral_sub i (integrable_const _),integral_mul_right_eq_self,integral_const]
   simp [Hood.mean]
 · exact fun u x hx => sub_le_iff_le_add.mpr (g.env_le (h u x hx))
lemma mono (r:Receipt X m F) {G} (h : ∀ u, ∀ x∈X,F u x≤G u x):
  Receipt X m G:=by
 obtain ⟨f,i,e,l⟩:=r
 exact ⟨f,i,e,fun u x hx => (l u x hx).trans (h u x hx)⟩
lemma scale (r:Receipt X m F) {a:ℝ} (ha:0≤a):
  Receipt X (a*m) (fun u x => a*F u x):=by
 obtain ⟨f,i,rfl,l⟩:=r
 exact ⟨_,i.const_mul a,integral_const_mul ..,fun u x hx =>
  mul_le_mul_of_nonneg_left (l u x hx) ha⟩
lemma sums {ι:Type} [Fintype ι] {m:ι → ℝ} {F:ι → Frame → ℝ → ℝ}
  (h : ∀ i,Receipt X (m i) (F i)):
  Receipt X (∑ i,m i) (fun u x => ∑ i,F i u x):=by
 choose f a e l using h
 refine ⟨fun u => ∑ i,f i u,integrable_finsetSum _ (fun i _ => a i), ?_, ?_⟩
 · rw [integral_finsetSum _ (fun i _ => a i)]
   simp_rw [e]
 · exact fun u x hx => Finset.sum_le_sum (fun i _ => l i u x hx)
lemma weighted {ι:Type} [Fintype ι] {F:ι → Frame → ℝ → ℝ}
  (h : ∀ i,Receipt X m (F i)) {w:ι → ℝ} (nn : ∀ i,0≤w i) (one : ∑ i,w i=1):
  Receipt X m (fun u x => ∑ i,w i*F i u x):=by
 simpa only [← Finset.sum_mul,one,one_mul] using
  sums (fun i => (h i).scale (nn i))
lemma fin {k} {F:Fin k → Frame → ℝ → ℝ} (h : ∀ i,Receipt X m (F i)):
  Receipt X (k*m) (fun u x => ∑ i,F i u x):=by
 simpa using sums h
lemma average {b δ:ℝ} (hd:0<δ)
  (claims : ∀ a t,0≤a → a≤t → t≤1 → t≤a+δ → Receipt (Set.Icc a t) m F)
  (bound : ∀ u, ∃ f:ℝ → ℝ,
   IntervalIntegrable f volume 0 1 ∧
   (∫ x in (0:ℝ)..1,f x)≤b∧(∀ x∈Set.Icc 0 1,F u x≤f x)):
  m≤b:=by
 choose f i w p using bound
 have int u {a t} (ha:0≤a) (h:a≤t) (ht:t≤1):
   IntervalIntegrable (f u) volume a t:=
  (i u).mono_set (by
   rw [Set.uIcc_of_le h,Set.uIcc_of_le zero_le_one]
   exact Set.Icc_subset_Icc ha ht)
 have all (n:ℕ) {t} (ht:0≤t) (ht1:t≤1) (htn:t≤n*δ):
   ∃ h:Frame → ℝ,Integrable h haar∧(∫ u,h u ∂haar)=t*m ∧
    ∀ u,h u ≤ ∫ x in (0:ℝ)..t,f u x:=by
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at htn
    rw [le_antisymm htn ht]
    exact ⟨fun _ => 0,integrable_const _,by simp,by simp⟩
  | succ n ih =>
    let a:=min t (n*δ)
    have l:0≤a:=le_min ht (by positivity)
    have r:a≤t:=min_le_left ..
    obtain ⟨h,hi,he,hp⟩:=ih l (r.trans ht1) (min_le_right ..)
    push_cast at htn
    obtain ⟨g,gi,ge,gp⟩:=claims a t l r ht1 (by
     rw [← sub_le_iff_le_add]; exact le_min (by linarith) (by linarith))
    refine ⟨fun u => h u+(t-a)*g u,hi.add (gi.const_mul _), ?_,fun u => ?_⟩
    · rw [integral_add hi (gi.const_mul _),he,integral_const_mul,ge]
      ring
    · have jt:=int u l r ht1
      rw [← intervalIntegral.integral_add_adjacent_intervals (int u le_rfl l (r.trans ht1)) jt]
      refine add_le_add (hp u) ?_
      have claim:=intervalIntegral.integral_mono_on r intervalIntegrable_const jt
       (fun x hx => (gp u x hx).trans (p u x ⟨l.trans hx.1,hx.2.trans ht1⟩))
      simpa using claim
 obtain ⟨h,hi,e,hp⟩:=all ⌈1/δ⌉₊ zero_le_one le_rfl ((div_le_iff₀ hd).mp (Nat.le_ceil _))
 have t:=integral_mono hi (integrable_const _) (fun u => (hp u).trans (w u))
 rw [e,one_mul] at t
 simpa using t
end CurveBSD.BSD.H.Packet.Receipt
end
section
open CategoryTheory
namespace CurveBSD.BSD.H.Row
open CategoryTheory
open scoped Classical
variable {I J:Type} {A B C D:Shape I} {R:Type} [CommRing R]
structure Coords (A B:Shape I) (R:Type) [CommRing R] where
 mat:Mat A B R
 inv:Mat B A R
 mat_inv:(Mat.mm mat inv)=1
 inv_mat:(Mat.mm inv mat)=1
@[simp] theorem rewrite2307L30p1:BsdAux.TypeOf (@Coords.mat_inv) := @Coords.mat_inv
@[simp] theorem rewrite2307L30p2:BsdAux.TypeOf (@Coords.inv_mat) := @Coords.inv_mat
namespace Coords
@[simp] theorem mat_inv_assoc (e:Coords A B R) (x:Mat A C R):
  (Mat.mm e.mat (Mat.mm e.inv x))=x:=by rw [← Mat.mm_assoc]; simp
@[simp] theorem inv_mat_assoc (e:Coords A B R) (x:Mat B C R):
  (Mat.mm e.inv (Mat.mm e.mat x))=x:=by rw [← Mat.mm_assoc]; simp
lemma ext {e f:Coords A B R} (h:e.mat=f.mat):e=f:=by
 have k:e.inv=f.inv:=by rw [← e.inv_mat_assoc f.inv,h]; simp
 cases e; cases f; congr
lemma card [CharZero R] (e:Coords A B R) (i):A.card i=B.card i:=by
 have h:=Matrix.trace_mul_comm (e.mat i) (e.inv i)
 simp only [← Mat.mm_apply,mat_inv,inv_mat,Mat.one_apply,Matrix.trace_one] at h
 exact Nat.cast_injective h
def refl (A:Shape I) (R) [CommRing R]:Coords A A R:=
 ⟨1,1,by simp,by simp⟩
@[simp] theorem mat_refl (A:Shape I) (R) [CommRing R]:
  (refl A R).mat=1:=rfl
@[simp] theorem inv_refl (A:Shape I) (R) [CommRing R]:
  (refl A R).inv=1:=rfl
variable (e:Coords A B R)
def symm  : Coords B A R:=
 ⟨e.inv,e.mat,by simp,by simp⟩
@[simp] theorem mat_symm  :
  (symm e).mat=e.inv:=rfl
@[simp] theorem inv_symm  :
  (symm e).inv=e.mat:=rfl
def mul (f:Coords B C R):Coords A C R:=
 ⟨(Mat.mm e.mat f.mat),(Mat.mm f.inv e.inv),by simp,by simp⟩
@[simp] theorem mat_mul (f:Coords B C R):
  (mul e f).mat=(Mat.mm e.mat f.mat):=rfl
@[simp] theorem inv_mul (f:Coords B C R):
  (mul e f).inv=(Mat.mm f.inv e.inv):=rfl
def dual  : Coords A B R:=
 ⟨e.inv.tr,e.mat.tr,by rw [← Mat.tr_mm]; simp,by rw [← Mat.tr_mm]; simp⟩
@[simp] theorem mat_dual  :
  (dual e).mat=e.inv.tr:=rfl
@[simp] theorem inv_dual  :
  (dual e).inv=e.mat.tr:=rfl
def kron (f:Coords C D R):Coords (A*C) (B*D) R:=
 ⟨(Mat.kron e.mat f.mat),(Mat.kron e.inv f.inv),by simp [Mat.kron_mm],by simp [Mat.kron_mm]⟩
@[simp] theorem mat_kron (f:Coords C D R):
  (kron e f).mat=(Mat.kron e.mat f.mat):=rfl
@[simp] theorem inv_kron (f:Coords C D R):
  (kron e f).inv=(Mat.kron e.inv f.inv):=rfl
def bidi (f:Coords C D R):Coords (A+C) (B+D) R:=
 ⟨e.mat.bidi f.mat,e.inv.bidi f.inv,by simp [Mat.bidi_mm],by simp [Mat.bidi_mm]⟩
@[simp] theorem mat_bidi (f:Coords C D R):
  (bidi e f).mat=e.mat.bidi f.mat:=rfl
@[simp] theorem inv_bidi (f:Coords C D R):
  (bidi e f).inv=e.inv.bidi f.inv:=rfl
def pull (σ:J → I):Coords (A.pull σ) (B.pull σ) R:=
 ⟨e.mat.pull σ,e.inv.pull σ,by rw [← Mat.pull_mm]; simp,by rw [← Mat.pull_mm]; simp⟩
@[simp] theorem mat_pull (σ:J → I):
  (pull e σ).mat=e.mat.pull σ:=rfl
@[simp] theorem inv_pull (σ:J → I):
  (pull e σ).inv=e.inv.pull σ:=rfl
variable {K:Type} [CommRing K]
def map (ϕ:R →+* K):Coords A B K:=
 ⟨Mat.map ϕ e.mat,Mat.map ϕ e.inv,by rw [← Mat.map_mm]; simp,by rw [← Mat.map_mm]; simp⟩
@[simp] theorem mat_map (ϕ:R →+* K):
  (map e ϕ).mat=Mat.map ϕ e.mat:=rfl
@[simp] theorem inv_map (ϕ:R →+* K):
  (map e ϕ).inv=Mat.map ϕ e.inv:=rfl
def perm (e:Reindex B A) (R) [CommRing R]:Coords A B R:=
 ⟨e.mat R,e.symm.mat R,by simp,by simp⟩
@[simp] theorem mat_perm (e:Reindex B A) (R) [CommRing R]:
  (perm e R).mat=e.mat R:=rfl
@[simp] theorem inv_perm (e:Reindex B A) (R) [CommRing R]:
  (perm e R).inv=e.symm.mat R:=rfl
variable {m:Menu I} {X Y Z:Reg m R}
def iso (f:X ≅ Y):Coords Y.shape X.shape R:=
 ⟨Reg.mat f.hom,Reg.mat f.inv,by simp [← Reg.mat_comp],by simp [← Reg.mat_comp]⟩
@[simp] theorem mat_iso (f:X ≅ Y):
  (iso f).mat=Reg.mat f.hom:=rfl
@[simp] theorem inv_iso (f:X ≅ Y):
  (iso f).inv=Reg.mat f.inv:=rfl
def frame (s:SumFrame X Y Z):Coords Z.shape (X.shape+Y.shape) R:=
 ⟨Reg.joinMat s,Reg.splitMat s,by simp,by simp⟩
@[simp] theorem mat_frame (s:SumFrame X Y Z):
  (frame s).mat=Reg.joinMat s:=rfl
@[simp] theorem inv_frame (s:SumFrame X Y Z):
  (frame s).inv=Reg.splitMat s:=rfl
@[simp] theorem symm_symm:e.symm.symm=e:=rfl
@[simp] theorem dual_dual:e.dual.dual=e:=rfl
@[simp] theorem dual_mul (f:Coords B C R):(e.mul f).dual=e.dual.mul f.dual:=
 ext (Mat.tr_mm ..)
@[simp] theorem dual_kron (f:Coords C D R):(e.kron f).dual=e.dual.kron f.dual:=rfl
@[simp] theorem dual_refl:(refl A R).dual=refl A R:=ext Mat.tr_one
@[simp] theorem refl_mul:(refl A R).mul e=e:=ext (Mat.one_mm _)
@[simp] theorem mul_refl:e.mul (refl B R)=e:=ext (Mat.mm_one _)
end Coords
def scoreSpace (A:Shape I):Submodule ℝ (∀ i,A i → ℝ) :=
 { carrier:={f | ∃ c, ∀ i a, |f i a| ≤ c}
 , zero_mem':=⟨0,by simp⟩
 , add_mem':=by
    rintro _ _ ⟨a,h⟩ ⟨b,g⟩
    exact ⟨a+b,fun _ _ => le_trans (abs_add_le ..) (add_le_add (h ..) (g ..))⟩
 , smul_mem':=by
    rintro r f ⟨a,h⟩
    exact ⟨|r| * a,fun i b => by
     change |r*f i b| ≤ _
     rw [abs_mul]
     exact mul_le_mul_of_nonneg_left (h i b) (abs_nonneg _)⟩ }
def Score (A:Shape I) := ↥(scoreSpace A)
 deriving AddCommGroup,Module ℝ,PartialOrder
namespace Score
instance:CoeFun (Score A) (fun _ => ∀ i,A i → ℝ):=⟨fun f => f.1⟩
lemma bound (f:Score A) : ∃ c, ∀ i a, |f i a| ≤ c:=f.2
lemma ext {f g:Score A} (h : ∀ i a,f i a=g i a):f=g:=
 Subtype.ext (funext fun i => funext (h i))
def of (f : ∀ i,A i → ℝ) (h : ∃ c, ∀ i a, |f i a| ≤ c):Score A:=⟨f,h⟩
@[simp] theorem of_apply (f : ∀ i,A i → ℝ) (h i a):of f h i a=f i a:=rfl
@[simp] theorem zero_apply (i a):(0:Score A) i a=0:=rfl
variable (f g:Score A)
@[simp] theorem add_apply (i a):(f+g) i a=f i a+g i a:=rfl
@[simp] theorem neg_apply (i a):(-f) i a = -f i a:=rfl
@[simp] theorem sub_apply (i a):(f-g) i a=f i a-g i a:=rfl
@[simp] theorem smul_apply (r:ℝ) (i a):(r•f) i a=r*f i a:=rfl
def const (A:Shape I) (c:ℝ):Score A:=of (fun _ _ => c) ⟨|c|,fun _ _ => le_rfl⟩
@[simp] theorem const_apply (c) (i a):const A c i a=c:=rfl
def comp (p : ∀ i,B i → A i):Score B:=
 of (fun i b => f i (p i b)) (by obtain ⟨c,h⟩:=f.bound; exact ⟨c,fun _ _ => h ..⟩)
@[simp] theorem comp_apply (p : ∀ i,B i → A i) (i b):
  f.comp p i b=f i (p i b):=rfl
def kron (g:Score B):Score (A*B):=
 f.comp (fun _ => Prod.fst)+g.comp (fun _ => Prod.snd)
@[simp] theorem kron_apply (g:Score B) (i x):f.kron g i x=f i x.1+g i x.2:=rfl
def concat (g:Score B):Score (A+B):=
 of (fun i => Sum.elim (f i) (g i)) (by
  obtain ⟨a,h⟩:=f.bound
  obtain ⟨b,g⟩:=g.bound
  refine ⟨max a b, ?_⟩
  rintro i (x|y)
  · exact le_max_of_le_left (h ..)
  · exact le_max_of_le_right (g ..))
@[simp] theorem concat_inl (g:Score B) (i a):f.concat g i (.inl a)=f i a:=rfl
@[simp] theorem concat_inr (g:Score B) (i a):f.concat g i (.inr a)=g i a:=rfl
@[simp] theorem concat_smul (g:Score B) (r:ℝ):
  (r•f).concat (r•g)=r•(f.concat g):=by apply Score.ext; intro _ a; cases a <;> rfl
@[simp] theorem kron_smul (g:Score B) (r:ℝ):
  (r•f).kron (r•g)=r•(f.kron g):=by apply Score.ext; intro _ a; simp [mul_add]
end Score
structure SiteMap (I R J K:Type) [CommRing R] [NormedField K] extends Setup J K where
 σ:J → I
 ϕ:R →+* K
 integral (r:R) : ‖ϕ r‖ ≤ 1
namespace SiteMap
variable {K:Type} [NormedField K] (s:SiteMap I R J K)
def map:Mat A B R →+ Mat (A.pull s.σ) (B.pull s.σ) K where
 toFun x:=(Mat.map s.ϕ x).pull s.σ
 map_zero':=by simp
 map_add' _ _:=by rw [map_add]; rfl
@[simp] theorem map_apply (x:Mat A B R) (j a b):
  s.map x j a b=s.ϕ (x (s.σ j) a b):=rfl
@[simp] theorem map_one:s.map (1:Mat A A R)=1:=by simp [map]
@[simp] theorem map_mm (x:Mat A B R) (y:Mat B C R):
  s.map ((Mat.mm x y))=(Mat.mm (s.map x) (s.map y)):=by simp [map]
@[simp] theorem map_tr (x:Mat A B R):s.map x.tr=(s.map x).tr:=rfl
lemma map_kron (x:Mat A B R) (y:Mat C D R):
  s.map ((Mat.kron x y))=(Mat.kron (s.map x) (s.map y)):=by
 change (Mat.map s.ϕ ((Mat.kron x y))).pull _=_
 rw [Mat.map_kron]
 rfl
lemma map_perm (e:Reindex A B):s.map (e.mat R)=(e.pull s.σ).mat K:=by
 change (Mat.map s.ϕ (e.mat R)).pull _=_
 rw [Mat.map_mat]
 rfl
def table (e:Coords A B R) (f:Score B):Scroll (A.pull s.σ) K:=fun j =>
 Factor.of (.leg 0 (fun b => s.L j*f (s.σ j) b)) (s.map e.mat j)
lemma table_apply (e:Coords A B R) (f:Score B) (j):
  s.table e f j=Factor.of (.leg 0 (fun b => s.L j*f (s.σ j) b)) (s.map e.mat j):=rfl
lemma table_mul (d:Coords A B R) (e:Coords B C R) (f:Score C):
  s.table (d.mul e) f=(s.table e f).act (s.map d.mat):=by
 funext j
 rw [Scroll.act_apply,table_apply,table_apply,Coords.mat_mul,map_mm]
 rfl
lemma table_refl_zero:
  s.table (.refl A R) 0 = .origin _:=by
 funext j
 rw [table_apply,Coords.mat_refl,map_one,Mat.one_apply,
  Scroll.origin_apply,Factor.record_def]
 refine Factor.of_congr (congrArg (Layout.leg _) ?_) (fun _ _ => Matrix.one_apply)
 funext
 simp
lemma table_add_const (e:Coords A B R) (f:Score B) (c:ℝ):
  s.table e (f + .const _ c)=(s.table e f).shift (fun j => s.L j*c):=by
 funext j
 rw [Scroll.shift_apply,table_apply,table_apply]
 erw [Factor.of_mul_cash]
 refine Factor.of_congr (Layout.ext rfl ?_) (fun _ _ => rfl)
 ext
 simp [mul_add]
lemma table_kron (d:Coords A B R) (e:Coords C D R) (f:Score B) (g:Score D):
  s.table (d.kron e) (f.kron g)=(s.table d f).tensor (s.table e g):=by
 funext j
 rw [table_apply,Scroll.tensor_apply,table_apply,table_apply]
 erw [Factor.pull_of,Factor.pull_of,Factor.of_mul,Coords.mat_kron,map_kron]
 refine Factor.of_congr (Layout.ext ?_ ?_) (fun _ _ => rfl)
 · apply Format.ext; funext p x y; apply propext
   change (0=p → x=y) ↔ (0=p → x.1=y.1)∧(0=p → x.2=y.2)
   rw [← imp_and]
   exact imp_congr_right (fun _ => Prod.ext_iff)
 · funext
   simp [mul_add]
lemma near_table (d:Coords A B R) (f:Score B):
  s.Near (s.table d f):=by
 intro ε h
 refine Filter.Eventually.of_forall fun j => .of (Format.leg_on ?_ _) _
 exact ⟨⟨0,rfl⟩,by simpa using mul_nonneg h.le (s.L_pos j).le⟩
end SiteMap
namespace Mat
structure Tiny (x:Mat A B R):Prop where
 little:x.Little
 tr:x.tr.Little
lemma Tiny.mm {x:Mat A B R} {y:Mat B C R} (h:x.Tiny) (g:y.Tiny):
  ((Mat.mm x y)).Tiny:=⟨h.little.mm g.little,by rw [tr_mm]; exact g.tr.mm h.tr⟩
lemma Tiny.kron {x:Mat A B R} {y:Mat C D R} (h:x.Tiny) (g:y.Tiny):
  ((Mat.kron x y)).Tiny:=⟨h.little.kron g.little,h.tr.kron g.tr⟩
lemma Tiny.add {x y:Mat A B R} (h:x.Tiny) (g:y.Tiny):
  (x+y).Tiny:=⟨h.little.add g.little,h.tr.add g.tr⟩
lemma Tiny.graph {f : ∀ i,B i → A i} (h : ∀ i,Function.Injective (f i)):
  (Mat.graph R f).Tiny:=⟨.single (.graph _), .single (.tr_graph _ h)⟩
lemma Tiny.tran {x:Mat A B R} (h:x.Tiny):x.tr.Tiny:=⟨h.tr,h.little⟩
lemma tiny_inl:(inl A B R).Tiny:=Tiny.graph fun _ => Sum.inl_injective
lemma tiny_inr:(inr A B R).Tiny:=Tiny.graph fun _ => Sum.inr_injective
lemma Tiny.rows {x:Mat A C R} {y:Mat B C R} (h:x.Tiny) (g:y.Tiny):
  (x.rows y).Tiny:=by
 rw [rows_eq]
 exact (tiny_inl.mm h).add (tiny_inr.mm g)
lemma Tiny.cols {x:Mat C A R} {y:Mat C B R} (h:x.Tiny) (g:y.Tiny):
  (x.cols y).Tiny:=(h.tran.rows g.tran).tran
lemma Tiny.zero:(0:Mat A B R).Tiny:=⟨.zero,.zero⟩
lemma Tiny.one:(1:Mat A A R).Tiny:=by
 rw [← graph_id]
 exact .graph fun _ => Function.injective_id
lemma Tiny.bidi {x:Mat A B R} {y:Mat C D R} (h:x.Tiny) (g:y.Tiny):
  (x.bidi y).Tiny:=(h.cols .zero).rows (.cols .zero g)
end Mat
variable {m:Menu I} {X Y Z:Reg m R}
lemma Reg.tiny (f:X ⟶ Y):(mat f).Tiny:=⟨(allowed f).little,(allowed f).little_tr⟩
namespace Coords
structure Small (e:Coords A B R):Prop where
 mat:e.mat.Tiny
 inv:e.inv.Tiny
variable {e:Coords A B R}
lemma Small.mul {f:Coords B C R} (h:e.Small) (g:f.Small):
  (e.mul f).Small:=⟨h.mat.mm g.mat,g.inv.mm h.inv⟩
lemma Small.kron {f:Coords C D R} (h:e.Small) (g:f.Small):
  (e.kron f).Small:=⟨h.mat.kron g.mat,h.inv.kron g.inv⟩
lemma Small.bidi {f:Coords C D R} (h:e.Small) (g:f.Small):
  (e.bidi f).Small:=⟨h.mat.bidi g.mat,h.inv.bidi g.inv⟩
lemma Small.refl:(Coords.refl A R).Small:=⟨.one,.one⟩
lemma Small.dual (h:e.Small):e.dual.Small:=⟨h.inv.tran,h.mat.tran⟩
lemma Small.symm (h:e.Small):e.symm.Small:=⟨h.inv,h.mat⟩
lemma Small.iso (f:X ≅ Y):(Coords.iso f).Small:=⟨Reg.tiny _,Reg.tiny _⟩
lemma Small.frame (s:SumFrame X Y Z):(Coords.frame s).Small:=
 ⟨(Reg.tiny _).cols (Reg.tiny _),(Reg.tiny _).rows (Reg.tiny _)⟩
end Coords
end CurveBSD.BSD.H.Row
end
section
open Filter
open CategoryTheory
namespace CurveBSD.BSD.H.Row
open CategoryTheory MonoidalCategory H2 Filter Topology
variable {I R J K:Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]
namespace SiteMap
section
variable (s:SiteMap I R J K) {A B C:Shape I}
def Carries (d:Coords A B R) (f:Score B) (e:Coords A C R) (g:Score C):Prop:=
 ∀ᶠ j in s.u, ∀ c b, ‖s.ϕ (((Mat.mm e.inv d.mat)) (s.σ j) c b)‖ ≤
  Real.exp (s.L j*s.t j*(g (s.σ j) c-f (s.σ j) b))
omit [Nonempty I] [CharZero R] in
lemma carries_of (d:Coords A B R) (f:Score B) (e:Coords A C R) (g:Score C)
  (h : ∀ᶠ j in s.u, ∀ c b,((Mat.mm e.inv d.mat)) (s.σ j) c b≠0 →
   f (s.σ j) b≤g (s.σ j) c):s.Carries d f e g:=by
 filter_upwards [h] with j hj c b
 by_cases hc:((Mat.mm e.inv d.mat)) (s.σ j) c b=0
 · rw [hc,map_zero,norm_zero]; exact (Real.exp_pos _).le
 · exact (s.integral _).trans <| Real.one_le_exp <| mul_nonneg
    (mul_nonneg (s.L_pos j).le (s.t_pos j).le) (sub_nonneg.mpr (hj _ _ hc))
omit [Nonempty I] [CharZero R] in
lemma carries_self (d:Coords A B R) {f g:Score B} (h:f≤g):s.Carries d f d g:=by
 classical
 apply carries_of
 refine Eventually.of_forall fun j a b hc => ?_
 rw [d.inv_mat,Mat.one_apply,Matrix.one_apply] at hc
 split at hc
 · subst b; exact h _ _
 · contradiction
end
abbrev RowType (s:SiteMap I R J K) {m:Menu I} (X:m.rig R):=
 Scroll (X.shape.pull s.σ) K
end SiteMap
structure Stage (s:SiteMap I R J K) (m:Menu I) where
 geo:Raw (m.rig R)
 eval (X:m.rig R):s.RowType X → geo.pt X
 [complete (X):CompleteSpace (geo.pt X)]
 [tight (X):Tight (geo.pt X)]
 dist_ten_sq {X Y} (a a':geo.pt X) (b b':geo.pt Y):
  dist ((BSD.H2.Device.ten _ a b)) ((BSD.H2.Device.ten _ a' b'))^2 =
   dist a a'^2+dist b b'^2+2*(vol a'-vol a)*(vol b'-vol b)
 pair_table (X:m.rig R) {B} (e:Coords X.shape B R) (f:Score B):
  s.Pair (s.table e.dual (-f)) (s.table e f)
 pair_tensor (X Y:m.rig R) {y x:s.RowType X} {y' x':s.RowType Y}
   (h:s.Pair y x) (k:s.Pair y' x'):
  s.Pair (y.tensor y') (x.tensor x')
 pair_shift (X:m.rig R) {y x:s.RowType X} (h:s.Pair y x) (c:ℝ):
  s.Pair (y.shift (fun j => s.L j * -c)) (x.shift (fun j => s.L j*c))
 pair_act {X Y:m.rig R} (e:X ≅ Y) {y x:s.RowType X} (h:s.Pair y x):
  s.Pair (y.act (s.map (Reg.mat e.inv).tr)) (x.act (s.map (Reg.mat e.hom)))
 eval_congr (X:m.rig R) {x x':s.RowType X} (hx:s.Aligned x)
   (e : ∀ᶠ j in s.u,x j=x' j):eval X x=eval X x'
 eval_origin (X:m.rig R):eval X (.origin _)=0
 eval_tensor (X Y:m.rig R) {x:s.RowType X} {y:s.RowType Y}
   (hx:s.Aligned x) (hy:s.Aligned y):
  eval (X ⊗ Y) (x.tensor y)=(BSD.H2.Device.ten _ (eval X x) (eval Y y))
 eval_shift (X:m.rig R) {x:s.RowType X} (hx:s.Aligned x) (c:ℝ):
  eval X (x.shift (fun j => s.L j*c))=shift c (eval X x)
 eval_act {X Y:m.rig R} (e:X ≅ Y) {x:s.RowType X} (hx:s.Aligned x):
  eval Y (x.act (s.map (Reg.mat e.hom)))=(BSD.H2.Device.act _ e (eval X x))
 table_le (X:m.rig R) {B C} {d:Coords X.shape B R} {f:Score B}
   {e:Coords X.shape C R} {g:Score C} (h:s.Carries d f e g):
  eval X (s.table d f)≤eval X (s.table e g)
 table_blk {X Y Z:m.rig R} (t:SumFrame X Y Z) {B C}
   (d:Coords X.shape B R) (e:Coords Y.shape C R) (f:Score B) (g:Score C):
  eval Z (s.table ((Coords.frame t).mul (d.bidi e)) (f.concat g)) =
   (BSD.H2.Raw.blk _ t (eval X (s.table d f)) (eval Y (s.table e g)))
 vol_table (X:m.rig R) {B} (e:Coords X.shape B R) (f:Score B):
  Tendsto (fun j => (∑ b,f (s.σ j) b)/B.card (s.σ j)) s.u
   (𝓝 (vol (eval X (s.table e f))))
 dist_table (X:m.rig R) {B} (e:Coords X.shape B R) (f g:Score B):
  Tendsto (fun j => (∑ b,(f (s.σ j) b-g (s.σ j) b)^2)/B.card (s.σ j)) s.u
   (𝓝 (dist (eval X (s.table e f)) (eval X (s.table e g))^2))
noncomputable instance projection2309L126p1:BsdAux.TypeOf (@Stage.complete) := @Stage.complete
noncomputable instance projection2309L126p2:BsdAux.TypeOf (@Stage.tight) := @Stage.tight
namespace Stage
variable {s:SiteMap I R J K} {m:Menu I} (p:Stage s m) (X Y:m.rig R)
variable {B C:Shape I}
def basis (e:Coords X.shape B R) (f:Score B):p.geo.pt X:=
 p.eval X (s.table e f)
include p in
lemma pair_origin:
  s.Pair (Scroll.origin (X.shape.pull s.σ)) (.origin _):=by
 simpa only [Coords.dual_refl,neg_zero,SiteMap.table_refl_zero] using
  p.pair_table X (.refl _ _) 0
include p in
lemma aligned_table (e:Coords X.shape B R) (f:Score B):
  s.Aligned (s.table e f):=(p.pair_table X e f).aligned
lemma basis_le {d:Coords X.shape B R} {f:Score B}
  {e:Coords X.shape C R} {g:Score C} (h:s.Carries d f e g):
  p.basis X d f≤p.basis X e g:=p.table_le X h
lemma basis_mono (e:Coords X.shape B R):Monotone (p.basis X e):=
 fun _ _ h => p.basis_le X (s.carries_self e h)
lemma basis_kron (d:Coords X.shape B R) (e:Coords Y.shape C R)
  (f:Score B) (g:Score C):
  p.basis (X ⊗ Y) (d.kron e) (f.kron g)=(BSD.H2.Device.ten _ (p.basis X d f) (p.basis Y e g)):=by
 unfold basis
 rw [s.table_kron]
 exact p.eval_tensor X Y (p.aligned_table X d f) (p.aligned_table Y e g)
variable {X Y}
lemma basis_act (a:X ≅ Y) (d:Coords X.shape B R) (f:Score B):
  p.basis Y ((Coords.iso a).mul d) f=(BSD.H2.Device.act _ a (p.basis X d f)):=by
 unfold basis
 rw [s.table_mul]
 exact p.eval_act a (p.aligned_table X d f)
lemma basis_blk {Z} (t:SumFrame X Y Z) (d:Coords X.shape B R)
  (e:Coords Y.shape C R) (f:Score B) (g:Score C):
  p.basis Z ((Coords.frame t).mul (d.bidi e)) (f.concat g) =
   (BSD.H2.Raw.blk _ t (p.basis X d f) (p.basis Y e g)):=p.table_blk ..
variable (X Y)
lemma basis_shift (d:Coords X.shape B R) (f:Score B) (c:ℝ):
  p.basis X d (f + .const _ c)=shift c (p.basis X d f):=by
 unfold basis
 rw [s.table_add_const,p.eval_shift X (p.aligned_table X d f)]
@[simp] theorem basis_zero (d:Coords X.shape B R):
  p.basis X d 0=0:=by
 have h:p.basis X (.refl _ _) 0=0:=by
  unfold basis; rw [SiteMap.table_refl_zero,p.eval_origin]
 rw [← h]
 apply le_antisymm <;> exact p.basis_le X
  (s.carries_of _ _ _ _ (.of_forall fun _ _ _ _ => le_rfl))
@[simp] theorem basis_const (d:Coords X.shape B R) (c:ℝ):
  p.basis X d (.const _ c)=shift c 0:=by
 simpa using p.basis_shift X d 0 c
lemma vol_basis (e:Coords X.shape B R) (f:Score B):
  Tendsto (fun j => (∑ b,f (s.σ j) b)/B.card (s.σ j)) s.u
   (𝓝 (vol (p.basis X e f))):=p.vol_table ..
lemma dist_basis (e:Coords X.shape B R) (f g:Score B):
  Tendsto (fun j => (∑ b,(f (s.σ j) b-g (s.σ j) b)^2)/B.card (s.σ j)) s.u
   (𝓝 (dist (p.basis X e f) (p.basis X e g)^2)):=p.dist_table ..
lemma dist_basis_zero (e:Coords X.shape B R) (f:Score B):
  Tendsto (fun j => (∑ b,f (s.σ j) b^2)/B.card (s.σ j)) s.u
   (𝓝 (dist (p.basis X e f) 0^2)):=by simpa using p.dist_basis X e f 0
lemma dist_basis_smul (e:Coords X.shape B R) (f:Score B) (r t:ℝ):
  dist (p.basis X e (r•f)) (p.basis X e (t•f)) =
   |r-t| * dist (p.basis X e f) 0:=by
 apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
 rw [mul_pow,sq_abs]
 apply tendsto_nhds_unique (p.dist_basis ..)
 simpa only [Score.smul_apply, ← sub_mul,mul_pow, ← Finset.mul_sum,mul_div_assoc] using
  (p.dist_basis_zero X e f).const_mul ((r-t)^2)
lemma bound_basis (e:Coords X.shape B R) (f:Score B) {c:ℝ}
  (h : ∀ i b, |f i b| ≤ c):
  shift (-c) 0 ≤ p.basis X e f ∧ p.basis X e f ≤ shift c 0 := by
 constructor
 · rw [← p.basis_const X e]
   exact p.basis_mono X e (fun i b => (abs_le.mp (h i b)).1)
 · rw [← p.basis_const X e]
   exact p.basis_mono X e (fun i b => (abs_le.mp (h i b)).2)
end Stage
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open H2 MeasureTheory
variable {I R J K:Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]
 {s:SiteMap I R J K} {m:Menu I}
class Stage.Exact (p:Stage s m):Prop where
 mellin (X:m.rig R) {y x x':s.RowType X}
  (h:s.Pair y x) (h':s.Aligned x') (d:ℝ) (hd:0<d):
  Integrable (fun z => Real.exp (z/d)) (disp (p.eval X x) (p.eval X x')) ∧
  s.quote y x' d=(↑(d*Real.log
   (∫ z,Real.exp (z/d) ∂disp (p.eval X x) (p.eval X x'))):EReal)
open Filter Filter Topology
section
open ProbabilityTheory
lemma expansion (μ:Measure ℝ) [IsProbabilityMeasure μ]
  (q:ℝ → ℝ) (M D:ℝ)
  (hM:(∫ z,z ∂μ)=M) (hD:(∫ z,z^2 ∂μ)=D)
  (hi : ∀ t:ℝ,Integrable (fun z => Real.exp (t*z)) μ)
  (hq : ∀ d>0,q d=d*Real.log (∫ z,Real.exp (z/d) ∂μ)):
  Tendsto (fun d => 2*d*(q d-M)) atTop (𝓝 (D-M^2)):=by
 have hi':interior (integrableExpSet id μ)=Set.univ:=
  interior_eq_univ.mpr (Set.eq_univ_of_forall hi)
 have ha:=analyticOnNhd_cgf (X:=id) (μ:=μ)
 rw [hi'] at ha
 have h0:0∈interior (integrableExpSet id μ):=by simp [hi']
 have hm:deriv (cgf id μ) 0=M:=by
  rw [deriv_cgf_zero h0]
  simpa using hM
 have hd:iteratedDeriv 2 (cgf id μ) 0=D-M^2:=by
  rw [iteratedDeriv_two_cgf h0,hm]
  simp [hD]
 have ht:=Real.taylor_tendsto convex_univ (Set.mem_univ 0)
  (ha.contDiffOn uniqueDiffOn_univ) (n:=2)
 simp [hm,hd] at ht
 have h:=((ht.comp tendsto_inv_atTop_zero).const_mul 2).add_const (D-M^2)
 rw [mul_zero,zero_add] at h
 refine h.congr' ?_
 filter_upwards [eventually_gt_atTop 0] with d hd'
 have he:q d=d*cgf id μ d⁻¹:=by
  simp [hq d hd',div_eq_inv_mul,cgf,mgf]
 rw [Function.comp_apply,he]
 field_simp
 ring
end
namespace Stage
variable (p:Stage s m) [p.Exact] (X:m.rig R)
 {y x y' x':s.RowType X} (h:s.Pair y x)
include p h
lemma quote_eq (h':s.Aligned x') {d:ℝ} (hd:0<d):
  s.quote y x' d=(↑(d*Real.log
   (∫ z,Real.exp (z/d) ∂disp (p.eval X x) (p.eval X x'))):EReal):=
 (Exact.mellin X h h' d hd).2
lemma integrable_exp (h':s.Aligned x') {d:ℝ} (hd:0<d):
  Integrable (fun z => Real.exp (z/d)) (disp (p.eval X x) (p.eval X x')):=
 (Exact.mellin X h h' d hd).1
lemma coe_quote (h':s.Aligned x') {d:ℝ} (hd:0<d):
  ((s.quote y x' d).toReal:EReal)=s.quote y x' d:=by
 rw [p.quote_eq X h h' hd,EReal.toReal_coe]
lemma exp_le (h':s.Aligned x') {d:ℝ} (hd:0<d):
  Real.exp ((vol (p.eval X x')-vol (p.eval X x))/d) ≤
   ∫ z,Real.exp (z/d) ∂disp (p.eval X x) (p.eval X x'):=by
 have:=disp_prob (p.geo.mass_eq _) (p.eval X x) (p.eval X x')
 rw [← disp_mean, ← integral_div]
 exact convexOn_exp.map_integral_le (by fun_prop) isClosed_univ
  (.of_forall (by simp)) ((disp_integrable ..).div_const d) (p.integrable_exp X h h' hd)
lemma exp_quote (h':s.Aligned x') {d:ℝ} (hd:0<d):
  Real.exp ((s.quote y x' d).toReal/d) =
   ∫ z,Real.exp (z/d) ∂disp (p.eval X x) (p.eval X x'):=by
 rw [p.quote_eq X h h' hd,EReal.toReal_coe,mul_div_cancel_left₀ _ hd.ne']
 exact Real.exp_log ((Real.exp_pos _).trans_le (p.exp_le X h h' hd))
lemma integrable_neg_exp (h':s.Aligned x') {d:ℝ} (hd:0<d):
  Integrable (fun z => Real.exp (-z/d)) (disp (p.eval X x') (p.eval X x)):=by
 have g:=p.integrable_exp X h h' hd
 rw [disp_swap] at g
 exact g.comp_measurable (by fun_prop)
omit h in
lemma integrable_exp_mul (hx:s.Aligned x) (h':s.Aligned x') (t:ℝ):
  Integrable (fun z => Real.exp (t*z)) (disp (p.eval X x) (p.eval X x')):=by
 rcases lt_trichotomy 0 t with ht|ht|ht
 · obtain ⟨_,h⟩:=hx
   simpa [div_eq_inv_mul] using p.integrable_exp X h h' (inv_pos.mpr ht)
 · subst t; simp
 · obtain ⟨_,h⟩:=h'
   simpa [div_eq_inv_mul] using p.integrable_neg_exp X h hx (inv_pos.mpr (neg_pos.mpr ht))
lemma expand (h':s.Aligned x'):
  Tendsto (fun d => 2*d*((s.quote y x' d).toReal-(vol (p.eval X x')-vol (p.eval X x))))
   atTop (𝓝 (dist (p.eval X x) (p.eval X x')^2-(vol (p.eval X x')-vol (p.eval X x))^2)):=by
 have:=disp_prob (p.geo.mass_eq _) (p.eval X x) (p.eval X x')
 refine expansion _ _ _ _ (disp_mean ..) (H2.near _ _).disp_sq
  (p.integrable_exp_mul X h.aligned h') ?_
 intro d hd
 rw [p.quote_eq X h h' hd,EReal.toReal_coe]
lemma quote_tendsto (h':s.Aligned x'):
  Tendsto (fun d => (s.quote y x' d).toReal)
   atTop (𝓝 (vol (p.eval X x')-vol (p.eval X x))):=by
 apply tendsto_sub_nhds_zero_iff.mp
 exact ((p.expand X h h').div_atTop
  (tendsto_id.const_mul_atTop (by norm_num:(0:ℝ)<2))).congr'
   ((eventually_gt_atTop 0).mono fun _ hd => mul_div_cancel_left₀ _ (by positivity))
lemma same_vol (h':s.Aligned x') (a:ℝ)
  (ha:Tendsto (fun d => 2*d*(s.quote y x' d).toReal) atTop (𝓝 a)):
  vol (p.eval X x)=vol (p.eval X x')∧dist (p.eval X x) (p.eval X x')^2=a:=by
 have eq:vol (p.eval X x')-vol (p.eval X x)=0:=
  tendsto_nhds_unique (p.quote_tendsto X h h') <|
   (ha.div_atTop (tendsto_id.const_mul_atTop (by norm_num:(0:ℝ)<2))).congr'
    ((eventually_gt_atTop 0).mono fun _ hd => mul_div_cancel_left₀ _ (by positivity))
 have ht:=p.expand X h h'
 rw [eq] at ht
 simp at ht
 exact ⟨(sub_eq_zero.mp eq).symm,tendsto_nhds_unique ht ha⟩
end Stage
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Restrict
open Real Filter Finset
open scoped BigOperators
namespace Sampler
def Fits (n j:ℕ):Prop:=
 let k:=j+3
 (k:ℝ)≤log n∧(k:ℝ)^(3*(k^(k+6))+4)≤log n
open Classical
lemma eventuallyLog (c:ℝ) : ∀ᶠ n:ℕ in atTop,c≤log n:=
 (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop c)
lemma eventuallyFits (j:ℕ) : ∀ᶠ n in atTop,Fits n j:=
 (eventuallyLog _).and (eventuallyLog _)
noncomputable def ticker:
  {f:ℕ → ℕ // Tendsto f atTop atTop ∧ ∀ᶠ n in atTop,Fits n (f n)}:=by
 refine ⟨fun n ↦ Nat.findGreatest (Fits n) n,tendsto_atTop.2 ?_, ?_⟩
 · intro j
   filter_upwards [eventually_ge_atTop j,eventuallyFits j] with n hn h
   exact Nat.le_findGreatest hn h
 · filter_upwards [eventuallyFits 0] with n h
   exact Nat.findGreatest_spec (Nat.zero_le n) h
end Sampler
namespace Round
open Sampler
variable (ι:Type)
def sample (n:ℕ) (W tint:ℝ):Round ι:=
 ⟨n,W,tint,_,Nat.le_add_left 3 (ticker.val n)⟩
lemma sample_k (W:ℝ) (tint:ℕ → ℝ):
  Tendsto (fun n ↦ (sample ι n W (tint n)).k) atTop atTop:=
 tendsto_atTop_mono (fun _ ↦ Nat.le_add_right _ _) ticker.property.1
lemma sample_ok [Fintype ι] {W:ℝ} (hW:0<W):
  ∀ᶠ n:ℕ in atTop, ∀ tint,1/log n≤tint → tint≤1 →
   (sample ι n W tint).Ok:=by
 have hl:=(isLittleO_pow_log_id_atTop (n:=100)).bound (show (0:ℝ)<1 by norm_num)
 filter_upwards [(sample_k ι W (fun _ => 0)).eventually (eventually_ge_atTop (Nat.card ι+1+2)),
  ticker.property.2,
  tendsto_natCast_atTop_atTop.eventually hl,
  eventuallyLog W,eventuallyLog (1/W),
  eventuallyLog (((Nat.card ι+1:ℕ):ℝ)+2),
  eventuallyLog (Nat.card ι+1+1).factorial] with n hn hf h100 hi lo hd hfact
 intro tint tlo thi
 refine ⟨hf.1, ?_, ?_,hi,Nat.succ_pos _,hd,hfact,tlo,thi, ?_,hn⟩
 · simp only [id_eq,one_mul,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤n by positivity)] at h100
   exact (le_abs_self _).trans h100
 · exact (one_div_le (hW.trans_le hi) hW).mpr lo
 · rw [turns]; exact hf.2
end Round
end CurveBSD.BSD.H.Restrict
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits
open scoped NNReal
universe u v w
variable {I:Type w}
inductive SliceWeight (I:Type*)
 | plain (a:I → ℝ≥0ˣ)
 | char [AddCommMonoid I] (w:Multiplicative I →* ℝ≥0ˣ)
namespace SliceWeight
def val (a:SliceWeight I) (i:I):ℝ≥0ˣ:=
 match a with
 | plain a => a i
 | char w => w (Multiplicative.ofAdd i)
def scale (a:SliceWeight I) (i:I):ℝ:=(a.val i:ℝ≥0)
lemma pos (a:SliceWeight I) (i:I):0<a.scale i:=
 NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
end SliceWeight
variable (a:SliceWeight I) (C:I → Type u)
variable [∀ i,Category.{v} (C i)]
structure Slices (a:SliceWeight I) (C:I → Type u) [∀ i,Category.{v} (C i)] where
 pieces : ∀ i,C i
 finite:Set.Finite {i | ¬ IsZero (pieces i)}
abbrev Pieces [AddCommMonoid I] (w:Multiplicative I →* ℝ≥0ˣ)
  (D:Type u) [Category.{v} D]:=
 Slices (.char w) (fun _ => D)
namespace Slices
variable {a C} in
structure Hom (X Y:Slices a C) where
 hom : ∀ i,X.pieces i ⟶ Y.pieces i
instance:Category.{max w v} (Slices a C) where
 Hom:=Hom
 id X:=⟨fun i => 𝟙 (X.pieces i)⟩
 comp f g:=⟨fun i => f.hom i ≫ g.hom i⟩
 id_comp f:=congrArg Hom.mk (funext fun i => Category.id_comp (f.hom i))
 comp_id f:=congrArg Hom.mk (funext fun i => Category.comp_id (f.hom i))
 assoc f g h:=congrArg Hom.mk (funext fun i => Category.assoc (f.hom i) (g.hom i) (h.hom i))
def incl:Slices a C ⥤ ∀ i,C i where
 obj:=pieces
 map f:=f.hom
 map_id _:=rfl
 map_comp _ _:=rfl
instance:(incl a C).Faithful where
 map_injective:=by rintro _ _ ⟨_⟩ ⟨_⟩ rfl; rfl
instance:(incl a C).Full where
 map_surjective f:=⟨⟨f⟩,rfl⟩
def eval (i:I):Slices a C ⥤ C i:=incl a C ⋙ Pi.eval C i
variable {a C} {X Y Z:Slices a C}
@[simp] lemma incl_obj (X:Slices a C):(incl a C).obj X=X.pieces:=rfl
@[simp] lemma incl_map (f:X ⟶ Y):(incl a C).map f=f.hom:=rfl
@[simp] lemma eval_obj (X:Slices a C) (i:I):
  (eval a C i).obj X=X.pieces i:=rfl
@[simp] lemma eval_map (f:X ⟶ Y) (i:I):
  (eval a C i).map f=f.hom i:=rfl
lemma hom_ext {f g:X ⟶ Y} (h : ∀ i,f.hom i=g.hom i):f=g:=
 (incl a C).map_injective (funext h)
@[simp] lemma id_hom (X:Slices a C) (i:I):(𝟙 X:X ⟶ X).hom i=𝟙 (X.pieces i):=rfl
@[simp] lemma comp_hom (f:X ⟶ Y) (g:Y ⟶ Z) (i:I):
  (f ≫ g).hom i=f.hom i ≫ g.hom i:=rfl
def iso (e : ∀ i,X.pieces i ≅ Y.pieces i):X ≅ Y where
 hom:=⟨fun i => (e i).hom⟩
 inv:=⟨fun i => (e i).inv⟩
 hom_inv_id:=hom_ext fun i => (e i).hom_inv_id
 inv_hom_id:=hom_ext fun i => (e i).inv_hom_id
def support (X:Slices a C):Finset I:=X.finite.toFinset
lemma mem_support {i:I}:i∈X.support ↔ ¬ IsZero (X.pieces i):=
 X.finite.mem_toFinset
lemma notMem_support {i:I}:i∉X.support ↔ IsZero (X.pieces i):=
 mem_support.not.trans not_not
section
variable [∀ i,Preadditive (C i)]
def homEquiv:(X ⟶ Y) ≃ (∀ i,X.pieces i ⟶ Y.pieces i):=
 ⟨Hom.hom,Hom.mk,fun _ => rfl,fun _ => rfl⟩
instance:Preadditive (Slices a C) :=
 { homGroup _ _:=homEquiv.addCommGroup
 , add_comp _ _ _ f g h:=hom_ext fun i =>
    Preadditive.add_comp _ _ _ (f.hom i) (g.hom i) (h.hom i)
 , comp_add _ _ _ f g h:=hom_ext fun i =>
    Preadditive.comp_add _ _ _ (f.hom i) (g.hom i) (h.hom i) }
instance:(incl a C).Additive where
 map_add:=rfl
instance (i:I):(eval a C i).Additive where
 map_add:=rfl
@[simp] lemma zero_hom (i:I):(0:X ⟶ Y).hom i=0:=rfl
@[simp] lemma add_hom (f g:X ⟶ Y) (i:I):(f+g).hom i=f.hom i+g.hom i:=rfl
lemma isZero_iff:IsZero X ↔ ∀ i,IsZero (X.pieces i):=by
 simp only [IsZero.iff_id_eq_zero]
 exact ⟨fun h i => congrArg (fun f:X ⟶ X => f.hom i) h,fun h => hom_ext h⟩
def sumFrame (s : ∀ i,SumFrame (X.pieces i) (Y.pieces i) (Z.pieces i)):
  SumFrame X Y Z where
 inl:=⟨fun i => (s i).inl⟩
 inr:=⟨fun i => (s i).inr⟩
 fst:=⟨fun i => (s i).fst⟩
 snd:=⟨fun i => (s i).snd⟩
 total:=hom_ext fun i => (s i).total
 inl_fst:=hom_ext fun i => (s i).inl_fst
 inl_snd:=hom_ext fun i => (s i).inl_snd
 inr_fst:=hom_ext fun i => (s i).inr_fst
 inr_snd:=hom_ext fun i => (s i).inr_snd
end
variable (C) in
def finiteSupport:ObjectProperty (∀ i,C i):=
 fun X => Set.Finite {i | ¬ IsZero (X i)}
variable [∀ i,Abelian (C i)]
open scoped ZeroObject
instance:(finiteSupport C).IsSerreClass where
 exists_zero:=⟨fun _ => 0,Pi.isZero_iff.mpr fun _ => isZero_zero _,Set.finite_empty.subset
  fun _ h => (h (isZero_zero _)).elim⟩
 prop_of_mono f _ h:=Set.Finite.subset h fun i hn hz => by
  have:=(Pi.mono_iff f).mp inferInstance i
  exact hn (IsZero.of_mono (f i) hz)
 prop_of_epi f _ h:=Set.Finite.subset h fun i hn hz => by
  have:=(Pi.epi_iff f).mp inferInstance i
  exact hn (IsZero.of_epi (f i) hz)
 prop_X₂_of_shortExact {S} hs h k:=by
  refine (Set.Finite.union h k).subset fun i hn => ?_
  change (¬ IsZero (S.X₁ i)) ∨ ¬ IsZero (S.X₃ i)
  by_contra! hz
  exact hn ((hs.exact.map (Pi.eval C i)).isZero_X₂ (hz.1.eq_of_src ..) (hz.2.eq_of_tgt ..))
variable (a C) in
def toFinite:Slices a C ⥤ (finiteSupport C).FullSubcategory:=
 (finiteSupport C).lift (incl a C) (fun X => X.finite)
instance:(toFinite a C).IsEquivalence where
 faithful:=⟨fun h => (incl a C).map_injective (congrArg (finiteSupport C).ι.map h)⟩
 full:=⟨fun f => ⟨⟨f.hom⟩,rfl⟩⟩
 essSurj:=⟨fun X => ⟨⟨X.obj,X.property⟩,⟨Iso.refl _⟩⟩⟩
instance:Abelian (Slices a C):=
 letI:HasFiniteProducts (Slices a C):=⟨fun _ =>
  Adjunction.hasLimitsOfShape_of_equivalence (toFinite a C)⟩
 abelianOfEquivalence (toFinite a C)
instance:PreservesFiniteLimits (incl a C):=
 comp_preservesFiniteLimits (toFinite a C) ((finiteSupport C).ι)
instance:PreservesFiniteColimits (incl a C):=
 comp_preservesFiniteColimits (toFinite a C) ((finiteSupport C).ι)
instance (i:I):PreservesFiniteLimits (eval a C i):=
 comp_preservesFiniteLimits (incl a C) (Pi.eval C i)
instance (i:I):PreservesFiniteColimits (eval a C i):=
 comp_preservesFiniteColimits (incl a C) (Pi.eval C i)
lemma mono_iff (f:X ⟶ Y):Mono f ↔ ∀ i,Mono (f.hom i):=
 ⟨fun _ => (Pi.mono_iff ((incl a C).map f)).mp inferInstance,
  fun h => (incl a C).mono_of_mono_map ((Pi.mono_iff _).mpr h)⟩
lemma epi_iff (f:X ⟶ Y):Epi f ↔ ∀ i,Epi (f.hom i):=
 ⟨fun _ => (Pi.epi_iff ((incl a C).map f)).mp inferInstance,
  fun h => (incl a C).epi_of_epi_map ((Pi.epi_iff _).mpr h)⟩
variable {D:Type*} [Category* D]
lemma preservesFiniteLimits (F:D ⥤ Slices a C)
  (h : ∀ i,PreservesFiniteLimits (F ⋙ eval a C i)):PreservesFiniteLimits F:=by
 have:=Pi.preservesFiniteLimitsOfEval (F ⋙ incl a C) h
 exact preservesFiniteLimits_of_reflects_of_preserves F (incl a C)
lemma preservesFiniteColimits (F:D ⥤ Slices a C)
  (h : ∀ i,PreservesFiniteColimits (F ⋙ eval a C i)):PreservesFiniteColimits F:=by
 have:=Pi.preservesFiniteColimitsOfEval (F ⋙ incl a C) h
 exact preservesFiniteColimits_of_reflects_of_preserves F (incl a C)
def part (s:Subobject X) (i:I):Subobject (X.pieces i):=
 s.fmap (eval a C i)
lemma part_eq (s:Subobject X) (i:I):
  part s i=(s.fmap (incl a C)).evalPi i:=
 Subobject.fmap_comp (incl a C) (Pi.eval C i) s
lemma le_iff {s t:Subobject X}:s≤t ↔ ∀ i,part s i≤part t i:=by
 rw [← Subobject.fmap_le_fmap_iff (incl a C),Subobject.le_iff_evalPi]
 simp only [part_eq]
 rfl
lemma part_ext {s t:Subobject X} (h : ∀ i,part s i=part t i):s=t:=
 le_antisymm (le_iff.mpr fun i => (h i).le) (le_iff.mpr fun i => (h i).ge)
lemma fmap_incl_surjective (X:Slices a C):
  Function.Surjective (Subobject.fmap (incl a C) (X:=X)):=by
 intro s
 let Y:Slices a C:=⟨s,(finiteSupport C).prop_of_mono s.arrow X.finite⟩
 let f:Y ⟶ X:=⟨s.arrow⟩
 refine ⟨imageSubobject f, ?_⟩
 rw [Subobject.fmap_image]
 change imageSubobject s.arrow=s
 rw [imageSubobject_mono,Subobject.mk_arrow]
lemma part_surjective (X:Slices a C):Function.Surjective (part (X:=X)):=by
 intro t
 obtain ⟨s,hs⟩:=fmap_incl_surjective X (Subobject.pi t)
 exact ⟨s,funext fun i => by erw [part_eq,hs,Subobject.evalPi_pi]⟩
def cuts (X:Slices a C):Subobject X ≃o ∀ i,Subobject (X.pieces i) where
 toEquiv:=Equiv.ofBijective part ⟨fun _ _ h => part_ext (congrFun h),part_surjective X⟩
 map_rel_iff':=le_iff.symm
@[simp] lemma part_cuts_symm (t : ∀ i,Subobject (X.pieces i)) (i:I):
  part ((cuts X).symm t) i=t i:=
 congrFun ((cuts X).apply_symm_apply t) i
@[simp] lemma part_push (s:Subobject X) (f:X ⟶ Y) (i:I):
  part (s.push f) i=(part s i).push (f.hom i):=
 Subobject.fmap_push (eval a C i) f s
@[simp] lemma part_pull (s:Subobject Y) (f:X ⟶ Y) (i:I):
  part (s.pull f) i=(part s i).pull (f.hom i):=
 Subobject.fmap_pull (eval a C i) f s
@[simp] lemma part_image (f:X ⟶ Y) (i:I):
  part (imageSubobject f) i=imageSubobject (f.hom i):=
 Subobject.fmap_image (eval a C i) f
@[simp] lemma part_top (X:Slices a C) (i:I):
  part (⊤:Subobject X) i=⊤:=
 Subobject.fmap_top (eval a C i)
@[simp] lemma part_bot (X:Slices a C) (i:I):
  part (⊥:Subobject X) i=⊥:=
 Subobject.fmap_bot (eval a C i)
@[simp] lemma part_inf (s t:Subobject X) (i:I):
  part (s⊓t) i=part s i⊓part t i:=
 Subobject.fmap_inf (eval a C i) s t
@[simp] lemma part_sup (s t:Subobject X) (i:I):
  part (s⊔t) i=part s i⊔part t i:=
 Subobject.fmap_sup (eval a C i) s t
def assemble (F : ∀ i,D ⥤ C i) (h : ∀ X,finiteSupport C (fun i => (F i).obj X)):
  D ⥤ Slices a C where
 obj X:=⟨_,h X⟩
 map f:=⟨fun i => (F i).map f⟩
 map_id X:=hom_ext fun i => (F i).map_id X
 map_comp f g:=hom_ext fun i => (F i).map_comp f g
variable (C) in
def axis (i j:I):C i ⥤ C j:=
 open scoped Classical in Function.update (fun j => ((CategoryTheory.Functor.const (C i)).obj (0:C j))) i (𝟭 (C i)) j
variable (a C)
def single (i:I):C i ⥤ Slices a C:=
 assemble (axis C i) (fun X => (Set.finite_singleton i).subset fun j hn => by
  simp only [Set.mem_singleton_iff]
  by_contra h
  apply hn
  change IsZero ((axis C i j).obj X)
  classical
  rw [axis,Function.update_of_ne h]
  exact isZero_zero (C j))
lemma single_eval (i:I):
  single a C i ⋙ eval a C i=𝟭 (C i):=by
 classical
 change axis C i i=𝟭 (C i)
 rw [axis,Function.update_self]
lemma single_eval_ne {i j:I} (h:j≠i):
  single a C i ⋙ eval a C j=(CategoryTheory.Functor.const (C i)).obj 0:=by
 classical
 change axis C i j=(CategoryTheory.Functor.const (C i)).obj 0
 rw [axis,Function.update_of_ne h]
instance (i:I):PreservesFiniteLimits (single a C i):=by
 apply preservesFiniteLimits
 intro j
 obtain rfl | h:=eq_or_ne j i
 · rw [single_eval]; infer_instance
 · rw [single_eval_ne _ _ h]
   exact ⟨fun _ => ⟨fun {_} => ⟨fun _ => ⟨⟨fun _ => 0,
    fun _ _ => (isZero_zero (C j)).eq_of_tgt ..,
    fun _ _ _ => (isZero_zero (C j)).eq_of_tgt ..⟩⟩⟩⟩⟩
instance (i:I):PreservesFiniteColimits (single a C i):=by
 apply preservesFiniteColimits
 intro j
 obtain rfl | h:=eq_or_ne j i
 · rw [single_eval]; infer_instance
 · rw [single_eval_ne _ _ h]
   exact ⟨fun _ => ⟨fun {_} => ⟨fun _ => ⟨⟨fun _ => 0,
    fun _ _ => (isZero_zero (C j)).eq_of_src ..,
    fun _ _ _ => (isZero_zero (C j)).eq_of_src ..⟩⟩⟩⟩⟩
def atSingle (i:I) (x:C i):((single a C i).obj x).pieces i ≅ x:=
 (eqToIso (single_eval a C i)).app x
lemma atSingle_naturality (i:I) {x y:C i} (f:x ⟶ y):
  ((single a C i).map f).hom i ≫ (atSingle a C i y).hom =
   (atSingle a C i x).hom ≫ f:=
 (eqToIso (single_eval a C i)).hom.naturality f
lemma atSingle_naturality_assoc (i:I) {x y:C i} (f:x ⟶ y)
  {BXZ} (BXw:_ ⟶ BXZ):
  ((single a C i).map f).hom i ≫ (atSingle a C i y).hom ≫ BXw=(atSingle a C i x).hom ≫ f ≫ BXw:=by
 apply BX.Follow.two
 apply atSingle_naturality <;> assumption
variable {a C}
structure InGrade (i:I) (X:Slices a C):Prop where
 off : ∀ {j},j≠i → IsZero (X.pieces j)
variable {i j:I}
omit [∀ i,Abelian (C i)] in
lemma inGrade_iff_support:InGrade i X ↔ X.support⊆{i}:=by
 simp only [Finset.subset_iff,Finset.mem_singleton]
 exact ⟨fun h j hj => by_contra fun hn => (notMem_support.mpr (h.off hn)) hj,
  fun h => ⟨fun {_} hn => notMem_support.mp fun hm => hn (h hm)⟩⟩
omit [∀ i,Abelian (C i)] in
lemma InGrade.hom_ext (hx:InGrade i X) {f g:X ⟶ Y} (h:f.hom i=g.hom i):f=g:=by
 refine Slices.hom_ext fun j => ?_
 obtain rfl | hj:=eq_or_ne j i
 · exact h
 · exact (hx.off hj).eq_of_src ..
lemma InGrade.zero (hx:InGrade i X) (hy:InGrade j Y) (h:i≠j) (f:X ⟶ Y):f=0:=
 hx.hom_ext ((hy.off h).eq_of_tgt ..)
variable (a C) in
lemma inGrade_single (i:I) (x:C i):InGrade i ((single a C i).obj x):=by
 constructor
 intro j h
 change IsZero ((single a C i ⋙ eval a C j).obj x)
 rw [single_eval_ne _ _ h]
 exact isZero_zero (C j)
def InGrade.iso (hx:InGrade i X) (hy:InGrade i Y) (e:X.pieces i ≅ Y.pieces i):
  X ≅ Y:=
 open scoped Classical in Slices.iso fun j =>
  if h:j=i then h ▸ e else (hx.off h).iso (hy.off h)
def InGrade.fromSingle (hx:InGrade i X):(single a C i).obj (X.pieces i) ≅ X:=
 (inGrade_single ..).iso hx (atSingle ..)
variable (a C)
instance (i:I):(single a C i).Faithful where
 map_injective {x y} f g h:=by
  rw [← cancel_epi (atSingle a C i x).hom, ← atSingle_naturality,h,atSingle_naturality]
instance (i:I):(single a C i).Full where
 map_surjective {x y} f:=by
  refine ⟨(atSingle a C i x).inv ≫ f.hom i ≫ (atSingle a C i y).hom,
   (inGrade_single ..).hom_ext ?_⟩
  rw [← cancel_mono (atSingle a C i y).hom,atSingle_naturality,Iso.hom_inv_id_assoc]
instance (i:I):(single a C i).Additive:=Functor.additive_of_preserves_binary_products _
variable {a C}
lemma induction [Nonempty I] {P:Slices a C → Prop}
  (base : ∀ i X,InGrade i X → P X)
  (add : ∀ {X Y Z},SumFrame X Y Z → Disjoint X.support Y.support → P X → P Y → P Z)
  (X:Slices a C):P X:=by
 classical
 suffices ∀ s (X:Slices a C),X.support⊆s → P X from this _ X (by rfl)
 intro s
 induction s using Finset.induction with
 | empty =>
   intro X h
   exact base (Classical.ofNonempty) X
    (inGrade_iff_support.mpr (h.trans (Finset.empty_subset _)))
 | @insert i s hi ih =>
   intro X h
   let l j:=if j=i then X.pieces j else 0
   let r j:=if j=i then 0 else X.pieces j
   have hl (j) (n:j≠i):IsZero (l j):=by simpa [l,n] using isZero_zero (C j)
   have hr (j) (n : ¬ j∈s):IsZero (r j):=by
    unfold r
    split
    · exact isZero_zero _
    next e =>
     exact notMem_support.mp (fun h' => n ((Finset.mem_insert.mp (h h')).resolve_left e))
   let L:Slices a C:=⟨l,(Set.finite_singleton i).subset fun j hn =>
    by_contra fun ne => hn (hl j ne)⟩
   let R:Slices a C:=⟨r,s.finite_toSet.subset fun j hn =>
    by_contra fun ne => hn (hr j ne)⟩
   have hL:InGrade i L:=⟨hl _⟩
   have hR:R.support⊆s:=fun j hj => by_contra fun ne =>
    (notMem_support (X:=R)).mpr (hr j ne) hj
   refine add (sumFrame ?_)
    ((Finset.disjoint_singleton_left.mpr hi).mono (inGrade_iff_support.mp hL) hR)
    (base _ _ hL) (ih _ hR)
   intro j
   change SumFrame (l j) (r j) (X.pieces j)
   unfold l r
   split
   · exact SumFrame.zeroRight _ (isZero_zero _)
   · exact (SumFrame.zeroRight _ (isZero_zero _)).swap
omit [∀ i,Abelian (C i)] in
lemma InGrade.hom_ext' (hy:InGrade i Y) {f g:X ⟶ Y} (h:f.hom i=g.hom i):
  f=g:=by
 refine Slices.hom_ext fun j => ?_
 obtain rfl | hj:=eq_or_ne j i
 · exact h
 · exact (hy.off hj).eq_of_tgt ..
def atArrow (i:I) (f:X.pieces i ⟶ Y.pieces i):X ⟶ Y:=
 open scoped Classical in ⟨Function.update (fun j => (0:X.pieces j ⟶ Y.pieces j)) i f⟩
@[simp] lemma atArrow_apply (i:I) (f:X.pieces i ⟶ Y.pieces i):
  (atArrow i f).hom i=f:=
 by simp [atArrow]
variable (a C)
def inPart (i:I):eval a C i ⋙ single a C i ⟶ 𝟭 _ where
 app X:=atArrow i (atSingle a C i _).hom
 naturality X Y f:=(inGrade_single ..).hom_ext (by
  erw [comp_hom,comp_hom,atArrow_apply,atArrow_apply]
  exact atSingle_naturality a C i (f.hom i))
def outPart (i:I):𝟭 _ ⟶ eval a C i ⋙ single a C i where
 app X:=atArrow i (atSingle a C i _).inv
 naturality X Y f:=(inGrade_single ..).hom_ext' (by
  erw [comp_hom,comp_hom,atArrow_apply,atArrow_apply,
   Iso.comp_inv_eq,Category.assoc,atSingle_naturality a C i (f.hom i),
   Iso.inv_hom_id_assoc]
  rfl)
variable {a C}
lemma sum_hom {K:Type*} (s:Finset K) (f:K → (X ⟶ Y)) (i:I):
  (∑ k∈s,f k).hom i = ∑ k∈s,(f k).hom i:=
 (eval a C i).map_sum _ _
lemma total (X:Slices a C) {s:Finset I} (hs:X.support⊆s):
  (∑ i∈s,(show X ⟶ X from (outPart a C i).app X ≫ (inPart a C i).app X))=𝟙 X:=by
 refine hom_ext fun i => ?_
 by_cases hi:i∈X.support
 · erw [sum_hom,id_hom,Finset.sum_eq_single_of_mem i (hs hi)]
   · change (atArrow i _ ≫ atArrow i _).hom i=𝟙 _
     erw [comp_hom,atArrow_apply,atArrow_apply,Iso.inv_hom_id]
   · intro j _ ne
     have h:IsZero (((eval a C j ⋙ single a C j).obj X).pieces i):=
      (inGrade_single ..).off ne.symm
     erw [comp_hom,h.eq_of_src (((inPart a C j).app X).hom i) 0,comp_zero]
 · exact (notMem_support.mp hi).eq_of_src ..
end Slices
end CurveBSD.BSD.SharedCat
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
open BSD.P2.Count
open Filter
open scoped ENNReal
namespace BSD.H2
inductive Letter
 | atom (n:ℕ) (grp:AddCommGroup (Fin n))
 | unit
 | prod (A B:Letter)
namespace Letter
structure Point (n:ℕ) (_grp:AddCommGroup (Fin n)) where
 val:Fin n
namespace Point
variable (n:ℕ) (g:AddCommGroup (Fin n))
def equiv:Point n g ≃ Fin n:=⟨val,mk,fun _ => rfl,fun _ => rfl⟩
instance:AddCommGroup (Point n g) := @Equiv.addCommGroup _ _ (equiv n g) g
instance:Finite (Point n g):=Finite.of_equiv _ (equiv n g).symm
end Point
abbrev carrier:Letter → Type:=
 Letter.rec Point Unit (fun _ _ a b => a×b)
instance:CoeSort Letter Type:=⟨carrier⟩
instance grp:(A:Letter) → AddCommGroup A:=
 Letter.rec (fun n g => inferInstanceAs (AddCommGroup (Point n g))) (inferInstanceAs (AddCommGroup Unit))
  (fun A B _ _ => inferInstanceAs (AddCommGroup (A×B)))
instance fin:(A:Letter) → Finite A:=
 Letter.rec (fun n g => inferInstanceAs (Finite (Point n g))) (inferInstanceAs (Finite Unit))
  (fun A B _ _ => inferInstanceAs (Finite (A×B)))
def of (X:Type*) [AddCommGroup X] [Finite X]:Letter:=
 .atom _ (Finite.equivFin X).symm.addCommGroup
def equiv (X:Type*) [AddCommGroup X] [Finite X]:X ≃+ of X:=
 (show of X ≃+ X from
  ((Point.equiv _ (Finite.equivFin X).symm.addCommGroup).trans
   (Finite.equivFin X).symm).addEquiv).symm
variable {A B C D:Letter}
structure Hom (A B:Letter) where
 e:A ≃ B
instance:Groupoid Letter where
 Hom:=Hom
 id _:=⟨.refl _⟩
 comp f g:=⟨f.e.trans g.e⟩
 inv f:=⟨f.e.symm⟩
 id_comp _:=rfl
 comp_id _:=rfl
 assoc _ _ _:=rfl
 inv_comp f:=congrArg Hom.mk (Equiv.symm_trans_self f.e)
 comp_inv f:=congrArg Hom.mk (Equiv.self_trans_symm f.e)
instance:CoeFun (A ⟶ B) (fun _ => A → B):=⟨fun f => f.e⟩
lemma hom_ext {f g:A ⟶ B} (h : ∀ x,f x=g x):f=g:=
 congrArg Hom.mk (Equiv.ext h)
def iso (e:A ≃ B):A ≅ B:=
 ⟨⟨e⟩,Groupoid.inv ⟨e⟩,Groupoid.comp_inv _,Groupoid.inv_comp _⟩
instance:MonoidalCategory Letter where
 tensorObj:=prod
 tensorUnit:=unit
 whiskerLeft _ _ _ f:=⟨Equiv.prodCongr (.refl _) f.e⟩
 whiskerRight f _:=⟨Equiv.prodCongr f.e (.refl _)⟩
 tensorHom f g:=⟨Equiv.prodCongr f.e g.e⟩
 associator A B C:=iso (.prodAssoc A B C)
 leftUnitor A:=iso (.punitProd A)
 rightUnitor A:=iso (.prodPUnit A)
 tensorHom_def _ _:=rfl
 id_tensorHom_id _ _:=rfl
 tensorHom_comp_tensorHom _ _ _ _:=rfl
 whiskerLeft_id _ _:=rfl
 id_whiskerRight _ _:=rfl
 associator_naturality _ _ _:=rfl
 leftUnitor_naturality _:=rfl
 rightUnitor_naturality _:=rfl
 pentagon _ _ _ _:=rfl
 triangle _ _:=rfl
instance:SymmetricCategory Letter where
 braiding A B:=iso (.prodComm A B)
 braiding_naturality_left _ _:=rfl
 braiding_naturality_right _ _ _ _:=rfl
 hexagon_forward _ _ _:=rfl
 hexagon_reverse _ _ _:=rfl
 symmetry _ _:=rfl
@[simp] theorem id_apply (x:A):(𝟙 A) x=x:=rfl
@[simp] theorem comp_apply (f:A ⟶ B) (g:B ⟶ C) (x:A):
  (f ≫ g) x=g (f x):=rfl
@[simp] theorem tensor_apply (f:A ⟶ C) (g:B ⟶ D) (x:(A ⊗ B:Letter)):
  (f ⊗ₘ g) x=(f x.1,g x.2):=rfl
@[simp] theorem braiding_apply (x:(A ⊗ B:Letter)):
  (β_ A B).hom x=(x.2,x.1):=rfl
def controlled (g:A → Equiv.Perm B):A ⊗ B ⟶ A ⊗ B:=
 ⟨{
  toFun x:=(x.1,g x.1 x.2)
  invFun x:=(x.1,(g x.1).symm x.2)
  left_inv x:=Prod.ext rfl ((g x.1).symm_apply_apply x.2)
  right_inv x:=Prod.ext rfl ((g x.1).apply_symm_apply x.2)
 }⟩
def shear (f:A → B):A ⊗ B ⟶ A ⊗ B:=
 controlled (fun a => Equiv.addRight (f a))
@[simp] theorem shear_apply (f:A → B) (x:(A ⊗ B:Letter)):
  shear f x=(x.1,x.2+f x.1):=rfl
end Letter
open BSD.P2
abbrev RateBound (s:Option Scale) (f:ℕ → Letter):Prop:=
 s.elim True (fun σ => rate σ (fun n => Nat.card (f n)) ≠ ∞)
structure Label (σ:Option Scale) where
 val:ℕ → Letter
 bounded:RateBound σ val
namespace Label
variable {σ:Option Scale}
instance:CoeFun (Label σ) (fun _ => ℕ → Letter):=⟨val⟩
abbrev Map (A B:Label σ) := ∀ n,A n → B n
def rate {σ:Scale} (A:Label σ):ℝ:=
 (Count.rate σ (fun n => Nat.card (A n))).toReal
lemma rate_nonneg {σ:Scale} (A:Label σ):0≤A.rate:=ENNReal.toReal_nonneg
def unit:Label σ where
 val _:=𝟙_ Letter
 bounded:=by
  cases σ with
  | none => trivial
  | some σ => exact (rate_const _ _).trans_ne ENNReal.zero_ne_top
lemma prod_aux {σ:Scale} (A B:Label σ):
  Count.rate σ (fun n => Nat.card (A n×B n)) =
   Count.rate σ (fun n => Nat.card (A n))+Count.rate σ (fun n => Nat.card (B n)):=by
 simp only [Nat.card_prod]
 exact rate_mul (Eventually.of_forall fun _ => Nat.card_pos)
  (Eventually.of_forall fun _ => Nat.card_pos)
def prod (A B:Label σ):Label σ where
 val n:=A n ⊗ B n
 bounded:=by
  cases σ with
  | none => trivial
  | some σ =>
    exact (prod_aux A B).trans_ne (ENNReal.add_ne_top.mpr ⟨A.bounded,B.bounded⟩)
variable {A B C D:Label σ}
structure Hom (A B:Label σ) where
 e : ∀ n,A n ≃ B n
instance:Groupoid (Label σ) where
 Hom:=Hom
 id _:=⟨fun _ => .refl _⟩
 comp f g:=⟨fun n => (f.e n).trans (g.e n)⟩
 inv f:=⟨fun n => (f.e n).symm⟩
 id_comp _:=rfl
 comp_id _:=rfl
 assoc _ _ _:=rfl
 inv_comp f:=congrArg Hom.mk (funext fun n => Equiv.symm_trans_self (f.e n))
 comp_inv f:=congrArg Hom.mk (funext fun n => Equiv.self_trans_symm (f.e n))
instance:CoeFun (A ⟶ B) (fun _ => Map A B):=⟨fun f n => f.e n⟩
lemma hom_ext {f g:A ⟶ B} (h : ∀ n x,f n x=g n x):f=g:=
 congrArg Hom.mk (funext fun n => Equiv.ext (h n))
def iso (e : ∀ n,A n ≃ B n):A ≅ B:=
 ⟨⟨e⟩,Groupoid.inv ⟨e⟩,Groupoid.comp_inv _,Groupoid.inv_comp _⟩
instance:MonoidalCategory (Label σ) where
 tensorObj:=prod
 tensorUnit:=unit
 whiskerLeft _ _ _ f:=⟨fun n => Equiv.prodCongr (.refl _) (f.e n)⟩
 whiskerRight f _:=⟨fun n => Equiv.prodCongr (f.e n) (.refl _)⟩
 tensorHom f g:=⟨fun n => Equiv.prodCongr (f.e n) (g.e n)⟩
 associator A B C:=iso (fun n => .prodAssoc (A n) (B n) (C n))
 leftUnitor A:=iso (fun n => .punitProd (A n))
 rightUnitor A:=iso (fun n => .prodPUnit (A n))
 tensorHom_def _ _:=rfl
 id_tensorHom_id _ _:=rfl
 tensorHom_comp_tensorHom _ _ _ _:=rfl
 whiskerLeft_id _ _:=rfl
 id_whiskerRight _ _:=rfl
 associator_naturality _ _ _:=rfl
 leftUnitor_naturality _:=rfl
 rightUnitor_naturality _:=rfl
 pentagon _ _ _ _:=rfl
 triangle _ _:=rfl
instance:SymmetricCategory (Label σ) where
 braiding A B:=iso (fun n => .prodComm (A n) (B n))
 braiding_naturality_left _ _:=rfl
 braiding_naturality_right _ _ _ _:=rfl
 hexagon_forward _ _ _:=rfl
 hexagon_reverse _ _ _:=rfl
 symmetry _ _:=rfl
@[simp] theorem rate_unit {σ:Scale}:(𝟙_ (Label σ)).rate=0:=
 (congrArg ENNReal.toReal (rate_const _ (Nat.card Unit))).trans ENNReal.toReal_zero
@[simp] theorem rate_tensor {σ:Scale} (A B:Label σ):(A ⊗ B).rate=A.rate+B.rate:=
 (congrArg ENNReal.toReal (prod_aux A B)).trans (ENNReal.toReal_add A.bounded B.bounded)
@[simp] theorem id_apply (n) (x:A n):(𝟙 A) n x=x:=rfl
@[simp] theorem comp_apply (f:A ⟶ B) (g:B ⟶ C) (n) (x:A n):
  (f ≫ g) n x=g n (f n x):=rfl
@[simp] theorem tensor_apply (f:A ⟶ C) (g:B ⟶ D) (n) (x:(A ⊗ B) n):
  (f ⊗ₘ g) n x=(f n x.1,g n x.2):=rfl
@[simp] theorem braiding_apply (n) (x:(A ⊗ B) n):
  (β_ A B).hom n x=(x.2,x.1):=rfl
def controlled (g : ∀ n,A n → Equiv.Perm (B n)):A ⊗ B ⟶ A ⊗ B:=
 ⟨fun n => (Letter.controlled (g n)).e⟩
def shear (f:Map A B):A ⊗ B ⟶ A ⊗ B:=
 ⟨fun n => (Letter.shear (f n)).e⟩
@[simp] theorem shear_apply (f:Map A B) (n) (x:(A ⊗ B) n):
  shear f n x=(x.1,x.2+f n x.1):=rfl
def eval (n:ℕ):Label σ ⥤ Letter where
 obj A:=A n
 map f:=⟨f.e n⟩
 map_id _:=rfl
 map_comp _ _:=rfl
instance (n:ℕ):(eval (σ:=σ) n).Braided where
 ε:=𝟙 _
 μ _ _:=𝟙 _
 δ _ _:=𝟙 _
 η:=𝟙 _
 μ_natural_left _ _:=rfl
 μ_natural_right _ _:=rfl
 δ_natural_left _ _:=rfl
 δ_natural_right _ _:=rfl
 associativity _ _ _:=rfl
 left_unitality _:=rfl
 right_unitality _:=rfl
 oplax_associativity _ _ _:=rfl
 oplax_left_unitality _:=rfl
 oplax_right_unitality _:=rfl
 ε_η:=rfl
 η_ε:=rfl
 μ_δ _ _:=rfl
 δ_μ _ _:=rfl
 braided _ _:=rfl
def of (σ:Scale) (X:ℕ → Type*) [∀ n,AddCommGroup (X n)] [∀ n,Finite (X n)]
  (h:Count.rate σ (fun n => Nat.card (X n)) ≠ ∞):Label σ where
 val n:=Letter.of (X n)
 bounded:=(rate_congr (Eventually.of_forall fun n =>
  Nat.card_congr (Letter.equiv (X n)).symm.toEquiv)).trans_ne h
def equiv (σ:Scale) (X:ℕ → Type*) [∀ n,AddCommGroup (X n)] [∀ n,Finite (X n)]
  (h:Count.rate σ (fun n => Nat.card (X n)) ≠ ∞) (n:ℕ):
  X n ≃+ of σ X h n:=Letter.equiv _
def includeAll (σ:Option Scale):Label σ ⥤ Label none where
 obj A:=⟨A.val,trivial⟩
 map f:=⟨f.e⟩
 map_id _:=rfl
 map_comp _ _:=rfl
instance:(includeAll σ).Braided where
 ε:=𝟙 _
 μ _ _:=𝟙 _
 δ _ _:=𝟙 _
 η:=𝟙 _
 μ_natural_left _ _:=rfl
 μ_natural_right _ _:=rfl
 δ_natural_left _ _:=rfl
 δ_natural_right _ _:=rfl
 associativity _ _ _:=rfl
 left_unitality _:=rfl
 right_unitality _:=rfl
 oplax_associativity _ _ _:=rfl
 oplax_left_unitality _:=rfl
 oplax_right_unitality _:=rfl
 ε_η:=rfl
 η_ε:=rfl
 μ_δ _ _:=rfl
 δ_μ _ _:=rfl
 braided _ _:=rfl
end Label
end BSD.H2
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H.Restrict
open Prob P2 SharedCat Filter Topology Real
open scoped BigOperators
variable {ι:Type}
namespace Round
def searchErr (r:Round ι):ℝ:=100*(r.D+1)*r.slack
lemma tendsto_searchErr {α:Type*} {l:Filter α} {r:α → Round ι}
  (hk:Tendsto (fun n => (r n).k) l atTop):
  Tendsto (fun n => (r n).searchErr) l (𝓝 0):=by
 simpa only [mul_zero,searchErr,D] using
  (tendsto_slack hk).const_mul (100*(((Nat.card ι+1:ℕ):ℝ)+1))
end Round
variable [Fintype ι] {r:Round ι}
variable {X Y:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
 [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
def crossAt (P:Y) (g g':Score Y) (a t b:ℝ):ℝ:=
 ((g.restrict P⊔Score.const a)⊓Score.const t).trace +
 (((g'.restrict P⊔Score.const t)⊓Score.const b).shift (-t)).trace
def Stage.deficit (s:Stage r) (P:ℝ → Y)
  (g g':Score Y) (a t b z:ℝ):=
 (b*size (P z) -
  crossAt (P z) (g.scale s.Δ⁻¹) (g'.scale s.Δ⁻¹) a t b)/(exp (-z)*s.advance)
namespace Round
variable (r) (G:Score X → Score Y) (P:Stage r → ℝ → Y)
structure Search:Prop where
 rank_lb : ∀ (s:Stage r) {z:ℝ}, |z| ≤ log r.L →
  1 - r.searchErr ≤ size (P s z) / (exp (-z)*s.advance)
 cross_lb : ∀ {f g:Score X} {a t b:ℝ},a≤t → t≤b →
  (Score.const a≤f∧f≤Score.const b) →
  (Score.const a≤g∧g≤Score.const b) →
  ∃ loss:Stage r → ℝ,(∀ s,0≤loss s)∧(𝔼 s,loss s≤r.searchErr) ∧
   ∀ (s:Stage r) {z:ℝ}, |z| ≤ log r.L →
    b-(f⊔g).trace/r.W-(1 + |a| + |b|)*loss s ≤
     s.deficit (P s) (G f) (G g) a t b z
def Permit (s:Stage r) (f:Score X):Prop:=
 f.Bounded ∧ ∀ z,((G f).scale (√r.W)⁻¹).level (s.cut z)≤P s z
end Round
end CurveBSD.BSD.H.Restrict
end
namespace CurveBSD.BSD.H.Restrict
open Real
variable {ι:Type} {r:Round ι}
namespace Round
lemma hundred_eps (r:Round ι):100*r.ε≤r.slack:=by
 have h:(1:ℝ)≤(Nat.card ι+3).factorial:=by exact_mod_cast Nat.factorial_pos _
 refine mul_le_mul_of_nonneg_right ?_ r.ε_pos.le
 unfold geoConstant
 nlinarith
lemma eps_slack (r:Round ι):r.ε≤r.slack:=
 (le_mul_of_one_le_left r.ε_pos.le (by norm_num)).trans r.hundred_eps
variable [Fintype ι]
namespace Ok
variable (hr:r.Ok) (s:Stage r)
include hr
lemma predict_margin:(r.N:ℝ)+1≤r.ε*s.Λ:=by
 apply le_trans (b:=2*(r.N:ℝ))
 · linarith only [hr.big_N]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
 linarith only [hr.steps,hr.climb_Λ s]
lemma pool_margin:
  4*s.T*exp (-(r.N:ℝ))*(r.M*(2*(r.k:ℝ))^r.D)≤r.ε:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 have hk:(0:ℝ)<r.k:=by exact_mod_cast r.k_pos
 have hM:(0:ℝ)<r.M:=by exact_mod_cast r.M_pos
 have hd:r.D*(log 2+log (r.k:ℝ))≤r.L^2:=by
  rw [sq,mul_comm]
  apply mul_le_mul _ _ (by positivity) hr.L_pos.le
  · linarith only [hr.steps,log_le_log hk hr.k_L]
  · linarith only [hr.D_up]
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
 linarith only [hr.steps,hr.cliff,hr.M_log,hr.T_log s,hd,
  log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)]
lemma seat_margin:(r.N:ℝ)^8*exp (-(r.N:ℝ))≤r.ε:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
 linarith only [hr.steps,hr.cliff]
lemma dyadic : ∃ k:ℕ,s.T^10≤((2^k:ℕ):ℝ)∧((2^k:ℕ):ℝ)≤2*s.T^10:=by
 obtain ⟨k,h₀,h₁⟩:=exists_nat_pow_near (one_le_pow₀ (hr.T_one s) (n:=10))
  (show (1:ℝ)<2 by norm_num)
 refine ⟨k+1, ?_⟩
 push_cast
 exact ⟨h₁.le,by rw [pow_succ']; gcongr⟩
end Ok
def border (r:Round ι):ℕ := ⌊r.M / √(r.N:ℝ)⌋₊
def Safe (r:Round ι) (c:r.Cell):Prop:=
 r.border≤c.val∧r.border≤c.rev.val
instance (r:Round ι) (c:r.Cell):Decidable (r.Safe c):=by unfold Safe; infer_instance
namespace Ok
variable (hr:r.Ok)
include hr
private lemma ledge {c:r.Cell} (hc:r.border≤c.val):
  2/(r.N:ℝ)≤(c+1/2)*r.spacing:=by
 have cp:0≤(c:ℝ):=by positivity
 have hu:r.M / √(r.N:ℝ)≤c+1:=calc
  _≤(r.border:ℝ)+1:=(Nat.lt_floor_add_one _).le
  _≤_:=by gcongr
 have h:r.ε/2≤r.pitch:=by rw [r.pitch_eq]; nlinarith only [r.ε_pos,r.ε_le]
 calc
  _≤(r.M / √(r.N:ℝ)/2)*((r.ε/2)/r.M):=by
   obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
   have:(0:ℝ)<r.M:=by exact_mod_cast r.M_pos
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
   linarith only [hr.steps]
  _≤_:=mul_le_mul (by linarith only [cp,hu])
   (div_le_div_of_nonneg_right h (by positivity))
   (by have:=r.ε_pos; positivity) (by positivity)
private lemma central {c:r.Cell} (hc:r.Safe c) (b:r.Bin):
  |r.center b c-r.mid b| ≤ r.pitch/2-2/r.N:=by
 have eq:c.rev.val+c.val+1=r.M:=by rw [Fin.val_rev]; omega
 have e:(c.rev+1/2)*r.spacing+(c+1/2)*r.spacing=r.pitch:=by
  rw [← add_mul]
  have:(c.rev:ℝ)+(1/2)+(c+1/2)=r.M:=by
   rw [show (c.rev:ℝ)+(1/2)+(c+1/2)=c.rev+c+(1:ℝ) by ring]
   exact_mod_cast eq
  rw [this,mul_comm,r.spacing_mul]
 rw [center,abs_le]
 constructor
 · linarith only [hr.ledge hc.1]
 · linarith only [e,hr.ledge hc.2]
lemma pilot_sep {g:ℝ} (hg:(r.N:ℝ)^2≤g) {b b':r.Bin} (h:b<b')
  {c c'} (hc:r.Safe c) (hc':r.Safe c'):
  2*r.N<g*r.center b' c'-g*r.center b c:=by
 have hn:=hr.N_pos
 have e:2*(2/(r.N:ℝ))≤r.center b' c'-r.center b c:=by
  linarith only [abs_le.mp (hr.central hc b),abs_le.mp (hr.central hc' b'),r.mid_sep h]
 rw [← mul_sub]
 refine lt_of_lt_of_le ?_ (mul_le_mul hg e (by positivity) ((sq_nonneg _).trans hg))
 field_simp; norm_num
end Ok
omit [Fintype ι] in
lemma border_count (r:Round ι):
  ((Finset.univ.filter fun c => ¬r.Safe c).card:ℝ)≤2*(r.M/√(r.N:ℝ)):=by
 let A:=Finset.univ.filter fun c:r.Cell => c.val<r.border
 have card:A.card≤r.border:=calc
  _≤(Finset.range r.border).card:=Finset.card_le_card_of_injOn Fin.val
   (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
   (fun _ _ _ _ => Fin.ext)
  _=_:=Finset.card_range _
 have sub:(Finset.univ.filter fun c => ¬r.Safe c)⊆A∪A.image Fin.rev:=by
  intro c hc
  have:=(Finset.mem_filter.mp hc).2
  by_cases h:r.border≤c.val
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
     ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge fun g => this ⟨h,g⟩⟩,Fin.rev_rev c⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h⟩)
 rw [two_mul]
 have hb:(r.border:ℝ)≤r.M/√(r.N:ℝ):=Nat.floor_le (by positivity)
 refine le_trans ?_ (add_le_add hb hb)
 exact_mod_cast (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
  (add_le_add card (Finset.card_image_le.trans card)))
def discount (r:Round ι):ℝ:=exp (-(2/r.N))
lemma Ok.discount_le (hr:r.Ok):r.discount≤1:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
 unfold discount
 rw [exp_le_one_iff,neg_nonpos]
 positivity
lemma Ok.discount_floor (hr:r.Ok):1-r.slack+2*r.ε≤r.discount:=by
 have n:2/(r.N:ℝ)≤r.ε:=by obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound; (refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_; simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]); linarith only [hr.steps]
 refine le_trans ?_ (add_one_le_exp _)
 linarith only [n,r.hundred_eps,r.ε_pos]
namespace Ok
variable (hr:r.Ok) (s:Stage r)
include hr
lemma border_loss:
  ((Finset.univ.filter fun c => ¬r.Safe c).card:ℝ)*s.q≤r.ε*s.purse:=by
 refine (mul_le_mul_of_nonneg_right r.border_count (hr.q_pos s).le).trans ?_
 have h:=hr.M_le_prize s
 rw [Stage.prize] at h
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
 have hm:(0:ℝ)<r.M:=by exact_mod_cast r.M_pos
 have hk:(0:ℝ)<r.k:=by exact_mod_cast r.k_pos
 have:=hr.q_pos s
 have:=hr.purse_pos s
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have h:=Real.log_le_log (by with_reducible_and_instances positivity) h
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at h ⊢
 linarith only [hr.steps,h,log_le_log hk hr.k_L]
lemma trim_loss:
  r.M*(s.q*exp (-(2*r.N))+s.q*exp (-(r.N:ℝ)))≤r.ε*s.purse:=by
 calc
  _≤r.M*(s.q*exp (-(r.N:ℝ))+s.q*exp (-(r.N:ℝ))):=by
   have:=hr.q_pos s
   gcongr
   linarith only [hr.N_pos]
  _≤_:=by
   rw [← two_mul]
   obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
   have hm:(0:ℝ)<r.M:=by exact_mod_cast r.M_pos
   have:=hr.q_pos s
   have:=hr.purse_pos s
   have q:=hr.q_le_purse s
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   have q:=Real.log_le_log (by with_reducible_and_instances positivity) q
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at q ⊢
   linarith only [hr.steps,hr.cliff,hr.M_log,q]
end Ok
end Round
namespace Stage
variable [Fintype ι] (s:Stage r)
def net (c:r.Cell):ℝ:=
 if r.Safe c then
  max 0 (r.discount*(s.ticket c-s.q*exp (-(2*r.N)))-s.q*exp (-(r.N:ℝ)))
 else 0
lemma net_nonneg (c) : 0 ≤ s.net c := by unfold net; split; exact le_max_left ..; rfl
lemma sum_net (hr:r.Ok):
  (1-r.slack)*s.purse ≤ ∑ c,s.net c:=by
 have hq:=hr.q_pos s
 have low (c):r.discount*s.ticket c -
   (s.q*exp (-(2*r.N))+s.q*exp (-(r.N:ℝ))) -
   (if ¬r.Safe c then s.q else 0) ≤ s.net c := by
  by_cases h:r.Safe c
  · rw [ite_eq_right (not_not_intro h),sub_zero,net,ite_eq_left h]
    refine le_trans ?_ (le_max_right _ _)
    have a:=mul_le_of_le_one_left
     (show 0 ≤ s.q * exp (-(2*r.N)) by positivity) hr.discount_le
    linarith only [a]
  · rw [ite_eq_left h]
    refine le_trans ?_ (s.net_nonneg _)
    rw [sub_nonpos]
    refine (sub_le_self _ (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_left (hr.ticket_le s c)
     (show 0≤r.discount from (exp_pos _).le)).trans
      (mul_le_of_le_one_left hq.le hr.discount_le)
 refine le_trans ?_ (Finset.sum_le_sum fun c _ => low c)
 rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum, ← purse,
  Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, ← Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul]
 have:=mul_le_mul_of_nonneg_right hr.discount_floor (hr.purse_pos s).le
 linarith only [this,hr.border_loss s,hr.trim_loss s]
end Stage
end CurveBSD.BSD.H.Restrict
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {K:Type} [Field K]
namespace GenericFree
open scoped TensorProduct
variable {X Y:Scheme.{0}}
def FlatOpen (f:X ⟶ Y) (x:X):Prop:=
 ∃ (Z:Scheme.{0}) (i:Z ⟶ X),IsOpenImmersion i∧x∈Set.range i∧Flat (i ≫ f)
variable [IsDomain R]
lemma flatOpen_alg [Algebra R S] [Algebra.FiniteType R S]:
  ∃ r:R,r≠0 ∧ ∀ x:Spec (.of S),
   spMap (algebraMap R S) x∈PrimeSpectrum.basicOpen r →
   FlatOpen (spMap (algebraMap R S)) x:=by
 obtain ⟨r,hr,h⟩:=exists_free R S
 let A:=Localization.Away r
 let:Algebra S (A ⊗[R] S):=Algebra.TensorProduct.rightAlgebra
 have:=IsLocalization.Away.tensorRight (S:=S) r A
 have:=h A
 have:Module.Flat R (A ⊗[R] S):=Module.Flat.trans R A _
 refine ⟨r,hr,fun x hx ↦ ⟨_,spMap (algebraMap S (A ⊗[R] S)),
  IsOpenImmersion.of_isLocalization (algebraMap R S r), ?_, ?_⟩⟩
 · exact (PrimeSpectrum.localization_away_comap_range (A ⊗[R] S)
    (algebraMap R S r)).symm ▸ hx
 rw [← spMap_comp, ← IsScalarTower.algebraMap_eq]
 exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr this)
lemma flatOpen_Spec {A:CommRingCat} (f:Spec A ⟶ Spec (.of R)) [LocallyOfFiniteType f]:
  ∃ r:R,r≠0 ∧ ∀ x,f x∈PrimeSpectrum.basicOpen r → FlatOpen f x:=by
 obtain ⟨a,rfl⟩:=Spec.map_surjective f
 have:=(HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ:=a)).mp inferInstance
 algebraize [a.hom]
 exact flatOpen_alg (S:=A)
lemma flatOpen (f:X ⟶ Spec (.of R)) [LocallyOfFiniteType f] [QuasiCompact f]:
  ∃ r:R,r≠0 ∧ ∀ x,f x∈PrimeSpectrum.basicOpen r → FlatOpen f x:=by
 have:=QuasiCompact.compactSpace_of_compactSpace f
 obtain ⟨s,hs⟩:=isCompact_univ.elim_finite_subcover _
  (fun i ↦ (X.affineCover.f i).isOpenEmbedding.isOpen_range)
  (fun x _ ↦ Set.mem_iUnion.mpr (X.affineCover.exists_eq x))
 choose r hr h using fun i ↦
  @flatOpen_Spec R _ _ _ (X.affineCover.f i ≫ f)
   (inferInstanceAs (LocallyOfFiniteType (X.affineCover.f i ≫ f)))
 refine ⟨_,Finset.prod_ne_zero_iff (s:=s) |>.mpr (fun i _ ↦ hr i),fun x hx ↦ ?_⟩
 obtain ⟨i,hi,y,rfl⟩:=Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
 obtain ⟨Z,j,ho,⟨z,rfl⟩,hj⟩:=h i y (fun hi' ↦ hx (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ hi) hi'))
 change Z ⟶ X.affineCover.X i at j
 change IsOpenImmersion j at ho
 exact ⟨_,j ≫ X.affineCover.f i,inferInstance,⟨z,rfl⟩,by rwa [Category.assoc]⟩
lemma exists_flat_open (f:X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsDominant f]
  (s:Y ⟶ Spec (.of K)) [Smooth s] [Nonempty Y]:
  ∃ (Z:Scheme.{0}) (i:Z ⟶ X),Nonempty Z∧IsOpenImmersion i∧Flat (i ≫ f):=by
 obtain ⟨A,_,j,_, -, _, -⟩:=SmoothIntegral.normalChart s (Classical.arbitrary Y)
 obtain ⟨a,ha,h⟩:=flatOpen (pullback.snd f j)
 let U:(Spec (.of A)).Opens:=PrimeSpectrum.basicOpen a
 obtain ⟨x,y,hy,he⟩:=f.denseRange.exists_mem_open (j.isOpenEmbedding.isOpenMap U U.2)
  (Set.Nonempty.image _ ⟨(⟨⊥,inferInstance⟩:PrimeSpectrum A),ha⟩)
 obtain ⟨z,rfl⟩:=(IsOpenImmersion.range_pullbackFst j f).ge (show f x∈Set.range j from ⟨y,he⟩)
 have:y=pullback.snd f j z:=j.isOpenEmbedding.injective
  (he.trans (congrArg (fun u:(_:Scheme.{0}) ⟶ _ => u z) (pullback.condition (f:=f) (g:=j))))
 subst y
 obtain ⟨W,i,_,⟨w,-⟩,_⟩:=h z hy
 exact ⟨W,i ≫ pullback.fst f j,⟨w⟩,inferInstance,by
  rw [Category.assoc,pullback.condition, ← Category.assoc]
  infer_instance⟩
end GenericFree
lemma Sch.exists_support_specializes [IsAlgClosed K] (X:Sch K)
  [LocallyOfFiniteType X.scheme.hom] (x:X.scheme.left):
  ∃ y:X.pts K,x ⤳ X.support y:=by
 have:=LocallyOfFiniteType.jacobsonSpace X.scheme.hom
 obtain ⟨z,hz,h⟩:=nonempty_inter_closedPoints
  (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
 rw [← Sch.range_support] at h
 obtain ⟨y,rfl⟩:=h
 exact ⟨y,specializes_iff_mem_closure.mpr hz⟩
namespace GS
variable (G:GS K)
instance translate_isIso (G:GS R) (y:G.pts R):IsIso (G.translate y).scheme.left:=
 (Sch.isIso_scheme_iff _).mpr inferInstance
lemma field_nonempty:Nonempty G.scheme.left:=
 ⟨G.space.support (0:G.pts K)⟩
lemma translate_scheme (y x:G.pts K):
  (G.translate y).scheme.left (G.space.support x)=G.space.support (x+y):=by
 rw [← Sch.support_app,G.translate_app]
 congr 2
 exact G.map_id y
section
variable [IsAlgClosed K] [G.LocallyFiniteType] {Z:Scheme.{0}}
lemma exists_translate_range (i:Z ⟶ G.scheme.left) [IsOpenImmersion i] [Nonempty Z]
  (x:G.scheme.left):
  ∃ y:G.pts K,x∈Set.range (i ≫ (G.translate y).scheme.left):=by
 obtain ⟨z,hz⟩:=G.space.exists_support_specializes x
 obtain ⟨w,p,h⟩:=DenseRange.exists_mem_open Sch.dense_support
  i.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
 change G.pts K at z w
 refine ⟨z-w,hz.mem_open (i ≫ _).isOpenEmbedding.isOpen_range ⟨p, ?_⟩⟩
 change (G.translate _).scheme.left (i p)=_
 rw [h,translate_scheme,add_sub_cancel]
lemma prop_translates (P:MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
  {Y:Scheme.{0}} (f:G.scheme.left ⟶ Y)
  (i:Z ⟶ G.scheme.left) [IsOpenImmersion i] [Nonempty Z]
  (h : ∀ y,P (i ≫ (G.translate y).scheme.left ≫ f)):P f:=by
 refine (IsZariskiLocalAtSource.iff_of_openCover
  (.mkOfCovers _ _ _ (G.exists_translate_range i))).mpr (fun y ↦ ?_)
 change P ((i ≫ _) ≫ _)
 rw [Category.assoc]
 exact h y
lemma prop_of_open {H:GS K} (P:MorphismProperty Scheme.{0}) [IsZariskiLocalAtSource P]
  (u:G ⟶ H)
  (i:Z ⟶ G.scheme.left) [IsOpenImmersion i] [Nonempty Z]
  (h:P (i ≫ u.scheme.left)):P u.scheme.left:=by
 apply G.prop_translates P _ i
 intro y
 have e:=congrArg Sch.NatHom.scheme (G.translate_comp u y)
 rw [Sch.scheme_comp,Sch.scheme_comp] at e
 rw [show _ ≫ u.scheme.left=u.scheme.left ≫ _ from congrArg Over.Hom.left e,
  ← Category.assoc,P.cancel_right_of_respectsIso]
 exact h
lemma isSmooth_ac [AlgebraicGeometry.IsReduced G.scheme.left]:G.IsSmooth:=by
 have:=G.field_nonempty
 let U:=G.scheme.hom.smoothLocus
 have:Nonempty U:=G.scheme.hom.dense_smoothLocus_of_perfectField.nonempty.to_subtype
 haveI:IsZariskiLocalAtSource (@Smooth:MorphismProperty Scheme.{0}):=
  HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth)
 refine ⟨G.model,G.prop_translates (@Smooth) G.scheme.hom U.ι (fun y ↦ ?_)⟩
 rw [Over.w, ← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
 exact top_unique fun x _ ↦ x.prop
end
lemma isSmooth_of_geomReduced [G.LocallyFiniteType] [GeometricallyReduced G.scheme.hom]:
  G.IsSmooth:=by
 let a:=algebraMap K (AlgebraicClosure K)
 have:AlgebraicGeometry.IsReduced (G.bc a).scheme.left:=
  GeometricallyReduced.geometrically_isReduced _ _ _ (G.space.isPullback_bc a)
 have:=(G.bc a).isSmooth_ac
 exact IsSmooth.of_bc G a
variable {G} {H:GS K} (u:G ⟶ H) [G.LocallyFiniteType]
lemma NatHom.lft:LocallyOfFiniteType u.scheme.left:=
 have:LocallyOfFiniteType (u.scheme.left ≫ H.scheme.hom):=by rw [Over.w]; infer_instance
 locallyOfFiniteType_of_comp _ H.scheme.hom
lemma NatHom.lfp [H.LocallyFiniteType]:LocallyOfFinitePresentation u.scheme.left:=
 have:=LocallyOfFiniteType.isLocallyNoetherian H.scheme.hom
 have:=u.lft
 inferInstance
lemma surjective_of_dom_open_ac [IsAlgClosed K] [H.LocallyFiniteType]
  [IsDominant u.scheme.left] (ho:IsOpen (Set.range u.scheme.left)):
  Surjective u.scheme.left:=by
 have:=u.lft
 constructor
 intro p
 obtain ⟨y,hy⟩:=H.space.exists_support_specializes p
 change H.pts K at y
 apply hy.mem_open ho
 have ho':=ho.preimage (H.translate y).scheme.left.continuous
 have:=G.field_nonempty
 obtain ⟨x,hx⟩:=DenseRange.exists_mem_open Sch.dense_support
  (ho'.preimage u.scheme.left.continuous)
  (u.scheme.left.denseRange.exists_mem_open ho'
   ((Set.range_nonempty _).preimage (H.translate y).scheme.left.surjective))
 change G.pts K at x
 change (H.translate y).scheme.left (u.space.scheme.left (G.space.support x))∈Set.range u.scheme.left at hx
 rw [← Sch.support_app u.space,translate_scheme] at hx
 obtain ⟨w,hw⟩:=(Sch.range_app_ac u.space _).mpr hx
 change G.pts K at w
 change u.onPts K w=u.onPts K x+y at hw
 refine (Sch.range_app_ac u.space y).mp ⟨w-x, ?_⟩
 change u.onPts K _=y
 rw [map_sub,hw,add_sub_cancel_left]
lemma flat_surj_ac [IsAlgClosed K] [H.IsSmooth] [IsDominant u.scheme.left]
  [QuasiCompact u.scheme.left]:Flat u.scheme.left∧Surjective u.scheme.left:=by
 have:=H.field_nonempty
 have:=u.lfp
 obtain ⟨Z,i,_,_,h⟩:=GenericFree.exists_flat_open u.scheme.left H.scheme.hom
 haveI:IsZariskiLocalAtSource (@Flat:MorphismProperty Scheme.{0}):=
  HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat)
 have:Flat u.scheme.left:=G.prop_of_open (@Flat) u i h
 exact ⟨this,surjective_of_dom_open_ac u u.scheme.left.isOpenMap.isOpen_range⟩
end GS
instance:MorphismProperty.DescendsAlong (@Flat) fpqcMap:=by
 apply HasRingHomProperty.descendsAlong_flat
 refine .mk _ RingHom.Flat.respectsIso (fun R S T _ _ _ _ _ h h' ↦ ?_)
 rw [RingHom.flat_algebraMap_iff] at h' ⊢
 rw [RingHom.faithfullyFlat_algebraMap_iff] at h
 exact Module.Flat.of_flat_tensorProduct _ _ S
lemma Sch.noetherian_ft (X:Sch R) [IsNoetherianRing R]
  [LocallyOfFiniteType X.scheme.hom] [QuasiCompact X.scheme.hom]:
  AlgebraicGeometry.IsNoetherian X.scheme.left:=by
 have:=LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
 have:=QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
 exact ⟨⟩
lemma Sch.sd_bc {X Y:Sch K} (u:X ⟶ Y) [IsSchemeTheoreticallyDominant u.scheme.left]
  [QuasiCompact u.scheme.left] {L:Type} [Field L] (a:K →+* L):
  IsSchemeTheoreticallyDominant (u.bc a).scheme.left:=by
 have:Flat (Y.bcProj a):=(Y.fpqc_bcProj (ff_field a)).1.2
 exact .of_isPullback (isPullback_bcProj u a).flip
namespace GS
variable {G H:GS K} (u:G ⟶ H)
lemma flat_surj_dom_qc [G.LocallyFiniteType] [H.IsSmooth] [IsDominant u.scheme.left]
  [QuasiCompact u.scheme.left]:Flat u.scheme.left∧Surjective u.scheme.left:=by
 let a:=algebraMap K (AlgebraicClosure K)
 have:=SmoothIntegral.reduced H.scheme.hom
 have:=IsSchemeTheoreticallyDominant.of_isDominant u.scheme.left
 have:QuasiCompact (u.bc a).scheme.left:=prop_bc (@QuasiCompact) u inferInstance a
 have:IsSchemeTheoreticallyDominant (u.bc a).scheme.left:=Sch.sd_bc u.space a
 obtain ⟨h,h'⟩:=flat_surj_ac (u.bc a)
 exact ⟨descend_left (@Flat) (ff_field a) u h,
  descend_left (@Surjective) (ff_field a) u h'⟩
lemma NatHom.quasiCompact {G H:GS R} (u:G ⟶ H) [IsNoetherianRing R] [G.FiniteType]:
  QuasiCompact u.scheme.left:=
 have:=G.space.noetherian_ft
 inferInstance
lemma flat_surj_dom [G.FiniteType] [H.IsSmooth] [IsDominant u.scheme.left]:
  Flat u.scheme.left∧Surjective u.scheme.left:=
 have:=u.quasiCompact
 flat_surj_dom_qc u
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.SumFrame
variable {L:Type*} [Category L] [Preadditive L]
 {A B C A' B' T T' D E:L}
lemma mapIso_shearIso (s:SumFrame A B T) (t:SumFrame A' B' T')
  (a:A ≅ A') (b:B ≅ B') {f:A ⟶ B} {f':A' ⟶ B'}
  (h:f ≫ b.hom=a.hom ≫ f'):
  s.mapIso t a b ≪≫ t.shearIso f'=s.shearIso f ≪≫ s.mapIso t a b:=by
 apply Iso.ext
 apply s.hom_ext'
 · simpa using congrArg (fun g => a.hom ≫ t.inl+g ≫ t.inr) h.symm
 · simp
variable (s:SumFrame D C T) (l:SumFrame A B D) (r:SumFrame B C E)
lemma assoc_fst:(s.assoc l r).fst=s.fst ≫ l.fst:=rfl
lemma assoc_inl:(s.assoc l r).inl=l.inl ≫ s.inl:=rfl
lemma swap_inl (u:SumFrame A B T):u.swap.inl=u.inr:=rfl
lemma swap_inr (u:SumFrame A B T):u.swap.inr=u.inl:=rfl
lemma shearIso_hom (u:SumFrame A B T) (f:A ⟶ B):
  (u.shearIso f).hom=𝟙 T+u.fst ≫ f ≫ u.inr:=rfl
lemma assoc_shearIso (f:A ⟶ B):
  (s.assoc l r).shearIso (f ≫ r.inl) =
  s.mapIso s (l.shearIso f) (.refl _):=by
 symm
 apply s.mapIso_eq
 · simp [shearIso_hom,assoc_fst,assoc_inr]
 · simp [shearIso_hom,assoc_fst]
lemma shearIso_assoc (g:B ⟶ C):
  s.shearIso (l.snd ≫ g) =
  (s.assoc l r).mapIso (s.assoc l r) (.refl _) (r.shearIso g):=by
 symm
 apply mapIso_eq
 · simp [assoc_inl]
 · apply r.hom_ext' <;> simp [assoc_inr]
lemma signed_swap (s:SumFrame A A T):
  ∃ e:A ≅ A,s.mapIso s.swap (.refl _) e =
   s.shearIso (𝟙 _) ≪≫ (s.swap.shearIso (𝟙 _)).symm ≪≫ s.shearIso (𝟙 _):=by
 refine ⟨⟨-𝟙 _, -𝟙 _,by simp,by simp⟩, ?_⟩
 apply s.mapIso_eq <;> simp [swap_inl,swap_inr]
end BSD.SumFrame
namespace BSD.H2.Raw
open MonoidalCategory
variable {G:Rig} {A B C A' B' T T' D E:G} {X:Raw G}
def Carry (x:X.pt A) (f:A ⟶ B) (y:X.pt B):Prop:=
 ∀ ⦃T⦄ (s:SumFrame A B T),(BSD.H2.Device.act _ (s.shearIso f) (BSD.H2.Raw.blk _ s x y))=(BSD.H2.Raw.blk _ s x y)
variable {x:X.pt A} {f:A ⟶ B} {y:X.pt B}
private lemma fixes_transfer (s:SumFrame A B T) (t:SumFrame A' B' T')
  (a:A ≅ A') (b:B ≅ B') {f':A' ⟶ B'}
  (h:f ≫ b.hom=a.hom ≫ f')
  (hf:(BSD.H2.Device.act _ (s.shearIso f) (BSD.H2.Raw.blk _ s x y))=(BSD.H2.Raw.blk _ s x y)):
  (BSD.H2.Device.act _ (t.shearIso f') ((BSD.H2.Raw.blk _ t (BSD.H2.Device.act _ a x) (BSD.H2.Device.act _ b y))))=(BSD.H2.Raw.blk _ t (BSD.H2.Device.act _ a x) (BSD.H2.Device.act _ b y)):=by
 rw [← X.act_mapIso_blk s, ← Device.act_trans,s.mapIso_shearIso t a b h,Device.act_trans,hf]
lemma carry_iff (s:SumFrame A B T):
  Carry x f y ↔ (BSD.H2.Device.act _ (s.shearIso f) (BSD.H2.Raw.blk _ s x y))=(BSD.H2.Raw.blk _ s x y):=by
 refine ⟨fun hf => hf s,fun hf _ t => ?_⟩
 simpa using fixes_transfer s t (.refl _) (.refl _) (f':=f) (by simp) hf
lemma Carry.transfer (hf:Carry x f y)
  (a:A ≅ A') (b:B ≅ B') {f':A' ⟶ B'}
  (h:f ≫ b.hom=a.hom ≫ f'):
  Carry ((BSD.H2.Device.act _ a x)) f' ((BSD.H2.Device.act _ b y)):=by
 intro _ t
 obtain ⟨_,⟨s⟩⟩:=((gd_iso a).trans (t.gd.trans (gd_iso b).symm)).sum
 exact fixes_transfer s t a b h (hf s)
@[simp]
lemma carry_zero (x:X.pt A) (y:X.pt B):Carry x 0 y:=by
 intro _ s
 simp
lemma Carry.add (hf:Carry x f y) {g} (hg:Carry x g y):Carry x (f+g) y:=by
 intro _ s
 rw [s.shearIso_add,Device.act_trans,hf s,hg s]
lemma Carry.neg (hf:Carry x f y):Carry x (-f) y:=by
 intro _ s
 rw [s.shearIso_neg,Device.act_eq_iff]
 exact (hf s).symm
lemma Carry.sub (hf:Carry x f y) {g} (hg:Carry x g y):Carry x (f-g) y:=
 sub_eq_add_neg f g ▸ hf.add hg.neg
lemma Carry.sup (hf:Carry x f y) {x' y'} (hg:Carry x' f y'):
  Carry (x⊔x') f (y⊔y'):=by
 intro _ s
 rw [blk_sup,act_sup,hf s,hg s]
lemma Carry.inf (hf:Carry x f y) {x' y'} (hg:Carry x' f y'):
  Carry (x⊓x') f (y⊓y'):=by
 intro _ s
 rw [blk_inf,act_inf,hf s,hg s]
lemma Carry.of_le {y:X.pt A} (h:x≤y):Carry x (𝟙 _) y:=
 fun _ s => X.shear_id s h
lemma Carry.id (x:X.pt A):Carry x (𝟙 _) x := .of_le le_rfl
private lemma carry_antisymm {y:X.pt A} (h:Carry x (𝟙 _) y) (h':Carry y (𝟙 _) x):
  x=y:=by
 obtain ⟨_,⟨s⟩⟩:=(Gd.refl A).sum
 obtain ⟨e,he⟩:=s.signed_swap
 have hswap:(BSD.H2.Device.act _ ((s.swap.shearIso (𝟙 _)).symm) (BSD.H2.Raw.blk _ s x y))=(BSD.H2.Raw.blk _ s x y):=by
  rw [← X.blk_swap,Device.act_eq_iff]
  exact (h' _).symm
 have hw:=X.act_mapIso_blk s s.swap (.refl _) e x y
 rw [he,Device.act_trans,Device.act_trans,h s,hswap,h s,Device.act_refl,
  blk_swap,blk_inj] at hw
 exact hw.2.symm
@[simp]
lemma carry_id {y:X.pt A}:Carry x (𝟙 _) y ↔ x≤y:=by
 refine ⟨fun h => sup_eq_right.mp (carry_antisymm ?_ (.of_le le_sup_right)),Carry.of_le⟩
 simpa using h.sup (.id y)
lemma carry_comp_inl (r:SumFrame B C E) (z:X.pt C):
  Carry x (f ≫ r.inl) (BSD.H2.Raw.blk _ r y z) ↔ Carry x f y:=by
 by_cases h:f=0
 · simp [h]
 obtain ⟨_,⟨l⟩⟩:=(gd_of_ne_zero h).sum
 obtain ⟨_,⟨s⟩⟩:=(l.gd₂.symm.trans r.gd).sum
 rw [carry_iff (s.assoc l r),carry_iff l,s.assoc_shearIso,blk_assoc,
  act_mapIso_blk,Device.act_refl,blk_inj,and_iff_left rfl]
lemma carry_comp_inr (r:SumFrame C B E) (z:X.pt C):
  Carry x (f ≫ r.inr) (BSD.H2.Raw.blk _ r z y) ↔ Carry x f y:=by
 rw [← X.blk_swap]
 exact carry_comp_inl r.swap z
lemma carry_snd_comp (l:SumFrame C A D) (z:X.pt C):
  Carry (BSD.H2.Raw.blk _ l z x) (l.snd ≫ f) y ↔ Carry x f y:=by
 by_cases h:f=0
 · simp [h]
 obtain ⟨_,⟨r⟩⟩:=(gd_of_ne_zero h).sum
 obtain ⟨_,⟨s⟩⟩:=(l.gd₂.symm.trans r.gd).sum
 rw [carry_iff s,carry_iff r,s.shearIso_assoc l r, ← X.blk_assoc s l r,
  act_mapIso_blk,Device.act_refl,blk_inj,and_iff_right rfl]
lemma carry_fst_comp (l:SumFrame A C D) (z:X.pt C):
  Carry (BSD.H2.Raw.blk _ l x z) (l.fst ≫ f) y ↔ Carry x f y:=by
 rw [← X.blk_swap]
 exact carry_snd_comp l.swap z
lemma Carry.post (hf:Carry x f y) (e:B ≅ B'):
  Carry x (f ≫ e.hom) ((BSD.H2.Device.act _ e y)):=by
 simpa using hf.transfer (.refl _) e (f':=f ≫ e.hom) (by simp)
lemma Carry.comp (hf:Carry x f y) {z:X.pt C} {g} (hg:Carry y g z):
  Carry x (f ≫ g) z:=by
 by_cases h:g=0
 · simp [h]
 obtain ⟨_,⟨r⟩⟩:=(gd_of_ne_zero h).sum
 have h₁:=(carry_comp_inl r z).mpr hf
 have h₂:=h₁.post (r.shearIso g)
 rw [hg r,Category.assoc,r.inl_shearIso_hom,Preadditive.comp_add,
  ← Category.assoc] at h₂
 rw [← carry_comp_inr r y]
 simpa using h₂.sub h₁
abbrev pred (X:Raw G):Pred X.pt where
 carry:=Carry
 carry_id:=carry_id
 comp h k:=Carry.comp h k
 zero:=carry_zero
 add h k:=Carry.add h k
 neg:=Carry.neg
lemma trans (e:A ≅ B) (x:X.pt A):X.pred.Trans x e ((BSD.H2.Device.act _ e x)) where
 hom:=by simpa using (Carry.id x).post e
 inv:=by simpa using (Carry.id ((BSD.H2.Device.act _ e x))).post e.symm
lemma split (s:SumFrame A B T) (x:X.pt A) (y:X.pt B):
  X.pred.Split s x y (BSD.H2.Raw.blk _ s x y) where
 fst:=by simpa using (carry_fst_comp s y).mpr (.id x)
 snd:=by simpa using (carry_snd_comp s x).mpr (.id y)
 inl:=by simpa using (carry_comp_inl s y).mpr (.id x)
 inr:=by simpa using (carry_comp_inr s x).mpr (.id y)
lemma Carry.left (hf:Carry x f y) {x'} (h:x'≤x):Carry x' f y:=
 X.pred.left h hf
lemma Carry.right (hf:Carry x f y) {y'} (h:y≤y'):Carry x f y':=
 X.pred.right hf h
lemma carry_sup_left {x':X.pt A}:
  Carry (x⊔x') f y ↔ Carry x f y∧Carry x' f y:=
 ⟨fun h => ⟨h.left le_sup_left,h.left le_sup_right⟩,fun h => by simpa using h.1.sup h.2⟩
lemma carry_inf_right {y':X.pt B}:
  Carry x f (y⊓y') ↔ Carry x f y∧Carry x f y':=
 ⟨fun h => ⟨h.right inf_le_left,h.right inf_le_right⟩,fun h => by simpa using h.1.inf h.2⟩
lemma grade (s:SumFrame A B T) (z:X.pt T):
  X.pred.Grade s z ((BSD.H2.Raw.proj _) s z) ((BSD.H2.Raw.restr _) s z) where
 push:=by
  intro _ g t
  change Carry _ _ _ ↔ Carry _ _ _
  rw [← carry_fst_comp s ((BSD.H2.Raw.proj _) s.swap z)]
  refine ⟨fun h => h.left (X.le_upper s z),fun h => ?_⟩
  refine Carry.left ?_ (X.upper_le s z ((BSD.H2.Raw.restr _) s.swap z))
  rw [carry_sup_left,carry_fst_comp, ← carry_fst_comp s ((BSD.H2.Raw.restr _) s z)]
  exact ⟨h,h.left (X.lower_le s z)⟩
 pull:=by
  intro _ g t
  change Carry _ _ _ ↔ Carry _ _ _
  rw [← carry_comp_inr s ((BSD.H2.Raw.restr _) s.swap z)]
  refine ⟨fun h => h.right (X.lower_le s z),fun h => ?_⟩
  refine Carry.right ?_ (X.le_lower s z ((BSD.H2.Raw.proj _) s.swap z))
  rw [carry_inf_right,carry_comp_inr, ← carry_comp_inr s ((BSD.H2.Raw.proj _) s z)]
  exact ⟨h,h.right (X.le_upper s z)⟩
lemma shear_sorts (s:SumFrame A B T) (x:X.pt A) (f:A ⟶ B) (y:X.pt B):
  X.pred.Sorts x f y
   ((BSD.H2.Raw.restr _) s.swap ((BSD.H2.Device.act _ (s.shearIso f) (BSD.H2.Raw.blk _ s x y))))
   ((BSD.H2.Raw.proj _) s.swap ((BSD.H2.Device.act _ (s.shearIso f) (BSD.H2.Raw.blk _ s x y)))):=
 Pred.sorts_of_grade (split s x y).swap (trans (s.shearIso f) _) (grade s.swap _)
lemma wt_vol_blk (s:SumFrame A B T) (x:X.pt A) (y:X.pt B):
  wt T*vol (BSD.H2.Raw.blk _ s x y)=wt A*vol x+wt B*vol y:=by
 rw [vol_blk,mul_add, ← mul_assoc,s.wt_share, ← mul_assoc,s.swap.wt_share]
lemma wt_vol_grade (s:SumFrame A B T) (z:X.pt T):
  wt A*vol ((BSD.H2.Raw.proj _) s z)+wt B*vol ((BSD.H2.Raw.restr _) s z)=wt T*vol z:=by
 rw [← vol_grade s z,mul_add, ← mul_assoc,s.wt_share, ← mul_assoc,s.swap.wt_share]
lemma exists_sorts (x:X.pt A) (f:A ⟶ B) (y:X.pt B):
  ∃ k i,X.pred.Sorts x f y k i ∧
   wt A*vol k+wt B*vol i=wt A*vol x+wt B*vol y:=by
 by_cases hf:f=0
 · subst f
   exact ⟨x,y,⟨by simp,by simp⟩,rfl⟩
 obtain ⟨_,⟨s⟩⟩:=(gd_of_ne_zero hf).sum
 refine ⟨_,_,shear_sorts s x f y, ?_⟩
 rw [add_comm,wt_vol_grade,vol_act,wt_vol_blk]
lemma wt_vol_sorts {k i} (h:X.pred.Sorts x f y k i):
  wt A*vol k+wt B*vol i=wt A*vol x+wt B*vol y:=by
 obtain ⟨_,_,h',hv⟩:=exists_sorts x f y
 obtain ⟨rfl,rfl⟩:=h.unique h'
 exact hv
lemma sorts_id (x y:X.pt A):X.pred.Sorts x (𝟙 _) y (x⊓y) (x⊔y) where
 ker:=by intros; rw [Category.comp_id]; exact carry_inf_right
 im:=by intros; rw [Category.id_comp,and_comm]; exact carry_sup_left
lemma shear_id_grade (s:SumFrame A A T) (x y:X.pt A):
  (BSD.H2.Raw.restr _) s.swap ((BSD.H2.Device.act _ (s.shearIso (𝟙 _)) (BSD.H2.Raw.blk _ s x y)))=x⊓y ∧
  (BSD.H2.Raw.proj _) s.swap ((BSD.H2.Device.act _ (s.shearIso (𝟙 _)) (BSD.H2.Raw.blk _ s x y)))=x⊔y:=
 (shear_sorts s x _ y).unique (sorts_id x y)
lemma Carry.map {G':Rig} {Y:Raw G'} (h:Carry x f y) (F:G ⥤ G') [F.Additive]
  (g : ∀ {A},X.pt A → Y.pt (F.obj A))
  (ha : ∀ {A B} (e:A ≅ B) (x),g ((BSD.H2.Device.act _ e x))=(BSD.H2.Device.act _ (F.mapIso e) (g x)))
  (hb : ∀ {A B T} (s:SumFrame A B T) (x y),g (BSD.H2.Raw.blk _ s x y)=(BSD.H2.Raw.blk _ (s.image F) (g x) (g y))):
  Carry (g x) (F.map f) (g y):=by
 by_cases hf:f=0
 · simp [hf]
 obtain ⟨_,⟨s⟩⟩:=(gd_of_ne_zero hf).sum
 rw [carry_iff (s.image F), ← hb, ← s.map_shearIso, ← ha,h s]
lemma carry_map_iff {G':Rig} {Y:Raw G'} (F:G ⥤ G') [F.Additive]
  (g : ∀ {A},X.pt A → Y.pt (F.obj A))
  (ha : ∀ {A B} (e:A ≅ B) (x),g ((BSD.H2.Device.act _ e x))=(BSD.H2.Device.act _ (F.mapIso e) (g x)))
  (hb : ∀ {A B T} (s:SumFrame A B T) (x y),g (BSD.H2.Raw.blk _ s x y)=(BSD.H2.Raw.blk _ (s.image F) (g x) (g y)))
  (hi : ∀ A,Function.Injective (g (A:=A))):
  Carry (g x) (F.map f) (g y) ↔ Carry x f y:=by
 refine ⟨fun h T s => hi T ?_,fun h => h.map F g ha hb⟩
 rw [ha,hb,s.map_shearIso,h _]
lemma Carry.mapSame {Y:Raw G} (h:Carry x f y)
  (g : ∀ {A},X.pt A → Y.pt A)
  (ha : ∀ {A B} (e:A ≅ B) (x),g ((BSD.H2.Device.act _ e x))=(BSD.H2.Device.act _ e (g x)))
  (hb : ∀ {A B T} (s:SumFrame A B T) (x y),g (BSD.H2.Raw.blk _ s x y)=(BSD.H2.Raw.blk _ s (g x) (g y))):
  Carry (g x) f (g y):=
 h.map (𝟭 _) g ha hb
lemma monotone_of_blk {Y:Raw G} (g : ∀ {A},X.pt A → Y.pt A)
  (ha : ∀ {A B} (e:A ≅ B) (x),g ((BSD.H2.Device.act _ e x))=(BSD.H2.Device.act _ e (g x)))
  (hb : ∀ {A B T} (s:SumFrame A B T) (x y),g (BSD.H2.Raw.blk _ s x y)=(BSD.H2.Raw.blk _ s (g x) (g y)))
  (A):Monotone (g (A:=A)):=
 fun _ _ h => carry_id.mp ((Carry.of_le h).mapSame g ha hb)
lemma Carry.shift (h:Carry x f y) (t:ℝ):Carry (shift t x) f (shift t y):=
 h.mapSame (H2.shift t) (fun _ _ => (act_shift ..).symm)
  (fun _ _ _ => (blk_shift ..).symm)
@[simp]
lemma carry_shift (t:ℝ):Carry (shift t x) f (shift t y) ↔ Carry x f y:=
 ⟨fun h => by simpa using h.shift (-t),fun h => h.shift t⟩
@[simp]
lemma carry_whiskerLeft (z:X.pt C):
  Carry ((BSD.H2.Device.ten _ z x)) (C ◁ f) ((BSD.H2.Device.ten _ z y)) ↔ Carry x f y:=
 carry_map_iff (tensorLeft C) ((BSD.H2.Device.ten _ z ·))
  (fun e _ => (Device.act_whiskerLeft e _ _).symm)
  (fun s _ _ => ten_blk s z ..)
  (fun _ _ _ => (Device.ten_left_inj z _ _).mp)
@[simp]
lemma carry_whiskerRight (z:X.pt C):
  Carry ((BSD.H2.Device.ten _ x z)) (f ▷ C) ((BSD.H2.Device.ten _ y z)) ↔ Carry x f y:=
 carry_map_iff (tensorRight C) ((BSD.H2.Device.ten _ · z))
  (fun e _ => (Device.act_whiskerRight e _ _).symm)
  (fun s _ _ => blk_ten X s _ _ z)
  (fun _ _ _ => (Device.ten_right_inj ..).mp)
lemma Carry.tensor {z:X.pt C} {w:X.pt D} {g}
  (h:Carry x f y) (h':Carry z g w):
  Carry ((BSD.H2.Device.ten _ x z)) (f ⊗ₘ g) ((BSD.H2.Device.ten _ y w)):=by
 rw [tensorHom_def]
 exact ((carry_whiskerRight z).mpr h).comp ((carry_whiskerLeft y).mpr h')
@[simp]
lemma carry_origin (X:Raw G) (f:A ⟶ B):Carry (0:X.pt A) f 0:=by
 intro _ s
 simp
end BSD.H2.Raw
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory CategoryTheory.Subobject
namespace CurveBSD
open CategoryTheory CategoryTheory Limits
open BSD.SharedCat FM
variable {C:Type*} [Category* C] [Abelian C]
variable {I:Type} [Finite I] {X Y:I → C}
namespace CategoryTheory.Subobject
open CategoryTheory.Subobject
def directSum (S : ∀ i,Subobject (X i)):Subobject (⨁ X):=
 mk (biproduct.map (fun i => (S i).arrow))
lemma mem_directSum (S : ∀ i,Subobject (X i)) (x:El (⨁ X)):
  x∈directSum S ↔ ∀ i,ap (biproduct.π X i) x∈S i:=by
 rw [directSum,mem_mk]
 constructor
 · rintro ⟨y,rfl⟩ i
   rw [ap_π_map]
   exact arrow_mem _ _
 · intro h
   choose y hy using h
   exact ⟨tuple _ y,biproduct_ext fun i => by rw [ap_π_map,ap_π_tuple]; exact hy i⟩
@[simp] theorem tuple_mem_directSum (S : ∀ i,Subobject (X i)) (x : ∀ i,El (X i)):
  tuple X x∈directSum S ↔ ∀ i,x i∈S i:=by simp [mem_directSum]
lemma ap_ι_mem_directSum (S : ∀ i,Subobject (X i)) (i:I) (x:El (X i)):
  ap (biproduct.ι X i) x∈directSum S ↔ x∈S i:=by
 rw [mem_directSum]
 constructor
 · intro h
   simpa only [← ap_comp,biproduct.ι_π_self,ap_id] using h i
 · intro hx j
   rw [← ap_comp]
   by_cases hij:i=j
   · subst j; simpa only [biproduct.ι_π_self,ap_id] using hx
   · rw [biproduct.ι_π_ne _ hij,ap_zero]
     exact zero_mem _
lemma gc_directSum_pull_ι:
  GaloisConnection directSum (fun T => fun i => pull (biproduct.ι X i) T):=by
 let:=Fintype.ofFinite I
 intro S T
 constructor
 · intro h i
   rw [FM.le_iff]
   exact fun {x} hx => (mem_pull ..).mpr (mem_of_le h ((ap_ι_mem_directSum ..).mpr hx))
 · intro h
   rw [FM.le_iff]
   intro x hx
   rw [mem_directSum] at hx
   rw [← ap_id x, ← biproduct.total,ap_sum]
   apply sum_mem
   intro i _
   rw [ap_comp]
   exact (mem_pull ..).mp (mem_of_le (h i) (hx i))
lemma gc_push_π_directSum:
  GaloisConnection (fun T => fun i => push (biproduct.π X i) T) directSum:=by
 intro T S
 simp only [Pi.le_def,push_le_iff_le_pull]
 simp only [FM.le_iff,mem_directSum,mem_pull]
 exact ⟨fun h {_} hx i => h i hx,fun h i {_} hx => h hx i⟩
lemma directSum_inf (S T : ∀ i,Subobject (X i)):
  directSum (fun i => S i⊓T i)=directSum S⊓directSum T:=
 gc_push_π_directSum.u_inf (b₁:=S) (b₂:=T)
lemma directSum_sup (S T : ∀ i,Subobject (X i)):
  directSum (fun i => S i⊔T i)=directSum S⊔directSum T:=
 gc_directSum_pull_ι.l_sup (a₁:=S) (a₂:=T)
@[simp] theorem directSum_top:
  directSum (fun i => (⊤:Subobject (X i)))=⊤:=
 gc_push_π_directSum.u_top
@[simp] theorem directSum_bot:
  directSum (fun i => (⊥:Subobject (X i)))=⊥:=
 gc_directSum_pull_ι.l_bot
lemma directSum_iInf [SubobjectComplete C] {κ:Sort*}
  (S:κ → ∀ i,Subobject (X i)):
  directSum (fun i => ⨅ k,S k i) = ⨅ k,directSum (S k):=by
 rw [← gc_push_π_directSum.u_iInf]
 exact congrArg directSum (funext fun _ => iInf_apply.symm)
lemma directSum_iSup [SubobjectComplete C] {κ:Sort*}
  (S:κ → ∀ i,Subobject (X i)):
  directSum (fun i => ⨆ k,S k i) = ⨆ k,directSum (S k):=by
 rw [← gc_directSum_pull_ι.l_iSup]
 exact congrArg directSum (funext fun _ => iSup_apply.symm)
lemma directSum_mono {S T : ∀ i,Subobject (X i)} (h : ∀ i,S i≤T i):
  directSum S≤directSum T:=
 gc_directSum_pull_ι.monotone_l h
@[simp] theorem pull_ι_directSum (S : ∀ i,Subobject (X i)) (i:I):
  pull (biproduct.ι X i) (directSum S)=S i:=by
 rw [FM.ext_iff]
 intro x
 exact (mem_pull ..).trans (ap_ι_mem_directSum ..)
@[simp] theorem push_π_directSum (S : ∀ i,Subobject (X i)) (i:I):
  push (biproduct.π X i) (directSum S)=S i:=by
 rw [FM.ext_iff]
 intro x
 rw [mem_push]
 constructor
 · rintro ⟨y,hy,rfl⟩
   exact (mem_directSum ..).mp hy i
 · intro hx
   exact ⟨_,(ap_ι_mem_directSum ..).mpr hx,ap_π_ι_self i x⟩
lemma push_map_directSum (f : ∀ i,X i ⟶ Y i) (S : ∀ i,Subobject (X i)):
  push (biproduct.map f) (directSum S)=directSum (fun i => push (f i) (S i)):=by
 rw [FM.ext_iff]
 intro x
 simp only [mem_push,mem_directSum]
 constructor
 · rintro ⟨y,hy,rfl⟩ i
   exact ⟨_,hy i,(ap_π_map ..).symm⟩
 · intro h
   choose y hy hy' using h
   exact ⟨tuple X y,fun i => by simpa using hy i,
    biproduct_ext fun i => by rw [ap_π_map,ap_π_tuple]; exact hy' i⟩
end CategoryTheory.Subobject
namespace BSD.SharedCat
open CategoryTheory.Subobject CategoryTheory.Subobject
section
variable {J:Type} [Fintype J] {X:J → C}
lemma Len.size_directSum {M:Type*} [AddCommMonoid M] [PartialOrder M]
  (L:Len C M) (S : ∀ i,Subobject (X i)):
  L.size (directSum S) = ∑ i,L.size (S i):=by
 rw [directSum,L.size_mk,L.len_biproduct]
 rfl
lemma size_directSum [Length C] (S : ∀ i,Subobject (X i)):
  size (directSum S) = ∑ i,size (S i):=
 (Length.std C).size_directSum S
variable {Y:J → C}
lemma Len.rk_biproduct_map {M:Type*} [AddCommMonoid M] [PartialOrder M]
  (L:Len C M) (f : ∀ i,X i ⟶ Y i):
  L.rk (biproduct.map f) = ∑ i,L.rk (f i):=by
 rw [← L.size_imageSubobject, ← push_top, ← directSum_top,
   push_map_directSum,L.size_directSum]
 simp only [push_top,L.size_imageSubobject]
lemma rk_biproduct_map [Length C] (f : ∀ i,X i ⟶ Y i):
  rk (biproduct.map f) = ∑ i,rk (f i):=
 (Length.std C).rk_biproduct_map f
end
end BSD.SharedCat
end CurveBSD
end
end
section
open CategoryTheory
open CategoryTheory CategoryTheory.Subobject
namespace CurveBSD
open BSD.SharedCat CategoryTheory CategoryTheory Limits
namespace CategoryTheory.Subobject
open CategoryTheory.Subobject
variable {C:Type*} [Category* C] [Abelian C]
variable {I:Type} [Fintype I] {Y:C} {X:I → C}
lemma pull_lift_directSum (f : ∀ i,Y ⟶ X i) (S : ∀ i,Subobject (X i)):
  pull (biproduct.lift f) (directSum S)=Finset.univ.inf fun i => pull (f i) (S i):=by
 apply eq_of_forall_le_iff
 intro U
 rw [← push_le_iff_le_pull, ← gc_push_π_directSum]
 simp [Pi.le_def, ← push_le_iff_le_pull, ← push_comp]
end CategoryTheory.Subobject
end CurveBSD
end
