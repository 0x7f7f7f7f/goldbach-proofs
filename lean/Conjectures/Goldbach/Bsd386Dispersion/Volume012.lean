import Conjectures.Goldbach.Bsd386Dispersion.Volume003
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.ModularLattice
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Order.IsLUB
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.Common.Cyclic
variable {k V W:Type*} [Field k] [AddCommGroup V] [Module k V]
 [AddCommGroup W] [Module k W]
lemma det_one_sub_comp [FiniteDimensional k V] [FiniteDimensional k W]
  (f:W →ₗ[k] V) (g:V →ₗ[k] W):
  (1-f ∘ₗ g).det=(1-g ∘ₗ f).det:=by
 let b:=Module.finBasis k V
 let c:=Module.finBasis k W
 rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c,map_sub,map_sub,
  LinearMap.toMatrix_one,LinearMap.toMatrix_one,LinearMap.toMatrix_comp b c b,
  LinearMap.toMatrix_comp c b c,Matrix.det_one_sub_mul_comm]
def shift (n:ℕ) (A:Module.End k V):Module.End k (Fin (n+1) → V):=
 LinearMap.pi (Fin.lastCases (A ∘ₗ LinearMap.proj 0) (fun i => LinearMap.proj i.succ))
variable (n:ℕ) (A:Module.End k V)
@[simp]
lemma shift_castSucc (x:Fin (n+1) → V) (i:Fin n):
  shift n A x i.castSucc=x i.succ:=by simp [shift]
@[simp]
lemma shift_last (x:Fin (n+1) → V):
  shift n A x (Fin.last n)=A (x 0):=by simp [shift]
private lemma nilpotent_shift_zero:IsNilpotent (shift n (0:Module.End k V)):=by
 have h (x : Fin (n+1) → V) (m : ℕ) (i : Fin (n+1)) (hi : n < i.val + m) :
   (shift n (0:Module.End k V)^m) x i=0:=by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply]
    cases i using Fin.lastCases with
    | last => simp
    | cast i => rw [shift_castSucc,ih _ (by simp at hi ⊢; omega)]
 exact ⟨n+1,LinearMap.ext fun x => funext fun i => h x _ i (by omega)⟩
variable [FiniteDimensional k V]
lemma charpoly_shift [Infinite k]:
  (shift n A).charpoly=A.charpoly.expand k (n+1):=by
 rw [Polynomial.expand_eq_comp_X_pow]
 refine Polynomial.eq_of_infinite_eval_eq _ _
  ((Set.infinite_univ (α:=k)).sdiff (Set.finite_singleton 0) |>.mono ?_)
 rintro z ⟨_,hz⟩
 change z≠0 at hz
 change _=_
 let row:(Fin (n+1) → V) →ₗ[k] V:=LinearMap.proj 0
 let col:V →ₗ[k] (Fin (n+1) → V):=LinearMap.pi
  (fun i => (z^i.val*(z^(n+1))⁻¹)•A)
 have e:algebraMap k _ z-shift n A =
   (algebraMap k _ z-shift n 0)*(1-col ∘ₗ row):=by
  rw [mul_sub,mul_one,sub_mul (algebraMap k _ z)]
  refine LinearMap.ext fun x => funext fun i => ?_
  cases i using Fin.lastCases <;>
   simp [col,row,Algebra.algebraMap_eq_smul_one,smul_smul, ← mul_assoc,
    pow_succ',hz]
 have f:z^(n+1)•(1-row ∘ₗ col)=algebraMap k _ (z^(n+1))-A:=by
  ext
  simp [col,row,Algebra.algebraMap_eq_smul_one,smul_sub,smul_smul,hz]
 rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,LinearMap.eval_charpoly,
  LinearMap.eval_charpoly,e, ← f,LinearMap.det_smul,map_mul,det_one_sub_comp,
  ← LinearMap.eval_charpoly,(LinearMap.isNilpotent_iff_charpoly _).mp (nilpotent_shift_zero n),
  Polynomial.eval_pow,Polynomial.eval_X,Module.finrank_pi_fintype]
 simp [pow_mul]
end CurveBSD.BSD.Common.Cyclic
end
section
section
noncomputable section
namespace CurveBSD.BSD.H.Gates
structure Line where
 axis:Fin 7
 line:TLine
lemma Line.ext {a₁ a₂:Line}
  (h1:a₁.axis=a₂.axis) (h2:a₁.line=a₂.line):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Line.mk.injEq]
 exact ⟨h1,h2⟩
def Line.rev (l:Line):Line:=⟨l.axis,l.line.rev⟩
@[simp] lemma Line.rev_axis (l:Line):l.rev.axis=l.axis:=rfl
@[simp] lemma Line.rev_rev (l:Line):l.rev.rev=l:=rfl
def Compat (L:Set Line):=Set.InjOn Line.axis L
@[simp] lemma compat_empty:Compat ∅ := Set.injOn_empty _
@[simp] lemma compat_singleton (l:Line):Compat {l}:=Set.injOn_singleton _ _
structure Tone where
 r:ℝ
 s:Line → EReal
structure Sums (L:Set Line) (z x y:Tone):Prop where
 r_eq:z.r=x.r+y.r
 s_eq (l:Line) (hl:l∈L) (a b:ℝ)
   (ha:x.s l=a) (hb:y.s l=b):z.s l=((a+b:ℝ):EReal)
class Spectra (R:Type) [CommRing R] where
 Live:Set Line → R → Tone → Prop
 lo:ℝ → R →+ R
 up:Line → ℝ → ℝ → R →+ R
export Spectra (Live lo up)
def upper {R:Type} [CommRing R] [Spectra R] (t:ℝ):R →+ R:=
 (.id R:R →+ R)-lo t
def down {R:Type} [CommRing R] [Spectra R] (l:Line) (a δ:ℝ):R →+ R:=
 (.id R:R →+ R)-up l a δ
section
variable {R:Type} [CommRing R] [Spectra R]
def Below (l:Line) (x:R) (a:ℝ):=
 ∀ z,Live {l} x z → ((a*z.r:ℝ):EReal)≤z.s l
def Above (l:Line) (x:R) (a:ℝ):=
 ∀ z,Live {l} x z → z.s l≤((a*z.r:ℝ):EReal)
end
class Spectral (R:Type) [CommRing R] [Spectra R]:Prop where
 live_compat : ∀ {L} {x:R} {z},Live L x z → Compat L
 live_nonneg : ∀ {L} {x:R} {z},Live L x z → 0≤z.r
 live_zero : ∀ {L z}, ¬ Live L (0:R) z
 live_one : ∀ {L z},Live L (1:R) z → z.r=0
 live_neg : ∀ {L} {x:R} {z},Live L (-x) z → Live L x z
 live_add : ∀ {L} {x y:R} {z},Live L (x+y) z → Live L x z∨Live L y z
 live_mul : ∀ {L} {x y:R} {z},Live L (x*y) z →
  ∃ u v,Live L x u∧Live L y v∧Sums L z u v
 live_restrict : ∀ {L M} {x:R} {z},M⊆L → Live L x z → Live M x z
 live_congr : ∀ {L} {x:R} {z w},Live L x z → z.r=w.r → L.EqOn z.s w.s → Live L x w
 live_extend : ∀ {L M} {x:R} {z},Live L x z → L⊆M → Compat M →
  ∃ u,u.r=z.r∧L.EqOn u.s z.s∧Live M x u
 lo_lo : ∀ (a b) (x:R),lo a (lo b x)=lo (min a b) x
 lo_up : ∀ (t l a δ) (x:R),lo t (up l a δ x)=up l a δ (lo t x)
 lo_eq_zero : ∀ (t) (x:R),(∀ z, ¬ Live ∅ x z) → lo t x=0
 live_lo : ∀ {L t} {x:R} {z},Live L (lo t x) z → Live L x z∧z.r≤t
 live_upper : ∀ {L t} {x:R} {z},Live L (upper t x) z → Live L x z∧t≤z.r
 live_of_up : ∀ {L l a δ} {x:R} {z},
  Live L (up l a δ x) z → Compat (insert l L) → Live L x z
 live_up_bound : ∀ {l a δ} {x:R} {z},Live {l} (up l a δ x) z →
  0<δ → ((a*z.r+δ:ℝ):EReal)≤z.s l
 live_down_bound : ∀ {l a δ} {x:R} {z},Live {l} (down l a δ x) z →
  0<δ → z.s l≤((a*z.r+δ:ℝ):EReal)
 below_rev : ∀ {l} {x:R} {a},Below l.rev x (-a) ↔ Above l x a
 below_transfer : ∀ {l l':Line} {x:R} {a},
  Below l x a → l'.axis=l.axis → l'.line.neg=l.line.neg → Below l' x a
open Spectral
variable {R:Type} [CommRing R] [Spectra R]
def listen (I:Band):R →+ R:=lo I.b-lo I.a
lemma listen_apply (I:Band) (x:R):listen I x=lo I.b x-lo I.a x:=rfl
lemma upper_apply (t:ℝ) (x:R):upper t x=x-lo t x:=rfl
lemma down_apply (l a δ) (x:R):down l a δ x=x-up l a δ x:=rfl
variable [Spectral R]
@[simp] lemma live_neg_iff {L} {x:R} {z}:Live L (-x) z ↔ Live L x z:=by
 refine ⟨live_neg, ?_⟩
 intro hx
 apply live_neg
 simpa
lemma live_sub {L} {x y:R} {z}
  (h:Live L (x-y) z):Live L x z∨Live L y z:=by
 rw [sub_eq_add_neg] at h
 simpa using live_add h
lemma live_sum {L z} {ι:Type*} {s:Finset ι} {f:ι → R}
  (h:Live L (∑ i∈s,f i) z) : ∃ i∈s,Live L (f i) z:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [live_zero] at h
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi] at h
   rcases live_add h with a | b
   · exact ⟨i,by simp,a⟩
   · obtain ⟨j,hj,v⟩:=ih b
     exact ⟨j,Finset.mem_insert_of_mem hj,v⟩
lemma live_of_down {L l a δ} {x:R} {z} (h:Live L (down l a δ x) z)
  (hL:Compat (insert l L)):Live L x z:=by
 rw [down_apply] at h
 exact (live_sub h).elim id fun e => live_of_up e hL
lemma listen_eq (I:Band) (x:R):listen I x=lo I.b (upper I.a x):=by
 rw [listen_apply,upper_apply,map_sub,lo_lo,min_eq_right I.lt.le]
lemma live_listen {L I} {x:R} {z} (h:Live L (listen I x) z):
  Live L x z∧z.r∈Set.Icc I.a I.b:=by
 rw [listen_eq] at h
 obtain ⟨h,hb⟩:=live_lo h
 obtain ⟨h,ha⟩:=live_upper h
 exact ⟨h,ha,hb⟩
lemma listen_up (I:Band) (l a δ) (x:R):
  listen I (up l a δ x)=up l a δ (listen I x):=by
 simp [listen_apply,lo_up]
@[simp] lemma lo_b_listen (I:Band) (x:R):
  lo I.b (listen I x)=listen I x:=by
 rw [listen_eq,lo_lo,min_self]
lemma live_extend_chart {x:R} {z} (h:Live ∅ x z) {L} (hL:Compat L):
  ∃ u,u.r=z.r∧Live L x u:=by
 obtain ⟨u,e,-,v⟩:=live_extend h (Set.empty_subset _) hL
 exact ⟨u,e,v⟩
lemma listen_live {x:R} {I L} (hL:Compat L) (h:listen I x≠0):
  ∃ z,Live L x z∧z.r∈Set.Icc I.a I.b:=by
 by_contra hf
 apply h
 rw [← lo_b_listen]
 apply lo_eq_zero
 intro z hz
 obtain ⟨u,-,hu⟩:=live_extend_chart hz hL
 exact hf ⟨u,live_listen hu⟩
lemma lo_listen (I:Band) (t) (x:R):
  lo t (listen I x)=listen I (lo t x):=by
 simp only [listen_apply,map_sub,lo_lo]
 simp only [min_comm t]
lemma listen_of_sub {I J:Band} (h:I.sub J) (x:R):
  listen I (listen J x)=listen I x:=by
 obtain ⟨a,b⟩:=h
 simp only [listen_apply,map_sub,lo_lo,min_eq_left b,
  min_eq_right (a.trans I.lt.le),min_eq_left (I.lt.le.trans b),min_eq_right a]
 abel
@[simp] lemma listen_idem (I:Band) (x:R):listen I (listen I x)=listen I x:=
 listen_of_sub ⟨le_rfl,le_rfl⟩ x
lemma listen_eq_zero {x:R} {I L} (hL:Compat L)
  (h : ∀ z,Live L x z → z.r∉Set.Icc I.a I.b):listen I x=0:=by
 by_contra h'
 obtain ⟨z,hz,hr⟩:=listen_live hL h'
 exact h z hz hr
lemma live_rest {L z} {x:R} {I:Band} (h:Live L (x-listen I x) z):
  Live L x z∧(z.r≤I.a∨I.b≤z.r):=by
 rw [show x-listen I x=lo I.a x+upper I.b x by rw [listen_apply,upper_apply]; abel] at h
 rcases live_add h with h|h
 · obtain ⟨v,r⟩:=live_lo h
   exact ⟨v,.inl r⟩
 · obtain ⟨v,r⟩:=live_upper h
   exact ⟨v,.inr r⟩
lemma listen_up_zero {x:R} {I:Band} {l a δ} (hδ:0<δ)
  (h : ∀ z,Live {l} x z → z.r∈Set.Icc I.a I.b →
   z.s l<((a*z.r+δ:ℝ):EReal)):
  listen I (up l a δ x)=0:=by
 refine listen_eq_zero (compat_singleton l) ?_
 intro z hz hr
 exact (live_up_bound hz hδ).not_gt (h z (live_of_up hz (by simp)) hr)
lemma listen_down_zero {x:R} {I:Band} {l a δ} (hδ:0<δ)
  (h : ∀ z,Live {l} x z → z.r∈Set.Icc I.a I.b →
   ((a*z.r+δ:ℝ):EReal)<z.s l):
  listen I (down l a δ x)=0:=by
 refine listen_eq_zero (compat_singleton l) ?_
 intro z hz hr
 exact (live_down_bound hz hδ).not_gt (h z (live_of_down hz (by simp)) hr)
lemma listen_up_full {x:R} {I:Band} {l a δ} (hδ:0<δ)
  (h : ∀ z,Live {l} x z → z.r∈Set.Icc I.a I.b →
   ((a*z.r+δ:ℝ):EReal)<z.s l):
  listen I (up l a δ x)=listen I x:=by
 symm
 rw [← sub_eq_zero, ← map_sub]
 exact listen_down_zero hδ h
lemma Below.bound {l} {x:R} {a} (h:Below l x a)
  {L z} (v:Live L x z) (hl:l∈L):
  ((a*z.r:ℝ):EReal)≤z.s l:=
 h _ (live_restrict (Set.singleton_subset_iff.mpr hl) v)
lemma Above.bound {l} {x:R} {a} (h:Above l x a)
  {L z} (v:Live L x z) (hl:l∈L):
  z.s l≤((a*z.r:ℝ):EReal):=
 h _ (live_restrict (Set.singleton_subset_iff.mpr hl) v)
lemma Below.mono {l} {x:R} {a b} (h:Below l x b) (hab:a≤b):Below l x a:=
 fun z hz => (EReal.coe_le_coe_iff.mpr <| mul_le_mul_of_nonneg_right hab
  (live_nonneg hz)).trans (h z hz)
lemma Above.mono {l} {x:R} {a b} (h:Above l x a) (hab:a≤b):Above l x b:=
 fun z hz => (h z hz).trans (EReal.coe_le_coe_iff.mpr <| mul_le_mul_of_nonneg_right hab
  (live_nonneg hz))
lemma Below.rev {l} {x:R} {a} (h:Below l x a):Above l.rev x (-a):=by
 simpa only [← below_rev,Line.rev_rev,neg_neg] using h
lemma Above.rev {l} {x:R} {a} (h:Above l x a):Below l.rev x (-a):=
 below_rev.mpr h
lemma Below.transfer {l l':Line} {x:R} {a} (h:Below l x a)
  (ha:l'.axis=l.axis) (hn:l'.line.neg=l.line.neg):Below l' x a:=
 below_transfer h ha hn
lemma Above.transfer {l l':Line} {x:R} {a} (h:Above l x a)
  (ha:l'.axis=l.axis) (hp:l'.line.pos=l.line.pos):Above l' x a:=
 below_rev.mp (below_transfer h.rev ha hp)
def Zone (l:Line) (x:R) (a b:ℝ):=Below l x a∧Above l x b
lemma Zone.mono {l} {x:R} {a b c d}
  (h:Zone l x a b) (hca:c≤a) (hbd:b≤d):Zone l x c d:=
 ⟨h.1.mono hca,h.2.mono hbd⟩
lemma Zone.zero (l a b):Zone l (0:R) a b:=
 ⟨fun _ h => (live_zero h).elim,fun _ h => (live_zero h).elim⟩
lemma Zone.rev {l} {x:R} {a b}
  (h:Zone l x a b):Zone l.rev x (-b) (-a):=
 ⟨h.2.rev,h.1.rev⟩
omit [Spectral R] in
lemma Zone.of_live {l} {x y:R} {a b}
  (h:Zone l x a b) (v : ∀ z,Live {l} y z → Live {l} x z):
  Zone l y a b:=
 ⟨fun _ hy => h.1 _ (v _ hy),fun _ hy => h.2 _ (v _ hy)⟩
lemma Zone.add {l} {x y:R} {a b}
  (h:Zone l x a b) (g:Zone l y a b):Zone l (x+y) a b:=
 ⟨fun z v => (live_add v).elim (h.1 z) (g.1 z),
  fun z v => (live_add v).elim (h.2 z) (g.2 z)⟩
lemma Zone.neg {l} {x:R} {a b} (h:Zone l x a b):Zone l (-x) a b:=
 h.of_live fun _ => live_neg
lemma Zone.sub {l} {x y:R} {a b}
  (h:Zone l x a b) (g:Zone l y a b):Zone l (x-y) a b:=by
 rw [sub_eq_add_neg]; exact h.add g.neg
lemma Zone.real {l} {x:R} {a b}
  (h:Zone l x a b) {L z} (v:Live L x z) (hl:l∈L):
  ∃ s : ℝ, z.s l = s ∧ a*z.r ≤ s ∧ s ≤ b*z.r := by
 obtain h₁:=h.1.bound v hl
 obtain h₂:=h.2.bound v hl
 have top:=h₂.trans_lt (EReal.coe_lt_top _)
 have bot:=(EReal.bot_lt_coe _).trans_le h₁
 obtain ⟨s,e⟩ : ∃ s:ℝ,z.s l=s:=
  ⟨_,(EReal.coe_toReal top.ne bot.ne').symm⟩
 rw [e,EReal.coe_le_coe_iff] at h₁ h₂
 exact ⟨_,e,h₁,h₂⟩
def Short (x:R) (T:ℝ) := ∀ l,Zone l x (-T) T
lemma Short.zero (T):Short (0:R) T:=fun _ => .zero _ _ _
lemma Short.mono {x:R} {T V} (h:Short x T) (e:T≤V):Short x V:=
 fun l => (h l).mono (neg_le_neg e) e
lemma Short.sub {x y:R} {T} (h:Short x T) (g:Short y T):Short (x-y) T:=
 fun l => (h l).sub (g l)
lemma Short.inherit {x y:R} {l a b T}
  (h:Short y T) (g:Zone l x a b)
  (v : ∀ z,Live {l} y z → 0<z.r → Live {l} x z):
  Zone l y a b:=by
 constructor
 · intro z hz
   rcases (live_nonneg hz).eq_or_lt with e | p
   · simpa [← e] using (h l).1 z hz
   · exact g.1 _ (v z hz p)
 · intro z hz
   rcases (live_nonneg hz).eq_or_lt with e | p
   · simpa [← e] using (h l).2 z hz
   · exact g.2 _ (v z hz p)
end CurveBSD.BSD.H.Gates
end
end
end
section
section
noncomputable section
namespace CurveBSD.BSD.SharedCat
structure IsSize {X:Type*} [Lattice X] [BoundedOrder X] (s:X → ℝ):Prop where
 bot:s ⊥=0
 strictMono:StrictMono s
 modular (x y:X):s (x⊓y)+s (x⊔y)=s x+s y
class LengthLattice (X:Type*) [Lattice X] [BoundedOrder X] [MetricSpace X] where
 size:X → ℝ
 isSize:IsSize size
 dist_eq (x y:X):dist x y=size (x⊔y)-size (x⊓y)
export LengthLattice (size)
variable {X:Type*} [Lattice X] [BoundedOrder X]
def dirDist [MetricSpace X] [LengthLattice X] (x y:X):ℝ:=
 size x-size (x⊓y)
abbrev IsSize.metricSpace {s:X → ℝ} (hs:IsSize s):MetricSpace X where
 dist x y:=s (x⊔y)-s (x⊓y)
 dist_self x:=by simp
 dist_comm x y:=by rw [inf_comm x,sup_comm x]
 dist_triangle x y z:=by
  have h₁:x⊓y⊓(y⊓z)≤x⊓z:=inf_le_inf inf_le_left inf_le_right
  have h₂:(x⊓y)⊔(y⊓z)≤y:=sup_le inf_le_right inf_le_left
  linarith [hs.modular (x⊓y) (y⊓z),hs.strictMono.monotone h₁,
   hs.strictMono.monotone h₂,hs.modular x z,hs.modular x y,hs.modular y z]
 eq_of_dist_eq_zero {x y} h:=by
  apply inf_eq_sup.mp
  by_contra hne
  have hlt:=hs.strictMono (lt_of_le_of_ne (inf_le_left.trans le_sup_left) hne)
  exact hlt.ne (sub_eq_zero.mp h).symm
abbrev IsSize.lengthLattice {s:X → ℝ} (hs:IsSize s):
  letI:=hs.metricSpace
  LengthLattice X:=
 letI:=hs.metricSpace
 ⟨s,hs,fun _ _ => rfl⟩
abbrev completeOfLubs (h : ∀ s:Set X, ∃ x,IsLUB s x):CompleteLattice X where
 __:=(inferInstance:Lattice X)
 __:=(inferInstance:BoundedOrder X)
 sSup s:=(h s).choose
 sInf s:=(h (lowerBounds s)).choose
 isLUB_sSup s:=(h s).choose_spec
 isGLB_sInf _:=isLUB_lowerBounds.mp (h _).choose_spec
end CurveBSD.BSD.SharedCat
end
end
end
noncomputable section
namespace CurveBSD.BSD.P1
open MeasureTheory
open scoped ContDiff
variable {J E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
structure HasDecay (a:ℝ) (f:J → ℝ → E):Prop where
 smooth (j:J):ContDiff ℝ ∞ (f j)
 bound (k:ℕ) : ∃ C:ℝ, ∀ (j:J) (x:ℝ),
  Real.exp (a * |x|) * ‖iteratedDeriv k (f j) x‖ ≤ C
def decayNorm (a:ℝ) (k:ℕ) (f:J → ℝ → E):ℝ:=
 sSup (insert 0 {r | ∃ l≤k, ∃ (j:J) (x:ℝ),
  Real.exp (a * |x|) * ‖iteratedDeriv l (f j) x‖ = r})
def laplace (f:ℝ → ℂ) (z:ℂ):ℂ:=
 ∫ x:ℝ,Complex.exp (z*x)*f x
end CurveBSD.BSD.P1
end
namespace CurveBSD.BSD.Common
variable {K:Type} [Field K] [NumberField K] [Places K]
structure ArtinLift (χ:GalAbs K →* (Multiplicative (AddCircle (1:ℚ)))) where
 loc (v:Place K):v.Completionˣ →* (Multiplicative (AddCircle (1:ℚ)))
 range (v:Place K):(loc v).range=(χ.comp v.loc.toMonoidHom).range
 norm (v:Place K) (x:v.Completionˣ):
  loc v x=1 ↔ NormFrom (χ.comp v.loc.toMonoidHom) x
 unram (v:FPlace K):v.inertia≤χ.ker ↔
  ∀ x:v.Completionˣ, ‖(x:v.Completion)‖ = 1 → loc (.finite v) x=1
 frob (v:FPlace K) (hv:v.inertia≤χ.ker) (x:v.Completionˣ) (m:ℤ)
  (hx : ‖(x:v.Completion)‖ ^ v.localDegree=(v.q:ℝ)^(-m)):
  loc (.finite v) x=χ v.arithFrob^m
 support (x:Kˣ):
  {v:Place K | loc v (Units.map (algebraMap K _).toMonoidHom x)≠1}.Finite
 prod (x:Kˣ):
  (∏ᶠ v:Place K,loc v (Units.map (algebraMap K _).toMonoidHom x))=1
end CurveBSD.BSD.Common
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P1
open Filter MeasureTheory
open scoped Topology ComplexConjugate
section
variable {X E:Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
def HolomorphicIntegralAt (μ:Measure X) (F:ℂ → X → E) (z:ℂ):Prop:=
 ∃ s∈𝓝 z,(∀ w∈s,AEStronglyMeasurable (F w) μ) ∧
 (∀ᵐ x ∂μ, ∀ w∈s,AnalyticAt ℂ (F · x) w) ∧
 ∃ g:X → ℝ,Integrable g μ∧(∀ᵐ x ∂μ, ∀ w∈s, ‖F w x‖ ≤ g x)
namespace HolomorphicIntegralAt
variable {μ:Measure X} {F:ℂ → X → E} {z:ℂ}
lemma eventually (h:HolomorphicIntegralAt μ F z):
  ∀ᶠ w in 𝓝 z,HolomorphicIntegralAt μ F w:=by
 obtain ⟨s,hs,H⟩:=h
 filter_upwards [eventually_eventually_nhds.mpr hs] with w hw using ⟨s,hw,H⟩
lemma integrable (h:HolomorphicIntegralAt μ F z):Integrable (F z) μ:=by
 obtain ⟨s,hs,hm,_,g,hg,hle⟩:=h
 have hz:=mem_of_mem_nhds hs
 exact hg.mono' (hm z hz) (hle.mono fun _ hx => hx z hz)
private lemma measurable_deriv (h:HolomorphicIntegralAt μ F z):
  AEStronglyMeasurable (fun x => deriv (F · x) z) μ:=by
 classical
 obtain ⟨s,hs,hm,ha,_⟩:=h
 have hz:=mem_of_mem_nhds hs
 let S (w:ℂ):X → E:=if w∈s then fun x => slope (F · x) z w else 0
 apply aestronglyMeasurable_of_tendsto_ae (f:=S) (𝓝[≠] z)
 · intro w
   unfold S
   split
   · exact aestronglyMeasurable_const.smul ((hm _ ‹_›).sub (hm _ hz))
   · exact aestronglyMeasurable_const
 · filter_upwards [ha] with x hx
   refine (hx z hz).differentiableAt.hasDerivAt.tendsto_slope.congr' ?_
   filter_upwards [mem_nhdsWithin_of_mem_nhds hs] with w hw
   simp [S,hw]
variable [CompleteSpace E]
lemma derivAt (h:HolomorphicIntegralAt μ F z):
  HolomorphicIntegralAt μ (fun w x => deriv (F · x) w) z:=by
 obtain ⟨s,hs,hdata⟩:=h
 obtain ⟨r,hr,hs'⟩:=Metric.nhds_basis_closedBall.mem_iff.mp hs
 let t:=Metric.ball z (r/2)
 have hts:t⊆s:=(Metric.ball_subset_closedBall.trans
  (Metric.closedBall_subset_closedBall (half_le_self hr.le))).trans hs'
 refine ⟨t,Metric.ball_mem_nhds _ (half_pos hr), ?_, ?_⟩
 · intro w hw
   apply measurable_deriv
   exact ⟨s,mem_of_superset (Metric.isOpen_ball.mem_nhds hw) hts,hdata⟩
 obtain ⟨_,ha,g,hg,hle⟩:=hdata
 refine ⟨ha.mono fun x hx w hw => (hx w (hts hw)).deriv,_,hg.div_const (r/2), ?_⟩
 filter_upwards [ha,hle] with x hx hx'
 intro w hw
 have hd:DifferentiableOn ℂ (F · x) s:=
  fun y hy => (hx y hy).differentiableAt.differentiableWithinAt
 have hwr:=Metric.mem_ball.mp hw
 have hsub:Metric.closedBall w (r/2)⊆s:=
  (Metric.closedBall_subset_closedBall' (by linarith)).trans hs'
 exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
  (hd.diffContOnCl_ball hsub) (fun y hy => hx' _ (hsub (Metric.sphere_subset_closedBall hy)))
lemma iterated (h:HolomorphicIntegralAt μ F z) (n:ℕ):
  HolomorphicIntegralAt μ (fun w x => iteratedDeriv n (F · x) w) z:=by
 induction n with
 | zero => simpa
 | succ n ih =>
   simp only [iteratedDeriv_succ]
   exact ih.derivAt
variable [NormedSpace ℝ E]
lemma hasDerivAt (h:HolomorphicIntegralAt μ F z):
  HasDerivAt (fun w => ∫ x,F w x ∂μ) (∫ x,deriv (F · x) z ∂μ) z:=by
 obtain ⟨t,ht,hm',_,g,hg,hle⟩:=h.derivAt
 have hi:=h.integrable
 obtain ⟨s,hs,hm,ha,_⟩:=h
 exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (F':=fun w x => deriv (F · x) w) (inter_mem hs ht) (eventually_of_mem hs hm) hi
  (hm' z (mem_of_mem_nhds ht))
  (hle.mono fun _ hx w hw => hx w hw.2) hg
  (ha.mono fun _ hx w hw => (hx w hw.1).differentiableAt.hasDerivAt)).2
lemma analyticAt (h:HolomorphicIntegralAt μ F z):
  AnalyticAt ℂ (fun w => ∫ x,F w x ∂μ) z:=by
 obtain ⟨s,hs,hs'⟩:=eventually_iff_exists_mem.mp h.eventually
 refine DifferentiableOn.analyticAt (s:=s) ?_ hs
 exact fun w hw => (hs' w hw).hasDerivAt.differentiableAt.differentiableWithinAt
lemma iteratedDeriv_integral (h:HolomorphicIntegralAt μ F z) (n:ℕ):
  iteratedDeriv n (fun w => ∫ x,F w x ∂μ) z =
   ∫ x,iteratedDeriv n (F · x) z ∂μ:=by
 induction n generalizing z with
 | zero => simp
 | succ n ih =>
   simp only [iteratedDeriv_succ]
   refine Eq.trans ?_ (h.iterated n).hasDerivAt.deriv
   apply EventuallyEq.deriv_eq
   exact h.eventually.mono fun w hw => ih hw
end HolomorphicIntegralAt
end
variable {f g:ℝ → ℂ} {z:ℂ}
def LaplaceAt (f:ℝ → ℂ) (z:ℂ):Prop:=
 ∀ᶠ w in 𝓝 z,Integrable (fun x:ℝ => Complex.exp (w*x)*f x)
lemma LaplaceAt.integrable (h:LaplaceAt f z):
  Integrable (fun x:ℝ => Complex.exp (z*x)*f x):=
 by have:=Eventually.self_of_nhds h; exact this
lemma laplace_kernel_norm (c:ℂ) (z:ℂ) (x:ℝ):
  ‖Complex.exp (z*x)*c‖ = Real.exp (z.re*x) * ‖c‖ := by
 simp [Complex.norm_exp,Complex.mul_re]
lemma LaplaceAt.holomorphic (h:LaplaceAt f z):
  HolomorphicIntegralAt volume (fun w x => Complex.exp (w*(x:ℝ))*f x) z:=by
 obtain ⟨r,hr,h⟩:=Metric.nhds_basis_closedBall.mem_iff.mp h
 have hi : ∀ w∈Metric.closedBall z r,
   Integrable (fun x:ℝ => Complex.exp (w*x)*f x):=fun _ hw => h hw
 have h₁:=hi (z-r) (by simp [Metric.mem_closedBall,abs_of_pos hr])
 have h₂:=hi (z+r) (by simp [Metric.mem_closedBall,dist_eq_norm,abs_of_pos hr])
 refine ⟨_,Metric.closedBall_mem_nhds z hr,fun w hw => (hi w hw).1,
  .of_forall (fun x w _ => ?_),_,h₁.norm.add h₂.norm, .of_forall (fun x w hw => ?_)⟩
 · exact ((analyticAt_id.mul analyticAt_const).cexp).mul analyticAt_const
 · simp only [Pi.add_apply,laplace_kernel_norm]
   rcases le_total 0 x with hx | hx
   · refine le_add_of_nonneg_of_le (by positivity) ?_
     gcongr 3
     rw [Complex.add_re,Complex.ofReal_re, ← sub_le_iff_le_add', ← Complex.sub_re]
     exact (Complex.re_le_norm _).trans (by simpa [Metric.mem_closedBall,dist_eq_norm] using hw)
   · refine le_add_of_le_of_nonneg ?_ (by positivity)
     apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
     apply Real.exp_le_exp.mpr
     refine mul_le_mul_of_nonpos_right ?_ hx
     rw [Complex.sub_re,Complex.ofReal_re,sub_le_comm, ← Complex.sub_re]
     refine (Complex.re_le_norm _).trans ?_
     rwa [← dist_eq_norm,dist_comm]
lemma LaplaceAt.analyticAt (h:LaplaceAt f z):AnalyticAt ℂ (laplace f) z:=
 h.holomorphic.analyticAt
lemma analyticAt_laplace
  (h : ∀ᶠ w in 𝓝 z,Integrable (fun x:ℝ => Complex.exp (w*x)*f x)):
  AnalyticAt ℂ (laplace f) z:=
 LaplaceAt.analyticAt h
lemma iteratedDeriv_laplace_kernel (c:ℂ) (x:ℝ) (z:ℂ) (n:ℕ):
  iteratedDeriv n (fun w => Complex.exp (w*x)*c) z =
   (x:ℂ)^n*Complex.exp (z*x)*c:=by
 simp_rw [mul_comm _ (x:ℂ)]
 rw [iteratedDeriv_mul_const_field,iteratedDeriv_cexp_const_mul]
lemma LaplaceAt.integrable_moment (h:LaplaceAt f z) (n:ℕ):
  Integrable (fun x:ℝ => (x:ℂ)^n*Complex.exp (z*x)*f x):=by
 simpa only [iteratedDeriv_laplace_kernel] using (h.holomorphic.iterated n).integrable
lemma LaplaceAt.iterated_eq (h:LaplaceAt f z) (n:ℕ):
  iteratedDeriv n (laplace f) z =
   ∫ x:ℝ,(x:ℂ)^n*Complex.exp (z*x)*f x:=by
 unfold laplace
 rw [h.holomorphic.iteratedDeriv_integral]
 simp only [iteratedDeriv_laplace_kernel]
lemma laplace_shift (f:ℝ → ℂ) (c:ℝ) (z:ℂ):
  laplace (fun x => f (x-c)) z=Complex.exp (z*c)*laplace f z:=by
 unfold laplace
 rw [← integral_add_right_eq_self _ c, ← integral_const_mul]
 apply integral_congr_ae
 filter_upwards with x
 rw [add_sub_cancel_right,Complex.ofReal_add,mul_add,Complex.exp_add]
 ring
lemma laplace_reflect (f:ℝ → ℂ) (z:ℂ):
  laplace (fun x => f (-x)) z=laplace f (-z):=by
 unfold laplace
 rw [← integral_neg_eq_self]
 simp
lemma laplace_conj (f:ℝ → ℂ) (z:ℂ):
  laplace (fun x => conj (f x)) z=conj (laplace f (conj z)):=by
 unfold laplace
 rw [← integral_conj]
 simp [← Complex.exp_conj]
lemma laplace_mul_exp (f:ℝ → ℂ) (c z:ℂ):
  laplace (fun x => Complex.exp (c*x)*f x) z=laplace f (z+c):=by
 simp [laplace,add_mul,Complex.exp_add,mul_assoc]
@[simp] lemma laplace_zero:laplace 0=0:=by ext z; simp [laplace]
lemma laplace_const_mul (c:ℂ) (f:ℝ → ℂ) (z:ℂ):
  laplace (fun x => c*f x) z=c*laplace f z:=by
 unfold laplace
 rw [← integral_const_mul]
 exact integral_congr_ae (.of_forall fun x => mul_left_comm ..)
lemma laplace_add
  (hf:Integrable (fun x:ℝ => Complex.exp (z*x)*f x))
  (hg:Integrable (fun x:ℝ => Complex.exp (z*x)*g x)):
  laplace (f+g) z=laplace f z+laplace g z:=by
 simp only [laplace,Pi.add_apply,mul_add]
 exact integral_add hf hg
lemma LaplaceAt.laplace_add_eventually (hf:LaplaceAt f z) (hg:LaplaceAt g z):
  laplace (f+g) =ᶠ[𝓝 z] laplace f+laplace g:=
 (Eventually.and hf hg).mono fun _ hw => laplace_add hw.1 hw.2
lemma LaplaceAt.iterated_add (hf:LaplaceAt f z) (hg:LaplaceAt g z) (n:ℕ):
  iteratedDeriv n (laplace (f+g)) z =
   iteratedDeriv n (laplace f) z+iteratedDeriv n (laplace g) z:=by
 rw [(hf.laplace_add_eventually hg).iteratedDeriv_eq n,
  iteratedDeriv_add hf.analyticAt.contDiffAt hg.analyticAt.contDiffAt]
lemma iteratedDeriv_laplace_const_mul (c:ℂ) (f:ℝ → ℂ) (z:ℂ) (n:ℕ):
  iteratedDeriv n (laplace (fun x => c*f x)) z=c*iteratedDeriv n (laplace f) z:=by
 rw [funext (laplace_const_mul c f),iteratedDeriv_const_mul_field]
lemma LaplaceAt.iterated_shift (hf:LaplaceAt f z) (c:ℝ) (n:ℕ):
  iteratedDeriv n (laplace (fun x => f (x-c))) z =
   ∑ k∈Finset.range (n+1),
    ↑(n.choose k)*iteratedDeriv k (laplace f) z *
     ((c:ℂ)^(n-k)*Complex.exp (c*z)):=by
 have:laplace (fun x => f (x-c))=fun w => laplace f w*Complex.exp (c*w):=by
  ext w
  rw [laplace_shift,mul_comm w,mul_comm _ (laplace f w)]
 rw [this,iteratedDeriv_fun_mul hf.analyticAt.contDiffAt (g:=fun w => Complex.exp (c*w))
  ((analyticAt_const.mul analyticAt_id).cexp.contDiffAt)]
 simp only [iteratedDeriv_cexp_const_mul]
lemma LaplaceAt.conjugate (hf:LaplaceAt f (conj z)):
  LaplaceAt (fun x => conj (f x)) z:=by
 filter_upwards [Complex.continuous_conj.continuousAt.eventually hf] with w hw
 simpa [← Complex.exp_conj] using
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hw
lemma LaplaceAt.iterated_conj (hf:LaplaceAt f (conj z)) (n:ℕ):
  iteratedDeriv n (laplace (fun x => conj (f x))) z =
   conj (iteratedDeriv n (laplace f) (conj z)):=by
 rw [hf.conjugate.iterated_eq,hf.iterated_eq, ← integral_conj]
 simp [← Complex.exp_conj]
end CurveBSD.BSD.P1
end
namespace CurveBSD
open scoped PowerSeries
namespace BSD.P4
namespace DiskSeries
variable {K:Type*} [NormedField K]
def Converges (f:K⟦X⟧) (r:ℝ):Prop:=
 ∀ ⦃t:ℝ⦄,0≤t → t<r → Summable fun i => ‖f.coeff i‖ * t^i
variable {f g:K⟦X⟧} {r s:ℝ}
lemma Converges.mono (hf:Converges f r) (hs:s≤r):Converges f s:=
 fun _ ht hts => hf ht (lt_of_lt_of_le hts hs)
lemma converges_C (a:K):Converges (PowerSeries.C a) r:=by
 intro t ht h
 refine summable_of_ne_finset_zero (s:={0}) ?_
 intro i hi
 simp at hi
 simp [PowerSeries.coeff_C,hi]
lemma converges_X:Converges (PowerSeries.X:K⟦X⟧) r:=by
 intro t ht h
 refine summable_of_ne_finset_zero (s:={1}) ?_
 intro i hi
 simp at hi
 simp [PowerSeries.coeff_X,hi]
lemma Converges.add (hf:Converges f r) (hg:Converges g r):
  Converges (f+g) r:=by
 intro t ht h
 refine ((hf ht h).add (hg ht h)).of_nonneg_of_le (by intros; positivity) ?_
 intro i
 rw [map_add, ← add_mul]
 exact mul_le_mul_of_nonneg_right (norm_add_le ..) (pow_nonneg ht _)
lemma norm_coeff_mul_mul_pow_le (f g:K⟦X⟧) (hr:0≤r) (i:ℕ):
  ‖(f*g).coeff i‖ * r^i ≤ ∑ p∈Finset.antidiagonal i,
   ‖f.coeff p.1‖ * r^p.1*(‖g.coeff p.2‖ * r^p.2):=by
 rw [PowerSeries.coeff_mul]
 apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) (pow_nonneg hr _)).trans
 rw [Finset.sum_mul]
 apply Finset.sum_le_sum
 intro p hp
 rw [norm_mul, ← Finset.mem_antidiagonal.mp hp,pow_add,mul_mul_mul_comm]
lemma Converges.mul (hf:Converges f r) (hg:Converges g r):
  Converges (f*g) r:=by
 intro t ht h
 let F:=fun i => ‖f.coeff i‖ * t^i
 let G:=fun i => ‖g.coeff i‖ * t^i
 have hsum:Summable fun p:ℕ×ℕ => F p.1*G p.2:=
  Summable.mul_of_nonneg (f:=F) (g:=G) (hf ht h) (hg ht h)
   (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg ht _))
   (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg ht _))
 exact (summable_sum_mul_antidiagonal_of_summable_mul (f:=F) (g:=G) hsum).of_nonneg_of_le
  (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg ht _)) (norm_coeff_mul_mul_pow_le f g ht)
def algebra (K:Type*) [NormedField K] (r:ℝ):Subalgebra K K⟦X⟧ :=
 { carrier:={f | Converges f r}
 , add_mem':=Converges.add
 , mul_mem':=Converges.mul
 , algebraMap_mem':=by
    rw [PowerSeries.algebraMap_eq]
    exact converges_C }
end DiskSeries
def DiskSeries (K:Type*) [NormedField K] (r:ℝ):Type _:=
 DiskSeries.algebra K r
namespace DiskSeries
variable {K:Type*} [NormedField K] {r s:ℝ}
instance:CommRing (DiskSeries K r):=inferInstanceAs (CommRing (algebra K r))
instance:Algebra K (DiskSeries K r):=inferInstanceAs (Algebra K (algebra K r))
def val:DiskSeries K r →ₐ[K] K⟦X⟧:=(algebra K r).val
@[simp] theorem val_mk (f:K⟦X⟧) (h:Converges f r):
  val (⟨f,h⟩:DiskSeries K r)=f:=rfl
lemma converges (f:DiskSeries K r):Converges f.val r:=f.2
lemma ext (f g:DiskSeries K r) (h:f.val=g.val):f=g:=Subtype.ext h
def X:DiskSeries K r:=⟨PowerSeries.X,converges_X⟩
@[simp] theorem val_X:val (X:DiskSeries K r)=PowerSeries.X:=rfl
def res (hs:s≤r):DiskSeries K r →ₐ[K] DiskSeries K s:=
 Subalgebra.inclusion (S:=algebra K r) (T:=algebra K s) (fun _ h => Converges.mono h hs)
@[simp] theorem val_res (hs:s≤r) (f:DiskSeries K r):(res hs f).val=f.val:=rfl
@[simp] theorem res_X (hs:s≤r):res hs (X:DiskSeries K r)=X:=rfl
lemma summable_norm (f:DiskSeries K r) {z:K} (hz : ‖z‖ < r):
  Summable fun i => ‖f.val.coeff i*z^i‖ := by
 simpa only [norm_mul,norm_pow] using f.converges (norm_nonneg z) hz
private lemma tsum_C (a z:K):
  ∑' i,(PowerSeries.C a).coeff i*z^i=a:=by
 rw [tsum_eq_single 0]
 · simp
 · intro i hi
   simp [PowerSeries.coeff_C,hi]
variable [CompleteSpace K]
lemma summable (f:DiskSeries K r) {z:K} (hz : ‖z‖ < r):
  Summable fun i => f.val.coeff i*z^i:=(f.summable_norm hz).of_norm
def eval (z:K) (hz : ‖z‖ < r):DiskSeries K r →ₐ[K] K where
 toFun f := ∑' i,f.val.coeff i*z^i
 map_one':=by
  simpa only [map_one] using tsum_C (1:K) z
 map_mul' f g:=by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
   (f.summable_norm hz) (g.summable_norm hz)]
  apply tsum_congr
  intro i
  rw [map_mul,PowerSeries.coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp,pow_add,mul_mul_mul_comm]
 map_zero':=by simp
 map_add' f g:=by
  simpa only [map_add,add_mul] using (f.summable hz).tsum_add (g.summable hz)
 commutes' a:=by
  rw [AlgHom.commutes,PowerSeries.algebraMap_eq]
  exact tsum_C a z
variable (f:DiskSeries K r)
lemma eval_apply (z:K) (hz : ‖z‖ < r):
  eval z hz f = ∑' i,f.val.coeff i*z^i:=rfl
@[simp] theorem eval_X (z:K) (hz : ‖z‖ < r):eval z hz X=z:=by
 rw [eval_apply,tsum_eq_single 1]
 · simp
 · intro i hi
   simp [PowerSeries.coeff_X,hi]
@[simp] theorem eval_at_zero (h : ‖(0:K)‖ < r):
  eval 0 h f=f.val.constantCoeff:=by
 rw [eval_apply,tsum_eq_single 0]
 · simp
 · intro i hi
   simp [hi]
@[simp] theorem eval_res (hs:s≤r) (z:K) (hz : ‖z‖ < s):
  eval z hz (res hs f)=eval z (hz.trans_le hs) f:=rfl
end DiskSeries
end BSD.P4
end CurveBSD
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.SharedCat
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
@[simp] theorem size_bot:size (⊥:X)=0:=LengthLattice.isSize.bot
lemma size_strictMono:StrictMono (size:X → ℝ):=LengthLattice.isSize.strictMono
lemma size_mono:Monotone (size:X → ℝ):=size_strictMono.monotone
theorem size_nonneg (x : X) : 0 ≤ size x := (size_bot (X := X)).symm.le.trans (size_mono bot_le)
lemma size_inf_add_size_sup (x y:X):
  size (x⊓y)+size (x⊔y)=size x+size y:=LengthLattice.isSize.modular x y
theorem eq_of_le_of_size_le {x y : X} (h : x ≤ y) (hs : size y ≤ size x) : x = y := by
 by_contra ne
 exact (size_strictMono (lt_of_le_of_ne h ne)).not_ge hs
lemma eq_of_le_of_size_eq {x y:X} (h:x≤y) (hs:size x=size y):x=y:=
 eq_of_le_of_size_le h hs.ge
@[simp] theorem size_eq_zero {x:X}:size x=0 ↔ x=⊥:=
 ⟨fun h => (eq_of_le_of_size_eq bot_le (by rw [size_bot,h])).symm,
  fun h => h ▸ size_bot⟩
@[simp] theorem size_eq_size_top {x:X}:size x=size (⊤:X) ↔ x=⊤:=
 ⟨eq_of_le_of_size_eq le_top,fun h => h ▸ rfl⟩
lemma dirDist_eq_size_sup_sub (x y:X):
  dirDist x y=size (x⊔y)-size y:=by
 unfold dirDist
 linarith [size_inf_add_size_sup x y]
lemma dirDist_nonneg (x y:X):0≤dirDist x y:=
 sub_nonneg.mpr (size_mono inf_le_left)
@[simp] theorem dirDist_eq_zero {x y:X}:dirDist x y=0 ↔ x≤y:=by
 rw [dirDist,sub_eq_zero]
 exact ⟨fun h => inf_eq_left.mp (eq_of_le_of_size_eq inf_le_left h.symm),
  fun h => by rw [inf_eq_left.mpr h]⟩
lemma size_sub_le_dirDist (x y:X):size x-size y≤dirDist x y:=
 sub_le_sub_left (size_mono inf_le_right) _
theorem dirDist_le_size (x y : X) : dirDist x y ≤ size x :=
 sub_le_self _ (size_nonneg _)
lemma dirDist_mono {x x' y y':X} (hx:x≤x') (hy:y'≤y):
  dirDist x y≤dirDist x' y':=by
 calc
  _≤dirDist x y':=sub_le_sub_left (size_mono (inf_le_inf_left _ hy)) _
  _≤_:=by
   rw [dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub]
   exact sub_le_sub (size_mono (sup_le_sup hx le_rfl)) le_rfl
lemma dist_eq_dirDist_add (x y:X):
  dist x y=dirDist x y+dirDist y x:=by
 rw [LengthLattice.dist_eq,dirDist_eq_size_sup_sub x y,dirDist,inf_comm y]
 linarith
lemma dirDist_le_dist (x y:X):dirDist x y≤dist x y:=by
 rw [dist_eq_dirDist_add]
 exact le_add_of_nonneg_right (dirDist_nonneg _ _)
lemma dirDist_inf_right_le (x y z:X):
  dirDist (x⊓z) (y⊓z)≤dirDist x y:=by
 calc
  _=dirDist (x⊓z) y:=by
   rw [dirDist,dirDist,inf_comm y, ← inf_assoc,inf_assoc x z z,inf_idem]
  _≤_:=dirDist_mono inf_le_left le_rfl
lemma dirDist_triangle (x y z:X):
  dirDist x z≤dirDist x y+dirDist y z:=by
 calc
  _ ≤ size x - size (x ⊓ y ⊓ z) :=
   sub_le_sub_left (size_mono (inf_le_inf inf_le_left le_rfl)) _
  _=dirDist x y+dirDist (x⊓y) z:=by unfold dirDist; linarith
  _≤_:=add_le_add le_rfl (dirDist_mono inf_le_right le_rfl)
lemma size_sub_le_dist (x y:X):size x-size y≤dist x y:=
 (size_sub_le_dirDist x y).trans (dirDist_le_dist x y)
lemma dist_eq_size_sub {x y:X} (h:y≤x):
  dist x y=size x-size y:=by
 rw [LengthLattice.dist_eq,sup_eq_left.mpr h,inf_eq_right.mpr h]
@[simp] theorem dist_bot_eq_size (x:X):dist x ⊥=size x:=by
 rw [dist_eq_size_sub bot_le,size_bot,sub_zero]
@[simp] theorem dist_bot_eq_size' (x:X):dist ⊥ x=size x:=by
 rw [dist_comm,dist_bot_eq_size]
section Dual
instance bsd_completeSpaceOrderDual {α:Type*} [UniformSpace α] [CompleteSpace α]:
  CompleteSpace αᵒᵈ:=inferInstanceAs (CompleteSpace α)
instance:LengthLattice Xᵒᵈ where
 size x:=size (⊤:X)-size (OrderDual.ofDual x)
 isSize:={
  bot:=sub_self _
  strictMono:=fun _ _ h => sub_lt_sub_left (size_strictMono (X:=X) h) _
  modular:=fun x y => by
   let a:X:=x
   let b:X:=y
   change _-size (a⊔b)+(_-size (a⊓b))=(_-size a)+(_-size b)
   linarith [size_inf_add_size_sup a b] }
 dist_eq x y:=by
  let a:X:=x
  let b:X:=y
  change dist a b=(_-size (a⊓b))-(_-size (a⊔b))
  rw [LengthLattice.dist_eq]
  linarith
lemma size_dual (x:Xᵒᵈ):
  size x=size (⊤:X)-size (OrderDual.ofDual x):=rfl
lemma size_toDual (x:X):
  size (OrderDual.toDual x)=size (⊤:X)-size x:=rfl
@[simp] theorem dirDist_toDual (x y:X):
  dirDist (OrderDual.toDual x) (OrderDual.toDual y)=dirDist y x:=by
 rw [dirDist,dirDist_eq_size_sup_sub y x,sup_comm y]
 change (size (⊤:X)-size x)-(size (⊤:X)-size (x⊔y))=_
 linarith
lemma dirDist_sup_right_le (x y z:X):
  dirDist (x⊔z) (y⊔z)≤dirDist x y:=by
 rw [← dirDist_toDual, ← dirDist_toDual y x]
 exact dirDist_inf_right_le (X:=Xᵒᵈ) ..
end Dual
lemma dirDist_inf_left_le (x y z:X):
  dirDist (z⊓x) (z⊓y)≤dirDist x y:=by
 rw [inf_comm z x,inf_comm z y]
 exact dirDist_inf_right_le ..
lemma dirDist_sup_left_le (x y z:X):
  dirDist (z⊔x) (z⊔y)≤dirDist x y:=by
 rw [sup_comm z x,sup_comm z y]
 exact dirDist_sup_right_le ..
lemma dist_inf_right_le (x y z:X):
  dist (x⊓z) (y⊓z)≤dist x y:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add x y]
 exact add_le_add (dirDist_inf_right_le ..) (dirDist_inf_right_le ..)
lemma dist_inf_left_le (x y z:X):
  dist (z⊓x) (z⊓y)≤dist x y:=by
 rw [inf_comm z x,inf_comm z y]
 exact dist_inf_right_le ..
lemma dist_inf_le_add (x₁ x₂ y₁ y₂:X):
  dist (x₁⊓y₁) (x₂⊓y₂)≤dist x₁ x₂+dist y₁ y₂:=
 (dist_triangle _ (x₂⊓y₁) _).trans
  (add_le_add (dist_inf_right_le ..) (dist_inf_left_le ..))
lemma LengthLattice.lip_inf_right (z:X):LipschitzWith 1 (fun x => x⊓z):=
 .of_dist_le_mul fun x y => by simpa using dist_inf_right_le x y z
lemma LengthLattice.lip_inf_left (z:X):LipschitzWith 1 (fun x => z⊓x):=
 .of_dist_le_mul fun x y => by simpa using dist_inf_left_le x y z
lemma LengthLattice.lip_inf:LipschitzWith (1+1) (fun p:X×X => p.1⊓p.2):=
 LipschitzWith.uncurry lip_inf_right lip_inf_left
lemma dist_sup_right_le (x y z:X):
  dist (x⊔z) (y⊔z)≤dist x y:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add x y]
 exact add_le_add (dirDist_sup_right_le ..) (dirDist_sup_right_le ..)
lemma dist_sup_left_le (x y z:X):
  dist (z⊔x) (z⊔y)≤dist x y:=by
 rw [sup_comm z x,sup_comm z y]
 exact dist_sup_right_le ..
lemma dist_sup_le_add (x₁ x₂ y₁ y₂:X):
  dist (x₁⊔y₁) (x₂⊔y₂)≤dist x₁ x₂+dist y₁ y₂:=
 (dist_triangle _ (x₂⊔y₁) _).trans
  (add_le_add (dist_sup_right_le ..) (dist_sup_left_le ..))
lemma LengthLattice.lip_sup_right (z:X):LipschitzWith 1 (fun x => x⊔z):=
 .of_dist_le_mul fun x y => by simpa using dist_sup_right_le x y z
lemma LengthLattice.lip_sup_left (z:X):LipschitzWith 1 (fun x => z⊔x):=
 .of_dist_le_mul fun x y => by simpa using dist_sup_left_le x y z
lemma LengthLattice.lip_sup:LipschitzWith (1+1) (fun p:X×X => p.1⊔p.2):=
 LipschitzWith.uncurry lip_sup_right lip_sup_left
lemma dist_size_le (x y:X):dist (size x) (size y)≤dist x y:=by
 rw [Real.dist_eq,abs_sub_le_iff]
 exact ⟨size_sub_le_dist x y,(size_sub_le_dist y x).trans_eq (dist_comm ..)⟩
lemma lipschitzWith_size:LipschitzWith 1 (size:X → ℝ):=
 .of_dist_le_mul fun x y => by simpa using dist_size_le x y
lemma continuous_size:Continuous (size:X → ℝ):=lipschitzWith_size.continuous
instance (priority:=90) LengthLattice.instIsModularLattice:IsModularLattice X where
 sup_inf_le_assoc_of_le {x} y {z} h:=by
  apply le_of_eq
  symm
  apply eq_of_le_of_size_eq
  · exact sup_le (le_inf le_sup_left h)
     (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
  · have h₁:=size_inf_add_size_sup x (y⊓z)
    rw [inf_left_comm x,inf_eq_left.mpr h,inf_comm y x] at h₁
    have h₂:=size_inf_add_size_sup (x⊔y) z
    rw [sup_right_comm x y z,sup_eq_right.mpr h,sup_comm z] at h₂
    linarith [size_inf_add_size_sup x y,size_inf_add_size_sup y z]
instance (priority:=90) LengthLattice.instTopologicalLattice:TopologicalLattice X where
 continuous_inf:=lip_inf.continuous
 continuous_sup:=lip_sup.continuous
instance (priority:=90) LengthLattice.instOrderClosedTopology:OrderClosedTopology X where
 isClosed_le':=by simpa only [inf_eq_left] using (isClosed_eq
  (continuous_inf:Continuous fun p:X×X => p.1⊓p.2) continuous_fst)
lemma continuous_dirDist:Continuous (fun p:X×X => dirDist p.1 p.2):=
 (continuous_size.comp continuous_fst).sub (continuous_size.comp continuous_inf)
end BSD.SharedCat
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.SharedCat
variable {X ι:Type*}
section
variable [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
lemma bddAbove_size (f:ι → X):BddAbove (Set.range fun i => size (f i)):=by
 use size (⊤:X)
 rintro _ ⟨i,rfl⟩
 exact size_mono le_top
lemma LengthLattice.cauchy_map_of_monotone [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {f:ι → X} (hf:Monotone f):Cauchy (map f atTop):=by
 refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
 intro ε hε
 obtain ⟨i,hi⟩:=exists_lt_of_lt_ciSup (sub_lt_self (⨆ j,size (f j)) (half_pos hε))
 refine ⟨_,image_mem_map (mem_atTop i), ?_⟩
 rintro _ ⟨j,hj:i≤j,rfl⟩ _ ⟨k,hk:i≤k,rfl⟩
 apply (dist_triangle (f j) (f i) (f k)).trans_lt
 rw [dist_comm (f i),dist_eq_size_sub (hf hj),dist_eq_size_sub (hf hk)]
 linarith [le_ciSup (bddAbove_size f) j,le_ciSup (bddAbove_size f) k]
variable [CompleteSpace X]
lemma LengthLattice.exists_limit_of_monotone [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {f:ι → X} (hf:Monotone f):
  ∃ x,IsLUB (Set.range f) x∧Tendsto f atTop (𝓝 x):=by
 have h : ∃ x,Tendsto f atTop (𝓝 x):=
  cauchy_iff_exists_le_nhds.mp (cauchy_map_of_monotone hf)
 obtain ⟨x,hx⟩:=h
 exact ⟨x,isLUB_of_tendsto_atTop hf hx,hx⟩
instance (priority:=90) LengthLattice.instSupConvergenceClass:SupConvergenceClass X where
 tendsto_coe_atTop_isLUB x s hx:=by
  by_cases hc:(atTop (α:=s))=⊥
  · simp [hc]
  obtain ⟨_,_⟩:=atTop_neBot_iff.mp ⟨hc⟩
  obtain ⟨y,hy,h⟩:=exists_limit_of_monotone
   (show Monotone (fun z:s => (z:X)) from fun _ _ hz => hz)
  rw [Subtype.range_coe] at hy
  exact hx.unique hy ▸ h
instance (priority:=90) LengthLattice.instInfConvergenceClass:InfConvergenceClass X where
 tendsto_coe_atBot_isGLB:=(@instSupConvergenceClass Xᵒᵈ _ _ _ _ _).tendsto_coe_atTop_isLUB
lemma LengthLattice.exists_limit_finset_sup (f:ι → X):
  ∃ x,IsLUB (Set.range f) x∧Tendsto (fun s:Finset ι => s.sup f) atTop (𝓝 x):=by
 classical
 have hm:Monotone (fun s:Finset ι => s.sup f):=fun _ _ h => Finset.sup_mono h
 obtain ⟨x,hx,hx'⟩:=exists_limit_of_monotone hm
 refine ⟨x,⟨?_, ?_⟩,hx'⟩
 · rintro _ ⟨i,rfl⟩
   exact hx.1 ⟨{i},Finset.sup_singleton⟩
 · intro z hz
   apply hx.2
   rintro _ ⟨s,rfl⟩
   exact Finset.sup_le fun i _ => hz (Set.mem_range_self i)
lemma LengthLattice.exists_isLUB (s:Set X) : ∃ x,IsLUB s x:=by
 obtain ⟨x,hx,_⟩:=exists_limit_finset_sup (fun z:s => (z:X))
 rw [Subtype.range_coe] at hx
 exact ⟨x,hx⟩
abbrev LengthLattice.completeLattice:CompleteLattice X:=
 completeOfLubs exists_isLUB
end
section
variable {Y:Type*}
variable [CompleteLattice X] [TopologicalSpace X]
variable [ConditionallyCompleteLattice Y] [TopologicalSpace Y] [OrderClosedTopology Y]
lemma map_iSup_directed [SupConvergenceClass X] {f:X → Y}
  (hm:Monotone f) (hc:Continuous f)
  [Nonempty ι] {g:ι → X} (hg:Directed (· ≤ ·) g):
  f (⨆ i,g i) = ⨆ i,f (g i):=by
 let:Preorder ι:=Preorder.lift g
 have:IsDirectedOrder ι:=⟨hg⟩
 have hg':Monotone g:=fun _ _ h => h
 have h:=(hc.tendsto _).comp (tendsto_atTop_iSup hg')
 exact (isLUB_of_tendsto_atTop (hm.comp hg') h).ciSup_eq.symm
end
variable [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
lemma tendsto_finset_sup (f:ι → X):
  Tendsto (fun s:Finset ι => s.sup f) atTop (𝓝 (⨆ i,f i)):=by
 obtain ⟨x,hx,hx'⟩:=LengthLattice.exists_limit_finset_sup f
 exact hx.unique isLUB_iSup ▸ hx'
lemma tendsto_finset_inf (f:ι → X):
  Tendsto (fun s:Finset ι => s.inf f) atTop (𝓝 (⨅ i,f i)):=
 tendsto_finset_sup (X:=Xᵒᵈ) f
lemma size_iSup [Nonempty ι] {f:ι → X} (hf:Directed (· ≤ ·) f):
  size (⨆ i,f i) = ⨆ i,size (f i):=
 map_iSup_directed size_mono continuous_size hf
lemma LengthLattice.inf_iSup (x:X) {f:ι → X} (hf:Directed (· ≤ ·) f):
  x⊓(⨆ i,f i) = ⨆ i,x⊓f i:=by
 rcases isEmpty_or_nonempty ι with h | h
 · simp only [iSup_of_empty,inf_bot_eq]
 exact map_iSup_directed (f:=(x ⊓ ·))
  (fun _ _ h => inf_le_inf le_rfl h) (continuous_const.inf continuous_id') hf
lemma LengthLattice.sup_iInf (x:X) {f:ι → X} (hf:Directed (· ≥ ·) f):
  x⊔(⨅ i,f i) = ⨅ i,x⊔f i:=
 LengthLattice.inf_iSup (X:=Xᵒᵈ) x hf
end BSD.SharedCat
end CurveBSD
end
namespace CurveBSD.BSD.SharedCat
open Set
variable {X Y:Type*}
section
variable [Preorder X] [UniformSpace X] [OrderClosedTopology X] [CompleteSpace X] {a b:X}
instance (priority:=90):CompleteSpace (Icc a b):=isClosed_Icc.completeSpace_coe
instance (priority:=90):CompleteSpace (Iic b):=isClosed_Iic.completeSpace_coe
instance (priority:=90):CompleteSpace (Ici a):=isClosed_Ici.completeSpace_coe
end
variable [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
variable [Lattice Y] [BoundedOrder Y] [MetricSpace Y]
abbrev LengthLattice.ofEmbedding (f:Y → X)
  (hi : ∀ y z,f (y⊓z)=f y⊓f z)
  (hs : ∀ y z,f (y⊔z)=f y⊔f z)
  (hd : ∀ y z,dist (f y) (f z)=dist y z):LengthLattice Y where
 size y:=size (f y)-size (f ⊥)
 isSize:={
  bot:=sub_self _
  strictMono:=by
   intro y z h
   have he:f y<f z:=by
    refine lt_of_le_of_ne (inf_eq_left.mp ?_) (fun hy => h.ne ?_)
    · rw [← hi,inf_eq_left.mpr h.le]
    · exact dist_eq_zero.mp (by rw [← hd,hy,dist_self])
   exact sub_lt_sub_right (size_strictMono he) _
  modular y z:=by
   rw [hi,hs]
   linarith [size_inf_add_size_sup (f y) (f z)] }
 dist_eq y z:=by rw [← hd,LengthLattice.dist_eq,hi,hs]; linarith
variable {a b:X}
instance [Fact (a≤b)]:LengthLattice (Icc a b):=
 .ofEmbedding (fun x => (x:X)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
instance:LengthLattice (Ici a):=
 .ofEmbedding (fun x => (x:X)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
instance:LengthLattice (Iic b) where
 size x:=size (x:X)
 isSize:={
  bot:=size_bot
  strictMono:=fun _ _ h => size_strictMono (X:=X) h
  modular x y:=size_inf_add_size_sup (x:X) (y:X) }
 dist_eq x y:=LengthLattice.dist_eq (x:X) (y:X)
lemma size_Icc [Fact (a≤b)] (x:Icc a b):
  size x=size (x:X)-size a:=rfl
lemma size_Iic (x:Iic b):size x=size (x:X):=rfl
end CurveBSD.BSD.SharedCat
end
namespace CurveBSD.BSD.SharedCat
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
theorem size_sup_le (x y : X) : size (x ⊔ y) ≤ size x + size y := by
 rw [← size_inf_add_size_sup]
 exact le_add_of_nonneg_left (size_nonneg _)
lemma dirDist_of_le {x y:X} (h:x≤y):dirDist x y=0:=dirDist_eq_zero.mpr h
@[simp] theorem dirDist_self (x:X):dirDist x x=0:=dirDist_of_le le_rfl
@[simp] theorem dirDist_bot (x:X):dirDist x ⊥=size x:=by simp [dirDist]
@[simp] theorem dirDist_bot_left (x:X):dirDist ⊥ x=0:=dirDist_of_le bot_le
@[simp] theorem dirDist_top (x:X):dirDist x ⊤=0:=dirDist_of_le le_top
lemma dirDist_top_left (x:X):
  dirDist ⊤ x=size (⊤:X)-size x:=by simp [dirDist]
lemma size_inf_add_dirDist (x y:X):size (x⊓y)+dirDist x y=size x:=by
 rw [dirDist,add_sub_cancel]
lemma size_add_dirDist (x y:X):size y+dirDist x y=size (x⊔y):=by
 rw [dirDist_eq_size_sup_sub,add_sub_cancel]
lemma size_le_dirDist_add_size (x y:X):size x≤dirDist x y+size y:=by
 rw [add_comm,size_add_dirDist]
 exact size_mono le_sup_left
lemma dirDist_inf_of_le (y:X) {x z:X} (h:x≤z):
  dirDist x (z⊓y)=dirDist x y:=by
 rw [dirDist,dirDist, ← inf_assoc,inf_eq_left.mpr h]
lemma dirDist_sup_of_le (x:X) {y z:X} (h:y≤z):
  dirDist (x⊔y) z=dirDist x z:=by
 rw [dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub,sup_assoc,sup_eq_right.mpr h]
lemma dirDist_add_dirDist {x y z:X} (h:y≤x) (k:z≤y):
  dirDist x y+dirDist y z=dirDist x z:=by
 rw [dirDist,dirDist,dirDist,inf_eq_right.mpr h,inf_eq_right.mpr k,
   inf_eq_right.mpr (k.trans h),sub_add_sub_cancel]
lemma dirDist_inf (x y z:X):
  dirDist x (y⊓z)=dirDist x y+dirDist (x⊓y) z:=by
 rw [dirDist,dirDist,dirDist,sub_add_sub_cancel,inf_assoc]
lemma dirDist_sup (x y z:X):
  dirDist (x⊔y) z=dirDist y z+dirDist x (z⊔y):=by
 rw [dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub,
   sup_assoc,sup_comm y z,add_comm,sub_add_sub_cancel]
lemma dirDist_inf_le (x y z t:X):
  dirDist (x⊓y) (z⊓t)≤dirDist x z+dirDist y t:=
 (dirDist_triangle _ (z⊓y) _).trans
  (add_le_add (dirDist_inf_right_le ..) (dirDist_inf_left_le ..))
lemma dirDist_sup_le (x y z t:X):
  dirDist (x⊔y) (z⊔t)≤dirDist x z+dirDist y t:=
 (dirDist_triangle _ (z⊔y) _).trans
  (add_le_add (dirDist_sup_right_le ..) (dirDist_sup_left_le ..))
variable {ι:Type*}
lemma size_finset_sup_le (s:Finset ι) (f:ι → X):
  size (s.sup f) ≤ ∑ i∈s,size (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert i s h ih =>
    rw [Finset.sup_insert,Finset.sum_insert h]
    exact (size_sup_le ..).trans (add_le_add le_rfl ih)
lemma dirDist_finset_sup_le (s:Finset ι) (f g:ι → X):
  dirDist (s.sup f) (s.sup g) ≤ ∑ i∈s,dirDist (f i) (g i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert i s h ih =>
    rw [Finset.sup_insert,Finset.sup_insert,Finset.sum_insert h]
    exact (dirDist_sup_le ..).trans (add_le_add le_rfl ih)
lemma dist_finset_sup_le (s:Finset ι) (f g:ι → X):
  dist (s.sup f) (s.sup g) ≤ ∑ i∈s,dist (f i) (g i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert i s h ih =>
    rw [Finset.sup_insert,Finset.sup_insert,Finset.sum_insert h]
    exact (dist_sup_le_add ..).trans (add_le_add le_rfl ih)
lemma dirDist_finset_inf_le (s:Finset ι) (f g:ι → X):
  dirDist (s.inf f) (s.inf g) ≤ ∑ i∈s,dirDist (f i) (g i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert i s h ih =>
    rw [Finset.inf_insert,Finset.inf_insert,Finset.sum_insert h]
    exact (dirDist_inf_le ..).trans (add_le_add le_rfl ih)
lemma dist_finset_inf_le (s:Finset ι) (f g:ι → X):
  dist (s.inf f) (s.inf g) ≤ ∑ i∈s,dist (f i) (g i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert i s h ih =>
    rw [Finset.inf_insert,Finset.inf_insert,Finset.sum_insert h]
    exact (dist_inf_le_add ..).trans (add_le_add le_rfl ih)
end CurveBSD.BSD.SharedCat
noncomputable section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits
universe w w' v u
namespace BSD.SharedCat
variable {C D:Type*} [Category* C] [Category* D] {X Y Z A B:C}
def HasGInv (f:X ⟶ Y):Prop := ∃ g,f ≫ g ≫ f=f
def ReflectsGInv (F:C ⥤ D):Prop:=
 ∀ ⦃X Y:C⦄ (f:X ⟶ Y),HasGInv (F.map f) → HasGInv f
namespace HasGInv
variable {f:X ⟶ Y}
lemma isSplitMono (h:HasGInv f) [Mono f]:IsSplitMono f:=by
 obtain ⟨g,h⟩:=h
 exact .mk' ⟨g,by rw [← cancel_mono f,Category.assoc,h,Category.id_comp]⟩
lemma comp_of_split (p:X ⟶ Z) (i:Z ⟶ Y) [IsSplitEpi p] [IsSplitMono i]:
  HasGInv (p ≫ i):=⟨retraction i ≫ section_ p,by simp⟩
end HasGInv
namespace ReflectsGInv
variable {F:C ⥤ D} [F.Faithful] (h:ReflectsGInv F)
include h
end ReflectsGInv
variable [Preadditive C] [Preadditive D]
open Preadditive
def WeakNull (f:X ⟶ Y) (d:X ⟶ A) (e:B ⟶ Y):Prop:=
 ∃ a b,f=a ≫ e+d ≫ b
namespace WeakNull
variable {d:X ⟶ A} {e:B ⟶ Y} {f g:X ⟶ Y}
lemma factor_left (h:WeakNull f d e) (g:Z ⟶ X) (hg:g ≫ d=0):
  ∃ b,b ≫ e=g ≫ f:=by
 obtain ⟨a,b,rfl⟩:=h
 exact ⟨g ≫ a,by rw [comp_add,← Category.assoc g d,hg]; simp⟩
lemma factor_right (h:WeakNull f d e) (g:Y ⟶ Z) (hg:e ≫ g=0):
  ∃ b,d ≫ b=f ≫ g:=by
 obtain ⟨a,b,rfl⟩:=h
 exact ⟨b ≫ g,by simp [add_comp,hg]⟩
lemma sandwich (h:WeakNull f d e) {Z':C} (i:Z ⟶ X) (p:Y ⟶ Z')
  (hi:i ≫ d=0) (hp:e ≫ p=0):
  i ≫ f ≫ p=0:=by
 obtain ⟨b,hb⟩:=h.factor_right p hp
 rw [← hb,← Category.assoc,hi,zero_comp]
lemma sandwich_assoc (h:WeakNull f d e) {Z':C} (i:Z ⟶ X) (p:Y ⟶ Z') (hi:i ≫ d=0) (hp:e ≫ p=0)
  {BXZ} (BXw:_ ⟶ BXZ):
  i ≫ f ≫ p ≫ BXw=0 ≫ BXw:=by
 have bxDiagram:i ≫ f ≫ p=0:=by
  apply sandwich <;> assumption
 simpa only [Category.assoc,Category.id_comp,Category.comp_id] using eq_whisker bxDiagram BXw
end WeakNull
structure AbsExact (f:X ⟶ Y) (g:Y ⟶ Z):Prop where
 zero:f ≫ g=0
 weak:WeakNull (𝟙 Y) g f
namespace AbsExact
variable {f:X ⟶ Y} {g:Y ⟶ Z}
lemma lift (h:AbsExact f g) (k:A ⟶ Y) (hk:k ≫ g=0) : ∃ l,l ≫ f=k:=by
 simpa using h.weak.factor_left k hk
lemma desc (h:AbsExact f g) (k:Y ⟶ A) (hk:f ≫ k=0) : ∃ l,g ≫ l=k:=by
 simpa using h.weak.factor_right k hk
lemma orthogonal (h:AbsExact f g) (i:A ⟶ Y) (p:Y ⟶ B)
  (hi:i ≫ g=0) (hp:f ≫ p=0):i ≫ p=0:=by
 simpa using h.weak.sandwich i p hi hp
lemma orthogonal_assoc (h:AbsExact f g) (i:A ⟶ Y) (p:Y ⟶ B) (hi:i ≫ g=0) (hp:f ≫ p=0)
  {BXZ} (BXw:_ ⟶ BXZ):
  i ≫ p ≫ BXw=0 ≫ BXw:=by
 apply BX.Follow.one
 apply orthogonal <;> assumption
end AbsExact
structure AbsKernel (i:X ⟶ Y) (f:Y ⟶ Z):Prop extends AbsExact i f where
 mono:Mono i
structure AbsCokernel (f:X ⟶ Y) (p:Y ⟶ Z):Prop extends AbsExact f p where
 epi:Epi p
variable {i:X ⟶ Y} {p:Y ⟶ Z}
def AbsKernel.isLimit (h:AbsKernel i p):IsLimit (KernelFork.ofι i h.zero):=
 letI:=h.mono
 KernelFork.IsLimit.ofι' i _ (fun k hk => ⟨_,(h.lift k hk).choose_spec⟩)
def AbsCokernel.isColimit (h:AbsCokernel i p):IsColimit (CokernelCofork.ofπ p h.zero):=
 letI:=h.epi
 CokernelCofork.IsColimit.ofπ' p _ (fun k hk => ⟨_,(h.desc k hk).choose_spec⟩)
lemma HasGInv.absKernel (h:HasGInv p) (w:i ≫ p=0)
  (hi:IsLimit (KernelFork.ofι i w)):AbsKernel i p:=by
 obtain ⟨g,h⟩:=h
 obtain ⟨l,hl⟩:=KernelFork.IsLimit.lift' hi (𝟙 Y-p ≫ g) (by simp [sub_comp,h])
 exact ⟨⟨w,l,g,(eq_sub_iff_add_eq.mp hl).symm⟩,mono_of_isLimit_fork hi⟩
lemma HasGInv.absCokernel (h:HasGInv i) (w:i ≫ p=0)
  (hp:IsColimit (CokernelCofork.ofπ p w)):AbsCokernel i p:=by
 obtain ⟨g,h⟩:=h
 obtain ⟨l,hl⟩:=CokernelCofork.IsColimit.desc' hp (𝟙 Y-g ≫ i) (by simp [comp_sub,h])
 exact ⟨⟨w,g,l,(eq_sub_iff_add_eq'.mp hl).symm⟩,epi_of_isColimit_cofork hp⟩
lemma HasGInv.kernel (h:HasGInv p) [HasKernel p]:AbsKernel (kernel.ι p) p:=
 h.absKernel (kernel.condition p) (kernelIsKernel p)
lemma HasGInv.cokernel (h:HasGInv i) [HasCokernel i]:AbsCokernel i (cokernel.π i):=
 h.absCokernel (cokernel.condition i) (cokernelIsCokernel i)
lemma AbsKernel.hasKernel (h:AbsKernel i p):HasKernel p:=⟨⟨⟨_,h.isLimit⟩⟩⟩
lemma AbsCokernel.hasCokernel (h:AbsCokernel i p):HasCokernel i:=⟨⟨⟨_,h.isColimit⟩⟩⟩
variable [IsIdempotentComplete C]
lemma HasGInv.hasKernel (h:HasGInv p):HasKernel p:=by
 obtain ⟨g,h⟩:=h
 obtain ⟨X,i,r,e,w⟩:=IsIdempotentComplete.idempotents_split Y (𝟙 Y-p ≫ g)
  (Idempotents.idem_of_id_sub_idem _ (by rw [← Category.assoc _ p,Category.assoc p,h]))
 have:IsSplitMono i := .mk' ⟨r,e⟩
 refine AbsKernel.hasKernel (i:=i)
  ⟨⟨?_,r,g,(eq_sub_iff_add_eq.mp w).symm⟩,inferInstance⟩
 calc
  i ≫ p=i ≫ (r ≫ i) ≫ p:=by rw [Category.assoc,← Category.assoc i,e,Category.id_comp]
  _=0:=by rw [w]; simp [sub_comp,h]
lemma HasGInv.hasCokernel (h:HasGInv i):HasCokernel i:=by
 obtain ⟨g,h⟩:=h
 obtain ⟨Z,s,p,e,w⟩:=IsIdempotentComplete.idempotents_split Y (𝟙 Y-g ≫ i)
  (Idempotents.idem_of_id_sub_idem _ (by rw [Category.assoc,h]))
 have:IsSplitEpi p := .mk' ⟨s,e⟩
 refine AbsCokernel.hasCokernel (p:=p)
  ⟨⟨?_,g,s,(eq_sub_iff_add_eq'.mp w).symm⟩,inferInstance⟩
 calc
  i ≫ p=(i ≫ p ≫ s) ≫ p:=by simp [e]
  _=0:=by rw [w]; simp [comp_sub,h]
end BSD.SharedCat
end CurveBSD
end
namespace CurveBSD.BSD.P2.FiberJets
noncomputable section
open Module PowerSeries
variable {k:Type*} [Field k]
def jet (k:Type*) [Field k] (n:ℕ):k⟦X⟧ →ₗ[k] (Fin n → k):=
 LinearMap.pi (fun i ↦ coeff i.val)
lemma jet_eq_zero {n:ℕ} {s:k⟦X⟧}:
  jet k n s = 0 ↔ n ≤ s.order := by
 constructor
 · intro h; exact nat_le_order _ _ (fun i hi ↦ congrFun h ⟨i,hi⟩)
 · intro h; funext i
   exact coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast i.isLt) h)
section
variable {M:Type*} [AddCommMonoid M] [Module k M] (p:M →ₗ[k] k⟦X⟧)
private lemma approx_coeff (target:ℕ → k) (n:ℕ):
  ∃ s, ∀ j:ℕ,j<n → (∃ t,(p t).order=j) → coeff j (p s)=target j:=by
 induction n with
 | zero => exact ⟨0,fun j h ↦ absurd h (Nat.not_lt_zero _)⟩
 | succ n ih =>
   obtain ⟨s,hs⟩:=ih
   by_cases h : ∃ t,(p t).order=n
   · obtain ⟨t,ht⟩:=h
     rw [order_eq_nat] at ht
     refine ⟨s+((target n-coeff n (p s))/coeff n (p t))•t, ?_⟩
     intro j hj hj'
     rw [map_add,map_smul,map_add,map_smul,smul_eq_mul]
     obtain hj | rfl:=Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
     · rw [ht.2 j hj,mul_zero,add_zero,hs j hj hj']
     · rw [div_mul_cancel₀ _ ht.1,add_sub_cancel]
   · refine ⟨s,fun j hj hj' ↦ ?_⟩
     obtain hj | rfl:=Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
     · exact hs j hj hj'
     · exact absurd hj' h
lemma many_orders [Module.Finite k M] (S:Finset ℕ) (h : ∀ j∈S, ∃ t,(p t).order=j):
  S.card≤finrank k M:=by
 let q:M →ₗ[k] (S → k):=LinearMap.pi fun i ↦ (coeff i.val).comp p
 have hq:Function.Surjective q:=by
  intro z
  obtain ⟨s,hs⟩:=approx_coeff p (fun j ↦ if hj:j∈S then z ⟨j,hj⟩ else 0) (S.sup id+1)
  refine ⟨s,funext fun i ↦ ?_⟩
  exact (hs i (Nat.lt_succ_of_le (Finset.le_sup (f:=id) i.prop)) (h i i.prop)).trans
   (dite_eq_left i.prop)
 simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_surjective hq
end
section
variable {M:Type*} [AddCommGroup M] [Module k M] (p:M →ₗ[k] k⟦X⟧)
lemma bounded_orders (S:Finset ℕ) (h : ∀ t,t≠0 → ∃ j∈S,(p t).order=j):
  finrank k M≤S.card:=by
 let q:M →ₗ[k] (S → k):=LinearMap.pi fun i ↦ (coeff i.val).comp p
 have hq:Function.Injective q:=by
  rw [injective_iff_map_eq_zero q]
  intro s hs
  by_contra hs'
  obtain ⟨j,hj,hj'⟩:=h s hs'
  exact (order_eq_nat.mp hj').1 (congrFun hs ⟨j,hj⟩)
 simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hq
end
end
end CurveBSD.BSD.P2.FiberJets
noncomputable section
namespace CurveBSD.BSD.P2
structure Score (L:Type*) [CompleteLattice L] where
 level:ℝ → L
 left (a:ℝ):level a = ⨅ b<a,level b
 exhaustive : ⨆ a,level a=⊤
 separates : ⨅ a,level a=⊥
namespace Score
variable {L:Type*} [CompleteLattice L]
variable (f g:Score L) {a b:ℝ}
lemma level_injective:Function.Injective (@level L _):=by
 rintro ⟨⟩ ⟨⟩ rfl
 rfl
lemma ext {f g:Score L} (h : ∀ a,f.level a=g.level a):f=g:=
 level_injective (funext h)
instance:PartialOrder (Score L):=PartialOrder.lift level level_injective
lemma le_def:f≤g ↔ ∀ a,f.level a≤g.level a:=Iff.rfl
def strict (a:ℝ) := ⨆ b>a,f.level b
lemma antitone:Antitone f.level:=by
 intro a b h
 rcases h.eq_or_lt with rfl | hl
 · exact le_rfl
 · rw [f.left b]
   exact iInf₂_le a hl
lemma antitone_strict:Antitone f.strict:=
 fun _ _ h => iSup₂_mono' fun b hb => ⟨b,h.trans_lt hb,le_rfl⟩
lemma level_le_strict (h:a<b):f.level b≤f.strict a:=by
 exact le_iSup₂ (f:=fun c (_:c>a) => f.level c) b h
lemma strict_le_level (a):f.strict a≤f.level a:=
 iSup₂_le fun _ h => f.antitone (le_of_lt h)
lemma right (a):f.strict a = ⨆ b>a,f.strict b:=
 le_antisymm
  (iSup₂_mono' fun _ h =>
   let ⟨c,h₁,h₂⟩:=exists_between h
   ⟨c,h₁,f.level_le_strict h₂⟩)
  (iSup₂_le fun _ h => f.antitone_strict (le_of_lt h))
lemma level_eq_iInf_strict (a):f.level a = ⨅ b<a,f.strict b:=by
 refine le_antisymm (le_iInf₂ fun _ => f.level_le_strict) ?_
 rw [f.left a]
 exact iInf₂_mono fun _ _ => f.strict_le_level _
lemma exhaustive_strict : ⨆ a,f.strict a=⊤:=by
 apply top_unique
 rw [← f.exhaustive]
 exact iSup_mono' fun a =>
  let ⟨b,h⟩:=exists_lt a
  ⟨b,f.level_le_strict h⟩
lemma separates_strict : ⨅ a,f.strict a=⊥:=by
 apply bot_unique
 rw [← f.separates]
 exact iInf_mono f.strict_le_level
lemma level_mono' {f g:Score L} (h:f≤g) (hle:a≤b):
  f.level b≤g.level a:=(f.antitone hle).trans (h _)
lemma strict_mono {f g:Score L} (h:f≤g) (a):
  f.strict a≤g.strict a:=iSup₂_mono fun _ _ => h _
lemma strict_mono' {f g:Score L} (h:f≤g) (hle:a≤b):
  f.strict b≤g.strict a:=(f.antitone_strict hle).trans (strict_mono h _)
lemma le_iff_strict:f≤g ↔ ∀ a,f.strict a≤g.strict a:=by
 refine ⟨strict_mono,fun h a => ?_⟩
 rw [level_eq_iInf_strict,level_eq_iInf_strict]
 exact iInf₂_mono fun _ _ => h _
lemma le_iff_slack:f≤g ↔ ∀ a b,a<b → f.level b≤g.level a:=by
 refine ⟨fun h _ _ h' => level_mono' h h'.le,fun h b => ?_⟩
 rw [g.left]
 exact le_iInf₂ fun a => h a b
def ofAnti (u:ℝ → L) (hu:Antitone u)
  (h₁ : ⨆ a,u a=⊤) (h₂ : ⨅ a,u a=⊥):Score L where
 level a := ⨅ b<a,u b
 left a:=by
  apply le_antisymm
  · exact le_iInf₂ fun _ h => le_iInf₂ fun c hc => iInf₂_le (f:=fun d (_:d<a) => u d) c (hc.trans h)
  · refine iInf₂_mono' fun b hb => ?_
    obtain ⟨c,hc,hc'⟩:=exists_between hb
    exact ⟨c,hc',iInf₂_le b hc⟩
 exhaustive:=by
  apply top_unique
  rw [← h₁]
  exact iSup_mono fun a => le_iInf₂ fun b h => hu h.le
 separates:=by
  apply bot_unique
  rw [← h₂]
  exact iInf_mono' fun b =>
   let ⟨a,ha⟩:=exists_gt b
   ⟨a,iInf₂_le b ha⟩
lemma strict_ofAnti (u:ℝ → L) (hu h₁ h₂ a):
  (ofAnti u hu h₁ h₂).strict a = ⨆ b>a,u b:=by
 unfold strict ofAnti
 dsimp
 exact le_antisymm
  (iSup₂_mono' fun b hb =>
   let ⟨c,hc,hc'⟩:=exists_between hb
   ⟨c,hc,iInf₂_le c hc'⟩)
  (iSup₂_mono fun _ _ => le_iInf₂ fun _ h => hu h.le)
section Dual
open OrderDual
def op:Score Lᵒᵈ where
 level a:=toDual (f.strict (-a))
 left a:=by
  change f.strict (-a) = ⨆ b<a,f.strict (-b)
  rw [f.right]
  exact le_antisymm
   (iSup₂_mono' fun b hb => ⟨-b,neg_lt.mp hb,by rw [neg_neg]⟩)
   (iSup₂_mono' fun b hb => ⟨-b,neg_lt_neg hb,le_rfl⟩)
 exhaustive:=by
  change ⨅ a,f.strict (-a)=⊥
  rw [neg_surjective.iInf_comp,separates_strict]
 separates:=by
  change ⨆ a,f.strict (-a)=⊤
  rw [neg_surjective.iSup_comp,exhaustive_strict]
@[simp] theorem level_op (a):f.op.level a=toDual (f.strict (-a)):=rfl
@[simp] theorem strict_op (a):f.op.strict a=toDual (f.level (-a)):=by
 change (⨅ b>a,f.strict (-b))=f.level (-a)
 rw [level_eq_iInf_strict]
 exact le_antisymm
  (iInf₂_mono' fun b hb => ⟨-b,lt_neg.mp hb,by rw [neg_neg]⟩)
  (iInf₂_mono' fun b hb => ⟨-b,neg_lt_neg hb,le_rfl⟩)
@[simp] theorem op_op:f.op.op=f:=by
 apply ext
 intro a
 rw [level_op,strict_op,neg_neg]
 rfl
@[simp] theorem op_le_op:f.op≤g.op ↔ g≤f:=by
 rw [le_iff_strict g]
 change (∀ a,g.strict (-a)≤f.strict (-a)) ↔ _
 symm
 exact neg_surjective.forall
end Dual
def const (c:ℝ):Score L where
 level a:=if a≤c then ⊤ else ⊥
 left a:=by
  by_cases h:a≤c
  · rw [ite_eq_left h]
    exact top_unique (le_iInf₂ fun b hb => (ite_eq_left (hb.le.trans h)).ge) |>.symm
  rw [ite_eq_right h]
  obtain ⟨b,hb,hb'⟩:=exists_between (not_le.mp h)
  symm
  apply bot_unique
  exact iInf₂_le_of_le b hb' (ite_eq_right (not_le.mpr hb)).le
 exhaustive:=top_unique (le_iSup_of_le c (ite_eq_left le_rfl).ge)
 separates:=by
  obtain ⟨a,ha⟩:=exists_gt c
  exact bot_unique (iInf_le_of_le a (ite_eq_right (not_le.mpr ha)).le)
instance:Zero (Score L):=⟨const 0⟩
@[simp] theorem level_const (c a):
  (const c:Score L).level a=if a≤c then ⊤ else ⊥:=rfl
@[simp] theorem strict_const (c a):
  (const c:Score L).strict a=if a<c then ⊤ else ⊥:=by
 by_cases h:a<c
 · rw [ite_eq_left h]
   exact top_unique (le_iSup₂_of_le c h (ite_eq_left le_rfl).ge)
 · rw [ite_eq_right h]
   exact bot_unique (iSup₂_le fun b hb => (ite_eq_right (not_le.mpr
    ((not_lt.mp h).trans_lt hb))).le)
@[simp] theorem op_const (c):(const c:Score L).op=const (-c):=by
 apply Score.ext; intro a
 simp only [level_op,strict_const,level_const,show a ≤ -c ↔ ¬-a<c by
  rw [not_lt, ← neg_le_neg_iff,neg_neg],ite_not]
 split <;> rfl
lemma zero_eq:(0:Score L)=const 0:=rfl
@[simp] theorem level_zero (a):(0:Score L).level a=if a≤0 then ⊤ else ⊥:=rfl
@[simp] theorem strict_zero (a):(0:Score L).strict a=if a<0 then ⊤ else ⊥:=
 strict_const ..
@[simp] theorem op_zero:(0:Score L).op=0:=by rw [zero_eq,zero_eq,op_const,neg_zero]
lemma const_le_iff:const a≤f ↔ f.level a=⊤:=by
 constructor
 · intro h
   exact top_unique (by simpa using h a)
 · intro h b
   rw [level_const]
   split
   · exact le_trans h.ge (f.antitone ‹_›)
   · exact bot_le
lemma le_const_iff:f≤const a ↔ f.strict a=⊥:=by
 rw [← op_le_op,op_const,const_le_iff,level_op,neg_neg]; rfl
lemma const_mono:Monotone (const (L:=L)):=
 fun _ _ h => (const_le_iff _).mpr (ite_eq_left h)
def relabel (e:ℝ ≃o ℝ):Score L where
 level a:=f.level (e.symm a)
 left a:=by
  rw [f.left]
  exact le_antisymm
   (iInf₂_mono' fun b hb => ⟨_,e.symm.lt_iff_lt.mpr hb,le_rfl⟩)
   (iInf₂_mono' fun b hb => ⟨e b,e.lt_symm_apply.mp hb,by rw [e.symm_apply_apply]⟩)
 exhaustive:=(e.symm.surjective.iSup_comp _).trans f.exhaustive
 separates:=(e.symm.surjective.iInf_comp _).trans f.separates
@[simp] theorem level_relabel (e:ℝ ≃o ℝ) (a):
  (f.relabel e).level a=f.level (e.symm a):=rfl
@[simp] theorem strict_relabel (e:ℝ ≃o ℝ) (a):
  (f.relabel e).strict a=f.strict (e.symm a):=
 le_antisymm
  (iSup₂_mono' fun b hb => ⟨_,e.symm.lt_iff_lt.mpr hb,le_rfl⟩)
  (iSup₂_mono' fun b hb => ⟨e b,e.symm_apply_lt.mp hb,by simp⟩)
@[simp] theorem relabel_const (e:ℝ ≃o ℝ) (c):
  (const c:Score L).relabel e=const (e c):=
 ext fun _ => by simp only [level_relabel,level_const,e.symm_apply_le]
@[simp] theorem relabel_le_relabel (e:ℝ ≃o ℝ):f.relabel e≤g.relabel e ↔ f≤g:=by
 symm
 rw [le_def]
 exact e.symm.surjective.forall
def shift (c:ℝ):=f.relabel (OrderIso.addRight c)
def scale (c:ℝ):Score L:=if h:0<c then f.relabel (OrderIso.mulRight₀ c h) else 0
@[simp] theorem level_shift (c a):(f.shift c).level a=f.level (a-c):=rfl
@[simp] theorem strict_shift (c a):(f.shift c).strict a=f.strict (a-c):=
 strict_relabel f (OrderIso.addRight c) a
lemma scale_of_nonpos (h:a≤0):f.scale a=0:=dite_eq_right (not_lt.mpr h)
lemma level_scale (h:0<a) (t):(f.scale a).level t=f.level (t/a):=by
 rw [scale,dite_eq_left h,level_relabel,div_eq_mul_inv]
 rfl
lemma strict_scale (h:0<a) (t):(f.scale a).strict t=f.strict (t/a):=by
 rw [scale,dite_eq_left h,strict_relabel,div_eq_mul_inv]
 rfl
def Bounded:Prop := ∃ a b,const a≤f∧f≤const b
@[simp] theorem shift_const (c d):(const d:Score L).shift c=const (d+c):=
 relabel_const (OrderIso.addRight c) d
@[simp] theorem zero_shift (c):(0:Score L).shift c=const c:=by simp [zero_eq]
@[simp] theorem shift_zero:f.shift 0=f:=ext fun _ => by rw [level_shift,sub_zero]
@[simp] theorem shift_le_shift (c):f.shift c≤g.shift c ↔ f≤g:=relabel_le_relabel ..
lemma scale_const (h:0≤a) (d):(const d:Score L).scale a=const (a*d):=by
 rcases h.eq_or_lt with rfl | h'
 · rw [scale_of_nonpos _ le_rfl,zero_eq,zero_mul]
 · rw [scale,dite_eq_left h',relabel_const,mul_comm]
   rfl
lemma scale_le_scale (h:0<a):f.scale a≤g.scale a ↔ f≤g:=by
 simp only [scale,dite_eq_left h,relabel_le_relabel]
lemma scale_mono {f g:Score L} (c) (h:f≤g):f.scale c≤g.scale c:=by
 rcases le_or_gt c 0 with h'|h'
 · rw [scale_of_nonpos _ h',scale_of_nonpos _ h']
 · exact (scale_le_scale _ _ h').mpr h
lemma shift_mono {f g:Score L} (h:f≤g) (hab:a≤b):
  f.shift a≤g.shift b:=
 fun _ => by rw [level_shift,level_shift]; exact level_mono' h (sub_le_sub_left hab _)
@[simp] theorem scale_zero:f.scale 0=0:=scale_of_nonpos _ le_rfl
@[simp] theorem scale_one:f.scale 1=f:=
 ext fun _ => by rw [level_scale _ zero_lt_one,div_one]
@[simp] theorem zero_scale (a):(0:Score L).scale a=0:=by
 rcases le_total a 0 with h|h
 · exact scale_of_nonpos _ h
 · rw [zero_eq,scale_const h,mul_zero]
@[simp] theorem op_shift (c):(f.shift c).op=f.op.shift (-c):=by
 exact ext fun a => by simp [sub_eq_add_neg,add_comm]
@[simp] theorem op_scale (c):(f.scale c).op=f.op.scale c:=by
 rcases le_or_gt c 0 with h|h
 · rw [scale_of_nonpos _ h,op_zero,scale_of_nonpos _ h]
 · exact ext fun a => by rw [level_op,strict_scale _ h,level_scale _ h,level_op,neg_div]
namespace Bounded
variable {f g}
@[simp] theorem const (c):Bounded (Score.const c:Score L):=
 ⟨c,c,le_rfl,le_rfl⟩
@[simp] theorem zero:Bounded (0:Score L):=const _
lemma relabel (hf:f.Bounded) (e:ℝ ≃o ℝ):(f.relabel e).Bounded:=by
 obtain ⟨a,b,h₁,h₂⟩:=hf
 exact ⟨e a,e b,by simp only [← relabel_const,relabel_le_relabel]; exact ⟨h₁,h₂⟩⟩
lemma shift (hf:f.Bounded) (c):(f.shift c).Bounded:=hf.relabel _
lemma scale (hf:f.Bounded) (c):(f.scale c).Bounded:=by
 unfold Score.scale
 split
 · exact hf.relabel _
 · exact zero
lemma op (hf:f.Bounded):f.op.Bounded:=by
 obtain ⟨a,b,h₁,h₂⟩:=hf
 refine ⟨-b,-a,?_,?_⟩
 · rwa [← op_const,op_le_op]
 · rwa [← op_const,op_le_op]
end Bounded
end Score
end CurveBSD.BSD.P2
section
open Filter hiding map_iSup map_bot map_top
namespace CurveBSD
open Set Topology
open Filter hiding map_iSup map_bot map_top
namespace BSD.P2.Score
open SharedCat
variable {L K:Type*} [CompleteLattice L] [CompleteLattice K]
variable (f g:Score L)
section Limits
variable [MetricSpace L] [LengthLattice L] [CompleteSpace L]
lemma tendsto_level_atTop:Tendsto f.level atTop (𝓝 ⊥):=by
 rw [← f.separates]
 exact tendsto_atTop_iInf f.antitone
lemma tendsto_level_atBot:Tendsto f.level atBot (𝓝 ⊤):=by
 rw [← f.exhaustive]
 exact tendsto_atBot_iSup f.antitone
lemma tendsto_nhdsLT_of_antitone {u:ℝ → L} (hu:Antitone u) (a:ℝ):
  Tendsto u (𝓝[<] a) (𝓝 (⨅ b<a,u b)):=by
 rw [← map_coe_Iio_atTop a,tendsto_map'_iff]
 have h:Antitone (fun b:Iio a => u b):=fun _ _ h => hu h
 simpa only [iInf_subtype] using! tendsto_atTop_iInf h
lemma tendsto_nhdsGT_of_antitone {u:ℝ → L} (hu:Antitone u) (a:ℝ):
  Tendsto u (𝓝[>] a) (𝓝 (⨆ b>a,u b)):=by
 rw [← map_coe_Ioi_atBot a,tendsto_map'_iff]
 have h:Antitone (fun b:Ioi a => u b):=fun _ _ h => hu h
 simpa only [iSup_subtype] using! tendsto_atBot_iSup h
lemma tendsto_level_left (a):Tendsto f.level (𝓝[<] a) (𝓝 (f.level a)):=by
 rw [f.left a]
 exact tendsto_nhdsLT_of_antitone f.antitone a
lemma tendsto_level_right (a):Tendsto f.level (𝓝[>] a) (𝓝 (f.strict a)):=
 tendsto_nhdsGT_of_antitone f.antitone a
lemma tendsto_strict_left (a):Tendsto f.strict (𝓝[<] a) (𝓝 (f.level a)):=by
 rw [level_eq_iInf_strict]
 exact tendsto_nhdsLT_of_antitone f.antitone_strict a
lemma tendsto_strict_right (a):Tendsto f.strict (𝓝[>] a) (𝓝 (f.strict a)):=by
 rw [f.right a]
 exact tendsto_nhdsGT_of_antitone f.antitone_strict a
end Limits
structure Valid (u:ℝ → L):Prop where
 left (a):u a = ⨅ b<a,u b
 exhaustive : ⨆ a,u a=⊤
 separates : ⨅ a,u a=⊥
def ofValid (u:ℝ → L) (h:Valid u):Score L:=
 ⟨u,h.left,h.exhaustive,h.separates⟩
lemma valid_of_limits [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {u:ℝ → L} (hu:Antitone u) (hl : ∀ a,Tendsto u (𝓝[<] a) (𝓝 (u a)))
  (he:Tendsto u atBot (𝓝 ⊤)) (hs:Tendsto u atTop (𝓝 ⊥)):Valid u where
 left a:=tendsto_nhds_unique (hl a) (tendsto_nhdsLT_of_antitone hu a)
 exhaustive:=tendsto_nhds_unique (tendsto_atBot_iSup hu) he
 separates:=tendsto_nhds_unique (tendsto_atTop_iInf hu) hs
class HasGap (L:Type*) [CompleteLattice L]:Prop where
 get' : ∃ (_:MetricSpace L) (_:LengthLattice L),CompleteSpace L
lemma gap (L:Type*) [CompleteLattice L] [HasGap L]:
  ∃ (_:MetricSpace L) (_:LengthLattice L),CompleteSpace L:=HasGap.get'
instance (priority:=100) [MetricSpace L] [LengthLattice L] [CompleteSpace L]:HasGap L:=
 ⟨inferInstance,inferInstance,inferInstance⟩
instance [HasGap L]:HasGap Lᵒᵈ:=by
 obtain ⟨_,_,_⟩:=gap L
 infer_instance
instance [HasGap L] (x:L):HasGap (Iic x):=by
 obtain ⟨_,_,_⟩:=gap L
 infer_instance
instance [HasGap L] (x y:L) [Fact (x≤y)]:HasGap (Icc x y):=by
 obtain ⟨_,_,_⟩:=gap L
 infer_instance
structure IsMap (φ:L → K):Prop where
 mono:Monotone φ
 bot:φ ⊥=⊥
 top:φ ⊤=⊤
 valid (f:Score L):Valid (fun a => φ (f.level a))
 strict (f:Score L) (a:ℝ):φ (f.strict a) = ⨆ b>a,φ (f.level b)
def map (φ:L → K) (h:IsMap φ):Score K:=ofValid _ (h.valid f)
@[simp] theorem level_map (φ:L → K) (h:IsMap φ) (a):
  (f.map φ h).level a=φ (f.level a):=rfl
@[simp] theorem strict_map (φ:L → K) (h:IsMap φ) (a):
  (f.map φ h).strict a=φ (f.strict a):=(h.strict f a).symm
lemma IsMap.of_continuous
  [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  [MetricSpace K] [LengthLattice K] [CompleteSpace K]
  {φ:L → K} (hm:Monotone φ) (hc:Continuous φ)
  (hb:φ ⊥=⊥) (ht:φ ⊤=⊤):IsMap φ where
 mono:=hm
 bot:=hb
 top:=ht
 valid f:=valid_of_limits (hm.comp_antitone f.antitone)
  (fun a => (hc.tendsto _).comp (f.tendsto_level_left a))
  (ht ▸ (hc.tendsto _).comp f.tendsto_level_atBot)
  (hb ▸ (hc.tendsto _).comp f.tendsto_level_atTop)
 strict f a:=tendsto_nhds_unique ((hc.tendsto _).comp (f.tendsto_level_right a))
  (tendsto_nhdsGT_of_antitone (hm.comp_antitone f.antitone) a)
lemma IsMap.of_completeLatticeHom {F:Type*} [FunLike F L K]
  [CompleteLatticeHomClass F L K] (φ:F):IsMap φ where
 mono:=OrderHomClass.monotone φ
 bot:=map_bot φ
 top:=map_top φ
 valid f:={
  left:=by
   intro a
   rw [f.left,map_iInf]
   simp_rw [map_iInf]
  exhaustive:=by rw [← map_iSup,exhaustive,map_top]
  separates:=by rw [← map_iInf,separates,map_bot]
 }
 strict f a:=by simp only [Score.strict,map_iSup]
lemma IsMap.of_orderIso (φ:L ≃o K):IsMap φ:=
 of_completeLatticeHom φ
section
variable (φ:L → K) (h:IsMap φ)
lemma map_mono {f g:Score L} (hfg:f≤g):
  f.map φ h≤g.map φ h:=fun _ => h.mono (hfg _)
@[simp] theorem map_const (c):(const c).map φ h=const c:=
 ext fun _ => by
  rw [level_map,level_const,level_const]
  split
  · exact h.top
  · exact h.bot
@[simp] theorem map_zero:(0:Score L).map φ h=0:=map_const ..
@[simp] theorem map_relabel (e):(f.relabel e).map φ h=(f.map φ h).relabel e:=rfl
@[simp] theorem map_shift (c):(f.shift c).map φ h=(f.map φ h).shift c:=rfl
@[simp] theorem map_scale (c):(f.scale c).map φ h=(f.map φ h).scale c:=by
 unfold scale
 split
 · rfl
 · exact map_zero ..
lemma Bounded.map {f:Score L} (hf:f.Bounded) {φ:L → K} (h:IsMap φ):
  (f.map φ h).Bounded:=
 let ⟨a,b,ha,hb⟩:=hf
 ⟨a,b,by simpa using map_mono φ h ha,by simpa using map_mono φ h hb⟩
end
def restrictMap (x u:L):Iic x:=⟨u⊓x,inf_le_right⟩
@[simp] theorem coe_restrictMap (x u:L):(restrictMap x u:L)=u⊓x:=rfl
lemma isMap_restrict [HasGap L] (x:L):IsMap (restrictMap x):=by
 obtain ⟨_,_,_⟩:=gap L
 refine IsMap.of_continuous ?_ ?_ (Subtype.ext ?_) (Subtype.ext ?_)
 · intro u v h; change u⊓x≤v⊓x; gcongr
 · exact (continuous_id'.inf continuous_const).subtype_mk _
 · exact bot_inf_eq _
 · exact top_inf_eq _
def restrict [HasGap L] (x:L):Score (Iic x):=f.map _ (isMap_restrict x)
@[simp] theorem level_restrict [HasGap L] (x a):
  (f.restrict x).level a=restrictMap x (f.level a):=rfl
@[simp] theorem strict_restrict [HasGap L] (x a):
  (f.restrict x).strict a=restrictMap x (f.strict a):=strict_map ..
section Grade
variable (x y:L) [Fact (x≤y)]
def gradeMap (u:L):Icc x y:=
 ⟨(u⊓y)⊔x,le_sup_right,sup_le inf_le_right Fact.out⟩
@[simp] theorem coe_gradeMap (u):(gradeMap x y u:L)=(u⊓y)⊔x:=rfl
variable [HasGap L]
lemma isMap_grade:IsMap (gradeMap x y):=by
 obtain ⟨_,_,_⟩:=gap L
 have hxy:x≤y:=Fact.out
 refine IsMap.of_continuous ?_ ?_ (Subtype.ext ?_) (Subtype.ext ?_)
 · intro u v h; change u⊓y⊔x≤v⊓y⊔x; gcongr
 · exact ((continuous_id'.inf continuous_const).sup continuous_const).subtype_mk _
 · simp
 · simp [hxy]
def grade:Score (Icc x y):=f.map _ (isMap_grade x y)
@[simp] theorem level_grade (a):(f.grade x y).level a=gradeMap x y (f.level a):=rfl
@[simp] theorem strict_grade (a):(f.grade x y).strict a=gradeMap x y (f.strict a):=
 strict_map ..
end Grade
variable [HasGap L]
instance:Min (Score L):=⟨fun f g => ofValid (fun a => f.level a⊓g.level a) (by
 obtain ⟨_,_,_⟩:=gap L
 apply valid_of_limits
 · exact fun _ _ h => inf_le_inf (f.antitone h) (g.antitone h)
 · exact fun a => (f.tendsto_level_left a).inf_nhds (g.tendsto_level_left a)
 · simpa using f.tendsto_level_atBot.inf_nhds g.tendsto_level_atBot
 · simpa using f.tendsto_level_atTop.inf_nhds g.tendsto_level_atTop)⟩
instance:Max (Score L):=⟨fun f g => ofValid (fun a => f.level a⊔g.level a) (by
 obtain ⟨_,_,_⟩:=gap L
 apply valid_of_limits
 · exact fun _ _ h => sup_le_sup (f.antitone h) (g.antitone h)
 · exact fun a => (f.tendsto_level_left a).sup_nhds (g.tendsto_level_left a)
 · simpa using f.tendsto_level_atBot.sup_nhds g.tendsto_level_atBot
 · simpa using f.tendsto_level_atTop.sup_nhds g.tendsto_level_atTop)⟩
instance:Lattice (Score L):=
 level_injective.lattice level Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] theorem level_inf (a):(f⊓g).level a=f.level a⊓g.level a:=rfl
@[simp] theorem level_sup (a):(f⊔g).level a=f.level a⊔g.level a:=rfl
@[simp] theorem strict_inf (a):(f⊓g).strict a=f.strict a⊓g.strict a:=by
 obtain ⟨_,_,_⟩:=gap L
 exact tendsto_nhds_unique ((f⊓g).tendsto_level_right a)
  ((f.tendsto_level_right a).inf_nhds (g.tendsto_level_right a))
@[simp] theorem strict_sup (a):(f⊔g).strict a=f.strict a⊔g.strict a:=by
 obtain ⟨_,_,_⟩:=gap L
 exact tendsto_nhds_unique ((f⊔g).tendsto_level_right a)
  ((f.tendsto_level_right a).sup_nhds (g.tendsto_level_right a))
@[simp] theorem op_inf:(f⊓g).op=f.op⊔g.op:=
 ext fun _ => by rw [level_op,strict_inf]; rfl
@[simp] theorem op_sup:(f⊔g).op=f.op⊓g.op:=
 ext fun _ => by rw [level_op,strict_sup]; rfl
@[simp] theorem shift_inf (c):(f⊓g).shift c=f.shift c⊓g.shift c:=rfl
@[simp] theorem shift_sup (c):(f⊔g).shift c=f.shift c⊔g.shift c:=rfl
@[simp] theorem scale_inf (c):(f⊓g).scale c=f.scale c⊓g.scale c:=by
 unfold scale
 split
 · rfl
 · rw [inf_idem]
@[simp] theorem scale_sup (c):(f⊔g).scale c=f.scale c⊔g.scale c:=by
 unfold scale
 split
 · rfl
 · rw [sup_idem]
variable {f g}
lemma Bounded.inf (hf:f.Bounded) (hg:g.Bounded):(f⊓g).Bounded:=
 let ⟨a,b,ha,hb⟩:=hf
 let ⟨c,_,hc,_⟩:=hg
 ⟨min a c,b,le_inf ((const_mono (min_le_left ..)).trans ha)
  ((const_mono (min_le_right ..)).trans hc),inf_le_left.trans hb⟩
lemma Bounded.sup (hf:f.Bounded) (hg:g.Bounded):(f⊔g).Bounded:=
 let ⟨a,b,ha,hb⟩:=hf
 let ⟨_,d,_,hd⟩:=hg
 ⟨a,max b d,ha.trans le_sup_left,sup_le (hb.trans (const_mono (le_max_left ..)))
  (hd.trans (const_mono (le_max_right ..)))⟩
end BSD.P2.Score
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Set Filter Topology
namespace BSD.P2.Score
open SharedCat
variable {L:Type*} [CompleteLattice L]
variable (f g:Score L)
def sumCut (t:ℝ) := ⨅ a, ⨅ b, ⨅ (_:a+b<t),f.level a⊔g.level b
variable {f g} {x:L} {t a b:ℝ}
theorem le_sumCut_iff : x ≤ sumCut f g t ↔
  ∀ a b,a+b<t → x≤f.level a⊔g.level b:=by
 simp [sumCut]
lemma inf_le_sumCut (hs:t≤a+b):
  f.level a ⊓ g.level b ≤ sumCut f g t := by
 rw [le_sumCut_iff]
 intro c d h
 rcases le_total c a with ha|ha
 · exact inf_le_left.trans ((f.antitone ha).trans le_sup_left)
 · exact inf_le_right.trans ((g.antitone (by linarith)).trans le_sup_right)
lemma sumCut_le_sup (hs:a+b<t):sumCut f g t≤f.level a⊔g.level b:=
 le_sumCut_iff.mp le_rfl _ _ hs
variable [HasGap L]
instance:Add (Score L):=⟨fun f g => {
 level:=sumCut f g
 left t:=by
  refine le_antisymm (le_iInf₂ fun s h => le_sumCut_iff.mpr
   fun a b hab => sumCut_le_sup (hab.trans h)) (le_sumCut_iff.mpr ?_)
  intro a b h
  obtain ⟨s,h₁,h₂⟩:=exists_between h
  exact iInf₂_le_of_le s h₂ (sumCut_le_sup h₁)
 exhaustive:=by
  apply top_unique
  rw [← (f⊓g).exhaustive]
  exact iSup_mono' fun _ => ⟨_,inf_le_sumCut le_rfl⟩
 separates:=by
  apply bot_unique
  rw [← (f⊔g).separates]
  exact iInf_mono' fun a => ⟨a+a+1,sumCut_le_sup (by linarith)⟩
}⟩
lemma le_level_add_iff:x≤(f+g).level t ↔
  ∀ a b,a+b<t → x≤f.level a⊔g.level b:=le_sumCut_iff
lemma level_add (f g:Score L) (t):
  (f+g).level t = ⨅ a, ⨅ b, ⨅ (_:a+b<t),f.level a⊔g.level b:=rfl
lemma inf_le_level_add (hs:t≤a+b):
  f.level a⊓g.level b≤(f+g).level t:=inf_le_sumCut hs
lemma level_add_le_sup (hs:a+b≤t):
  (f+g).level t≤f.level a⊔g.level b:=by
 obtain ⟨_,_,_⟩:=gap L
 have ha:Tendsto (fun r => f.level r⊔g.level b) (𝓝[<] a)
   (𝓝 (f.level a⊔g.level b)):=
  (f.tendsto_level_left a).sup_nhds tendsto_const_nhds
 refine ge_of_tendsto ha ?_
 filter_upwards [self_mem_nhdsWithin] with r (hr:r<a)
 exact sumCut_le_sup (by linarith)
lemma inf_le_strict_add (hs:t<a+b):
  f.level a⊓g.level b≤(f+g).strict t:=
 (inf_le_level_add le_rfl).trans ((f+g).level_le_strict hs)
omit [HasGap L] in
lemma staircase_step [IsModularLattice L]
  (y u v u' v':L) (hu:u'≤u) (hv:v≤v') (hc:u⊓v'≤y):
  (u'⊔v')⊓(u⊔y⊓v)≤u'⊔y⊓v':=by
 rw [sup_inf_assoc_of_le _ (hu.trans le_sup_left)]
 refine sup_le_sup le_rfl (le_inf ?_ inf_le_left)
 rw [← inf_sup_assoc_of_le _ (inf_le_right.trans hv),inf_comm v' u]
 exact sup_le hc inf_le_left
lemma strict_add_le_iff:(f+g).strict t≤x ↔
  ∀ a b,t<a+b → f.level a⊓g.level b≤x:=by
 refine ⟨fun h _ _ hab => (inf_le_strict_add hab).trans h,fun h => ?_⟩
 obtain ⟨_,_,_⟩:=gap L
 refine iSup₂_le fun r hr => ?_
 change (f+g).level r≤x
 let δ:=(r-t)/2
 have hδ:0<δ:=half_pos (sub_pos.mpr hr)
 suffices h' : ∀ d,(f+g).level r⊓f.level d≤x by
  have lim:=(tendsto_const_nhds (x:=(f+g).level r)).inf_nhds f.tendsto_level_atBot
  simpa only [inf_top_eq] using le_of_tendsto lim (Eventually.of_forall h')
 intro d
 let Y:=(f+g).level r⊓f.level d
 let a (n:ℕ):=d+n•δ
 let b (n:ℕ):=r-a n
 have chain (n:ℕ):Y≤f.level (a n)⊔x⊓g.level (b n):=by
  induction n with
  | zero => simpa [a] using show Y≤f.level d⊔x⊓g.level (b 0) from
     inf_le_right.trans le_sup_left
  | succ n ih =>
    have he:a (n+1)=a n+δ:=by unfold a; rw [succ_nsmul,add_assoc]
    have ha:a n≤a (n+1):=he.symm ▸ le_add_of_nonneg_right hδ.le
    have hb:b (n+1)≤b n:=sub_le_sub_left ha _
    have hslack:t<a n+b (n+1):=by
     dsimp only [b]; rw [he]; dsimp only [δ]; linarith
    have hs:Y≤f.level (a (n+1))⊔g.level (b (n+1)):=
     inf_le_left.trans (level_add_le_sup (by dsimp only [b]; linarith))
    exact (le_inf hs ih).trans (staircase_step x _ _ _ _
     (f.antitone ha) (g.antitone hb) (h _ _ hslack))
 have hall (s:ℝ):Y≤f.level s⊔x:=by
  obtain ⟨n,hn⟩:=exists_lt_nsmul hδ (s-d)
  have ha:s≤a n:=by dsimp only [a]; linarith
  exact (chain n).trans (sup_le_sup (f.antitone ha) inf_le_left)
 have lim:=f.tendsto_level_atTop.sup_nhds (tendsto_const_nhds (x:=x))
 simpa only [bot_sup_eq] using ge_of_tendsto lim (Eventually.of_forall hall)
lemma strict_add (f g:Score L) (t):
  (f+g).strict t = ⨆ a, ⨆ b, ⨆ (_:t<a+b),f.level a⊓g.level b:=
 eq_of_forall_ge_iff (by simp [strict_add_le_iff])
variable {k:Score L}
lemma le_add_iff:k≤f+g ↔
  ∀ a b t,a+b<t → k.level t≤f.level a⊔g.level b:=
 ⟨fun h _ _ t => le_level_add_iff.mp (h t) _ _,
  fun h t => le_level_add_iff.mpr fun _ _ => h _ _ t⟩
lemma add_le_iff:f+g≤k ↔
  ∀ a b t,t<a+b → f.level a⊓g.level b≤k.level t:=by
 refine ⟨fun h a b t ht => (inf_le_level_add ht.le).trans (h t),fun h => ?_⟩
 rw [le_iff_slack]
 intro t s hs
 exact ((f+g).level_le_strict hs).trans (strict_add_le_iff.mpr fun _ _ => h _ _ t)
lemma add_le_iff':f+g≤k ↔ ∀ a b,f.level a⊓g.level b≤k.level (a+b):=
 ⟨fun h _ _ => (inf_le_level_add le_rfl).trans (h _),
  fun h => add_le_iff.mpr (fun _ _ _ ht => (h _ _).trans (k.antitone ht.le))⟩
lemma le_add_iff':k≤f+g ↔ ∀ a b,k.level (a+b)≤f.level a⊔g.level b:=
 ⟨fun h _ _ => (h _).trans (level_add_le_sup le_rfl),
  fun h => le_add_iff.mpr (fun _ _ _ ht => (k.antitone ht.le).trans (h _ _))⟩
lemma add_eq_iff:f+g=k ↔
  ∀ a b t,(t<a+b → f.level a⊓g.level b≤k.level t) ∧
   (a+b<t → k.level t≤f.level a⊔g.level b):=by
 simp only [forall_and, ← add_le_iff, ← le_add_iff,le_antisymm_iff]
lemma add_eq_iff':f+g=k ↔
  ∀ a b,f.level a⊓g.level b≤k.level (a+b) ∧
   k.level (a+b)≤f.level a⊔g.level b:=by
 simp only [forall_and, ← add_le_iff', ← le_add_iff',le_antisymm_iff]
lemma add_mono {f' g':Score L} (h:f≤f') (h':g≤g'):
  f+g≤f'+g':= add_le_iff'.mpr fun _ _ => (inf_le_inf (h _) (h' _)).trans (inf_le_level_add le_rfl)

lemma strict_add_le_sup (hs:a+b≤t):
  (f+g).strict t≤f.strict a⊔g.strict b:=by
 rw [strict_add_le_iff]
 intro c d h
 rcases lt_or_ge a c with ha|ha
 · exact inf_le_left.trans ((f.level_le_strict ha).trans le_sup_left)
 · exact inf_le_right.trans ((g.level_le_strict (by linarith)).trans le_sup_right)
lemma inf_strict_left_le (hs:t≤a+b):
  f.strict a⊓g.level b≤(f+g).strict t:=by
 obtain ⟨_,_,_⟩:=gap L
 refine le_of_tendsto ((f.tendsto_level_right a).inf_nhds tendsto_const_nhds) ?_
 filter_upwards [self_mem_nhdsWithin] with c (hc:a<c)
 exact inf_le_strict_add (by linarith)
variable (f g)
@[simp] theorem op_add:(f+g).op=f.op+g.op:=by
 symm
 rw [add_eq_iff']
 rintro c d
 simp only [level_op,neg_add]
 exact ⟨strict_add_le_sup le_rfl,
  (inf_le_inf le_rfl (g.strict_le_level _)).trans (inf_strict_left_le le_rfl)⟩
lemma add_comm_score:f+g=g+f:=by
 rw [add_eq_iff']
 intro a b
 rw [add_comm a,inf_comm,sup_comm]
 exact ⟨inf_le_level_add le_rfl,level_add_le_sup le_rfl⟩
@[simp] theorem add_const (c):f+const c=f.shift c:=by
 rw [add_eq_iff']
 intro a b
 rw [level_shift,level_const]
 split
 · rw [inf_top_eq,sup_top_eq]
   exact ⟨f.antitone (by linarith),le_top⟩
 · rw [inf_bot_eq,sup_bot_eq]
   exact ⟨bot_le,f.antitone (by linarith)⟩
lemma const_add (c):const c+f=f.shift c:=by rw [add_comm_score,add_const]
instance:AddZeroClass (Score L) :=
 { add_zero f:=by rw [zero_eq,add_const,shift_zero]
 , zero_add f:=by rw [zero_eq,const_add,shift_zero] }
instance:AddCommMagma (Score L) where add_comm f g:=add_comm_score f g
instance:AddLeftMono (Score L):=⟨fun _ _ _ h => add_mono le_rfl h⟩
instance:AddRightMono (Score L):=⟨fun _ _ _ h => add_mono h le_rfl⟩
@[simp] theorem const_add_const (a b):(const a:Score L)+const b=const (a+b):=by
 rw [add_const,shift_const]
lemma Bounded.add {f g:Score L} (hf:f.Bounded) (hg:g.Bounded):(f+g).Bounded:=by
 obtain ⟨a,b,ha,hb⟩:=hf
 obtain ⟨c,d,hc,hd⟩:=hg
 exact ⟨a+c,b+d,by simpa using add_mono ha hc,by simpa using add_mono hb hd⟩
lemma add_shift_shift (c d):f.shift c+g.shift d=(f+g).shift (c+d):=by
 rw [add_eq_iff']
 intro a b
 simp only [level_shift]
 exact ⟨inf_le_level_add (by linarith),level_add_le_sup (by linarith)⟩
lemma shift_add (c):f.shift c+g=(f+g).shift c:=by
 simpa using add_shift_shift f g c 0
@[simp] theorem scale_add (c):(f+g).scale c=f.scale c+g.scale c:=by
 rcases le_or_gt c 0 with h | h
 · simp [scale_of_nonpos _ h]
 symm
 rw [add_eq_iff']
 intro a b
 simp only [level_scale _ h,add_div]
 exact ⟨inf_le_level_add le_rfl,level_add_le_sup le_rfl⟩
section map
variable {K:Type*} [CompleteLattice K] [HasGap K] (φ:L → K) (h:IsMap φ)
lemma map_add_ge (hi : ∀ x y,φ (x⊓y)=φ x⊓φ y):
  f.map φ h+g.map φ h≤(f+g).map φ h:=by
 rw [add_le_iff']
 intro a b
 rw [level_map,level_map,level_map, ← hi]
 exact h.mono (inf_le_level_add le_rfl)
lemma map_add_le (hs : ∀ x y,φ (x⊔y)=φ x⊔φ y):
  (f+g).map φ h≤f.map φ h+g.map φ h:=by
 rw [le_add_iff']
 intro a b
 rw [level_map,level_map,level_map, ← hs]
 exact h.mono (level_add_le_sup le_rfl)
lemma map_add_of (hi : ∀ x y,φ (x⊓y)=φ x⊓φ y)
  (hs : ∀ x y,φ (x⊔y)=φ x⊔φ y):
  (f+g).map φ h=f.map φ h+g.map φ h:=
 le_antisymm (map_add_le f g φ h hs) (map_add_ge f g φ h hi)
lemma map_inf_of (hi : ∀ x y,φ (x⊓y)=φ x⊓φ y):
  (f⊓g).map φ h=f.map φ h⊓g.map φ h:=
 ext fun _ => hi _ _
lemma map_sup_of (hs : ∀ x y,φ (x⊔y)=φ x⊔φ y):
  (f⊔g).map φ h=f.map φ h⊔g.map φ h:=
 ext fun _ => hs _ _
end map
end BSD.P2.Score
end CurveBSD
end
namespace CurveBSD.BSD.P2
inductive Term (ι:Type*) where
 | atom (i:ι)
 | const (c:ℝ)
 | shift (e:Term ι) (c:ℝ)
 | scale (e:Term ι) (c:ℝ)
 | inf (e e':Term ι)
 | add (e e':Term ι)
namespace Term
variable {ι κ τ:Type*}
@[simp]
def bind:Term ι → (ι → Term κ) → Term κ
 | atom i,v => v i
 | const c,_ => const c
 | shift e c,v => shift (bind e v) c
 | scale e c,v => scale (bind e v) c
 | inf e f,v => inf (bind e v) (bind f v)
 | add e f,v => add (bind e v) (bind f v)
def rename (e:Term ι) (v:ι → κ):=e.bind (atom∘v)
@[simp]
def dual:Term ι → Term ι
 | atom i => atom i
 | const c => const (-c)
 | shift e c => shift e.dual (-c)
 | scale e c => scale e.dual c
 | inf e f => inf e.dual f.dual
 | add e f => add e.dual f.dual
@[simp] theorem dual_dual (e:Term ι):e.dual.dual=e:=by
 induction e <;> simp [*]
@[simp] theorem bind_atom (e:Term ι):e.bind atom=e:=by
 induction e <;> simp [*]
open Classical in
def vars:Term ι → Finset ι
 | atom i => {i}
 | const _ => ∅
 | shift e _ => e.vars
 | scale e _ => e.vars
 | inf e f => e.vars∪f.vars
 | add e f => e.vars∪f.vars
variable (i:ι) (c:ℝ) (e f:Term ι)
@[simp] theorem vars_atom:(atom i).vars={i}:=rfl
@[simp] theorem vars_const:(const c:Term ι).vars = ∅ := rfl
@[simp] theorem vars_shift:(e.shift c).vars=e.vars:=rfl
@[simp] theorem vars_scale:(e.scale c).vars=e.vars:=rfl
@[simp] theorem mem_vars_inf:i∈(e.inf f).vars ↔ i∈e.vars∨i∈f.vars:=by
 simp [vars]
@[simp] theorem mem_vars_add:i∈(e.add f).vars ↔ i∈e.vars∨i∈f.vars:=by
 simp [vars]
lemma vars_inf [DecidableEq ι]:(e.inf f).vars=e.vars∪f.vars:=by ext; simp
lemma vars_add [DecidableEq ι]:(e.add f).vars=e.vars∪f.vars:=by ext; simp
@[simp] theorem vars_dual:e.dual.vars=e.vars:=by
 classical
 induction e <;> simp [*, vars_inf,vars_add]
lemma vars_bind [DecidableEq κ] (v:ι → Term κ):
  (e.bind v).vars=e.vars.biUnion (fun j => (v j).vars):=by
 classical
 induction e <;> simp [*, vars_inf,vars_add,Finset.union_biUnion]
lemma mem_vars_bind (v:ι → Term κ) (j):
  j∈(e.bind v).vars ↔ ∃ i∈e.vars,j∈(v i).vars:=by
 classical
 simp [vars_bind]
lemma mem_vars_rename (v:ι → κ) (j):
  j∈(e.rename v).vars ↔ ∃ i∈e.vars,v i=j:=by
 simp [rename,mem_vars_bind,eq_comm]
open Score
variable {L:Type*} [CompleteLattice L] [HasGap L]
@[simp]
def eval:Term ι → (ι → Score L) → Score L
 | atom i,v => v i
 | const c,_ => Score.const c
 | shift e c,v => (eval e v).shift c
 | scale e c,v => (eval e v).scale c
 | inf e f,v => eval e v⊓eval f v
 | add e f,v => eval e v+eval f v
@[simp]
def evalSup:Term ι → (ι → Score L) → Score L
 | atom i,v => v i
 | const c,_ => Score.const c
 | shift e c,v => (evalSup e v).shift c
 | scale e c,v => (evalSup e v).scale c
 | inf e f,v => evalSup e v⊔evalSup f v
 | add e f,v => evalSup e v+evalSup f v
variable (v:ι → Score L)
@[simp] theorem eval_bind (s:ι → Term κ) (w:κ → Score L):
  (e.bind s).eval w=e.eval (fun i => (s i).eval w):=by
 induction e <;> simp [*]
@[simp] theorem eval_rename (s:ι → κ) (w:κ → Score L):
  (e.rename s).eval w=e.eval (fun i => w (s i)):=by
 simp [rename]
lemma eval_monoOn {v w:ι → Score L} (h : ∀ i∈e.vars,v i≤w i):
  e.eval v≤e.eval w:=by
 induction e with
 | atom i => exact h i (by simp)
 | const => exact le_rfl
 | shift _ _ ih => exact shift_mono (ih h) le_rfl
 | scale _ _ ih => exact scale_mono _ (ih h)
 | inf _ _ ih ik =>
   exact inf_le_inf (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))
 | add _ _ ih ik =>
   exact add_mono (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))
lemma eval_mono:Monotone (e.eval (L:=L)):=
 fun _ _ h => e.eval_monoOn fun i _ => h i
lemma eval_congr {v w:ι → Score L} (h : ∀ i∈e.vars,v i=w i):
  e.eval v=e.eval w:=
 le_antisymm (e.eval_monoOn fun i hi => (h i hi).le) (e.eval_monoOn fun i hi => (h i hi).ge)
lemma bounded_eval_of {v:ι → Score L} (h : ∀ i∈e.vars,(v i).Bounded):
  (e.eval v).Bounded:=by
 induction e with
 | atom i => exact h i (by simp)
 | const => exact .const _
 | shift _ _ ih => exact (ih h).shift _
 | scale _ _ ih => exact (ih h).scale _
 | inf _ _ ih ik =>
   exact .inf (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))
 | add _ _ ih ik =>
   exact .add (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))
lemma bounded_eval {v:ι → Score L} (h : ∀ i,(v i).Bounded):
  (e.eval v).Bounded:=e.bounded_eval_of fun i _ => h i
@[simp] theorem evalSup_bind (s:ι → Term κ) (w:κ → Score L):
  (e.bind s).evalSup w=e.evalSup (fun i => (s i).evalSup w):=by
 induction e <;> simp [*]
@[simp] theorem evalSup_rename (s:ι → κ) (w:κ → Score L):
  (e.rename s).evalSup w=e.evalSup (fun i => w (s i)):=by
 simp [rename]
lemma evalSup_monoOn {v w:ι → Score L} (h : ∀ i∈e.vars,v i≤w i):
  e.evalSup v≤e.evalSup w:=by
 induction e with
 | atom i => exact h i (by simp)
 | const => exact le_rfl
 | shift _ _ ih => exact shift_mono (ih h) le_rfl
 | scale _ _ ih => exact scale_mono _ (ih h)
 | inf _ _ ih ik =>
   exact sup_le_sup (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))
 | add _ _ ih ik =>
   exact add_mono (ih fun i hi => h i (by simp [hi])) (ik fun i hi => h i (by simp [hi]))
lemma evalSup_mono:Monotone (e.evalSup (L:=L)):=
 fun _ _ h => e.evalSup_monoOn fun i _ => h i
variable {K:Type*} [CompleteLattice K] [HasGap K]
variable (φ:L → K) (h:IsMap φ)
lemma map_eval_ge (hi : ∀ x y,φ (x⊓y)=φ x⊓φ y):
  e.eval (fun i => (v i).map φ h)≤(e.eval v).map φ h:=by
 induction e with
 | atom => exact le_rfl
 | const => simp
 | shift _ _ ih => simp only [eval,map_shift]; exact Score.shift_mono ih le_rfl
 | scale _ _ ih => simp only [eval,map_scale]; exact Score.scale_mono _ ih
 | inf _ _ ih ik => simp only [eval,map_inf_of _ _ _ _ hi]; gcongr
 | add _ _ ih ik => exact (add_mono ih ik).trans (map_add_ge _ _ _ _ hi)
lemma map_eval_le (hs : ∀ x y,φ (x⊔y)=φ x⊔φ y):
  (e.eval v).map φ h≤e.eval (fun i => (v i).map φ h):=by
 induction e with
 | atom => exact le_rfl
 | const => simp
 | shift _ _ ih => simp only [eval,map_shift]; exact Score.shift_mono ih le_rfl
 | scale _ _ ih => simp only [eval,map_scale]; exact Score.scale_mono _ ih
 | inf _ _ ih ik =>
   exact le_inf ((map_mono φ h inf_le_left).trans ih) ((map_mono φ h inf_le_right).trans ik)
 | add _ _ ih ik => exact (map_add_le _ _ _ _ hs).trans (add_mono ih ik)
lemma map_eval (hi : ∀ x y,φ (x⊓y)=φ x⊓φ y) (hs : ∀ x y,φ (x⊔y)=φ x⊔φ y):
  (e.eval v).map φ h=e.eval (fun i => (v i).map φ h):=
 le_antisymm (e.map_eval_le v φ h hs) (e.map_eval_ge v φ h hi)
end Term
end BSD.P2
section
open Set MeasureTheory
namespace BSD.P2.Score
open SharedCat
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L]
section Pick
variable {α:Type*} [MeasurableSpace α] (P:Measure α → Prop)
open Classical in
private def pickFinite:Measure α:=
 if h : ∃ μ,IsFiniteMeasure μ∧P μ then h.choose else 0
private lemma finite_pickFinite:IsFiniteMeasure (pickFinite P):=by
 unfold pickFinite
 split
 case isTrue h => exact h.choose_spec.1
 case isFalse => infer_instance
private lemma pickFinite_spec (h : ∃ μ,IsFiniteMeasure μ∧P μ):P (pickFinite P):=by
 simpa [pickFinite,h] using h.choose_spec.2
end Pick
variable (f g:Score L)
def law:Measure ℝ:=pickFinite fun μ => ∀ a,μ.real (Ici a)=size (f.level a)
def pair:Measure (ℝ×ℝ):=
 pickFinite fun μ => ∀ a b,μ.real (Ici a ×ˢ Ici b)=size (f.level a⊓g.level b)
instance:IsFiniteMeasure f.law:=finite_pickFinite _
instance:IsFiniteMeasure (f.pair g):=finite_pickFinite _
lemma law_spec_of_exists
  (h : ∃ μ:Measure ℝ,IsFiniteMeasure μ ∧ ∀ a,μ.real (Ici a)=size (f.level a)):
  ∀ a,f.law.real (Ici a)=size (f.level a):=
 pickFinite_spec _ h
lemma pair_spec_of_exists
  (h : ∃ μ:Measure (ℝ×ℝ),IsFiniteMeasure μ ∧
   ∀ a b,μ.real (Ici a ×ˢ Ici b)=size (f.level a⊓g.level b)):
  ∀ a b,(f.pair g).real (Ici a ×ˢ Ici b)=size (f.level a⊓g.level b):=
 pickFinite_spec _ h
section
def L1:Prop:=Integrable id f.law
def L2:Prop:=MemLp id 2 f.law
def trace:ℝ := ∫ x,x ∂f.law
def inner:ℝ := ∫ z,z.1*z.2 ∂(f.pair g)
def d₁:ℝ := ∫ a,dist (f.level a) (g.level a)
def d₂:ℝ:=Real.sqrt (∫ z,(z.1-z.2)^2 ∂(f.pair g))
end
end BSD.P2.Score
end
end CurveBSD
end
section
section
noncomputable section
open Filter
namespace CurveBSD.BSD.P1
open MeasureTheory Filter
open scoped FourierTransform Real
private lemma scaled (f:ℝ → ℂ) (w:ℝ):
  𝓕 f w=laplace f (Complex.I * ↑(-(2*π)*w)):=by
 rw [Real.fourier_real_eq_integral_exp_smul,laplace]
 simp only [smul_eq_mul]
 congr 1
 ext1 x
 push_cast
 ring_nf
set_option maxHeartbeats 550000 in
lemma laplace_inversion {f:ℝ → ℂ} {x:ℝ}
  (hf:Integrable f)
  (hL:Integrable (fun y:ℝ ↦ laplace f (Complex.I*y)))
  (hx:ContinuousAt f x):
  (∫ y:ℝ,Complex.exp (-Complex.I*y*x)*laplace f (Complex.I*y)) /
   (2*π)=f x:=by
 have hπ:0<2*π:=by positivity
 have hF:Integrable (𝓕 f):=by
  rw [show 𝓕 f=_ from funext (scaled f)]
  exact hL.comp_mul_left' (neg_ne_zero.mpr hπ.ne')
 let g:=fun y:ℝ ↦ Complex.exp (-Complex.I*y*x)*laplace f (Complex.I*y)
 have hs:=Measure.integral_comp_mul_left g (-(2*π))
 rw [abs_inv,abs_neg,abs_of_pos hπ,Complex.real_smul,Complex.ofReal_inv,
  Complex.ofReal_mul,Complex.ofReal_ofNat,inv_mul_eq_div] at hs
 refine hs.symm.trans (Eq.trans ?_ (hf.fourierInv_fourier_eq hF hx))
 rw [Real.fourierInv_eq_fourier_neg,scaled,laplace]
 apply integral_congr_ae
 refine Filter.Eventually.of_forall fun y => ?_
 simp only [scaled,g]
 rw [show -Complex.I*(↑(-(2*π)*y):ℂ)*x=Complex.I * ↑(-(2*π)*(-x))*y by push_cast; ring]
lemma tendsto_laplace_cocompact (f:ℝ → ℂ):
  Tendsto (fun y:ℝ ↦ laplace f (Complex.I*y)) (cocompact ℝ) (nhds 0):=by
 have hπ : -(2*π)≠0:=neg_ne_zero.mpr (by positivity)
 rw [← (Homeomorph.mulLeft₀ _ hπ).map_cocompact,tendsto_map'_iff]
 rw [show (fun y:ℝ ↦ laplace f (Complex.I*y))∘(Homeomorph.mulLeft₀ _ hπ) =
  𝓕 f from (funext (scaled f)).symm]
 exact Real.zero_at_infty_fourier f
end CurveBSD.BSD.P1
end
end
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2
open Filter
open scoped Topology
structure MaxProblem (X:Type*) [Lattice X] [TopologicalSpace X] where
 dom:Set X
 deg:X → ℝ
 nonempty:dom.Nonempty
 bounded : ∃ b, ∀ x∈dom,deg x≤b
 closed (t:ℝ):IsClosed {x | x∈dom∧t≤deg x}
 inf_mem : ∀ ⦃x y⦄,x∈dom → y∈dom → x⊓y∈dom
 sup_mem : ∀ ⦃x y⦄,x∈dom → y∈dom → x⊔y∈dom
 supermodular : ∀ ⦃x y⦄,x∈dom → y∈dom → deg x+deg y≤deg (x⊓y)+deg (x⊔y)
namespace MaxProblem
variable {X:Type*} [CompleteLattice X] [TopologicalSpace X] (d:MaxProblem X)
def value:=sSup (d.deg '' d.dom)
def winners:Set X:={x | x∈d.dom∧d.deg x=d.value}
def largest:=sSup d.winners
def smallest:=sInf d.winners
lemma le_value {x} (hx:x∈d.dom):d.deg x≤d.value:=by
 obtain ⟨b,hb⟩:=d.bounded
 refine le_csSup ⟨b,?_⟩ (Set.mem_image_of_mem _ hx)
 rintro _ ⟨y,hy,rfl⟩
 exact hb y hy
lemma value_le {v:ℝ} (h : ∀ x∈d.dom,d.deg x≤v):d.value≤v:=
 csSup_le (d.nonempty.image _) (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)
lemma mem_winners {x} (hx:x∈d.dom) (h:d.value≤d.deg x):
  x∈d.winners:=⟨hx,(d.le_value hx).antisymm h⟩
lemma sup_mem_winners {x y} (hx:x∈d.winners) (hy:y∈d.winners):
  x⊔y∈d.winners:=by
 refine d.mem_winners (d.sup_mem hx.1 hy.1) ?_
 linarith only [d.supermodular hx.1 hy.1,hx.2,hy.2,d.le_value (d.inf_mem hx.1 hy.1)]
lemma inf_mem_winners {x y} (hx:x∈d.winners) (hy:y∈d.winners):
  x⊓y∈d.winners:=by
 refine d.mem_winners (d.inf_mem hx.1 hy.1) ?_
 linarith only [d.supermodular hx.1 hy.1,hx.2,hy.2,d.le_value (d.sup_mem hx.1 hy.1)]
lemma closed_winners:IsClosed d.winners:=by
 have eq:d.winners={x | x∈d.dom∧d.value≤d.deg x}:=Set.ext fun _ ↦
  ⟨fun h ↦ ⟨h.1,h.2.ge⟩,fun h ↦ d.mem_winners h.1 h.2⟩
 exact eq.symm ▸ d.closed d.value
lemma mem_of_frequently {ι:Type*} {l:Filter ι} {f:ι → X} {x:X} {t:ι → ℝ} {b:ℝ}
  (hf:Tendsto f l (𝓝 x)) (ht:Tendsto t l (𝓝 b))
  (h : ∃ᶠ i in l,f i∈d.dom∧t i≤d.deg (f i)):
  x∈d.dom∧b≤d.deg x:=by
 have smaller (c:ℝ) (hc:c<b):x∈d.dom∧c≤d.deg x:=
  (d.closed c).mem_of_frequently_of_tendsto
   ((h.and_eventually (ht.eventually (lt_mem_nhds hc))).mono fun i hi ↦
    ⟨hi.1.1,(show c<t i from hi.2).le.trans hi.1.2⟩)
   hf
 obtain ⟨c,hc⟩:=exists_lt b
 exact ⟨(smaller c hc).1,le_of_forall_lt_imp_le_of_dense fun c hc ↦ (smaller c hc).2⟩
private def chain (x:ℕ → X) (n:ℕ):ℕ → X
 | 0 => x n
 | k+1 => x n⊔chain x (n+1) k
section Convergence
variable [SupConvergenceClass X] [InfConvergenceClass X]
lemma winners_nonempty:d.winners.Nonempty:=by
 obtain ⟨r,hr,hr0,hrlim⟩:=exists_seq_strictAnti_tendsto (0:ℝ)
 suffices ∀ n, ∃ x∈d.dom,d.value-(r n-r (n+1))≤d.deg x by
  choose x hx hsmall using this
  let y (n:ℕ) := ⨆ k,chain x n k
  have hchain (n):Monotone (chain x n):=by
   apply monotone_nat_of_le_succ
   intro k
   induction k generalizing n with
   | zero => rw [chain,chain]; exact le_sup_left
   | succ k ih =>
     simp only [chain]
     exact sup_le_sup le_rfl (ih (n+1))
  have hy (n):y n∈d.dom∧d.value-r n≤d.deg (y n):=by
   refine (d.closed _).mem_of_tendsto (tendsto_atTop_iSup (hchain n)) ?_
   refine Eventually.of_forall fun k ↦ ?_
   change chain x n k∈d.dom∧_
   induction k generalizing n with
   | zero =>
     rw [chain]
     exact ⟨hx n,by linarith only [hsmall n,hr0 (n+1)]⟩
   | succ k ih =>
     rw [chain]
     obtain ⟨hi,hdeg⟩:=ih (n+1)
     refine ⟨d.sup_mem (hx n) hi, ?_⟩
     linarith only [d.supermodular (hx n) hi,hsmall n,hdeg,
             d.le_value (d.inf_mem (hx n) hi)]
  have a:Antitone y:=by
   exact antitone_nat_of_succ_le fun n ↦
    iSup_le fun k ↦ le_iSup_of_le (k+1) (by rw [chain]; exact le_sup_right)
  have hlim:Tendsto (fun n ↦ d.value-r n) atTop (𝓝 d.value):=by
   simpa using hrlim.const_sub d.value
  obtain ⟨m,h⟩:=d.mem_of_frequently (tendsto_atTop_iInf a) hlim
   (Eventually.of_forall hy).frequently
  exact ⟨_,d.mem_winners m h⟩
 intro n
 have lt:d.value-(r n-r (n+1))<d.value:=
  sub_lt_self _ (sub_pos.mpr (hr (lt_add_one _)))
 obtain ⟨_,⟨x,hx,rfl⟩,h⟩:=exists_lt_of_lt_csSup (d.nonempty.image _) lt
 exact ⟨x,hx,h.le⟩
lemma largest_mem:d.largest∈d.winners:=by
 let:(atTop:Filter d.winners).NeBot:=atTop_neBot_iff.mpr
  ⟨d.winners_nonempty.coe_sort,
   ⟨fun x y ↦ ⟨⟨x.val⊔y.val,d.sup_mem_winners x.property y.property⟩,le_sup_left,le_sup_right⟩⟩⟩
 exact d.closed_winners.mem_of_tendsto
  (SupConvergenceClass.tendsto_coe_atTop_isLUB _ _ (isLUB_sSup d.winners))
  (Eventually.of_forall fun x ↦ x.property)
lemma smallest_mem:d.smallest∈d.winners:=by
 let:(atBot:Filter d.winners).NeBot:=atBot_neBot_iff.mpr
  ⟨d.winners_nonempty.coe_sort,
   ⟨fun x y ↦ ⟨⟨x.val⊓y.val,d.inf_mem_winners x.property y.property⟩,inf_le_left,inf_le_right⟩⟩⟩
 exact d.closed_winners.mem_of_tendsto
  (InfConvergenceClass.tendsto_coe_atBot_isGLB _ _ (isGLB_sInf d.winners))
  (Eventually.of_forall fun x ↦ x.property)
end Convergence
lemma le_largest {x} (h:x∈d.winners):x≤d.largest:=le_sSup h
lemma smallest_le {x} (h:x∈d.winners):d.smallest≤x:=sInf_le h
end MaxProblem
namespace MaxProblem
open BSD.SharedCat
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (d:MaxProblem X) {x y:X} {s t:ℝ}
private lemma monotone_size:Monotone (size:X → ℝ):=
 LengthLattice.isSize.strictMono.monotone
private lemma size_nn (x : X) : 0 ≤ size x :=
 (LengthLattice.isSize (X:=X)).bot ▸ monotone_size (bot_le:⊥≤x)
private lemma cont_size:Continuous (size:X → ℝ):=by
 have le (x y:X):size x-size y≤dist x y:=by
  rw [LengthLattice.dist_eq]
  exact sub_le_sub (monotone_size le_sup_left) (monotone_size inf_le_right)
 refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε,hε,fun y hy ↦ ?_⟩
 rw [Real.dist_eq,abs_lt]
 constructor <;> linarith only [le x y,le y x,dist_comm x y,hy]
def price (s:ℝ):MaxProblem X where
 dom:=d.dom
 deg x:=d.deg x+(-s)*size x
 nonempty:=d.nonempty
 bounded:=by
  obtain ⟨b,hb⟩:=d.bounded
  exact ⟨b + |-s| * size (⊤:X),fun x hx ↦ add_le_add (hb x hx)
   (mul_le_mul (le_abs_self _) (monotone_size le_top) (size_nn x) (abs_nonneg _))⟩
 closed t:=by
  refine isClosed_iff_frequently.mpr fun x hx ↦ ?_
  have h:=d.mem_of_frequently (tendsto_id (x:=𝓝 x))
   (((cont_size.tendsto x).const_mul (-s)).const_sub t)
   (hx.mono fun _ h ↦ ⟨h.1,sub_le_iff_le_add.mpr h.2⟩)
  exact ⟨h.1,sub_le_iff_le_add.mp h.2⟩
 inf_mem:=d.inf_mem
 sup_mem:=d.sup_mem
 supermodular:=by
  intro x y hx hy
  linarith only [d.supermodular hx hy,congrArg (fun z ↦ -s*z) (LengthLattice.isSize.modular x y)]
def transform (s:ℝ):=(d.price s).value
def level (s:ℝ):=(d.price s).largest
def strict (s:ℝ):=(d.price s).smallest
def Wins (s:ℝ) (x:X):=x∈d.dom∧d.deg x+(-s)*size x=d.transform s
lemma le_transform (hx:x∈d.dom) (s:ℝ):
  d.deg x+(-s)*size x≤d.transform s:=
 (d.price s).le_value hx
lemma wins_of_ge (hx:x∈d.dom) (h:d.transform s≤d.deg x+(-s)*size x):
  d.Wins s x:=
 (d.price s).mem_winners hx h
variable {d} in
lemma Wins.le_level (h:d.Wins s x):x≤d.level s:=(d.price s).le_largest h
variable {d} in
lemma Wins.strict_le (h:d.Wins s x):d.strict s≤x:=(d.price s).smallest_le h
lemma winner_le (hs:s<t) (hx:d.Wins s x) (hy:d.Wins t y):
  y≤x:=by
 have si:=d.le_transform (d.inf_mem hx.1 hy.1) t
 have su:=d.le_transform (d.sup_mem hx.1 hy.1) s
 have sm:=d.supermodular hx.1 hy.1
 have hi : size y ≤ size (x ⊓ y) := by
  refine le_of_mul_le_mul_left ?_ (sub_pos.mpr hs)
  linarith only [hx.2,hy.2,si,su,sm,congrArg (s * ·) (LengthLattice.isSize.modular x y)]
 by_contra h
 exact (LengthLattice.isSize.strictMono (lt_of_le_of_ne inf_le_right (mt inf_eq_right.mp h))).not_ge hi
variable [SupConvergenceClass X] [InfConvergenceClass X]
lemma wins_level (s:ℝ):d.Wins s (d.level s):=(d.price s).largest_mem
lemma wins_strict (s:ℝ):d.Wins s (d.strict s):=(d.price s).smallest_mem
omit [SupConvergenceClass X] [InfConvergenceClass X] in
lemma wins_antitone {f:ℝ → X} (hf : ∀ s,d.Wins s (f s)):Antitone f:=by
 intro s t h
 rcases eq_or_lt_of_le h with rfl|h
 · exact le_rfl
 · exact d.winner_le h (hf _) (hf _)
lemma antitone_level:Antitone d.level:=d.wins_antitone d.wins_level
lemma antitone_strict:Antitone d.strict:=d.wins_antitone d.wins_strict
lemma wins_lim {ι:Type*} {l:Filter ι} {f:ι → X} {p:ι → ℝ}
  (hf:Tendsto f l (𝓝 x)) (hp:Tendsto p l (𝓝 s))
  (h : ∃ᶠ i in l,d.Wins (p i) (f i)):
  d.Wins s x:=by
 let y:=d.level s
 have hy:d.Wins s y:=d.wins_level _
 have lo : ∃ᶠ i in l,f i∈d.dom ∧
   (d.deg y+(-p i)*size y-(-p i)*size (f i))≤d.deg (f i):=
  h.mono fun i hi ↦ ⟨hi.1,sub_le_iff_le_add.mpr <|
   (d.le_transform hy.1 (p i)).trans_eq hi.2.symm⟩
 obtain ⟨m,j⟩:=d.mem_of_frequently hf
  (((hp.neg.mul_const (size y)).const_add (d.deg y)).sub
   (hp.neg.mul ((cont_size.tendsto x).comp hf))) lo
 exact d.wins_of_ge m (hy.2.symm.trans_le (sub_le_iff_le_add.mp j))
section Limits
variable {f:ℝ → X}
lemma level_eq_iInf (hf : ∀ s,d.Wins s (f s)) (s:ℝ):
  d.level s = ⨅ t:Set.Iio s,f t:=by
 apply le_antisymm
 · exact le_iInf fun t ↦ d.winner_le t.property (hf _) (d.wins_level s)
 have hu:Tendsto f (𝓝[<] s) (𝓝 (⨅ t:Set.Iio s,f t)):=by
  apply (tendsto_comp_coe_Iio_atTop (a:=s)).mp
  exact tendsto_atTop_iInf (fun _ _ h ↦ d.wins_antitone hf h)
 exact (d.wins_lim hu (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  (Eventually.of_forall hf).frequently).le_level
lemma strict_eq_iSup (hf : ∀ s,d.Wins s (f s)) (s:ℝ):
  d.strict s = ⨆ t:Set.Ioi s,f t:=by
 have hu:Tendsto f (𝓝[>] s) (𝓝 (⨆ t:Set.Ioi s,f t)):=by
  apply (tendsto_comp_coe_Ioi_atBot (a:=s)).mp
  exact tendsto_atBot_iSup (fun _ _ h ↦ d.wins_antitone hf h)
 apply le_antisymm
 · exact (d.wins_lim hu (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    (Eventually.of_forall hf).frequently).strict_le
 · exact iSup_le fun t ↦ d.winner_le t.property (d.wins_strict s) (hf _)
lemma tendsto_level (hf : ∀ s,d.Wins s (f s)) (s:ℝ):
  Tendsto f (𝓝[<] s) (𝓝 (d.level s)):=by
 rw [d.level_eq_iInf hf]
 exact (tendsto_comp_coe_Iio_atTop (a:=s)).mp
  (tendsto_atTop_iInf (fun _ _ h ↦ d.wins_antitone hf h))
lemma tendsto_strict (hf : ∀ s,d.Wins s (f s)) (s:ℝ):
  Tendsto f (𝓝[>] s) (𝓝 (d.strict s)):=by
 rw [d.strict_eq_iSup hf]
 exact (tendsto_comp_coe_Ioi_atBot (a:=s)).mp
  (tendsto_atBot_iSup (fun _ _ h ↦ d.wins_antitone hf h))
private lemma boundary_upper {p:ℝ → ℝ}
  (hp : ∀ t y,y∈d.dom → p t*(size y-size x)=t*dist y x)
  {b:ℝ} (hb:x∈d.dom → d.deg x<b):
  ∀ᶠ t in atTop,d.transform (p t)+p t*size x<b:=by
 obtain ⟨ε,hε,ball⟩:=Metric.isOpen_iff.mp (d.closed b).isOpen_compl x
  (fun h ↦ (hb h.1).not_ge h.2)
 obtain ⟨B,hB⟩:=d.bounded
 filter_upwards [eventually_ge_atTop (0:ℝ),
  (tendsto_id.atTop_mul_const hε).eventually (eventually_gt_atTop (B-b))] with t ht ht'
 let y:=d.level (p t)
 have hy:d.Wins (p t) y:=d.wins_level _
 have val:d.transform (p t)+p t*size x=d.deg y-t*dist y x:=by
  linarith only [hy.2,hp t y hy.1]
 rw [val]
 rcases lt_or_ge (dist y x) ε with h|h
 · have lt:d.deg y<b:=lt_of_not_ge (fun ge ↦ ball h ⟨hy.1,ge⟩)
   exact (sub_le_self _ (mul_nonneg ht dist_nonneg)).trans_lt lt
 · change B-b<t*ε at ht'
   linarith only [mul_le_mul_of_nonneg_left h ht,ht',hB y hy.1]
private lemma transform_boundary {p:ℝ → ℝ}
  (hp : ∀ t y,y∈d.dom → p t*(size y-size x)=t*dist y x)
  (hx:x∈d.dom):
  Tendsto (fun t ↦ d.transform (p t)+p t*size x) atTop (𝓝 (d.deg x)):=by
 refine tendsto_order.mpr ⟨?_,fun b hb ↦ d.boundary_upper hp (fun _ ↦ hb)⟩
 exact fun b hb ↦ Eventually.of_forall fun t ↦ by
  linarith only [hb,d.le_transform hx (p t)]
omit [SupConvergenceClass X] [InfConvergenceClass X] in
private lemma wins_boundary {p:ℝ → ℝ}
  (hp : ∀ t y,y∈d.dom → p t*(size y-size x)=t*dist y x)
  (hx:x∈d.dom) (hf : ∀ s,d.Wins s (f s)):
  Tendsto (fun t ↦ f (p t)) atTop (𝓝 x):=by
 obtain ⟨B,hB⟩:=d.bounded
 rw [Metric.tendsto_nhds]
 intro ε hε
 filter_upwards [eventually_ge_atTop (0:ℝ),
  (tendsto_id.atTop_mul_const hε).eventually (eventually_gt_atTop (B-d.deg x))]
  with t ht ht'
 change B-d.deg x<t*ε at ht'
 refine lt_of_not_ge fun h ↦ ?_
 have hy:=hf (p t)
 linarith only [d.le_transform hx (p t),hy.2,hp t _ hy.1,
  hB _ hy.1,ht',mul_le_mul_of_nonneg_left h ht]
omit [SupConvergenceClass X] [InfConvergenceClass X] in
private lemma lower_price (h : ∀ y∈d.dom,x≤y) (t:ℝ) (y:X) (hy:y∈d.dom):
  t*(size y-size x)=t*dist y x:=by
 rw [LengthLattice.dist_eq,sup_eq_left.mpr (h y hy),inf_eq_right.mpr (h y hy)]
omit [SupConvergenceClass X] [InfConvergenceClass X] in
private lemma upper_price (h : ∀ y∈d.dom,y≤x) (t:ℝ) (y:X) (hy:y∈d.dom):
  (-t)*(size y-size x)=t*dist y x:=by
 rw [LengthLattice.dist_eq,sup_eq_right.mpr (h y hy),inf_eq_left.mpr (h y hy),
  neg_mul, ← mul_neg,neg_sub]
lemma transform_atTop (hx:x∈d.dom) (h : ∀ y∈d.dom,x≤y):
  Tendsto (fun t ↦ d.transform t+t*size x) atTop (𝓝 (d.deg x)):=
 d.transform_boundary (p:=id) (d.lower_price h) hx
lemma transform_atBot (hx:x∈d.dom) (h : ∀ y∈d.dom,y≤x):
  Tendsto (fun t ↦ d.transform t+t*size x) atBot (𝓝 (d.deg x)):=by
 simpa only [Function.comp_def,neg_neg] using
  (d.transform_boundary (d.upper_price h) hx).comp tendsto_neg_atBot_atTop
lemma transform_atBot_notMem (hx:x∉d.dom) (h : ∀ y∈d.dom,y≤x):
  Tendsto (fun t ↦ d.transform t+t*size x) atBot atBot:=by
 have lim:Tendsto (fun t ↦ d.transform (-t)+(-t)*size x) atTop atBot:=
  tendsto_atBot.mpr fun b ↦
   (d.boundary_upper (d.upper_price h) (b:=b) (fun hm ↦ (hx hm).elim)).mono
    (fun _ hlt ↦ hlt.le)
 simpa only [Function.comp_def,neg_neg] using lim.comp tendsto_neg_atBot_atTop
omit [SupConvergenceClass X] [InfConvergenceClass X] in
lemma wins_atTop (hx:x∈d.dom) (h : ∀ y∈d.dom,x≤y) (hf : ∀ s,d.Wins s (f s)):
  Tendsto f atTop (𝓝 x):=
 d.wins_boundary (p:=id) (d.lower_price h) hx hf
omit [SupConvergenceClass X] [InfConvergenceClass X] in
lemma wins_atBot (hx:x∈d.dom) (h : ∀ y∈d.dom,y≤x) (hf : ∀ s,d.Wins s (f s)):
  Tendsto f atBot (𝓝 x):=by
 simpa only [Function.comp_def,neg_neg] using
  (d.wins_boundary (d.upper_price h) hx hf).comp tendsto_neg_atBot_atTop
end Limits
end MaxProblem
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.H.Bundles
open BSD.SharedCat Filter Topology Set
structure Degree (X:Type*) [Lattice X] [BoundedOrder X] [MetricSpace X] where
 toFun:X → WithBot ℝ
 bot:toFun ⊥=0
 top:toFun ⊤≠⊥
 bounded : ∃ b:ℝ, ∀ x,toFun x≤b
 supermodular (x y:X):toFun x+toFun y≤toFun (x⊓y)+toFun (x⊔y)
 closed (r:ℝ):IsClosed {x | (r:WithBot ℝ)≤toFun x}
lemma Degree.ext {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] {a₁ a₂:Degree X}
  (h1:a₁.toFun=a₂.toFun):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Degree.mk.injEq]
 exact h1
namespace Degree
variable {X Y:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X]
 [Lattice Y] [BoundedOrder Y] [MetricSpace Y]
 (D:Degree X) {x y:X} {r:ℝ}
instance:CoeFun (Degree X) (fun _ ↦ X → WithBot ℝ):=⟨toFun⟩
def Rat (x:X):Prop:=D x≠⊥
def val (x:X):ℝ:=(D x).unbotD 0
@[simp] theorem rewrite1398L40p1:BsdAux.TypeOf (@bot) := @bot
@[simp] theorem rat_bot:D.Rat ⊥:=by unfold Rat; simp
@[simp] theorem rat_top:D.Rat ⊤:=D.top
@[simp] theorem val_bot:D.val ⊥=0:=by unfold val; rw [bot]; rfl
variable {D}
lemma Rat.coe (h:D.Rat x):(D.val x:WithBot ℝ)=D x:=by
 unfold Rat at h
 unfold val
 cases h':D x
 · contradiction
 · rfl
lemma Rat.le_iff (h:D.Rat x):(r:WithBot ℝ)≤D x ↔ r≤D.val x:=by
 rw [← h.coe,WithBot.coe_le_coe]
lemma Rat.ge_iff (h:D.Rat x):D x≤(r:WithBot ℝ) ↔ D.val x≤r:=by
 rw [← h.coe,WithBot.coe_le_coe]
lemma rat_of_le (h:(r:WithBot ℝ)≤D x):D.Rat x:=
 ne_bot_of_le_ne_bot WithBot.coe_ne_bot h
lemma coe_le_iff:(r:WithBot ℝ)≤D x ↔ D.Rat x∧r≤D.val x:=
 ⟨fun h ↦ ⟨rat_of_le h,(rat_of_le h).le_iff.mp h⟩,fun h ↦ h.1.le_iff.mpr h.2⟩
lemma Rat.inf (hx:D.Rat x) (hy:D.Rat y):D.Rat (x⊓y):=
 (WithBot.add_ne_bot.mp <| ne_bot_of_le_ne_bot (WithBot.add_ne_bot.mpr ⟨hx,hy⟩)
  (D.supermodular x y)).1
lemma Rat.sup (hx:D.Rat x) (hy:D.Rat y):D.Rat (x⊔y):=
 (WithBot.add_ne_bot.mp <| ne_bot_of_le_ne_bot (WithBot.add_ne_bot.mpr ⟨hx,hy⟩)
  (D.supermodular x y)).2
lemma val_super (hx:D.Rat x) (hy:D.Rat y):
  D.val x+D.val y≤D.val (x⊓y)+D.val (x⊔y):=by
 rw [← WithBot.coe_le_coe,WithBot.coe_add,WithBot.coe_add,hx.coe,hy.coe,
  (hx.inf hy).coe,(hx.sup hy).coe]
 exact D.supermodular x y
variable (D)
lemma lim {ι:Type*} {l:Filter ι} {f:ι → X} {g:ι → ℝ}
  (hf:Tendsto f l (𝓝 x)) (hg:Tendsto g l (𝓝 r))
  (h : ∃ᶠ i in l,(g i:WithBot ℝ)≤D (f i)):
  (r:WithBot ℝ)≤D x:=by
 have key (t:ℝ) (ht:t<r):(t:WithBot ℝ)≤D x:=by
  refine (D.closed t).mem_of_frequently_of_tendsto ?_ hf
  exact (h.and_eventually (hg.eventually (le_mem_nhds ht))).mono fun i hi ↦
   (WithBot.coe_le_coe.mpr hi.2).trans hi.1
 obtain ⟨t,ht⟩:=exists_lt r
 have hx:=rat_of_le (key t ht)
 exact hx.le_iff.mpr (le_of_forall_lt_imp_le_of_dense fun s hs ↦ hx.le_iff.mp (key s hs))
section Adjust
private lemma adj_le_iff {x:WithBot ℝ} {p r:ℝ}:
  ↑r≤x + ↑p ↔ ↑(r-p)≤x:=by
 cases x
 · simp
 · rw [← WithBot.coe_add,WithBot.coe_le_coe,WithBot.coe_le_coe,sub_le_iff_le_add]
variable (f:Y → X) (fc:Continuous f)
  (fi : ∀ y z,f (y⊓z)=f y⊓f z)
  (fs : ∀ y z,f (y⊔z)=f y⊔f z)
  (ft:D.Rat (f ⊤))
  (p:Y → ℝ) (pc:Continuous p)
  (pb : ∃ b, ∀ y,p y≤b)
  (ps : ∀ y z,p y+p z≤p (y⊓z)+p (y⊔z))
  (p0:D (f ⊥)+p ⊥=0)
def adjust:Degree Y where
 toFun y:=D (f y)+p y
 bot:=p0
 top:=WithBot.add_ne_bot.mpr ⟨ft,WithBot.coe_ne_bot⟩
 bounded:=by
  obtain ⟨a,ha⟩:=D.bounded
  obtain ⟨b,hb⟩:=pb
  refine ⟨a+b,fun y ↦ ?_⟩
  rw [WithBot.coe_add]
  exact add_le_add (ha _) (WithBot.coe_le_coe.mpr (hb _))
 supermodular y z:=by
  rw [add_add_add_comm,add_add_add_comm (D (f (y⊓z))),fi,fs]
  rw [← WithBot.coe_add, ← WithBot.coe_add]
  exact add_le_add (D.supermodular _ _) (WithBot.coe_le_coe.mpr (ps _ _))
 closed r:=by
  simp only [adj_le_iff]
  exact isClosed_iff_frequently.mpr fun y h ↦
   D.lim (fc.tendsto y) ((pc.tendsto y).const_sub r) h
end Adjust
section Pullback
variable (f:Y → X) (fc:Continuous f)
  (fi : ∀ y z,f (y⊓z)=f y⊓f z)
  (fs : ∀ y z,f (y⊔z)=f y⊔f z)
  (fb:D.Rat (f ⊥)) (ft:D.Rat (f ⊤))
def pull:Degree Y:=
 D.adjust f fc fi fs ft (fun _ ↦ -D.val (f ⊥)) continuous_const
  ⟨_,fun _ ↦ le_rfl⟩ (fun _ _ ↦ le_rfl)
  (by rw [← fb.coe, ← WithBot.coe_add]; simp)
lemma pull_apply (y:Y):
  D.pull f fc fi fs fb ft y=D (f y) + ↑(-D.val (f ⊥)):=rfl
@[simp] theorem pull_rat (y:Y):
  (D.pull f fc fi fs fb ft).Rat y ↔ D.Rat (f y):=by
 rw [Rat,pull_apply,WithBot.add_ne_bot,and_iff_left WithBot.coe_ne_bot]
 rfl
lemma pull_val {y:Y} (hy:D.Rat (f y)):
  (D.pull f fc fi fs fb ft).val y=D.val (f y)-D.val (f ⊥):=by
 rw [← WithBot.coe_eq_coe,((pull_rat ..).mpr hy).coe,pull_apply,
  sub_eq_add_neg,WithBot.coe_add,hy.coe]
end Pullback
section Interval
variable {a b:X} [Fact (a≤b)] (ha:D.Rat a) (hb:D.Rat b)
def interval:Degree (Icc a b):=
 D.pull Subtype.val continuous_subtype_val (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ha hb
lemma interval_apply (x:Icc a b):
  D.interval ha hb x=D x + ↑(-D.val a):=rfl
@[simp] theorem interval_rat (x:Icc a b):
  (D.interval ha hb).Rat x ↔ D.Rat x:=pull_rat ..
lemma interval_val {x:Icc a b} (hx:D.Rat x):
  (D.interval ha hb).val x=D.val x-D.val a:=
 pull_val (f:=Subtype.val) (y:=x) (hy:=hx) ..
@[simp] theorem interval_top:
  (D.interval ha hb).val ⊤=D.val b-D.val a:=D.interval_val ha hb hb
end Interval
end Degree
end CurveBSD.BSD.H.Bundles
end
section
open Filter
namespace CurveBSD.BSD.H.Bundles
open BSD.SharedCat Filter Topology Set
open scoped NNReal
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
namespace Degree
variable (D:Degree X) {x:X} {s t:ℝ}
def call (s:ℝ):=
 sSup {v | ∃ x,D.Rat x∧v=D.val x-s*size x}
def put (s:ℝ):=
 D.call s-(D.val ⊤-s*size (⊤:X))
def Wins (s:ℝ) (x:X):Prop:=
 D.Rat x∧D.val x-s*size x=D.call s
def level (s:ℝ):X:=
 Classical.epsilon fun x ↦ IsGreatest {y | D.Wins s y} x
def strict (s:ℝ):X:=
 Classical.epsilon fun x ↦ IsLeast {y | D.Wins s y} x
variable {D} in
lemma le_call (hx:D.Rat x) (s:ℝ):D.val x-s*size x≤D.call s:=by
 obtain ⟨b,hb⟩:=D.bounded
 refine le_csSup ⟨b + |s| * size (⊤:X), ?_⟩ ⟨x,hx,rfl⟩
 rintro _ ⟨y,hy,rfl⟩
 rw [sub_eq_add_neg, ← neg_mul]
 exact add_le_add (hy.ge_iff.mp (hb y))
  (mul_le_mul (neg_le_abs s) (size_mono le_top) (size_nonneg _) (abs_nonneg _))
variable {D} in
lemma call_le {v:ℝ} (h : ∀ x,D.Rat x → D.val x-s*size x≤v):
  D.call s≤v:=csSup_le ⟨_,⊥,D.rat_bot,rfl⟩ (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)
lemma call_nonneg (s:ℝ):0≤D.call s:=by simpa using le_call D.rat_bot s
lemma put_nonneg (s:ℝ):0≤D.put s:=sub_nonneg.mpr (le_call D.rat_top s)
lemma call_anti:Antitone D.call:=by
 intro s t h
 apply call_le
 exact fun x hx ↦ (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h (size_nonneg x))).trans
  (le_call hx s)
lemma call_sub_le (h:s≤t):D.call s-D.call t≤(t-s)*size (⊤:X):=by
 rw [sub_le_iff_le_add]
 apply call_le
 intro x hx
 linarith only [le_call hx t,mul_le_mul_of_nonneg_left
  (size_mono (le_top:x≤⊤)) (sub_nonneg.mpr h)]
lemma put_mono:Monotone D.put:=by
 intro s t h
 unfold put
 linarith only [D.call_sub_le h]
lemma call_lipschitz:
  LipschitzWith ⟨_,size_nonneg (⊤:X)⟩ D.call:=by
 apply LipschitzWith.of_dist_le_mul
 intro s t
 change _ ≤ size (⊤ : X) * _
 wlog h:s≤t generalizing s t
 · rw [dist_comm,dist_comm s t]; exact this _ _ (not_le.mp h).le
 rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (D.call_anti h)),dist_comm,
  Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h),mul_comm]
 exact D.call_sub_le h
section
variable {D}
lemma Wins.rat (hx:D.Wins s x):D.Rat x:=hx.1
lemma Wins.subgradient (hx:D.Wins s x) (t:ℝ):
  (t-s) * -size x≤D.call t-D.call s:=by
 linarith only [le_call hx.rat t,hx.2]
lemma wins_of_ge (hx:D.Rat x) (h:D.call s≤D.val x-s*size x):
  D.Wins s x:=⟨hx,(le_call hx s).antisymm h⟩
end
omit [LengthLattice X] in
private def problem:P2.MaxProblem X where
 dom:={x | D.Rat x}
 deg:=D.val
 nonempty:=⟨⊥,D.rat_bot⟩
 bounded:=by
  obtain ⟨b,hb⟩:=D.bounded
  exact ⟨b,fun x hx ↦ Rat.ge_iff hx |>.mp (hb x)⟩
 closed t:=by simpa only [coe_le_iff,Set.mem_ofPred_eq] using D.closed t
 inf_mem:=fun _ _ ↦ Rat.inf
 sup_mem:=fun _ _ ↦ Rat.sup
 supermodular:=fun _ _ ↦ val_super
variable [CompleteSpace X]
noncomputable local instance projection1399L116p1:BsdAux.TypeOf (@LengthLattice.completeLattice) := @LengthLattice.completeLattice
private lemma transform (s:ℝ):D.problem.transform s=D.call s:=by
 refine le_antisymm ((D.problem.price s).value_le ?_) (call_le ?_)
 · intro x hx
   change D.val x + -s*size x≤D.call s
   rw [neg_mul, ← sub_eq_add_neg]
   exact le_call hx s
 · intro x hx
   rw [sub_eq_add_neg, ← neg_mul]
   exact D.problem.le_transform hx s
private lemma win_eq:D.problem.Wins s x ↔ D.Wins s x:=by
 rw [P2.MaxProblem.Wins,transform,neg_mul, ← sub_eq_add_neg]
 rfl
private lemma pLevel (s:ℝ):
  IsGreatest {x | D.Wins s x} (D.problem.level s):=
 ⟨D.win_eq.mp (D.problem.wins_level s),fun _ h ↦ (D.win_eq.mpr h).le_level⟩
private lemma pStrict (s:ℝ):
  IsLeast {x | D.Wins s x} (D.problem.strict s):=
 ⟨D.win_eq.mp (D.problem.wins_strict s),fun _ h ↦ (D.win_eq.mpr h).strict_le⟩
private lemma greatest (s:ℝ):
  IsGreatest {x | D.Wins s x} (D.level s):=Classical.epsilon_spec ⟨_,D.pLevel s⟩
private lemma least (s:ℝ):
  IsLeast {x | D.Wins s x} (D.strict s):=Classical.epsilon_spec ⟨_,D.pStrict s⟩
lemma wins_level (s:ℝ):D.Wins s (D.level s):=(D.greatest s).1
lemma wins_strict (s:ℝ):D.Wins s (D.strict s):=(D.least s).1
@[simp] theorem rat_level (s:ℝ):D.Rat (D.level s):=(D.wins_level s).rat
@[simp] theorem rat_strict (s:ℝ):D.Rat (D.strict s):=(D.wins_strict s).rat
variable {D} in
lemma Wins.le_level (hx:D.Wins s x):x≤D.level s:=(D.greatest s).2 hx
variable {D} in
lemma Wins.strict_le (hx:D.Wins s x):D.strict s≤x:=(D.least s).2 hx
lemma level_le_strict (h:s<t):D.level t≤D.strict s:=
 D.problem.winner_le h (D.win_eq.mpr (D.wins_strict s)) (D.win_eq.mpr (D.wins_level t))
lemma level_anti:Antitone D.level:=
 D.problem.wins_antitone fun s ↦ D.win_eq.mpr (D.wins_level s)
lemma strict_anti:Antitone D.strict:=
 D.problem.wins_antitone fun s ↦ D.win_eq.mpr (D.wins_strict s)
lemma lim_call:Tendsto D.call atTop (𝓝 0):=by
 simpa only [size_bot,mul_zero,add_zero,transform,D.val_bot,
  show D.problem.deg=D.val from rfl] using
  D.problem.transform_atTop D.rat_bot (fun _ _ ↦ bot_le)
lemma lim_put:Tendsto D.put atBot (𝓝 0):=by
 have h:=(D.problem.transform_atBot D.rat_top (fun _ _ ↦ le_top)).sub_const
  (D.problem.deg ⊤)
 rw [sub_self] at h
 refine h.congr fun s ↦ ?_
 rw [put,transform,show D.problem.deg=D.val from rfl]; ring
section
variable {D} {f:ℝ → X} (hf : ∀ s,D.Wins s (f s))
include hf
lemma lim_left (s:ℝ):Tendsto f (𝓝[<] s) (𝓝 (D.level s)):=by
 rw [(D.greatest s).unique (D.pLevel s)]
 exact D.problem.tendsto_level (fun s ↦ D.win_eq.mpr (hf s)) s
lemma lim_right (s:ℝ):Tendsto f (𝓝[>] s) (𝓝 (D.strict s)):=by
 rw [(D.least s).unique (D.pStrict s)]
 exact D.problem.tendsto_strict (fun s ↦ D.win_eq.mpr (hf s)) s
lemma lim_high:Tendsto f atTop (𝓝 ⊥):=
 D.problem.wins_atTop D.rat_bot (fun _ _ ↦ bot_le) (fun s ↦ D.win_eq.mpr (hf s))
lemma lim_low:Tendsto f atBot (𝓝 ⊤):=
 D.problem.wins_atBot D.rat_top (fun _ _ ↦ le_top) (fun s ↦ D.win_eq.mpr (hf s))
end
end Degree
end CurveBSD.BSD.H.Bundles
end
namespace CurveBSD.BSD.H.Bundles
open BSD.SharedCat Filter Topology Set
open scoped NNReal
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
abbrev Tilt (X:Type*):=List (X×ℝ≥0)
namespace Tilt
def via {X Y:Type*} (p:Tilt X) (f:X → Y):Tilt Y:=
 p.map fun i ↦ (f i.1,i.2)
def weight {X:Type*} (p:Tilt X):ℝ:=
 (p.map fun i ↦ (i.2:ℝ)).sum
def score (p:Tilt X) (x:X):=
 (p.map fun i ↦ (i.2:ℝ)*size (x⊓i.1)).sum
section
variable {E F G:Type*} (p q:Tilt E) (i:E×ℝ≥0) (f:E → F) (g:F → G)
@[simp] theorem via_id:p.via id=p:=by simp [via]
@[simp] theorem via_nil:via [] f=[]:=rfl
@[simp] theorem via_cons:via (i::p) f=(f i.1,i.2) :: p.via f:=rfl
@[simp] theorem via_append:via (p ++ q) f=p.via f ++ q.via f:=by simp [via]
lemma via_via:(p.via f).via g=p.via (g∘f):=by simp [via,Function.comp_def]
@[simp] theorem weight_nil:weight ([]:Tilt E)=0:=rfl
@[simp] theorem weight_cons:weight (i::p)=i.2+p.weight:=by simp [weight]
@[simp] theorem weight_append:weight (p ++ q)=p.weight+q.weight:=by simp [weight]
@[simp] theorem weight_via:(p.via f).weight=p.weight:=by simp [weight,via,Function.comp_def]
lemma weight_nonneg:0≤p.weight:=by
 induction p with
 | nil => simp
 | cons i p ih => exact (weight_cons p i).symm ▸ add_nonneg i.2.coe_nonneg ih
end
variable (p q:Tilt X) (x y:X) (i:X×ℝ≥0)
@[simp] theorem score_nil:score [] x=0:=rfl
@[simp] theorem score_cons:score (i::p) x=i.2*size (x⊓i.1)+p.score x:=by simp [score]
@[simp] theorem score_append:score (p ++ q) x=p.score x+q.score x:=by simp [score]
@[simp] theorem score_bot:p.score ⊥=0:=by induction p <;> simp_all
lemma score_sub_le:p.score x-p.score y≤p.weight*dirDist x y:=by
 induction p with
 | nil => simp
 | cons i p ih =>
   rw [score_cons,score_cons,weight_cons]
   have:size (x⊓i.1)-size (y⊓i.1)≤dirDist x y:=
    (size_sub_le_dirDist ..).trans (dirDist_inf_right_le ..)
   linarith only [ih,mul_le_mul_of_nonneg_left this i.2.coe_nonneg]
lemma score_mono:Monotone p.score:=by
 intro x y h
 simpa [dirDist_eq_zero.mpr h] using p.score_sub_le x y
lemma score_continuous:Continuous p.score:=by
 induction p with
 | nil => exact continuous_const
 | cons i p ih =>
   simp only [show score (i::p)=_ from funext fun x ↦ score_cons p x i]
   exact ((continuous_size.comp (LengthLattice.lip_inf_right _).continuous).const_mul _).add ih
lemma supermodular:p.score x+p.score y≤p.score (x⊓y)+p.score (x⊔y):=by
 induction p with
 | nil => simp
 | cons i p ih =>
   simp only [score_cons]
   rw [add_add_add_comm, ← mul_add,add_add_add_comm _ (score _ (x⊓y)), ← mul_add]
   refine add_le_add (mul_le_mul_of_nonneg_left ?_ i.2.coe_nonneg) ih
   rw [← size_inf_add_size_sup]
   exact add_le_add (size_mono (le_inf (inf_le_inf inf_le_left inf_le_left)
    (inf_le_of_left_le inf_le_right))) (size_mono <| sup_le
     (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl))
end Tilt
namespace Degree
variable (D:Degree X) (p q:Tilt X)
def tilt:Degree X:=
 D.adjust id continuous_id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) D.rat_top
  p.score p.score_continuous ⟨_,fun _ ↦ p.score_mono le_top⟩ p.supermodular (by simp)
lemma tilt_apply (x:X):D.tilt p x=D x+p.score x:=rfl
@[simp] theorem tilt_rat (x:X):(D.tilt p).Rat x ↔ D.Rat x:=by
 rw [Rat,tilt_apply,WithBot.add_ne_bot,and_iff_left WithBot.coe_ne_bot]
 rfl
variable {D} in
lemma Rat.tilt {x:X} (hx:D.Rat x):(D.tilt p).Rat x:=
 (D.tilt_rat p _).mpr hx
lemma tilt_val {x:X} (hx:D.Rat x):(D.tilt p).val x=D.val x+p.score x:=by
 rw [← WithBot.coe_eq_coe,(hx.tilt p).coe,tilt_apply,WithBot.coe_add,hx.coe]
@[simp] theorem tilt_nil:D.tilt []=D:=by apply Degree.ext; funext x; simp [tilt_apply]
lemma tilt_tilt:(D.tilt p).tilt q=D.tilt (p ++ q):=by
 apply Degree.ext; funext x
 rw [tilt_apply,tilt_apply,tilt_apply,Tilt.score_append,WithBot.coe_add,add_assoc]
end Degree
end CurveBSD.BSD.H.Bundles
end
