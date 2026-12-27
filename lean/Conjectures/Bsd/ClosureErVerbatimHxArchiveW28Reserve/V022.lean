import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V021
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.NumberTheory.Chebyshev

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Explicit proof terms adapted from cadamcat/tate-shafarevich-finiteness-lean4
   at 7f684fc5d47bc2c0db67b59a84d9485c237994bf. -/

open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→small21
namespace OAI.NumberTheory.RankCircuits
noncomputable section
namespace NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v w z
structure Context (Γ:Type u) where
 e:Env Γ
 valid:Stage→(Sample→Γ) → Prop
 ok:∃ j s,valid j s
 sound:∀ {j s},valid j s→Models j e s
 ext:∀ {j s},valid j s → ∀ r:Reidx j,valid r.stage (fun i=>s (r i))
def start:Context Unit where
 e:=empty
 valid _ s:=s=fun _=>()
 ok:=⟨.first,_,rfl⟩
 sound:=by rintro j s rfl;exact models_empty
 ext:=by rintro j s rfl r;rfl
variable {Γ:Type u} {C:Context Γ} {I:Obj.{v}} {a:Γ→Type v}
structure Val (C:Context Γ) {I:Obj.{v}} (x:I) {a:Γ→Type v} (f:∀ t,a t):Prop where
 get:∀ {j s},C.valid j s→Rep j x (fun i=>f (s i))
structure Rel (C:Context Γ) (p:Prop) (q:Γ→Prop):Prop where
 get:∀ {j s},C.valid j s→Tr j p (fun i=>q (s i))
structure Model (C:Context Γ) {Δ:Type v} (e:Env Δ) (f:Γ→Δ):Prop where
 get:∀ {j s},C.valid j s→Models j e (fun i=>f (s i))
def extend (C:Context Γ) {I:Obj.{v}} (x:I)
   {a:Γ→Type v} (h:Val C I a):Context (Sigma a) where
 e:=push Γ a I C.e x
 valid j s:=C.valid j (fun i=>(s i).1)∧Rep j x (fun i=>(s i).2)
 ok:=by
   obtain ⟨j,s,g⟩:=C.ok
   obtain ⟨r,y,t⟩:=(h.get g).exists_rep x
   exact ⟨r.stage,fun i=>⟨s (r i),y i⟩,C.ext g r,t⟩
 sound:=fun h=>models_push _ _ _ _ _ _ _ (C.sound h.1) h.2
 ext:=fun g r=>⟨C.ext g.1 r,g.2.reidx r⟩
lemma here {x:I} {h:Val C I a}:
   Val (extend C x h) x (a:=fun z=>a z.1) (fun z=>z.2):=
 ⟨fun g=>g.2⟩
lemma prev {x:I} {h:Val C I a} {J:Obj.{w}} {y:J}
   {b:Γ→Type w} {f:∀ t,b t} (r:Val C y f):
   Val (extend C x h) y (a:=fun z=>b z.1) (fun z=>f z.1):=
 ⟨fun g=>r.get g.1⟩
lemma constV {α:Type v} {x:α}:
   Val C (std x) (a:=fun _=>α) (fun _=>x):=⟨fun _=>rep_std ..⟩
lemma emptyV:Model C empty (fun _=>()):=⟨fun _=>models_empty⟩
lemma pushV {Δ:Type w} {A:Δ→Type v} {e:Env Δ} {x:I}
   {s:Γ→Δ} {y:∀ t,A (s t)} (he:Model C e s)
   (hx:Val C x (a:=fun t=>A (s t)) y):
   Model C (push Δ A I e x) (fun t=>⟨s t,y t⟩):=
 ⟨fun g=>models_push _ _ _ _ _ _ _ (he.get g) (hx.get g)⟩
lemma typeV {Δ:Type w} {A:Δ→Type v} {e:Env Δ} {s:Γ→Δ}
   (he:Model C e s):Val C (readType Δ A e) (a:=fun _=>Type v) (fun t=>A (s t)):=
 ⟨fun g=>rep_readType _ _ _ _ (he.get g)⟩
lemma dataV {Δ:Type w} {A:Δ→Type v} {e:Env Δ} {s:Γ→Δ}
   {f:∀ t,A t} {h:Fits Δ A f e I} (he:Model C e s):
   Val C (read Δ A f e I h) (a:=fun t=>A (s t)) (fun t=>f (s t)):=
 ⟨fun g=>rep_read _ _ _ _ _ _ _ (he.get g)⟩
lemma propV {Δ:Type w} {p:Δ→Prop} {e:Env Δ} {s:Γ→Δ}
   (he:Model C e s):Rel C (readProp Δ p e) (fun t=>p (s t)):=
 ⟨fun g=>tr_readProp _ _ _ _ (he.get g)⟩
lemma eqV {x y:I} {f g:∀ t,a t} (h:Val C x f) (k:Val C y g):
   Rel C (x=y) (fun t=>f t=g t):=
 ⟨fun w=>(h.get w).eq_iff (k.get w)⟩
lemma andV {p q:Prop} {f g:Γ→Prop} (h:Rel C p f) (k:Rel C q g):
   Rel C (p∧q) (fun t=>f t∧g t):=
 ⟨fun w=>tr_and _ _ _ _ (h.get w) (k.get w)⟩
lemma orV {p q:Prop} {f g:Γ→Prop} (h:Rel C p f) (k:Rel C q g):
   Rel C (p∨q) (fun t=>f t∨g t):=
 ⟨fun w=>tr_or _ _ _ _ (h.get w) (k.get w)⟩
lemma iffV {p q:Prop} {f g:Γ→Prop} (h:Rel C p f) (k:Rel C q g):
   Rel C (p↔q) (fun t=>f t↔g t):=
 ⟨fun w=>tr_iff _ _ _ _ (h.get w) (k.get w)⟩
lemma impV {p q:Prop} {f g:Γ→Prop} (h:Rel C p f) (k:Rel C q g):
   Rel C (p→q) (fun t=>f t→g t):=
 ⟨fun w=>tr_arrow _ _ _ _ (h.get w) (k.get w)⟩
lemma negV {p:Prop} {f:Γ→Prop} (h:Rel C p f):
   Rel C (¬ p) (fun t => ¬ f t):=
 ⟨fun w=>tr_not _ _ (h.get w)⟩
lemma factV {p:Prop} {f:Γ→Prop} (h:Rel C p f):
   Rel C (Fact p) f:=⟨fun w=>tr_fact _ _ (h.get w)⟩
lemma inhabitedV (h:Val C I a):
   Rel C (Nonempty I) (fun t=>Nonempty (a t)):=
 ⟨fun w=>tr_nonempty _ _ (h.get w)⟩
lemma everyV {p:I→Prop} {q:Sigma a→Prop} (h:Val C I a)
   (k:∀ x,Rel (extend C x h) (p x) q):
   Rel C (∀ x,p x) (fun t => ∀ x,q ⟨t,x⟩):=by
 constructor
 intro j s w
 exact tr_all _ _ _ (fun i x=>q ⟨s i,x⟩) (h.get w)
   (fun x r y g=>(k x).get (s:=fun i=>⟨s (r i),y i⟩) ⟨C.ext w r,g⟩)
lemma someV {p:I→Prop} {q:Sigma a→Prop} (h:Val C I a)
   (k:∀ x,Rel (extend C x h) (p x) q):
   Rel C (∃ x,p x) (fun t => ∃ x,q ⟨t,x⟩):=by
 constructor
 intro j s w
 exact tr_ex _ _ _ (fun i x=>q ⟨s i,x⟩) (h.get w)
   (fun x r y g=>(k x).get (s:=fun i=>⟨s (r i),y i⟩) ⟨C.ext w r,g⟩)
structure Image (C:Context Γ) (I:Obj.{v}) where
 ty:Γ→Type v
 val:Val C I ty
structure Claim (C:Context Γ) (p:Prop) where
 test:Γ→Prop
 val:Rel C p test
lemma Claim.use {p:Prop} (d:Claim C p) (proof:∀ s,d.test s):p:=by
 obtain ⟨j,s,g⟩:=C.ok
 exact finish _ _ (d.val.get g) fun i=>proof (s i)
lemma here1 {x:I} {h:Val C I a} {J:Obj.{w}} {y:J}
   {b:Sigma a→Type w} {g:Val (extend C x h) J b}:
   Val (extend (extend C x h) y g) x (a:=fun z=>a z.1.1) (fun z=>z.1.2):=
 ⟨fun s=>s.1.2⟩
lemma here2 {x:I} {h:Val C I a} {J:Obj.{w}} {y:J}
   {b:Sigma a→Type w} {g:Val (extend C x h) J b} {K:Obj.{z}} {k:K}
   {c:Sigma b→Type z} {l:Val (extend (extend C x h) y g) K c}:
   Val (extend (extend (extend C x h) y g) k l) x (a:=fun z=>a z.1.1.1) (fun z=>z.1.1.2):=
 ⟨fun s=>s.1.1.2⟩
lemma laterV {p:Prop} {q r:Γ→Prop} (h:Rel C p r) (e:r=q):Rel C p q:=
 e ▸ h
lemma backV {x:I} {h:Val C I a} {J:Obj.{w}} {y:J}
   {b:Γ→Type w} {f:∀ t,b t} {d:Sigma a→Type w} {z:∀ t,d t}
   (r:Val C y f) (e:(fun t:Sigma a=>b t.1)=d)
   (u:HEq (fun t:Sigma a=>f t.1) z):Val (extend C x h) y z:=by
 subst d
 obtain rfl:=eq_of_heq u
 exact prev r
lemma mapV {α:Type v} {β:Type w} {x:Hy α} {f:Γ→α} {u:α→β}
   (h:Val C x (a:=fun _=>α) f):
   Val C (Lift.map u x) (a:=fun _=>β) (fun t=>u (f t)):=⟨fun g=>Lift.rep_map u (h.get g)⟩
lemma mapV₂ {α:Type v} {β:Type w} {δ:Type z} {x:Hy α} {y:Hy β}
   {f:Γ→α} {k:Γ→β} {u:α→β→δ}
   (h:Val C x (a:=fun _=>α) f) (r:Val C y (a:=fun _=>β) k):
   Val C (Lift.map₂ u x y) (a:=fun _=>δ) (fun t=>u (f t) (k t)):=
 ⟨fun g=>Lift.rep_map₂ u (h.get g) (r.get g)⟩
lemma dataD {Γ:Type u} {C:Context Γ} {I:Obj.{v}} {Δ:Type w} {A:Δ→Type v}
   {e:Env Δ} {s:Γ→Δ} {f:∀ t,A t} {h:Fits Δ A f e I} {b:Γ→Type v} {g:∀ t,b t}
   (he:Model C e s) (q:(fun t=>A (s t))=b) (p:HEq (fun t=>f (s t)) g):
   Val C (read Δ A f e I h) g:=by
 subst b
 obtain rfl:=eq_of_heq p
 exact dataV he
lemma hereD {Γ:Type u} {C:Context Γ} {I:Obj.{v}} {a:Γ→Type v} {x:I} {h:Val C I a}
   {b:Sigma a→Type v} {g:∀ t,b t} (e:(fun t:Sigma a=>a t.1)=b)
   (p:HEq (fun t:Sigma a=>t.2) g):Val (extend C x h) x g:=by
 subst b
 obtain rfl:=eq_of_heq p
 exact here
abbrev im (C:Context Γ) (I:Obj.{v})
   (d:Image C I:=by
     constructor
     repeat' first
       | apply here | apply hereD | apply here1 | apply here2
       | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
       | apply constV | apply emptyV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp only;rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
abbrev ask (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | apply here1 | apply here2
       | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
       | apply constV | apply emptyV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
abbrev ad (C:Context Γ) {I:Obj.{v}} (x:I)
   (d:Image C I:=by exact im _ _):=extend C x d.val
def obj (C:Context Γ) (F:Γ→Type v):Obj.{v}:=readType _ F C.e
def pred (C:Context Γ) (F:Γ→Prop):Prop:=readProp _ F C.e
def Image.pick {I:Obj.{v}} (d:Image C I)
   (f:∀ t,d.ty t):I:=
 read Γ d.ty f C.e I (by
   obtain ⟨j,s,g⟩:=C.ok
   exact fits _ _ _ _ _ _ (C.sound g) (d.val.get g))
end NSA.Pin21
end
open OAI.NumberTheory.RankCircuits.NSA.Pin21
-- OAI.NumberTheory.RankCircuits.Igneous.Job
noncomputable section
namespace Igneous
open NSA Growth ScaleSeq
abbrev Bnd (g x:(fixed ℝ)):=Grow g x 1
variable {x y z g:(fixed ℝ)}
lemma bn (hx:0≤x) (h:x≤y):Grow g x y:=
 Grow.of_abs_le ((abs_of_nonneg hx).le.trans (h.trans (le_abs_self _)))
lemma selfB (x:(fixed ℝ)):Bnd x x:=⟨1,by rw [pow_one,abs_one,mul_one];exact le_max_right ..⟩
lemma Bnd.times (h:Bnd g x) (k:Bnd g y):Bnd g (x*y):=by
 simpa using Grow.mul h k
lemma Bnd.plus (h:Bnd g x) (k:Bnd g y):Bnd g (x+y):=Grow.add h k
lemma Bnd.power (h:Bnd g x) (n:ℕ):Bnd g (x^n):=by simpa using Grow.pow h n
lemma Bnd.down (h:Bnd g y) (p:0≤x) (q:x≤y):Bnd g x:=(bn p q).trans h
lemma Bnd.base (h:Bnd g x) (k:Bnd z g):Bnd z x:=by
 apply Grow.mono_scale h
 unfold scale
 rcases le_total |g| 2 with a|a
 · rw [max_eq_left a];exact ⟨1,by simp⟩
 · rw [max_eq_right a];simpa [Bnd,Grow] using k
lemma Bnd.drop (h:Bnd g x) (p:0<y) (q:Much g 1 y):x<y:=by
 by_contra! a
 exact q (h.down p.le a)
lemma Bnd.gap (h:Bnd g x) (q:Much g 1 y):Much x 1 y:=fun e=>q (Bnd.base e h)
lemma smallNat (g:(fixed ℝ)) (n:ℕ):Bnd g n:=by
 simpa using (Grow.nsmul (g:=g) (1:(fixed ℝ)) n)
lemma qbig (i:ℕ):2<Q i:=by
 exact Bnd.drop (show Bnd 2 (2:(fixed ℝ)) from selfB _) (Q_pos i) (Q_large i).2
lemma qlow (i:ℕ):1≤Q i:=one_le_two.trans (qbig i).le
lemma qB {i j:ℕ} (h:i≤j):Bnd (Q j) (Q i):=
 (selfB _).down (Q_pos _).le (Q_strictMono.monotone h)
lemma hugeP {x:(fixed ℝ)} (p:0<x) (q:Much 2 1 x) (n:ℕ):
   Much 2 (x^n) (x^(n+1)):=by
 rintro ⟨m,h⟩
 rw [pow_succ,abs_mul,mul_comm] at h
 exact q ⟨m,by rw [abs_one,mul_one];exact le_of_mul_le_mul_right h (abs_pos.mpr (pow_ne_zero n p.ne'))⟩
lemma thinLog {a b c:(fixed ℝ)} (i k:ℕ)
   (pa:0<a) (pb:0<b) (pc:0<c)
   (la:hlog a=Q i^k) (lc:hlog c=Q i^(k+2))
   (lo:Q i^(k+1)≤hlog b) (hi:Grow 2 (hlog b) (Q i^(k+1))):
   0<b∧Much a 1 b∧Much b 1 c:=by
 have r:=Q_pos i
 have f:=(Q_large i).2
 have u:=le_self_pow₀ (qlow i) (Nat.succ_ne_zero k)
 have v:=le_self_pow₀ (qlow i) (Nat.succ_ne_zero (k+1))
 refine ⟨pb,log_gap_lt pa pb ?_ (r.trans_le (u.trans lo)) ?_,log_gap_lt pb pc ?_ ?_ ?_⟩
 · rw [la];exact (hugeP r f k).trans_grow (bn (pow_pos r _).le lo)
 · exact f.trans_grow (bn r.le (u.trans lo))
 · rw [lc];exact hi.trans_much (hugeP r f (k+1))
 · rw [lc];exact pow_pos r _
 · rw [lc];exact f.trans_grow (bn r.le v)
lemma bsmall {g x:(fixed ℝ)} (h:Bnd 2 x):Bnd g x:=Grow.weaken h
lemma qpower {i j:ℕ} (h:i<j) (n:ℕ):Q i^n<Q j:=
 ((selfB _).power n).drop (Q_pos _) (Q_gap h)
lemma epU (i):0<expU i:=(expU_large i).1
lemma epJ (i):0<expJ i:=(expJ_large i).1
lemma qU (i j):Bnd (expU j) (Q i):=
 (selfB _).down (Q_pos _).le ((selfB _).drop (epU _) (Q_expU_gap i j).2).le
lemma uJ (i j):Bnd (expJ j) (expU i):=
 (selfB _).down (epU _).le ((selfB _).drop (epJ _) (expU_expJ_gap i j).2).le
lemma pu (i j):Bnd (expJ j) (Q i):=(qU i 0).base (uJ 0 j)
variable (E:EC.Env)
def job:Hy (EC.Job E):=
 (by refine (im (ad start JN) _).pick ?_;rintro ⟨_,JN⟩;exact ⟨max E.C (JN^8),le_max_left ..⟩)
def depthN:(fixed ℕ):=(by refine (im (ad start (job E)) _).pick ?_;rintro ⟨_,uJob⟩;exact uJob.k)
def masterN:(fixed ℕ):=(by refine (im (ad start (job E)) _).pick ?_;rintro ⟨_,uJob⟩;exact uJob.d)
def primeBase:(fixed ℝ):=std (E.ℓ:ℝ)
def master:(fixed ℝ):=masterN E
lemma master_cast:
   (masterN E:(fixed ℝ))=master E:=rfl
lemma depthN_eq:depthN E=JN^8:=by
 have h:((std E.C:(fixed ℕ)):(fixed ℝ))≤J^8:=by
   have:((std E.C:(fixed ℕ)):(fixed ℝ))=std (E.C:ℝ):=by refine (ask start _).use ?_;rintro _;rfl
   rw [this]
   exact (Bnd.drop (grow_std (E.C:ℝ)) (Q_pos 200) (Q_large 200).2).le.trans (le_self_pow₀ (qlow _) (by decide))
 rw [←JN_cast] at h
 unfold depthN job
 revert h;refine (ask (ad start JN) _).use ?_;rintro ⟨_,JN⟩ h
 exact max_eq_right (by exact_mod_cast h)
lemma depthN_cast:
   (depthN E:(fixed ℝ))=J^8:=by
 rw [depthN_eq,←JN_cast]
 refine (ask (ad start JN) _).use ?_;rintro ⟨_,JN⟩;norm_cast
lemma masterN_pos:0<masterN E:=by
 refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩
 exact EC.Job.d_pos _
lemma master_pos:0<master E:=by
 refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩
 exact Nat.cast_pos.mpr (EC.Job.d_pos _)
def primeLog:(fixed ℝ):=hlog (primeBase E)
lemma primeBase_size:
   11≤primeBase E∧Grow (2) (primeBase E) (1):=by
 constructor
 · refine (ask start _).use ?_;rintro _;exact_mod_cast E.ell_large
 · unfold primeBase;exact grow_std _
lemma primeLog_size:
   1≤primeLog E∧Grow (2) (primeLog E) (1):=by
 constructor
 · refine (ask start _).use ?_;rintro _
   change 1≤Real.log (E.ℓ:ℝ)
   rw [←Real.log_exp (1:ℝ)]
   exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans
     (le_trans (by norm_num:_≤(11:ℝ)) (by exact_mod_cast E.ell_large)))
 · have e:primeLog E=std (Real.log E.ℓ):=by refine (ask start _).use ?_;rintro _;rfl
   rw [e];exact grow_std _
lemma log_master:
   hlog (master E)=J^8*primeLog E:=by
 rw [←depthN_cast E]
 refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩
 simp [EC.Job.d,Real.log_pow]
lemma master_size:
   0<master E∧small21 (expJ 6) (1) (master E)∧small21 (master E) (1) (expJ 8):=by
 apply thinLog 200 7 (epJ 6) (master_pos E) (epJ 8) (log_expJ 6) (log_expJ 8)
 · rw [log_master];exact le_mul_of_one_le_right (pow_pos (Q_pos _) _).le (primeLog_size E).1
 · rw [log_master];simpa using (Grow.refl (g:=2) (J^8)).mul (primeLog_size E).2
example:pencilWidth<master E:=by exact (pu 1000000000 6).drop (master_pos E) (master_size E).2.1
example:(master E)^4<expJ 8:=by exact ((selfB _).power 4).drop (epJ 8) (master_size E).2.2
end Igneous
end
-- OAI.NumberTheory.RankCircuits.Place.API
noncomputable section
section
open NumberField Module Filter Real
def adelicCost (K:Type*) [Field K] [NumberField K]:ℝ:=
 100*(1+log (finrank ℚ K))^2+rdLog K
class PlaceAPI:Prop where
 approx {K:Type} [Field K] [NumberField K] (a:Divisor K) (ha:adelicCost K≤a.deg)
   (b:Place K→K) (hb:∀ᶠ v in cofinite,b v=0)
   (hb':∀ {v w:Place K},v.abs=w.abs→b v=b w):
   ∃ x≠0,∀ v:Place K,v.abs (x - b v)≤exp (a v)
 unram_iff {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
   {p:Nat.Primes} (v:FinEmb K p):
   Unram K p ↔ ∀ σ,IsInertia v σ→σ=1
 unram_norm {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
   {p:Nat.Primes} (h:Unram K p) (v:FinEmb K p) {x:K} (hx:‖v x‖ < 1):
   ‖v x‖ ≤ (p.val:ℝ)⁻¹
 frobeniusAt_spec {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
   {p:Nat.Primes} (v:FinEmb K p):
   IsFrobenius v (frobeniusAt v)
 eq_frobeniusAt {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
   {p:Nat.Primes} (h:Unram K p) {v:FinEmb K p} {σ} (hσ:IsFrobenius v σ):
   σ=frobeniusAt v
 frobeniusAt_norm {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
   {p:Nat.Primes} (v:FinEmb K p) (x:K):
   ‖v (frobeniusAt v x)‖=‖v x‖
 diffLog_le (K:Type) [Field K] [NumberField K] [IsGalois ℚ K] (p:Nat.Primes):
   diffLog K p≤log p.val - log ‖(finrank ℚ K:Cp p)‖
 rdLog_le (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
   (s:Finset Nat.Primes) (hs:∀ p,p∉s→Unram K p):
   rdLog K≤log (finrank ℚ K) + ∑ p∈s,log p.val
 exists_split (K:Type) [Field K] [NumberField K] (n:ℕ):
   ∃ p:Nat.Primes,n<p.val ∧ ∃ (v:FinEmb K p) (ρ:𝓞 K →+* ZMod p.val),
     ∀ x:𝓞 K,‖v x - (ρ x).val‖ < 1
variable {K:Type*} [Field K] [NumberField K] {p:Nat.Primes}
lemma diffLog_nonneg (K:Type*) [Field K] [NumberField K] (p:Nat.Primes):
   0≤diffLog K p:=by
 rw [diffLog,cp_norm_int]
 exact div_nonneg (neg_nonneg.mpr (log_nonpos (norm_nonneg _) (Padic.norm_int_le_one _)))
   (by positivity)
lemma Unram.diffLog_eq (h:Unram K p):diffLog K p=0:=by
 rw [diffLog,cp_norm_int_unit.mpr h];simp
lemma cofinite_unram (K:Type*) [Field K] [NumberField K]:
   ∀ᶠ p in cofinite,Unram K p:=by
 filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr (discr_ne_zero K))] with p hp
 rw [Unram,←Int.dvd_natAbs,Int.natCast_dvd_natCast]
 exact cp_norm_nat_unit.mp hp
lemma rdLog_sum (s:Finset Nat.Primes) (hs:∀ p,p∉s→Unram K p):
   rdLog K=∑ p∈s,diffLog K p:=by
 have h:=rat_product_formula (discr K)
 simp only [Rat.cast_intCast] at h
 rw [finsum_eq_sum_of_support_subset _ (s:=s)] at h
 · rw [rdLog,eq_neg_of_add_eq_zero_left h]
   simp [diffLog,←Finset.sum_div]
 · intro p hp
   by_contra hn
   exact hp (by beta_reduce;rw [cp_norm_int_unit.mpr (hs p hn),log_one])
section
variable {F:Type} [Field F] [NumberField F] [PlaceAPI]
lemma Divisor.small (a:Divisor F) (ha:adelicCost F≤a.deg):
   ∃ x≠0,a.Cost x:=by
 simpa only [Cost,sub_zero] using PlaceAPI.approx a ha (fun _=>0) (by simp) (by simp)
lemma exists_num_den (x:F):
   ∃ a b:𝓞 F,b≠0∧(a:F)=b*x ∧
     (∀ σ:Arch F,‖σ a‖ ≤ exp (ht x+adelicCost F)) ∧
     (∀ σ:Arch F,‖σ b‖ ≤ exp (ht x+adelicCost F)):=by
 let r:=ht x+adelicCost F
 obtain ⟨b,hb,h⟩:=(Divisor.arch r - Divisor.bill x).small (by simp [r,Divisor.ht_eq])
 have hbx:=h.mul (Divisor.cost_bill x)
 rw [sub_add_cancel,Divisor.cost_arch] at hbx
 have hb':=Divisor.cost_arch.mp (h.mono (sub_le_self _ (Divisor.bill_nonneg x)))
 refine ⟨⟨_,hbx.1⟩,⟨_,hb'.1⟩,?_,rfl,hbx.2,hb'.2⟩
 exact fun hn=>hb (congrArg Subtype.val hn)
end
end
end
-- OAI.NumberTheory.RankCircuits.Archive.Field
noncomputable section
namespace Igneous
open Igneous NSA Growth ScaleSeq Square
abbrev Job.nf {E:EC.Env} (j:EC.Job E):StationField:=⟨j.K⟩
variable (E:EC.Env)
def field:NF:=(by refine (im (ad start (job E)) _).pick ?_;rintro ⟨_,uJob⟩;exact Job.nf uJob)
lemma field_complex:(pred (ad start (field E)) (by rintro ⟨_,fld⟩;exact NumberField.IsTotallyComplex fld.K)):=by
 refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩;exact inferInstanceAs (NumberField.IsTotallyComplex (EC.Job.K _))
lemma field_i:(pred (ad start (field E)) (by rintro ⟨_,fld⟩;exact ∃ i:fld.K,i^2=-1)):=by
 refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩;exact EC.Job.exists_i _
private lemma deg_est (j:EC.Job E):
   Real.log (Module.finrank ℚ j.K)≤Real.log E.C+E.C*Real.log j.d:=by
 have hc:(0:ℝ)<E.C:=by exact_mod_cast E.C_pos
 have hp:0<E.ℓ:=E.ell.prop.pos
 have hc':=E.C_pos
 have hd:(0:ℝ)<((E.ℓ^j.k:ℕ):ℝ):=by positivity
 unfold EC.Job.d
 rw [←Real.log_pow,←Real.log_mul hc.ne' (pow_pos hd E.C).ne']
 apply Real.log_le_log (by exact_mod_cast Module.finrank_pos)
 have h:=Nat.le_of_dvd (by positivity) j.degree
 rw [pow_mul] at h
 exact_mod_cast h
lemma field_deg:
   0≤hlog (field E).dg∧Grow (2) (hlog (field E).dg) (J^8):=by
 have h:0≤hlog (field E).dg ∧
     hlog (field E).dg≤std (Real.log E.C)+std (E.C:ℝ)*hlog (master E):=by
   have g:=(field E).dg_ge
   revert g;refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩ g
   exact ⟨Real.log_nonneg g,deg_est E _⟩
 refine ⟨h.1,(bn h.1 h.2).trans ?_⟩
 rw [log_master]
 apply Grow.add
 · exact (grow_std (Real.log E.C)).trans (bn zero_le_one (one_le_pow₀ (qlow _)))
 · rw [mul_comm (J^8),←mul_assoc]
   simpa using ((grow_std (E.C:ℝ)).mul (primeLog_size E).2).mul (Grow.refl (g:=2) (J^8))
lemma job_unram [PlaceAPI] (j:EC.Job E) (p:Nat.Primes) (hp:p∉E.bad):
   Unram j.K p:=
 (PlaceAPI.unram_iff (IsAlgClosed.lift (R:=ℚ)).toRingHom).mpr (j.unr hp _)
structure Staff where
 kit:(field E).kits
 kit_mod:(QS 200).Mod ((field E).kitCost kit)
 rd_mod:(QS 200).Mod (field E).rd
 ram (p:HPrime):(field E).Ram p→(pred (ad start p) (by rintro ⟨_,p⟩;exact p∈E.bad))
lemma field_rd [PlaceAPI]:(QS 200).Mod (field E).rd:=by
 have h:(field E).rd ≤
     hlog (field E).dg+std (∑ p∈E.bad,Real.log p.val):=by
   refine (ask (ad start (job E)) _).use ?_;rintro ⟨_,uJob⟩
   exact PlaceAPI.rdLog_le _ _ (job_unram E _)
 have d:Bnd (QS 200).v J:=(QS_cmp 200).2
 exact Bnd.down (((Grow.weaken (field_deg E).2).trans (d.power 8)).add (bsmall (grow_std _)))
   (field E).rd_nonneg h
lemma field_ram [PlaceAPI] (p:HPrime):(field E).Ram p→(pred (ad start p) (by rintro ⟨_,p⟩;exact p∈E.bad)):=by
 refine (ask (ad (ad start (job E)) p) _).use ?_;rintro ⟨⟨_,uJob⟩,p⟩
 intro h
 by_contra hp
 exact job_unram E _ p hp h
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
private lemma fieldDgRep {j:Stage} {k:NF} {a:Sample→StationField} (h:Rep j k a) :
   Rep j k.dg (fun i=>(Module.finrank ℚ (a i).K:ℝ)):=by
 unfold NF.dg
 exact Lift.rep_map _ h
private lemma fieldRdRep {j:Stage} {k:NF} {a:Sample→StationField} (h:Rep j k a) :
   Rep j k.rd (fun i=>rdLog (a i).K):=by
 unfold NF.rd
 exact Lift.rep_map _ h
lemma staffed [PlaceAPI] (hc:Calibrates):Nonempty (Staff E):=by
 obtain ⟨d,hd⟩:=hc
 have h:∃ t:(field E).kits,(field E).kitCost t ≤
     (2+hlog (field E).dg+(field E).rd)^d:=by
   obtain ⟨j,a,h⟩:=exists_rep_hy (field E)
   have f:=h
   have t:Rep j (field E).kits (fun i=>Kit (a i).K) :=
     rep_readType _ (fun ρ:(_:PUnit.{1}) × StationField=>Kit ρ.2.K) _ _
       (models_push _ (fun _=>StationField) (fixed StationField) _ _ _ _ models_empty f)
   choose U hu using fun i=>hd (a i).K
   obtain ⟨w,hw⟩:=t.exists_represented U
   have c:Rep j ((field E).kitCost w) (fun i=>(U i).cost) :=
     rep_read ((ρ:(_:PUnit.{1}) × StationField) × Kit ρ.2.K) (fun _=>ℝ)
       (fun ρ=>ρ.2.cost) _ _ _ _
       (models_push _ (fun ρ:(_:PUnit.{1}) × StationField=>Kit ρ.2.K)
         (field E).kits _ w _ _ (models_push _ (fun _=>StationField) (fixed StationField)
           _ (field E) _ _ models_empty f) hw)
   have l:=Lift.rep_map Real.log (fieldDgRep f)
   exact ⟨w,(ple c (pnp d (pa (pa (rep_std j (2:ℝ)) l) (fieldRdRep f)))).mpr
     (Eventually.of_forall hu)⟩
 obtain ⟨t,ht⟩:=h
 refine ⟨⟨t,?_,field_rd E,field_ram E⟩⟩
 have h0:(QS 200).Mod (2+hlog (field E).dg+(field E).rd):=by
   exact ((selfB 2).weaken.add ((field_deg E).2.weaken.trans
     (Bnd.power (QS_cmp 200).2 8))).add (field_rd E)
 exact Bnd.down (h0.pow d) ((field E).cost_nonneg t) ht
end Igneous
end
-- OAI.NumberTheory.RankCircuits.Spectral.Kernel
noncomputable section
namespace Spectral
open EC Finset
variable {G K:Type*} [AddCommGroup G] [Fintype G] [Field K]
   (χ:Bichar G K)
def kern (u:G→K) (z:G):K:=
 (∑ p,χ z p*u p)/Fintype.card G
lemma abs_chi (v:AbsoluteValue K ℝ) (x y:G):v (χ x y)=1:=by
 rw [←pow_left_inj₀ (v.nonneg _) zero_le_one (Fintype.card_ne_zero (α:=G)),
   ←map_pow,←χ.nsmul_left]
 simp
lemma abs_sum_le (v:AbsoluteValue K ℝ) {I:Type*} (s:Finset I) (f:I→K):
   v (∑ i∈s,f i) ≤ ∑ i∈s,v (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s h ih =>
   rw [sum_insert h,sum_insert h]
   exact (v.add_le ..).trans (add_le_add le_rfl ih)
lemma kern_arch (v:AbsoluteValue K ℝ) (hv:∀ n:ℕ,v n=n)
   {u:G→K} {b} (hu:∀ p,v (u p)≤b) (z):v (kern χ u z)≤b:=by
 rw [kern,map_div₀,hv,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
 refine (abs_sum_le ..).trans ?_
 simp_rw [map_mul,abs_chi,one_mul]
 calc
   _ ≤ ∑ _p:G,b:=sum_le_sum fun p _=>hu p
   _=_:=by simp [mul_comm]
variable [CharZero K]
lemma kern_fin (v:AbsoluteValue K ℝ) (hv:IsNonarchimedean v)
   {u:G→K} {b} (hu:∀ p,v (u p)≤b) (z):v (Fintype.card G*kern χ u z)≤b:=by
 rw [kern,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
 refine (hv.apply_sum_le_sup univ_nonempty).trans (sup'_le _ _ fun p _ => ?_)
 rw [map_mul,abs_chi,one_mul]
 exact hu p
variable {χ} (hp:χ.Perfect)
include hp
lemma kern_inv (u:G→K) (p):∑ z,kern χ u z*χ p z=u p:=by
 classical
 simp_rw [kern,div_mul_eq_mul_div,sum_mul,←sum_div]
 rw [sum_comm]
 have a (z q):χ z q*u q*χ p z=χ p z*χ z q*u q:=by ac_rfl
 simp_rw [a,←sum_mul,hp.orthogonal]
 simp [Nat.cast_ne_zero.mpr Fintype.card_pos.ne']
omit [CharZero K] in
lemma kern_shift (u:G→K) (z x:G):
   kern χ (fun p=>χ p z*u p) x=kern χ u (x - z):=by
 unfold kern
 simp_rw [χ.sub_left,div_eq_mul_inv,←hp.swap _ z,mul_assoc]
lemma kern_char [DecidableEq G] (z x):
   kern χ (fun p=>χ p z) x=if x=z then 1 else 0:=by
 rw [kern,hp.orthogonal]
 split
 · exact div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
 · exact zero_div _
lemma kern_mul (u v:G→K) (z):
   kern χ (fun p=>u p*v p) z=
     ∑ x,kern χ u x*kern χ v (z - x):=by
 calc
   _=(∑ p,χ z p*((∑ x,kern χ u x*χ p x)*v p))/Fintype.card G:=by
     simp_rw [kern_inv hp];rfl
   _=∑ x,kern χ u x*kern χ (fun p=>χ p x*v p) z:=by
     simp_rw [sum_mul,mul_sum]
     rw [sum_comm,sum_div]
     refine sum_congr rfl fun x _ => ?_
     rw [kern.eq_1 _ (fun p=>χ p x*v p),←mul_div_assoc,mul_sum]
     congr 1
     exact sum_congr rfl fun _ _=>by ac_rfl
   _=_:=by simp_rw [kern_shift hp]
end Spectral
end
-- OAI.NumberTheory.RankCircuits.Spectral.Fourier
noncomputable section
namespace Spectral
open EC Finset
structure Shift (G L B:Type*) [AddCommGroup G] where
 go:G→L→L
 color:L→B
 zero:∀ i,go 0 i=i
 add:∀ x y i,go (x+y) i=go x (go y i)
 inv:∀ x i,color (go x i)=color i
namespace Shift
variable {G L B K:Type*} [AddCommGroup G]
   (s:Shift G L B)
@[simp] lemma undo (x i):s.go (-x) (s.go x i)=i:=by
 rw [←s.add,neg_add_cancel,s.zero]
@[simp] lemma redo (x i):s.go x (s.go (-x) i)=i:=by
 rw [←s.add,add_neg_cancel,s.zero]
lemma eq (x i j):i=s.go x j↔s.go (-x) i=j:=by
 constructor
 · rintro rfl;simp
 · rintro rfl;simp
variable [Fintype G] [DecidableEq L] [Field K] (χ:Bichar G K)
def mat (u:B × G→K):Matrix L L K:=.of fun i j =>
 ∑ z,if i=s.go z j then kern χ (fun p=>u (s.color i,p)) z else 0
lemma row (u:B × G→K) (i j):s.mat χ u i j=
   ∑ z,if i=s.go z j then kern χ (fun p=>u (s.color i,p)) z else 0:=rfl
lemma col (u:B × G→K) (i j):s.mat χ u i j=
   ∑ z,if i=s.go z j then kern χ (fun p=>u (s.color j,p)) z else 0:=by
 rw [row]
 refine sum_congr rfl fun z _ => ?_
 split
 · subst i;rw [s.inv]
 · rfl
lemma vec [Fintype L] (u:B × G→K) (v:L→K) (i):
   ∑ j,s.mat χ u i j*v j=
   ∑ z,kern χ (fun p=>u (s.color i,p)) z*v (s.go (-z) i):=by
 simp_rw [row,sum_mul,show ∀ z j,i=s.go z j↔s.go (-z) i=j from fun z j=>s.eq z i j]
 rw [sum_comm]
 simp
lemma row_arch [Fintype L] (v:AbsoluteValue K ℝ)
   (hv:∀ n:ℕ,v n=n) {u:B × G→K} {b}
   (hu:∀ p,v (u p)≤b) (i):
   ∑ j,v (s.mat χ u i j)≤Fintype.card G*b:=by
 simp_rw [row]
 refine (sum_le_sum (fun _ _=>abs_sum_le v _ _)).trans ?_
 rw [sum_comm]
 simp_rw [s.eq _ i,apply_ite v,map_zero,sum_ite_eq,ite_eq_left (mem_univ _)]
 exact (sum_le_sum (fun z _=>kern_arch χ v hv (fun p=>hu (s.color i,p)) z)).trans
   (by simp)
lemma col_arch [Fintype L] (v:AbsoluteValue K ℝ)
   (hv:∀ n:ℕ,v n=n) {u:B × G→K} {b}
   (hu:∀ p,v (u p)≤b) (j):
   ∑ i,v (s.mat χ u i j)≤Fintype.card G*b:=by
 simp_rw [col]
 refine (sum_le_sum (fun _ _=>abs_sum_le v _ _)).trans ?_
 rw [sum_comm]
 simp_rw [apply_ite v,map_zero,sum_ite_eq',ite_eq_left (mem_univ _)]
 exact (sum_le_sum (fun z _=>kern_arch χ v hv (fun p=>hu (s.color j,p)) z)).trans
   (by simp)
lemma mat_add (u v:B × G→K):
   s.mat χ (u+v)=s.mat χ u+s.mat χ v:=by
 ext
 simp [row,kern,mul_add,sum_add_distrib,add_div]
 rw [←sum_add_distrib]
 exact sum_congr rfl fun _ _=>by rw [ite_add_ite,add_zero]
variable [CharZero K] {χ} (hp:χ.Perfect)
include hp
lemma mode (b:B→K) (z:B→G) (i j):
   s.mat χ (fun x=>b x.1*χ x.2 (z x.1)) i j=
   if i=s.go (z (s.color i)) j then b (s.color i) else 0:=by
 classical
 have k (a:B) (x):
     kern χ (fun p=>b a*χ p (z a)) x=if x=z a then b a else 0:=by
   have r:=congrArg (b a*·) (kern_char hp (z a) x)
   simpa [kern,←mul_div_assoc,mul_sum,mul_left_comm] using r
 simp_rw [row,k]
 rw [sum_eq_single (z (s.color i))]
 · simp
 · intros;simp [*]
 · simp
lemma color_mat (b:B→K):
   s.mat χ (fun x=>b x.1)=Matrix.diagonal (b ∘ s.color):=by
 ext i j
 simpa [Matrix.diagonal_apply,s.zero] using s.mode hp b (fun _=>0) i j
lemma wave (z:G) (i j):
   s.mat χ (fun x=>χ x.2 z) i j=if i=s.go z j then 1 else 0:=by
 simpa using s.mode hp (fun _=>1) (fun _=>z) i j
variable [Fintype L]
lemma mat_mul (u v:B × G→K):
   s.mat χ (u*v)=s.mat χ u*s.mat χ v:=by
 ext i j
 rw [Matrix.mul_apply,s.vec χ u (fun k=>s.mat χ v k j)]
 simp_rw [row,Pi.mul_apply,kern_mul hp,s.inv]
 have hite (P:Prop) [Decidable P] (f:G→K):
     (if P then ∑ x,f x else 0)=∑ x,if P then f x else 0:=by
   split <;> simp [*]
 simp_rw [hite]
 rw [sum_comm]
 refine sum_congr rfl fun x _ => ?_
 rw [mul_sum]
 refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
 have go:s.go (-x) i=s.go (z - x) j↔i=s.go z j:=by
   rw [←s.eq x,←s.add,add_sub_cancel]
 simp [go]
def spec:Spectrum K L (B × G) where
 mat:={
   toFun:=s.mat χ
   map_zero':=(s.color_mat hp (fun _=>0)).trans Matrix.diagonal_zero
   map_add':=s.mat_add χ
   map_one':=(s.color_mat hp (fun _=>1)).trans Matrix.diagonal_one
   map_mul':=s.mat_mul hp
   commutes' r:=by
     rw [Matrix.algebraMap_eq_diagonal]
     exact s.color_mat hp (fun _=>r)
 }
 den:=Fintype.card G
 den_pos:=Fintype.card_pos
 arch v hv _ _ hu i:=⟨s.row_arch χ v hv hu i,s.col_arch χ v hv hu i⟩
 fin v hv u _ hu i j:=by
   change v (_*s.mat χ u i j)≤_
   rw [row,mul_sum]
   refine (hv.apply_sum_le_sup univ_nonempty).trans (sup'_le _ _ fun z _ => ?_)
   split
   · exact kern_fin χ v hv (fun p=>hu (s.color i,p)) z
   · rw [mul_zero,map_zero];exact (v.nonneg _).trans (hu (s.color i,z))
@[simp] lemma spec_mat (u):(s.spec hp).mat u=s.mat χ u:=rfl
@[simp] lemma spec_den:(s.spec hp).den=Fintype.card G:=rfl
end Shift
end Spectral
end
-- OAI.NumberTheory.RankCircuits.Spectral.Change
noncomputable section
namespace Spectral
open EC Finset
variable {G H K:Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
   [Field K] [CharZero K] {χ:Bichar G K} {ψ:Bichar H K}
lemma kern_affine [DecidableEq G] (hx:χ.Perfect) (hy:ψ.Perfect)
   (p:G→H) (f:H→G) (c:H→K)
   (h:∀ x z,ψ (p x) z=c z*χ x (f z))
   {u:G→K} {v:H→K} (hu:∀ x,u x=v (p x)) (y):
   kern χ u y=∑ z,if y=f z then kern ψ v z*c z else 0:=by
 have e x:u x=∑ z,(kern ψ v z*c z)*χ x (f z):=by
   simp_rw [mul_assoc,←h,kern_inv hy,hu]
 rw [kern]
 simp_rw [e,mul_sum]
 rw [sum_comm,sum_div]
 refine sum_congr rfl fun z _ => ?_
 simp_rw [mul_left_comm (χ y _) (kern ψ v z*c z)]
 rw [←mul_sum,hx.orthogonal]
 split
 · exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
 · simp
namespace Shift
variable {L M B C:Type*} [DecidableEq L] [DecidableEq M]
   {s:Shift G L B} {t:Shift H M C}
lemma row_affine (hx:χ.Perfect) (hy:ψ.Perfect)
   (p:G→H) (f:H→G) (c:H→K)
   (h:∀ x z,ψ (p x) z=c z*χ x (f z))
   {u:B × G→K} {v:H→K} {i:L}
   (hu:∀ x,u (s.color i,x)=v (p x)) (j):
   s.mat χ u i j=∑ z,if i=s.go (f z) j then kern ψ v z*c z else 0:=by
 classical
 have hite (P:Prop) [Decidable P] (g:H→K):
     (if P then ∑ x,g x else 0)=∑ x,if P then g x else 0:=by
   split <;> simp [*]
 simp_rw [row,kern_affine hx hy p f c h (u:=fun x=>u (s.color i,x)) hu,hite]
 rw [sum_comm]
 refine sum_congr rfl fun z _ => ?_
 rw [sum_eq_single (f z)]
 · simp
 · intro y _ hy;simp [hy]
 · simp
lemma compare (hx:χ.Perfect) (hy:ψ.Perfect)
   (p:G→H) (f:H→G)
   (h:∀ x z,ψ (p x) z=χ x (f z))
   {u:B × G→K} {v:C × H→K} {i j:L} {k l:M}
   (hu:∀ x,u (s.color i,x)=v (t.color k,p x))
   (hs:∀ z,i=s.go (f z) j↔k=t.go z l):
   s.mat χ u i j=t.mat ψ v k l:=by
 have h':∀ x z,ψ (p x) z=1*χ x (f z):=by simp [h]
 rw [row_affine hx hy p f (fun _=>1) h' (v:=fun x=>v (t.color k,x)) hu,row]
 simp [hs]
end Shift
end Spectral
end
-- OAI.NumberTheory.RankCircuits.Freeze.Keys
noncomputable section
namespace Igneous.Freeze.Keys
open EC Spectral Matrix
variable {E:Env}
variable (J:Job E)
abbrev Button (E:Env):=Fin E.r ⊕ Fin 2
abbrev Pad:=Fin E.r→Grid J.d
abbrev Board:=Button E→Grid J.d
abbrev Action (L:Type*):=Shift (Board J) L Unit
def pad (p:Board J):Pad J:=p ∘ Sum.inl
def shear (p:Board J):Grid J.d →+ Grid J.d:=J.doStrut.symm (p ∘ Sum.inr)
def join (a:Pad J) (f:Grid J.d →+ Grid J.d):Board J:=
 Sum.elim a (J.doStrut f)
lemma pad_add (p q:Board J):pad J (p+q)=pad J p+pad J q:=rfl
lemma shear_add (p q:Board J):shear J (p+q)=shear J p+shear J q:=
 J.doStrut.symm.map_add (p ∘ Sum.inr) (q ∘ Sum.inr)
@[simp] lemma pad_zero:pad J 0=0:=rfl
@[simp] lemma shear_zero:shear J 0=0:=J.doStrut.symm.map_zero
lemma pad_zsmul (p:Board J) (k:ℤ):pad J (k•p)=k•pad J p:=rfl
lemma shear_zsmul (p:Board J) (k:ℤ):shear J (k•p)=k•shear J p:=
 map_zsmul J.doStrut.symm k (p ∘ Sum.inr)
@[simp] lemma pad_join (a f):pad J (join J a f)=a:=rfl
@[simp] lemma shear_join (a f):shear J (join J a f)=f:=
 J.doStrut.symm_apply_apply f
def tone:Bichar (Board J) J.K:=J.bow.pi _
lemma tone_perfect:(tone J).Perfect:=J.bow_perfect.pi _
lemma tone_join (p:Board J) (a f):
   tone J p (join J a f)=(∏ i,J.bow (pad J p i) (a i))*
     ∏ i,J.bow (p (.inr i)) (f (J.strut i)):=by
 rw [tone,Bichar.pi_apply,Fintype.prod_sum_type];rfl
lemma board_card:Fintype.card (Board J)=(J.d^2)^(E.r+2):=by
 simp [Board,Grid.card,Button]
def gauge (y:Fin E.r→Z) (σ:J.Gal):Board J:=
 join J (fun i=>J.drift σ⁻¹ (pr (y i))) (J.strain σ⁻¹).toAddMonoidHom
def chip (q:Board J) (p:Board J):J.K:=tone J p q
lemma chip_add (q s:Board J):chip J (q+s)=chip J q*chip J s:=
 funext fun p=>(tone J).right p q s
lemma chip_ne (q p:Board J):chip J q p≠0:=(tone J).nz p q
def mark (c:ℕ) (y:Fin E.r→Z) (p:Board J):J.K:=
 ∏ i,J.gate c (y i) (pad J p i)
lemma mark_ne (c:ℕ) {y:Fin E.r→Z} (h:∀ i,pr (y i)∈J.main)
   (p:Board J):mark J c y p≠0:=
 Finset.prod_ne_zero_iff.mpr (fun i _=>J.gate_ne _ (h i) _)
@[simp] lemma mark_zero (c:ℕ):mark J c 0=1:=by
 funext;simp [mark]
def tilt (c:ℕ) (y:Fin E.r→Z) (σ:J.Gal) (j:ℤ):Board J→J.K:=
 chip J (j•gauge J y σ)*mark J c (j•y)
lemma tilt_ne (c:ℕ) {y:Fin E.r→Z} (h:∀ i,pr (y i)∈J.main)
   (σ:J.Gal) (j:ℤ) (p:Board J):
   tilt J c y σ j p≠0:=
 mul_ne_zero (chip_ne _ _ _) (mark_ne _ _ (by
   intro i;rw [Pi.smul_apply,map_zsmul];exact J.main.zsmul_mem (h i) _) _)
@[simp] lemma chip_zero:chip J 0=1:=by funext;simp [chip]
@[simp] lemma tilt_zero (c:ℕ) (y:Fin E.r→Z) (σ:J.Gal):
   tilt J c y σ 0=1:=by simp [tilt]
def sense (v:Fin E.r→ℤ) (p:Board J):Grid J.d:=
 ∑ i,v i•pad J p i
def listen (c:ℕ) (v:Fin E.r→ℤ) (t:Grid J.d→J.K) (p:Board J):J.K:=
 t (c•sense J v p)
variable {J} {L:Type*} (A:Action J L)
open Classical in
def mat (u:Board J→J.K):Matrix L L J.K:=
 Shift.mat A (tone J) (fun p=>u p.2)
section
variable [DecidableEq L]
lemma mat_eq (u:Board J→J.K):
   mat A u=Shift.mat A (tone J) (fun p=>u p.2):=by
 rename_i d
 have e:d=Classical.typeDecidableEq _:=Subsingleton.elim ..
 subst d;rfl
lemma mat_chip (q:Board J) (i j:L):
   mat A (chip J q) i j=if i=A.go q j then 1 else 0:=by
 rw [mat_eq];exact A.wave (tone_perfect J) q i j
@[simp] lemma mat_one:mat A 1=1:=by
 ext i j;rw [←chip_zero,mat_chip,A.zero,Matrix.one_apply]
variable [Fintype L]
def spec:Spectrum J.K L (Board J):=
 (A.spec (tone_perfect J)).map Prod.snd
lemma spec_mat (u:Board J→J.K):
   (spec A).mat u=mat A u:=(mat_eq ..).symm
lemma spec_den:(spec A).den=(J.d^2)^(E.r+2):=
 board_card J
end
lemma mat_mul [Fintype L] (u v:Board J→J.K):
   mat A (u*v)=mat A u*mat A v:=by
 classical
 rw [←spec_mat,map_mul,spec_mat,spec_mat]
lemma mat_inv_right [Fintype L] [DecidableEq L] (u:Board J→J.K)
   (h:∀ p,u p≠0):mat A u*mat A u⁻¹=1:=by
 rw [←mat_mul,←mat_one A]
 congr 1;funext p;exact mul_inv_cancel₀ (h p)
lemma mat_comm [Fintype L] (u v:Board J→J.K):
   mat A u*mat A v=mat A v*mat A u:=by
 rw [←mat_mul,mul_comm u,mat_mul]
lemma mat_tilt [Fintype L] (c:ℕ) (y:Fin E.r→Z) (σ:J.Gal) (j:ℤ):
   mat A (tilt J c y σ j)=
     mat A (chip J (j•gauge J y σ))*mat A (mark J c (j•y)):=
 mat_mul ..
lemma mulVec_chip [Fintype L] (q:Board J) (x:L→J.K) (i:L):
   (mat A (chip J q) *ᵥ x) (A.go q i)=x i:=by
 classical
 simp [mulVec,dotProduct,mat_chip,A.eq]
end Igneous.Freeze.Keys
end
-- OAI.NumberTheory.RankCircuits.Igneous.Rack
noncomputable section
namespace Igneous
open NSA Growth ScaleSeq Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
structure RadioCfg where
 echoes:ℕ
 flips:ℕ
 slips:ℕ
 rooms:ℕ
 aepBatch:ℕ
 replicas:ℕ
 dirty:ℕ
def radioCfg:Hy RadioCfg:=
 (by refine (im (ad (ad (ad (ad (ad (ad (ad start (QN 890)) (QN 975)) (QN 1100000)) (QN 995)) (QN 1400000)) (SlackN 690000000)) (QN 50000)) _).pick ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,eN⟩,fN⟩,sN⟩,rN⟩,bN⟩,nN⟩,dirtyN⟩;exact ⟨eN,fN,sN,rN,bN,nN,dirtyN⟩)
structure Rack where
 levels:ℕ
 copies:ℕ
 markers:ℕ
 breadth:ℕ
 width:ℕ
 batch:ℕ
 radio:RadioCfg
namespace Rack
variable (r:Rack)
abbrev Level:=Fin r.levels
abbrev Copy:=Fin r.copies
abbrev Row:=r.Level × Bool × r.Copy
abbrev Marker:=Fin r.markers
def slots:=2*r.width+2
abbrev BitSlot:=Fin r.slots
abbrev Mask:=Fin r.breadth
abbrev Bit:=r.BitSlot × r.Mask × Fin r.batch × Bool
abbrev Col:=r.Marker ⊕ r.Bit
abbrev Axis:=r.Row × r.Col
end Rack
def rack:Hy Rack :=
 Lift.map₂ (fun f x=>f x) (Lift.map₂ (fun f x=>f x) (Lift.map₂ (fun f x=>f x) (Lift.map₂ (fun f x=>f x) (Lift.map₂ (fun f x=>f x) (Lift.map₂ Rack.mk JN copiesN) mN) breadthN) WN) (QN 500)) radioCfg
def levelCount:fixed ℕ:=Lift.map Rack.levels rack
def copyCount:fixed ℕ:=Lift.map Rack.copies rack
def markerCount:fixed ℕ:=Lift.map Rack.markers rack
def maskCount:fixed ℕ:=Lift.map Rack.breadth rack
def widthCount:fixed ℕ:=Lift.map Rack.width rack
def batchCount:fixed ℕ:=Lift.map Rack.batch rack
def slotCount:fixed ℕ:=Lift.map Rack.slots rack
private lemma rack_values :
   levelCount=JN∧copyCount=copiesN∧markerCount=mN∧maskCount=breadthN∧widthCount=WN∧batchCount=(QN 500):=by
 obtain ⟨j,a0,a1,h0,h1⟩:=pair_rep_hy JN copiesN
 obtain ⟨r2,a2,h2⟩:=(rep_std j ℕ).exists_rep mN
 obtain ⟨r3,a3,h3⟩:=(rep_std r2.stage ℕ).exists_rep breadthN
 obtain ⟨r4,a4,h4⟩:=(rep_std r3.stage ℕ).exists_rep WN
 obtain ⟨r5,a5,h5⟩:=(rep_std r4.stage ℕ).exists_rep (QN 500)
 obtain ⟨r6,a6,h6⟩:=(rep_std r5.stage RadioCfg).exists_rep radioCfg
 let p5:=r5.comp r6
 let p4:=r4.comp p5
 let p3:=r3.comp p4
 let p2:=r2.comp p3
 have r:=Lift.rep_map₂ (fun f x=>f x) (Lift.rep_map₂ (fun f x=>f x) (Lift.rep_map₂ (fun f x=>f x) (Lift.rep_map₂ (fun f x=>f x) (Lift.rep_map₂ (fun f x=>f x) (Lift.rep_map₂ Rack.mk (h0.reidx p2) (h1.reidx p2)) (h2.reidx p3)) (h3.reidx p4)) (h4.reidx p5)) (h5.reidx r6)) h6
 exact ⟨(Lift.rep_map Rack.levels r).unique (h0.reidx p2),
   (Lift.rep_map Rack.copies r).unique (h1.reidx p2),
   (Lift.rep_map Rack.markers r).unique (h2.reidx p3),
   (Lift.rep_map Rack.breadth r).unique (h3.reidx p4),
   (Lift.rep_map Rack.width r).unique (h4.reidx p5),
   (Lift.rep_map Rack.batch r).unique (h5.reidx r6)⟩
lemma levelCount_eq:levelCount=JN:=rack_values.1
lemma copyCount_eq:copyCount=copiesN:=rack_values.2.1
lemma markerCount_eq:markerCount=mN:=rack_values.2.2.1
lemma maskCount_eq:maskCount=breadthN:=rack_values.2.2.2.1
lemma widthCount_eq:widthCount=WN:=rack_values.2.2.2.2.1
lemma batchCount_eq:batchCount=(QN 500):=rack_values.2.2.2.2.2
lemma slotCount_eq:slotCount=2*widthCount+2:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy rack
 have t:=rep_std j (2:ℕ)
 exact (Lift.rep_map Rack.slots h).unique (pa (pm t (Lift.rep_map Rack.width h)) t)
lemma levelCount_cast :
   (levelCount:(fixed ℝ))=J:=by rw [levelCount_eq];exact JN_cast
lemma copyCount_cast :
   (copyCount:(fixed ℝ))=copies:=by rw [copyCount_eq];exact copiesN_cast
lemma markerCount_cast :
   (markerCount:(fixed ℝ))=m:=by rw [markerCount_eq];exact mN_cast
lemma maskCount_cast :
   (maskCount:(fixed ℝ))=breadth:=by rw [maskCount_eq];exact breadthN_cast
lemma widthCount_cast :
   (widthCount:(fixed ℝ))=W:=by rw [widthCount_eq];exact WN_cast
lemma batchCount_cast :
   (batchCount:(fixed ℝ))=Q 500:=by rw [batchCount_eq];exact QN_cast _
lemma slotCount_cast :
   (slotCount:(fixed ℝ))=2*W+2:=by
 rw [←widthCount_cast,slotCount_eq]
 rw [hnatCast_add,hnatCast_mul];simp
abbrev Level:=HFin levelCount
abbrev Copy:=HFin copyCount
abbrev Marker:=HFin markerCount
abbrev Mask:=HFin maskCount
abbrev Batch:=HFin batchCount
abbrev BitSlot:=HFin slotCount
abbrev Row:=(ProdObj Level (ProdObj (fixed Bool) Copy))
abbrev Bit:=(ProdObj BitSlot (ProdObj Mask (ProdObj Batch (fixed Bool))))
def Col:Obj:=(obj (ad start rack) (by rintro ⟨_,rk⟩;exact rk.Col))
abbrev Axis:=(ProdObj Row Col)
instance:HFinite Col:=by refine (ask (ad start rack) _).use ?_;rintro ⟨_,rk⟩;infer_instance
def rowLevel (r:Row):Level:=ifst r
def rowBit (r:Row):Hy Bool:=ifst (isnd r)
def rowCopy (r:Row):Copy:=isnd (isnd r)
def bitSlot (b:Bit):BitSlot:=ifst b
def row (i:Level) (b:Hy Bool) (c:Copy):Row:=ipair i (ipair b c)
def markCol (k:Marker):Col:=(by refine (im (ad (ad start rack) k) _).pick ?_;rintro ⟨⟨_,rk⟩,k⟩;exact Sum.inl k)
def bitCol (b:Bit):Col:=(by refine (im (ad (ad start rack) b) _).pick ?_;rintro ⟨⟨_,rk⟩,b⟩;exact Sum.inr b)
section
variable (i:Level) (b:Hy Bool) (c:Copy)
@[simp] lemma rowLevel_row:rowLevel (row i b c)=i:=by simp [rowLevel,rowBit,rowCopy,row]
@[simp] lemma rowBit_row:rowBit (row i b c)=b:=by simp [rowLevel,rowBit,rowCopy,row]
@[simp] lemma rowCopy_row:rowCopy (row i b c)=c:=by simp [rowLevel,rowBit,rowCopy,row]
@[simp] lemma row_eta (r:Row):row (rowLevel r) (rowBit r) (rowCopy r)=r:=by
 simp [rowLevel,rowBit,rowCopy,row]
@[simp] lemma row_inj (i':Level) (b':Hy Bool) (c':Copy):
   row i b c=row i' b' c' ↔ i=i' ∧ b=b' ∧ c=c':=by
 constructor
 · intro h
   exact ⟨by simpa using congrArg rowLevel h,by simpa using congrArg rowBit h,
     by simpa using congrArg rowCopy h⟩
 · rintro ⟨rfl,rfl,rfl⟩;rfl
end
lemma col_cases (u:Col):
   (∃ k:Marker,u=markCol k)∨(∃ b:Bit,u=bitCol b):=by
 refine (ask (ad (ad start rack) u) _).use ?_;rintro ⟨⟨_,rk⟩,u⟩
 cases u with
 | inl k=>exact Or.inl ⟨k,rfl⟩
 | inr b=>exact Or.inr ⟨b,rfl⟩
@[simp] lemma markCol_inj {k k':Marker}:
   markCol k=markCol k' ↔ k=k':=by refine (ask (ad (ad (ad start rack) k) k') _).use ?_;rintro ⟨⟨⟨_,rk⟩,k⟩,k'⟩;simp
@[simp] lemma bitCol_inj {b b':Bit}:
   bitCol b=bitCol b' ↔ b=b':=by refine (ask (ad (ad (ad start rack) b) b') _).use ?_;rintro ⟨⟨⟨_,rk⟩,b⟩,b'⟩;simp
@[simp] lemma markCol_ne_bitCol (k:Marker) (b:Bit):markCol k≠bitCol b:=by
 refine (ask (ad (ad (ad start rack) k) b) _).use ?_;rintro ⟨⟨⟨_,rk⟩,k⟩,b⟩;simp
lemma row_card:hcard Row=levelCount*(2*copyCount):=by
 refine (ask (ad start rack) _).use ?_;rintro ⟨_,rk⟩
 simp
lemma col_card:hcard Col=markerCount+slotCount*(maskCount*(batchCount*2)):=by
 refine (ask (ad start rack) _).use ?_;rintro ⟨_,rk⟩
 simp
lemma row_card_bound:(hcard Row:(fixed ℝ))<Q 451:=by
 rw [row_card,hnatCast_mul,hnatCast_mul]
 norm_num
 rw [levelCount_cast,copyCount_cast]
 exact ((qB (show 200≤450 by decide)).times
   ((bsmall (selfB 2)).times (selfB _))).drop (Q_pos _) (Q_gap (by decide))
lemma col_card_bound:(hcard Col:(fixed ℝ))<Q 501:=by
 rw [col_card,hnatCast_add]
 simp only [hnatCast_mul]
 norm_num
 rw [markerCount_cast,slotCount_cast,maskCount_cast,batchCount_cast]
 have b:Bnd (Q 500) 2:=bsmall (selfB 2)
 have m0:=selfB (Q 500)
 have w:Bnd (Q 500) W:=(qB (show 0≤500 by decide)).power _
 exact ((m0.power 1000).plus (((b.times w).plus b).times
   ((m0.power 5).times (m0.times b)))).drop (Q_pos _) (Q_gap (by decide))
lemma levelCount_pos:0<levelCount:=by rw [levelCount_eq];exact QN_pos _
lemma copyCount_pos:0<copyCount:=by rw [copyCount_eq];exact QN_pos _
lemma markerCount_pos:0<markerCount:=by rw [markerCount_eq];exact powerN_pos ..
lemma slotCount_pos:0<slotCount:=by rw [slotCount_eq];refine (ask (ad start widthCount) _).use ?_;rintro ⟨_,wid⟩;positivity
lemma batchCount_pos:0<batchCount:=by rw [batchCount_eq];exact QN_pos _
lemma maskCount_pos:0<maskCount:=by rw [maskCount_eq];exact powerN_pos ..
end Igneous
namespace Igneous
open NSA Growth ScaleSeq
private lemma finTests {n:(fixed ℕ)} (h:BelowHorizon n):Testable (HFin n):=by
 rw [testable_iff_card]
 have e:hcard (HFin n)=n:=by refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩;simp
 rw [e]
 exact (selfB horizonH).down (trop_hnatCast _) ((selfB _).drop horizon_inf.1 h).le
instance:Testable Level:=finTests (by rw [levelCount_cast];exact Q_below _)
instance:Testable Copy:=finTests (by rw [copyCount_cast];exact Q_below _)
instance:Testable Marker:=finTests (by rw [markerCount_cast];exact ((selfB _).power 1000).gap (Q_below 500))
instance:Testable Mask:=finTests (by rw [maskCount_cast];exact ((selfB _).power 5).gap (Q_below 500))
instance:Testable Batch:=finTests (by rw [batchCount_cast];exact Q_below _)
instance:Testable BitSlot:=finTests (by rw [slotCount_cast];have b:Bnd U 2:=bsmall (selfB 2);exact ((b.times ((selfB _).power 1024)).plus b).gap (Q_below 0))
instance:Testable Col:=by
 rw [testable_iff_card]
 have:0≤(hcard Col:(fixed ℝ)):=by refine (ask (ad start rack) _).use ?_;rintro ⟨_,rk⟩;positivity
 exact (selfB _).down this (col_card_bound.le.trans ((selfB _).drop horizon_inf.1 (Q_below 501)).le)
instance:Testable (fixed Bool):=by
 rw [testable_iff_card]
 have c:(hcard (fixed Bool):(fixed ℝ))=2:=by refine (ask start _).use ?_;rintro _;simp
 rw [c];exact bsmall (selfB 2)
example:Testable Row:=inferInstance
example:Testable Bit:=inferInstance
end Igneous
end
-- OAI.NumberTheory.RankCircuits.Igneous.Deck
noncomputable section
namespace Igneous
open NSA Growth ScaleSeq
abbrev crR:=ad start rack
abbrev crE (E:EC.Env):=ad start (job E)
abbrev crJ (E:EC.Env):=ad crR (job E)
namespace Rack
variable {E:EC.Env}
variable (r:Rack) (u:EC.Job E)
def stride:=if 12*r.levels*r.width^8≤u.k then r.width^8 else 0
def step:=E.ℓ^(r.stride u)
def cut (i:r.Level):=(r.step u)^(12*i.val)
def height (i:r.Level):=u.k - 12*i.val*r.stride u
def side (i:r.Level):=E.ℓ^r.height u i
lemma stride_le:12*r.levels*r.stride u≤u.k:=by
 unfold stride
 split
 · assumption
 · simp
lemma stride_le' (i:r.Level):12*i.val*r.stride u≤u.k:=
 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ i.isLt.le)).trans (r.stride_le u)
lemma cut_pow (i:r.Level):r.cut u i=E.ℓ^(12*i.val*r.stride u):=by
 rw [cut,step,←pow_mul,mul_comm]
lemma side_cut (i:r.Level):r.side u i*r.cut u i=u.d:=by
 rw [side,height,cut_pow,←pow_add,Nat.sub_add_cancel (r.stride_le' u i)]
 rfl
instance:NeZero (r.step u):=⟨(pow_pos E.ell.prop.pos _).ne'⟩
instance (i:r.Level):NeZero (r.side u i):=⟨(pow_pos E.ell.prop.pos _).ne'⟩
instance (i:r.Level):NeZero (r.cut u i):=by unfold cut;infer_instance
end Rack
variable (E:EC.Env)
def strideN:(fixed ℕ):=
 (by refine (im (crJ E) _).pick ?_;rintro ⟨⟨_,rk⟩,uJob⟩;exact rk.stride uJob)
def stride:(fixed ℝ):=strideN E
lemma stride_cast:
   (strideN E:(fixed ℝ))=stride E:=rfl
def stepN:(fixed ℕ):=
 (by refine (im (crJ E) _).pick ?_;rintro ⟨⟨_,rk⟩,uJob⟩;exact rk.step uJob)
def step:(fixed ℝ):=stepN E
lemma step_cast:
   (stepN E:(fixed ℝ))=step E:=rfl
def cutN (i:Level):(fixed ℕ):=
 (by refine (im (ad (crJ E) i) _).pick ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,i⟩;exact rk.cut uJob i)
def cut (i:Level):(fixed ℝ):=cutN E i
lemma cut_cast (i:Level):
   (cutN E i:(fixed ℝ))=cut E i:=rfl
def sideN (i:Level):(fixed ℕ):=
 (by refine (im (ad (crJ E) i) _).pick ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,i⟩;exact rk.side uJob i)
def side (i:Level):(fixed ℝ):=sideN E i
lemma side_cast (i:Level):
   (sideN E i:(fixed ℝ))=side E i:=rfl
def heightN (i:Level):(fixed ℕ):=
 (by refine (im (ad (crJ E) i) _).pick ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,i⟩;exact rk.height uJob i)
def height (i:Level):(fixed ℝ):=heightN E i
lemma height_cast (i:Level):
   (heightN E i:(fixed ℝ))=height E i:=rfl
def level (i:Level):(fixed ℝ):=hval i
lemma strideN_eq:strideN E=widthCount^8:=by
 have h:
     12*(levelCount:(fixed ℝ))*(widthCount:(fixed ℝ))^8≤(depthN E:(fixed ℝ)):=by 
       rw [levelCount_cast,widthCount_cast,depthN_cast]
       have h:12*W^8<J:=
         ((smallNat U 12).times (((selfB U).power 1024).power 8)).drop
           (Q_pos 200) (Q_gap (by decide))
       rw [mul_right_comm]
       exact (mul_le_mul_of_nonneg_right h.le (Q_pos 200).le).trans
         (by rw [←sq];exact pow_le_pow_right₀ (qlow _) (by decide))
 revert h;refine (ask (crJ E) _).use ?_;rintro ⟨⟨_,rk⟩,uJob⟩ h
 exact ite_eq_left (by exact_mod_cast h)
lemma stride_eq:stride E=W^8:=by
 rw [←stride_cast,strideN_eq,←widthCount_cast]
 refine (ask (ad start widthCount) _).use ?_;rintro ⟨_,wid⟩;norm_cast
lemma side_cut (i:Level):side E i*cut E i=master E:=by
 refine (ask (ad (crJ E) i) _).use ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,i⟩;exact_mod_cast Rack.side_cut ..
lemma level_range (i:Level):
   0≤level i∧level i<J:=by
 rw [←levelCount_cast]
 refine (ask (ad crR i) _).use ?_;rintro ⟨⟨_,rk⟩,i⟩
 exact ⟨Nat.cast_nonneg _,Nat.cast_lt.mpr i.isLt⟩
lemma height_eq (i:Level):
   height E i=J^8 - 12*level i*stride E:=by
 rw [←depthN_cast E]
 refine (ask (ad (crJ E) i) _).use ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,i⟩
 change (rk.height uJob i:ℝ)=(uJob.k:ℝ)-12*(i.val:ℝ)*rk.stride uJob
 rw [Rack.height,Nat.cast_sub (Rack.stride_le' ..)]
 norm_cast
lemma log_step:
   hlog (step E)=stride E*primeLog E:=by
 refine (ask (crJ E) _).use ?_;rintro ⟨⟨_,rk⟩,uJob⟩
 simp [Rack.step,Real.log_pow]
lemma step_size:
   0<step E∧small21 (expU 8190) (1) (step E)∧small21 (step E) (1) (expU 8192):=by
 have p:0<step E:=by refine (ask (crJ E) _).use ?_;rintro ⟨⟨_,rk⟩,uJob⟩;exact Nat.cast_pos.mpr (NeZero.pos _)
 apply thinLog 0 8191 (epU 8190) p (epU 8192) (log_expU 8190) (log_expU 8192)
 · rw [log_step,stride_eq,←pow_mul]
   exact le_mul_of_one_le_right (pow_pos (Q_pos _) _).le (primeLog_size E).1
 · rw [log_step,stride_eq,←pow_mul]
   simpa using (Grow.refl (g:=2) (U^8192)).mul (primeLog_size E).2
lemma log_cut (i:Level):
   hlog (cut E i)=12*level i*hlog (step E):=by
 refine (ask (ad (crJ E) i) _).use ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,i⟩
 simp [Rack.cut,Real.log_pow]
lemma log_side (i:Level):
   hlog (side E i)=height E i*primeLog E:=by
 refine (ask (ad (crJ E) i) _).use ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,i⟩
 simp [Rack.side,Real.log_pow]
lemma cut_size (i:Level):
   1≤cut E i∧small21 (cut E i) (1) (expJ 1):=by
 have p:1≤cut E i:=by
   refine (ask (ad (crJ E) i) _).use ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,i⟩
   exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos _))
 have r:=Q_pos 200
 refine ⟨p,log_gap_lt (zero_lt_one.trans_le p) (epJ 1) ?_ ?_ ?_⟩ <;> rw [log_expJ]
 · rw [log_cut,log_step,stride_eq]
   have w:=((selfB U).power 1024).power 8
   have h:Much 2 (W^8) J:=by
     intro c
     exact Q_gap (i:=0) (j:=200) (by decide) (Grow.trans (Grow.weaken c) w)
   intro z
   apply h
   obtain ⟨n,hn⟩:=z
   obtain ⟨m,hm⟩:=(primeLog_size E).2
   refine ⟨n+4+m,?_⟩
   have v:=level_range i
   rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg v.1] at hn
   rw [abs_one,mul_one] at hm
   rw [abs_of_pos r,pow_add,pow_add]
   apply le_of_mul_le_mul_left _ r
   calc
     _=|J^2|:=by rw [abs_pow,abs_of_pos r,sq]
     _≤_:=hn
     _≤_:=by
       rw [abs_of_pos (by norm_num:(0:(fixed ℝ))<12)]
       calc
         _≤max 2 |(2:(fixed ℝ))|^n*(16*J*(|W^8| *max 2 |(2:(fixed ℝ))|^m)):=by
           gcongr <;> first | exact v.1 | exact v.2.le | exact hm | norm_num
         _=_:=by norm_num;ring
 · exact pow_pos r _
 · exact Much.trans_grow (Q_large 200).2 (bn r.le (le_self_pow₀ (qlow _) (by decide)))
lemma side_eq (i:Level):
   side E i=master E/cut E i:=
 (eq_div_iff (by exact (zero_lt_one.trans_le (cut_size E i).1).ne')).mpr (side_cut ..)
example (i:Level):small21 (S) (1) (side E i):=by
 have c:Bnd (expJ 6) (cut E i):=(selfB _).down (zero_le_one.trans (cut_size E i).1)
   (((selfB _).drop (epJ 1) (cut_size E i).2).le.trans
     ((selfB _).drop (epJ 6) (expJ_gap 1 6 (by decide))).le)
 have d:Bnd (expJ 6) S:=(selfB _).down (epJ 3).le
   ((selfB _).drop (epJ 6) (expJ_gap 3 6 (by decide))).le
 intro h
 apply (master_size E).2.1
 rw [←side_cut E i]
 exact (Bnd.base h d).times c
example:small21 (step E) (1) (master E):=by
 apply Bnd.gap _ (master_size E).2.1
 exact (uJ 8192 6).down (step_size E).1.le
   ((selfB _).drop (epU 8192) (step_size E).2.2).le
example (i:Level):0<side E i:=by rw [side_eq];exact div_pos (master_pos E) (zero_lt_one.trans_le (cut_size E i).1)
end Igneous
end
-- OAI.NumberTheory.RankCircuits.Igneous.Rate
noncomputable section
namespace Igneous
open NSA Growth ScaleSeq
def tau (s:BitSlot):(fixed ℝ):=(hval s:(fixed ℝ)) - 1
lemma tau_range (s:BitSlot):
   -1≤tau s∧tau s≤2*W:=by
 rw [←widthCount_cast]
 refine (ask (ad crR s) _).use ?_;rintro ⟨⟨_,rk⟩,s⟩
 have h:=s.isLt
 constructor
 · exact neg_le_sub_iff_le_add.mpr (by simp)
 · exact sub_le_iff_le_add.mpr (by exact_mod_cast Nat.le_of_lt_succ h)
def slotLog (s:BitSlot):(fixed ℝ):=(5*W+tau s - noiseCut)/2
def slotScale (s:BitSlot):(fixed ℝ):=hexp (slotLog s)
def colScale (c:Col):(fixed ℝ):=
 (by refine (im (ad (ad (ad crR W) noiseCut) c) _).pick ?_;rintro ⟨⟨⟨⟨_,rk⟩,W⟩,noiseCut⟩,c⟩;exact Sum.elim (fun _=>1) (fun b=>Real.exp ((5*W+((b.1.val:ℝ) - 1) - noiseCut)/2)) c)
@[simp] lemma colScale_mark (k:Marker):colScale (markCol k)=1:=by
 refine (ask (ad (ad (ad crR W) noiseCut) k) _ (by
   constructor
   apply eqV (a:=fun _=>ℝ)
   · apply dataD
     · apply pushV
       · exact pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev (prev here))) (prev here)
       · apply dataD
         · apply pushV
           · exact pushV emptyV (prev (prev (prev here)))
           · apply hereD <;> rfl
         all_goals rfl
     all_goals rfl
   · apply constV
   )).use ?_;rintro ⟨⟨⟨⟨_,rk⟩,W⟩,noiseCut⟩,k⟩;rfl
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog in
private lemma tauB (b:Bit):
   Val (ad (ad (ad crR W) noiseCut) b) (tau (bitSlot b)) (a:=fun _=>ℝ)
     (by exact fun t=>(t.2.1.val:ℝ)-1):=by
 constructor
 intro j s g
 have a:=g.1.1.1.2
 have q:=Lift.rep_map Rack.slots a
 have v:=rep_ifst (rep_hfin q) (rep_prod (rep_hfin (Lift.rep_map Rack.breadth a))
   (rep_prod (rep_hfin (Lift.rep_map Rack.batch a)) (rep_std _ Bool))) g.2
 exact ps (phnat (rep_hval q v)) (po _)
@[simp] lemma colScale_bit (b:Bit):colScale (bitCol b)=slotScale (bitSlot b):=by
 refine (ask (ad (ad (ad crR W) noiseCut) b) _ (by
   constructor
   apply eqV (a:=fun _=>ℝ)
   · apply dataD
     · apply pushV
       · exact pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev (prev here))) (prev here)
       · apply dataD
         · apply pushV
           · exact pushV emptyV (prev (prev (prev here)))
           · apply hereD <;> rfl
         all_goals rfl
     all_goals rfl
   · first | apply mapV (u:=Real.exp) | (apply dataV;apply pushV;exact emptyV)
     apply mapV₂
     · apply mapV₂
       · apply mapV₂
         · apply mapV₂
           · apply constV
           · exact prev (prev here)
         · exact tauB b
       · exact prev here
     · apply constV
   )).use ?_;rintro ⟨⟨⟨⟨_,rk⟩,W⟩,noiseCut⟩,b⟩;rfl
lemma slotLog_bound (s:BitSlot):
   W≤slotLog s∧slotLog s≤4*W:=by
 have lo:1+noiseCut≤W:=by
   have p:=qbig 0
   have h:=one_le_pow₀ (qlow 0) (n:=10)
   calc
     _≤U^10*U:=by unfold noiseCut;nlinarith
     _≤W:=by rw [←pow_succ];exact pow_le_pow_right₀ (qlow _) (by decide)
 have hi:0≤noiseCut:=by exact (pow_pos (Q_pos _) _).le
 unfold slotLog
 obtain ⟨_,_⟩:=tau_range s
 constructor <;> linarith
lemma log_slotScale (s:BitSlot):
   hlog (slotScale s)=slotLog s:=by refine (ask (ad start (slotLog s)) _).use ?_;rintro ⟨_,slog⟩;exact Real.log_exp _
lemma slotScale_size (s:BitSlot):
   0<slotScale s∧small21 (expU 1022) (1) (slotScale s) ∧
   small21 (slotScale s) (1) (expU 1024):=by
 have p:0<slotScale s:=by refine (ask (ad start (slotLog s)) _).use ?_;rintro ⟨_,slog⟩;exact Real.exp_pos _
 apply thinLog 0 1023 (epU 1022) p (epU 1024) (log_expU 1022) (log_expU 1024)
 · rw [log_slotScale];exact (slotLog_bound s).1
 · rw [log_slotScale]
   have b:=slotLog_bound s
   exact (bn ((pow_pos (Q_pos 0) 1024).le.trans b.1) b.2).trans
     ⟨2,by norm_num [abs_mul]⟩
lemma colScale_size (c:Col):
   1≤colScale c∧small21 (colScale c) (1) (expU 1024):=by
 rcases col_cases c with ⟨k,rfl⟩ | ⟨b,rfl⟩
 · rw [colScale_mark]
   exact ⟨le_rfl,(Bnd.gap (show Bnd (expU 1022) 1 from Grow.rfl)) (expU_gap 1022 1024 (by decide))⟩
 · rw [colScale_bit]
   have p:=slotScale_size (bitSlot b)
   exact ⟨(Bnd.drop Grow.rfl p.1 p.2.1).le,p.2.2⟩
def boost (h:Hy Bool):(fixed ℝ):=
 if h=std true then anchorFreq*shearBase^2 else 1
@[simp] lemma boost_true:
   boost (std true)=anchorFreq*shearBase^2:=ite_eq_left rfl
@[simp] lemma boost_false:boost (std false)=1:=by
 exact ite_eq_right (by intro e;cases e)
lemma boost_size (h:Hy Bool):
   1≤boost h∧small21 (boost h) (1) (expU 5120):=by
 have b:=expU_gap 5119 5120 (by decide)
 unfold boost;split
 · exact ⟨one_le_mul_of_one_le_of_one_le (qlow _) (one_le_pow₀
     (Bnd.drop Grow.rfl (epU _) (Q_expU_gap 0 5119).2).le),
     ((qU _ _).times ((selfB _).power 2)).gap b⟩
 · exact ⟨le_rfl,Bnd.gap Grow.rfl b⟩
lemma clock_bound {t:(fixed ℝ)} (ht:|t| ≤ clockCap):
   0<hexp t∧hexp t≤expU 4095∧(hexp t)⁻¹≤expU 4095:=by
 have e:clockCap=U^(4095+1):=(pow_mul U 1024 4).symm
 rw [e] at ht
 unfold expU
 revert ht;refine (ask (ad (ad start U) t) _).use ?_;rintro ⟨⟨_,U⟩,t⟩ ht
 exact ⟨Real.exp_pos _,Real.exp_le_exp_of_le (abs_le.mp ht).2,
   Real.exp_neg _ ▸ Real.exp_le_exp_of_le (neg_le.mp (abs_le.mp ht).1)⟩
variable (E:EC.Env)
def depthRate (i:Level):(fixed ℝ):=hsqrt (cut E i)
lemma depthRate_size (i:Level):
   1≤depthRate E i∧depthRate E i^2=cut E i:=by
 refine (ask (ad (crJ E) i) _).use ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,i⟩
 change 1≤Real.sqrt (rk.cut uJob i)∧Real.sqrt (rk.cut uJob i)^2=(rk.cut uJob i:ℝ)
 exact ⟨Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos (rk.cut uJob i))),
   Real.sq_sqrt (Nat.cast_nonneg _)⟩
lemma depthRate_pow (i:Level):
   depthRate E i=(step E)^(6*hval i):=by
 refine (ask (ad (crJ E) i) _).use ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,i⟩
 change Real.sqrt (rk.cut uJob i)=(rk.step uJob:ℝ)^(6*i.val)
 rw [Rack.cut,Nat.cast_pow,show 12=2*6 from rfl,mul_assoc,pow_mul']
 exact Real.sqrt_sq (by positivity)
variable (r:Row) (t:(fixed ℝ))
def rowRate:(fixed ℝ):=
 master E*depthRate E (rowLevel r)*boost (rowBit r)*hexp t
def visibleRate:(fixed ℝ):=
 rowRate E r t/cut E (rowLevel r)^2
def rowPrice:(fixed ℝ):=
 rowRate E r t/master E^2
def price (c:Col):(fixed ℝ):=
 rowPrice E r t/colScale c^2
@[simp] lemma price_mark (k:Marker):price E r t (markCol k)=rowPrice E r t:=by
 simp [price]
lemma rowPrice_visible:
   rowPrice E r t=visibleRate E r t/side E (rowLevel r)^2:=by
 rw [visibleRate,rowPrice,←side_cut E (rowLevel r),mul_comm (side ..),
   mul_pow,div_div]
lemma rowRate_pos:0<rowRate E r t:=by
 have:0<hexp t:=by refine (ask (ad start t) _).use ?_;rintro ⟨_,t⟩;exact Real.exp_pos _
 exact mul_pos (mul_pos (mul_pos (master_pos E)
   (zero_lt_one.trans_le (depthRate_size E _).1))
   (zero_lt_one.trans_le (boost_size _).1)) this
lemma rowPrice_pos:0<rowPrice E r t:=div_pos (rowRate_pos E r t) (pow_pos (master_pos E) _)
lemma price_pos (c:Col):0<price E r t c:=div_pos (rowPrice_pos E r t) (pow_pos (zero_lt_one.trans_le (colScale_size c).1) _)
lemma rootB (i:Level):Bnd (expJ 6) (depthRate E i):=by
 have h:=depthRate_size E i
 refine ((selfB _).down (zero_le_one.trans (cut_size E i).1)
   (((selfB _).drop (epJ 1) (cut_size E i).2).le.trans
   ((selfB _).drop (epJ 6) (expJ_gap 1 6 (by decide))).le)).down (zero_le_one.trans h.1) ?_
 rw [←h.2];exact le_self_pow₀ h.1 (by decide)
lemma boostB (b:Hy Bool):Bnd (expJ 6) (boost b):=
 (uJ 5120 6).down (zero_le_one.trans (boost_size b).1)
   ((selfB _).drop (epU _) (boost_size b).2).le
lemma Jbound (i:ℕ) (h:i<6):Bnd (expJ 6) (expJ i):=
 (selfB _).down (epJ _).le ((selfB _).drop (epJ _) (expJ_gap i 6 h)).le
lemma colBig (i):1≤expU i:=(Bnd.drop Grow.rfl (epU _) (Q_expU_gap 0 _).2).le
lemma baseBig (i:Level) (b:Hy Bool):
   1≤depthRate E i*boost b*columnBase^2:=
 one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
   (depthRate_size E i).1 (boost_size b).1) (one_le_pow₀ (colBig _))
lemma baseB (i:Level) (b:Hy Bool):
   Bnd (expJ 6) (depthRate E i*boost b*columnBase^2):=
 ((rootB E i).times (boostB b)).times ((uJ _ _).power _)
example (ht:|t| ≤ clockCap) (c:Col):
   small21 (S) (price E r t c) (1):=by
 have u:=clock_bound ht
 have m:=master_pos E
 have h:=((rootB E (rowLevel r)).times (boostB (rowBit r))).times
   ((uJ _ 6).down u.1.le u.2.1)
 intro e
 apply (master_size E).2.1
 have a:=Grow.mul (Grow.mono_scale (g':=expJ 6) e (by
   unfold scale;rw [abs_of_pos (epJ 3),max_eq_right (by
     exact le_trans (qbig 0).le ((pu 0 2).drop (epJ 3) (expJ_gap 2 3 (by decide))).le)]
   exact Jbound 3 (by decide))) (Grow.refl (g:=expJ 6) (master E))
 rw [one_mul] at a
 apply a.trans
 apply h.down (mul_pos (price_pos ..) m).le
 have p:=colScale_size c
 rw [price,div_mul_eq_mul_div]
 refine (div_le_self (mul_pos (rowPrice_pos ..) m).le (one_le_pow₀ p.1)).trans_eq ?_
 unfold rowPrice rowRate
 field_simp
example (ht:|t| ≤ clockCap):
   small21 (S) (master E) (visibleRate E r t^2):=by
 have u:=clock_bound ht
 have m:=master_pos E
 let i:=rowLevel r
 have C:Bnd (expJ 6) (cut E i):=(Jbound 1 (by decide)).down
   (zero_le_one.trans (cut_size E i).1) ((selfB _).drop (epJ _) (cut_size E i).2).le
 have H:=((C.power 2).times ((uJ 4095 6).down (inv_pos.mpr u.1).le u.2.2)).power 2
 have p:=(cut_size E i).1
 have b:=one_le_mul_of_one_le_of_one_le (depthRate_size E i).1 (boost_size (rowBit r)).1
 have v:0<visibleRate E r t:=div_pos (rowRate_pos ..) (pow_pos (zero_lt_one.trans_le p) _)
 intro z
 obtain ⟨n,hn⟩:=z
 rw [abs_of_pos (pow_pos v _),abs_of_pos m,abs_of_pos (epJ 3)] at hn
 have D:Bnd (expJ 6) (max 2 S):=by
   rcases le_total 2 S with a|a
   · rw [max_eq_right a];exact Jbound 3 (by decide)
   · rw [max_eq_left a];exact bsmall (selfB 2)
 have y:=((D.power n).times H).drop m (master_size E).2.1
 have e:master E≤visibleRate E r t*(cut E i^2*(hexp t)⁻¹):=by
   unfold visibleRate rowRate
   have a:=u.1
   have c:=zero_lt_one.trans_le p
   change master E≤master E*depthRate E i*boost (rowBit r)*hexp t/cut E i^2*_
   field_simp
   exact b
 have q:=pow_le_pow_left₀ m.le e 2
 rw [mul_pow] at q
 exact (not_le.mpr (mul_lt_mul_of_pos_left y m)) (by
   rw [←sq]
   refine q.trans ((mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans_eq ?_)
   ring)
end Igneous
end
-- OAI.NumberTheory.RankCircuits.Freeze.Price
noncomputable section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
variable (E:EC.Env) (l:Level)
abbrev hor:Hy Bool:=std true
abbrev ver:Hy Bool:=std false
def baseDensity (h:Hy Bool):(fixed ℝ):=
 depthRate E l*boost h*columnBase^2/master E
lemma baseDensity_eq (h:Hy Bool):
   baseDensity E l h=depthRate E l*boost h*columnBase^2/master E:=rfl
def targetPrice (h:Hy Bool):(fixed ℝ):=
 if h=hor then (Q 3000)⁻¹ else (Q 2000)⁻¹
lemma targetPrice_hor:targetPrice hor=(Q 3000)⁻¹:=ite_eq_left rfl
lemma targetPrice_ver:targetPrice ver=(Q 2000)⁻¹:=ite_eq_right (by intro e;cases e)
lemma targetPrice_bound (h:Hy Bool):(Q 3000)⁻¹≤targetPrice h∧targetPrice h≤(Q 2000)⁻¹:=by
 have h':=one_div_le_one_div_of_le (Q_pos 2000) (Q_strictMono.monotone (show 2000≤3000 by decide))
 simp only [one_div] at h'
 unfold targetPrice;split
 · exact ⟨le_rfl,h'⟩
 · exact ⟨h',le_rfl⟩
def tick (base target:ℝ) (p k:ℕ):ℕ:=
 p^Nat.findGreatest (fun i=>base*((p:ℝ)^i)^2≤target) k
lemma tick_dvd (base target:ℝ) (p k:ℕ):tick base target p k∣p^k:=
 pow_dvd_pow _ (Nat.findGreatest_le _)
lemma tick_spec {base target:ℝ} {p k:ℕ} (lo:base≤target)
   (hi:target<base*((p^k:ℕ):ℝ)^2):
   base*(tick base target p k:ℝ)^2≤target ∧
     target<base*(tick base target p k:ℝ)^2*p^2:=by
 let P:=fun i:ℕ=>base*((p:ℝ)^i)^2≤target
 let n:=Nat.findGreatest P k
 rw [tick,Nat.cast_pow]
 have h:P n:=Nat.findGreatest_spec (Nat.zero_le _) (by simpa [P])
 have hk:n<k:=lt_of_le_of_ne (Nat.findGreatest_le _) fun e=>by
   rw [e] at h
   rw [Nat.cast_pow] at hi
   exact (not_le.mpr hi) h
 have fail:¬ P (n+1):=fun c=>Nat.not_succ_le_self n (Nat.le_findGreatest hk c)
 rw [mul_assoc,←mul_pow,←pow_succ]
 exact ⟨h,not_le.mp fail⟩
def encode (base target:(fixed ℝ)):(fixed ℕ):=
 (by refine (im (ad (ad (ad start (depthN E)) base) target) _).pick ?_;rintro ⟨⟨⟨_,kN⟩,base⟩,target⟩;exact tick base target E.ℓ kN)
lemma encode_dvd (base target:(fixed ℝ)):encode E base target∣masterN E:=by
 refine (ask (ad (ad (crE E) base) target) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,base⟩,target⟩
 obtain ⟨m,e⟩:=tick_dvd base target E.ℓ uJob.k
 exact ⟨m,e⟩
lemma encode_pos (base target:(fixed ℝ)):0<encode E base target:=
 by refine (ask (ad (ad (crE E) base) target) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,base⟩,target⟩;exact pow_pos E.ell.prop.pos _
lemma encode_spec {base target:(fixed ℝ)} (lo:base≤target)
   (hi:target<base*master E^2):
   base*(encode E base target:(fixed ℝ))^2≤target ∧
     target<base*(encode E base target:(fixed ℝ))^2*primeBase E^2:=by
 revert lo hi;refine (ask (ad (ad (crE E) base) target) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,base⟩,target⟩ lo hi;exact tick_spec lo hi
lemma dvd_of_le {a b:(fixed ℕ)} (ha:a∣masterN E) (hb:b∣masterN E)
   (h:(a:(fixed ℝ))≤b):a∣b:=by
 revert ha hb h;refine (ask (ad (ad (crE E) a) b) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,a⟩,b⟩ ha hb h
 change a∣uJob.d at ha
 change b∣uJob.d at hb
 change a∣b
 obtain ⟨i,_,rfl⟩:=(Nat.dvd_prime_pow E.ell.prop).mp ha
 obtain ⟨j,_,rfl⟩:=(Nat.dvd_prime_pow E.ell.prop).mp hb
 exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ E.ell.prop.one_lt).mp (Nat.cast_le.mp h))
variable (h:Hy Bool)
def levelC:(fixed ℕ):=encode E (baseDensity E l h) (targetPrice h)
def levelSize:(fixed ℝ):=levelC E l h
lemma levelC_cast:
   (levelC E l h:(fixed ℝ))=levelSize E l h:=rfl
lemma levelC_dvd:levelC E l h∣masterN E:=encode_dvd ..
lemma levelC_pos:0<levelC E l h:=encode_pos ..
def levelPrice:(fixed ℝ):=baseDensity E l h*levelSize E l h^2
lemma levelPrice_bound:
   levelPrice E l h≤targetPrice h∧targetPrice h<levelPrice E l h*primeBase E^2:=
 by
   have m:=master_pos E
   have h1:=baseBig E l h
   have s:=(baseB E l h).times (pu 3000 6)
   have k:=s.drop m (master_size E).2.1
   have p:=Q_pos 3000
   refine encode_spec _ (le_trans ?_ (targetPrice_bound h).1) ((targetPrice_bound h).2.trans_lt ?_)
   · rw [baseDensity,←one_div,div_le_div_iff₀ m p,one_mul];exact k.le
   · have b:=inv_le_one_of_one_le₀ (qlow 2000)
     refine b.trans_lt ?_
     rw [baseDensity,div_mul_eq_mul_div,lt_div_iff₀ m]
     have r:=Bnd.drop Grow.rfl m (master_size E).2.1
     nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (master E))]
lemma levelPrice_pos:0<levelPrice E l h:=by
 have h':=(levelPrice_bound E l h).2
 exact pos_of_mul_pos_left ((inv_pos.mpr (Q_pos 3000)).trans_le
   (targetPrice_bound h).1 |>.trans h') (sq_nonneg _)
lemma levelSize_spec:0<levelSize E l h ∧
   levelPrice E l h=baseDensity E l h*levelSize E l h^2:=by
 refine ⟨?_,rfl⟩
 have c:=levelC_pos E l h
 revert c;refine (ask (ad start (levelC E l h)) _).use ?_;rintro ⟨_,nLevel⟩ c;positivity
lemma levelPrice_eq:levelPrice E l h=baseDensity E l h*levelSize E l h^2:=rfl
lemma boost_hor:
   boost hor=anchorFreq*shearBase^2:=boost_true
lemma boost_ver:boost ver=1:=boost_false
lemma priceGap:levelPrice E l hor<levelPrice E l ver:=by
 have p:=Q_pos 3000
 have q:=Q_pos 2000
 have h:=(levelPrice_bound E l hor).1
 have k:=(levelPrice_bound E l ver).2
 rw [targetPrice_hor] at h
 rw [targetPrice_ver] at k
 have r:=((selfB (Q 2000)).times ((bsmall (primeBase_size E).2).power 2)).drop
   p (Q_gap (by decide))
 apply h.trans_lt
 apply lt_of_mul_lt_mul_right _ (sq_nonneg (primeBase E))
 apply lt_trans _ k
 simp only [←one_div];rw [div_mul_eq_mul_div,div_lt_div_iff₀ p q]
 linarith
example:small21 (Q 2000) (levelPrice E l hor) (levelPrice E l ver):=by
 intro z
 have h:=(levelPrice_bound E l hor).1
 have k:=(levelPrice_bound E l ver).2
 rw [targetPrice_hor] at h
 rw [targetPrice_ver] at k
 have p:=Q_pos 2000
 have q:=Q_pos 3000
 have r:=(primeBase_size E).1
 have t:Bnd (Q 2000) (levelPrice E l ver*Q 3000):=by
   have a:=Grow.mul z (Grow.refl (g:=Q 2000) (Q 3000))
   apply a.trans
   apply Bnd.down Grow.rfl (mul_pos (levelPrice_pos ..) q).le
   rw [←le_div_iff₀ q,one_div];exact h
 have a:=((t.times ((bsmall (primeBase_size E).2).power 2)).times (selfB _)).drop
   q (Q_gap (by decide))
 rw [←one_div,div_lt_iff₀ p] at k
 nlinarith [mul_lt_mul_of_pos_right k q]
example:Grow (2) (levelPrice E l ver) ((Q 2000)⁻¹):=by
 apply bn (levelPrice_pos ..).le
 simpa [targetPrice_ver] using (levelPrice_bound E l ver).1
example:small21 (S) (1) (levelSize E l hor):=by
 intro z
 have a:=(baseB E l hor).times ((Bnd.base z (Jbound 3 (by decide))).power 2)
 have d:=((a.times ((bsmall (primeBase_size E).2).power 2)).times (pu 3000 6)).drop
   (master_pos E) (master_size E).2.1
 have h:=(levelPrice_bound E l hor).2
 rw [targetPrice_hor,levelPrice,baseDensity] at h
 have p:=Q_pos 3000
 have m:=master_pos E
 field_simp at h
 linarith
example:small21 (2) (levelSize E l hor) (levelSize E l ver):=by
 intro h
 have c:0<baseDensity E l ver:=div_pos (zero_lt_one.trans_le (baseBig ..)) (master_pos E)
 have d:=(priceGap E l)
 rw [levelPrice,levelPrice,baseDensity,boost_hor,baseDensity,boost_ver] at d
 have p:1≤anchorFreq*shearBase^2:=by simpa [hor] using (boost_size hor).1
 have m:=master_pos E
 have a:=(depthRate_size E l).1
 obtain ⟨n,h⟩:=h
 have r:=(levelSize_spec E l ver).1
 have s:=(levelSize_spec E l hor).1
 rw [abs_of_pos r,abs_of_pos s] at h
 have u:Bnd 2 ((max 2 |(2:(fixed ℝ))|^n)^2):=by
   norm_num;exact ((selfB 2).power _).power _
 have t:=u.drop (Q_pos 2000000) (Q_large _).2
 have g:=pow_le_pow_left₀ r.le h 2
 rw [mul_pow] at g
 have v:=one_le_pow₀ (colBig 5119) (n:=2)
 have w:=t.le.trans (le_mul_of_one_le_right (Q_pos _).le v)
 apply not_le.mpr d
 rw [mul_one,div_mul_eq_mul_div,div_mul_eq_mul_div]
 apply div_le_div_of_nonneg_right _ m.le
 apply le_trans (mul_le_mul_of_nonneg_left (g.trans
   (mul_le_mul_of_nonneg_right w (sq_nonneg _))) (mul_nonneg (zero_le_one.trans a) (sq_nonneg _)))
 exact le_of_eq (by ring)
lemma levelC_hv:levelC E l hor∣levelC E l ver:=
 dvd_of_le _ (levelC_dvd ..) (levelC_dvd ..) (by
   change levelSize E l hor≤levelSize E l ver
   by_contra! r
   have p:=levelSize_spec E l ver
   have q:=baseBig E l ver
   have m:=master_pos E
   apply not_le.mpr (priceGap E l)
   rw [levelPrice_eq,levelPrice_eq,baseDensity_eq,baseDensity_eq]
   have b:boost ver≤boost hor:=by rw [boost_ver];exact (boost_size _).1
   have s:=(depthRate_size E l).1
   have a:=epU 6143
   have v:=p.1
   have f:=(boost_size ver).1
   gcongr
   exact div_nonneg (zero_le_one.trans (baseBig E l hor)) m.le)
def ySpan:(fixed ℝ):=hsqrt (pencilWidth/baseDensity E l ver/shearBase^2)
lemma ySpan_spec:
   0<ySpan E l∧ySpan E l^2=pencilWidth/baseDensity E l ver/shearBase^2:=by
 have P:0<pencilWidth/baseDensity E l ver/shearBase^2:=div_pos
   (div_pos (Q_pos _) (div_pos (zero_lt_one.trans_le (baseBig ..)) (master_pos E)))
   (pow_pos (epU _) _)
 revert P;refine (ask (ad start (pencilWidth/baseDensity E l ver/shearBase^2)) _).use ?_;rintro ⟨_,pY⟩ P
 exact ⟨Real.sqrt_pos.mpr P,Real.sq_sqrt P.le⟩
def labelCost (c:(fixed ℕ)):(fixed ℝ):=
 (ySpan E l/c)^2/pencilWidth
lemma labelCost_ver:
   labelCost E l (levelC E l ver)=1/shearBase^2/levelPrice E l ver:=by
 have wp:0<pencilWidth:=by exact Q_pos _
 rw [labelCost,div_pow,(ySpan_spec E l).2,levelPrice_eq,levelC_cast]
 field_simp
lemma base_hv:
   baseDensity E l hor=anchorFreq*shearBase^2*baseDensity E l ver:=by
 rw [baseDensity_eq,baseDensity_eq,boost_hor,boost_ver]
 ring
lemma labelCost_hor:
   labelCost E l (levelC E l hor)=anchorFreq/levelPrice E l hor:=by
 have wp:0<pencilWidth:=by exact Q_pos _
 have hp:0<anchorFreq:=by exact Q_pos _
 rw [labelCost,div_pow,(ySpan_spec E l).2,levelPrice_eq,base_hv,levelC_cast]
 field_simp
def colK (t:(fixed ℝ)):(fixed ℝ):=columnBase*hexp (-t/2)
private lemma priceExp (t a:Hy ℝ):hexp (t+a)=hexp t*hexp a:=by
 refine (ask (ad (ad start t) a) _).use ?_;rintro ⟨⟨_,t⟩,a⟩;exact Real.exp_add ..
private lemma priceExpZero:hexp 0=1:=by
 refine (ask start _).use ?_;intro;exact Real.exp_zero
private lemma expP (t:Hy ℝ):0<hexp t:=by
 refine (ask (ad start t) _).use ?_;rintro ⟨_,t⟩;exact Real.exp_pos _
lemma colK_spec (t:(fixed ℝ)):
   0<colK t∧0<hexp t∧colK t^2*hexp t=columnBase^2:=by
 have h:0<columnBase:=by exact epU _
 refine ⟨mul_pos h (expP _),expP _,?_⟩
 rw [colK,mul_pow,mul_assoc,sq (hexp _),←priceExp,←priceExp,
   show -t/2 + -t/2+t=0 by ring,priceExpZero,mul_one]
lemma colK_add (t s:(fixed ℝ)):colK (t+s)=colK t*hexp (-s/2):=by
 rw [colK,colK,neg_add,add_div,priceExp,mul_assoc]
lemma rowPrice_centered (r:Row) (t a:(fixed ℝ)):
   rowPrice E r (t+a)*colK t^2=
   baseDensity E (rowLevel r) (rowBit r)*hexp a:=by
 have wp:=master_pos E
 rw [rowPrice,rowRate,baseDensity_eq,←(colK_spec t).2.2,
   priceExp]
 field_simp
end Igneous.Freeze
end
-- OAI.NumberTheory.RankCircuits.Freeze.Label
noncomputable section
namespace Igneous.Freeze
open NSA Growth ScaleSeq
open EC
scoped instance:SMul (fixed ℤ) (Hy Z):=⟨fun a x=>(by refine (im (ad (ad start a) x) _).pick ?_;rintro ⟨⟨_,a⟩,x⟩;exact a•x)⟩
scoped instance:SMul (fixed ℤ) (Hy Pt):=⟨fun a x=>(by refine (im (ad (ad start a) x) _).pick ?_;rintro ⟨⟨_,a⟩,x⟩;exact a•x)⟩
scoped instance:SMul (fixed ℕ) (Hy Z):=⟨fun a x=>(by refine (im (ad (ad start a) x) _).pick ?_;rintro ⟨⟨_,a⟩,x⟩;exact a•x)⟩
scoped instance:SMul (fixed ℕ) (Hy Pt):=⟨fun a x=>(by refine (im (ad (ad start a) x) _).pick ?_;rintro ⟨⟨_,a⟩,x⟩;exact a•x)⟩
variable (E:Env)
abbrev Dot:=Fin E.r
abbrev Pixel:=fixed (Dot E)
abbrev Ray:=EuclideanSpace ℝ (Dot E)
def resolution (u:Job E) (c:ℕ) (y:Z):Z:=
 (u.d/c)•y
def resolve (c:(fixed ℕ)) (y:Hy Z):Hy Z:=
 (by refine (im (ad (ad (crE E) c) y) _).pick ?_;rintro ⟨⟨⟨_,uJob⟩,c⟩,y⟩;exact resolution E uJob c y)
lemma resolve_zsmul (c:(fixed ℕ)) (j:(fixed ℤ)) (y:Hy Z):
   resolve E c (j•y)=j•resolve E c y:=by
 refine (ask (ad (ad (ad (crE E) c) j) y) _).use ?_;rintro ⟨⟨⟨⟨_,uJob⟩,c⟩,j⟩,y⟩;exact smul_comm ..
private lemma exists_lift (u:Job E) (v:Ray E):
   ∃ y,pr y∈E.level u.d ∧
     dist (E.vec (u.d•pr y)) v≤(E.C:ℝ):=by
 obtain ⟨P,h,d⟩:=E.dense v
 obtain ⟨z,rfl⟩:=pr_surjective P
 refine ⟨Z.frac u.d z,?_⟩
 change u.d•_∈E.seed∧_
 rw [←map_nsmul,Z.nsmul_frac]
 exact ⟨h,d⟩
private def roundLift (u:Job E) (v:Ray E):Z:=(exists_lift E u v).choose
private lemma round_spec (u:Job E) (v:Ray E):
   pr (roundLift E u v)∈E.level u.d ∧
     dist (E.vec (u.d•pr (roundLift E u v))) v≤(E.C:ℝ):=
 (exists_lift E u v).choose_spec
def seedLabel (u:Job E) (s:ℝ) (i:Dot E):Z:=
 roundLift E u (EuclideanSpace.single i s)
lemma seedLabel_mem (u:Job E) (s:ℝ) (i:Dot E):
   pr (seedLabel E u s i)∈E.level u.d:=(round_spec ..).1
variable (l:Level)
def labels:(Arr (Pixel E) (fixed Z)):=
 (by refine (im (ad (crE E) (ySpan E l)) _).pick ?_;rintro ⟨⟨_,uJob⟩,spanY⟩;exact seedLabel E uJob spanY)
def IsLabel (y:Hy Z):Prop:=(pred (ad (ad start (masterN E)) y) (by rintro ⟨⟨_,dN⟩,y⟩;exact pr y∈E.level dN))
lemma labels_mem (i:Pixel E):IsLabel E (labels E l i):=by
 refine (ask (ad (ad (crE E) (ySpan E l)) i) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,spanY⟩,i⟩;exact seedLabel_mem ..
lemma IsLabel.zsmul (j:(fixed ℤ)) {y:Hy Z} (h:IsLabel E y):
   IsLabel E (j•y):=by revert h;refine (ask (ad (ad (ad start (masterN E)) j) y) _).use ?_;rintro ⟨⟨⟨_,dN⟩,j⟩,y⟩ h;change pr (j•y)∈E.level dN;rw [map_zsmul];exact zsmul_mem h _
def burst (v:Dot E→ℤ) (y:Dot E→Z):=∑ i,v i•y i
def shots (v:Dot E→ℤ):ℝ:=∑ i,(v i:ℝ)^2
lemma seedLabel_dist (u:Job E) (s:ℝ) (v:Dot E→ℤ):
   let y:=burst E v (seedLabel E u s)
   let x:Ray E:=WithLp.toLp 2 (fun i=>(v i:ℝ))
   dist (E.vec (u.d•pr y)) (s•x)≤E.r*E.C*‖x‖:=by
 intro y x
 have e:s•x=∑ i,(v i:ℝ)•EuclideanSpace.single i s:=by
   ext i
   simp [x,Pi.single_apply,mul_comm]
 simp only [e,y,burst,map_sum,Finset.smul_sum]
 rw [show E.r*E.C*‖x‖=∑ _i:Dot E,‖x‖*E.C by simp [Dot];ring]
 apply (dist_sum_sum_le ..).trans
 refine Finset.sum_le_sum fun i _ => ?_
 rw [map_zsmul,smul_comm,map_zsmul,←Int.cast_smul_eq_zsmul ℝ,dist_smul₀]
 exact mul_le_mul (PiLp.norm_apply_le x i) (round_spec E u _).2 dist_nonneg (norm_nonneg _)
lemma seedLabel_height (u:Job E) {s:ℝ} (hs:E.r*(E.C:ℝ)≤s)
   (v:Dot E→ℤ):
   let y:=burst E v (seedLabel E u s)
   |E.height (u.d•pr y) - shots E v*s^2| ≤ 3*(E.r*(E.C:ℝ))*s*shots E v:=by
 intro y
 let x:Ray E:=WithLp.toLp 2 (fun i=>(v i:ℝ))
 have e:shots E v=‖x‖^2:=by simp [shots,EuclideanSpace.norm_sq_eq,x]
 let a:=‖E.vec (u.d•pr y)‖
 have s0:0≤s:=le_trans (by positivity) hs
 have h:|a - s*‖x‖| ≤ E.r*(E.C:ℝ)*‖x‖:=by
   rw [show s*‖x‖=‖s•x‖ by simp [norm_smul,abs_of_nonneg s0]]
   apply (abs_norm_sub_norm_le ..).trans
   rw [←dist_eq_norm];exact seedLabel_dist ..
 have ha:a+s*‖x‖ ≤ 3*s*‖x‖:=by
   linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_right hs (norm_nonneg x)]
 rw [e,mul_comm _ (s^2),←mul_pow,Base.height,sq_sub_sq,abs_mul,
   abs_of_nonneg (by positivity:0≤a+s*‖x‖)]
 exact (mul_le_mul ha h (abs_nonneg _) (by positivity)).trans_eq (by ring)
lemma height_resolution (u:Job E) {c:ℕ} (hc:c∣u.d) (y:Z):
   E.height (pr (resolution E u c y))=E.height (u.d•pr y)/c^2:=by
 have cp:0<(c:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hc u.d_pos)
 rw [eq_div_iff (pow_ne_zero _ cp.ne')]
 have e:u.d•pr y=c•pr (resolution E u c y):=by
   rw [resolution,map_nsmul,←mul_smul,Nat.mul_div_cancel' hc]
 rw [e,Base.height,Base.height,map_nsmul,←Nat.cast_smul_eq_nsmul ℝ,norm_smul,
   Real.norm_eq_abs,abs_of_pos cp]
 ring
def hburst (v:(Arr (Pixel E) (fixed ℤ))):Hy Z:=
 (by refine (im (ad (ad start (labels E l)) v) _).pick ?_;rintro ⟨⟨_,yt⟩,v⟩;exact burst E v yt)
def hshots (v:(Arr (Pixel E) (fixed ℤ))):(fixed ℝ):=(by refine (im (ad start v) _).pick ?_;rintro ⟨_,v⟩;exact shots E v)
def hvHeight (y:Hy Z):(fixed ℝ):=(by refine (im (ad start y) _).pick ?_;rintro ⟨_,y⟩;exact E.height (pr y))
lemma hshots_nonneg (v:(Arr (Pixel E) (fixed ℤ))):
   0≤hshots E v:=by refine (ask (ad start v) _).use ?_;rintro ⟨_,v⟩;unfold shots;positivity
lemma labels_height {c:(fixed ℕ)} (hc:c∣masterN E) (v:(Arr (Pixel E) (fixed ℤ))):
   |hvHeight E (resolve E c (hburst E l v))/pencilWidth -
     hshots E v*labelCost E l c| ≤ hshots E v*labelCost E l c/S:=by
 let C:=std (E.r*(E.C:ℝ))
 have p:=(ySpan_spec E l).1
 have s:=epJ 3
 have big {x:(fixed ℝ)} (b:Bnd (expJ 6) x):x≤ySpan E l:=by
   have d:=(((b.power 2).times ((uJ 5119 6).power 2)).times (baseB E l ver)).drop
     (master_pos E) (master_size E).2.1
   apply le_of_sq_le_sq _ p.le
   rw [(ySpan_spec E l).2,baseDensity]
   have a:=zero_lt_one.trans_le (baseBig E l ver)
   have u:=epU 5119
   have m:=master_pos E
   have w:=qlow 1000000000
   rw [le_div_iff₀ (pow_pos u 2),le_div_iff₀ (div_pos a m),←mul_div_assoc,div_le_iff₀ m]
   exact d.le.trans (le_mul_of_one_le_left m.le w)
 have b:Bnd (expJ 6) C:=bsmall (grow_std _)
 have hs:=big b
 let h:(fixed ℝ):=(by refine (im (ad (ad start (hburst E l v)) (masterN E)) _).pick ?_;rintro ⟨⟨_,bb⟩,dN⟩;exact E.height (dN•pr bb))
 have e:hvHeight E (resolve E c (hburst E l v))=h/(c:(fixed ℝ))^2:=by
   revert hc;refine (ask (ad (ad (crE E) c) (hburst E l v)) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,c⟩,bb⟩ hc;exact height_resolution E _ hc _
 have bound:|h - hshots E v*ySpan E l^2| ≤
     3*C*ySpan E l*hshots E v:=by
   revert hs;refine (ask (ad (ad (crE E) (ySpan E l)) v) _).use ?_;rintro ⟨⟨⟨_,uJob⟩,spanY⟩,v⟩ hs;exact seedLabel_height E _ hs _
 rw [e,labelCost,div_pow,←mul_div_assoc,←mul_div_assoc,←sub_div,←sub_div]
 have d:=big (((bsmall (smallNat 2 3)).times b).times (Jbound 3 (by decide)))
 have n:=hshots_nonneg E v
 rw [abs_div,abs_div,abs_of_nonneg (sq_nonneg (c:Hy ℝ)),abs_of_pos (Q_pos 1000000000)]
 rw [div_right_comm (hshots E v*ySpan E l^2/(c:(fixed ℝ))^2) pencilWidth,
   div_right_comm (hshots E v*ySpan E l^2) ((c:(fixed ℝ))^2)]
 apply div_le_div_of_nonneg_right _ (Q_pos _).le
 apply div_le_div_of_nonneg_right _ (sq_nonneg _)
 apply bound.trans
 rw [le_div_iff₀ s]
 have dx:3*C*expJ 3≤ySpan E l:=by simpa only [Nat.cast_ofNat] using d
 nlinarith only [mul_le_mul_of_nonneg_right dx (mul_nonneg p.le n)]
lemma labels_height_single {c:(fixed ℕ)} (hc:c∣masterN E) (i:Pixel E) (j:(fixed ℤ)):
   |hvHeight E (resolve E c (j•labels E l i))/pencilWidth -
     (j:(fixed ℝ))^2*labelCost E l c| ≤ (j:(fixed ℝ))^2*labelCost E l c/S:=by
 let v:(Arr (Pixel E) (fixed ℤ)):=(by refine (im (ad (ad start i) j) _).pick ?_;rintro ⟨⟨_,i⟩,j⟩;exact Pi.single i j)
 have shot:hshots E v=(j:(fixed ℝ))^2:=by
   refine (ask (ad (ad start i) j) _).use ?_;rintro ⟨⟨_,i⟩,j⟩;simp [shots,Pi.single_apply]
 have lab:hburst E l v=j•labels E l i:=by
   refine (ask (ad (ad (ad start (labels E l)) i) j) _).use ?_;rintro ⟨⟨⟨_,yt⟩,i⟩,j⟩;simp [burst,Pi.single_apply]
 rw [←lab,←shot]
 exact labels_height E l hc v
end Igneous.Freeze
end
-- OAI.NumberTheory.RankCircuits.Grid.KArray
noncomputable section
namespace Square.NF
open NSA
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
universe u v
section
variable {B:Obj.{v}} {I:Obj.{u}}
def TabOp (f:B→B→B):Prop :=
 ∃ (j:Stage) (b:Sample→Type v) (g:∀ i,b i→b i→b i),Rep j B b ∧
   ∀ (r:Reidx j) {x y:B} {a c:∀ i,b (r i)},Rep r.stage x a→Rep r.stage y c →
     Rep r.stage (f x y) (fun i=>g (r i) (a i) (c i))
def tabOp (f:B→B→B) (x y:Arr I B):Arr I B :=
 opack fun i=>f (x i) (y i)
lemma tabLaw (f:B→B→B) (h:TabOp f) :
   TabOp (tabOp (I:=I) f) ∧
     ∀ (x y:Arr I B) (a:I),tabOp f x y a=f (x a) (y a):=by
 obtain ⟨j,b,g,hb,hg⟩:=h
 obtain ⟨q,d,hd⟩:=(rep_std j (Type u)).exists_rep I
 have law:∀ (r:Reidx q.stage) {x y:Arr I B} {u v:∀ i,d (r i) → b (q (r i))},
     Rep r.stage x u→Rep r.stage y v →
     Rep r.stage (tabOp f x y) (fun i k=>g (q (r i)) (u i k) (v i k)):=by
   intro r x y u v hx hy
   refine opack_rep _ _ _ _ _ _ (hd.reidx r) (hb.reidx (q.comp r)) ?_
   intro a t w hw
   have p:=hd.reidx (r.comp t)
   have e:=hb.reidx (q.comp (r.comp t))
   exact hg (q.comp (r.comp t)) (rep_ieval p e (hx.reidx t) hw) (rep_ieval p e (hy.reidx t) hw)
 refine ⟨⟨q.stage,fun i=>d i→b (q i),fun i x y a=>g (q i) (x a) (y a),
   rep_arr hd (hb.reidx q),law⟩,?_⟩
 intro x y a
 have e:=rep_arr hd (hb.reidx q)
 obtain ⟨r,X,hx⟩:=e.exists_rep x
 obtain ⟨s,Y,hy⟩:=(e.reidx r).exists_rep y
 obtain ⟨t,A,ha⟩:=(hd.reidx (r.comp s)).exists_rep a
 let p:=(r.comp s).comp t
 have m:=hd.reidx p
 have n:=hb.reidx (q.comp p)
 have xx:=hx.reidx (s.comp t)
 have yy:=hy.reidx t
 exact (rep_ieval m n (law p xx yy) ha).unique
   (hg (q.comp p) (rep_ieval m n xx ha) (rep_ieval m n yy ha))
end
lemma cellAdd (k:NF):TabOp (fun x y:k.K=>x+y):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy k
 refine ⟨j,fun i=>(a i).K,fun _ x y=>x+y,rep_K h,?_⟩
 intro r x y X Y hx hy
 exact rep_read ((ρ:((ρ:((_:PUnit.{1}) × StationField)) × (ρ.2.K))) × (ρ.1.2.K)) (fun ρ=>ρ.1.1.2.K)
   (fun ρ=>ρ.1.2+ρ.2) _ _ _ _ (models_push _ (fun ρ=>ρ.1.2.K) k.K _ y _ _ (models_push _ (fun ρ=>ρ.2.K) k.K _ x _ _ (models_push _ (fun _=>StationField) (fixed StationField) _ k _ _ models_empty (h.reidx r)) hx) hy)
lemma cellSub (k:NF):TabOp (fun x y:k.K=>x - y):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy k
 refine ⟨j,fun i=>(a i).K,fun _ x y=>x - y,rep_K h,?_⟩
 intro r x y X Y hx hy
 exact rep_read ((ρ:((ρ:((_:PUnit.{1}) × StationField)) × (ρ.2.K))) × (ρ.1.2.K)) (fun ρ=>ρ.1.1.2.K)
   (fun ρ=>ρ.1.2 - ρ.2) _ _ _ _ (models_push _ (fun ρ=>ρ.1.2.K) k.K _ y _ _ (models_push _ (fun ρ=>ρ.2.K) k.K _ x _ _ (models_push _ (fun _=>StationField) (fixed StationField) _ k _ _ models_empty (h.reidx r)) hx) hy)
lemma cellNeg (k:NF):TabOp (fun x y:k.K => -x):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy k
 refine ⟨j,fun i=>(a i).K,fun _ x y => -x,rep_K h,?_⟩
 intro r x y X Y hx hy
 exact rep_read ((ρ:((_:PUnit.{1}) × StationField)) × (ρ.2.K)) (fun ρ=>ρ.1.2.K)
   (fun ρ => -ρ.2) _ _ _ _ (models_push _ (fun ρ=>ρ.2.K) k.K _ x _ _ (models_push _ (fun _=>StationField) (fixed StationField) _ k _ _ models_empty (h.reidx r)) hx)
lemma cellMul (k:NF):TabOp (fun x y:k.K=>x*y):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy k
 refine ⟨j,fun i=>(a i).K,fun _ x y=>x*y,rep_K h,?_⟩
 intro r x y X Y hx hy
 exact rep_read ((ρ:((ρ:((_:PUnit.{1}) × StationField)) × (ρ.2.K))) × (ρ.1.2.K)) (fun ρ=>ρ.1.1.2.K)
   (fun ρ=>ρ.1.2*ρ.2) _ _ _ _ (models_push _ (fun ρ=>ρ.1.2.K) k.K _ y _ _ (models_push _ (fun ρ=>ρ.2.K) k.K _ x _ _ (models_push _ (fun _=>StationField) (fixed StationField) _ k _ _ models_empty (h.reidx r)) hx) hy)
lemma cellDiv (k:NF):TabOp (fun x y:k.K=>x/y):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy k
 refine ⟨j,fun i=>(a i).K,fun _ x y=>x/y,rep_K h,?_⟩
 intro r x y X Y hx hy
 exact rep_read ((ρ:((ρ:((_:PUnit.{1}) × StationField)) × (ρ.2.K))) × (ρ.1.2.K)) (fun ρ=>ρ.1.1.2.K)
   (fun ρ=>ρ.1.2/ρ.2) _ _ _ _ (models_push _ (fun ρ=>ρ.1.2.K) k.K _ y _ _ (models_push _ (fun ρ=>ρ.2.K) k.K _ x _ _ (models_push _ (fun _=>StationField) (fixed StationField) _ k _ _ models_empty (h.reidx r)) hx) hy)
lemma cellInv (k:NF):TabOp (fun x y:k.K=>x⁻¹):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy k
 refine ⟨j,fun i=>(a i).K,fun _ x y=>x⁻¹,rep_K h,?_⟩
 intro r x y X Y hx hy
 exact rep_read ((ρ:((_:PUnit.{1}) × StationField)) × (ρ.2.K)) (fun ρ=>ρ.1.2.K)
   (fun ρ=>ρ.2⁻¹) _ _ _ _ (models_push _ (fun ρ=>ρ.2.K) k.K _ x _ _ (models_push _ (fun _=>StationField) (fixed StationField) _ k _ _ models_empty (h.reidx r)) hx)
variable {k:NF} {I:Obj} {J:Obj}
section
instance:Zero (Arr I k.K):=⟨iconst I 0⟩
instance:One (Arr I k.K):=⟨iconst I 1⟩
instance:Add (Arr I k.K):=⟨tabOp (fun x y:k.K=>x+y)⟩
instance:Sub (Arr I k.K):=⟨tabOp (fun x y:k.K=>x - y)⟩
instance:Neg (Arr I k.K):=⟨fun x=>tabOp (fun x y:k.K => -x) x x⟩
instance:Mul (Arr I k.K):=⟨tabOp (fun x y:k.K=>x*y)⟩
instance:Div (Arr I k.K):=⟨tabOp (fun x y:k.K=>x/y)⟩
instance:Inv (Arr I k.K):=⟨fun x=>tabOp (fun x y:k.K=>x⁻¹) x x⟩
variable (x y:(Arr I k.K)) (a:I)
lemma row_zero:(0:(Arr I k.K)) a=0:=iconst_apply _ _
lemma row_one:(1:(Arr I k.K)) a=1:=iconst_apply _ _
lemma row_add:(x+y) a=(x a)+(y a) :=
 (tabLaw _ (cellAdd k)).2 x y a
lemma row_sub:(x - y) a=(x a) - (y a) :=
 (tabLaw _ (cellSub k)).2 x y a
lemma row_neg:(-x) a = -(x a) :=
 (tabLaw _ (cellNeg k)).2 x x a
lemma row_mul:(x*y) a=(x a)*(y a) :=
 (tabLaw _ (cellMul k)).2 x y a
lemma row_div:(x/y) a=(x a)/(y a) :=
 (tabLaw _ (cellDiv k)).2 x y a
lemma row_inv:(x⁻¹) a=(x a)⁻¹ :=
 (tabLaw _ (cellInv k)).2 x x a
end
instance:Zero (Arr I (Arr J k.K)):=⟨iconst I 0⟩
instance:One (Arr I (Arr J k.K)):=⟨iconst I 1⟩
instance:Add (Arr I (Arr J k.K)):=⟨tabOp (tabOp (I:=J) (fun x y:k.K=>x+y))⟩
instance:Sub (Arr I (Arr J k.K)):=⟨tabOp (tabOp (I:=J) (fun x y:k.K=>x - y))⟩
instance:Neg (Arr I (Arr J k.K)):=⟨fun x=>tabOp (tabOp (I:=J) (fun x y:k.K => -x)) x x⟩
instance:Mul (Arr I (Arr J k.K)):=⟨tabOp (tabOp (I:=J) (fun x y:k.K=>x*y))⟩
instance:Div (Arr I (Arr J k.K)):=⟨tabOp (tabOp (I:=J) (fun x y:k.K=>x/y))⟩
instance:Inv (Arr I (Arr J k.K)):=⟨fun x=>tabOp (tabOp (I:=J) (fun x y:k.K=>x⁻¹)) x x⟩
variable (x y:(Arr I (Arr J k.K))) (a:I)
lemma rows_zero:(0:(Arr I (Arr J k.K))) a=0:=iconst_apply _ _
lemma rows_one:(1:(Arr I (Arr J k.K))) a=1:=iconst_apply _ _
lemma rows_add:(x+y) a=(x a)+(y a) :=
 (tabLaw _ (tabLaw (I:=J) _ (cellAdd k)).1).2 x y a
lemma rows_sub:(x - y) a=(x a) - (y a) :=
 (tabLaw _ (tabLaw (I:=J) _ (cellSub k)).1).2 x y a
lemma rows_neg:(-x) a = -(x a) :=
 (tabLaw _ (tabLaw (I:=J) _ (cellNeg k)).1).2 x x a
lemma rows_mul:(x*y) a=(x a)*(y a) :=
 (tabLaw _ (tabLaw (I:=J) _ (cellMul k)).1).2 x y a
lemma rows_div:(x/y) a=(x a)/(y a) :=
 (tabLaw _ (tabLaw (I:=J) _ (cellDiv k)).1).2 x y a
lemma rows_inv:(x⁻¹) a=(x a)⁻¹ :=
 (tabLaw _ (tabLaw (I:=J) _ (cellInv k)).1).2 x x a
end Square.NF
end
-- OAI.NumberTheory.EllipticRank.XTR.AEP.Act
noncomputable section
namespace XTR.AEP
open Equiv
open scoped Classical
variable (S P:Type) (B:ℕ)
def copies:=Nat.card P/Nat.card S^B
abbrev Block:=(Fin B→S) × Fin (copies S P B)
def place [Finite S] [Finite P]:Block S P B ↪ P:=Classical.choice (by
 let:=Fintype.ofFinite S
 let:=Fintype.ofFinite P
 apply Function.Embedding.nonempty_of_card_le
 simpa [Block,copies,Nat.card_eq_fintype_card] using
   Nat.mul_div_le (Fintype.card P) (Fintype.card S^B))
def onBlock:Perm S →* Perm (Block S P B) where
 toFun p:=prodCongr (arrowCongr (Equiv.refl _) p) (Equiv.refl _)
 map_one':=Equiv.ext fun _=>rfl
 map_mul' _ _:=Equiv.ext fun _=>rfl
def act:Perm S →* Perm P:=
 if _:Finite S then
   if _:Finite P then
     (Perm.viaEmbeddingHom (place S P B)).comp (onBlock S P B)
   else 1
 else 1
variable [s:Finite S] [p:Finite P]
lemma act_place g x:
   act S P B g (place S P B x)=place S P B (onBlock S P B g x):=by
 rw [act,dite_eq_left s,dite_eq_left p]
 exact Perm.viaEmbedding_apply ..
open NSA
def hact (S P:Obj.{0}) (B:(fixed ℕ)) (g:HPerm S):HPerm P:=
 (by refine (im (ad (ad (ad (ad start S) P) B) g) _).pick ?_;rintro ⟨⟨⟨⟨_,S⟩,P⟩,B⟩,g⟩;exact act S P B g)
@[simp] lemma hact_one (S P B):hact S P B 1=1:=by
 refine (ask (ad (ad (ad start S) P) B) _).use ?_;rintro ⟨⟨⟨_,S⟩,P⟩,B⟩;exact map_one (act ..)
lemma hact_mul (S P B g h):
   hact S P B (g*h)=hact S P B g*hact S P B h:=by
 refine (ask (ad (ad (ad (ad (ad start S) P) B) g) h) _).use ?_;rintro ⟨⟨⟨⟨⟨_,S⟩,P⟩,B⟩,g⟩,h⟩;exact map_mul (act ..) _ _
end XTR.AEP
end
-- OAI.NumberTheory.RankCircuits.HZMod
noncomputable section
namespace NSA
def HZMod (n:(fixed ℕ)):Obj:=(obj (ad start n) (by rintro ⟨_,n⟩;exact ZMod n))
variable (n:(fixed ℕ))
instance:Zero (HZMod n):=⟨(by refine (im (ad start n) _).pick ?_;rintro ⟨_,n⟩;exact 0)⟩
instance:Add (HZMod n):=⟨fun x y=>(by refine (im (ad (ad (ad start n) x) y) _).pick ?_;rintro ⟨⟨⟨_,n⟩,x⟩,y⟩;exact x+y)⟩
instance:Neg (HZMod n):=⟨fun x=>(by refine (im (ad (ad start n) x) _).pick ?_;rintro ⟨⟨_,n⟩,x⟩;exact -x)⟩
instance:Sub (HZMod n):=⟨fun x y=>(by refine (im (ad (ad (ad start n) x) y) _).pick ?_;rintro ⟨⟨⟨_,n⟩,x⟩,y⟩;exact x - y)⟩
instance:Nonempty (HZMod n):=⟨0⟩
lemma HZMod.finite (h:n≠0):HFinite (HZMod n):=by
 revert h;refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩ h
 let:NeZero n:=⟨h⟩
 infer_instance
instance [h:NeZero n]:HFinite (HZMod n):=
 HZMod.finite n (NeZero.ne _)
instance:One (HZMod n):=⟨(by refine (im (ad start n) _).pick ?_;rintro ⟨_,n⟩;exact 1)⟩
instance:Mul (HZMod n):=⟨fun x y=>(by refine (im (ad (ad (ad start n) x) y) _).pick ?_;rintro ⟨⟨⟨_,n⟩,x⟩,y⟩;exact x*y)⟩
def HZMod.val {n:(fixed ℕ)} (x:HZMod n):(fixed ℕ):=(by refine (im (ad (ad start n) x) _).pick ?_;rintro ⟨⟨_,n⟩,x⟩;exact x.val)
lemma HZMod.card (h:n≠0):hcard (HZMod n)=n:=by
 revert h;refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩ h
 let:NeZero n:=⟨h⟩
 exact Nat.card_eq_fintype_card.trans (ZMod.card _)
end NSA
end
-- OAI.NumberTheory.RankCircuits.Igneous.Packet
noncomputable section
namespace Igneous
open EC NSA Growth ScaleSeq
namespace Rack
variable {E:Env}
scoped instance radixNeZero (E:EC.Base):NeZero E.ℓ:=⟨E.ell.prop.pos.ne'⟩
variable (r:Rack) (u:Job E)
abbrev Marks:=r.Marker→ZMod u.d
abbrev Bits (r:Rack) (E:Env):=r.Bit→ZMod E.ℓ
abbrev Letter (i:r.Level):=Grid (r.side u i)
abbrev Letters:=(row:r.Row) → r.Letter u row.1
abbrev Dummy:=ZMod (r.step u^48)
abbrev Soundings:=Fin r.radio.echoes→ZMod u.d
abbrev Annex:=r.Marks u × r.Soundings u
abbrev Packet:=r.Marks u × r.Bits E × r.Letters u × r.Dummy u × r.Annex u
example:Finite (r.Packet u):=by infer_instance
abbrev Registry:=r.Axis→Grid u.d
namespace Radio
abbrev Dirt:=Fin (2^r.radio.dirty)
abbrev Coin:=Fin (2^r.radio.flips)
abbrev Bank:=Fin r.radio.slips→((Coin r × Coin r) × (Coin r × Coin r))
abbrev Feed:=r.Packet u × Bank r
abbrev Feedstock:=Feed r u × (Fin r.radio.rooms→Feed r u)
def wordLength:ℕ:=
 ⌈(r.radio.aepBatch:ℝ)*(Real.log (Nat.card (Feedstock r u))/Real.log 2)
   + Real.sqrt r.radio.aepBatch⌉₊
abbrev Button:=Fin (wordLength r u)
abbrev Blob:=Button r u→Bool
abbrev Reel:=Fin r.radio.replicas→Blob r u × Bool
open Equiv
def feed:Perm (r.Packet u) →* Perm (Feedstock r u) where
 toFun p:=prodCongr (prodCongr p (Equiv.refl _)) (Equiv.refl _)
 map_one':=Equiv.ext fun _=>rfl
 map_mul' _ _:=Equiv.ext fun _=>rfl
def repeater:Perm (Blob r u) →* Perm (Reel r u) where
 toFun p:=arrowCongr (Equiv.refl _) (prodCongr p (Equiv.refl _))
 map_one':=Equiv.ext fun _=>rfl
 map_mul' _ _:=Equiv.ext fun _=>rfl
def encode:Perm (Feedstock r u) →* Perm (Blob r u):=
 XTR.AEP.act _ _ r.radio.aepBatch
end Radio
open Radio
def Pod:=Dirt r × Reel r u
instance:Finite (r.Pod u):=by unfold Pod;infer_instance
instance:Nonempty (r.Pod u):=by unfold Pod;infer_instance
def radioIn:Equiv.Perm (Reel r u) →* Equiv.Perm (r.Pod u) where
 toFun p:=Equiv.prodCongr (Equiv.refl _) p
 map_one':=Equiv.ext fun _=>rfl
 map_mul' _ _:=Equiv.ext fun _=>rfl
variable {r u} in
def hearPod:Equiv.Perm (r.Packet u) →* Equiv.Perm (r.Pod u):=
 (radioIn r u).comp ((repeater r u).comp ((encode r u).comp (feed r u)))
abbrev Cell:=r.Registry u × r.Pod u
variable {r u}
def signal (t:r.Marks u) (b:r.Bits E):r.Col→ℤ
 | .inl k=>(t k).val
 | .inr j=>(b j).val
variable (r u) in
def chop (i:r.Level):Grid u.d →+ r.Letter u i where
 toFun p:=⟨r.cut u i•(p:Pt),by
   change r.side u i•(r.cut u i•(p:Pt))=0
   rw [←mul_smul,Rack.side_cut,Grid.val_killed]⟩
 map_zero':=Subtype.ext (smul_zero _)
 map_add' _ _:=Subtype.ext (smul_add _ _ _)
def modulate (t:r.Marks u) (b:r.Bits E):r.Registry u →+ r.Letters u where
 toFun ρ row:=r.chop u row.1 (∑ c,signal t b c•ρ (row,c))
 map_zero':=by funext row;simp only [Pi.zero_apply,smul_zero,Finset.sum_const_zero,map_zero]
 map_add':=by intros;funext row;simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib,map_add]
def advance (ρ:r.Registry u):Equiv.Perm (r.Packet u) where
 toFun
   | (t,b,x,d,s)=>(t,b,x+modulate t b ρ,d,s)
 invFun
   | (t,b,x,d,s)=>(t,b,x - modulate t b ρ,d,s)
 left_inv:=by rintro ⟨t,b,x,d,s⟩;simp
 right_inv:=by rintro ⟨t,b,x,d,s⟩;simp
lemma advance_add (ρ σ:r.Registry u):
   advance (ρ+σ)=advance ρ*advance σ:=by
 apply Equiv.ext
 rintro ⟨t,b,x,d,s⟩
 simp [advance,add_assoc,add_comm (modulate t b σ)]
def cellShift (ρ:r.Registry u):Equiv.Perm (r.Cell u):=
 Equiv.prodCongr (Equiv.addLeft ρ) (Equiv.refl _)
def observe (a:r.Cell u):r.Pod u:=
 hearPod (advance a.1) a.2
lemma observe_cellShift (ρ:r.Registry u) (a:r.Cell u):
   observe (cellShift ρ a)=hearPod (advance ρ) (observe a):=by
 change hearPod (advance (ρ+a.1)) a.2=_
 rw [advance_add,map_mul];rfl
def packCell (ρ:r.Registry u) (ω:r.Pod u):r.Cell u:=
 (ρ,(hearPod (advance ρ)).symm ω)
@[simp] lemma fst_packCell (ρ:r.Registry u) (ω:r.Pod u):
   (packCell ρ ω).1=ρ:=rfl
@[simp] lemma observe_packCell (ρ:r.Registry u) (ω:r.Pod u):
   observe (packCell ρ ω)=ω:=Equiv.apply_symm_apply _ _
@[simp] lemma packCell_observe (a:r.Cell u):
   packCell a.1 (observe a)=a:=
 Prod.ext rfl (Equiv.symm_apply_apply _ _)
lemma cell_ext {a b:r.Cell u} (hf:a.1=b.1) (ho:observe a=observe b):
   a=b:=
 calc
   _=packCell a.1 (observe a):=(packCell_observe _).symm
   _=packCell b.1 (observe b):=by rw [hf,ho]
   _=_:=packCell_observe _
end Rack
open scoped Rack
variable (E:Env)
abbrev GridM:=HGrid (masterN E)
instance:NeZero (masterN E):=⟨(masterN_pos E).ne'⟩
instance (i:Level):NeZero (sideN E i):=⟨by refine (ask (ad (crJ E) i) _).use ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,i⟩;exact NeZero.ne _⟩
def radix:(fixed ℕ):=std E.ℓ
instance:NeZero (radix E):=⟨by refine (ask start _).use ?_;rintro _;exact NeZero.ne _⟩
abbrev Marks:=(Arr Marker (HZMod (masterN E)))
abbrev Bits:=(Arr Bit (HZMod (radix E)))
abbrev Letter (i:Level):=HGrid (sideN E i)
def Letters:Obj:=(obj (crJ E) (by rintro ⟨⟨_,rk⟩,uJob⟩;exact rk.Letters uJob))
def letter (x:Letters E) (r:Row):Letter E (rowLevel r):=(by refine (im (ad (ad (crJ E) x) r) _).pick ?_;rintro ⟨⟨⟨⟨_,rk⟩,uJob⟩,x⟩,r⟩;exact x r)
abbrev Dummy:=HZMod (stepN E^48)
instance:NeZero (stepN E):=⟨by refine (ask (crJ E) _).use ?_;rintro ⟨⟨_,rk⟩,uJob⟩;exact NeZero.ne _⟩
def Packet:Obj:=(obj (crJ E) (by rintro ⟨⟨_,rk⟩,uJob⟩;exact rk.Packet uJob))
instance:HFinite (Letters E):=by refine (ask (crJ E) _).use ?_;rintro ⟨⟨_,rk⟩,uJob⟩;infer_instance
instance:Nonempty (Letters E):=by refine (ask (crJ E) _).use ?_;rintro ⟨⟨_,rk⟩,uJob⟩;infer_instance
instance:HFinite (Packet E):=by refine (ask (crJ E) _).use ?_;rintro ⟨⟨_,rk⟩,uJob⟩;infer_instance
instance:Nonempty (Packet E):=by refine (ask (crJ E) _).use ?_;rintro ⟨⟨_,rk⟩,uJob⟩;infer_instance
def Pod:Obj:=(obj (crJ E) (by rintro ⟨⟨_,rk⟩,uJob⟩;exact rk.Pod uJob))
instance:HFinite (Pod E):=by refine (ask (crJ E) _).use ?_;rintro ⟨⟨_,rk⟩,uJob⟩;infer_instance
instance:Nonempty (Pod E):=by refine (ask (crJ E) _).use ?_;rintro ⟨⟨_,rk⟩,uJob⟩;infer_instance
abbrev Registry:=(Arr Axis (GridM E))
abbrev Cell:=(ProdObj (Registry E) (Pod E))
example:HFinite (Cell E):=inferInstance
example:HFinite (Marks E):=inferInstance
example:HFinite (Bits E):=inferInstance
example:HFinite (Dummy E):=inferInstance
variable {E}
def marks (x:Packet E):Marks E:=(by refine (im (ad (crJ E) x) _).pick ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,x⟩;exact x.1)
def bits (x:Packet E):Bits E:=(by refine (im (ad (crJ E) x) _).pick ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,x⟩;exact x.2.1)
def letters (x:Packet E):Letters E:=(by refine (im (ad (crJ E) x) _).pick ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,x⟩;exact x.2.2.1)
def dummy (x:Packet E):Dummy E:=(by refine (im (ad (crJ E) x) _).pick ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,x⟩;exact x.2.2.2.1)
def spare (x:Packet E):Marks E:=(by refine (im (ad (crJ E) x) _).pick ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,x⟩;exact x.2.2.2.2.1)
def chop (i:Level) (z:GridM E):Letter E i:=
 (by refine (im (ad (ad (crJ E) i) z) _).pick ?_;rintro ⟨⟨⟨⟨_,rk⟩,uJob⟩,i⟩,z⟩;exact rk.chop uJob i z)
def advance (ρ:Registry E):HPerm (Packet E):=(by refine (im (ad (crJ E) ρ) _).pick ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,ρ⟩;exact Rack.advance (r:=rk) (u:=uJob) ρ)
def cellShift (ρ:Registry E):HPerm (Cell E):=(by refine (im (ad (crJ E) ρ) _).pick ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,ρ⟩;exact Rack.cellShift (r:=rk) (u:=uJob) ρ)
def hearPod (p:HPerm (Packet E)):HPerm (Pod E):=(by refine (im (ad (crJ E) p) _).pick ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,p⟩;exact Rack.hearPod (r:=rk) (u:=uJob) p)
def observe (a:Cell E):Pod E:=(by refine (im (ad (crJ E) a) _).pick ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,a⟩;exact Rack.observe (r:=rk) (u:=uJob) a)
def packCell (ρ:Registry E) (ω:Pod E):Cell E:=
 (by refine (im (ad (ad (crJ E) ρ) ω) _).pick ?_;rintro ⟨⟨⟨⟨_,rk⟩,uJob⟩,ρ⟩,ω⟩;exact Rack.packCell (r:=rk) (u:=uJob) ρ ω)
lemma observe_cellShift (ρ:Registry E) (a:Cell E):
   observe (cellShift ρ a)=hearPod (advance ρ) (observe a):=by
 refine (ask (ad (ad (crJ E) ρ) a) _).use ?_;rintro ⟨⟨⟨⟨_,rk⟩,uJob⟩,ρ⟩,a⟩;exact Rack.observe_cellShift ..
@[simp] lemma fst_packCell (ρ:Registry E) (ω:Pod E):
   ifst (packCell ρ ω)=ρ:=by refine (ask (ad (ad (crJ E) ρ) ω) _).use ?_;rintro ⟨⟨⟨⟨_,rk⟩,uJob⟩,ρ⟩,ω⟩;rfl
@[simp] lemma observe_packCell (ρ:Registry E) (ω:Pod E):
   observe (packCell ρ ω)=ω:=by refine (ask (ad (ad (crJ E) ρ) ω) _).use ?_;rintro ⟨⟨⟨⟨_,rk⟩,uJob⟩,ρ⟩,ω⟩;exact Rack.observe_packCell ..
@[simp] lemma packCell_observe (a:Cell E):
   packCell (ifst a) (observe a)=a:=by
 refine (ask (ad (crJ E) a) _).use ?_;rintro ⟨⟨⟨_,rk⟩,uJob⟩,a⟩;exact Rack.packCell_observe ..
universe u v
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
scoped instance {A:Obj.{u}} {B:Obj.{v}} [a:Nonempty A] [b:Nonempty B]:
   Nonempty (ProdObj A B):=by
 obtain ⟨x⟩:=a
 obtain ⟨y⟩:=b
 exact ⟨ipair x y⟩

scoped instance {A:Obj.{u}} {B:Obj.{v}} [b:Nonempty B]:Nonempty (Arr A B):=by
 obtain ⟨j,a,c,h,k⟩:=pair_rep_hy A B
 apply (tr_nonempty _ _ (rep_arr h k)).mpr
 exact ((tr_nonempty _ _ k).mp b).mono fun i e=>by
   obtain ⟨y⟩:=e
   exact ⟨fun _=>y⟩

example:Nonempty (Cell E):=inferInstance
end Igneous
end
end OAI.NumberTheory.RankCircuits

-- OAI.NumberTheory.RankCircuits.Pas.Block.Bundle
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix
variable {S L R:Type*}
open Classical in
def bundle [Zero R] (A:S → Matrix L L R):Matrix (S × L) (S × L) R:=
  of fun i j => if i.1=j.1 then A i.1 i.2 j.2 else 0
open Classical in
def strand (L:Type*) [Zero R] (P:Matrix S S R):Matrix (S × L) (S × L) R:=
  of fun i j => if i.2=j.2 then P i.1 j.1 else 0
section Base
variable [Zero R] (A:S → Matrix L L R) (P:Matrix S S R)
variable {T:Type*} [Zero T]
lemma bundle_apply [DecidableEq S] (i j:S × L):
    bundle A i j=if i.1=j.1 then A i.1 i.2 j.2 else 0:=by
  unfold bundle;rw [of_apply];congr
lemma strand_apply [DecidableEq L] (i j:S × L):
    strand L P i j=if i.2=j.2 then P i.1 j.1 else 0:=by
  unfold strand;rw [of_apply];congr
lemma bundle_map (f:R → T) (hf:f 0=0):
    bundle (fun s => (A s).map f)=(bundle A).map f:=by
  classical
  ext;simp [bundle_apply,apply_ite f,hf]
lemma strand_map (L:Type*) (P:Matrix S S R) (f:R → T) (hf:f 0=0):
    strand L (P.map f)=(strand L P).map f:=by
  classical
  ext;simp [strand_apply,apply_ite f,hf]
lemma bundle_comp [DecidableEq S]:
    bundle A=Matrix.comp _ _ _ _ _ (diagonal A):=by
  ext i j;by_cases h:i.1=j.1 <;> simp [bundle_apply,h]
lemma bundle_zero:bundle (fun _:S => (0:Matrix L L R))=0:=by
  classical
  ext;simp [bundle_apply]
lemma strand_zero (L:Type*):strand L (0:Matrix S S R)=0:=by
  classical
  ext;simp [strand_apply]
lemma bundle_diag [DecidableEq S] [DecidableEq L] (f:S → L → R):
    bundle (fun s => diagonal (f s))=diagonal (fun i => f i.1 i.2):=by
  rw [bundle_comp,comp_diagonal_diagonal]
lemma strand_diag [DecidableEq S] [DecidableEq L] (d:S → R):
    strand L (diagonal d)=diagonal (fun i => d i.1):=by
  ext ⟨i,v⟩ ⟨j,w⟩;by_cases h:v=w <;> simp [diagonal_apply,strand_apply,h]
end Base
section Algebra
variable [Semiring R] (A B:S → Matrix L L R)
lemma bundle_one [DecidableEq S] [DecidableEq L]:
    bundle (fun _:S => (1:Matrix L L R))=1:=
  bundle_diag (fun _ _ => 1)
lemma strand_one (L:Type*) [DecidableEq S] [DecidableEq L]:
    strand L (1:Matrix S S R)=1:=
  strand_diag (fun _ => 1)
lemma bundle_add:bundle (fun s => A s + B s)=bundle A + bundle B:=by
  classical
  ext i j;by_cases h:i.1=j.1 <;> simp [bundle_apply,h]
lemma strand_add (L:Type*) (P Q:Matrix S S R):
    strand L (P+Q)=strand L P + strand L Q:=by
  classical
  ext i j;by_cases h:i.2=j.2 <;> simp [strand_apply,h]
lemma strand_comp (L:Type*) [DecidableEq L] [Fintype L] (P:Matrix S S R):
    strand L P=Matrix.comp _ _ _ _ _ (P.map (Matrix.scalar L)):=by
  ext i j;simp [strand_apply,scalar_apply,diagonal_apply]
variable [Fintype S]
lemma comp_mul [Fintype L] (P Q:Matrix S S (Matrix L L R)):
    Matrix.comp _ _ _ _ _ (P*Q)=
      Matrix.comp _ _ _ _ _ P*Matrix.comp _ _ _ _ _ Q:=by
  classical
  exact (Matrix.compRingEquiv S L R).map_mul P Q
lemma strand_mul (L:Type*) [Fintype L] (P Q:Matrix S S R):
    strand L (P*Q)=strand L P*strand L Q:=by
  classical
  rw [strand_comp,strand_comp,strand_comp,Matrix.map_mul,comp_mul]
variable [Fintype L]
lemma bundle_mul:bundle (fun s => A s*B s)=bundle A*bundle B:=by
  classical
  rw [bundle_comp,bundle_comp,bundle_comp,← comp_mul,diagonal_mul_diagonal]
lemma strand_mul_bundle (P:Matrix S S R) (i j:S × L):
    (strand L P*bundle A) i j=P i.1 j.1*A j.1 i.2 j.2:=by
  classical
  rw [strand_comp,bundle_comp,← comp_mul,comp_apply,mul_diagonal,Matrix.map_apply,
    scalar_apply,diagonal_mul]
lemma bundle_mul_strand (P:Matrix S S R) (i j:S × L):
    (bundle A*strand L P) i j=A i.1 i.2 j.2*P i.1 j.1:=by
  classical
  rw [strand_comp,bundle_comp,← comp_mul,comp_apply,diagonal_mul,Matrix.map_apply,
    scalar_apply,mul_diagonal]
end Algebra
lemma strand_slide [CommSemiring R] [Fintype S] [Fintype L]
    (P:Matrix S S R) (A B:S → Matrix L L R)
    (h:∀ i j,P i j ≠ 0 → A j=B i):
    strand L P*bundle A=bundle B*strand L P:=by
  ext i j;rw [strand_mul_bundle,bundle_mul_strand]
  by_cases e:P i.1 j.1=0
  · rw [e,zero_mul,mul_zero]
  · rw [h i.1 j.1 e,mul_comm]
section Height
open Square
variable {K:Type*} [Field K]
lemma integral_strand (L:Type*) {P:Matrix S S K} (h:Integral P):
    Integral (strand L P):=by
  classical
  intro i j;rw [strand_apply];split
  · exact h _ _
  · exact isIntegral_zero
lemma integral_bundle {A:S → Matrix L L K} (h:∀ s,Integral (A s)):
    Integral (bundle A):=by
  classical
  intro i j;rw [bundle_apply];split
  · exact h _ _ _
  · exact isIntegral_zero
lemma rowHt_strand (L:Type*) [NumberField K] [Finite S] [Finite L]
    (P:Matrix S S K):
    rowHt (strand L P) ≤ rowHt P:=by
  classical
  let:=Fintype.ofFinite S
  let:=Fintype.ofFinite L
  refine rowHt_le.mpr ⟨rowHt_nonneg _,fun σ i => ?_⟩
  simpa [Fintype.sum_prod_type,strand_apply,apply_ite] using le_rowHt P σ i.1
lemma rowHt_bundle [NumberField K] [Finite S] [Finite L]
    {A:S → Matrix L L K} {r:ℝ}
    (hr:0 ≤ r) (h:∀ s,rowHt (A s) ≤ r):
    rowHt (bundle A) ≤ r:=by
  classical
  let:=Fintype.ofFinite S
  let:=Fintype.ofFinite L
  refine rowHt_le.mpr ⟨hr,fun σ i => ?_⟩
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simpa [bundle_apply,apply_ite] using (rowHt_le.mp (h i.1)).2 σ i.2
end Height
end OAI.NumberTheory.RankCircuits.Pas
end
end
