import Conjectures.Goldbach.Bsd386Dispersion.Volume000
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Pi
import Mathlib.Topology.Instances.PNat
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Continuous
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.Flat.Collision
section
open Finset Polynomial
abbrev Jet (ι:Type*):=MvPowerSeries ι ℤ
abbrev Poly (ι:Type*):=Polynomial (Jet ι)
abbrev Expn (ι:Type*):=ι →₀ ℕ
section Gap
variable {R:Type*} [CommRing R]
def readout (w:ℕ → ℤ):R[X] →+ R where
 toFun P:=P.sum fun j c => w j•c
 map_zero':=by simp
 map_add' _ _:=sum_add_index _ _ _ (fun _ => smul_zero _) (fun _ => smul_add _)
lemma readout_monomial (w:ℕ → ℤ) (i:ℕ) (c:R):
  readout w (monomial i c)=w i•c:=
 sum_monomial_index _ _ (smul_zero _)
lemma readout_shift (w:ℕ → ℤ) (P:R[X]) (j:ℕ) (c:R):
  readout w (P*monomial j c)=readout (fun i => w (i+j)) P*c:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq => rw [add_mul,map_add,map_add,hp,hq,add_mul]
 | monomial i b => rw [monomial_mul_monomial,readout_monomial,readout_monomial,smul_mul_assoc]
private def bin (a:ℕ):ℕ → ℕ → ℤ
 | 0,_ => 1
 | d+1,j => ∑ i∈range j,bin a d i - ∑ i∈range a,bin a d i
private lemma bin_diff (a d j:ℕ):
  bin a (d+1) (j+1)-bin a (d+1) j=bin a d j:=by
 rw [bin,bin,sum_range_succ]
 omega
private lemma bin_gap (a d j:ℕ) (hj:a≤j) (hj':j<a+d):
  bin a d j=0:=by
 induction d generalizing j with
 | zero => omega
 | succ d ih =>
   induction j,hj using Nat.le_induction with
   | base => rw [bin,sub_self]
   | succ j haj ij =>
     have t:=bin_diff a d j
     rw [ij (by omega),ih _ haj (by omega)] at t
     simpa using t
private lemma bin_succ (a d:ℕ) (P:R[X]):
  readout (bin a (d+1)) ((X-1)*P)=readout (bin a d) P:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq => rw [mul_add,map_add,hp,hq,map_add]
 | monomial i c =>
   rw [sub_mul,mul_comm X,monomial_mul_X,one_mul,map_sub,readout_monomial,
    readout_monomial,readout_monomial, ← sub_smul,bin_diff]
private lemma bin_hit (a d:ℕ) (P:R[X]):
  readout (bin a d) ((X-1)^d*P)=P.eval 1:=by
 induction d with
 | zero =>
   rw [pow_zero,one_mul]
   induction P using Polynomial.induction_on' with
   | add p q hp hq => rw [map_add,hp,hq,eval_add]
   | monomial i c => rw [eval_monomial,readout_monomial,bin,one_smul,one_pow,mul_one]
 | succ d ih => rw [pow_succ',mul_assoc,bin_succ,ih]
lemma gap_exists (b:ℤ) (d:ℕ):
  ∃ u v:ℕ → ℤ,
   (∀ j,u j≠0 → (j:ℤ)≤b) ∧
   (∀ j,v j≠0 → b+d<(j:ℤ)) ∧
   ∀ P:R[X],
    readout u ((X-1)^d*P)+readout v ((X-1)^d*P)=P.eval 1:=by
 let a:=(b+1).toNat
 let u (j:ℕ):=if j<a then bin a d j else 0
 let v (j:ℕ):=if j<a then 0 else bin a d j
 refine ⟨u,v,?_,?_,?_⟩
 · intro j h
   by_contra! hj
   exact h (ite_eq_right (by dsimp [a]; omega))
 · intro j h
   by_contra! hj
   apply h
   dsimp [v]
   split
   · rfl
   · exact bin_gap _ _ _ (by omega) (by dsimp [a]; omega)
 · intro P
   rw [← bin_hit a d P]
   generalize (X-1)^d*P=Q
   induction Q using Polynomial.induction_on' with
   | add p q hp hq => rw [map_add,map_add,map_add,add_add_add_comm,hp,hq]
   | monomial i c =>
     rw [readout_monomial,readout_monomial,readout_monomial, ← add_smul]
     congr 1
     dsimp [u,v]; split <;> simp
end Gap
variable {ι:Type*}
abbrev cf (n:Expn ι):Jet ι →ₗ[ℤ] ℤ:=MvPowerSeries.coeff n
abbrev varJet (i:ι):Jet ι:=MvPowerSeries.X i
abbrev eVar (i:ι):Expn ι:=Finsupp.single i 1
abbrev wt (w:ι → ℤ):Expn ι →+ ℤ:=Finsupp.weight w
@[simp] lemma wt_eVar (w:ι → ℤ) (i:ι):wt w (eVar i)=w i:=by
 simp [wt,eVar,Finsupp.weight_single]
lemma cf_one [DecidableEq ι] (n:Expn ι):
  cf n 1=if n=0 then 1 else 0:=MvPowerSeries.coeff_one n
lemma cf_varJet [DecidableEq ι] (n:Expn ι) (i:ι):
  cf n (varJet i)=if n=eVar i then 1 else 0:=MvPowerSeries.coeff_X n i
lemma cf_mul [DecidableEq ι] (n:Expn ι) (x y:Jet ι):
  cf n (x*y) = ∑ p∈antidiagonal n,cf p.1 x*cf p.2 y:=MvPowerSeries.coeff_mul ..
structure Grade (ι:Type*) where
 zone:Set ι
 w:ι → ℤ
 slope:ℤ
def Uses (g:Grade ι) (n:Expn ι):Prop := ∀ i∉g.zone,n i=0
def Bound (g:Grade ι) (d:ℤ) (P:Poly ι):Prop:=
 ∀ j n,cf n (P.coeff j)≠0 → Uses g n∧d≤wt g.w n+g.slope*j
variable {g g':Grade ι}
lemma Uses.zero:Uses g 0:=fun _ _ => rfl
lemma Uses.eVar {i:ι} (hi:i∈g.zone):Uses g (eVar i):=by
 classical
 intro j hj
 have h:i≠j:=by rintro rfl; contradiction
 simp [Collision.eVar,h]
lemma Uses.add {m n:Expn ι} (hm:Uses g m) (hn:Uses g n):
  Uses g (m+n):=
 fun i h => by simp [hm i h,hn i h]
namespace Bound
variable {P Q:Poly ι} {c d:ℤ}
lemma mono (hp:Bound g d P) (h:c≤d):Bound g c P:=
 fun j n hj => ⟨(hp j n hj).1,h.trans (hp j n hj).2⟩
lemma zero:Bound g d 0:=by intro j n; simp
lemma of_C {s:Jet ι}:
  Bound g d (C s) ↔ ∀ n,cf n s≠0 → Uses g n∧d≤wt g.w n:=by
 refine ⟨fun h n => by simpa using h 0 n, ?_⟩
 intro h j n
 cases j
 · simpa using h n
 · simp
lemma one:Bound g 0 1:=by
 classical
 rw [← map_one C,of_C]
 intro n hn
 have:n=0:=by simpa [cf_one] using hn
 subst n
 exact ⟨Uses.zero,by simp⟩
lemma varJet {i:ι} (hi:i∈g.zone):
  Bound g (g.w i) (C (varJet i)):=by
 classical
 rw [of_C]
 intro n hn
 have:n=eVar i:=by simpa [cf_varJet] using hn
 subst n
 exact ⟨Uses.eVar hi,by simp⟩
lemma X:Bound g g.slope X:=by
 classical
 intro j n
 rw [coeff_X]
 split
 · subst j
   intro hn
   have:n=0:=by simpa [cf_one] using hn
   subst n
   exact ⟨Uses.zero,by simp⟩
 · simp
lemma neg (hp:Bound g d P):Bound g d (-P):=fun j n h =>
 hp j n (by simpa using h)
lemma add (hp:Bound g d P) (hq:Bound g d Q):Bound g d (P+Q):=by
 intro j n h
 rw [coeff_add,map_add] at h
 by_cases h':cf n (P.coeff j)=0
 · exact hq j n (by simpa [h'] using h)
 · exact hp j n h'
lemma sub (hp:Bound g d P) (hq:Bound g d Q):Bound g d (P-Q):=
 sub_eq_add_neg P Q ▸ hp.add hq.neg
lemma sum {α:Type*} {s:Finset α} {f:α → Poly ι} (h : ∀ i∈s,Bound g d (f i)):
  Bound g d (∑ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [sum_empty]; exact zero
 | @insert i s hi ih =>
   rw [sum_insert hi]
   exact (h i (by simp)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))
lemma mul (hp:Bound g c P) (hq:Bound g d Q):Bound g (c+d) (P*Q):=by
 classical
 intro j n h
 rw [coeff_mul,map_sum] at h
 obtain ⟨⟨i,k⟩,hik,h⟩:=exists_ne_zero_of_sum_ne_zero h
 rw [cf_mul] at h
 obtain ⟨⟨s,t⟩,hst,h⟩:=exists_ne_zero_of_sum_ne_zero h
 obtain ⟨hs,hs'⟩:=hp i s (left_ne_zero_of_mul h)
 obtain ⟨ht,ht'⟩:=hq k t (right_ne_zero_of_mul h)
 have:i+k=j:=mem_antidiagonal.mp hik
 have:s+t=n:=mem_antidiagonal.mp hst
 subst j n
 refine ⟨hs.add ht, ?_⟩
 rw [map_add,Nat.cast_add,mul_add]
 omega
lemma mul0 (hp:Bound g 0 P) (hq:Bound g 0 Q):Bound g 0 (P*Q):=hp.mul hq
lemma pow (hp:Bound g d P) (n:ℕ):Bound g (n*d) (P^n):=by
 induction n with
 | zero => simpa using (one (g:=g))
 | succ n ih =>
   rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
   exact ih.mul hp
lemma pow0 (hp:Bound g 0 P) (n:ℕ):Bound g 0 (P^n):=by simpa using hp.pow n
lemma prod {α:Type*} {s:Finset α} {f:α → Poly ι} {d:α → ℤ}
  (h : ∀ i∈s,Bound g (d i) (f i)):
  Bound g (∑ i∈s,d i) (∏ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [sum_empty,prod_empty]; exact one
 | @insert i s hi ih =>
   rw [sum_insert hi,prod_insert hi]
   exact (h i (by simp)).mul (ih fun _ hj => h _ (mem_insert_of_mem hj))
lemma prod_const {α:Type*} {s:Finset α} {f:α → Poly ι}
  (h : ∀ i∈s,Bound g d (f i)):
  Bound g (s.card*d) (∏ i∈s,f i):=by simpa using prod h
lemma prod0 {α:Type*} {s:Finset α} {f:α → Poly ι}
  (h : ∀ i∈s,Bound g 0 (f i)):
  Bound g 0 (∏ i∈s,f i):=by simpa using prod h
lemma invOfUnit {s:Jet ι} (h:Bound g 0 (C s)) (u:ℤˣ):
  Bound g 0 (C (MvPowerSeries.invOfUnit s u)):=by
 classical
 rw [of_C] at h ⊢
 intro n
 induction n using WellFoundedLT.induction with
 | ind n ih =>
   intro hn
   change MvPowerSeries.coeff n (MvPowerSeries.invOfUnit s u)≠0 at hn
   rw [MvPowerSeries.coeff_invOfUnit] at hn
   split at hn
   · subst n
     exact ⟨Uses.zero,by simp⟩
   obtain ⟨⟨a,b⟩,hab,h'⟩:=exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
   split at h'
   case isFalse => contradiction
   rename_i hb
   obtain ⟨ha,ha'⟩:=h a (left_ne_zero_of_mul h')
   obtain ⟨hu,hb'⟩:=ih b hb (right_ne_zero_of_mul h')
   have:a+b=n:=mem_antidiagonal.mp hab
   subst n
   rw [map_add]
   exact ⟨ha.add hu,add_nonneg ha' hb'⟩
lemma readout_ne (hp:Bound g d P) {w:ℕ → ℤ} {n:Expn ι}
  (h:cf n (readout w P)≠0):
  Uses g n ∧ ∃ i:ℕ,w i≠0∧d≤wt g.w n+g.slope*i:=by
 change cf n (P.sum _)≠0 at h
 rw [Polynomial.sum_def,map_sum] at h
 obtain ⟨i,_,hi⟩:=exists_ne_zero_of_sum_ne_zero h
 rw [map_smul,smul_eq_mul] at hi
 obtain ⟨h,h'⟩:=hp i n (right_ne_zero_of_mul hi)
 exact ⟨h,i,left_ne_zero_of_mul hi,h'⟩
end Bound
lemma cf_mul_sep (hz:Disjoint g.zone g'.zone)
  {u v:Expn ι} (hu:Uses g u) (hv:Uses g' v)
  {x y:Jet ι} (hx : ∀ n,cf n x≠0 → Uses g n)
  (hy : ∀ n,cf n y≠0 → Uses g' n):
  cf (u+v) (x*y)=cf u x*cf v y:=by
 classical
 rw [cf_mul,sum_eq_single (u,v)]
 · rintro ⟨a,b⟩ hab hne
   have h:a+b=u+v:=mem_antidiagonal.mp hab
   by_contra! hn
   have ha:=hx a (left_ne_zero_of_mul hn)
   have hb:=hy b (right_ne_zero_of_mul hn)
   have hau:a=u:=by
    ext i
    by_cases hi:i∈g.zone
    · have hi':i∉g'.zone:=Set.disjoint_left.mp hz hi
      simpa [hv i hi',hb i hi'] using congrArg (fun n:Expn ι => n i) h
    · rw [ha i hi,hu i hi]
   subst a
   exact hne (by rw [add_left_cancel h])
 · simp
lemma readout_mul_sep (w:ℕ → ℤ) (hz:Disjoint g.zone g'.zone)
  {c:ℤ} {P Q:Poly ι} (hp:Bound g c P) (hq:Bound g' 0 Q)
  {u v:Expn ι} (hu:Uses g u) (hv:Uses g' v)
  (slope:g'.slope = -1) {e:ℕ} (he:wt g'.w v≤e):
  cf (u+v) (readout w (P*Q)) =
   ∑ j:Fin (e+1),cf u (readout (fun i => w (i+j.val)) P)*cf v (Q.coeff j):=by
 let f (j:ℕ):=cf u (readout (fun i => w (i+j)) P)*cf v (Q.coeff j)
 calc
  _ = ∑ j∈Q.support,f j:=by
   conv_lhs => rw [← Q.sum_monomial_eq,Polynomial.sum_def,mul_sum,map_sum,map_sum]
   apply sum_congr rfl
   intro j _
   rw [readout_shift]
   exact cf_mul_sep hz hu hv (fun _ h => (hp.readout_ne h).1) (fun _ h => (hq _ _ h).1)
  _ = ∑ j∈range (e+1),f j:=by
   refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
   · intro j _ hj
     rw [mem_range] at hj
     have:cf v (Q.coeff j)=0:=by
      by_contra! h
      have t:=(hq _ _ h).2
      rw [slope,neg_one_mul] at t
      omega
     simp [f,this]
   · intro j _ hj
     rw [Polynomial.mem_support_iff,not_not] at hj
     simp [f,hj]
  _=_:=(Fin.sum_univ_eq_sum_range f _).symm
structure Initial (w:ι → ℤ) (x:Jet ι) (u:Expn ι):Prop where
 coeff:cf u x=1
 least : ∀ n,cf n x≠0 → n≠u → wt w u<wt w n
namespace Initial
variable {w:ι → ℤ} {x y:Jet ι} {u v:Expn ι}
lemma unique (hx:Initial w x u) {n} (hne:cf n x≠0) (hw:wt w n≤wt w u):
  n=u:=by_contra fun h => (hx.least _ hne h).not_ge hw
lemma lower (hx:Initial w x u) {n} (hne:cf n x≠0):wt w u≤wt w n:=by
 by_cases h:n=u
 · rw [h]
 · exact (hx.least _ hne h).le
lemma one:Initial w 1 0:=by
 classical
 exact ⟨by simp [cf_one],fun n hn h => by simp [cf_one,h] at hn⟩
lemma varJet (i:ι):Initial w (varJet i) (eVar i):=by
 classical
 exact ⟨by simp [cf_varJet],fun n hn h => by simp [cf_varJet,h] at hn⟩
lemma add (hx:Initial w x u) (hy:Initial w y v) (h:wt w u<wt w v):
  Initial w (x+y) u where
 coeff:=by
  have:cf u y=0:=by_contra fun h' => h.not_ge (hy.lower h')
  rw [map_add,hx.coeff,this,add_zero]
 least n hn hne:=by
  by_cases h':cf n y=0
  · exact hx.least _ (by simpa [h'] using hn) hne
  · exact h.trans_le (hy.lower h')
lemma mul (hx:Initial w x u) (hy:Initial w y v):
  Initial w (x*y) (u+v):=by
 classical
 have H (a b:Expn ι) (hne:cf a x*cf b y≠0) (hle:wt w (a+b)≤wt w (u+v)):
   a=u∧b=v:=by
  have h₁:=hx.lower (left_ne_zero_of_mul hne)
  have h₂:=hy.lower (right_ne_zero_of_mul hne)
  rw [map_add,map_add] at hle
  exact ⟨hx.unique (left_ne_zero_of_mul hne) (by omega),
   hy.unique (right_ne_zero_of_mul hne) (by omega)⟩
 constructor
 · rw [cf_mul,sum_eq_single (u,v)]
   · simp [hx.coeff,hy.coeff]
   · rintro ⟨a,b⟩ hab h
     have he:a+b=u+v:=mem_antidiagonal.mp hab
     by_contra! hne
     obtain ⟨rfl,rfl⟩:=H a b hne (by rw [he])
     exact h rfl
   · simp
 · intro n hn h
   rw [cf_mul] at hn
   obtain ⟨⟨a,b⟩,hab,hne⟩:=exists_ne_zero_of_sum_ne_zero hn
   have:a+b=n:=mem_antidiagonal.mp hab
   subst n
   by_contra! hle
   obtain ⟨rfl,rfl⟩:=H a b hne hle
   exact h rfl
lemma prod {α:Type*} {s:Finset α} {f:α → Jet ι} {u:α → Expn ι}
  (h : ∀ i∈s,Initial w (f i) (u i)):
  Initial w (∏ i∈s,f i) (∑ i∈s,u i):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [sum_empty,prod_empty]; exact one
 | @insert i s hi ih =>
   rw [sum_insert hi,prod_insert hi]
   exact (h i (by simp)).mul (ih fun _ hj => h _ (mem_insert_of_mem hj))
end Initial
end
section
open Finset
def energy:Multiset ℕ →+ ℕ where
 toFun l:=(l.map (·+1)).sum
 map_zero':=rfl
 map_add':=by simp
@[simp] lemma energy_cons (j:ℕ) (l:Multiset ℕ):
  energy (j ::ₘ l)=(j+1)+energy l:=by simp [energy]; omega
abbrev States (e:ℕ):={l:Multiset ℕ // energy l≤e}
lemma card_le_energy (l:Multiset ℕ):l.card≤energy l:=by simp [energy]
lemma count_ge_energy {l:Multiset ℕ} {j:ℕ} (hj:energy l≤j):
  l.count j=0:=by
 induction l using Multiset.induction_on with
 | empty => simp
 | cons i l ih =>
   rw [energy_cons] at hj
   rw [Multiset.count_cons,ih (by omega),ite_eq_right (by omega)]
def counts (e:ℕ):States e ↪ (Fin e → Fin (e+1)) where
 toFun l j:=⟨l.val.count j.val,Nat.lt_succ_of_le ((Multiset.count_le_card ..).trans
  ((card_le_energy _).trans l.property))⟩
 inj':=by
  intro a b h
  refine Subtype.ext ?_
  ext j
  by_cases hj:j<e
  · exact congrArg Fin.val (congrFun h ⟨j,hj⟩)
  · simp [count_ge_energy (a.property.trans (not_lt.mp hj)),
     count_ge_energy (b.property.trans (not_lt.mp hj))]
instance statesFinite (e:ℕ):Fintype (States e):=
 Fintype.ofInjective (counts e) (counts e).injective
instance (e:ℕ):Nonempty (States e):=⟨⟨0,by simp⟩⟩
def N (e:ℕ):=Fintype.card (States e)
lemma N_pos (e:ℕ):0<N e:=Fintype.card_pos
lemma N_mono:Monotone N:=fun _ e h =>
 Fintype.card_le_of_injective (fun l => ⟨l.1,l.2.trans h⟩)
  (fun _ _ h => Subtype.ext (congrArg (fun l:States e => l.val) h))
def part:ℕ → Multiset ℕ
 | 0 => 0
 | j+1 => j ::ₘ 0
@[simp] lemma energy_part (k:ℕ):energy (part k)=k:=by cases k <;> simp [part,energy]
section Bag
variable {ι:Type*} [Fintype ι]
def bag (k:ι → ℕ) := ∑ i,part (k i)
lemma energy_bag (k:ι → ℕ):energy (bag k) = ∑ i,k i:=by simp [bag]
lemma count_bag (k:ι → ℕ) (j:ℕ):
  (bag k).count j = ∑ i,if k i=j+1 then 1 else 0:=by
 unfold bag
 generalize (univ:Finset ι)=s
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   rw [sum_insert hi,sum_insert hi,Multiset.count_add,ih]
   cases k i <;> simp [part,Multiset.count_singleton,eq_comm]
variable {R:Type*} [CommMonoid R]
def arr (F:ℕ → R) (n:ℕ) (l:Multiset ℕ):R:=
 (l.map fun j => F (j+1)).prod*F 0^(n-l.card)
lemma arr_bag (F : ℕ → R) (k : ι → ℕ) :
    arr F (Fintype.card ι) (bag k) = ∏ i, F (k i) := by
  suffices ∀ s : Finset ι, let l := ∑ i ∈ s, part (k i)
               l.card ≤ s.card ∧ arr F s.card l = ∏ i ∈ s, F (k i) from
    by simpa only [card_univ, bag] using (this univ).2
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp [arr]
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [sum_insert hi, prod_insert hi, card_insert_of_notMem hi, ← ih.2]
    have := ih.1
    generalize (∑ i ∈ s, part (k i)) = l at this
    cases k i with
    | zero =>
      simp only [part, zero_add, arr]
      constructor
      · omega
      · rw [Nat.succ_sub this, pow_succ]
        ac_rfl
    | succ j => simpa [part, arr, mul_assoc]
end Bag
variable {m:ℕ}
lemma exists_bag_eq (l : Multiset ℕ) (h : energy l ≤ m) :
    ∃ k : Fin m → ℕ, bag k = l := by
  induction l using Multiset.induction_on generalizing m with
  | empty => exact ⟨fun _ => 0, by simp [bag, part]⟩
  | cons j l ih =>
    rw [energy_cons] at h
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨k,hk⟩ := ih (m := m) (by omega)
      refine ⟨Fin.cons (j+1) k, ?_⟩
      simp [bag, Fin.sum_univ_succ, ← hk, part]
def column (r:Fin m → ℕ) (j:ℕ):ℕ := ∑ i,if j<r i then 1 else 0
lemma column_count (r:Fin m → ℕ) (j:ℕ):
  column r j=column r (j+1)+(bag r).count j:=by
 rw [count_bag]
 simp only [column, ← sum_add_distrib]
 exact sum_congr rfl fun i _ => by split_ifs <;> omega
lemma column_ge (r : Fin m → ℕ) (hr : ∀ i, r i ≤ m) {j : ℕ} (hj : m ≤ j) :
    column r j = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (not_lt.mpr ((hr i).trans hj))
lemma bag_eq_of_col {r s : Fin m → ℕ} (hr : ∀ i, r i ≤ m) (hs : ∀ i, s i ≤ m)
    (h : ∀ j : Fin m, column r j = column s j) :
    bag r = bag s := by
  have H (j : ℕ) : column r j = column s j := by
    rcases lt_or_ge j m with hj|hj
    · exact h ⟨j,hj⟩
    · rw [column_ge _ hr hj, column_ge _ hs hj]
  ext j
  have h' := H j
  rw [column_count r j, column_count s j, H] at h'
  exact add_left_cancel h'
lemma sum_ilt {a : ℕ} (ha : a ≤ m) :
    ∑ i : Fin m, (if (i:ℕ) < a then 1 else 0 : ℕ) = a := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < a then 1 else 0)]
  rw [sum_boole, show {j ∈ range m | j < a} = range a by
    ext; simp only [mem_filter, mem_range]; omega]
  simp
lemma sum_column (r : Fin m → ℕ) (hr : ∀ i, r i ≤ m) :
    ∑ j : Fin m, column r j = ∑ i, r i := by
  simp only [column]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_ilt (hr i)
def wgt (s:Fin m → ℕ):ℕ := ∑ j:Fin m,(2*(j:ℕ)+1)*s j
structure Slice (m e t : ℕ) where
  r : Fin t → Fin m → ℕ
  le : ∀ a i, r a i ≤ m
  bound : ∀ a, ∑ i, r a i ≤ e
  c : Fin t → Fin m → ℕ
  eq : ∀ a i, c a i = column (r a) i
  inj : Function.Injective c
  level : ∀ a b, wgt (c a) = wgt (c b)
lemma Slice.bound' {e t:ℕ} (S:Slice m e t) (a:Fin t):
  ∑ j,S.c a j≤e:=by
 simp_rw [S.eq]
 rw [sum_column _ (S.le a)]
 exact S.bound _
lemma slice_exists {e t : ℕ} (h : e ≤ m) (ht : (2 * m^2 + 1) * t ≤ N e) :
    Nonempty (Slice m e t) := by
  choose r hr using fun a : States e => exists_bag_eq a.val (a.property.trans h)
  have bd (a : States e) : ∑ i, r a i ≤ e := by
    rw [← energy_bag, hr]
    exact a.property
  have le (a : States e) (i : Fin m) : r a i ≤ m :=
    (single_le_sum (f := r a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      ((bd _).trans h)
  let c (a : States e) (j : Fin m) := column (r a) j
  have bound (a : States e) : wgt (c a) ≤ 2 * m^2 := calc
    _ ≤ 2*m * ∑ j : Fin m, column (r a) j := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by
      rw [sum_column _ (le a), sq, ← mul_assoc]
      exact Nat.mul_le_mul_left _ ((bd a).trans h)
  let w (a : States e) : Fin (2*m^2+1) := ⟨wgt (c a),Nat.lt_succ_of_le (bound a)⟩
  obtain ⟨n,hn⟩ : ∃ n, t ≤ Fintype.card {a // w a = n} := by
    by_contra! hall
    apply not_lt.mpr ht
    rw [N, ← Fintype.card_congr (Equiv.sigmaFiberEquiv w), Fintype.card_sigma]
    exact (sum_lt_sum_of_nonempty univ_nonempty (fun n _ => hall n)).trans_eq (by simp)
  rw [← Fintype.card_fin t] at hn
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hn
  refine ⟨⟨fun a => r (f a), fun _ => le _, fun _ => bd _,
    fun a => c (f a), fun _ _ => rfl, ?_, fun a b =>
    congrArg Fin.val ((f a).property.trans (f b).property.symm)⟩⟩
  intro a b hab
  apply f.injective
  ext1; ext1
  rw [← hr, ← hr]
  exact bag_eq_of_col (le _) (le _) (congrFun hab)
end
section
open Finset Polynomial
variable {ι:Type*}
def Expansion (g h:Grade ι) (a:ℤ) (P:Poly ι):Prop:=
 ∃ (L R:Multiset ℕ → Poly ι) (s:Finset (Multiset ℕ)),
  P = ∑ k∈s,L k*R k ∧
  ∀ k,Bound g (a+energy k) (L k)∧Bound h 0 (R k)∧(k∉s → L k=0)
lemma Expansion.factor {g h:Grade ι} {a:ℤ} {P:Poly ι}
  (hex:Expansion g h a P)
  (hz:Disjoint g.zone h.zone) (hs:h.slope = -1)
  {w:ℕ → ℤ} {l:ℤ} {r e p:ℕ}
  (cap : ∀ i j:ℕ,j≤r → w (i+j)≠0 → l+g.slope*i≤a+e)
  (hp:N e*(r+1)≤p):
  ∃ F G:Expn ι → Fin p → ℤ, ∀ u v,Uses g u → wt g.w u≤l →
   Uses h v → wt h.w v≤r →
   cf (u+v) (readout w P) = ∑ i,F u i*G v i:=by
 obtain ⟨L,R,s,rfl,h⟩:=hex
 let f (u:Expn ι) (k:Multiset ℕ) (j:Fin (r+1)):=
  cf u (readout (fun i => w (i+j.val)) (L k))
 let g' (u:Expn ι) (k:Multiset ℕ) (j:Fin (r+1)):=
  cf u ((R k).coeff j.val)
 obtain ⟨m⟩:Nonempty (States e×Fin (r+1) ↪ Fin p):=
  Function.Embedding.nonempty_of_card_le (by simpa [N] using hp)
 refine ⟨(fun u => Function.extend m (fun t => f u t.1.val t.2) (fun _ => 0)),
  (fun v => Function.extend m (fun t => g' v t.1.val t.2) (fun _ => 0)), ?_⟩
 intro u v hu bu hv bv
 dsimp only
 let t:=univ.map (Function.Embedding.subtype (fun k => energy k≤e))
 calc
  _ = ∑ k∈s, ∑ j,f u k j*g' v k j:=by
   rw [map_sum,map_sum]
   exact sum_congr rfl fun k _ => readout_mul_sep w hz (h k).1 (h k).2.1 hu hv hs bv
  _ = ∑ k∈t, ∑ j,f u k j*g' v k j:=by
   refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
   · intro k _ hk
     apply sum_eq_zero
     intro j _
     apply mul_eq_zero_of_left
     by_contra! hn
     obtain ⟨_,i,hi,hi'⟩:=(h k).1.readout_ne hn
     have:=cap i j (by omega) hi
     exact hk (mem_map.mpr ⟨⟨k,by omega⟩,mem_univ _,rfl⟩)
   · intro k _ hk
     simp [f,(h k).2.2 hk]
  _ = ∑ b:States e×Fin (r+1),f u b.1.val b.2*g' v b.1.val b.2:=by
   rw [Fintype.sum_prod_type]
   unfold t
   rw [sum_map]
   rfl
  _=_:=Fintype.sum_of_injective _ m.injective _ _
   (fun _ hi => by rw [Function.extend_apply' _ _ _ hi,zero_mul])
   (fun _ => by rw [m.injective.extend_apply,m.injective.extend_apply])
structure Spin (ι:Type*) where
 x:Poly ι
 y:Poly ι
def bracket (v w:Spin ι):Poly ι:=v.x*w.y+v.y*w.x
lemma bracket_swap (v w:Spin ι):bracket v w=bracket w v:=by
 unfold bracket
 ac_rfl
def Spin.rev (v:Spin ι):Spin ι:=⟨v.y,v.x⟩
lemma bracket_rev (v w:Spin ι):bracket v.rev w.rev=bracket v w:= add_comm ..

def Charge (g:Grade ι) (q:ℤ) (v:Spin ι):=
 Bound g (q+1) v.x∧Bound g q v.y
def Neutral (g:Grade ι) (v:Spin ι):=
 Bound g 0 v.x∧Bound g 0 v.y
variable {g h:Grade ι}
lemma Charge.bracket {v w:Spin ι} {p q:ℤ} (hv:Charge g p v) (hw:Charge g q w):
  Bound g (p+q+1) (bracket v w):=
 ((hv.1.mul hw.2).mono (by omega)).add ((hv.2.mul hw.1).mono (by omega))
lemma Neutral.bracket {v w:Spin ι} (hv:Neutral g v) (hw:Neutral g w):
  Bound g 0 (bracket v w):=
 (hv.1.mul0 hw.2).add (hv.2.mul0 hw.1)
lemma Neutral.rev {v:Spin ι} (hv:Neutral g v):Neutral g v.rev:=⟨hv.2,hv.1⟩
def mon (v:Spin ι) (n k:ℕ):=v.x^k*v.y^(n-k)
lemma Charge.mon {q:ℤ} {v:Spin ι} (hv:Charge g q v) {n k:ℕ} (hk:k≤n):
  Bound g (n*q+k) (mon v n k):=
 ((hv.1.pow k).mul (hv.2.pow _)).mono (by
  rw [Nat.cast_sub hk,mul_add,mul_one,sub_mul]
  omega)
variable {α β:Type*} [Fintype α] [Fintype β]
lemma bracket_coeff {w:β → Spin ι} (hw : ∀ j,Neutral h (w j)):
  ∃ f:ℕ → Poly ι,(∀ k,Bound h 0 (f k)) ∧
   ∀ v, ∏ j,bracket v (w j) =
    ∑ k:Fin (Fintype.card β+1),mon v (Fintype.card β) k*f k:=by
 classical
 let b (s:Finset β):=
  (∏ j∈s,(w j).y)*(∏ j∈univ \ s,(w j).x)
 refine ⟨(fun k => ∑ s∈univ.powerset with s.card=k,b s), ?_, ?_⟩
 · exact fun k => Bound.sum fun s _ =>
    (Bound.prod0 fun _ _ => (hw _).2).mul0 (Bound.prod0 fun _ _ => (hw _).1)
 · intro v
   dsimp only
   rw [Fin.sum_univ_eq_sum_range (fun k => mon v _ k *
    ∑ s∈univ.powerset with s.card=k,b s)]
   have maps : ∀ s∈(univ:Finset β).powerset,s.card∈range (Fintype.card β+1):=
    fun s _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s))
   unfold bracket
   rw [prod_add, ← sum_fiberwise_of_maps_to maps]
   refine sum_congr rfl fun k _ => ?_
   rw [mul_sum]
   refine sum_congr rfl fun s hs => ?_
   rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,
    card_sdiff_of_subset (subset_univ _),card_univ,(mem_filter.mp hs).2]
   unfold mon b
   ac_rfl
lemma Bound.arr {f:ℕ → Poly ι} (hf : ∀ k,Bound h 0 (f k)) (n:ℕ) (l:Multiset ℕ):
  Bound h 0 (arr f n l):=by
 unfold Collision.arr
 refine Bound.mul0 ?_ ((hf 0).pow0 _)
 induction l using Multiset.induction_on with
 | empty => simpa using (Bound.one (g:=h))
 | cons k l ih =>
   rw [Multiset.map_cons,Multiset.prod_cons]
   exact (hf _).mul0 ih
lemma expansion {v:α → Spin ι} {w:β → Spin ι} {q:α → ℤ}
  {L R:Poly ι} {a:ℤ}
  (hL:Bound g a L) (hR:Bound h 0 R)
  (hv : ∀ i,Charge g (q i) (v i)) (hw : ∀ j,Neutral h (w j)):
  Expansion g h (a+Fintype.card β * ∑ i,q i)
   (L*R * ∏ i, ∏ j,bracket (v i) (w j)):=by
 classical
 obtain ⟨f,hf,he⟩:=bracket_coeff hw
 let n:=Fintype.card β
 let b (k:α → Fin (n+1)):=bag (fun i => (k i).val)
 let s:=univ.image b
 let F (k:α → Fin (n+1)):=L * ∏ i,mon (v i) n (k i)
 let G (l:Multiset ℕ):=R*arr f (Fintype.card α) l
 refine ⟨(fun l => ∑ k with b k=l,F k),G,s, ?_, ?_⟩
 · have maps : ∀ k∈univ,b k∈s:=fun _ => mem_image_of_mem _
   simp_rw [he]
   rw [Fintype.prod_sum,mul_sum, ← sum_fiberwise_of_maps_to maps]
   refine sum_congr rfl fun l _ => ?_
   rw [sum_mul]
   refine sum_congr rfl fun k hk => ?_
   rw [prod_mul_distrib, ← (mem_filter.mp hk).2]
   unfold F G b
   rw [arr_bag]
   unfold n
   ac_rfl
 · intro l
   refine ⟨Bound.sum fun k hk => ?_,hR.mul0 (Bound.arr hf _ _), ?_⟩
   · refine (hL.mul (Bound.prod fun i _ =>
      (hv i).mon (Nat.le_of_lt_succ (k i).isLt))).mono ?_
     rw [← (mem_filter.mp hk).2,sum_add_distrib, ← mul_sum]
     unfold b n
     rw [energy_bag,Nat.cast_sum,add_assoc]
   · exact fun hl => sum_eq_zero fun k hk =>
      (hl (mem_image.mpr ⟨k,mem_univ _,(mem_filter.mp hk).2⟩)).elim
def edge (v w:α → Spin ι):Poly ι:=
 ∏ i, ∏ j,bracket (v i) (w j)
lemma edge_swap (v w:α → Spin ι):edge v w=edge w v:=by
 unfold edge
 rw [prod_comm]
 exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => bracket_swap ..
lemma edge_rev (v w:α → Spin ι):
  edge (fun i => (v i).rev) (fun j => (w j).rev)=edge v w:=by
 simp [edge,bracket_rev]
lemma expansion_four {v v' w w':α → Spin ι} {q:ℤ} {L R:Poly ι}
  (hL:Bound g 0 L) (hR:Bound h 0 R)
  (hv : ∀ i,Charge g q (v i)) (hv' : ∀ i,Charge g 0 (v' i))
  (hw : ∀ i,Neutral h (w i)) (hw' : ∀ i,Neutral h (w' i)):
  Expansion g h ((1+3*q)*(Fintype.card α:ℤ)^2)
   ((L*edge v v')*(R*edge w w') *
    ((edge v w*edge v w')*(edge v' w*edge v' w'))):=by
 have hg:=hL.mul (Bound.prod_const (s:=univ) fun i _ =>
  Bound.prod_const (s:=univ) fun j _ => (hv i).bracket (hv' j))
 have hh:=hR.mul0 (Bound.prod0 (s:=univ) fun i _ =>
  Bound.prod0 (s:=univ) fun j _ => (hw i).bracket (hw' j))
 have hex:=expansion (v:=Sum.elim v v') (w:=Sum.elim w w')
  (q:=Sum.elim (fun _ => q) (fun _ => 0)) hg hh
  (fun i => by cases i with
   | inl i => exact hv i
   | inr i => exact hv' i)
  (fun i => by cases i with
   | inl i => exact hw i
   | inr i => exact hw' i)
 simp [Fintype.sum_sum_type,Fintype.prod_sum_type,prod_mul_distrib] at hex
 rw [show (1+3*q)*_=(Fintype.card α:ℤ)*(Fintype.card α*(q+1)) +
  (Fintype.card α+Fintype.card α:ℤ)*(Fintype.card α*q) from by ring]
 unfold edge
 convert hex using 1
 ac_rfl
end
section
open Finset Polynomial
inductive Block
| A | B | C' | D
deriving DecidableEq
open Block
abbrev Site (m:ℕ):=Block×Fin m
variable {m:ℕ}
abbrev letter (b:Block) (i:Fin m):Jet (Site m):=varJet (b,i)
abbrev zlet (b:Block) (i:Fin m):Poly (Site m):=C (letter b i)
def vec:Block → Fin m → Spin (Site m)
 | A,i => ⟨1-X*zlet A i,1-zlet A i⟩
 | B,i => ⟨X+zlet B i, -(1+zlet B i)⟩
 | C',i => ⟨zlet C' i,1⟩
 | D,i => ⟨1,zlet D i⟩
def edgeAt (m:ℕ) (b c:Block):Poly (Site m):=
 edge (vec b) (vec c)
def kernel (m:ℕ) (b c:Block):Jet (Site m):=
 ∏ i, ∏ j,(1+letter b i*letter c j)
def localUnit (b:Block) (i:Fin m):Jet (Site m):=
 match b with
 | A => (1-letter b i)^2
 | B => (1+letter b i)^2
 | C' => 1-(letter b i)^2
 | D => (letter b i)^2-1
def unitInv (b:Block) (i:Fin m):Jet (Site m):=
 MvPowerSeries.invOfUnit (localUnit b i) (if b=D then -1 else 1)
def mask (m:ℕ) (b:Block):Poly (Site m):=
 (∏ i,C (unitInv b i))^m
def rest (m:ℕ):Poly (Site m):=
 ((edgeAt m A C'*edgeAt m A D)*(edgeAt m B C'*edgeAt m B D)) *
  ((mask m A*mask m B)*(mask m C'*mask m D))
def model (m:ℕ):Poly (Site m):=
 edgeAt m B A*edgeAt m C' D*rest m
lemma edgeAt_ba (m:ℕ):
  edgeAt m B A=(X-1)^(m^2)*C (kernel m B A):=by
 have H (i j:Fin m):bracket (vec B i) (vec A j) =
   (X-1)*C (1+letter B i*letter A j):=by
  simp only [bracket,vec,zlet,map_add,map_one,map_mul]
  ring
 simp only [edgeAt,edge,H,prod_mul_distrib,prod_const,card_univ,
  Fintype.card_fin, ← pow_mul,kernel,map_prod]
 rw [sq]
lemma edgeAt_cd (m:ℕ):
  edgeAt m C' D=C (kernel m C' D):=by
 simp only [edgeAt,edge,kernel,map_prod]
 refine prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => ?_
 simp only [bracket,vec,zlet,map_add,map_one,map_mul,mul_one,add_comm]
lemma localUnit_mul (b:Block) (i:Fin m):localUnit b i*unitInv b i=1:=by
 apply MvPowerSeries.mul_invOfUnit
 cases b <;> simp [localUnit,letter,varJet]
private lemma four_local (i j:Fin m):
  ((bracket (vec A i) (vec C' j)).eval 1*(bracket (vec A i) (vec D j)).eval 1) *
   ((bracket (vec B i) (vec C' j)).eval 1*(bracket (vec B i) (vec D j)).eval 1) =
  (localUnit A i*localUnit B i)*(localUnit C' j*localUnit D j):=by
 set a:=1-letter A i
 set b:=1+letter B i
 set c:=letter C' j
 set d:=letter D j
 simp only [bracket,vec,zlet,eval_add,eval_mul,eval_sub,eval_neg,
  eval_C,eval_X,eval_one,one_mul,mul_one]
 change ((a+a*c)*(a*d+a))*((b + -b*c)*(b*d + -b)) =
  (a^2*b^2)*((1-c^2)*(d^2-1))
 ring
lemma rest_eval (m:ℕ):(rest m).eval 1=1:=by
 have mi (b:Block):(mask m b).eval 1 =
   ∏ i:Fin m, ∏ _:Fin m,unitInv b i:=by
  simp [mask,eval_pow,eval_prod,prod_pow]
 have mj (b:Block):(mask m b).eval 1 =
   ∏ _:Fin m, ∏ j:Fin m,unitInv b j:=by
  rw [prod_comm]
  exact mi b
 simp only [rest,edgeAt,edge,eval_mul,eval_prod,
  mi A,mi B,mj C',mj D, ← prod_mul_distrib]
 refine prod_eq_one fun i _ => prod_eq_one fun j _ => ?_
 rw [four_local,mul_mul_mul_comm,mul_mul_mul_comm (localUnit A i),
  mul_mul_mul_comm (localUnit C' j)]
 simp [localUnit_mul]
lemma collision (m:ℕ) (δ:ℤ):
  ∃ u v:ℕ → ℤ,
   (∀ j,u j≠0 → (j:ℤ)≤(m:ℤ)^2+δ) ∧
   (∀ j,v j≠0 → 2*(m:ℤ)^2+δ<j) ∧
   readout u (model m)+readout v (model m)=kernel m B A*kernel m C' D:=by
 obtain ⟨u,v,hu,hv,h⟩:=gap_exists (R:=Jet (Site m)) ((m:ℤ)^2+δ) (m^2)
 refine ⟨u,v,hu,fun j hj => ?_, ?_⟩
 · have:=hv j hj
   rw [Nat.cast_pow] at this
   omega
 · rw [model,edgeAt_ba,edgeAt_cd,mul_assoc _ _ (C _),mul_assoc,h,
    eval_mul,eval_mul,eval_C,eval_C,rest_eval,mul_one]
lemma mask_bound (g:Grade (Site m)) (b:Block)
  (hz : ∀ i,(b,i)∈g.zone) (hw : ∀ i,0≤g.w (b,i)):
  Bound g 0 (mask m b):=by
 refine Bound.pow0 (Bound.prod0 fun i _ => Bound.invOfUnit ?_ _) _
 have t:Bound g 0 (C (letter b i)):=(Bound.varJet (hz i)).mono (hw i)
 cases b <;> simp only [localUnit,map_pow,map_sub,map_add,map_one]
 · exact (Bound.one.sub t).pow0 _
 · exact (Bound.one.add t).pow0 _
 · exact Bound.one.sub (t.pow0 _)
 · exact (t.pow0 _).sub Bound.one
def leftLo (m:ℕ):Grade (Site m) where
 zone:={p | p.1=B∨p.1=C'}
 w _:=1
 slope:=1
def leftHi (m:ℕ):Grade (Site m) where
 zone:={p | p.1=B∨p.1=D}
 w p:=if p.1=D then 1 else 0
 slope := -1
def rhs (m:ℕ) (b:Block):Grade (Site m) where
 zone:={p | p.1=A∨p.1=b}
 w p:=if p.1=A then 1 else 0
 slope := -1
lemma disjoint_lo (m:ℕ):Disjoint (leftLo m).zone (rhs m D).zone:=by
 simp only [leftLo,rhs,Set.disjoint_left,Set.mem_ofPred_eq]
 rintro ⟨_,_⟩ (h|h) <;> simp_all
lemma disjoint_hi (m:ℕ):Disjoint (leftHi m).zone (rhs m C').zone:=by
 simp only [leftHi,rhs,Set.disjoint_left,Set.mem_ofPred_eq]
 rintro ⟨_,_⟩ (h|h) <;> simp_all
private lemma neutral_a (i:Fin m) (b:Block):Neutral (rhs m b) (vec A i):=by
 have t:Bound (rhs m b) 1 (zlet A i):=
  Bound.varJet (g:=rhs m b) (i:=(A,i)) (Or.inl rfl)
 exact ⟨Bound.one.sub (Bound.X.mul t),Bound.one.sub (t.mono (by decide))⟩
lemma expansion_low (m:ℕ):
  Expansion (leftLo m) (rhs m D) ((m:ℤ)^2) (model m):=by
 have hB (i:Fin m):Charge (leftLo m) 0 (vec B i):=by
  have t:Bound (leftLo m) 1 (zlet B i):=
   Bound.varJet (g:=leftLo m) (i:=(B,i)) (Or.inl rfl)
  exact ⟨Bound.X.add t,(Bound.one.add (t.mono (by decide))).neg⟩
 have hC (i:Fin m):Charge (leftLo m) 0 (vec C' i):=
  ⟨Bound.varJet (g:=leftLo m) (i:=(C',i)) (Or.inr rfl),Bound.one⟩
 have hD (i:Fin m):Neutral (rhs m D) (vec D i):=
  ⟨Bound.one,Bound.varJet (g:=rhs m D) (i:=(D,i)) (Or.inr rfl)⟩
 have h:=expansion_four
  ((mask_bound (leftLo m) B (fun _ => Or.inl rfl) (by simp [leftLo])).mul0
   (mask_bound _ C' (fun _ => Or.inr rfl) (by simp [leftLo])))
  ((mask_bound (rhs m D) A (fun _ => Or.inl rfl) (by simp [rhs])).mul0
   (mask_bound _ D (fun _ => Or.inr rfl) (by simp [rhs])))
  hB hC (fun i => neutral_a i D) hD
 simp only [mul_zero,add_zero,one_mul,Fintype.card_fin] at h
 unfold model rest edgeAt
 rw [edge_swap (vec A) (vec C')]
 convert h using 1
 ac_rfl
lemma expansion_high (m:ℕ):
  Expansion (leftHi m) (rhs m C') (-2*(m:ℤ)^2) (model m):=by
 have hB (i:Fin m):Charge (leftHi m) (-1) (vec B i).rev:=by
  have t:Bound (leftHi m) 0 (zlet B i):=
   Bound.varJet (g:=leftHi m) (i:=(B,i)) (Or.inl rfl)
  exact ⟨(Bound.one.add t).neg,Bound.X.add (t.mono (by simp [leftHi]))⟩
 have hD (i:Fin m):Charge (leftHi m) 0 (vec D i).rev:=
  ⟨Bound.varJet (g:=leftHi m) (i:=(D,i)) (Or.inr rfl),Bound.one⟩
 have hC (i:Fin m):Neutral (rhs m C') (vec C' i).rev:=
  ⟨Bound.one,Bound.varJet (g:=rhs m C') (i:=(C',i)) (Or.inr rfl)⟩
 have h:=expansion_four
  ((mask_bound (leftHi m) B (fun _ => Or.inl rfl) (by simp [leftHi])).mul0
   (mask_bound _ D (fun _ => Or.inr rfl) (by simp [leftHi])))
  ((mask_bound (rhs m C') A (fun _ => Or.inl rfl) (by simp [rhs])).mul0
   (mask_bound _ C' (fun _ => Or.inr rfl) (by simp [rhs])))
  hB hD (fun i => (neutral_a i C').rev) hC
 simp only [show (1+3*(-1):ℤ) = -2 from rfl,edge_rev,Fintype.card_fin] at h
 unfold model rest edgeAt
 rw [edge_swap (vec A) (vec D),edge_swap (vec C') (vec D)]
 convert h using 1
 ac_rfl
end
end CurveBSD.BSD.Flat.Collision
section
open Filter
namespace CurveBSD.BSD.Flat
namespace Collision
open Finset Real
private def dil {k:ℕ} (i:Fin k) (l:Multiset ℕ):=
 l.map (fun j => k*j+i.val)
private lemma dil_energy {k:ℕ} (i:Fin k) (l:Multiset ℕ):
  energy (dil i l)≤k*energy l:=by
 unfold dil
 induction l using Multiset.induction_on with
 | empty => simp
 | cons j l ih =>
   rw [Multiset.map_cons,energy_cons,energy_cons,mul_add,mul_add,mul_one]
   omega
private lemma dil_count {k:ℕ} (i s:Fin k) (l:Multiset ℕ) (j:ℕ):
  (dil s l).count (k*j+i.val)=if s=i then l.count j else 0:=by
 have hk:0<k:=i.pos
 unfold dil
 induction l using Multiset.induction_on with
 | empty => simp
 | cons a l ih =>
   have H:k*j+i.val=k*a+s.val ↔ j=a∧s=i:=by
    constructor
    · intro h
      have:=congrArg (· / k) h
      simp [Nat.mul_add_div hk,Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt s.isLt] at this
      subst j
      exact ⟨rfl,Fin.ext (by omega)⟩
    · rintro ⟨rfl,rfl⟩
      rfl
   rw [Multiset.map_cons,Multiset.count_cons,ih,Multiset.count_cons]
   simp only [H]
   split_ifs <;> omega
lemma N_interleave (k e:ℕ):N e^k≤N (k^2*e):=by
 let F (f:Fin k → States e) := ∑ i,dil i (f i).val
 have E (f:Fin k → States e):energy (F f)≤k^2*e:=by
  rw [show energy (F f)=_ from map_sum ..]
  refine (sum_le_sum fun i _ => (dil_energy ..).trans
   (Nat.mul_le_mul_left _ (f i).property)).trans ?_
  simp [sq,mul_assoc]
 have count (f:Fin k → States e) (i:Fin k) (j:ℕ):
   (F f).count (k*j+i.val)=(f i).val.count j:=by
  rw [show (F f).count (k*j+i.val) = ∑ s,(dil s (f s).val).count (k*j+i.val) from Multiset.count_sum]
  simp [dil_count]
 rw [show N e^k=Fintype.card (Fin k → States e) by simp [N]]
 refine Fintype.card_le_of_injective (fun f => ⟨F f,E f⟩) ?_
 intro f g h
 have h':F f=F g:=congrArg Subtype.val h
 funext i
 ext j
 rw [← count, ← count,h']
lemma N_one:1<N 1:=by
 let a:States 1:=⟨0,by simp⟩
 let b:States 1:=⟨part 1,by simp⟩
 have:Nontrivial (States 1):=⟨a,b,fun h =>
  (by simpa [a,b] using congrArg (fun l:States 1 => energy l.val) h)⟩
 exact Fintype.one_lt_card
private lemma sum_count_le (l:Multiset ℕ) (e:ℕ):
  ∑ i:Fin e,(i.val+1)*l.count i.val≤energy l:=by
 rw [Fin.sum_univ_eq_sum_range (fun i => (i+1)*l.count i)]
 induction l using Multiset.induction_on with
 | empty => simp
 | cons j l ih =>
   simp only [Multiset.count_cons,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
    sum_ite_eq',energy_cons]
   split <;> omega
private lemma partition_bound {q:ℝ} (q0:0≤q) (q1:q≤1) (e:ℕ):
  N e*q^e ≤ ∏ i:Fin e, ∑ j:Fin (e+1),(q^(i.val+1))^j.val:=by
 rw [Fintype.prod_sum]
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
  (subset_univ (univ.map (counts e))) (fun _ _ _ => by positivity))
 rw [sum_map,show (N e:ℝ)*q^e = ∑ _l:States e,q^e by simp [N]]
 apply sum_le_sum
 intro l _
 simp only [← pow_mul,Finset.prod_pow_eq_pow_sum]
 exact pow_le_pow_of_le_one q0 q1 ((sum_count_le l.val e).trans l.property)
private def ratio (n i:ℕ):ℝ:=(n+(i+1))/(i+1:ℝ)
private lemma ratio_pos (n i:ℕ):0<ratio n i:=by unfold ratio; positivity
private lemma prod_ratio (n e:ℕ):
  ∏ i∈range e,ratio n i=(n+e).choose e:=by
 induction e with
 | zero => simp
 | succ e ih =>
   rw [prod_range_succ,ih,ratio, ← mul_div_assoc,div_eq_iff (by positivity),
    ← add_assoc,mul_comm (↑((n+e).choose e):ℝ)]
   exact_mod_cast Nat.add_one_mul_choose_eq (n+e) e
private lemma telescope (n e:ℕ):
  ∏ i∈range e,(ratio n i/ratio n (n+i))≤(4:ℝ)^n:=by
 rw [prod_div_distrib,div_le_iff₀ (prod_pos fun _ _ => ratio_pos ..)]
 calc
  _ ≤ ∏ i∈range (n+e),ratio n i:=by
   rw [prod_ratio,prod_ratio, ← Nat.choose_symm_add (a:=n) (b:=e),
    ← Nat.choose_symm_add (a:=n) (b:=n+e)]
   exact_mod_cast Nat.choose_le_choose n (by omega:n+e≤n+(n+e))
  _≤_:=by
   rw [prod_range_add,prod_ratio, ← two_mul]
   refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => (ratio_pos ..).le)
   exact_mod_cast Nat.centralBinom_le_four_pow n
private lemma geo_le {n:ℕ} (hn:0<n) (i e:ℕ):
  ∑ j:Fin e,(exp (-2/n)^(i+1))^j.val≤ratio n i/ratio n (n+i):=by
 rw [Fin.sum_univ_eq_sum_range (fun j => (exp (-2/n)^(i+1))^j)]
 let x:ℝ:=(i+1:ℝ)/n
 have hx:0<x:=by unfold x; positivity
 let q:=exp (-2/n)^(i+1)
 have hq:0<q:=by unfold q; positivity
 have hle:q≤1/(x+1)^2:=calc
  _=1/(exp x)^2:=by
   rw [one_div, ← exp_nat_mul, ← exp_neg]
   unfold q x
   rw [← exp_nat_mul]
   congr 1
   push_cast
   ring
  _≤_:=one_div_le_one_div_of_le (by positivity)
   (pow_le_pow_left₀ (by positivity) (add_one_le_exp x) _)
 have hq':q<1:=
  hle.trans_lt (by rw [div_lt_one (by positivity)]; nlinarith)
 apply le_of_mul_le_mul_right _ (sub_pos.mpr hq')
 rw [geom_sum_mul_neg]
 calc
  _≤(1:ℝ):=sub_le_self _ (by positivity)
  _=(ratio n i/ratio n (n+i))*(1-1/(x+1)^2):=by
   unfold ratio x
   push_cast
   field_simp
   ring
  _≤_:=mul_le_mul_of_nonneg_left (by linarith)
    (div_pos (ratio_pos ..) (ratio_pos ..)).le
lemma N_log_bound {n:ℕ} (hn:0<n):
  log (N (n^2))≤n*(log 4+2):=by
 have h:N (n^2)*exp (-2/n)^(n^2)≤(4:ℝ)^n:=by
  refine (partition_bound (exp_pos _).le ?_ _).trans ?_
  · exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  · refine (prod_le_prod₀ ?_ (fun (i:Fin (n^2)) _ => geo_le hn i (n^2+1))).trans ?_
    · intros; apply sum_nonneg; intros; positivity
    rw [Fin.prod_univ_eq_prod_range (fun i => ratio n i/ratio n (n+i))]
    exact telescope ..
 have:=N_pos (n^2)
 have h':=log_le_log (by positivity) h
 rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp] at h'
 push_cast at h'
 have he:(n:ℝ)^2*(-2/n) = -(n*2):=by field_simp
 linarith
open Filter
lemma exists_rate : ∃ c:ℝ,0<c ∧
  Tendsto (fun n:ℕ => log (N (n^2))/n) atTop (nhds c):=by
 let f (n:ℕ):=log (N (n^2))/n
 have hb:BddAbove (Set.range f):=by
  refine ⟨log 4+2, ?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn:0<n
  · exact (div_le_iff₀ (by positivity:(0:ℝ)<n)).mpr
     ((N_log_bound hn).trans_eq (mul_comm ..))
  · have:n=0:=by omega
    simp [this,f]
    positivity
 have h1:0<f 1:=by
  simpa [f] using log_pos (by exact_mod_cast N_one:(1:ℝ)<N 1)
 have hc:=h1.trans_le (le_ciSup hb 1)
 refine ⟨_,hc,tendsto_order.mpr ⟨?_,fun _ h =>
  Eventually.of_forall fun n => (le_ciSup hb n).trans_lt h⟩⟩
 intro a ha
 obtain ⟨k,h⟩ : ∃ k,max a 0<f k:=by
  by_contra! h
  exact (max_lt ha hc).not_ge (ciSup_le h)
 obtain ⟨ha',h0⟩:=max_lt_iff.mp h
 have hk:0<k:=by cases k with
  | zero => simp [f] at h0
  | succ => omega
 filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop (R:=ℝ)
  (eventually_gt_atTop (f k*k/(f k-a)))] with n hn hnk
 have hnk':f k*(k:ℝ)<(n:ℝ)*(f k-a):=(div_lt_iff₀ (by linarith:0<f k-a)).mp hnk
 apply (lt_div_iff₀ (by positivity:(0:ℝ)<n)).mpr
 have:=N_pos (k^2)
 calc
  _<f k*(n-k:ℝ):=by linarith only [hnk']
  _≤f k*(k*(n/k:ℕ):ℝ):=by
   have:(n:ℝ)<k*((n/k:ℕ)+1:ℝ):=by exact_mod_cast Nat.lt_mul_div_succ n hk
   exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  _=log ((N (k^2):ℝ)^(n/k)):=by
   rw [log_pow]
   unfold f
   field_simp
  _≤_:=log_le_log (by positivity) (by
   exact_mod_cast (N_interleave (n/k) (k^2)).trans (N_mono (by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (Nat.div_mul_le_self ..) _)))
end Collision
end CurveBSD.BSD.Flat
end
namespace CurveBSD.BSD
section
abbrev ZHat.Compatible (x:(n:ℕ+) → ZMod n):Prop:=
 ∀ {m n:ℕ+} (h:(m:ℕ)∣n),ZMod.castHom h _ (x n)=x m
def ZHat.compatible:Subring ((n:ℕ+) → ZMod n) :=
 { carrier:=Set.ofPred Compatible
 , zero_mem':=by intro m n h; exact map_zero _
 , one_mem':=by intro m n h; exact map_one _
 , add_mem' hx hy:=by intro m n h; simp only [Pi.add_apply,map_add,hx h,hy h]
 , neg_mem' hx:=by intro m n h; simp only [Pi.neg_apply,map_neg,hx h]
 , mul_mem' hx hy:=by intro m n h; simp only [Pi.mul_apply,map_mul,hx h,hy h] }
def ZHat:Type:=ZHat.compatible
deriving CommRing,TopologicalSpace,T2Space,TotallyDisconnectedSpace,
 IsTopologicalRing
namespace ZHat
instance:SecondCountableTopology ZHat:=
 (show Topology.IsInducing (fun x:ZHat => x.1) from ⟨rfl⟩).secondCountableTopology
lemma isClosed_compatible:IsClosed (compatible:Set ((n:ℕ+) → ZMod n)):=by
 change IsClosed {x | Compatible x}
 simp only [Compatible,Set.ofPred_forall]
 exact isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun h =>
  isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply m)
instance:CompactSpace ZHat:=
 isCompact_iff_compactSpace.mp isClosed_compatible.isCompact
def eval (n:ℕ+):ZHat →+* ZMod n:=
 (Pi.evalRingHom _ n).comp compatible.subtype
lemma compat (x:ZHat) {m n:ℕ+} (h:(m:ℕ)∣n):
  ZMod.castHom h _ (eval n x)=eval m x:=
 x.2 h
lemma ext {x y:ZHat} (h : ∀ n,eval n x=eval n y):x=y:=
 Subtype.ext (funext h)
lemma continuous_eval (n:ℕ+):Continuous (eval n):=
 (continuous_apply n).comp continuous_subtype_val
def mk (x:(n:ℕ+) → ZMod n) (h:Compatible x):ZHat:=⟨x,h⟩
@[simp]
lemma eval_mk (x) (h) (n):eval n (mk x h)=x n:=rfl
lemma basis {U:Set ZHat} (hU:IsOpen U) {x} (hx:x∈U):
  ∃ n, ∀ y,eval n y=eval n x → y∈U:=by
 obtain ⟨V,hV,rfl⟩:=(isOpen_induced_iff (f:=fun x:ZHat => x.1)).mp hU
 obtain ⟨I,u,hu,hsub⟩:=isOpen_pi_iff.mp hV x.1 hx
 refine ⟨∏ m∈I,m,fun y hy => hsub ?_⟩
 intro m hm
 obtain ⟨d,e⟩:=Finset.dvd_prod_of_mem (fun i => i) (show m∈I from hm)
 have hd:(m:ℕ)∣((∏ m∈I,m:ℕ+):ℕ):=⟨_,congrArg Subtype.val e⟩
 change eval m y∈_
 rw [← compat y hd,hy,compat]
 exact (hu m hm).2
lemma denseRange_natCast:DenseRange (fun n:ℕ => (n:ZHat)):=by
 intro x
 rw [mem_closure_iff]
 intro U hU hx
 obtain ⟨n,h⟩:=basis hU hx
 exact ⟨(eval n x).val,h _ (by rw [map_natCast,ZMod.natCast_zmod_val]),_,rfl⟩
lemma eval_surjective (n:ℕ+):Function.Surjective (eval n):=by
 intro x
 exact ⟨x.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩
instance:T2Space (Multiplicative ZHat):=inferInstanceAs (T2Space ZHat)
instance:SecondCountableTopology (Multiplicative ZHat):=
 inferInstanceAs (SecondCountableTopology ZHat)
def evalMul (n:ℕ+):Multiplicative ZHat →ₜ* Multiplicative (ZMod n):=
 ⟨AddMonoidHom.toMultiplicative (eval n).toAddMonoidHom,
  continuous_ofAdd.comp ((continuous_eval n).comp continuous_toAdd)⟩
abbrev gen:Multiplicative ZHat:=Multiplicative.ofAdd 1
lemma denseRange_pow_gen:DenseRange (fun n:ℕ => gen^n):=by
 have h:(fun n:ℕ => gen^n) =
   Multiplicative.ofAdd∘fun n:ℕ => (n:ZHat):=by
  ext n
  simp [gen, ← ofAdd_nsmul]
 rw [h]
 exact Multiplicative.ofAdd.surjective.denseRange.comp denseRange_natCast continuous_ofAdd
lemma hom_ext {G:Type*} [Monoid G] [TopologicalSpace G] [T2Space G]
  {f g:Multiplicative ZHat →ₜ* G} (h:f gen=g gen):f=g:=
 DFunLike.coe_injective <|
  denseRange_pow_gen.equalizer f.continuous g.continuous (by ext; simp [h])
end ZHat
end
namespace ZHat
section
open Function Topology
variable {G:Type*} [Group G] [TopologicalSpace G]
lemma evalMul_gen (n:ℕ+):
  evalMul n gen=Multiplicative.ofAdd 1:=
 congrArg Multiplicative.ofAdd (map_one (eval n))
lemma evalMul_pow (n:ℕ+) (k:ℕ):
  evalMul n (gen^k)=Multiplicative.ofAdd (k:ZMod n):=by
 rw [map_pow,evalMul_gen, ← ofAdd_nsmul,nsmul_one]
lemma map_eq_one_iff [T2Space G] (f:Multiplicative ZHat →ₜ* G)
  (n:ℕ+) (h:orderOf (f gen)=n) (x:Multiplicative ZHat):
  f x=1 ↔ evalMul n x=1:=by
 have he:f x=f gen^(evalMul n x).toAdd.val:=by
  refine denseRange_pow_gen.induction_on x (isClosed_eq f.continuous
   ((continuous_of_discreteTopology (f:=fun z:Multiplicative (ZMod n) => f gen^z.toAdd.val)).comp
    (evalMul n).continuous)) ?_
  intro k
  rw [map_pow,evalMul_pow,toAdd_ofAdd,ZMod.val_natCast, ← h,pow_mod_orderOf]
 rw [he, ← orderOf_dvd_iff_pow_eq_one,h, ← ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val]
 exact Iff.rfl
private lemma extend_finite [Finite G] (g:G):
  ∃ f:Multiplicative ZHat → G,Continuous f ∧ ∀ k:ℕ,f (gen^k)=g^k:=by
 let n:ℕ+ := ⟨orderOf g,orderOf_pos g⟩
 refine ⟨fun x => g^(evalMul n x).toAdd.val,
  (continuous_of_discreteTopology (f:=fun z:Multiplicative (ZMod n) => g^z.toAdd.val)).comp
   (evalMul n).continuous, ?_⟩
 intro k
 dsimp only
 rw [evalMul_pow,toAdd_ofAdd,ZMod.val_natCast]
 exact pow_mod_orderOf g k
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
private lemma extend (g:G):
  ∃ f:Multiplicative ZHat → G,Continuous f ∧ ∀ k:ℕ,f (gen^k)=g^k:=by
 haveI:T2Space G:=IsTopologicalGroup.t2Space_iff_one_closed.mpr
  (by rw [← connectedComponent_eq_singleton]; exact isClosed_connectedComponent)
 let i:G → ∀ N:OpenNormalSubgroup G,G ⧸ N.toSubgroup:=fun x N => x
 have hi:IsClosedEmbedding i:=by
  apply Continuous.isClosedEmbedding (continuous_pi (fun _ => QuotientGroup.continuous_mk))
  intro x y h
  by_contra hxy
  obtain ⟨N,hN⟩:=ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
   isOpen_compl_singleton (show (1:G)∈({x⁻¹*y}:Set G)ᶜ from
    Ne.symm (mt inv_mul_eq_one.mp hxy))
  exact hN (QuotientGroup.eq.mp (congrFun h N)) rfl
 choose φ hc he using fun N => extend_finite (i g N)
 let j:=fun x N => φ N x
 have hj:Continuous j:=continuous_pi hc
 have hjg (k:ℕ):j (gen^k)=i (g^k):=
  funext (fun N => (he N k).trans (map_pow (QuotientGroup.mk' _) g k).symm)
 have this (x):j x∈Set.range i:=denseRange_pow_gen.induction_on x
  (hi.isClosed_range.preimage hj) (fun k => ⟨_,(hjg k).symm⟩)
 choose f hf using this
 refine ⟨f,hi.isEmbedding.continuous_iff.mpr (hj.congr (fun x => (hf x).symm)), ?_⟩
 intro k; exact hi.injective ((hf _).trans (hjg k))
lemma exists_lift (g:G):
  ∃ f:Multiplicative ZHat →ₜ* G,f gen=g:=by
 haveI:T2Space G:=IsTopologicalGroup.t2Space_iff_one_closed.mpr
  (by rw [← connectedComponent_eq_singleton]; exact isClosed_connectedComponent)
 obtain ⟨f,hc,he⟩:=extend g
 have hm : ∀ x y,f (x*y)=f x*f y:=by
  intro x y
  refine denseRange_pow_gen.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (fun k => ?_)
  refine denseRange_pow_gen.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) (fun l => ?_)
  rw [← pow_add,he,he,he,pow_add]
 exact ⟨⟨⟨⟨f,by simpa using he 0⟩,hm⟩,hc⟩,by change f gen=g; simpa using he 1⟩
def lift (g:G):Multiplicative ZHat →ₜ* G:=
 (exists_lift g).choose
@[simp] lemma lift_gen (g:G):lift g gen=g:=(exists_lift g).choose_spec
end
section
lemma eval_eq_zero_iff (n:ℕ+) (x:ZHat):
  eval n x=0 ↔ (n.val:ZHat)∣x:=by
 refine ⟨?_,by rintro ⟨y,rfl⟩; simp⟩
 induction x using denseRange_natCast.induction_on with
 | hp =>
   have h:IsClosed (Set.range ((n.val:ZHat) * ·)):=
    (isCompact_range (continuous_const.mul continuous_id)).isClosed
   have h':IsOpen {x | eval n x=0}:=
    (isOpen_discrete {0}).preimage (continuous_eval n)
   convert h'.isClosed_compl.union h using 1
   ext x
   simp [imp_iff_not_or,dvd_def,eq_comm (a:=x)]
 | ih k =>
   intro h
   rw [map_natCast,ZMod.natCast_eq_zero_iff] at h
   exact Nat.cast_dvd_cast h
instance:IsAddTorsionFree ZHat where
 eq_of_nsmul_eq_nsmul_of_addCommute:=by
  intro n hn x y _ e
  have h:(n:ZHat)*(x-y)=0:=by
   rw [← nsmul_eq_mul,smul_sub,sub_eq_zero]; exact e
  apply sub_eq_zero.mp
  refine ext fun m => ?_
  let k:ℕ+ := ⟨n*m.val,Nat.mul_pos (Nat.pos_of_ne_zero hn) m.property⟩
  let a:=(eval k (x-y)).val
  have ha:eval k (x-y)=a:=(ZMod.natCast_zmod_val _).symm
  have hd:=congrArg (eval k) h
  rw [map_mul,map_natCast,ha, ← Nat.cast_mul,map_zero,ZMod.natCast_eq_zero_iff] at hd
  rw [← compat _ (show m.val∣k.val from dvd_mul_left _ _),ha,
   map_natCast,map_zero,ZMod.natCast_eq_zero_iff]
  exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hn)).mp hd
end
end CurveBSD.BSD.ZHat
section
open Filter
namespace CurveBSD.BSD.CAT
open Filter Topology
variable {I:Type*} {X:I → Type*} [∀ i,PseudoMetricSpace (X i)]
def UL.Bd (l:Ultrafilter I) (o x : ∀ i,X i):Prop:=
 ∃ C:ℝ, ∀ᶠ i in (l:Filter I),dist (x i) (o i)≤C
namespace UL
variable {l:Ultrafilter I} {o x y z : ∀ i,X i}
lemma bd_self:Bd l x x:=
 ⟨0,Eventually.of_forall fun _ => by simp⟩
lemma Bd.symm (h:Bd l x y):Bd l y x:=by
 obtain ⟨C,h⟩:=h
 exact ⟨C,h.mono fun i h => (dist_comm ..).trans_le h⟩
lemma Bd.trans (h:Bd l x y) (g:Bd l y z):Bd l x z:=by
 obtain ⟨C,h⟩:=h
 obtain ⟨D,g⟩:=g
 refine ⟨D+C, ?_⟩
 filter_upwards [h,g] with i h g using (dist_triangle ..).trans (add_le_add g h)
lemma Bd.tendsto (h:Bd l y x):
  Tendsto (fun i => dist (x i) (y i)) (l:Filter I)
   (𝓝 (limUnder l (fun i => dist (x i) (y i)))):=by
 obtain ⟨C,h⟩:=h
 obtain ⟨r,_,hr⟩:=isCompact_iff_ultrafilter_le_nhds.mp
  (isCompact_Icc (a:=0) (b:=C)) (l.map (fun i => dist (x i) (y i)))
   (le_principal_iff.mpr (show ∀ᶠ i in (l:Filter I),dist (x i) (y i)∈Set.Icc 0 C from
    h.mono (fun i h => ⟨dist_nonneg,h⟩)))
 exact tendsto_nhds_limUnder ⟨r,hr⟩
structure Pre (l:Ultrafilter I) (o : ∀ i,X i) where
 val : ∀ i,X i
 bd:Bd l o val
instance:PseudoMetricSpace (Pre l o) where
 dist x y:=limUnder l fun i => dist (x.val i) (y.val i)
 dist_self x:=by simpa using (tendsto_const_nhds (x:=0) (f:=(l:Filter I))).limUnder_eq
 dist_comm x y:=by simp_rw [dist_comm (x.val _)]
 dist_triangle x y z:=by
  have h (a b:Pre l o):=Bd.tendsto (Bd.trans (Bd.symm b.bd) a.bd)
  exact le_of_tendsto_of_tendsto' (h x z) ((h x y).add (h y z))
   (fun i => dist_triangle (x.val i) (y.val i) (z.val i))
end UL
def UL (l:Ultrafilter I) (o : ∀ i,X i):=
 SeparationQuotient (UL.Pre l o)
namespace UL
variable {l:Ultrafilter I} {o x y z : ∀ i,X i}
instance:MetricSpace (UL l o):=
 inferInstanceAs (MetricSpace (SeparationQuotient (Pre l o)))
open Classical in
def mk (l:Ultrafilter I) (o x : ∀ i,X i):UL l o:=
 SeparationQuotient.mk (if h:Bd l o x then ⟨x,h⟩ else ⟨o,bd_self⟩:Pre l o)
instance:Zero (UL l o):=⟨mk l o o⟩
@[simp] theorem mk_base:mk l o o=0:=rfl
variable {a b:UL l o}
def Rep (a:UL l o) (x : ∀ i,X i):Prop:=
 Bd l o x∧mk l o x=a
lemma Rep.bd (h:a.Rep x):Bd l o x:=h.1
lemma Rep.mk (h:a.Rep x):UL.mk l o x=a:=h.2
lemma Bd.rep (h:Bd l o x):(mk l o x).Rep x:=⟨h,rfl⟩
lemma rep_zero:(0:UL l o).Rep o:=bd_self.rep
lemma exists_rep (a:UL l o) : ∃ x,a.Rep x:=by
 obtain ⟨⟨x,h⟩,rfl⟩:=SeparationQuotient.surjective_mk a
 exact ⟨x,h,by simp [mk,h] <;> rfl⟩
def repr (a:UL l o) : ∀ i,X i:=(exists_rep a).choose
lemma rep (a:UL l o):a.Rep a.repr:=(exists_rep a).choose_spec
@[simp] theorem mk_repr (a:UL l o):mk l o a.repr=a:=a.rep.mk
lemma dist_mk (hx:Bd l o x) (hy:Bd l o y):
  dist (mk l o x) (mk l o y)=limUnder l fun i => dist (x i) (y i):=by
 unfold mk
 rw [dite_eq_left hx,dite_eq_left hy]
 exact SeparationQuotient.dist_mk _ _
lemma tendsto_dist_mk (hx:Bd l o x) (hy:Bd l o y):
  Tendsto (fun i => dist (x i) (y i)) (l:Filter I)
   (𝓝 (dist (mk l o x) (mk l o y))):=by
 rw [dist_mk hx hy]
 exact (hy.symm.trans hx).tendsto
lemma Rep.dist_lim (hx:a.Rep x) (hy:b.Rep y):
  Tendsto (fun i => dist (x i) (y i)) (l:Filter I) (𝓝 (dist a b)):=by
 rw [← hx.mk, ← hy.mk]
 exact tendsto_dist_mk hx.bd hy.bd
lemma Rep.unique (hx:a.Rep x) (hy:b.Rep x):a=b:=
 hx.mk.symm.trans hy.mk
lemma rep_iff (hx:a.Rep x):
  a.Rep y ↔ Tendsto (fun i => dist (y i) (x i)) (l:Filter I) (𝓝 0):=by
 constructor
 · intro hy
   simpa using hy.dist_lim hx
 intro h
 have hy:Bd l o y:=
  hx.bd.trans ⟨1,h.eventually (ge_mem_nhds zero_lt_one)⟩
 exact ⟨hy,dist_eq_zero.mp (tendsto_nhds_unique (hy.rep.dist_lim hx) h)⟩
lemma Rep.congr (hx:a.Rep x) (h : ∀ᶠ i in (l:Filter I),x i=y i):
  a.Rep y:=(rep_iff hx).mpr (tendsto_const_nhds.congr'
   (h.mono fun i h => by simp [h]))
section Diagonal
variable {A:I → Type*}
private lemma diagonal_aux (o : ∀ i,A i)
  (P:ℕ → ∀ i,A i → Prop)
  (hs : ∀ n, ∀ᶠ i in (l:Filter I), ∃ x, ∀ k<n,P k i x)
  (hlim : ∀ i,(∀ n, ∃ x, ∀ k<n,P k i x) → ∃ x, ∀ k,P k i x):
  ∃ x : ∀ i,A i, ∀ n, ∀ᶠ i in (l:Filter I),P n i (x i):=by
 classical
 have local_choice (i:I):
   ∃ x, ∀ n,(∃ y, ∀ k<n+1,P k i y) → P n i x:=by
  by_cases h : ∃ n, ¬∃ x, ∀ k<n+1,P k i x
  · have hm : ∃ x, ∀ k<Nat.find h,P k i x:=by
     cases he:Nat.find h with
     | zero => exact ⟨o i,by simp⟩
     | succ m => exact not_not.mp (Nat.find_min h (show m<Nat.find h by omega))
    obtain ⟨x,hx⟩:=hm
    refine ⟨x,fun n ⟨y,hy⟩ => hx n ?_⟩
    refine lt_of_not_ge fun hle => ?_
    exact Nat.find_spec h ⟨y,fun k hk => hy k (hk.trans_le (Nat.succ_le_succ hle))⟩
  push Not at h
  obtain ⟨x,hx⟩:=hlim i fun n => (h n).imp fun _ h k hk => h k (by omega)
  exact ⟨x,fun n _ => hx n⟩
 choose x hx using local_choice
 exact ⟨x,fun n => (hs (n+1)).mono fun i => hx i n⟩
lemma diagonal (hl : ∃ f:I → ℕ,Tendsto f (l:Filter I) atTop)
  (o : ∀ i,A i)
  (P:ℕ → ∀ i,A i → Prop)
  (hs : ∀ n, ∀ᶠ i in (l:Filter I), ∃ x, ∀ k<n,P k i x):
  ∃ x : ∀ i,A i, ∀ n, ∀ᶠ i in (l:Filter I),P n i (x i):=by
 obtain ⟨f,hf⟩:=hl
 refine Exists.imp ?_ (diagonal_aux (l:=l) o (fun n i a => P n i a∧n<f i) ?_ ?_)
 · exact fun x hx n => (hx n).mono fun _ => And.left
 · intro n
   filter_upwards [hs n,hf.eventually (eventually_ge_atTop n)] with i hi h
   exact hi.imp fun _ g k hk => ⟨g k hk,hk.trans_le h⟩
 · intro i h
   obtain ⟨_,g⟩:=h (f i+1)
   exact False.elim (lt_irrefl _ (g _ (Nat.lt_succ_self _)).2)
end Diagonal
private lemma local_complete {Y:Type*} [PseudoMetricSpace Y] [CompleteSpace Y]
  {r:ℕ → ℝ} (hr:Tendsto r atTop (𝓝 0)) (a:ℕ → Y)
  (h : ∀ n, ∃ x, ∀ k<n,dist x (a k)≤r k):
  ∃ x, ∀ k,dist x (a k)≤r k:=by
 choose x hx using h
 have hc:CauchySeq x:=by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩:=(hr.eventually (gt_mem_nhds (half_pos hε))).exists
  exact ⟨k+1,fun m hm n hn =>
   lt_of_le_of_lt (dist_triangle_right _ _ (a k)) ((add_lt_add
    ((hx _ _ hm).trans_lt hk) ((hx _ _ hn).trans_lt hk)).trans_eq (add_halves ε))⟩
 obtain ⟨y,hy⟩:=cauchySeq_tendsto_of_complete hc
 exact ⟨y,fun k => le_of_tendsto (hy.dist tendsto_const_nhds)
  ((eventually_gt_atTop k).mono fun i hi => hx i k hi)⟩
theorem complete_of_or
    (h : (∀ i, CompleteSpace (X i)) ∨ ∃ f : I → ℕ, Tendsto f (l : Filter I) atTop) :
    CompleteSpace (UL l o) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨r,_,hpos,hr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose N hN using fun k => Metric.cauchySeq_iff'.mp hu _ (hpos k)
  let a (k : ℕ) := u (N k)
  let P (n : ℕ) (i : I) (x : X i) := dist x ((a n).repr i) ≤ r n
  have hs : ∀ n, ∀ᶠ i in (l : Filter I), ∃ x, ∀ k < n, P k i x := by
    intro n
    obtain ⟨m,hm⟩ : ∃ m, ∀ k < n, N k ≤ m :=
      ((eventually_all_finite (Set.finite_Iio n)).mpr (fun k _ => eventually_ge_atTop (N k))).exists
    have : ∀ᶠ i in (l : Filter I), ∀ k < n, P k i ((u m).repr i) :=
      (eventually_all_finite (Set.finite_Iio n)).mpr fun k hk =>
        ((u m).rep.dist_lim (a k).rep).eventually (ge_mem_nhds (hN k m (hm k hk)))
    exact this.mono fun i hi => ⟨_,hi⟩
  obtain ⟨x,hx⟩ : ∃ x : ∀ i, X i, ∀ n, ∀ᶠ i in (l : Filter I), P n i (x i) := by
    rcases h with h|h
    · exact diagonal_aux o P hs fun i => local_complete hr (fun k => (a k).repr i)
    · exact diagonal h o P hs
  have hb : Bd l o x := ((a 0).rep.bd).trans ⟨r 0,hx 0⟩
  refine ⟨mk l o x,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨k,hk⟩ := (hr.eventually (gt_mem_nhds (half_pos hε))).exists
  have hk' : dist (mk l o x) (a k) < ε/2 :=
    (le_of_tendsto (hb.rep.dist_lim (a k).rep) (hx k)).trans_lt hk
  filter_upwards [eventually_ge_atTop (N k)] with m hm
  exact lt_of_le_of_lt (dist_triangle_right _ _ (a k)) ((add_lt_add
    ((hN k m hm).trans hk) hk').trans_eq (add_halves ε))
instance [∀ i,CompleteSpace (X i)]:CompleteSpace (UL l o):=
 complete_of_or (.inl inferInstance)
lemma complete
  (h : ∃ f:I → ℕ,Tendsto f (l:Filter I) atTop):
  CompleteSpace (UL l o):=
 complete_of_or (.inr h)
lemma bd_of_le {r:I → ℝ} {s:ℝ} (hr:Tendsto r (l:Filter I) (𝓝 s))
  (h : ∀ᶠ i in (l:Filter I),dist (x i) (o i)≤r i):Bd l o x:=by
 refine ⟨s+1,?_⟩
 filter_upwards [h,hr.eventually (ge_mem_nhds (lt_add_one s))] with i hi hi'
 exact hi.trans hi'
lemma Rep.of_le (hx:a.Rep x) {r:I → ℝ}
  (hr:Tendsto r (l:Filter I) (𝓝 0))
  (h : ∀ᶠ i in (l:Filter I),dist (y i) (x i)≤r i):
  a.Rep y:=
 (rep_iff hx).mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) h hr)
section
variable {Y:I → Type*} [∀ i,PseudoMetricSpace (Y i)]
 {q : ∀ i,Y i} {f : ∀ i,X i → Y i} {K:ℝ}
def map (q : ∀ i,Y i) (f : ∀ i,X i → Y i) (a:UL l o):UL l q:=
 mk l q fun i => f i (a.repr i)
lemma Bd.map (hx:Bd l o x)
  (hf : ∀ᶠ i in (l:Filter I), ∀ u v,dist (f i u) (f i v)≤K * dist u v)
  (hb:Bd l q fun i => f i (o i)):
  Bd l q fun i => f i (x i):=
 hb.trans (bd_of_le (hx.tendsto.const_mul K) (hf.mono fun _ h => h _ _))
lemma Rep.map (hx:a.Rep x)
  (hf : ∀ᶠ i in (l:Filter I), ∀ u v,dist (f i u) (f i v)≤K * dist u v)
  (hb:Bd l q fun i => f i (o i)):
  (UL.map q f a).Rep fun i => f i (x i):=
 ((a.rep.bd.map hf hb).rep.of_le
  (by simpa using (hx.dist_lim a.rep).const_mul K)
  (hf.mono fun i h => h (x i) (a.repr i)))
end
end CurveBSD.BSD.CAT.UL
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology
abbrev Temp:=ℕ+
def uTemp:Ultrafilter Temp:=
 (Ultrafilter.of (atTop:Filter ℕ)).map fun n => ⟨n.factorial,n.factorial_pos⟩
lemma uTemp_dvd {n:ℕ} (hn:0<n):
  ∀ᶠ (t:Temp) in (uTemp:Filter Temp),n∣(t:ℕ):=by
 change ∀ᶠ m in (Ultrafilter.of (atTop:Filter ℕ):Filter ℕ),n∣m.factorial
 apply Ultrafilter.of_le
 exact (eventually_ge_atTop n).mono fun m => Nat.dvd_factorial hn
lemma uTemp_nat:Tendsto (fun t:Temp => (t:ℕ)) uTemp atTop:=by
 apply tendsto_atTop.2
 intro n
 exact (uTemp_dvd (Nat.succ_pos n)).mono fun t ht =>
  (Nat.le_succ _).trans (Nat.le_of_dvd t.2 ht)
lemma uTemp_real:Tendsto (fun t:Temp => (t:ℝ)) uTemp atTop:=
 tendsto_natCast_atTop_atTop.comp uTemp_nat
variable {Ω:Type*}
def Dom (f:Ω → ℝ) := ∃ C, ∀ i, |f i| ≤ C
namespace Dom
variable {f g:Ω → ℝ}
lemma const (c:ℝ):Dom (fun _:Ω => c):=⟨_,fun _ => le_rfl⟩
lemma zero:Dom (0:Ω → ℝ):=const _
lemma one:Dom (1:Ω → ℝ):=const _
lemma comp (hf:Dom f) {Ω':Type*} (p:Ω' → Ω):Dom (fun i => f (p i)):=by
 obtain ⟨c,h⟩:=hf
 exact ⟨c,fun _ => h _⟩
lemma add (hf:Dom f) (hg:Dom g):Dom (f+g):=by
 obtain ⟨x,h⟩:=hf
 obtain ⟨y,j⟩:=hg
 exact ⟨x+y,fun i => (abs_add_le _ _).trans (add_le_add (h i) (j i))⟩
lemma neg (hf:Dom f):Dom (-f):=by simpa [Dom]
lemma sub (hf:Dom f) (hg:Dom g):Dom (f-g):=hf.add hg.neg
lemma mul (hf:Dom f) (hg:Dom g):Dom (f*g):=by
 obtain ⟨x,h⟩:=hf
 obtain ⟨y,j⟩:=hg
 exact ⟨x*y,fun i => (abs_mul _ _).trans_le
  (mul_le_mul (h i) (j i) (abs_nonneg _) ((abs_nonneg _).trans (h i)))⟩
lemma smul (hf:Dom f) (r:ℝ):Dom (r•f):=(const r).mul hf
lemma sandwich {h:Ω → ℝ} (hf:Dom f) (hg:Dom g) (a:f≤h) (b:h≤g):
  Dom h:=by
 obtain ⟨x,hf⟩:=hf
 obtain ⟨y,hg⟩:=hg
 refine ⟨max x y,fun i => abs_le.mpr ⟨?_,?_⟩⟩
 · exact neg_le_neg (le_max_left x y) |>.trans (((abs_le.mp (hf i)).1).trans (a i))
 · exact (b i).trans (((abs_le.mp (hg i)).2).trans (le_max_right _ _))
end Dom
def bounded (Ω:Type*):Submodule ℝ (Ω → ℝ) :=
 { carrier:={f | Dom f}
 , zero_mem':=Dom.zero
 , add_mem':=Dom.add
 , smul_mem' r _ h:=Dom.smul h r }
structure Mean (Ω:Type*) extends (Ω → ℝ) →ₗ[ℝ] ℝ where
 one':toLinearMap 1=1
 nonneg' {f}:Dom f → 0≤f → 0≤toLinearMap f
namespace Mean
instance:FunLike (Mean Ω) (Ω → ℝ) ℝ where
 coe m:=m.toLinearMap
 coe_injective:=by
  rintro ⟨m,_,_⟩ ⟨n,_,_⟩ h
  have:m=n:=DFunLike.coe_injective h
  cases this; rfl
instance:LinearMapClass (Mean Ω) ℝ (Ω → ℝ) ℝ where
 map_add m:=m.toLinearMap.map_add
 map_smulₛₗ m r:=m.toLinearMap.map_smul r
variable (m:Mean Ω) {f g:Ω → ℝ}
@[simp] lemma one:m 1=1:=m.one'
lemma nonneg (hf : Dom f) : 0 ≤ f → 0 ≤ m f := m.nonneg' hf
lemma mono (hf : Dom f) (hg : Dom g) (h : f ≤ g) : m f ≤ m g := by
  simpa using m.nonneg (hg.sub hf) (sub_nonneg.mpr h)
@[simp] lemma const (c:ℝ):m (fun _ => c)=c:=by
 rw [show (fun _:Ω => c)=c•(1:Ω → ℝ) by ext; simp]
 simp
lemma le {a:ℝ} (hf:Dom f) (h : ∀ i,f i≤a):m f≤a:=
 (m.mono hf (Dom.const a) h).trans_eq (m.const a)
lemma ge {a : ℝ} (hf : Dom f) (h : ∀ i, a ≤ f i) : a ≤ m f :=
  (m.const a).symm.trans_le (m.mono (Dom.const a) hf h)
lemma abs_le_of {a:ℝ} (h : ∀ i, |f i| ≤ a) : |m f| ≤ a:=
 abs_le.mpr ⟨m.ge ⟨_,h⟩ fun i => (abs_le.mp (h i)).1,
  m.le ⟨_,h⟩ fun i => (abs_le.mp (h i)).2⟩
include m in
lemma nonempty:Nonempty Ω:=by
 by_contra! hempty
 apply not_le_of_gt (show (0:ℝ)<1 from zero_lt_one)
 simpa using m.le (Dom.const 1) (a:=0) fun i => isEmptyElim i
def map {Ω':Type*} (p:Ω → Ω'):Mean Ω' where
 toFun h:=m (h∘p)
 one':=m.one
 map_add' f g:=map_add m (f∘p) (g∘p)
 map_smul' c f:=map_smul m c (f∘p)
 nonneg' hf h:=m.nonneg (hf.comp p) (fun _ => h _)
def eval (i:Ω):Mean Ω where
 toLinearMap := .proj i
 one':=rfl
 nonneg' _ h:=h _
private lemma cone_extend (P : (Ω → ℝ) → Prop)
    (zero : P 0)
    (add : ∀ {x y}, P x → P y → P (x+y))
    (smul : ∀ {a : ℝ} {x}, 0 ≤ a → P x → P (a • x))
    (ok : ∀ {x a}, P x → (∀ i, x i ≤ a) → 0 ≤ a) :
    ∃ m : Mean Ω, ∀ x, Dom x → P x → 0 ≤ m x := by
  obtain ⟨i⟩ : Nonempty Ω := by
    by_contra! h
    exact (not_le_of_gt (show (-1:ℝ)<0 by norm_num)) (ok zero fun i => isEmptyElim i)
  let b : bounded Ω := ⟨1, Dom.one⟩
  let l : bounded Ω →ₗ.[ℝ] ℝ :=
    ((LinearMap.proj i).comp (bounded Ω).subtype).toPMap (Submodule.span ℝ {b})
  let s : PointedCone ℝ (bounded Ω) := {
      carrier := {x | ∃ y, P y ∧ y ≤ x.1}
    , zero_mem' := ⟨0, zero, le_rfl⟩
    , add_mem' := by
        rintro _ _ ⟨_,p,h⟩ ⟨_,q,k⟩
        exact ⟨_, add p q, add_le_add h k⟩
    , smul_mem' := by
        rintro a _ ⟨_,p,h⟩
        exact ⟨_, smul a.2 p, fun i => mul_le_mul_of_nonneg_left (h i) a.2⟩
  }
  refine Exists.elim (riesz_extension s l ?_ ?_) (fun g hh => ?_)
  rotate_left 2
  · obtain ⟨hg,pos⟩ := hh
    obtain ⟨G,hG⟩ := g.exists_extend
    have h (x : bounded Ω) : g x = G x.1 := LinearMap.congr_fun hG.symm x
    let m : Mean Ω := {
      toLinearMap := G
      one' := (h b).symm.trans (hg ⟨b, Submodule.mem_span_singleton.mpr ⟨1, one_smul ..⟩⟩)
      nonneg' := fun {x} d hx => (pos ⟨x,d⟩ ⟨0,zero,hx⟩).trans_eq (h _)
    }
    exact ⟨m, fun x d p => (pos ⟨x,d⟩ ⟨x,p,le_rfl⟩).trans_eq (h _)⟩
  · rintro ⟨x,hx⟩ ⟨y,p,h⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ok p fun j => h j
  · rintro ⟨x,d⟩
    obtain ⟨a,ha⟩ := d
    refine ⟨⟨a • b, Submodule.mem_span_singleton.mpr ⟨a,rfl⟩⟩, 0, zero, fun j => ?_⟩
    change 0 ≤ a * 1 + x j
    rw [mul_one]
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp (ha j)).1
variable {ι:Type*}
lemma exists_ge (f : ι → Ω → ℝ) (c : ι → ℝ)
    (bdd : ∀ i, Dom (f i))
    (ok : ∀ (A : Type) [Fintype A] (g : A → ι) (p : A → ℝ), (∀ a, 0 ≤ p a) →
      ∀ x : ℝ, (∀ i, ∑ a, p a * (f (g a) i - c (g a)) ≤ x) → 0 ≤ x) :
    ∃ m : Mean Ω, ∀ i, c i ≤ m (f i) := by
  let h i := f i - fun _ => c i
  let P x := ∃ (A : Type) (_ : Fintype A) (g : A → ι) (p : A → ℝ), (∀ a, 0 ≤ p a) ∧
    x = ∑ a, p a • h (g a)
  refine (cone_extend P ?_ ?_ ?_ ?_).elim ?_
  · exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, (fun a => a.elim), by simp⟩
  · rintro _ _ ⟨A,_,g,p,hp,rfl⟩ ⟨B,_,j,q,hq,rfl⟩
    exact ⟨A ⊕ B, inferInstance, Sum.elim g j, Sum.elim p q, Sum.rec hp hq,
      by rw [Fintype.sum_sum_type]; rfl⟩
  · rintro r _ hr ⟨A,_,g,p,hp,rfl⟩
    exact ⟨A, inferInstance, g, fun a => r * p a, fun a => mul_nonneg hr (hp a),
      by simp [Finset.smul_sum, mul_smul]⟩
  · rintro _ x ⟨A,_,g,p,hp,rfl⟩ hx
    exact ok A g p hp x (by simpa [Finset.sum_apply, h] using hx)
  · intro m hm
    refine ⟨m, fun i => ?_⟩
    have h0 := hm (h i) ((bdd i).sub (Dom.const _))
      ⟨Unit, inferInstance, fun _ => i, fun _ => 1, fun _ => zero_le_one, by simp⟩
    simpa [h] using h0
lemma exists_eq (f:ι → Ω → ℝ) (c:ι → ℝ)
  (bdd : ∀ i,Dom (f i))
  (ok : ∀ (A:Type) [Fintype A] (g:A → ι) (p:A → ℝ)
   (x:ℝ),(∀ i, ∑ a,p a*(f (g a) i-c (g a))≤x) → 0≤x):
  ∃ m:Mean Ω, ∀ i,m (f i)=c i:=by
 refine (exists_ge (fun t:ι×ℝ => t.2•f t.1) (fun t => t.2*c t.1)
  (fun t => (bdd t.1).smul _) ?_).elim ?_
 · intro A _ g p _ x hx
   exact ok A (fun a => (g a).1) (fun a => p a*(g a).2) x (by simpa [← mul_sub,mul_assoc] using hx)
 · exact fun m hm => ⟨m,fun i => le_antisymm (by simpa using hm (i,-1)) (by simpa using hm (i,1))⟩
end Mean
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H.Depot
open Filter Topology
open scoped Classical
variable {X Y I:Type*} (m:Mean X) (n:Mean Y)
lemma dom_sum {f:I → X → ℝ} (s:Finset I) (hf : ∀ i,Dom (f i)):
  Dom (fun x => ∑ i∈s,f i x):=by
 simp only [← Finset.sum_apply]
 exact (bounded X).sum_mem (fun i _ => hf i)
lemma m_sum (s:Finset I) (f:X → I → ℝ):
  m (fun x => ∑ i∈s,f x i) = ∑ i∈s,m (fun x => f x i):=by
 rw [← map_sum]
 congr 1
 ext; rw [Finset.sum_apply]
lemma m_mul (a:ℝ) (f:X → ℝ):
  m (fun x => a*f x)=a*m f:=map_smul m a f
lemma m_add (f g:X → ℝ):
  m (fun x => f x+g x)=m f+m g:=map_add m f g
lemma m_sub (f g:X → ℝ):
  m (fun x => f x-g x)=m f-m g:=map_sub m f g
lemma abs_diff {f g:X → ℝ} {c:ℝ} (h : ∀ x, |f x-g x| ≤ c):
  |m f-m g| ≤ c:=by rw [← map_sub]; exact m.abs_le_of h
theorem positive (f : I → X → ℝ) [Nonempty X]
    (d : ∀ i, Dom (f i))
    (ha : ∀ i j, ∃ k, f k ≤ f i + f j)
    (h : ∀ i ε, 0 < ε → ∃ x, -ε ≤ f i x) :
    ∃ m : Mean X, ∀ i, 0 ≤ m (f i) := by
  let m : AddSubmonoid (X → ℝ) := ⟨⟨{g | g = 0 ∨ ∃ i, f i ≤ g}, by
    rintro a b (rfl | ⟨i,hi⟩) hb
    · rwa [zero_add]
    rcases hb with rfl | ⟨j,hj⟩
    · rw [add_zero]; exact .inr ⟨i,hi⟩
    obtain ⟨k,hk⟩ := ha i j
    exact .inr ⟨k,hk.trans (add_le_add hi hj)⟩⟩, .inl rfl⟩
  refine Mean.exists_ge f (fun _ => 0) d ?_
  intro A _ g p hp r hr
  simp only [sub_zero] at hr
  choose C hC using d
  by_contra! hneg
  obtain ⟨n,hn⟩ := exists_nat_gt ((1 + ∑ i, C (g i)) / -r)
  let k i := ⌊(n:ℝ) * p i⌋₊
  have mm : (∑ i, k i • f (g i)) ∈ m :=
    m.sum_mem (fun i _ => m.nsmul_mem (.inr ⟨_,le_rfl⟩) _)
  obtain ⟨x,hx⟩ : ∃ x, -1 ≤ (∑ i, k i • f (g i)) x := by
    rcases mm with mm | ⟨j,hj⟩
    · rw [mm]
      exact ⟨Classical.ofNonempty, neg_nonpos.mpr zero_le_one⟩
    obtain ⟨x,hx⟩ := h j _ zero_lt_one
    exact ⟨x,hx.trans (hj x)⟩
  have h1 : -1 ≤ (n:ℝ) * r + ∑ i, C (g i) := by
    refine hx.trans (le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left (hr x)
      (Nat.cast_nonneg n)) _))
    rw [Finset.sum_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.smul_apply,nsmul_eq_mul]
    have e : |(k i:ℝ) - n * p i| ≤ 1 := by
      rw [abs_le]
      have : 0 ≤ (n:ℝ) * p i := mul_nonneg (Nat.cast_nonneg n) (hp i)
      dsimp [k]
      constructor <;> linarith [Nat.floor_le this,Nat.lt_floor_add_one ((n:ℝ)*p i)]
    rw [← sub_le_iff_le_add', ← mul_assoc, ← sub_mul]
    exact (le_abs_self _).trans (by
      rw [abs_mul]; exact (mul_le_mul e (hC _ x) (abs_nonneg _) zero_le_one).trans
        (one_mul _).le)
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith
lemma real_lim (u:Ultrafilter I) (f:I → ℝ) {C:ℝ}
  (h : ∀ᶠ i in u, |f i| ≤ C) : ∃ r,Tendsto f u (𝓝 r):=by
 obtain ⟨x,-,g⟩:=(isCompact_Icc (a := -C) (b:=C)).ultrafilter_le_nhds (u.map f)
  (le_principal_iff.mpr (h.mono fun i hi => abs_le.mp hi))
 exact ⟨x,g⟩
lemma ultra_mean (u:Ultrafilter I) {X:I → Type*} (m : ∀ i,Mean (X i)):
  ∃ n:Mean (∀ i,X i), ∀ (f:(∀ i,X i) → ℝ) (a : ∀ i,X i → ℝ),
   (∀ x,Tendsto (fun i => a i (x i)) u (𝓝 (f x))) →
   (∃ C, ∀ᶠ i in u, ∀ x, |a i x| ≤ C) →
   Tendsto (fun i => m i (a i)) u (𝓝 (n f)):=by
 have : ∀ i,Nonempty (X i):=fun i => (m i).nonempty
 let good (f:(∀ i,X i) → ℝ):=Dom f ∧ ∃ a : ∀ i,X i → ℝ,
  (∀ᶠ i in u,Dom (a i)) ∧
  (∀ x,Tendsto (fun i => a i (x i)) u (𝓝 (f x))) ∧
  Tendsto (fun i => m i (a i)) u (𝓝 0)
 obtain ⟨n,hn⟩:=positive (fun x:Subtype good => x.val) (fun x => x.2.1)
  (by
   rintro ⟨f,d,a,d₁,t₁,t⟩ ⟨g,e,b,d₂,t₂,s⟩
   exact ⟨⟨f+g,d.add e,fun i => a i+b i,
    (d₁.and d₂).mono fun _ h => h.1.add h.2,fun x => (t₁ x).add (t₂ x),
    by simpa using t.add s⟩,le_rfl⟩)
  (by
   rintro ⟨f,-,a,d,t,s⟩ ε hε
   have h : ∀ᶠ i in u, ∃ x, -ε≤a i x:=by
    filter_upwards [d,s.eventually (lt_mem_nhds (neg_neg_of_pos hε))] with i d hi
    by_contra! H
    exact hi.not_ge ((m i).le d fun _ => (H _).le)
   choose! x hx using (show ∀ i,(∃ x, -ε≤a i x) → ∃ x, -ε≤a i x from fun _ => id)
   exact ⟨x,ge_of_tendsto (t x) (h.mono hx)⟩)
 refine ⟨n, ?_⟩
 rintro f a t ⟨C,d⟩
 obtain ⟨r,s⟩:=real_lim u _ (d.mono fun i hi => (m i).abs_le_of hi)
 have d₁:Dom f:=⟨C,fun x => le_of_tendsto (t x).abs (d.mono fun i hi => hi _)⟩
 have d₂ : ∀ᶠ i in u,Dom (a i):=d.mono fun _ hi => ⟨_,hi⟩
 suffices n f=r by rwa [this]
 apply le_antisymm
 · simpa using hn ⟨_,(Dom.const r).sub d₁,fun i => (fun _ => r)-a i,
    d₂.mono (fun _ hi => (Dom.const r).sub hi),fun x => tendsto_const_nhds.sub (t x),
    by simpa using s.const_sub r⟩
 · simpa using hn ⟨_,d₁.sub (Dom.const r),fun i => a i-(fun _ => r),
    d₂.mono (fun _ hi => hi.sub (Dom.const r)),fun x => (t x).sub tendsto_const_nhds,
    by simpa using s.sub_const r⟩
lemma m_mul' (f:X → ℝ) (a:ℝ):
  m (fun x => f x*a)=m f*a:=by
 simpa only [mul_comm _ a] using m_mul m a f
lemma m_comm [TopologicalSpace X] [CompactSpace X] (f:X → Y → ℝ)
  (h : ∀ x ε,0<ε → ∀ᶠ z in 𝓝 x, ∀ y, |f z y-f x y| ≤ ε):
  m (fun x => n (fun y => f x y))=n (fun y => m (fun x => f x y)):=by
 apply sub_eq_zero.mp
 apply abs_nonpos_iff.mp
 refine le_of_forall_pos_le_add fun ε hε => ?_
 obtain ⟨s,-,hs⟩:=isCompact_univ.elim_nhds_subcover
  (fun x => {z | ∀ y, |f z y-f x y| ≤ ε/2}) (fun x _ => h x _ (half_pos hε))
 simp only [Set.subset_def,Set.mem_univ,true_implies,Set.mem_iUnion,Set.mem_ofPred_eq,
  exists_prop] at hs
 choose c hc hdist using hs
 let g x y := ∑ i∈s,(if c x=i then 1 else 0)*f i y
 have hg x y : |f x y-g x y| ≤ ε/2:=by
  simpa [g,hc] using hdist x y
 have he:m (fun x => n (fun y => g x y))=n (fun y => m (fun x => g x y)):=by
  simp only [g,m_sum,m_mul,m_mul']
 refine (abs_sub_le _ (m (fun x => n (fun y => g x y))) _).trans ?_
 refine (add_le_add (abs_diff m (fun x => abs_diff n (hg x)))
  (show _≤ε/2 from ?_)).trans (by linarith)
 rw [he,abs_sub_comm]
 exact abs_diff n (fun y => abs_diff m (fun x => hg x y))
lemma dom_avg {f:X → Y → ℝ} (d:Dom (Function.uncurry f)):
  Dom (fun x => n (f x)):=by
 obtain ⟨C,d⟩:=d
 exact ⟨C,fun x => n.abs_le_of fun y => d (x,y)⟩
def prod:Mean (X×Y) where
 toFun f:=m (fun x => n (fun y => f (x,y)))
 map_add' _ _:=by simp only [Pi.add_apply,m_add]
 map_smul' _ _:=by simp only [Pi.smul_apply,smul_eq_mul,m_mul,RingHom.id_apply]
 one':=by simp
 nonneg' d h:=m.nonneg (dom_avg n d)
  (fun x => n.nonneg (d.comp (x,·)) fun y => h (x,y))
def spins:(k:ℕ) → Mean (Fin k → X)
 | 0 => .eval Fin.elim0
 | k+1 => (prod m (spins k)).map (fun p => Fin.cons p.1 p.2)
lemma spins_succ {k} (f:(Fin (k+1) → X) → ℝ):
  spins m _ f=m (fun x => spins m k (fun y => f (Fin.cons x y))):=by rw [spins]; rfl
def variance (f:X → ℝ):ℝ:=m (fun x => (f x-m f)^2)
lemma centered (f:X → ℝ) (a:ℝ):
  m (fun x => (f x-a)^2)=variance m f+(m f-a)^2:=by
 simp only [variance,sub_sq,m_add,m_sub,m_mul',m_mul,Mean.const]
 ring
lemma dom_sq {f:X → ℝ} (d:Dom f):Dom (fun x => f x^2):=by
 simp only [sq]
 exact d.mul d
lemma variance_nonneg {f:X → ℝ} (d:Dom f):0≤variance m f:=
 m.nonneg (dom_sq (d.sub (Dom.const _))) (fun _ => sq_nonneg _)
lemma variance_close {f g : X → ℝ} (d : Dom f) (e : Dom g)
    {ε : ℝ} (h : ∀ x, |f x-g x| ≤ ε) :
    variance m f ≤ 2 * variance m g + 2 * ε^2 := by
  calc variance m f ≤ m (fun x => (f x - m g)^2) := by
        rw [centered]; exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ m (fun x => 2 * (g x-m g)^2 + 2 * ε^2) := by
        refine m.mono (dom_sq (d.sub (Dom.const _)))
          (((dom_sq (e.sub (Dom.const _))).smul _).add (Dom.const _)) fun x => ?_
        nlinarith only [sq_le_sq' (abs_le.mp (h x)).1 (abs_le.mp (h x)).2,
          sq_nonneg (f x-g x - (g x-m g))]
    _ = _ := by rw [m_add,m_mul,Mean.const]; rfl
def changes {k} (x y:Fin k → X):ℝ := ∑ i,if x i=y i then 0 else 1
lemma changes_self {k} (x:Fin k → X):changes x x=0:=by simp [changes]
lemma changes_comm {k} (x y:Fin k → X):changes x y=changes y x:=by simp [changes,eq_comm]
lemma changes_nonneg {k} (x y:Fin k → X):0≤changes x y:=
 Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
lemma changes_triangle {k} (x y z:Fin k → X):changes x z≤changes x y+changes y z:=by
 unfold changes
 rw [← Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun _ _ => by split_ifs <;> grind
lemma variance_bound {k} {f:(Fin k → X) → ℝ} (d:Dom f) {L:ℝ} (hL:0≤L)
  (lip : ∀ x y, |f x-f y| ≤ L*changes x y):
  variance (spins m k) f≤k*L^2:=by
 induction k with
 | zero =>
   change (f Fin.elim0-f Fin.elim0)^2≤_
   simp
 | succ k ih =>
   let z:=spins m (k+1) f
   unfold variance
   change spins m (k+1) (fun x => (f x-z)^2)≤_
   rw [spins_succ]
   refine m.le (dom_avg _ ((dom_sq (d.sub (Dom.const z))).comp
    (fun p:X×(Fin k → X) => Fin.cons p.1 p.2))) fun x => ?_
   let g (a:X) (b:Fin k → X):=f (Fin.cons a b)
   rw [centered (f:=g x),Nat.cast_succ,add_mul,one_mul]
   refine add_le_add (ih (d.comp (Fin.cons x)) fun b c => ?_) ?_
   · simpa [changes,Fin.sum_univ_succ] using lip (Fin.cons x b) (Fin.cons x c)
   rw [sq_le_sq,abs_of_nonneg hL]
   change |spins m k (g x)-m (fun a => spins m k (g a))| ≤ _
   rw [← m.const (spins m k (g x))]
   refine abs_diff m (fun a => abs_diff _ fun y => (lip (Fin.cons x y) (Fin.cons a y)).trans ?_)
   simp [changes,Fin.sum_univ_succ]
   split <;> simp [hL]
lemma variance_rough {k} (hk:k≠0) {f:(Fin k → X) → ℝ} (d:Dom f)
  {C:ℝ} (modulus : ∀ x y, |f x-f y| ≤ C * √(changes x y/k))
  {ε:ℝ} (he:0<ε):
  variance (spins m k) f≤2*((C^2/ε)^2/k)+2*ε^2:=by
 have:=m.nonempty
 let L:=C^2/ε/k
 have hL:0≤L:=by unfold L; positivity
 have hk':(k:ℝ)≠0:=by exact_mod_cast hk
 let a x y:=f y+L*changes x y
 let g x := ⨅ y,a x y
 have lo x y:f x-ε≤a x y:=by
  unfold a
  rw [sub_le_iff_le_add,add_assoc, ← sub_le_iff_le_add']
  let r := √(changes x y/k)
  refine (abs_le.mp (modulus x y)).2.trans ?_
  rw [show L*changes x y=(C*r)^2/ε by
   rw [mul_pow,Real.sq_sqrt (div_nonneg (changes_nonneg ..) (Nat.cast_nonneg _))]
   unfold L; ring]
  rw [← sub_le_iff_le_add,le_div_iff₀ he]
  change (C*r-ε)*ε≤_
  nlinarith only [sq_nonneg (C*r-ε),sq_nonneg (C*r),sq_nonneg ε]
 have hi x y:g x≤a x y:=
  ciInf_le ⟨_,Set.forall_mem_range.mpr (lo x)⟩ y
 have low x:f x-ε≤g x:=le_ciInf (lo x)
 have high x:g x≤f x:=by simpa [a,changes_self] using hi x x
 have dg:Dom g:=(d.sub (Dom.const ε)).sandwich d low high
 refine (variance_close _ d dg (fun x =>
  show |f x-g x| ≤ ε by rw [abs_le]; constructor <;> linarith [low x,high x])).trans ?_
 rw [show (C^2/ε)^2/k=k*L^2 by unfold L; field_simp]
 gcongr
 have lip x y:g x-g y≤L*changes x y:=by
  rw [sub_le_comm]
  refine le_ciInf fun z => ?_
  rw [sub_le_iff_le_add]
  refine (hi x z).trans ?_
  unfold a
  rw [add_assoc, ← mul_add,add_comm (changes y z)]
  gcongr
  exact changes_triangle ..
 exact variance_bound _ dg hL (fun x y => abs_sub_le_iff.mpr
  ⟨lip x y,by rw [changes_comm]; exact lip y x⟩)
lemma vanish {f : ∀ k,(Fin (k+1) → X) → ℝ}
  (d : ∀ k,Dom (f k))
  {C:ℝ} (modulus : ∀ k x y, |f k x-f k y| ≤ C * √(changes x y / ↑(k+1:ℕ))):
  Tendsto (fun k => variance (spins m _) (f k)) atTop (𝓝 0):=by
 refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun k =>
  hb.trans_le (variance_nonneg _ (d k)),fun b hb => ?_⟩
 let ε := √(b/4)
 have he:0<ε:=by unfold ε; positivity
 have t:Tendsto (fun k:ℕ => (C^2/ε)^2 / ↑(k+1:ℕ)) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
 filter_upwards [t.eventually (gt_mem_nhds (show 0<b/4 by positivity))] with k hk
 refine (variance_rough m (Nat.succ_ne_zero k) (d k) (modulus k) he).trans_lt ?_
 rw [Real.sq_sqrt (by positivity:0≤b/4)]
 linarith
lemma compact_abs {T:Type*} [TopologicalSpace T] {s:Set T} (hs:IsCompact s)
  {f:T → ℝ} (c:Continuous f) : ∃ C, ∀ x∈s, |f x| ≤ C:=by
 obtain ⟨C,h⟩:=(hs.image c.abs).bddAbove
 exact ⟨C,fun x hx => h ⟨x,hx,rfl⟩⟩
lemma continuous_dom [TopologicalSpace X] [CompactSpace X] {f:X → ℝ} (c:Continuous f):
  Dom f:=by simpa [Dom] using compact_abs isCompact_univ c
lemma concentrate {T:Type*} [TopologicalSpace T] {s:Set T} (hs:IsCompact s)
  {coord:I → T → ℝ} (cont : ∀ i,Continuous (coord i))
  {Y:ℕ → Type*} (m : ∀ k,Mean (Y k)) (f : ∀ k,Y k → T) (u:Ultrafilter ℕ)
  (into : ∀ᶠ k in u, ∀ y,f k y∈s)
  (hv : ∀ i,Tendsto (fun k => variance (m k) (coord i∘f k)) u (𝓝 0)):
  ∃ t∈s, ∀ i,Tendsto (fun k => m k (coord i∘f k)) u (𝓝 (coord i t)):=by
 choose C hC using (fun i => compact_abs hs (cont i))
 choose a ha using (fun i => real_lim u (fun k => m k (coord i∘f k))
  (into.mono fun k hk => (m k).abs_le_of fun y => hC i _ (hk y)))
 suffices ∃ t∈s, ∀ i,coord i t=a i by
  obtain ⟨t,ht,h⟩:=this
  exact ⟨t,ht,fun i => h i ▸ ha i⟩
 by_contra! hn
 obtain ⟨p,hp⟩:=hs.elim_finite_subcover (fun i => {t | coord i t≠a i})
  (fun i => isOpen_ne_fun (cont i) continuous_const)
  (fun t ht => Set.mem_iUnion.mpr (hn t ht))
 let g t := ∑ i∈p,(coord i t-a i)^2
 have cg:Continuous g:=by unfold g; fun_prop
 obtain ⟨k,hk⟩:=into.exists
 obtain ⟨t,ht,h⟩:=hs.exists_isMinOn ⟨_,hk (m k).nonempty.some⟩ cg.continuousOn
 have pos:0<g t:=by
  obtain ⟨i,hi,ne⟩:=Set.mem_iUnion₂.mp (hp ht)
  exact (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)).trans_le
   (Finset.single_le_sum (fun j _ => sq_nonneg (coord j t-a j)) hi)
 have lim:Tendsto (fun k => m k (fun y => g (f k y))) u (𝓝 0):=by
  simp only [g,m_sum,centered]
  rw [show (0:ℝ) = ∑ _i∈p,(0:ℝ) by simp]
  refine tendsto_finsetSum p (fun i _ => ?_)
  simpa [Function.comp_def] using (hv i).add (((ha i).sub_const (a i)).pow 2)
 obtain ⟨B,b⟩:=compact_abs hs cg
 exact pos.not_ge (ge_of_tendsto lim (into.mono fun j hj =>
  (m j).ge ⟨B,fun y => b _ (hj y)⟩ fun y => h (hj y)))
end CurveBSD.BSD.H.Depot
end
section
open Filter
namespace CurveBSD.BSD.H.Sync
open Filter Topology Set
variable {Ω Ω':Type*}
structure Ash (Ω:Type*) extends (Ω → ℝ) →ₗ[ℝ] ℝ where
 one':toLinearMap 1=1
 pos' {f}:0≤f → 0≤toLinearMap f
 uses : ∃ s:Set Ω,s.Finite ∧ ∀ {f g},Set.EqOn f g s → toLinearMap f=toLinearMap g
namespace Ash
instance:FunLike (Ash Ω) (Ω → ℝ) ℝ where
 coe m:=m.toLinearMap
 coe_injective:=by
  rintro ⟨m,_⟩ ⟨n,_⟩ h
  cases show m=n from DFunLike.coe_injective h
  rfl
instance:LinearMapClass (Ash Ω) ℝ (Ω → ℝ) ℝ where
 map_add m:=m.toLinearMap.map_add
 map_smulₛₗ m r:=m.toLinearMap.map_smul r
variable (m:Ash Ω) {f g:Ω → ℝ} {c:ℝ}
@[simp] lemma one:m 1=1:=m.one'
lemma nonneg : 0 ≤ f → 0 ≤ m f := m.pos'
lemma mono:Monotone m:=fun _ _ h =>
 sub_nonneg.mp (by rw [← map_sub]; exact m.nonneg (sub_nonneg.mpr h))
@[simp] lemma const (c:ℝ):m (fun _ => c)=c:=by
 rw [show (fun _:Ω => c)=c•(1:Ω → ℝ) by ext; simp]
 simp
lemma le (h : ∀ w,f w≤c):m f≤c:=(m.mono h).trans_eq (m.const c)
lemma ge (h : ∀ w, c ≤ f w) : c ≤ m f := (m.const c).symm.trans_le (m.mono h)
lemma abs_le_of (h : ∀ w, |f w| ≤ c) : |m f| ≤ c:=
 abs_le.mpr ⟨m.ge fun w => (abs_le.mp (h w)).1,
  m.le fun w => (abs_le.mp (h w)).2⟩
lemma add (f g):m (fun w => f w+g w)=m f+m g:=map_add ..
lemma sub (f g):m (fun w => f w-g w)=m f-m g:=map_sub ..
lemma cmul (c:ℝ) (f):m (fun w => c*f w)=c*m f:=map_smul m c f
open scoped Classical in
def coeff (w:Ω):=m (fun x => if x=w then 1 else 0)
def support := {w | 0 < m.coeff w}
open scoped Classical
lemma coeff_nonneg (w : Ω) : 0 ≤ m.coeff w := m.nonneg fun _ => by simp; split <;> simp
lemma bite (hf : 0 ≤ f) (w : Ω) : m.coeff w * f w ≤ m f := by
  rw [mul_comm, coeff, ← cmul]
  exact m.mono fun x => by by_cases h : x = w <;> simp [h]; exact hf x
lemma support_subset {s : Set Ω} (h : ∀ {f g}, Set.EqOn f g s → m f = m g) :
    m.support ⊆ s := by
  rintro w hw
  by_contra hn
  apply ne_of_gt (show 0 < m.coeff w from hw)
  rw [← map_zero m]
  refine h fun x hx => ite_eq_right (fun e : x = w => hn (e ▸ hx))
lemma finite_support:m.support.Finite:=
 let ⟨_,fin,h⟩:=m.uses
 fin.subset (m.support_subset h)
instance:Finite m.support:=m.finite_support
lemma mono_on (h : ∀ w ∈ m.support, f w ≤ g w) : m f ≤ m g := by
  obtain ⟨s,fs,huse⟩ := m.uses
  have formula (f : Ω → ℝ) : m f = ∑ w ∈ fs.toFinset, f w * m.coeff w := by
    simp_rw [coeff, ← cmul, ← map_sum]
    refine huse fun w hw => ?_
    simp [Finset.sum_apply, hw]
  rw [formula f, formula g]
  apply Finset.sum_le_sum
  intro w _
  rcases (m.coeff_nonneg w).eq_or_lt with z | pos
  · rw [← z]; simp
  exact mul_le_mul_of_nonneg_right (h w pos) pos.le
lemma eq_on (h:Set.EqOn f g m.support):m f=m g:=
 le_antisymm (m.mono_on fun _ hw => (h hw).le) (m.mono_on fun _ hw => (h hw).ge)
instance:Nonempty m.support:=by
 by_contra! k
 exact zero_ne_one (by rw [← map_zero m, ← m.one]; exact m.eq_on fun w hw => isEmptyElim (⟨w,hw⟩:m.support))
def map (p:Ω → Ω'):Ash Ω' where
 toFun f:=m (f∘p)
 map_add' f g:=map_add m (f∘p) (g∘p)
 map_smul' c f:=map_smul m c (f∘p)
 one':=m.one
 pos' h:=m.nonneg (fun _ => h _)
 uses:=⟨p '' m.support,m.finite_support.image p,fun h =>
  m.eq_on fun _ hw => h (mem_image_of_mem p hw)⟩
lemma map_apply (p:Ω → Ω') (f):m.map p f=m (f∘p):=rfl
lemma map_support (p:Ω → Ω'):(m.map p).support⊆Set.range p:=
 support_subset _ fun h => m.eq_on fun _ _ => h (mem_range_self _)
def focus:Ash m.support:=
 m.map (Function.invFun Subtype.val)
lemma focus_apply (f:Ω → ℝ):m.focus (fun w => f w)=m f:=
 m.eq_on fun w hw => congrArg f (Function.invFun_eq (show ∃ x:m.support,x.1=w from ⟨⟨w,hw⟩,rfl⟩))
lemma focus_full (w : m.support) : w ∈ m.focus.support := by
  have e := m.focus_apply (fun x => if x = w then 1 else 0)
  change 0 < m.focus.coeff w
  apply lt_of_lt_of_eq (show 0 < m.coeff w from w.2)
  rw [coeff, coeff, ← e]
  congr 1
  ext x
  by_cases h : x = w <;> simp [Subtype.val_inj,h]
def Under (n:Ash Ω) (c:ℝ) := ∀ {f},0≤f → n f≤c*m f
variable {m} {n:Ash Ω}
lemma Under.pos (h:m.Under n c):0<c:=
 zero_lt_one.trans_le (by simpa using h (show (0:Ω → ℝ)≤1 from fun _ => zero_le_one))
lemma Under.complement (h:m.Under n c):
  ∃ p:Ash Ω,m.Under p (1+c⁻¹) ∧
   ∀ f,n f+c*p f=(c+1)*m f:=by
 have hc:=h.pos
 let d:=(1+c⁻¹)•m.toLinearMap-c⁻¹•n.toLinearMap
 have e (f):d f=(1+c⁻¹)*m f-c⁻¹*n f:=rfl
 refine ⟨⟨d,by simp [e], ?_, ?_⟩,?_,?_⟩
 · intro f hf
   rw [e,sub_nonneg]
   exact (mul_le_mul_of_nonneg_left (h hf) (by positivity)).trans (by
    rw [inv_mul_cancel_left₀ hc.ne']
    exact le_mul_of_one_le_left (m.nonneg hf) (le_add_of_nonneg_right (by positivity)))
 · refine ⟨_,m.finite_support.union n.finite_support,fun hfg => ?_⟩
   rw [e,e,m.eq_on (hfg.mono subset_union_left),n.eq_on (hfg.mono subset_union_right)]
 · intro f hf
   change d f≤_
   rw [e]
   exact sub_le_self _ (mul_nonneg (by positivity) (n.nonneg hf))
 · intro f
   change _+c*d f=_
   rw [e]; field_simp; ring
lemma tilt (m:Ash Ω) {b:ℝ} (hb:0<b) (hg : ∀ w, |g w| ≤ b):
  ∃ n:Ash Ω,m.Under n 2 ∧
   ∀ f,m (fun w => f w*g w)=2*b*(n f-m f)+m f*m g:=by
 let k w:=1+(2*b)⁻¹*(g w-m g)
 have bounds (w):k w∈Set.Icc 0 2:=by
  have : |(2*b)⁻¹*(g w-m g)| ≤ 1:=by
   rw [abs_mul,abs_of_pos (by positivity:0<(2*b)⁻¹),inv_mul_le_iff₀ (by positivity)]
   exact (abs_sub _ _).trans (by linarith only [hg w,m.abs_le_of hg])
  constructor <;> unfold k <;> linarith only [(abs_le.mp this).1,(abs_le.mp this).2]
 let d:(Ω → ℝ) →ₗ[ℝ] ℝ:={
  toFun:=fun f => m (k*f)
  map_add':=by simp [mul_add]
  map_smul':=by simp
 }
 refine ⟨⟨d,?_,fun h => m.nonneg fun w => mul_nonneg (bounds w).1 (h w),
  _,m.finite_support,fun e => m.eq_on (fun _ h => congrArg (_ * ·) (e h))⟩, ?_, ?_⟩
 · change m (k*1)=_
   rw [mul_one,add,const,cmul,sub,const]
   simp
 · intro f hf
   rw [← cmul m 2 f]
   exact m.mono fun w => mul_le_mul_of_nonneg_right (bounds w).2 (hf w)
 · intro f
   change _=2*b*(m (k*f)-_)+_
   rw [mul_comm (m f), ← cmul, ← map_sub, ← cmul, ← map_add]
   congr 1
   ext w
   simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,k]
   field_simp
   ring
section
variable {V:Type*} [Fintype V] (a:V → Ash Ω)
 (w:V → ℝ) (hw : ∀ v,0<w v) (he : ∑ v,w v=1)
include hw he in
def blend:Ash Ω where
 toFun f := ∑ v,w v*a v f
 map_add':=by simp [mul_add,Finset.sum_add_distrib]
 map_smul':=by intro c f; simp [Finset.mul_sum,mul_left_comm]
 one':=by change ∑ v,w v*a v 1=1; simpa
 pos' hf:=Finset.sum_nonneg fun v _ => mul_nonneg (hw v).le ((a v).nonneg hf)
 uses:=⟨_,finite_iUnion fun v => (a v).finite_support,fun h =>
  Finset.sum_congr rfl fun v _ => congrArg _ ((a v).eq_on (h.mono (subset_iUnion (fun i => (a i).support) v)))⟩
lemma blend_apply (f):blend a w hw he f = ∑ v,w v*a v f:=rfl
lemma blend_under (v:V):(blend a w hw he).Under (a v) (w v)⁻¹:=fun hf =>
 (le_inv_mul_iff₀ (hw v)).mpr
  (Finset.single_le_sum (f:=fun i => w i*a i _) (s:=Finset.univ)
   (fun i _ => mul_nonneg (hw i).le ((a i).nonneg hf)) (Finset.mem_univ v))
end
section Quadrature
variable (μ:Mean Ω)
private lemma resample (r:Ω → Ω) (hr:(Set.range r).Finite):
  ∃ m:Ash Ω, ∀ f,m f=μ (f∘r):=by
 refine ⟨⟨(μ.map r).toLinearMap,(μ.map r).one,fun {f} hf => ?_,
  Set.range r,hr,fun h => congrArg μ (funext fun x => h (mem_range_self x))⟩,fun _ => rfl⟩
 obtain ⟨c,hc⟩:=(hr.image (fun w => |f w|)).bddAbove
 exact μ.nonneg ⟨c,fun x => hc ⟨_,mem_range_self x,rfl⟩⟩ (fun w => hf (r w))
lemma approx {V:Type*} [Fintype V] {X:V → Ω → ℝ}
  (hX : ∀ v,Dom (X v)) {ε:ℝ} (hε:0<ε):
  ∃ m:Ash Ω, ∀ v,dist (m (X v)) (μ (X v))≤ε:=by
 have:=μ.nonempty
 choose C hC using hX
 let F (w:Ω):V → ℝ:=fun v => X v w
 obtain ⟨s,fs,cover⟩:=Metric.totallyBounded_iff.mp
  (isCompact_Icc (a := -C) (b:=C)).totallyBounded (ε/2) (half_pos hε)
 have hw (w) : ∃ v∈s,dist (F w) v<ε/2:=by
  simpa using cover (show F w∈Set.Icc (-C) C from
   ⟨fun i => (abs_le.mp (hC i w)).1,fun i => (abs_le.mp (hC i w)).2⟩)
 choose k kin good using hw
 let r:=Function.invFun k∘k
 obtain ⟨m,hm⟩:=resample μ r ((fs.image (Function.invFun k)).subset
  (by rintro _ ⟨w,rfl⟩; exact ⟨_,kin w,rfl⟩))
 refine ⟨m,fun v => ?_⟩
 rw [hm,Real.dist_eq, ← map_sub]
 apply μ.abs_le_of
 intro w
 change dist (F (r w) v) (F w v)≤_
 apply (dist_le_pi_dist ..).trans
 apply (dist_triangle _ (k w) _).trans
 conv_lhs => lhs; rw [← show k (r w)=k w from Function.invFun_eq ⟨w,rfl⟩]
 rw [dist_comm (k w)]
 linarith only [good w,good (r w)]
theorem approx_filter :
    ∃ l : Filter (Ash Ω), l.NeBot ∧ ∀ {f}, Dom f → Tendsto (fun m => m f) l (𝓝 (μ f)) := by
  choose m hm using fun (p : Finset {f : Ω → ℝ // Dom f} × ℝ) =>
    approx μ (X := fun f : p.1 => f.1.1) (fun f => f.1.2)
      (show (0:ℝ) < if 0 < p.2 then p.2 else 1 by split; assumption; exact zero_lt_one)
  refine ⟨Filter.map m (atTop ×ˢ 𝓝[>] 0), by infer_instance, fun {f} hf => ?_⟩
  rw [tendsto_map'_iff, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_fst.eventually (eventually_finset_mem_atTop ⟨f,hf⟩),
    tendsto_snd.eventually (Ioo_mem_nhdsGT hε)] with p h k
  apply lt_of_le_of_lt (hm p ⟨⟨f,hf⟩,h⟩)
  rw [ite_eq_left k.1]
  exact k.2
end Quadrature
lemma approx_ultra {I:Type*} {U:I → Type*} (μ : ∀ i,Mean (U i)):
  ∃ l:Ultrafilter (∀ i,Ash (U i)), ∀ i {f},Dom f →
   Tendsto (fun m : ∀ i,Ash (U i) => m i f) l (𝓝 (μ i f)):=by
 choose l hl h using fun i => approx_filter (μ i)
 refine ⟨Ultrafilter.of (Filter.pi l),fun i {f} hf => ?_⟩
 exact (h i hf).comp ((tendsto_id.mono_left (Ultrafilter.of_le _)).apply i)
end Ash
end CurveBSD.BSD.H.Sync
end
namespace CurveBSD.BSD.H
structure Band where
 a:ℝ
 b:ℝ
 pos:0<a
 lt:a<b
lemma Band.ext {a₁ a₂:Band}
  (h1:a₁.a=a₂.a) (h2:a₁.b=a₂.b):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Band.mk.injEq]
 exact ⟨h1,h2⟩
namespace Band
variable (I J:Band)
def mass:=1/I.a-1/I.b
def len:=Real.log (I.b/I.a)
def range:=Set.Ioo I.a I.b
def inside:Prop:=J.a<I.a∧I.b<J.b
def sub:Prop:=J.a≤I.a∧I.b≤J.b
instance:Inhabited Band:=⟨⟨1,2,by norm_num,by norm_num⟩⟩
lemma pos_b:0<I.b:=lt_trans I.pos I.lt
lemma mass_pos:0<I.mass:=sub_pos.mpr (one_div_lt_one_div_of_lt I.pos I.lt)
lemma len_pos:0<I.len:=Real.log_pos ((one_lt_div I.pos).mpr I.lt)
def interval:=Set.Ioo ((I.a-I.b)/2) I.a
lemma zero_mem:0∈I.interval:=⟨by linarith [I.lt],I.pos⟩
def grow (x:ℝ):Band:=
 if hx:x∈Set.Ioo ((I.a-I.b)/2) I.a then
  ⟨I.a-x,I.b+x,by linarith [hx.2],by linarith [hx.1]⟩
 else I
lemma grow_a {x:ℝ} (hx:x∈I.interval):(I.grow x).a=I.a-x:=by
 unfold interval at hx
 simp [grow,hx]
lemma grow_b {x:ℝ} (hx:x∈I.interval):(I.grow x).b=I.b+x:=by
 unfold interval at hx
 simp [grow,hx]
@[simp] lemma grow_zero:I.grow 0=I:=by apply Band.ext <;> simp [grow_a,grow_b,zero_mem]
lemma interval_mem:I.interval∈nhds 0:=Ioo_mem_nhds I.zero_mem.1 I.zero_mem.2
end Band
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H
def Deep {A:Type*} [Norm A] (b:ℝ) (x:A):Prop := ‖x‖ ≤ Real.exp (-b)
namespace Deep
variable {A B:Type*} {a b:ℝ}
section
variable [Norm A] [Norm B] {x:A} {y:B}
lemma norm_le (h:Deep b x) : ‖x‖ ≤ Real.exp (-b):=h
lemma mono (h:Deep b x) (hab:a≤b):Deep a x:=
 h.norm_le.trans (Real.exp_le_exp.mpr (neg_le_neg hab))
lemma of_norm_le (h:Deep b x) (hy : ‖y‖ ≤ ‖x‖):Deep b y:=
 hy.trans h.norm_le
lemma zero_iff:Deep 0 x ↔ ‖x‖ ≤ 1:=by simp [Deep]
lemma of_log (x:A):Deep (-Real.log ‖x‖) x:=by
 rw [Deep,neg_neg]
 exact Real.le_exp_log _
lemma exists_deep (x:A) : ∃ b:ℝ,Deep b x:=⟨_,of_log x⟩
lemma norm_le_of_forall (h : ∀ b,Deep b x → Deep b y) (hn:0 ≤ ‖x‖) : ‖y‖ ≤ ‖x‖ := by
 refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
 simpa [Deep,Real.exp_log (hn.trans_lt hc)] using h (-Real.log c)
  (by simpa [Deep,Real.exp_log (hn.trans_lt hc)] using hc.le)
lemma of_forall_lt (h : ∀ a<b,Deep a x):Deep b x:=by
 let f:ℝ → ℝ:=fun b ↦ Real.exp (-b)
 have ht:Tendsto f (𝓝[<] b) (𝓝 (f b)):=
  (show Continuous f by unfold f; fun_prop).continuousWithinAt
 exact ge_of_tendsto ht (mem_of_superset self_mem_nhdsWithin h)
end
section
variable [SeminormedAddCommGroup A] {x y:A}
@[simp] lemma zero (b:ℝ):Deep b (0:A):=by simp [Deep,(Real.exp_pos _).le]
@[simp] lemma neg_iff:Deep b (-x) ↔ Deep b x:=by simp [Deep]
lemma neg (h:Deep b x):Deep b (-x):=neg_iff.mpr h
variable [IsUltrametricDist A]
lemma add (hx:Deep b x) (hy:Deep b y):Deep b (x+y):=
 (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
lemma sub (hx:Deep b x) (hy:Deep b y):Deep b (x-y):=
 sub_eq_add_neg x y ▸ hx.add hy.neg
lemma sum {ι:Type*} {s:Finset ι} {f:ι → A}
  (h : ∀ i∈s,Deep b (f i)):Deep b (∑ i∈s,f i):=
 Finset.sum_induction _ (Deep b) (fun _ _ ↦ add) (zero b) h
lemma of_sub (hx:Deep b (x-y)) (hy:Deep b y):Deep b x:=by simpa using hx.add hy
lemma iff_of_sub (hx:Deep b (x-y)):Deep b x ↔ Deep b y:=
 ⟨by intro h; simpa using h.sub hx,hx.of_sub⟩
end
section
variable [NormedAddCommGroup A] {x y:A}
lemma eq_zero (h : ∀ b,Deep b x):x=0:=by
 have : ‖x‖ ≤ ‖(0:A)‖ := norm_le_of_forall (fun b _ ↦ h b) (norm_nonneg _)
 simpa using this
lemma eq (h : ∀ b,Deep b (x-y)):x=y:=sub_eq_zero.mp (eq_zero h)
end
section
variable [SeminormedRing A] {x y:A}
variable [NormOneClass A]
@[simp] lemma one_iff:Deep b (1:A) ↔ b≤0:=by simp [Deep,Real.one_le_exp_iff]
lemma one:Deep 0 (1:A):=one_iff.mpr le_rfl
lemma pow (hx:Deep b x) (n:ℕ):Deep (n*b) (x^n):=by
 rw [Deep, ← mul_neg,Real.exp_nat_mul]
 exact (norm_pow_le x n).trans (pow_le_pow_left₀ (norm_nonneg _) hx n)
omit [NormOneClass A] in
lemma of_pow {n:ℕ} (hn:n≠0) (hnm : ‖x^n‖ = ‖x‖^n) (h:Deep (n*b) (x^n)):Deep b x:=by
 rw [Deep,hnm, ← mul_neg,Real.exp_nat_mul] at h
 exact le_of_pow_le_pow_left₀ hn (Real.exp_pos _).le h
end
lemma smul [SeminormedRing A] [SeminormedAddCommGroup B] [Module A B] [IsBoundedSMul A B]
  {x:A} {y:B} (hx:Deep a x) (hy:Deep b y):
  Deep (a+b) (x•y):=by
 rw [Deep,neg_add,Real.exp_add]
 exact (norm_smul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le)
@[simp] lemma algebraMap_iff [NormedField A] [NormedRing B]
  [NormedAlgebra A B] [NormOneClass B] {x:A}:
  Deep b (algebraMap A B x) ↔ Deep b x:=by simp [Deep]
end Deep
end BSD.H
end CurveBSD
end
section
namespace CurveBSD.BSD.H
open NumberField
variable {K ι:Type*} [Field K]
variable (b:Module.Basis ι ℤ (𝓞 K)) (n:ℕ)
def InCube (x:𝓞 K):Prop := ∀ i,b.repr x i∈Set.Ico 0 (n:ℤ)
namespace InCube
lemma zero (hn:0<n):InCube b n 0:=fun _ => by simp [hn]
variable {b n}
lemma mono {x} (h : InCube b n x) {m} (hn : n ≤ m) : InCube b m x :=
  fun i => ⟨(h i).1,(h i).2.trans_le (by exact_mod_cast hn)⟩
lemma unique {x y} (hx:InCube b n x) (hy:InCube b n y)
  (h:(n:𝓞 K)∣x-y):x=y:=by
 obtain ⟨z,hz⟩:=h
 rw [← nsmul_eq_mul] at hz
 apply b.repr.injective
 ext i
 have hi:=congrArg (fun z => b.repr z i) hz
 simp only [map_sub,map_nsmul,Finsupp.sub_apply,Finsupp.smul_apply] at hi
 rw [nsmul_eq_mul] at hi
 have d:(n:ℤ)∣b.repr x i-b.repr y i:=⟨_,hi⟩
 rcases hx i with ⟨_,_⟩
 rcases hy i with ⟨_,_⟩
 exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega))
variable [NumberField K] (b n)
lemma exists_mod (hn:0<n) (x:𝓞 K):
  ∃ y,InCube b n y∧(n:𝓞 K)∣x-y:=by
 have:=Module.Finite.finite_basis b
 let z:=b.equivFun.symm (fun i => b.equivFun x i/(n:ℤ))
 refine ⟨x-n•z,fun i => ?_,z,by rw [sub_sub_cancel,nsmul_eq_mul]⟩
 change b.equivFun _ i∈_
 rw [map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,b.equivFun.apply_symm_apply,
  nsmul_eq_mul,← Int.emod_def]
 exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
def equiv:{x // InCube b n x} ≃ (ι → Fin n):=by
 haveI:=Module.Finite.finite_basis b
 exact {
  toFun x i:=⟨(b.equivFun x.val i).toNat,by
   obtain ⟨h₁,h₂⟩:b.equivFun x.val i∈Set.Ico 0 (n:ℤ):=x.prop i
   omega⟩
  invFun y:=⟨b.equivFun.symm (fun i => (y i).val),fun i => by
   change b.equivFun _ i∈_
   rw [b.equivFun.apply_symm_apply]
   exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (y i).isLt⟩⟩
  left_inv x:=by
   refine Subtype.ext (b.equivFun.injective ?_)
   ext i
   simp only [LinearEquiv.apply_symm_apply]
   exact Int.toNat_of_nonneg (x.prop i).1
  right_inv y:=by
   ext
   simp }
lemma finite:{x | InCube b n x}.Finite:=by
 have:=Module.Finite.finite_basis b
 exact Finite.of_equiv _ (equiv b n).symm
lemma card:Nat.card {x // InCube b n x}=n^Module.finrank ℚ K:=by
 have:=Module.Finite.finite_basis b
 let:=Fintype.ofFinite ι
 rw [Nat.card_congr (equiv b n),Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,
  ← Module.finrank_eq_card_basis b,RingOfIntegers.rank]
variable {n}
lemma bound {κ:Type*} [Finite κ] (f:𝓞 K →+ κ → ℤ):
  ∃ C:ℤ, ∀ n x,InCube b n x → ∀ j, |f x j| ≤ C*n:=by
 have:=Module.Finite.finite_basis b
 let:=Fintype.ofFinite ι
 let c j := ∑ i, |f (b i) j|
 obtain ⟨C,hC⟩:=(Set.finite_range c).bddAbove
 refine ⟨C,fun n x h j => ?_⟩
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC (Set.mem_range_self j)) (by omega))
 unfold c
 rw [← b.sum_repr x,map_sum,Finset.sum_apply,Finset.sum_mul]
 refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
 rw [map_zsmul,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,abs_mul,mul_comm]
 exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (h i).1]; exact (h i).2.le) (abs_nonneg _)
end CurveBSD.BSD.H.InCube
end
namespace CurveBSD.BSD.H
structure Keypad (D K:Type*) [NormedField K] where
 key:D → K
 bound : ∀ a, ‖key a‖ ≤ 1
 sep : ∀ ⦃a b⦄,a≠b → ‖key a-key b‖ = 1
namespace Keypad
open Polynomial
open scoped Classical
variable {D K:Type*} [NormedField K] (k:Keypad D K)
def step (a b:D):K[X]:=
 C ((k.key a-k.key b)⁻¹)*(X-C (k.key b))
variable [Fintype D]
def pick (a:D):K[X] := ∏ b∈Finset.univ.erase a,k.step a b
def stair (a:D) (i:ℕ):K[X]:=
 (k.pick a)^(i+1)*(X-C (k.key a))^i
lemma deg (a:D) (i:ℕ):
  (k.stair a i).natDegree<Fintype.card D*(i+1):=by
 have p:(k.pick a).natDegree+1≤Fintype.card D:=by
  have e:(k.pick a).natDegree≤(Finset.univ.erase a).card:=by
   apply (natDegree_prod_le ..).trans
   exact (Finset.sum_le_card_nsmul _ _ 1 (fun b _ =>
    (natDegree_C_mul_le ..).trans_eq (natDegree_X_sub_C _))).trans (by simp)
  exact (Nat.add_le_add_right e 1).trans_eq
   (Finset.card_erase_add_one (Finset.mem_univ a))
 apply lt_of_le_of_lt natDegree_mul_le
 rw [natDegree_pow,natDegree_pow,natDegree_X_sub_C]
 calc
  (i+1)*_+i*1<(i+1)*((k.pick a).natDegree+1):=by
   rw [mul_add]; omega
  _≤_:=(Nat.mul_le_mul_left _ p).trans_eq (mul_comm ..)
section Norm
variable [IsUltrametricDist K]
private def integral (K:Type*) [NormedField K] [IsUltrametricDist K]:Submonoid K[X] where
 carrier:={f | ∀ n, ‖f.coeff n‖ ≤ 1}
 one_mem':=by
  intro n
  rw [coeff_one]
  split <;> simp
 mul_mem':=by
  intro f g h k n
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro p _
  exact norm_mul_le_of_le (h _) (k _) |>.trans (by simp)
private lemma integral_C {x:K} (h : ‖x‖ ≤ 1):C x∈integral K:=by
 intro n
 rw [coeff_C]
 split
 · exact h
 · simp
omit [Fintype D] in
private lemma integral_poly (a:D):X-C (k.key a)∈integral K:=by
 intro n
 rcases n with _ | _ | n
 · simpa using k.bound a
 · simp
 · simp [coeff_X]
lemma norm_coeff (a:D) (i n:ℕ):
  ‖(k.stair a i).coeff n‖ ≤ 1:=by
 have t:k.stair a i∈integral K:=by
  refine mul_mem (pow_mem ?_ _) (pow_mem (k.integral_poly _) _)
  apply prod_mem
  intro b hb
  refine mul_mem (integral_C ?_) (k.integral_poly _)
  rw [norm_inv,k.sep (Finset.mem_erase.mp hb).1.symm,inv_one]
 exact t n
end Norm
lemma eval_pick (a d:D):
  (k.pick a).eval (k.key d)=if a=d then 1 else 0:=by
 rw [pick,eval_prod]
 split_ifs with h
 · subst d
   apply Finset.prod_eq_one
   intro b hb
   simp only [step,eval_mul,eval_C,eval_sub,eval_X]
   apply inv_mul_cancel₀
   exact norm_ne_zero_iff.mp (by rw [k.sep (Finset.mem_erase.mp hb).1.symm]; simp)
 · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ d⟩)
   simp [step]
def read (a:D) (i:ℕ) (d:D) (j:ℕ):K:=
 ((k.stair a i).comp (C (k.key d)+X)).coeff j
theorem read_le (a d : D) {i j} (h : j ≤ i) :
    k.read a i d j = if a = d ∧ j = i then 1 else 0 := by
  rw [read, stair, mul_comp, pow_comp, pow_comp]
  by_cases hd : a = d
  · subst d
    rw [sub_comp, X_comp, C_comp, add_sub_cancel_left]
    rcases h.eq_or_lt with rfl | lt
    · have sh (f : K[X]) : (f * X^j).coeff j = f.coeff 0 := by simpa using coeff_mul_X_pow f j 0
      rw [sh, coeff_zero_eq_eval_zero, eval_pow, eval_comp]
      simp [eval_pick]
    · rw [ite_eq_right (by simpa using lt.ne)]
      exact X_pow_dvd_iff.mp (dvd_mul_left (X ^ i) _) _ lt
  · rw [ite_eq_right (by simp [hd])]
    apply X_pow_dvd_iff.mp _ j (Nat.lt_succ_of_le h)
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow_of_dvd
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_comp]
    simp [eval_pick, hd]
def moment (z:K) (i j:ℕ):K:=((C z+X)^i).coeff j
lemma moment_zero (i j:ℕ):
  moment (0:K) i j=if i=j then 1 else 0:=by
 simp [moment,coeff_X_pow,eq_comm]
lemma read_sum (a:D) (i:ℕ) (d:D) (j:ℕ):
  k.read a i d j = ∑ᶠ n,moment (k.key d) n j*(k.stair a i).coeff n:=by
 rw [read,comp_eq_sum_left,coeff_sum]
 simp only [coeff_C_mul,sum_def]
 rw [finsum_eq_sum_of_support_subset _ (s:=(k.stair a i).support)]
 · exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)
 · intro n h
   exact Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul h)
lemma coeff_bound (a:D) (i n:ℕ) (h:(k.stair a i).coeff n≠0):
  n<Fintype.card D*(i+1):=
 (le_natDegree_of_ne_zero h).trans_lt (k.deg a i)
end Keypad
end CurveBSD.BSD.H
end
namespace CurveBSD.BSD.H
structure Tuning (p:Nat.Primes) (D:Type*) where
 ring:ℕ → Subring (D → ℤ)
 anti:Antitone ring
 zero:ring 0=⊤
 shift : ∀ (x:D → ℤ) (k:ℕ),
  (p:ℕ)*x∈ring (k+1) ↔ x∈ring k
 gain : ∀ x k,k≠0 → x∈ring k → x^(p:ℕ)∈ring (k+1)
namespace Tuning
variable {D:Type*} {p:Nat.Primes} (T:Tuning p D)
def Quiet (x:D → ℤ):Prop := ∀ k,x∈T.ring k
def Same (a b:D):Prop:=
 ∀ x∈T.ring 1,x a ≡ x b [ZMOD (p:ℕ)]
lemma Same.refl (a):T.Same a a:=fun _ _ => .refl _
variable {T}
lemma Same.symm {a b} (h:T.Same a b):T.Same b a:=
 fun _ hx => (h _ hx).symm
lemma Same.trans {a b c} (h:T.Same a b) (j:T.Same b c):T.Same a c:=
 fun _ hx => (h _ hx).trans (j _ hx)
variable (T)
def setoid:Setoid D:=⟨T.Same,Same.refl T,Same.symm,Same.trans⟩
lemma mem_zero (x:D → ℤ):x∈T.ring 0:=T.zero.symm ▸ Subring.mem_top _
lemma pow_mem (x:D → ℤ) (k:ℕ):
  (p:ℕ)^k*x∈T.ring k:=by
 induction k with
 | zero => exact T.mem_zero _
 | succ k ih => rw [pow_succ',mul_assoc,shift]; exact ih
variable {x y:D → ℤ} {k:ℕ}
@[local simp]
private lemma cast_eval (n:ℤ) (a:D):(n:D → ℤ) a=n:=by
 change (n:ℤ)=_
 simp
private lemma lift_mod (n:ℤ) (h : ∀ a,x a ≡ y a [ZMOD n]):
  ∃ z:D → ℤ,y=x+n*z:=by
 choose z hz using fun a => Int.modEq_iff_dvd.mp (h a)
 refine ⟨z,funext fun a => ?_⟩
 simpa using (sub_eq_iff_eq_add'.mp (hz a))
lemma mem_mod (hx:x∈T.ring k)
  (h : ∀ a,x a ≡ y a [ZMOD (p:ℕ)^k]):y∈T.ring k:=by
 obtain ⟨z,rfl⟩:=lift_mod _ h
 push_cast
 exact (T.ring k).add_mem hx (T.pow_mem ..)
private lemma quiet_of_pow (h:x∈T.ring 1) (e:x^(p:ℕ)=x):
  T.Quiet x:=by
 intro k
 induction k with
 | zero => exact T.mem_zero _
 | succ k ih =>
   by_cases hk:k=0
   · subst k; exact h
   · rw [← e]
     exact T.gain x k hk ih
private lemma separate (a b) (h : ¬ T.Same a b):
  ∃ x∈T.ring 1,(x a:ZMod p)=1∧(x b:ZMod p)=0:=by
 unfold Same at h
 push Not at h
 obtain ⟨x,hx,h⟩:=h
 have d:(x a:ZMod p)-x b≠0:=
  sub_ne_zero.mpr ((ZMod.intCast_eq_intCast_iff ..).not.mpr h)
 let n:ℤ:=((x a:ZMod p)-x b)⁻¹.cast
 refine ⟨(x-(x b:ℤ))*n,(T.ring 1).mul_mem ((T.ring 1).sub_mem hx
  (intCast_mem _ _)) (intCast_mem _ _), ?_, ?_⟩
 · simp only [Pi.mul_apply,Pi.sub_apply,cast_eval,n,Int.cast_mul,Int.cast_sub,
    ZMod.intCast_zmod_cast]
   let:Fact (p:ℕ).Prime:=⟨p.prop⟩
   exact mul_inv_cancel₀ d
 · simp
open Classical
variable [Finite D]
private lemma indicator (a:D):T.Quiet (fun b => if T.Same a b then 1 else 0):=by
 apply T.quiet_of_pow
 · let F:={ b // ¬ T.Same a b }
   let:=Fintype.ofFinite F
   choose x hx xa xb using fun b:F => T.separate a b b.prop
   let y := ∏ b,x b
   have hy:y∈T.ring 1:=(T.ring _).prod_mem (fun b _ => hx b)
   have eval (b):(y b:ZMod p) = ∏ i,(x i b:ZMod p):=
    map_prod ((Int.castRingHom (ZMod p)).comp (Pi.evalRingHom (fun _ => ℤ) b)) x _
   have ha:(y a:ZMod p)=1:=by simp [eval,xa]
   apply T.mem_mod hy
   intro b
   rw [pow_one]
   apply (ZMod.intCast_eq_intCast_iff ..).mp
   split_ifs with h
   · rw [Int.cast_one, ← ha]
     exact (ZMod.intCast_eq_intCast_iff ..).mpr (h.symm _ hy)
   · rw [eval,Int.cast_zero]
     apply Finset.prod_eq_zero (Finset.mem_univ (⟨b,h⟩:F))
     exact xb ⟨b,h⟩
 · funext b
   simp [apply_ite (· ^ (p:ℕ)),zero_pow p.prop.ne_zero]
private noncomputable def rep (a:D):D:=
 (Quotient.mk T.setoid a).out
omit [Finite D] in
private lemma same_rep (a):T.Same (T.rep a) a:=
 Quotient.exact (Quotient.out_eq (Quotient.mk T.setoid a))
omit [Finite D] in
private lemma rep_eq {a b} (h:T.Same a b):T.rep a=T.rep b:=
 congrArg Quotient.out (Quotient.sound h)
private lemma quiet_rep (x:D → ℤ):T.Quiet (x∘T.rep):=by
 let:=Fintype.ofFinite (Quotient T.setoid)
 let f (c:Quotient T.setoid):=
  (x c.out:D → ℤ)*(fun b => if T.Same c.out b then 1 else 0)
 have e:x∘T.rep = ∑ c,f c:=by
  funext b
  have hb:(∑ c,f c) b = ∑ c,f c b:=map_sum (Pi.evalRingHom (fun _ => ℤ) b) f _
  rw [hb,Finset.sum_eq_single (Quotient.mk T.setoid b)]
  · change x (T.rep b)=_
    simp only [f,Pi.mul_apply,cast_eval]
    rw [← rep,ite_eq_left (T.same_rep b),mul_one]
  · intro c _ h
    have hc : ¬ T.Same c.out b:=fun hs =>
     h ((Quotient.out_eq c).symm.trans (Quotient.sound hs))
    simp [f,hc]
  · simp
 rw [e]
 exact fun k => (T.ring k).sum_mem (fun c _ =>
  (T.ring k).mul_mem (intCast_mem _ _) (T.indicator c.out k))
lemma mem_iff:
  x∈T.ring k ↔ ∀ ⦃a b⦄,T.Same a b → x a ≡ x b [ZMOD (p:ℕ)^k]:=by
 refine ⟨?_,fun h => T.mem_mod (T.quiet_rep x k) (fun a => h (T.same_rep a))⟩
 intro hx a b hab
 induction k generalizing x with
 | zero => simp [Int.ModEq]
 | succ k ih =>
   obtain ⟨z,e⟩:=lift_mod (x:=x∘T.rep) (p:ℕ)
    (fun c => T.same_rep c x (T.anti (Nat.succ_pos k) hx))
   push_cast at e
   have hz:=(T.shift z k).mp
    ((sub_eq_iff_eq_add'.mpr e) ▸ (T.ring _).sub_mem hx (T.quiet_rep x (k+1)))
   rw [e]
   simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,Pi.natCast_apply,
    T.rep_eq hab,pow_succ']
   exact Int.ModEq.add (.refl _) (ih hz).mul_left'
variable (p) in
lemma eq_of_modEq {a b:ℤ} (h : ∀ k:ℕ,a ≡ b [ZMOD (p:ℕ)^k]):
  a=b:=by
 let k:=(b-a).natAbs
 have hf:=Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (h k))
 rw [Int.natAbs_pow,Int.natAbs_natCast] at hf
 have hk:k<(p:ℕ)^k:=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left p.prop.two_le k)
 by_contra hn
 exact hk.not_ge (Nat.le_of_dvd (by omega) hf)
lemma quiet_iff:
  T.Quiet x ↔ ∀ ⦃a b⦄,T.Same a b → x a=x b:=
 ⟨fun h _ _ e => eq_of_modEq p (fun k => T.mem_iff.mp (h k) e),
  fun h _ => T.mem_iff.mpr (fun _ _ e => by rw [h e])⟩
variable (p D) in
lemma code : ∃ (x:D → ℤ) (k:ℕ),
  ∀ a b,x a ≡ x b [ZMOD (p:ℕ)^k] → a=b:=by
 let:=Fintype.ofFinite D
 let k:=Fintype.card D
 let e:=Fintype.equivFin D
 have hk:k<(p:ℕ)^k:=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left p.prop.two_le k)
 refine ⟨fun a => (e a).val,k,fun a b h => e.injective (Fin.ext ?_)⟩
 have hm:(e a).val ≡ (e b).val [MOD (p:ℕ)^k]:=
  Nat.modEq_iff_dvd.mpr (by push_cast; exact Int.modEq_iff_dvd.mp h)
 exact hm.eq_of_lt_of_lt ((e a).isLt.trans hk) ((e b).isLt.trans hk)
end Tuning
end CurveBSD.BSD.H
noncomputable section
namespace CurveBSD.BSD.H.Row
open scoped Classical
variable {I J:Type}
structure Shape (I:Type) where
 atIdx:I → Type
 [finite (i:I):Fintype (atIdx i)]
noncomputable instance projection2302L25p1:BsdAux.TypeOf (@Shape.finite) := @Shape.finite
instance:CoeFun (Shape I) (fun _ => I → Type):=⟨Shape.atIdx⟩
namespace Shape
abbrev of (A:I → Type) [∀ i,Fintype (A i)]:Shape I:=⟨A⟩
abbrev const (A:Type) [Fintype A]:Shape I:=of fun _ => A
abbrev pull (A:Shape I) (j:J → I):Shape J:=of fun t => A (j t)
instance:Add (Shape I):=⟨fun A B => of fun i => A i⊕B i⟩
instance:Mul (Shape I):=⟨fun A B => of fun i => A i×B i⟩
instance:Zero (Shape I):=⟨const Empty⟩
instance:One (Shape I):=⟨const Unit⟩
def card (A:Shape I) (i:I):=Fintype.card (A i)
@[simp]
lemma card_add (A B:Shape I) (i:I):(A+B).card i=A.card i+B.card i:=
 Fintype.card_sum
@[simp]
lemma card_mul (A B:Shape I) (i:I):(A*B).card i=A.card i*B.card i:=
 Fintype.card_prod _ _
instance (i:I):IsEmpty ((0:Shape I) i):=inferInstanceAs (IsEmpty Empty)
instance (i:I):Unique ((1:Shape I) i):=inferInstanceAs (Unique Unit)
end Shape
variable {A B C D:Shape I} {R:Type}
def Mat (A B:Shape I) (R:Type) := ∀ i,Matrix (A i) (B i) R
namespace Mat
abbrev of (f : ∀ i,Matrix (A i) (B i) R):Mat A B R:=f
lemma ext {x y:Mat A B R}
  (e : ∀ i a b,x i a b=y i a b):x=y:=
 funext fun i => Matrix.ext (e i)
def tr (x:Mat A B R):Mat B A R:=fun i => (x i).transpose
@[simp] theorem tr_apply (x:Mat A B R) (i) (a b):
  x.tr i b a=x i a b:=rfl
@[simp] theorem tr_tr (x:Mat A B R):x.tr.tr=x:=rfl
section
variable [CommRing R]
instance:AddCommGroup (Mat A B R):=by unfold Mat; infer_instance
@[simp] theorem zero_apply (i):(0:Mat A B R) i=0:=rfl
@[simp] theorem add_apply (x y:Mat A B R) (i):
  (x+y) i=x i+y i:=rfl
@[simp] theorem neg_apply (x:Mat A B R) (i):
  (-x) i = -(x i):=rfl
@[simp] theorem sub_apply (x y:Mat A B R) (i):
  (x-y) i=x i-y i:=rfl
instance:SMul (I → R) (Mat A B R):=
 ⟨fun r x i => r i•x i⟩
@[simp] theorem smul_apply (r:I → R) (x:Mat A B R) (i):
  (r•x) i=r i•x i:=rfl
instance:Module (I → R) (Mat A B R) :=
 { one_smul _:=by apply Mat.ext; intros; simp
 , mul_smul _ _ _:=by apply Mat.ext; intros; simp [mul_assoc]
 , smul_zero _:=by apply Mat.ext; intros; simp
 , smul_add _ _ _:=by apply Mat.ext; intros; simp [mul_add]
 , add_smul _ _ _:=by apply Mat.ext; intros; simp [add_mul]
 , zero_smul _:=by apply Mat.ext; intros; simp }
instance:One (Mat A A R):=⟨fun _ => 1⟩
@[simp] theorem one_apply (i):(1:Mat A A R) i=1:=rfl
def mm (x:Mat A B R) (y:Mat B C R):Mat A C R:=fun i => x i*y i
@[simp] theorem mm_apply (x:Mat A B R) (y:Mat B C R) (i):
  ((Mat.mm x y)) i=x i*y i:=rfl
@[simp] theorem zero_mm (C:Shape I) (x:Mat A B R):
  (Mat.mm (0:Mat C A R) x)=0:=by funext i; simp
@[simp] theorem mm_zero (x:Mat A B R) (C:Shape I):
  (Mat.mm x (0:Mat B C R))=0:=by funext i; simp
@[simp] theorem one_mm (x:Mat A B R):
  (Mat.mm (1:Mat A A R) x)=x:=by funext i; simp
@[simp] theorem mm_one (x:Mat A B R):
  (Mat.mm x (1:Mat B B R))=x:=by funext i; simp
@[simp] theorem mm_assoc (x:Mat A B R) (y:Mat B C R) (z:Mat C D R):
  (Mat.mm (((Mat.mm x y))) z)=(Mat.mm x (Mat.mm y z)):=by funext i; simp [Matrix.mul_assoc]
@[simp] theorem add_mm (x y:Mat A B R) (z:Mat B C R):
  (Mat.mm (x+y) z)=(Mat.mm x z)+(Mat.mm y z):=by funext i; simp [Matrix.add_mul]
@[simp] theorem mm_add (x:Mat A B R) (y z:Mat B C R):
  (Mat.mm x (y+z))=(Mat.mm x y)+(Mat.mm x z):=by funext i; simp [Matrix.mul_add]
@[simp] theorem sub_mm (x y:Mat A B R) (z:Mat B C R):
  (Mat.mm (x-y) z)=(Mat.mm x z)-(Mat.mm y z):=by funext i; simp [Matrix.sub_mul]
@[simp] theorem mm_sub (x:Mat A B R) (y z:Mat B C R):
  (Mat.mm x (y-z))=(Mat.mm x y)-(Mat.mm x z):=by funext i; simp [Matrix.mul_sub]
@[simp] theorem smul_mm (r:I → R) (x:Mat A B R) (y:Mat B C R):
  (Mat.mm (r•x) y)=r•((Mat.mm x y)):=by funext i; simp
@[simp] theorem mm_smul (r:I → R) (x:Mat A B R) (y:Mat B C R):
  (Mat.mm x (r•y))=r•((Mat.mm x y)):=by funext i; simp
@[simp] theorem neg_mm (x:Mat A B R) (y:Mat B C R):
  (Mat.mm (-x) y) = -((Mat.mm x y)):=by funext i; simp
@[simp] theorem mm_neg (x:Mat A B R) (y:Mat B C R):
  (Mat.mm x (-y)) = -((Mat.mm x y)):=by funext i; simp
@[simp] theorem tr_zero:(0:Mat A B R).tr=0:=rfl
@[simp] theorem tr_one:(1:Mat A A R).tr=1:=by funext i; simp [tr]
@[simp] theorem tr_neg (x:Mat A B R):(-x).tr = -x.tr:=rfl
@[simp] theorem tr_add (x y:Mat A B R):(x+y).tr=x.tr+y.tr:=rfl
@[simp] theorem tr_sub (x y:Mat A B R):(x-y).tr=x.tr-y.tr:=rfl
@[simp] theorem tr_smul (r:I → R) (x:Mat A B R):(r•x).tr=r•x.tr:=rfl
@[simp] theorem tr_mm (x:Mat A B R) (y:Mat B C R):
  ((Mat.mm x y)).tr=(Mat.mm y.tr x.tr):=by funext i; simp [tr]
def graph (R) [CommRing R] (f : ∀ i,B i → A i):Mat A B R:=
 fun i => Matrix.of fun a b => if f i b=a then 1 else 0
@[simp] theorem mm_graph_apply (f : ∀ i,C i → B i) (i) {U:Type} (x:Matrix U (B i) R) (a c):
  (x*graph R f i) a c=x a (f i c):=by simp [Matrix.mul_apply,graph]
@[simp] theorem tr_graph_mm_apply (f : ∀ i,A i → B i) (i) {U:Type} (x:Matrix (B i) U R) (a c):
  ((graph R f).tr i*x) a c=x (f i a) c:=by simp [Matrix.mul_apply,tr,graph]
@[simp] theorem graph_id:(graph R (fun _ a => a):Mat A A R)=1:=by
 apply Mat.ext; intros; simp [graph,Matrix.one_apply,eq_comm]
lemma graph_comp (f : ∀ i,B i → A i) (g : ∀ i,C i → B i):
  (Mat.mm (graph R f) (graph R g))=graph R (fun i b => f i (g i b)):=by apply Mat.ext; intros; simp; rfl
end
end Mat
def Reindex (A B:Shape I) := ∀ i,A i ≃ B i
namespace Reindex
def refl (A:Shape I):Reindex A A:=fun _ => Equiv.refl _
def symm (e:Reindex A B):Reindex B A:=fun i => (e i).symm
def trans (e:Reindex A B) (f:Reindex B C):Reindex A C:=
 fun i => (e i).trans (f i)
@[simp] theorem refl_apply (i a):refl A i a=a:=rfl
@[simp] theorem symm_symm (e:Reindex A B):e.symm.symm=e:=rfl
@[simp] theorem symm_apply (e:Reindex A B) (i):e.symm i=(e i).symm:=rfl
@[simp] theorem trans_apply (e:Reindex A B) (f:Reindex B C) (i):
  e.trans f i=(e i).trans (f i):=rfl
lemma of_card_eq (h : ∀ i,A.card i=B.card i):Nonempty (Reindex A B):=
 ⟨fun i => Fintype.equivOfCardEq (h i)⟩
lemma card_eq (e:Reindex A B) (i):A.card i=B.card i:=Fintype.card_congr (e i)
def pull (e:Reindex A B) (σ:J → I):Reindex (A.pull σ) (B.pull σ):=fun j => e (σ j)
def mat (e:Reindex A B) (R) [CommRing R]:Mat B A R := .graph R (fun i => e i)
variable [CommRing R]
@[simp] theorem mat_refl:(refl A).mat R=1:=Mat.graph_id
@[simp] theorem mat_trans (e:Reindex A B) (f:Reindex B C):
  (e.trans f).mat R=(Mat.mm (f.mat R) (e.mat R)):=by unfold mat; rw [Mat.graph_comp]; rfl
lemma mat_apply (e:Reindex A B) (i b a):
  e.mat R i b a=if e i a=b then 1 else 0:=rfl
@[simp] theorem mm_mat_apply (e:Reindex A B) (i)
  {U:Type} (x:Matrix U (B i) R) (c a):
  (x*e.mat R i) c a=x c (e i a):=Mat.mm_graph_apply ..
@[simp] theorem tr_mat (e:Reindex A B):
  (e.mat R).tr=e.symm.mat R:=by
 apply Mat.ext; intro i a b; simp only [Mat.tr_apply,mat_apply,symm_apply,Equiv.symm_apply_eq]; simp [eq_comm]
@[simp] theorem mat_mm_apply (e:Reindex A B) (i)
  {U:Type} (x:Matrix (A i) U R) (b c):
  (e.mat R i*x) b c=x ((e i).symm b) c:=by
 rw [← Mat.tr_tr (e.mat R),tr_mat]
 exact Mat.tr_graph_mm_apply ..
@[simp] theorem sx (e:Reindex A B):
  (Mat.mm (e.symm.mat R) (e.mat R))=1:=by
 rw [← mat_trans]
 have he:e.trans e.symm=refl A:=by funext i; ext; simp
 simp [he]
@[simp] theorem xs (e:Reindex A B):
  (Mat.mm (e.mat R) (e.symm.mat R))=1:=sx e.symm
@[simp] theorem sx_assoc (e:Reindex A B) (x:Mat A C R):
  (Mat.mm (e.symm.mat R) ((Mat.mm (e.mat R) x)))=x:=by rw [← Mat.mm_assoc]; simp
@[simp] theorem xs_assoc (e:Reindex A B) (x:Mat B C R):
  (Mat.mm (e.mat R) ((Mat.mm (e.symm.mat R) x)))=x:=sx_assoc e.symm x
end Reindex
namespace Mat
variable [CommRing R]
def kron (x:Mat A B R) (y:Mat C D R):Mat (A*C) (B*D) R:=
 fun i => Matrix.of fun a b => x i a.1 b.1*y i a.2 b.2
@[simp] theorem kron_apply (x:Mat A B R) (y:Mat C D R) (i a b):
  ((Mat.kron x y)) i a b=x i a.1 b.1*y i a.2 b.2:=rfl
lemma kron_mm {E F:Shape I} (x:Mat A B R) (y:Mat C D R)
  (z:Mat B E R) (w:Mat D F R):
  (Mat.mm (Mat.kron x y) (Mat.kron z w))=(Mat.kron (((Mat.mm x z))) (((Mat.mm y w)))):=by
 apply Mat.ext; intro i ac ef
 simp only [mm_apply,kron_apply,Matrix.mul_apply]
 change ∑ bd:B i×D i,_=_
 rw [Fintype.sum_prod_type,Finset.sum_mul]
 refine Finset.sum_congr rfl fun b _ => ?_
 rw [Finset.mul_sum]
 exact Finset.sum_congr rfl fun d _ => mul_mul_mul_comm ..
lemma kron_graph (f : ∀ i,B i → A i) (g : ∀ i,D i → C i):
  (Mat.kron (graph R f) (graph R g))=graph R (A:=A*C) (B:=B*D) (fun i b => (f i b.1,g i b.2)):=by
 apply Mat.ext; intro i a b
 rcases a with ⟨a,c⟩
 simp [graph, ← ite_and]
 congr 1
 change _=((f i b.1,g i b.2)=(a,c))
 simp [and_comm]
@[simp] theorem tr_kron (x:Mat A B R) (y:Mat C D R):
  ((Mat.kron x y)).tr=(Mat.kron x.tr y.tr):=rfl
@[simp] theorem kron_one:(Mat.kron (1:Mat A A R) (1:Mat B B R))=1:=by
 rw [← graph_id, ← graph_id (A:=B),kron_graph]
 exact graph_id
@[simp] theorem zero_kron (y:Mat C D R):
  (Mat.kron (0:Mat A B R) y)=0:=by apply Mat.ext; intros; simp
@[simp] theorem kron_zero (y:Mat C D R):
  (Mat.kron y (0:Mat A B R))=0:=by apply Mat.ext; intros; simp
@[simp] theorem neg_kron (x:Mat A B R) (y:Mat C D R):
  (Mat.kron (-x) y) = -((Mat.kron x y)):=by apply Mat.ext; intros; simp
@[simp] theorem kron_neg (x:Mat A B R) (y:Mat C D R):
  (Mat.kron y (-x)) = -((Mat.kron y x)):=by apply Mat.ext; intros; simp
@[simp] theorem smul_kron (r:I → R) (x:Mat A B R) (y:Mat C D R):
  (Mat.kron (r•x) y)=r•((Mat.kron x y)):=by apply Mat.ext; intros; simp [mul_assoc]
@[simp] theorem kron_smul (r:I → R) (x:Mat A B R) (y:Mat C D R):
  (Mat.kron y (r•x))=r•((Mat.kron y x)):=by apply Mat.ext; intros; simp [mul_left_comm]
@[simp] theorem add_kron (x x':Mat A B R) (y:Mat C D R):
  (Mat.kron (x+x') y)=(Mat.kron x y)+(Mat.kron x' y):=by apply Mat.ext; intros; simp [add_mul]
@[simp] theorem kron_add (x x':Mat A B R) (y:Mat C D R):
  (Mat.kron y (x+x'))=(Mat.kron y x)+(Mat.kron y x'):=by apply Mat.ext; intros; simp [mul_add]
@[simp] theorem sub_kron (x x':Mat A B R) (y:Mat C D R):
  (Mat.kron (x-x') y)=(Mat.kron x y)-(Mat.kron x' y):=by apply Mat.ext; intros; simp [sub_mul]
@[simp] theorem kron_sub (x x':Mat A B R) (y:Mat C D R):
  (Mat.kron y (x-x'))=(Mat.kron y x)-(Mat.kron y x'):=by apply Mat.ext; intros; simp [mul_sub]
end Mat
namespace Reindex
def mul (e:Reindex A B) (f:Reindex C D):Reindex (A*C) (B*D):=
 fun i => Equiv.prodCongr (e i) (f i)
def assoc (A B C:Shape I):Reindex (A*B*C) (A*(B*C)):=
 fun _ => Equiv.prodAssoc _ _ _
def swap (A B:Shape I):Reindex (A*B) (B*A):=
 fun _ => Equiv.prodComm _ _
def unitL (A:Shape I):Reindex (1*A) A:=fun _ => Equiv.punitProd _
def unitR (A:Shape I):Reindex (A*1) A:=fun _ => Equiv.prodPUnit _
variable [CommRing R]
@[simp] theorem mat_mul (e:Reindex A B) (f:Reindex C D):
  (e.mul f).mat R=(Mat.kron (e.mat R) (f.mat R)):=(Mat.kron_graph ..).symm
lemma assoc_nat {E F:Shape I} (x:Mat A B R) (y:Mat C D R) (z:Mat E F R):
  (Mat.mm ((assoc _ _ _).mat R) ((Mat.kron (((Mat.kron x y))) z)))=(Mat.mm ((Mat.kron x (Mat.kron y z))) ((assoc _ _ _).mat R)):=by
 apply Mat.ext; intro i a b; simp
 exact mul_assoc ..
lemma swap_nat (x:Mat A B R) (y:Mat C D R):
  (Mat.mm ((swap _ _).mat R) (Mat.kron x y))=(Mat.mm (Mat.kron y x) ((swap _ _).mat R)):=by
 apply Mat.ext; intros; simp
 exact mul_comm ..
lemma unitL_nat (x:Mat A B R):
  (Mat.mm ((unitL A).mat R) ((Mat.kron (1:Mat 1 1 R) x)))=(Mat.mm x ((unitL B).mat R)):=by
 apply Mat.ext; intros; simp [Matrix.one_apply]
 rw [ite_eq_left (Subsingleton.elim ..)]; rfl
lemma unitR_nat (x:Mat A B R):
  (Mat.mm ((unitR A).mat R) ((Mat.kron x (1:Mat 1 1 R))))=(Mat.mm x ((unitR B).mat R)):=by
 apply Mat.ext; intros; simp [Matrix.one_apply]
 rw [ite_eq_left (Subsingleton.elim ..)]; rfl
end Reindex
namespace Mat
variable (σ:J → I)
def pull (x:Mat A B R):Mat (A.pull σ) (B.pull σ) R:=fun j => x (σ j)
@[simp] theorem pull_apply (x:Mat A B R) (j):
  x.pull σ j=x (σ j):=rfl
variable [CommRing R]
@[simp] theorem pull_one:(1:Mat A A R).pull σ=1:=rfl
@[simp] theorem pull_zero:(0:Mat A B R).pull σ=0:=rfl
@[simp] theorem pull_mm (x:Mat A B R) (y:Mat B C R):
  ((Mat.mm x y)).pull σ=(Mat.mm (x.pull σ) (y.pull σ)):=rfl
omit [CommRing R] in
@[simp] theorem pull_tr (x:Mat A B R):
  x.tr.pull σ=(x.pull σ).tr:=rfl
@[simp] theorem pull_kron (x:Mat A B R) (y:Mat C D R):
  ((Mat.kron x y)).pull σ=(Mat.kron (x.pull σ) (y.pull σ)):=rfl
variable {S:Type} [CommRing S] (f:R →+* S)
def map:Mat A B R →+ Mat A B S where
 toFun x i:=(x i).map f
 map_zero':=by apply Mat.ext; intros; simp
 map_add' _ _:=by apply Mat.ext; intros; exact map_add f _ _
@[simp] theorem map_apply (x:Mat A B R) (i a b):
  map f x i a b=f (x i a b):=rfl
@[simp] theorem map_mm (x:Mat A B R) (y:Mat B C R):
  map f ((Mat.mm x y))=(Mat.mm (map f x) (map f y)):=by apply Mat.ext; intros; simp [Matrix.mul_apply]
@[simp] theorem map_one:map f (1:Mat A A R)=1:=by
 apply Mat.ext; intros; simp [Matrix.one_apply,apply_ite f]
@[simp] theorem map_tr (x:Mat A B R):
  map f x.tr=(map f x).tr:=rfl
@[simp] theorem map_kron (x:Mat A B R) (y:Mat C D R):
  map f ((Mat.kron x y))=(Mat.kron (map f x) (map f y)):=by apply Mat.ext; intros; simp
@[simp] theorem map_graph (g : ∀ i,B i → A i):
  map f (graph R g)=graph S g:=by
 apply Mat.ext; intros; simp [graph,apply_ite f]
@[simp] theorem map_mat (e:Reindex A B):
  map f (e.mat R)=e.mat S:=map_graph ..
end Mat
end CurveBSD.BSD.H.Row
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Real MeasureTheory Filter Set
open scoped Topology
structure Profile (f:ℝ → ℝ):Prop where
 convex:ConvexOn ℝ univ f
 mono:Monotone f
 excess:Antitone fun c => f c-c
 clipped : ∀ {c},c≤0 → f c=f 0
 bound : ∀ c,c≤f c
lemma Profile.continuous {f} (hf:Profile f):Continuous f:=
 continuousOn_univ.mp (hf.convex.continuousOn isOpen_univ)
structure Law (f:ℝ → ℝ) (μ:Measure ℝ):Prop where
 prob:IsProbabilityMeasure μ
 nonneg : ∀ᵐ w ∂μ,0≤w
 mean:Integrable (fun w => w) μ
 price : ∀ c,f c = ∫ w,max w c ∂μ
structure Slice (f g:ℝ → ℝ) (c:ℝ) (H:ℝ → ℝ → ℝ):Prop where
 convex_u : ∀ v,ConvexOn ℝ univ (H · v)
 convex_v : ∀ u,ConvexOn ℝ univ (H u)
 submod : ∀ {u u' v v'},u≤u' → v≤v' →
  H u' v'+H u v≤H u' v+H u v'
 factor : ∀ {u v},0<u → 0<v → u*v=c → H u v=f v*g u
 partials : ∀ {u v a b},0<u → 0<v → u*v=c →
  HasDerivAt f a v → HasDerivAt g b u →
  HasDerivAt (H · v) ((f v-v*a)*b) u ∧
  HasDerivAt (H u) ((g u-u*b)*a) v
end CurveBSD.BSD.H.Row.Exchange
end
section
universe u
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
variable (R:Type u) [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
noncomputable local instance projection1654L26p1:BsdAux.TypeOf (@preservesBinaryBiproduct_of_preservesBiproduct) := @preservesBinaryBiproduct_of_preservesBiproduct
structure Decoration where
 Mark:R → Type u
 add {X Y}:Mark X → Mark Y → Mark (X ⊞ Y)
 mul {X Y}:Mark X → Mark Y → Mark (X ⊗ Y)
 one:Mark (𝟙_ R)
 Structural {X Y}:Mark X → Mark Y → (X ≅ Y) → Prop
 refl {X} (x:Mark X):Structural x x (Iso.refl _)
 lift {X Y Z} (x:Mark X) {y:Mark Y} {z:Mark Z} {i:Y ≅ Z}:
  Structural y z i → Structural (add x y) (add x z) (biprod.mapIso (Iso.refl _) i)
 comm {X Y} (x:Mark X) (y:Mark Y):
  Structural (add x y) (add y x) (biprod.braiding _ _)
 assoc {X Y Z} (x:Mark X) (y:Mark Y) (z:Mark Z):
  Structural (add (add x y) z) (add x (add y z)) (biprod.associator _ _ _)
 shear {X} (x:Mark X):
  Structural (add x x) (add x x) (Biprod.unipotentUpper (𝟙 X))
 left {X} (x:Mark X):Structural (mul one x) x (λ_ X)
 right {X} (x:Mark X):Structural (mul x one) x (ρ_ X)
 braid {X Y} (x:Mark X) (y:Mark Y):
  Structural (mul x y) (mul y x) (β_ _ _)
 alpha {X Y Z} (x:Mark X) (y:Mark Y) (z:Mark Z):
  Structural (mul (mul x y) z) (mul x (mul y z)) (α_ _ _ _)
 distrib {X Y Z} (x:Mark X) (y:Mark Y) (z:Mark Z):
  Structural (mul (add x y) z) (add (mul x z) (mul y z)) ((tensorRight Z).mapBiprod X Y)
def Decoration.trivial:Decoration R where
 Mark _:=PUnit
 add _ _:=⟨⟩
 mul _ _:=⟨⟩
 one:=⟨⟩
 Structural _ _ _:=True
 refl:=by intros; trivial
 lift:=by intros; trivial
 comm:=by intros; trivial
 assoc:=by intros; trivial
 shear:=by intros; trivial
 left:=by intros; trivial
 right:=by intros; trivial
 braid:=by intros; trivial
 alpha:=by intros; trivial
 distrib:=by intros; trivial
end BSD.H.Bundles
end CurveBSD
end
namespace CurveBSD
open MeasureTheory Set
namespace BSD.P1
def bandSet (θ:ℝ):Set ℝ:=
 Ioo (Real.log (1-θ)) (Real.log (3/2+θ))
def unitBand {G:Type*} (θ t:ℝ) (g:G):G → ℝ → ℝ:=
 Set.indicator {g} (fun _ x ↦
  (bandSet θ).indicator (fun y ↦ Real.exp (-y/2)) (x-t))
def bandMellin (θ:ℝ) (s:ℂ):ℂ:=
 ∫ x in bandSet θ,Complex.exp ((s-1)*x)
end BSD.P1
end CurveBSD
end
